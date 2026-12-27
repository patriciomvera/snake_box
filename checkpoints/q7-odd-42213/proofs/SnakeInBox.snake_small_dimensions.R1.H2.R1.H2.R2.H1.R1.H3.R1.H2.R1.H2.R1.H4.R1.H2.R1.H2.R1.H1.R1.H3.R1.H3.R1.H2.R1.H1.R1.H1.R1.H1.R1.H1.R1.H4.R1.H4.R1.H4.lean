import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2506578 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 876584) (lf 57349) (lf 57349)) (lf 4094042157) (lf 15101206735) (lf 811059)) (node (node (lf 9740061023700435124228) (lf 14228062292) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1107989973884518550) (lf 15101272277) (lf 69827176546398)) (node (lf 14295408787) (lf 46734143692805) (lf 53332690001999) (lf 3227955)) (node (lf 6509830173) (lf 12175328519692063703106) (lf 9076870068535266394310) (lf 116557896908816))) (node (node (node (lf 1597587) (lf 16912449588) (lf 1597587) (lf 1597587)) (lf 8707709976289488437388) (lf 5704933395) (lf 1859763)) (node (node (lf 112710479126669) (lf 15435915366) (lf 112710479126669) (lf 112710479126669)) (lf 68723570860085) (lf 14967070875) (lf 3162371)) (node (lf 14429642899) (lf 43435608825863) (lf 123710025162959) (lf 3227975)) (node (lf 417827) (lf 7315497029) (lf 909419) (lf 116558702215196))) (node (node (node (lf 11074183301) (lf 14227767363) (lf 11074183301) (lf 11074183301)) (lf 1450033) (lf 50583239688212) (lf 8523833435)) (node (lf 44533509398541) (lf 4362592315) (lf 51132995575837) (lf 3293455)) (node (lf 119859250946194) (lf 118211393151111) (lf 123710025179345) (lf 3342685)) (node (lf 10846892702916925472774) (lf 5436465223) (lf 16980484301) (lf 1597475))) (node (node (node (lf 10134560903) (lf 17046683715) (lf 10134560903) (lf 10134560903)) (lf 11289668610479358230546) (lf 51682885550102) (lf 68727664771132)) (node (lf 12013707411) (lf 35738289143856) (lf 123709890863261) (lf 3309861)) (node (lf 2214780943) (lf 114912455614661) (lf 1099008067021586596) (lf 3342703)) (node (lf 483375) (lf 16040845519) (lf 17248936173) (lf 1925283)))) (node (node (node (node (lf 155655) (lf 17046683688) (lf 155655) (lf 155655)) (lf 7315365933) (lf 14027432137) (lf 2056437)) (node (node (lf 13490004103) (lf 126458199326806) (lf 13490004103) (lf 13490004103)) (lf 8254906427) (lf 1794139) (lf 141304358756543)) (node (lf 14295408773) (lf 13758963909) (lf 6510338127) (lf 3277117)) (node (lf 35736342732817) (lf 1925325) (lf 9076870067985174806694) (lf 15771762704))) (node (node (node (lf 4630585349) (lf 13422362688) (lf 4630585349) (lf 4630585349)) (lf 3288719375) (lf 14698586323) (lf 16980549845)) (node (node (lf 918828891648401540) (lf 139653412798566) (lf 918828891648401540) (lf 918828891648401540)) (lf 35738221912093) (lf 68725987057755) (lf 3252619)) (node (lf 1220745) (lf 56630687948871) (lf 140202699579599) (lf 3195211)) (node (lf 1466531) (lf 7315496973) (lf 1958123) (lf 10469859356))) (node (node (node (lf 1105927) (lf 15033172035) (lf 1105927) (lf 1105927)) (lf 35737416605737) (lf 9003002018649834406084) (lf 17114833147)) (node (lf 2951695233922430500872) (lf 8523358271) (lf 105181121531399715726917660) (lf 3326229)) (node (lf 51131384602653) (lf 8486430125394151096454) (lf 9445746397716005191888) (lf 3228003)) (node (lf 1035923583015338118) (lf 6375989319) (lf 69826438291503) (lf 13423108168))) (node (node (node (lf 13355835527) (lf 123158724870216) (lf 13355835527) (lf 13355835527)) (lf 33538661834773) (lf 8191327264458147414166) (lf 141304224719037)) (node (lf 1220629) (lf 1597507) (lf 139103053717661) (lf 3227943)) (node (lf 6375858209) (lf 8560262142083443769540) (lf 1099008067021340836) (lf 3277179)) (node (lf 1433773) (lf 53331750412361) (lf 17248919761) (lf 16912769148)))) (node (node (node (node (lf 1106053) (lf 13422362676) (lf 1106053) (lf 1106053)) (lf 11879686285) (lf 14027432081) (lf 2056439)) (node (node (lf 13490069641) (lf 138552827412566) (lf 13490069641) (lf 13490069641)) (lf 12685107355) (lf 6376087635) (lf 9445881521099733975230)) (node (lf 5838659603) (lf 13490495621) (lf 8523604059) (lf 3350935)) (node (lf 10625756967207516209168) (lf 1794243) (lf 57731273269289) (lf 10469269532))) (node (node (node (lf 4630814725) (lf 15435874368) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 14698569875) (lf 2089207)) (node (node (lf 9961593105863934074886) (lf 16913358972) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 68723570810925) (lf 68725718605853) (lf 3350935)) (node (lf 1777801) (lf 98531217821735768159698950) (lf 53332690051153) (lf 3342667)) (node (lf 29139809902597) (lf 14832738501) (lf 1639378441399517260) (lf 139648446742556))) (node (node (node (lf 4764803079) (lf 876611) (lf 4764803079) (lf 4764803079)) (lf 11215841098488869093392) (lf 9003002017000365523092) (lf 17114816699)) (node (lf 7674638256168252850316) (lf 17114325179) (lf 123709890977949) (lf 3293467)) (node (lf 121506572181645) (lf 57729259987013) (lf 9445746397715736690848) (lf 3195245)) (node (lf 26940786647049) (lf 7449731087) (lf 16040911055) (lf 14362632278))) (node (node (node (lf 7305658333200028598407) (lf 13422755912) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 32988906012692) (lf 9076798001593970114710) (lf 9445872513900345131196)) (node (lf 29139004465157) (lf 811075) (lf 9298167940976811344028) (lf 3195179)) (node (lf 4228046863) (lf 8560262142083443769480) (lf 56631493189671) (lf 9663963152)) (node (lf 1433763) (lf 44535388905489) (lf 1071986469257216176) (lf 524328)))) (node (node (node (node (lf 1204359) (lf 15435874356) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 15101206673) (lf 2056419)) (node (node (lf 9887797121271134789636) (lf 15772418144) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 35738222026805) (lf 14832853203) (lf 17249067261)) (node (lf 14429642899) (lf 7822338331541218279556) (lf 8523604047) (lf 3293509)) (node (lf 15100813457) (lf 5436448837) (lf 15638257865) (lf 10469507100))) (node (node (node (lf 13221568645) (lf 16912449600) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 50583239802948) (lf 2056315)) (node (node (lf 9346855575561) (lf 17046683768) (lf 9346855575561) (lf 9346855575561)) (lf 139100905906333) (lf 68725987057741) (lf 3326217)) (node (lf 6107389979) (lf 127008023060679) (lf 53332622934048) (lf 3342673)) (node (lf 1368103) (lf 14832738445) (lf 1941677) (lf 1335348))) (node (node (node (lf 4764917767) (lf 983107) (lf 4764917767) (lf 4764917767)) (lf 97318457409680) (lf 52232641372183) (lf 68727731888189)) (node (lf 1543675923) (lf 35738356260897) (lf 123709890928845) (lf 3178789)) (node (lf 8117414157133615890572) (lf 468418346611163204) (lf 1892579) (lf 3211631)) (node (lf 468400752277372936) (lf 16040730831) (lf 140203773452495) (lf 15436374118))) (node (node (node (lf 40134925950983) (lf 123159530176596) (lf 40134925950983) (lf 40134925950983)) (lf 1466535) (lf 123709622509769) (lf 9445872510601273245884)) (node (lf 10182836931262867980292) (lf 1859779) (lf 1826911) (lf 3326251)) (node (lf 423372451980984334) (lf 745549) (lf 468430992672604198) (lf 9664200720)) (node (lf 1925307) (lf 12396644407632502292496) (lf 1007715) (lf 14227767336))))) (node (node (node (node (node (lf 155653) (lf 1925160) (lf 155653) (lf 155653)) (lf 7315267629) (lf 123709085573265) (lf 679987)) (node (node (lf 9740205138888510980100) (lf 138552693194836) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228358203) (lf 14564368585) (lf 69827176546366)) (node (lf 117108525670547) (lf 11953832472922519257092) (lf 69825498701911) (lf 3277107)) (node (lf 4362346513) (lf 1695949) (lf 9076870068535266394278) (lf 117657408552976))) (node (node (node (lf 873787397950718084) (lf 17046683700) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 6107619411) (lf 1728691)) (node (node (lf 112710479093893) (lf 15772467302) (lf 112710479093893) (lf 112710479093893)) (lf 35738221977645) (lf 9224371956933029675162) (lf 3187075)) (node (lf 14429642887) (lf 56630687899719) (lf 140202833862871) (lf 3293511)) (node (lf 811043) (lf 5167947789) (lf 876643) (lf 117658213859356))) (node (node (node (lf 13221666949) (lf 14228676692) (lf 13221666949) (lf 13221666949)) (lf 35737416622121) (lf 121510330785941) (lf 8523833403)) (node (lf 26940249612297) (lf 69823350956091) (lf 68725718556701) (lf 3178773)) (node (lf 1286173) (lf 127007486173319) (lf 123709890961617) (lf 3318163)) (node (lf 10847144907794593103878) (lf 6376005711) (lf 16980484269) (lf 1335363))) (node (node (node (lf 11208302727) (lf 17047249022) (lf 11208302727) (lf 11208302727)) (lf 1532083) (lf 122610110881991) (lf 563017030879117372)) (node (lf 12013723795) (lf 35738289143840) (lf 139103322218653) (lf 3326245)) (node (lf 4228128791) (lf 119310502125765) (lf 1062977070576468132) (lf 3252619)) (node (lf 483363) (lf 14966972559) (lf 16040927441) (lf 983075)))) (node (node (node (node (lf 548871) (lf 524340) (lf 548871) (lf 548871)) (lf 3984766962290204639244) (lf 114912724066449) (lf 2007267)) (node (node (lf 9731907717) (lf 14362173526) (lf 9731907717) (lf 9731907717)) (lf 8254873627) (lf 6376104027) (lf 140203773386943)) (node (lf 117108525670533) (lf 112713432342661) (lf 8523620447) (lf 3326269)) (node (lf 53328528777233) (lf 1695939) (lf 1908841) (lf 9664659472))) (node (node (node (lf 2483134469) (lf 14227767360) (lf 2483134469) (lf 2483134469)) (lf 7449485359) (lf 14295916691) (lf 2007253)) (node (node (lf 918828892453707908) (lf 983147) (lf 918828892453707908) (lf 918828892453707908)) (lf 68723839311917) (lf 53332555816989) (lf 3260675)) (node (lf 1777813) (lf 56630151012359) (lf 1008928926708973774) (lf 3244363)) (node (lf 1859747) (lf 14027432133) (lf 1925347) (lf 15771861020))) (node (node (node (lf 1006706695) (lf 15033983072) (lf 1006706695) (lf 1006706695)) (lf 26941055115281) (lf 8117540287063797563540) (lf 16980599003)) (node (lf 2951695242168969052172) (lf 8523341883) (lf 105181121517887267174711324) (lf 3227927)) (node (lf 2213753419977885646860) (lf 8486466157489704943750) (lf 8302034753247350751392) (lf 3309923)) (node (lf 26940786663461) (lf 7449731143) (lf 13503516619794991923246) (lf 14227767331))) (node (node (node (lf 11208417415) (lf 126457259802696) (lf 11208417415) (lf 11208417415)) (lf 29140480991253) (lf 9076798002144061571222) (lf 141304224653501)) (node (lf 29139004465171) (lf 565315) (lf 139103053652125) (lf 3309863)) (node (lf 1812127759) (lf 7969930299079227113608) (lf 1892455) (lf 3309947)) (node (lf 1417379) (lf 44535523123217) (lf 17248886961) (lf 17046683683)))) (node (node (node (node (lf 1204357) (lf 14227767348) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 15101206729) (lf 2023651)) (node (node (lf 900799099506311300) (lf 139652339056726) (lf 900799099506311300) (lf 900799099506311300)) (lf 12819325083) (lf 8255135771) (lf 9445881521099197104318)) (node (lf 5838659591) (lf 14295867589) (lf 69825364418639) (lf 3178821)) (node (lf 10805813393) (lf 1925339) (lf 66527500509225) (lf 10940022812))) (node (node (node (lf 2508919334607006007301) (lf 876608) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 7449600047) (lf 1744981) (lf 16577781975)) (node (node (lf 113809185431687) (lf 17046683755) (lf 113809185431687) (lf 113809185431687)) (lf 68723570810909) (lf 53332555767885) (lf 3178761)) (node (lf 972865490509791368) (lf 118211393167559) (lf 53332555735073) (lf 3178833)) (node (lf 10773096719422698307588) (lf 15906480325) (lf 1639370194860736556) (lf 327715))) (node (node (node (lf 2617368583) (lf 1925187) (lf 2617368583) (lf 2617368583)) (lf 11215908654132681342992) (lf 9003002018649834291348) (lf 16846119099)) (node (lf 7674638256168252850312) (lf 17114325167) (lf 139103053766869) (lf 3326235)) (node (lf 8117288054694580748428) (lf 40136939708425) (lf 9445746396616225063072) (lf 3244397)) (node (lf 216195324652584968) (lf 4058707078566841466894) (lf 16040911023) (lf 15033172003))) (node (node (node (lf 1122313) (lf 138551887888456) (lf 1122313) (lf 1122313)) (lf 29140413874196) (lf 123709622509781) (lf 9445872513900345000124)) (node (lf 46731190509573) (lf 1614019) (lf 9298167940976811278492) (lf 3244331)) (node (lf 6375858199) (lf 8560262142083443753096) (lf 61029808136231) (lf 10939924496)) (node (lf 1532079) (lf 53331750363153) (lf 1153052362329948336) (lf 548904)))) (node (node (node (node (lf 1335431) (lf 876596) (lf 1335431) (lf 1335431)) (lf 12684992653) (lf 1728595) (lf 2056403)) (node (node (lf 86321394720901) (lf 15033368672) (lf 86321394720901) (lf 86321394720901)) (lf 35738222026781) (lf 16846135515) (lf 141304359002337)) (node (lf 1237127) (lf 1630279) (lf 105785658228184424664186958) (lf 3342661)) (node (lf 1335331) (lf 6241787981) (lf 1908937) (lf 10469531676))) (node (node (node (lf 10000375941) (lf 17046683712) (lf 10000375941) (lf 10000375941)) (lf 11879702671) (lf 50583239802900) (lf 8523849851)) (node (node (lf 26939175854089) (lf 139654889193596) (lf 26939175854089) (lf 26939175854089)) (lf 103916332482716) (lf 53332555702301) (lf 3178765)) (node (lf 10404369013426366930962) (lf 118210990497927) (lf 53332622835744) (lf 3178845)) (node (lf 25841275035655) (lf 15906480269) (lf 16980484301) (lf 524323))) (node (node (node (lf 4765048839) (lf 1597560) (lf 4765048839) (lf 4765048839)) (lf 1466419) (lf 51682885648454) (lf 68726792364093)) (node (lf 3422724115) (lf 35738356162593) (lf 139103322218709) (lf 3195173)) (node (lf 2214813719) (lf 468414498119122952) (lf 15637979301) (lf 3244399)) (node (lf 468400752277356552) (lf 14966972615) (lf 140203773452463) (lf 876579))) (node (node (node (lf 40133315338245) (lf 126458065109076) (lf 40133315338245) (lf 40133315338245)) (lf 1564839) (lf 15101272279) (lf 2089087)) (node (lf 10182981046450943836164) (lf 1613893) (lf 53332690034775) (lf 3178801)) (node (lf 423372451980951566) (lf 876621) (lf 495453140528185382) (lf 9664225296)) (node (lf 1053944579064430754) (lf 123709085573321) (lf 1007699) (lf 14362001448))))) (node (node (node (node (node (lf 286725) (lf 983080) (lf 286725) (lf 286725)) (lf 4094009381) (lf 14027448465) (lf 67076786634802)) (node (node (lf 9731907719) (lf 139652204838996) (lf 9731907719) (lf 9731907719)) (lf 4094124059) (lf 15101272265) (lf 69827176415294)) (node (lf 10537312389) (lf 11953868503918561476612) (lf 6510338135) (lf 3178813)) (node (lf 6509830161) (lf 1679555) (lf 9076843046387410583718) (lf 123154966773776))) (node (node (node (lf 1089541) (lf 548928) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 5839151123) (lf 9224480056518695862450)) (node (node (lf 112711552835717) (lf 15436021862) (lf 112711552835717) (lf 112711552835717)) (lf 35738221977629) (lf 1810525) (lf 3195139)) (node (lf 1319063) (lf 47833655336967) (lf 140202833862863) (lf 3342663)) (node (lf 1351843) (lf 7315628109) (lf 1007723) (lf 123155772080156))) (node (node (node (lf 13221798021) (lf 14362001475) (lf 13221798021) (lf 13221798021)) (lf 26941189333009) (lf 117112149942421) (lf 8255135803)) (node (lf 44533509398537) (lf 4362592303) (lf 68725718491165) (lf 3277077)) (node (lf 33537051025429) (lf 127008023044231) (lf 141302345474257) (lf 3342687)) (node (lf 15503581351) (lf 7449747535) (lf 1957999) (lf 1597603))) (node (node (node (lf 13355786375) (lf 116561655005256) (lf 13355786375) (lf 13355786375)) (lf 1466515) (lf 122609976533143) (lf 68726725247036)) (node (lf 14161240211) (lf 35738289045536) (lf 139103053717709) (lf 3162407)) (node (lf 6375612439) (lf 110514274869385) (lf 1099005867595432100) (lf 3187075)) (node (lf 876603) (lf 16040714383) (lf 17248936145) (lf 1335416)))) (node (node (node (node (lf 286739) (lf 548916) (lf 286739) (lf 286739)) (lf 11879686309) (lf 15101206733) (lf 2007251)) (node (node (lf 110510650499205) (lf 15772336214) (lf 110510650499205) (lf 110510650499205)) (lf 4501284810151336230938) (lf 8255152219) (lf 9445881521099734106334)) (node (lf 954848892909928580) (lf 14295834821) (lf 69825364451415) (lf 3244351)) (node (lf 53330676293661) (lf 1794255) (lf 66527500755017) (lf 138548129792016))) (node (node (node (lf 2483200005) (lf 14362001472) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 14698602707) (lf 17114783975)) (node (node (lf 3154255887) (lf 1925240) (lf 3154255887) (lf 3154255887)) (lf 68723839311901) (lf 68725718605909) (lf 3293443)) (node (lf 1319049) (lf 56630687883271) (lf 1144037465621479630) (lf 3260747)) (node (lf 1351717) (lf 14832771277) (lf 2056427) (lf 10469965852))) (node (node (node (lf 1543577607) (lf 15435874371) (lf 1543577607) (lf 1543577607)) (lf 35737416605713) (lf 9003002018649834406036) (lf 16980598971)) (node (lf 2951695242168969035784) (lf 8523341871) (lf 123709890978005) (lf 3244315)) (node (lf 3394471143134332141580) (lf 1646665) (lf 9445746397716005191840) (lf 3342691)) (node (lf 22542605918217) (lf 5302181903) (lf 13503584176538449985582) (lf 14228414548))) (node (node (node (lf 13355901063) (lf 13422649416) (lf 13355901063) (lf 13355901063)) (lf 33538661720085) (lf 9076770979996205891734) (lf 139104127525053)) (node (lf 46731190509587) (lf 581699) (lf 9298167940976811344076) (lf 3326247)) (node (lf 4228079639) (lf 8560226109437932765320) (lf 61029942616135) (lf 3342715)) (node (lf 1532077) (lf 53331750412305) (lf 1153052362330144976) (lf 17046986878)))) (node (node (node (node (lf 1335429) (lf 14362001460) (lf 1335429) (lf 1335429)) (lf 12684992677) (lf 123709085524113) (lf 2023635)) (node (node (lf 15944059559941) (lf 126458870415456) (lf 15944059559941) (lf 15944059559941)) (lf 16845856923) (lf 4501428942933745877018) (lf 9445881518900173848766)) (node (lf 1252047976952643590) (lf 13758931077) (lf 6376054863) (lf 3227973)) (node (lf 15100813469) (lf 1053962173398220994) (lf 1908967) (lf 10469310492))) (node (node (node (lf 9463472261) (lf 1925184) (lf 9463472261) (lf 9463472261)) (lf 4058562945784431820814) (lf 51132995624981) (lf 2023655)) (node (node (lf 113261375774854) (lf 17047576702) (lf 113261375774854) (lf 113261375774854)) (lf 95509714830349899919622172) (lf 68725987057749) (lf 3211529)) (node (lf 3959660571) (lf 127007486189767) (lf 53332622934096) (lf 3211601)) (node (lf 10773132750418740527108) (lf 13758931085) (lf 2072813) (lf 1335336))) (node (node (node (lf 4764852231) (lf 1597547) (lf 4764852231) (lf 4764852231)) (lf 11879702673) (lf 1761367) (lf 2072701)) (node (lf 7674638256168252833928) (lf 139650796044462) (lf 121510733455517) (lf 3244321)) (node (lf 8117414157133615939732) (lf 44535120453641) (lf 1859683) (lf 3309933)) (node (lf 468400752277372964) (lf 14027448519) (lf 17114718415) (lf 15033720928))) (node (node (node (lf 22541129293831) (lf 139651399532616) (lf 22541129293831) (lf 22541129293831)) (lf 32988905898004) (lf 119311441764553) (lf 9445872513899808129212)) (node (lf 46732801187861) (lf 1630403) (lf 9298154428528259072156) (lf 3260715)) (node (lf 279240770828025870) (lf 647245) (lf 495453140528414790) (lf 9664004112)) (node (lf 1925295) (lf 12396644407632502292552) (lf 1153052362061512880) (lf 1597480)))) (node (node (node (node (lf 1597575) (lf 1925172) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 5839167571) (lf 2056371)) (node (node (lf 112709673787525) (lf 138553498501216) (lf 112709673787525) (lf 112709673787525)) (lf 68723839311931) (lf 14967070931) (lf 17249067233)) (node (lf 14429642887) (lf 47834058006599) (lf 123710025195735) (lf 3162439)) (node (lf 303139) (lf 7315529805) (lf 1925227) (lf 13087506460))) (node (node (node (lf 11074117765) (lf 13422362691) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 46734747664404) (lf 8389615707)) (node (lf 44533509398543) (lf 138551150198956) (lf 68725987057693) (lf 3244301)) (node (lf 120407060603027) (lf 127007083520135) (lf 53332488618016) (lf 3244381)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 16980484269) (lf 1335360))) (node (node (node (lf 2582715319200744800263) (lf 16912449603) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 3959857203) (lf 51682885648406) (lf 68727664902236)) (node (lf 3422740499) (lf 35738221944865) (lf 123709890928797) (lf 3227941)) (node (lf 4228128795) (lf 468418346611163144) (lf 15906414757) (lf 3285391)) (node (lf 385069) (lf 16040714439) (lf 9372022478413690945710) (lf 1925155))) (node (node (node (lf 40134925950981) (lf 14227955796) (lf 40134925950981) (lf 40134925950981)) (lf 1564823) (lf 14564384969) (lf 69827243663423)) (node (lf 10182981059645553156114) (lf 46734412161093) (lf 69825498701915) (lf 3244337)) (node (lf 1318945) (lf 745551) (lf 128108608413863) (lf 13087408144)) (node (lf 1417261) (lf 14027448521) (lf 1007667) (lf 15033172008))))) (node (node (node (node (node (lf 548869) (lf 16912449576) (lf 548869) (lf 548869)) (lf 7315234853) (lf 123709085556937) (lf 2023669)) (node (node (lf 110510650499207) (lf 123159664394326) (lf 110510650499207) (lf 110510650499207)) (lf 8254890043) (lf 1008925627905638600) (lf 69826371108926)) (node (lf 14295474325) (lf 117111747322053) (lf 69825498701903) (lf 3244349)) (node (lf 6510092321) (lf 1794253) (lf 9076870068535266164902) (lf 126453501706256))) (node (node (node (lf 1409359877) (lf 1597504) (lf 1409359877) (lf 1409359877)) (lf 4228259887) (lf 14430150867) (lf 2072821)) (node (node (lf 112711552966797) (lf 138553901154406) (lf 112711552966797) (lf 112711552966797)) (lf 68723839311925) (lf 53332555817045) (lf 3227907)) (node (lf 1319061) (lf 56629748359175) (lf 140202699612375) (lf 3162443)) (node (lf 1368227) (lf 6241755149) (lf 1941739) (lf 126454307012636))) (node (node (node (lf 7231862348606289805445) (lf 14362894422) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416622097) (lf 121510599237829) (lf 114248139091603012690067514)) (node (lf 2951623176328392572936) (lf 69823350956079) (lf 105180088500219139439820828) (lf 3293461)) (node (lf 51129505521685) (lf 7896134315035445444742) (lf 123709890896033) (lf 3162467)) (node (lf 15503515783) (lf 5436465167) (lf 69826438291535) (lf 13422362659))) (node (node (node (lf 11208351879) (lf 117661166649416) (lf 11208351879) (lf 11208351879)) (lf 33538661834789) (lf 9076798002144061571270) (lf 141304224768189)) (node (lf 7748434236364146507923) (lf 35738154827808) (lf 121510330736797) (lf 3211559)) (node (lf 6375612431) (lf 128106595147913) (lf 1099008066618687652) (lf 3219847)) (node (lf 10994736881380318609442) (lf 1712209) (lf 17248919785) (lf 16912449571)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597492) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 123709085556881) (lf 2007219)) (node (node (lf 13490004101) (lf 14362280022) (lf 13490004101) (lf 13490004101)) (lf 12819341499) (lf 6241869851) (lf 9445881521099734106302)) (node (lf 1237015) (lf 117111478853765) (lf 6376087639) (lf 3277119)) (node (lf 53330676293649) (lf 1925327) (lf 66527500754985) (lf 139647641436176))) (node (node (node (lf 4630683653) (lf 15033172032) (lf 4630683653) (lf 4630683653)) (lf 3154436111) (lf 14430134419) (lf 17114783959)) (node (node (lf 5301739535) (lf 16912449643) (lf 5301739535) (lf 5301739535)) (lf 33538661785629) (lf 51133398294557) (lf 3326211)) (node (lf 1777825) (lf 98531217785703672605851654) (lf 1843297) (lf 3293515)) (node (lf 29140078370853) (lf 15906513101) (lf 1941613) (lf 138548935098396))) (node (node (node (lf 2617319431) (lf 15436636262) (lf 2617319431) (lf 2617319431)) (lf 35737416572945) (lf 9002984002601856041108) (lf 17114816731)) (node (lf 7674566190327676371080) (lf 11732696719620923932718) (lf 139103322218715) (lf 3277083)) (node (lf 103914386186381) (lf 44535120453701) (lf 9445746397716005126304) (lf 3178861)) (node (lf 26940786663433) (lf 7449862223) (lf 17114718439) (lf 14362001443))) (node (node (node (lf 13356032135) (lf 15772221512) (lf 13356032135) (lf 13356032135)) (lf 32988906012708) (lf 9076798002144061472918) (lf 9445872513900345131228)) (node (lf 46732801122323) (lf 680003) (lf 8265136760400524181660) (lf 3162411)) (node (lf 6375858203) (lf 8560262138234951729288) (lf 61029808365639) (lf 85771570872336)) (node (lf 1925293) (lf 53331750395977) (lf 1153052362330144944) (lf 426024)))) (node (node (node (node (lf 1597573) (lf 15033172020) (lf 1597573) (lf 1597573)) (lf 11611185293) (lf 14027399313) (lf 2023603)) (node (node (lf 9887797121270329483268) (lf 15033262176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1548349) (lf 14967087323) (lf 9408965512754617893054)) (node (lf 1237139) (lf 14295801989) (lf 8523604055) (lf 3260741)) (node (lf 123705863938193) (lf 1679437) (lf 15638257865) (lf 10469408796))) (node (node (node (lf 11074084997) (lf 983104) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 51132995510293) (lf 2023639)) (node (node (lf 1187857) (lf 16912449656) (lf 1187857) (lf 1187857)) (lf 139100906021021) (lf 53332555767837) (lf 3293449)) (node (lf 6107144219) (lf 113812943986823) (lf 436900847076114464) (lf 3293521)) (node (lf 94569074278532) (lf 15906611405) (lf 1941709) (lf 426019))) (node (node (node (lf 2617434119) (lf 1925315) (lf 2617434119) (lf 2617434119)) (lf 11879686289) (lf 47834326425623) (lf 68727732019293)) (node (lf 1204243) (lf 35738356260913) (lf 139103053766813) (lf 3326241)) (node (lf 8117414157133615939724) (lf 44535120437257) (lf 13060772241828601151522) (lf 3342701)) (node (lf 468396903785332744) (lf 14966989007) (lf 17114718383) (lf 15435874339))) (node (node (node (lf 40133315338247) (lf 117661971955796) (lf 40133315338247) (lf 40133315338247)) (lf 1564851) (lf 14564384981) (lf 9335178535360133824700)) (node (lf 46732801122309) (lf 1728707) (lf 9298167940976408625308) (lf 3309867)) (node (lf 423355958903881742) (lf 630851) (lf 495453140528414758) (lf 9664102416)) (node (lf 1532067) (lf 12396576851988690042896) (lf 1153051262549885104) (lf 13422362664)))) (node (node (node (node (lf 1335443) (lf 983092) (lf 1335443) (lf 1335443)) (lf 15906218125) (lf 6107603027) (lf 1859795)) (node (node (lf 95118293082253) (lf 139653010145376) (lf 95118293082253) (lf 95118293082253)) (lf 33539064504349) (lf 16846151899) (lf 17249050849)) (node (lf 1761431) (lf 56630151028807) (lf 140202833862875) (lf 3211591)) (node (lf 319523) (lf 6241755205) (lf 893035) (lf 109961632350236))) (node (node (node (lf 13221601413) (lf 13423370312) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 414377900465750036) (lf 8389615675)) (node (lf 18143082815497) (lf 1564735) (lf 68725718556749) (lf 3244303)) (node (lf 119859250954395) (lf 127008023109831) (lf 141302345490653) (lf 3277149)) (node (lf 56627600613383) (lf 1695823) (lf 15906480301) (lf 548899))) (node (node (node (lf 9597689991) (lf 16913031292) (lf 9597689991) (lf 9597689991)) (lf 3557187603) (lf 47834259308566) (lf 68727664902204)) (node (lf 10134659219) (lf 292768064666468384) (lf 139103322218701) (lf 3260709)) (node (lf 6375612443) (lf 468418346611146760) (lf 1099008067021586628) (lf 3309935)) (node (lf 483373) (lf 13893165199) (lf 16040960233) (lf 1335403))) (node (node (node (lf 40134926016521) (lf 15772319828) (lf 40134926016521) (lf 40134926016521)) (lf 2023575) (lf 123709622493385) (lf 69826438225983)) (node (lf 10537312403) (lf 42336097181701) (lf 6510338139) (lf 3326257)) (node (lf 4362346525) (lf 876635) (lf 127008828350631) (lf 109960827043856)) (node (lf 3288703013) (lf 114912858284177) (lf 811091) (lf 15435874344))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116a323c5a50c8d 0x140422d48bd8646 0x13a43d648bf8652 0x230614b82a50cee) (w 0x1172461c63b0d09 0x4140db48c5883a 0x19742fd8438918f 0x232e2fd86849193)) (q (w 0x19d2466c3b50151 0x119a33ac6790c12 0x15a233cc62f0a52 0x160a2b1c5630c16) (w 0x1a322b4c6170c42 0x186c34646178c62 0x16d433748cf8c2a 0x502468c6290c96))) (q (q (w 0x234e0a981590522 0x112e229860d0895 0x18a4337861b0899 0x18a4324866e88a7) (w 0x235e20e843a91ab 0x198246cc62f08d5 0x185423748db8c76 0x1484199846988d2)) (q (w 0x23762da882088df 0x19ba46fc5b51105 0x120c44048e18c22 0x121443848e390e2) (w 0x16d446a48e59136 0x20ac41c883b11cf 0x2024473880691d3 0x1d9c39448e78ff2)))) (q (q (q (w 0x1fe424087fc91d7 0x23be324867291db 0x23c6434848310f1 0x23c4242848110c9) (w 0x21a423e888691e3 0x11ec242886691e7 0x16d42af48f391e6 0x20a4241882a91eb)) (q (w 0x23e619c846c91ef 0x116c47dc5fb0d01 0x21d4242889e91fb 0x2406324867091ff) (w 0x23ba481c33b08d1 0xc1c22549058d36 0x24262098552920f 0x2202485c5b50ce9))) (q (q (w 0x18a4409490d8c52 0x1bdc3a1872e921f 0x7ea488c1e70702 0xf4447e49138bae) (w 0xcec01143d1879a 0x79c35886f891fb 0x2456306846c8df3 0x204a365c7630d95)) (q (w 0x113248bc797020e 0xdc248cc4e90c52 0x8a48dc36f0756 0x19ca42dc7e510b6) (w 0x16ec33a491d8c1a 0x223a490c4eb123f 0x161a491c87108fa 0xb440fd49258c6a))))) (q (q (q (q (w 0x23f617a88fc924f 0x10f2494c195105d 0x1474481492b883a 0x24b60ca81329207) (w 0x128a497c6410d09 0x137c2a444a38c96 0x24ce301843c9263 0x19ba37bc6f703cd)) (q (w 0x45c01149358c1e 0x198249bc8630236 0x189249cc4bd0566 0x139c483493b8936) (w 0x24fe186844e927b 0x157a4a0c0910265 0x17c24a1c3ab075e 0x11224a2c3e70b6e))) (q (q (w 0x1d9437749478626 0x252e18685649293 0x25c0f389490d75 0x1aee2048372812f) (w 0x116a4a4c60304e1 0x141422d494d8a06 0x251e2728946929f 0x1d624a8c1870a71)) (q (w 0x1d662e5838111d6 0x61c475c2c905c9 0x1a324aac24112a7 0x1d8c35349578c92) (w 0x256e00786f312b3 0x230a4aec4a508a1 0x2564395495f8592 0x197a4acc381001e)))) (q (q (q (w 0x10744a649618b5e 0x2596285853a92c7 0x15824b3c5c10abd 0xae40fd49698b82) (w 0x8fc05a42b7856e 0x1abe35886ae847f 0x194c358c2630c49 0x61c1724653885a)) (q (w 0x25b6046837292d7 0x25be35187130605 0x257a4b8c3810e4e 0x18ec32e497389f2) (w 0x25de325862492eb 0x12dc4bcc0f50875 0x17d410985ec92f7 0x194632881fa8427))) (q (q (w 0x14f24bec2a705cd 0x1a9c007497f87ce 0x180c21d46a78d52 0x26060d685628d53) (w 0x1aa413949838b5e 0x261628585388d53 0x19724c3c6f90ec1 0x1d3c2d949898742)) (q (w 0x262e1c087270d46 0x79a4c6c3f30eed 0x17f4138495b92b6 0x1bce37981e6931f) (w 0x264621d85fb0cb9 0x1982395c72b0701 0x265621c89938bf6 0x9ca4cbc5b50ac1)))))) (q (q (q (q (q (w 0x26c0ac49999266 0x26762e186769337 0x10f24cfc5c30ac1 0x17f434249a185f6) (w 0x269625984389347 0x1a8e35186a1001d 0x1a86007896f0d41 0x11824b7c4b70a71)) (q (w 0x16b432849a7821e 0x26a625a85388ca3 0x261a4d5c6490d1d 0x1a1411985cb0586) (w 0xb2417149878d02 0x26be2828892935b 0x3424b0c2a712c1 0x141429d49b1813e))) (q (q (w 0x26d62fe86609367 0x18ec49c49b784e2 0x26ee12b80d09373 0x11224dec30d06e5) (w 0x140c40449bf861a 0x22c06749c18ff6 0x2716274844c9387 0x14e24e3c0f504e1)) (q (w 0x109c23549c98302 0x273628289509397 0xaf204dc09b1385 0x93c17349cf8522) (w 0x274e2fd845a93a3 0x61c4eac5051351 0x27660d6827493af 0x113a4edc3d50a95)))) (q (q (q (w 0xb2434249dd884e 0x235a4f0c51713bf 0x279607a89e38986 0x279e22f85ff0ae9) (w 0x24424f4c4c30875 0xb5209ac135026e 0x119a09bc1e903da 0x11b24f5c42d0a3a)) (q (w 0x27b631b8121085e 0x5624f7c2fb0acd 0x172448849f1842e 0x17fc2bc49f38b8e) (w 0x27de2ac858293eb 0x27e626f84070aa5 0x15424fdc4010aa1 0x113a4fec4010a42))) (q (q (w 0xc8c230455b8ab6 0x280618d857893ff 0x272a501c2fb0779 0x17142c04a0588e6) (w 0x164c2c7886a940f 0x282e2d785669413 0x22c2506c5b50ce1 0x1942c24a0f8ce2)) (q (w 0x284e28b88c49423 0x154a50ac6330b11 0x1abc00743af875e 0x285e31685828d5f) (w 0x161250cc52308d1 0x286e2ac85950c66 0x223250ec07f06bd 0x284e087811f1426))))) (q (q (q (q (w 0x249a50fc59b0bed 0x148c46c492785a6 0x288e31d89e09443 0x2896209859906e1) (w 0x281a513c4db0899 0x189c3384a078636 0x27a607a89e89453 0x1a0a515c5590b01)) (q (w 0xcf45124a2d8c76 0x1a442eb8650944b 0x18642b34a2f8d2a 0x1a52519c66f1463) (w 0x2332349c6930c22 0x19c11f4695807e 0x17762d485dc847f 0xd221a5c2f50695))) (q (q (w 0xbd41a3434985ea 0xc661798318868f 0x722237c47908dd 0x6940db41c9834e) (w 0x16c62cf85b0836f 0x7022d9c59f0b65 0x67c0e141c1833e 0x9860d082608387)) (q (w 0xc12463c1a5118d 0xbac181430585d6 0xcc617683308607 0x1732197c2ed065d) (w 0x16842e545cd8b42 0x155e2d185568b97 0x6d20d9c19d0365 0x1fb449b41b5833a)))) (q (q (q (w 0x24de3138968919b 0x267a4a5c62b1295 0x64c04d49698c4e 0x267e3138a328137) (w 0xf42460c6291181 0x12f44e443d18a26 0x27ce2d089f29467 0x3a356c6ad001d)) (q (w 0x1aac00746a58d4a 0x1aae37781e6801f 0x79a377c6f103cd 0x1c0413041e78dea) (w 0x98638182608de3 0xe0237ac7270701 0x1cb41c047018e52 0x1c9e39783808e07))) (q (q (w 0x155a1c0c7310701 0x1d342ab47298e92 0x1cbe3a585568e5b 0x191a2abc7470aad) (w 0x1db432347318ed2 0x191e3b586468e8f 0x1c72372c7650dc9 0x1d94355471d8eca)) (q (w 0x1bd63b286f48d57 0x1b6a2abc7650aad 0x1d9c3a846db8ece 0x1a963b386a48e93) (w 0x1c02377c7670ddd 0x1d8c36e47018ece 0x1ba63b186e88dbb 0x1c8238ac7630e29))))))) (q (q (q (q (q (q (w 0x1d8c37847218ec6 0x1ca63b187288de3 0x1c5a36fc75d0dbd 0x1d7400747178eba) (w 0x79e3ae81e6801f 0x1ada381c75d0e05 0x1d0c36046b78e86 0x1b1e3a186c68d83)) (q (w 0x1c62368c7430da1 0x1d0c39147198e86 0x1cde3a187368e47 0x1c9a356c7430d59) (w 0x1c4437147278e86 0x1b4e38886d28dc7 0x1ae2376c7110dd9 0x1c4436446b98e22))) (q (q (w 0x1c2e388870a8d93 0x1bfa36bc7110dad 0x215c01146ff8e22 0xe2e1c580228e23) (w 0x8a17bc2f70045 0x1f0401142f385e6 0x1d2e42a80228e87 0x8a174c2e90045)) (q (w 0xbe401142f585ea 0xe161c2802285f3 0x8a1c8c3910045 0x20fc011474d8fea) (w 0x1d7642180228ea3 0x8a3b1c8270045 0x218c011476590be 0x1da642380228ecf)))) (q (q (q (w 0x8a3b5c84f0045 0x203c011476d9096 0x1df63be80228f83 0xe52011c79d0045) (w 0x1f141ca40218042 0x5e00b83948f3b 0x1e7200ec01d0729 0x1f8438843958fc2)) (q (w 0x66e0cd87428e23 0xba23a1c7df0e95 0x6ac17c42e98f86 0x1cb60d1872c85f3) (w 0x155a397c1a30e5d 0x68c39445578346 0x1d2e3da874c8e53 0x1d723a6c7c90ea1))) (q (q (w 0x1ef43b147518f9a 0x1d8e3f487648ebb 0x1da23b2c7ed0ecd 0x1f643b547678fa2) (w 0x1dae3ea876c8ed3 0x1df23b6c7b90f81 0x1e4c01147738ee6 0x187c50586648047)) (q (w 0x18ac225844f094a 0x1e760448a248efb 0x1f0615282a70f5d 0x1f1612f825d12b5) (w 0x1f2613a82710362 0x104c3fac59b1379 0x74010885a901f 0xdca413c8ad002e))))) (q (q (q (q (w 0x20fe2cd84130622 0x210e08d811705e5 0x211e2db840d0bd9 0x212e28f85250039) (w 0x10f2427c2a505cd 0xa944d6485581ea 0x2044191881890af 0x109419286a690bf)) (q (w 0x1c9a431c45d08c2 0x1e5a4dec5150a1e 0x1522505c2a7055a 0x1d2a512c5250802) (w 0x1db251ac11b022e 0x114251bc11b022e 0x107c4ac4a3985f6 0x24cc13849598842))) (q (q (w 0x6f40df895a9477 0x28f6324869092b7 0x28fe0d681b903a9 0x11b2497c4fd125d) (w 0x13fc29c4a418c36 0x2916074843c9487 0x14e2523c4a70871 0x292e2538a4989fa)) (q (w 0x290a526c62f1479 0x149c4134a4f894e 0x29262558a4894a3 0x1a12529c3b50155) (w 0xcdc1b54a5589f2 0x74010875c94af 0x743b24a59802e 0x10ea52dc8b5002e)))) (q (q (q (w 0x297e33b8a5d894a 0x2572530c2cb0d09 0x197c457495d81d2 0x1132531c59f0b4a) (w 0x169432e4a6581d2 0x29a631f866094cf 0x29ae113822b0d05 0x29b617782eb0871)) (q (w 0x29be113822b0d0d 0x1aac37d4a7184a6 0x1bd43994a7384a6 0x255a53bc3f714eb) (w 0x1a645264a798d32 0x299e2cf8a6694f7 0x29f60cf819d03ad 0xfda53fc2010cc9))) (q (q (w 0xa745344a818e6e 0xf241e785749507 0x17d62e785f4950b 0x1a02543c13b02f1) (w 0x1a12544c5a50b42 0x20ea545c2c30c86 0x1602546c8390d32 0x173c2cc8a8f8672)) (q (w 0x14ec1e286809523 0xb0c1714a938a0e 0x2a5e02282f2952b 0x2a6614e82c105c5) (w 0x29fa543c229150d 0x173c34b4a7f8406 0x2a7627c88c29537 0x2a5a54fc1c70501)))))) (q (q (q (q (q (w 0x20d452c4a97834a 0x2a8631c869694b3 0x17ca551c75b0b95 0xb141724aa584ae) (w 0x2aa63218682954f 0x2aae22783b109e5 0x2402556c5d512ad 0x1a644774aaf8b7a)) (q (w 0x43c0dc82809563 0x2ad601082f49567 0x23261cc839d1191 0x2a5255bc7610b95) (w 0x92437b4a95853a 0x7142c14ab98486 0x743b345d38ba6 0x2aee4468021002e))) (q (q (w 0x173c238861f0b01 0x1a5a55ec5990672 0x48c2364abf8c32 0x2442560c6370676) (w 0x107c21c4ac39516 0x13ac26b8826958b 0x2b263268676958f 0x209a565c0190169)) (q (w 0x762566c3fd0812 0x7454b4acf8376 0x2806500847095a3 0x13f628384fd0e4d) (w 0x296a523c41f148d 0x14e252dc8b50042 0xf7434b4ad3894a 0x2b5e25e853895ab)))) (q (q (q (w 0x16a42d6868d1169 0x2b6e1a2846c95b3 0x2ad6199833b1569 0x11a256ec30b06e5) (w 0x25dc1ca4adf8672 0x2b8617c82f50352 0x23620b808d06e1 0x2b8e043841706e1)) (q (w 0x2b961b8803906d1 0x2b9e19d812308d1 0x1a02574c42f05ed 0x2840ac4aeb8c76) (w 0x16ec27288d495db 0xd641e4853a95df 0x91c5534af187d2 0x2bce5368840954f))) (q (q (w 0x1d52542ca850a75 0x2bd62d983030e32 0x2bde21d8209005e 0x2be61e283c10ae9) (w 0xd6441e4a85950a 0x14ea57dc2ed05d6 0x149c2334afd8a12 0x2a463178a9095ff)) (q (w 0x17e434b85c50aed 0x197a580c6610c72 0xe1c2784b03854e 0x1d3c2d944f189ee) (w 0x19da582c6ab09ef 0xd40554b078b6a 0x25ba584c0d101a6 0x5440554b0b831a))))) (q (q (q (q (w 0x34c108803b0772 0x18c44d54151819e 0x2c3e34f866e961b 0xd22588c4f908b5) (w 0x11b42908b1380ca 0x18c5084b1588d6 0x2c5e2db85f69423 0x19d258cc11f08d5)) (q (w 0x22417b4b1b8b86 0x2c7e1ed8348963b 0x2c863fb858d0ffd 0x2c8e30386130ac9) (w 0x22f2592c5050a69 0x61c4d949f593ea 0x2c9e2ac85609367 0x17ca594c42708d9))) (q (q (w 0xf441e94b2b87ce 0xf4e213844887a3 0x19d24dfc47f137d 0x104c2fb4b2d89b6) (w 0x2cc60918b28965f 0x2cce25484fb0a71 0x2cd61558a7f05cd 0x10ea59bc4130aa1)) (q (w 0x1812248c48b0922 0x15641a44b398c76 0x2cf625a8a6c9677 0x2182585c5031615) (w 0x18ac2264b3f929a 0x104c23c85489683 0x42c187844a9687 0x2d16186883c8217)))) (q (q (q (w 0x25a5a3c4190a9d 0x53459a82e70182 0x12f40c682ad0a7a 0xddc00388510f7e) (w 0x306048877a812f 0x17640a6c3350b01 0x173c3464b498c5a 0x230c4304b4b8c5a)) (q (w 0x276a5a6c4f90a46 0x28c46949db8a42 0x2a3e3198a8e8147 0x2d3e17782ed08bd) (w 0xd6c5a8c5930fe5 0x2d4e17582ed00e6 0x16d45aac6270cdd 0x1a4a5acc64916af))) (q (q (w 0xba25adc5d50a4a 0x10045aec021002e 0x2d86188836a96bf 0x20f25b1c5050a71) (w 0xd6a5b2c08f16a6 0x2d9e17582ed0b26 0x6da5b4c63308d9 0xc343be4b6b8432)) (q (w 0x2dbe2ba884c96db 0x23e25b8c45f1089 0x10345af48f98c66 0x18a4274867696bf) (w 0x2dd636e81b296e7 0x4140ac80350265 0x11ac1ed846c96ef 0x2dee326813e96f3)))))))) (q (q (q (q (q (q (q (w 0x2df622683b1089d 0xb92555caab0899 0x17142ba4b7f849e 0x2d7e4298b5e9703) (w 0x11aa5c1c4d90895 0x11a2036c46700da 0x248418c4b858682 0x2e26035846c970f)) (q (w 0x157a5c5c6390c09 0x3a43be4b8d861a 0x1df61378271035a 0x24fa5c7c2a504e1) (w 0x41c4e2493f8c56 0x109c23b89c58c52 0xbbc52281329723 0xcec48d4a4585d6))) (q (q (w 0x247630d891c9727 0x1b25cacb3d10b9 0x19d25cbc6110c36 0x2d9c3f943af875e) (w 0x101c184836a9733 0x16d42528b549737 0x100400e8b5e96ab 0x19bc2a9864b081a)) (q (w 0x2d7e429869f0b6a 0x240e23789030039 0x11325cec5230a91 0x745ae4b9f8856) (w 0x8e42f94b5d90a6 0x2e1608e8b849743 0x23c41f4ba38a42 0xcec5cd8902974b)))) (q (q (q (w 0x24fa481c089023a 0x14742514b9b8856 0x2e9e2928b5c8947 0x2ea617582ed06b5) (w 0x2d72506c6271419 0x21125d5c51d0a42 0xc341b44bad88b6 0xbc41778b38975f)) (q (w 0x2d860478b609673 0xba25d8c42d00d9 0xa9c1374bb38202 0x2ede21788f8976b) (w 0x3525d9c1091765 0x157a5dcc4110142 0x2eba5ddc30d0ab2 0x2ebe19983fd0b36))) (q (q (w 0xb8a5dec18d109d 0xf5c1b54bbf831a 0x2f0608e84690112 0x4ca5e1c0890715) (w 0x61c1714bc58112 0xf4e18683d2978f 0x2d744f68bc306dd 0x2f0e42987c3156a)) (q (w 0x1e6c42084b7087d 0x39c07480ff0202 0x2eac174884904ca 0x10b42358ac10942) (w 0x18dc17582ef1786 0xafc140443f823e 0x10fe35d843e9787 0xafc14081b903b1))))) (q (q (q (q (w 0x2f26127818f05ca 0x21845e5c18311d5 0x93c5e488491442 0x23e4426858f104a) (w 0x1dec1748265085e 0x1cc04880890fe6 0x18dc42c811f087e 0x2f26216846a887f)) (q (w 0x18dc2038b5d1756 0x93c20b877a979b 0x149c430818711d6 0x2f3e31b842d08d6) (w 0x1fcc5e7840916b9 0xf545e68849104a 0x47c047837306de 0x61c29d443f887e))) (q (q (w 0x13e45d58849104a 0x47c31b842d08d6 0xf5c2344bcd87ce 0x47c5e68b5d07aa) (w 0x1dec04d879a979b 0x20345b3807f10aa 0xf7c42082e90fe6 0x11a4213842f0682)) (q (w 0x47c17582ef08d6 0x10fc41e863710b2 0x21042da8b948683 0x187c213855f172b) (w 0xf6c424846d0c1a 0x18dc08f83411756 0x1e6c0c9877a8683 0xbb41ac896f07e6)))) (q (q (q (w 0x2f3e522817d05d6 0x21045e8c62b0891 0x2eac24b8849179e 0x2d74216846b09f2) (w 0x20f45a88bcd0682 0x18dc08f8859087e 0x2124519885c8683 0x1e6c27c84d909ca)) (q (w 0x113c083846b0892 0x47c31b84270c56 0x2eae30f855e9467 0x13e423585b70c1a) (w 0xd045198841179e 0x18dc42c811f16a2 0x1fba5e6c43f107a 0x1dec3cd807f10aa))) (q (q (w 0x2ea45228199032a 0xbac1778bcd1092 0x2d441a08a331082 0x10fc41e8859023e) (w 0x216421f883d16a6 0x15945b5855e8683 0x2d46306861f087f 0x141442484130a95)) (q (w 0x10e422d84a509f2 0x210417582ef05da 0x23c04482e91736 0x4a40968b67107a) (w 0x211442c87f300e6 0x104c1b9412d8682 0x2dae282884896a7 0x4cc3cd8bcd832a)))))) (q (q (q (q (q (w 0x116c07480f5021e 0xbbc176843d08be 0x2ef44244bd385d6 0x163c2bc84db0396) (w 0x1564331884d10ba 0x6b42b185650b5e 0xbb413882750bfa 0xa94252862b05e2)) (q (w 0x41c22480e90f36 0x2f4c420862b089e 0x203442c87f3025a 0x2ef61a08845104a) (w 0x137442e87c10cc9 0x116c5b584a509b6 0x157c08485af0896 0x18ac5de861f16a2))) (q (q (w 0x20340968bd31082 0x211417782ed104a 0xbb44a7412d8682 0x2e6a1a0c84505de) (w 0xf6c5ae4b9b8202 0x1124236846b092e 0x47c31b84271466 0x2ef62cd812c9467)) (q (w 0xbb4087811f16e1 0x2d344244b7185de 0xb244304b4d967a 0x2cf45a688491442) (w 0x18ac235885d1082 0x2d3631b860d0c4e 0xd9c48189ed05d1 0x1cc5b28b99107a)))) (q (q (q (w 0x21543cd8195148a 0x203417582ef10a6 0x1cc5e7436790b2 0x20f457d8b670a62) (w 0x166c5b2c43315e6 0x1fcc2c583671092 0x28cc420436790b2 0x20940968b4d06ce)) (q (w 0x28ce0cc8b6a86cf 0x71c14082bf05c1 0x7442bc884d0c6a 0x9c413a825b039a) (w 0x41c174879b054a 0x4cc07481010212 0x1fc3bd845b1466 0x2ef441e8b6700e6))) (q (q (w 0x162c17882ef05da 0x20343f98825025a 0x28ce42c8367108a 0x1cc5b3859b1079) (w 0x116c0748bcd0266 0x210442a879b087a 0xbb41b388451466 0x1fcc09682eb05de)) (q (w 0x4b65b88859101a 0x182449385b90abd 0x1a742e7868d0d26 0x156431a88530f86) (w 0xbbc176845b09f2 0x212423d88450b2a 0x28ce2828367825a 0x2cf442e862711e9))))) (q (q (q (q (w 0x2d3609684771082 0x2d344228a3308b5 0x16542ac82ef05da 0x145c22d436786ce) (w 0x2d3617782ed1467 0x11ec23b8b951091 0x4b42af8b4d108a 0x2d361b388610ab2)) (q (w 0x4b423d8b3d1091 0x189c42e862b1082 0x28cc4224b4d969a 0xbbc1768b4d16cf) (w 0xd9e2ca836710c2 0x21245a6c69f1215 0xa5c153853310ba 0x2dae25282e105ca))) (q (q (w 0x96c5cac6370501 0x19f422d8605108a 0xbbc17682bf0cfe 0x2dac406467d85e2) (w 0x20435b86ea96d7 0x1c0e780c50382 0x2dac41240078016 0x6e4118867d000e)) (q (w 0x2bcc2bc857515f6 0xd3417882ed1752 0xb92005c4330b1a 0x117c22d817302ca) (w 0xbbc176847b108a 0x16d434c866e8cfb 0x217435bc6270c92 0x19f44124b6b967a)))) (q (q (q (w 0x8c40038b6b1092 0x15e42ba8afb094a 0x2c4308ba915e6 0xd3417882ed0866) (w 0xd0442440078b1a 0xd0624084770017 0x2a003c0071082 0x1c41e848508fa)) (q (w 0xd9c4268b71025a 0x18a4224400b90b2 0xe1c296412d89b6 0x19f618b884286cf) (w 0x21124e5c6371395 0x18c431b88611446 0x213415f8a9e95e7 0x74412d857905c2))) (q (q (w 0x2ecc13a8271039a 0xa9c17882ed01d2 0x1fcc2c98b99101a 0x2094005830d107a) (w 0x5bc04b4a9f90b2 0x1e6c11382c115ae 0x64c17182e71092 0x25e153817d0332)) (q (w 0x1cc5798a9f0265 0x2e6403f877b012e 0x2c186883d0fe6 0xd04412880d10b2) (w 0xecc28f8ba6812f 0x192434d88d50d22 0x5fc42b416f89b6 0x1e6c5c88b668683))))))) (q (q (q (q (q (q (w 0x2a7e17782ed0682 0x5ba579c09710ba 0x235410e89270c62 0x2bcc430869b120a) (w 0x214c3e184db101a 0x25c42e86290016 0x2d742938bac82df 0x19bc27c83e10766)) (q (w 0xbbc1768a3d0d1e 0x1a6432486310016 0x235604b885d0c52 0x61c17182971339) (w 0x1f0c46a82bf124e 0x5bc424862910a6 0x235604b885d0c92 0x1a5c2e285d916dd))) (q (q (w 0x14e417184f9057e 0x2d743cd818d054a 0x129427284d309d2 0xbb4318864911aa) (w 0x21740b7884905e2 0x2a7c430416f812e 0x203404b885d02de 0x164c5a24097904a)) (q (w 0x2c04b88590fe6 0x25e00587c30cfa 0xb7a0b7c3ab0be1 0x148c346467d849e) (w 0x24162928aac91ab 0x19244228a3310c1 0x16d45af8b0f08f6 0x65421c84a505da)))) (q (q (q (w 0xbac21e80f50f36 0x25c420880d05de 0x2676424885d0c4e 0x152c21683ab16b9) (w 0x28642918a2113b6 0x2d3a50cc00b08f6 0x218450c884502c6 0x1e6c0ca8439094a)) (q (w 0xbbc175843d01ea 0xb9c04b884116e2 0x2674153884905c2 0x70a54fc825101a) (w 0xb244124aad8dd2 0x90c1248b0495e7 0x97432f8af305c2 0x21443df8b390c76))) (q (q (w 0x267415387f306ee 0x153a1bbc825101a 0x1dec22d841909f2 0x1a7450c824f108a) (w 0x2dc41bb8861153e 0x3d4252879b032a 0xbb4424843d0872 0x1fcc41282eb05de)) (q (w 0xdde04b8841101a 0x2daa428c18705cd 0x21041bb8439094a 0x267617582ef012e) (w 0x5f40c780c10265 0xbac21e80e9104a 0x211408f87f316ca 0x21644ce8861129a))))) (q (q (q (q (w 0x21041bb82ef05da 0x218441288eb012e 0x85c0db40c1933a 0x15840ac80451433) (w 0xb9c2ac8595052e 0x1c29985b5109a 0x4bc23e883d15f6 0x3a4412800b0182)) (q (w 0xbac21c84a5087a 0x189c406897b0f36 0x25c4208b3d10ba 0x21844a68845023e) (w 0xbbc1768859133a 0x6dc2b040c186ee 0x15642ca809f007e 0x1c1f3884d01aa))) (q (q (w 0x4c423e883d15f6 0x211408f86270016 0xbb44ce8861129a 0x2cf442e85b50482) (w 0x304127877b0326 0x25ec3cd87f3104a 0x25c420837710b2 0x2d92003c2ef101a)) (q (w 0x1dec0c980071282 0x211408f80c1049e 0x1e6c4ce8861129a 0xddc21e897b01d2) (w 0x209417582ef05da 0x210440687f310b2 0x71c1744007812e 0x213419c8a1b13da)))) (q (q (q (w 0x164c41e83110b1e 0x2c42c87f3000e 0x10c409e80e68183 0x16042e88b5d027b) (w 0xba407f813306ca 0xc242c58279038e 0x163c42685590c6a 0x164c41e83111086)) (q (w 0x1f0c42c87f3000e 0xd9452242798016 0x162c04b88410b0a 0x163c42685590c6a) (w 0x164c41e83111086 0x1f0c42c87f3000e 0x116c5e682790016 0x211449580f50f36))) (q (q (w 0xbac17782ed0182 0x25e40680971082 0x21142c085cf167d 0x121423e83631092) (w 0x213431a8559012e 0x162c2c9858f107a 0x2c42c87f3000e 0x1baa003c2ef05da)) (q (w 0x2a42005c3f90e6e 0x843a840978ab2 0x30643f801d002e 0x11a4235834515d1) (w 0x107422f42798c66 0xf74032834a86c7 0x16021bbc36906e6 0x18d435845338c5a)))))) (q (q (q (q (q (w 0x173c31685868d63 0x1dee02281b68b0f 0x1e6e0fd82b71591 0x20f607780f70d5d) (w 0x128a426c4b51329 0x2c32251c4cf085a 0xa3c0fd485d924e 0x2676339866f043a)) (q (w 0xf4a3e2c7c504e1 0x10b457f43d38c56 0xac43304a458c5e 0xfcc0c2853a953f) (w 0x47c23d84689593 0x9bc103866495d3 0x7cc15e4af38562 0xf041974afb83d2))) (q (q (w 0x6740d08bb495ff 0x2c3628188c4960b 0x1f3a582cb050f6d 0x2f40bc4b39823e) (w 0x1dc447582c90276 0x1c0c0c986470d9e 0xf041cd87910e4e 0x26cc29c896f149e)) (q (w 0x68420e860508b6 0x1efc0f181a3001a 0x117205ec5050fb6 0x78e28b82c91196) (w 0xb8a367c2fb0ac5 0x47c23647bf855a 0x2cfe0bf82e28fb7 0x148c5744b45855a)))) (q (q (q (w 0x2d7614b89ac969f 0x2d7e34b84f908b9 0x27da5b2c4130be1 0xce450d49f7838a) (w 0x825b3c5930f8e 0x2a5c184842f12ee 0x25de2da85610abe 0x119c23c850b0fa5)) (q (w 0x1814340841b09f2 0x17444bb87e70c76 0x71c2c087eb0b8a 0x6845b383391522) (w 0x156431a81a30fba 0x164c3e3858f0fae 0x2d9e25b89c892ef 0x11725b5c50b1391))) (q (q (w 0x840cd48fb91f6 0x23125b7c017003a 0x11d449f4b718a0a 0x18b44d54b99884e) (w 0x63c3b84ba78b9e 0x2ea61f384170a76 0xd625d6c2970ced 0x140c3404bb38742)) (q (w 0x12d446b4bbd8c76 0x2f3e2d9865e979b 0x14f25e9c3e10039 0xd3c29a4bd587e6) (w 0x2f66241893e97af 0x2f6e2c183dd068d 0x1eea5eec62b08a1 0x12144844bdf960a))))) (q (q (q (q (w 0x2f8634f8b569213 0x138c21d80f50f21 0x1f9c5f087b7094a 0x684302863917be) (w 0x2dc25f1c41d0346 0x189c5834b71821e 0x2c1e17d8439094a 0x2ea418d859b06d9)) (q (w 0x4cc243850508b6 0x1f4c20e843308aa 0x1f1c0488770890f 0x75c0e98593049e) (w 0x2dc4583848700e6 0x2f7c3f3819f0f76 0xa5c0d186050c72 0x1edc3e9819d04de))) (q (q (w 0x6843f18be3083a 0x1a6450644878f66 0x5f405e87ba960f 0x6740d08272817b) (w 0x121c0748b718f6e 0x2f7c5f187d3017a 0xc0c38b8708817b 0x13a44854487856a)) (q (w 0x1edc3dd82a50f22 0x1f9c05e87cb052e 0x6740d0826f17be 0xf5c2a947098f6e) (w 0x2f7c34f87e69753 0x140c29c4be38e12 0x2f9e320860497cb 0x2fa60d181a10846)))) (q (q (q (w 0x25445f5c39b0995 0x1fac2818be91366 0x3ec36487410d32 0x2dc413787bb054a) (w 0x6843848be30fa6 0x1f9c0ce800d000a 0x163db80bd17be 0x36209847f0aa5)) (q (w 0x2a4c1e085fb1299 0x1b2631a89f6817b 0xdba384c7dd16dd 0x2eda4fbc311011e) (w 0x10b45e94a938232 0x284447c84691236 0x27dc549819b023a 0x18cc2ac83390b02))) (q (q (w 0x66e00287cf0fba 0x1f1a3eec0051671 0x66e3f185930336 0x28340eb861d12ed) (w 0x67c09980730f66 0x3a431380050f9e 0x674137829716e2 0x246e0d087b70fc6)) (q (w 0xb943b8824f0f65 0x1e4448d817d0326 0x6740d0826f054a 0x9ba48dc7bb0f6e) (w 0x1c242dd8901052e 0x6740d085290a4e 0x25de3db80050f9e 0x25dc4fbc2c90fd5))))))))) (q (q (q (q (q (q (q (q (w 0x25de3dd891b0c4e 0x1eec15f8a7b13ed 0x143e789771236 0x11418c491b8fba) (w 0x15842af84eb12ef 0x283430c86270cea 0x3d43c8826f052e 0x11f43e585b516e2)) (q (w 0x6740d0891b08ee 0x246e3db80050f9e 0xeba47cc47d11f1 0x18dc3e743af89be) (w 0x28043eb49f7800a 0xa5c50685950c36 0x6840cf811f04de 0x162c3db81a3033a))) (q (q (w 0x143e789f71236 0x66420c85509237 0x18a42398a2693ef 0x2b4c4854a01884e) (w 0xa5c48d84f9030e 0x6743f3826f0f76 0x1eea508c1a10f6e 0x19d40be8297135a)) (q (w 0x137c2dd840d0aa6 0x148428e87eb0e12 0x28443e9847b0a46 0x143e787e71236) (w 0x19da384c7bb160a 0x68425284351716 0xb744c241a38346 0x67c3e987b303aa)))) (q (q (q (w 0x67413782970346 0x2dc42da86270342 0x1a643f587b70f76 0x11dc3e5870908f6) (w 0x1eca0d1c0050f9e 0x68e3f181a30b26 0x68e0d18bdf0fcd 0x1f3c0d1847d0f8d)) (q (w 0x13745a04005800a 0x163c0cd87d68347 0x1ecc00287e30b16 0x1e440c987708337) (w 0x4cc3dd82a5049e 0x67c0ea80050fba 0x3a453e807304de 0x1edc0d087b304e6))) (q (q (w 0x1cba002c19b033a 0xbc4394419b85e2 0x67e178872c833b 0x2e9a0d0c2f10aad) (w 0x11d41e942f18d32 0x10d62418b9a87a7 0x203a2abc47d1525 0x12143ce470988fe)) (q (w 0x1cb634e8a248e53 0x2cc2397c62b137d 0x12145d247718c6e 0x1e7623a8bae8f23) (w 0x2af23d9c4d311a1 0x60c55347b78c5e 0x1f1e23e89028f77 0x2a6a3e5ca8d11d1))))) (q (q (q (q (w 0x12fc46447cf8c5a 0x129c25983808fa7 0x1f760108ad08faf 0x1a823f1ca091641) (w 0x1a6c4ab46a1800a 0x1fae34e8b468fcf 0x1e62407ca5d0cdd 0xecc33a48c989c6)) (q (w 0x23461d889768767 0x28e2474c3230ae9 0x240e22d83590836 0x246e209847f0a91) (w 0x26fe291847b13ed 0x702508c5ff0875 0x5c4146404f809e 0x1d9209cc6450272))) (q (q (w 0x4320e0c11d0232 0x117a512c0190022 0x12b421c4a278646 0x262421c4a398702) (w 0x1b0c07c4a5d897e 0x6d253ec0050d46 0x142c4d74a9383fe 0x6040c2876e935f)) (q (w 0x2a9e5d4854c9537 0x2af6317852308e1 0x2b4620684e10a9d 0x11a2569c2ab0cc1) (w 0x27aa582c06100ca 0x1a02590c6330672 0xcba598c6410a1a 0x187c2284b398e4a)))) (q (q (q (w 0xe6c29c4b478c16 0x144c34b6f8a76 0x4d60028134930f 0x1f224f9c00513e5) (w 0x144ad47c9800a 0x1a8e00286a292b7 0x1a92007c005001d 0x144ac46a5800a)) (q (w 0x1abe00286ae92b3 0x1ab2353c0050d4d 0x1437b46ad800a 0x1be600286f88def) (w 0x1aaa379c0050de5 0x1437746ab800a 0x79e00281e68ddf 0x2b0a431c00510c5))) (q (q (w 0x144884ac3800a 0x2ae60028ab89223 0x1f12539c00514e5 0x1441e47c5800a) (w 0x20f61f48910800b 0x1cfa5b8c477111d 0x2e6e5f58b8b8e06 0x2f1a5d2c4970a59)) (q (w 0xc9c2bc4ba78592 0x29dc12689109753 0x2ede0588178975f 0x86610c820d0be1) (w 0x2a1a5e9c6a30d65 0x1ab435386f70d9a 0x2f7e2898686950f 0x181439885030d0d)))))) (q (q (q (q (q (w 0x5c00e876a8e63 0xe025f1c8990042 0xc741ac4be98d5e 0x63456b4beb87d2) (w 0x18dc090846a97db 0x16d42fb4bef885e 0xece1d883b297e3 0x19c433a864b09dd)) (q (w 0x24d630e893497e7 0x87610f821d02b1 0x87e08e8b050265 0x131a4e5c11f1395) (w 0x116a263c6f50e76 0x67a582c513063a 0x2fd61918325000a 0x2fde0f481f30575))) (q (q (w 0x29f25fcc47d1281 0x13ec3954bfb81b2 0x8ac2e54bfd8a02 0x130c07a89b697ff) (w 0x300e49386969803 0x2fa24e3c2a5138d 0x12d44a84c0585fa 0x3026241844a980f)) (q (w 0x28a2605c30f0212 0x1582514c5a70b5a 0x169c1c4855f12ee 0x28a44584c0d8b56) (w 0x304625a843a981f 0x169c31585971719 0x16542c14b8d8b56 0x160c03785809827)))) (q (q (q (w 0xcba60ac5ab0b52 0x1caa390c72b0e42 0x14ac56c4c17833a 0x27ba60cc393071e) (w 0x169c0ed835f035a 0x18c434749ef8b56 0x30762d485ad1837 0x21fa60fc52b0d2d)) (q (w 0x18b43474b8d971a 0x116c20e8b8c9843 0x16ac31a8580971b 0xd6c0d686ce9847) (w 0x1abc59c4c2583b6 0xa0418d89a69673 0x22c45b987aa934f 0x30a631a8582984f))) (q (q (w 0x30ae2b0877b0abd 0x30b62d585a703de 0x23aa617c6971169 0xb241704c3182fe) (w 0x207461ac2a71867 0x1a7c45888350482 0x10642f6869d116a 0x7d40f782590b4e)) (q (w 0x16a46114c378b52 0x30e623d888c9847 0x2072367c5a70d9d 0x2564357843d01de) (w 0xfbc52383e90702 0x11dc43f86cf06b2 0x75403c807d035a 0xce4437859303b2))))) (q (q (q (q (w 0x30ee18d88530b3a 0xd1c4b1848310fd 0x30ec18d838f111a 0x22644018241116a) (w 0x30540dc88ad186e 0x258e2d485ab0b06 0x1a5c61dc2bf12d5 0x16a42d6834708c6)) (q (w 0x118e41a8241071e 0x16ac5478b8d1119 0x2a3c44685050b52 0x16a460a896308c6) (w 0xc6c61b88990b56 0x254c45a44638c6a 0x20d461b88990482 0x14145c6834692c7))) (q (q (w 0x305418d838f08aa 0x3fc17a4b8d8c5a 0x30f60c98133020a 0xafc17882ad1161) (w 0x1eac0c682e505ce 0x764039811f187a 0x223419c886f0b26 0x160c60a81b9171a)) (q (w 0x308c23189630c5a 0x16a44568c371132 0x20d412085ab0fc2 0x7d40f782591006) (w 0x14fc33844638b2a 0x230c14b88b10cee 0x9042d385ad05c2 0x20724b1c4f9106a)))) (q (q (q (w 0x309a5c6c8b1054e 0x16b414b82a5054e 0x129421c4c158b4e 0x16b431788d49847) (w 0xa9c17048d58b52 0x30de0488370984f 0x36406e82731039 0x1f436786a7035a)) (q (w 0xfe41ae835900f2 0x143439587010e6a 0xd8c582845b14ba 0xc8c240887f083a) (w 0x18ec44c88530b3a 0x30e423188a30b1e 0x169c6124c399132 0x26062d38980984b))) (q (q (w 0x20d440e82a704e9 0xc643158560987f 0x30fc0d689810086 0x3094039813301d2) (w 0x9042d585a70712 0x21bc23188a30b1e 0xc6c4b98468984b 0x22b408f8199184a)) (q (w 0x27844464c25906a 0x30e431d8c25187f 0x17b434f88b110de 0x22642d485a70832) (w 0x96405b88ad106a 0x2de40181f503de 0x30964e584f913bd 0xbca61cc6af0e49))))))) (q (q (q (q (q (q (w 0xda404689ed15c6 0x99416a8280811b 0x18dc0fc81f50242 0x11e41b2883e9883) (w 0x1c444b6833b0e22 0x11e4046833b1882 0x106405b867b0fc2 0x22640fa81ef04b2)) (q (w 0x1a7c458863b187e 0x16a444c84190bda 0x7d40f782590b4e 0x255441a408d906a) (w 0x183c616408d811a 0x1f8623e8c36816f 0x30ea41fc1b103b5 0x14aa4aac8350482))) (q (q (w 0x25b61c9838f023e 0x1a5c4b680b70501 0x16a42d6852f12aa 0x2de04688b50c62) (w 0x10644b6c69d0bd9 0x27d261bc5a70b52 0x2dc44c49f58646 0x96404688b5186e)) (q (w 0x20a046c1f503de 0x255460e40b797a6 0x19725e9c08d0bd6 0x23261bc63d095a) (w 0xafc60d4c3b8bd6 0xa5c5148b8c9837 0x30fe41a824105c2 0x306e2d485ad1835)))) (q (q (q (w 0x21fc31582770c49 0x16b422d841b083a 0x18c434684f90b56 0x307419185a90b5a) (w 0x118c45188d5111a 0x310626d8b5684ef 0x2342cd827710dd 0x9de5e988991876)) (q (w 0x11ac30686711719 0xa5c31b85a70b5a 0xa043078962971b 0x226408f847b171a) (w 0x7e417082d512a6 0x9dc45a88350482 0x2340fa85eb0c6e 0xa5c1538a0e92c7))) (q (q (w 0x4ca507c5a70b5a 0x258a589c46d1626 0x9dc45a88350592 0x2e364ad81d492c7) (w 0xb8414b82a7181d 0x20d440e8241057e 0x30ca5e9c08d0bd6 0x904509887f182a)) (q (w 0x284e13b88b5106a 0x20745098bd30501 0x181c5078c329427 0x207412085eb1426) (w 0x9dc45a8835011a 0x19fc06c89fe9427 0x73403c857b0d4e 0x21bc17d832306b6))))) (q (q (q (q (w 0xb1c379859b0ace 0x6b40d881af0586 0x283c137827105c2 0x167440185eb103a) (w 0x90442985ab0b4e 0x118c451808d0b16 0x223413b88b5106a 0x284c307825b12c6)) (q (w 0x9de03181c8811b 0x183e0e4806f0ee1 0x183a4b1c06f1711 0x11dc231808d03ea) (w 0x6e428289f4941f 0x118c451858d011a 0x13e434e86169427 0x16b42bc85ff08b6))) (q (q (w 0x163404681b90b52 0x226423188a30646 0x21bc507888d1426 0x15e42fc89e0941f) (w 0x22d404681b90646 0x21bc2c68835141e 0x183a507c4631146 0x7d4507888d08ee)) (q (w 0xdaa307c08d08c6 0x96420b8277061a 0x183c0e4806f03de 0x283e231808d03ea) (w 0x283c23f89531131 0x283e30788350482 0x118c04682770e11 0x2b8a509c1f50c1e)))) (q (q (q (w 0x255434785eb0906 0x22d43188a131132 0x9642d485ad141e 0x183c0e4806f03de) (w 0x183e0fa8463011a 0xdc44aac06f0391 0x23413b84130b36 0x154a507c46303ea)) (q (w 0x4cc0a885630bd6 0x75420c81ad0332 0x19c18c880304b2 0xe240f7801100d6) (w 0x9dc0dc82410b4e 0x183c0fa8463011a 0x118c04681f50392 0x163c4014067941e))) (q (q (w 0x118c451806700d7 0x1634242886e80cf 0x54603384631146 0x1214446832310dd) (w 0x19fc61f427788f6 0x10744c0845b0bd6 0x9dc44683190af6 0x754008847b090a)) (q (w 0x19c0a888030392 0x6e4120838903ea 0x21fc23188a3011a 0x306c61f40678c1e) (w 0x226403388b50d3a 0xa9c46d88b480cf 0x20744588c1d096a 0x159c61f8627057e)))))) (q (q (q (q (q (w 0x17ac00881ad0632 0x7d440181c903aa 0x9042d585a70712 0x20d4033808d0372) (w 0x118c451886f0b1a 0x9ba008c60f10fe 0x21342fe86cf035a 0x22c425a82a70cc2)) (q (w 0x446068627103a 0x20d4033860f10fe 0x15e419589708023 0xe842fc863d0d42) (w 0x1984332802f01de 0x167415389b7109a 0x228c04681b910a6 0x20d4008834d08c6))) (q (q (w 0x19c307887f096a 0x2363138c2c80cf 0x166c40e80671162 0x118c451806b0022) (w 0x18ec32f4011915a 0x1ae1538ba680cf 0x54645e85ff11d1 0x9ba0e4c1ad0acd)) (q (w 0x171c34041f584ba 0x1aac3a742778a0e 0x118e4ad85788657 0x2ae22f5c57303ad) (w 0x29d41fc460f8d5a 0x1b3e1618aa88cff 0x152a4c0c15d0929 0x189c33b4415882a)))) (q (q (q (w 0x18f4245865c941f 0x18fc150865e9427 0x2aa601386a694eb 0x3062571c2fb1255) (w 0x14f25c4c8b50c62 0x189c2b34bd38966 0xb8a2d5c5ab0b4e 0xf241ac4c0d857e)) (q (w 0xb0c37b4c0f8786 0x288c41a4c19858e 0x30b620e8a5c983b 0x30ce02080430b55) (w 0x16541ae83231145 0x1064437878900fe 0x17bc2f983e70826 0x442d385a90d3e))) (q (q (w 0x16ae18c85aa9877 0x27ba61dcc3b1005 0x200c127807f0c4e 0x104c20c878910de) (w 0x16a434f85f307ce 0x22c441a80110b4e 0x307660e89ef9132 0x200c61fc24f05c1)) (q (w 0x152c20c82c90f12 0x30043d5819512e6 0x223423d8c2510fe 0x236c252863b183a) (w 0x20d444c881d054e 0xf2c1c049ef93de 0x2b642a085f2983b 0x442d385a90d3a))))) (q (q (q (q (w 0x27bc45a8631116a 0x58c5af45419132 0x16b417082e7057e 0x17ca5afc41d0b52) (w 0x93c3c4869d0832 0x309600885a70b52 0x5540a080e51681 0x1a5c3d5853f020e)) (q (w 0x306c0be817f10fe 0xb841738b5f057e 0x7e42d485ad184a 0xaf440182a70726) (w 0x7bc3188c3b1162 0x226440e883503f2 0x3962a089ef116a 0x394446869d11a9))) (q (q (w 0x39644c89ef116a 0x16a42c98b6510dd 0x226445680110b4e 0x4640180e50b16) (w 0x15da072c24f109d 0xf1448841f98bf2 0xa8c5378b6f0a7f 0x61c4d98687125e)) (q (w 0x2a2c1648ba712a6 0x22d428188530b3a 0xd722a0c81d0022 0x150441a459d80fe) (w 0x16b415f8c1e8a83 0x18c41c9838f0b52 0x44297854108aa 0xa9c34c88b0871f)))) (q (q (q (w 0x1a645c4439385c6 0x14bc2a0867b08aa 0xa9c5e345418022 0xe3c40e85411162) (w 0x421c7c011106a 0x2e9c0084541978e 0x22660df8ba89007 0x200e41a88031169)) (q (w 0x41c21384771681 0x12d425287ab10fe 0x1a64458895117da 0x16a42d688030d1e) (w 0xafc1c7888d0c6e 0x20d2401c8350022 0x1e222a0c8030a82 0x440be818f17f2))) (q (q (w 0x183420d8a5e8f13 0x2b02401c5a70b5a 0x1c4440185ab08fa 0x3a461980ff118e) (w 0x7be43f838903de 0x1e2429c84a5141d 0xe3c44685a70b5a 0x150415388b1052e)) (q (w 0x27ca1c4c81d0022 0x22d44518687125e 0xb641f786990b2a 0x19dc25285390a6a) (w 0x16b404686271452 0x4414b88530b4e 0xa9c45882990546 0xe22046c81d0a82)))))))) (q (q (q (q (q (q (q (w 0xa5c1c7888d03de 0xa943d582a71162 0x21bc40e8541182a 0xe3c446811f011a) (w 0xfb4488408d906a 0x11021c4c7bb03df 0x166c4a545418602 0xafc2858c2e8b4f)) (q (w 0x23427c85a90b5a 0xe3c44686370022 0x22d41c98ad88b53 0x23427c850b030e) (w 0x63c5bf40118022 0x20d42d48010811b 0xe3c4468637103a 0x271c301897a8023))) (q (q (w 0xe4e25a88da871f 0x30622d4c0f70d4d 0x2fea2d5c2e70552 0x1074462845b00b2) (w 0x30e457f45ad800e 0x1e2634d8a3c8e23 0x25c438c8c1917bd 0x18123d5c2eb0606)) (q (w 0x7962d281e504c2 0x98638d83031471 0x116c401c3cb15d5 0x1cfc264481d8a26) (w 0xdf426447038e06 0x214e57f845a906b 0x19820f2c5a303c9 0x1caa437c4ad0c7a)))) (q (q (q (w 0x2dbc29c83c1094e 0x21fe20e853b08b6 0x75c0ed82250385 0x13442708a58911b) (w 0x22b602d81d69147 0x1a02458c73b0991 0x2f3a45ac6770c72 0x24443a788c78c7e)) (q (w 0x197a46ac4ad0dea 0x7740e149ef8c7e 0x223454981b503b2 0x28a6376888c941f) (w 0x22c637a88d51161 0x1812463c29d118d 0x1b8450746478c8e 0x28e635286ad0dce))) (q (q (w 0x297e0eb8a9303b1 0x2a4e01483530d41 0x167c2d28b031065 0x2ae42d582e495b3) (w 0xa9413a45ab9516 0x2d7e2b9868695ff 0x13225b2c0210ed9 0xf2c488437f86fe)) (q (w 0x2e261768aeb1512 0x2d925d4c3291221 0x22325b2c017003a 0x1bbc1e786e70aea) (w 0x75c0ed82251222 0x1a1c2468c1c97bf 0x30563568c190d0a 0x2bac46182331711))))) (q (q (q (q (w 0x166420983689713 0xcbc2b786049837 0x30761be848d1662 0x16ac50781890105) (w 0x30744b884c90652 0x1c7437186b90e7a 0x1c6c38c87150dca 0x1a8418180dd0e26)) (q (w 0x116c02c839f000e 0x1c7624689e08dcb 0x1cac36c86e9141d 0xc8c38e873d8dea) (w 0x1c372831d06a6 0x1b9622d8059073e 0x70a38ec5b5143d 0x2d6250fc1d50ae6))) (q (q (w 0x4443504c1f8d36 0x1bb45074c25800e 0xd4c1918a0e985f 0xe0437686e312e2) (w 0xc42f587209867 0xf2c61983010052 0x30ba2f5c4ad15d6 0x1b660d0819f0db2)) (q (w 0x107446286e51015 0x70c60e8ba88dcb 0x1bbc37386f30de2 0x2a2c1248ab90e46) (w 0x76c0eb82251016 0xc18080290062 0x1641cf80070dca 0x17ac462841d08b6)))) (q (q (q (w 0x116c02c839f000e 0x30922f5c8c5083a 0x1cf2372c059073e 0x37436c8605091a) (w 0xd4c19186d99472 0x208a372c6e5063a 0x1bc640b8821183e 0x75c2b88a29033d)) (q (w 0x161e2cb8586833f 0x1c8e434889f112a 0x17ae2f584a50de1 0x12b4488829d1161) (w 0x22c614e89ee8e7b 0x1b9c3a488c70ddd 0x92439e8329111a 0xc40ed81d7044a))) (q (q (w 0x202c372839f0052 0x1b9602c839f083a 0x1d26180831d17d1 0x1c2f589e30dc9) (w 0x107422d843b087a 0x30522f5c81b118a 0x6f448846e58d5e 0x2ab437948c78652)) (q (w 0x2ab614386049453 0xc0418e83530db1 0x1641cf841d117a 0x76c12783f68db3) (w 0x1ccc01480311366 0xe7c00386f512e2 0xf044d94733894e 0xdb260ac7331753)))))) (q (q (q (q (q (w 0x22a404884170b2e 0x202a1b6c8750f1e 0x116c00386d9182a 0x1c8236cc8c5083a) (w 0x206c36c4c158796 0x107421d843d0bd6 0x1b660e385848bd7 0x3cc25784c117d1)) (q (w 0x9c01681da983b 0x22341648b5e983f 0x90c12486f30dd2 0x9c0168c1f03ae) (w 0x168c3024b5f80b2 0x5fc2d54c258b4a 0x30be12286f28b57 0x30ce0d782a304e9))) (q (q (w 0x9d40ed82d71345 0x30e6014803104e6 0xa8c0ea82310de5 0xb24170868704da) (w 0x3bc35386ad1572 0x1b9261dc00701ee 0x10f4619839f1872 0x2fec35685aa8dcb)) (q (w 0x36402c800716be 0x17ac40d880b1516 0x16ae462841d08b6 0x2d7e0d7820104e9) (w 0x1bca530c64314c1 0xe0261ccb5f14de 0x1a1c34283cb0c82 0x6bc54981da9887)))) (q (q (q (w 0x30e462182cd0de6 0x80c0ed4c3994c2 0x10f41cf8c38988b 0x16435786a70876) (w 0x1c462841d08b6 0x310a623ca891873 0x312612182d70df2 0x1a1c32083cb0e05)) (q (w 0x70c0ec4c4b8d0a 0x1ba418183530646 0xb1c60c86f30e32 0x2a2c4e38c491896) (w 0x23140888c469893 0x313614b8b4c988f 0x6c43728275105e 0x10ec2528c470006))) (q (q (w 0x107422d8059000e 0x2d32623ca89118a 0x6bc3798223056e 0x313e00884e30f7a) (w 0x1bcc13782cd1345 0x17ca628c707056a 0x1de420c869f0b6a 0x171450f82410496)) (q (w 0x31341374a1f83ba 0x314450f86810bfa 0x116c02c8a61189e 0x2a2432a88c5083a) (w 0x287e07a879909c6 0x287c626ca8b1875 0x1a9437386a71512 0x107422d805901de))))) (q (q (q (q (w 0x1c62380f7118a 0x1d245fa8be6943f 0x2f9e077841d05fa 0x311c50f8c4d105d) (w 0x116c02c85ab1512 0x28e250fc8c5083a 0x166c1b44a39805e 0x2232623c4850826)) (q (w 0x2da626c3530646 0x312441c4c4f8196 0xe7c462845b00b2 0x2a2420e843b087a) (w 0xa845c44c4984e2 0x97c1388c49095a 0x1c0d881af1872 0x10ec21e839f08b6))) (q (q (w 0x2e22624ca89083a 0x1b9441c84ad0562 0x9cc13a825f04ba 0x1640038a891892) (w 0x10f41cf88c508b6 0x22ba5c4c41d0876 0xad2624c5a115d6 0x15cc4638aeb095e)) (q (w 0x1aac3748705111a 0x9741128b5f0de6 0x9cc13a81d703b6 0x116c02c81b10052) (w 0x10ec21e839f118a 0x12b424a4c51883a 0x29740b683cb0e56 0x20e431d88c315d6)))) (q (q (q (w 0x1a9c6248a611876 0x1c02c80f701de 0x231420e845b1712 0x223250fca1f0b56) (w 0x75c37988c70dd2 0xf040b1853a918f 0x22f44b84b899886 0xa0c3424c3b917e)) (q (w 0x8c43434c498c86 0x29bc15a81d91832 0x1c9c488870b06a6 0x129c54487d70e42) (w 0x314e62484b50966 0xf2c18e87ab090d 0x9c461d8c4918a6 0x6c40d78c3904be))) (q (q (w 0x231422d8059000e 0x12cc253843d12f6 0x2a2420e843b096a 0x1b946288c38890f) (w 0x10ec243827304be 0x116c02c8a89000e 0x1f5a243c8c5083a 0x1b9654484b31712)) (q (w 0x1eae0b183991885 0x1b9421c85390a6a 0x2a240038487000a 0x231420e845b00b2) (w 0x267a243ca1f0b56 0x14ca2d5c2fb0b6a 0x287e2ca85cf0ab2 0xb825c4cc4d0d41))))))) (q (q (q (q (q (q (w 0x1bcc55c8c39858a 0x1234302825d04ce 0x1a8419187490336 0x10740d886a70d5a) (w 0x312602c839f000e 0x1eec62680b703b5 0x1ab437986e71572 0x16400386a70d4a)) (q (w 0xdf42478bb698a3 0xb5c16e88c70d82 0x76c1128ab9049e 0x974628802903ae) (w 0x30cc624827304ea 0xdf602c839f000e 0x12b454685ab1071 0x6b40d886a10e92))) (q (q (w 0x16ae1cf84a5000e 0xe7c35286e71711 0x116c02c843b087a 0xad2360c8c5083a) (w 0x231c38284af095a 0x76c5af82250d56 0x974360802903ae 0xdf42d5827304ea)) (q (w 0x10ec21e839f000e 0x231420e845b00b2 0x1c5c18e83028b57 0x132439d873f0dea) (w 0xc8c60b46c1873e 0xca40d04705863a 0x1c1418189710e26 0xe7c36086590c0a)))) (q (q (q (w 0x20c1fa80ca8d83 0x1c9c323473b83b2 0x16aa323c31d0e0a 0x22ba2d5c8c50222) (w 0x1a745ac8a63054e 0x16ac44b88b31066 0x10742f5843b094a 0x60c16f45ab890e)) (q (w 0x1bcc0ec82c5016e 0x1c35686a71572 0x1cfc160828c8e7f 0x18145fa819b0ae2) (w 0x1ab420e848d091e 0x6bc07b800701de 0x1cfa5c4c26d04d6 0x2a9a39fc00712b6))) (q (q (w 0x1ec452d88ff032a 0x2d5c5ac864b113e 0x31260ca890891ff 0x181414c848d0e8d) (w 0xdec1bf4c5384de 0x443de892686ff 0x12fc256872a98ab 0x30be1258c2e98af)) (q (w 0x1e7a477c62711dd 0x158a62cc86909c6 0x1cfa62dc5b50b36 0x9741348ab90416) (w 0x20ba62ec0070d5a 0x6445db48c99192 0x89405b81d698bf 0x1c35386f3185e))))) (q (q (q (q (w 0x7d615081f498c3 0x1bca631c0b71119 0x762632c2c1058a 0x5e4056822f016e) (w 0xb7c14d81450de6 0x1c3538c6502fe 0xc8c1a98a38828b 0xe6c0e8835e9473)) (q (w 0x2e2463284c905c2 0x1d0407a81af04da 0x319e21b8007000a 0x75417082c50385) (w 0x31a612e82691572 0x1420e8c6718a6 0xdfc5fa8323000e 0x3d400380050e82))) (q (q (w 0x17340fc828c98a7 0x2ae40ad8b3918cf 0xb8c1ba81cb0486 0x2e2463284c905c2) (w 0x1a9c0d7826b04da 0x1d8406c80f70d5a 0x1c002874106fe 0x20d25c4c0f500b2)) (q (w 0x9a4173483586ea 0x2dc2b881830c0a 0x31ae00381db03aa 0x319414c825d0519) (w 0x123c63582491572 0x1c35686a7091a 0xa6455c8b8c98d7 0xe9462e826f0546)))) (q (q (q (w 0x1ab463584c9074e 0x1c41a8b3906fe 0x3d420e8c531712 0x143a086ad0d4e) (w 0x16407b86a50dce 0x2ae21bfc00701b2 0x31942d982e113de 0x9ba4f7c65514c6)) (q (w 0xca44f781af18d2 0x21bc25f8a630702 0x1a9c1bf8655054e 0x1b9c00287570d5a) (w 0x36402c80f70d4a 0x2ae4170437f800e 0x18143a48c650c8a 0x6bc135826d184a))) (q (q (w 0x10745fa82fd189a 0x1a9437386ad0d4e 0x56c63349ef81ee 0xb8417181e10396) (w 0x9ac1368c650e7e 0x1c06c86a7035e 0xa8c14c8c508e7f 0x2ce439f8c5d04de)) (q (w 0xdd41bd83a10746 0x36407b89ef0d42 0x16400380050ec2 0xdee20e837f0872) (w 0xe6c1af807f18bd 0xa2c26481e10512 0xdfe3a0848d0e8e 0x1cfe116822f02f1)))))) (q (q (q (q (w 0x754114822702f1 0xb3c5db49ef8e7e 0x123c09d4b8993de 0x223403f81911712) (w 0xdfc302825d04d6 0xc741918bf518ae 0x1c34002841d08b6 0x1a9c36a86cd0d7e)) (q (w 0x1c07b86a50dce 0xdfe21b80f51066 0x2b439d81630469 0x1a9435a81d9016e) (w 0x6440bc4b8d800e 0x8a66178229044e 0x26436a86f3171a 0x2e3600386a70d7a))) (q (q (w 0x7441fa80c704a5 0x4e414681630e76 0x15c42b78b8d03c2 0x264246848f0c0a) (w 0x1a9c37e86bd0992 0x20d459c86a50d6a 0x32a09cc00700b2 0x2dc056823502c6)) (q (w 0x8a4056c00703b2 0x1bcc09d86050ade 0x1b54366874712b6 0x8d600380590d4e) (w 0x5ac0ad8c4f03b1 0x1c302828d0ae2 0x58406443f580b2 0x33405840c98322)))) (q (q (q (w 0x15dc0e680c902f2 0x1afc1fa85f90516 0x16459c86a70daa 0x762058c1e1000e) (w 0x32c30280b70ae2 0x2c40b181710512 0x1c02c8b390b9a 0x17342bb40b183c2)) (q (w 0x56c14640cd83c2 0x5ac146415b82c6 0x94c0ad80c702e2 0x72c0e880cd0bf2) (w 0x2c611a81e10162 0x4e41bc83a70736 0x1ce40d7826b04da 0x2ce435386fd0ec2))) (w 0x1c02c8741106a 0x31840ea40cd81b2 0x9cc00712b6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(5,10884011393588319059984),(6,9445746396616023679136),(7,1805979735667294212),(8,235),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(39,1324083581899038729),(51,69827377856572),(53,572025878662881333),(54,9076798002144061571207),(70,436884902143926289),(75,140203236450505),(77,936835043887792261),(81,544759511306622050728527675525),(86,10048983504302602595388105365275345404188583575556),(88,228478982918913689016963212660820754204792839160860789928927481327132179060441462807857206658617432965124),(91,21763099804354644795244548),(94,4685909891720273322016),(96,981901280825409620),(100,47854155157668672854708496415397609480),(102,11264074708138172620489272100862572718967136856782949660362023759631261700),(114,2398315442904628437009),(133,8117540287063193264261),(150,9335065929974743187652),(154,262466865186185465618499870747),(155,17047216301),(156,144297005627689582487645614026992335765508),(158,8080475631340185878675),(162,9683608114025689758213178160007292831768263049220),(166,74357719601440902302261449),(168,4058752127208505663561),(183,8781713156154913759408),(205,27112816739),(206,26643054691),(207,31435724085085068981239814),(208,26106183779),(209,8302007727800892760212),(217,1315075283132653572),(218,1315079681447600132),(219,11544076420),(224,1144032512986611838),(225,1324114368627269638),(228,1099008066618687525),(241,69824827367446),(242,1801498680323637266),(243,1806001728584532012),(247,17614238560735380151424580822902341649),(250,68723436593188),(252,554003234286264358),(265,1153052362061512877),(268,1071984268623061157),(270,8744747577974843482260),(271,8191327264454791561351),(276,4415939572209974591358140240676619981156483098),(287,13825794191),(304,67793163348700147004681933274860765188),(315,572024229798355023),(316,69823657410009289765077124),(347,9335106447525364908189),(372,80273342496835),(376,140204712976574),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(380,124804368744580),(385,1459208065542299652),(386,1459212463857246212),(396,954875284611965060),(405,1643872141999194156),(407,12027736546106405347334),(408,12027736550504854511622),(416,69823350874141),(419,963883583378350214),(420,1035941177416278150),(421,1035945575865442438),(433,47834460635158),(435,1144037465621381325),(438,76774095338956944619143184),(443,591805464962424588981524570308),(445,171519594839424938701577965736615701831701),(446,79328117670127037874231218738790359093563732961427474),(447,94293894458697591081596854642618865921395939290005510),(448,15053020595190753755202),(450,923326993851793540),(452,17614238560735380151424584671998345233),(453,932334193106534532),(455,436895897461628957),(456,986377388634980484),(457,572025878663045180),(458,119860593524899),(471,77380587521266241387331744),(473,1153060606586691772),(488,38387453479846891496267846),(489,120960709206217),(522,68010268698602296885641361),(538,14295834771),(543,1099005867595432068),(549,990910679573102740),(553,77380587570808037050065044),(561,144297005627753958997277645950011090026500),(564,999917878962077846),(567,1013428127551529110),(579,4685941420766358315049),(584,52232909922324),(593,1139534415481462938),(611,2150173130585465956269840052797468),(632,1135030266232471708),(635,213312571277356),(638,122408425186410819356295234),(665,9408911461862038323398),(671,2251609936497483573855380341899308),(672,414377899861377029),(683,127008023060627),(685,73753072152125359902728340),(689,129757942939812),(692,1071984270166614182),(707,1148544912062988454),(718,3837283095438648746001),(723,124259109773476),(724,119989023840511190087385094),(725,31435613508228710209495060),(726,28412966877247168575610884),(728,200119438647372),(729,200118431744044),(741,1648378493358686254),(742,1648386740299874350),(745,1108013067185963183),(750,1144045712428351662),(757,31435539689726116253474836),(762,9445881511203122577584),(775,2150098845719447346883892655210500),(779,1153061709118554334),(803,1405115745175518619835444670487900477511385138),(808,1148555905367113890),(809,9076897086833690337467),(826,1153060608667254972),(828,9408812373322977894598),(830,2398355985747239239697),(831,262472305868950137102397882384),(841,1153061708313116862),(842,108313439240333),(848,22972247214609227875139588),(849,1751936540138848260),(850,1769950938648330244),(851,1787965337157812228),(852,414377898519330836),(853,1751958533056086060),(854,1823994134176776196),(855,1842008532686258180),(856,9224471042172615540923),(859,17114833116),(860,3350793),(861,8560262140434176311432),(864,9683518909686757377324573588285359282066722881540),(867,3318037),(868,130857454854319),(869,3252503),(871,69826370871355),(872,3318043),(873,3350811),(875,3350817),(876,9076843046387410583687),(877,3219749),(878,3252517),(879,3285285),(881,3350821),(882,8275537584379779551982417139482647),(884,3252519),(886,3350823),(887,1769972931565568044),(888,990861195576344628),(889,1783483730447679532),(890,14352044320389790793794),(891,1819512527466643500),(892,1842030525603495980),(895,3350833),(896,14499618272979467206722),(897,2515281263158786803703400460992540),(898,262473212563341868572330221634),(900,123709353959560),(901,3350845),(904,252564251418715710793019604996),(906,3252549),(907,3285317),(908,3318085),(910,1153060606788051120),(912,2150187984958800258232302042628102),(913,67707151556739236987928648),(915,14942340130748496445506),(916,127008694149255),(917,14610298737421724516418),(918,1148541614803321039),(919,1013430876733325513),(920,544472392338743929706584993514618278592562),(921,144297005506047127113610569327941136162857),(923,3318097),(926,1393940870584360848240004479268689999810625564),(927,423364206113587226),(929,80273342496875),(931,15053110685878018850874),(932,144294679154210597108698960016868626284550),(933,80273342496808),(934,900800198816596040),(936,954843394345042004),(940,274854729019115366590001463342),(942,80273342496832),(945,1134987379439861884),(946,1143994578694602878),(947,963850593599782998),(948,1035908187637710950),(949,1008886589873487968),(950,80273342496820),(952,972895731307823239),(953,657604719426961424),(957,13221855397),(958,65289853454939626171441202),(964,9408979023552627589310),(968,15101141125),(973,5132053815798301307210009802981533),(974,118211795869897),(981,67793203913522074354191896891502108695),(985,140754468692181),(987,9408879931166014644374),(989,4362461201),(991,562985691710226461),(992,1134992872366907445),(994,2150098844208105591415719610859524),(995,1053966022292873351),(996,2150098844208105591415721020260358),(997,990861195576246336),(999,1148555359436914878),(1001,68725181653069),(1003,123314344747336099095494722),(1005,1108004270019068102),(1006,8634058124478226407589),(1008,8560257638483816398993),(1009,126457259958377),(1011,9408979023553500029150),(1013,9408852909568585629841),(1018,972894631460675720),(1025,572025878461669447),(1031,633901773896676370955582980116),(1038,572025877991931983),(1043,119860593524856),(1050,12839492374438441771036),(1054,17614238560735380151456110419145769004),(1055,3837161484502867968005),(1057,108312768209028),(1059,1153052362061652173),(1061,9408893443614701092999),(1062,563003285440069692),(1063,292763116058705949),(1064,53330676514864),(1065,807167736690847856388574085126),(1066,382851052867067933),(1067,571992890360987677),(1069,80273342496888),(1070,77380661434355422365843618),(1071,1035937871297044532),(1073,119989355976491107170304004),(1079,68725584339004),(1087,980480551227332701892322541600),(1094,88859885123832280323784710),(1100,3837386691974174941191),(1105,1013431426018943040),(1110,3837242545447534395399),(1112,68726725025851),(1114,626471413061253009550160543838),(1118,463922444504809545),(1119,463924093772251215),(1120,626473226449950868908974514229),(1121,69827377741886),(1122,51682885672982),(1123,79328117625517378872391409611159713054468502150250502),(1124,1139532208202579996),(1125,69825297276990),(1126,139648111247486),(1127,1153061708313116883),(1128,995412079304810661),(1129,66498963579883003948712076),(1130,20771337599839837449968851084997148716),(1131,50583374045204),(1132,9408839395470833500310),(1133,69827377725500),(1134,15905816628),(1135,130306355986516),(1136,9445872512251077689564),(1137,119305065365576),(1138,119305065463880),(1139,9445723826934866673704),(1140,4058752127208774099017),(1141,69823350833184),(1142,119303454752808),(1143,1153061709319733436),(1144,119303454752840),(1145,119303454769224),(1146,1139544861714432196),(1147,119302649348160),(1148,1040449725517078678),(1149,572017632124526614),(1150,7933005284632488460420),(1151,633901772789691522075513651228),(1152,9445881522748867313852),(1153,40545916528959928319303275651009159238),(1154,9445881522749001441487),(1155,8117540287063462060180),(1156,1153045214430568608),(1157,140754468700348),(1158,139104663568468),(1159,139104663273524),(1160,262470492037476332793191841836),(1161,9408915966558156980386),(1162,9076901584935490994326),(1163,81919253839900),(1164,9335025395928627650708),(1165,9445746397716005167305),(1166,1153060607593439420),(1167,1153060607593390268),(1168,1153060606586618013),(1169,119305065381960),(1170,1071984270166769830),(1171,1148546560659128482),(1172,88521222914112),(1173,47834460618772),(1174,8302007697010540576904),(1175,69825498669118),(1176,77380587521269540660576461),(1177,46733808001044),(1178,1153060608667254963),(1179,1139538264241840292),(1180,563017030140600349),(1181,74357940935342691024781490),(1182,7969952819276588228756),(1183,972894631594893460),(1184,7969898751338625532049),(1185,1099005867595538637),(1186,1071984268421759057),(1187,9335151498367663227085),(1188,45633759518740),(1189,1044959372659728548),(1190,572010484829143110),(1191,53332153090118),(1192,53332622934081),(1193,69825498456112),(1194,126457193283751),(1195,9445881522749001547998),(1196,262468981064678267941168398340),(1197,2150190453584585897409895756611588),(1198,9002970490152766119957),(1199,69827377741889),(1200,1067421839351357493),(1201,9076770979996205637767),(1202,69825498578976),(1203,9335151507164628623556),(1204,1139538264241578148),(1205,53330676531248),(1206,9408911464061128679632),(1207,436900846605959197),(1208,262470492037476336092465086468),(1209,122604070346817),(1210,69827377856604),(1211,954875284611965093),(1212,414377900465627165),(1213,436895898602479645),(1214,562985691106377760),(1215,114905475416096),(1216,36875705900513246224834593),(1217,127556503052325),(1218,69825498677280),(1219,314473646127153998484904353836),(1220,563017029805252677),(1221,32947139699609123953328172),(1222,648571678091714612),(1223,67623992074260),(1224,563009333223923732),(1225,68725651431484),(1226,563000536661000252),(1227,1139544861714432164),(1228,382843355278901268),(1229,66497856775238581375606917),(1230,5192923331761572821935160869372066),(1231,9445872506202152796324),(1232,108307600261140),(1233,69825297104947),(1234,436895898602676292),(1235,74356280566222827522080855),(1236,563003286044188704),(1237,9445881522749001547966),(1238,69823350931488),(1239,139652338819167),(1240,62870636653085369849487502),(1241,53332153073729),(1242,68725651243059),(1243,563000534983155732),(1244,572025878662783005),(1245,7674624745369370738828),(1246,14942340133497879494722),(1247,1153061707440644241),(1248,1144031959606616104),(1249,7674566190327676371077),(1250,1139529467276443805),(1251,382841706011574301),(1252,53332622934045),(1253,122060287959253),(1254,53332488675393),(1255,138551150084251),(1256,292766963879641105),(1257,67626274054214),(1258,563003285574426656),(1259,563003285574426689),(1260,90713736257556),(1261,68010194893611054185111712),(1262,9002984003701568995476),(1263,69827176415297),(1264,69827176357953),(1265,562997787881611284),(1266,562997787881807901),(1267,4058752127208035762198),(1268,562996688168853533),(1269,9076811514592278274246),(1270,118761685827731),(1271,31435539509557940829028378),(1272,66497856833789775383339156),(1273,314470321470415540720478142508),(1274,3837386689776091471910),(1275,1153045214564909201),(1276,77380587521266241387438240),(1277,9445746397715736682656),(1278,9445746394417134690464),(1279,463922444504735766),(1280,1139534415213011092),(1281,8707854109071897624645),(1282,9076811516241478590614),(1283,9076843046387409870919),(1284,1035937873579024425),(1285,85770296107069),(1286,140754468946108),(1287,5963751411892368446702149406081028),(1288,54432000286740),(1289,68726725271643),(1290,8781690634858913120422),(1291,9408911461862038323366),(1292,11074117764),(1293,127008023036070),(1294,3837283095438514528273),(1295,17114652870),(1296,9408852906269715611798),(1297,69827377684545),(1298,116558702747783),(1299,463918595878494230),(1300,32040297616812779986280454),(1301,1108016365787996358),(1302,69827377872958),(1303,77380661402821425928437922),(1304,1130537662727880868),(1305,69824827506758),(1306,10134519848),(1307,10134519860),(1308,141571921474356271169437723320386089795590),(1309,382843355748802580),(1310,9445881522749001416894),(1311,752191854459879465),(1312,9261373529272213880982),(1313,53332488708128),(1314,1148538315999994054),(1315,53332421550148),(1316,572010485097168925),(1317,572010485097603104),(1318,9445881522747390746814),(1319,53332421550112),(1320,9408843898520101027960),(1321,887303695062114436),(1322,122604070322238),(1323,65289669037080275546341511),(1324,119860593524800),(1325,1144034165945630846),(1326,563017029335531597),(1327,88255421988844984502124548),(1328,8523595835),(1329,16912310332),(1330,9003002018649834405909),(1331,8389484636),(1332,68725651243067),(1333,69827176046639),(1334,6174711875),(1335,69825296998447),(1336,91883048187080092137390096),(1337,32038895664264827462058000),(1338,68726724976693),(1339,262470492148165809933201719312),(1340,1148557009711120606),(1341,1148557008100319422),(1342,19949194611137382822494212),(1343,68725651152941),(1344,14942227534160608165904),(1345,68725651284027),(1346,3837386691975785865248),(1347,9683496604854182252543147880195922846789358632964),(1348,8523702366),(1349,69825297129531),(1350,141295700901952),(1351,8781695141208057897161),(1352,1148544913740849353),(1353,22972210321121080456060934),(1354,572025876515348512),(1355,108312969494662),(1356,68723839295520),(1357,85771571437601),(1358,122604070346814),(1359,563017029805056045),(1360,9408947493956987895931),(1361,1783486482179801134),(1362,9445804952206936744081),(1363,9445746396616225054880),(1364,14647012043646870560774),(1365,5111771402567281864138860839272596),(1366,441397847553171506),(1367,9445881522748866920621),(1368,1148557009576755388),(1369,1107989973883478039),(1370,579421832775745762476176982148),(1371,1837529677708247086),(1372,14905446628855839596585),(1373,981902380337037398),(1374,9408852905719624155286),(1375,9408947493957323702462),(1376,972895731106521223),(1377,21103644601263457654040081686669410348),(1378,50583642480708),(1379,1139532215585316984),(1380,53332622778385),(1381,113261375807631),(1382,119860794826872),(1383,3837138965954975301639),(1384,9445746397714998100125),(1385,563017029805154349),(1386,77078245480477032680317118),(1387,563003286043754525),(1388,8389484597),(1389,74357461274957479163379847),(1390,70125667467949770584162437),(1391,8523395679932774949014),(1392,42041825443638678169279933591151755396),(1393,108307734503444),(1394,8560262142083443769477),(1395,999917878962102407),(1396,123709958054086),(1397,69827377872990),(1398,66498484090639526938181777),(1399,1153061709319676109),(1400,3837359659931050475552),(1401,563000534513369133),(1402,4021732521227411881988),(1403,269898736994379865885369737277),(1404,468430992672694351),(1405,16912982191),(1406,53331683303456),(1407,292763115253374996),(1408,42374132388109497791028127430919815206),(1409,563017030878896181),(1410,572004986935435337),(1411,140204713132220),(1412,515044718053547161499015979150),(1413,4685909891720541642781),(1414,572010484829167638),(1415,9335178535360133865692),(1416,122601385640006),(1417,40878426359450087458638502489129926804),(1418,4990042282926429514369593045598345),(1419,1153049061915992240),(1420,1108007568621101266),(1421,1153060607593250989),(1422,7785431311700773118084),(1423,1035950523265114246),(1424,8523409192380991725769),(1425,135805256892580),(1426,53332488675408),(1427,1099008067021627556),(1428,9076770979996407218326),(1429,1153052362329686097),(1430,9445872506202488479932),(1431,9445795942809799827632),(1432,69826371084375),(1433,563003285842878496),(1434,563000535318634528),(1435,9445746397715736633504),(1436,252563344724350999821138575364),(1437,1022430378534166662),(1438,68725986992195),(1439,35738289143837),(1440,990910679573217428),(1441,9445746397716005183689),(1442,68723839320093),(1443,1022438075987951764),(1444,9408884439714182586569),(1445,1153061709118496990),(1446,139103322210492),(1447,140202833797318),(1448,127557510398084),(1449,8560302678878136598664),(1450,140754468946013),(1451,140754468946140),(1452,140754603188444),(1453,1153061707440578750),(1454,103912372183072),(1455,238717721305751572),(1456,972891882211819653),(1457,53332488675360),(1458,1053962173398220852),(1459,53332622876701),(1460,8523368657784919343254),(1461,69825498677277),(1462,65289853477479070691205180),(1463,53332622811168),(1464,119311306784854),(1465,9335178530960543547549),(1466,1787953244006555652),(1467,66498889919009148548333701),(1468,9076770979996205965462),(1469,1139548709065031835),(1470,9002984002601856114836),(1471,292768063391268881),(1472,1076417492459208774),(1473,8302007727800557535380),(1474,999917878962151559),(1475,633901772494525641536488841348),(1476,237980514828886769109075342118339741038844775946649606),(1477,12876304794493026664514),(1479,292763116192899092),(1480,139102651064477),(1481,70125667499474967975755911),(1482,968378385436033174),(1483,1130525566757953671),(1484,118211795820692),(1485,20605184100368234344513846969725632540),(1486,77380661308244735987212496),(1487,9003002018649833898131),(1488,9445804952206936891567),(1489,1013428677844263047),(1490,1144037465621504206),(1491,69825498456124),(1492,436896997912928321),(1493,1099008067021463748),(1494,9335178535360133824573),(1495,144294679032498808326202026140991415001134),(1496,9076798003793396162695),(1497,4021858626415561875526),(1498,562985691106394148),(1500,7563957791726800871560),(1501,9003074085041173340361),(1502,572025879535558743),(1503,436884902144081949),(1504,65289927291497307614773383),(1505,1107983376009314367),(1506,7969898751338625532039),(1507,53330676531260),(1508,9076798003793396162710),(1509,69823350833169),(1510,563003285574426644),(1511,13429792702689284948012),(1512,990910679573217476),(1513,436895898468458528),(1514,436899746289025041),(1515,3579091739247060246597),(1516,117112082866324),(1517,4990047236500344315685013342699654),(1518,990909030104334484),(1519,79328117714731251028505786785693058710411083075616774),(1520,139104999973084),(1521,1008926177124515936),(1522,572010485164728352),(1523,1416241614287347687134003805873288013120970758),(1524,262470492037476332790507159556),(1525,3837359664329499680836),(1526,563003286044024861),(1527,122060287959187),(1528,1153060608398721200),(1529,5192923329947888899567644306800796),(1530,245138425051357206955090681877),(1531,12685009052),(1532,7933005263191206428817),(1533,19949194611138482535448580),(1534,119687567288493311217205314),(1535,1648378493358686257),(1536,562996686692458525),(1537,631424986976139924156146090146),(1538,17614096571487847391846150224063021060),(1539,563003286044188737),(1540,990909029500354708),(1541,120960574890117),(1542,105007723020320),(1543,468426593351049284),(1544,563003285440184340),(1545,1108016365720846502),(1546,2251609940124593074095894045409286),(1547,32040297801484556246286402),(1548,14905541226988472623148),(1549,8523409190730717511876),(1550,2150165700526935801809428260470790),(1551,468400752277233669),(1552,9445881521099197178046),(1553,121501739794500),(1554,7181320242),(1555,562985691710398512),(1556,1071984270166999206),(1557,1099008067021586604),(1558,563017029469773901),(1559,14610298719827592028177),(1560,69823350833181),(1561,292763115857453076),(1562,572025876515299376),(1563,68726725238869),(1564,35738154827823),(1565,144296839352550130785973196816472651350020),(1566,534850247008262334054359171206),(1567,292768064666411025),(1568,1153060609606820053),(1569,1010197459362776192571587182654),(1570,4021858607171692167176),(1571,123708548628676),(1572,1153045214430568605),(1573,172884047579944536523232365190066219761692),(1574,5963285941298592584784126486544390),(1578,140200551743552),(1579,119688268305299409180672066),(1580,9335047906772287815708),(1581,139101711401124),(1584,144297004998900219733260746104014727331844),(1585,400189345531952899826192584628656995876868),(1586,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506578,get4 s2506578 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506578 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fc0adc5b10415 0x5e405c815a817f 0x1c0ed80b7017e 0x30bc0c88b888173) (w 0x77416780b9017f 0x1c3412e82690272 0x20cc35386d50d7e 0x5e205cc0071672)) (q (w 0x30c05d8c2f0506 0x67c2b880b703aa 0x123c05c826f0c0a 0x20cc35384c9091a) (w 0x2e600388351672 0x4ec09c80bf0415 0x1afc386825d04d2 0x1c35386d50d9a))) (q (q (w 0x15c40ea40bf9066 0xad43a382010c0a 0x30c05d817882b7 0x67c2b880b703aa) (w 0xa1c14182850c0a 0x2fc137815b0177 0x2e41bc83a7074a 0x1d0441a8b39019a)) (q (w 0x36435387070eae 0x2e6419800700b2 0x734061c0c90e7d 0x1c35386d5015a) (w 0x89c0c88a86815b 0x4ec37980ad185e 0x9ac04c86050c7e 0x1b5436686bd035e)))) (q (q (q (w 0x2b600380d90d4e 0x5f434e89091051 0x6e40e1873f0e46 0xc6c09d8c2f03aa) (w 0x20ec41986a70d9a 0x1a94373888d016e 0x231420e845b00b2 0x66c05681f5000e)) (q (w 0x315c1e083cb0652 0xdfc05c84bf095a 0x1ab43538005094a 0x16400380d901ee) (w 0x107422d837b1066 0x762056c0f5118a 0x191437982290186 0x9ac04c86050926))) (q (q (w 0xbf46268749035e 0x10741a9834f17ea 0x1a9c36a86bd01ea 0x16407b86a50dce) (w 0x2c204cc00701b2 0x6bc135826d0cca 0x2ce435386fd0ec2 0x2c606c800700b2)) (q (w 0x1c1c09c82b102b5 0x9bc05d80070d4e 0xe8c59c80b1017e 0xdd41bc83990742) (w 0x2b421c80990d42 0x36402c80f7000a 0x116c1bd8833000e 0x121c07a88c5083a))))) (q (q (q (q (w 0xe6c00540998b56 0x307c1af888d049e 0x30742d68027005a 0xc8c51c84391036) (w 0x2e003841d063a 0x319455c829b05c5 0x1c35686a7028a 0xaa417340ad82fe)) (q (w 0x79405680b18492 0x1c2d6800f02fe 0x107422d805901b2 0x6644a040ad918a) (w 0x205c4088777090a 0x2c0568c1f049e 0x16ac06c810f01d2 0x231420e845b00b2))) (q (q (w 0x1bb40e1400b8132 0x2b618e83230702 0x2e00580991015 0x10ec21e839f0d41) (w 0x2e61d086648133 0x22ba05dc34f1365 0x1f5c05fc8b30d6e 0x129405d843d000a)) (q (w 0xc7402c8007083a 0x30e5eb84388177 0x9c205dc41d0176 0x1d2412f8647155a) (w 0x10f4064c41d0e0a 0x129c25987d7000a 0x20cc061831d083a 0x116c02c80070176)))) (q (q (q (w 0x30a05dc41d118a 0x107422d80bb096a 0xb640d087308177 0x14ec38987170532) (w 0xf041e5830304e2 0x1ccc001825f117e 0x231420e845b06fa 0x2fc21b84b3094e)) (q (w 0x20fa061c4a50176 0x66a066c6a11526 0xa1c61286051876 0x1c640d7870b056a) (w 0xc0c13882730e36 0x231a0a2c00304be 0x75c12e82251066 0x3340d88b5f04e6))) (q (q (w 0x30c0a286a11526 0x1644bd8007086e 0x2ec462841d08b6 0x21fa061c4b3094e) (w 0x36407b86a7030e 0x107422d8059000e 0x10f425288c5017e 0x70a05fc41d0186)) (q (w 0x9ac09d81d513de 0xa240bc40cd84ba 0x33430287470516 0x9ac0f08730819b) (w 0x2dc0ec81db0386 0x3c0668163030a 0x1a9437386a70d9a 0xf340cd800701b2)))))) (q (q (q (q (q (w 0x36435688bf0796 0x3e003845b00b2 0x9741358c2f18c5 0x1c35286e70d4e) (w 0x5e40c28252816f 0xa2c14481df03c2 0x1bf405b86050e8e 0x364356819b0d4e)) (q (w 0x22fc1e6800f000e 0x1405f88330fae 0x129c061843d01ee 0x116c02c897b000e) (w 0x3e05d88c5083a 0x3dc35083990a69 0x3c21d843901b2 0x107422d8059000e))) (q (q (w 0x121c00580bb118a 0xf041cc8260801f 0x299c29a80f7000a 0x3c25a843b0872) (w 0x231422d80590176 0x2c2438007083a 0x208c35b8820801f 0x12d42528487016f)) (q (w 0x14da05dc00f0016 0x28e435081810732 0x16401780d9000e 0x10e422d802f0b5a) (w 0x17ac005841d118a 0x1ada005c0bb001e 0xf9c2ce400f894a 0x24242a7878d10e6)))) (q (q (q (w 0x19f205dc69d0fd6 0x6643e0878d02e6 0x227405d817d032a 0x129427c8459001e) (w 0x21cc19280c88177 0x3c457889d188e 0x1c05d845f0636 0xbec21d839f0922)) (q (w 0x2ee282841d087a 0x2fe14b89d9133d 0x30e2da8b4d0d3e 0x2fe2da80bf1215) (w 0x22ec0618505113d 0x10f425282fb0176 0x1ea205dc41d0876 0x316a064c89709c6))) (q (q (w 0xbf41378c59035a 0x1ab455c838104ba 0x5cc08982df0d5e 0xbec07780f702ca) (w 0x143c28a80f50192 0xbf41928748819b 0x255c1478912828b 0x69410a8613145e)) (q (w 0x189c2cd8c5b0abe 0x443248a0d0b6a 0x3340a2845e82b7 0x324077841d0a1e) (w 0xa5c0ad8c5901ea 0x192427c8007141a 0x1a645ac80f505f6 0x107400784390a0a))))) (q (q (q (q (w 0x117c08980048193 0x107417e81450702 0x121459b40cd81de 0x145428780cc82c3) (w 0x1e341f38a1c819b 0x10e425287eb0a9e 0x6540b08873019a 0x22bc27c841d0d3a)) (q (w 0x22720b5c0f50f5e 0x1c064816b0a0a 0x296a064c00b0176 0x153c58784010c96) (w 0x138c34f819515a2 0x5c44d7889e82e3 0x22ec3d886270b6a 0x115405d80f50192))) (q (q (w 0x312205dc00b09f2 0x14445640c989c6 0x140b8c11308be 0x107428a850f0702) (w 0x2ec28b800a833f 0x2a3405f88388177 0x10ec21e84a505f6 0x232447f41a1883a)) (q (w 0x143c0668971072e 0x20cc07b80070a2a 0x5ac44e41dd81ea 0x1c0ee88bb02d7) (w 0x2d640b541dd951a 0x10740ee8439094a 0x1414546883b000e 0x1a7c417416b8342)))) (q (q (q (w 0x2ec28b816a8343 0xf450c40bb8016 0x776089845e82d7 0x9c20f0c95b0aed) (w 0xabc13a41e5975a 0x97c357420b835e 0x8d62e78c208453 0x6c461986a309ed)) (q (w 0x94e138825f04ea 0x244403c8ab9159d 0x1aaa130c9710e4e 0x16cc0ec874f0486) (w 0xf2422f804d00ae 0x97432f825304c2 0x9c453181b10bfa 0x19541538c3304ea))) (q (q (w 0x98628a838084a7 0x1c12f86af1066 0xe0408886ae850b 0x9c4360845f0a2a) (w 0x12d44f48285184a 0x124421d84bf04a6 0xa1620e8007087a 0xd740ec824507f1)) (q (w 0xc9403c87350376 0x6ee4b887011222 0x2f3a143c65514c5 0xd7418187190eaa) (w 0xf241e1845f009a 0x97413382870376 0x5c40d780070bfa 0xc0c38c819a850f))))))) (q (q (q (q (q (q (w 0x13402b835d0af6 0x181422f83c3079e 0xa8432c86c10376 0x6bc1438c2504e2) (w 0x12d44f4828502e2 0x10f4248843b097e 0x2f7a0ddc41d000e 0xac41128833118e)) (q (w 0x75c0ed860104ba 0x6c4014827304ea 0x12fc12981bb0002 0x1c21d843d0922) (w 0xe840cf41bb883a 0x17f421b86630b3e 0x94e003826b04d2 0x67e25f8007033d))) (q (q (w 0x9a4129843914c6 0x6ec20e865504d6 0x309400380cc84a7 0x173c6094269883a) (w 0x1992142c62d0ab2 0x594065428784da 0x754041845f045e 0x4e4630888d065e)) (q (w 0x9bc15082b10dee 0x1a8c35986ad050e 0xe8c00386a50dce 0xc0c1ba83990742) (w 0x1438d872504d2 0x309407780f7000e 0x6ec21b841d04a6 0x3dc06689708197)))) (q (q (q (w 0x1d542d986648273 0x1341ae83030e32 0x4e41e483c308be 0x10dc61280f7000e) (w 0x10740b8826d035e 0x5c4136886f0172 0x107412984370196 0x2e600580bb0376)) (q (w 0x32e003800504c1 0x8be192807906b5 0x98625f824311a9 0x9a6170816905cd) (w 0x6743a9426184c2 0x982143c6050b66 0x107461280070a2a 0x89c0c881748513))) (q (q (w 0x18fc488813b048a 0x1540ec819d0c0a 0x117c028805b065a 0xe0436b86d30226) (w 0x1c62b8c25000e 0x122c25a841d184a 0x32c1448515097e 0x12fc0cf81af04da)) (q (w 0x309405c84390916 0x2c0dd80ef04a6 0x15620e80bb13d2 0x117c5138353141d) (w 0xc0c35780dd0173 0x5d634f88168177 0x1b820c8c32503b9 0xd7452f83030e32))))) (q (q (q (q (w 0xf0c22f804d00ae 0x117a0cec0010792 0xc9403c8a5f00ae 0x67439389710dc2) (w 0x24145b2419d8002 0x1a6c37884cf09be 0x67e00888171046 0x2fa20ddc8230c62)) (q (w 0x7762878515033a 0x36437086eb0171 0x7744de819d12e2 0x2e62878515005e) (w 0x2c28b81bb1041 0x6ee005850500aa 0x16d4122c5950abd 0x170c0db42538ab2))) (q (q (w 0xa2e0dc82848513 0x189c122c5590489 0x7ea14dc81911ba 0x4415b41fb8022) (w 0xb660088926856f 0x7200bc011002d 0x44010401d8022 0xb7e008884a8043)) (q (w 0x1f1a196c0111569 0x444ce43538022 0xdf6008885c86f7 0x1f721bfc0110f35) (w 0x4460143a38022 0x1b1436f81b48023 0xf36282800a874f 0x117c02b804d14bd)))) (q (q (q (w 0x1fb414287d887eb 0xf241fa4459834e 0x1b0c36286f50dbe 0x2400080f91036) (w 0x15440543f5800e 0x123e00b876c890f 0x10e433283a10171 0x107426182ad1036)) (q (w 0x121c00380550016 0x1c0898bfa8927 0x283c3dd80828993 0x1b6c37786ed0d72) (w 0x20e197871f0e4a 0x240b883a701f1 0x217c623881681f3 0xc6c07c80830ad6))) (q (q (w 0x199415584c908be 0x2c05c82fd0742 0x124c1e6800700aa 0x10e401782fb1506) (w 0x2c28a841d090e 0x98412482688107 0x7542b8819a8173 0x196455c81b50c0a)) (q (w 0x1b7405c829d0556 0x117c1e48c570e4e 0x107453e8bfb01b6 0x122c243800700aa) (w 0x1cf206dc4bf0016 0x3e612182490a2a 0x12fc1fa80db183e 0x2c20e80830916)))))) (q (q (q (q (q (w 0xf34243800700aa 0x20e02a881b0926 0x1c5405d86c108bd 0xe0437086eb0222) (w 0x14544de81dd0e56 0x2e205dc007033a 0x1c02a80bb0a2a 0x2f340058491087a)) (q (w 0x20c21d84bf13c6 0x76a05cc487083a 0x2f34018802901f2 0x10ec25f843d13c6) (w 0x1c00584870106 0x15440d80b9083a 0x165c2e785328017 0x2e00581ba80ab))) (q (q (w 0x20e118822d1459 0x1da205cc0210ec5 0x2ee00b8021003a 0x36e010801d091d) (w 0x3e600b80210e95 0x19920cdc00b0fe1 0x17f4137419d854e 0x5c00e80b8836b)) (q (w 0xa6415186f68173 0x77615687948377 0x1982130c7570b65 0xd743fb4269836a) (w 0x158c02687ff0b2e 0xf3c0d6845f0aea 0x4e413783c90786 0x21bc06585fd0bf2)))) (q (q (q (w 0xa9c2d783a10cc2 0xbec53687ef033a 0x66c46b841d0872 0x4e600588070016) (w 0x23ba0adc69902b5 0x19540cf432f856e 0x6543ca419f8c62 0xe9c0ad8868874f)) (q (w 0x3d427c8007019a 0x135c5f1415b85f6 0xadc2de89210cea 0x1f543d282d90baa) (w 0x1ada1d3c2d30d32 0xe9c066816118b2 0x10ec21c80f502b6 0x1a644ab8a3d033e))) (q (q (w 0x1c318800b083a 0x202427c81390a0a 0xa5c17140cd8016 0x56e28288168273) (w 0x1fba0cfc69b065d 0xb4c0cf432f8016 0x67e34d86490d22 0x1a44169862706f5)) (q (w 0xfd6324869b079b 0x93422fc2c11221 0xa9c17382e3048e 0x3fc082876a848f) (w 0x2c25a87fc890f 0x3c44e4491819a 0x124606685050922 0x91a249c1950f31))))) (q (q (q (q (w 0x1adc3d74247897e 0x6643b78515048e 0x122c252817d032a 0x60c12344f7800e) (w 0x10562428414848f 0x10f413883010451 0xe0420e81910196 0x1fda065c0070a2a)) (q (w 0xa9c0658775082a 0x1c28a8247097e 0x2c27c84a50916 0x12440cd822989ee) (w 0x201a123c0cd065e 0x91c31887b5033e 0x124425284f90016 0xfd43d7419f819a))) (q (q (w 0x67c3c986310452 0x33425284f90336 0xf320cfc491065e 0x1ef4324869b0c62) (w 0x130c25284f91072 0x8a624880cd033e 0xc428a80cb12e1 0x8a4152885504ea)) (q (w 0x3d4003848b083a 0x3340cf84c1065e 0x32c00588088197 0x26ac1f0852a8197) (w 0x135c52c40cd947a 0xe641a786a0833f 0x14d421c80d9005e 0x116c02c800711ae)))) (q (q (q (w 0x201a114c8c5083a 0x32c11484b50016 0x32c0078228848f 0x85433a4229848e) (w 0xf3631e8494848f 0x2621fac69d1695 0x10f412f8031028a 0x21bc20e827104ea)) (q (w 0x8a400587fc8133 0x51462b84388453 0x319218ec41d063a 0x60c17382e3049a) (w 0x6542428940882b 0x12463ca87f70eea 0x13060ca81990edd 0x3a408784150921))) (q (q (w 0x3bc07b86a7063a 0x27a4153886f0132 0x164003800b083a 0x1e5427186b68133) (w 0x6ec20a431d900e 0x2c18e44158f76 0x107422d80f50132 0x8a40cd80cb118a)) (q (w 0x7407c431d865e 0xc74007843a81f3 0x116c04c800b100e 0x66c06588c5083a) (w 0x1ec2065c229065e 0x32c404419b896e 0x8a628b80cb8016 0x301218ec4851789)))))))) (q (q (q (q (q (q (q (w 0x5f44d644f78602 0x145617589708a1f 0x2f82295c39b06bd 0x81c13745378c72) (w 0x1676200854e8ae3 0x1a7c41c45ab8d3e 0x16c653582e08b5b 0x20662180810a55)) (q (w 0x3dc02c86af0dc9 0x231421e845b01de 0xcbc065841d000e 0xb24625452b8452) (w 0xe7c17585eb8682 0x8a420e845b0196 0x116c1a789b3065e 0x1a1a1a7c229083a))) (q (q (w 0x191e60c864593e6 0x1c9c32382a3174d 0xca41cf82eb0e06 0x191c5d487208c8f) (w 0x129c1cf82eb1516 0x1252323c059096e 0x13dc62185fd02da 0x10e417e8b0517ce)) (q (w 0x116c02c800501de 0x105232cc41d0876 0x202331c6a70d5a 0x1a9416484150d6a) (w 0x3dc00286a70d5a 0x2641a7843d01de 0x1643f9832f0196 0x2c462841d08b6)))) (q (q (q (w 0x20600587f10452 0x3bc07b86630921 0x1fcc21e885501d2 0xe7c2f5434f821e) (w 0xcbc0658099069e 0x107422d80590fe6 0x2042978229118a 0x20600587f10016)) (q (w 0x196424884150fe1 0x3d407b86a70d5a 0x20421d80e901de 0x43c3f9832f0196) (w 0x231420e845b00b2 0x6ca040c2290016 0x1b8c1398271040a 0xc040a287d704be))) (q (q (w 0x10dc253841d160a 0x26432387f08133 0x1fcc06584b50a56 0x1ff411488c508b6) (w 0x2c197841d0102 0x14d400287aa8133 0x26421c843b0a72 0xcbc06580810ffa)) (q (w 0x107422d80590fe6 0x206114800b118a 0x20204cc39b06b1 0x1612005c00b1002) (w 0xb4c1bd408197b6 0x51625a8be48197 0x209a102c4d1104d 0x8a6292851f09c2))))) (q (q (q (q (w 0x154a180c18f17a9 0xd3e34f832f8832 0x105626884e10041 0x158a102c4e10409) (w 0x209a248c5b70612 0x36a295c51f0a4a 0x16c22f5c4cf09be 0x288c45b45b1858e)) (q (w 0x19660188a3a8c8f 0x2442331c3df06d5 0x16ca350c4bf095a 0x2dd4632432b8656) (w 0x17542dc85f28d4b 0x1ad642985348d67 0x229235cc40d0aa5 0x137c41346bd917a))) (q (q (w 0x129446b46bf899e 0x138c4bc87ac8d83 0x32c51e46c5894a 0x1b3607a87b08197) (w 0x28720cfc4eb033d 0x141445e46d387e6 0x1a3c1f08a3c8dab 0xa5c13a46d78c92)) (q (w 0x13de17584f68db7 0x36a36ec20b0f91 0x16f416c46df892e 0x8540db46e185e2) (w 0x157c14485648dcb 0x1439242898c4e 0x1ad620e843b0d6a 0x6940d58627132d)))) (q (q (q (w 0x16438846ed8b16 0x231429a80d901e6 0x140c20e843b129a 0xeb42fb40f3896e) (w 0x189c2da890b17e6 0x1bd6209871c8de3 0x296237ec4a5017d 0x28342f7864b0ba2)) (q (w 0x157c10a820d0766 0x16d42ac85611856 0x162c2c788310c4e 0x133c26f8a588767) (w 0x2c1d987f08e03 0xc244b34703906e 0x16460a88b48e0b 0x253446284a50966))) (q (q (w 0xbec15c8439148e 0x15643cc855f1856 0x164c2c7883101e6 0x162c4198825083a) (w 0x16d431388370016 0x1c0c54681a10a06 0x107421c40f38caa 0x3ce07987f08e07)) (q (w 0x17be2de820f0bdd 0x19dc1bf86190ba5 0x2ae44a947078c6a 0x2c3414c81130d5a) (w 0x1c3607780f7174e 0xdf20a6c5d10299 0x1c4615b82b90bae 0x203a389c20d0bed)))))) (q (q (q (q (q (w 0x16d4313841d0c92 0x30ac38985608e2f 0x19c426b8619159a 0x166c2da86270cea) (w 0x1c7614b8ba68e27 0x22e458587ad0e26 0x1afa38bc0f30e2e 0x1c7e5ac8631120a)) (q (w 0x1c8e615820d0ac1 0xf8412c88e513ed 0x156450685dd041e 0x8f438f87230c32) (w 0x226c37a84130bda 0x21c42cd85b50c4e 0x1c7e5d388b8847b 0x1eb438982970e22))) (q (q (w 0x3cc11e871701ea 0x8f6438881f0fca 0x1c4e32584d70ced 0x1a7c44d84a512a1) (w 0x18644d0855e8e2f 0x16d431387170cee 0x140c20e871d0b36 0x226c07986991172)) (q (w 0x2164455870d0d3e 0x226c07986991172 0x21c411e881f0d3e 0x974231423d900a) (w 0xada231c60104be 0x2e1c37842238446 0x15843918215008a 0x16542ac8c2b0abe)))) (q (q (q (w 0x1b52378c5b50c4e 0x1bc4452889b083a 0x1bc611e8433069a 0x1c362f885c51169) (w 0x11418c83ab09d6 0x157c2b087230572 0x10cc2ca85591856 0x140c2da8627069a)) (q (w 0x1c7631c89e08e2f 0x1c5c35e47318cee 0x140c0798b0b0f5a 0x226c37886991172) (w 0x242a378c41d047a 0x1b1634f841d0d8a 0x165445283231465 0x2d5c45c86191856))) (q (q (w 0x107427182b916b2 0x1b1434f85b50c4e 0x8f611e881f0de2 0x28ea38bc595164d) (w 0xaec10a899f05f6 0x16d43608b570c9a 0x3d436282970d3e 0x1bc411e881f0f5a)) (q (w 0x1704275866e847b 0x1b063938c188577 0xd1a362c25d1221 0x1bc62c18581038e) (w 0x91e2e1824712d1 0x1b222e1c2c90d0d 0x6bc13745db8bb6 0x1ce6082899a8e67))))) (q (q (q (q (w 0x76239dc4a10281 0xfc529473d80f2 0x1d0623c8b208e7f 0x12423a3c4771395) (w 0x1a6c48244918b36 0x1d4e34e89be8e93 0x1bd2064c69f0191 0x18d42e946f58d3e)) (q (w 0x5362cc814c8ba7 0x256215dc6270575 0x1c53e479b85de 0x4631880108f53) (w 0x2a4a14dc6550535 0x1a6438847ab85da 0x1c8617687208e23 0x261a056c3250159))) (q (q (w 0x1443d543259512 0x1f1e1598c008f57 0x1602056c2ed0159 0x187414047dd87aa) (w 0x166c47a461d8c22 0x20d60448370901f 0x20fe20383fb002d 0x4ca425ca070d0d)) (q (w 0x1b3441148538116 0x206407a87a690ab 0xb7c010848e90bb 0x225216fc5250a3e) (w 0x22a2247c7fd0b1e 0x19c243fc8090b1e 0x16f42f785830c16 0xbc42e782d904f6)))) (q (q (q (w 0x17be31a86490d32 0x182e20e8ba91299 0x1ad425984a70e41 0x182c20e845d00b2) (w 0x182e20e8503129a 0x296c38988551255 0x164c43a814d0e0a 0x8542af82fb1012)) (q (w 0x8f4005858b1856 0x189c2da87170ab2 0x10e425287308d6b 0x17bc61582150d6a) (w 0x1bb4079841d0c6a 0x15642af82fb0e2e 0x2c2c585b50c4e 0xd841d583188d6b))) (q (q (w 0x107442e843a86c3 0x1e52398c6b7094a 0x1cc42c787ef12f2 0x1adc50684a50e22) (w 0x1bb420e86490d32 0x1bb611e800b0d6a 0x17b442e8ae306ed 0x1a7c20984850192)) (q (w 0x2064450860b091e 0xd34003858b08aa 0x8f4079800b0fc6 0x25342b685c2891f) (w 0x2c305c41d0a06 0xddc07a8ae28e63 0x121406485ed0f2a 0x1cc43fe869f0826))))))) (q (q (q (q (q (q (w 0x21fc247858f0fde 0x3cc2c584550dda 0x2c35a87e30b6a 0x85461540f3847a) (w 0x116a11ec5590e2e 0xdde16485171096 0x171414082bf0d0d 0x43c2c289250c42)) (q (w 0x18d44a6845d0636 0x12944e6448f8a06 0x9044bf85f68bdb 0x15b422d46b585ce) (w 0x1fb42e78a168adb 0x253a376c1a70356 0x8f45a647318636 0x3e2425c5950b6a))) (q (q (w 0x246242ec4d309ca 0x112a456c1030856 0x74413a48b58082 0x231e14c8ab8917f) (w 0x227a46ac0bd0a75 0x223246bc69f0d32 0x137c06048e58362 0x165c4a548ef899e)) (q (w 0x139441348f58ab2 0x8e40fd48ff89a6 0x24942b489a6920b 0x232c34082bf0b8a) (w 0x18d4281848f0bf6 0xa7c15786f6891f 0xabe12e8270853f 0xa8c13a81ff05cd)))) (q (q (q (w 0x244e12781da8ad3 0xe5400e802105e5 0x116a48cc3170626 0x2a8a176c2ed05de) (w 0x118447d88630796 0x23ee48c844a85df 0xb9c17182c31571 0x248638889208587)) (q (w 0x249626984e501b5 0x1c35186c301f5 0x1a9c089886281f7 0x249e016826e8d87) (w 0x180c137494181f6 0x254608781e2929f 0x1c24acc03f11a5 0x1c61a1858907ca))) (q (q (w 0x1a144d1863903c9 0xd0e1a0879483cb 0x259e26d86291095 0xe5417b82f30259) (w 0x103400e80170042 0x136c2a98aa70f66 0x2502096c69f0902 0x16d433b81e5052e)) (q (w 0x268c08881130c72 0x145c1a081e313c2 0x78e07986290592 0x18a40f1844704a5) (w 0x2140f680a883c7 0x10a43b58141076a 0x5640aa844b0266 0x41c4e288ad16ee))))) (q (q (q (q (w 0x2a614b82a50f4a 0x19dc13a861b14c9 0x165438b823d035a 0x2a631480a90b6a) (w 0x165439187dd0be1 0x2f8c2e885590b6a 0x78c05484d309ca 0x2a64a886350c52)) (q (w 0xf2c0f1c6f9156d 0x1a1c465845b14de 0xa8c164851711d6 0x5f44d6817d0532) (w 0x20bc44b856b0152 0x1fba054c967113e 0x6643bb8c31049e 0x202c09681950f2e))) (q (q (w 0x2a60548823102e 0x137c02286f50631 0x212c38b855f0e46 0x237c31385590b2a) (w 0x3cc05488790caa 0x94e313871683cb 0xc342cd8bab127d 0x17ca223c6290b6a)) (q (w 0x255c336820f07ae 0x3342ea837b18aa 0x18c43de864914b2 0x195426987ca86f7) (w 0xdec480466d8cf6 0x33462a82d30b7a 0x18a407984550cda 0x3363188aef0a5e)))) (q (q (q (w 0x8f2169c3db068d 0x116a11ec5b50b2a 0x83c2f9437b8bfe 0x1ece1eb866d8b7a) (w 0x2fa3eec64b16ad 0x2fe314845101d2 0x10042d583e10be5 0xdf43d989568b57)) (q (w 0x2d2a3d9c5d50c62 0x13945f1484b8a3e 0xe5417b494189a6 0x259e10982d892a3) (w 0x1fdc45e85fb13c1 0xfbc25d853c92d3 0x25c612182e48977 0x108c32088bd0649))) (q (q (w 0x244e03f891292f3 0x25c241ac4831069 0x12944e44971858e 0x3cc32a87ca92f7) (w 0x1f2c2528b628f97 0x3340c087b092ff 0x3364bf87cb09d2 0x20a44fa8ab313fd)) (q (w 0x2fc11e830d1062 0x18442da89350c52 0x1a1415f890b0c36 0x3342818b570c72) (w 0x6043cc47cb9016 0x129429c84e9126b 0xecc06685030f96 0x6e430e40cd8fe2)))))) (q (q (q (q (q (w 0x27fc4fa82bf021e 0x27043ff87f70d0a 0x1f8c31c845511ce 0x22f40e6894e8767) (w 0x90406941cd93ea 0xd6c4d781cc8f97 0x115445488750646 0xc343f183b3174e)) (q (w 0x195411e80bf05f6 0x186c35b862901e6 0x2fe485829716ae 0x2d5a0e6c6b71045) (w 0x17b405f81cd0e3a 0x1ecc4a040bf819a 0x16d431486b71202 0x7ea066c0bf0faa))) (q (q (w 0x278441743b384aa 0x18e405f80cd113e 0x5fc5ae48e796ae 0x239c27487a5105e) (w 0x239e05f80cd113e 0x227c473871d1419 0x2fe05f882f019a 0x33618684830891)) (q (w 0x1cdc393897907ed 0x14ec5b78c19017a 0xb9c124824f05c6 0x2f439348e78a06) (w 0x306429d8b6f1492 0x140c17382e30492 0x79e0f3870e817b 0x1b0a387c17f109d)))) (q (q (q (w 0x132a361c8630222 0x51c13a44cb9716 0x2a24459484f8292 0x25c45248ac290c7) (w 0x140c05e88d50552 0xa9447340bd831a 0x140c46a42a9831a 0x1a9c49386dc9203)) (q (w 0x15c3018425053e 0x27d445e89ff037a 0x8f4391870c853f 0x1c362da85950ab2) (w 0x166c6058b510891 0xa7c41488f7061a 0x3cc405870d1062 0x140c41988250c52))) (q (q (w 0x14bc05f8655151a 0x1fc4524872b0e4e 0x129446a8833104a 0x140c29d83e70a72) (w 0x14bc05f8655151a 0x20a447b84469217 0x86412a837e924f 0x20c42ca87170be2)) (q (w 0x249c1f988bd0ef2 0x41c2118b310b8a 0x3cc48587991736 0x1ef441285b50c52) (w 0x14e425288d51066 0x2a34281853b07ce 0x95629780bf0caa 0x1ef634082330b95))))) (q (q (q (q (w 0x1c8246ac5fb1196 0x16622d845d00b2 0x2dba22ec1070895 0x20c212ac2550a0a) (w 0x18a42da88291776 0x162c390c58f0b26 0x202a12ac7f104aa 0x14d40a4814704e2)) (q (w 0xa7c40541498c06 0x1c9c395875f11aa 0x108c0a483ef07d2 0x5265468833000e) (w 0xa7e29a884f1015 0xd540eb81b9091d 0x165438b81ad053e 0x52422d88bd1062))) (q (q (w 0x115c1774149951a 0xd7c481807d0646 0x232c2fd86810466 0xa7e20d845105f6) (w 0x1d7c46a816313fd 0x2fac14f83ef0e4e 0x108c465845105f6 0x160214fc0070836)) (q (w 0x2a3431a870d0bca 0x20c42ac85950caa 0xa7c22d88bd0636 0x5243cc84e9020e) (w 0x18a432a8a8d0b6a 0x1fc412a852f017e 0x27220a4c5051066 0x41c4058799109e)))) (q (q (q (w 0xc3462d8447035a 0x2a34281882911ee 0x14bc05f80f30caa 0x11720a4c14904aa) (w 0x1ec4186848309d2 0x187c2b3425590ea 0x162c39087f0853f 0x6f42e641498292)) (q (w 0xc8c4fa85ff0aea 0x2ffc34342ef917a 0x20244b482c91862 0x22340d6871686ab) (w 0x2f4177807d1152 0x1d7c361800106aa 0x16d4393872b0dd6 0x12ac1f486b710c6))) (q (q (w 0x14144e689b3094a 0x52431484bb000e 0x13ec255853885df 0x2f434c887486ab) (w 0x1fdc282886d16de 0x1c29780bf05de 0x166c5a840bd8292 0x14e42528c0b019a)) (q (w 0x114628282ef861a 0x2fa05ec629017a 0x1c1a22bc52f0d32 0x64c2ca8159013e) (w 0x1e3c454823d020e 0x18a44f087b10fda 0x108c24688bd0b6a 0x19541f983e91736))))))))) (q (q (q (q (q (q (q (q (w 0x2dbc05e800701e6 0x52429c84a510c6 0x99c30243f38a76 0xb5c2b9856f03aa) (w 0x204438688e710d6 0x12344978b3108b6 0x9544808b9b0846 0x12941f383f30fee)) (q (w 0x14e429d8b6f10c6 0x1c31480f30caa 0x14140a48457017a 0x302205ec62908a2) (w 0x61c05e4267861a 0xd0c3f740bd8292 0x14bc05f86991012 0xaa440843438292))) (q (q (w 0x164c003886d10ea 0xbbe31482ee8553 0x52417782a90f3d 0x164c29780bf0d32) (w 0x1e7a154c0bd0686 0xaa40c687a71776 0x18a41a1858f0b26 0x16d405e858b0292)) (q (w 0x8f438e8b728553 0x52440485b50c52 0x1f8c29780bf0d32 0xaa4274810704ce) (w 0x18e419242ef817a 0x8f46158b7303fa 0x162c0a486291202 0x1f8c2ac856b0b6a)))) (q (q (q (w 0x954274810704ce 0x1a6405e82ef0b26 0xaa40a1852f017e 0x2f62828149030e) (w 0x22820a4c2cd0d0d 0xc1212ac8b305e2 0xaa61ae83590052 0xbbe154871517f9)) (q (w 0x1ad2007c00f0a71 0x1adc50684a5052e 0xc9634c86490b6a 0xd0e454858d10e9) (w 0xfce40c858d1021 0x2d1c33b80e90db5 0x1172228c6190c52 0x17ec45e44578906))) (q (q (w 0x21a422ec9e10a2e 0x2f405f81a111ae 0x3a44788446891b 0x13a43d282a504ea) (w 0x316c2af81ad08a2 0x12341a6830d0b36 0x18a407988170b6a 0x225405e80bf0342)) (q (w 0x49c2294447817a 0x136c240812d0b6a 0x111e22384518d3e 0xb840b1816913fd) (w 0x6642a5416985ce 0x12360848b5088a7 0x2cfa247c0630501 0x17e4474456f854a))))) (q (q (q (q (w 0x1ad627486b68ae7 0x3ea163c2c705c1 0x1a6405440d981b2 0x114405e80bf088e) (w 0x2f608f88f88153 0x9544578b031035 0x2fe41985a50b3e 0x22cc05f827b0509)) (q (w 0x192458340bf9142 0x111e5aa853884ab 0x119a228c58f0ae9 0x1a4236dc42708e6) (w 0xa5c55746eb8d3a 0xafc16c818705c6 0x1f7c2388a7b0c1a 0x111a383c6990c6e))) (q (q (w 0x1a6438384f9030e 0x225c58188af0c92 0x163c2ba831b169e 0x2004455881b1066) (w 0x168c2d085a50b3e 0x13e40074447823e 0x22cc22380be8b47 0x63c4e840bf9116)) (q (w 0x20cc1648682888f 0x28aa2d2c5a10b4a 0x169405f45d18ba2 0x169648c8448817f) (w 0x10ea383cae505e5 0x177410c470d9292 0x1c760f483830812 0x3ea390c1370501)))) (q (q (q (w 0x1a9c3958c570962 0x1234224488d800e 0x47c140448d8896 0x220c38488729197) (w 0xe842d948d5913a 0x2be41e1837a91cf 0x192c2678be086f7 0x20ac054882c91ef)) (q (w 0x204c079881491f3 0x2a407987509217 0x25060fc8682924f 0x2ec179832d1835) (w 0x11e400e8021002e 0x1f6e31b87da9293 0x253e55d80f30181 0x1f9a4b4c61f08cd))) (q (q (w 0x741a447e78c5e 0x181c470497987aa 0x23863088a408c0f 0x238430389150cdd) (w 0x11b424e852c8cdf 0xcfc299449d88d2 0xb4c34945338bb2 0xb9a169c69d143e)) (q (w 0x1bca2ecc2490556 0x1e2248acb351506 0x20423c4c62f0a46 0xa124bfc7770122) (w 0x1122037ca1f00de 0x265e48c898789b2 0x11aa399c2b10e65 0x184430d863914aa)))))) (q (q (q (q (q (w 0x99409080e69337 0x2c4164121885e 0x267e1528ba6933b 0x1436211850d1179) (w 0x6b42fe89610ac5 0x269e153827504e2 0x21e24d5c2271221 0x9d24dfc0f30152)) (q (w 0x334074861f0392 0x197c25285af04ce 0x726186862b0cc2 0xce40d381ab0b09) (w 0x1c1a133c7d10c66 0x155c23e836912c6 0x242a2c2c3390c66 0x2852383c8150152))) (q (q (w 0x94a485c1ab034e 0x1fa40d282538b6a 0x6a415f88ca92c7 0x1bb24e0c1a70c66) (w 0x18cc2c185c5145a 0x27064e081a70356 0x1d1a4e4ca2d08b1 0x27044b149cb8a46)) (q (w 0x6c04049638fb2 0x258c31a81ab034e 0xa9c3dc40818fb2 0x108c245845a92c7) (w 0x2661cf80989383 0x1f9a4e8c4f90e8d 0x16543ec47e78a46 0x23d43a840818102)))) (q (q (q (w 0xb2422c48f58016 0x5400f875d1392 0x165c13349c98036 0x27243f4892704cf) (w 0x6c00a801f0b8a 0x242a4e4c0810fb2 0x69447a490b8672 0x5400f801b0fb2)) (q (w 0x6ac0d38c290b16 0x27243ec890b0fa2 0x17f40e440818102 0x7c074876d04e2) (w 0x120c5b6801b002a 0x162c005875112c6 0x1d7449387e9034a 0x72600d8015003e))) (q (q (w 0x7240d581a51295 0x2c2c787b48393 0x72604081c90f9a 0xf3c393875f0b99) (w 0x23a42bc845b0462 0x17ec31d863d0132 0x1f0c32f86650bf2 0x1fa42c683230fbe)) (q (w 0x5400f801b124e 0x1d2c0e781688f9b 0x16bc2b382fb06b6 0x6ac0d289630f9a) (w 0xc8c00587510c56 0x249c3f480810b1a 0x1f940e4874d0eba 0x5a600f801b002a))))) (q (q (q (q (w 0x1fc4e085310cfd 0x17fc3a5866108b6 0xdec0b485790bf2 0xbec1ac835b073a) (w 0x18ac3e685af0ace 0x1f7c3e181ab034a 0x2c3a889630646 0x1d3449387e90b1a)) (q (w 0x1d743f280810392 0x5a600d8015003e 0x47c3a38b1f08d9 0x72623b84270c6e) (w 0x5400f833315c1 0x7243a841cf8036 0x169c00d801f002a 0x2042b581ab034a))) (q (q (w 0x5400f87670ea2 0xc6c3f047c38036 0x18040e5859b0af2 0x105c074827104ea) (w 0x5f4127877317f2 0x47c15382e305c2 0x69c31b88cb057e 0x543a5858f0352)) (q (w 0x159a3e6c01f0036 0x6ac0d283090b82 0x10b41ca47d98c4e 0x1f643138333039e) (w 0xe5429482d4839f 0x73c2368469085a 0x1fa40fb81f10fb2 0x11f4040875d0f9a)))) (q (q (q (w 0x69c31b88cb023e 0x7c00a87670352 0x14a41ca41cf8036 0x179c2b347cd8a4e) (w 0x18345a883dd0c2e 0x11a446c83490c36 0x6ac0d2801b002a 0xa9c12a87e88c2f)) (q (w 0x11ec3ea8bc7052e 0x7c416a87cd0c2e 0xafc3ae856b03ee 0x7c00d80150102) (w 0x189c2da85668103 0xe4a30bc1ab034a 0xc640404393854e 0x18dc465811f0866))) (q (q (w 0x1f0c0e781a9034e 0x7c00d80150ece 0x104405a80d08103 0x90412787730142) (w 0xb8c170879302fa 0x1d740f882a70f8e 0xafc00d8015003e 0x1adc16a41cf8706)) (q (w 0x73c3f486170762 0x18dc465874b0102 0x7dc0f881a70352 0x6c00a801f0ece) (w 0x3bc2d440158f86 0x5a400a87b88037 0xc9c35340158fca 0x3bc210843a803f))))))) (q (q (q (q (q (q (w 0x6ac0d285a68103 0x6964c9843a82d3 0x112a0d4c5090a69 0x148c50241ab89ba) (w 0x7c625289b4839f 0x27c20fbc4a517a1 0xb5610e8567042a 0x169e2118a1308b5)) (q (w 0x1b20d5c4810355 0x42422745a98a3a 0x45c08d87668ee7 0x271c07a89328f27) (w 0x93c0c182e68f87 0x100c2078a5a8f9b 0xfbc25c853c8fb3 0x1fa619f85d08fbf))) (q (q (w 0x22d247ac2a513b1 0x261c52d48b5808a 0x109c290851d1232 0x2b043b2490b8c56) (w 0x10423a8427086a 0x20ea020c8851732 0x208c08387b115fe 0x11d60d6888501d2)) (q (w 0x221423b890b0e8d 0x5f44e885389217 0x70422684a50266 0x109c23b844f008a) (w 0x227c44284750c56 0x125c1d1490b9216 0xc6c2f8846907c2 0xd7c1ad824107ce)))) (q (q (q (w 0x11340d6880903b6 0x157417d855b16fa 0x11dc22780450382 0x11d443a862b084e) (w 0x242c03988850082 0x125c1ed89188747 0x18cc2adc27908da 0x1140e083a30686)) (q (w 0x1fb423b844f089a 0x221431584271172 0x156a020c4750082 0x11a20e0c633084e) (w 0x5a1a1c3dd07c2 0x1ae21d1c4e709aa 0x80c17343dd89b2 0x26bc29c43e18412))) (q (q (w 0xfda2adc89f08eb 0xfde29e85390786 0x6b407482751045 0x1fb604487648abb) (w 0x242e21a87910e12 0x14f4280839d14ed 0x93c31e866517da 0x227c25e82e70cc2)) (q (w 0x2184459834d1216 0x2a445d82ad1012 0x2a0c1e189109217 0x14f425d835517da) (w 0x9a44114927897a 0x85c39f4933835a 0x75c056835a842f 0xbec10b80d500e6))))) (q (q (q (q (w 0x129426284b10896 0x12040cc84191266 0x1e3c2ae8927113e 0x90412782430492) (w 0x242c43a859305ce 0x22cc0a182ad1012 0x2a445d81ad10c2 0x22e444280411126)) (q (w 0x129426e855a842f 0x156c0988b408ab7 0x2143b2842b020e 0x10d43f6455b806e) (w 0x93c0ed859310ea 0x1e3c2aec0731012 0x156e0d680370ab6 0x41c24088cd0265))) (q (q (w 0xa4410a82bc8e7f 0x5ac148c15302b2 0x1cfc44f85ed020e 0x12a40f745ed9126) (w 0x26cc5b787bb0556 0x1e3c3e68a99139a 0x6540c9889f135e 0x7be44988611166)) (q (w 0x2a44e684a50521 0x137445a47bb807a 0x17b43dd889f0902 0x41c2ad880903de) (w 0x2a445d82170f62 0x22e444280411126 0x41c0be829083df 0x61c44f4217807a)))) (q (q (q (w 0x2a410b84dd0523 0x5f439f8290842f 0xca2adc893042e 0x1ab407e83a10752) (w 0x5c41df86c70e4e 0x264c52d8ab90c7a 0x2a0c13486650cc2 0x22cc25284e709aa)) (q (w 0x76c16e814310c2 0x10444980a91176 0x7bc0d688b9110a 0x2d0424082908067) (w 0x164c06b842b0066 0x24404288750eca 0x156c039855d0f1e 0x224c0d68107042e))) (q (q (w 0x7bc45c88850082 0x5fc3d840339012 0x562019c1ef0066 0x20ea020c153139e) (w 0x62417340338066 0xab43e640d7855a 0x54e08381a281fb 0x10f421d82fb0df9)) (q (w 0x7be28e8bc88347 0x24ac2c582fb134d 0xce460d42178016 0xea618787728523) (w 0x6aa2adc4d50899 0x7fc13a41ab820e 0x60c5bf455d8402 0x17d634e85f48bdb)))))) (q (q (q (q (q (w 0x1b1e25a87d30a79 0x5ac1de84d902b5 0x116c2b3855f0bc6 0x17fc2aa85b70c56) (w 0x217c48c85c511d2 0x20641c383831022 0x162c00588130b9e 0x10342f985f70b36)) (q (w 0xcb4199801682b7 0xf5c1d680da865b 0x245c22645e3892e 0x10cc25284bd0dfb) (w 0x1dce1898b828e7f 0x152409283d508d1 0x28a092c521154e 0x4ca051c38709c2))) (q (q (w 0x6641974387820a 0x47408c876c865f 0xffc331809a8f77 0x1ae406d409b811e) (w 0x198e47b89fd0bd6 0x1fb6200840d01b5 0x230a430c32706b5 0xd143b848b382ca)) (q (w 0x2bac503845a8ee3 0x102458b48b58a2e 0x1b7a493c59b1217 0x158c0368b790b6e) (w 0x1eec0db876d1646 0x113c24681090202 0x1b6213862b08ee 0x1b7e315899701b5)))) (q (q (q (w 0x24ce40885930fdd 0x384235849f0c49 0x38c31240df81be 0x1134227849b0382) (w 0x18cc315842701be 0x18cc3f440df8ab2 0x38e2db824481c3 0x163c3f741c19232)) (q (w 0x4c06f449b9032 0x37c48c844e893f 0x18ac21384770202 0x37c56d839081bf) (w 0x1ee418b89190f76 0x1b206fc633084e 0x165431582450b72 0x1b423b80de80db))) (q (q (w 0x202a036c59501c2 0x208433b8297135a 0x245c0c085390e7e 0xd2206fc433089a) (w 0x204a39fca451762 0x12043f4c8150016 0x61c405494b88f6 0x258e25283e70a7a)) (q (w 0x151c3314987902e 0x261c38385450a86 0x151e31b8b188a8b 0x105c3bb818b0a79) (w 0x151a0c5c4a507ce 0x2734405466388fa 0x198c40a8817094a 0xd1a4c3c5e31266))))) (q (q (q (q (w 0x261a4cbca1f00de 0x15141d684ed0932 0x151a276c9330826 0x1fb224cc7ed0932) (w 0x261e2768545899a 0x24cc4c3818b102d 0x62e27684d50f2e 0x24cc0c583fd01b5)) (q (w 0x2c9440b418b875a 0x178c2a1849889ab 0x19e224cc963102e 0x151426a44ed919e) (w 0x2c40984a507ce 0x62e0c58499102a 0xf542764499903e 0x16e412243d987b2))) (q (q (w 0x13b638a82a889ab 0x205222bc4570f2d 0x30c22a1c00b169e 0x138c2f987970482) (w 0x18e42e28be10316 0x202c16486850d0e 0x62e41085b5103e 0x151634c89651045)) (q (w 0x186c33b85e10ce5 0x1786306861f151e 0x12641fe87dd01b5 0x16d42c5890b0bee) (w 0x1ddc0c785448bc7 0x205c40583e7082e 0x170a0c7c5e30dea 0x1bd440b85458a16)))) (q (q (q (w 0x178c34c88231016 0x16d40c785f10b8a 0x156440c418f8b16 0x162c3f787230b1e) (w 0x23ac19288228b87 0x16d42e1818e8bc7 0x17aa0c7c81f0c4e 0x207c3838be108de)) (q (w 0x63461e87968b87 0x234172877712fe 0x15e40dc8b95057e 0x170c18d833b102e) (w 0x63c1a687b908da 0x63e40f870708fa 0x1e4440b81870bc5 0x1fbc2cd818f0f76))) (q (q (w 0x24920c7c81f0e0e 0x207c38383d30f3a 0x15640c7881887a7 0x1864310861f0aaa) (w 0x16d431387230c26 0x63e40582410b36 0x178a2aaca3f0ac1 0x63c37a88170b36)) (q (w 0x1bd40c388168b87 0xf142a245e3831e 0x2dbc29d8a6f175e 0xd3440d880d1516) (w 0xc944118a4b0b86 0x1bd440b85e30b36 0xf4e1e98813031e 0xf4a28ac02f0a29)))))))) (q (q (q (q (q (q (w 0x178c19288230a16 0x166c0c786f5102e 0x145421d418f9016 0xcb423443258872) (w 0x170e0478b1c87a7 0x29e21b3c38306cd 0x178e2ea85290c5e 0x26922fbca8b0c89)) (q (w 0x1654070462185fa 0x19163de868481c3 0xfa434083cb06b1 0xfa429a43cb8a0e) (w 0x12642a646738a0e 0xd145b446798aa2 0x107427d83248deb 0x13ee21a876c864b))) (q (q (w 0x245a391c4ff1221 0x2464227844912f6 0x18bc5bc84330c56 0x149c27c8a21102e) (w 0x47c213847711b2 0x62e0ba818a8893 0x31023cec629128d 0x24b23dec81702ea)) (q (w 0x37c3de47dd820e 0x1e7406d85b50c96 0x11dc2138629124a 0x25cc41140df89f2) (w 0x2de406f88211016 0x11dc08f84270c6e 0x37e22488230e8e 0x2bba224c17f1359)))) (q (q (q (w 0x192406547bd8d32 0x233e0cb854a8197 0x32a485c3e915f9 0x2412492c6290d32) (w 0x2dc4226492d8526 0x4c08280a2928f 0xed418c40a3832a 0xf041bd403f807e)) (q (w 0x46c08b875086f7 0xa3c1078904876b 0xd1c1ed8ad4920b 0xb1416086aa868f) (w 0x18d419e86d892c7 0x10c6218893a867b 0x24ee41582ad0f41 0x1b6631a83450db1))) (q (q (w 0x25963fc80f30ff5 0x16262c4868b0501 0x223a4bdc1830f09 0xef24bfc88101e6) (w 0x12b41e6416b82d6 0x122c3ac43cd883e 0x1a14341822b079e 0xe9432a8a6305c2)) (q (w 0xa9c46d863b1606 0x404084838a930f 0x133426c80f8934b 0x18ac18684d4934f) (w 0xbcc2cc836e89ab 0xe7448849b585ea 0xb9c1718665044e 0x94a4e4cb351506))))) (q (q (q (q (w 0x23462da824511a2 0x1faa376c5990dd9 0x8e432849cf832e 0x73a11cc5f51696) (w 0x12a441e41cf8c5e 0x20f65b785390a76 0x1a5a065c69b0195 0x274631c85f91702)) (q (w 0xaac17082030cbd 0x25d41ce8bb293b3 0x8cc57549e38132 0x23ba4f7c8c313d3) (w 0x47c3c948ef89b6 0x1ce60c987388f27 0x332382c6270e09 0x1a6455740cd8c56))) (q (q (w 0x232e31b88ca93e3 0x16a22e8c5950ba1 0x11e414845a9885a 0xf6629483d88523) (w 0x8f23eec4810fb9 0x1a643d9423d8c4e 0x49623d81248f67 0x16aa0f1c5a103c5)) (q (w 0xe544a445ab8d3e 0x69e0d38584872b 0x1232176c2ed0d85 0x1bc169448d8c56) (w 0x16165bc8b1285a7 0x2452021c04312b1 0x299c4e446c394ce 0x33c11d80b4922b)))) (q (q (q (w 0x104c2fa423b81aa 0x6744c182689293 0x256615382fb086e 0x2cba34ac6950081) (w 0x5ac24849838b72 0xddc41c416b8b6e 0x18d4005858b083a 0x14524e4c0f30ab2)) (q (w 0x145621c843b14ce 0x107431a88b51391 0x22d62ac800b0b16 0x218e28b886300b1) (w 0x21bc61b8af71589 0x272620e8379095a 0x7400b82f5143d 0x10ea502ca5b0042))) (q (q (w 0x173c4b6485590aa 0x5ac25284e110aa 0x53450283090b6e 0x2c2c5841d0c6a) (w 0x22d437685590826 0x1a74327884a82d7 0x4f6132813c8ddb 0x3a43c888cd0eca)) (q (w 0x3cc45d883b042e 0x1564005858b067a 0x22d40b586ed1046 0x85c3e387b0842f) (w 0x5ac37688bb1046 0x14520b5c0f3116a 0x1e9a10bcc2d103a 0x5843c3819501fa)))))) (q (q (q (q (q (w 0x1e9e2c7848513ee 0xb940be8c230a9d 0x20c42c787f09097 0x158c17d884b10ab) (w 0x16e45978241041a 0x1a4400a82bf05b2 0x1a74318864f0a3e 0x201a106c4130b16)) (q (w 0x21522b1c8a70b1e 0x1074106887f1446 0x2c079816b0ac6 0x30b440e8862841b) (w 0x15b4575484b8c76 0x28ba431c5170adb 0x5ac2b148b585b2 0x22d22b1c0f30016))) (q (q (w 0x5416c48b58c62 0x3e4252872c919b 0x21fc17d83090872 0x116c2b6831b188e) (w 0x158c106816b083a 0x15b6005858f090a 0x1a740ca85170f61 0x129426185490a96)) (q (w 0x13e424285630826 0x199415684c88987 0xd2c1df85150742 0xc6c044895906c6) (w 0xbc6238b5310aa 0x130c21d843905f6 0x107422a89c90ada 0x158c0b5834d0b16)))) (q (q (q (w 0x85a1a5c00b090a 0x1e9c34e887f0c76 0x107400584f90986 0x27240b5834b0ffe) (w 0x16210bc563069a 0x10e405d84bf077e 0xc6c62382fb0612 0x10744e4821708b6)) (q (w 0x22842b1820d069a 0xd2c418816b0696 0x8dc2c140bb82d6 0x5ae31686190ca2) (w 0x84c200840d1409 0x19ec2c585cf0dda 0x7ae3f181eb0d3a 0x23343f185cf05a5))) (q (q (w 0x2c05d81eb08aa 0x309460b860483d7 0x21cc2c98806841b 0x25d454f85b2842f) (w 0x3bc002888d0eae 0x13da11bc63b01ee 0x12b41b1820d01ba 0x1074495843b06a2)) (q (w 0x64206ec00b185a 0x27244254191883a 0x10740c8820d90ea 0x6462b580bb03d6) (w 0x18ec49582eb01b9 0x202206ec41d103a 0xb4e005859303d6 0x200406e82371265))))) (q (q (q (q (w 0x2c2c980070ad6 0x18ec616841d103a 0x83405d819105a6 0x15ac05d81eb083a) (w 0x2c05d821681bb 0x1f8a06ec0f301ba 0x2ee06e800b0176 0xe5206ec4b50cc1)) (q (w 0xa4407087410612 0xbdc3ed41918ad6 0x122c33041eb85ea 0xfbc5e9420d8c7a) (w 0x56410a8046842f 0x8de1d683ab0082 0x20dc41580bb1059 0xb4e34f8b2c8523))) (q (q (w 0x912081c103173d 0x2a443d42eb862a 0x14842a5434b81e6 0x101c1a443518806) (w 0xe0c2a48b9708ce 0x26b21b1c61b0c22 0xf2440143958306 0xf141e18aea8757)) (q (w 0x48e0918b94878b 0x101e40380a90ff1 0x8ce11682330af5 0x15421ecc3d90aa1) (w 0x352242c54d075a 0x103405c43b98772 0xe1e04783868173 0x22da256c47d15bd)))) (q (q (q (w 0x15641bb44c38176 0x2c2c5841d0c6a 0x182c44e43779176 0xddc453800b0986) (w 0x287a1bbc8391176 0x163c45384c98e62 0x22dc0058377100e 0xdde261889d083a)) (q (w 0x130e04580850ec5 0x13da28ac2c90bd9 0x110421d841f0842 0x4642178a208ac7) (w 0x22427d456d88f6 0x13ee4098811011e 0x245a2c1c50313dd 0x181629a8903097a))) (q (w 0x1d7c2e6845d1015 0x18141bd83ef0e4e 0x17fc21188e90462 0x203440d88bd13ea) (w 0x302c3231026 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(5,6980034645),(6,9445746396616023679136),(7,1148556999710720032),(8,9408965508355497230498),(10,163),(11,119860593524869),(13,14647097636781151133702),(14,119860593524871),(15,119989687954832939647385604),(16,119860593524883),(17,702641815212294172),(25,139649050722388),(31,116561655931021),(32,76170443977821177584451724),(33,66498963746517840032841861),(39,1324083581899038729),(42,1148544913740734662),(44,2150187986168168849249794175631432),(51,69827377856572),(53,572025878662881333),(54,127008023158836),(55,17114652807),(56,609136323133350497794323972231),(64,50583239565331),(65,69827377356839),(70,436884902143926289),(75,140203236450505),(76,468425493705203782),(77,65289632116567778966773893),(81,123708816728197),(84,139102516093015),(86,262470492369517729969126883367),(88,292758717542432797),(91,120954735788084),(92,9298172442926567243900),(93,123703179010133),(94,127008023134409),(95,876630),(96,981901280825409620),(97,9335065932172624306196),(100,139103322054813),(101,631425893670531651777989410978),(102,120960574963913),(107,562985690770677777),(108,3099179117818564100100),(109,119860593524788),(110,563017030140862524),(111,14430150708),(112,15503909071),(113,134155922415812),(114,2398315442904628437009),(121,16979255381),(124,119860593524776),(125,3099179116718851145732),(126,562985690300915729),(129,9003002018649833971859),(133,8117540287063193264261),(144,118207835963539),(145,968378385436033159),(146,1153045214430683343),(150,139103322153120),(154,262466865186185465618499870747),(155,17047216301),(156,103908211408928),(158,986374640124461203),(162,4686035998007800537120),(164,69826371108911),(166,1108012517094449353),(168,4058752127208505663561),(169,1013428677710069917),(173,633902377842991758777059565620),(176,1153045214564786336),(180,14295834787),(181,631425288912419899384035377314),(183,8781713156154913759408),(184,3837314625581896466439),(186,141304223498292),(197,76472859697483793438588980),(199,16980189236),(200,127008694264009),(205,9371648620262064889941),(206,563009333223759925),(207,1139532215585316928),(208,141304223498304),(209,9445872423179762704404),(210,563000536660934676),(211,70126220901799928511668391),(212,53332488618063),(213,123709353918621),(217,1315075283132653572),(218,67623992074276),(219,11544076420),(221,14905446628856040955950),(224,9003051559345247076557),(225,1324114368627269638),(228,1035946126091026566),(230,139102985895988),(231,1148541614467752086),(238,702630265709109288),(240,149741855825782718108185127149784916967428),(241,4095636594410358423596),(242,1144053409075953751),(243,1436706559140151340),(245,7969961802832651796612),(247,9076811514592278274198),(248,121504423968819),(250,68723436593188),(251,972894631594852445),(252,554003234286264358),(253,102266259734690),(258,1013431426018943096),(261,238715522013962260),(262,68725852823612),(265,1153052362061512877),(267,436895898267099168),(268,1071984268623061157),(270,8744747577974843482260),(271,8191327264454791561351),(273,1139514620446482479),(276,9408852910118408527992),(279,3837314620635906121735),(281,468430990793498671),(282,1153061709118496958),(283,5111684741019994156289462172188805),(284,42540468454040241105413871514684850338),(285,62871743399174749788635270),(286,16980435133),(287,13825794191),(290,134156258173124),(291,9445872504003532390573),(297,16980435108),(298,17114833084),(304,224307687555116),(307,127007083225174),(308,563000534983155748),(315,572024229798355023),(316,69823657410009289765077124),(322,17114652838),(323,36876259347866505580003372),(324,1139538264241766532),(325,17114652711),(328,123709421158464),(333,139101375086644),(335,1099008065612054692),(340,97926828689898649003040838),(343,32989308690452),(347,1139514621251829917),(349,1153060609606656157),(353,122106193731489567527477280),(355,571992890830880815),(361,1139540463198052540),(362,604183051597523993776805355668),(364,140200551743650),(367,1148541615004549172),(372,80273342496835),(373,1099008066954305669),(374,1787980734951661572),(375,144297005506052078873730826370291860029506),(376,140204712976574),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(380,124804368744580),(384,436899746289295377),(385,1459208065542299652),(386,1459212463857246212),(396,954875284611965060),(398,8301940144665397461127),(402,2150175607070081237328646583713864),(405,4021867631414518071340),(406,8043748802220925706402),(407,1153045214430691473),(408,12027736550504854511622),(414,1044962122311213191),(416,69823350874141),(417,1076479072627450006),(419,631424986976031819071848169606),(420,1035941177416278150),(421,1139537157682937943),(423,9335065932173967360145),(424,68010194893611054184792209),(425,123709488177287),(426,436899197472735261),(432,954878033323925636),(433,5192918373956085552022920585994445),(435,139653010940109),(438,76774095338956944619143184),(443,138546787311701),(445,468430991934496847),(446,9445881522748464136354),(447,626471413061253001856599474333),(448,15053020595190753755202),(450,923326993851793540),(451,7969898751339095310469),(452,17614238560735380151424584671998345233),(453,932334193106534532),(455,436895897461628957),(456,986377388634980484),(457,4686035998007666155573),(458,69823350931473),(465,995412629462950021),(467,77078356129417375983075356),(468,9002984002601856082053),(469,69827377619015),(471,77380587521266241387331744),(473,837766849014022289),(474,116558367064148),(476,66800826302577616448790664),(482,69827377635407),(485,38387896246746154290192452),(486,563001636575420442),(488,38387453479846891496267846),(489,549711271869839665271319838870),(492,633902377437149884406499500192),(494,9445746394417000456352),(496,59927746158624),(505,1035937873579024436),(506,1148555359436939486),(507,101553347930352102320373776),(515,558512880086581288),(522,1013431426018943123),(536,74357940935342691024519315),(538,14295834771),(543,1099005867595432068),(547,436884902009708561),(548,69823350931485),(549,990910679573102740),(552,4464607518428148318249),(553,8302034753247350751377),(555,8117526769666904981532),(556,10939777126),(558,572013783363952705),(559,2150158270771006118245676999884844),(561,17614380569785721819540063253036343300),(564,999917878962077846),(567,1013428127551529110),(570,1144031959606591520),(578,9445746397715736666272),(579,1008892638194090080),(582,1044956074326270148),(583,9076653866060902113415),(584,13758963876),(585,123705863176220),(588,14832771124),(589,126451958226996),(590,628947897159993720095716720790),(591,69823546729544850930417811),(593,1139534415481462938),(598,1040453574143320214),(605,436891499951816733),(608,123705862881296),(609,1134987380178100348),(611,2150173130585465956269840052797468),(612,1148544905082757202),(613,2515281262251981731506388558430236),(618,127007888842925),(630,119989724897865631441428550),(632,1135030266232471708),(635,262470492295739760873408970758),(637,75322184237108),(638,122408425186410819356295234),(646,572013783632502857),(647,88519209394236),(650,69823350775825),(661,1148541615004549240),(665,9408884439714182652111),(667,139103322210427),(671,2251609936497483573855380341899308),(672,414377899861377029),(673,9408852896366660853812),(674,69826371133505),(675,122060287959250),(682,604186074354929992805298602025),(683,127008023060627),(685,73752555643291296035217556),(686,29140346839060),(689,32039928803546089866297350),(692,292763115857379348),(694,140202833797267),(695,35738289086493),(696,490925348289396781),(697,4538394495273078022217),(705,572025878663061551),(706,4990042280206309504225031604060308),(707,1148544912062988454),(708,5172623585254309380679531505172630),(718,9445746397716005118112),(721,1148557008166461472),(722,73752592545788292178264270),(723,563009333156831302),(724,9076811514592278274183),(725,76473265967258962538922144),(726,141302344679488),(728,572024227247915055),(729,200118431744044),(737,950370033166598281),(741,1648378493358686254),(742,1648386740299874350),(744,135255434059974),(745,127558852821167),(748,562985690569449504),(749,140203303690415),(750,1144045712428351662),(752,626467786099326739774585774268),(753,140204712845519),(757,1139534415615606836),(758,35738288988177),(759,1148557008771539106),(762,9408884439714115485872),(763,2576121063724932449364843384258604),(770,332152146420278748644807580451349180522548),(771,1153060609405583580),(775,2150098845719447346883892655210500),(779,16980148387),(782,138001461330070),(784,436895898602676297),(802,13503588686185123004494),(803,1134976933139505217),(808,1148555905367113890),(809,9076897086833690337467),(812,3136216737647807332357),(817,122060220809417),(822,9445872507300859060397),(823,633901773380059439514267467926),(825,572010485164662857),(826,1153060608667254972),(828,9445746397715736297524),(830,2398355985747239239697),(831,262472305868950137102397882384),(841,1153061708313116862),(842,623988277988702335302706036880),(848,2535563671855448907461402672087084),(849,1751936540138848260),(850,32038932580268223836233732),(851,1787965337157812228),(852,414377898519330836),(853,1751958533056086060),(854,1823994134176776196),(855,1842008532686258180),(856,9224471042172615540923),(857,9445881498007372169389),(858,140204712829085),(859,17114833116),(860,9445746396616225038496),(861,8560262140434176311432),(862,8486042757544563851337),(863,1139534415615606904),(864,2576128490155799620174094575067180),(865,14610384306913283522592),(866,2150158270771006118239079124811820),(867,563003285440143392),(868,130857454854319),(869,3252503),(870,9371648620261259255829),(871,69826370871355),(872,3318043),(873,3837359656632179826705),(874,463924093772251209),(875,9445881522749001294014),(876,1044962122311327879),(877,9076811516241478590662),(878,2150098844208105591414070947512326),(879,68010121106633660036661300),(880,1148557009107083426),(881,3350821),(882,12684927108),(884,3252519),(885,9408965512753745477822),(886,140203236532443),(887,1769972931565568044),(888,609138438975003871660595593416),(889,1783483730447679532),(890,8523368657784918950023),(891,1819512527466643500),(892,1842030525603495980),(894,604181238061297200772896161820),(895,3350833),(896,1139534415615606848),(897,50583374045252),(898,1139538264241840329),(899,139102583201844),(900,123709353959560),(901,3350845),(902,414377898989232148),(903,35737685065757),(904,1148557005885292701),(905,9335151509363181977757),(906,3252549),(907,134156258173092),(908,3318085),(910,76775349870719781553152165),(911,1143980282559864892),(912,9372053972820931428502),(913,2150175607069564678944540112306220),(915,14942340130748496445506),(916,127008694149255),(917,14610298737421724516418),(918,1148541614803321039),(919,1013430876733325513),(921,562979093835259945),(923,3318097),(924,990895282651799685),(925,122608030015634),(926,3837251556495415623687),(927,5172623584951930333818784113606856),(928,1040455223679312073),(929,80273342496875),(931,14899929301),(932,1148557009711014095),(933,80273342496808),(934,900800198816596040),(936,954843394345042004),(937,140202833797265),(940,274854729019115366590001463342),(942,80273342496832),(945,1134987379439861884),(946,1143994578694602878),(947,963850593599782998),(948,1035908187637710950),(949,1008886589873487968),(950,80273342496820),(952,1040450275608535175),(953,1013428677710028948),(957,13221855397),(958,65289853454939626171441202),(964,1148557008301646014),(968,15101141125),(969,10134519894),(973,32039670540121858879045636),(974,1139529467276443853),(980,1918587496001439842308),(981,342312608973602825),(985,1148557007093473442),(987,9408879931166014644374),(989,118207634505780),(990,140204712829133),(991,562985691710226461),(992,1134992872366907445),(993,382843356084346909),(994,2150098844208105591415719610859524),(995,68725181423645),(996,2150098844208105591415721020260358),(997,7674566190327676338225),(998,35738154770449),(999,1148555359436914878),(1001,68725181653069),(1003,123314344747336099095494722),(1004,9371959419221404950654),(1006,1013427024684040328),(1007,563003284903239712),(1008,8560257638483816398993),(1009,126457259958377),(1011,1148557009174143191),(1012,117661972103220),(1013,9408852909568585629841),(1014,123709689569332),(1018,972894631460675720),(1031,1139544861311574212),(1038,572025877991931983),(1043,119860593524856),(1050,8560248631284561657991),(1054,20771337609746077662833545067477958688),(1055,1013429776953188485),(1057,108312768209028),(1059,1153052362061652173),(1062,563003285440069692),(1063,418863904819781661),(1064,53330676514864),(1065,7969714098256210960517),(1066,126451958227008),(1067,571992890360987677),(1069,80273342496888),(1070,1139532216055480360),(1071,1035937871297044532),(1072,3837386678229943779335),(1073,4686036002406920806482),(1079,68725584339004),(1100,3837386691974174941191),(1105,1013431426018943040),(1110,1139529467276009619),(1112,68726725025851),(1113,572025876313808919),(1114,1153061707238965410),(1118,463922444504809545),(1119,2213848006566183337993),(1120,626473226449950868908974514229),(1121,69827377741886),(1122,51682885672982),(1123,122105418783588687511167017),(1124,1139532208202579996),(1125,118210252128422),(1126,17114325164),(1127,68010268698602297355378833),(1128,9335151506614537322696),(1129,66498963579883003948712076),(1130,9297771570875100463176),(1131,141304223744096),(1132,9408839395470833500310),(1133,69827377725500),(1134,15905816628),(1135,130306355986516),(1136,1130522268155822230),(1137,119305065365576),(1138,727940178934488086356751859717),(1139,200118431686700),(1141,69823350833184),(1142,119303454752808),(1143,1139534415615606868),(1144,119303454752840),(1145,119303454769224),(1146,743129676201041940),(1147,16980386011),(1148,1139528361589768256),(1149,8117549295912521154708),(1150,7933005284632488460420),(1151,1139532216055480440),(1152,572010484829118496),(1154,105016045478050),(1155,8117540287063462060180),(1156,1153045214430568608),(1157,53331616145440),(1158,139104663568468),(1159,139104663273524),(1160,262470492037476332793191841836),(1161,3837251565841264443409),(1162,2535529008627506978150144409042976),(1164,119861063303365),(1165,9445746397716005167305),(1166,1153060607593439420),(1167,1153060607593390268),(1168,9445881522746249461917),(1169,119305065381960),(1170,77078356160941475810156706),(1171,140751247319216),(1172,88521222914112),(1174,860284847150874779),(1175,69825498669118),(1176,77380587521269540660576461),(1177,109959283810356),(1178,85768417050657),(1179,1139538264241840292),(1180,563017030140600349),(1181,954848891298807869),(1182,7969952819276588228756),(1183,972894631594893460),(1184,4685968447862754230310),(1185,1099005867595538637),(1186,1071984268421759057),(1187,73752592523266991143714902),(1188,9408884439714115428528),(1189,123709621600308),(1190,572010484829143110),(1191,9335034403677772824780),(1192,65894242622850078675615876),(1193,69825498456112),(1194,126457193283751),(1195,9445881522749001547998),(1196,70122309606510825361022997),(1197,2150190453584585897409895756611588),(1198,9002970490152766119957),(1199,69827377741889),(1200,1067421839351357493),(1201,1751958533525987372),(1202,139102583947304),(1203,77380661366798127675728034),(1204,9076820523440800456902),(1205,53330676531248),(1207,436900846605959197),(1208,571992889958408224),(1209,122604070346817),(1210,69827377856604),(1211,954875284611965093),(1212,8486484173537817460935),(1213,1008885487811174433),(1214,562985691106377760),(1215,139102583947384),(1216,36875705900513246224834593),(1217,9445777924561388830893),(1218,69825498677280),(1219,38388006918186353922916405),(1220,563017029805252677),(1221,32947139699609123953328172),(1222,648571678091714612),(1223,67623992074260),(1224,563009333223923732),(1225,68725651431484),(1226,563000536661000252),(1227,1148544912935469256),(1228,382843355278901268),(1229,9261238420729274294334),(1230,117654724190272),(1231,572010483352510493),(1232,108307600261140),(1233,69825297104947),(1234,959380530956247174),(1235,1013431426489106472),(1236,563003286044188704),(1237,2150158270771006118244577152737324),(1238,69823350931488),(1239,139652338819167),(1240,62870636653085369849487502),(1241,53332153073729),(1242,571993587560425658023180025988),(1243,563000534983155732),(1244,572025878662783005),(1245,7674624745369370738828),(1246,14942340133497879494722),(1247,1139533859148005463),(1248,51133398310982),(1249,7674566190327676371077),(1250,1139529467276443805),(1251,382841706011574301),(1252,562999987039543368),(1253,140202833797333),(1254,53332488675393),(1255,9408852909568585605265),(1256,631423777164660360175984369734),(1257,67626274054214),(1258,563003285574426656),(1259,563003285574426689),(1260,563017027993190445),(1261,68010194893611054185111712),(1262,9002984003701568995476),(1263,69827176415297),(1264,69827176357953),(1265,4686036001855420047430),(1266,562997787881807901),(1267,4058752127208035762198),(1268,572025878461538351),(1269,9076811514592278274246),(1270,118761685827731),(1271,69827377741871),(1272,1148557009576493229),(1273,314470321470415540720478142508),(1274,3837386689776091471910),(1275,1153045214564909201),(1276,77380587521266241387438240),(1277,9445746397715736682656),(1278,9445746394417134690464),(1279,463922444504735766),(1280,1139534415213011092),(1281,8707854109071897624645),(1284,1035937873579024425),(1285,85770296107069),(1286,140754468946108),(1288,54432000286740),(1289,68726725271643),(1293,127008023036070),(1295,17114652870),(1297,69827377684545),(1298,116558702747783),(1299,463918595878494230),(1300,32040297616812779986280454),(1302,69827377872958),(1303,77380661402821425928437922),(1304,1130537662727880868),(1306,10134519848),(1307,10134519860),(1309,382843355748802580),(1310,9445881522749001416894),(1313,53332488708128),(1314,1148538315999994054),(1317,572010485097603104),(1318,9445881522747390746814),(1319,53332421550112),(1320,9408843898520101027960),(1323,65289669037080275546341511),(1324,119860593524800),(1326,563017029335531597),(1328,8523595835),(1329,16912310332),(1332,68725651243067),(1333,69827176046639),(1335,69825296998447),(1336,91883048187080092137390096),(1337,32038895664264827462058000),(1338,68726724976693),(1339,262470492148165809933201719312),(1341,1148557008100319422),(1343,68725651152941),(1344,14942227534160608165904),(1345,68725651284027),(1346,3837386691975785865248),(1349,69825297129531),(1352,1148544913740849353),(1354,572025876515348512),(1355,108312969494662),(1356,68723839295520),(1357,85771571437601),(1358,122604070346814),(1359,563017029805056045),(1360,9408947493956987895931),(1362,9445804952206936744081),(1364,14647012043646870560774),(1365,5111771402567281864138860839272596),(1368,1148557009576755388),(1372,14905446628855839596585),(1373,981902380337037398),(1374,9408852905719624155286),(1375,9408947493957323702462),(1379,1139532215585316984),(1380,53332622778385),(1381,113261375807631),(1382,119860794826872),(1384,9445746397714998100125),(1385,563017029805154349),(1387,563003286043754525),(1388,8389484597),(1390,70125667467949770584162437),(1394,8560262142083443769477),(1395,999917878962102407),(1396,123709958054086),(1397,69827377872990),(1398,66498484090639526938181777),(1400,3837359659931050475552),(1401,563000534513369133),(1402,4021732521227411881988),(1404,468430992672694351),(1405,16912982191),(1408,42374132388109497791028127430919815206),(1409,563017030878896181),(1410,572004986935435337),(1412,515044718053547161499015979150),(1416,122601385640006),(1418,4990042282926429514369593045598345),(1421,1153060607593250989),(1426,53332488675408),(1428,9076770979996407218326),(1429,1153052362329686097),(1433,563003285842878496),(1434,563000535318634528),(1437,1022430378534166662),(1438,68725986992195),(1440,990910679573217428),(1441,9445746397716005183689),(1442,68723839320093),(1444,9408884439714182586569),(1445,1153061709118496990),(1446,139103322210492),(1451,140754468946140),(1453,1153061707440578750),(1454,103912372183072),(1456,972891882211819653),(1459,53332622876701),(1461,69825498677277),(1463,53332622811168),(1464,119311306784854),(1467,66498889919009148548333701),(1468,9076770979996205965462),(1469,1139548709065031835),(1470,9002984002601856114836),(1474,999917878962151559),(1479,292763116192899092),(1480,139102651064477),(1481,70125667499474967975755911),(1482,968378385436033174),(1486,77380661308244735987212496),(1488,9445804952206936891567),(1489,1013428677844263047),(1490,1144037465621504206),(1491,69825498456124),(1498,562985691106394148),(1500,7563957791726800871560),(1502,572025879535558743),(1503,436884902144081949),(1504,65289927291497307614773383),(1505,1107983376009314367),(1507,53330676531260),(1508,9076798003793396162710),(1509,69823350833169),(1510,563003285574426644),(1512,990910679573217476),(1516,117112082866324),(1518,990909030104334484),(1520,139104999973084),(1521,1008926177124515936),(1526,563003286044024861),(1527,122060287959187),(1528,1153060608398721200),(1531,12685009052),(1532,7933005263191206428817),(1536,562996686692458525),(1539,563003286044188737),(1541,120960574890117),(1542,105007723020320),(1543,468426593351049284),(1544,563003285440184340),(1551,468400752277233669),(1555,562985691710398512),(1557,1099008067021586604),(1558,563017029469773901),(1561,292763115857453076),(1562,572025876515299376),(1563,68726725238869),(1564,35738154827823),(1566,534850247008262334054359171206),(1567,292768064666411025),(1570,4021858607171692167176),(1572,1153045214430568605),(1586,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506578 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a741ee82df0cf1 0x1fb4109823885bf 0x1ee42e786ed0d26 0x13ec38442398d3a) (w 0x8e424d44fb9026 0x1a4224dc81f0b16 0x282c331861b181a 0x5f4317818f1042)) (q (w 0x252c2918679032a 0x1d3c473460b8d3a 0x12433286a303fa 0x2654076802f116a) (w 0x282c2a181a50692 0x1ee41c184df1042 0x12943cb869d101a 0x16a45c280da805f))) (q (q (w 0x36c1a489ea81db 0x1d2427a872c834b 0x18bc07681a5071a 0x1a7433c819501be) (w 0x252c34e867881db 0x1a7448d41a5902e 0xece12b83b28a87 0x24422d4ca231045)) (q (w 0x61c4c246118a12 0xcec0488c3c8cc7 0x2b72398c4690d47 0xcec196876d0812) (w 0x11a45e4842f0b86 0x1c0a204c7b908d6 0xfa429d4703896a 0xe042d98c368f4f)))) (q (q (q (w 0x18ac38b47db8eae 0x212e04f89ba9007 0x2ba243fc6cf1221 0x2d32446c33f0a42) (w 0x22342f5823d847a 0xbaa474c81f0e0e 0x47c2a382790c1a 0x25cc40542eb8b6e)) (q (w 0x36c41187b905d6 0x47c23d81ef111a 0x205c47488210c6a 0x23a42d4882085d7) (w 0x205c17588151016 0x204c25a866285d7 0x21fa2d4c2eb1046 0x1dec57881fd0eb2))) (q (q (w 0x292c14d825305f6 0x203440d8971042e 0x63c40888130ad6 0x208c0c78933030e) (w 0x208214dc81f05d6 0xa6e405829b0b52 0x208431d89e11015 0xa6c06f88150e0e)) (q (w 0xa6e3f78823103e 0x1a5a175c61d0d2d 0x16a630d841b1622 0x1bb434e884701b5) (w 0x1944358487f8b9e 0x156431584d503f6 0x30b226ac5970bb6 0x140434b83250c72))))) (q (q (q (q (w 0x107425a845b09f2 0x205c2d484d51026 0x173c50f887f0636 0x1ee41a685971692) (w 0x205414d86351036 0x156440f87071042 0x16e410c8560864b 0x7141a383d50ca2)) (q (w 0x1bc2ca8a1f132e 0x1ee42ac8635050a 0x24cc3f4862b0536 0xa6c2e7881f064a) (w 0xc9604b829a80df 0x8dc1d88219008d 0x194406d80a502b2 0xcfc09781310256))) (q (q (w 0x236423881c50afa 0x193c30d87b90c3a 0x12d43308a0b052e 0x204c349869d102e) (w 0x1a5c31c806f00da 0x208440586350b9e 0x1bc08f829b05e2 0x205c603880a808f)) (q (w 0x208402384f90a46 0xa6c036881305e2 0x301c40b404780de 0x2632052c4f90a46) (w 0x61c24c853d0476 0xa5c50580a702b2 0x4ac328866101b6 0x12d419f812f0262)))) (q (q (q (w 0x205c23881c5038e 0x186c31c864f0c3a 0x9e434986970d3a 0x2084408880b014a) (w 0x1ee42e782f1064a 0x11c3dd829b0c6a 0x37c409404780de 0x8e2023c06f008e)) (q (w 0x17b43bb406f8b2a 0x36c2df815b04ae 0x1bb434e806f0a4a 0x44409d40a5902a) (w 0x29dc1e3817b02f2 0x1bdc41e84a90da2 0x14e44d98bed16de 0xb9412782431532))) (q (q (w 0x29440b81870a0a 0x1b440a87071042 0x7f4406881b1026 0x301a036c81f0fde) (w 0x293c54c86c70c22 0x12642f940a5830e 0x208434c85bd0cea 0x90c14b85cf014a)) (q (w 0x206c17282e30482 0x1fbc0c381fd101a 0xafc466880b00da 0x1ba052c29b008e) (w 0x1b405d88150a46 0xafc40f88cd1016 0x29440b829b008e 0x3b40178548808f)))))) (q (q (q (q (q (w 0x19e430587ed032a 0x47c23d849b03de 0xbe31b80470d3a 0x11ac31189551195) (w 0x4dc08f847b15d2 0xbc31b804703d2 0x2a0c52e89f280db 0x1ddc0cc854b094a)) (q (w 0x230c28889d90bda 0xb2440687ef145a 0x11c40c863b08f6 0x7bc3f6802f1046) (w 0x47c23d846b0836 0x2fdc12c402f8c6e 0x237450685f300df 0x15240ca85eb0686))) (q (q (w 0x20840ba867913ee 0x11ac3f6861b005e 0x18dc08f847b03de 0x2082017c06d0a5e) (w 0x13e429789730316 0x6da036c5231046 0x12443c880a58e3a 0x1b401740a78b36)) (q (w 0x63c6038820805f 0x1022036c02f102e 0x11f403684f90b36 0x17da036c637023e) (w 0xb244a98ba70402 0x85c527880d039a 0x14e42528c071042 0x20640368811030e)))) (q (q (q (w 0x36e0178817008e 0x2de25284b5016d 0x89411581f90cb9 0x244416282e50b66) (w 0x1c9c3aa8a99166a 0xafc09c8a0c81db 0x2084324869914f6 0x142c41180b701da)) (q (w 0x85c48580db09f2 0x1b440883f3149e 0x206c0178817030e 0x207c0238819101a) (w 0xddc4eb8816805f 0xbc40a87070176 0x11f4398402f903e 0x2de082885280db))) (q (q (w 0x1c1c4108a231029 0xbc40f881301be 0x44624086fc81b7 0x1812097c4a50199) (w 0x129440a85310c56 0x204c06f87071042 0x16344e689b3103e 0x204c06f8815103e)) (q (w 0x205409789cc826f 0x4dc408881301be 0x4be01780471032 0x14f209bc37b0701) (w 0x12f41568139922a 0x4be097881682b7 0x1dda0bac48103ed 0xab40cc82e7018a))))) (q (q (q (q (w 0xd6c1f384c70a96 0x5d417d8359181e 0x14bc406881b0902 0x122c25284f9025e) (w 0xc8c04c87071042 0xbc40980df102a 0x11c40c881f0b1a 0xd6417d8bd0818b)) (q (w 0x207c2c6854b07ce 0xc8c062817d1296 0x204c25280df102a 0x163427c812f005e) (w 0x31640f80471032 0x14bc06d81a51045 0x207c2c684f9025e 0x5d60be80471032))) (q (q (w 0x32e48784db0195 0xc6c42f86db1029 0x894115857a82f3 0x284c1e180ec82f7) (w 0x1be43ab85b30552 0x1b0c38a8a83166a 0x1efc088418b8b1a 0x173428d89e702e6)) (q (w 0x1d840c5837506f2 0x203440d86f90e8a 0x2cd4541852f1026 0xb92088c81f0b1a) (w 0x4420c5c23302f6 0x16340c588130c56 0x32c4108175103e 0x5e406288190f72)))) (q (q (q (w 0x18c409784f9069a 0xbc40980db1046 0xafc4e84111808e 0x1e5c50587bf0cc2) (w 0x5d40bc811109ba 0x20641a6858d018a 0x13e40658821008e 0x36c4118631025e)) (q (w 0x207c3dc802f1026 0xb8c15f86ea818b 0x282c330817f0c72 0x1cbc25284dd0f2e) (w 0x32c41080c51022 0x208c318812f09f2 0x1ee4017881301b6 0x32e27d8810818b))) (q (q (w 0x15e42e281b905d5 0x1b7a088c6310aea 0x36c411851f0a4a 0xbc409812f0902) (w 0x1efc15f811082eb 0x27fc3cb85ff021e 0x5f40ca8323117a 0x5d416f80cb0936)) (q (w 0x36c41180471032 0x20540978481018a 0x204c06f87071042 0xdaa062c81f005e) (w 0x36e605830f0932 0x1e5c0cc80fd0eed 0x1db422287dd063a 0x1fbc06d836b146e))))))) (q (q (q (q (q (q (w 0x1ee418d885f0b86 0x208440a842b008e 0x120440f84270e0e 0x204c06284290fda) (w 0x170c38440db805e 0x204c062842b0f72 0x110c2a540df805e 0x3f43bb81990266)) (q (w 0x1c1c41087dd0f2e 0x44640f8481084e 0x282c07e820d0cfd 0xe6417d81ab0f2e) (w 0x1cc1ae835b0786 0x204445e84f90222 0x206c3f7858f01be 0x106c0238819101a))) (q (q (w 0x109c3838821102a 0x10a43f6852f103e 0x36c0178813018a 0x43c51380ca81b7) (w 0x106c023881901b6 0x204c0628427102a 0x1b5440c40cb805e 0x109c40a841b008e)) (q (w 0x205c0178813018a 0x129422b40478196 0x204c28289cd17da 0x205c0238811061a) (w 0x205438388210196 0xbc40980c5084e 0xe7432e402f903e 0xbba023c4b90a6a)))) (q (q (q (w 0xbc40540c58a62 0xa401881da805f 0x32e25c8b248063 0x233a06dc18d02b5) (w 0x80429f40df89ba 0x24bc5308b6f0a76 0xb944d6854514de 0x27ea07ec2c9030e)) (q (w 0x24142f941118a4a 0x14942ea84010d26 0x283426784df1576 0x19243e88be10b6a) (w 0x56e292859c825f 0x5d626784df1575 0x2aea0bcc39f1311 0x24c20c7c51f0a4a))) (q (q (w 0x14a452841a58d3e 0x7de08e86f4839b 0x166281881d00b1 0x80644883771105) (w 0x29a2119c8e70881 0xe8457a42378542 0x18bc2938bc88473 0xb7e26c89068537)) (q (w 0x2b92175c5231169 0x19a177c5990672 0x2ec44243258566 0x2ec3d043999126) (w 0x2ec060439d8f46 0x11fc16f40c19576 0x222405d887a85bf 0xf561038274873f))))) (q (q (q (q (w 0xfce25a84bd0f41 0x221a1a5c34b1111 0x6ec1614409937e 0x25644ca42c392e2) (w 0xc5618a80168887 0x9bc222c5fd1605 0xa9c46d4457854e 0x11fe207855288d7)) (q (w 0x9c224cc2ab0df1 0x90c41e4445888a 0x61c54c82e70492 0x134400b449b8a0a) (w 0x2f341bb44d589c2 0x21417b44db81e6 0x26da27dc133016e 0x110e25a82a70886))) (q (q (w 0x1e6424988a30a99 0x14c6214855a8a37 0x254229fc83f15c9 0x774403455b802e) (w 0x84405541dd8fe2 0x11fa055c0d3019e 0x3cc4164197832e 0x742ad42119056)) (q (w 0xac42b8865e88ff 0x15440ca84f48ab7 0x13d61c683830a92 0x65a081c4dd0205) (w 0x13a4085419789c2 0x15d629380f88ae3 0x27722cec5050ff9 0x41c47d45a9862e)))) (q (q (q (w 0x41c49e45eb88ee 0x41c2738b408bef 0x182e0838bd88c0b 0x15442a98525134d) (w 0x3e428f854c8aa3 0xf742a88401134e 0xf141e689108aa3 0x11c10482cd02ba)) (q (w 0x230c33085390a6a 0x298425a863b12ea 0xccc5e0415d8a16 0x18463a0853e879b) (w 0x245207ec50b01f9 0x1ef42ba461d841a 0x18bc3da85e3124a 0x19e600584068aeb))) (q (q (w 0x1236241830d0919 0xba349c5991291 0x1ac63f88697854e 0x27f407c84df0d71) (w 0x69620681a48d73 0x1b0e2eb8ba10d1d 0x1e9a36ac4f90a8d 0x12f44db45018a02)) (q (w 0x139c189844a8db7 0xa9c4db4313820e 0xe34293873e8dbf 0x15a436282708dd7) (w 0x15a617182e7044e 0x156a362c4a90a71 0x1824518455b8c06 0x70631581c08deb)))))) (q (q (q (q (q (w 0xa5c0ee85bb05a5 0x3a44c787ee85a7 0x1d3c2d987730cbe 0xb8c173824d12c6) (w 0x2004240832f0eea 0x26b4404869d072e 0x6d2169c7f905a6 0xf841738b0303fe)) (q (w 0x11ec37541b58546 0xf862cd837083ff 0x1bf61e283ab06b9 0x196607b865904e9) (w 0x9d2383c1631165 0x18ac2d24709835e 0x12622d2c473084e 0x13444e74499853a))) (q (q (w 0x540f5471d8a3e 0x1cc615989b68e5f 0x1cfe26784df0659 0x9a23a2c8bd10c9) (w 0x149c346476d8566 0x19a346c62f0c9e 0x6bc15881d50406 0xdde07983768eef)) (q (w 0x31121ecc52307b1 0x1afc2a94797835e 0x166c2af47a793fa 0xe123dcc3090b6e) (w 0x16ca3ddc10501fe 0x198458187bf874a 0x5fc3d147e9854e 0x60e0c187828fdb)))) (q (q (q (w 0x1efe0ef87bf14e9 0x1fc4404846b0cf1 0x267c3d6446b8ff6 0x202e2fe865e8cf3) (w 0x5a42e184830fe9 0xff423f45c3886a 0x10d421485c3075a 0x1b6e15986da8b87)) (q (w 0x12362e1859b0919 0xbd21ffc3ff14ad 0xda61b983690112 0x1e922e1ca9b0a79) (w 0x134c2e188d50e62 0x10cc1a68089003a 0x129449f80e90c16 0x104c06683ad07ce))) (q (q (w 0x166c1b483fd082e 0x5a421a862b0752 0xc34241848d005e 0xbe414484f28b87) (w 0xeb420985c30722 0x3341d4859b06d2 0x10d4241848d0c16 0x336186862b02d2)) (q (w 0x11fa0b4c2d90d1d 0x2afa144c42b0852 0xa9c222430d8c26 0x21e04383fe86d3) (w 0xae0a5802b04e9 0x1f8a0a5c377080d 0x288c0a543a9819a 0x2bc1f580c6875b))))) (q (q (q (q (w 0xd7c37687e2815f 0xe5c17f83f101f2 0x1252063c7f700f6 0x4d4211863d0962) (w 0x25405780c71222 0x1bcc5ad82ed00f6 0x89c12682bf1532 0x66417382e30eea)) (q (w 0x202434e855102fa 0x2fb43fe88ed075a 0x20040a587f1055a 0x1e543fb84330fe6) (w 0x2564e5880880f7 0x2be46182c90fe1 0x4b40be88570fe1 0x1b5405740c7805e))) (q (q (w 0x1e5404a80c7100e 0x109c0a94095884e 0x2562398095015f 0x42404280b30155) (w 0x1ed44d28199020e 0x25f2055c4030706 0x52c01787f102fe 0x9043ca80950ff6)) (q (w 0x31e0cc840301a6 0x4fc12081ed1611 0xa940bf80e705ce 0xe0c3f887ef04ca) (w 0x10ac51a8795071a 0x31c042808b0716 0x66405584030f6a 0x7b414a8010818f)))) (q (q (q (w 0x39c3f7813f08d6 0xe2c51a842b04ca 0x1982069c38d0f6a 0x1fbc152846b1542) (w 0x4cc13f827d0fe2 0x152c25280d30116 0x31c1f183e50166 0x2543fd814b0f2a)) (q (w 0x2ae0cc80ab0806 0x2ce31d89e10fe1 0x2ac06f85251012 0x100c04a87fb0296) (w 0x31e39688088157 0x1b02069c69d16b5 0x202446d84c50962 0xb8c12682bf01a6))) (q (q (w 0x1fc40ee818901ae 0x1e541df87f31002 0x2543fd814b0152 0x31a055c0ab0eea) (w 0x2ac26e80c78166 0x2ae04a87fb0296 0x2543fd80c70295 0x202206bc4dd018f)) (q (w 0x198446d863907ea 0x33403d84f903ba 0x35c06384a50752 0x1fec054814b0156) (w 0x2cc0a540ab812a 0x1f12059c0950ff6 0xbc07486b1036a 0xbec01480770896)))))))) (q (q (q (q (q (q (q (w 0xc8c1ac835d0316 0x1dd437687ff0752 0xf9c206841901f2 0x2ac4d387f31002) (w 0x1a742a8817d0fe2 0x1fec0a580b31012 0x65403d4029812a 0x1fdc014854909f2)) (q (w 0x2ac4d380950ff6 0x2cc404869d0aa2 0xb7c08382d28053 0xa42a1851f01f2) (w 0x202434e855102fa 0x52c21987f10166 0x2ac4d380950ff6 0x14435740298902))) (q (q (w 0x24441f6825080ef 0x2a644b182270df6 0x25f41718b6f0d8a 0xa9c0c389b3036a) (w 0x1fcc40087f10a0a 0x1fbc01487fd0296 0x20043528bbe80f7 0x2bcc07880290ffa)) (q (w 0x12f415386db04d2 0x19842fe80290ffa 0xa9c01487fd097a 0x18ac5be40958fe2) (w 0x14a429380f90157 0x109c23b81070e8e 0x2543ca807b0ff6 0x27a449740959012)))) (q (q (q (w 0x1d544c586ab09fa 0x196c2d986730e9e 0x31e2858a608167 0x41c21384a51681) (w 0x1ff404a89b90f2a 0x1ec3fd84770052 0x198415387f081af 0xbc04a863b01ae)) (q (w 0x2ce10480b2812b 0x14f406d83c317d9 0x35e25e86610c7a 0x37e3f9880101f9) (w 0x20242ba85e310b9 0xa406f87fc81cf 0x201c03d87fb01ce 0xa640287f1012a))) (q (q (w 0x1ae203dc299055d 0x11ec47b82970a1e 0x37c3fe869f169a 0x257c1bb88070ff6) (w 0x2563f880290ff2 0x25d402382830165 0x18ec46180dd096a 0x1adc60388068167)) (q (w 0x1fe404a87f11012 0x11ec2a440e78052 0x52e291840d026b 0x11ec0ff872d01f1) (w 0x148c2b58b430c5e 0x20240a5c69d0296 0x54e07387fd012a 0x1fe40c5c0bb1009))))) (q (q (q (q (w 0x62c3fd41dd8052 0x1fe407387fd02a6 0x1a7c2a740e78052 0x1a7442380f882a7) (w 0x3842ca85cf0dda 0xa43fc80bb0ff6 0x8f4403418b900a 0x8f607e87f08413)) (q (w 0x1ff40148c070ff1 0x1adc0c587f1100e 0x39c3ff80951012 0x39e221802e812b) (w 0x1fc440380290ff2 0x93628580948317 0x62c28586b71011 0x194c0fd418b812a))) (q (q (w 0x3e431985590d92 0xcfc3da85b90b6e 0x94631985590b02 0x1141b082191855) (w 0xa4128855f0ac2 0x86631985590b02 0x13e4128c47b0a8d 0x18340c587fd012a)) (q (w 0x17942a642198432 0x1e5423d81950a96 0x1fe404a84f90f8e 0x8640c587fd0052) (w 0xbc0c587fd0412 0x11ec229418b8b2a 0x1a0c29b88068413 0x1ffc2e482cd145a)))) (q (q (q (w 0x9343fe42198316 0xfbc1ac42198432 0x3d4386427d85fa 0x271c30181a284ff) (w 0xd8c4bc41a381ea 0x11ec30d84670a92 0x1a7c5f086070c96 0x13e42da824d0ffa)) (q (w 0x9360c5834d012a 0x10841af83271551 0x110421c87d313c6 0x16344ba88e70b66) (w 0x15ec027835c8507 0x1a844f983c90786 0x1b9c14184bf0916 0x126437786f30eae))) (q (q (w 0x13e2c6829d0556 0x262c19583cf0d9d 0xa0c16489d88507 0x19c10688db097e) (w 0x201c31d87f1009e 0x20044028219049a 0x25401487f90fe6 0xe02027c18b0ffe)) (q (w 0x7e210cc5110a32 0x2d0a126ca6b044a 0x1ac440342838d3e 0x104c2a5817d135a) (w 0x142c3fe84790506 0x1fdc3f8809509f2 0x250c196404f809e 0x159401b836f06e6)))))) (q (q (q (q (q (w 0xc44216861f0c1a 0xbda01bc7b50b36 0x1ed4217803715ce 0x13e42a3809509f2) (w 0x262a01bc47d012a 0x9a410682070c42 0x2004153819d1326 0x1fe440384b50fe6)) (q (w 0x3b2103c7f70052 0x1fcc40084ff030e 0x1fe440387f1096a 0x9c3d440ed8052) (w 0xd7c2208421064e 0x18841f7827d01b6 0x3b425a837905fa 0x201c402858d040e))) (q (q (w 0x62c3ff80950fe6 0x1fe401b87f70fe2 0x13c40486b70052 0x1ff201bc0950a12) (w 0x13c40480370296 0x167201bc18b0ffe 0xdc3fd80950176 0xde40280290ff2)) (q (w 0xba027c9e506ed 0xa43fc87950f8e 0x5f423d83d8812b 0x1e2434d82bf05c6) (w 0xa43fc80bb0ff6 0x36c224880881b7 0xdc26f84cf01f2 0x1e544028095100e)))) (q (q (q (w 0x36c152802e81b7 0x236a06dc7950fe2 0x201c01b84a50d2e 0x3b606d803709c6) (w 0x134407c869d07b1 0x65423d803709c2 0x7743fd80ed1012 0x98206dc7f101b6)) (q (w 0x18840ce81b30dc6 0xa9c06e85fb04d2 0x2bca076c6df01ee 0x374076814b8bfa) (w 0xa43fc87f1054e 0x1ff43fb8037094a 0x1c32076c02f01b6 0x1fe40c5c0f5054a))) (q (q (w 0x3e20d9c7f10052 0x81e26b84eb0bc6 0x129401781b30f2a 0xddc3fd8807006e) (w 0x3b601487f901da 0x8f20d9c01b0ac5 0x36c3fe87f31002 0x23d206dc0ed1012)) (q (w 0xec4017856701ea 0xa6c30f84ef076e 0x1fe423e811f0a8e 0x189c4b2879501b6) (w 0x13e4014803709e2 0x1fe406f880912de 0x1e540c680290a5e 0xf0c153861c8053))))) (q (q (q (q (w 0x3b4103880681db 0x129429e85390fe6 0x20240148187006e 0x1fea014c02f01be) (w 0xdc2528029139a 0x7743fe40298fe2 0x134407c40df8052 0xa43fe803709c2)) (q (w 0x25604a880681db 0x11bc08c8b610e95 0x1cfc07c811987f6 0xdc3da84df099e) (w 0xa43fe835308f2 0x25406d80df0ff6 0x3b41968118812b 0xd4c04a84e109a2))) (q (q (w 0x1ff406f87fb08f2 0x1ed401b80db0052 0xde20782088053 0x247a04ac5930e79) (w 0x4b44bf40db89be 0x3b628e882681bf 0x13b207cc3490cdd 0xf4208cc72b0cfe)) (q (w 0x7761e285c70a26 0xa745418437055d 0x20f44858722840f 0x8f62ca85f48413) (w 0x1da130c28f0579 0x9e1af8359004e 0x224a03bc4b51321 0x277a079c88501e6)))) (q (q (q (w 0x4bc4498b570c72 0x1fb213ec82d0d3e 0x20b413e828389c6 0x904475427d89f2) (w 0x224c4d6882c851f 0xa5614b869f025e 0xa54206827d02a5 0x16ac1d9818282a7)) (q (w 0x192c32681531576 0x20b434f87d116ae 0xa5414182950b6a 0x5f45ae4153905a) (w 0x4bc449882d02a6 0x171434141538d3e 0x5fc164828f0be6 0x5d431c87a30802))) (q (q (w 0x54c5a68a0d09c6 0x1a7c09785b51126 0x664484412f905a 0xd14070849c82a7) (w 0x187c03841758c66 0x60e50d8a0880e3 0xdda133c2671369 0x141443c427d8e06)) (q (w 0xa3e06688728507 0xa5615984bd0cc9 0x11f422a855704cd 0x2a4419c896884cf) (w 0x139455d429d8c5a 0xb406c42bd892e 0x210c0d583b4805b 0x36608b811b0046))))))) (q (q (q (q (q (q (w 0x1e0c3c580bb0f01 0x1e4c05d80d8822f 0xb4e0c3897a8237 0x19da06dc69f01b5) (w 0x189c40742ff8dea 0xbce00a82f286bf 0x1b121b0c69d1739 0xa9c3ae4363841a)) (q (w 0xdce31b8bc286df 0xde63b182f30c2d 0xea61bc847703d5 0xea43b380a9104d) (w 0xde41c283910716 0x3f43ae43a98ec6 0x9543b282e90e86 0x189c2da85670dca))) (q (q (w 0xeb63b182f305f2 0xeb43b5847b03d5 0x1d8c1c883a9129e 0xde61bc838b070a) (w 0x2da0c7c523031d 0x1a740ad40b78326 0x5160a2837682b7 0xf320e0c3830381)) (q (w 0x18bc375438588fa 0xe464d483768717 0xbaa1d4c62711a1 0x18bc0ff42eb8d3a) (w 0x5a6318816883ff 0xdda195c59f0655 0x16843ac43ad9392 0xed62cf898a8763)))) (q (q (q (w 0x9321dbc47d0d45 0x3c4015424d8456 0x10e00980428057 0x13ea1e2c63b0b61) (w 0xca40ee43c98326 0xf3627c8c0683bb 0x1dac55e895f0ec9 0xbdc17a8379180e)) (q (w 0x1e4c23884f90eba 0x1d4422a82f705ea 0x1e5c03343cf8c6e 0x12a452143d18562) (w 0x16542cd81c887b3 0x11ec3b541c9879e 0xde43ae81eb0886 0xbc21f862b0ea2))) (q (q (w 0x72617c82f30392 0x20a40f5c0cd1055 0x11f41e68466879f 0xde400587670c5e) (w 0xa21e6c2f505ee 0x1da43ae83cd0b1e 0xbd617c82f500aa 0xbd617a80cd0ea1)) (q (w 0x9d21e6c36f06f1 0x5a21f2c26912ba 0x177c2dc865f0c72 0x6b42b385af0bce) (w 0xf34315843f07ca 0xbdc1bc82f905e6 0xbcc5ee4169802a 0xf36083801505ee))))) (q (q (q (q (w 0xf34252836f0cc1 0x1d9431d89b90046 0x7220b4c37902d2 0x1d320e4c767002a) (w 0x118a1b7c593019a 0x9d4138820b0362 0x8c22782b301d2 0x5a43b581ab0902)) (q (w 0x543b482f70646 0x18ac3a6843f0b2a 0xbcc3a182e9019a 0xa41b7837905f2) (w 0xbd2011c02f0392 0x1d340ae876508b2 0x1d0c174858f0b26 0x5a61bc80230ea2))) (q (q (w 0x1d440b4800b0391 0x2ec0e441698046 0x8c3a881690ed6 0x4e2011c85b0052) (w 0x4e629e83c3041a 0xf4a0b4c2970441 0x11543f288711246 0x6720e4c38d0706)) (q (w 0x1484076420d896a 0x88634c892081db 0x342174c9bd0ded 0x6da02fc0d500be) (w 0x1f4472403d807a 0x1f637482ed0002 0x261a06ac0a910c9 0xe8c08542f38592)))) (q (q (q (w 0x187c2c484688217 0x18bc05e83390c46 0x47c14d42f5823e 0x2f8c294854685f3) (w 0x21e4443842705f2 0x221c08384270156 0x18ac55542f990f2 0xde6066886886df)) (q (w 0x1aea1c1cba51681 0x1272184c3090b36 0x18cc0fb834500e2 0x1840328b2880e3) (w 0xd161bc887880c3 0xed4101897d005d 0x19c08c81891092 0x278c0ee850d055a))) (q (q (w 0x225c42483450646 0x226c204889d0016 0x2b4c1da406788aa 0x278c03384c712ea) (w 0x18ec1a283230a1a 0x225c42481dd0016 0x115444d8409113a 0x218c44e4067905e)) (q (w 0x21e420e84550812 0x19c2c68869019a 0xbcc41740679136 0x22740338849005e) (w 0x19e44d84550812 0xa9c01482431871 0x102444e882f005e 0xaba101c89b08aa)))))) (q (q (q (q (q (w 0x59417142af8542 0xd1651388bd02e6 0x287c2dc8651068d 0xa140e281c71006) (w 0x11543ea8345112a 0x19c44f8631105e 0x22521a3c0cd10d2 0x227c13d8285068a)) (q (w 0xd1a13dc82f00ce 0x102444e882f054e 0x3ea1a3c89b08aa 0x9240da8c1f109e) (w 0x7d412f83a50656 0x5c45da845704d2 0x164c13d8347035a 0xa9c10180cd10d2))) (q (q (w 0x226c204889d105e 0x5c6014887908aa 0x282457c83290551 0x1c9c38c8869112a) (w 0xe943aa80cd1006 0x19843f481ad0b5e 0x108c5da87331606 0x5c430185fb0bfe)) (q (w 0xa444b884910f2 0x102444e882f054e 0xa1a0b8c4551136 0x4212fc1af04d6) (w 0xcac0e281fd0ca2 0x1f5432b825f03ea 0x6bc174425f912a 0x13e412f84571162)))) (q (q (q (w 0x265418d84bf08b6 0x25642e78285143e 0x10742c5858f112a 0x212415381710016) (w 0x80c033889f112e 0x102444e882f0052 0x19e017889b08aa 0x26dc15783a50655)) (q (w 0xbc1538c3306d2 0x20bc101802900ce 0x115444d8409113a 0x5c62fc865e80cf) (w 0x1e92101c55906bd 0x134c43c425f8576 0x29341d386b70346 0x9ae20485270d1a))) (q (q (w 0x2f8c3de81a310f1 0x97c20485e304d6 0x20bc017826b17c6 0x227420485e30c92) (w 0x97e13f882a8347 0x1e6414b84a509a6 0xbc2f186b7033e 0x1ef412f426b84aa)) (q (w 0xa5c252826b14b2 0x178c35b819f0f32 0x8a0cfc255005e 0x5e00b801d0042) (w 0x1adc010c4df099e 0x9642f9425f8bc6 0x22d2135c5dd0cda 0x91c3bd427b9636))))) (q (q (q (q (w 0x9ae5fb826a848f 0x7fc1b0872d0171 0x1f0413f40b988f6 0x100427a42878f5e) (w 0x1e441a980228577 0x165442342e98ada 0x5ae109816a8653 0x1aca109c5cf0bea)) (q (w 0x147c2a743478802 0x16fc2f9435f899a 0x166c4c143a3881a 0xf0e4ce882a874f) (w 0x9a033c067110d 0x952013c0ef086e 0x4e429c43cd8e22 0xf4e56c88ae8273))) (q (q (w 0x21041f9893b0271 0x6a61f481a88273 0x68e44e86990345 0x5a0f3c1e7059d) (w 0xafc2b741a5834a 0xf960978200859f 0x178c2de80210ce9 0xa4c25143eb8d3a)) (q (w 0xfac2eb801703f6 0x1e243f385e301b6 0xfae270801683f7 0xaec0ca8485002d) (w 0x148c34e847b03fe 0x1d2447786b683ff 0x67e0cf883887e3 0x5c29384d704f5)))) (q (q (q (w 0x1a642f182210e22 0x9ee2f180208443 0xda6157832b06d1 0xa5c15382550401) (w 0x110c1e6820087e7 0x4e21fac0150f46 0x4e641587a1031a 0x2a64171837b1355)) (q (w 0x2dbc0da897d0d8a 0x21f414181871366 0xfee15388791082 0x220a1aac18d06a9) (w 0xea435b41398272 0x101e206801687ff 0x2d2c30c82130a66 0x1026376869d0a46))) (q (q (w 0x10a617288c705c5 0x2bb2215c1bf0129 0x6c3e244358326 0xbd40e3823a887f) (w 0x1de4050847d0122 0x37217ac7991052 0x1bca06ec2a10c7e 0x1c04086a7046e)) (q (w 0x15642cb8704888b 0x112e60f85408893 0x25f2227c7df0411 0x242c3934453830e) (w 0x21ca10bca4f042e 0x10f222bc79f0442 0x6c00184210606 0x5cc02b8b6f022a))))))))) (q (q (q (q (q (q (q (q (w 0x15e38a86cb000e 0x20421e84b30605 0xe00180ef0842 0xc0e53d829d114d) (w 0x256c029817709f2 0xc44cc40538d5a 0x14a018c1b101ee 0x1c10b82bf00ae)) (q (w 0x229a029c377017e 0x29ec14e85cd0af6 0x12c0bb84f90a12 0x14c0ec804d00a2) (w 0x5433d845708fa 0x4ec37c8761057e 0x1ab4368870f149e 0x61c10b80030062))) (q (q (w 0x1c16082c50dee 0xddc05f8c650e2a 0x61c17383f30052 0x40e1404b8346) (w 0xddc05f86f700a6 0x124400b40018dd2 0x74c3eb81ad077e 0x5cc026829b0a72)) (q (w 0x45423e8029021e 0x14ec3eb83c702ee 0x418184f90a72 0x293c22b813b08fa) (w 0x540c3838f0006 0x1b2c37c8007057e 0x1bdc3688c650e2a 0xddc05f82c1058a)))) (q (q (q (w 0x601485930b1e 0xe44e82f11129 0xc1c7800107e9 0xafc025858b0b1e) (w 0x6017802906ee 0xbc15188510345 0x63417340018002 0x20b2001c2a50346)) (q (w 0x4025c377033e 0x121c5fc88688003 0x3192026c0490856 0x232a028c2c5087e) (w 0x1ccc0ea825b0372 0xa2c04a4053835e 0x121c44a8bf910d2 0x14c0288049009a))) (q (q (w 0x61c16987a5023e 0x1964173800702fa 0xa9c01487c7057e 0x13622a80bf0002) (w 0x2254029c09710d1 0x114c026858f0b26 0x114c03380010052 0x1ee400b404d8002)) (q (w 0x136026802e80af 0x6bc11c81a90769 0x21bc33282690742 0x43e25a8659109a) (w 0x107c0d4809509ed 0x1dc60884410472 0x8b40ea81b104da 0x43c15882a103ce))))) (q (q (q (q (w 0x45625a8081000e 0x20c409dc0971051 0x4540b9c58f0b26 0x115405f80290cf6) (w 0x6000804d005e 0x141446281630721 0x20bc0268001105a 0xe841954001809a)) (q (w 0x21344738664809b 0x8cc03b4115896a 0x8e42204177896a 0xcaa03bc4b500ee) (w 0x70e330865f097e 0x148c348861b04a1 0x74e15f869d0c5e 0x405d83e50002))) (q (q (w 0x1974252813483cf 0xe5c16082c50656 0x5c31c81e7081a 0x148c31786910c9e) (w 0x415f80d30d3a 0xe7c2e281e0826b 0x10fc11a868f0012 0xbc31c85f90062)) (q (w 0x211434e82bf0386 0xa400086310176 0x1a5c63282c50582 0x1a4c2cc816a8013) (w 0x104c34e85cf046a 0x79c09a800882d7 0x2600080bb017e 0x2405d81d31059)))) (q (q (q (w 0x193c02b40098002 0x1a4450486090c32 0x5431785230812 0x162c069869d0052) (w 0xe7c0b5886680af 0x542c7859300ae 0x148c51740578052 0x10209ac69d0c5e)) (q (w 0x30cc27080a101d2 0x5fc0178117073a 0xaac17387cd02fa 0x20b4014812f0402) (w 0x4d434e88b5031e 0x2ec02b800903fa 0x600a82bf0002 0xb8434b896b0345))) (q (q (w 0x1eac2bc40098002 0x11042fd85ff02f2 0x764580826d0876 0xc406e895b03aa) (w 0xa401784b50102 0x209400580bf0c5e 0xa142d78554826b 0x12d4014865d0b2a)) (q (w 0x1f3c18686090c72 0x20bc09a88310b9e 0x1da09ac0090096 0x43c136844106ae) (w 0x3744ad81d503b2 0x1de25a80810062 0xa1435781b90129 0xbd422581a90fb6)))))) (q (q (q (q (q (w 0x6141f380771062 0x20429c853502fa 0x209425a802f0f8e 0x2c05f8029105e) (w 0xe5c27c80090096 0x4d42938529002e 0x1c03b8830826b 0x44b540778052)) (q (w 0xb820b5c19f0346 0x16e40b441798d2e 0x27c12b810f035a 0x6144ad877903aa) (w 0x1dc29e803101ba 0x12d40408b3d1062 0xc601487c70f32 0x75404a826d0ac5))) (q (q (w 0x6a4142810f0372 0x47c01887b71052 0x2c05f801505b2 0xc60148b3d096a) (w 0xba03bc07909ed 0x2a943bc40318062 0x1a2416c81850b7e 0x149c29480170d16)) (q (w 0x5429a853907ce 0x20bc25a803109f2 0x4d4000816b02f2 0x20b44b588868063) (w 0xc600580010062 0x12c25a82b104d1 0x20bc0178029035e 0x1e32018c0310012)))) (q (q (q (w 0xa5c0fd85ed0ea6 0x23dc0d240dd85c2 0x43e291862f0e92 0xc4000801501b9) (w 0xc400583e50052 0x20e2000c00102f2 0xaec28d40dd84be 0x97c291869d08f6)) (q (w 0x5a62ca8408826b 0xbc06e87c70269 0x40058135905a 0xffc43940018062) (w 0xa42c98031812e 0x5ce0b9802882d7 0x20b420e84c9105d 0x240b9c85502e6))) (q (q (w 0xba450440098002 0x4014858f073e 0x104c4b341798012 0x5e42e7840910ce) (w 0xa42c9858b002a 0x405d80570d3a 0x168c53d40018012 0xb0410b86f68013)) (q (w 0x11f461e837080af 0x166c0488417023e 0x14402b804908ae 0x196400487af0f1a) (w 0x2fc00a82db05ae 0x1c1248243049e 0x61c0044051871e 0x15e10b84288013))))) (q (q (q (q (w 0xa4003800b017e 0x47c1db87e082f3 0x21cc0cfc59b082e 0x1e340c38179034b) (w 0xe3c02880090f5e 0x93c00580150346 0x132004c0290002 0x12d4106884d1506)) (q (w 0xc7c1ad404d854e 0x7d41d283b503a2 0x9244588a83040e 0x5e6153886f000e) (w 0x70c21f85f91131 0x92412181790de6 0x5e61538659000e 0x21a20e1c4bf06d1))) (q (q (w 0x1e143d28179033e 0x93c3e3804d112a 0x15a026c2490486 0x1e3202bc007030e) (w 0xa5c12a87af034a 0xafc0c3805705c6 0x1340d18009071e 0x93c00580bf002a)) (q (w 0x2601780290002 0x14f41fb83e90fb5 0x1d3c08a82dd0d8e 0x1bdc35586f90e6e) (w 0x13659e84b51506 0x20c44ad807503ad 0x45407b826d0036 0x1aac539874f02ee)))) (q (q (q (w 0x29fc04080070de6 0x12d401482370002 0x19840fc88308037 0x1eac0eb4075896a) (w 0x304452e843904da 0x15dc0fc817b0bfe 0x8ac11284b50102 0x89411580751062)) (q (w 0x2c05f80010036 0x24025802f0052 0xba004c009105e 0xf343d1401b871e) (w 0x20b400a82010036 0x90c124804d0016 0x244168887049e 0x4014800b017e))) (q (q (w 0x6e34c8bf08013 0x105c00d804d114d 0x93c12182490f0e 0x282442a88951142) (w 0xa4004858b0b1e 0x142004c0010482 0xc40178057057e 0x2c05f80090002)) (q (w 0x17bc100401b8052 0x542ca801b0063 0x6e02581a30012 0x93c12182490099) (w 0x5a025c00b017e 0x136304864f01c6 0x149c29a8945002d 0x16e40b7405189f2))))))) (q (q (q (q (q (q (w 0x193c328804d002e 0x14400a85db0f9e 0x173c25a859501c2 0x13600082410012) (w 0xd741ac84ff00ed 0x17c40d483e70a6a 0x13416c813b0b72 0x173c12080150102)) (q (w 0x12c41680bf096a 0x2c01480010036 0x2450f831b0b2a 0x7d4307404b805e) (w 0x25641ad81d100f2 0x70c4db404d81de 0xc6c1538659009a 0x165450f802f00a6))) (q (q (w 0x92412188971092 0x2400d8001105e 0xa4005804b110e 0x540b580308037) (w 0xc600d80090b16 0xc400d858b01cd 0x19a018c01b02e6 0x6c2c9803100a6)) (q (w 0x2e2004c0290012 0x13441f5401b8d6e 0x6c252827b050e 0x434e8241068e) (w 0xba400a800905d6 0x540b4802f0012 0x2405d83e50012 0x2ec06e882c8037)))) (q (q (q (w 0x1dfa00dc01b0012 0x1e1a018c0090ea6 0x93c01881790ea6 0x6c01480090002) (w 0x90400a82eb074e 0x2ec05f869d0002 0x22018c02f0012 0xc6018801502d2)) (q (w 0x102443583a705d5 0xc42c5858f0b26 0x41208029002a 0xba018c0090d3a) (w 0x63a025c88b02f2 0x24240b080910772 0x9040cc804b10ce 0x106400d869d0176))) (q (q (w 0x4014824f022e 0x8f40048031073e 0xc408b84190482 0x240008029049e) (w 0x163c2fa839e8037 0x45c20c801b0b16 0x904014824f0062 0x4d2000c0090002)) (q (w 0x600480010176 0xb9c0da8227089d 0xa9c0c38bc70582 0x220c420887d005e) (w 0x2600088790002 0xbc53d82cf0f41 0x1e0200dc0150442 0xbc03682a7088e))))) (q (q (q (q (w 0x5408f800910ca 0x21e400d81391106 0x2a12004c0010052 0x6e488832b02e2) (w 0x129400086b71105 0xbc153801a8063 0x6e0c383d9058a 0x21f400d869705c5)) (q (w 0x176454c80011082 0x2dbc0188029030e 0x2427c81870a72 0x26000887b10f2) (w 0x2dbc214837b1501 0x61c4d98151011a 0x28f414185c5057e 0x21f434c802f12ae))) (q (q (w 0x443b887b10f2 0x6e31880290012 0x21dc018c3fb10f5 0x4004801b1106) (w 0x3c441401b805e 0x3e27c81870002 0x1e044d983b31655 0x1a2c16c808d0b7a)) (q (w 0x1a6400a82bf05a2 0x6c018800e8097 0x24000887910ee 0x8843d04009805e) (w 0xafc02588770ade 0x1a6401782f112ae 0x3e2e7862d002a 0x219425c82c10411)))) (q (q (q (w 0xc3431c8a910cc2 0xb9c15f82430f9e 0x210443e81b505c6 0x3c44182a70b9e) (w 0x401488790012 0xbc0008879030e 0xcaa00dc00110ee 0xa0c58182c116de)) (q (w 0x90c15f87cf0c72 0x6c0da897d05c6 0x240078883054e 0x61c000802910f2) (w 0x6e017800110f2 0xb14227809710c9 0x61c54c81b505c6 0xa9c004884110fa))) (q (q (w 0x1fa2018c00110f2 0x24443a783c113a6 0x2dbc29d8a9912c6 0xb9c12182a706c6) (w 0x210443e81b505c6 0x401482a709f2 0x220c0188877030e 0xa443c8009001e)) (q (w 0x2601780010036 0x2400083f11105 0x1d4c3c0401b8c62 0xa400480010f9a) (w 0xd12018c01b054e 0x1fac47884a51326 0x1a74297819913ee 0xa43e687810012)))))) (q (q (q (q (q (w 0x4c40cb404b8002 0xaa026c1991772 0xae4ff82ed02da 0x1e84015892710c9) (w 0xb8c1208c65009a 0x1e0443e81b512fa 0x3ea015c2a70f9a 0x44c5da82710362)) (q (w 0x1d144ff8603084a 0x13840cb815311e2 0x304015817f0f42 0x12c27c85250a3e) (w 0x1a7429787cd0f02 0x6c15380290012 0x21ec018800110ee 0x19d200dc02f0002))) (q (q (w 0x23bc00b83a3120a 0x1d2417886e106fa 0x1bb42e786310d3a 0x18e44b085f28057) (w 0x173c45a8b4b04ae 0x12e19480168063 0x1e0420c80310a4a 0xa434e82a70f9a)) (q (w 0xac44186ed0b9e 0x400a80090036 0x1f2c4be4009805e 0x2440c98187047e) (w 0x4e450f8335050a 0xa9c2238781082e 0x21ec017800f1106 0x242c988650b1e)))) (q (q (q (w 0x12a007c0010052 0x6e2e7869d0dda 0xcd400d800f10f1 0x164c43d8865143e) (w 0x401480090b1e 0xaa2000c0011056 0xab406b40098e32 0xed453a400f831a)) (q (w 0x1d1c000401b83be 0x42431585a88057 0xb9416284988063 0xe043938ab905ce) (w 0x1f7c1ec8a991216 0x13608480228097 0xb1416081b50411 0x1e62028c2a7178e))) (q (q (w 0x117a028c05115ae 0xc2b780b10486 0x5c3de88388007 0x401585290a4e) (w 0x1ebc255800280a7 0x14e448584a50bd6 0x13e44578053030e 0x5c3de83970a46)) (q (w 0x401585290a4e 0x142001c029000e 0x14e425283970bd6 0x5c3de83d309f2) (w 0x401585290a4e 0x212a001c003000e 0x10446981e91596 0x104405084e7020e))))) (q (q (q (q (w 0x6040c387790f32 0x13e40be80171592 0x149c00b87bd0006 0xbc000802b0a52) (w 0x22745c887a48007 0x2aa028c2a7054a 0x9240d1836901d2 0x14417182e7058a)) (q (w 0x11dc1cb8427105e 0x14a42938017005e 0x148c00180290002 0xbe43d240518056) (w 0x11dc417805102fe 0xc000843308aa 0x21ca001c02b0a46 0x5c21380cd0f3a))) (q (q (w 0xc01585290a4e 0x1e7a028c00108ee 0x5c27c831315ae 0xc01585290a4e) (w 0x334028800108ee 0x61c49a40518002 0x604302879e80a7 0x5c23b8003084e)) (q (w 0x401585290a4e 0x274080802280db 0xcec232823b0266 0x2a6c048840b06d6) (w 0x11dc03683070bee 0x14a429380170002 0x146028817d0056 0x144000800306f1)))) (q (q (q (w 0x1ec2001c02b0a46 0xae41d8885071e 0x1d92028c19b1109 0x3f2036c0ff020a) (w 0x1c22a8075817e 0x23600380fc80ef 0x25e12d83731345 0x27621d841b16f1)) (q (w 0xb0455c81bb05cd 0x15c0c38217058a 0x1c41d8455017e 0xbfa02bc0030052) (w 0x186401f82d5007a 0xf6313867702b2 0xfc15b87bb02b1 0x165412285d30db2))) (q (q (w 0x542dd86270ab2 0x1c07e80568157 0x91205cc455017e 0x16d431380ab12ee) (w 0x2442055c3a904a6 0x6b40d782ff0446 0x6da060c0150c4e 0xad439c82ff03fa)) (q (w 0x50c0608275052e 0x6bc15a40c18c4e 0xbec4cc8a3b01af 0x1f5c38580270182) (w 0x129c25a84a50286 0x17e422840278966 0x30613b85c7063e 0x2442013c5b5004d)))))))) (q (q (q (q (q (q (w 0x20e206ec9f30292 0x9e25a8779004e 0x38e03c81bf03ad 0x15744cc835703b5) (w 0x6bc01380e3000a 0x142c0638ac901ba 0x1c3eb84b3094e 0x30405c8455017e)) (q (w 0x38a013c02900ae 0x1cac06e81b3035e 0x19044c0892e81cf 0x14e41f780e7083e) (w 0x9c28580c70a6a 0x2fc01480070182 0x9ca013c05708aa 0x29c206bc27101ae))) (q (q (w 0x1b4c0eb81d9035e 0x1403c835b00b6 0x17f432180d7086e 0x1bfc3af850b0c8a) (w 0x2fc3eb87270e16 0x129c25a814308aa 0x2ac418405b8966 0x14ec06bc17d1072)) (q (w 0x12d402d850707d2 0x2e402b8029000e 0x142c02b405b804e 0x2cc06b853881cf) (w 0x2e4013805b01ce 0x15c22a80bf000e 0xc0468874804f 0x2fc013882900af)))) (q (q (q (w 0x1d43cc402788aa 0x1c0018051096e 0xaa02dc02708aa 0x1d6001802700ee) (w 0x16c03a8b6b0f31 0x9e00180270056 0xed438c83050795 0x1efc0fa87550362)) (q (w 0x12e431d81df14ea 0x188c5ca402b8952 0x24943de81cc80b7 0x209a03ac0150c5e) (w 0x267c45c40b38382 0x35e3d680750173 0x39e083862b128d 0x39a059c0e10165))) (q (q (w 0x22043d6842708aa 0x39e25284b5097a 0x151207dc0150441 0x2e9c151829913e6) (w 0x22dc42c80fb1172 0x1eb425984a701ce 0x2e4406b4109896e 0x39c2528881116e)) (q (w 0x44e127895281af 0xc6414b84350f16 0x91445c8045174e 0x189c12986b70b6a) (w 0x1160748433116e 0x2e9c14b85e10179 0x11407d88b90b32 0x39c45b8029094a))))) (q (q (q (q (w 0x11606b84b70f5a 0x9140d682fb1331 0x22dc31382530b6a 0x229402280d701ce) (w 0x39e0c98bf8808b 0x116022810901ad 0x5a06bc20b1221 0x1e2a084c403081e)) (q (w 0x103407641178cfa 0x4c634f87a70a9a 0x4a405a81e90081 0x2845dc805f01a2) (w 0x3441208c3481a3 0xe543c540d1916e 0x3b445c840d01a2 0x22dc15385210a46))) (q (q (w 0x34623d81950262 0x1034413842d04a1 0x654068854b0802 0x11444d80d188f6) (w 0x45c0144135894a 0x4c40be81990592 0x45e23d87ad054a 0x4d409cc3410f59)) (q (w 0x5c376838a826b 0xd843968413081a 0x226c09a88b908f6 0x1c22022c4a5008a) (w 0x14842d241358562 0x11441b413b8a3a 0x178c47f8074808b 0x178c56386b680eb)))) (q (q (q (w 0x7bc00b4149916e 0x19420a9c47908de 0x5417b4169802a 0x5b600a832c82d7) (w 0xdf20b7c01504f1 0x541bf4171802a 0x4600a801082e7 0x1eca0bbc0150e21)) (q (w 0x5424f4179802a 0x60600a892c82f7 0xeca0cdc0151169 0x541db419f802a) (w 0x69600a83c88347 0x23f20d4c0150f75 0x5408d41b3802a 0x36600a80d88237))) (q (q (w 0xd1a00ac0150425 0xce430841c184ae 0x5ee0bd80228387 0x5ea0e4c5290391) (w 0x2dc40fb80b30062 0x2e2018c42708aa 0x4e445c407580ea 0x20da059c47b021e)) (q (w 0x20da03ac7ad00ea 0x3a41b741398cf2 0x4e445c838b0db6 0x109c5b88075116e) (w 0x1d644d87ad08aa 0x20dc15280450e19 0x1eb403a888101ea 0x4e63e388b680eb)))))) (q (q (q (q (w 0x22020bdc8db1171 0x20dc022818b0062 0x22da03ac0750f5a 0x73c05988b911b6) (w 0x1d43d682a5008a 0x1ba059c11f106e 0x17cc30d8671041e 0xd0c2008b7913ee)) (q (w 0x45c26f86bf01da 0x43c31385b51172 0x47c03a847b0d3e 0x220409c88370c6e) (w 0x334037c7ad0166 0x124404780a480eb 0x1eb2052c59b0612 0x85412c40b38172))) (q (q (w 0x124412a89270122 0x16ec36186990612 0x220409c86490d32 0xa6c566882700ea) (w 0x2cc317811f0392 0x11f41a687ad106e 0x53203ac89b00de 0x47c05e849d0c3e)) (q (w 0x2ce19c863308fa 0x291430f8acd034d 0x54a02ac0550b0e 0x1d408f8637014e) (w 0x1bc03a82e900de 0x1ca4177885a814f 0x1d420980a70aae 0x692037c06f08fa)))) (q (w 0x198a03ac585085e 0x29e41b88b9008a 0x1d5413481af0229 0x61c0a48217054e) (w 0x11423b88810052 0x21c403788ab10b2 0x5cc0a7106e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114497145),(1,17114521721),(2,15089819494550180372486),(3,67),(4,122407576537094889790840902),(5,6980034645),(6,9445746396616023679136),(7,563003284164976669),(8,1148555359906676908),(10,77380661425344924375326928),(11,14631420108),(13,37782252628212986235281461),(14,119860593524871),(15,119989687954832939647385604),(16,139103322218702),(17,9798992004),(19,532378297340395715772730220597),(20,40),(21,172884213692881666007928198268071853858857),(22,3099219652964123844614),(23,52),(24,127008023158904),(25,139649050722388),(27,8302034753247283617937),(30,5132034003921157715863554726535316),(31,116561655931021),(32,76170443977821177584451724),(33,8117549285463603519621),(34,118205553811509),(35,563017030140936269),(37,309517049934562005758607958048),(38,117107988775046),(39,47834460495901),(40,9371900838335818244189),(41,10469777441),(42,631419546256450246475001675896),(43,64987142046909637499355201),(44,21104029996760115457125443911306281032),(45,968389931113431190),(47,7674638256168252833927),(48,9076770979996406718599),(51,15034138720),(53,572025878662881333),(54,1144000627015204990),(55,118207969951797),(56,5152304035333489993593870949089415),(58,40878426359450087089496431791908749457),(59,118206023606337),(61,35738087759892),(62,982955827027461095863823540265),(64,50583239565331),(65,69827377356839),(67,7969925795479465107591),(70,69826102698049),(74,4464440855001540378631),(75,7932847631705146376243),(76,468425493705203782),(77,65289632116567778966773893),(78,609131789255698564513322934292),(81,123708816728197),(82,1144040763686494409),(83,1144032510905950261),(84,139102516093015),(85,76473081454777830653296797),(86,262470492369517729969126883367),(87,1013428677844312221),(88,292758717542432797),(89,1144041313979261129),(91,972863841242325125),(92,8006855311869046693941),(93,123703179010133),(95,876630),(96,38387859348754407243718697),(97,9335065932172624306196),(98,144297005506052080687230254271076388880450),(99,8523620411),(100,139103322054813),(101,563003285574385741),(102,1745097),(104,68010194889075562880966709),(105,140202833731774),(106,9334953287748799856712),(107,144294678971646624732258756920171603140628),(108,1013392938145316892),(109,139103322087612),(110,21103644623547587729727411729937678380),(111,1139534415145468024),(112,15503909071),(113,3837386678228132069383),(114,2398315442904628437009),(115,7933005261541938987153),(121,1144053407936053374),(124,348491185349625869929731716518047055528070),(125,140204712845469),(126,572015433302425665),(129,9003024536647970824339),(132,123709689569425),(133,7969952819826344042629),(136,9445881507353825239200),(137,572010483352412177),(140,144297005485757288962770558487691243569168),(141,1013392938145619996),(144,118207835963539),(145,968378385436033159),(146,1153045214430683343),(150,139103322153120),(151,139103322161238),(152,76472860116369144305418360),(154,562979093499682836),(155,8275485593014081778220100504617026),(157,1013432526470570197),(158,986374640124461203),(162,572010484829167648),(164,1148536113016569976),(165,563017579560869933),(166,1108012517094449353),(168,4058752127208505663561),(169,9076811512392449597590),(173,1148541614803247264),(174,4686036002956273950786),(176,1153045214564786336),(180,140204578291884),(181,116008275722372),(182,981902929958609095),(183,8523395679932774531204),(184,1153061709319880876),(185,76473561164703735578198173),(186,76775312950216084623114375),(187,140204712632477),(188,140204712779965),(189,1143983032882659388),(192,105015240130715),(193,64987142393719795766599721),(199,1148541615004549206),(200,127008694264009),(203,9445746394416463192209),(205,140754602934444),(206,563009333223759925),(207,12483698833),(208,141304223498304),(209,7933005284632152948881),(210,65289779492336695667474577),(212,112710479159430),(213,123709353918621),(217,968384434159108228),(218,562985691106353184),(219,11544076420),(221,14905446628856040955950),(224,9445881507353220980881),(225,70126220946839223790018693),(228,9408807865321276768328),(238,572025879065714767),(241,4095636594410358423596),(242,1144053409075953751),(245,13489569856),(247,9076811514592278274198),(248,121504423968819),(250,68723436593188),(252,554003234286264358),(255,631425590848695363870840651933),(256,138552828133500),(257,139103724708036),(258,1013431426018943096),(264,139102583947328),(268,15053115179580162408514),(270,8744747577974843482260),(271,8191327264454791561351),(276,9408852910118408527992),(279,3837314620635906121735),(282,1153061709118496958),(283,68725651234869),(284,490931946432856068),(285,62871743399174749788635270),(287,13825794191),(290,134156258173124),(291,77380587552796937343770789),(294,572014334193311791),(297,16980435108),(304,138551284441260),(307,8523364146483743998084),(309,42540448223625630445408326642331517072),(318,53332153114692),(319,414377898989232157),(322,17114652838),(324,117112150016204),(327,138552760303688),(328,123709421158464),(330,563009333559205917),(333,1148538315999994006),(335,1099008065612054692),(340,97926828689898649003040838),(343,68723436593172),(350,76472786333895349449113686),(353,122106193731489567057715232),(355,571992890830880815),(367,1013427027905683604),(377,4686036000755170156597),(384,436899746289295377),(386,1459212463857246212),(388,118761014763656),(394,119860593467525),(398,8301940144665397461127),(402,572025879400980509),(405,490934144717930540),(407,1153045214430691473),(408,12027736550504854511622),(414,1044962122311213191),(416,69823350874141),(418,3800421137436625084476),(420,1035941177416278150),(421,1139537163924217958),(423,9335065932173967360145),(424,68010194893611054184792209),(425,123709488177287),(426,436899197473005597),(431,77380661308244186030014624),(435,139653010940109),(436,37781736060819481486000148),(438,76774095338956944619143184),(443,8322211925),(445,468430991934496847),(448,15053020595190753755202),(449,628941248031092350388593606804),(450,968387732828618887),(451,7969898751339095310469),(452,17614238560735380151424584671998345233),(457,4686035998007666155573),(460,9371959417022582866041),(463,8486515701484524347494),(469,69827377619015),(470,50033618231368),(471,77380587521266241387331744),(472,33551455035463848864268334),(474,4021795574921199894572),(481,117661972103232),(482,572025876515356719),(487,5637734464),(488,38388006927186405009727496),(489,16912310325),(490,490925348289355796),(494,9445746394417000456352),(496,972891882211819656),(511,1148557008704274632),(515,123709689569486),(522,1013431426018943123),(536,74357940935342691024519315),(538,8117490733720443977873),(543,65965089436714193438302656806399295492),(545,8559852253486671994933),(546,2535563671553217339956758638018564),(547,436884902009708561),(548,139103724740809),(549,31435465893736024822325253),(558,572013783363952705),(564,999917878962077846),(567,1013428127551529110),(570,1144031959606591520),(579,1008892638194090080),(583,9076653866060902113415),(585,123705863176220),(589,2535563673064448491534329018023977),(590,628947897159993720095716720790),(598,1040453574143320214),(605,436891499951816733),(608,123705862881296),(609,1134987380178100348),(613,2515281262251981731506388558430236),(618,1013431426018943109),(621,53332153114644),(635,262470492295739760873408970758),(640,436896997912944672),(646,572013783632502857),(650,69823350775825),(661,1148541615004549240),(664,9002997515050206601364),(671,70125999554385140944257157),(683,127008023060627),(685,563017029201076269),(689,32039928803546089866297350),(692,17614096554156082120668584334258864148),(695,35738289086493),(696,9335025395928023670917),(697,4538394495273078022217),(705,572025878663061551),(723,563009333156831302),(726,141302344679488),(741,1648378493358686254),(742,1648386740299874350),(744,135255434059974),(758,35738288988177),(763,972894631259349149),(803,1134976933139505217),(817,69825498677313),(830,2398355985747239239697),(842,623988277988702335302706036880),(852,414377898519330836),(853,1751958533056086060),(854,1823994134176776196),(855,1842008532686258180),(858,140204712829085),(859,17114833116),(862,8486042757544563851337),(870,9371648620261259255829),(875,9445881522749001294014),(876,1044962122311327879),(878,2150098844208105591414070947512326),(879,563000535318700052),(886,140203236532443),(887,1769972931565568044),(888,609138438975003871660595593416),(889,1783483730447679532),(891,1819512527466643500),(892,1842030525603495980),(894,4686036001855554265096),(896,1139534415615606848),(899,69827377242135),(902,414377898989232148),(903,35737685065757),(905,9335151509363181977757),(906,3252549),(907,134156258173092),(910,1148541614735728785),(911,1143980282559864892),(912,9372053972820931428502),(915,14942340130748496445506),(916,127008694149255),(917,14610298737421724516418),(918,1148541614803321039),(919,972895726811005060),(921,562979093835259945),(924,990895282651799685),(925,122608030015634),(928,1040455223679312073),(931,14899929301),(947,963850593599782998),(950,563000534513254429),(952,1040450275608535175),(953,1013428677710028948),(955,38388006927186405009727526),(958,65289853454939626171441202),(969,10134519894),(973,32039670540121858879045636),(991,1639378990081204277),(992,1134992872366907445),(993,382843356084346909),(995,68725181423645),(996,2150098844208105591415721020260358),(998,35738154770449),(1003,123314344747336099095494722),(1004,9371959419221404950654),(1005,1010196854899825853960200667180),(1006,1013427024684040328),(1012,13429792702688546693164),(1025,129757875970212),(1029,68726724984883),(1043,119860593524856),(1050,8560248631284561657991),(1054,20771337609746077662833545067477958688),(1061,7674624745370176069774),(1069,80273342496888),(1072,3837386678229943779335),(1094,127008694264015),(1105,1013431426018943040),(1110,1139529467276009619),(1118,463922444504809545),(1119,2213848006566183337993),(1120,626473226449950868908974514229),(1121,69827377741886),(1124,1139532208202579996),(1129,66498963579883003948712076),(1131,141304223744096),(1133,69827377725500),(1135,130306355986516),(1136,1130522268155822230),(1137,119305065365576),(1141,69823350833184),(1145,119303454769224),(1147,16980386011),(1148,1139528361589768256),(1151,1139532216055480440),(1152,572010484829118496),(1158,139104663568468),(1160,262470492037476332793191841836),(1161,3837251565841264443409),(1164,119861063303365),(1166,1153060607593439420),(1172,88521222914112),(1179,1139538264241840292),(1180,563017030140600349),(1184,4685968447862754230310),(1190,572010484829143110),(1191,9335034403677772824780),(1197,2150190453584585897409895756611588),(1208,571992889958408224),(1210,69827377856604),(1215,139102583947384),(1225,68725651431484),(1227,1148544912935469256),(1229,9261238420729274294334),(1231,572010483352510493),(1232,108307600261140),(1233,69825297104947),(1238,69823350931488),(1239,139652338819167),(1240,62870636653085369849487502),(1241,53332153073729),(1246,14942340133497879494722),(1248,51133398310982),(1249,7674566190327676371077),(1250,1139529467276443805),(1251,382841706011574301),(1254,53332488675393),(1258,563003285574426656),(1259,563003285574426689),(1260,563017027993190445),(1261,68010194893611054185111712),(1265,4686036001855420047430),(1270,118761685827731),(1271,69827377741871),(1272,1148557009576493229),(1274,3837386689776091471910),(1275,1153045214564909201),(1276,77380587521266241387438240),(1278,9445746394417134690464),(1279,463922444504735766),(1280,1139534415213011092),(1281,8707854109071897624645),(1284,1035937873579024425),(1288,54432000286740),(1295,17114652870),(1297,69827377684545),(1298,116558702747783),(1300,32040297616812779986280454),(1309,382843355748802580),(1310,9445881522749001416894),(1317,572010485097603104),(1319,53332421550112),(1326,563017029335531597),(1328,8523595835),(1329,16912310332),(1333,69827176046639),(1338,68726724976693),(1339,262470492148165809933201719312),(1349,69825297129531),(1354,572025876515348512),(1355,108312969494662),(1356,68723839295520),(1358,122604070346814),(1359,563017029805056045),(1368,1148557009576755388),(1372,14905446628855839596585),(1380,53332622778385),(1384,9445746397714998100125),(1387,563003286043754525),(1395,999917878962102407),(1396,123709958054086),(1397,69827377872990),(1404,468430992672694351),(1405,16912982191),(1409,563017030878896181),(1410,572004986935435337),(1418,4990042282926429514369593045598345),(1428,9076770979996407218326),(1433,563003285842878496),(1437,1022430378534166662),(1440,990910679573217428),(1442,68723839320093),(1445,1153061709118496990),(1446,139103322210492),(1459,53332622876701),(1463,53332622811168),(1467,66498889919009148548333701),(1468,9076770979996205965462),(1469,1139548709065031835),(1479,292763116192899092),(1481,70125667499474967975755911),(1482,968378385436033174),(1489,1013428677844263047),(1490,1144037465621504206),(1491,69825498456124),(1502,572025879535558743),(1503,436884902144081949),(1505,1107983376009314367),(1508,9076798003793396162710),(1509,69823350833169),(1520,139104999973084),(1526,563003286044024861),(1527,122060287959187),(1532,7933005263191206428817),(1536,562996686692458525),(1541,120960574890117),(1555,562985691710398512),(1561,292763115857453076),(1567,292768064666411025),(1572,1153045214430568605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506578 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1e2c08f819300e9 0x52436f830101d2 0x20dc053862f0172 0x226c037804510e2) (w 0xff419983e0814f 0x2440d1849d08fa 0x47c31b85150f16 0xa423e806f1172)) (q (w 0x1e2a05cc837014e 0x11f418480910f9a 0xa6c41340bd854e 0x22dc05e811f0392) (w 0x20dc01480b901f6 0x1bc053834d08fa 0x2e623d8ba2814f 0x5ea05ec4e30261))) (q (q (w 0x137445b81ff054e 0x11441b80d1017a 0x1bc053819508f6 0x81408f846e817b) (w 0x29c05e883701a2 0xc601880a780de 0x22e41ff8443116d 0xc42ca88810cc6)) (q (w 0x20dc44d80a7008a 0x11623d80ae8063 0x20dc068888d0409 0xc6053806f0062) (w 0x1be01880b3014d 0x166419c847d00a9 0x1ca429f885a80ab 0x166402a806f0e82)))) (q (q (q (w 0xc423e85570672 0x9340ec4031814e 0x5a40084055837a 0x4ec26c80168023) (w 0x11b2037c7470a42 0x5dc55840a78346 0x2f62c889f4815f 0x132068c1b704a5)) (q (w 0x267c41b404d8202 0x1c7c41b40ed9172 0x56404f80d081f7 0x44c3c581930e72) (w 0x13a414b80291172 0xa9c45b897f020e 0x1eb4018883701f6 0x117445240d181da))) (q (q (w 0x22e441b887101a2 0x20d2068c031111e 0x230419b85e90bce 0x186c144816b123a) (w 0x271445685710bee 0xa5c44088e309d2 0x2e9c0a288b70f5a 0x223c0c3806b133e)) (q (w 0xd3445c88370062 0x27c40b8406b81a2 0x1adc47f81790baa 0x2fb445b890d0d32) (w 0x1414035804f1102 0x346018888f106e 0x10cc48684e9015d 0xa4153849a815f))))) (q (q (q (q (w 0x22ac42c80af116e 0x223c438883700d6 0x1ae06887ad0062 0x1ac44089d506ed) (w 0x20dc0c38031111e 0x275c1bb406b819a 0xc4447806b1102 0xf7c4e1406b906e)) (q (w 0x288c41b40af8476 0x3b6315853081a3 0x223c45c80d106ed 0x17c05a40d18062) (w 0x2bec107809f1362 0x2202020c1590082 0xb2433e409f809e 0x66441b878b054a))) (q (q (w 0x1ac44d802902fa 0x3ee0968646816b 0xc4447804f1102 0x20dc3d688b9016a) (w 0x2202027c06b1136 0x39401440b581a2 0x1eb441b80d18312 0xf7429589f681cb)) (q (w 0x27c0cc869d0902 0x226c44780e50f16 0xc402787ad00d6 0x2d2c2ca8014809f) (w 0x223a00ac5250802 0x20dc0ca803101f6 0x2d4035889b009e 0x694226409f9172)))) (q (q (q (w 0x10c31580d90206 0x10cc0ca8143071a 0x10e08381ab0902 0x2294191859106b9) (w 0x2b441f388270dda 0x2d60ad869d0a9e 0x220420e89970d79 0x14ac20685530902)) (q (w 0x223c03f80b509f2 0x1a7401888710052 0x13c0ca809f02b6 0x10205ac06b1136) (w 0xcbc41380a10256 0x2d43c584190e3a 0xc40ca80df02b6 0x226c027809f0d3a))) (q (q (w 0x30fc01440b580d6 0x65406f88b7054e 0x34c15f8031106e 0x13c05a8205013e) (w 0x1e2a018c06b1136 0x14ac0cd80310382 0x1a7405a84e1040a 0x1ac44d804f013e)) (q (w 0x312411481608063 0x27c34e804f032a 0xc6035889b0062 0x2212027c3c50f91) (w 0x229a035c031004e 0x2a43d1409f8696 0x57c14640b58f5e 0x97453082cb01b3)))))) (q (q (q (q (q (w 0x221206fc63b0542 0x6fc2bd40e59402 0x280441540fb864e 0x2a445d4101905a) (w 0x9c2087c4550732 0x4bc44841139016 0x227c0138892822b 0x45e0188001110a)) (q (w 0x4b645d80031121 0x18ec535808303b1 0x20ec001882c8107 0x4c60508040825f) (w 0x23e441c4139802e 0xac41ea81128277 0x51600382f28227 0x253200fc01f0af1))) (q (q (w 0x91a0a4c63b0ab6 0x16d431382450042 0x3842ac859504a6 0xac11b415b8d3e) (w 0x1182015c0310b26 0x20f40f183ab0e0e 0x160c2818bbd0056 0xc42c9800b000e)) (q (w 0x1a7400a899682bf 0x160c01586f6802b 0xae01885930016 0x6c03f80551221) (w 0xc42c989e30232 0x7744f187270056 0xc42c9800b0a1a 0x169c09b401b8646)))) (q (q (q (w 0xc8c005832b0552 0x32a015c6f90e36 0x164c003802b07de 0x6fc4fa40558062) (w 0x12e425e80c5005a 0x1c157823703ea 0xc8c01885930016 0x1d541bd8008805b)) (q (w 0x2644e087bf076a 0x164c005823714ea 0x462004c3230062 0x6c1e8814900fe) (w 0x2c28681dd13c6 0x6e19180310b26 0x1d8433085cd0ae5 0xac37c83750132))) (q (q (w 0xc8c01885930012 0xddc43240098036 0x407940c590ce 0x6f416689408197) (w 0x219a079c58f0b92 0x7e434040d581aa 0x21d208cc5c9037a 0x1e8a09bc8670006)) (q (w 0x2a7a0b0c7b10006 0x644418414b8296 0xa9c02741698b1e 0x44e0898368809f) (w 0xaa0b5c11500cd 0x89c4c981b5098a 0x15bc1a2817f1532 0xae15380070e1e))))) (q (q (q (q (w 0x28f436b82bd0d6d 0x1e8c1528bbf057e 0x20b431886990d6a 0x5de066886682e3) (w 0x1be20bcc88b0119 0x26b410c80df13b2 0xa9c31d80070592 0x5ee066887481bf)) (q (w 0xe9416480df1185 0x18ec1538b0311b6 0x21e406487a081bf 0x27f4203855282fb) (w 0x23dc24988c90313 0x6220c5c82f08f6 0x1e920c4c8d711ee 0x6ca0c8c82f0682))) (q (q (w 0x2e942508c0b0242 0x3b20cdc7470a5a 0x1341c140ed820e 0x10cc0f541a78ee2) (w 0x3a45b780d6836b 0x3b45a080530f32 0x14b45d280c70912 0x30427c8029000e)) (q (w 0x2fc00188310232 0x2de4018802908aa 0x13e431b811f084e 0x1dc0da88290e8e) (w 0x109c3a38b79034e 0xc408f86370006 0x25c002827280a7 0x6bc0ea81b9037e)))) (q (q (q (w 0x2cc41880dd0496 0x14e45b783ed0fae 0x1c0c28a4b0a76 0x115405f811f0006) (w 0xc401480c70a16 0x1cbc4d08086800b 0x3a407f849d0836 0x39c0d180a7016e)) (q (w 0x2d9c3cc80050ef2 0x47c31b80030a16 0xc402980771056 0x9c07e882a800b) (w 0x1c0298005004f 0x160188455017e 0x106c43c89a10709 0x3a40838487093a))) (q (q (w 0x1e1407381a3014e 0xc16481910bda 0xc4014811f0c6e 0x5a029c005105e) (w 0xd9c4f6813d067e 0x1d4042816f0e5e 0x18dc01880030266 0x1de0c9811f016e)) (q (w 0x13ac2b183bf0039 0xa5c3898677094a 0x266c07987c90b6a 0x124027889d0c4e) (w 0xc401480071866 0x22540e38070810f 0x121c0948879010e 0x1e1403b80e9020e))))))) (q (q (q (q (q (q (w 0xc16481910bda 0xa422a80bf023e 0x14c434882f0062 0x90c1634005800a) (w 0x2be444a40538052 0x1c6190835d04a6 0x4b40cd804b026d 0x109c59489c516f2)) (q (w 0x47c31b8029000e 0x227c22a8187017e 0xe2203bc0310006 0x61c003853b16de) (w 0x1c9c1cb816c810f 0x13e428484691792 0xa8c0dd8a4f010e 0xb9417382c50582))) (q (q (w 0x2214073878f049e 0xa4003807700d6 0x61c05f811f0c6e 0xc4001889f08aa) (w 0x18a456b812c80ef 0x2de427c8ba5089a 0x18dc22a84270e8e 0xc4001889f023e)) (q (w 0x2214028827e810f 0x1dc0b082a5010e 0xc44f8455030e 0xf5c1f040778062) (w 0x6cc0448ae7093a 0x41c07f810500d6 0x227c08f863700da 0x1ae03b80310006)))) (q (q (q (w 0x12417182c50db9 0x2fc0148007009a 0x1b615280e908aa 0x1b444280510e19) (w 0x3a40358161054a 0x227c22a818700ee 0x1409780310006 0x9a002c03108aa)) (q (w 0x11f408b80bf000e 0xc4002845508ee 0x6c40e5801e804f 0x129435480811422) (w 0x2ac2da8895007a 0x37c3798297113a 0x1c4b889ad11d6 0x17b43c28193017e))) (q (q (w 0x1ec22a81170592 0x7e01488791866 0x1e140c985b50079 0x227441782c90bda) (w 0x8c404a403d8052 0xefc3cd86831222 0x5c17e85fb083e 0x135c220843b0896)) (q (w 0x227401e84a509d6 0x1c14b82a705ba 0x30cc03d82c910f2 0xf60188029105e) (w 0x1be44d182fd0431 0xf402982711476 0x1c03d8c33003e 0x21e44798029017e))))) (q (q (q (q (w 0x45c013882f0592 0x1154002847708fa 0x38c0558894803f 0x37c356826d113a) (w 0x1c4b882c3135a 0x17b43c28193017e 0xa422a81170592 0xf643c80f701de)) (q (w 0xcc427b80990871 0x146428882190bf6 0x8c439286870d06 0x256c03c8a290d5e) (w 0xb7413681d503b6 0x2fc00382a30532 0x3dc07782c90052 0x1ae03c886080a3))) (q (q (w 0x97432180d91515 0xbf41fc40778592 0x3ec035835d0b8e 0x10fc39a8079064e) (w 0x225403b86f30dde 0x37c124889d0156 0xf4028805305c2 0x1e140c9801f01ee)) (q (w 0x2fc00382c90bda 0x20bc014847d022e 0x9c43c845511e6 0x1c200fc00508ee) (w 0x6b4257891100f2 0x30cc44e82fd0dba 0x9d4386860104ba 0x3d43e387c300a6)))) (q (q (q (w 0xa400382a5138e 0x1c02987c8807b 0x7a028c0291866 0x21e401e87a50256) (w 0x45c013882f11e6 0x2fc002847708fa 0x10d400b400588aa 0x7e0ca847b06a2)) (q (w 0x7cc1dd860d02e5 0x1cec00e846d03da 0x6405c821f00ca 0x5640aa801f0126) (w 0x172013c4e316ee 0x59c0b28ae90636 0xb8434281cb09f2 0x29201ec2c9135a))) (q (q (w 0xe1c397805d8aae 0x4cc00181530112 0x47c018819508f6 0x1052035c0050c6e) (w 0x1d4261801f111a 0xa416485ed0f1a 0x47c099863703de 0xa9c14b819508f6)) (q (w 0x18dc0f78297004e 0x65423d811f0266 0x14401e8274804f 0x9c42fe8455017e) (w 0x105409c403d8052 0x42403a84c3111a 0x2fc3e680df0f1a 0x4cc31b81ef08aa)))))) (q (q (q (q (q (w 0x14c0ca847b023e 0xa4002806b004e 0xb244cd8be0804f 0x9c271811f08f6) (w 0x138c0c44027800a 0x11ec29782a7025a 0x1ae0188455032a 0xa407387cd0f1d)) (q (w 0x47c03580310006 0x280a038c005004e 0x7c020835b0cd6 0x105405081970636) (w 0x2234397801713da 0x1f6405b8075010a 0x1c409b87cd0f1e 0xc22a802900d6))) (q (q (w 0x1cc31b81ef0062 0x65423d811f0266 0x2e52013c027000a 0x95c0c0814104c6) (w 0x33c02f8157047e 0x17b43c681090142 0x13840ca80290592 0x47431b81ef003a)) (q (w 0xeba035c0b908f6 0x4a400e806b0d3e 0x14414b863703de 0x1c61980bf009e) (w 0x65423d84550052 0x1405c804901d2 0x3fc0828023023a 0x1f340144049804e)))) (q (q (q (w 0x309c1318bc2809f 0x17c11f8241033e 0x1e3c3ec80a1019e 0xc09682a7009e) (w 0x4a401884550092 0x18dc0f7801d032a 0x1405c847b023a 0x9c07f81050046)) (q (w 0x7bc00e84e10312 0x11ec29780490c6e 0x47400280b9032a 0x9c07f81050046) (w 0xd0406f87ae804f 0x9c024c7c100a6 0x24da028c455017e 0xa040db857f0afa))) (q (q (w 0x4fc149801703da 0x10bc0908521162a 0x8c4f68bef04ca 0x4cc5fc808b010a) (w 0x11ec08f863703de 0x17e06d815280a7 0x18dc0f7806f1449 0x1892035c47b023e)) (q (w 0x99421785211676 0x1c631b89ed17de 0x8ec05783e315d1 0x1c4086803b1386) (w 0x17c035804d0c4e 0x18dc0f781091336 0x1dbc029847b023e 0xd0416485ed0982))))) (q (q (q (q (w 0x22fc01e403b8052 0x4a401d829705c2 0x13043b7805301d2 0xa41a082c90bda) (w 0xee002802700a2 0x8c0908b7b00e1 0x1f1c0378884807b 0xc422a81610006)) (q (w 0x11ec08f863703de 0x3a436680e480a3 0x14a02fc0310006 0x12941a740538332) (w 0x14c03688850e1a 0x17c027878f0332 0xa940bf8051025a 0xc22a803b02c2))) (q (q (w 0x9c002847b0062 0x5041498280804f 0x228c23681550c46 0x6405c806500c6) (w 0x24a4099863703de 0xee08f847b0a5e 0x1354028c4a50139 0x14bc494847b16ee)) (q (w 0x47c31b8027000a 0x24c02e815280a7 0x18dc01880030046 0x17608f847b0266) (w 0x20c407180830889 0x20a4252888d04da 0x23c5bb84d500a6 0x24a4419847b004a)))) (q (q (q (w 0xf4408f80050a5e 0xc013883b00e6 0x9614b80310052 0x2fbc00f85211145) (w 0xec012802300ba 0x11ec09981ef052e 0x18dc08f80451056 0x20e4002852f1252)) (q (w 0x9840914025804e 0x234c236821b0c46 0x6403280630076 0x11ec099863703de) (w 0x142978929023e 0x18ec0128661094a 0xc013883b1072 0xd446940538062))) (q (q (w 0x53c02040138026 0x484084801f06a2 0x14c009802300ba 0x18ec0128661094a) (w 0xc4001883b1072 0x47c23d813303de 0x9c29789290c6e 0x3240494025800a)) (q (w 0x138c009803b003e 0x18dc0f78133004a 0x14bc494847b023e 0xa7a00fc027000a) (w 0x11b401f83bb0c1a 0xc7403288d3003a 0x6dc02280190172 0x138c009801f0572)))))))) (q (q (q (q (q (q (q (w 0x18dc0f78133004a 0x14bc494847b023e 0xef200cc027000a 0x104c4fc83650cd6) (w 0x19a43338070806b 0x5c01a8093032e 0x27b409089db029e 0x4c00f80190046)) (q (w 0x7bc099802509c6 0x14bc494811f0c6e 0x4e002847b004e 0x1f6a00cc3530009) (w 0x1fc04186f90dfa 0x16a00fc029000e 0x8fc461846d057e 0x28406784f900d2))) (q (q (w 0x7c3bc8109006e 0x4d415780191052 0xa4001883b1066 0x41c41580e90062) (w 0x741cb88a30252 0x47c31b81ef0172 0x11ec013852f1252 0x41407f8023000a)) (q (w 0x16b40c540138026 0x50c00988390a5e 0x2f82009c027000a 0x106c21d8839094a) (w 0x238423680f50f8e 0x1e6403080651056 0x4cc31b80270026 0x6608f800508f6)))) (q (q (q (w 0x1e643e3806f1055 0x18dc0f780270026 0x7e002847b023e 0x14bc0a981a113f1) (w 0x1423d811f0c6e 0x96013801f1072 0x30c2d689fd0e01 0x20e4002847b0072)) (q (w 0x189c01e8027003e 0x7bc0998019004a 0x3d423d811f0c6e 0x1400f88390202) (w 0x9c009879908aa 0x2d34206826a8033 0xc2e085ad02b6 0x7bc00e80130062))) (q (q (w 0x8423d811f0c6e 0x7c41c80050172 0x760028199004e 0x11bc010830b0185) (w 0x18dc0a9801f1072 0xd60028027023e 0x48409f864d17c1 0x11bc01080350046)) (q (w 0x11ec08f863703de 0x40400c801d01ea 0x1154002801f1072 0xd601380130f32) (w 0xde01083150185 0x18dc23d80510249 0x8407c4039823e 0x16b40ad85b50072))))) (q (q (q (q (w 0x3d408f847b006a 0x20e40808019003a 0x1e6422a8005003e 0x1200cc0270026) (w 0x4e00c801300d6 0x2fbc290815b0691 0x4c002847b13da 0x76013801f1072)) (q (w 0x8c01b81a10071 0x7bc2978025003a 0x1423d811f0c6e 0x20ac074801f1072) (w 0x9c00c8013009a 0x60a002c019024e 0xc4032808900c6 0x228407e40138052))) (q (q (w 0x18cc00cc8951152 0x11a41b883d7093a 0x162c00180070676 0x47401480310b1e) (w 0x5d4504401d8026 0xc40018029003a 0x1c00c401d823a 0x23c01185570033)) (q (w 0xa4018858f0006 0x23c2ab8022803f 0x840e182668043 0xc42c780188043) (w 0xf5c24e40198052 0x6419c84ad06e2 0xc4001801d003e 0x4c5c940198b16)))) (q (q (q (w 0x8405240138b16 0x162c00181530026 0x6408f86370062 0xc2009c11f0c6e) (w 0x4c402e401980ae 0x65405184e10352 0x5c20683410f3e 0x6443481ef02b6)) (q (w 0x4dc05f811f0c6e 0x1b6407084550b26 0x4c504858b0ab2 0x4e00280290062) (w 0x11f447980fd026d 0x115400380bf0026 0xc401480050b26 0x20c400180b28027))) (q (q (w 0x164c41481690b1e 0x4c0188029000a 0xc09d80308007 0x2a7c25480ac800b) (w 0x6c0af81490eee 0x160c31d8029000e 0x1ccc3018b048027 0x1f43ad86f30b96)) (q (w 0x2bac4f780070036 0x6601488c30596 0xb4301873300a9 0x5aa00dc0bd0462) (w 0x3f4002401d8006 0xc033888b000e 0x140b88892800b 0xc03388771122)))))) (q (q (q (q (q (w 0x32a002c003022a 0xc219806702f2 0x10cc1e1801f8062 0x160018891000a) (w 0x16002852f0039 0x1415384470051 0x1c02588668043 0x61c001888b0052)) (q (w 0xc3c04d810a804b 0x120c04881330f26 0x1e0c0128193020e 0xc00287a30042) (w 0x21dc1c988928043 0xc01880210002 0x19c001882d000a 0x18c39040218006))) (q (q (w 0x6943ee872d0d2a 0x185431182890ece 0xc5c22681030f26 0xc0ca862b0ee6) (w 0x120426e81ab020e 0x843d180050caa 0xf1406f40258006 0xa9c01280010732)) (q (w 0x222c0188021105a 0x3a010c0050006 0x960108005000e 0xf72013c3410041) (w 0x1a744fb818f0332 0x3443c180271126 0x9403384810042 0xc41640258006)))) (q (q (q (w 0x300443b4025804a 0x1401082b3004a 0x23445d40058006 0x2a4001806707a6) (w 0x27a010c031000a 0x270445e831b143e 0xfbc1f484cb0846 0x1c4e689b30a0a)) (q (w 0xc4002800b0006 0x2a41e9828f0042 0xc0338031000a 0x1a745e5810e8043) (w 0x6540188005001a 0x36014824f09ba 0xc8c3158717013d 0x244c03f81ad06b6))) (q (q (w 0x1a5410e800d10e6 0x41c01480030f1a 0x65401880050152 0x360d582fb09ba) (w 0x9631585311231 0x1374240800d0086 0x2d408380210356 0x10a006c0310006)) (q (w 0x265c435402189ba 0x2ccc53b83bf06f6 0x26cc0c389cd0736 0xa9c2238003000e) (w 0xa4002808d10ea 0xc400280a907a6 0x212c0084027819a 0x10140e283db07be))))) (q (q (q (q (w 0x173c4cb8285143e 0x1c24d80268023 0xc033800d054e 0xa400280a907a6) (w 0x17443c340278062 0x93c121877f0012 0x7f414082bf05c2 0x1f7434a806500c6)) (q (w 0x8c01086150c46 0xc5c48c844d0236 0x6ac26e81030a62 0xf4c0038107032a) (w 0xc400280a90052 0x9c240800d054e 0x13a004c62b019a 0x5a006c00d054e))) (q (q (w 0x1a7408883dd06be 0x8402487b08043 0x34260876f0832 0x1405483d30012) (w 0x2601384810062 0x1854311848f0fb9 0x40c226811b0046 0x1204018862b062e)) (q (w 0x3626e81ab020e 0x1400480a91071 0x33441440238062 0x14145648778804f) (w 0x11c009402d800a 0x4e002863b0a06 0x19c004802d004d 0x4c41d402d8006)))) (q (q (q (w 0x22f400d81508027 0x6e002802913fe 0xc00980111061 0x1414419801b0326) (w 0x14011802d004e 0x33400180670012 0x6e00487988027 0x2a742a540138026)) (q (w 0xafc39684011076 0x124c240800d004a 0x20e426e81ab020e 0x1405480090026) (w 0xa3a004c01b0062 0x240548007001e 0xa3a006c031000a 0x4e01880050152))) (q (q (w 0x34002800b079d 0x8ba006c00300ce 0x3c407586af060a 0xe0439585690e2a) (w 0x6341e984bb0a02 0x2c0038355054a 0x19c00480a90052 0x3401880050006)) (q (w 0x1540de85788037 0x3440188310646 0x16bc11b814b07a6 0x6b449c85f9052a) (w 0xc03384bd0eda 0x2a441c80290012 0x3600d8031000a 0xcaa00dc8031151))))))) (q (q (q (q (q (w 0x44c0a380b1152a 0xc9446d83c5098a 0x21aa011c2b30052 0x171400b81f905be) (w 0x1a3c07481cb0a3e 0x2e3c13782350d22 0x1d3c3f485fd0c72 0xb1412486ab01a6)) (q (w 0x2d1438782c1057e 0x18c405483d30d3a 0x2c1e7802302f6 0x2400982b3001a) (w 0x4e0188029000a 0x6640108341021d 0x3443c684190902 0xc400280a90012))) (q (q (w 0xc40548839001a 0x13144de4017800a 0x16bc379819d00fa 0x6c16282491572) (w 0xac5a2870f0582 0xacc5318013000e 0xcc05480290012 0x8c01880050016)) (q (w 0x1e1a00dc009002e 0xacc53180130056 0xc400280d10152 0x106401040238012) (w 0x8a010c4810332 0xc00d8021002a 0x5c0068013069a 0x1428b80188037)))) (q (q (q (w 0x5c1598a630026 0xc400280a90012 0x180c17d877c8033 0x120419188bd06b6) (w 0xacc0028013001a 0x6441d40238012 0x7c42a440198036 0xbec1f384f90efa)) (q (w 0x1fc1ad835d0046 0xa441887790646 0x14009800d0902 0x8400a80090566) (w 0xc00d80190d3a 0x5c0068013069a 0x221407e80668013 0xc003887d0002))) (q (q (w 0xc4002800b0012 0x3541a0817c801b 0x14bc00088850006 0xc4002800b0012) (w 0x79422e839e8027 0x444280030026 0x1400580091106 0x288c006852f0062)) (q (w 0x2c0048001110a 0x244158031000a 0x352002c0050016 0x142c98003019a) (w 0x2621980290062 0x142c9800302ed 0x78a005c0290062 0x1bc418d83bf0292))))) (q (q (q (q (w 0xc53086350b02 0x28242ac858f0b16 0x17142c18503019a 0x24147800b177a) (w 0xa401880050b26 0x1dfc0c98010801b 0xa9c00784470f3e 0x2824006817b079e)) (q (w 0x10cc0018007019a 0x142c98009051e 0x2a006c0290062 0xa3c21983cf1446) (w 0x282400a817b0012 0xc0068067019a 0xc401480050b26 0x21dc0ae88928013))) (q (q (w 0x19a005c0071116 0xeb431d8a5d00b2 0x21b443a841d0176 0x164c062886710ca) (w 0x401480050b1e 0x3600180310012 0x14bc108801f10ed 0x19da007c0030012)) (q (w 0x854132864b0862 0xc440db8a97129e 0x237c1018253029a 0x804224862706ee) (w 0x156419e86350012 0x163c001809f001a 0x142c580310052 0x34007801c801b)))) (q (q (q (w 0x3600480030402 0xc400480010016 0x58c480400b8006 0x253423084230762) (w 0x11c2e285810636 0x2ef42ac86351186 0x21ec31d85030b06 0x163c2c58007110a)) (q (w 0x4014800d000a 0x1e00580310012 0x61422d831b06d9 0x8e44ba89af08ea) (w 0x9f40a580f705f6 0x1c20e84b509b6 0x142c785930016 0xc400480010052))) (q (w 0xe62003c00d0006 0x341488001028a 0xc004800700ce 0x1401480310b1e) (w 0x5e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h28 h44 h58 h59 h64 h76 h91 h92 h114 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u90 := (R u92 (R u91 (R u76 Z1423 76) 91) 92)
  have u96 := (R u92 (R u91 (R u76 Z1426 76) 91) 92)
  have u84 := (R u92 (R u91 (R u76 Z1428 76) 91) 92)
  have u124 := (R u92 (R u91 (R u76 Z1430 76) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506578 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4028 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1078 21),(R u120 Z2045 120),(R u57 Z2927 57)⟩,⟨⟨(R Z162 u12 12),(R Z4121 u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u91 Z1393 91),(R u76 Z2262 76),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z489 76),Z1727,Z2387,Z3557⟩,⟨(R u15 Z781 15),(R u37 (R Z1888 u5 5) 37),Z2641,Z3907⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4048 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1128,(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨⟨Z288,Z4148,Z288,Z288⟩,Z1507,(R u101 Z2317 101),Z3317⟩,⟨(R u91 Z554 91),Z1772,Z2413,Z3645⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1911 37),(R u37 (R u21 Z2716 21) 37),Z3950⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4081,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1182,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨Z369,(R u15 Z1556 15),Z2347,Z3388⟩,⟨(R (R Z670 u69 69) u79 79),Z1809,Z2466,Z3749⟩,⟨(R Z957 u27 27),(R u37 Z1959 37),(R u114 Z2796 114),Z3990⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4101,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1256 u27 27),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z440 65),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2370,Z3495⟩,⟨(R u15 Z729 15),Z1845,(R u114 Z2589 114),Z3825⟩,⟨(R u21 Z1050 21),(R u101 Z1998 101),(R u120 Z2887 120),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4033 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1085 21),(R u120 Z2049 120),(R u121 Z2931 121)⟩,⟨⟨(R u76 Z176 76),Z4126,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1462 21),Z2276,Z3247⟩,⟨(R u76 Z500 76),(R u114 Z1750 114),(R u15 Z2391 15),Z3602⟩,⟨Z791,(R u101 Z1892 101),Z2646,Z3913⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4067 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1132 21),(R u121 Z2096 121),(R u121 Z2978 121)⟩,⟨⟨(R Z296 u69 69),Z4153,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1514,Z2332,Z3322⟩,⟨(R u92 (R u76 Z605 76) 92),Z1782,Z2425,Z3663⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1915 37),(R u101 (R u85 Z2742 85) 101),Z3955⟩⟩,⟨⟨⟨Z88,Z4085,Z88,Z88⟩,Z1193,Z2164,(R u121 Z3132 121)⟩,⟨(R Z376 u136 136),(R u15 Z1563 15),Z2353,Z3420⟩,⟨Z687,Z1814,Z2482,Z3769⟩,⟨(R Z985 u84 84),(R u37 Z1969 37),Z2824,Z3994⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4105,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1294,Z2218,Z3197⟩,⟨Z459,Z1659,Z2374,Z3501⟩,⟨(R u15 Z734 15),Z1865,(R u114 Z2593 114),Z3870⟩,⟨(R u85 Z1060 85),Z2016,(R u120 Z2899 120),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4038 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1105 85),(R u120 Z2053 120),(R u121 Z2935 121)⟩,⟨⟨(R u76 Z185 76),Z4131,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1481 85),(R u37 Z2287 37),Z3260⟩,⟨(R u15 Z525 15),(R u114 Z1754 114),(R u15 Z2398 15),Z3613⟩,⟨(R Z803 u12 12),(R u101 Z1898 101),Z2657,Z3941⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4072 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),(R u121 Z2109 121),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z323 u5 5),Z4159,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1518,Z2339,Z3328⟩,⟨(R u92 (R u76 Z611 76) 92),Z1791,Z2437,Z3670⟩,⟨Z897,(R u101 Z1936 101),(R (R Z2774 u50 50) u56 56),Z3960⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4091,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1205 u56 56),Z2168,(R u121 Z3144 121)⟩,⟨Z403,(R u91 Z1592 91),Z2359,Z3447⟩,⟨Z715,Z1821,Z2486,Z3811⟩,⟨Z1001,(R u37 Z1974 37),(R u120 Z2838 120),Z3998⟩⟩,⟨⟨⟨Z139,(R Z4111 u124 124),Z139,Z139⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2222,Z3206⟩,⟨Z476,(R u37 (R u1 Z1678 1) 37),Z2378,Z3519⟩,⟨(R u15 Z741 15),Z1869,Z2610,Z3898⟩,⟨(R u85 Z1065 85),Z2024,(R u120 Z2908 120),(R (R Z4019 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4043 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R u120 Z2057 120),(R u121 Z2939 121)⟩,⟨⟨(R Z272 u5 5),Z4136,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1501,(R u101 Z2307 101),(R u120 Z3292 120)⟩,⟨(R u76 Z542 76),Z1760,(R u15 Z2402 15),Z3639⟩,⟨(R u76 Z821 76),(R u37 Z1906 37),(R u120 Z2679 120),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4077 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3105⟩,⟨⟨Z354,(R Z4166 u124 124),Z354,Z354⟩,Z1546,Z2343,Z3359⟩,⟨(R u15 Z634 15),Z1799,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3696⟩,⟨Z936,(R u101 Z1940 101),(R u120 (R u114 Z2792 114) 120),(R Z3984 u90 90)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4097 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1229 u84 84) u96 96),Z2188,Z3168⟩,⟨(R u1 Z408 1),Z1609,Z2366,Z3488⟩,⟨Z723,(R (R Z1839 u44 44) u164 164),(R u121 (R u114 Z2516 114) 121),Z3820⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1987 101),Z2849,Z4004⟩⟩,⟨⟨⟨Z151,Z4115,Z151,Z151⟩,(R u92 (R u91 Z1369 91) 92),Z2254,Z3210⟩,⟨(R Z480 u12 12),(R u101 (R u65 Z1704 65) 101),Z2382,Z3525⟩,⟨(R (R u15 Z748 15) u143 143),(R u37 Z1875 37),(R (R Z2618 u59 59) u179 179),(R Z3903 u96 96)⟩,⟨(R u85 Z1073 85),(R Z2035 u56 56),(R u57 Z2923 57),(R Z4023 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4029 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1080 21),Z2046,(R u57 Z2928 57)⟩,⟨⟨(R Z163 u12 12),Z4122,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1449 21),(R u76 Z2264 76),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z492,(R Z1735 u50 50),Z2388,Z3559⟩,⟨(R u15 Z785 15),(R u101 Z1889 101),Z2642,Z3908⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4049 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1129,(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨⟨Z291,Z4149,Z291,Z291⟩,Z1511,Z2325,Z3318⟩,⟨(R u91 Z558 91),Z1773,Z2414,Z3649⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1912 37),(R u37 (R u21 Z2719 21) 37),Z3951⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4082,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1187,Z2150,(R u57 Z3118 57)⟩,⟨Z370,Z1557,Z2348,Z3412⟩,⟨Z671,Z1810,Z2472,Z3756⟩,⟨(R Z962 u27 27),(R u37 Z1960 37),(R u114 Z2797 114),Z3991⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4102,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2201,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u65 Z446 65),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2371,Z3496⟩,⟨(R u15 Z730 15),Z1846,(R u114 Z2590 114),Z3854⟩,⟨(R u21 Z1053 21),(R u101 Z1999 101),(R u120 Z2891 120),(R Z4011 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4035 u90 90) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1102 u150 150),Z2050,(R u121 Z2932 121)⟩,⟨⟨(R u76 Z178 76),Z4127,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1467 21),(R u37 Z2278 37),Z3257⟩,⟨Z503,Z1751,(R u15 Z2392 15),Z3604⟩,⟨Z792,(R u101 Z1894 101),Z2647,(R Z3915 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4068 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1133 21),(R u121 Z2100 121),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R Z298 u69 69),(R Z4156 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1515,Z2333,Z3323⟩,⟨(R u92 (R u76 Z607 76) 92),Z1784,(R Z2430 u79 79),Z3665⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1932 101),(R u101 (R u85 Z2745 85) 101),Z3956⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4086,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1194,Z2165,(R u121 Z3137 121)⟩,⟨(R Z377 u136 136),(R u15 Z1569 15),Z2354,Z3425⟩,⟨(R Z692 u142 142),Z1817,Z2483,Z3773⟩,⟨Z990,(R u37 Z1970 37),(R Z2829 u56 56),Z3995⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4107,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1296,Z2219,Z3199⟩,⟨Z465,(R u37 (R u1 Z1666 1) 37),Z2375,Z3505⟩,⟨(R u15 Z735 15),Z1866,Z2594,Z3871⟩,⟨(R u85 Z1061 85),Z2018,(R u120 Z2903 120),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4039 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1106 85),(R u120 Z2054 120),(R u121 Z2936 121)⟩,⟨⟨(R Z190 u84 84),Z4132,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u85 Z1487 85),(R u37 Z2296 37),Z3261⟩,⟨(R u15 Z530 15),(R u114 Z1755 114),Z2399,Z3632⟩,⟨(R u76 Z814 76),(R u101 Z1901 101),Z2667,Z3942⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4073 u96 96),(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1144 21),Z2117,(R u121 Z3039 121)⟩,⟨⟨Z333,Z4160,Z333,Z333⟩,Z1519,Z2340,Z3351⟩,⟨(R u76 Z613 76),Z1796,Z2450,Z3689⟩,⟨(R Z906 u50 50),(R u101 Z1937 101),(R (R Z2776 u50 50) u56 56),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4092,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1206 u56 56),Z2169,(R u121 Z3150 121)⟩,⟨Z404,(R u91 Z1597 91),Z2361,Z3449⟩,⟨Z719,Z1822,Z2487,Z3813⟩,⟨(R (R Z1010 u28 28) u148 148),(R Z1983 u167 167),(R u120 Z2839 120),Z3999⟩⟩,⟨⟨⟨Z141,Z4112,Z141,Z141⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2250,Z3207⟩,⟨Z477,(R u101 (R u65 Z1692 65) 101),Z2379,Z3521⟩,⟨(R u15 Z743 15),Z1870,Z2613,Z3899⟩,⟨(R u85 Z1066 85),Z2029,(R u120 Z2909 120),(R Z4020 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4044 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1110 85),Z2064,(R u121 Z2940 121)⟩,⟨⟨Z284,(R Z4138 u124 124),Z284,Z284⟩,Z1503,(R u101 Z2310 101),Z3293⟩,⟨(R u91 (R u76 Z546 76) 91),Z1765,Z2403,Z3641⟩,⟨Z830,(R u37 Z1907 37),(R u120 (R u114 Z2685 114) 120),Z3947⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4078 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1158 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨⟨Z359,Z4167,Z359,Z359⟩,(R (R Z1547 u90 90) u96 96),Z2344,Z3372⟩,⟨(R Z643 u5 5),Z1800,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3742⟩,⟨Z942,(R u101 Z1941 101),(R u120 Z2793 120),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4098 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1235,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3178⟩,⟨(R u1 Z414 1),Z1614,Z2367,Z3489⟩,⟨(R u15 Z725 15),(R (R Z1842 u44 44) u164 164),(R u114 Z2583 114),Z3821⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1995 101),Z2850,Z4005⟩⟩,⟨⟨⟨Z154,Z4117,Z154,Z154⟩,(R u92 (R u91 Z1372 91) 92),(R u76 Z2256 76),Z3211⟩,⟨(R Z481 u12 12),Z1712,Z2383,Z3545⟩,⟨(R (R u15 Z749 15) u143 143),(R u37 Z1876 37),(R (R Z2619 u59 59) u179 179),Z3904⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2042,(R u57 Z2924 57),(R Z4024 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4031 u84 84) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1081 21),(R u120 Z2047 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u76 Z172 76),Z4123,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1455 21),(R u76 Z2267 76),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z496 76),(R Z1737 u50 50),(R u15 Z2389 15),Z3598⟩,⟨(R u15 Z786 15),(R u101 Z1890 101),Z2644,Z3909⟩⟩,⟨⟨⟨Z35,(R Z4065 u96 96),Z35,Z35⟩,(R u21 Z1130 21),(R u57 Z2080 57),(R u121 Z2945 121)⟩,⟨⟨Z292,(R Z4151 u124 124),Z292,Z292⟩,Z1512,Z2329,Z3319⟩,⟨(R u92 (R u76 Z597 76) 92),Z1774,Z2416,Z3651⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1913 37),(R u37 (R u21 Z2720 21) 37),Z3952⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1188,Z2152,(R u57 Z3124 57)⟩,⟨Z372,(R u15 Z1561 15),Z2349,Z3417⟩,⟨Z677,Z1811,Z2475,Z3757⟩,⟨(R u91 Z980 91),(R u37 Z1961 37),Z2806,Z3992⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4103,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2214,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z450 65),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2372,Z3498⟩,⟨(R u15 Z731 15),Z1848,(R u114 Z2591 114),Z3866⟩,⟨(R u21 Z1057 21),(R u101 Z2000 101),(R u120 Z2893 120),(R Z4012 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4036 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1103 85),(R u120 Z2051 120),(R u121 Z2933 121)⟩,⟨⟨Z180,Z4128,Z180,Z180⟩,(R Z1470 u157 157),(R u37 Z2284 37),Z3258⟩,⟨(R Z510 u90 90),(R u114 Z1752 114),Z2394,Z3609⟩,⟨Z793,(R u101 Z1895 101),Z2655,Z3916⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4069 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1140 21),(R u121 Z2102 121),(R u121 Z3036 121)⟩,⟨⟨(R u15 Z308 15),(R Z4157 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1516,Z2335,Z3325⟩,⟨(R u92 (R u76 Z608 76) 92),Z1785,(R Z2432 u79 79),Z3666⟩,⟨Z883,(R u101 Z1933 101),(R u101 (R u85 Z2746 85) 101),(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4089,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1196,Z2166,(R u121 Z3138 121)⟩,⟨(R Z379 u136 136),(R u15 Z1573 15),Z2356,Z3445⟩,⟨(R Z695 u142 142),Z1818,Z2484,Z3774⟩,⟨Z992,(R u37 Z1971 37),(R Z2830 u56 56),Z3996⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4108,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1305,Z2220,Z3204⟩,⟨Z466,(R u37 (R u1 Z1672 1) 37),Z2376,Z3506⟩,⟨(R u15 Z736 15),Z1867,Z2600,Z3872⟩,⟨(R u85 Z1062 85),Z2020,(R u120 Z2906 120),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4040 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1107 85),Z2055,(R u121 Z2937 121)⟩,⟨⟨Z258,Z4134,Z258,Z258⟩,(R u85 Z1493 85),(R Z2299 u173 173),Z3262⟩,⟨(R (R Z536 u12 12) u27 27),(R u114 Z1757 114),(R u15 Z2400 15),Z3635⟩,⟨(R u76 Z816 76),(R u101 (R Z1904 u69 69) 101),(R u120 (R u114 Z2674 114) 120),(R Z3943 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4074 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1154 u151 151),Z2124,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4161,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1524,Z2341,Z3352⟩,⟨(R u15 Z621 15),Z1797,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3690⟩,⟨(R Z908 u50 50),(R u101 Z1938 101),(R u120 (R u114 Z2790 114) 120),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4093,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u120 Z1218 120),Z2170,Z3158⟩,⟨Z405,(R (R Z1603 u79 79) u96 96),Z2362,Z3471⟩,⟨Z720,Z1825,Z2488,Z3816⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1985 101),(R u120 Z2840 120),Z4000⟩⟩,⟨⟨⟨Z147,Z4113,Z147,Z147⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2251,Z3208⟩,⟨Z478,(R u101 (R u65 Z1698 65) 101),Z2380,Z3522⟩,⟨(R (R u15 Z745 15) u143 143),(R u37 Z1873 37),(R (R Z2615 u59 59) u179 179),(R Z3900 u84 84)⟩,⟨(R u85 Z1068 85),(R Z2032 u56 56),(R u120 Z2910 120),(R Z4021 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4045 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1111 85),(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨⟨Z286,Z4139,Z286,Z286⟩,Z1504,(R u101 Z2313 101),(R u120 Z3298 120)⟩,⟨(R u76 Z547 76),Z1770,Z2409,Z3642⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1908 37),Z2700,Z3948⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4079,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨Z363,(R (R Z1548 u90 90) u96 96),Z2345,Z3375⟩,⟨Z651,Z1801,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3745⟩,⟨Z943,Z1957,(R u120 Z2794 120),(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4099,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u57 Z1242 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z420 1),Z1620,Z2368,Z3491⟩,⟨(R u15 Z727 15),(R (R Z1843 u44 44) u164 164),(R u114 Z2586 114),Z3823⟩,⟨(R u21 Z1044 21),(R u101 Z1996 101),Z2858,Z4006⟩⟩,⟨⟨⟨Z157,Z4118,Z157,Z157⟩,(R u92 (R u91 Z1373 91) 92),(R u76 Z2258 76),Z3226⟩,⟨(R Z482 u12 12),Z1723,Z2385,Z3547⟩,⟨Z777,(R u37 Z1879 37),Z2630,Z3905⟩,⟨Z1076,(R u120 Z2043 120),(R u57 Z2925 57),(R Z4025 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4032 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1083 21),Z2048,(R u121 Z2930 121)⟩,⟨⟨Z174,Z4124,Z174,Z174⟩,(R u21 Z1456 21),(R Z2270 u124 124),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z498 76),Z1749,Z2390,Z3601⟩,⟨(R u15 Z787 15),(R u101 Z1891 101),Z2645,Z3911⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4066 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1131 21),(R u121 Z2093 121),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z293,Z4152,Z293,Z293⟩,Z1513,Z2330,Z3321⟩,⟨(R u92 (R u76 Z603 76) 92),Z1775,Z2420,Z3661⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1914 37),(R u101 (R u85 Z2736 85) 101),Z3954⟩⟩,⟨⟨⟨Z87,Z4084,Z87,Z87⟩,Z1190,Z2154,Z3129⟩,⟨(R Z375 u136 136),Z1562,Z2351,Z3418⟩,⟨Z684,Z1813,Z2476,Z3765⟩,⟨(R u91 Z982 91),(R u37 Z1962 37),Z2823,Z3993⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4104,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1293,Z2217,Z3188⟩,⟨Z455,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2373,Z3500⟩,⟨(R u15 Z733 15),Z1854,(R u114 Z2592 114),Z3868⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,(R u120 Z2896 120),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4037 u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),Z2052,(R u121 Z2934 121)⟩,⟨⟨(R u76 Z182 76),(R Z4130 u124 124),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1475 85),(R u37 Z2285 37),Z3259⟩,⟨Z512,Z1753,(R u15 Z2395 15),Z3610⟩,⟨Z797,(R u101 Z1896 101),Z2656,Z3917⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4070 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1141 21),(R u121 Z2106 121),(R u121 Z3037 121)⟩,⟨⟨(R u15 Z309 15),Z4158,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1517,Z2336,Z3327⟩,⟨(R u92 (R u76 Z610 76) 92),Z1788,Z2435,Z3668⟩,⟨Z894,(R u101 Z1934 101),Z2753,Z3959⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4090,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1199,Z2167,(R u121 Z3143 121)⟩,⟨Z401,(R Z1575 u27 27),Z2358,Z3446⟩,⟨Z705,Z1819,Z2485,Z3810⟩,⟨Z995,(R u37 Z1972 37),(R u120 Z2837 120),Z3997⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4109,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2221,Z3205⟩,⟨Z469,(R u37 (R u1 Z1677 1) 37),Z2377,Z3517⟩,⟨(R u15 Z740 15),Z1868,Z2606,Z3896⟩,⟨(R u85 Z1064 85),Z2022,(R u120 Z2907 120),(R (R Z4017 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4041 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1108 85),(R u120 Z2056 120),(R u121 Z2938 121)⟩,⟨⟨(R Z270 u5 5),Z4135,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1500,(R u101 Z2304 101),Z3263⟩,⟨(R u91 (R u76 Z541 76) 91),(R u114 Z1758 114),(R u15 Z2401 15),Z3637⟩,⟨Z818,Z1905,(R u114 Z2676 114),(R Z3944 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4076 u96 96) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),Z2135,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z353,(R Z4165 u124 124),Z353,Z353⟩,Z1536,Z2342,Z3357⟩,⟨(R u15 Z622 15),Z1798,(R (R Z2457 u44 44) u176 176),Z3694⟩,⟨(R (R Z930 u84 84) u90 90),(R u101 Z1939 101),(R u120 (R u114 Z2791 114) 120),(R Z3983 u90 90)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4094,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u120 Z1224 120),Z2185,Z3166⟩,⟨Z406,Z1608,Z2365,Z3475⟩,⟨Z721,Z1831,(R Z2511 u50 50),Z3817⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1986 101),(R u120 Z2841 120),Z4003⟩⟩,⟨⟨⟨Z148,Z4114,Z148,Z148⟩,(R u92 (R u91 Z1368 91) 92),(R u76 Z2253 76),Z3209⟩,⟨Z479,(R u101 (R u65 Z1703 65) 101),Z2381,Z3524⟩,⟨(R (R u15 Z746 15) u143 143),(R u37 Z1874 37),(R (R Z2616 u59 59) u179 179),(R Z3901 u90 90)⟩,⟨(R u85 Z1069 85),(R Z2034 u56 56),(R u120 Z2911 120),(R Z4022 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4047 u90 90) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1112 85),(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨⟨Z287,Z4140,Z287,Z287⟩,Z1506,(R u101 Z2316 101),(R u120 Z3304 120)⟩,⟨(R u91 (R u76 Z548 76) 91),Z1771,Z2411,Z3644⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1910 37),(R u37 (R u21 Z2710 21) 37),Z3949⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),(R (R Z2142 u58 58) u170 170),(R u57 Z3112 57)⟩,⟨Z364,Z1553,Z2346,Z3385⟩,⟨(R (R Z668 u69 69) u79 79),Z1808,Z2464,Z3746⟩,⟨Z946,Z1958,(R u120 Z2795 120),Z3989⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4100,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1245 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z434 65),(R (R Z1627 u28 28) u160 160),Z2369,Z3493⟩,⟨(R u15 Z728 15),(R (R Z1844 u44 44) u164 164),(R u114 Z2588 114),Z3824⟩,⟨(R u21 Z1046 21),(R u101 Z1997 101),(R u120 Z2886 120),Z4007⟩⟩,⟨⟨⟨Z160,Z4119,Z160,Z160⟩,(R u92 (R u91 Z1377 91) 92),Z2260,Z3231⟩,⟨(R u76 Z486 76),Z1725,(R u15 Z2386 15),Z3551⟩,⟨(R u15 Z780 15),(R u37 Z1885 37),Z2636,Z3906⟩,⟨(R u21 Z1077 21),Z2044,(R u57 Z2926 57),(R Z4027 u84 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
