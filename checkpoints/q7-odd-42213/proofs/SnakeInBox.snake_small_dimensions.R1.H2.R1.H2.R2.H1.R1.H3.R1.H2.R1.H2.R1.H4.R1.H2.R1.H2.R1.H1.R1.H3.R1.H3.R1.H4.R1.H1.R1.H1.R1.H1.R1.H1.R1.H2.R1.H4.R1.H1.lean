import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2502709 : Store4 := (node (node (node (node (node (lf 57349) (lf 10847144907794660253702) (lf 14832771277) (lf 3260675)) (node (lf 84122371432581) (lf 62125695688745) (lf 52232641372183) (lf 3342685)) (node (lf 10537312389) (lf 1531963) (lf 140202699612375) (lf 1884262)) (node (lf 14966841505) (lf 9445602264933595480224) (lf 69826438291503) (lf 14966841505))) (node (node (lf 13221568645) (lf 26391030824968) (lf 14027448519) (lf 3244315)) (node (lf 112710479126669) (lf 97318524493969) (lf 119311441666201) (lf 100065222246416)) (node (lf 10268893319) (lf 4094009373) (lf 9445746397716005191888) (lf 10268893319)) (node (lf 35736342732817) (lf 47833655336967) (lf 62129722499121) (lf 35736342732817))) (node (node (lf 10134560903) (lf 12483674284) (lf 62127843418185) (lf 3244337)) (node (lf 2951623176328392572936) (lf 450611) (lf 53332555816989) (lf 1277980)) (node (lf 18143619768329) (lf 11732696719620923899950) (lf 56631493189671) (lf 18143619768329)) (node (lf 15100813457) (lf 963883583378350214) (lf 811059) (lf 15100813457))) (node (node (lf 13745036271621) (lf 3288719375) (lf 114912724066449) (lf 3293511)) (node (lf 10403111059) (lf 34088551858198) (lf 69825498701911) (lf 123158187999296)) (node (lf 12550643867) (lf 17114325175) (lf 131957033337000) (lf 12550643867)) (node (lf 335909) (lf 647245) (lf 140754602934462) (lf 335909)))) (node (node (node (lf 1106053) (lf 100616656707719) (lf 13758931085) (lf 3178761)) (node (lf 110511187370117) (lf 35737416605737) (lf 51682885550102) (lf 3318163)) (node (lf 47830433718291) (lf 8254890043) (lf 14967038159) (lf 2080894)) (node (lf 12819062927) (lf 5167980613) (lf 140203907735783) (lf 12819062927))) (node (node (lf 13221798021) (lf 6789194545579406164104) (lf 14966972615) (lf 3326241)) (node (lf 1216014783430647814) (lf 132503030849681) (lf 123709622395033) (lf 139647641436176)) (node (lf 118207768879239) (lf 105565801365676) (lf 9445746397715736690848) (lf 118207768879239)) (node (lf 53328528744465) (lf 12027736550504854519879) (lf 62129655382064) (lf 53328528744465))) (node (node (lf 13355835527) (lf 7315267629) (lf 53331750363153) (lf 3277117)) (node (lf 6493974569610265067656) (lf 3691405331) (lf 1567305453124812828) (lf 123156577386536)) (node (lf 17593863946248) (lf 140200686117051) (lf 56631426072614) (lf 17593863946248)) (node (lf 123705863938201) (lf 44535120453641) (lf 8523833403) (lf 123705863938201))) (node (node (lf 22541666230281) (lf 7449468967) (lf 132506252353737) (lf 3244363)) (node (lf 1677893651) (lf 104465954168998) (lf 12913153249393756520526) (lf 139650862661696)) (node (lf 14698111123) (lf 35738356260913) (lf 62129722466349) (lf 14698111123)) (node (lf 95119098552453) (lf 1794253) (lf 141304358904001) (lf 95119098552453)))) (node (node (node (lf 1409359877) (lf 127005875298439) (lf 6376005711) (lf 3293453)) (node (lf 110512261177481) (lf 35737416572945) (lf 118761685827734) (lf 3244399)) (node (lf 47832446984211) (lf 12819325083) (lf 1843297) (lf 47832446984211)) (node (lf 999887088542466190) (lf 13758963909) (lf 140203907735727) (lf 999887088542466190))) (node (node (lf 2617319431) (lf 8560118009301034123400) (lf 16040714383) (lf 3162411)) (node (lf 13892722831) (lf 106114751766673) (lf 8255152219) (lf 123155503644696)) (node (lf 118209782145171) (lf 35738356211759) (lf 7315677221) (lf 118209782145171)) (node (lf 10805813401) (lf 118211393167559) (lf 9445818464107210014896) (lf 10805813401))) (node (node (lf 7305658333200028598407) (lf 12685025453) (lf 101553901350691461298487312) (lf 3277119)) (node (lf 7674638256168252833928) (lf 4026941476) (lf 15101305037) (lf 117659958689846)) (node (lf 7969822190145161576596) (lf 12953575599) (lf 1071984270166769830) (lf 7969822190145161576596)) (node (lf 106113677861009) (lf 43985364615176) (lf 69827243532351) (lf 106113677861009))) (node (node (lf 79790579942186610048679940) (lf 11879702695) (lf 8855446076609906966728) (lf 3178833)) (node (lf 1677893637) (lf 106115288719529) (lf 140202833862875) (lf 126458199326806)) (node (lf 51131384602653) (lf 35738289143840) (lf 15906472108) (lf 51131384602653)) (node (lf 56628003282983) (lf 6241787981) (lf 141304291786944) (lf 56628003282983)))) (node (node (node (lf 4630683653) (lf 22542605918217) (lf 5302181903) (lf 3227927)) (node (lf 86321394720901) (lf 91880723694654925561987088) (lf 14564384969) (lf 3187075)) (node (lf 10256777044238822162438) (lf 4094124061) (lf 53332622934048) (lf 10256777044238822162438)) (node (lf 1318945) (lf 1630279) (lf 1144046262788145326) (lf 1318945))) (node (node (lf 2617434119) (lf 483375) (lf 62127843434569) (lf 3309867)) (node (lf 1187857) (lf 132504104607913) (lf 4501428942933745877018) (lf 100066027552796)) (node (lf 118209782145159) (lf 69823216672815) (lf 7248560164) (lf 118209782145159)) (node (lf 10805780625) (lf 127007083520135) (lf 1007715) (lf 10805780625))) (node (node (lf 40133315338247) (lf 8707709976289488437388) (lf 123709085573265) (lf 3342661)) (node (lf 5570224147) (lf 1499191) (lf 1826911) (lf 1490998)) (node (lf 1269787) (lf 140200551866551) (lf 132506789404841) (lf 1269787)) (node (lf 1351717) (lf 8560226109437932765320) (lf 69827176415294) (lf 1351717))) (node (node (lf 110510650499207) (lf 16040452239) (lf 1522266157846519826) (lf 3293523)) (node (lf 10537312403) (lf 105565532897448) (lf 15101321431) (lf 131956428636256)) (node (lf 8117414157133615939724) (lf 141300197728441) (lf 62129856897071) (lf 8117414157133615939724)) (node (lf 30239724199943) (lf 7315628109) (lf 3187075) (lf 30239724199943))))) (node (node (node (node (lf 155653) (lf 10847144912193109417990) (lf 15906513101) (lf 3293443)) (node (lf 92918464454789) (lf 35737416622097) (lf 51682885648454) (lf 3211615)) (node (lf 702645114753925252) (lf 4228358203) (lf 14967070935) (lf 139653412798566)) (node (lf 10403111055) (lf 9445602264933327044768) (lf 13503521126143398363182) (lf 10403111055))) (node (node (lf 10000375941) (lf 101716168335497) (lf 14966989007) (lf 3293467)) (node (lf 112711552966797) (lf 132503030849705) (lf 15101272265) (lf 109960827043856)) (node (lf 12282175639) (lf 11658630518499585654812) (lf 8302034753247350751392) (lf 12282175639)) (node (lf 53328528777233) (lf 56629748359175) (lf 62129789829200) (lf 53328528777233))) (node (node (lf 11208302727) (lf 1417261) (lf 62128917192781) (lf 3309873)) (node (lf 2951695233922430500872) (lf 483379) (lf 53332555702301) (lf 139648446742556)) (node (lf 18143619751945) (lf 11732696719070832541742) (lf 61029808136231) (lf 18143619751945)) (node (lf 15101075617) (lf 1035941177416278150) (lf 679987) (lf 15101075617))) (node (node (lf 22541666164741) (lf 7449485359) (lf 132506252353741) (lf 3342663)) (node (lf 84672462880915) (lf 30239925518358) (lf 69825498701903) (lf 126456722931776)) (node (lf 14698127515) (lf 17114325167) (lf 1941613) (lf 14698127515)) (node (lf 2751766533) (lf 745549) (lf 1153061708313116862) (lf 2751766533)))) (node (node (node (lf 1204357) (lf 127005875314855) (lf 8707854109071898083468) (lf 3211529)) (node (lf 110512261111941) (lf 62125695672361) (lf 122060287959238) (lf 3309933)) (node (lf 30238247673863) (lf 8254906427) (lf 17114587351) (lf 30238247673863)) (node (lf 14966546575) (lf 42336097181701) (lf 132507192058063) (lf 14966546575))) (node (node (lf 1105927) (lf 8560118009301034123428) (lf 16040714439) (lf 3211559)) (node (lf 9731956871) (lf 106114751766697) (lf 1008925627905540248) (lf 92369177608216)) (node (lf 118209782161559) (lf 1564735) (lf 9445746396616225063072) (lf 118209782161559)) (node (lf 53330676293657) (lf 12027664488512367419398) (lf 141303419363537) (lf 53330676293657))) (node (node (lf 11208417415) (lf 4094009381) (lf 62127843385361) (lf 3309885)) (node (lf 7674566190327676371080) (lf 4094058517) (lf 15101305051) (lf 1376296)) (node (lf 17593863929864) (lf 106115691372719) (lf 60480052314150) (lf 17593863929864)) (node (lf 106113677893777) (lf 43985364631620) (lf 1702429936633724986) (lf 106113677893777))) (node (node (lf 40133852274697) (lf 4228243471) (lf 123709085524113) (lf 3260747)) (node (lf 1946329107) (lf 104465954168982) (lf 12913288357932669026382) (lf 131954818023496)) (node (lf 14698373275) (lf 35738356260897) (lf 1639371844329504812) (lf 14698373275)) (node (lf 11544076420) (lf 14631420108) (lf 141304358772929) (lf 11544076420)))) (node (node (node (lf 2483101701) (lf 1035927981531652230) (lf 7449747535) (lf 3211535)) (node (lf 110512261243017) (lf 62126769446953) (lf 999917878962077846) (lf 3285391)) (node (lf 47832446984199) (lf 1548349) (lf 53332689952801) (lf 47832446984199)) (node (lf 999903581619568790) (lf 13490495621) (lf 140203773452495) (lf 999903581619568790))) (node (node (lf 4764803079) (lf 8560118009301034107016) (lf 8781650092566125265038) (lf 3195179)) (node (lf 11745222791) (lf 132504104607917) (lf 6376087635) (lf 131951596797976)) (node (lf 12282159239) (lf 69823350956087) (lf 6644342821) (lf 12282159239)) (node (lf 10805813393) (lf 127007486189767) (lf 8892402629997261095088) (lf 10805813393))) (node (node (lf 1122313) (lf 15906250925) (lf 123709085573321) (lf 3350935)) (node (lf 1543675923) (lf 4026941460) (lf 15101304989) (lf 123157516910646)) (node (lf 7969822186296669536392) (lf 140200686117039) (lf 127558852591782) (lf 7969822186296669536392)) (node (lf 123705863905425) (lf 114912455598217) (lf 69826438225983) (lf 123705863905425))) (node (node (lf 79791760605864921497911300) (lf 16040468655) (lf 6107619411) (lf 3293521)) (node (lf 1946329093) (lf 106115288719513) (lf 15101321435) (lf 131955757547606)) (node (lf 51131384569877) (lf 35738289045536) (lf 1957999) (lf 51131384569877)) (node (lf 30239321546759) (lf 7315529805) (lf 141304291655872) (lf 30239321546759)))) (node (node (node (lf 4630814725) (lf 26391030841380) (lf 7449862223) (lf 3277079)) (node (lf 95117487743109) (lf 91882494582086001678942224) (lf 14564384921) (lf 3219847)) (node (lf 10268893331) (lf 4362575917) (lf 53332622835744) (lf 10268893331)) (node (lf 18143888220177) (lf 47834058006599) (lf 1974385) (lf 18143888220177))) (node (node (lf 4764917767) (lf 163831125229612) (lf 62128917192783) (lf 3326251)) (node (lf 26940249612301) (lf 132503030800529) (lf 14967070875) (lf 105563585773596)) (node (lf 1253401) (lf 11732417495893935570990) (lf 6577225764) (lf 1253401)) (node (lf 12953329817) (lf 127008023109831) (lf 1007699) (lf 12953329817))) (node (node (lf 22541666164743) (lf 1433647) (lf 132505178595473) (lf 3162439)) (node (lf 3025491222364862709779) (lf 34638307680295) (lf 53332690034775) (lf 139650191573046)) (node (lf 1270046982634954770) (lf 17114325179) (lf 128108608430249) (lf 1270046982634954770)) (node (lf 3020234789) (lf 8560262138234951729288) (lf 69826371108926) (lf 3020234789))) (node (node (lf 92919001325703) (lf 8781505959783715618958) (lf 120960776175764) (lf 3342675)) (node (lf 86321931657349) (lf 105565532897432) (lf 140202833862863) (lf 1835104)) (node (lf 8117414157133615890572) (lf 141300197630113) (lf 69826572574799) (lf 8117414157133615890572)) (node (lf 56628540203047) (lf 6241755149) (lf 3195139) (lf 56628540203047))))) (node (node (node (node (lf 155655) (lf 100617059377319) (lf 14027432077) (lf 3326211)) (node (lf 110510650499205) (lf 62126769446959) (lf 51682885648406) (lf 3244383)) (node (lf 1237015) (lf 4094124083) (lf 17114587355) (lf 1966192)) (node (lf 12819062935) (lf 9445602263833815416992) (lf 13503584177088541343790) (lf 12819062935))) (node (node (lf 13221601413) (lf 101716168319113) (lf 16040730831) (lf 3244321)) (node (lf 918828891648401540) (lf 106114751783057) (lf 15101272217) (lf 131951059927056)) (node (lf 14429659287) (lf 106115557187741) (lf 9445746397716005191840) (lf 14429659287)) (node (lf 53330676293661) (lf 56630687948871) (lf 62129789829168) (lf 53330676293661))) (node (node (lf 13355786375) (lf 3288703013) (lf 62127843418129) (lf 3326257)) (node (lf 2951695242168969052168) (lf 417811) (lf 1567305453124927516) (lf 100066832859176)) (node (lf 17593863946260) (lf 106115691405495) (lf 60480052543558) (lf 17593863946260)) (node (lf 88521223381137) (lf 1035945575865442438) (lf 67076786634802) (lf 88521223381137))) (node (node (lf 40133852209157) (lf 4228243495) (lf 123709085556881) (lf 3162443)) (node (lf 1220629) (lf 34088551759894) (lf 69825364451415) (lf 131954281152576)) (node (lf 120407060603027) (lf 9371810785588751548590) (lf 7584194637) (lf 120407060603027)) (node (lf 368677) (lf 745551) (lf 140203706269886) (lf 368677)))) (node (node (node (lf 9798992004) (lf 127004935774343) (lf 1695823) (lf 3227913)) (node (lf 92919001391241) (lf 35737416605713) (lf 999917878962077846) (lf 3342701)) (node (lf 47830433718279) (lf 4501284810151336230938) (lf 17114587343) (lf 47830433718279)) (node (lf 14966841499) (lf 4899512325) (lf 132507192058031) (lf 14966841499))) (node (node (lf 1006706695) (lf 8560081976655523119240) (lf 13893165199) (lf 3227943)) (node (lf 113809185431687) (lf 97318390276241) (lf 6376104027) (lf 100065759117336)) (node (lf 12282159251) (lf 35738356244535) (lf 843875) (lf 12282159251)) (node (lf 53330676293649) (lf 12027736546106405347334) (lf 141303419347177) (lf 53330676293649))) (node (node (lf 13355901063) (lf 7315234853) (lf 62128917192721) (lf 3326269)) (node (lf 7674638256168252850316) (lf 3422855189) (lf 123709890977949) (lf 105565330604086)) (node (lf 6789122479188201341064) (lf 12953575607) (lf 130857454854342) (lf 6789122479188201341064)) (node (lf 123705863938193) (lf 40136872591368) (lf 2089087) (lf 123705863938193))) (node (node (lf 40134926016521) (lf 7449600047) (lf 132505178546321) (lf 3293515)) (node (lf 15944596496389) (lf 101167352037526) (lf 12913288357382577635406) (lf 1638472)) (node (lf 33537319477275) (lf 35738221944865) (lf 132507057627309) (lf 33537319477275)) (node (lf 1368103) (lf 1679437) (lf 141303419248833) (lf 1368103)))) (node (node (node (lf 4630585349) (lf 1384489) (lf 6375989319) (lf 3178773)) (node (lf 7379454317793297612932) (lf 62125695639569) (lf 122060220711062) (lf 3342703)) (node (lf 10256632912558071889926) (lf 4362575931) (lf 53332555735073) (lf 10256632912558071889926)) (node (lf 999903581619568782) (lf 13758931077) (lf 140203773452463) (lf 999903581619568782))) (node (node (lf 1543626759) (lf 385069) (lf 1712209) (lf 3244331)) (node (lf 13892968591) (lf 132503030833297) (lf 8255168603) (lf 1245208)) (node (lf 14429642887) (lf 69823350956079) (lf 7315431461) (lf 14429642887)) (node (lf 12953329821) (lf 127008023060679) (lf 9445818464106941382832) (lf 12953329821))) (node (node (lf 13745036271623) (lf 15906349229) (lf 114912858284177) (lf 3227973)) (node (lf 5570207763) (lf 3355738132) (lf 123709890863261) (lf 126456051843126)) (node (lf 7969822190145161576584) (lf 17114341567) (lf 130857387475110) (lf 7969822190145161576584)) (node (lf 123708011454617) (lf 8560262142083443769540) (lf 69827176546398) (lf 123708011454617))) (node (node (lf 84122371432583) (lf 11745419407) (lf 5839151123) (lf 3227987)) (node (lf 10182728842672787832836) (lf 101717107875993) (lf 123710025162959) (lf 1753174)) (node (lf 8117288054694580748428) (lf 35738154827808) (lf 69826572574823) (lf 8117288054694580748428)) (node (lf 56628540153895) (lf 6241755205) (lf 141303352131776) (lf 56628540153895)))) (node (node (node (lf 10000343173) (lf 22542538801160) (lf 7449731087) (lf 3326231)) (node (lf 112709673787525) (lf 91882494649641645491191824) (lf 123709622509769) (lf 3342715)) (node (lf 100615582834835) (lf 4362575901) (lf 53332488618016) (lf 100615582834835)) (node (lf 35736342732825) (lf 56630151028807) (lf 62129856946257) (lf 35736342732825))) (node (node (lf 4765048839) (lf 1433773) (lf 62127843434513) (lf 3178801)) (node (lf 26940249612297) (lf 132504104607889) (lf 122060556427418) (lf 117658213859356)) (node (lf 18143619768341) (lf 11732696719620923932726) (lf 7248314404) (lf 18143619768341)) (node (lf 15100813465) (lf 118211393151111) (lf 1007667) (lf 15100813465))) (node (node (lf 40133852209159) (lf 3288719399) (lf 123709085556937) (lf 3211591)) (node (lf 10134659219) (lf 34638307581975) (lf 69825498701915) (lf 109964048269376)) (node (lf 1270064574820999186) (lf 12819292335) (lf 132506789159081) (lf 1270064574820999186)) (node (lf 3020234789) (lf 8560262142083443769480) (lf 140754603065566) (lf 3020234789))) (node (node (lf 110511187370119) (lf 1450033) (lf 1761367) (lf 3244381)) (node (lf 10537345173) (lf 101717040758936) (lf 15101321423) (lf 139653010145376)) (node (lf 10805797015) (lf 7121298999747529801888) (lf 69826572574767) (lf 10805797015)) (node (lf 56628540137479) (lf 3984911095072614285324) (lf 3227907) (lf 56628540137479))))) (node (node (node (node (lf 141838207991812) (lf 127005338443943) (lf 15906480325) (lf 3350935)) (node (lf 92919001325701) (lf 62125695688721) (lf 47834259308566) (lf 3293535)) (node (lf 30238247673875) (lf 4094124059) (lf 140202699579599) (lf 139654083887216)) (node (lf 14966546583) (lf 1613893) (lf 13503584176538181550126) (lf 14966546583))) (node (node (lf 11074183301) (lf 128105521160329) (lf 14027448463) (lf 3293473)) (node (lf 1216014781417381894) (lf 132504104607919) (lf 14564270233) (lf 1179664)) (node (lf 100615582834823) (lf 106115557073053) (lf 9445746397716005126304) (lf 100615582834823)) (node (lf 35736342700049) (lf 56630687883271) (lf 62129789599792) (lf 35736342700049))) (node (node (lf 11208351879) (lf 4094042157) (lf 62128917192777) (lf 3178813)) (node (lf 97316511015053) (lf 3959873587) (lf 1567303803656044572) (lf 105564391079976)) (node (lf 13745371906056) (lf 12953575611) (lf 60480052543526) (lf 13745371906056)) (node (lf 106113677893785) (lf 1646665) (lf 8523833435) (lf 106113677893785))) (node (node (lf 40134925950981) (lf 3154436111) (lf 132505178579089) (lf 3195211)) (node (lf 15944596496403) (lf 855785096552431766) (lf 69825364418639) (lf 1572928)) (node (lf 12550627475) (lf 1581121) (lf 7584194605) (lf 12550627475)) (node (lf 303109) (lf 181425459019852) (lf 141304358904033) (lf 303109)))) (node (node (node (lf 1089541) (lf 127005875364007) (lf 5436465223) (lf 3326217)) (node (lf 110511187435657) (lf 62126769446957) (lf 122060287959190) (lf 3211631)) (node (lf 47832447000599) (lf 12685107355) (lf 9371954918371161194702) (lf 47832447000599)) (node (lf 855771900466610318) (lf 1459208065542299652) (lf 140203907735759) (lf 855771900466610318))) (node (node (lf 1543577607) (lf 8560118005452542083208) (lf 14966972559) (lf 3309863)) (node (lf 11745239183) (lf 132503030833321) (lf 6241869907) (lf 105563317338136)) (node (lf 14429642899) (lf 69823350956091) (lf 7315677253) (lf 14429642899)) (node (lf 10625756967207516209168) (lf 12027736550504854511622) (lf 9445818464107210014928) (lf 10625756967207516209168))) (node (node (lf 13356032135) (lf 7315365933) (lf 101553901283135817486237712) (lf 3211583)) (node (lf 7674638256168252850312) (lf 4093943829) (lf 14832853149) (lf 109963377180726)) (node (lf 7969714099905612644488) (lf 140200686117047) (lf 130857454854310) (lf 7969714099905612644488)) (node (lf 123708011454621) (lf 43985364631560) (lf 69827243663423) (lf 123708011454621))) (node (node (lf 40134926082057) (lf 4058562945784431820814) (lf 132506252353681) (lf 3342667)) (node (lf 1946361877) (lf 104465886920854) (lf 123710025195735) (lf 123159664394326)) (node (lf 51129505521685) (lf 35738289143856) (lf 16108069036) (lf 51129505521685)) (node (lf 30239724216359) (lf 5436448837) (lf 141304291786976) (lf 30239724216359)))) (node (node (node (lf 2483200005) (lf 26940786663461) (lf 7449731143) (lf 3211543)) (node (lf 9887797121271134789636) (lf 62126769446929) (lf 15101272279) (lf 3252619)) (node (lf 10256777027746147745798) (lf 35738222026781) (lf 53332622934096) (lf 10256777027746147745798)) (node (lf 999903581619536014) (lf 112163609419908) (lf 1080995317645164718) (lf 999903581619536014))) (node (node (lf 2617368583) (lf 483373) (lf 53331750412361) (lf 3260715)) (node (lf 927837190414786694) (lf 106114751733905) (lf 6376087579) (lf 139648178307096)) (node (lf 14429905047) (lf 69823216705591) (lf 7248560196) (lf 14429905047)) (node (lf 15100813469) (lf 118210990497927) (lf 9445818463007429755056) (lf 15100813469))) (node (node (lf 22541129293831) (lf 15906218125) (lf 132506252353743) (lf 3293509)) (node (lf 1812127763) (lf 4026826772) (lf 14832738461) (lf 131953610063926)) (node (lf 7969822190145161560200) (lf 12819325111) (lf 132506789404873) (lf 7969822190145161560200)) (node (lf 123708011454609) (lf 7969930299079227113608) (lf 69827176546366) (lf 123708011454609))) (node (node (lf 92918464454791) (lf 16040583343) (lf 6107586579) (lf 3277139)) (node (lf 10268876947) (lf 106115288604825) (lf 140202833862871) (lf 126458870415456)) (node (lf 8117414157133615939732) (lf 106115557171377) (lf 62129856897103) (lf 8117414157133615939732)) (node (lf 56627600613383) (lf 7315497029) (lf 3162371) (lf 56627600613383)))) (node (node (node (lf 11074084997) (lf 26391030841352) (lf 4058707078566841466894) (lf 3195163)) (node (lf 95118293082253) (lf 106114751783081) (lf 123709622509721) (lf 85771570872336)) (node (lf 118207768879251) (lf 35738221912093) (lf 141302345474257) (lf 118207768879251)) (node (lf 53328528777241) (lf 56630687899719) (lf 62129856946225) (lf 53328528777241))) (node (node (lf 2582715319200744800263) (lf 1532077) (lf 53331750395977) (lf 3211569)) (node (lf 44533509529617) (lf 8855234388183685070992) (lf 1810525) (lf 126454307012636)) (node (lf 13745439023113) (lf 11732696719620923932718) (lf 1892455) (lf 13745439023113)) (node (lf 12953329809) (lf 127008023044231) (lf 811091) (lf 12953329809))) (node (node (lf 40134925950983) (lf 4228259887) (lf 132505178579145) (lf 3227975)) (node (lf 10403094675) (lf 34088551858214) (lf 53332690001999) (lf 117660629778496)) (node (lf 10537361555) (lf 140200551833775) (lf 131957033582760) (lf 10537361555)) (node (lf 2751766533) (lf 8560262142083443753096) (lf 140754603065534) (lf 2751766533))) (node (node (lf 110512261111943) (lf 35737416622121) (lf 47834326425623) (lf 3277149)) (node (lf 10268876933) (lf 105565532782744) (lf 17114603743) (lf 131956831289446)) (node (lf 14966595735) (lf 9445602264933595545760) (lf 69826438291535) (lf 14966595735)) (node (lf 10846928735012546469894) (lf 14027432133) (lf 3252619) (lf 10846928735012546469894))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x902385c39f0905 0x17621a4c34906a6 0x141c245470d8b76 0x15242e082e28a0f) (w 0x1c461cf84888e1f 0xfaa389c5750bad 0x1c5e27e871589e6 0xb8238cc5c30909)) (q (w 0x494247471b8582 0xc7407782d28e3b 0x1bec0e186e68e3f 0x1c8e0de81548e43) (w 0xd461a383510481 0x1512392c1bb02a9 0xbdc39247278a5a 0x1cae34d86668e53))) (q (q (w 0x1b82396c3630481 0x5540de86c90e52 0x1ca61b082e68d93 0x1b32397c36105d5) (w 0x1b12363c6c705ea 0x1b1636382f305ee 0x1ab435582f10d5d 0xed424846ab8d8a)) (q (w 0x1abe27c848e8d5b 0x120c362c5bb0ba9 0x124e1db84928d8f 0x187e341869b0c3d) (w 0x63a08ac6170229 0xaac12046178362 0x9ac13382de8e63 0x1cce1c8847a84cf)))) (q (q (q (w 0x19b239ac2c105a9 0x8ec1f386390d12 0x106420e86c68e6f 0x10761db800c8833) (w 0xe0a363c32b05d5 0x18ea39cc1bb06aa 0x14ea31dc23b0c0e 0x142c38e473b8b82)) (q (w 0x1cf60d8814e8e3b 0x187230cc6970c31 0x3e423d461d8c0e 0x90239fc39109ae) (w 0x7240a7435986b2 0x1d0e27c848c8e83 0x63a3a2c5c70bb1 0x6ec0a640df81be))) (q (q (w 0x18e631c823a8e8f 0x12f2203c4070b5d 0x135c399416582ca 0x1d2e047814e8e93) (w 0xb7a3a6c08f02a9 0x3ec0ab474f8666 0x12ee25d850e81f7 0x143e1f3872b0d1d)) (q (w 0x1c31a86970bf9 0x1d4e16082d08ea3 0xdca3aac4e10905 0xb0416f47578666) (w 0x1d6e0f0853a8eb3 0x65c0c8831106c9 0xd9630386048623 0x1d62302c1e10435))))) (q (q (q (q (w 0xd141bf46078666 0x1d7e223851c8ebb 0x15c42da82530b5d 0x43c24445af8b5e) (w 0x1d8e19383508ec3 0x1d960da83850706 0x1a3b3c44d0a35 0x15c22fec5ff0bfa)) (q (w 0x15c62d885b50806 0x5222ffc1610325 0x1bc1e6476980d2 0x1db631d86948ed7) (w 0x1bc3b7c447079d 0x5e60b081788ee3 0x8ea3a8c7510475 0x170416f46358c6a))) (q (q (w 0x19a633483e68ee7 0x14143bac1630979 0x1de614986048eef 0x1a8a0c5c18b0191) (w 0x1762351c447089a 0x17dc003477b8b7a 0x57c0c945f78bf2 0x1df6189837c8bf3)) (q (w 0x17923bfc1050911 0x42c0a447818a0a 0x1e160b183ea8f07 0x9b42c1832f0ed9) (w 0xb8a3c3c5d50bb2 0x170c24347898582 0x1e3603781488f17 0x52a3c7c3610bc9)))) (q (q (q (w 0x78410e479181e2 0x1e560af81768f27 0x1e4a3cbc2b50199 0x57c071479980de) (w 0xd6c2f2479b81f2 0x1e7e2de82d28f3b 0x11c23d0c0810195 0x11c606780c9080a)) (q (w 0x1a0a3d1c16302ed 0x13b4395c3e70e56 0x1e8604c87a08f4b 0x2da187c30f0651) (w 0xa441ba40b784ea 0x1e9e091872e8653 0x65c0c9842d0f09 0xe1c23d47178e2e))) (q (q (w 0x1eae2e085388f53 0x100c2d847ad85aa 0x1bc10f44038b6a 0x16d62df85448b63) (w 0x112c1e747af890e 0x1ece2ba85d48f63 0xdfc1398251057d 0x13d424542738706)) (q (w 0x1ed6277848a857f 0x1ede19283270481 0x151a3dcc4ff0bc1 0x16fc2a447bb8a5a) (w 0xe141a587b68f7b 0x1edc3ae47bf8706 0x1efc15982a70482 0x1f062dc85448ebb)))))) (q (q (q (q (q (w 0xd423e1c45d0a55 0x1f161bf83850566 0x14a23e3c4570a51 0x13d429447c989f2) (w 0x22407d47cb88ae 0x1f361cc855481f7 0x1f3e0aa801d02a1 0x11ea3e8c4bf08f5)) (q (w 0xac41a847d38042 0x9023eac37f070a 0xe141a2834b0566 0xe642a947d786fe) (w 0x1f6e3de84868fb3 0xba23eec3450481 0x125c24747df869e 0x1f8e0b081768fc3))) (q (q (w 0x1a3f2c44b07a1 0x844176436586ca 0x1fa605781968fcf 0xd623f5c0ab019d) (w 0xcac173435986be 0x15d42d2435f83da 0x1fbe29685488fdb 0x2c421947f1873e)) (q (w 0x1a9c14a87048fe7 0x11a42ab83dc8feb 0xcac2f047f78772 0x1e7439685e08ff3) (w 0xd6c2f047fb8b12 0x11c05b47fd8482 0x2de0e287a0808f 0x1f5238bc1b70e2d)))) (q (q (q (w 0x139c20c47a1837e 0x180e30180068833 0x1a2fdc5fb000d 0x18c411d40078c02) (w 0x18c6319823a8c03 0xf9a11dc6370475 0x199c1f346338cca 0x199633583e68c6f)) (q (w 0xf9a333c66d07cd 0x19e423c43e78cde 0x19b633a84788cd7 0x11e2337c67708f1) (w 0x1a742e544798cf6 0x196e34c865a8b97 0x18ca300c6990c01 0x1a6c2fd46338d32))) (q (q (w 0x18c634d86308bf7 0x183231bc69b0c6d 0x1a5c316460d8d2e 0x195634b86548c5b) (w 0x19b232fc6970cbd 0x1a4c003466d8d2e 0x8ee349823a800f 0x1842332c6930cc9)) (q (w 0x1a2431146118d12 0x189e34486268c47 0x198232bc6890cad 0x1a2433946618d12) (w 0x19d634486868ce7 0x199a301c6890c05 0x1a2433546678d12 0x183e329860e8cd7))))) (q (q (q (q (w 0x18a2326c6530c99 0x194c32246298ca6 0x194e0f087ac8c8b 0x49c33bc11d0019) (w 0x14f60f0853c8cf3 0x19ee0f0873b05a1 0x1d42343c31d0d81 0x77c344c2c50586)) (q (w 0xb4a349c2d705a6 0xc741ba46978582 0x9241fb87368d33 0x17f234dc5390a76) (w 0x121424484750742 0x1eb614b83728d3b 0xb423eac1270019 0xd4c1c147ff83c2))) (q (q (w 0xa9415887dc86a7 0x1d7a3eec38506fe 0x111c1e848018356 0x7c40fb87509007) (w 0x201e0f6821a900b 0x202615882a50481 0xdf2405c1070bf9 0x13743a2480d8656)) (q (w 0x10ec22183e68e8b 0x20462e785c4901f 0x203c409c5c70ba9 0x205e2b285a2902b) (w 0x52a409c4dd1025 0x174c28d481981da 0x186e003861a9037 0xb24170481d8232)))) (q (q (q (w 0x1462410c107103f 0x8e41a0482389ba 0x14cc2e2433d867a 0xd341aa86da8683) (w 0x209e2e182e0904b 0x1522411c4c11045 0xec4283482983ea 0x14b42ba85448a0f)) (q (w 0x20b629a85a89057 0xb8a417c5bd05bd 0x214068483183e6 0x1e43f548338132) (w 0x20d61aa83808fd7 0x2141f5845501a1 0x27c06448378132 0x202e085880a9073))) (q (q (w 0x17ba249c1350925 0x20ee1c2837d069e 0x20f619f823b0ca1 0x941cb483f8606) (w 0x142424644098812 0x97c13185d69083 0x97c13185da9087 0x9744178842908b)) (q (w 0x17a441a482f84be 0x211e300863c906b 0x18cc3384849853a 0x122a227c44f0c67) (w 0x9242b54671876a 0xe3c1b286588ad7 0x123a426c0191097 0x19141f3484f8932))))))) (q (q (q (q (q (q (w 0x97c12e82e490a3 0x215612f82de90a7 0x152242bc5310b89 0x9743dd48598076) (w 0x14b429c485b84c6 0x217e20d854490bb 0xe442c4861882a 0x218e1f9856a90b3)) (q (w 0x19a2432c52d0a6d 0x39c2634867886e 0x19a433285fd0cfe 0x15ac31d868c81cf) (w 0xcbc2e485d88ad7 0x1e9625687a48d1b 0x1c1437385e90e11 0x21ae1fc853690d3))) (q (q (w 0x1532436c5890bc5 0x14b442c486f876a 0x21ce03783ce90e3 0x138c28d84130ba9) (w 0x21de21b83ce90eb 0x17d243cc05b0f05 0x21ee2f085e50b12 0x78e0f180630441)) (q (w 0x123243ec4990d59 0x17a42f0448d89b2 0x12361cc848c90ff 0x21fa440c6910b05) (w 0x17242eb487f86aa 0x162c1dd84329107 0x10ce28480b108b6 0x177a442c6950b05)))) (q (q (q (w 0x16242a748878692 0xa2431c48898aae 0x19441a1488b84fe 0x223609c84908ca3) (w 0xe6424a488f876e 0x17a415988869123 0x19c624c8670910f 0x199a449c3630bc1)) (q (w 0x19a244ac4e309ba 0x13b244bc4e309ba 0x4dc39744ed895a 0xacc15382408e5f) (w 0x226e224851a9133 0xfaa448c1051121 0x1424245489d8762 0x9dc2cb489f8762))) (q (q (w 0x228602083d684ef 0xdca451c0a102f5 0xe7442f48a590b6 0x2186430851a90bf) (w 0xb7a1d5c03d0755 0xb8a453c33103f6 0x180c40588a983fa 0x1512455c6390c6a)) (q (w 0x2184209c413081e 0x22b6347858490c3 0x122a146c28d06e9 0x6a444d48af8a02) (w 0x13f422985289163 0x221e2c488869167 0x1aba45ac0450785 0x123a357c49f024a))))) (q (q (q (q (w 0x111c28d48b78256 0x22ee22685a89173 0x124424784290785 0x22fe0908154917b) (w 0x55a460c5750bb5 0x1c2a461c1510082 0xb9c0f687bd8f7a 0x2316388832b020a)) (q (w 0x231e19288090ec9 0x2326084810d06c9 0x232e33483e70d3a 0x15ec1cd8419083d) (w 0x1e8646387a08833 0x5d23d8c06b0f61 0x121a0bfc17f030e 0x3bc0a24187821e))) (q (q (w 0x512466c19f118f 0xe4c23d48cf8356 0xecc2a648d18202 0x16242ee48d38b26) (w 0x1c7624d871c91ab 0x235e2c784fb0bc5 0x55a46cc1bb02a1 0x13fc2f148db8376)) (q (w 0x163c28685e291bb 0x123c21484908b1f 0x1d2e0dc874a8853 0x149a46fc29106e5) (w 0x13424748e1839e 0x1ac0a448e38916 0x177413b85e091cb 0x239e18e82d284ef)))) (q (q (q (w 0x1252474c1a90ecd 0x13e424943bd877a 0x23b6269852691d7 0x148a477c1a106e9) (w 0xccc1b748f189fa 0x23d60ea852891e7 0xb0447bc33305c1 0x169a47dc10f11f3)) (q (w 0x169a47ec2970896 0x28406848ff8526 0x39434b490188ce 0x24160d286989207) (w 0x122a483c1a506e1 0xcac17749098786 0x243607f81529217 0x243e093807d02a9))) (q (q (w 0x1612488c36105dd 0x7b42a4491384d2 0x245e1a782e6922b 0x80a48cc1bd02a1) (w 0x7b4488491b8c5a 0x2141eb491d8a92 0x248638c82e2923f 0xb8c19680d30ea1)) (q (w 0x1cc2491c2df114e 0x12b41f34731853e 0x9a40ff492587f2 0x1fca493c5450a92) (w 0x1c6417047f388aa 0x48c1734929821e 0x8a2495c04705e6 0xb4a496c027003a)))))) (q (q (q (q (q (w 0x48439e46898d12 0x172e25a85ca8e7b 0x24be13c84310b2d 0x44c171803d090d) (w 0x24ce10582e89263 0x52a362c6c50909 0x1994337493580d2 0x24e628587e0926f)) (q (w 0x52a49dc4490a39 0x143c2c2493d8336 0x1ea607287a88a1f 0x146249fc093029d) (w 0x14aa4a0c4e10356 0x1d524a1c4690946 0x21d643a840f0b76 0x218a356c11f0d59))) (q (q (w 0x127447545a18b42 0x1ab625086ac90c7 0x106621c84e70831 0x1d6a475c1e10e69) (w 0x21643a849458a5a 0xb4412f830301a6 0x1d64171821b05aa 0xb424a3c1f50582)) (q (w 0xb044a3821b048e 0x4416a494783ea 0xe3a4a3c2c1128e 0x251c10e494987ee) (w 0x251e0f0852d03ea 0x252e3348655071d 0x8724a6c1e705a9 0x121a4a7c1f700b6)))) (q (q (q (w 0x25461cf84750212 0x254e181830505bd 0x98c12f87730a8d 0x25561cf85448ee7) (w 0x43c0a349578a5a 0x256e084848492b3 0x128c26981cf0a55 0x13aa4aec5ed08d2)) (q (w 0x121a4afc6370d06 0x159429b4961873e 0xb8a4b1c5bf0712 0x161a4b2c1110592) (w 0x43c490496784d2 0x12940ea815692d3 0x25b62ca85e492d7 0x25be22684490dd5))) (q (q (w 0x135623184d50a4d 0x25c625784b30a2d 0x25ce12e82690b4d 0x19ba3dcc3550f71) (w 0x69c146466f8966 0xb7c01c8116851b 0xed43da411785c2 0x247e1c9891e92eb)) (q (w 0x25de2e384e50ba9 0xeb20c8c1c10321 0x11641f549798cc6 0xfc428c446588ca) (w 0x18bc100497b8a36 0x199433f497d8c06 0x1bb422486a68ccb 0x1cc2fb86088cff))))) (q (q (q (q (w 0x18d431681fe8c13 0x260622385a692ff 0xf9a4c1c4e10bb5 0x78416a498586ca) (w 0x95c12a817a930f 0x139c1cd848284ab 0x4562fd811484af 0xb42328c23b0ca1)) (q (w 0x136c334498983ca 0x129c23d498b89be 0xf5a4c6c39301fe 0x263e1c9847b003a) (w 0xb823e6c1ed0f99 0x8824c8c2c1021e 0x197c1d6499383c2 0x3740ab43ad8cd2))) (q (q (w 0x7d43ac499582aa 0x26660fa821e932f 0x25aa4cdc0e91099 0x2676044896b81fe) (w 0x1dfa4bcc36512f1 0x61a3bfc2ef0732 0x43c4cfc2e30b86 0x268e03689929343)) (q (w 0x12124d2c4750b89 0x46c0a849a78222 0x47c07b81529353 0x26b608282ea9357) (w 0x61a4d7c77b05bd 0x14e2413c10f104e 0x1c2a4d8c24b049e 0xb1440249b38e1a)))) (q (q (q (w 0x238c48449b58586 0x26e608282ee936f 0x1f6a3dec39f0f79 0xdca3edc3a70226) (w 0xcac46e49bb8356 0x26fe0378220937b 0x22d624888b5029d 0xdd24e0c04f0785)) (q (w 0x180c31749c3859e 0x25524e3c927138b 0x145a4aac70b0b7e 0x5424e4c44709c2) (w 0x159439b49cb81fa 0xe1c3e849cd8ace 0x273e0d583748fa3 0x22aa024c0490785))) (q (q (w 0x274e07889d181d2 0x18d24eac34d0705 0x13843b049d79016 0x11e61b284788ec3) (w 0x2766271857f0ba9 0x148a4edc32b0bc9 0x134c4eec4f9092e 0x11cc272848293bf)) (q (w 0xb1440e49e1873e 0x2796301888a93c7 0x7760ee82890441 0x1e6a319c63308a1) (w 0xe9c3f7479b825a 0xfd428e41f783ee 0x14724f3c43f07a2 0x21ae21f838910d6)))))))) (q (q (q (q (q (q (q (w 0x148a4f4c32f1105 0x11ac29149eb8946 0x7cc2fe49ed8946 0x15f431a49ef8c6a) (w 0x27ce27c87e093e3 0xa3c1b749f5826e 0x169c12485a293ef 0x27ee1c483ca93f3)) (q (w 0x43c0198031133d 0x804318862a93fb 0xcd4197863893ff 0x280e3e087129403) (w 0x2372502c0750e79 0xa4434c48dd86aa 0x28262dc8546940f 0x1ef2505c5750f66))) (q (q (w 0xbcc3d34a0d83ea 0x284613685a6941f 0x3d2509c1130bf9 0x1f6a50ac5f70c2a) (w 0x9b42a347db83fa 0x85c1684a1784ca 0x45a50cc36f0eb2 0x126c0a841178c36)) (q (w 0x286e12785a88c37 0x272a28bc4470a2d 0x6b446f49cb838e 0x287e24d848e943b) (w 0x51a49fc4a1127d 0x169a510c05b021a 0x1eb2511c41b0822 0xe9c2434a25834e)))) (q (q (q (w 0x1712513c8c906ca 0x179c2f144b18962 0x28a62c484ff06c2 0x874110825d0405) (w 0x28b601e821c9457 0xb5a517c161031d 0x1922518c1e1063a 0x91c11dc3230476)) (q (w 0xc6c0f282d68c93 0x245e17989169467 0x171248dc91b0c69 0xd3c17543098612) (w 0xd7c4604a3585e6 0xd2c120435f9416 0xd2e1758345868a 0x28de00880170441))) (q (q (w 0xb5a51cc62b1455 0x88251dc1db0636 0x15f42ed4a3d8492 0x29060558050947f) (w 0x290e2e483030bb1 0x18d2522c2f302a1 0x222a523c28b0502 0x10c42f24a498586)) (q (w 0xd842f04431832e 0x28b60198a2c9497 0x121c01c802f0439 0xfdc2d44a2d945a) (w 0xb5a526c80f07ce 0x36a527c1db0642 0x4442434a518222 0x29562c485de94a7))))) (q (q (q (q (w 0xf3252bc34f0bc1 0x152a52cc3a100be 0x44440f4a5b83ea 0x5cc0b78370903f) (w 0x5ce163830882df 0x3208ac0d30229 0x230c0a883098236 0x297609982e69187)) (q (w 0xd2252fc3310c71 0x29861bf83850556 0x13aa02cc059079d 0xe0a531c3e107c6) (w 0x18e21a4c3490e62 0x121a398c3150636 0x14b429d4a658742 0x25b61b1896c94cf))) (q (q (w 0x2992534c5730bc5 0x6e434f4a658226 0xc9c1a4469f8362 0xc962f58a61064a) (w 0x5221a4c0af0191 0x72435d4a6180aa 0xd5c1204a6b83aa 0x14b4493435786ba)) (q (w 0x1772537c62b14db 0x15cc393442b8856 0x29ce2f3870494e3 0x262253ac7d50db1) (w 0x15e42d349898636 0xcc4142837294ef 0x29ee132820094f3 0x243a53ec965103e)))) (q (q (q (w 0x15f42eb44a98952 0x1d762f6875c94ff 0x17fe1ab85ff0481 0x1692540c5ed0dcd) (w 0xfc41e54a838afa 0x2466091891887e3 0x24ea542c58d0a9d 0x43c0a2493b835a)) (q (w 0x2a26237852a950f 0xdf23e0c5750f81 0x84c4964a8b8396 0x2a364b9897c925b) (w 0x15c2449c8930ff9 0x16463db83270b22 0x2a0a166c2cd0a75 0x1740a34a8f850a))) (q (q (w 0xc22549c10d1523 0x10841e243098242 0x15421e2c3db07be 0xe7c4154a958ae6) (w 0x2a5e2c983c09057 0x24be0cb892f0bc9 0x84a4c2c3a11309 0x7b4171421384e2)) (q (w 0x4b4099800c84e3 0x2a6e21683d69533 0xb8c54ec265107d 0x1472550c991153f) (w 0xbba551c1a9089a 0x118c2954aa586ba 0x14ae22f85b688c7 0xc922dbc16302e9)))))) (q (q (q (q (q (w 0x1edc1c24325839e 0x7f43a84385838e 0x2a561cc8a94954f 0x1eb2554c44d0b4d) (w 0x2c40674aab835a 0xf061e08554955b 0x297a557c2971175 0x1844644a5f865a)) (q (w 0x2ace1ab82ee9563 0x8ea55ac01305ad 0x2ae61818ab78496 0xd7a3b3c1ad0ecd) (w 0x1f921afc485020a 0x6a43b447e580da 0x24d60d489348ed3 0x39a55dca4f0d25))) (q (q (w 0x16e43d940e78876 0x2a560f68a94957b 0x53a1adc35b0e59 0x1154065472d8246) (w 0x2b061ab82ea957f 0x1cc2561c12302a9 0x16c0a44ac58c06 0x27164e28202958f)) (q (w 0x1cc2552c20f1549 0x164c3c74ac9850a 0x2b2e3bd82d28f1f 0x2d405982790781) (w 0x2d624e89748167 0x21321e0c49b116d 0x17ac3dc48b787ea 0x25d624d89aa8f73)))) (q (q (q (w 0x15aa4d5c1b713bd 0xb24528456b8492 0x1d760e7875c8593 0x1dca059c2750165) (w 0x1453e427583f6 0x16462f485908ee7 0x2562164c4750591 0x1ac0a549df80de)) (q (w 0x169253ec1a714a3 0x1fa42ff4acd849e 0x164c3f945ff86ae 0x1db42c347e98a1a) (w 0x1db60b181928b0f 0x53a3f9c1df05a9 0x2c455f4acf8102 0x116622c8526957f))) (q (q (w 0x176a1b5c36b0f3d 0x13843aa89af152a 0x1e7e22988f08a4f 0xba23ecc7d90ea9) (w 0x41447c435986b2 0x13c627883ea91e3 0xb52568c06f0295 0x79c3444ad3858a)) (q (w 0xdc256aca3305ae 0xc41014ad79402 0x4cc03c8a408407 0x11ea56cc2110772) (w 0xc544454027804e 0x21d643a851a95b7 0x27b24bcc41712f1 0x2b241b949ed836e))))) (q (q (q (q (w 0x2b765008ac986e2 0x28aa56fc5630ca5 0x4040bd4a2b83be 0x11940654ae18132) (w 0x60e0ba81630306 0x13f4571c0b1032d 0x65c21180ce95cb 0x9142d444238162)) (q (w 0xa3c5004ae7849a 0x15cc3bf855095d3 0x16ec38685d50656 0x2b523bfc4e10fb2) (w 0xc7c31c47d98e62 0x2ba41ba4317862e 0x171c25c4ae986e2 0x18e2575c4e508e6))) (q (q (w 0x1cea576c3190642 0x1cee0f3894d071a 0x1a7423989630cd1 0x5429d4aef890a) (w 0x2ba411a87308a77 0x2ba63018add95ba 0x1552578c2c305a5 0x1b14579c3990ae6)) (q (w 0x11d44be4af58912 0x92c18189fe95ef 0x256434b826513fa 0xb0439a899105c6) (w 0x2a543624af9821e 0x1e5607c879495f7 0x2484242833915ed 0xdd2494c10f1252)))) (q (q (q (w 0x2bde18d82d7048a 0x149e270870d0a4d 0xb8c57ec03d0911 0xa441104aff8226) (w 0x2c0e0d583709603 0x3c4086813d15d1 0xe244c24b0581d2 0x22024c2c3d1079e)) (q (w 0x1224362869d082e 0x50c02e8ae8882f 0x28e62fd8a389103 0x2b1a574c3ef0799) (w 0x9b43864ac7821a 0x105e20b86c5090a 0x43c4908afd1251 0x270e4e182209253))) (q (q (w 0x222a57ec1a711c9 0x222e1ba8371065e 0x162583c2c104e1 0x11cc24240598896) (w 0x27c2585c4e51613 0x11042d485a70ad2 0xb422b4c669148e 0x269a4f8ca15002e)) (q (w 0x208c43349a788ea 0x1212433c97b0a36 0x45650a811508ea 0x121619c81ef0eb1) (w 0x1cda482c2931209 0x3fc0064a478986 0x2ac0654b0d81ee 0xffc21283ea8197))))))) (q (q (q (q (q (q (w 0x2c3e1528382884b 0x15a2418c1131061 0x1ea416b4aeb95d6 0x18ec44247a98cf6) (w 0x3ac0798602910b 0xb043ff4aed95da 0x2c4e18987fe9623 0x213258ac0f31299)) (q (w 0x1ca258bc2d7058a 0x3dc00647298246 0x2c6e0fa82e29633 0x16fc2414b1d8582) (w 0x2c860878b1c963f 0x65a4fdc43f13f5 0x2bc211818f0976 0x1da608787688977))) (q (q (w 0x2c8e366831d0d71 0x163a138c2710aa5 0xe7c4d0458f86aa 0xcac53449a183ea) (w 0x2c9608788270f5e 0x1482081c0dd0205 0x1222290c4a308ba 0x2c960878b2509b2)) (q (w 0x1c4438582dd0e19 0x192451b470d8f7a 0x95c3c34a37942a 0x130e261851c84af) (w 0x9fc1b94787887e 0x1b60368b00964f 0xf9c227806106c9 0x2c0619a8b26889f)))) (q (q (q (w 0x2a1a593c2a90481 0x269c50a4b29833e 0x74417983829657 0x1ecc2dd835e965b) (w 0x16ee10882e886bf 0x297a597c26d0ca1 0x2cc61ba8371051e 0x131a261c4430985)) (q (w 0x2c5c33d46658cca 0x232258bc1e10ffe 0x18c40c4b3380c6 0x2cd603187909033) (w 0x121a59bc5c30ffd 0x2ce6464836508ea 0xc7e18f828906e9 0x160e2ea826d0b05))) (q (q (w 0xb4259dc34d05d5 0x130428c4a499492 0xaa425d4b3d89b6 0x1464260880e8553) (w 0x3cc39d44bb8a36 0x2d062ba8976967f 0xc5a4f8c9f10d2d 0x2d0e3338b3114f2)) (q (w 0x284a577c39b15dd 0x9a44564a138222 0x22b64ab87f10c6e 0x18c218bc3171661) (w 0x11d45294b31865a 0x1c6038860b0bf6 0x9c61cc848104e1 0xf2c1e7801500e1))))) (q (q (q (q (w 0xdc2038c39f0fb6 0xe7c592460b863a 0x3c4074836494a7 0x2ab622a8aac964b) (w 0x14ea4f8c2c113e1 0x52a29dc79103ce 0xe7c3b54ab5956a 0x2d1e09982ee968b)) (q (w 0x168a4a1c1c31285 0x13643884b49888a 0x180c50988a89697 0x2d361968a5f0c6a) (w 0x182a5a7c2450fd9 0xe9c244460b833a 0x11d44ad4b51821a 0xe7c4a889c692b7))) (q (q (w 0x4341d387ae938f 0x1ebc2e98488874f 0x13c25a9c10f104e 0x1941e644f189f6) (w 0x257c34185fb0716 0x1224239841b09d6 0x43c3ed81870f5e 0x12221c5c951073e)) (q (w 0x8445a344eb95de 0x1a0e0698a148423 0x2bbe4c38aed0ffd 0x2d1e2e483370bb1) (w 0x79c318831505a1 0x2624100897d0c56 0x1d6440f82e10226 0x17a452a4b558582)))) (q (q (q (w 0x27041734b57869e 0x2d6e044890c96b3 0x17f25aec4970915 0x7bc4f74b5f81e2) (w 0x13cc265852293df 0x104c2088b1e96c3 0x104e0d6851a8823 0x2c7e0a48891079d)) (q (w 0xbc03282c113c5 0x278e0a2814b05a6 0xbba503c1a1140d 0xec4245404f809e) (w 0x1e4c12e822096c7 0x175a5b2c1e100de 0x12745b14b679412 0x15ec2ed4b6389ea))) (q (q (w 0x133c3bb4b6989c6 0x164c1dd854c8eef 0x4e4098800c96d7 0x524008814496db) (w 0x456595811496df 0x52401880330a91 0x4c4071487190e2 0x2dc642983729657)) (q (w 0x52416380310ea1 0x2dc417082e516de 0x110c40b42e59042 0x73c3db837e902f) (w 0xfc61fa83f096df 0xbe2395c72b09d1 0x152a49fc151127e 0xc8a5b8c1fd0746)))))) (q (q (q (q (q (w 0x68c44d464d8c9a 0x1f0e26887c29137 0x220a423c8470531 0xeac2a24b73866e) (w 0x134c23d43ab8a8e 0x2dde0e187c896eb 0x14925bcc4010a49 0x4dc4884b7b8996)) (q (w 0xa5c0d383749223 0x2dfe018814696fb 0x2e0609b834d05dd 0x1d0e24f81250e85) (w 0x238a5bac4a516e9 0x13bc4714b8389ea 0x2e1e2f388d4970b 0x22925c4c0e90bf5))) (q (q (w 0x32a452c52d142e 0x6b41944b8b80f2 0x19402e89c68653 0x2e3626f8666938f) (w 0x322013c029004d 0x72c014c0d1084e 0x2e3e0da817a884f 0x123a5c8c2a50f6d)) (q (w 0x3a44be4b938a06 0x17401c8148972b 0x2d7e0748b5e972f 0x135c267842707d5) (w 0x135c26783ea884f 0x2e6e1dd82be9733 0x2e7626884cb07d5 0x67c0a54b9f804e)))) (q (q (q (w 0x9e613c85989743 0xdd2231c4d108c5 0x1e0a127c24f0492 0xcac38d459980ba) (w 0x5d4187817a8f07 0x2a7e54f82e0861f 0x27aa5bac0fd16e9 0x91416b49eb89a6)) (q (w 0x15b42954ba3848e 0x9ce13985de8a57 0x2da2efc1d31511 0x2de04484551536) (w 0x18dc44b85c70f65 0x32544c65d0cbe 0x2a6e2478135025e 0x22325d2c1bf0705))) (q (q (w 0x1edc1c0488d877e 0x2ea6285887e974f 0xd4e0e383530709 0x15c21c2c4470b45) (w 0x15c63db83270b1a 0x6d43e282a70f6d 0x2e443ee47c58eca 0x6a40a547bf8f7e)) (q (w 0x2e4609b84948fbb 0x2eae032805d0bf9 0x11ec1ff83d3072d 0xb843158a7a87a7) (w 0x15d450143ff85c6 0x22a642c88a89407 0x15123a5c1250e95 0x2eb62df848b0732))))) (q (q (q (q (w 0xeba2c1c5830bb1 0x17661e583d10066 0x35625980d5126d 0xbb2259c3bf0921) (w 0x3fc3e941318262 0x1d0607e87408fa7 0x1dd249bc1350965 0x4142474775899e)) (q (w 0x2ec61998b02975f 0xdca2dbc4cf0b6d 0xb945d88bb3848e 0x2392172c1ab0666) (w 0x225c43348e58352 0x2ed605580cc90cf 0xa9440487b702f1 0xa962f4886c82f3))) (q (q (w 0xef2436c1cd0a45 0xccc50e43bd826a 0x216c4388750976f 0x3c45c4485b8a5a) (w 0x103e20784109713 0x1cd2208c4e110e9 0x21d63c880f10026 0x28ba5c5c4611715)) (q (w 0xd1e0d98809068e 0x1c5200ac015071d 0x27420547158f3e 0xf8c262409d872a) (w 0xd3417444c58992 0x58c27981908993 0x4e609c87e68323 0xf7a3f3c4a716b5)))) (q (q (q (w 0x24f222fc39108be 0x2b1c2fe493d81de 0x170c5324a2f9032 0x1fbc489872694cb) (w 0x1fbe09e83708e4f 0x244e1708a7b05c5 0x163a53dc17901a1 0x704572458f8bd2)) (q (w 0x1486268852095cb 0x1d0259dc1371675 0x14342184741894a 0x17fe0d985fe8863) (w 0x2b4a0bcc1cb02f1 0x10a445a4ad381d2 0x24fe250893e916b 0x16ba4e3c06f138d))) (q (q (w 0x17ac4704407880e 0x215642a821a91c3 0x2d6e182830305c1 0x238a5c5c0a11715) (w 0x2de43e44bb989ee 0x9b42a547c989f2 0x6c43b6454b84ca 0x13cc5bd476d8a0a)) (q (w 0x2dee38e86b496f3 0x60e04c81010305 0x1a9a5ddc9f50db1 0x13441f54bbd80d6) (w 0x2f064fa86f4977f 0x12f25e1c4d311a1 0x1a9a266c163099a 0x150c3624bc58352))))))))) (q (q (q (q (q (q (q (q (w 0x172e18585ca978f 0x2d323a5c4a10e95 0xd3c1394b4d914e 0x2f2628285e084e7) (w 0x1cd25e5c0fb14e9 0xfaa5e6c75315da 0x65c0678505080a 0x32064c4230192)) (q (w 0x12ea03ac08100ea 0xcac48341979316 0x138446289b2880b 0x1a7431a4423873e) (w 0x42c43a8ac48a0b 0xccc4108bb105ca 0xb960d58757105e 0x1a760a28b330295))) (q (q (w 0x222243dc32b10f5 0x3f40ab48c583da 0x2eac57483ce9667 0x161434786910c6e) (w 0x1d360e8874c95d3 0xb8243bc39b10ed 0xe5423d478b8f16 0xad615a8b26872b)) (q (w 0x1792593c333120d 0x17b44a145978b2e 0x1e5e04f87969287 0x295a5e7c4370a35) (w 0x11b43f54a578bd2 0x1efc13947eb857a 0x1802139c5eb064a 0x11fc2e243258662)))) (q (q (q (w 0x2e1e27f8b8688ff 0x21b2548c10b1521 0x6dc4f5486d89a6 0x9244234bd189fe) (w 0x122124c5a30b4e 0x7bc42a4049885a 0x13ee27d87c6885b 0x115e265845707d5)) (q (w 0xfaa3e3c1071155 0x219a42acb851706 0x17f42b44b8393ce 0x252e00c894a8ad3) (w 0xc322c1c5c70b05 0xb1e2e482c7066e 0x1e32532ca651061 0x2e0c56880ed1016))) (q (q (w 0x172a076c06f033e 0x2e0e18585d10c76 0x53c0a8808d05f1 0x2f4e57f8114970b) (w 0xd263db81790691 0x6523d1c4cf0f45 0x320cac35b0a1a 0x1f043d94bd58966)) (q (w 0x2f5e26883948f83 0x2e92259c1290965 0x1f445f4ba59012 0x2f6607c800c917f) (w 0x2e8c4244bdb8202 0xdde1bb857097bb 0x78439a813f0439 0x13322b8c1f5163a))))) (q (q (q (q (w 0x4bc42744cd89e6 0x234444f8b9897bf 0x124c5ef8be1801a 0x9d413744938932) (w 0xce4133858103f6 0x2f8e43a880a97bf 0x10725f2c82f04dd 0x2ada0b2c50102ca)) (q (w 0xb8c1708b5b04ca 0xb8c1328aa697cf 0x1cca553c2c10e36 0x2c34522473389a2) (w 0x24f25f4c4a7121e 0x10bc0c74beb80d2 0xb144d2442f8326 0xed42af83de934b))) (q (q (w 0x13445eb898f003a 0x157e1c9849d08ba 0x12a45f4899d0ced 0x194a254c1d505e6) (w 0x13444a1465381de 0x128c2f688b28cef 0x10c02082e69167 0xfac0e188b28087)) (q (w 0x22cc26589429167 0x128c39948b38e0a 0x1c1433b88b28e67 0xacc1be46778dda) (w 0xbcc1a681231582 0x22ce327833a8567 0xa9c44c87b70fc5 0x25ec33242a7836a)))) (q (q (q (w 0x250e1fb899a8fc7 0x217453383f70029 0x266e1fb884c802b 0x222a459c6311165) (w 0x32445cb010e62 0x2c06570899d8f2a 0x2b525f4c89515b9 0x73c1394a939526)) (q (w 0x1ea60f087a884e7 0x297256acb6d17a9 0x2e5c51c4a5d869a 0x162c1dd8550972f) (w 0x2c2626d8b088b17 0xe561f58b990729 0xf7241cc0b11071 0x10961ed8551084a))) (q (q (w 0x2a6a5eac25d16a9 0x5c3014a9b8a16 0xb4c4c48a5f0226 0x1d64171896505a2) (w 0x4a40064bed8582 0xccc198858697df 0x28661608a188b0f 0x2bba5f7cbef091d)) (q (w 0x784160842d1062 0x2fbc08f848e95df 0x2106092884097df 0x2fc63e78b1902a1) (w 0x19923f4c3b30fd1 0x10925f9c51b095a 0x1eaa025c0410096 0x171c39544258ace)))))) (q (q (q (q (q (w 0x2fd641085fc8f57 0x2d1a352c96f0d49 0x11741f5496f912e 0x14f41f785a897ef) (w 0x122c21589b68a7b 0xcb4192442b89ee 0xf161c983c4864b 0x11de2e284770bf9)) (q (w 0x168c2d485790531 0x2fe613e8980936f 0x1d2246cc12511b1 0x4bc2fc4bfb81fa) (w 0x17e60da83550a16 0x186a429c8531421 0x1434571461b81fa 0x19407881469423))) (q (q (w 0x11a424e8b7695c7 0xec61d8884096ef 0x1e8c2db83270149 0x169a052c3e9036a) (w 0x224a1f4c57d108a 0x137c5e748418a16 0x224e0dc8ace908b 0x2b3e2be88430b4d)) (q (w 0x1fb25a9c39f16a5 0x3bc57b47ed849a 0x4a443e4bfd833a 0x2ffe14a82208253) (w 0xeae29685750755 0x1f3610f87cd079d 0x1fca600c06b1279 0x114c5fb47f381e2)))) (q (q (q (w 0x282e2708a0a88a7 0x2f62283c4990a0d 0x1ed42294bd991a2 0x1c024c7c49d131e) (w 0x2d65b183eb016a 0x3741eb80410019 0x1c0443e83b5131e 0x2d422e83910e66)) (q (w 0x22842484041893a 0xbec49640b5876e 0x15bc0e1823d04a6 0x8c2af840b13ba) (w 0x27d406e800d131a 0x2d439980410a7e 0x37624e845d0722 0x27ca11ec7c10e11))) (q (q (w 0x263458c40dd81ba 0xf7c2d6840a84a7 0x1f84081801d0046 0x94c06e84f90a42) (w 0x127422e8391016a 0x8e22e89ab0e66 0x1f840be84bd07d5 0x1e0205ac02316c6)) (q (w 0x2eb406d40dd94e2 0x92c54e85d3154e 0x1c3c38d873516b6 0x1b6426c82c10d2e) (w 0x61406e85f106ce 0xfac23484bd02b2 0x40c2918525001e 0x1f8405a8399020a))))) (q (q (q (q (w 0x27d424e8b6316ba 0x136407280230082 0x37411e870482b3 0x148c25e8469030a) (w 0x2d741cc80b507d6 0x56427c8b630fc2 0x1060118041093a 0x8c24e88550019)) (q (w 0x3205ac0f7131a 0x3e424e88d110c6 0x32020c0b50082 0x10442a847b0726) (w 0x12f2020c49d0046 0xfac277848f01c2 0x12740118b630082 0xfac44e82be8047))) (q (q (w 0x8c26884cb093a 0x1060db84d48047 0x2d64908afb0911 0x37616f85c11051) (w 0x19a2070c5010bb9 0x3c409e85fd12f6 0x5665dd86f481f3 0x24cc380417d8df6)) (q (w 0x8f630286ca830b 0x8f417887bb0309 0x99413686d90dce 0xcac19a833904be) (w 0x3760fa80dc830b 0x3741958a6914b5 0x7d60ed8a3c81bb 0x1d6211ec57511fd)))) (q (q (q (w 0x169c129c26904da 0xc4c588426d8502 0xc6419089d6857f 0x1cd44a18a66876f) (w 0x1bea1ebc52d0a72 0x29da22ec68709a6 0x1304523449d8502 0x135639a86d88983)) (q (w 0x13a277cbc50d69 0x2f1c494404d809a 0x138408789690ec2 0x146a280c0f1009f) (w 0x52c208897b089e 0x13844ad819f1046 0x1a745638b24889f 0xe942da84828a43))) (q (q (w 0x1b121d2c4df0aee 0x15d4362455f89c2 0x232425d456f89c2 0x11a623489ea8aef) (w 0x104a2d6c5e711ad 0x170416644138892 0x112626b88a2859b 0x16d645884d9163d)) (q (w 0xa3c168824d0b49 0xf44bf45dd8636 0x1b1618a8af08d3b 0x1d4a387c335147d) (w 0x19742ec4781848a 0x2b3c4b98a089053 0x2ecc1b848558aea 0x210c12e8a0890c7))))))) (q (q (q (q (q (q (w 0xce40fc875884bb 0x1d6401c871a83f3 0x18de31b88289087 0x1b2a22cc4fd08b1) (w 0x210c4ff42f785ee 0x2286421897c9053 0x1c6c31583311661 0xb0400280d31226)) (q (w 0x11d623a896081a7 0x222a458cb4d05ba 0x1c7a46bcb350c06 0x42c2fb471f8582) (w 0x2a5c2a945f7820e 0x11c30b48ff8a9e 0x235a023c1b1085e 0x202c4334617929e))) (q (q (w 0x52c0a2878700ca 0x464001807290cf 0x8ce11986ca8007 0x102a351c6a30d49) (w 0x6ec45f46a58ac6 0x1ee03d86ca917f 0x32117c22f0d95 0x7b44cf49138d5a)) (q (w 0x43c2a6854f0732 0x24865ea87588a9b 0x29fa441c3031105 0xfcc3d54929830a) (w 0x2ff412f8688925b 0x5141ba802f06e2 0x24ce077831d0296 0x210c341c0170d05)))) (q (q (q (w 0x2e640bf49438e36 0x128c5e1417f8a1a 0x32e05080ca92d3 0x1b2a4c7c3e309d1) (w 0x17442e5455d8aba 0xec625083b08b97 0x2e2a3f5c1bf0fd5 0x4041ca499f8366)) (q (w 0x1f0e25187c2872b 0x11624ebc4d313d9 0x72c3df44598382 0xace0dd82b28f7f) (w 0x109a4f6c1b31601 0x98c12e44278132 0x406080817e84bb 0xd220bfc1bf14f5))) (q (q (w 0xde41bb4349837e 0xde62b2853c86ef 0x1b2a29ec52d10e1 0xab436542ab8556) (w 0xabe15786ca855b 0x1b2a0f4c1e90d95 0xadc365429f853e 0xae615c86ca856f)) (q (w 0x1b2a2acc5590d95 0xbc4365455b8ab6 0xaee15d86ca85e3 0x1b2a151c2a30d95) (w 0x23436542a18542 0x24604886ca811b 0x1b2a049c0930d95 0x20c3654087810e))))) (q (q (q (q (w 0x1de03b86ca8107 0x1b2a03fc07f0d95 0x89c36542f585ea 0x81610286ca844f) (w 0x1b2a103c2070d95 0x82c365420d841a 0x22e04586ca8417 0x1b2a111c2230d95)) (q (w 0x8243654225844a 0x8ae11586ca8413 0x1b2a114c2290d95 0x8b436542318462) (w 0x158610a8560845b 0xbfa04ac2150129 0x85417e42ff842a 0x85610a82f885fb))) (q (q (w 0x154a17cc2b90461 0x24c1ed45538416 0xbdc1a946cb8942 0x17e02f89e486a7) (w 0x21c610582f105cd 0x8143db49e5869a 0x4dc1a682e706fa 0x179c21549f385e2)) (q (w 0xe0a215c4970046 0x28b21c1c2b905e2 0x28f61688b170b86 0x1a5246bcac711ad) (w 0x22b43938473144e 0x25f2393c951073e 0x289e01e839f15c6 0x28fe10585590459)))) (q (q (q (w 0x894523c1310019 0x21c5234225803e 0xbc417c4a4785ea 0xba40f4834485f3) (w 0x342174c2f1045e 0x26e04d82ad0106 0xcac1a6860b0dcd 0xbaa1a2c79b0d82)) (q (w 0x52c0ce86e705e2 0x1e6c360834501de 0x26c0558a99001a 0x64a04dc1c1019a) (w 0xd2a0b4c16909e6 0x52c0ce86e705e2 0x9040b380e301ca 0x343cd86c10136))) (q (q (w 0x2ac05780831532 0x7040688053019a 0x39456f840a8137 0x59c04a80e30722) (w 0x134409d800b025a 0x1b042b186528017 0x194c36040e382ea 0x38c2b18161025b)) (q (w 0x2c006801d013a 0x90405581c109a2 0x5ac25e400b815e 0x2c1f584cb09e6) (w 0x2e05880af0482 0x201404eca2d1471 0x7842e182c50586 0x96418987ff0f32)))))) (q (q (q (q (q (w 0x4b2071c2430dea 0x1bb4071856304aa 0x3c042801f003a 0x76068805305b2) (w 0xfac1c886a50ca5 0x1e6c1a281690d82 0x7454c8095001a 0x34404d800b0276)) (q (w 0x70406680b10156 0x70406680b1173a 0xc7455a89328017 0x90200ec19d01de) (w 0x181200fc2af0546 0x24a02fc79300be 0x2560a8814f042a 0x2600484a70789))) (q (q (w 0x26e049855d07b9 0x33610582f10fbd 0x43c0c385410f11 0x14c3a040e38b7e) (w 0x59e07b8a44825b 0x5520b4c08712d5 0x59a0b5c9950faa 0x10c0064167823a)) (q (w 0x8433c404382d6 0x2dd407e89cb02ae 0x8625282f303aa 0x17f422084390cd1) (w 0x11ec1c38a5907a2 0x1bc0a380e501d2 0x414176419d95c6 0x320e0c20b15ea)))) (q (q (q (w 0x24320b5c16b00f6 0x10a45ac4255810e 0xc6c4fb42598922 0xd1619989968547) (w 0xb144da80391471 0x7844c3873b028e 0x212a1e2c79900de 0x51a0f1c9bf03c6)) (q (w 0x2342019c0330076 0x133c0b243dd9732 0x59628383dd115e 0x154212cc12b04b1) (w 0x245a205c3b9041a 0x1b22093c1270412 0x7aa25ec07b05ee 0x8c411782ab05d2))) (q (q (w 0x280a0f5c55b0416 0x291a174c8c1091a 0x84c117448d8416 0xfbc31942138466) (w 0xdbc4538920845f 0xdbe19882c11432 0x6600d80190e69 0x1eba267cb4b0bc9)) (q (w 0x133e1cf84cf0ae6 0xbb2279c11d1469 0xb6c45845518416 0x158e10482ec85b7) (w 0x1600280e90d11 0x2122305c4e116a1 0x27bc302821d00ae 0xc8418c8bcd01d6))))) (q (q (q (q (w 0x2c440f08987085a 0xbe202bc2c1162a 0x10b603f855d0412 0xe7c06e84d91419) (w 0x194e4d688cc81bb 0x7b412a81050f11 0x126c4ba8229001a 0x15641038a8484ab)) (q (w 0x1b2614889988d4b 0x1a9c03581a7163d 0x24223a0c43508de 0x177a3eac4f71772) (w 0x73c5d345df894a 0x212e25288f48fbf 0x212c23184570a49 0xfaa22bc4a503aa))) (q (q (w 0x1f263e48b790f96 0x5aa0e1c4970386 0x7540b382f302d2 0x125c3e4416b894a) (w 0x11cc3f988ca8f93 0xfaa3e5c70b0b86 0x118c27ecb7909fa 0x212e0ea84a508ae)) (q (w 0x163410780b304f5 0xf12059c34d0fbe 0x2cc36080ef149e 0x114a059c6d90f92) (w 0x128c29485250996 0x132e3e184f1041f 0x13c603d80870019 0x292a292c6031591)))) (q (q (q (w 0x91c50d458d8a16 0x149641085248f93 0x12c23e3caf70f8d 0x5bc3ec44af895e) (w 0x1cdc3338665065a 0x5be1608989095e 0x12c635a801d0d81 0x33c05080ad07d5)) (q (w 0x2f241f540ad976a 0xfaa2d6c5e70b5a 0xbc413947d98162 0x4c008873484e7) (w 0x2aa2008c0191006 0x2f8c0a247df852e 0xcb414789d0915f 0xb0458189cf0d2e))) (q (q (w 0x22c60d5887514f2 0x6e43b68a1107d5 0x23461cc8a708edb 0x2a2a47ac1a51679) (w 0x26b40a24909856e 0x514558814a921b 0x24860cf84c2922f 0x24ce511832d0b0d)) (q (w 0x13de2f384f711a9 0x2a3246ac20b0a9d 0xfaa4b5c011088e 0x16242f480e116d6) (w 0x27c15680d081c3 0x100c07040d18366 0xae42f485890ab2 0x1dc09a8a4081c3)))))))) (q (q (q (q (q (q (q (w 0xfc2106c3bf041a 0x1f7a1dfc81715e6 0xa5c55584131266 0xab615688388807) (w 0x3d44a183250c29 0x93c2c340f5802e 0x1f7c28d8a23065a 0xa5c2268aab155e)) (q (w 0x137c28d4325835a 0x23d42618b430876 0xe8402c4587834a 0x18b43b985fc80b3) (w 0x2bc150827a8c2b 0x2be2ca820706c6 0xdc2103c4d91195 0x207213dc37315b6))) (q (q (w 0x2ebc58e42a190b2 0x16560e288a286c7 0x20fa3b9c2190e69 0x17d42c648398f92) (w 0x155640385548b1b 0x21cc2d385611529 0x16c614a844b0b62 0x10a403c1251125)) (q (w 0x85c3a948598f9e 0x203c1d68b38842f 0x2cb21d6c43b0886 0x9941014893869e) (w 0x80e0f086050442 0x1b9a451c3610db1 0x1db2465c6d9069e 0x78451e476d8246)))) (q (q (q (w 0x123c08287829267 0x1f1c46747838bc2 0x1f1e0d582c1114e 0x250e03b80830019) (w 0xda452f80050c05 0x178c2b989810bba 0xb042928a790656 0x160d588b909b2)) (q (w 0xc5c27683e1098d 0x180c142867d0d0a 0x173441089bb1756 0x1740d588b9095a) (w 0x2c7c36c87f900ca 0x200422388b909b2 0x2dec0d585f508fa 0x1b9c37d86ed0e0a))) (q (q (w 0x17d42858276862f 0x96213bc3170a0e 0x9da12cc49b05ea 0x1cc434442778b1a) (w 0x12444ba841c862f 0xbd409580930fce 0x57c00644ed8932 0x28403b808302ea)) (q (w 0x177615d890109ae 0x21d434b83150f8d 0x91452f467d8356 0x1cc458183750ea6) (w 0x229c33e80e90c06 0x1bb42cc82c110ea 0x1bec0d587010db2 0x276c38d468596f6))))) (q (q (q (q (w 0xa604c80288f8f 0x165e14f83550b2d 0x1b6438f89ab0d81 0x2d7421087e78dce) (w 0x2dec13b84970faa 0x11c213bc27713ea 0x11403586a7037e 0xe6402483c3079e)) (q (w 0xd22024c6fb088e 0x27b44a1800d0132 0x1a9c5cc812f026a 0x41446688e50d82) (w 0x2dec37d8049092a 0x1c1437682770b2e 0xadc4a180288093 0x3408288e50d4e))) (q (q (w 0xd540da85f90862 0x22e43d2875e8053 0xa4360819f0986 0x173423e86fb077a) (w 0x9dc024840d16f6 0x2092014c6ed0e0a 0x125c2f585e10f06 0xa613b85cd0052)) (q (w 0xd3c178813705d5 0x1b0446686b48093 0x1c7424981358df6 0xa4011884f020a) (w 0x6ac2cc80048053 0x210c4b540058022 0x21ec13bc8210eb2 0x1bb401487050a7e)))) (q (q (q (w 0xa433886b50db2 0x1782175c6fb0e3a 0x1c6c12a832b06f6 0x1b6428e84bf004e) (w 0x41425986710d46 0x55c0e88199091e 0x2fbc07f82f7010e 0xbac37d849b0052)) (q (w 0x125408287c6804f 0xfaa043c5930776 0x2e643bb8b8f0146 0x3bc12086c1064e) (w 0x20f434b830101ca 0x27e42d3825f1072 0x17342f2896d0ae6 0x9dc051c35506ce))) (q (q (w 0x21c33886ed088e 0x1ad438280290a7e 0x1bec01382eb0db2 0x2a6c3bb8394804f) (w 0x2dec373871f0d82 0x9c01484971736 0x17ac2f040298db2 0x1c6c195802901ff)) (q (w 0x9c49c81050db2 0x1472014c58d004f 0x12401441d197e6 0x9e01389f5004e) (w 0x2272014c6850dcd 0xf740b2841d0e7e 0x1792024c5070932 0x7a4420835b0b56)))))) (q (q (q (q (q (w 0xe4c04583df0426 0x1c7409782fb083a 0x126442788e30916 0x2ea401380290aba) (w 0x2ef458f4029804e 0x15b42d9843508ce 0x6ac360877707d6 0x1bb435a80870e3e)) (q (w 0x19c42c486d90dce 0x7c07085590e3a 0x1a942c4879d0482 0x1e2200fc029004e) (w 0x7c37d40299016 0x1c04296891c803f 0x7c09b8b910732 0x384105891081c3))) (q (q (w 0x13dc215401f803e 0x1200fc027003e 0x1c1437686e70bea 0x1638e86b50db2) (w 0x1bb458e88910ee1 0x1ad436c87010e0a 0x9e00f871d0df6 0x122c08280490269)) (q (w 0x9c024c499109e 0x19c400240278e3a 0x28c38d4005804e 0x1dc41cc8495020a) (w 0x1437686b5088e 0x19c438e86d9010e 0x1bec3828027003e 0x1dc41cc8b90800b)))) (q (q (q (w 0x141e086ed0d6a 0x122013c705003e 0x2b42002c0050782 0x1bea024c06f1386) (w 0x9ea002c005004e 0xa24083860314be 0x6ac024878d10f2 0x1b9a013c2c10fe6)) (q (w 0x1c7435a80271752 0x1400f86d90dda 0x1b641b18700810f 0x21c24c8671003e) (w 0x7c17f872e810f 0x1452b80870782 0x1b02002c6fb010e 0x394077847b09a6))) (q (q (w 0x1dac0378387028e 0x41424b801f16f6 0x145ae83991272 0x1600280230dda) (w 0x1200fc0fd0b29 0x24c22f40058a16 0x2f6408140878aba 0x12c045840107a6)) (q (w 0xed443e83db07aa 0x22e2025c3910932 0x2adc34b40a3912a 0x1f6406740e18e6a) (w 0xfaa067c1b31202 0xaec48080cf08b6 0x4d60af84f08207 0x59619c82530bb5))))) (q (q (q (q (w 0x27fa09ac1350325 0x35c4b541e98546 0x172418a82c70e26 0x23dc30380390666) (w 0x15d413b40d78582 0x176a109cb73066e 0x11a12ac5d506d6 0x111c11e404782c2)) (q (w 0xb1e441823a847b 0x1dea175c62907cd 0x174c3ef42fb9216 0x33a1adc767143a) (w 0x33e0b1815f00ea 0xccc50c88431589 0x5842174163890a 0xb4c55c82d482c3))) (q (q (w 0x40e0d9810286c7 0x1de03b82091481 0xba21b5c50307d5 0x169a174c33311e2) (w 0x1d8c0c94287850e 0x6d4097815f0f2a 0x264041834882bf 0x27ca041c1b515c2)) (q (w 0xbc43ae4193836a 0x99c4b98be48693 0xaac560437b8672 0x64e1788193026e) (w 0x4e611581390449 0x31c0588b9902f1 0x223c5f040c7868e 0x87a0bcc4990f36)))) (q (q (q (w 0xf41e742259092 0xd1e28f83de8457 0xeee2f681d713a9 0x13c21dec4cd07d5) (w 0x1c9446c83c381ee 0xbd42a843d3824a 0xf6e363877a87ab 0xb0407580f3022d)) (q (w 0x45e1a8837e81e7 0x45a1a8c5e906a5 0x45e3b281b50556 0xd4e0f8825d043d) (w 0x1b021efc31d164d 0xbc40e0440182f2 0x82c17884c8881b 0x10862408146883b))) (q (q (w 0x10ae08782c11541 0xbc405787b71211 0x2534039442f869e 0x119e2298bd08863) (w 0x11c60da87b706f9 0x122e03780ef1741 0x124e1c08aa50f6d 0x1dfa264c1a914c1)) (q (w 0x1042d644cd8416 0x2aca020c5e706c2 0x18430144f78416 0x25a43cd800c80c3) (w 0xdc41468a008a0f 0x142e1058888851b 0x14160f281e70a09 0x16a42be80bd108d))))))) (q (q (q (q (q (q (w 0x2f60f285350b46 0x1d9408b829f0f6d 0xd4615c8350822f 0x147e0e384a71665) (w 0x5322a8c2bd1125 0x1f2411d456d89e2 0xaf402388988b1b 0xd3409182e706fa)) (q (w 0x2e6400f4047838e 0x163c5cc82a6803f 0xbd40e042a7906a 0x6c43cd856c8b2b) (w 0x15b607e82f50246 0x62a154c35d0551 0x7c0ba830f04a2 0x2840d880fd09ae))) (q (q (w 0x5d60468102803f 0x2c320c5cb0d02ad 0x2fc2128c1530ac6 0x4d40a7435d897a) (w 0x24641e18ac2826b 0x12f625282f5037a 0x1022b1c11d09e1 0x37c42c404189fe)) (q (w 0xbcc1a68a451256 0xbcc02140df8246 0xb52021c4f3069e 0x1a9a1a7c2d115da) (w 0x17f40cb45978372 0x130c08681091192 0x3ac5a68906832f 0x6ac270851a8987)))) (q (q (q (w 0x11541f545ab888e 0x180c51d831688ab 0x26040338579142a 0xa4c08989990222) (w 0xc5e3f1851880cf 0x1e6c006820914b9 0x20c4a184268413 0x109e3cd8209056e)) (q (w 0x1fe045807f0019 0x19e16080671635 0x1ffa2d6c50d0ff9 0x15222d9c1dd136a) (w 0x137c456454984d2 0x8ac17145e989b6 0x18d44058bab0bfa 0x84c22382770672))) (q (q (w 0x1c14384822b8582 0xb0416980e9002e 0x1ad437d875303ca 0x18a60cf88668bf3) (w 0x3c422387c90455 0x140457c422b81d2 0x8e410089528a03 0x191c2fd83230c56)) (q (w 0x92c5f385f7020e 0xa64ff80288403 0xb544a686290401 0x1c122fbc2c11522) (w 0x2602115c5f70456 0x9dc41c825304be 0x8ae1158707088e 0x1caa014c0290c69))))) (q (q (q (q (w 0x12d45118a830aca 0xa44948165105e 0x92c16082010632 0x8ae11586fa8bef) (w 0xdea051c7870145 0x1ad21bdc2c104a6 0xa2115c5f90456 0x91412f832d0b32)) (q (w 0x21d41ba875306e2 0x1d5c41788288bf3 0x1a160d583330c0e 0x1c1c2cc8a790051) (w 0x17e418d83150d0a 0xb4a342c1ab10ea 0x110439546a38fde 0x5944b984b51446))) (q (q (w 0xc544ff8929105e 0x181c42182a30d46 0x1bf419988f711f6 0xa8e16086850df2) (w 0x181c1bd884303d1 0x1adc223833301ae 0x8ac15186b30d62 0x15d44fc88aa81af)) (q (w 0x5c5ef84470426 0xb0416980e90ea6 0x574405862083d3 0xcdc18684dd0e36) (w 0x1d4c00b85c9168e 0xb0416980e901de 0x7a60f487048457 0x1f241248c010475)))) (q (q (q (w 0x2f7c22382130aea 0x3bc31442138582 0x7a410987048547 0x202c4f3889683d3) (w 0x7a60f487088427 0x1cc44588bb10e0d 0x3c407485990c06 0x7a433e88a70356)) (q (w 0x9345a741e98582 0xb4c00b80e91156 0x11da126c2c10ea6 0x1cdc4a6852d0b8e) (w 0x300412484390882 0x2f7c31a8b7101c2 0x2d7c2ba8b730582 0x2dc41608bdf0c6a))) (q (q (w 0x2b3223bc57516e6 0x7a437d4247848e 0x46206bc6b501ae 0x13840a383cf0066) (w 0xb4c162877b1756 0x293208cc619088e 0x279c40181a90532 0x199c08c80e91756)) (q (w 0x22cc31e874516d2 0x18d431c863b0c02 0x239414c85a88233 0x111c2ec881d0a6a) (w 0x7a62fd865d0c7e 0x1b64373840d0e01 0x5c0f4440d89c2 0x12d616980e905a2)))))) (q (q (q (q (q (w 0x171414c897110a1 0xe2429a85330b52 0x200c1e7803b11ca 0xb0c16884b500ba) (w 0xee22381190b92 0x12d62bd84e30ba9 0x172425a840d0075 0x205c1f3403b8232)) (q (w 0x3a4168801706ca 0x14d4401436585a6 0x16f4168836500ba 0x2b3c1c284dd09c6) (w 0x111c01d857d07d2 0x159e2b385388077 0xec573842505a1 0x67c051403b888e))) (q (q (w 0x200a051c6390476 0x198a00dc0650036 0x16a41d782990c8a 0x29440e8856513f6) (w 0xebe2bd857d088e 0x51c40180d90681 0xa6441685d88683 0x199c33486430cbe)) (q (w 0xd040a080db12c6 0x111c0f483af0352 0xb5400d857b0afa 0x17401983ce8037) (w 0xc1c3a2801a8067 0x17241818319060a 0xec3e4840d0146 0x6e2be84470066)))) (q (q (q (w 0xb5440b85350c6d 0x2b3c26e84e30b7a 0x1f2420680a307d2 0x6c4418385088e) (w 0x190414c401b8076 0xfe40358bab0b52 0x111c3af81d113ce 0xa6429785a88067)) (q (w 0x199c06a86430b8a 0x50c0d488030712 0xc0c52187450066 0x1f2420680a30b92) (w 0xb2c07480ef088e 0x15ec2be803b0036 0x196c1fb85d88067 0x191c32584e3112a))) (q (q (w 0x1034051832307d2 0xe1444184470f92 0xec00d80ef0066 0x1bcc09b89e48037) (w 0x1bfc37286d7081a 0x176200dc0d70036 0x2fa4271866107ea 0x20042d588b915ba)) (q (w 0x6c38281ab088e 0x1741e7401b8e12 0xd9201dc3a30067 0xb0c3d989d909ba) (w 0x27e442a81190b92 0xee223803b0aea 0x27e401d88830145 0x1c14223857510aa))))) (q (q (q (q (w 0xe141fc8be88077 0x6ac2ba88011172 0x6c384803b0e0a 0x6e35a86fb01ae) (w 0x1bc3c682131171 0x1b043d084ee8077 0x4401d80ed0bde 0x6c17e86d90036)) (q (w 0x137427186648077 0x22e43af89e701de 0x124a051c06f15a2 0xd340cc8137018e) (w 0x11ec1088bda81af 0x272408cc4bf01b7 0xd3406b84ab0dea 0x17bc38086c109de))) (q (q (w 0xe1c1e380a3033e 0xec00d806f1006 0x1054332403b8dce 0x1d7c4f380ef095a) (w 0x1dc40378ad11172 0xee01d87088147 0x146c26384370b05 0x1a0434a88970a32)) (q (w 0x16644f38b251016 0x3b40378ad10f1a 0x1c1206bc2c10fe6 0xa4c382403b8076) (w 0x6c01d81ab0092 0x145c2e386648077 0x67c3b8839d0f66 0x15d41c283f70146)))) (q (q (q (w 0x1ffa024c06f1006 0x137439b82c31106 0xe144fc83f70092 0x111c24e88030aea) (w 0x1c243b8839d00de 0x1bec382801b0076 0x289c019401b8d6a 0x3a4171885312d6)) (q (w 0xb0413b8af9021e 0x111c00286d90dea 0x52c03281968067 0x74201dc0ef119a) (w 0x1d7c422803b077e 0x1b02024c20b088e 0x67c27786e7085e 0x1c0437a80490356))) (q (q (w 0xce00d80050066 0x1c12024c2f1084d 0x85c52640338066 0x2c941718b091072) (w 0x9b4087899112b2 0x1b6453288770582 0x1bc40184470dea 0x2e62051c0a30356)) (q (w 0x136c240819d0f1e 0x3b6037876f09b2 0xd8407681190a2d 0x1c0436086f50146) (w 0x6c00284ab0b9a 0x200c1c383c70916 0xce382803300de 0xe9401d83f103a1)))))))))) (q (q (q (q (q (q (w 0x1bd43af8447073e 0xee019801b000a 0xd8a051c0050de9 0x152c1e782c10286) (w 0x28c1cf86d9104e 0x3b402486e681db 0x6ac0cf84ef0d82 0xcc00d84470076)) (q (w 0x1dc4382403b8e0a 0xcc01d80a3073e 0x2e241ff401b8036 0xb0457c810f0b32) (w 0x1104239895e8067 0xf3c0c384890872 0x50c3c48265144e 0x2be4087899101d2))) (q (q (w 0xe6c21c88728077 0x1ad400d86fa81db 0x5145ca87888037 0xdec27c87e1020a) (w 0x4662cc88750e12 0x3945eb8b6d0db1 0x13d408283eb028a 0x125c3da8b5d0922)) (q (w 0x2b545cf82288283 0x82c17882b70262 0x1c0436c86a71736 0xe643d883cf00a6) (w 0x46624b81190282 0x75c4ee8b61177d 0x125c38086a71736 0x50621a844b0263)))) (q (q (q (w 0xc0c01441198232 0x29e42fc85250f92 0x14440be859910ea 0x1f9a0cec1190dce) (w 0x67421a817d05b2 0x1cd208cc1190a22 0xf3c19b8143017a 0x4141cc83cb05c2)) (q (w 0x1c2427c87e116ba 0x1b9c0ac81410582 0x1a9c5bc8464817b 0x125c16c85f10fce) (w 0x69c1b381990036 0x2f400d851102fa 0x2f600d81190036 0x4663e48ae705ad))) (q (q (w 0x32e23280cb07d5 0x58a05ec0bd0de9 0x1ed2083c8f9020e 0x10d423288730732) (w 0x16c435384970262 0x1b9c1e387010dea 0x5f2098c01b017a 0xa4c4df81df020e)) (q (w 0x144405e87090262 0x64c36a40bd8036 0x5f417484768263 0x5f20a0c4970a22) (w 0x50411b8247049a 0x23020a0c5750a22 0x24a421c84410f56 0x14440a08855030a))))) (q (q (q (q (w 0x17403286888283 0x1fb416b41638296 0x50437a419d9746 0x151a0a0c0bd0036) (w 0x6720ebc5450d3a 0x504384419d848e 0x77e16386928283 0x5620cec5750339)) (q (w 0x50405e801b0ae2 0x24a454940a38146 0x107437382d30b7a 0x64406540bd8e12) (w 0x2b844f68a990156 0x11644a180bd0626 0x1a9c0db84d30f36 0x1b9c2f88a7d0962))) (q (q (w 0x6c57c86d9083a 0x24a205ec0a30e02 0x32e1698abb0b7a 0x5063168a2b0bf9) (w 0x5c40b6831915d5 0x28ec1e240cb8196 0x50431280cb035e 0x28840a381090b62)) (q (w 0x2f40378ad113be 0xf1c38087090832 0x2f6051801b0a22 0x1c22065cb530e11) (w 0x2f605180bd1056 0x16422082eb035d 0x50c4be8a27079e 0xcc5858789030a)))) (q (q (q (w 0x3bc078810f1322 0x26120acc41901d2 0x704225806b09ca 0x1b6402482f10d4e) (w 0x106407480f102b2 0x1b9c07786c10e02 0x2c2c19b856882b3 0x3c4087899114ca)) (q (w 0x2cda0b8c41901d2 0xe844f684870626 0x3a40a0802b021a 0x78451c414180de) (w 0x50431281af158e 0x1bc0b885b10d4e 0xf1c07480f102b2 0x50607786c10e02))) (q (q (w 0x10d4220820711d9 0x3a4078888082b3 0x5660ac898482e3 0x17c40b88b051616) (w 0x134c0db814106ce 0x3bc07885110d82 0x1c2420c80bd01d2 0x1c2441580a30036)) (q (w 0xec01940bd8146 0x17fc0c18a988067 0x1e6c232894301a2 0x6dc3bb84d309fe) (w 0x1b9c53e84b10d4e 0x6c57c86d9019a 0xee0518701017a 0x7840a0c73b1471)))))) (q (q (q (q (q (w 0x277c51081470212 0xee051803b00de 0x17ac52982730db1 0x60e2f588dc82e3) (w 0x60e0c1801d0dcd 0xc540a3810d12fd 0xe2c5198a93138e 0x60c36081710dce)) (q (w 0x255c3f885730af2 0x60e2e685110a5a 0x1f2c45184d9125d 0x51c0cc8441020a) (w 0x2c840768ad110e6 0x14fc1cf818300de 0x28c05e801b0076 0xc6c18a8b2e8077))) (q (q (w 0x2df447e87ad028f 0x26454c4183834e 0x250c06885ff061e 0x13fc3bb879b08ca) (w 0x1a9c068c1cd09a6 0x1b6406686e70306 0x3942e685110066 0xce38080ef0d82)) (q (w 0xbf41958b0f16dd 0x60e0e682d91322 0x5640c184730139 0x264c14986e70bd6) (w 0x16c435381cd03c2 0x1c04019806f01da 0x3a4078801b078e 0x28c01d80ef0d82)))) (q (q (q (w 0x34436c4033817a 0x173428881710716 0x1b9c149899281a3 0x11043e584d911c2) (w 0x1bc0768873086a 0xe7c3d886a701a2 0x3bc36084d30066 0x2f400d803b01ca)) (q (w 0x6e35a87050146 0x16f42e0892903ad 0x6a437d40338aea 0x267201dc06b0296) (w 0x8043608b99001e 0xa8c219820d037e 0xec35386fb0dea 0x1a5c39a8a910626))) (q (q (w 0x16d201dc3670582 0x1bec37a867f09de 0x28e03580b9078e 0xfac006850302bd) (w 0x6fc5cc85dd0106 0x1bd43608433041a 0x39407780a30d4e 0xee00d87010076)) (q (w 0xec37382e50df5 0x20e03587dc8077 0x1bd201dc03b0db1 0x1d0205cc5ed0386) (w 0x6c37387e709f2 0x6c01d86f50172 0x2f600287088077 0x1436d40d18dea))))) (q (q (q (q (w 0xec06840ed8da2 0xbc409c82f88077 0x4e610585590572 0x76451f82af09ed) (w 0x194082881d15a6 0x52c0a2805300ba 0x16dc1f5415985b2 0x6cc072809f0bba)) (q (w 0x1a9c0ac813709ee 0x28c37384b10356 0x82c2c581390df6 0xec00d87010ab2) (w 0x1bd401d89f50dea 0x140426686d88077 0xddc1c040a38e02 0xcac36082b9022e))) (q (q (w 0x3bc54086e70e42 0x1b6457c88fb1322 0x1c042ac80a30df6 0xeec60086a682b3) (w 0xae41a482f10d82 0x27c54c84f682bf 0x11bc15d800b0132 0xdcc141873082e3)) (q (w 0x180c1218a01051a 0x3a4082810d09ee 0x29f40d38afd0f22 0x5c4353406b80d6) (w 0x57c37384b100d6 0x156405186fb02b2 0xec00d847d0e02 0x16242ac854c80d7)))) (q (w 0x235436c41598e02 0x1564384858902b2 0x6c01d806b0e02 0x4f45ad86488077) (w 0xd7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,46196027622608640038666204618059489286),(2,2089175),(3,220453289377796),(4,70126184003803229971349637),(5,557137702884440296527190130713),(8,508960089106210821),(10,1459222908949004297),(12,4630962181),(13,16107372617),(14,4362313753),(15,552183524765019603678809694344),(16,1013416031312650393),(17,15101255881),(19,3578997148810270285849),(20,2068949397241454805690815875170308),(25,314470925933181220751354986536),(29,684603223352606745),(32,1148550411231617181),(33,77076990863167796548935812),(35,72844901921771756960587929),(36,869295343933726760),(37,574474001738247995158714056744),(38,109414159147143),(39,38386973832958182785490948),(43,504438346328907805),(44,508954591547760647),(47,22065294545927885606240260),(48,14941975299592166645766),(51,18777434768837777278277731785017360408),(53,1298225259943037731330263143882773),(54,328798509677707281),(56,255041945181172799619350069264),(58,84122438606985),(59,7305734894393895215144),(61,84121834545192),(63,110510717607976),(65,436889297707237393),(67,8892303533760947888168),(69,110510113595432),(70,84122371432488),(72,110510650499112),(73,110511187370024),(74,534850852578089381280299008148),(77,72845750562080487002808360),(78,2069021205924277774537687931355140),(81,70122383470063708503605273),(82,8080543185334462185604),(86,539804727765020336780639010951),(87,1148544910317723688),(89,2854823455999653962479970966886417333724979225),(90,70126220505419381507285014),(91,534852666298923245296348700805),(92,132506252222550),(94,1761406),(99,869292045398884497),(100,631406850505950207443597377672),(101,9371409908039726587929),(102,1148544911525994536),(103,72845455270035927432634513),(104,1032278),(105,30830006724624797642432531),(106,3505268729207736336405),(107,2576143349063749466339234044706841),(109,69823583623022551445725341),(110,77380660758732454326886441),(111,65289595187043687904518288),(112,2361444480452867096596),(113,463925193283657753),(115,18777313064477542043534285155434807300),(118,100064014549046),(121,25994192765693591275347974),(122,160948829460599263955465183250),(124,1967626491485306428621856008454150),(125,65289410679057909577621637),(127,1148541614937350334),(128,9408843866630572310661),(129,8892312514568165326888),(131,4685765758937326624772),(138,28412966620526596182818820),(139,1153027619828244520),(140,62127776047124),(147,9408708772935536533544),(148,1040449724912705671),(150,1013396238090027017),(152,69521167597073919243632680),(154,4503229779537522215342783266455592),(156,8892371093252379959336),(160,2068986535140217408714875854716934),(163,4649079441871801393206),(175,72846082535909915369996313),(176,7637807833260030664854),(177,22065110024445601847123988),(178,69825297047599),(179,7969862735186661417107),(180,8301904129062719234088),(181,1013416031312617512),(183,242664358103274958816729743366),(185,441397847553171511),(186,8892312514568702271528),(188,118210990366877),(190,6443155510),(191,66498594793620317259530376),(194,8523341871),(195,391858252256043033),(197,7969822190145161461894),(201,968380035038945320),(202,9408771817283475685518),(203,279803768539499196842823049220),(206,572019281995603988),(224,69822255308792517060386856),(225,1153054010859249857),(232,3579028681155896672284),(238,35737148137480),(239,2576138385816915339971552266584070),(241,188187741712838252591656878086),(245,69822882543158361513328680),(250,59926403948552),(251,56630687637511),(252,69822679736327),(256,138845840765072346760162009337007406366724),(257,10847144917141448687657),(258,100617059360808),(260,7121271975399174209576),(261,127005875298344),(263,1153045214564786336),(266,105565532897321),(273,101716033871912),(274,2271788349465137299205109686861832),(275,128105520898088),(276,6789194543930004275240),(277,4685909876875389755417),(278,8560081975006121230376),(279,33853465129440271045009424),(280,8560118009300832550952),(281,8560118009300698333224),(285,2361457992901016780828),(286,38387564200849227488174121),(291,62129789444141),(292,279807697290302658488111005712),(294,314470925933190230149901434905),(295,59927746158624),(296,65288783485251955064897576),(297,7449534511),(298,4685968442362645717012),(299,21103969164386584862844757377819353132),(300,69521167628617264013713448),(302,69825900978223),(307,30239925592079),(310,508950742049349673),(312,70126220361300344066990130),(314,56628540219439),(316,1144046262788145295),(317,1819489987746668576),(323,508967236401487889),(335,106114751782952),(336,31133455804254404632264708),(337,4685909884021946687513),(338,9408924972110560370878),(339,77077913200374230805618836),(340,42207877481547380900764340150598770824),(341,106114751766568),(342,62568294459168825069862952),(343,132503030833192),(345,1085473625686335641),(346,132503634845841),(347,106114751537192),(348,132504104607784),(349,132503030603816),(351,12684025897),(355,38387453344724606742003740),(356,391843405895991315),(358,4563820565),(365,2089303612808252278287980057387012),(370,572010483352526873),(376,106115288719400),(378,101717107744808),(379,106115288473640),(381,6752256010987735072819),(382,101717040627753),(383,105565532651561),(388,10268893316),(392,628940642424331266672850813070),(395,3579091738147883843612),(399,292758717542432797),(402,4169423581151026929681),(404,436884902009708561),(414,1432213955031851062),(418,572013781887410217),(419,636371306192253357237976203400),(421,869295895434592406),(423,225205272552120326),(424,9408924951215477039144),(425,572013780679335944),(427,12819292332),(428,1148519072331563174),(429,4685981954810795335697),(430,4381478374860416317868459235475496),(431,55617339782623201728381015),(433,2361466995702224879636),(437,122609976590540),(439,391848905736118319),(444,62127574745129),(445,572019280452182063),(449,77380144655278989154451496),(453,38084963779533401053650969),(458,981903479848280197),(466,508963389251969103),(467,495452589698260999),(469,98532140280550388478361672),(470,18777414486429080837552919812327391236),(472,118211393167513),(475,18438148098152730420502532),(478,123708884222109),(480,122060220588185),(481,84122639867944),(482,2693467853333480022036),(489,7969961819877632319528),(490,1040432129505411112),(491,3800353568596324196358),(493,6789226060328819474483),(494,972890782699856005),(495,572010483352526877),(499,224306412503116),(504,51132458672198),(512,118210990366748),(513,279805280065893263981427392529),(514,860240859504279581),(515,9445818464106941382853),(516,13423386765),(517,8781695141206379520040),(519,56630687965263),(520,572010484829118496),(521,436900845800923153),(523,314470623664994976676645617668),(524,572019280922140745),(528,3505273226206736711688),(529,55617339782617703767531593),(530,62125829890084),(532,118761685901462),(533,38084373339593559412932633),(534,8892235973168259457064),(536,653654103252288410824122376198),(548,7564011834922329342097),(551,2576143347552223252421579032920070),(553,123709689569481),(554,981899631423725713),(555,9445818456959444590745),(558,121502477852733),(559,8892375597402568597640),(561,9445818456959042035872),(563,1148541614668980381),(564,8892344075503443116189),(568,7121298997547969659037),(570,463918595274096659),(572,3320801288466613714948),(575,4501446954582133850135),(578,69822679736361),(581,436889298781052953),(582,69823399006939383589814312),(596,1013420430030463129),(599,53882311630898),(600,10470228033),(601,1040450275608043655),(602,572024230469443663),(605,15053052124237509427229),(606,123707340300328),(608,29319882571365127322697757),(609,140212453825606124910588384513360392265732),(610,191321466445852),(612,436862909226819591),(613,1153061707440529568),(615,9408695218151759618070),(618,12214108180),(629,4169387546856986427396),(630,968384433085423656),(631,83572548182049),(632,84122438541352),(633,1148524020133732499),(635,1040432130780479528),(637,77380661380305078804144288),(638,9445746398265492471968),(642,28412966823207272790138902),(643,1013420429359161478),(645,9408924972109151002664),(647,38085295888482371839295534),(655,7416460413524929355912),(656,1842020079102066713),(659,70126220505421030774784055),(661,77380144830927622167199917),(669,53878217449477),(670,56626996518919),(676,499956190064197679),(677,56629546967087),(680,77380661380287484403064977),(681,1044962120432017448),(682,8781690619454541864996),(684,132506789404712),(685,128108608430120),(686,132506789158952),(687,572017632325853206),(688,131957033336873),(689,824242854582886440),(691,62128984006692),(693,4132561606655657517102),(694,100615851286568),(695,4685981958111478079510),(696,56628540153881),(699,2292152473993226760223113565364228),(707,4169401057655331938333),(709,8892375605649576943782),(710,34155106171428982862757916),(711,140203907473601),(712,77077913376017366998450333),(714,69822218280196380820168744),(715,10805780496),(716,328793011515498503),(720,200118431785009),(726,1153061706232348844),(727,9445818464106941382860),(729,31132238202044803738304516),(731,986376289861664908),(733,1040435979876753543),(741,224308627234879),(751,9445818456959310045329),(756,311994743623331219472135061577),(763,11601929377268917077587257888519842888010248011780),(766,218254266122244),(769,222652312633348),(770,3221561382),(771,69823350890534),(772,21762140573662811898560516),(773,4685936918815997894663),(774,3252489),(775,3350793),(776,3318029),(778,119989651124386389173518340),(779,314467902216603063485947125778),(781,7932928701998010933398),(782,3350807),(783,2875675),(785,3318043),(787,3318049),(792,216057927548972),(793,33853465129440271045066768),(794,217707194990636),(796,222105241501740),(797,224854020571180),(804,2361457992901218123804),(806,15089724916209562255388),(808,4648863265240792809516),(809,7010591510952889524249),(810,3252549),(811,3318085),(815,3252551),(818,418884248603820060),(819,222657145061452),(820,217709342736460),(821,1824007332880343058),(822,1787978535861379090),(823,1801492083522560018),(824,127008492937417),(825,3318097),(826,3318111),(827,123708011053128),(828,100615582834820),(829,4563894313),(830,3800466164085841666068),(831,109960827248721),(833,1365185175439756402694),(835,10469515325),(838,69825297129531),(841,2213816478620012675078),(843,4026982420),(844,35737349390365),(845,29622003345804342560407588),(846,21460573363691889757585447),(847,88520953921552),(849,2398355985747843162135),(853,833201119059836952),(854,1040449724912705683),(855,15101255833),(866,4362559508),(868,3800322043399268081672),(869,70125630542932577147363368),(901,463922444504809545),(902,4685936917166730846263),(903,572019281391788079),(904,463922444504735766),(906,68010305592090444506407072),(907,8301953676907440742550),(908,51682885394454),(909,4161200150),(912,10805313600),(913,8302007711854148894856),(914,7969862735735947444360),(915,2555860939761960338467015052435460),(916,1148519072331514009),(917,3542202753600629358668),(918,7969817686545534189704),(920,222105711386670),(921,123708817088660),(922,3691282452),(923,3320765255823988736044),(924,9445881489759491457177),(925,4899110917),(926,7969700589106596216967),(929,123709488152729),(930,69825498669118),(931,7121271958906030162056),(932,972890232944042132),(933,968384431072116881),(934,65289410719603500095029393),(935,571992890495352870),(936,2140029502323630850052),(937,4026982436),(938,572010484829143110),(940,4161200166),(941,6577225769),(944,4685909891719534927897),(948,3579060193706555678737),(950,77076548127799228436258961),(951,508960089106333704),(953,247720522111156233),(954,14899962013),(955,17114554525),(956,62126769381414),(957,69825297104947),(958,7121298997547969544253),(959,70126220757660545743331415),(960,32989040222253),(962,113263389155483),(963,436891499951816733),(964,3691298838),(965,391851654649405462),(966,328785314934104086),(969,2751774728),(970,990895282853224595),(971,72845455256526777952116878),(972,40134926188569),(973,12282208403),(974,140203706269883),(975,8302025743848468717728),(977,986391683225854100),(979,140200082071705),(980,120960775061545),(983,495452589698629654),(985,572024230469492830),(988,17114603713),(989,7382818854),(990,463922444504735782),(991,9445602261634724896913),(992,572019281996005446),(993,1153045213423935648),(994,1153054008711512221),(996,62127776178221),(997,255044061059634071797563203609),(998,71939609023160595293478920),(999,7969822190145161576581),(1000,118757188673605),(1001,990910675546087557),(1003,77380144655277889710121120),(1005,56630687752199),(1007,508967237542486033),(1009,29319919532424863485788188),(1010,508946894631018513),(1012,1148544912465666193),(1013,1085478024068079751),(1016,56630687899686),(1017,27490542362629),(1018,131951059410985),(1019,72846304040972138493051015),(1021,9445881516150925017260),(1023,4026941481),(1026,31131979875570177766735876),(1027,7969961797884983779461),(1028,106115355779217),(1029,1787959290313760772),(1030,7121289990348714803263),(1031,1837530776884428881),(1032,4685972948162437439538),(1033,69826371133531),(1034,123315119582654135588864081),(1035,62129789739085),(1036,184665178854596613),(1037,4685972947612547407904),(1038,3173083187703512612868),(1039,47832917008403),(1040,34088551653395),(1041,572010485097168925),(1042,106115690905654),(1044,252558508504491638653163208743),(1047,69822679752751),(1048,391843407506776071),(1049,62871559003799854209179781),(1050,9408924951217557602464),(1051,539803519761609985081052635269),(1052,38085332642344636151996462),(1053,594278925824170941534547869856),(1055,4648867771589669011500),(1057,4161200135),(1058,436896997912944672),(1061,1153054010859069593),(1062,2804229396311583113222),(1067,549499083426250789),(1068,534847527736942039470343110802),(1069,255033179325151843953257103364),(1070,7248601124),(1071,463924644064911433),(1072,463924644199129120),(1073,35738289020960),(1074,7248601156),(1076,141295700803648),(1077,441406094964236320),(1078,8302034751047790207121),(1079,1071984270166909129),(1080,8523265061247782141992),(1081,360328107062009881),(1082,30238717452293),(1083,436896997912944648),(1086,127008023060630),(1087,140203907596481),(1090,33854018585804027250196524),(1091,1148550411634352305),(1093,1819524072808456224),(1094,1040450275608289415),(1095,972895730502393991),(1098,1824027674583752780),(1099,1783495277937418316),(1101,436900845800628241),(1103,118761685901513),(1104,252558508393770638515388956676),(1105,17114325046),(1106,56629211291680),(1107,463906499438460975),(1108,463924641380319239),(1109,2089231806845254059076751080964100),(1111,1787959290783539220),(1113,2361467000100808409132),(1114,569517707998534876020811677844),(1115,3431418694817707868166),(1117,508966138030718993),(1118,8486475169636828758150),(1119,7969898769482849132679),(1120,572019281996005438),(1121,7969822190145161560196),(1122,1148550411634417703),(1123,17594132406294),(1125,140200550858806),(1126,53328260309014),(1127,436884899660742676),(1128,16040648807),(1129,1148545463832142025),(1131,38386604798989819674042386),(1133,7969862735735947427976),(1135,292768063391268881),(1139,35737483583508),(1140,508960090515251217),(1141,3691323412),(1142,9445746397715199426717),(1143,292766964349378577),(1145,571992890830938160),(1146,436899197473005597),(1147,571992890495352854),(1148,69823350890518),(1149,572004985794387993),(1151,77077581330131986209357958),(1153,9999712311),(1154,508960088569225245),(1158,7010591510948527415316),(1159,65289410679070554162667655),(1161,8523364146484884848772),(1162,91816133935174),(1163,15089828483055858384913),(1165,30829748465705265861550086),(1167,7969930299079226695813),(1168,508960089374433305),(1169,2089249138005804045390101610545156),(1170,1837528577726980174),(1171,88859848212345678522023942),(1172,69827176570927),(1174,314473948469262345536983933006),(1176,391858251249369095),(1177,391854953855418409),(1178,436871705521192977),(1179,127008090284167),(1181,436899746289295377),(1182,15944596463624),(1183,532374972499518620730500759700),(1184,4685909894469454929945),(1186,6912770089),(1187,6912663593),(1188,1459226207484157956),(1189,3320765255824928448533),(1190,3355607045),(1191,463893304023654407),(1192,463918595274121235),(1193,33539064520742),(1194,495452590168531017),(1196,391843405828882440),(1197,51682885181459),(1198,1085491218744877213),(1200,463918595878494230),(1202,47832447107091),(1203,13503584176538181550119),(1204,123708548292741),(1205,2292164854299797573491610253148166),(1207,14610393316862055637047),(1208,53332421533776),(1209,62127776063527),(1211,69826371084375),(1212,33551454954395203388096516),(1213,53332622811168),(1214,30829305680793252013326340),(1215,17531416839961858464342022),(1216,508967237542551600),(1217,572017632325853246),(1219,3355779092),(1220,4362485805),(1221,1783478785128718412),(1222,120959769190533),(1223,12913153249393488019533),(1224,47832917008409),(1225,3221561352),(1229,4021714505176413519878),(1231,923348435066822791),(1232,3800421132487614603289),(1233,40135395975185),(1234,67076786675731),(1235,51682885427219),(1236,7969822190145161560211),(1239,572008833883758630),(1240,6577168429),(1241,4685936917166730846270),(1242,3800258986957171122180),(1243,6166132326603783824019420992569360),(1244,104465886920727),(1245,436884902143983641),(1246,1153061708313141311),(1247,328789163828871193),(1248,1035941177416278183),(1250,30829600855720029130375172),(1251,31133455808768451700531209),(1252,4685981954812607651913),(1254,4169455102501000265774),(1255,436884902009765913),(1257,255033179546539802133392465941),(1259,1013431975439212689),(1260,572024229798355023),(1263,3210062261837581459476),(1264,572013783632502857),(1265,3173168776438337445908),(1268,69826370871355),(1269,8302034746649273958557),(1270,990895282651799686),(1271,17531453724441157293981700),(1272,2213857002219425120262),(1274,15101255863),(1277,53331481927750),(1278,391843405828792327),(1279,30829748429675369062522886),(1282,7969700589106596290695),(1283,35736879603729),(1284,67627347927078),(1285,4685981958111478079526),(1287,140200686051481),(1288,9408771827179080302737),(1289,1787976884513071108),(1290,1033125766064871882756),(1291,56631426015279),(1292,292768064666525737),(1294,436884902143926289),(1295,122060220342422),(1296,391835709247488007),(1297,62128782958640),(1298,508942496181723153),(1300,1148550411634614455),(1302,391858250309730311),(1303,119989097514885949906165778),(1304,35736879603732),(1307,10635061336880098451915125417677307910),(1308,252556090025577527100190015492),(1313,69825297096763),(1314,65289115526649130328965268),(1316,14905261978521734291492),(1319,24741763325972),(1321,77380660758732454326886425),(1322,1153061708514517182),(1327,1819489987813892140),(1329,1576329145255452749),(1331,6912770084),(1333,1013398437112578076),(1334,10847149424589366689798),(1335,14462711263036438806534),(1337,141304358772848),(1338,689133765914558518),(1342,328798508603834385),(1343,572024230469156911),(1344,141303419248704),(1347,391843406298685460),(1348,98834371735454046510235724),(1351,572019282331312175),(1356,12282159236),(1359,38083524775852071021019158),(1361,508960090381033489),(1366,7637857366808617689224),(1374,572019281996046430),(1375,7637857358011517993096),(1377,7969822202790015082632),(1378,2398351474449486757892),(1379,391835709717291015),(1381,572008833883799572),(1385,2416123923),(1387,14905541204448148553760),(1388,1040442027123286151),(1392,8117414157133615865989),(1393,40133852315653),(1394,1013423728363749521),(1396,20937612838337926415639070233078210578),(1399,47832447131677),(1403,35737148063764),(1404,3763527634443584086036),(1407,423386197420032007),(1409,436884902144081945),(1411,11207630870),(1412,53332421566486),(1413,69825095983126),(1414,10268876934),(1416,4026982441),(1417,12683984937),(1418,3355680773),(1424,463918594066292761),(1425,864791194482745398),(1426,224851805773830),(1428,3579060193705750372372),(1429,968374535534575763),(1434,22542136057861),(1437,118210453504183),(1439,4899184645),(1440,572019281995980887),(1442,3800421132488487018521),(1443,69825297080375),(1444,508967238280781841),(1446,2089303610390326816050881071562756),(1449,4685936913317500477465),(1450,30830818426409933747896360),(1451,1148550411634352311),(1453,33539064520726),(1456,1013430327178821792),(1458,40135328866329),(1459,572017632728301606),(1460,572019281593229374),(1465,69826370822199),(1466,123708212748441),(1467,9445818456958974894273),(1468,1153045214363582624),(1470,508942496047505425),(1471,175654130839355399),(1472,118210453495974),(1473,553994985197125676),(1474,534848132125961283850170695825),(1475,140203907670241),(1476,216055712751622),(1478,14942299601101434576972),(1481,120411020517526),(1483,138847336004556071919163742092154506379268),(1484,14832746653),(1488,436865108451426312),(1489,3288702996),(1490,9445602264933461328017),(1493,1787969185918369801),(1496,4685909879624235933721),(1499,4685909879623900274705),(1504,15100993622),(1509,4381498181901044901968909090046006),(1510,247723270688972806),(1511,436900846203641888),(1513,232759023551595153349777989636),(1517,10537312390),(1518,33852284393686771223920656),(1519,572013781216280623),(1523,19345063864336529139925014),(1524,38387564173826530413649952),(1525,22541934731281),(1526,391848905736118310),(1530,14646994047940528488452),(1532,797199263834316873),(1533,972890232944042137),(1535,508929300297293832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2502709,get4 s2502709 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2502709 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e640378b35172d 0x2c420acc1e115a6 0x135406b802700d6 0x122c00d859b0db2) (w 0x1bc4c98b6503c2 0x2e04373406b8076 0x1ac16c81590356 0xec37d879903da)) (q (w 0x70c373406b8dea 0xb043f981071502 0x1bd40358bc10db2 0x1ae068803b0036) (w 0xb0408787f3082d 0x41e571841681af 0x41c086813d0281 0x256c06b81e102b2))) (q (q (w 0x35e037859b09c2 0x1b9c07787c50d81 0x1b6447d89df1502 0x1b9a083c01b05fa) (w 0x2ce1e38a810166 0x1ffc07885c30139 0x2cc0ee836d078a 0x564569827d0332)) (q (w 0x41c16c81e11326 0x1bc00d80d70df6 0x27603587010076 0x9c37388690f89) (w 0x6c2cd82fd0db2 0x2952013c48b0d82 0x1c242cd88691196 0x6ac0ac40b385b2)))) (q (q (q (w 0x6c01382d90166 0x9e04e87010076 0x162436c89bd1321 0x1bec514859b14e6) (w 0x1c0404e8709004e 0x1b8a013c01b00d6 0xee37886bf0262 0x1ae41f89ff05bd)) (q (w 0x27637480050dbd 0x2ce37780050df9 0x35e07088af12dd 0xf9c44b84af0a31) (w 0x35c0748b250bfa 0x2f7c43a886110d6 0xb0429688a90546 0x1d1423c817281af))) (q (q (w 0xb4c39d81079042 0xa8c16080e106c6 0x7944d887528263 0x4f438d83371156) (w 0x22a409880f101d2 0xb045ef852d01ae 0x278a06bc6fb004e 0xbc41a681bf0efa)) (q (w 0x1b0436c86a7033e 0x1b02041c2b90106 0x20e00d808301de 0x20c37a81930db1) (w 0x20e37d80d70dce 0x6a06bc15f0db1 0x34437380830172 0x2e616089d28107))))) (q (q (q (q (w 0x150c228898f04a9 0x641e883cd073a 0x19cc33a88af1756 0x1cc433e86351156) (w 0x181c410824b062a 0x2f7c19987350d2e 0x26ea00cca7d0582 0xa6c29687bb1022)) (q (w 0x4c6318897f0c7e 0x50612e83351375 0xc5416280d90261 0x6453e8163103a) (w 0x19402e8af7028a 0x1960a081ab0296 0x166c032801902f9 0x6604180270036))) (q (q (w 0x3c45d885991589 0x1960a081ab01d2 0x2c0c06cc32f10b5 0x6ac07480f1139e) (w 0x56629e86028263 0x3a407881310e62 0x206a098c1410356 0x7fc49385470792)) (q (w 0x17602e8b890c56 0x170402e82a10291 0x218c4e7824505a2 0x3c403281310636) (w 0x1760a081ab01d2 0x23dc4218ac50d45 0x3c41608bdf0666 0x3641ba406581d2)))) (q (q (q (w 0x56431c40d986e2 0x9740c283728263 0x5f2098c3150262 0x20c00c805d00ca) (w 0xd8a00cc0d1004e 0x16fc13289c71742 0x1d543de89b30b86 0x1761cf8b5309c2)) (q (w 0x19637d80d70dcd 0x3e202ecb5300ba 0x182c4aa87110afe 0x20e4f0895109c2) (w 0x1765a9805d00ca 0x6ac4a088450fc5 0x1c5c03b40d789c2 0x2841ab8a99001a))) (q (q (w 0x11bc005809f0132 0x1b64353879b0576 0x29f436080d70df6 0x745a989e108fa) (w 0x4c406c400b80ba 0xdd4122885c80ef 0x254403b831b049e 0x139c117407781e2)) (q (w 0x50c38883cd079e 0x20c03b81a7027a 0x166c4f0805d0016 0x14b44e3400b873e) (w 0x1a5a02eca870296 0xb04087873517ce 0x1b9c412838280ef 0x166c43480770db2)))))) (q (q (q (q (q (w 0x1740cc800b033e 0x19452980ca8107 0x20a032c59b10d2 0x1b6202ec05d0356) (w 0xe2c38486c10082 0x17403286fb003a 0x217c57440418016 0x1c443d7854b08e6)) (q (w 0x43c4c880e3030e 0x2ba202ec951073e 0x16fc239841b0a92 0xe7c38889610f5e) (w 0x2e24537406592a2 0x10402e8065021a 0x641cf859b0016 0x26fa005c0270036))) (q (q (w 0xf1200cc1db1746 0x2c01380190ae2 0x1e3429e881c8083 0x2014112405d8ae2) (w 0x175433785c480cb 0xa7410f85430a82 0xe8c5c480070c7e 0xd4c03285c90586)) (q (w 0x1e03780f101d2 0x21cc2898a430ffd 0x6a403282c3000e 0xd4c07480f100ba) (w 0x20143cc400780de 0x5f202ec0e901e2 0x1e2b8859b000e 0x1c0ed81f510b9)))) (q (q (q (w 0x187c0ae400780de 0xc342bf84b709d2 0xcbc2e489e91606 0x19618a82c30d1a) (w 0x1740ed8289137d 0x3a4077800700ca 0xb0c3ff400781a2 0x6c003804080bb)) (q (w 0x1b02003c00b004e 0x6640d38a8111da 0x18cc29086fb127a 0x166c4f084e107ce) (w 0x1f2c26c843500de 0x21cc2078b4507de 0x641e24041873e 0x3c439340199342))) (q (q (w 0x103c1f780410032 0x1c1cf8b4510e6 0x6c2cd80270016 0x22545e78666800f) (w 0x1ad2005c7871046 0x6940054007800e 0xc6c3c088f28033 0xc7400c8ad68037)) (q (w 0x4f401f4019834a 0xfcc39540278286 0x20bc1bd85a51446 0xedc34b40418afa) (w 0xb0407788cd162a 0xd8c421820080cb 0xb0439a8697129a 0x20e450875880df))))) (q (q (q (q (w 0x27e4e6880f0b51 0x2864b888570b51 0x145429b85bf0971 0xf8c1c780a10b3a) (w 0x173c4748299013e 0x18ec32c857b0ba6 0x2052050c6310c7e 0x132440b8249112a)) (q (w 0x1e2401881490142 0x188c405875302b6 0x18e431a80290476 0x3a404183370c76) (w 0xb04032806f01e2 0xb0c18c82d28143 0x18e444a84ba8197 0x67c49080cb0c76))) (q (q (w 0xfd455140d781de 0x273404f85370532 0x18c431f863b0e6e 0x4c619d874481b3) (w 0x193c16985c101b2 0x36606b86310476 0x1b3c368855b10dd 0xfec01a80c08283)) (q (w 0x6a455180550992 0x1cdc407809f0532 0x4c4318863f0c76 0x18e431886030c9e) (w 0x153c2ad86ec80ab 0xec04fc1410416 0x35c00380a10ae6 0xb0c25a80d88077)))) (q (q (q (w 0x1692060c2d30b7a 0x171455182990a62 0x225406a86650c86 0x172416885d509ba) (w 0x3c440b80550586 0x35c16380c101d2 0x23a4185824880ab 0x138c21d8b69096a)) (q (w 0x1c050803b00aa 0x42c5bf87888077 0x2c5439a86970bee 0xff202ac2c101de) (w 0x16a42e280bb0a66 0x1cdc4e6866b088a 0x167c06140a18c72 0xe3c2df85370b3a))) (q (q (w 0x2841f184b9012e 0x19642bd85d30b9e 0x25e31c86110c76 0x28639b89cd1691) (w 0x2ee2d180bf0b49 0x171c2ea80d50b89 0x2e0c2e240a18142 0xf9421e866b083e)) (q (w 0x2ec2b285310142 0x5240d78097007a 0x56c3c480370062 0x189c4058753098a) (w 0xa411d86810c46 0xcdc31d86390c6a 0x1bc07880e90106 0x52a014c2c100aa))))))) (q (q (q (q (q (q (w 0x3bc463802f805e 0xbe0178144806f 0x5f202ac85705a1 0xa601d80070052) (w 0x1bd437680230df5 0x25345fa88968077 0xb040b2833903f2 0x2862268286812f)) (q (w 0xf9c2de860f0861 0xa05dcb6914fe 0x169c407860f0c3a 0x52c01b80bb04be) (w 0x2840cf88cd1046 0xe2be8817012e 0x16f4325832305a5 0x2da453f87450cce))) (q (q (w 0x144c29d40378472 0x25342de85c10baa 0x52c0178072812f 0x1ce44b85130c1a) (w 0x171c169864d101d 0x25c03985d50b7a 0xc01b825f0b4e 0x15f405088170472)) (q (w 0xe401a826e8007 0xc4016826e806b 0x7442d080350292 0x169c130803e805b) (w 0x50c09e851312e6 0x2c9432f83a9005a 0xf9c33485370d16 0x176c4a585b90cce)))) (q (q (q (w 0x205c5b48a7f0e8a 0xc5a016c0ef0afa 0xea402a85d1004e 0x197c33682cd0646) (w 0x19a44a5864b164a 0x3a4077866707ce 0x16942d3843b1026 0xb4132826b04be)) (q (w 0x15f411c88170006 0x176c020817c8007 0xc49481850b8e 0x34400380290afa) (w 0x9e2e3880e8007 0xa62b9809f0e01 0x2fa42ea80270a35 0xa44f488170c76))) (q (q (w 0x181a013c1ab05ca 0x5f4014c3331052 0x20a016c0270d8a 0x9c0be40358666) (w 0xb407880e9006a 0x26ec496402781a2 0xcd42d38a2314fe 0xa14547857d0e1e)) (q (w 0x1c001802701a2 0x9e048822c8007 0xfaa016c06500dd 0x39428485030e92) (w 0x594466802d0d82 0x4e426c81050db2 0x1b9c338887d0932 0x1c38286ed0dea))))) (q (q (q (q (w 0x40a016c0030e02 0x2a045bb40358122 0x1bd437686fb0dce 0xc0038705005a) (w 0xed42a9402d81a2 0x1bfc37986d70ab6 0x14ac1b540378dd6 0x13dc2c58495055e)) (q (w 0x17cc36c820b026e 0x156428886ed076a 0xb9401b87010dea 0x1c01d85cd06ce) (w 0xe068802d0006 0x1424281804b07d5 0x294229402d8ce2 0x1b044eb89eb12d2))) (q (q (w 0x394077872109b2 0x1bec57c810f016a 0x1b9c380855b0146 0x22c54c8870806f) (w 0x1b6417881eb069a 0xde38086e7006e 0x102c02887f704f1 0x1e7c54c807f0772)) (q (w 0x25a43cd8507036e 0x1b64360820b09a6 0x128c01b88fb003a 0x156c2e680a30df6) (w 0xadc01340378e02 0x1d4c37d81d909de 0x122426c842b01fe 0x25f44fe803d0292)))) (q (q (q (w 0x1e2419581ed04ca 0x43c4c880f101d2 0xdc384855b15f2 0x1b9c00387010dda) (w 0x33436c40278006 0xdc38486e7004e 0xc00387010dda 0x1a9c4eb86fa804f)) (q (w 0x12240d381ab09b2 0x25f44fe803d0292 0x3c407487890662 0x1b0457c810f1322) (w 0x228c4dc4039803a 0x6ac36c820b028a 0x11cc08680e68077 0x120c24485190a36))) (q (q (w 0x154c2f0839909b2 0x1ddc46983eb07da 0x1c1436c855b1146 0xd9c2fa803b01e2) (w 0x6ac288801d0d82 0xfe3bb84668077 0x142c01d80418df6 0x7436080390db2)) (q (w 0x1bb401b8709004e 0xe00380030e02 0x1c376855b0059 0x159c38240278e02) (w 0x122426c887f03ca 0x25f4498803d0b7e 0x3c407487890dce 0xb0457c810f0072)))))) (q (q (q (q (q (w 0x1bd401b8709046a 0x7942128988805b 0x334373850b0e0a 0xdc384802d0db2) (w 0x9c38086ed0dea 0x1152001c0070006 0x16c4e2402788c2 0x88410d8ad300c6)) (q (w 0xb60ed82350516 0x341ca88cd0d81 0x41409786fb0a06 0x19c424c8937113e) (w 0x1bb4380887d0046 0x25e42af4037800e 0x20c408787610fe6 0xe6270895b0582))) (q (q (w 0x23340cf88190aed 0x9c5cc817e8077 0x26404285b7157e 0x6fc3cd8bdb001a) (w 0xec360804b95b2 0x14637a89350d4e 0xb0c3bd825f17b9 0x1dfc0f689870c0a)) (q (w 0x24d402887050aae 0x14637a84e10dce 0x156474804b0d4d 0x14644bd8681098d) (w 0x4fc0a18b251616 0x7b40f0821d00b6 0x15438285570efe 0x1b6402880ef0d82)))) (q (q (q (w 0x1bb400184e10072 0xdc37a80070e02 0x1dcc4ac40398dce 0xfaa028c10f0f12) (w 0x134c189879f0f46 0x3bc39986c11622 0x128c390805101ca 0x22ca028c6f50df6)) (q (w 0x261c2de877b1252 0x32c251852309b2 0x2a6202ac7210d82 0xfac1d98ae5123e) (w 0x11ac5b0805509a2 0x1c841a68beb0d4e 0x19dc01684a30d82 0x14437386fb0db2))) (q (q (w 0x1c38086ed0072 0x1dd2016c003006e 0xe4402ac3eb0e2a 0x128c1a6879f01b6) (w 0xb402dc4d3039e 0x1c0437680510db2 0xdc01c86fb0006 0x1b02016c6e7000e)) (q (w 0x1b6401680ef00b6 0x1b9c01c86fb00a2 0x1c38086ed0006 0x256c46b402d806e) (w 0x237a01cc4e10356 0x16ec353832b034e 0xe437d850715b2 0x7417f86d90d82))))) (q (q (q (q (w 0xc016836711f6 0x1bd400387010dda 0xeb42c6402d806e 0x144434837e80a3) (w 0x72c588831316b6 0xcac35381ef0d82 0x1fcc3c48b09119a 0x43c4c8876905fa)) (q (w 0xc16c82c11062 0xb401b86f5000e 0x2cd40cb40518dce 0x249202dc8cd033e) (w 0x2a8c45d852109be 0x1a9c27787f511d2 0xc2cd80370dea 0xc02d86c10096))) (q (q (w 0x1bd400387010dda 0x2d5c382404b806e 0x1c0402886d90096 0x12e373802d0e12) (w 0x1462f587210995 0x1bb4373804b0df6 0x12e0168709000e 0xcb4074831b13dd)) (q (w 0x26444678b110f12 0x16e0d58b35021e 0x9ec10183691491 0x78456986030c5e) (w 0x6ac5638b3500b6 0x12c01b86f50006 0x12c00e86c10082 0x1c376802d0e12)))) (q (q (q (w 0x91c06b82c68007 0x2f7c2ba8b73049a 0xd8c083402d8582 0x194160869701c2) (w 0x2e4167822a806f 0xf5c0f281e7006e 0xb045ef852d1152 0x2ab43c2818e806f)) (q (w 0x4cc03c80ab018e 0x6d41a689ed133e 0xc6c18a80b88083 0x2e2025c2c1114e) (w 0xdc43a98245065a 0x6ac33e804b06ea 0x185a025c2c1114e 0xd4c0ef405b95a6))) (q (q (w 0x6742ba800100c6 0x7c40c28b668003 0x252429c40658b02 0x1cc4167865714ce) (w 0x424030406f8a5a 0x1860a2814b005e 0x12441cc891505d9 0xbc420088cd020a)) (q (w 0x1b9c29680370db2 0x1bb424c847d0006 0x100436c4037800e 0xeaa039c04b003a) (w 0xb0c4ec856b1512 0x213412e89870b7a 0x2b4c42e83f703c6 0xdc0f08945129e)))))))) (q (q (q (q (q (q (q (w 0x1c376847d00e6 0x67434e40378006 0x2af407c85c9142e 0xb43d988c10f82) (w 0x282c2b783a51682 0x13844ad860b0e0a 0x1ce077844e805b 0x11c403f82050461)) (q (w 0x20e178834d0f36 0x1c37680770db2 0x1b62042c6c10dce 0x21404180f1009e) (w 0xae42ae80730d82 0x1bb4373802d0b36 0xdc37a860b000e 0x101c1ec402d8006))) (q (q (w 0x15cc03f83990aba 0x25dc3cd87550e0a 0x1b0421a84731682 0x104428d83170db2) (w 0x6ac025801d0be6 0x1c376802d06ce 0x1bd427085110b9a 0x113a016c003006e)) (q (w 0xee27080ef0076 0x6740f889b506c5 0x138450588c10002 0x20cc00640018072) (w 0xaf43f5846d009f 0x24d435380010e0a 0xe437386c1036a 0x25144cd885c8003)))) (q (q (q (w 0x1b043cd800103c2 0xb459086d90076 0x1bd4270860b12b6 0xc00386ed006e) (w 0x4c16486088003 0x25643ed816d0336 0x3bc39a8697150e 0x66c48b83e68027)) (q (w 0xadc2d386a7088a 0xb4c189837d04fa 0xd7c0ce84e70066 0x19dc1a685751682) (w 0x1bec00986d905e2 0x1bd439080ef0196 0x1b9c37d86ed0046 0xb617882088027))) (q (q (w 0x2f7c05c82470499 0x1b64160807716e6 0x25a43828575005a 0x1b9c00986c112ba) (w 0x1bec37680230dea 0x83c3e184fc8027 0x117c38a402d8946 0xb42f8855d08d2)) (q (w 0x134c0db879b00fe 0x7447d86c10db2 0x128c2e6801306ce 0x1bec37680230dea) (w 0x151410c84208027 0x16f42dc8a0905aa 0x32c45985d70bb6 0x77a019c0ef149e))))) (q (q (q (q (w 0x15201bc575033a 0x1e7c01b80e50e66 0x1c8401986c109a6 0x1b9c33b8575074e) (w 0x4c2b880650946 0x1bec37680230dea 0x16c1b681e28067 0x25143d4895b07da)) (q (w 0x11a426c871503c2 0x6dc015802d0be2 0xd9c25884d30a0e 0x4c2b886d90066) (w 0xc01184a30dea 0x1bec2e680070dda 0xbc432940018002 0x3bc59488a30db2))) (q (q (w 0x4e37380d10e12 0x21944db88b71545 0x3a419f82370aca 0x285c1d2880f07ce) (w 0x2c9458480e31322 0x43c5c4864f0c7e 0x164441a40238fb6 0x8c38282b90aba)) (q (w 0x6d406886ed00ee 0x1c2400986c10dce 0xfd41fc88648047 0x13bc2268aa303a2) (w 0x21a402483a50d4e 0x8c36c82f1022e 0x1c37380130d82 0x4e001800101a2)))) (q (q (q (w 0x6cc06480ab0019 0x180c13e86a7001e 0x194431c89bb144a 0x1c2436c879b1146) (w 0x2bdc362801d0d82 0x5140848105005e 0x6ac45280d10356 0x12c36c879b00fe)) (q (w 0x18e2011c01d0d82 0xd435388a500c2 0x1b1457b80230e0a 0x7436087770356) (w 0x522011c70901a2 0x29b4161830b08fe 0x2df431586390c12 0x1bc5c486031606))) (q (q (w 0x12c0d5852d0a7a 0x273a015c0e901e2 0xaa017c31b051e 0xae0d5802f114a) (w 0x1a3c0ff85850f75 0x22944308b890c56 0x8c015852d0a7a 0x1bb400981ab0096)) (q (w 0xc00080d1000e 0x1bec02886e68027 0x7401f86c08047 0x1bb400986fb0046) (w 0x4e0008709000e 0x1eec31a82630c09 0x42459a8805145e 0x293c466819f0196)))))) (q (q (q (q (q (w 0x284441b8a98803b 0xc045cc84d71012 0x1a4c189823b0082 0x1b043bb86e7037e) (w 0x17f44c584828057 0x91c2e180630a86 0xb54110821b0886 0x2e8c08c8ad305ae)) (q (w 0x2c8436c802b03b6 0x7449a86a71442 0xaf43f5804e8057 0x15e43dd402f837e) (w 0xbc382802b03e2 0x1b043bb879b004e 0x1bb449a86a7003a 0x763738b210db2))) (q (q (w 0x6a414a844d0189 0x1e4056402b80d2 0x9c4048833001a 0x2a4180802b0d4e) (w 0x2e2430186130c72 0x1b040da80e901e2 0xfe42d4402781de 0x2c2440786690a3a)) (q (w 0xa2c1108143027e 0x2c941d2802703b6 0x9e07880e90bfa 0xfac18983ed1265) (w 0x6d43bb858f054e 0x9bc05080a68057 0x9c0f885790502 0xcf40158705074a)))) (q (q (q (w 0x7dc5c486130c9e 0x3bc36087770f36 0x1bb4373801d01ca 0x1c2445186d9000e) (w 0x34400180131642 0x1741a1401d8002 0xb3c10d40278e62 0x9c0f8827f139e)) (q (w 0x2e24301864f04f6 0x2b1c59a890d01d2 0x741b381ab05fe 0x2c8436c87091146) (w 0x406880030026 0x8c01f84b08007 0x438480030df6 0x1af2000c0070dda))) (q (q (w 0xfaa001c6c3000a 0xef2003c8d30eee 0x134c25187330f3e 0x435a4013836e) (w 0x7609183d48003 0x2011c5ed1095 0x3cc47340278d5e 0x210c16080010276)) (q (w 0x9c37a402f8666 0x12f400040278df6 0x201ac6fb0067 0x12f436c4037824a) (w 0x4d201cc0010df6 0xc4407e81770312 0xc4c343845d09b2 0x96c1b78165020a))))) (q (q (q (q (w 0xccc5aa81bd11f2 0x129416c85cd06ce 0xee00080270df6 0xec37380230001) (w 0xee38280390df6 0x10d426c81bd0a51 0x2d5430389730e1e 0xd9c2f880390666)) (q (w 0x1bec252859b0b9a 0xd7201cc001004e 0x1b9c17b81690612 0x437d84a5037a) (w 0x1c2201cc03b0072 0xee37d8039170e 0x12944c68393068d 0xee01d87048083))) (q (q (w 0xc243438903029d 0xb42f88041007e 0xd9c25280930ab6 0x23fa016c001037a) (w 0x3dc08d81510446 0x10600084f100f6 0x39407e86870d2d 0x7b447f40498002)) (q (w 0x53c08281210f12 0x26a2020c0010082 0x12e00084f1044e 0xf3c23984390ccd) (w 0x298c01e80311262 0x297c27589ff0cea 0x1e24007832d0662 0x53c08283090e36)))) (q (q (q (w 0x1bb44c480410096 0x11f40de802d0e12 0x1b6402482c10b36 0xe4252803b0066) (w 0x9e01380010df6 0x1b9a016c40902f5 0xe401387090f72 0xf0c0aa40278df6)) (q (w 0xc24019c00102a2 0x9e01387008073 0x1b4201cc1690071 0x244a00ec001003a) (w 0xed409486cb0726 0x400e803b8ab6 0x4ac2468152807b 0x6e45c2404185ea))) (q (q (w 0x123c26c84130d42 0x2c3402086cf024a 0x400e849b0966 0x14fc013803d06ce) (w 0x1a1c20286c2803b 0x48c2b6872905ce 0x82c01ec00105ea 0x10629f80270db2)) (q (w 0x10427085950db1 0x7429f80270002 0x6943c38b8c803b 0xcb407a8b090a0a) (w 0x2d5406982dd14be 0xdbc16882d317da 0xb044c480010276 0xab42d64041804e))))))) (q (q (q (q (q (q (w 0x234057844907d6 0x17d438284030d4e 0xd9c29f80270a22 0x40d8801d0092) (w 0x9c41f8404b8eee 0x24ec209884503a2 0x5d4353867f035a 0x1a1c3bb804b0ab2)) (q (w 0x26240208313063a 0x9c00087090dda 0x34400e82c10a7e 0xb4434182d28083) (w 0x1bd2025c0010276 0x9a42ed84d9143e 0x210c02583150052 0x4141ef801b0e9e))) (q (q (w 0x14fc01380010e36 0x10400e83330582 0x15644b587048053 0x44408986ed135e) (w 0xa447c84e10a4e 0x14fc01380410666 0xec37a4029803a 0x1c1201dc0010052)) (q (w 0xc742c38bed118a 0x14fc01387090052 0x1a020c03b003a 0x1c2402086c117f6) (w 0xa42ad8001094e 0xccc293803a800f 0x74014855b000e 0x8ca003c53f004e)))) (q (q (q (w 0x7617b808d056e 0x5341148105160d 0x417b808d056e 0x185402c87048053) (w 0x1e1c26c898b054a 0xa435381a31136 0x5c07281bb06aa 0x416882d303b2)) (q (w 0x1bb429f80270582 0xdf41298bf88077 0x44c0dd835500d6 0x1c2401382c1153e) (w 0xc4c00086e705ee 0x21a444387388083 0xc8418c80410e0a 0x1bb4384853f0076))) (q (q (w 0xee00086e705ee 0x1a444b28967102d 0x185450a84df1316 0xa43538059022a) (w 0xb0416882d303b2 0x9c000813b0022 0x44c4b58952809f 0x1f2454f80410222)) (q (w 0xd443828447009e 0xec36080fd038e 0x438486ed0dce 0x9c06882c1000e) (w 0x44c025403b8a7e 0x4ec5e940418582 0xb4c16880170002 0x414392404f8582))))) (q (q (q (q (w 0xbdc1608321153e 0x236a028c0010dce 0x1b0402882d301ca 0x24c37382f70a3e) (w 0x4160803b094e 0x334373403b800e 0xec00387090db2 0xae440685268077)) (q (w 0x45c18985ef0ab2 0x173428886c1009e 0x9c0dd82f709c2 0x1c01d86e70002) (w 0xce45e640518a7e 0x400e852703b2 0x9c27082c115fe 0x794260401d8a7e))) (q (q (w 0x1c145e684191392 0x1a9c00e855902ca 0x2d1c1608aff1136 0x7629f802709c2) (w 0x24c02ac8bf0315 0x14400e86ed094e 0x437382f70376 0x1b6200ec03b000e)) (q (w 0x138400e86ab0382 0x14fc01380010276 0xf4a00ec03b000e 0x1c373403b8936) (w 0x417b803a800f 0x1e00e80070dea 0x7625381bb00a9 0x10fc2f440518126)))) (q (q (q (w 0x14b40b74055888e 0x1c41e5893b07ea 0x409d84df00aa 0xe7c16088a70fb6) (w 0x111c21f850e80ab 0x104c2398071081e 0x229c02a870b12aa 0x4ec38086e70dda)) (q (w 0x15616080070002 0x9d4129854b04dd 0x16616081fb04ce 0x94278873d0019) (w 0x1a1c0bd879508f6 0x6f4252831308ba 0x2e1435340258002 0xdc408286830342))) (q (q (w 0xb64000813b05c2 0x1d4c16082d30dce 0x79416d892280b7 0xb4c3a9801700b6) (w 0x1243ed81bd004a 0x9c16086e70dda 0x15437d8001094a 0x1560038700804f)) (q (w 0x4ec020847513e1 0x1d42020c7db0002 0x21a412080110602 0xdfc088829f0556) (w 0xb041898a9f06fa 0x18600082f706ce 0x1a9c4fd898b1135 0x5c07580290bfa)))))) (q (q (q (q (q (w 0x1d4c02080e503b2 0x1f6c160806105a6 0xd5400081bb00b2 0x1f2200bc709073e) (w 0xdfc15b88690cfe 0xa61b3831306fa 0x5c01481e50ea5 0x1c2437681bb06aa)) (q (w 0x401382f700aa 0xa62528038802f 0xbdc00b86fb03aa 0x5e37a8001004e) (w 0x18ec4d385cb1349 0x1c6c007832d169a 0x229c00081050612 0x2c54261400f8582))) (q (q (w 0x6c4360868711ce 0xb64000800f012a 0x1b9c16089890a5a 0x3ac5a6871a801f) (w 0x1b0434b8105162a 0x6f401f8025012a 0x1244c4800f0df6 0xb6402a86e70e12)) (q (w 0x400b84a70582 0x7617b801c804b 0x400b8093004a 0x15b400040178dea) (w 0x2b0c2b18032804b 0x13ec1f540278002 0x12940de8b7908c6 0x7b401e40398bce)))) (q (q (q (w 0x1b9c37680350fe2 0x5c00387010db2 0x4ec35587a6807b 0x400b86e90d9a) (w 0x1065868152807f 0x129c004867904a1 0x165a02ac2f50126 0x943608699052e)) (q (w 0x9638281990002 0xbd401380550aba 0xf4253803f0db2 0xf600b80070002) (w 0x2c3427881050e8d 0x49c46584f3099e 0x1c0436c87090dda 0xbdc1b38017000e))) (q (q (w 0xbdc0288001007a 0x5e37a8001007a 0x1174343879509e1 0x6f402d814f0626) (w 0x7f408286fb094a 0x26cc3ac878b09c2 0x1bb40248333073e 0x438086d90dce)) (q (w 0x1c3201ec017000e 0xa437d403f89c2 0x1b6437681bb007e 0x401e82f70e02) (w 0x252014c017000e 0x3c08286fb037a 0x129c373804911f2 0x1c0400e86d90002))))) (q (q (q (q (w 0x1c00080290126 0x19e4020400f802e 0x262ae842d0012 0xbd400b84230069) (w 0x1c3808001001e 0x26c46885ae803b 0x17cc21a855d010e 0x1444270851b004a)) (q (w 0x1c38080170b9a 0x1bb425380270332 0x3c17a86e7003a 0x7600780350002) (w 0x1bb425380930011 0x13841af87050846 0x1c0400e816b0df6 0x1c000800f05ea))) (q (q (w 0x2f4004c6f5002e 0x6c449f88b4801f 0x424d80490d82 0x23e4082847d005e) (w 0x1b9c00780070012 0x24fc000400f8db2 0xbdc01d8008802f 0x2007c001001e)) (q (w 0x76004800f09da 0xcc12c81810781 0x4ac17a80070936 0x740048001001e) (w 0x1aec1a286be800f 0x2c8a004c0070d72 0x3e003831d00ae 0x2400781e105ad)))) (q (q (q (w 0x394003800101fa 0x2448286e6801f 0x8540a980fd001e 0xa007c001000e) (w 0x27416088e70362 0x55423e800f01da 0x1c10a815301ca 0x4092887d0002)) (q (w 0x3dc0d880168007 0x1a82007c001023e 0x1c1ef831d0652 0x1ab400780090dce) (w 0x1f4006808f0002 0x3e00080030112 0x3b404e86c90d51 0x34356800f0e06))) (q (q (w 0x14c047808900fa 0x1423e80010006 0x21f437b4003800e 0x2cc3708345006e) (w 0x1c23e80030da6 0x1c1a287008007 0x5e0d8861a801f 0x240d2831f0031)) (q (w 0x400786cf002e 0x1b9c0038037042a 0x2edc017869e8013 0x3e23e80070002) (w 0x1b3c209800b0d3d 0x13640cc888b001e 0x12cc5868a1f02a2 0x409280070002))))))))) (q (q (q (q (q (q (w 0x14643e883cc8017 0x13641cc80530332 0x287c248815302a2 0x49400084b3161a) (w 0x854000800b0dba 0x1c240018009000e 0x437d849b000a 0x1a1c19486a68007)) (q (w 0x223c58681790e96 0x132002c001000e 0x12441e088b50302 0x261a004c12b117a) (w 0x270417d800901ca 0x4ac2148491000e 0x1400083c109b2 0x1e6c1ca800c800b))) (q (q (w 0x2e2cb80008013 0x63417781ed0f25 0x409580071656 0x3440386a6801f) (w 0x2c0a78053001e 0x2e4c00486870652 0x1c002888d161a 0x409584290782)) (q (w 0x5f2002c6e70006 0x1400182d908fa 0xe000849b017a 0x2c32002ca07000d) (w 0x8543918151008a 0x6f40928743093e 0x27d400380010006 0x251c38040038006)))) (q (q (q (w 0x2e36c8009800e 0x3e000812510fa 0x3c179874d01bd 0x128409281bb0762) (w 0x264a007c0030002 0x1dbc58880570c92 0xe640298b470dda 0x287c248814f09b2)) (q (w 0xd9c24281250376 0x2c34003800f0006 0x424d800b0966 0x1bea005c47d01a2) (w 0x1b64000800b0d5e 0xc1798b3a8017 0x1bd4001c0010016 0x6c407d88c28017))) (q (q (w 0x129c58880490d0e 0x2212007c0070002 0x1bd4376898310ee 0x4450940178006) (w 0x14c37a86ed002e 0x3f418a814d0c6a 0x7cc082804b0d3e 0x23e41998bb70d82)) (q (w 0xd141ef801b0c0e 0xb040038001090a 0x65200bc003001e 0x1e743cb82b5019e) (w 0xfac286845b0162 0x1b418986a70892 0x6c43bb81e11622 0x242c480490002))))) (q (q (q (q (w 0x1b9c10a800f0dda 0x1b0200cc0070db2 0x1c24382801915de 0x85437380170dea) (w 0x6600380030db2 0x26419581010bc9 0x408283090e36 0x53402987cc8037)) (q (w 0xc942b986a70036 0x111c03389810e02 0x4ec37a86ed0e12 0x1c1498017001e) (w 0x1b0407e81b10dce 0x6448280010006 0x1c36c82150dce 0xc7407e86c0801f))) (q (q (w 0xccc0828a1902a2 0x5e003800111f2 0x438480390e09 0x1a9c47786c08033) (w 0x1f4c04084d308ba 0x1240a881570612 0x437d81bd094a 0x6f400b80190526)) (q (w 0x1b9c00786fb094a 0x1b640038001042a 0x1cd41a78a36801f 0x2d1c4d381e10ea6) (w 0x409d883109c2 0x1bd400384850582 0x1fea00bc3670006 0xc9c380804f09b2)))) (q (q (q (w 0xac15380dd0626 0xd9c00388690e0a 0x1bd400b87090376 0x400186c101fa) (w 0xecc3fa85548033 0x7841f587e90b26 0x42538bfb0012 0x23aa004c777000e)) (q (w 0x4ec41c881f142a 0x4416088310002 0x2c44003844704da 0x642cd80090dda) (w 0x1bd41b380070d82 0x2bbc00b87090006 0x1b6400780070dea 0xafc4f640098006))) (q (q (w 0xe1c3f286a7140a 0x4c5ba84d30dda 0x425286c101fa 0x8c3828aef000e) (w 0xc37a80010df6 0x1b640078009000e 0xe345168a148013 0x19ec16b85c3058a)) (q (w 0x409d81e10ffe 0x2dc1ee400f800e 0x58412040118726 0x2c422d879706ae) (w 0x1e8c22483ea802f 0x246c32a80148033 0xc5413280310c6a 0x1b430282210636)))))) (q (q (q (q (q (w 0xb641488329143a 0x5600381e10012 0x53c08e801114e9 0x3f416c84a7011e) (w 0xaa400b4011838a 0x48c3cd801900ea 0x40e2800301fa 0xc451876c8007)) (q (w 0x1bb400783130892 0x5435381c50022 0x2c00482d90df6 0xe00086c101fa) (w 0x5600080fd0025 0x5437681e100d9 0x95a00ac0070d4e 0x251418d85b90b7e))) (q (q (w 0x136438487a90eb6 0x177c43686ed14e6 0xe1c00a846f0022 0xc5ba84d3094a) (w 0x2c00380090e0a 0x1f7a001c0010d82 0xca450e835b028e 0x1c00482d90d4e)) (q (w 0x7c2f140158df6 0x7141b0876d1422 0x1dfa00bc0010246 0x1584380877903da) (w 0x1d400b8709047a 0x1bb44c085730f36 0x1bec2fa80150022 0xd9c00580090002)))) (q (q (q (w 0x5600382930b36 0x78433c812d17fd 0x24003800112d2 0x1f9437640178d82) (w 0x2dd41c38007002e 0xe5a00bc6c10002 0x1ea4189844915c2 0x129400b86a70022)) (q (w 0x540e48b7509a6 0x436080fd0006 0x2f2a001c0070012 0x71c2538a4502ce) (w 0xb6437386ed05e6 0x46004800101fa 0x560238313001d 0x1c1200bc0030dcd))) (q (q (w 0xc008800b002a 0x56004800105e6 0x5a00cc1ed06b1 0x268c3534015802a) (w 0x166c00bc0070fea 0xac400c86048037 0x17bc189883b04fa 0x1b9c17987bf001e)) (q (w 0x71400580070012 0x166c008801b0002 0x32008c003002a 0x59c561890f0112) (w 0x360dd84a705e6 0x1b72008c0110d81 0x401080fd0026 0x4e00180110012))))) (q (q (q (q (w 0xf1c00783130059 0x2dd426980130016 0x40088a6b01fa 0x1a6a001c6c10006) (w 0x1ffc1f085c10586 0x1a6413f81e11266 0x1c47a831d034a 0x1bb2007c00b0006)) (q (w 0x3c00486e7001a 0x1cda006c0010df6 0xc7c422827f00ba 0xc740d286990f0e) (w 0x1bec001800711ea 0x1b9c007c00d0016 0x13843d387088023 0x4417986fb0016))) (q (q (w 0x1542009c0010012 0x56382870910d2 0x48c15983db1625 0x4c44d86a7002a) (w 0x1bec00180070e0a 0x44179800f001a 0x32007c0010012 0x36007859b002e)) (q (w 0x48c5d2823f0695 0xbcc2e685ef069a 0x4e2cd80010012 0x1c240008a0f0011) (w 0x44007800d0026 0x74c047872c801b 0x1451886a701ca 0xc00386e70dda)))) (q (q (q (w 0x2433b8001094a 0x3ac426400f801a 0x19ec1bc82210062 0xc7414987791462) (w 0x1b9a008c00703c2 0x437680110952 0x3c00680030012 0x14c2d98a38801f)) (q (w 0xb0c0a7805f145a 0x1ffc07280eb0b86 0x48c0f08b3f1462 0x1418e86a703a6) (w 0xc003800905b2 0x3c000800d094a 0xcac56540038016 0xbcc522885901ca))) (q (q (w 0x1c22002c0010012 0xbcc3e780050086 0x129400481d502ce 0x1ffa002c001001a) (w 0xc4c00281050e32 0x75422b87d709b2 0xc3738a8105e6 0x3400380090e0a)) (q (w 0x5a002c00b0002 0x754561816700ea 0x2400186e705e6 0x3c000800d094a) (w 0x50b36 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h58 h59 h62 h64 h79 h106 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u26 := (R (R (R Z4048 u62 62) u90 90) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u50 := (R (R (R Z4146 u62 62) u114 114) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2502709 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z959 u17 17),(R u101 Z1933 101),Z3323⟩,⟨Z178,Z1189,Z2188,Z3749⟩,⟨(R u106 Z503 106),Z1447,Z2420,(R (R Z4152 u62 62) u126 126)⟩,⟨(R u79 Z760 79),Z1656,Z2824,(R u79 Z760 79)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1985 101),Z3445⟩,⟨Z288,Z1214,Z2258,Z3902⟩,⟨(R u79 Z543 79),(R u26 Z1517 26),Z2482,(R u79 Z543 79)⟩,⟨Z791,Z1774,Z2875,Z791⟩⟩,⟨⟨(R u65 Z116 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2023,Z3547⟩,⟨(R Z375 u136 136),(R u57 (R u26 Z1239 26) 57),Z2333,(R (R Z3959 u62 62) u126 126)⟩,⟨Z570,(R Z1578 u15 15),Z2610,Z570⟩,⟨(R u79 Z812 79),(R Z1813 u97 97),(R u57 Z2927 57),(R u79 Z812 79)⟩⟩,⟨⟨Z152,(R u21 Z1132 21),Z2050,Z3649⟩,⟨(R u65 Z443 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2388,Z4070⟩,⟨(R u79 Z647 79),(R u79 Z1598 79),(R (R Z2699 u114 114) u124 124),(R u79 Z647 79)⟩,⟨(R u50 (R u26 Z898 26) 50),(R u37 Z1873 37),(R (R Z3260 u123 123) u125 125),(R u50 (R u26 Z898 26) 50)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z970,(R u101 Z1938 101),Z3351⟩,⟨Z182,Z1193,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3756⟩,⟨Z516,(R u21 Z1456 21),(R u79 Z2426 79),(R (R Z4167 u62 62) u126 126)⟩,⟨(R u79 Z764 79),(R u50 Z1724 50),Z2837,(R u79 Z764 79)⟩⟩,⟨⟨(R u65 Z71 65),Z1036,(R u101 Z1995 101),Z3475⟩,⟨(R (R Z326 u5 5) u15 15),Z1218,Z2267,Z3917⟩,⟨Z547,(R (R Z1548 u90 90) u126 126),Z2486,Z547⟩,⟨Z795,(R Z1786 u33 33),(R (R (R Z2885 u52 52) u64 64) u184 184),Z795⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1080 21),Z2029,Z3602⟩,⟨Z400,(R u57 Z1251 57),(R (R Z2355 u42 42) u62 62),Z4025⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1583,(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z816,Z1825,(R u57 Z3118 57),Z816⟩⟩,⟨⟨Z158,(R u21 Z1142 21),Z2054,Z3665⟩,⟨(R u26 Z462 26),(R (R Z1389 u89 89) u123 123),(R Z2404 u15 15),Z4078⟩,⟨(R u79 Z657 79),Z1608,Z2769,(R u79 Z657 79)⟩,⟨Z921,(R u101 Z1891 101),Z3299,Z921⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z982,(R u37 Z1960 37),Z3378⟩,⟨Z186,Z1199,(R (R Z2220 u105 105) u123 123),Z3821⟩,⟨Z528,(R u85 Z1487 85),Z2435,Z528⟩,⟨(R u79 Z772 79),(R u106 Z1749 106),Z2841,(R u79 Z772 79)⟩⟩,⟨⟨(R u1 Z91 1),Z1040,(R u101 Z2000 101),Z3517⟩,⟨(R u79 Z335 79),Z1222,(R u37 Z2284 37),Z3931⟩,⟨Z554,Z1558,(R u50 Z2548 50),Z554⟩,⟨(R u79 Z804 79),Z1796,Z2907,(R u79 Z804 79)⟩⟩,⟨⟨Z139,(R u85 Z1104 85),Z2035,Z3610⟩,⟨Z405,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u106 Z2366 106),Z4055⟩,⟨Z614,(R u79 Z1587 79),(R Z2643 u113 113),Z614⟩,⟨Z820,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3227,Z820⟩⟩,⟨⟨Z162,(R u85 Z1156 85),Z2058,Z3689⟩,⟨(R u26 Z473 26),Z1425,Z2411,Z4126⟩,⟨Z687,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2804 u114 114) u117 117) u126 126),Z687⟩,⟨Z943,(R u37 Z1907 37),(R (R Z3312 u124 124) u126 126),Z943⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z992,(R u37 Z1971 37),Z3425⟩,⟨Z284,Z1203,(R u106 Z2251 106),Z3866⟩,⟨(R Z538 u15 15),(R u26 Z1506 26),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z538 u15 15)⟩,⟨Z777,Z1765,(R Z2856 u117 117),Z777⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1050 21),Z2017,Z3524⟩,⟨Z353,Z1226,(R Z2299 u173 173),Z3945⟩,⟨Z558,Z1571,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z558⟩,⟨(R u79 Z808 79),Z1801,(R u57 Z2923 57),(R u79 Z808 79)⟩⟩,⟨⟨Z148,Z1128,Z2046,Z3641⟩,⟨(R u1 Z421 1),Z1341,Z2382,(R (R Z4063 u62 62) u126 126)⟩,⟨Z618,Z1592,Z2680,Z618⟩,⟨Z883,Z1867,(R (R (R Z3234 u59 59) u64 64) u191 191),Z883⟩⟩,⟨⟨Z174,(R u85 Z1171 85),(R (R Z2086 u33 33) u42 42),Z3704⟩,⟨(R u106 Z492 106),(R (R Z1442 u90 90) u124 124),(R u79 Z2415 79),Z4137⟩,⟨Z721,Z1645,Z2813,Z721⟩,⟨Z953,(R u37 Z1913 37),Z3318,Z953⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z962 u17 17),(R u101 Z1934 101),Z3325⟩,⟨Z179,Z1190,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3752⟩,⟨(R Z506 u90 90),(R u21 Z1449 21),(R u79 Z2421 79),Z4153⟩,⟨(R u79 Z761 79),Z1657,(R Z2829 u53 53),(R u79 Z761 79)⟩⟩,⟨⟨(R u65 Z66 65),Z1023,(R u101 Z1986 101),Z3447⟩,⟨Z293,Z1215,(R u106 Z2260 106),Z3906⟩,⟨(R u79 Z544 79),(R Z1524 u62 62),Z2483,(R u79 Z544 79)⟩,⟨Z792,Z1775,(R (R (R Z2880 u52 52) u64 64) u184 184),Z792⟩⟩,⟨⟨(R u65 Z117 65),Z1076,Z2025,Z3550⟩,⟨(R Z376 u136 136),(R u57 (R u26 Z1242 26) 57),Z2344,Z3960⟩,⟨Z576,(R Z1579 u15 15),Z2613,Z576⟩,⟨(R u79 Z813 79),(R Z1814 u97 97),(R u57 Z2928 57),(R u79 Z813 79)⟩⟩,⟨⟨Z155,(R u21 Z1133 21),Z2051,Z3651⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2390,Z4072⟩,⟨(R u79 Z648 79),(R u79 Z1599 79),Z2753,(R u79 Z648 79)⟩,⟨(R u50 Z899 50),(R u37 Z1875 37),(R Z3261 u125 125),(R u50 Z899 50)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z971,Z1957,Z3352⟩,⟨Z183,Z1195,(R (R Z2217 u105 105) u123 123),Z3816⟩,⟨Z520,(R u21 Z1462 21),(R u79 Z2427 79),Z520⟩,⟨(R u79 Z765 79),Z1725,Z2838,(R u79 Z765 79)⟩⟩,⟨⟨Z88,Z1037,(R u101 Z1996 101),Z3500⟩,⟨(R u79 Z331 79),Z1219,(R Z2274 u124 124),Z3922⟩,⟨Z548,Z1553,Z2487,Z548⟩,⟨Z796,(R Z1787 u33 33),Z2893,Z796⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1081 21),Z2030,Z3603⟩,⟨Z401,(R u26 Z1294 26),(R u106 Z2356 106),(R (R Z4032 u62 62) u126 126)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1584,(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z817,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z3129 u53 53) u62 62),Z817⟩⟩,⟨⟨Z159,(R u21 Z1143 21),Z2055,Z3666⟩,⟨(R u26 Z465 26),(R (R Z1390 u89 89) u123 123),(R Z2406 u15 15),Z4110⟩,⟨(R u79 Z660 79),Z1609,(R (R Z2777 u53 53) u62 62),(R u79 Z660 79)⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3300,(R (R (R Z934 u81 81) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z988 u81 81),(R u37 Z1961 37),Z3384⟩,⟨Z187,Z1200,(R Z2221 u123 123),Z3823⟩,⟨Z532,Z1500,Z2444,Z532⟩,⟨(R u79 Z773 79),(R u106 Z1753 106),Z2849,(R u79 Z773 79)⟩⟩,⟨⟨(R u1 Z92 1),Z1041,Z2009,Z3519⟩,⟨(R u79 Z343 79),Z1223,(R u37 Z2287 37),Z3936⟩,⟨(R u79 Z555 79),Z1560,(R u50 Z2551 50),(R u79 Z555 79)⟩,⟨(R u79 Z805 79),Z1797,Z2908,(R u79 Z805 79)⟩⟩,⟨⟨Z141,(R u85 Z1106 85),Z2042,Z3613⟩,⟨(R u1 Z408 1),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R u106 Z2368 106),Z4056⟩,⟨Z615,Z1588,(R (R Z2644 u113 113) u123 123),Z615⟩,⟨Z821,Z1857,Z3231,Z821⟩⟩,⟨⟨Z164,(R u85 Z1159 85),(R u57 Z2076 57),Z3694⟩,⟨(R u26 Z476 26),Z1426,(R u79 Z2412 79),Z4129⟩,⟨Z690,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2806,Z690⟩,⟨Z944,(R u37 Z1908 37),(R (R Z3313 u124 124) u126 126),Z944⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1972 37),Z3427⟩,⟨Z285,Z1205,(R u106 Z2253 106),Z3868⟩,⟨(R u79 Z539 79),(R u26 Z1511 26),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u79 Z539 79)⟩,⟨Z788,Z1770,Z2859,Z788⟩⟩,⟨⟨(R u1 Z103 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2019,Z3525⟩,⟨Z367,Z1227,(R u101 Z2317 101),Z3946⟩,⟨Z565,(R Z1574 u15 15),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z565⟩,⟨(R u79 Z809 79),Z1808,(R u57 Z2924 57),(R u79 Z809 79)⟩⟩,⟨⟨Z149,Z1129,Z2047,Z3642⟩,⟨(R Z429 u137 137),Z1352,Z2383,Z4064⟩,⟨(R (R Z639 u5 5) u15 15),(R u79 Z1595 79),Z2683,(R (R Z639 u5 5) u15 15)⟩,⟨(R u26 Z894 26),Z1868,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u26 Z894 26)⟩⟩,⟨⟨Z175,Z1180,(R u106 (R Z2165 u105 105) 106),Z3706⟩,⟨Z496,(R (R Z1443 u90 90) u124 124),Z2416,(R (R Z4139 u62 62) u126 126)⟩,⟨Z723,Z1652,Z2814,Z723⟩,⟨Z954,(R u37 Z1914 37),Z3319,Z954⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z967,(R u101 Z1935 101),Z3327⟩,⟨Z180,Z1191,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3753⟩,⟨Z512,(R u21 Z1452 21),(R u79 Z2424 79),(R (R Z4163 u62 62) u126 126)⟩,⟨(R u79 Z762 79),Z1658,(R Z2830 u53 53),(R u79 Z762 79)⟩⟩,⟨⟨(R u65 Z68 65),Z1029,(R u101 Z1987 101),Z3471⟩,⟨(R Z296 u69 69),Z1216,(R u106 Z2262 106),Z3914⟩,⟨(R u79 Z545 79),Z1529,Z2484,(R u79 Z545 79)⟩,⟨Z793,Z1782,(R (R (R Z2881 u52 52) u64 64) u184 184),Z793⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1077 21),Z2027,Z3551⟩,⟨(R Z378 u136 136),(R u57 (R u26 Z1245 26) 57),(R (R Z2352 u42 42) u62 62),Z4018⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1580,(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z814,(R Z1817 u97 97),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z814⟩⟩,⟨⟨Z156,(R u21 Z1140 21),Z2052,Z3661⟩,⟨Z459,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2394,Z4075⟩,⟨Z651,Z1601,(R u50 Z2765 50),Z651⟩,⟨(R u50 (R u26 Z901 26) 50),(R u37 Z1879 37),(R (R Z3263 u123 123) u125 125),(R u50 (R u26 Z901 26) 50)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z972,Z1958,Z3353⟩,⟨Z184,Z1196,(R Z2218 u105 105),Z3817⟩,⟨Z521,(R Z1470 u157 157),(R u79 Z2428 79),Z521⟩,⟨(R u79 Z766 79),(R u50 Z1728 50),Z2839,(R u79 Z766 79)⟩⟩,⟨⟨(R u1 Z89 1),Z1038,(R u101 Z1997 101),Z3501⟩,⟨Z333,Z1220,(R u37 Z2278 37),Z3924⟩,⟨(R u79 Z550 79),Z1554,(R u57 (R u50 Z2490 50) 57),(R u79 Z550 79)⟩,⟨Z797,(R Z1788 u33 33),Z2896,Z797⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1083 21),Z2031,Z3604⟩,⟨Z403,(R u26 Z1296 26),Z2359,Z4050⟩,⟨Z612,(R u79 Z1585 79),(R (R Z2641 u113 113) u123 123),Z612⟩,⟨Z818,(R (R (R Z1842 u44 44) u52 52) u164 164),Z3211,Z818⟩⟩,⟨⟨Z160,(R u21 Z1144 21),Z2056,Z3668⟩,⟨Z470,(R (R Z1391 u89 89) u123 123),(R Z2408 u15 15),(R (R Z4112 u62 62) u126 126)⟩,⟨Z674,Z1620,Z2795,Z674⟩,⟨Z936,Z1905,Z3310,Z936⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z989,(R u37 Z1969 37),Z3412⟩,⟨Z191,Z1201,(R (R Z2222 u105 105) u123 123),Z3825⟩,⟨(R Z533 u15 15),(R u26 Z1501 26),Z2450,(R Z533 u15 15)⟩,⟨(R u79 Z774 79),(R u106 Z1756 106),Z2850,(R u79 Z774 79)⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1044 21),Z2011,Z3521⟩,⟨(R u79 Z346 79),Z1224,(R u37 Z2290 37),(R (R Z3938 u62 62) u126 126)⟩,⟨(R u79 Z556 79),Z1562,(R u50 Z2560 50),(R u79 Z556 79)⟩,⟨(R u79 Z806 79),Z1799,Z2910,(R u79 Z806 79)⟩⟩,⟨⟨Z146,(R u85 Z1111 85),Z2044,Z3635⟩,⟨(R u1 Z415 1),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2370,Z4058⟩,⟨Z616,(R u79 Z1589 79),(R (R Z2646 u113 113) u123 123),Z616⟩,⟨Z822,Z1865,(R (R (R Z3232 u59 59) u64 64) u191 191),Z822⟩⟩,⟨⟨Z172,(R u85 Z1167 85),(R u57 Z2080 57),Z3701⟩,⟨(R Z481 u42 42),Z1428,Z2413,(R (R Z4131 u62 62) u126 126)⟩,⟨Z719,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2811,Z719⟩,⟨Z945,(R u37 Z1910 37),(R (R Z3316 u124 124) u126 126),Z945⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1974 37),Z3430⟩,⟨Z286,Z1206,Z2254,Z3872⟩,⟨Z541,(R u26 Z1512 26),(R (R (R Z2461 u44 44) u64 64) u176 176),Z541⟩,⟨Z789,Z1771,Z2862,Z789⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1060 85),Z2021,Z3545⟩,⟨Z370,Z1228,(R (R Z2325 u105 105) u125 125),Z3951⟩,⟨Z566,(R Z1576 u15 15),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z566⟩,⟨(R u79 Z810 79),Z1809,(R u57 Z2925 57),(R u79 Z810 79)⟩⟩,⟨⟨Z150,(R u21 Z1130 21),Z2048,Z3644⟩,⟨(R u65 Z434 65),Z1358,Z2385,Z4067⟩,⟨(R (R Z640 u5 5) u15 15),(R u79 Z1596 79),Z2692,(R (R Z640 u5 5) u15 15)⟩,⟨(R u50 Z896 50),Z1869,(R (R Z3258 u123 123) u125 125),(R u50 Z896 50)⟩⟩,⟨⟨Z176,Z1182,Z2170,Z3745⟩,⟨(R u106 Z498 106),(R (R Z1444 u90 90) u124 124),(R u79 Z2417 79),Z4140⟩,⟨(R u79 Z751 79),Z1653,Z2815,(R u79 Z751 79)⟩,⟨Z956,(R Z1931 u166 166),Z3321,Z956⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z969,(R u101 Z1937 101),Z3328⟩,⟨Z181,Z1192,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3755⟩,⟨Z515,(R u21 Z1455 21),Z2425,Z4164⟩,⟨(R u79 Z763 79),Z1712,(R Z2832 u53 53),(R u79 Z763 79)⟩⟩,⟨⟨(R u65 Z69 65),Z1035,(R u101 Z1988 101),Z3473⟩,⟨(R (R Z322 u5 5) u15 15),Z1217,(R u106 Z2264 106),(R (R Z3916 u62 62) u126 126)⟩,⟨Z546,Z1540,Z2485,Z546⟩,⟨Z794,Z1785,(R (R (R Z2884 u52 52) u64 64) u184 184),Z794⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1078 21),Z2028,Z3598⟩,⟨Z382,(R u57 Z1248 57),(R (R Z2354 u42 42) u62 62),Z4019⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u79 Z1582 79),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z815,Z1818,(R u57 Z3117 57),Z815⟩⟩,⟨⟨Z157,(R u21 Z1141 21),Z2053,Z3663⟩,⟨Z460,(R Z1388 u89 89),Z2399,(R (R Z4077 u62 62) u126 126)⟩,⟨(R u79 Z656 79),Z1606,(R u50 Z2766 50),(R u79 Z656 79)⟩,⟨(R u50 (R u26 Z903 26) 50),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3298,(R u50 (R u26 Z903 26) 50)⟩⟩⟩,⟨⟨⟨Z35,Z980,(R u37 Z1959 37),Z3359⟩,⟨Z185,Z1197,(R (R Z2219 u105 105) u123 123),Z3820⟩,⟨Z522,(R u85 Z1481 85),Z2429,Z522⟩,⟨(R u79 Z771 79),(R (R Z1734 u33 33) u42 42),Z2840,(R u79 Z771 79)⟩⟩,⟨⟨(R u1 Z90 1),Z1039,(R u101 Z1999 101),Z3505⟩,⟨(R u79 Z334 79),Z1221,(R u37 Z2281 37),Z3925⟩,⟨(R u79 Z551 79),Z1557,(R u50 Z2547 50),(R u79 Z551 79)⟩,⟨(R Z801 u15 15),(R Z1791 u33 33),Z2906,(R Z801 u15 15)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1085 21),Z2034,Z3608⟩,⟨Z404,(R u26 Z1305 26),(R u106 Z2362 106),Z4053⟩,⟨Z613,Z1586,(R (R Z2642 u113 113) u123 123),Z613⟩,⟨Z819,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3226,Z819⟩⟩,⟨⟨Z161,(R Z1154 u151 151),Z2057,Z3670⟩,⟨(R u26 Z471 26),(R (R Z1393 u89 89) u123 123),Z2409,Z4124⟩,⟨Z684,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2801 u114 114) u117 117) u126 126),Z684⟩,⟨Z941,(R u37 Z1906 37),(R (R Z3311 u124 124) u126 126),Z941⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z990,(R u37 Z1970 37),Z3424⟩,⟨(R Z272 u5 5),Z1202,(R u106 Z2250 106),Z3854⟩,⟨(R Z534 u15 15),Z1503,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z534 u15 15)⟩,⟨(R u79 Z775 79),(R (R Z1761 u97 97) u114 114),(R Z2855 u117 117),(R u79 Z775 79)⟩⟩,⟨⟨(R u1 Z100 1),(R u21 Z1046 21),Z2016,Z3522⟩,⟨(R Z349 u69 69),Z1225,(R u37 Z2291 37),Z3939⟩,⟨(R u79 Z557 79),Z1566,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R u79 Z557 79)⟩,⟨(R u79 Z807 79),Z1800,Z2911,(R u79 Z807 79)⟩⟩,⟨⟨Z147,(R u85 Z1112 85),Z2045,Z3639⟩,⟨(R u1 Z417 1),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R u106 Z2373 106),Z4061⟩,⟨Z617,(R u79 Z1591 79),Z2679,Z617⟩,⟨Z823,Z1866,(R (R (R Z3233 u59 59) u64 64) u191 191),Z823⟩⟩,⟨⟨Z173,(R u85 Z1170 85),(R u57 Z2083 57),Z3703⟩,⟨(R u106 Z489 106),Z1437,Z2414,Z4134⟩,⟨Z720,Z1643,Z2812,Z720⟩,⟨Z946,(R u37 Z1911 37),Z3317,Z946⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1983 u167 167),Z3443⟩,⟨Z287,Z1213,Z2256,Z3896⟩,⟨Z542,Z1514,Z2475,Z542⟩,⟨Z790,Z1773,Z2863,Z790⟩⟩,⟨⟨(R Z113 u131 131),(R u85 Z1062 85),Z2022,Z3546⟩,⟨Z373,Z1231,Z2329,Z3954⟩,⟨Z567,(R Z1577 u15 15),Z2594,Z567⟩,⟨(R u79 Z811 79),Z1811,(R u57 Z2926 57),(R u79 Z811 79)⟩⟩,⟨⟨Z151,(R u21 Z1131 21),Z2049,Z3645⟩,⟨(R u65 Z437 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2387,Z4069⟩,⟨(R u79 Z645 79),Z1597,(R (R Z2695 u114 114) u124 124),(R u79 Z645 79)⟩,⟨(R u26 Z897 26),Z1870,(R (R Z3259 u123 123) u125 125),(R u26 Z897 26)⟩⟩,⟨⟨Z177,Z1187,Z2185,Z3746⟩,⟨(R u106 Z500 106),(R (R Z1446 u90 90) u124 124),(R u79 Z2418 79),Z4150⟩,⟨(R u79 Z757 79),Z1655,Z2823,(R u79 Z757 79)⟩,⟨(R Z957 u17 17),(R u101 Z1932 101),Z3322,(R Z957 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
