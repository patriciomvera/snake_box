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
private def s2445976 : Store4 := (node (node (node (node (node (lf 9798992004) (lf 15101321435) (lf 9798992004) (lf 9798992004)) (node (lf 6789122479188201341064) (lf 3178765) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953460909) (lf 13758963909)) (node (node (lf 9731907717) (lf 9445746397716005191840) (lf 9731907717) (lf 9731907717)) (node (lf 999903581619568790) (lf 3350935) (lf 999903581619568790) (lf 999903581619568790)) (lf 855785096552431766) (lf 14832771277)) (node (node (lf 10403111059) (lf 17114718439) (lf 10403111059) (lf 10403111059)) (node (lf 12953329809) (lf 126454038577176) (lf 12953329809) (lf 12953329809)) (lf 532541) (lf 122060287959238)) (node (node (lf 12282175639) (lf 2089087) (lf 12282175639) (lf 12282175639)) (node (lf 19998916654) (lf 1638472) (lf 19998916654) (lf 19998916654)) (lf 140200686117039) (lf 14967070875))) (node (node (node (lf 13221601413) (lf 140202833862863) (lf 13221601413) (lf 13221601413)) (node (lf 7969822190145161576584) (lf 3227943) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 483379) (lf 118210990497927)) (node (node (lf 13490135177) (lf 901223) (lf 13490135177) (lf 13490135177)) (node (lf 35736342732825) (lf 3318163) (lf 35736342732825) (lf 35736342732825)) (lf 104465886920854) (lf 1712209)) (node (node (lf 151734483877909) (lf 17248936113) (lf 151734483877909) (lf 151734483877909)) (node (lf 123708011454617) (lf 123155772080156) (lf 123708011454617) (lf 123708011454617)) (lf 106115557073053) (lf 999917878962077846)) (node (node (lf 12282159251) (lf 140754603065566) (lf 12282159251) (lf 12282159251)) (node (lf 3288719399) (lf 2080894) (lf 3288719399) (lf 3288719399)) (lf 17114325175) (lf 191321466445852))) (node (node (node (lf 1122313) (lf 14967038159) (lf 1122313) (lf 1122313)) (node (lf 3394471143134332141588) (lf 3195179) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 34638307680295) (lf 1646665)) (node (node (lf 927837190414786694) (lf 130857454854310) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 53330676293649) (lf 3252619) (lf 53330676293649) (lf 53330676293649)) (lf 105565532897432) (lf 123709085556937)) (node (node (lf 10537345173) (lf 140753461969072) (lf 10537345173) (lf 10537345173)) (node (lf 161631833538599) (lf 1490998) (lf 161631833538599) (lf 161631833538599)) (lf 69823350956087) (lf 14564384921)) (node (node (lf 118209782145159) (lf 140203706269886) (lf 118209782145159) (lf 118209782145159)) (node (lf 7449468967) (lf 126458199326806) (lf 7449468967) (lf 7449468967)) (lf 35738289143840) (lf 15101305037))) (node (node (node (lf 10268778631) (lf 53332622835744) (lf 10268778631) (lf 10268778631)) (node (lf 10805797015) (lf 3326251) (lf 10805797015) (lf 10805797015)) (lf 34088551858214) (lf 7969930299079227113608)) (node (node (lf 7674566190327676371080) (lf 1957999) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 15100813469) (lf 126453501706256) (lf 15100813469) (lf 15100813469)) (lf 4362575931) (lf 120960776175764)) (node (node (lf 1237015) (lf 1040507) (lf 1237015) (lf 1237015)) (node (lf 101166882275464) (lf 139650191573046) (lf 101166882275464) (lf 101166882275464)) (lf 106115691405495) (lf 15101272217)) (node (node (lf 18143619768329) (lf 17248821441) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737416622097) (lf 139653412798566) (lf 35737416622097) (lf 35737416622097)) (lf 9445602264933595545760) (lf 1826911)))) (node (node (node (node (lf 10000343173) (lf 123710025162959) (lf 10000343173) (lf 10000343173)) (node (lf 7969714099905612644488) (lf 3178773) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1581233) (lf 13490495621)) (node (node (lf 13490004101) (lf 9445746397716005126304) (lf 13490004101) (lf 13490004101)) (node (lf 999903581619536014) (lf 3342685) (lf 999903581619536014) (lf 999903581619536014)) (lf 104465954168998) (lf 13758931085)) (node (node (lf 84672462880915) (lf 17114718415) (lf 84672462880915) (lf 84672462880915)) (node (lf 15101075617) (lf 100066027552796) (lf 15101075617) (lf 15101075617)) (lf 4362575901) (lf 999917878962077846)) (node (node (lf 14429659287) (lf 69827176546398) (lf 14429659287) (lf 14429659287)) (node (lf 12483674284) (lf 1753174) (lf 12483674284) (lf 12483674284)) (lf 17114341567) (lf 122060556427418))) (node (node (node (lf 9597689991) (lf 15101321423) (lf 9597689991) (lf 9597689991)) (node (lf 1269787) (lf 3309863) (lf 1269787) (lf 1269787)) (lf 3959873587) (lf 127007083520135)) (node (node (lf 17985306637) (lf 7382818854) (lf 17985306637) (lf 17985306637)) (node (lf 53328528777233) (lf 3211631) (lf 53328528777233) (lf 53328528777233)) (lf 12953526455) (lf 53331750363153)) (node (node (lf 10268876947) (lf 140753462165712) (lf 10268876947) (lf 10268876947)) (node (lf 123708011454609) (lf 126454307012636) (lf 123708011454609) (lf 123708011454609)) (lf 1564735) (lf 122060220711062)) (node (node (lf 12282159239) (lf 140754603065534) (lf 12282159239) (lf 12282159239)) (node (lf 4228259887) (lf 126457259802696) (lf 4228259887) (lf 4228259887)) (lf 17114325167) (lf 15101305051))) (node (node (node (lf 40133852274697) (lf 17114587351) (lf 40133852274697) (lf 40133852274697)) (node (lf 3394471143134332141580) (lf 3244331) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 34638307680279) (lf 655433)) (node (node (lf 44533509398541) (lf 15638257865) (lf 44533509398541) (lf 44533509398541)) (node (lf 10805813401) (lf 3187075) (lf 10805813401) (lf 10805813401)) (lf 8254906427) (lf 15101206733)) (node (node (lf 10268876933) (lf 1153052362061512880) (lf 10268876933) (lf 10268876933)) (node (lf 12282355879) (lf 117659958689846) (lf 12282355879) (lf 12282355879)) (lf 69823350956079) (lf 123709622509769)) (node (node (lf 1253401) (lf 17249067233) (lf 1253401) (lf 1253401)) (node (lf 7449600047) (lf 139652339056726) (lf 7449600047) (lf 7449600047)) (lf 35738289045536) (lf 15101304989))) (node (node (node (lf 110511187370119) (lf 53332488618016) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819112091) (lf 3178801) (lf 12819112091) (lf 12819112091)) (lf 34088551858198) (lf 8560262142083443769480)) (node (node (lf 7674638256168252850312) (lf 69826438291503) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 10805780625) (lf 139647641436176) (lf 10805780625) (lf 10805780625)) (lf 499771) (lf 770135)) (node (node (lf 47832447000599) (lf 1007675) (lf 47832447000599) (lf 47832447000599)) (node (lf 127555698294950) (lf 1572928) (lf 127555698294950) (lf 127555698294950)) (lf 140200686117051) (lf 14564270233)) (node (node (lf 17593863946260) (lf 141304291655872) (lf 17593863946260) (lf 17593863946260)) (lf 167129056133136) (lf 9445602264933595480224) (lf 69825498701911)))) (node (node (node (node (lf 13221568645) (lf 140202833862871) (lf 13221568645) (lf 13221568645)) (node (lf 7969822190145161576596) (lf 3227927) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1450129) (lf 118211393167559)) (node (node (lf 10268844169) (lf 9445746397715736690848) (lf 10268844169) (lf 10268844169)) (node (lf 1318945) (lf 3211615) (lf 1318945) (lf 1318945)) (lf 104465954168982) (lf 990906280989720716)) (node (node (lf 1220629) (lf 17114718383) (lf 1220629) (lf 1220629)) (node (lf 106113677893785) (lf 1277980) (lf 106113677893785) (lf 106113677893785)) (lf 499741) (lf 122060287959190)) (node (node (lf 118207768879239) (lf 69827176546366) (lf 118207768879239) (lf 118207768879239)) (node (lf 11879686285) (lf 1835104) (lf 11879686285) (lf 11879686285)) (lf 12819325111) (lf 1810525))) (node (node (node (lf 10134560903) (lf 17114603743) (lf 10134560903) (lf 10134560903)) (node (lf 10537361555) (lf 3326247) (lf 10537361555) (lf 10537361555)) (lf 4026941460) (lf 118211393151111)) (node (node (lf 918828891648401540) (lf 843814) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 53330676293661) (lf 3285391) (lf 53330676293661) (lf 53330676293661)) (lf 12416639129) (lf 123709085573321)) (node (node (lf 10537312403) (lf 140753462165680) (lf 10537312403) (lf 10537312403)) (node (lf 1368103) (lf 139648446742556) (lf 1368103) (lf 1368103)) (lf 35738356244535) (lf 15101272279)) (node (node (lf 14429642887) (lf 140754602934462) (lf 14429642887) (lf 14429642887)) (node (lf 7449485359) (lf 139651399532616) (lf 7449485359) (lf 7449485359)) (lf 1581121) (lf 123709890977949))) (node (node (node (lf 145137145610249) (lf 1843297) (lf 145137145610249) (lf 145137145610249)) (node (lf 8117288054694580748428) (lf 3260715) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 30239992635415) (lf 598024)) (node (node (lf 44533509398537) (lf 1908967) (lf 44533509398537) (lf 44533509398537)) (node (lf 10805813393) (lf 3219847) (lf 10805813393) (lf 10805813393)) (lf 12819325083) (lf 15101206729)) (node (node (lf 10537312389) (lf 1007667) (lf 10537312389) (lf 10537312389)) (node (lf 12282290311) (lf 123157516910646) (lf 12282290311) (lf 12282290311)) (lf 11732417495893935570990) (lf 123709622509721)) (node (node (lf 18143619768341) (lf 17249067201) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226767) (lf 126458870415456) (lf 12819226767) (lf 12819226767)) (lf 35738154827808) (lf 123709890863261))) (node (node (node (lf 13490004103) (lf 9445746397716005191888) (lf 13490004103) (lf 13490004103)) (node (lf 12819062935) (lf 3211583) (lf 12819062935) (lf 12819062935)) (lf 30239925518358) (lf 14631420108)) (node (node (lf 10134659219) (lf 201218077802542) (lf 10134659219) (lf 10134659219)) (node (lf 12953329817) (lf 100065759117336) (lf 12953329817) (lf 12953329817)) (lf 4094124061) (lf 712726)) (node (node (lf 152837887819799) (lf 1007709) (lf 152837887819799) (lf 152837887819799)) (node (lf 127555161342088) (lf 123158187999296) (lf 127555161342088) (lf 127555161342088)) (lf 106115691372719) (lf 123709622395033)) (node (node (lf 17593863946248) (lf 3350935) (lf 17593863946248) (lf 17593863946248)) (lf 12953460911) (lf 9445602264933327044768) (lf 192420978090070)))) (node (node (node (node (lf 10000375941) (lf 15101321431) (lf 10000375941) (lf 10000375941)) (node (lf 7969822186296669536392) (lf 3211559) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 450611) (lf 127008023060679)) (node (node (lf 110511187435657) (lf 9445746396616225063072) (lf 110511187435657) (lf 110511187435657)) (node (lf 18143888220177) (lf 3293535) (lf 18143888220177) (lf 18143888220177)) (lf 101167352037526) (lf 14027448463)) (node (node (lf 1946361877) (lf 17248936169) (lf 1946361877) (lf 1946361877)) (node (lf 123708011454621) (lf 109961632350236) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187741) (lf 118761685827734)) (node (node (lf 118209782161559) (lf 69827176415294) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684992653) (lf 1884262) (lf 12684992653) (lf 12684992653)) (lf 12819292335) (lf 6510321693))) (node (node (node (lf 13355901063) (lf 17114587355) (lf 13355901063) (lf 13355901063)) (node (lf 14698127515) (lf 3162411) (lf 14698127515) (lf 14698127515)) (lf 1499191) (lf 127008023044231)) (node (node (lf 9731956871) (lf 7382818854) (lf 9731956871) (lf 9731956871)) (node (lf 53330676293657) (lf 3342703) (lf 53330676293657) (lf 53330676293657)) (lf 12953526425) (lf 15101206735)) (node (node (lf 86321931657349) (lf 130857454665904) (lf 86321931657349) (lf 86321931657349)) (node (lf 56628540203047) (lf 105565330604086) (lf 56628540203047) (lf 56628540203047)) (lf 35738356211759) (lf 14564384969)) (node (node (lf 14429905047) (lf 1153061708313116862) (lf 14429905047) (lf 14429905047)) (node (lf 4228243495) (lf 123159664394326) (lf 4228243495) (lf 4228243495)) (lf 35738289143856) (lf 14832853149))) (node (node (node (lf 9731907719) (lf 53332622934048) (lf 9731907719) (lf 9731907719)) (node (lf 8117414157133615939732) (lf 3309867) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638307581975) (lf 5369307144)) (node (node (lf 114908697059465) (lf 1908937) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953329821) (lf 1179664) (lf 12953329821) (lf 12953329821)) (lf 4362575931) (lf 123709085524113)) (node (node (lf 702645114753925252) (lf 999474) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 15503646887) (lf 126456051843126) (lf 15503646887) (lf 15503646887)) (lf 11732696719070832541742) (lf 15101272265)) (node (node (lf 13745439023113) (lf 141304358772929) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450033) (lf 139653010145376) (lf 1450033) (lf 1450033)) (lf 7121298999747529801888) (lf 14832738461))) (node (node (node (lf 84122371432581) (lf 8302034753247350751392) (lf 84122371432581) (lf 84122371432581)) (node (lf 999887088542466190) (lf 3277119) (lf 999887088542466190) (lf 999887088542466190)) (lf 34088551759894) (lf 14027432133)) (node (node (lf 10403094675) (lf 201219084509230) (lf 10403094675) (lf 10403094675)) (node (lf 15100813465) (lf 1245208) (lf 15100813465) (lf 15100813465)) (lf 4362575901) (lf 6308945942)) (node (node (lf 10268893319) (lf 8188035132) (lf 10268893319) (lf 10268893319)) (node (lf 1044936280432230536) (lf 126456722931776) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 12953575607) (lf 14832853147)) (node (node (lf 17593863929864) (lf 3293449) (lf 17593863929864) (lf 17593863929864)) (lf 1450157) (lf 9445602263833815416992) (lf 192422991355990)))))
set_option maxRecDepth 65536 in
private def p2445976 : Prog := (q (q (q (q (q (q (q (q (w 0x38a17dc25904cd 0xb20adc15b02c2 0x41c08d402d8346 0x68e03181c482c3) (w 0xa4217ec16b01c5 0x5a409242ff856a 0x61e0c381c68603 0x722181c2070389)) (q (w 0xc1610981c98312 0x6e2133c15104cd 0x9f414c43078302 0x354090427d81c2) (w 0x84c0d140d582be 0xa1615882848347 0x38214cc0bd0101 0x8341124297852e))) (q (q (w 0x9c0414309817e 0xc2e159828e804f 0x12602480e10506 0xac070830b0501) (w 0xa060fd81ba8057 0x97a141c1070231 0x5640bc430b84b2 0x5e60a0817482b3)) (q (w 0x2d615b80b50589 0x382186c27d055d 0x23c0f142938526 0xbfc152420f841e) (w 0x95412f42a581c2 0x134046804285ff 0xc3e02c81bc8087 0x5d2030c0610601)))) (q (q (q (w 0x38a180c1430152 0x5740a3c1470292 0x5620aec17d02fe 0x40407e80e3028e) (w 0x96413140fd82ba 0x56610382248203 0x5760d782030449 0xe04480030109)) (q (w 0xea0bfc1cd0389 0x8cc0cd4263805e 0x964132419b836a 0x62e0c5819a8623) (w 0x95408d814b04d9 0x26004802c8337 0xc12016c06b01a9 0xa3c070406b80da))) (q (q (w 0xa3e14880e081ab 0x352070c29501c1 0xad414740d58566 0xa261588288851f) (w 0x9fa070c2ad01c1 0xaa4153427f8552 0xa36150828c8523 0x432016c12b0059)) (q (w 0x95408c4295820e 0x9560b1817a8233 0x97a0e4c06d0391 0x4f609e825f84b6) (w 0x99607580ed04c9 0x46607580e90232 0xa6a12ac27504a9 0x73c0e240d581aa))))) (q (q (q (q (w 0x3ac074811e8537 0x4e609c825e823f 0x8aa12ac0b704a9 0x94a076c0ed01d2) (w 0x1bc09442538482 0x97612e825684bf 0x98a150c24104e1 0x9d413640c18182)) (q (w 0xa6c170426382c6 0x8f6157823c8537 0x8c20adc15b04d5 0xa7c0ab426b8482) (w 0x62403881c682af 0xa7e10982e880e3 0x70210cc1ab0431 0x662108c1850422))) (q (q (w 0x90c125400d801a 0x90e186823e8333 0x3b40b9424b819e 0x35407d40ed829e) (w 0x7fc07682a481ab 0x64c17040ed85ce 0x8d4120824e81f7 0xa9e0698122849f)) (q (w 0xaa610581ad0449 0x28404f80f50061 0x2860fc81ba8063 0x3d60ea80630605) (w 0x6f20eac1f90391 0x96417442ad80b6 0x88413bc2770563 0xad604782c48567)))) (q (q (q (w 0x95a181c03f0001 0x9141374305820e 0xc0e0298302861b 0xac2189c28105d1) (w 0xc56083825704ea 0x8e4120822905cd 0x9641748269062f 0xc54083831984ae)) (q (w 0xacc12b431583c2 0xc5618a82d08637 0x73418ec2ad05c5 0x1540c181b8863f) (w 0xc8e15682be8643 0xc960e781db05c6 0x41c086813f0589 0xad605682b4864f))) (q (q (w 0x6de0d481b701f5 0xb4408381e10631 0x95c12c82e904e6 0xaa0f0c2d1020e) (w 0x5d40a7802b8066 0x86c049813902e2 0x23c16281e70286 0xb6c0f082e5056a)) (q (w 0xce04582d1062a 0x86c049802b02e9 0xae0f380ad0286 0x8fc11782a105cd) (w 0x24e13e82af05d2 0x5340a8814f0296 0x6f40dd811703f2 0x4e61208268822f)))))) (q (q (q (q (q (w 0x96c05680e90091 0x95c0b8816f021a 0x12608381410506 0xb6c1688073022e) (w 0x174142829281d3 0x1cc08c8161026e 0x68a02ec17102e6 0x466174811783a2)) (q (w 0x20a02ec2e300ba 0x4027801f03a2 0x2c416282b7011a 0x7e03180a5015a) (w 0x7c02e81510231 0x3a417182db05ca 0x20a00fc2d105ca 0x1618181b9000a))) (q (q (w 0x12027c0110329 0x2fc0de805903b2 0x1600f80f505c6 0xa402ec19505c1) (w 0xfc0ec80830022 0x6f402c80050002 0x7c05f80f505c6 0x6840d7819c800b)) (q (w 0x2361398308807f 0xba4056c2590609 0x76401f808d0163 0xb44019801f000a) (w 0x440ed805c800b 0x10405e8081010a 0xb840278298803f 0x2f4187808503b6)))) (q (q (q (w 0xa019c0050606 0xcc17181d100c6 0xc0c00f8001017a 0x96412b4003800a) (w 0x140978002803f 0x1618b826e8007 0x6ec17481f904c5 0x74417282e30502)) (q (w 0x814159403383b2 0x10611682e6807f 0x11c040c1450529 0xba40818254811b) (w 0x56a074c25704b2 0x964174824504ea 0xb140748149028e 0xc15f8257011a))) (q (q (w 0x432074c2d1020e 0x3b207ac047028a 0x6a410b80f7049e 0xb9407d80af02ea) (w 0xba417181cd039e 0x92412380da81db 0x4740cd8271019a 0x3b40e28059013a)) (q (w 0x96c12e82e9053e 0x41c0a0825704b2 0xb6c15682e30262 0xb4400182bf01d2) (w 0x9e05d80268007 0xba404ec25904cd 0xb8a074c1f9041a 0x3c0e240ed840e))))) (q (q (q (q (w 0x27414f400f8382 0x4d417e409d83f2 0xe4051803b01ca 0x4415b80bb005e) (w 0x3ec0ca81a90356 0xee0fc803985c2 0xafc0de81bb00b2 0x24205dc313055a)) (q (w 0xb140f381450156 0xbc0228051056e 0x58c05e80a30106 0x6f40dd805903f2) (w 0xab415f801b064a 0x22c16d828105d2 0x50c0ba40918176 0x79c09e802a8157))) (q (q (w 0xadc16280ab01f2 0x20c01380a50166 0xafc0ed81bd00b2 0x1441934027855a) (w 0xafc013802b808a 0x24405d808b055a 0xc8a013c2d10006 0xc05d80270036)) (q (w 0x274007402785a2 0x9c1718003039e 0xa940ff408b85a2 0x28c05a81e7042e) (w 0x53c14f806d005e 0xb8c0a5814d02a2 0x352017c2b7015e 0x5cc08d811f0216)))) (q (q (q (w 0x22c1708013005e 0xb44013800300fa 0x102017c2bf015e 0x95c0368111030e) (w 0x9d417481cf04b2 0x5c060407d85b6 0x64c0d481ab056e 0x1f4170808b8206)) (q (w 0x22c16d407d85b6 0x2460ea82fa8117 0x73c048806b05d1 0xbc03e808b05c2) (w 0xb4401382e30006 0x2440898256805f 0x22c17081cf04b2 0x1ac14f829a80d7))) (q (q (w 0x9ea035c0590116 0x1ac0b6821504c2 0xc01382e3005e 0x96c147407d85a2) (w 0x33c11f82570556 0xb9c1168229022a 0x16403e81cb031e 0xc01382e3005e)) (q (w 0x84c13d407d85a2 0xbc035816d00fa 0xb8c10a82d10006 0x45c058402f804e) (w 0x9c171802f00d7 0x1ac168402785a2 0x17c00d8038805f 0x14404082c48073))))))) (q (q (q (q (q (q (w 0x17c028c083008a 0x1ac04d800480d7 0x7e414082e90072 0xec0dd40058376) (w 0x76c02f828105d2 0xc01782e3000a 0xb8a002c02705a2 0xc141568259053e)) (q (w 0x1415f81070632 0x882002c2d1004e 0x722013c0330142 0x734007402f840e) (w 0x6a407d400f840e 0xb8a01cc21f0067 0xafa007c2ad001e 0x20a01dc00f0056))) (q (q (w 0x6c0ee803b00be 0xb9400782bf017e 0xee1688003000a 0x19402fc1bd05c5) (w 0xac041406580b2 0xafc05f8065009e 0xec17081d9001e 0xb44001800f057e)) (q (w 0x142007c00505ca 0x13c064806503b2 0x6c064806a8057 0x6e01582e103ba) (w 0xc72015c1f10339 0xb6c00d82bf005e 0xc00282e5001e 0x77c015402f85a2)))) (q (q (q (w 0x81c0e18039031a 0x30c15682e300da 0xb6c017801b057e 0xc00282e5001e) (w 0xc7c15f402b85a2 0x3c16d801b0056 0xb44001800505ca 0x1618f82d08007)) (q (w 0x1600281d9057d 0x3e15680bf057d 0x17a00dc20b043d 0x3b2015c06300b2) (w 0xc6c017c1f90376 0x2201cc1f3020e 0x6e404b809501ce 0x43410f8045036e))) (q (q (w 0xe416d814101d2 0xb4408380050006 0xb8a004c0b903e6 0xafc0648027007e) (w 0x41c0a2810d008e 0x8040ce40278562 0x67c05f82210416 0x11402381b9057e)) (q (w 0x9c16d813f021a 0x3b2013c305020e 0x9c113821d001e 0x69c01b8030801f) (w 0xac04f80830016 0xafc05f802f043e 0x4fc0868045008e 0xc007827705b6))))) (q (q (q (q (w 0x241628107000a 0x3ea001c2d1060a 0x892005c1a9035a 0xafc05f800b04e6) (w 0x43417480470412 0x7c40ce814504b2 0xb14182800303d6 0xb4408380050012)) (q (w 0x41c0a8811a8007 0x2e4162400580b6 0x2e02580008013 0xa7c131400f80a6) (w 0xab417182e905b6 0x9e16880ad05a2 0x24c12380cd01b5 0x53c07b826d04e2))) (q (q (w 0x5c40ba82e90296 0x50412c825b013a 0x5b409880af05a2 0xab4171830500e6) (w 0xb44013800305ca 0x8b41258228804f 0x41c00f825704b6 0x12416d402b85a2)) (q (w 0xc6413882750296 0x9c00182e503f2 0xac1738241020e 0xb44182825905d2) (w 0x6ec08b82e28007 0xba401382bf0006 0xe168830504b2 0x5ba013c1690251)))) (q (q (q (w 0x19c02f402b8296 0x9fc145402f80b2 0x43c01a80d1002a 0x35c02040158006) (w 0x1841744031819a 0xd60dd800303f6 0xa015c02b0241 0x540154037825a)) (q (w 0x8b407d80cd01e2 0xb8417381950452 0x1cc0018237046a 0xae0188002802b) (w 0x36c0a580f702dd 0x54001802b0242 0x3a00ac2db006e 0x6604280890032))) (q (q (w 0x3a018c1d90192 0xada007c003005a 0x9405282e10432 0x3c04380850052) (w 0xb8c0e881c503f2 0xdc01882e5006a 0xb8c0fc81c4801f 0x29401b8035042e)) (q (w 0xb9406282c503ce 0xdc00c80150192 0xb9401a82e2802b 0xdc00a81d903a2) (w 0x50400782da802b 0x3e001802f002a 0x3dc00ac23501b9 0x1e40bc800301ae)))))) (q (q (q (q (q (w 0x3c15f81950022 0xa0401382e88033 0x6417081d705ca 0x6f402c800301ae) (w 0x1d409981708033 0x4dc084810d04ae 0x3c40688287051e 0x64173822d0452)) (q (w 0xafc001810f037a 0x37200cc2e3001e 0x4400982b7020a 0xc11a80d7032a) (w 0x942012c00f057e 0xabc11f826104f6 0x3c40d480d1051a 0x8b407d81050472))) (q (q (w 0x65400982b70452 0x73c170802505ce 0x5b4001810f039a 0x6600c800f057e) (w 0x36c008823700b9 0xc095810301b2 0x6600c82db0056 0x662012c14102e1)) (q (w 0x342013c273035e 0xa6114822d01e2 0x89a015c0a700fd 0xafa016c1b503ae) (w 0xc6156802f801e 0xd60da81d70439 0xde0d981f50445 0xe6149828901a1)))) (q (q (q (w 0x6e201dc0e102ad 0xfe0c1805303b6 0x1060a580590251 0x5f2024c0af02e9) (w 0x73410f404b82be 0x10a027c1f3040e 0x81c0bf404380d2 0x2bc012405180de)) (q (w 0x3bc079822a804b 0x2dc06182c880a7 0x1760b5830c80b7 0x17e0b3816501c5) (w 0x3f2030c1af0445 0x9940b7406384f2 0x51c122824c80cb 0x1960a9806480cf))) (q (q (w 0x65a02fc05f0251 0x2e402740698356 0x18e0638062809f 0x1ea033c27500cd) (w 0x6b400d406b8152 0x1ac02081708037 0x432020c13f0152 0x43c001406b8212)) (q (w 0x65403b81bc80db 0x1d613e823c80e7 0x49201ec03d00ad 0x11c020405782be) (w 0xb6061802c8083 0x80c0e981850381 0x1e60f7820e80ef 0x88203dc14b0049))))) (q (q (q (q (w 0x7ac110407d8342 0x20e13981388103 0x2160fb81ef0339 0x8b411480f10485) (w 0x2261398252810f 0xaa045c14702f5 0x3cc080402b808e 0x1bc02b409185f6)) (q (w 0x2260da808880af 0x1f6103807d02b1 0x78a040c2010101 0x242047c08f03da) (w 0x9cc01a409183f6 0xb613c802c806b 0x182041c20d0105 0x80404740618412))) (q (q (w 0x24e0f88306811f 0x3d40a281e705fd 0x25e0f8802c812b 0x30c0eb82790551) (w 0x7ac016409b833a 0x75c049402d8136 0xb8404b802c8127 0xa3c14e8154805b)) (q (w 0x2261198088812f 0x71a015c0130055 0x2a006c189001a 0x1c0d2400b807e) (w 0x2c103817f007a 0x74c0d88181001a 0x1e0d8804f0126 0x5fc04c81e30339)))) (q (q (q (w 0x87a003c00700ee 0x74c1038007036a 0x7c403b819c800f 0xda003c00703d6) (w 0x4dc035400b8172 0xde11d8310801b 0x19201ec27300c1 0x4ac02b403f84b2)) (q (w 0x5606b8014809f 0x35c0df8059024d 0x166042832080af 0xda030c13b00d5) (w 0x234165403782a6 0x31c04540658582 0x2040ae819c80d7 0x8c203bc1cd00fa))) (q (q (w 0x254161407d81ae 0x712040c2bd05aa 0x84c001806f0032 0x1ee03d825e810b) (w 0x67200bc0170001 0x2e401e82730016 0xf609580628017 0x1c410880590001)) (q (w 0x12a02cc1cf0086 0x672025c2790196 0x51c0bb4063811e 0x1e40054071816e) (w 0x35c02f400b83e6 0x8c00e800080bf 0x5e0108016803b 0x86165802b0571)))))))) (q (q (q (q (q (w 0x8e04b80750621 0xbc2015c0d70245 0xb6203ac2f9010a 0x36a03cc2d3010a) (w 0x35c11a81030256 0x22c03d82da8117 0xb9417382e301ae 0x16c03b407b8006)) (q (w 0x22c025802080b7 0x86081803d0256 0x1ec001805105c5 0x8e0308022807b) (w 0xb2416581fb00ad 0x57c15380708097 0x4ac02580518256 0xa0416e404b8206))) (q (q (w 0x24401582f480af 0x12a015c15f0256 0x43c0158023008e 0x8e001803d00ae) (w 0xc011802105b5 0xae14082e48047 0x7e40208009043d 0x6401981bb01ae)) (q (w 0x644015800305ce 0x8c0a0830b03ca 0x4c0344009807a 0x5400b82ba8027) (w 0x17c02180ff0026 0x4e042806f059a 0x35c009826b05e5 0x8d404a806d00f2)))) (q (q (q (w 0x21417b401380ea 0xba2009c01305de 0x2403a80130106 0x40c03382548027) (w 0x1f411a82cf0102 0xb9c11a8241055a 0x19416b40178026 0x40c0b1802100d6)) (q (w 0x83413982df00ba 0x2417480170106 0xec0398060802f 0x1b4012804901d6) (w 0x1f416a40198282 0xba41208019055a 0x4c00482e7046a 0x241744013802e))) (q (q (w 0x2600982e70106 0x25400180510589 0x13c16a40138206 0x4e056801305de) (w 0x9e410a808d00b5 0xbec14881fc802f 0x6610a8097052e 0x6411d80530621)) (q (w 0x16a00bc01700c2 0xb8c13c8017008e 0xb6c0048013042a 0xb8c04282e88027) (w 0xa2009c013002f 0xe200cc2930512 0x7c182822d0212 0x4c004803704b2))))) (q (q (q (q (w 0x3c401c4013802e 0x1cc114822d00c2 0xbc00480130062 0x1e00382e28013) (w 0x1c400e80d301bd 0x40c095815f0086 0x1641714013846e 0x25400182e1058a)) (q (w 0x4c16240178012 0x25400182e105b6 0x96c12b40138012 0x1b4075803b0212) (w 0x4c0a080250092 0x18a009c0170502 0x7cc0eb80930036 0xb416d40178172))) (q (q (w 0x6e009800905ca 0x7e02280170589 0xa8c0f4402185c2 0xfc010800d04fa) (w 0x52010c1410616 0x3dc173807f0022 0x11c18080a90006 0xba2001c2e50042)) (q (w 0x20c16540118112 0x8600b8015859a 0x8e175808305d9 0x74000818b05cd) (w 0x8400a8055009a 0x44173400183ae 0x8c000830101ee 0x4c00d800305ca)))) (q (q (w 0x11c00f40018012 0x3400c400385c2 0xb92002c005006e 0xd2001c0050006) (w 0x9c106819d03d6 0x24c11b8017059a 0xb1c106800a800b 0x114023800505da)) (q (w 0x140068086800b 0x24000800305ca 0xb82000c01b0026 0xb940048001000e) (w 0x7802f0026 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2445976 : (runProg 5 (evenMask 217) (s2445976,get4 s2445976 0) p2445976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h33 h44 h52 h58 h59 h62 h64 h79 h106 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u39 := (R u37 (R u33 Z1878 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R u33 Z3989 33)
  have u81 := (R u33 Z3991 33)
  have u26 := (R (R u33 Z4036 33) u90 90)
  have u50 := (R (R u33 Z4087 33) u114 114)
  have u53 := (R u33 Z4091 33)
  have u117 := (R u33 Z4092 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u54 := (R (R (R (R u50 (R (R Z2562 u34 34) u49 49) 50) u52 52) u58 58) u178 178)
  have u18 := (R (R (R (R u50 (R (R Z2565 u34 34) u49 49) 50) u52 52) u58 58) u178 178)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u62 (R u54 (R u50 Z2764 50) 54) 62)
  have u22 := (R u62 (R u54 (R u50 Z2771 50) 54) 62)
  have u120 := (R (R u33 Z4095 33) u56 56)
  have u82 := (R u18 Z883 18)
  have u20 := (R u50 (R u26 (R u18 Z898 18) 26) 50)
  have u84 := (R u33 (R Z4020 u20 20) 33)
  have good : Claims4 f s2445976 := ⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u79 Z2412 79),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z612,Z3372,Z612,Z612⟩,(R u120 Z1223 120),(R u106 Z1749 106)⟩,⟨⟨(R u84 Z179 84),Z2484,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u79 Z773 79),Z3613,(R u79 Z773 79),(R u79 Z773 79)⟩,(R Z1388 u89 89),(R u101 Z1933 101)⟩,⟨⟨(R u65 Z443 65),(R u120 Z2837 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u79 Z811 79),Z3933,(R u79 Z811 79),(R u79 Z811 79)⟩,(R u62 (R u26 Z1513 26) 62),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u79 Z544 79),Z3211,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u53 53),(R u33 Z4079 33),(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u53 53)⟩,Z1588,(R u101 Z2317 101)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2416,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z616,Z3501,Z616,Z616⟩,(R u57 (R u26 Z1242 26) 57),Z1800⟩,⟨⟨(R u84 Z187 84),(R (R (R (R (R Z2615 u35 35) u49 49) u52 52) u59 59) u179 179),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z789,Z3756,Z789,Z789⟩,(R (R Z1393 u89 89) u123 123),Z2011⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u42 42),(R u120 Z2894 120),(R (R (R Z481 u2 2) u9 9) u42 42),(R (R (R Z481 u2 2) u9 9) u42 42)⟩,⟨Z822,Z3952,Z822,Z822⟩,Z1540,(R Z2221 u123 123)⟩,⟨⟨(R u79 Z550 79),(R (R Z3258 u123 123) u125 125),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u21 Z1130 21),(R u33 Z4101 33),(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u79 Z1598 79),(R (R (R Z2351 u38 38) u42 42) u45 45)⟩⟩,⟨⟨⟨Z141,(R u79 Z2426 79),Z141,Z141⟩,⟨(R Z694 u142 142),Z3519,(R Z694 u142 142),(R Z694 u142 142)⟩,Z1352,Z1818⟩,⟨⟨(R Z349 u69 69),(R (R Z2642 u113 113) u123 123),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z797,Z3854,Z797,Z797⟩,(R (R Z1443 u90 90) u124 124),Z2048⟩,⟨⟨(R u106 Z498 106),(R u120 (R Z2909 u118 118) 120),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R (R (R Z957 u3 3) u17 17) u20 20),(R u33 Z4051 33),(R (R (R Z957 u3 3) u17 17) u20 20),(R (R (R Z957 u3 3) u17 17) u20 20)⟩,Z1560,(R u106 Z2253 106)⟩,⟨⟨Z558,(R (R Z3263 u123 123) u125 125),Z558,Z558⟩,⟨(R u21 Z1142 21),Z4126,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u106 Z2366 106)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u79 Z751 79),Z3525,(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z1866⟩,⟨⟨Z401,Z2806,Z401,Z401⟩,⟨(R u79 Z807 79),Z3911,(R u79 Z807 79),(R u79 Z807 79)⟩,(R u62 Z1504 62),(R u106 (R Z2165 u105 105) 106)⟩,⟨⟨Z512,(R u62 (R u57 Z3106 57) 62),Z512,Z512⟩,⟨(R u84 (R Z1036 u82 82) 84),Z4064,(R u84 (R Z1036 u82 82) 84),(R u84 (R Z1036 u82 82) 84)⟩,Z1580,(R u106 Z2262 106)⟩,⟨⟨Z570,(R u120 Z3310 120),Z570,Z570⟩,⟨Z1190,Z4153,Z1190,Z1190⟩,Z1655,Z2382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z2413,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z613,Z3412,Z613,Z613⟩,(R u120 (R u84 Z1226 84) 120),(R u106 Z1753 106)⟩,⟨⟨(R u84 Z183 84),Z2485,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u79 Z775 79),Z3749,(R u79 Z775 79),(R u79 Z775 79)⟩,(R (R Z1389 u89 89) u123 123),(R u101 Z1938 101)⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u120 Z2840 120),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R u79 Z813 79),Z3945,(R u79 Z813 79),(R u79 Z813 79)⟩,(R u62 Z1516 62),(R Z2218 u105 105)⟩,⟨⟨(R u79 Z545 79),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u33 Z4083 33),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,(R u79 Z1589 79),(R (R Z2325 u105 105) u125 125)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u79 Z2417 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z618,Z3505,Z618,Z618⟩,(R u57 Z1248 57),Z1801⟩,⟨⟨(R (R (R (R Z270 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),(R (R (R (R Z270 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z270 u2 2) u5 5) u22 22) u38 38)⟩,⟨Z792,Z3820,Z792,Z792⟩,(R u84 Z1425 84),Z2029⟩,⟨⟨(R u106 Z489 106),(R u120 (R Z2906 u118 118) 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z823,Z3954,Z823,Z823⟩,Z1553,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u79 Z555 79),(R (R Z3259 u123 123) u125 125),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u21 Z1131 21),Z4107,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u79 Z1599 79),(R u106 Z2356 106)⟩⟩,⟨⟨⟨Z159,(R u79 Z2427 79),Z159,Z159⟩,⟨(R Z695 u142 142),Z3521,(R Z695 u142 142),(R Z695 u142 142)⟩,Z1353,(R (R (R (R (R Z1839 u34 34) u35 35) u44 44) u52 52) u164 164)⟩,⟨⟨Z369,(R u120 Z2679 120),Z369,Z369⟩,⟨(R u79 Z804 79),Z3866,(R u79 Z804 79),(R u79 Z804 79)⟩,(R u21 Z1462 21),(R u120 Z2051 120)⟩,⟨⟨(R u106 Z500 106),(R u120 Z2910 120),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u84 Z967 84),Z4055,(R u84 Z967 84),(R u84 Z967 84)⟩,Z1562,Z2254⟩,⟨⟨Z565,(R u120 Z3298 120),Z565,Z565⟩,⟨(R u21 Z1144 21),Z4132,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u106 Z2368 106)⟩⟩,⟨⟨⟨Z176,(R (R (R Z2461 u44 44) u64 64) u176 176),Z176,Z176⟩,⟨(R u79 Z753 79),Z3545,(R u79 Z753 79),(R u79 Z753 79)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z1869⟩,⟨⟨Z404,Z2824,Z404,Z404⟩,⟨(R u79 Z808 79),Z3917,(R u79 Z808 79),(R u79 Z808 79)⟩,(R u62 (R u26 Z1507 26) 62),(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨Z522,(R u62 (R u57 Z3112 57) 62),Z522,Z522⟩,⟨(R u84 (R Z1037 u82 82) 84),(R u33 Z4065 33),(R u84 (R Z1037 u82 82) 84),(R u84 (R Z1037 u82 82) 84)⟩,Z1583,(R u106 Z2264 106)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z3313 u124 124) u126 126),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R (R (R Z1205 u20 20) u22 22) u56 56),Z1656,Z2388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z2414,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z614,Z3425,Z614,Z614⟩,(R u120 (R u84 Z1227 84) 120),Z1796⟩,⟨⟨(R u84 Z184 84),Z2486,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z777,Z3752,Z777,Z777⟩,(R (R Z1390 u89 89) u123 123),(R Z1957 u118 118)⟩,⟨⟨Z459,(R u120 Z2841 120),Z459,Z459⟩,⟨Z815,(R u33 Z3947 33),Z815,Z815⟩,(R u62 (R u26 Z1519 26) 62),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z547,(R (R (R Z3233 u59 59) u64 64) u191 191),Z547,Z547⟩,⟨(R u85 Z1105 85),(R u33 Z4085 33),(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u79 Z1591 79),Z2329⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u79 Z2418 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z645 79),Z3506,(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),Z1809⟩,⟨⟨(R Z296 u69 69),(R (R (R (R (R Z2618 u35 35) u49 49) u52 52) u59 59) u179 179),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z793,Z3823,Z793,Z793⟩,(R u84 Z1428 84),Z2042⟩,⟨⟨(R u106 Z492 106),(R u120 (R Z2907 u118 118) 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z936,Z3960,Z936,Z936⟩,Z1554,(R u106 Z2250 106)⟩,⟨⟨(R u79 Z556 79),(R (R Z3260 u123 123) u125 125),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u21 Z1133 21),Z4113,(R u21 Z1133 21),(R u21 Z1133 21)⟩,Z1606,Z2359⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),Z2435,(R (R (R Z162 u2 2) u3 3) u20 20),(R (R (R Z162 u2 2) u3 3) u20 20)⟩,⟨Z719,Z3522,Z719,Z719⟩,Z1355,(R (R (R (R (R Z1842 u34 34) u35 35) u44 44) u52 52) u164 164)⟩,⟨⟨Z372,(R u120 (R u84 Z2680 84) 120),Z372,Z372⟩,⟨(R u79 Z805 79),Z3868,(R u79 Z805 79),(R u79 Z805 79)⟩,(R u85 Z1487 85),(R u120 Z2054 120)⟩,⟨⟨(R u106 Z503 106),(R u57 Z2925 57),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u84 Z970 84),Z4056,(R u84 Z970 84),(R u84 Z970 84)⟩,(R Z1574 u15 15),Z2256⟩,⟨⟨Z566,(R u120 Z3299 120),Z566,Z566⟩,⟨(R u85 Z1169 85),Z4134,(R u85 Z1169 85),(R u85 Z1169 85)⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2370⟩⟩,⟨⟨⟨(R u84 Z177 84),Z2482,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u79 Z762 79),Z3608,(R u79 Z762 79),(R u79 Z762 79)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z2829 u39 39) u53 53) u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u79 Z809 79),Z3924,(R u79 Z809 79),(R u79 Z809 79)⟩,(R u62 Z1510 62),(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u15 15),(R u62 (R u54 Z3166 54) 62),(R (R (R Z534 u3 3) u9 9) u15 15),(R (R (R Z534 u3 3) u9 9) u15 15)⟩,⟨(R u84 (R Z1038 u82 82) 84),Z4070,(R u84 (R Z1038 u82 82) 84),(R u84 (R Z1038 u82 82) 84)⟩,Z1584,Z2267⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z3328,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R u120 Z1217 120),Z1657,(R (R (R Z2404 u15 15) u39 39) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R u79 Z2415 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z615,Z3500,Z615,Z615⟩,(R u57 (R u26 Z1239 26) 57),Z1799⟩,⟨⟨Z185,Z2487,Z185,Z185⟩,⟨Z788,Z3755,Z788,Z788⟩,(R (R Z1391 u89 89) u123 123),(R u101 Z1988 101)⟩,⟨⟨(R u26 Z471 26),(R u120 Z2890 120),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z819,Z3949,Z819,Z819⟩,Z1529,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z548,(R (R (R Z3234 u59 59) u64 64) u191 191),Z548,Z548⟩,⟨(R u85 Z1110 85),(R u33 Z4089 33),(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u79 Z1596 79),(R u62 Z2345 62)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u79 Z2424 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u79 Z648 79),Z3517,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1341,Z1811⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z2620 u35 35) u49 49) u59 59) u179 179),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z796,Z3825,Z796,Z796⟩,(R u84 Z1437 84),(R u120 Z2045 120)⟩,⟨⟨Z496,(R u120 (R Z2908 u118 118) 120),Z496,Z496⟩,⟨Z954,Z4050,Z954,Z954⟩,Z1558,(R u106 Z2251 106)⟩,⟨⟨(R u79 Z557 79),(R Z3261 u125 125),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u21 Z1140 21),Z4124,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u106 Z2362 106)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z720,Z3524,Z720,Z720⟩,Z1358,(R (R (R (R Z1843 u35 35) u44 44) u52 52) u164 164)⟩,⟨⟨Z386,(R u120 (R u84 Z2692 84) 120),Z386,Z386⟩,⟨(R u79 Z806 79),(R u33 Z3904 33),(R u79 Z806 79),(R u79 Z806 79)⟩,(R u26 Z1501 26),Z2055⟩,⟨⟨(R Z506 u90 90),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u84 Z971 84),Z4058,(R u84 Z971 84),(R u84 Z971 84)⟩,(R Z1579 u15 15),(R u106 Z2260 106)⟩,⟨⟨Z567,Z3300,Z567,Z567⟩,⟨Z1182,Z4140,Z1182,Z1182⟩,Z1653,(R u106 Z2373 106)⟩⟩,⟨⟨⟨Z178,Z2483,Z178,Z178⟩,⟨(R u79 Z772 79),Z3610,(R u79 Z772 79),(R u79 Z772 79)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z1932 101)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z2830 u39 39) u53 53) u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u79 Z810 79),(R u33 Z3926 33),(R u79 Z810 79),(R u79 Z810 79)⟩,(R u26 Z1512 26),(R (R (R (R Z2195 u35 35) u44 44) u59 59) u171 171)⟩,⟨⟨(R u79 Z543 79),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u84 Z1040 84),Z4072,(R u84 Z1040 84),(R u84 Z1040 84)⟩,(R u79 Z1585 79),(R u101 Z2311 101)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z3357,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R u120 (R u84 Z1221 84) 120),Z1658,(R (R (R Z2408 u15 15) u39 39) u45 45)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2445976 ok2445976)
