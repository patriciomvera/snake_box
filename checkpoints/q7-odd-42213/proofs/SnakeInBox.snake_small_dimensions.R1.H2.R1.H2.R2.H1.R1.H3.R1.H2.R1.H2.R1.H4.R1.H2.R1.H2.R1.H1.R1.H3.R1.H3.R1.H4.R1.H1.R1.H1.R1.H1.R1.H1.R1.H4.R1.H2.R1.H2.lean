import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2569911 : Store4 := (node (node (node (node (node (lf 155655) (lf 53332690034719) (lf 155655) (lf 155655)) (node (lf 120407194837147) (lf 17249059040) (lf 120407194837147) (lf 120407194837147)) (node (lf 106114751783081) (lf 3408215) (lf 106114751783081) (lf 106114751783081)) (node (lf 140200551768223) (lf 819235) (lf 140200551768223) (lf 140200551768223))) (node (node (lf 7305658333200028598407) (lf 1585320401457250336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106113677910173) (lf 3408153) (lf 106113677910173) (lf 106113677910173)) (node (lf 1396146124410372118) (lf 3359091) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 47834057990151) (lf 12214796342) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 96217938927759) (lf 1007723) (lf 96217938927759) (lf 96217938927759)) (node (lf 88859811084653856798556166) (lf 3326251) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68723839311925) (lf 3539325) (lf 68723839311925) (lf 68723839311925)) (node (lf 1695823) (lf 1638500) (lf 1695823) (lf 1695823))) (node (node (lf 30238247673863) (lf 1666398938913718322) (lf 30238247673863) (lf 30238247673863)) (node (lf 7315234853) (lf 3350935) (lf 7315234853) (lf 7315234853)) (node (lf 34638307647519) (lf 86871887822876) (lf 34638307647519) (lf 34638307647519)) (node (lf 1540282755446358038) (lf 983147) (lf 1540282755446358038) (lf 1540282755446358038)))) (node (node (node (lf 1597587) (lf 69825498701903) (lf 1597587) (lf 1597587)) (node (lf 846764701413228684) (lf 3195139) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106114751766673) (lf 3318163) (lf 106114751766673) (lf 106114751766673)) (node (lf 1441187618913386528) (lf 11275108392) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 9740061023700435124228) (lf 61029808136231) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 303139) (lf 3244315) (lf 303139) (lf 303139)) (node (lf 104465954168982) (lf 3408249) (lf 104465954168982) (lf 104465954168982)) (node (lf 127007083520135) (lf 12885721152) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 7674638256168252850312) (lf 8389500973) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 127005875314855) (lf 3506485) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115557187741) (lf 3539327) (lf 106115557187741) (lf 106115557187741)) (node (lf 8781650092566125265038) (lf 14362173526) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 47832446984199) (lf 8389615675) (lf 47832446984199) (lf 47832446984199)) (node (lf 15906349229) (lf 3506497) (lf 15906349229) (lf 15906349229)) (node (lf 96111964126363120197550110) (lf 117658213859356) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843401) (lf 17046683768) (lf 1843401) (lf 1843401)))) (node (node (node (lf 2483101701) (lf 52232909938719) (lf 2483101701) (lf 2483101701)) (node (lf 53328528793625) (lf 3326211) (lf 53328528793625) (lf 53328528793625)) (node (lf 3959873587) (lf 3490145) (lf 3959873587) (lf 3959873587)) (node (lf 9445602264933595480224) (lf 983092) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 110510650499205) (lf 843877) (lf 110510650499205) (lf 110510650499205)) (node (lf 1368227) (lf 3326245) (lf 1368227) (lf 1368227)) (node (lf 4228358203) (lf 3539321) (lf 4228358203) (lf 4228358203)) (node (lf 1925325) (lf 1638467) (lf 1925325) (lf 1925325))) (node (node (lf 29138736029715) (lf 8523735087) (lf 29138736029715) (lf 29138736029715)) (node (lf 828755251310133384) (lf 3424567) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 35738356244535) (lf 13422952464) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510223377) (lf 15033262176) (lf 6510223377) (lf 6510223377))) (node (node (lf 10330320810210796666888) (lf 1711436586065559612) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7449485359) (lf 3293511) (lf 7449485359) (lf 7449485359)) (node (lf 106115691372719) (lf 100066161770526) (lf 106115691372719) (lf 106115691372719)) (lf 6376087635))) (node (node (node (lf 4764803079) (lf 53332690051105) (lf 4764803079) (lf 4764803079)) (node (lf 53328528744465) (lf 3547567) (lf 53328528744465) (lf 53328528744465)) (node (lf 1387141674136010772) (lf 3285391) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 680003) (lf 117659958689846) (lf 680003) (lf 680003))) (node (node (lf 112709673787525) (lf 991273) (lf 112709673787525) (lf 112709673787525)) (node (lf 88255274378863047984037892) (lf 3195179) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723839311931) (lf 3391869) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241787981) (lf 15435874371) (lf 6241787981) (lf 6241787981))) (node (node (lf 30238247673875) (lf 1657385143260282928) (lf 30238247673875) (lf 30238247673875)) (node (lf 1417261) (lf 3211583) (lf 1417261) (lf 1417261)) (node (lf 69823350956087) (lf 100065759117336) (lf 69823350956087) (lf 69823350956087)) (node (lf 5839151123) (lf 1015908) (lf 5839151123) (lf 5839151123))) (node (node (lf 1261025489527668744) (lf 1720444884832075838) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 8781505959783715618958) (lf 3293515) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 105015911309471) (lf 126454441230366) (lf 105015911309471) (lf 105015911309471)) (lf 68725987057693)))) (node (node (node (node (lf 9518817198302440767492) (lf 53332690001999) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 846764701413228684) (lf 17248813248) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 97318524493969) (lf 3424599) (lf 97318524493969) (lf 97318524493969)) (node (lf 1581121) (lf 1335396) (lf 1581121) (lf 1581121))) (node (node (lf 1122313) (lf 1585320401323032608) (lf 1122313) (lf 1122313)) (node (lf 106113677910161) (lf 3424537) (lf 106113677910161) (lf 106113677910161)) (node (lf 1396149973036613654) (lf 3391859) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 56630687883271) (lf 139650191573046) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 113810124972175) (lf 1941739) (lf 113810124972175) (lf 113810124972175)) (node (lf 100617059377319) (lf 3375413) (lf 100617059377319) (lf 100617059377319)) (node (lf 68723839311917) (lf 3359103) (lf 68723839311917) (lf 68723839311917)) (node (lf 5436465223) (lf 1638507) (lf 5436465223) (lf 5436465223))) (node (node (lf 47830433718279) (lf 3080313) (lf 47830433718279) (lf 47830433718279)) (node (lf 7315365933) (lf 3375425) (lf 7315365933) (lf 7315365933)) (node (lf 69823216672815) (lf 100066027552796) (lf 69823216672815) (lf 69823216672815)) (node (lf 1540278906820018198) (lf 1925240) (lf 1540278906820018198) (lf 1540278906820018198)))) (node (node (node (lf 873787397950718084) (lf 53332689936415) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 103364831715468) (lf 3227907) (lf 103364831715468) (lf 103364831715468)) (node (lf 106114751733905) (lf 3375457) (lf 106114751733905) (lf 106114751733905)) (node (lf 141300197744817) (lf 11275272232) (lf 141300197744817) (lf 141300197744817))) (node (node (lf 110510650499207) (lf 15973802182) (lf 110510650499207) (lf 110510650499207)) (node (lf 319523) (lf 3178789) (lf 319523) (lf 319523)) (node (lf 101167352037526) (lf 3424633) (lf 101167352037526) (lf 101167352037526)) (node (lf 14027399367) (lf 126456722931776) (lf 14027399367) (lf 14027399367))) (node (node (lf 7674638256168252833928) (lf 130307833036972) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 127005875298439) (lf 3522869) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115557073053) (lf 85771570872336) (lf 106115557073053) (lf 106115557073053)) (node (lf 1712209) (lf 14362280022) (lf 1712209) (lf 1712209))) (node (node (lf 100615985488019) (lf 8523833403) (lf 100615985488019) (lf 100615985488019)) (node (lf 15906218125) (lf 3522881) (lf 15906218125) (lf 15906218125)) (node (lf 96114251527134608856825886) (lf 126454307012636) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1646745))) (node (node (node (lf 2483200005) (lf 140202699612319) (lf 2483200005) (lf 2483200005)) (node (lf 53330676293663) (lf 3350935) (lf 53330676293663) (lf 53330676293663)) (node (lf 1387141674136125476) (lf 3514795) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 9445602264933327044768) (lf 105565330604086) (lf 9445602264933327044768) (lf 9445602264933327044768))) (node (node (lf 110512261111941) (lf 991335) (lf 110512261111941) (lf 110512261111941)) (node (lf 1351717) (lf 3211559) (lf 1351717) (lf 1351717)) (node (lf 94905178124558541550665754) (lf 3187075) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925327) (lf 14362001475) (lf 1925327) (lf 1925327))) (node (node (lf 29139004497941) (lf 140203773452495) (lf 29139004497941) (lf 29139004497941)) (node (lf 828759099802173576) (lf 3506487) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 69823350956091) (lf 117657408552976) (lf 69823350956091) (lf 69823350956091)) (node (lf 114912858284177) (lf 15033368672) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 1261025489527685140) (lf 1711436585126035516) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4228243495) (lf 3342663) (lf 4228243495) (lf 4228243495)) (node (lf 106115691372703) (lf 105563719991326) (lf 106115691372703) (lf 106115691372703)) (lf 14899962010))) (node (node (node (lf 2617434119) (lf 53332555735073) (lf 2617434119) (lf 2617434119)) (node (lf 53330676293657) (lf 3383707) (lf 53330676293657) (lf 53330676293657)) (node (lf 1499191) (lf 3375473) (lf 1499191) (lf 1499191)) (node (lf 811075) (lf 123157516910646) (lf 811075) (lf 811075))) (node (node (lf 112710479126669) (lf 893035) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119098552453) (lf 3244331) (lf 95119098552453) (lf 95119098552453)) (node (lf 68723570860085) (lf 3416479) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315529805) (lf 983107) (lf 7315529805) (lf 7315529805))) (node (node (lf 47830433718291) (lf 1007699) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288703013) (lf 3244351) (lf 3288703013) (lf 3288703013)) (node (lf 69823350956079) (lf 10201096216) (lf 69823350956079) (lf 69823350956079)) (node (lf 12470404365078690807826) (lf 17046683748) (lf 12470404365078690807826) (lf 12470404365078690807826))) (node (node (lf 10404368998033204142098) (lf 1720444884831944766) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1450033) (lf 3342667) (lf 1450033) (lf 1450033)) (node (lf 140200551866527) (lf 10604183582) (lf 140200551866527) (lf 140200551866527)) (lf 1826911)))) (node (node (node (node (lf 1597573) (lf 69825498701911) (lf 1597573) (lf 1597573)) (node (lf 87971467575436) (lf 3162371) (lf 87971467575436) (lf 87971467575436)) (node (lf 106114751783057) (lf 3490135) (lf 106114751783057) (lf 106114751783057)) (node (lf 1441187619047702576) (lf 983075) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 13745036271623) (lf 106993846205060452603936802) (lf 13745036271623) (lf 13745036271623)) (node (lf 106113677893777) (lf 3490073) (lf 106113677893777) (lf 106113677893777)) (node (lf 855785096552431766) (lf 3252619) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12027736546106338197510) (lf 13423345728) (lf 12027736546106338197510) (lf 12027736546106338197510))) (node (node (lf 6493974569610265067656) (lf 8389501029) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 127005338443943) (lf 3391797) (lf 127005338443943) (lf 127005338443943)) (node (lf 68723570810925) (lf 3383707) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449747535) (lf 1638520) (lf 7449747535) (lf 7449747535))) (node (node (lf 47832447000599) (lf 8523849851) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992677) (lf 3408193) (lf 12684992677) (lf 12684992677)) (node (lf 69823216672799) (lf 105563585773596) (lf 69823216672799) (lf 69823216672799)) (node (lf 1540282755446259734) (lf 17046683755) (lf 1540282755446259734) (lf 1540282755446259734)))) (node (node (node (lf 1089541) (lf 69825498701855) (lf 1089541) (lf 1089541)) (node (lf 1318945) (lf 3252619) (lf 1318945) (lf 1318945)) (node (lf 3691421747) (lf 3408225) (lf 3691421747) (lf 3691421747)) (node (lf 7121298999747529801888) (lf 819252) (lf 7121298999747529801888) (lf 7121298999747529801888))) (node (node (lf 110512261111943) (lf 130857387475110) (lf 110512261111943) (lf 110512261111943)) (node (lf 811043) (lf 3227941) (lf 811043) (lf 811043)) (node (lf 104465886920854) (lf 3449251) (lf 104465886920854) (lf 104465886920854)) (node (lf 114362699792520) (lf 12885778496) (lf 114362699792520) (lf 114362699792520))) (node (node (lf 10403111059) (lf 1957999) (lf 10403111059) (lf 10403111059)) (node (lf 828759099802173604) (lf 3359031) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 105565801365676) (lf 100065222246416) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510223439) (lf 15033204832) (lf 6510223439) (lf 6510223439))) (node (node (lf 100615985488007) (lf 1711436586065690716) (lf 100615985488007) (lf 100615985488007)) (node (lf 3288719399) (lf 3547567) (lf 3288719399) (lf 3288719399)) (node (lf 106115691405495) (lf 10469965852) (lf 106115691405495) (lf 106115691405495)) (lf 123159665246360))) (node (node (node (lf 1105927) (lf 140202699514015) (lf 1105927) (lf 1105927)) (node (lf 18143888220177) (lf 3449251) (lf 18143888220177) (lf 18143888220177)) (node (lf 1387141674136125460) (lf 3539297) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 9445602263833815416992) (lf 12214362166) (lf 9445602263833815416992) (lf 9445602263833815416992))) (node (node (lf 110512261177481) (lf 991333) (lf 110512261177481) (lf 110512261177481)) (node (lf 55528894341157) (lf 3227943) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685107355) (lf 3219847) (lf 12685107355) (lf 12685107355)) (node (lf 1925339) (lf 819267) (lf 1925339) (lf 1925339))) (node (node (lf 29138736029701) (lf 140203773452463) (lf 29138736029701) (lf 29138736029701)) (node (lf 10994736881380318609442) (lf 3522871) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 35738356211759) (lf 126453501706256) (lf 35738356211759) (lf 35738356211759)) (node (lf 114912724066449) (lf 1925220) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 1261021641035644936) (lf 2089087) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 7449468967) (lf 3244363) (lf 7449468967) (lf 7449468967)) (node (lf 140200686117047) (lf 13423067166) (lf 140200686117047) (lf 140200686117047)) (lf 68725987057755))) (node (node (node (lf 4764917767) (lf 1585320401457348688) (lf 4764917767) (lf 4764917767)) (node (lf 53330676293649) (lf 3178761) (lf 53330676293649) (lf 53330676293649)) (node (lf 1396149973036711974) (lf 3408241) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1630279) (lf 126456051843126) (lf 1630279) (lf 1630279))) (node (node (lf 112710479093893) (lf 909419) (lf 112710479093893) (lf 112710479093893)) (node (lf 94569074278532) (lf 3260715) (lf 94569074278532) (lf 94569074278532)) (node (lf 35738221977645) (lf 3441021) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906480269) (lf 1597560) (lf 15906480269) (lf 15906480269))) (node (node (lf 30238650343447) (lf 1007667) (lf 30238650343447) (lf 30238650343447)) (node (lf 7315267629) (lf 3277119) (lf 7315267629) (lf 7315267629)) (node (lf 69823216705591) (lf 10201366552) (lf 69823216705591) (lf 69823216705591)) (node (lf 1761367) (lf 15435915366) (lf 1761367) (lf 1761367))) (node (node (lf 87421711769747) (lf 140754602934462) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362477615) (lf 3162451) (lf 4362477615) (lf 4362477615)) (node (lf 105015642808479) (lf 139648580960286) (lf 105015642808479) (lf 105015642808479)) (lf 53332690034775)))) (node (node (node (node (lf 1597575) (lf 53332690001951) (lf 1597575) (lf 1597575)) (node (lf 103364831715482) (lf 3187075) (lf 103364831715482) (lf 103364831715482)) (node (lf 106114751766697) (lf 3539287) (lf 106114751766697) (lf 106114751766697)) (node (lf 1441187619047702560) (lf 1335416) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 13745036271621) (lf 1892455) (lf 13745036271621) (lf 13745036271621)) (node (lf 123708011454621) (lf 3522841) (lf 123708011454621) (lf 123708011454621)) (node (lf 104465954168998) (lf 3375481) (lf 104465954168998) (lf 104465954168998)) (node (lf 127007486189767) (lf 117660629778496) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 7674566190327676371080) (lf 8389501005) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 100616656707719) (lf 3424565) (lf 100616656707719) (lf 100616656707719)) (node (lf 68723570810909) (lf 3441023) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449731143) (lf 14362116182) (lf 7449731143) (lf 7449731143))) (node (node (lf 47832447049751) (lf 8389615707) (lf 47832447049751) (lf 47832447049751)) (node (lf 11611185293) (lf 3440961) (lf 11611185293) (lf 11611185293)) (node (lf 69823216607263) (lf 13423050780) (lf 69823216607263) (lf 69823216607263)) (node (lf 1761481) (lf 1015928) (lf 1761481) (lf 1761481)))) (node (node (node (lf 1409359877) (lf 69825364451415) (lf 1409359877) (lf 1409359877)) (node (lf 35736342749209) (lf 3293443) (lf 35736342749209) (lf 35736342749209)) (node (lf 3959857203) (lf 3440993) (lf 3959857203) (lf 3959857203)) (node (lf 9445602264933595545760) (lf 876596) (lf 9445602264933595545760) (lf 9445602264933595545760))) (node (node (lf 92918464454789) (lf 15503769766) (lf 92918464454789) (lf 92918464454789)) (node (lf 1351843) (lf 3309861) (lf 1351843) (lf 1351843)) (node (lf 106115288719529) (lf 3506553) (lf 106115288719529) (lf 106115288719529)) (node (lf 12175328519692063703106) (lf 12885884992) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 10335994003) (lf 8523735119) (lf 10335994003) (lf 10335994003)) (node (lf 792726454291169416) (lf 3408183) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1564735) (lf 105562780467216) (lf 1564735) (lf 1564735)) (node (lf 6510223437) (lf 126458870415456) (lf 6510223437) (lf 6510223437))) (node (node (lf 118209782210711) (lf 1711436586065690684) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228259887) (lf 3227975) (lf 4228259887) (lf 4228259887)) (node (lf 106115691405471) (lf 139648446742556) (lf 106115691405471) (lf 106115691405471)) (lf 6241869907))) (node (node (node (lf 2617319431) (lf 1843297) (lf 2617319431) (lf 2617319431)) (node (lf 35736342732825) (lf 3514795) (lf 35736342732825) (lf 35736342732825)) (node (lf 1387137825643986964) (lf 3162467) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 581699) (lf 13423263798) (lf 581699) (lf 581699))) (node (node (lf 86321394720901) (lf 827433) (lf 86321394720901) (lf 86321394720901)) (node (lf 55528894275589) (lf 3309863) (lf 55528894275589) (lf 55528894275589)) (node (lf 1548349) (lf 3375485) (lf 1548349) (lf 1548349)) (node (lf 1053962173398220994) (lf 1597540) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 1237015) (lf 663601) (lf 1237015) (lf 1237015)) (node (lf 1053944579064430754) (lf 3522875) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 35738356211743) (lf 9664659472) (lf 35738356211743) (lf 35738356211743)) (node (lf 6107619411) (lf 983140) (lf 6107619411) (lf 6107619411))) (node (node (lf 1261025489527685128) (lf 1720444884832075870) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 7449600047) (lf 3260747) (lf 7449600047) (lf 7449600047)) (node (lf 106115691307167) (lf 117658348077086) (lf 106115691307167) (lf 106115691307167)) (lf 68725987057741))) (node (node (node (lf 4765048839) (lf 1585320401457348640) (lf 4765048839) (lf 4765048839)) (node (lf 88521357631633) (lf 3375385) (lf 88521357631633) (lf 88521357631633)) (node (lf 1396149973036711958) (lf 3539313) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 56630687948871) (lf 12214689846) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 87420906365063) (lf 876643) (lf 87420906365063) (lf 87420906365063)) (node (lf 1368103) (lf 3309867) (lf 1368103) (lf 1368103)) (node (lf 35738221977629) (lf 3506557) (lf 35738221977629) (lf 35738221977629)) (node (lf 129756332400780) (lf 14362935382) (lf 129756332400780) (lf 129756332400780))) (node (node (lf 47830836387863) (lf 679987) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009381) (lf 3309887) (lf 4094009381) (lf 4094009381)) (node (lf 69823216705567) (lf 10201530392) (lf 69823216705567) (lf 69823216705567)) (node (lf 1540282755446358086) (lf 15436021862) (lf 1540282755446358086) (lf 1540282755446358086))) (node (node (lf 102815008792731) (lf 140203706269886) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362477585) (lf 3359063) (lf 4362477585) (lf 4362477585)) (node (lf 140200551833759) (lf 12215148598) (lf 140200551833759) (lf 140200551833759)) (lf 69825498701915)))))
set_option maxRecDepth 65536 in
private def p2569911 : Prog := (q (q (q (q (q (q (q (q (w 0xa8e151832d061d 0x594187c26504f5 0x394073808287d7 0x39612d827a8107) (w 0xa7c14d82ff03c9 0x792073c20700ee 0xd1417f43ed840e 0xfc61a282cc87df)) (q (w 0x434039811f053e 0xfae10683ea87e7 0xc341fac33b0671 0xfe610f826d07ef) (w 0xb4c13d825d023d 0xc1414a8297068e 0x97c0f042958606 0xc0e086811e852f))) (q (q (w 0x4521a1c3450685 0x17c1f643fb80a6 0x5bc0bb80d687db 0x5de19d82e482df) (w 0x982172c3450615 0xb1a190c29b0642 0xb9417f42c7865a 0xbfe189831085cb)) (q (w 0x9da174c22105d2 0x43408b431184b6 0xafc18482f8868b 0xb0215fc0d5035e) (w 0xca2160c0d50526 0x98c1fec2c50676 0xcec1624345868a 0xe1c1de800a87ff)))) (q (q (q (w 0xb2618982c8877b 0xcaa1aec23506b9 0xdfa173c2e7065a 0x4821bfc0b10256) (w 0xcf214dc29b059a 0xcb419e42c7858e 0x5de0bb8338859b 0xb461a3832d05a1)) (q (w 0x44a196c3f704e1 0x8140ef4339821a 0x476086811c867b 0xc12148c2930521) (w 0xc1616982938626 0x88a1a3c26504e1 0xcb410f440187ee 0x100e172821e865b))) (q (q (w 0x5040c4817704dd 0x794182812082ef 0x39a182c065021a 0xfd415040e780be) (w 0xa9e14c82a6880b 0x6540c9814b02dd 0x74411044078142 0xa3414580028813)) (q (w 0xa3614c82d48517 0xb2a03fc07f0111 0xaec06a40898532 0xaee12d826c8533) (w 0x7ca165c2f5035d 0xa82040c2130102 0xa0f9c2c50676 0x792109c287050a))))) (q (q (q (q (w 0x244073428580ae 0xa1e086812081cf 0x452043c07d010d 0x882162c2a50592) (w 0x13a164c1e505ca 0x914136404f80fa 0x9240a2826e80fb 0x4d609a814c8493)) (q (w 0x5260a4814b01ad 0x52e0c9819502e2 0x8ba0a6c24504dd 0xb341954195833a) (w 0xc9a16ac271059b 0x5d409342f587de 0xa46148800282eb 0xbaa024c03f0091))) (q (q (w 0x10c0e442eb85da 0x35c0bd827c8087 0x726121824a82f7 0x302057c0af0179) (w 0x6640ed40ab8156 0x3060cb81a4817b 0x2e20d2c23f0449 0xa3c00140a98152)) (q (w 0xe14480028173 0x3520edc2b901a9 0xb5c09940d5857a 0x89617b81ae8267) (w 0x6ba121c2f9035d 0xbf405e41af85f6 0x69618b81a4817b 0x92e19d832304c1)))) (q (q (q (w 0x4ca130c3130549 0xccc05e413385da 0x69619981a4817b 0x76a001c3350005) (w 0xc9415641db866a 0xa3e19282b48513 0x352152c32505dd 0xc6411240d58632)) (q (w 0xab618482f0844b 0x90a05cc3090171 0xb8415842438612 0x2e1db800a8563) (w 0x6da004c009036d 0x1c0db4005800a 0x2b605681a4800f 0xef2005c3830015))) (q (q (w 0xf8c00280070012 0xd24146811e834b 0xad611a838c836f 0xf0215cc23507b5) (w 0x8d41ec42bd846a 0xb86173826285af 0x426084810501ad 0x6ba145c0590515)) (q (w 0x87a173c1cd039e 0x8dc1eb42018402 0x27c1b242ed8472 0xc402542ef869e) (w 0xac0244031806e 0xbc60e782228093 0xa2a0afc15f04f5 0x17408f428b80c2)))))) (q (q (q (q (q (w 0xbe6132814c85ef 0x4c40b580d505b9 0xbee120826c81ab 0xef2138c26904e1) (w 0x9e2018c0310092 0x48a024c0ef01e2 0xbea076c0ef01da 0xa9c19840ef8476)) (q (w 0x90411e827681e3 0x8840e282768247 0x54c0c341c58412 0x24003800a82a7) (w 0xa0c13e42fb800a 0x54e09c815285fb 0xc2184c34304f5 0x79c1e24031813e))) (q (q (w 0xb4616883ea8627 0xc5e17183f1023d 0x88218cc26504ed 0x504137420b8416) (w 0xc9612d81e08647 0xb9610f82e503c1 0xb92195c2350711 0x9ca196c32d04b6)) (q (w 0x75c17243338802 0x78a19ac1f503fa 0xbd4131433b80ca 0xbd60cc81970676) (w 0xc9a1a4c2350769 0xe2608f826307e2 0x7ac1d9833b06b5 0xc9c1f783b103ce)))) (q (q (q (w 0xe541318199032e 0x69c115438d8776 0x7ac1d8422b84a6 0xa2614480a8872b) (w 0x61a17bc10d05ed 0x59417b4317862e 0xec6086811485ef 0xe221d9c0990811)) (q (w 0xb840c4438984ba 0x72607581c885c3 0x1940868159023d 0x12e01d804a82b3) (w 0x4821dac207043d 0x58c15f43b7852e 0x74c02143c182ba 0x19414b811e8087))) (q (q (w 0x9ca1ecc3ef07e2 0xffc0a2811301c2 0x3c403c43db87ea 0xc4618881e080f3) (w 0xfae132820504ed 0xe061c282350701 0x2b21adc39506b5 0x6f40e440ad8336)) (q (w 0x6f617a835a8337 0x7261c5803506ad 0xbd61c5802d0779 0xeda05bc0b7022d) (w 0x1d208bc3f107de 0xf5417d435b80ca 0xe1602d81e085f7 0x7be0f781f10439))))) (q (q (q (q (w 0x7820f8c2d504c5 0x302108c05f0422 0x23c03b42d585e6 0x6e410f408f80be) (w 0xe0410941b98442 0xe1c080028427 0x2e2148c3810521 0xe0416040b98702)) (q (w 0xa661c082988583 0xafa0edc38103b5 0xe0406a42bf8702 0xa2e1c0828a81ab) (w 0x2aa179c3810781 0xa721c0c0b9056e 0xaba014c0290426 0x6ba05cc0a90172))) (q (q (w 0x3a404542138522 0x4c05c40e981d6 0x47a05cc113022a 0x302075c10d00ca) (w 0x45a14ec2cb054a 0x1940f242a580ca 0xb5614882d4855f 0xa16096819d0509)) (q (w 0x6d41f1823505f5 0xcea0d8c1b10366 0x4b20d9c12104be 0x9ba096c14f00ae) (w 0xa5c0db41b584ca 0x81415741b7852a 0xa56087811284bf 0xb9a027c06b009d)))) (q (q (q (w 0x1ae10f822103ea 0x16e02d80630521 0x87e134813b04dd 0x19400c80170365) (w 0x2ac0ed82b28367 0xbee16c816a855f 0xcee09c826904dd 0xc821cac0cb045d)) (q (w 0x57a11fc241047e 0xfc010415f84d6 0x9ac098827a8043 0xa5609d82948643) (w 0x5ba06bc1b101ad 0x6c4203416f8362 0x5260d88148876f 0x5ea0a5c1b10295))) (q (q (w 0x6c4002417b8362 0x4260d88108800b 0x22003c1b1000d 0x1b409240098362) (w 0x28c050834a8363 0x97408942ef85de 0x11602080448227 0x35a1a5c02500ed)) (q (w 0x35a0bcc17d02f2 0x3cc05540d782da 0x35e0b880d682db 0x6120b8c25104f1) (w 0x24417240498092 0x3d413c417d840e 0x23e153808e81eb 0x8b2024c15b0091))))))) (q (q (q (q (q (q (w 0x3cc06a415b849a 0x88a06ac0eb0242 0x84a0c2c09903a2 0x56a0cfc1a3033e) (w 0x9c02d415b833a 0x68e11c832a804f 0x8b2109c2350799 0x2fc0ad4251834e)) (q (w 0x4a60bc812884f3 0x6220bcc03b037d 0x84204ec09d05d2 0x65c16a421183ae) (w 0xa760cb829c85ab 0x5f20cfc197033d 0x94c021417d80be 0x25c0394043842a))) (q (q (w 0xa6e14d829e842b 0xcf2012c02506ad 0x1ca0cac3ef032a 0xe0a078c26301e2) (w 0x7a41e242e5846a 0xac01042e987a6 0x8606581a900da 0x17c11082a300e5)) (q (w 0x7a41e9406d840e 0x2c6058812a8197 0x65e0cb81990679 0x22a058c0b10251) (w 0x4b40c34129806e 0x4b609f8097042a 0x53c12682850459 0x65412d80e504ee)))) (q (q (q (w 0x3961a183ef040a 0xc4209fc10f0229 0xfbc1a181e502b6 0x61e0ec838082b7) (w 0xacc0ec823f03b5 0x37c09880ab0702 0xec407980110366 0xfbc075812106b6)) (q (w 0xc9c14682a70112 0x4341a282630662 0x46032811b071a 0x97c08b82790621) (w 0x7840b181868157 0xe341f783d9022e 0x2aa06fc0650236 0x81403283ef0686))) (q (q (w 0x4c600f81e48157 0x7b2034c0690242 0x4c406f4187842e 0x37e1f78065022e) (w 0x45e10781d703c1 0xec201fc03f008d 0x1ca023c07303e6 0xa5c08a4131858a)) (q (w 0xa8414f83ff07de 0x24c1da419580e6 0x78400e829c8127 0x144148401d83be) (w 0xab415b419980aa 0x4b6029812c83af 0xc9a0ecc1d90709 0x57413d41df8612))))) (q (q (q (q (w 0x79c1e141e184d6 0xc8c1d641f38792 0x79c1e44215871e 0x59e0b38170845b) (w 0x3e03b800f00e5 0x5c60538149031d 0xc5a11fc2e5070d 0x2a126c10d0282)) (q (w 0x44a005c3bd046a 0x2d61248145016a 0x78a13cc25d03e1 0x14400141e384b6) (w 0xae015803e8007 0x9b201fc1f70445 0x2241f7834103c6 0xa6c03b42238586))) (q (q (w 0x38c06e82e0850b 0xa5e15c83e881c7 0x21604281350115 0x98a045c1b7061d) (w 0xacc0b6407980f2 0x77a09ac121023e 0x59402e82630712 0xf40df4165841a)) (q (w 0xafc0a18168807b 0x9ec18c80f70642 0x50e12182df04ca 0x414084814900fd) (w 0xe02a800280ff 0x6fa015c1d50055 0x6a41ca40398072 0x3040eb816c820b)))) (q (q (q (w 0x47c0b681208183 0xc3c07b83188213 0x30600f80c081ef 0x1b203fc0a500fd) (w 0x48c0a1406d8122 0x66c0748084814b 0x3a611d8214810b 0xce2002c0050015)) (q (w 0x2240a281b501c2 0x47e19483f50662 0xaa0a1c14707f5 0x47c131402b8076) (w 0x47e11483108077 0x7f40d782e7007d 0x3da01fc06b0406 0x78c0a6406b840a))) (q (q (w 0x4e4088831682db 0x4e615a83908223 0x9b20cdc00f033d 0x67e0fb821d0376) (w 0xfb402f81d90335 0xf1a0cdc2070122 0x1fc02241a9846a 0x26c17040458292)) (q (w 0x6de16882f680ff 0x50c0a381f904f1 0x640cd82d48377 0xfb411081b90386) (w 0xc9c1f78207066a 0x3c03b832f05fe 0x66e0488331054e 0x6ee13183fd0375)))))) (q (q (q (q (q (w 0x4620dfc26503e1 0x3860a281b501c2 0x4660ed82d902d1 0x2e608a80510171) (w 0x2a0b4c40303c9 0xfe20dac129010e 0xfa0e1c26703fa 0x5cc0d841d78522)) (q (w 0x4460a881108363 0x10a04ec0ff0139 0x1c0024043834e 0x93c17940058012) (w 0x261458302800f 0xec207fc1570499 0xaba0a8c26f058e 0xa7c1f8812101e6))) (q (q (w 0x402883f300e6 0x51c0a84001821a 0x68c1c5407380a6 0x98c02f819a82af) (w 0x98c19383ef03b2 0xc3c17980a48337 0x66e103819a814b 0x4ec08782f90171)) (q (w 0x44a05cc2650492 0x38c0c4832301b6 0x19c07f40db827a 0x1d6145807480cf) (w 0x9ba071c1c5057d 0x47c06f40ff84ba 0x81403282a504be 0x43e02a834307de)))) (q (q (q (w 0x98417f800f03ad 0x91c15d817c801f 0x81c0dc83f703ee 0x47e0e980048227) (w 0x7d406e815301c5 0x26c02482e103ee 0x9940a083470646 0xc9c1a1833105d6)) (q (w 0x126131832f05fe 0xc0a06ec20d02bd 0x47200dc11d0036 0x58c1f8834301ea) (w 0x51c0fc827281c7 0x346068815681eb 0x25e1b6809706bd 0xaa074c24101d1))) (q (q (w 0x27c0da402b813e 0x4f60fa81c2823b 0x272022c0a30089 0x244089409d83a2) (w 0x41e08381568147 0x55a05dc0bb02ad 0x42c0ab41018202 0x44e09781568217)) (q (w 0x55a081c10302ad 0xbc0ab4035806a 0xb60168156805f 0x55a061c0c302ad) (w 0x3240ab40c5818a 0xce01981568193 0x55a063c0c702ad 0x34c0ab40cd819a))))) (q (q (q (q (w 0x33e067815681a7 0x292000c0590001 0x7d410040598246 0x48e064822e814b) (w 0x5cc06481130249 0x6340618148825f 0x1bc0b9837f024a 0x122061c11b0226)) (q (w 0x462024c263059a 0x2ec06b412581c2 0x2ee08980d1024e 0xdb404b8053008d) (w 0x9fa04bc14106be 0x5d20a9c18104aa 0x4aa0abc0c90226 0x56e064815b00ae))) (q (q (w 0x2ba0afc0130151 0x34c06881070176 0x76c17d40af8192 0x91405a821f0177) (w 0x34609d813e816b 0x33a069c1cd0415 0x9c03c40cf8216 0x4040b8402781e2)) (q (w 0x2a03cc0a70326 0x57a016c02d0066 0xcec14a80d1048a 0x36c07e82b10582) (w 0xbac04d807f007e 0xca41fa83310112 0x504131832f05fe 0x10408180f880ff)))) (q (q (q (w 0x10612a80c50302 0x9c2062c1f705e1 0x1d414c40db8276 0xe6c0dd836280eb) (w 0x3e60f382bc81e3 0xa1a078c0f106b1 0xa9c09640fd8516 0x8c41eb410385d6)) (q (w 0xc3a09fc3df025b 0xd0c1248319000e 0x994186830b07ea 0xdc0178044800f) (w 0xbe11f80a10252 0xafa01bc0a10185 0x11c1f9813b02c2 0x11602e81af0332))) (q (q (w 0x1140cc8145008d 0x35a022c05d035e 0x11e11f814b020e 0xdc03781070161) (w 0x51414c40378226 0x8fc0b7405d8276 0x30e11f83b68163 0x5ea094c23f0291)) (q (w 0x8fc06b4149847e 0x1e611f807881af 0x63a057c23f015d 0x30c05081070162) (w 0x29c02380788163 0x50c16380f4808f 0x3d6189818680f3 0x54419b805501bd)))))))) (q (q (q (q (q (q (q (w 0x53c0c8813705f2 0x91403282650116 0x1c604a80708117 0x2bc18583b30391) (w 0xfa4102811302b6 0x22a04ac3130796 0xecc05083570216 0xe840db800706f6)) (q (w 0xf5c09f8227012a 0x7dc0fc828106da 0xeec10b820503ea 0xfa418983cb07c2) (w 0x72402b8070800f 0xa9c057812b0046 0xe841a081130192 0x14c0a3807305f2))) (q (q (w 0x8e1eb824504ca 0x62c02680830199 0xbd4093812b01ae 0x32402380af0066) (w 0x32a019c0a70226 0xf141f383af000e 0x32a003c2ed06be 0x4fc023c0c901ca)) (q (w 0xcdc14681590742 0xf5c11b82f90682 0xc4c1e583e90282 0x1c1f3835f078a) (w 0xf2c05580ca800f 0x2541e9404d8626 0xdb402683a10066 0x1f419b835f0046)))) (q (q (q (w 0x8dc1f4826507ae 0xf7c1f3800707ae 0x462011c3af078a 0xd0c108830f01ee) (w 0x8a019c20f07de 0x8dc0234023825a 0x4fc18983cb07ae 0xa340ac83a1078a)) (q (w 0x5041a38341066e 0xfa400383e70046 0x1e1af83130796 0x8e032810d01a9) (w 0xa3409080c101d5 0x43413982370682 0x33a023c24500ca 0x61405f83570392))) (q (q (w 0x2cc14682ff0242 0x8dc19c8341067e 0xe84032810d04e6 0x13612283130796) (w 0xa7400c801f0509 0x1dc202821e803f 0x3ac079801702d6 0x15e032810d0242)) (q (w 0xb4c1fa829302d9 0x4c40cc8057059e 0x15e1228065021a 0x5403b811d0049) (w 0x4169800f04c2 0x4dc09d81450046 0x6bc16e801f00ae 0xeec0fb8219044a))))) (q (q (q (q (w 0x1e41b6806507c2 0x7f41d0810d048a 0xf2c103837b0406 0xac08e40018626) (w 0x6141ab8043034a 0x51401182d305fe 0x20413a83e1026e 0xc4c1e583a106f6)) (q (w 0x11c111804c801f 0x81c11b8001001e 0xf7c1d782750406 0x91403c836d00ca) (w 0xe8418983cb021a 0x9607980b48003 0x2241fa82a507b2 0xae18f831d0636))) (q (q (w 0xd5c02081290239 0xa7400f80150132 0x5aa00ac3df07c2 0xc16d815104d2) (w 0x42407682b3051e 0x106032810d01d6 0xfd414983250299 0x19402082cf05a6)) (q (w 0xecc1ab4041848a 0xb4c0d682ff03aa 0x5140438023005a 0x69412c8041026e) (w 0x7040e381cd0342 0xeec0ce8237002a 0x2840fb81f500ca 0xdb41bd8081075e)))) (q (q (q (w 0xac086824500f2 0xc4c1e582750742 0x94075401587c2 0xc04146808907ea) (w 0x5418281e5060e 0xe84032827507c2 0x4d200ac3130796 0x1b40018237051a)) (q (w 0x34c0e681a1062a 0x244032810d003e 0x5c0e680448007 0xc18280e70592) (w 0x7d40fb80150122 0xe8403283e10776 0x13200ac3130796 0x7e1228273058e))) (q (q (w 0x28c19a800302d1 0x5400f800f0122 0x91403c836d0002 0xebc1f083bb07ae) (w 0x19408683e707be 0xba418983cb0742 0x61e2800706be 0x55a001c0210239)) (q (w 0xf7c1d7800705da 0x522000c12d0002 0x80c0a982bf01b2 0x7540bc400f83f6) (w 0x10c04f81a5010a 0x7dc007809d06ae 0xc4c1e583e10776 0x50410b81830506)))))) (q (q (q (q (q (w 0x3a00ac08107ce 0x541968333039e 0xdec1e283d7048a 0x25c088833502aa) (w 0xa0c0a0824d00ce 0x1c1f083bb07ce 0x404d82170306 0xf2c1af83a100ca)) (q (w 0x9f2007c13f0626 0x7ec103837b02fe 0x75401c40158796 0x27c0d2800b010a) (w 0x20402780430042 0xc5400c808e803f 0x6604d82210592 0xb8c12d83ef0039))) (q (q (w 0x6412b818902ee 0x65409e81af0332 0x23a00ec1410136 0x34c00c83150052) (w 0x7c1bd801d039a 0xeec0ca805500a2 0x91411b83df07c2 0x2741ab809b07ae)) (q (w 0xf2c0c183e70282 0x7c1bd40198626 0x2741ab801900be 0x7dc0fc836d002a) (w 0x60c141800f000e 0xf9c1af8141042e 0x3d400083130796 0x13c018400787be)))) (q (q (q (w 0xdb404980fb06f6 0xbac08182ff0312 0x7441a0833f06ae 0x1c19982730396) (w 0xf5c11b82450192 0xf7c1f3814101ea 0x404d83130796 0xba4096800f06be)) (q (w 0x1e04c834a8003 0x4a2000c1eb0001 0x3e06180b10202 0x942000c0010789) (w 0x31c0d8401584a6 0xbc00cc04f0016 0xc9c0878010803b 0x3f200fc00104c6))) (q (q (w 0x46c1c68299055e 0x1ec14582a88043 0x57409981ff0606 0x46c1c6826b03c2) (w 0xce40098165051a 0x22408a805100a6 0x2f2009c001021a 0xaac056824b03de)) (q (w 0x82413b40238152 0x1bc0974025849e 0xd54089801c8053 0x2200ec36b0756) (w 0x36c1ed82990176 0xd82004c10d07ea 0xa61b583630052 0x22415380d100e9))))) (q (q (q (q (w 0xcc03180b88057 0x99412483ef022e 0xbe07f8114805b 0x154028821b0045) (w 0x9941d88339037e 0xbfc19880890652 0xec0868263065e 0xfac1e840238002)) (q (w 0x66c1e74031847a 0x4ec009403387ba 0xe61a480008027 0xd92020c2d70001) (w 0x75408f40298052 0x11611980008087 0x200cc1130031 0x79c1b44047857a))) (q (q (w 0xa2c00b8286809b 0x34414680210056 0xae04483b100ba 0xac05b81e7078d) (w 0xfd40708039045a 0xcc4044810d0652 0x98c193826501c6 0x3a015c0010082)) (q (w 0x79c1d383990226 0x79c1bb400f809a 0x134140800e809b 0xac13a8217001f) (w 0x10402380010376 0xa601483688057 0x64409b82f90045 0xfd413a82170502)))) (q (q (q (w 0x8e00082630652 0xd4400b810b00ee 0x184003814f050e 0xdd401080a10036) (w 0x6ec1e183a506ce 0x4c01d82a7051a 0x99407183310686 0x1360008263064e)) (q (w 0xe9c1a9810b0045 0x23400d814f000e 0xa34143801700ee 0x1841318331054e) (w 0x8b401081e70002 0xd0c009803b051a 0xc9c13280e30662 0x154026800104c6))) (q (q (w 0xe5a009c0410056 0xefc1d28375006e 0x85c0098029001e 0x9d402080010376) (w 0x31405282be801f 0x34c0b381f30492 0xe4007809101ba 0xd0c19483f504ca)) (q (w 0x98c19782ff064e 0x492007c0010082 0xa2414a401381a2 0x16408c82cb05f2) (w 0x65c1248025005a 0xbfc132819f07de 0xc3c0098055065e 0x85c018806b040a))))))) (q (q (q (q (w 0xca41fa83270686 0x413183310112 0x3c018819b003e 0x98c1938343042e) (w 0x122007c0010082 0x3c0c180e90072 0x104131832907ea 0x3e41df400f8002)) (q (w 0x79c0d480008027 0x22009c0010026 0x1dc103821901de 0x3cc1c081b300d2) (w 0x19402a8051050e 0x43400881bd01d6 0xfd419882a7051a 0x98c19383ef0652))) (q (q (w 0x1c0cc40098002 0x26401f805b004e 0xe7400c800d003a 0xee41b583ab06f2) (w 0xcc415381bb07ba 0x4131832f05fe 0x55c1b2400d8012 0x46000836f01e2)) (q (w 0x42c01a80430095 0x264013803e802f 0x1400b834d0033 0xe4c040822b0142) (w 0xcbc17f838d0746 0xd3a00dc00104c6 0xbc09b80030032 0x55c1d48349048a)))) (q (q (q (w 0xcc4044801b052e 0xca419782ff07ea 0xdc2001c00104c6 0x661be837302ae) (w 0xfc02d80070521 0x1400b834d0132 0xe4c04080a10456 0x212003c38d0746)) (q (w 0x6ac1d9803d05de 0x41409181fb0016 0x540ab800505fa 0x13c14b808102fe) (w 0x15402880070192 0xa9c0dd82170006 0x98c19782ff0662 0xf92001c0190002))) (q (q (w 0x16074839f02ae 0x7b41fa80110006 0x77413183290012 0x3400082170376) (w 0xe020800f0026 0xc0cd80050065 0xca41fa82170012 0x3c009804104c6)) (q (w 0xd2403f40038002 0xca41fa818301d2 0x4c001800104c6 0x11a001c0450082) (w 0x84c000400583d2 0x411c8003000a 0x11a000c00106ba 0x9c800103d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2569911 : (runProg 5 (evenMask 217) (s2569911,get4 s2569911 0) p2569911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h36 h44 h52 h56 h58 h59 h64 h106 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u110 := (R u122 (R u108 (R u106 Z2155 106) 108) 122)
  have u98 := (R u122 (R u108 (R u106 Z2157 106) 108) 122)
  have u74 := (R u122 (R u108 (R u106 Z2159 106) 108) 122)
  have u116 := (R u52 Z2647 52)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569911 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z2386,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z648,(R (R (R Z3311 u120 120) u124 124) u126 126),Z648,Z648⟩,⟨Z1213,Z3718,Z1213,Z1213⟩,⟨Z1599,(R Z4001 u114 114),Z1599,Z1599⟩⟩,⟨⟨Z139,(R (R Z2460 u44 44) u64 64),Z139,Z139⟩,⟨Z806,Z3433,Z806,Z806⟩,⟨(R (R Z1365 u28 28) u59 59),Z3833,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨Z1783,(R Z4062 u124 124),Z1783,Z1783⟩⟩,⟨⟨Z334,(R u37 (R u21 Z2720 21) 37),Z334,Z334⟩,⟨Z959,Z3525,Z959,Z959⟩,⟨Z1513,Z3879,Z1513,Z1513⟩,⟨Z1958,(R (R Z4106 u36 36) u114 114),Z1958,Z1958⟩⟩,⟨⟨Z520,(R (R (R u57 Z2929 57) u58 58) u59 59),Z520,Z520⟩,⟨(R u21 Z1083 21),Z3613,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1570,Z3940,Z1570,Z1570⟩,⟨(R (R Z2193 u44 44) u59 59),(R Z4156 u124 124),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z721 u110 110),Z3319,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1222,Z3756,Z1222,Z1222⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z4026 u114 114),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨(R Z164 u36 36),Z2613,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u21 (R u1 Z836 1) 21),Z3445,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1390 u89 89) u123 123),Z3859,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z1801,(R Z4071 u114 114),Z1801,Z1801⟩⟩,⟨⟨Z404,(R u56 Z2768 56),Z404,Z404⟩,⟨Z971,Z3569,Z971,Z971⟩,⟨Z1529,Z3886,Z1529,Z1529⟩,⟨Z2009,Z4127,Z2009,Z2009⟩⟩,⟨⟨Z532,(R u57 Z3112 57),Z532,Z532⟩,⟨(R u85 Z1111 85),Z3618,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1574,Z3951,Z1574,Z1574⟩,⟨(R u108 (R u106 Z2260 106) 108),(R Z4166 u124 124),(R u108 (R u106 Z2260 106) 108),(R u108 (R u106 Z2260 106) 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2395,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z784,Z3327,Z784,Z784⟩,⟨(R u57 Z1248 57),Z3762,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1656,(R (R Z4047 u90 90) u124 124),Z1656,Z1656⟩⟩,⟨⟨Z180,(R u56 (R u52 Z2648 52) 56),Z180,Z180⟩,⟨(R u85 (R u65 Z868 65) 85),Z3496,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1449 21),Z3864,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z1892 101),(R Z4079 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z462,(R u56 Z2815 56),Z462,Z462⟩,⟨(R Z1039 u116 116),Z3575,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1554,(R Z3906 u36 36),Z1554,Z1554⟩,⟨(R u56 Z2031 56),Z4135,(R u56 Z2031 56),(R u56 Z2031 56)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z3181 u58 58) u64 64),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u21 Z1133 21),Z3649,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1584,Z3965,Z1584,Z1584⟩,(R u37 Z2287 37)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2439,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z795,Z3339,Z795,Z795⟩,⟨(R (R Z1314 u28 28) u58 58),Z3823,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z4055,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z286,(R u56 (R u52 Z2665 52) 56),Z286,Z286⟩,⟨Z906,Z3519,Z906,Z906⟩,⟨Z1504,Z3874,Z1504,Z1504⟩,⟨(R u37 Z1907 37),Z4089,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z515,(R (R u56 Z2883 56) u64 64),Z515,Z515⟩,⟨Z1076,Z3608,Z1076,Z1076⟩,⟨Z1560,Z3924,Z1560,Z1560⟩,⟨(R u57 Z2080 57),(R (R Z4146 u114 114) u126 126),(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z3233 u59 59) u64 64),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1180,Z3668,Z1180,Z1180⟩,⟨Z1591,Z3974,Z1591,Z1591⟩,Z2345⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2387,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z718 u74 74),(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1214,Z3719,Z1214,Z1214⟩,⟨Z1606,(R Z4002 u114 114),Z1606,Z1606⟩⟩,⟨⟨Z141,(R (R Z2461 u44 44) u64 64),Z141,Z141⟩,⟨Z811,Z3434,Z811,Z811⟩,⟨(R (R Z1366 u28 28) u59 59),Z3835,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨Z1785,Z4064,Z1785,Z1785⟩⟩,⟨⟨Z335,(R u101 (R u85 Z2736 85) 101),Z335,Z335⟩,⟨Z967,Z3563,Z967,Z967⟩,⟨Z1515,Z3880,Z1515,Z1515⟩,⟨(R u37 Z1959 37),(R Z4108 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨Z521,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z521,Z521⟩,⟨(R u21 Z1085 21),Z3614,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1571,Z3945,Z1571,Z1571⟩,⟨(R (R Z2194 u44 44) u59 59),(R Z4157 u124 124),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2391,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z723 u74 74) u110 110),Z3321,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1225,Z3758,Z1225,Z1225⟩,⟨Z1641,(R Z4031 u124 124),Z1641,Z1641⟩⟩,⟨⟨Z174,(R (R (R Z2641 u113 113) u116 116) u123 123),Z174,Z174⟩,⟨(R u21 (R u1 Z842 1) 21),Z3488,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1391 u89 89) u123 123),Z3860,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨(R u108 Z1849 108),Z4072,(R u108 Z1849 108),(R u108 Z1849 108)⟩⟩,⟨⟨Z405,(R (R Z2803 u120 120) u126 126),Z405,Z405⟩,⟨Z982,Z3570,Z982,Z982⟩,⟨Z1540,Z3896,Z1540,Z1540⟩,⟨Z2011,(R Z4130 u124 124),Z2011,Z2011⟩⟩,⟨⟨Z550,(R u57 Z3118 57),Z550,Z550⟩,⟨(R u85 Z1112 85),Z3619,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1577,Z3954,Z1577,Z1577⟩,(R u108 (R u106 Z2264 106) 108)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2424,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z787,Z3328,Z787,Z787⟩,⟨(R (R Z1310 u28 28) u58 58),Z3763,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨Z1657,Z4050,Z1657,Z1657⟩⟩,⟨⟨Z183,(R u56 (R u52 Z2652 52) 56),Z183,Z183⟩,⟨Z883,Z3500,Z883,Z883⟩,⟨Z1470,Z3866,Z1470,Z1470⟩,⟨(R u101 Z1896 101),Z4083,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨Z471,Z2849,Z471,Z471⟩,⟨(R Z1040 u116 116),Z3578,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1557,Z3908,Z1557,Z1557⟩,⟨Z2044,(R Z4138 u124 124),Z2044,Z2044⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z3184 u58 58) u64 64),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u21 Z1140 21),Z3651,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1585,Z3966,Z1585,Z1585⟩,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2450,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z796,Z3341,Z796,Z796⟩,⟨Z1341,Z3826,Z1341,Z1341⟩,⟨(R u37 (R u1 Z1678 1) 37),Z4056,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z288,(R u37 (R u21 Z2710 21) 37),Z288,Z288⟩,⟨Z921,Z3521,Z921,Z921⟩,⟨Z1507,Z3875,Z1507,Z1507⟩,⟨(R u37 Z1908 37),(R Z4097 u124 124),(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨Z516,(R u57 Z2924 57),Z516,Z516⟩,⟨(R u21 Z1077 21),Z3609,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1562,Z3926,Z1562,Z1562⟩,⟨(R Z2086 u42 42),(R Z4147 u114 114),(R Z2086 u42 42),(R Z2086 u42 42)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z3234 u59 59) u64 64),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1182,Z3670,Z1182,Z1182⟩,⟨Z1595,(R Z3978 u124 124),Z1595,Z1595⟩,Z2382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2388,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z719 u74 74) u110 110),Z3317,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1216,Z3722,Z1216,Z1216⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z4011 u124 124),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨Z146,Z2511,Z146,Z146⟩,⟨Z817,Z3437,Z817,Z817⟩,⟨(R Z1388 u89 89),Z3854,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R Z1788 u36 36),(R Z4067 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩⟩,⟨⟨Z400,(R u56 Z2764 56),Z400,Z400⟩,⟨Z969,Z3564,Z969,Z969⟩,⟨Z1518,Z3881,Z1518,Z1518⟩,⟨(R u37 Z1961 37),(R (R Z4111 u36 36) u124 124),(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨Z522,(R u57 Z3106 57),Z522,Z522⟩,⟨(R u85 Z1107 85),Z3615,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1572,Z3946,Z1572,Z1572⟩,⟨(R (R Z2195 u44 44) u59 59),Z4160,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨Z35,Z2392,Z35,Z35⟩,⟨Z777,Z3322,Z777,Z777⟩,⟨(R u57 Z1239 57),Z3759,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1653,(R (R Z4042 u90 90) u114 114),Z1653,Z1653⟩⟩,⟨⟨Z177,(R (R Z2643 u113 113) u116 116),Z177,Z177⟩,⟨(R u21 (R u1 Z849 1) 21),Z3491,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R Z1393 u89 89) u123 123),Z3861,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R (R Z1867 u98 98) u116 116),Z4073,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩⟩,⟨⟨(R u65 Z443 65),Z2806,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1037 u116 116),Z3572,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1548 u90 90) u126 126),Z3902,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u56 Z2019 56),(R Z4133 u114 114),(R u56 Z2019 56),(R u56 Z2019 56)⟩⟩,⟨⟨Z555,(R (R Z3179 u58 58) u64 64),Z555,Z555⟩,⟨(R u21 Z1130 21),Z3620,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1580,(R Z3958 u124 124),Z1580,Z1580⟩,(R (R u108 Z2274 108) u124 124)⟩⟩,⟨⟨⟨Z88,Z2428,Z88,Z88⟩,⟨Z788,Z3333,Z788,Z788⟩,⟨(R (R Z1311 u28 28) u58 58),Z3764,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z1658,Z4051,Z1658,Z1658⟩⟩,⟨⟨Z186,(R u56 (R u52 Z2658 52) 56),Z186,Z186⟩,⟨Z901,Z3501,Z901,Z901⟩,⟨(R u85 Z1481 85),Z3868,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z1901 101),(R Z4087 u114 114),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨Z473,Z2850,Z473,Z473⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3579,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1558,Z3911,Z1558,Z1558⟩,⟨Z2050,(R Z4143 u114 114),Z2050,Z2050⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3211,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u21 Z1142 21),Z3665,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1586,(R Z3969 u36 36),Z1586,Z1586⟩,Z2332⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z2456 u44 44) u64 64),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z797,Z3351,Z797,Z797⟩,⟨(R (R Z1363 u28 28) u59 59),Z3827,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨Z1765,Z4058,Z1765,Z1765⟩⟩,⟨⟨Z291,(R u37 (R u21 Z2716 21) 37),Z291,Z291⟩,⟨(R (R Z934 u90 90) u114 114),Z3522,(R (R Z934 u90 90) u114 114),(R (R Z934 u90 90) u114 114)⟩,⟨Z1511,Z3876,Z1511,Z1511⟩,⟨(R u101 Z1941 101),(R Z4098 u124 124),(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨Z518,(R u57 Z2925 57),Z518,Z518⟩,⟨(R u21 Z1080 21),Z3610,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1566,(R Z3932 u114 114),Z1566,Z1566⟩,⟨Z2170,Z4148,Z2170,Z2170⟩⟩,⟨⟨Z645,(R (R Z3260 u123 123) u125 125),Z645,Z645⟩,⟨(R u56 Z1191 56),Z3697,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1596,Z3980,Z1596,Z1596⟩,Z2383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2389,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z720 u74 74) u110 110),Z3318,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1219,Z3724,Z1219,Z1219⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z4012 u124 124),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨Z152,Z2594,Z152,Z152⟩,⟨Z819,Z3439,Z819,Z819⟩,⟨(R (R Z1389 u89 89) u123 123),Z3858,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z1797,Z4069,Z1797,Z1797⟩⟩,⟨⟨Z401,(R u56 Z2767 56),Z401,Z401⟩,⟨Z970,Z3566,Z970,Z970⟩,⟨Z1519,Z3883,Z1519,Z1519⟩,⟨(R u37 Z1970 37),(R Z4125 u114 114),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨Z531,(R u57 Z3111 57),Z531,Z531⟩,⟨(R u85 Z1108 85),Z3616,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1573,(R Z3949 u36 36),Z1573,Z1573⟩,⟨(R u108 (R u106 Z2251 106) 108),(R (R Z4165 u124 124) u126 126),(R u108 (R u106 Z2251 106) 108),(R u108 (R u106 Z2251 106) 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2394,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z783,Z3325,Z783,Z783⟩,⟨(R u57 Z1242 57),Z3760,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1655,(R Z4044 u90 90),Z1655,Z1655⟩⟩,⟨⟨Z179,(R (R (R Z2644 u113 113) u116 116) u123 123),Z179,Z179⟩,⟨(R u85 (R u65 Z862 65) 85),Z3495,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1425,Z3863,Z1425,Z1425⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z4076 u124 124),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R u56 Z2814 56),(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R Z1038 u116 116),Z3574,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1553,Z3903,Z1553,Z1553⟩,⟨(R u56 Z2025 56),Z4134,(R u56 Z2025 56),(R u56 Z2025 56)⟩⟩,⟨⟨Z557,(R (R Z3180 u58 58) u64 64),Z557,Z557⟩,⟨(R u21 Z1131 21),Z3645,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1582,Z3960,Z1582,Z1582⟩,(R u37 Z2281 37)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2435,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z789,Z3337,Z789,Z789⟩,⟨(R (R Z1312 u28 28) u58 58),Z3765,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4053 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z284,(R u56 (R u52 Z2660 52) 56),Z284,Z284⟩,⟨Z903,Z3505,Z903,Z903⟩,⟨Z1500,Z3873,Z1500,Z1500⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z4088 u114 114),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨Z512,(R u56 (R u52 Z2878 52) 56),Z512,Z512⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3596,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1559,(R Z3915 u124 124),Z1559,Z1559⟩,⟨(R u57 Z2076 57),(R (R Z4145 u114 114) u124 124),(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z3232 u59 59) u64 64),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u21 Z1144 21),Z3666,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1587,Z3971,Z1587,Z1587⟩,Z2343⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z2458 u44 44) u64 64),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z805,Z3432,Z805,Z805⟩,⟨(R (R Z1364 u28 28) u59 59),Z3832,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨Z1782,Z4059,Z1782,Z1782⟩⟩,⟨⟨Z331,(R u37 (R u21 Z2719 21) 37),Z331,Z331⟩,⟨Z936,Z3524,Z936,Z936⟩,⟨Z1512,Z3878,Z1512,Z1512⟩,⟨(R (R Z1957 u98 98) u110 110),(R Z4104 u36 36),(R (R Z1957 u98 98) u110 110),(R (R Z1957 u98 98) u110 110)⟩⟩,⟨⟨Z519,(R u57 Z2928 57),Z519,Z519⟩,⟨(R u21 Z1081 21),Z3611,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1569,(R Z3937 u124 124),Z1569,Z1569⟩,⟨(R (R Z2191 u44 44) u59 59),(R Z4151 u124 124),(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩⟩,⟨⟨Z647,(R (R Z3263 u123 123) u125 125),Z647,Z647⟩,⟨(R u56 Z1202 56),Z3716,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z1598,Z3986,Z1598,Z1598⟩,Z2385⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2569911 ok2569911)
