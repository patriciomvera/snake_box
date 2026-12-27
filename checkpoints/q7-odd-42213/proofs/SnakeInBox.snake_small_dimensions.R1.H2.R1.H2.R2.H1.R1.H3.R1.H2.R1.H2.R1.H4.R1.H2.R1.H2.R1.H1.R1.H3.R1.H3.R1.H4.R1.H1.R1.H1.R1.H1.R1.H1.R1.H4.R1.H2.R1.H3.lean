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
private def s2649691 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 57349) (lf 57349)) (node (lf 122606218076303) (lf 2031683) (lf 122606218076303) (lf 122606218076303)) (lf 35738221977645) (lf 15101304989)) (node (node (lf 84122371432581) (lf 3359067) (lf 84122371432581) (lf 84122371432581)) (lf 99517145063557) (lf 7084410014100092207262) (lf 131407143526567)) (node (node (lf 14161240211) (lf 117657945423896) (lf 14161240211) (lf 14161240211)) (lf 15906349229) (lf 12175328519692063703106) (lf 1728691)) (node (node (lf 18143619751945) (lf 2031779) (lf 18143619751945) (lf 18143619751945)) (lf 1499191) (lf 1794259) (lf 140204578824415))) (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (node (lf 53328528793625) (lf 15033262176) (lf 53328528793625) (lf 53328528793625)) (lf 106115557138589) (lf 69825498701903)) (node (node (lf 95118293049477) (lf 3375473) (lf 95118293049477) (lf 95118293049477)) (lf 127005875314855) (lf 106115691421857) (lf 2056427)) (node (node (lf 10537312403) (lf 13087506460) (lf 10537312403) (lf 10537312403)) (lf 16040452263) (lf 14832771277) (lf 17114783959)) (node (node (lf 10404369013426501148690) (lf 2031784) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9076626847213796245654) (lf 52232641372183) (lf 141304224751809))) (node (node (node (lf 7231862348606289805445) (lf 3277119) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 106113677910173) (lf 2031723) (lf 106113677910173) (lf 106113677910173)) (lf 35738356244511) (lf 140202699612319)) (node (node (lf 113810124955783) (lf 3359103) (lf 113810124955783) (lf 113810124955783)) (lf 792726454291169416) (lf 680003) (lf 140203773452495)) (node (node (lf 17044108140551) (lf 117658348077086) (lf 17044108140551) (lf 17044108140551)) (lf 106114751766673) (lf 14027448519) (lf 17114816731)) (node (node (lf 51129237020685) (lf 12214362166) (lf 51129237020685) (lf 51129237020685)) (lf 136901614280873) (lf 1843353) (lf 3326211))) (node (node (node (lf 11208351879) (lf 3457353) (lf 11208351879) (lf 11208351879)) (lf 8265006124671490523280) (lf 106115691405495) (lf 141302345490641)) (node (node (lf 7674638256168252850316) (lf 15302000656) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1053944579064430754) (lf 12027664488512300269574) (lf 679987)) (node (node (lf 118208171548823) (lf 548899) (lf 118208171548823) (lf 118208171548823)) (lf 12550824083) (lf 663629) (lf 9445872513900345131196)) (node (node (lf 86440483642843358226989070) (lf 15436611648) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 12819341499) (lf 68725987057755) (lf 3326229)))) (node (node (node (node (lf 286739) (lf 3326241) (lf 286739) (lf 286739)) (node (lf 7010483411371519295630) (lf 17046683715) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723839311917) (lf 16980353229)) (node (node (lf 684626317392527492) (lf 3293535) (lf 684626317392527492) (lf 684626317392527492)) (lf 125905692565637) (lf 9371810785588483047582) (lf 1108016365720846502)) (node (node (lf 29138736029715) (lf 10201423896) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 1695939) (lf 2040053)) (node (node (lf 1261025489527685128) (lf 17046986878) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1396146124410372118) (lf 14698569875) (lf 9445881521099734106302))) (node (node (node (lf 2483134469) (lf 3391797) (lf 2483134469) (lf 2483134469)) (node (lf 35736342732825) (lf 139653010145376) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472861) (lf 52232909938719)) (node (node (lf 918828891648401540) (lf 3391859) (lf 918828891648401540) (lf 918828891648401540)) (lf 6715398561535624495238) (lf 141300197728433) (lf 139104127590605)) (node (node (lf 10537345173) (lf 15436316700) (lf 10537345173) (lf 10537345173)) (lf 8781505959783715618958) (lf 13758931085) (lf 16577650871)) (node (node (lf 102814874558611) (lf 105565196386356) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974313) (lf 1540282755446259734) (lf 1157564759124410560))) (node (node (node (lf 2617319431) (lf 3408193) (lf 2617319431) (lf 2617319431)) (node (lf 106113677910161) (lf 17046683755) (lf 106113677910161) (lf 106113677910161)) (lf 69823350956087) (lf 140202699514015)) (node (node (lf 44533509398543) (lf 3473791) (lf 44533509398543) (lf 44533509398543)) (lf 385069) (lf 1728707) (lf 1144045712696983758)) (node (node (lf 47830433718279) (lf 10604077086) (lf 47830433718279) (lf 47830433718279)) (lf 864788446912544912) (lf 14966972615) (lf 68726792364093)) (node (node (lf 85837127663781805736230924) (lf 15302311990) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 136901614182553) (lf 1794139) (lf 3514795))) (node (node (node (lf 13356032135) (lf 3260747) (lf 13356032135) (lf 13356032135)) (lf 417827) (lf 106115691372703) (lf 9445746397716005126304)) (node (node (lf 1543675923) (lf 138548129792016) (lf 1543675923) (lf 1543675923)) (lf 3288702989) (lf 127008023044231) (lf 2007267)) (node (node (lf 118209782145171) (lf 14362001443) (lf 118209782145171) (lf 118209782145171)) (lf 1387141674136125476) (lf 663569) (lf 9445872510601273245884)) (node (node (lf 86441664369572614550765582) (lf 138551351017536) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12819325107) (lf 53332555702301) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843072142) (lf 15436791894) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 68723570810909) (lf 9298167940976811278492)) (node (node (lf 9887797121270329483268) (lf 3440993) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8412526040113556504708) (lf 35738356260897) (lf 9076870067985174806694)) (node (node (lf 29138736029701) (lf 139648178307096) (lf 29138736029701) (lf 29138736029701)) (lf 7449468967) (lf 1053962173398220994) (lf 16980549813)) (node (node (lf 12416393367) (lf 1376323) (lf 12416393367) (lf 12416393367)) (lf 105015777091751) (lf 14161584277) (lf 9408965512754617893054))) (node (node (node (lf 10000343173) (lf 3359031) (lf 10000343173) (lf 10000343173)) (node (lf 35736342700049) (lf 2031844) (lf 35736342700049) (lf 35736342700049)) (lf 139100905906333) (lf 105785658228184424664121374)) (node (node (lf 25840603766799) (lf 3219847) (lf 25840603766799) (lf 25840603766799)) (lf 92919941079177) (lf 7121298999747529801888) (lf 1135037413930598604)) (node (node (lf 10537312389) (lf 139648446742556) (lf 10537312389) (lf 10537312389)) (lf 4362477613) (lf 8707854109071898083468) (lf 8523849851)) (node (node (lf 120407194820755) (lf 123157382692916) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184567) (lf 14430036119) (lf 3162371))) (node (node (node (lf 2617434119) (lf 3522881) (lf 2617434119) (lf 2617434119)) (node (lf 106113677893785) (lf 139654889193596) (lf 106113677893785) (lf 106113677893785)) (lf 69823216705591) (lf 53332690051105)) (node (node (lf 82209907429036952849055752) (lf 85771570872336) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 483363) (lf 15369609413) (lf 7449976913)) (node (node (lf 47832447049751) (lf 1376291) (lf 47832447049751) (lf 47832447049751)) (lf 3557187603) (lf 14966972559) (lf 1711436585126035516)) (node (node (lf 103914386186381) (lf 16644489270) (lf 103914386186381) (lf 103914386186381)) (lf 9150418326558640242840) (lf 8255135771) (lf 3326221))) (node (node (node (lf 1140924423) (lf 3359055) (lf 1140924423) (lf 1140924423)) (lf 1466531) (lf 140200686117023) (lf 125909316706469)) (node (node (lf 10134659219) (lf 10200834072) (lf 10134659219) (lf 10134659219)) (lf 11879686309) (lf 1035945575395639430) (lf 2023651)) (node (node (lf 118209782145159) (lf 1867811) (lf 118209782145159) (lf 118209782145159)) (lf 103916265447589) (lf 123159329751244) (lf 1720444884831944766)) (node (node (lf 88521357582479) (lf 15033172035) (lf 88521357582479) (lf 88521357582479)) (lf 16845856923) (lf 12839492372788972978204) (lf 3522841)))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (node (lf 35736342749213) (lf 138552827412566) (lf 35736342749213) (lf 35736342749213)) (lf 103916399665309) (lf 53332690034719)) (node (node (lf 112709673787525) (lf 3539297) (lf 112709673787525) (lf 112709673787525)) (lf 100617059377319) (lf 11806208975238779502624) (lf 1007723)) (node (node (lf 86321931657363) (lf 11275567132) (lf 86321931657363) (lf 86321931657363)) (lf 11879702671) (lf 6241755205) (lf 17114800375)) (node (node (lf 1269787) (lf 1867944) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 2007189) (lf 141304358969569))) (node (node (node (lf 11074117765) (lf 3522871) (lf 11074117765) (lf 11074117765)) (node (lf 87045020344130017658339344) (lf 1925350) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9298023808194401632412) (lf 123710025097375)) (node (node (lf 96217938927759) (lf 3441021) (lf 96217938927759) (lf 96217938927759)) (lf 97318121808009) (lf 9445602264933327044768) (lf 1957999)) (node (node (lf 1237015) (lf 98966650126366) (lf 1237015) (lf 1237015)) (lf 97318524493969) (lf 5436465167) (lf 8523833403)) (node (node (lf 51129237069845) (lf 16644472884) (lf 51129237069845) (lf 51129237069845)) (lf 106115288703145) (lf 2040023) (lf 3252619))) (node (node (node (lf 10134560903) (lf 3227975) (lf 10134560903) (lf 10134560903)) (lf 123708011454617) (lf 69823216672799) (lf 1585320401457250336)) (node (node (lf 97317584773257) (lf 100065222246416) (lf 97317584773257) (lf 97317584773257)) (lf 1433763) (lf 1026932878448541828) (lf 7449747505)) (node (node (lf 87421443301523) (lf 12214255651) (lf 87421443301523) (lf 87421443301523)) (lf 12550840499) (lf 6510223439) (lf 141304224653533)) (node (node (lf 8117414157133615939724) (lf 13087801408) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4094124083) (lf 14967070875) (lf 3178773))) (node (node (node (lf 1677860873) (lf 3424599) (lf 1677860873) (lf 1677860873)) (lf 1315075282931302404) (lf 105015642808479) (lf 1062975421309026468)) (node (node (lf 10403111059) (lf 100065759117336) (lf 10403111059) (lf 10403111059)) (lf 12684992677) (lf 663561) (lf 2056403)) (node (node (lf 7896026205551422750854) (lf 876579) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9002857885867424759956) (lf 1728595) (lf 141304358985919)) (node (node (lf 122608365609119) (lf 1884227) (lf 122608365609119) (lf 122608365609119)) (lf 35738222026781) (lf 14832853149) (lf 3293467))))) (node (node (node (node (node (lf 155655) (lf 3490079) (lf 155655) (lf 155655)) (node (lf 105014031999119) (lf 2031811) (lf 105014031999119) (lf 105014031999119)) (lf 35738221977629) (lf 139103322218701)) (node (node (lf 92918464454789) (lf 3178845) (lf 92918464454789) (lf 92918464454789)) (lf 125906229469349) (lf 9371810785588751548590) (lf 127008828350631)) (node (node (lf 7748434236364146507923) (lf 123155503644696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906218125) (lf 1695949) (lf 9224480056518695862450)) (node (node (lf 10330320810210796666888) (lf 16912449571) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 34638307581975) (lf 1728659) (lf 140204578824383))) (node (node (node (lf 872488965) (lf 3326251) (lf 872488965) (lf 872488965)) (node (lf 53328528793617) (lf 15772418144) (lf 53328528793617) (lf 53328528793617)) (lf 139101174472885) (lf 53332689936415)) (node (node (lf 112710479093893) (lf 3457393) (lf 112710479093893) (lf 112710479093893)) (lf 127004935774343) (lf 141300197744817) (lf 1941613)) (node (node (lf 12147925139) (lf 117658213859356) (lf 12147925139) (lf 12147925139)) (lf 12819226767) (lf 15906513101) (lf 17114783927)) (node (node (lf 87421711769747) (lf 16912810108) (lf 87421711769747) (lf 87421711769747)) (lf 9076653869361651826838) (lf 1540282755446358086) (lf 141304224555201))) (node (node (node (lf 1105927) (lf 3326271) (lf 1105927) (lf 1105927)) (node (lf 123705863954589) (lf 2031851) (lf 123705863954589) (lf 123705863954589)) (lf 69823350956091) (lf 140202699579599)) (node (node (lf 113811198828687) (lf 3383707) (lf 113811198828687) (lf 113811198828687)) (lf 828755251310133384) (lf 811075) (lf 140203773452463)) (node (node (lf 30238650343447) (lf 123155906297886) (lf 30238650343447) (lf 30238650343447)) (lf 106114751733905) (lf 14966989007) (lf 17114816699)) (node (node (lf 51131384569877) (lf 13087719478) (lf 51131384569877) (lf 51131384569877)) (lf 106115288604825) (lf 2039961) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3162443) (lf 13355835527) (lf 13355835527)) (lf 1335331) (lf 106115691405471) (lf 17248821457)) (node (node (lf 7674638256168252850312) (lf 15436218384) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1417261) (lf 127008023109831) (lf 1666398938913718322)) (node (node (lf 100615582834823) (lf 1597475) (lf 100615582834823) (lf 100615582834823)) (lf 6863008549520194945170) (lf 6510223437) (lf 9445872513900345000124)) (node (node (lf 86441664234464075638292494) (lf 12885778496) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 12685107379) (lf 53332555816989) (lf 3211543)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178789) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8191075032088930599054) (lf 17047249022) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 68723839311901) (lf 14832738461)) (node (node (lf 756688309476966532) (lf 3318163) (lf 756688309476966532) (lf 756688309476966532)) (lf 125906229436549) (lf 9371806279240076607646) (lf 1071983720075411622)) (node (node (lf 29139004465171) (lf 15771828248) (lf 29139004465171) (lf 29139004465171)) (lf 4228259887) (lf 1794255) (lf 16712114357)) (node (node (lf 1261025489527668744) (lf 12080971828) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1396149973036613654) (lf 1810643) (lf 9445881521099733975230))) (node (node (node (lf 2483200005) (lf 3424565) (lf 2483200005) (lf 2483200005)) (node (lf 53328528777241) (lf 1884388) (lf 53328528777241) (lf 53328528777241)) (lf 103915996946589) (lf 69825364418639)) (node (node (lf 918828892453707908) (lf 3252619) (lf 918828892453707908) (lf 918828892453707908)) (lf 8486322024707295297670) (lf 141300197728417) (lf 139104127590573)) (node (node (lf 10268876933) (lf 10469859356) (lf 10268876933) (lf 10268876933)) (lf 1450033) (lf 15906611405) (lf 17249018041)) (node (node (lf 120407060603027) (lf 12080144436) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297269) (lf 14967038151) (lf 1157564759124213952))) (node (node (node (lf 4764803079) (lf 3440961) (lf 4764803079) (lf 4764803079)) (node (lf 123705863954577) (lf 17047576702) (lf 123705863954577) (lf 123705863954577)) (lf 35738356146207) (lf 9371954918371161194702)) (node (node (lf 44533509398537) (lf 3506559) (lf 44533509398537) (lf 44533509398537)) (lf 876589) (lf 1859779) (lf 1076488969238724782)) (node (node (lf 47832447000599) (lf 16644292638) (lf 47832447000599) (lf 47832447000599)) (lf 1466419) (lf 16040714439) (lf 1711436586065690716)) (node (node (lf 88521223397525) (lf 15436529718) (lf 88521223397525) (lf 88521223397525)) (lf 7084382990303170461848) (lf 6376104027) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 3293515) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 811043) (lf 140200686117047) (lf 1594332548849745954)) (node (node (lf 1812111379) (lf 139647641436176) (lf 1812111379) (lf 1812111379)) (lf 3020201997) (lf 1035945575865442498) (lf 2007251)) (node (node (lf 100615985488007) (lf 14362632278) (lf 100615985488007) (lf 100615985488007)) (lf 1387141674136125460) (lf 6510223377) (lf 2089087)) (node (node (lf 88521357615255) (lf 139650862661696) (lf 88521357615255) (lf 88521357615255)) (lf 12819325083) (lf 68725987057693) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 1597573) (lf 1597573)) (node (lf 8191210140077751713934) (lf 14362173526) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115557187765) (lf 1826911)) (node (node (lf 9887797121271134789636) (lf 3473761) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1368103) (lf 35738356162593) (lf 893035)) (node (node (lf 29139004465157) (lf 86871887822876) (lf 29139004465157) (lf 29139004465157)) (lf 7449600047) (lf 1679437) (lf 2007269)) (node (node (lf 10268876937) (lf 1597608) (lf 10268876937) (lf 10268876937)) (lf 105015777091735) (lf 1810629) (lf 141304359002361))) (node (node (node (lf 11074084997) (lf 3408183) (lf 11074084997) (lf 11074084997)) (node (lf 53328528744465) (lf 16913301628) (lf 53328528744465) (lf 53328528744465)) (lf 7084401006900703232156) (lf 140202833862875)) (node (node (lf 9961593105863934074886) (lf 3375485) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 101716705222823) (lf 9445602264933595545776) (lf 1135037413930598572)) (node (node (lf 12147990677) (lf 10603487262) (lf 12147990677) (lf 12147990677)) (lf 3288702993) (lf 1695823) (lf 8389615707)) (node (node (lf 981886983818403986) (lf 15302295604) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107875993) (lf 122609976533143) (lf 3187075))) (node (node (node (lf 4764917767) (lf 3547567) (lf 4764917767) (lf 4764917767)) (lf 106113677893777) (lf 69823216705567) (lf 1585320401457348688)) (node (node (lf 114908697059469) (lf 86871082516496) (lf 114908697059469) (lf 114908697059469)) (lf 10994736881380318609442) (lf 13758931077) (lf 7449976881)) (node (node (lf 47832446984199) (lf 1376419) (lf 47832446984199) (lf 47832446984199)) (lf 3959873587) (lf 16040714383) (lf 141304224768237)) (node (node (lf 6936696433977169445004) (lf 138550679928886) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9150449853405299277976) (lf 104576584825608357357961242) (lf 3326223))) (node (node (node (lf 1677795335) (lf 3457359) (lf 1677795335) (lf 1677795335)) (lf 1859747) (lf 105015911309471) (lf 130307497435301)) (node (node (lf 10403094675) (lf 10939990040) (lf 10403094675) (lf 10403094675)) (lf 12685025453) (lf 4765294601) (lf 2023635)) (node (node (lf 7895918115861830975622) (lf 1867939) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101716973625493) (lf 114912791199888) (lf 1720444884026638398)) (node (node (lf 105014166282391) (lf 15033983072) (lf 105014166282391) (lf 105014166282391)) (lf 9224227824150620029082) (lf 15101305051) (lf 3195163)))) (node (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (node (lf 53328528793629) (lf 139652339056726) (lf 53328528793629) (lf 53328528793629)) (lf 139100906021045) (lf 53332690001999)) (node (node (lf 95118293082253) (lf 3228003) (lf 95118293082253) (lf 95118293082253)) (lf 96218610196615) (lf 1441187619047604256) (lf 1941739)) (node (node (lf 99516071190675) (lf 98966515908636) (lf 99516071190675) (lf 99516071190675)) (lf 16040468655) (lf 7315628109) (lf 16712130791)) (node (node (lf 10404224882845128286226) (lf 1884328) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 7010591510958326464662) (lf 1098999269451923604) (lf 141304358969537))) (node (node (node (lf 13221601413) (lf 3359035) (lf 13221601413) (lf 13221601413)) (node (lf 87046201075363972919820304) (lf 2031846) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 9298023808193998979228) (lf 140202833862815)) (node (node (lf 113810124972175) (lf 3473789) (lf 113810124972175) (lf 113810124972175)) (lf 101716168319113) (lf 9445602263833815416992) (lf 8523735119)) (node (node (lf 17044108140563) (lf 100066161770526) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783057) (lf 5302181903) (lf 17114833147)) (node (node (lf 51131384569883) (lf 138550545711156) (lf 51131384569883) (lf 51131384569883)) (lf 106115288703129) (lf 1761433) (lf 3260675))) (node (node (node (lf 11208302727) (lf 3375433) (lf 11208302727) (lf 11208302727)) (lf 123708011454609) (lf 96111964126363120197550110) (lf 1585320401323032608)) (node (node (lf 6493974569610265067656) (lf 105562780467216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1532079) (lf 1630279) (lf 1657385143260282928)) (node (node (lf 100615582834835) (lf 12215148598) (lf 100615582834835) (lf 100615582834835)) (lf 12148170899) (lf 663631) (lf 141304224653501)) (node (node (lf 8117414155484147122316) (lf 117660629778496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4228341787) (lf 16846119067) (lf 3227925))) (node (node (node (lf 84122371432583) (lf 3473751) (lf 84122371432583) (lf 84122371432583)) (lf 99517413531813) (lf 140200551833775) (lf 1099004218327990436)) (node (node (lf 12013723795) (lf 105563317338136) (lf 12013723795) (lf 12013723795)) (lf 11611185293) (lf 1477224662940811272) (lf 2056371)) (node (node (lf 1253401) (lf 1925155) (lf 1253401) (lf 1253401)) (lf 9002839869819446395028) (lf 6107619411) (lf 141304358953199)) (node (node (lf 87421577519247) (lf 1884355) (lf 87421577519247) (lf 87421577519247)) (lf 68723839311931) (lf 139103053766813) (lf 3391773))))) (node (node (node (node (node (lf 286727) (lf 3522847) (lf 286727) (lf 286727)) (node (lf 122606218043535) (lf 16912449603) (lf 122606218043535) (lf 122606218043535)) (lf 68723839311925) (lf 123709890863261)) (node (node (lf 92919001325701) (lf 3277149) (lf 92919001325701) (lf 92919001325701)) (lf 125905424130181) (lf 9371810785588751548574) (lf 131407143297191)) (node (node (lf 1220629) (lf 15302066200) (lf 1220629) (lf 1220629)) (lf 8707709976289488437388) (lf 1679555) (lf 16980582645)) (node (node (lf 1261025489527685140) (lf 16912769148) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1396149973036711974) (lf 14698602707) (lf 140203773386943))) (node (node (node (lf 1409359877) (lf 3457325) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293663) (lf 16644833376) (lf 53330676293663) (lf 53330676293663)) (lf 106115557073053) (lf 69825498701855)) (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (lf 127005875364007) (lf 141300197744801) (lf 8389501005)) (node (node (lf 86321931657349) (lf 123155772080156) (lf 86321931657349) (lf 86321931657349)) (lf 16040583343) (lf 14027432077) (lf 16577781975)) (node (node (lf 102815008792731) (lf 17047027838) (lf 102815008792731) (lf 102815008792731)) (lf 9076653868811560468630) (lf 1540282755446358038) (lf 141303956119745))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (node (lf 88521357598865) (lf 16912449643) (lf 88521357598865) (lf 88521357598865)) (lf 35738356211759) (lf 122609976598687)) (node (node (lf 927837190414786694) (lf 3408255) (lf 927837190414786694) (lf 927837190414786694)) (lf 828759099802173576) (lf 1614019) (lf 131407143362735)) (node (node (lf 47830836387863) (lf 15302115358) (lf 47830836387863) (lf 47830836387863)) (lf 864788446912544936) (lf 16040730831) (lf 9372081034554964132026)) (node (node (lf 85835946946058649289785356) (lf 117659958689846) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 136902151184553) (lf 16711950489) (lf 3416479))) (node (node (node (lf 11208417415) (lf 3195211) (lf 11208417415) (lf 11208417415)) (lf 303139) (lf 140200686117051) (lf 15101206689)) (node (node (lf 7674638256168252833928) (lf 9664552976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288703013) (lf 118211393151111) (lf 2023669)) (node (node (lf 100615985488019) (lf 1335363) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 794705) (lf 9445872513899808129212)) (node (node (lf 86441664369572614550798358) (lf 15772155968) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12685107355) (lf 68725718605853) (lf 3277079)))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843104918) (lf 123159664394326) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33538661785629) (lf 16980353181)) (node (node (lf 24740152582149) (lf 3375457) (lf 24740152582149) (lf 24740152582149)) (lf 6641602578041397330052) (lf 1581121) (lf 1108012517094375590)) (node (node (lf 15944596496389) (lf 16644243480) (lf 15944596496389) (lf 15944596496389)) (lf 4228243495) (lf 1925327) (lf 16980549861)) (node (node (lf 10805780631) (lf 12215189558) (lf 10805780631) (lf 10805780631)) (lf 11437260579116744491030) (lf 1728709) (lf 9445881521099197104318))) (node (node (node (lf 4630814725) (lf 3506485) (lf 4630814725) (lf 4630814725)) (node (lf 53328528777233) (lf 1867883) (lf 53328528777233) (lf 53328528777233)) (lf 139100905971885) (lf 52232641437727)) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (lf 97318121824421) (lf 141300197695665) (lf 130307497500845)) (node (node (lf 12147957909) (lf 16644276252) (lf 12147957909) (lf 12147957909)) (lf 4362477615) (lf 14832738445) (lf 1153058410315284664)) (node (node (lf 120409073885339) (lf 13087703092) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719529) (lf 14967038103) (lf 1157564758855778496))) (node (node (node (lf 1543626759) (lf 3473729) (lf 1543626759) (lf 1543626759)) (node (lf 123708011454623) (lf 16913465468) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956079) (lf 8265145767599913156766)) (node (node (lf 82209907356971112272592904) (lf 3539327) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 385059) (lf 1613893) (lf 1144045712696787118)) (node (node (lf 47832446984211) (lf 138549069316126) (lf 47832446984211) (lf 47832446984211)) (lf 3691421747) (lf 13893165199) (lf 1711436586065690684)) (node (node (lf 103914654638235) (lf 12214689846) (lf 103914654638235) (lf 103914654638235)) (lf 9150449853405433594024) (lf 6241869907) (lf 3383707))) (node (node (node (lf 1122313) (lf 3342667) (lf 1122313) (lf 1122313)) (lf 1351843) (lf 106115691307167) (lf 15504023779)) (node (node (lf 1812127763) (lf 85772107743256) (lf 1812127763) (lf 1812127763)) (lf 7315234853) (lf 963883583311200390) (lf 2007219)) (node (node (lf 118208171532423) (lf 15033172003) (lf 118208171532423) (lf 118208171532423)) (lf 1387137825643986964) (lf 123709085573265) (lf 1720444884832075870)) (node (node (lf 88521357615247) (lf 14362001475) (lf 88521357615247) (lf 88521357615247)) (lf 16845889723) (lf 68725718491165) (lf 3473689)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 15772336214) (lf 1318945) (lf 1318945)) (lf 106115557187741) (lf 53332690034775)) (node (node (lf 86321394720901) (lf 3490145) (lf 86321394720901) (lf 86321394720901)) (lf 30239724199943) (lf 1441187619047702576) (lf 909419)) (node (node (lf 10182728842672787832836) (lf 10469269532) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11879702695) (lf 6241787981) (lf 16443547829)) (node (node (lf 12416393365) (lf 14362673238) (lf 12416393365) (lf 12416393365)) (lf 101717107859607) (lf 1810581) (lf 141304359002337))) (node (node (node (lf 13221568645) (lf 3424567) (lf 13221568645) (lf 13221568645)) (node (lf 53330676293657) (lf 17047519358) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808194401697964) (lf 123710025195679)) (node (node (lf 87420906365063) (lf 3391869) (lf 87420906365063) (lf 87420906365063)) (lf 101716168335497) (lf 9445602264933595545760) (lf 1067481769849749676)) (node (node (lf 12147925125) (lf 10940039198) (lf 12147925125) (lf 12147925125)) (lf 4362477585) (lf 5436465223) (lf 8389615675)) (node (node (lf 981886983952621714) (lf 15436513332) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614297257) (lf 9076798001593970114710) (lf 3195139))) (node (node (node (lf 4765048839) (lf 3178821) (lf 4765048839) (lf 4765048839)) (lf 123705863938193) (lf 34638307647519) (lf 1585320401457348640)) (node (node (lf 114910844559503) (lf 11275468816) (lf 114910844559503) (lf 114910844559503)) (lf 1433773) (lf 125907840311429) (lf 909393)) (node (node (lf 84022336846697872777953286) (lf 12080021539) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691405331) (lf 8781650092566125265038) (lf 141304224768221)) (node (node (lf 8117288054694580748428) (lf 139650191573046) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1531963) (lf 14967087323) (lf 3457297))) (node (node (node (lf 1140924421) (lf 3359063) (lf 1140924421) (lf 1140924421)) (lf 1351717) (lf 140200551866551) (lf 1099008066820260036)) (node (node (lf 12013707411) (lf 11275534360) (lf 12013707411) (lf 12013707411)) (lf 11879686285) (lf 581641) (lf 2023603)) (node (node (lf 7896026202252887867526) (lf 1884195) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 6936804533563976614036) (lf 123159329751184) (lf 141304358985967)) (node (node (lf 122606352326807) (lf 1867843) (lf 122606352326807) (lf 122606352326807)) (lf 1548349) (lf 123709890977949) (lf 3244315)))) (node (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (node (lf 18144022437905) (lf 15302656096) (lf 18144022437905) (lf 18144022437905)) (lf 139100906021021) (lf 69825498701911)) (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (lf 127005338443943) (lf 1441187618913386528) (lf 1958123)) (node (node (lf 10268876947) (lf 100066027552796) (lf 10268876947) (lf 10268876947)) (lf 12819226791) (lf 100344827939109294114897932) (lf 16712130743)) (node (node (lf 10404368998033204142098) (lf 1376363) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076653869361651925158) (lf 1761367) (lf 141304358772929))) (node (node (node (lf 11074183301) (lf 3211583) (lf 11074183301) (lf 11074183301)) (node (lf 88521357631641) (lf 16913318012) (lf 88521357631641) (lf 88521357631641)) (lf 1564735) (lf 140202699612375)) (node (node (lf 113811198713999) (lf 3506557) (lf 113811198713999) (lf 113811198713999)) (lf 6789194545579406164104) (lf 565315) (lf 8523735087)) (node (node (lf 30238247673875) (lf 105563719991326) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766697) (lf 7449731087) (lf 16980599003)) (node (node (lf 51129505521685) (lf 139650057355316) (lf 51129505521685) (lf 51129505521685)) (lf 136902151184565) (lf 16711950551) (lf 3293443))) (node (node (node (lf 13355786375) (lf 3408201) (lf 13355786375) (lf 13355786375)) (lf 8264866511433774596240) (lf 96114251527134608856825886) (lf 17248821471)) (node (node (lf 7674566190327676371080) (lf 117657408552976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1925295) (lf 5839118407) (lf 1007699)) (node (node (lf 87421443301511) (lf 12885426211) (lf 87421443301511) (lf 87421443301511)) (lf 12550856883) (lf 6510223439) (lf 139104127525053)) (node (node (lf 8117414157133615890572) (lf 123158187999296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 8254873627) (lf 9224371956933029675162) (lf 3277077))) (node (node (node (lf 92918464454791) (lf 3490135) (lf 92918464454791) (lf 92918464454791)) (lf 95119098552453) (lf 140200551833759) (lf 9003074083391570215076)) (node (node (lf 14161207443) (lf 10201096216) (lf 14161207443) (lf 14161207443)) (lf 15906218149) (lf 647245) (lf 1859795)) (node (node (lf 18143619768341) (lf 1925283) (lf 18143619768341) (lf 18143619768341)) (lf 9002857884217955877012) (lf 5839151123) (lf 141304358887647)) (node (node (lf 105014032031895) (lf 876611) (lf 105014032031895) (lf 105014032031895)) (lf 33539064504349) (lf 15101305037) (lf 3490077))))) (node (node (node (node (node (lf 548871) (lf 3277089) (lf 548871) (lf 548871)) (node (lf 122608365592719) (lf 16913031292) (lf 122608365592719) (lf 122608365592719)) (lf 35738221912093) (lf 139103322218653)) (node (node (lf 92919001391241) (lf 3211615) (lf 92919001391241) (lf 92919001391241)) (lf 125906229502117) (lf 9371810785588751483038) (lf 1108016365720846534)) (node (node (lf 15944596496403) (lf 15436283928) (lf 15944596496403) (lf 15944596496403)) (lf 1433647) (lf 1794253) (lf 16712114405)) (node (node (lf 1261021641035644936) (lf 17046683683) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1396149973036711958) (lf 14430134419) (lf 9445881521099734106334))) (node (node (node (lf 2483101701) (lf 3375413) (lf 2483101701) (lf 2483101701)) (node (lf 18143888220177) (lf 138553498501216) (lf 18143888220177) (lf 18143888220177)) (lf 139101174472877) (lf 69825364451415)) (node (node (lf 112711552966797) (lf 3539313) (lf 112711552966797) (lf 112711552966797)) (lf 127005875298439) (lf 106115557105825) (lf 8389500973)) (node (node (lf 99516339658901) (lf 15302098972) (lf 99516339658901) (lf 99516339658901)) (lf 16040452239) (lf 15906480325) (lf 16577781943)) (node (node (lf 120407194837147) (lf 100067638165556) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719541) (lf 1540278906820018198) (lf 1157564759124410592))) (node (node (node (lf 1543577607) (lf 3375425) (lf 1543577607) (lf 1543577607)) (node (lf 106113677910169) (lf 16913358972) (lf 106113677910169) (lf 106113677910169)) (lf 35738356211743) (lf 140202699579551)) (node (node (lf 927837191354310790) (lf 3441023) (lf 927837191354310790) (lf 927837191354310790)) (lf 828759099802157192) (lf 1630403) (lf 140203773255855)) (node (node (lf 30238247673863) (lf 15436333086) (lf 30238247673863) (lf 30238247673863)) (lf 797232803100295312) (lf 14027448463) (lf 2072701)) (node (node (lf 85837127663781805736280084) (lf 123157516910646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136902151184537) (lf 136354475983000) (lf 3449251))) (node (node (node (lf 13355901063) (lf 3244363) (lf 13355901063) (lf 13355901063)) (lf 319523) (lf 106115691372719) (lf 17248821409)) (node (node (lf 1204243) (lf 16644177936) (lf 1204243) (lf 1204243)) (lf 4094042157) (lf 127007486173319) (lf 2056437)) (node (node (lf 118208171532435) (lf 1597603) (lf 118208171532435) (lf 118208171532435)) (lf 33538661834789) (lf 6510223377) (lf 9335178535360133824700)) (node (node (lf 86441664369572614550798350) (lf 16644571200) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 16845873339) (lf 68725987057741) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843104910) (lf 15302574166) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 68723570810925) (lf 139103053652125)) (node (node (lf 9887652997286160605188) (lf 3408225) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 8412490009117514285188) (lf 35738356260913) (lf 1108016365720617126)) (node (node (lf 29139004497941) (lf 138548666662936) (lf 29139004497941) (lf 29139004497941)) (lf 3154436111) (lf 1794243) (lf 2072821)) (node (node (lf 10268893321) (lf 12886278208) (lf 10268893321) (lf 10268893321)) (lf 101717107957927) (lf 1728661) (lf 9445881518900173848766))) (node (node (node (lf 9463472261) (lf 3522869) (lf 9463472261) (lf 9463472261)) (node (lf 53330676293661) (lf 1925348) (lf 53330676293661) (lf 53330676293661)) (lf 139100905971869) (lf 69825364418591)) (node (node (lf 17043571204103) (lf 3187075) (lf 17043571204103) (lf 17043571204103)) (lf 101716168335525) (lf 141300197630113) (lf 139104127393965)) (node (node (lf 99516339626117) (lf 138548935098396) (lf 99516339626117) (lf 99516339626117)) (lf 3288719377) (lf 15906480269) (lf 2056315)) (node (node (lf 102815008776339) (lf 117659824472116) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719513) (lf 16577650887) (lf 1157563659344150720))) (node (node (node (lf 2617368583) (lf 3506497) (lf 2617368583) (lf 2617368583)) (node (lf 88521223381137) (lf 17047683198) (lf 88521223381137) (lf 88521223381137)) (lf 69823350956063) (lf 1843297)) (node (node (lf 82209907429036952849072136) (lf 83572547584016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 876591) (lf 1459208065340948484) (lf 909421)) (node (node (lf 47830836371463) (lf 139648580960286) (lf 47830836371463) (lf 47830836371463)) (lf 3959857203) (lf 16040845519) (lf 1711436586065559612)) (node (node (lf 121506840682651) (lf 15772074038) (lf 121506840682651) (lf 121506840682651)) (lf 9150449853405433594008) (lf 6241869851) (lf 3293453))) (node (node (node (lf 13745036271623) (lf 3457357) (lf 13745036271623) (lf 13745036271623)) (lf 1368227) (lf 140200686117039) (lf 8634112179769926238370)) (node (node (lf 82814444134824463330082835) (lf 86871619387416) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 90673421238059478307602444) (lf 1035941177349128326) (lf 2056439)) (node (node (lf 118209782210711) (lf 15033720928) (lf 118209782210711) (lf 118209782210711)) (lf 1387141674136010772) (lf 123709085556881) (lf 1720444884832075838)) (node (node (lf 105014166282395) (lf 14362894422) (lf 105014166282395) (lf 105014166282395)) (lf 12550824091) (lf 12839366271999406604316) (lf 3490073)))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 18144022470681) (lf 16644751446) (lf 18144022470681) (lf 18144022470681)) (lf 139101174472891) (lf 69825498701915)) (node (node (lf 95117487743109) (lf 3514795) (lf 95117487743109) (lf 95117487743109)) (lf 1324083581831888902) (lf 1441187619047702560) (lf 876643)) (node (node (lf 10182836931262867980292) (lf 10940022812) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12819243183) (lf 7315529805) (lf 2007221)) (node (node (lf 6789122479188201341064) (lf 15033761888) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642841255) (lf 1613973) (lf 141304359002305))) (node (node (node (lf 10000375941) (lf 3506487) (lf 10000375941) (lf 10000375941)) (node (lf 53330676293649) (lf 1884267) (lf 53330676293649) (lf 53330676293649)) (lf 9298023808194401697948) (lf 140202833862863)) (node (node (lf 113809185431687) (lf 3416479) (lf 113809185431687) (lf 113809185431687)) (lf 101716705222821) (lf 9445602264933595480224) (lf 1135037413930401964)) (node (node (lf 6641530511650192507012) (lf 11275583518) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751783081) (lf 7449747535) (lf 8523833435)) (node (node (lf 1286173) (lf 12080472116) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 1843415) (lf 3227907))) (node (node (node (lf 9597689991) (lf 3227973) (lf 9597689991) (lf 9597689991)) (lf 123708011454621) (lf 69823216672815) (lf 12986944728738600452128)) (node (node (lf 97316510998665) (lf 98965710602256) (lf 97316510998665) (lf 97316510998665)) (lf 1532077) (lf 15369543813) (lf 909361)) (node (node (lf 84023517546408279781031942) (lf 12080930868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12282405043) (lf 1712209) (lf 139105067180221)) (node (node (lf 8117414157133615939732) (lf 12885450816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228358203) (lf 16846151899) (lf 3490067))) (node (node (node (lf 1677795333) (lf 3408215) (lf 1677795333) (lf 1677795333)) (lf 29140078338053) (lf 140200551866527) (lf 1099008066820260004)) (node (node (lf 14161191059) (lf 98966247473176) (lf 14161191059) (lf 14161191059)) (lf 15906250925) (lf 565257) (lf 2056419)) (node (node (lf 7896026205551489900678) (lf 1884323) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9002857885867424759972) (lf 123159329734800) (lf 141304358985951)) (node (node (lf 122606352326799) (lf 1867971) (lf 122606352326799) (lf 122606352326799)) (lf 35738222026805) (lf 16980353243) (lf 3277083)))) (node (node (node (node (lf 873787397950718084) (lf 3260715) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 35736342749209) (lf 15436873824) (lf 35736342749209) (lf 35736342749209)) (lf 106115557138605) (lf 53332690001951)) (node (node (lf 112711552868493) (lf 3342703) (lf 112711552868493) (lf 112711552868493)) (lf 100616656707719) (lf 106115691421873) (lf 1925347)) (node (node (lf 99516339626131) (lf 105563585773596) (lf 99516339626131) (lf 99516339626131)) (lf 11745419407) (lf 14027432133) (lf 17114783975)) (node (node (lf 10404369013426366930962) (lf 1925288) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9076653869361651925142) (lf 52232641470487) (lf 141304224751841))) (node (node (node (lf 13221798021) (lf 3244351) (lf 13221798021) (lf 13221798021)) (node (lf 88521357631633) (lf 17047535742) (lf 88521357631633) (lf 88521357631633)) (lf 35738356244535) (lf 122610245099679)) (node (node (lf 96217938911367) (lf 3539325) (lf 96217938911367) (lf 96217938911367)) (lf 828759099802173604) (lf 581699) (lf 13503584176538449985582)) (node (node (lf 47830433718291) (lf 10603749406) (lf 47830433718291) (lf 47830433718291)) (lf 97318390276241) (lf 100949364644900102929432590) (lf 16980598971)) (node (node (lf 51131384602653) (lf 105565330604086) (lf 51131384602653) (lf 51131384602653)) (lf 101716973658265) (lf 2040033) (lf 3318163))) (node (node (node (lf 10134610055) (lf 3424585) (lf 10134610055) (lf 10134610055)) (lf 8265006124671624773784) (lf 96114251522628260181950494) (lf 15101321377)) (node (node (lf 7674638247921714299016) (lf 123154966773776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1532067) (lf 5839052807) (lf 1007667)) (node (node (lf 100615985504407) (lf 12886237248) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 6510223437) (lf 9445872513900345131228)) (node (node (lf 1302559) (lf 15302393920) (lf 1302559) (lf 1302559)) (lf 94905178124558541550665754) (lf 1810525) (lf 3293461))) (node (node (node (lf 92919001325703) (lf 3539287) (lf 92919001325703) (lf 92919001325703)) (lf 125905692598437) (lf 140200551768223) (lf 1099008066820014244)) (node (node (lf 12013756563) (lf 13087473688) (lf 12013756563) (lf 12013756563)) (lf 12684992653) (lf 745549) (lf 1859763)) (node (node (lf 13745439023113) (lf 2031651) (lf 13745439023113) (lf 13745439023113)) (lf 9002857885867424645268) (lf 1761491) (lf 141304358887615)) (node (node (lf 122606218076311) (lf 1925187) (lf 122606218076311) (lf 122606218076311)) (lf 68723570860085) (lf 16980386013) (lf 3522845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x294e0a681530015 0x100c3b3860d1259 0x1bd41d14a5587ea 0x1604326439b8736) (w 0x1fac45688908747 0xdd4376837e94af 0x29661ab839e86eb 0x296e097828106e9)) (q (w 0x116452ec7310ee1 0xbe417d81d294bf 0x119423782e094c3 0x298e36e877088cb) (w 0x18e410880670aa9 0xb6c18b831b036a 0x1f3443a85a894cb 0x29a60c48a678fce))) (q (q (w 0x1d92535c5290151 0x16a23b2c7690dce 0x230c43a47698c3e 0x29be461883094db) (w 0x6141c38a718fce 0x189452f4a73869a 0x29de45b88b494eb 0x29ee3a58a79911e)) (q (w 0x1ba433f4a7d8caa 0xc9c06246798cf2 0x19fe37f8688818b 0xf940da4a7f8dea) (w 0x1f9a540c1d503ba 0x624541c5a514da 0x1b7c1c34a8580f2 0x231c41b8a878ee2)))) (q (q (q (w 0x21e443e87c70f92 0x2a2e37085a49513 0x544546c34d070d 0x2a4639d875e951f) (w 0x230c4604a938e1e 0x1dc454bc8b3152b 0x2a66398862f0e9e 0x100c54dc10f06d5)) (q (w 0xd740d94a9d8dc2 0x5143b44a9f86be 0x279c1e4898e8ed3 0x1c143c98a909543) (w 0x26e44dd89bd1523 0x1e843cf89dc9547 0x289c3d289e8954b 0x1bbc3af4aa5954a))) (q (q (w 0x118c23682e0954f 0x1fee45b87fa9553 0x2aae39d87970ec5 0x28944a5824d13cd) (w 0x2abe45b8848955b 0x27a21e3c3c71541 0x27aa558c79b0f26 0x2ace5588a510f42)) (q (w 0x2a841e383c31341 0x2a862388208878f 0x223255ac73b0ec5 0x2ae64608ab79186) (w 0x22b44154abb8cb2 0x293c3cb89e69057 0x209a55ecab3149a 0x11f41cd4abf94de))))) (q (q (q (q (w 0x1c8c23e839e9583 0x21d2562c9111587 0x225c44a4ac7956e 0x1964565c84f1593) (w 0x2b3e5578828959b 0xf762e883dd0341 0x23e22e8c729073d 0xf144864ac5958a)) (q (w 0x2b461e388f511f6 0x168c569c6dd0ed9 0x2a861238aa095ab 0xb8256bc73b0ec1) (w 0x2b6613d8283145e 0x11243b84adb84da 0x2b7e461884695bb 0x1fca570c7951569))) (q (q (w 0x1f8c0aa47f39162 0x1f8e537884682ab 0xb82571c27b05c1 0x8f41054ae5867a) (w 0x2ba609689b895cf 0x1ff2575c7e30935 0x223432c47fd8f92 0x21aa577c7cd15db)) (q (w 0xb4c28088211116 0x2bce1ad837895e3 0x48c00f4af58246 0x14ec29e8ad495ef) (w 0x14f621187628a77 0x11c425c4ad58e22 0x1f0c4114af9848e 0x1c8c1cf482385a6)))) (q (q (q (w 0x2bf653185a295f7 0x11a457fc29f0735 0x2c0e1af839e9603 0x2c1621787110ec5) (w 0xe82583c73f05c1 0xbc41704b098dda 0x2c3645b88289617 0x280e4c08a03003d)) (q (w 0x7a587c8971059 0x1c9c3474b118346 0xa641cd4b138542 0x2c5e23a82e0962b) (w 0x126c58ccadf1181 0x1c643c9872c9637 0x2c7e1e0872c963b 0x2c86136826f0585))) (q (q (w 0xe82591c7370ee1 0x1772592c6f30e02 0x20841694b278e7a 0x2cae17187bf1653) (w 0x2cb638785ff15c1 0x1d7a597c2a30589 0x6ac2ee4b318dda 0x9ec16345898b12)) (q (w 0x298c2d24b33867a 0x1f3443a88c1166b 0xb1259cc88d166f 0x17ac0e44b3b866e) (w 0x2cfe39483a0967b 0xe225a0c7e3092d 0x22e25a1c7cd1062 0x1d3c1b5882b9056)))))) (q (q (q (q (q (w 0x2d1608785eb0822 0x2bda5a3c82b0e9d 0x17ac3a74af7826a 0x28643d089da9693) (w 0xdaa5a5c4110806 0x19dc5074b4d959e 0x175c3bb8744969f 0x1d3216ec2dd05b6)) (q (w 0x29bc45945d7952e 0x2a5e22483848eef 0x8543e68847092d 0x2d4e5a0838496a3) (w 0x19dc4824b558892 0x2abc45a4b578d46 0x2d6629386b6955f 0x15245adc5d90c95))) (q (q (w 0x12725aec2110412 0x1f2c45f4b4d969a 0x2d865a3836896bf 0x10f430e87911221) (w 0x20c443a83850b46 0x2d9611288ee96c7 0x1f24463887d15f9 0xe1441a88370f8e)) (q (w 0x21e257ec4490c3a 0x2da64638b67915a 0x1b7c3708add0b46 0x217a57ec61d15fa) (w 0xed447a4b6b915a 0x2db61498afd11f2 0x2d7e41c8b5f0e99 0x10141a6838516ae)))) (q (q (q (w 0xaa41e082af11ee 0xe4418e890f11f2 0x1e3c397873b087a 0x1c6c5b689110f0e) (w 0x1e1a5b6c29304de 0x22b441a4b6f8e76 0xe145b8c8c7106b 0x5444774b738ee2)) (q (w 0x1cac5b68ad096eb 0x2dde14e88f496db 0x1ada5bcc8ab0f6d 0x2dee33a867b05fa) (w 0x1adc17b82fd058d 0x10540d481da96fb 0x9fc07182e114d6 0x1b45be8677055a))) (q (q (w 0x177c2f588ed09f6 0x223432c8653042a 0x243c2b2826f10b6 0x6a64858b7b099a) (w 0x3fc0d787450e05 0x4e421e88ef0426 0x23042d4877114ea 0x7c0d487cd10ea)) (q (w 0x2dec2cb858d09ae 0x23d415088f9120a 0x1e84487873116ee 0x140c485826f11f6) (w 0x15245b6872d0a16 0x131c276854d0a82 0x136c03486850d06 0x18743b587090e36))))) (q (q (q (q (w 0xdfa0d4c5b91202 0x19dc33d875b0b2e 0x10b41704b778506 0xa8457e88f896ff) (w 0x2dfa5c0c29309b6 0x2e0447a441b8836 0x6a62dc89010352 0x14040058b7910cd)) (q (w 0x84c11f8a9e96f3 0x194a54fc39f0422 0x1a942f38a7b94f6 0x1bec3c84b7f8dba) (w 0x53c4778ac508fa 0x23c4529800b11f2 0x53e09c891111fa 0xd7c3818779073d))) (q (q (w 0x1f1445a874e94a7 0x223c2f5840b158b 0x8540d1865911da 0x2e0636e82110426) (w 0x82c202821516a5 0x1c0c1ad80ff11ee 0x23bc5c0843d0ef2 0x7c52988f902a2)) (q (w 0x1ee43db814f0042 0x167c5bf850110ce 0x244447e89090272 0x15f42bd86e10af2) (w 0x20c42028b50829f 0xe3447b84810416 0xc741ad83e901fe 0xa4c3c88703087a)))) (q (q (q (w 0x1d3a2cfc8f911f6 0x2d4e32d8b5194f2 0x68c47685eb0816 0x1b741088213042a) (w 0x2e0e55b88309703 0x111c30f838d0cb2 0x2e044778b85844a 0x294c47c859f0ef2)) (q (w 0x1b842bc88fb0526 0x1d343bb83888b3f 0xfc47b8b57080a 0x73c0e6859b06f2) (w 0x84410981b30396 0xe7c47c8b8511de 0x73637d87430ef2 0xfd43e688b30e99))) (q (q (w 0x2bdc5ab83751062 0x23e41b18281071a 0xc741cb83e90552 0x7343c88703087a) (w 0xa4c137859f003e 0x1b8436e857911f6 0x1edc03a800a839b 0x13ec3dc88cf00e2)) (q (w 0x23b42668867047e 0x179c2f5859b0a02 0x216c446865b0bbe 0x85447e890911e2) (w 0x73e571837a80eb 0x1de41078b4300e9 0x3c407d80f90e06 0xa4c1c0817702ea))))))) (q (q (q (q (q (q (w 0x5de26b8b7a80eb 0x23e41cbc2a111e9 0x15f40a781cd00ea 0x131c2bc86e10af6) (w 0x1a4149826f09b6 0x244448086830d0a 0x1d62b288fb121e 0x10140a7c34d06d1)) (q (w 0x19dc13a828311ee 0x13ec03688f516fa 0x1334487882710b6 0x2d8a0e6c90b16f6) (w 0x23dc170834d0e86 0x167e485828304fe 0x1f1439788b50e99 0x10141a6885d16c6))) (q (q (w 0xdfc03688f709f6 0x19dc35b830116fa 0x9bc14e859f16ae 0x2dec266890f0526) (w 0x15940e687cd1216 0x165c1cb88f911ea 0x1a0c34284db16f6 0xd5c1bd41cd9216)) (q (w 0x1d40e68904872f 0x24443c9879b11f6 0x15245b6872d0352 0x140c28585330a9a) (w 0x1c242dc890109da 0x1a438d84db098e 0x168a03ac6830d0a 0x20c16341a98c3a)))) (q (q (q (w 0x69c2fd85dc839b 0x1dde1ac82e08b3f 0xe1242ec6a90ced 0x10c41704a53869a) (w 0x2ae43b84ae3883a 0x113c312865916af 0x82c1f5848296c7 0x1f0c3e04b6d8422)) (q (w 0x1f0e1ad81028f83 0xb1c33d82f716b1 0x2d661e082830cee 0xde423982f905c1) (w 0x2e061ab8a5906f6 0x1c0a5c3c11f003d 0x2b243294b8986ba 0x2e2e53a86251196))) (q (q (w 0x20dc5c6c89710f9 0x2e4607c8174971f 0xb82579c11f15e5 0x1cc43a74b9386ba) (w 0x189422c8b72972b 0x9d41b64b738e62 0x2e662b28658972f 0x125a5cdca790cb5)) (q (w 0x2e7e32a8b9d9596 0x2e8611980e311b5 0xdac5d1cacf092d 0x2e9e2b2865a974b) (w 0x19d44d9840513bd 0x2ea63a5874f0d46 0x19525d5cb510ca9 0xf142404bad958e))))) (q (q (q (q (w 0x1d0c18e83910552 0x13b42a487870f1e 0x9bc26387090e5a 0x16ac3c34baf80d2) (w 0x1e3a5d8c72d0dce 0x1a8c5a74bb38b56 0x1f1445a874d169f 0x26bc20284971092)) (q (w 0x276c1e082af046a 0xc741c884710552 0x1e1c3c7872f087a 0x1c2439684ed0a92) (w 0x9bc26385b9175e 0x294c4e44baf80d2 0x22d43a686a30cee 0x21243e687c51062))) (q (q (w 0x2ed62028497108e 0x246c5dbc09b01bd 0x125c03c840b11ae 0x1f343f388470312) (w 0x269c0a5838b1062 0x2edc46d4bb5976a 0x1f343f3818900f2 0xe2c5a28831123e)) (q (w 0x26a44df814b069a 0x8d45d04bb5976a 0xacc15a8bb5042a 0xb8415483c1055e) (w 0x10f418e839108e2 0x1e1c3c7872f0e86 0x14342a685410a92 0xa4c13784c709da)))) (q (q (q (w 0x1cb45d7859d00d2 0x2ed611f80e29743 0x1c6c34286831741 0x2ee65c785a89743) (w 0x19325d0c7091741 0x1e3c3c485490e82 0x1c0c2a483a29777 0x12041f683e90f0e)) (q (w 0xc741c882a9078a 0x2e84384872d1776 0x193c38d8baf0b3a 0x1a0c342806904de) (w 0x2e86384872c8747 0x2ebe18a82b30551 0x1d25ddc74305c1 0x2abc3a643a38746))) (q (q (w 0x2efe202849d177b 0xd3411a840516a9 0xf144d789db1783 0x9bc4e282a90782) (w 0xa844ca4bc38526 0xa744ca4bc39786 0x2f0e0348a1b1786 0x16a45c7cb8f0711)) (q (w 0x26345e2c14b069a 0x262c4d284db0c3a 0x2f2630e8bc4978f 0xa4c1d883bd178d) (w 0x263c57e898c9797 0x19625e6c29309b6 0x22543b6874d0da2 0x1f143e488c1116a)))))) (q (q (q (q (q (w 0x211c424884f0f9a 0x1a9c3a646d18e62 0x24e41698405179f 0x15341094bd19266) (w 0xfc43df882117a2 0x1c0c280874510d6 0x2dfc221844d0d2a 0x1db426085790af6)) (q (w 0x230445a85a314ba 0x223c3e687c510ea 0x14342998549111a 0x13b45b186590a16) (w 0x136c26382350aca 0x263c30e87310e8e 0x2086195849c8f7f 0xe541c783ab0f7d))) (q (q (w 0x1a0c0348bcd0722 0x269438d8bc31796 0x1db4369874c8f7f 0x1f343e288c1116a) (w 0x196424e888d111e 0x269c20285650da2 0x1874398823515fa 0x26fc5e289a88da3)) (q (w 0x1b4630e86d116ff 0x2f2e4758bb51261 0x6240c28079021e 0x20c44a787cd0fce) (w 0xe2430f854d0a82 0x52c1a68bc509da 0x27ac4ea89bd046a 0xf1415982b50da2)))) (q (q (q (w 0x2f0c3df82a10782 0x1a414984db098e 0x1efe3e587f08da3 0x1d438485b90da1) (w 0x109455443a38746 0x1b4612084bb0972 0x19623f8c1390311 0xe8c5d04bc38ad6)) (q (w 0x1c2c58f43a38e36 0x1ee43db800a963f 0x2f4e383867497a3 0x6125eac1a50419) (w 0x2e4c1cf4bd78272 0xdda5ecc26f054a 0xfb43814bdb86ae 0x9bc1708bd906ba))) (q (q (w 0x1f2c41c4bdd854a 0x2f7e1ad801e9073 0xb8252dc37914b6 0x6940ec4be1853a) (w 0x1f2e3e5882e97c7 0xe5a417c3430961 0x207416943978756 0x2f9e36e874a97cb)) (q (w 0xb825f4c8670a01 0x10641704beb8826 0xf0452d84198856 0xde41408bde8857) (w 0x2abc3a84a5b86fe 0x1bec1f381ce955f 0x229445141cf8d42 0x2f7e0d385dc9147))))) (q (q (q (q (w 0x62a5f6c7410c82 0x22dc3f44bef80da 0xf41bc4bf19052 0x22e019808a97e7) (w 0x1cb25fac2f906f1 0x2fde38287a1078a 0x2bae2248aeb152d 0xd8a430c8a510c1)) (q (w 0x80406d4bf981fe 0x2a5c36f8adc97f7 0x22343e688311182 0x7725fec2350cb2) (w 0xeac5ed4bff812a 0x300e425849a9803 0x196a602c07911a9 0x2962603c18b14ae))) (q (q (w 0x1aac33b4c098756 0x8d4115891e9817 0x303e36f8770981b 0x2a608ca710311) (w 0x8323d8c7b30f62 0x11a425847b38346 0xde401e8b869827 0xd5c1d584191802)) (q (w 0x3f607e8702970f 0x169a60ac22b0ca9 0x2e3e0a5834d171e 0x16a260bc46b0f11) (w 0x10f46044c198272 0x1a845dd4c1b8272 0x9bc1528b869777 0x9bc21582a8970f)))) (q (q (q (w 0x307612484b08857 0x1faa60fcb9103ad 0x308642588ad915a 0x309624d8c23830a) (w 0xe2a3f8c06d0fe1 0x2eb40d44c27888e 0x1cec3c44bad8c3a 0x2ebe1378bae9853)) (q (w 0x13b2615c1451275 0x138c4ca4c2d898e 0x30c62dc8c2c985f 0x30ce0348c2f985e) (w 0x30a46198bcd1349 0x1a1418e829d054a 0xc042194bcd8e36 0x30d64468b989867))) (q (q (w 0x44461bc0770315 0x1f1c00587eb1873 0x19643dc88910f6e 0x262c1698565103a) (w 0x1a5417082e312a2 0x110c22686a10e7e 0x298c0a487030eda 0x13042bc86dd0afa)) (q (w 0x21d446085a30b52 0x136c30e8c350f9a 0xaa41c783ab0d06 0x1c6c396806904de) (w 0x269403a82350e0a 0x2f3415483911852 0x1c14396806904de 0xe3e4c7871b0d0a)))))))) (q (q (q (q (q (q (q (w 0x2f2a40ecadf10e9 0x209c0c48a9d00f2 0x20c44a787cd0fce 0xd342b28389170a) (w 0x26f411a814b171e 0x13ea56fc9eb13aa 0x166c46c84cd00f2 0x18345e5c1cb047e)) (q (w 0x10f448e8b6d0426 0x2a7449d85790272 0x1da42d185a914c6 0x21d4460882910be) (w 0x22443e687c50f8e 0x159432c888d111e 0x2dfc57e8235134e 0x15245b78adf0c3a))) (q (q (w 0x131c276854d0a82 0xacc15a859d09b6 0xa4c1c782a10782 0x1cb403a868500d2) (w 0xe3e5e687050e36 0x23744918bb51281 0x2ff419a84030c4a 0x2dbc50d8aeb16aa)) (q (w 0x15042a4834d0aca 0x27144d782350a9a 0xa4c2dc89db185a 0xe3c03a868500d2) (w 0xad415983c10542 0x30bc382871b0e5a 0x2652159c069071e 0xc7461485b9178e)))) (q (q (q (w 0x2fdc1de83b10552 0x9bc38d872d0566 0x1d434280690526 0x306c53142b38e0a) (w 0x21d446081a90b52 0x1fc4071438f8c3a 0x23743f3823f16da 0xcac19a87cd1246)) (q (w 0x2bac14e88311696 0xd344ca8a5316aa 0x8d42a685410892 0x13b44d789c51282) (w 0x1a414984c713b6 0x16e4312861d0c26 0x26523f8c7930f42 0x1fc41508adf8b72))) (q (q (w 0x133427d47f18c3a 0x23540e580790b36 0x246454f82130c1a 0x2a7409c843d16ba) (w 0x16a453189370af2 0x20a442f87690352 0x1f143e388751182 0x223444788910f9a)) (q (w 0x136c2b2898b0cb2 0x142c15082350c9e 0x131c27685490a9a 0x1e844c741cb80d2) (w 0x1cac2dc89950396 0x1fc43c987050e36 0x72e15080750566 0x273c4f28afd1429))))) (q (q (q (q (w 0x127436c8658953f 0x20a43e28849111e 0x6a436e8a9d0eda 0x1b6620188751182) (w 0x247c575c56517f9 0x16e44e24b4b923a 0x2d5614987f115d6 0x10f45ae8bcb0425)) (q (w 0x24ec2bc8a630272 0x217c3b481a90b52 0x1f343e388751182 0x159432c888d1122) (w 0x2bac32784db138a 0x2f244ed485f846a 0x217a5bfc9bf1352 0x2bbc36c485f8c1a))) (q (q (w 0x2d5457589a70aca 0x2dfc11a885f1696 0x16e4276854d0a92 0x136c26387f10396) (w 0x1c1403a80690526 0x72e15987930f42 0x2f1436cc5b91435 0x2db23f8c29309b6)) (q (w 0xa7411f8ae3183e 0x1e42a689a511d6 0x414498860d09da 0x209c0c28189153a) (w 0x253c41887cd0fce 0x52c5c7861f0712 0x1fc430985b91436 0x136c26389d5069a)))) (q (q (q (w 0x1e84034829304de 0x8d43c98a4b137a 0xacc3a381cb1566 0xa844d247f180ea) (w 0xacc3c981cb0fe2 0xf0420d8a5a8397 0x1fc6382826f053a 0x2bdc3c98a4b134a)) (q (w 0x217e263826f00d2 0x263444688c3071d 0x265430e8bfd0cb2 0x8d4618856509c6) (w 0xa4c38d84db131e 0x16e454f438f80d2 0x217c1c782a10fe2 0xacc3d081cb15ee))) (q (q (w 0xa4c13784db098e 0x7a0e5c07500d2 0x1c041ad859b006a 0x9ec179837b058e) (w 0x7a159caf714b6 0xdec38182810b06 0x1844159877715ee 0x140c285850d0856)) (q (w 0x296c0e785b909da 0x1c6c150829d0782 0x1a457b870b0d06 0x2692159c4c704de) (w 0x1c0c3c88579175a 0x17ac17083e707c2 0xde448c82f90456 0xaa41ab8b87072e)))))) (q (q (q (q (q (w 0x9bc38d84db098e 0x1c2c341868500d2 0xa2c4cc438f933e 0x131c3818583003e) (w 0x2ed446a442b8e16 0x309c03c89370eef 0x1f243f388370312 0x52c43a887d0f9a)) (q (w 0x62403c87768fe3 0xe2441887cd0fce 0x1da42d389370dc2 0x10e44c782350fe2) (w 0x22c21587450f36 0x2bdc38584db06f6 0x26340a5899f098e 0x263c25582108857))) (q (q (w 0x231c53a8add126e 0x18742d488790f8e 0x1e440ba89a50e62 0x136c21586fb06b6) (w 0x15042a6850b1346 0x52c26384ed0a92 0x1952215c995131a 0x8cc3e68777911a)) (q (w 0x16a42ef88d510ea 0xe430e859b01be 0x1e4400f89a5007e 0x1bec380835b0116) (w 0x52c215837906ea 0xc7418a82a5131a 0x15241c782d505b6 0x2654276854d0a82)))) (q (q (q (w 0xa4c38d84db0b72 0x1c2c03a86830d0a 0x131c137806915ee 0x193c15989a30746) (w 0x1b841c4408b8396 0x1cac045438f8b4e 0x72c15989a30746 0x135c33d408b8c9e)) (q (w 0x1fc637085a68857 0xe3e4188875071d 0x217e24e8c210311 0x62a43cc47d0f21) (w 0x2d04529487d8222 0x28645e489d2933f 0x2a7e0348c2c94b7 0xe2421e813916b9))) (q (q (w 0x9d45a74385870a 0x75a575c3690e9a 0x165c00f8aef8346 0x283c5bd81770b26) (w 0x209c4598aeb07ea 0x15341c288310f9a 0x248c1208a9f0a06 0x2d1450a89db1282)) (q (w 0xd345e48bc116e6 0x1a4137864f098e 0x1cc43b587090d06 0x1d40e585b914b6) (w 0x38a1c2c4db0526 0x8544c688d90686 0x13ec32c806d00f2 0x15045bd84cd0aca))))) (q (q (q (q (w 0x273c26d85030a9a 0x131c276888d10b6 0x72c03a868300d2 0x153427648318e12) (w 0x2d1448e824116ba 0x24ec3708139087a 0x1da40d485a914ba 0x136c26388751182)) (q (w 0x1874398876b0c9e 0x20c44e44aeb938a 0x193c3d58aeb0f9a 0x72c52d876b00d2) (w 0x187426d829300ea 0xe162dc8385138a 0xcd4108823f11b1 0x213c24b849d087a))) (q (q (w 0x16a444a81390f92 0x5dc4e448318cb2 0x273c10981a3003e 0x1edc61c800a95d7) (w 0x179c28088670f72 0x1f243f588950cb6 0x125c425884f0f8e 0x4fc0a48aeb087a)) (q (w 0x27344ac89c10272 0x15944e98405046a 0x26c19f80e48f6f 0x1b403c88d9047e) (w 0x212c3e387eb0312 0x10f423b849705c2 0xcd442f47b9939e 0x83c11f88d900f2)))) (q (q (q (w 0x1ee4575817501f2 0x24ec41886150f6e 0x8d426d84c70ed2 0x15944e289d3080a) (w 0x1ede04d80e082eb 0x236449d8bbb047e 0xcac19a861f0f22 0x125c24e8659087a)) (q (w 0x21d43e68847111a 0x274c202823502ea 0x1d3a0bac565138a 0x20a445a836b0dbe) (w 0x196c44787b98f8a 0x5d448e810f0bd6 0x15242b2898d053a 0x14cc2a6854109c6))) (q (q (w 0x1a14034826f0a06 0x26fc20282350d06 0x16e454f417593a6 0x27543cd81750f8f) (w 0x1c240e580750e36 0x10144cf4175870a 0x1fae4478ba68f93 0x1d3c418c8b50f8a)) (q (w 0xb1c33b899890cf 0x1b413a832b0d46 0x6241b4849d0e9a 0x1f9c41388471166) (w 0xd340a5838f0f9a 0x2eea44ac405046a 0x140414e886b1656 0x27b44b48a13132a))))))) (q (q (q (q (q (q (w 0x179c2f0872b112a 0x10fc3c8872f10ce 0x136c3e4843d088a 0x1a14149826f0e36) (w 0x1d411a87090d06 0x15242718533080a 0x72c32787c70f56 0x2c3c1b5486782ea)) (q (w 0x19dc26c48958fde 0x38c06e82ad012a 0x177c11f8b7d0b36 0x196c4d188e90e56) (w 0x15342a0856500f2 0x1b449787c70a06 0x6140c48a9d020a 0x1f343f38827111a))) (q (q (w 0x187c2bc838f129a 0x28645c78bc50296 0x8d44338a470b72 0x1a0c14984db098e) (w 0x5d438481cb00ea 0x1cc2f38b7890cf 0x6140c4865b0222 0x75c04a8b10933f)) (q (w 0x273e2cb859303ba 0x277c0c08b970ced 0x1d2c26686a309f6 0x15944cf86511752) (w 0x209c42d888d1166 0x186c1c787cd0fce 0x52c30a86dd0afa 0xa4c26d8b8f178a)))) (q (q (q (w 0x1c2404580750d06 0x278c4eb895d069a 0x276a509c1cb13d2 0x219c5098a478b72) (w 0x2adc32d486782ea 0x286c0a58565071e 0xa4c26d87c709c6 0x22344cf4a1380ea)) (q (w 0x15f41c787cd0fce 0x286c5c7814b0aca 0x17843e3853309c6 0x1d414984db1426) (w 0x267e50489871492 0x9d427d818106d9 0x28d45bd8677099a 0x216c459874b0d46))) (q (q (w 0x19441c787cd104e 0x2f140a585650dba 0x140c2718a1b171e 0x2acc525899f0f8e) (w 0xd34433848d0f36 0xa4c26d838502ea 0x1c240e580750d06 0x2841a080e082eb)) (q (w 0x5940d2801f05c2 0xe162348b5d041e 0x131c498894f11d6 0x1d2a3e3c06904de) (w 0x230445a876d0d9e 0x223444787cd0f8a 0x219e30e87310ca6 0x248c4a0838511b9))))) (q (q (q (q (w 0xe16034826f098e 0xb8421280a103b9 0x83c00f81a50262 0xe6449b891902ca) (w 0x286034826f098e 0x24dc1ccc46916b9 0x159443385df0142 0x88411987c7070a)) (q (w 0x15042a482150456 0x131c276850d0a9a 0x1962050c64f00d2 0x18741c2c5a9158e) (w 0x15944d289950f8f 0x193c1cc813909b6 0x131c276854d0542 0x187c1c2439980d2))) (q (q (w 0x136c2b28937132a 0x26540a2893690cf 0x2d1448c486790ce 0x23063988bad0dc2) (w 0x265446085eb1231 0x219c1cc8241134a 0x136c3cd85b90142 0x5d415282a100ea)) (q (w 0x268c0ba82a1131e 0x2860ba82a10396 0x72c0ba82a11345 0xb5c3bc87448733) (w 0x1be43508bdd073e 0x169c4ca47798df6 0x21d4414836b0dc2 0x1f9c3f487cd0f8a)))) (q (q (q (w 0x1cac3bc8139030a 0x1c24341871b09b6 0x2a7c2858405046a 0xa8405083990b72) (w 0x20a603a81cb02ea 0x59407c81db1225 0x19dc00f82fb05f2 0x15941c2486789ae)) (q (w 0x136c26388670c3e 0x26545dd89990272 0x166c351864f0f56 0x1d3c3a685df0df2) (w 0x1cbc11a848d0e12 0x24dc3b4899490cf 0x267e26b89989183 0x267c2cd85df174d))) (q (q (w 0x223c4608165003e 0x22d43e687c510ea 0x136c26388671166 0x1be420282350e12) (w 0x1f1439587788f8b 0x2a7c2858829020a 0x1a0c034826f0e36 0xa9415087090396)) (q (w 0x2841cc807502ea 0x1da449b47c58b72 0x125c42387cd10ea 0x26543c8843d08fa) (w 0x8d4246864f0f56 0x1de43f48bd68f9b 0x1d3c45a872b116e 0x1cbc3e2810f0bd6)))))) (q (q (q (q (q (w 0x1a0c26d871b0f9a 0x142c38481cb0d0a 0x1d411a84e30a92 0xe661cc840502ea) (w 0x1de64ca861d1349 0x1f162c1835f0e05 0x1f3609081a30205 0x262a414c58306be)) (q (w 0x262a1ccc08b0732 0x28604583990142 0x24e41078b910421 0x2a2410a8221087a) (w 0x18742b285a90f8e 0x269c0a5879b137a 0x11dc3c84399935e 0x26c5dd82e10f8f))) (q (q (w 0x24e448d823f01ba 0xe1432d861f0bd6 0x1b403c88d70aca 0x8d457e8189137a) (w 0x1f9c44683991352 0x269c0a5838f1186 0xa740ba89af1376 0x9bc14980a10542)) (q (w 0x1a1403484db0e36 0x143404581cb00ea 0x138c2a685410a92 0x5d61da89a28143) (w 0x24bc03c8bb711d1 0x27a411a8a9d0312 0x1f9c4138471056a 0x230c4a682e10552)))) (q (q (q (w 0xe3c30f8743063a 0x2e3c5e287870f1e 0x274c5d78a510296 0x2864137829314b6) (w 0xe8c39689bb02ea 0x15042a684e30142 0x136c38d850d0a92 0x72c03a868500d2)) (q (w 0x1a461887090116 0x2742b840758b86 0x22e12780db01c6 0x372050cacb0cb5) (w 0x14942b841758102 0x2e120e5c0e301b6 0x69c0eb439982a2 0x219e5d183688747))) (q (q (w 0xfc61f883ef0e05 0x1d32276c54909d9 0x10d243ac6a7081e 0x1d0c3e348b587ca) (w 0x107e20f8bea8f8f 0x10ea460c2f90871 0x1e3a21bc43705ae 0x131c21dcbb309da)) (q (w 0x17162e28a28933f 0x2ec437384ed0f0d 0xaa2276c4c70e5a 0xc7427683b70792) (w 0x1a413785c5133e 0x13b62a48c30876f 0x9bc154831d0f1e 0x19dc50e45c580d2))))) (q (q (q (q (w 0x230c459874d0d46 0x27740a58405071e 0x240c4e38a0d1362 0x284e26d85bf133f) (w 0x284c525c5bf144d 0xa4c373872f0e76 0x296e55f836a9427 0x2ade24d87e30715)) (q (w 0x1a450984ed0f0d 0x171415783c5163e 0x1c6c341868500ea 0xe4421d44ed8b72) (w 0x1a4263871b09da 0xe4638d8ba10d0a 0xe4421dc5bf1451 0x1c6c3428075076e))) (q (q (w 0xede29386768723 0x1d421d44ed8cf6 0x1e1e611849c8b8b 0xda436e8275133d) (w 0x26c4202834d171e 0xe3c461882713ba 0x271c50689030296 0x136c14985c30566)) (q (w 0x1e4c513879b0d06 0x17143cc89970542 0x1c242dc80750722 0x18bc22787708567) (w 0xe4618f80c6871f 0x1d8437d82f106ed 0x30c10745c585ee 0x1e6605c80e28d07)))) (q (q (q (w 0x267e16a82d7090d 0x284e38d866d0d19 0x289e007800d02e5 0x300255fc6c305c1) (w 0x6ca575c35717e6 0x10941704afd8b02 0x18ec3c54b0f882a 0xd6414783769623)) (q (w 0x1a41d04b2b85ae 0x152c3664b4b80ce 0x2d5617d81dc969f 0x26e257bc4c715ed) (w 0x19b43444b738e12 0x12ec2338b0e96f3 0x136c3484b7f8972 0x23025c3c6b9170b))) (q (q (w 0x23061bd837907c2 0x2aa25c8c12706e9 0x2e5e25a84bb0682 0x1a325d1c6fb06f1) (w 0xe725d4c29309b6 0x6941f94baf854a 0x2ece2ff87649763 0x2ed6391846b0739)) (q (w 0x2c2a5dbc1a503ad 0x1743464b0b862e 0xdfc1ac8b0a9783 0x19ea1bfc4bb06f2) (w 0x1bdc3c44bc5806a 0x1ba437f8376978f 0x1ba437f837a9793 0x1f063e0800a9797))))))))) (q (q (q (q (q (q (q (q (w 0x2f3637386e5182d 0x121a5ebc0b90421 0x113c54c4bdd87c2 0x2c5e23d8b169533) (w 0xdea5f5c2db0871 0xa2c1bd4bf38e2e 0xc841ce4bf78e2a 0x1cec23d8789182f)) (q (w 0xc741d04c1b8e46 0x1dca60fc35714b2 0x307c5ee4c2f9632 0x2fd41bd4a5994b2) (w 0x3c006817897bb 0x5e64298850801f 0xd12428c3150735 0x2e0452c434585e2))) (q (q (w 0x29661ab8379183e 0x106a5c0c2fd0ec9 0x1c0a5fac3571836 0x1941ce4c1b81ee) (w 0x30f62b488ce9877 0x30fe213841705c1 0x1e22620c6911475 0x19b43434c438df6)) (q (w 0x119c42884b8988b 0x311e234839a90a3 0x2012624c2f70ced 0x175c52e480590a6) (w 0x312e398876e8baf 0x2c6a626c731071d 0x1e2a58dcc4d089e 0x313e5dd82e108ee)))) (q (q (q (w 0xdfc37d869b0ec1 0xdfe21184b506f2 0x1e363c686ef0f1d 0x29aa062c5530189) (w 0x1841c8478f8076 0xd8e138836280c3 0x1b221c8c6a10e89 0x1a7436546a18d3a)) (q (w 0x13ae26384ea8d93 0x19ba277c4c709dd 0x131426c466f8996 0xaa613782a889b3) (w 0x13c2155c26f0555 0x1a7436644f1898e 0x1ac634d86b08d97 0x1ada35ac69b0d69))) (q (q (w 0x1a6c35946b78d36 0xa3e136828e8d67 0xa42146c26d0519 0x1c2c600429184da) (w 0x1d1638e8c088d9b 0x2fe21cbc70b072d 0x9b45854a6b87de 0x2d3e34e8b4e9617)) (q (w 0x133a14bc267052d 0x12fc27044cf897a 0x1afe34a86be89c3 0x9e2335c6970cd5) (w 0x5ac580427984ca 0x2c061dc8b328d2f 0x302a42ec70d10b9 0xeac5754b338e1a))))) (q (q (q (q (w 0x10ae389842a95d7 0x17125fcc151184d 0x1c9c5ec45c5885a 0x73e37381ce97b3) (w 0x2caa34dc69b16f9 0x9245cb42df85be 0x29563878a549657 0x5da29dc62b0a75)) (q (w 0xc6453241778e26 0x2d663858b5894cb 0x2a4e7c4c5139d 0x1ed400547bd8f7a) (w 0x2e3dd800a8f6b 0xb4a077c7d701dd 0x206c16947bb9032 0xb4e40f82d28faf))) (q (q (w 0xf7a177c82505dd 0x218c28043df9076 0x206e43285009033 0x140240fc8690a01) (w 0x21b4280482590d6 0x1476437851c8a03 0x14fa41dc8710a7d 0x22042e9453f90e6)) (q (w 0x19ae44d866a8ba7 0x2002371c8a90dc5 0x230c1ef48019186 0x20ee461883a87bf) (w 0x1b8a2e9c8c30ba5 0x22943ea46e3916e 0xbbe45282ee8fab 0x14fa28ec8a50a39)))) (q (q (q (w 0x225c3f7453f914a 0x200e44b88028fdf 0x1ffa077c89701dd 0x22bc3dd47ff90a6) (w 0x206645788188f77 0x1f5a3dac8b10f69 0x22c440d47d79162 0x1f6e45587da9037)) (q (w 0x204a406c8ab1019 0x22ac42b48139156 0x215e455885890a7 0x2a335c8ab0cd5) (w 0x2274169400b913a 0x207e44e881e85a7 0x1f7a3e7c88b0f9d 0x222c3fc47df9116))) (q (q (w 0x216644588888ff3 0x20923dec88b0f79 0x211442148259116 0x1f4e42287d29087) (w 0x1f8240bc845102d 0x21143e847e1908a 0x202642288088fa3 0x7a284c509003d)) (q (w 0x131400f44c98992 0x21164b1801e898b 0x7a263c4c7003d 0x141400f44cb8996) (w 0x143e287801e8a0b 0x7a431c993003d 0x276400f486593ee 0x21ae503801e90d3)))))) (q (q (q (q (q (w 0x7a436ca0b003d 0x270c00f486f93de 0x21ce4fd801e90e3 0x7a440c8ff003d) (w 0x26b400f488993e6 0x7e490801e9117 0x144200ec01d0a21 0x4c288489792ce)) (q (w 0x6600c85108027 0x19ba288c97d112d 0x9c4535466f84e6 0x21161318844912f) (w 0x1a5a265c2730995 0x1c2c5754697875a 0x9ae135866a9137 0x2192335c95310c5))) (q (q (w 0x257c434486392e6 0x21a64c2886a90cb 0x21ba435c98910d9 0x256c438486d92d6) (w 0x21c64bb887290df 0x2222439c8f31101 0x255c445488192de 0x7e48b801e9113)) (q (w 0xe6a2e2c7110b89 0x8945b1488b97b2 0x229600a8a64913b 0x280a454c23f139d) (w 0x290c0098019003a 0x58c0ad8a029157 0x111c0a88386915f 0x22de393868c9163)))) (q (q (q (w 0x20e41c348c38542 0xc043b148ff919a 0xd224b1c6b51243 0xd6c1bd4349862e) (w 0x2c5c57d49678506 0x1e2c192848092e7 0x2f424bec73b16de 0x16942d4857d09be)) (q (w 0x113c22389d49327 0x270e140837a935b 0x1d7a4e7c71106ae 0xa84344496392c6) (w 0x27be23784b893b3 0x12e24f9c6a314a9 0x18343b149f788ce 0x281e11a8ba693f7))) (q (q (w 0x282e18b832301b5 0xb7c1ac803d06ed 0x171418b82e105bf 0x29961bf84bb096a) (w 0x1d943b182f7160d 0x2bae39d878a94d7 0x2996211871114c9 0xb7e1ac82df06f1)) (q (w 0xd061a0833b05c1 0x2c8a57dc13d17a1 0x158c2804b078c2e 0xd645d845638aba) (w 0x18fc2c2859e9647 0x59c081459f8e7a 0x47c0d1835b0b0e 0x290c1a088e6823f))))) (q (q (q (q (w 0x2c3f245879302 0x94c48e415782ae 0xd541c347e591b2 0xe7a5bec13d16c7) (w 0x185c32a4b9788d2 0x2754238893a97b3 0x11a4235894e9803 0x11c44a54c019802)) (q (w 0x302e31e88aa9813 0x842613c73f0ec5 0x2c3ee4c51816a 0x2f662f18bd88fbb) (w 0x247a629c5290155 0x1d8a62ac8db047e 0x17dc4554c578a56 0x1cec56b87630a56))) (q (q (w 0x191431f88aa98b3 0x317608387bc98b7 0x4c00c801d10c9 0x31863cb8aea98bf) (w 0x2d4631c09b01b5 0x114e229877098cb 0x1c0a57dc14715f5 0x9044694c6786b6)) (q (w 0x50c1c34c6984a6 0x1dc454a87e698d7 0x20e454a8a8698db 0x2912543c899111a) (w 0x31be34986990e9a 0xf5c22e82d31081 0x31c639a874e88bb 0x31ce0b3816d1405)))) (q (q (q (w 0x106a63ac47d15d5 0x31de137869d0642 0x31e618583090715 0x45a63dc3fb18e1) (w 0x15645f447dd8fba 0x1c442118bda98fb 0x41c2f84c7f874e 0x2fa440f8bd1110a)) (q (w 0xdf437d87629903 0x1a6434a876c9907 0x320e3888c82990b 0x1db2643c57f0b35) (w 0x322631086590a6e 0x4c00e801910c5 0x32363d7878a9917 0x21a2647c4cd190d))) (q (q (w 0x10f43b84c91826a 0x32560b783a49927 0x1dba4f2c9e518bd 0x644364c5f8e72) (w 0x285650a801d0026 0x325e4238a950ee1 0x125a64cc84108bd 0x15fc2da4c9b82f2)) (q (w 0x325e64b8496993b 0x327e456884b092d 0x126a610cc210315 0x17ec4554c2f985e) (w 0x1cfc3b345fb8c1e 0x328e30488aa9943 0xe2a652c5131155 0x1ae43b64c119822))))))) (q (q (q (q (q (q (w 0x29d65b88a74994f 0x1c2c5ed889b051d 0x4c26c428f8756 0x2ef65de84969953) (w 0x32ae31086171049 0x32b6310861717d1 0xdda657c79315ad 0xdea658c27104da)) (q (w 0x295c32c4cb38df6 0x29bc1c34cb58316 0x2abc24e4cb7908e 0xaa2557c4090d4e) (w 0x32e634686870642 0x19ba601c8ad1805 0x315c657466f8d3e 0x195455c876c98af))) (q (q (w 0x32ee398876c995f 0x38265ec09d03b9 0x2fd41474cbf8172 0x11e45d7428f8756) (w 0x330605a80da975f 0xa3c3b082fd0d99 0x1c2c3c9873b17ea 0x50c4a0428f8756)) (q (w 0x2fd62a286ca8d9b 0x330e0a18447070d 0xb02662c52709b1 0x111c0f44cc78546) (w 0x188c32c4cc98286 0x333614c839c9997 0x1a1c667c2b30d11 0x1d32668c7190ed6)))) (q (q (q (w 0x16cc6164cd3880a 0x6d22a4c0670a92 0x8cc5e145b381f2 0x335e339859a99ab) (w 0x384071802f0155 0x121416d848899b3 0x154402f80c6890b 0x1e8c388837e80bf)) (q (w 0x12263918c2886ff 0x16922a8c05b1781 0x2b1c2d24bc18dba 0x231266ec65519b7) (w 0x104452e8731158a 0x1e5c6144ac58bd6 0x338605c820899bf 0x1d9a5cdcb9b0ea1))) (q (q (w 0x10942584ce38d56 0x339e38d872c99cb 0x33a634380750d11 0x33ae112861f0cb1) (w 0x1692676c66d0ced 0x19b45e94cef94da 0x305e1928c1699e3 0x1d12679c2a71425)) (q (w 0x30ee1ab871d1876 0x227444686dd19dd 0x153c364489d8cb2 0x1b0c6218bb499df) (w 0xd043684c43854a 0x18345554cf5882a 0x2d5c32a4cf78852 0x1c6c3368ce896af))))) (q (q (q (q (w 0x4fc0a487c099f3 0x33ee5f485011326 0x20ea67ec2f70965 0x29b435d84dd0a76) (w 0x33d4595453b952a 0x2cae38c8aea9077 0x33d612483410961 0x33fe019803901b5)) (q (w 0x2c2a680c79b0f15 0x752681cbdb08c2 0x33720fac1f503fe 0x178430a81ff8af6) (w 0x2e9c53c87509a0b 0x169a683c5e70d4a 0x19b43814d098296 0x612686c7071a17))) (q (q (w 0x8d40c24d0f821e 0x18742248a889a23 0x1e4c4eb8a091a27 0x1304684814b0f42) (w 0x1ae467c4d15897e 0x34662e188fc9a2f 0x2f0a68dc3270421 0x100424e4d1d8446)) (q (w 0x18dc3c64d1f8662 0x348e17e828c9a43 0x1a42692c4290ec9 0x18343b34d278d82) (w 0x109c3b04d298e1e 0x34ae355870d0e76 0xdaa4f6c5b913d9 0xef41bc4d2d904e)))) (q (q (q (w 0x31ae1a68c6a9a5f 0x2802595c7931655 0xcac1604d318b86 0xda424e829304ea) (w 0x5e41a68405171e 0x1efc0c4806d0f96 0x12fc2608d0910fe 0x32dc24b4d338296)) (q (w 0x2b763988adc9a6b 0x19a2635c45918d5 0x149c35a4d3784ae 0x200e40188369a73) (w 0x50c661844703ca 0x34f60b685b49a77 0x313a69fc6ad0519 0x24fc3eb861305c6))) (q (q (w 0x8d4458843f070a 0xa5c1e2881113ae 0x259436185651322 0x1c4fe896113fe) (w 0x20e41c3830d0e36 0x12fc2608d0910fe 0x1bdc66840078296 0x259603c8188927f)) (q (w 0x34224fec70b1a5d 0x34ca697c4c1097e 0x34ce4d588fd046a 0xdaa6a0c61d15b9) (w 0xf0c1624d43869a 0x13942da4d4580fe 0x1cfc2ed81b289cb 0x13e627c83848bb7)))))) (q (q (q (q (q (w 0xe1a6a3c8391985 0x19a26a4c1e51006 0x87c24b4d4b8c02 0x2226a7c4471a9b) (w 0xc0c35b4d5180b6 0x3556336867a9aa7 0x33da29ec7a30a79 0x1d042ee4cf78e1e)) (q (w 0x2740ec4d578c66 0x2f3e2048bce9ab3 0x356e1a68449070d 0xc0435b4d5d8296) (w 0x35862df8a009abf 0x1c1c2861d1411 0xd345c7814b046a 0xf144d588fd13ae))) (q (q (w 0x33e43968b1f0792 0x15944fa89f90e36 0x27c44e084c1097e 0x1c244f689911ac2) (w 0x1ae467c89f4800f 0x2e34465876d13f2 0x187426084bf0b46 0x28243988d6113e2)) (q (w 0x1c3d08a050f36 0x359645186da9ac7 0x1dac3d58d151a31 0x27040038d6113e2) (w 0x10141b44d159ac6 0x27046978d189acf 0x170c5ac8d329a33 0x27e44c889f50cda)))) (q (q (q (w 0x21ec43084fb00da 0x1e4c50285651a32 0x358c4eb8d151412 0x270425e89ff097e) (w 0x27b40038d6113e2 0x12f655d8772800f 0x21ee33d859706f5 0x270638583bd0e59)) (q (w 0x1962003c0071401 0x8bc24b49d78c26 0x27d630f865493e3 0x125a4ffc28319d9) (w 0x18045704a058806 0x345615082c29577 0xe8268cc46b0735 0x4b45f94d2f8542))) (q (q (w 0x12fc30f85a297e7 0xd2c1b54d338982 0x2b5e67e8ad69ac3 0x33f61ab871506f5) (w 0x1c54141811b06f5 0x1a245a7868c9ac7 0x21e639188789ad3 0x35ae391847d0749)) (q (w 0xde26b6c1af07e5 0xa0c67e4d6f8752 0x165c33d4d718752 0x35d620284969ae7) (w 0x2c8a6bbca8b0711 0x2740ea4b2388ee 0xc6c36546058c0a 0xa0c1ac83769af3))))) (q (q (q (q (w 0x2b9619b8ae49af7 0x1a1a6bec7270739 0x1c946164d7f8e3e 0x14026c0c6890d16) (w 0x2e226c1c51b0b96 0x115c5784b898e4e 0x19b44614d8588a2 0x2d9611a8b649b0f)) (q (w 0x32861708ae31941 0x4c00c801d10e5 0xfac0d9490b9216 0x122658b84889b13) (w 0x29bc0a58a8b070d 0xf841704d8b94da 0x1d8c3af83011b1b 0x85e10b8d0e9b1f))) (q (q (w 0x364601e80310579 0x2d226c4cd890415 0xb025a4c7310822 0x364e041827d067e) (w 0x36565f2880d04f1 0x1b22176c2ed0ea1 0xda26cbc3270aa6 0x29dc586840f05da)) (q (w 0x366630e8b3485db 0x16fc4b64d9b8892 0x9941348d669b3b 0x98c3858a589acf) (w 0x211252cc71d12f6 0x259e03f808512ce 0x1c746cfc7a11381 0x41409c8a589b43)))) (q (q (q (w 0x29661d5818b0312 0x226a6d1c4db0b51 0x59414c88450836 0x24cc3a28c3b073a) (w 0x1b74531838f087a 0x98c5368a950b4a 0xeac38e835712f6 0xde407888449b4b)) (q (w 0xe7414c841b1136 0x25ec13187451876 0xeac38e870b06ae 0x6ec06484989b4f) (w 0x1dca059c0b3033e 0x19646d3843d0daa 0x32630e8da5111a 0x14043fb87d30165))) (q (q (w 0x145429c85cf103e 0x2400286590caa 0x25e44b082d1059a 0x201456481e903ca) (w 0x89446688cb02f2 0x36444e740058c4a 0x2ce02c82c48013 0x1e7c4b680050191)) (q (w 0xeac38e870b0e5a 0x25a4478821f000b 0x2cc422816902b6 0x254409c83ab0012) (w 0x11ec4ae8933130e 0x307c23c831d062e 0x10f41d5871d08ce 0x121c00282de8013)))))))) (q (q (q (q (q (q (q (w 0x4e421e848d043e 0x5ac499816311e2 0x3c4422817112d2 0x1c2c1d5835706f2) (w 0x25ec004841b1136 0x2572002c76b04c6 0xa3a002c0051b42 0x106c1bb8b1704f6)) (q (w 0x1c2c131897b0012 0x306a059c3ab06ae 0xb84422866f07da 0x98c13d829f0542) (w 0x1c74385835712f6 0x141d089510193 0x226c1bb871d130e 0x25ec004841b06f2))) (q (q (w 0x1c2c1d5835704c6 0xa0c4a840058166 0x2420d8377000a 0x1c2c1ab897b04c6) (w 0x4d442240058756 0x146d389508013 0x5ac0978844800b 0x87c1148933122a)) (q (w 0x327c0c240b381e2 0x2cc0828139025f 0x260c09989150816 0xeac61d843d000a) (w 0x2962059c0f10012 0x212c16288ad00da 0xf8458b84971616 0x25ec131839d087a)))) (q (q (q (w 0x12341d5871d06ae 0x19bc07e41bb87ea 0xa641508845039e 0x35c414081bb00ca) (w 0x8d438e826312a2 0x2f741bc85bf12da 0xeac05983970e16 0x340c16240b386ae)) (q (w 0x211461d805900ca 0x25ec44d837901e2 0x3f61d5870b06ae 0x3f420f84671999) (w 0x98c059895d12a2 0xeac38e835712f6 0x106409188c08167 0x307c4bd841f0e8a))) (q (q (w 0x2cc002870b04c6 0x241d5871d06ae 0x106446083a1053e 0x14385841f06ae) (w 0x2cc60f82630e8a 0x25444bd83ab0e3a 0x254414180c8800b 0xde444d83770742)) (q (w 0x307c3858357000a 0x2cc3a283ab0e3a 0x262e188f0800b 0x4d44e14005800a) (w 0x3e40b940b38e2e 0x86424b40c9853e 0x6ee54a8a6281fb 0x25fa0e7c2a516f1))))) (q (q (q (q (w 0x2b4c2d24005800a 0xa3e380837a84c7 0xb7e30186b50ec1 0xe221cbc5bf12fd) (w 0x1bd443d43ed8296 0x25c41418ba10de2 0x2cca243c3c10e22 0x16e44b44499850e)) (q (w 0x25fc24389508a73 0x366c0a588f0890f 0x25b42dc89690b86 0x233441b8b8d072e) (w 0x99c1348a971072 0x261c4bf800512b2 0x121c3d0897e872f 0xe5c3c9897e8c07))) (q (q (w 0xe5e243860312ba 0x121e2248b710edd 0x180e3c886f90b69 0xfb2337c71b12e9) (w 0x2d621f6c26904ce 0x624082806d1796 0x8d441b87ef1a22 0xf041cb897b07da)) (q (w 0x52c2df896d0506 0x144ac85b912d2 0x1db468b89748dab 0x1f4e30e876c8ec3) (w 0x1e6c4e048458e62 0x233441c838890f7 0x23c40a589710ec2 0x256413482670b86)))) (q (q (q (w 0xe5c4c18731000a 0x25b42dc89690c3a 0x64c4b340058b7e 0x1b543368b5911e2) (w 0x25444ba89710782 0x2574385839712f6 0x144c3871910f6 0x64e2f5865a800b)) (q (w 0x3602002c00512fd 0x35ea1cbc68b0a82 0x1b561dc87150826 0x30b244dc2270315) (w 0x24ce34488c18a96 0x19624b3c5c312fd 0x2d9c56485a902fa 0x361c46388cb09b6))) (q (q (w 0x25c44a889750ec2 0x1e6c4c385650c3a 0xdb42df896d0e5a 0x144aa8b0d04ca) (w 0x25a638e870904d2 0x25ee0028d6712a9 0x2c344bd896912b9 0x270e49988c292d3)) (q (w 0x259c478896912fd 0x25a41d6895092d3 0x25a6586897b12ba 0x1e6c4c3861d0ec1) (w 0xf14337872d12e2 0x25444bf87091b3a 0x52c1c48839119a 0x25ec4ae896912b2)))))) (q (q (q (q (q (w 0x9a4133896711e2 0x8844fa4967961a 0x25ee1e2895092d3 0x1c64384879b0e5a) (w 0x273c6b3895c939f 0x261c002895512fe 0x259e58689670e62 0x140252cc5230ce9)) (q (w 0x178422f861b1086 0x33ac24b86591a0e 0x10141f68235140e 0x21144c389cf12ba) (w 0x15944b88cf90d72 0xb4416685bf12da 0x144aa897912c2 0x231444788331092))) (q (q (w 0x244ba897f12ce 0xd741ce42cd92fe 0x210e3e5836885a3 0x258629783030d69) (w 0x260c387866f0e59 0x1e844bd866f859a 0xda24b3c2cd1306 0x1cec3b1897987ea)) (q (w 0x24543068d9b130e 0x2e344668d11021e 0x20dc41c8b0d0fde 0x9a41f6814b1066) (w 0x1c3c002895504ca 0x2542002c2cd1306 0x23c40028959076a 0x16fc4b6866f0b86)))) (q (q (q (w 0x166a002c96712ba 0x136c0d442658df2 0x25c43b08d870dba 0x29b454a895112ea) (w 0x2ff432c8959111a 0x261c30e82670aca 0xb344c180050f26 0x25b44b3895d046a)) (q (w 0x1e62002c0090b7e 0x14542f840098672 0x14d436e81a884cf 0x1c9c0e742699912) (w 0xb361ae8bb0839f 0x98a002c00512fd 0x14e21f6c5a9170e 0xe443814005800a))) (q (q (w 0x14e61f88897034e 0x23f2002c00512fd 0x130c135466f9a62 0x17e102805e84d7) (w 0x30ea102c52f1aa5 0x1e5c69544c38756 0x1e6638c887a8ec3 0x2eba43dc71b19d1)) (q (w 0x1c6468048f18e4e 0x245638d8d0c91fb 0x181229ec7110a79 0x1a4c6c1460584aa) (w 0x255638a8d7a92a3 0x33224acc3bf1ac5 0x1cec62b495d843e 0x229628588a492cf))))) (q (q (q (q (w 0x310a4b6c70f18b1 0x87c69d49718e4e 0x25ee1988aae92eb 0x323229dc62b0a75) (w 0x187444e497f8e3e 0x15dc2818574913b 0x1a2c378868e8aeb 0x1a2e1ad89588aef)) (q (w 0x25c2347c79312cd 0x156c29d447b88f6 0x140868c5c8a77 0x320c37c8cd6821b) (w 0x10bc30687630eca 0x34e42cd49598266 0x320c3b286f905fa 0x1834099842f160a))) (q (q (w 0x25840ee49678e1e 0x2dba4b8c76512c3 0xed439649838f2a 0x29b46bb49878e3a) (w 0x4fc2d349cf94de 0x1c8c63a4aaf8afa 0x2c165178c8a95a7 0xb0a5acc13f0b49)) (q (w 0x18c25bcc07f053e 0x6ca40dc81b110e 0x2e1e1088213047a 0x2e860a683550711) (w 0xb1a5d7c3110d7d 0xdd40428bfd894e 0x306e1dd812d0502 0x28be25c8a2f15c9)))) (q (q (q (w 0x4451784a9058d 0x127c1634a2f8502 0x127c1ac8a2e893f 0x306c14083750166) (w 0x2141408bcb0856 0x166a059c3bb025a 0x141428784c50c22 0x189430f8a1a893f)) (q (w 0x250430e894e945f 0x290c5724a2f945e 0x307e2f58b9a9837 0xaf261dc5c31461) (w 0x1c0424f80651836 0x1a2c141837b04e2 0x4b438b818f1876 0x108c2e180b30776))) (q (q (w 0x65a209c4210826 0x1c0424f807f17fa 0x1a2c141837b04e2 0x2cc1dd812d0e2e) (w 0x104e20984210846 0x1c0a24fc6c30aed 0x28c2345c77b0eea 0x280a209c5c30826)) (q (w 0xde41ad85c31a8a 0xcdc1dd812d0e2e 0x170c14d8a028ef7 0x4b41dd837906b6) (w 0x1b0c3c84bfd8e2e 0x2cc5fe877a9837 0xde41ac8adb0826 0x4b420983bb06ea))))))) (q (q (q (q (q (q (w 0x2b1c2d440b38e2e 0x18bc22c8b348827 0xa0c50e477b82a2 0x2b6e2e18a24958f) (w 0x1c7c348869d157d 0x2ff63c98b6e957f 0xe6a61dc6070ecd 0x2ed2621c469075a)) (q (w 0x35ba62bc3ad0542 0x11fc3414c5986ae 0xd3465b84948d07 0xbfc6c64c5d8892) (w 0x2b9c0ea81d70646 0x189c3b642ff841a 0x18a42d24ae78e6e 0x18ac5784629828a))) (q (q (w 0x2b4a63ac0050c4e 0x1bf42cd4c898f2a 0x87c0c44c8b8dd2 0x196428a8654991b) (w 0x1ec600287b0993f 0x1ed2005c0050015 0x143e047b5800a 0x2f460028bd08f83)) (q (w 0x2ca23dec0050f79 0x144114b29800a 0x2f960028be49047 0x1f5a3ddc0050f75) (w 0x1416947d7800a 0x264e002899285a7 0x2bc20abc00502ad 0x146404af1800a)))) (q (q (q (w 0x1f7600287dc9903 0x2bea22ec00508b9 0x1467d4afb800a 0x33260028d84996f) (w 0x3532002c0051b29 0x16ec50b4ccd889e 0x170c4804ce9921a 0x34066748cfb8b72)) (q (w 0x280a681c99f0521 0xe82686c119024a 0x8945d24d2b915e 0x34c62278625181e) (w 0x34ee3de8815052d 0x99c442c81f1109 0x353656783689a8b 0x7940f3804d0f81))) (q (q (w 0x99c08981b90216 0x14dc28088191106 0x1a5432a8659193e 0x213c56488471002) (w 0x89424b8a010373 0x18945838a5d0ee6 0x2ca20f3cd31089e 0x34cc4f642678f7a)) (q (w 0x125c42381b914da 0x29745838d3103ce 0x18942278773044a 0x79e53f83a08373) (w 0x233229bc66d13b1 0x113c0dc86959936 0x1ef440741b9844a 0x1c644ea49d984f2))))) (q (q (q (q (w 0x2ff24f6c9870e5a 0x27544e98b078e32 0x1c6438d8a3e97fb 0x4c00c88809937) (w 0x1402698ca23003a 0x2a3c4774d338f82 0x10f4235847111f2 0xb1401982be9aa7)) (q (w 0x2cc637d8b309ac7 0x359e181830103b9 0x15dc5f0c26f17c1 0x4060808afc9adf) (w 0x2bf640c88830bdd 0xda41b5802b13b1 0xa26144867893b3 0x5526b8c4dd0b45))) (q (q (w 0xb6c21941558f6a 0xea45ed4d7785aa 0x186c30a8be897b7 0x2e4e14c8b929af7) (w 0xed438e839b073e 0xe6c5c989729b03 0x360e58b87909727 0xe1a697c7271a5d)) (q (w 0x14da6c2c34d0296 0x1746164d8d8e4e 0x1a2403486869b23 0x367634f869d1b2b) (w 0x62269ec4e91a79 0x1a9c5784da1843a 0x369e3f782169b4b 0x288a6d4c129032d)))) (q (q (q (w 0x367443d8c2d0b7a 0x1a7c286869d0d0e 0x273a286ca390e36 0x52c2d445bd8296) (w 0x1a7e389867c8d3b 0x288e1d284db1831 0x290a51cc7270d22 0x1b84684450d8a1a)) (q (w 0x9ac3714a438712 0x25426b804084d7 0x306626b867c8dc7 0x337a6cec14d0b49) (w 0xdc0eb4cdf8e3e 0x1bb41ce403783b2 0x10f409c83a49b57 0x36be11a849a9b5b))) (q (q (w 0xda2421c8431199 0x1bd41bb4db18696 0x2d046c24db38dca 0x36d62df87aa9683) (w 0x194a6dbc27506dd 0x36ee2b28db98c3a 0x23fa610cc210939 0x36f654488ff9516)) (q (w 0x2b76224814b15ba 0xdaa6dfc03d0519 0x187434e4dc187ea 0x370e0848d328d3b) (w 0x160c1af81650f99 0x19642f085628f9b 0x5243e04dc58caa 0xffc3a64dc7827e)))))) (q (q (q (q (q (w 0xcc424a4dc98e6a 0x8d46ba4dcb8812 0x30562f58c149aeb 0x52c02580491485) (w 0xa5c3eb88109487 0x11342218b289b9b 0x1e8c3038d248887 0x374601d81dc9b9f)) (q (w 0x22c26e9c5df03ad 0x375630f81511516 0x2f926ebc15317a1 0x1f6408a4dd9887e) (w 0x159432947d98f62 0x322631d8c889bb7 0x1d326eec2930d19 0x6941044ddf8e6a))) (q (q (w 0x377e1fd8dde9bc3 0x12ea1d7c3af1a31 0x1a3268cc4230f46 0x1ce42294de3854e) (w 0x1ce605a806a88a7 0x2f926f2c7230749 0x1d2a6f3c4410896 0x154c3c84de98dbe)) (q (w 0x11ac6304deb8422 0x5340774c618e46 0x1c8c235878a81df 0x24604881c49bdb) (w 0x260e38f86c31305 0x125a5b1c14d16c5 0x11920e1c1c3037a 0x143417044658a1a)))) (q (q (q (w 0x2aa62868aa885c3 0x222a0bbc50d02ed 0x1434368488b8a1a 0x2b8e2868ae28da3) (w 0x2dea20cc50d0831 0x143420f4b7b8a1a 0x2c3e2868b0e883f 0x2c2a5bfc50d16fd)) (q (w 0x143458b4b0b8a1a 0x30fe2868c3e962f 0x313a20dc50d0835 0x14344b94c4f8a1a) (w 0x4e286801292e7 0x29aa532c50d14c9 0x14341a04a6b8a1a 0x6628680188683))) (q (q (w 0x32a200ec50d0039 0x143467a4ca98a1a 0x20ee286883a99eb 0x12226c7c50d1b1d) (w 0x143457244898a1a 0x32862868ca095cb 0x360217fc50d05fd 0x14346c14d818a1a)) (q (w 0x35be2868d6e9b07 0x2e4a5f0c50d17c1 0x3a40aa450d8a1a 0x4c44441558cde) (w 0x2e4e0b5839a9113 0x21ba6f7c4451651 0x21a26f8c013003a 0x9044684df3803a))))) (q (q (q (w 0x169a62acc550492 0x644444df589b6 0xcf42324889803a 0x18c26fbc4b50976) (w 0x12c227ec4fd09fe 0x19aa27fcaa915ca 0xb7a318c013003a 0x2b9453586d50e7e)) (q (w 0x108c68c83370b8a 0x118457242df8e22 0x27da2e2c4bb096a 0x171420b8c3f15ca) (w 0x1b5623f82e08b8b 0x5740608d890421 0xe740f580c893ef 0x1434170835d07e6))) (q (w 0x10143a840c98e46 0x346636f83688a1b 0x362600980191be5 0x37ce1fb84011651) (w 0x169a68ccd190e9d 0xdf989be 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3910970977696532963332),(3,1491011),(4,62870599741582824055120008),(5,1805979735667294212),(7,963870386419851397),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(27,8117414157133615939717),(47,122607224676495),(48,113260906135695),(58,1121523314164293729),(69,554659403773521579766935830664),(72,386605299501656585157741767432309592686596),(80,1445708812874547232),(89,1008912431551160473),(98,131401304367238),(100,23295470229424360649535758198577519712467219128472),(119,1062178850868946647605405974547),(126,11806208975238779363357),(128,116010960257179),(134,14942159953224739758086),(143,968373436358566035),(151,19647332235236435579551764),(167,1387141674270367780),(170,16321605477540953281576964),(171,212945636025492529259076435972),(186,62870046267194771252543621),(187,1135033015347019909),(188,3547457),(201,12987070831176628568093),(212,12618144956902162448454),(220,4685909879624235917343),(221,1860056471401291838),(225,11806335077677747380245),(229,67707446749699107198189704),(230,6789194545579271790725),(231,1071983720276615343),(243,74357719596911461265621142),(250,67405731727066671241920652),(255,29319919527921814218211350),(258,16913375373),(267,10330415389101976133654),(305,115465033918161135642271766),(306,1130537661654139028),(307,262463237744553761983627837444),(308,7748752081750438496603893685411872),(309,1878219305859563570),(316,160531650748420),(324,1062975419295572101),(326,810742502202318980),(327,9002961468658854166676),(328,1026919682631049348),(331,161631296610310),(340,819750800968704134),(341,1035927981531652230),(345,1121523314164293758),(358,75564874335441879613825181),(360,9076653871010986516646),(361,1806001728584532012),(366,1157563659545469103),(367,5192923324203904656246786831433888),(368,102266259734690),(374,15385147558008279416877),(375,128452353101016640017170444),(383,36890539414285154468593473806165786772),(416,869296994543485073),(418,864788446912512165),(420,864796143695265936),(433,837769598330101906),(442,846777897163456660),(447,626465669077027716290032435348),(450,29319919505397767626555414),(455,14093884496542821785631),(456,1144052860663316666),(459,8781690634858510205062),(460,240186664709712207524212817951),(461,855785096552431766),(465,66499000599473590939918484),(471,9408708772936409096342),(475,9003042556543501901988),(483,12416393280),(494,1270082716897075218),(495,124826092160020613624643610),(502,63477573991950504935607605853692813334),(504,9076897086833086128283),(521,1589822351347335190),(524,851279847053607069),(525,1139514621721690274),(527,869298644079460514),(533,125909249327237),(539,1135012671898681500),(541,139654687866976),(545,14905541226988472623148),(553,1720444882952609823),(558,311992928795602618697247981598),(562,1148524020670759074),(573,77380661335251488196714671),(578,1144019871287656606),(579,11474446838077608960055),(580,77380661434355418943291554),(588,1139536614974202029),(591,1148544911861473446),(606,38387453493361538668937248),(609,1121500773102297223),(610,887298196832829572),(611,896305396087570564),(612,950348591616016516),(613,124804368744580),(615,178125984538628),(620,125358017388676),(624,1468220762757849094),(626,74357129229057803783684231),(629,126458200178887),(630,1099004218328064164),(631,126457663250566),(632,126458200121478),(636,29319919505392267518197769),(638,12913288357932668919838),(639,3914970575181383483416618820960415),(640,15053020595190753755202),(642,923326993851793540),(644,932334193106534532),(646,14020088505352482988085),(647,986377388634980484),(648,119860593524899),(654,128452353245149422426816524),(667,9076870067985376010409),(668,345768760463617649278324521429855204778139),(669,227057674674255),(670,9335178524913699397813),(671,128452427041132916653998094),(676,14966907031),(680,1108012517093875847),(689,15053020599039849799746),(698,15034097808),(699,130857387475110),(707,1116998822943662096),(708,9224371956933029240979),(719,1139531116677685405),(729,981886983952621719),(734,15237433991081509568537),(738,633901771793477301443631530144),(744,7932955736791659724950),(745,124826092304153396034289690),(747,38388007008281438160666684),(749,1139548704904274066),(765,1139547059999326365),(769,631423777755100336306609701014),(770,8301958157414907936913),(788,12617982821817683009561),(792,981897982156013702),(821,92368775725188),(823,548888),(828,129757741613220),(831,1108016365720461478),(833,77077212287142677800280218),(837,77682892848727232232439986),(839,9408979025203169960124),(842,1724914395572043808),(843,869295344739147911),(845,9298226478423836270728),(846,103367843486942513972305945),(847,1062975421309026468),(848,139654017630414),(856,138554371768524),(857,138554371768492),(858,130307430383788),(859,138554371571884),(863,1648386740299874350),(868,131407076245678),(869,139654017433774),(870,7895918079571503816727),(872,77378373727307818400473245),(874,9408699767386824523935),(876,139654687866966),(881,69217054412140212074381445),(924,59847953106111429574983815),(930,1121500773102297238),(944,1148557008569901229),(946,1153060608667254972),(948,12618009843414641926169),(955,1855536379099578400),(956,1144031964371361887),(957,14094852773211485429791),(963,19647258394216945212899348),(966,1153061708313116862),(967,108313439240333),(972,140204444229813),(984,1751936540138848260),(985,67102393472023290916814995),(986,1769950938648330244),(987,62870636653085369849487502),(988,15385147558008749203476),(989,1751958533056086060),(990,1823994134176776196),(991,3547417),(992,1842008532686258180),(993,7748447747163028619411),(994,9224480056518695641235),(995,9408947493956987871391),(996,37781330218940160975093792),(997,3547445),(998,100615985537171),(999,3318029),(1000,3350797),(1001,14093884496544365551703),(1002,3481873),(1003,1769972931565568044),(1004,19948309149407446254534660),(1005,3252501),(1006,19949194611137382822494212),(1007,3318037),(1008,3350805),(1009,2629943),(1010,7121262956098378498064),(1013,228704928890912),(1015,3514649),(1016,1540278906014556182),(1017,3219739),(1020,3318043),(1021,3416349),(1022,3514653),(1023,3547421),(1024,3383583),(1025,2547999),(1026,3547423),(1028,3350817),(1030,3252517),(1033,3252519),(1035,3350823),(1036,14352044320389790793794),(1037,2555846082366163931527589801771038),(1038,2810177),(1039,14794766178158820032578),(1040,1441249191900184608),(1041,1842030525603495980),(1042,14942340130748496445506),(1044,824246153520529555),(1045,3121461),(1047,58337681405931763667304593),(1048,209463475404832),(1050,3449143),(1052,3547447),(1053,77378373727300121617735825),(1057,1724911646188912676),(1058,14093884498193632993367),(1064,77378373727311667563593878),(1065,3252549),(1067,3252551),(1068,3318111),(1070,1139536614974398628),(1071,19647258394216945212899336),(1072,3481929),(1073,125354124558468),(1074,864771401797632064),(1075,19647332235247982129479712),(1076,1134987379439861884),(1077,1143994578694602878),(1078,963850593599782998),(1079,819735405523927094),(1080,126453636186244),(1081,684627416702812184),(1082,1711436586065240109),(1084,9408965508355497320607),(1085,1121527164602957921),(1086,10330415389651463372805),(1088,1008886589873487968),(1090,12876304794493026664514),(1092,981897982156111924),(1093,8523251547150365327510),(1098,1265544484197122068),(1099,100067639189659),(1101,10330307299411780313096),(1102,314466089639706037113791438870),(1105,3481969),(1106,557135889458790364289495687303),(1108,59546533321462762991394950),(1109,136354073264332),(1110,3449113),(1111,1116993323170717828),(1112,11437373174605322534943),(1114,9298023808193998979227),(1115,1040455772025577638),(1120,131406002446470),(1121,1040455772025577641),(1144,8523224525002509770911),(1150,9408965514402811355326),(1151,115767265224433358701256726),(1157,981897982155882520),(1162,9224493560170953719986),(1168,77380587633871627382128813),(1177,74357461319992924943204486),(1183,1148555910400819431),(1192,15053034108739421585474),(1194,8449455565305607004329),(1196,9445872510600803164317),(1198,86441664383096057816621070),(1200,71637267518359673010102420),(1201,77380587633871626778149068),(1202,1261025489527685137),(1203,1153060608130064541),(1204,12986944727638752878617),(1206,9445881522749135503548),(1208,633901773084911518938060529812),(1209,77075810226508334890238102),(1210,28412155085398837223964697),(1212,1387212592636117028),(1213,563000535318634528),(1214,5192928284428498061084938158391454),(1215,5172638446277990141194655717916862),(1217,9408979015306290380975),(1219,1153058410180567209),(1225,119998505593084561080893444),(1231,1144019871287582878),(1238,1144014365272825887),(1248,1153058410314866869),(1249,609136323133382032338839715974),(1255,15237433991081509568534),(1259,1585389670891126816),(1260,762591013689665897835383635974),(1266,981897982156210240),(1270,77380440032864450028486710),(1271,77380661164109754017374368),(1272,11806353092076257116189),(1273,76473782579614785410146357),(1274,12986944727638752886815),(1275,4503234736435614099234905578946695),(1277,9445872513900344737949),(1278,9187347846801680384148),(1279,9003074084491283046569),(1281,136349240836228),(1282,11806208975238309609501),(1283,1585320401322909721),(1285,7047444454062500708488),(1289,1121523316177813670),(1290,981902380337037398),(1297,6937193211099269804917620864696407),(1299,963857191877664901),(1303,1144031963700273247),(1308,56829324605287432133439569433671221335),(1313,103374594950219900188172295),(1315,136902083264576),(1317,138555176222816),(1321,1396149973036736550),(1322,76473782579684604398510133),(1323,2892057),(1324,9003042556543770403012),(1325,1400652473018236948),(1326,1720444885033271358),(1327,14093884498192558907423),(1328,6383316631413488566420),(1329,1720444882952806462),(1330,5192923325110599020957758645354656),(1331,1265563178176659478),(1332,28412966809682178847457288),(1333,633901773675207329297907171490),(1334,3383639),(1335,3383607),(1336,2547993),(1337,18740379584583234373206036),(1338,11474446839726003904543),(1339,3416445),(1340,3121505),(1341,37783433354953239219109968),(1342,37783433354953239219109920),(1343,130857387319462),(1344,544759509646406076895413289100),(1345,1265563178176757782),(1346,28412966863725374375903249),(1347,13023973324872827199510),(1348,12655038443398636167190),(1349,1540282755446104086),(1350,1396149973036736534),(1351,11437373172956055117855),(1352,1148557009912430812),(1353,1153061709319864540),(1354,3383679),(1355,11437553318590417354790),(1356,38388006873161902521286687),(1357,11363464594523139842073),(1358,11363568183911840456729),(1359,117661570228391),(1360,77076142159802075190575246),(1361,8707854093673433104436),(1362,1157562001754161216),(1363,9445872512251077689564),(1364,869299742987010207),(1365,9408979022452780179644),(1366,1116981224716894238),(1367,1540278906014343187),(1368,1157565308677881920),(1369,1157562001888608320),(1370,9445881522748867182780),(1371,19647332212727234408218646),(1372,3137889),(1373,9408979022453115682973),(1374,141295700901952),(1375,631419243840446821342454792354),(1376,9408668240539762811030),(1377,9408668240540568117398),(1378,38388006895683748747452445),(1379,1008905833676054624),(1380,3514721),(1381,2892097),(1382,1445708813008764960),(1383,2629941),(1384,12415664152),(1385,9445881522747390484639),(1386,9445872513898734166197),(1387,5192928284428424143503154749046957),(1388,6863004042621361627298),(1389,15033639008),(1390,38388006882169101775986713),(1391,16711483478),(1392,9408979022453115945148),(1393,1139514621251829917),(1394,869296994543542434),(1395,1720444884026613847),(1396,136349710721076),(1397,9445881522749001416894),(1398,1855536379099480096),(1399,66497856775239681491239059),(1400,262470492037476332793191841836),(1401,9002857885867424587923),(1402,1098981675520925843),(1403,896315842521899142),(1404,77380661164109754017243289),(1405,14647012062339038109700),(1406,262472305979671133941301526556),(1407,7010591510957722353799),(1408,869294245496037512),(1409,9076653869361651695763),(1410,125358956986572),(1411,1148557009912447198),(1412,9076901567341157204118),(1413,105015844151461),(1414,3416373),(1415,869298643609600157),(1416,77380661420849020926410911),(1417,1071983718196240553),(1418,7010591510958125162646),(1419,1148522920622260386),(1420,3137857),(1421,38388006850631808615448607),(1422,1148557009912496312),(1423,1153058410314768553),(1424,101166412488840),(1425,77078245219249011094184093),(1426,950360688727212182),(1427,9335052421375286984858),(1428,1819512527466643500),(1429,1148557009912316094),(1430,140204712927420),(1431,8523224521153614774407),(1432,1153060608667254963),(1433,1139536614974136484),(1434,115465033918152339079282710),(1435,15237582613719651172374),(1436,13023973324874504978454),(1437,7121271971001933283464),(1438,703187724824897537175839735820),(1439,7932928714643804045462),(1440,215421214167891416914290016281),(1441,1860016886029533206),(1442,37783433305389451108917273),(1443,1391681012522254396),(1444,14020097521897922011165),(1445,9076694401758298259591),(1446,19647258416744840497987604),(1447,139654017376430),(1448,1589839396126556220),(1449,37783433305410893599178784),(1450,66497856833789775383339156),(1451,38387896215219308503482400),(1452,12617996332616565071891),(1453,9371954918370892693659),(1454,5152286701149998147341654684778638),(1455,1400688211777126460),(1456,37783433282875301464260644),(1457,1396163717401862163),(1458,711652310518341665),(1459,3449175),(1460,3137879),(1461,3449161),(1462,5152281742740121736583994464714894),(1463,9445881522749001547998),(1464,3137847),(1465,16443146292),(1466,5829855722268025618455),(1467,636377653753818643135542501545),(1468,6789226070776663449735),(1469,9298258017367942070468),(1470,1396149973036507155),(1471,633883637574137181230851162269),(1472,9445872497403912102053),(1473,2892087),(1474,9076870067985174544455),(1475,4503234731298638596562915014361230),(1476,75566866777478066511241399),(1477,38388006895682650443800607),(1478,3514711),(1479,26297162157928486959104025),(1480,6936804533563037032601),(1481,7010591510957521100935),(1482,1711437685778513980),(1483,74356059178275094828146838),(1484,193520556818464),(1485,37782916796576829731733536),(1486,1589806406750928928),(1487,29319919527907518889558048),(1488,1396163716931960851),(1489,9261364506677715837076),(1490,19647332235247982129446932),(1491,193520556802080),(1492,1108012517093335079),(1493,37783433305411993916112928),(1494,38386973855493775927328800),(1495,1648386740299874343),(1496,75564874335441879278280861),(1497,1153060608667295932),(1498,9408708773487305965734),(1499,66497856896837421320347796),(1500,1400671166997774358),(1501,1148555905367113890),(1502,37783433354935644885319712),(1503,37783433354935644281241632),(1504,1540298698834763798),(1505,1585320401456857105),(1506,9003042556540749947013),(1507,9445881518900173889726),(1508,1022420481855627428),(1509,1022418282630906004),(1510,9445881518350417797303),(1511,1711436586065338413),(1512,1787965337157812228),(1513,1121526064957112516),(1514,67102393593621030745907350),(1515,67102393539577835217404049),(1516,12987079838376621506589),(1517,9002857885317668872356),(1518,9002839869819446468756),(1519,75566055071195379098968221),(1520,1040433780048076967),(1521,66497856896837421320347788),(1522,1783483730447679532),(1523,1711436585126035539),(1524,14610298737421724516418),(1525,9298023808193663434908),(1526,9408830389920510238877),(1527,1261083214357930004),(1528,2531609),(1529,828761849185206425),(1530,139654017458350),(1531,8449437547608159715461),(1532,11437373174605322436639),(1533,552174456161016907438387986568),(1534,75264413921088933163139126),(1535,66497856775238581375606917),(1536,869299739899117598),(1537,1265547233580154912),(1538,92368640614409),(1539,29319845686869884097691656),(1540,1148554257374896158),(1541,9408956492909435797708),(1542,864776896871931929),(1543,1720444882952634419),(1544,18740379517029239962648584),(1545,58337607600940521033564319),(1546,12987070831177568067609),(1547,9076874545743393079471),(1548,9003074083391569952901),(1549,77078245480481981489201327),(1550,58337681405931764137058449),(1551,37782916796570231319560221),(1552,19647258394216945212882952),(1553,1445673074249875476),(1554,19647332181193240051105812),(1555,9445872510600199241915),(1556,9445881522749001547966),(1557,6715326459403781218327),(1558,117661570228358),(1559,38387453479834795660148768),(1560,136903023714438),(1561,8744621485983115149468),(1562,226505905651744),(1563,1261025489527668741),(1564,1261037034869563397),(1565,76473782561670216627486877),(1566,83572548050968),(1567,1139516821281816738),(1568,9150693076925322674342),(1569,7121267464103569645718),(1570,1108016365720871110),(1571,7121271975399778410646),(1572,9003042556541622657188),(1573,1720444885033402430),(1574,14093884498192089227295),(1575,633902378211913112409670434975),(1576,67102393472023290447011975),(1577,887303695062114436),(1578,725166955476254736),(1579,9408879915220948369577),(1580,9002857885317668872340),(1581,1117015317564457119),(1582,38385793119740276307787798),(1583,1720444884026376251),(1584,1148557008100139191),(1585,53199119357155448965939336),(1586,435807185773826451725500874887),(1587,75566940623001156505215123),(1588,869283249304879120),(1589,11437553313092724842521),(1590,1265581322467524670),(1591,208924121587772),(1592,1711436584052031547),(1593,1117010915759415428),(1594,2576128491667288936085707345477676),(1595,1139542110049312935),(1596,1396146124343336982),(1597,1711436584052072507),(1598,119687567288490562035482690),(1599,1139516820879220900),(1600,168797668150216573936684183442075429158916),(1601,77380587498732848476881044),(1602,210015244607582),(1603,1098999269787467924),(1604,1148557008301383839),(1605,124809335308436),(1606,10330469432297236119560),(1607,1098999269787074629),(1608,9297974246605583335548),(1609,1720480069539807326),(1610,74356870862035935812698271),(1611,38387896201692564689485856),(1612,120897230824728158263427102),(1613,16712130686),(1614,1108007568553853078),(1615,1585320401457225760),(1616,626471413061253001856599474333),(1617,1139547059999424718),(1618,136354073264205),(1619,1720506457818873950),(1620,1026940575633998021),(1621,122408425186410819356295234),(1622,119688342092277903713206338),(1623,38387896273767753061204000),(1624,1098981675520925859),(1625,9261364504478491115668),(1626,29319919473846178935898120),(1627,56826646987983072070380302455355416580),(1628,74357461319984127709347974),(1629,1720444885033402462),(1630,66498484090639526938181777),(1631,62870636662092569238446220),(1632,53198639737299335484866695),(1633,11437274089915626545177),(1634,130307430326404),(1635,8523188488507969568903),(1636,2576128490155799620174094440783916),(1637,12986944721041146249247),(1638,11806488200064943775769),(1639,75264709141078651300274302),(1640,1148554810150936802),(1641,14020088513050138124341),(1642,1585320401456799761),(1643,73753219784628593025654932),(1644,515044718053547161499015979150),(1645,1589822351347433494),(1646,29319919527919614859411478),(1647,9408979019154983493822),(1648,57430433512784046031290513),(1649,76473782561666368001245357),(1650,58337681387912967379746973),(1651,1153058410180960440),(1652,16643702808),(1653,12986944724889504325663),(1654,1099008066954502308),(1655,131407076384942),(1656,1121526065091354820),(1657,9187519006128649724039),(1658,477902286077402023408285507729),(1659,140204712665245),(1660,1121527164602982497),(1661,16710811672),(1662,8449437548707872800916),(1663,6493997095854940471429),(1664,704536),(1665,628942455813101224312129699972),(1666,4612122917624860639254),(1667,563003284903133216),(1668,12617964804669589348377),(1669,75566940623003906559590578),(1670,1116979029519540358),(1671,10330415389651731947542),(1672,10330613566177009647636),(1673,103670074941846170930438166),(1674,8523224525001905701000),(1675,1121523316177100897),(1676,114859316620739711664037924),(1677,72241508932122967436157078),(1678,1585320401456848913),(1679,1441187618443599904),(1680,9445881514501254799550),(1681,1067452079008948356),(1682,9445872506202152771741),(1683,77078097838972647616594086),(1684,1139548160517439645),(1685,614092615212680991768810037380),(1686,1855516035382657044),(1687,8523224525002509721750),(1688,1008926177124515936),(1689,262470492037476332790507159556),(1690,19647332235249081641074710),(1691,77379554490089513994952861),(1692,130307430326444),(1693,2435177404754204606468),(1694,74357461301979076927676551),(1695,71637304344289428509073540),(1696,115457101809195093984813111),(1697,1387141674270367764),(1698,2515281262251981717995589676318748),(1699,15975173132048176242713),(1700,232751467765222564116929134614),(1701,9445746397715199426717),(1702,1445688469291941924),(1703,11806208974138932191257),(1704,752184710319382660),(1705,767599900499239686596781842456),(1706,1099005318040944804),(1707,9408852908469007302810),(1708,66498484090639526938230929),(1709,11437553318590417379350),(1710,93696436884977388666396697),(1711,138554371571901),(1712,1387207095547764756),(1713,828759099802173573),(1714,1914090322020401200),(1715,8744747577974843482260),(1716,9372054001961546399910),(1717,9408663734191356371094),(1718,75564874335441879278280851),(1719,8781690619463803961513),(1720,1540282755446358095),(1721,1099004218327728277),(1722,96718677692073663508422681),(1723,864795044384989340),(1724,139654017433777),(1725,119687567288493311217205314),(1726,8523251547150365376678),(1727,1148548762367180998),(1728,75262642858011976906588310),(1729,631424986976139917556459077794),(1730,11437373172956055117849),(1731,1040457421293019305),(1732,1135026966690889852),(1733,15237433991081979469849),(1734,1071983720276615337),(1735,633901773896676362166604251298),(1736,117661570228361),(1737,779215655408902277),(1738,1108016365720846471),(1739,16040902799),(1740,115465033918153988346724374),(1741,945889557857517472536567668758),(1742,12617996332616565317651),(1743,1139547611432755381),(1744,10330316306611169271816),(1745,1540340480276619286),(1746,2535571103424878000936832075251758),(1747,15827545123067422515222),(1748,6789122481387425939592),(1749,9076901570639759335590),(1750,9076622340864583655447),(1751,11806353092076257017881),(1752,1387207095547764772),(1753,1112492474403037348),(1754,1157564759124418752),(1755,1387199398966370324),(1756,12987079838376689066064),(1757,1585336894333091927),(1758,115759333124481663594061846),(1759,810742502202318997),(1760,1387212592636117012),(1761,17614096554156082120614521895129235460),(1762,1010265462141159845005571407904),(1763,15089828501747556081668),(1764,1711436585125765173),(1765,1441220604597878829),(1766,3910970977696532979718),(1767,1139540463197888669),(1768,66498188942734347585355909),(1769,6936696433977169444957),(1770,103374594995273491332653087),(1771,119989097627488584571437060),(1772,119687567144360528807575596),(1773,193520556818524),(1774,1108012517094375463),(1775,1711436585125814331),(1776,57430876234641815261855886),(1777,9076838540037124972679),(1778,9408695262138332397718),(1779,14610298723676822274079),(1780,1711436585126035507),(1781,5172633493307947841262007134445718),(1782,9445881521098123124919),(1783,122105418783589787358388268),(1784,8043708269823003770934),(1785,14905446628856040955950),(1786,1540340479806816278),(1787,633902376256405123706484179104),(1788,1540278906819624967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2649691,get4 s2649691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2649691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c6138826d06f5 0x111c6a78a8f11ed 0x1c7c23f8c1a9bf7 0x37f635c878c9837) (w 0x23426fcc1531bf1 0x234a6ffc23d048a 0x234e6ff8913049e 0x37fe38a82831aa9)) (q (w 0x7ec571833901b5 0x380604a81d503ba 0x622701c0b901b5 0x58c57f406f80de) (w 0x85e0a2821695ff 0x26c702c1a505c1 0x381e57181dd03ae 0x365c364850b170d))) (q (q (w 0x38264058278970f 0x2f6e38a828317b5 0x11ce23c847305c1 0x3392705cd87147d) (w 0xcf40644ce5867a 0x32623584b3066e 0xa6e14d80bf00d5 0x7a706cd670ecd)) (q (w 0x7e009801d0032 0x24a707c2f90ec9 0x24e06680cf05d2 0x34ba066c1a305fd) (w 0x111452942e986be 0x18c217fc6bf175e 0x646f846318032 0x2ebe23082e08d7f)))) (q (q (q (w 0x2ede5718bb705c1 0x2d8c6f8c30d052d 0xa846be4ba19742 0x13fe0d284fe9c23) (w 0xa8446186ff0739 0x75a709c4690e4e 0xd0c0544e1589fe 0x38540e984b10a5a)) (q (w 0xb7a27fc4ff1552 0x2e8c56a42df8f46 0x332296c7110846 0xcf455440cd82b2) (w 0x119e2338bae9747 0xb7e3888cb105bd 0x2ebe0b2816b1101 0x33270ac6bd0edd))) (q (q (w 0x2d3c29b40cd8036 0xb8229bc7271b0e 0x383270bc47317aa 0xe9423c847315c6) (w 0x383637b86e90dfe 0x1a245a784791a35 0xa4415f4d1b9186 0x5945014e199ac6)) (q (w 0x24cc3464e1b82d6 0x38765a786889267 0x387e33c82050081 0x2ad2710c21b1295) (w 0x36441624ab58f26 0x230c1928b4e9c47 0xe8437f839b14fe 0x345c4da4e258e3a))))) (q (q (q (q (w 0x9fc5994d178eda 0x5640ae8a029c4f 0x15b42b788aa9c53 0xb845dd8b229c57) (w 0x38b631c88aa9647 0x239a717c6411155 0x1f46324e31866a 0x2e462178b9098cb)) (q (w 0x12c2719c6ab05c1 0x1b0c6684e3584a6 0x19dc29386b69c6f 0x49c20c83749c73) (w 0x38ee0bc88a6824f 0x38f614e8339057d 0x38fe38c8793163d 0xde41ba835915b1))) (q (q (w 0x1ef2720c41915b3 0x39164408e438086 0x28fa632c33f18c9 0x3372723c9e10f36) (w 0x1a946d24e498442 0x392e2a889329b4b 0x2c72724c61f1c91 0xc443b74b1d8e0a)) (q (w 0x39360d388aa8623 0x1e419a8c030311 0x393e196849a9807 0x1924728c6c70f21) (w 0x1bd43808bed1156 0x300e1188c029ca7 0x22aa72ac6c11155 0xb8231bc6330c6e)))) (q (q (q (w 0x19247174e5786b2 0x396603981869c5f 0x389272dc6b90aed 0x1b046164e5d8542) (w 0x8446cb87909cbf 0x9fc62482c09cc3 0x398e15089329893 0x3602732cd670d6d)) (q (w 0x1bc433d4e6788e6 0x1dfc53f4e698dca 0x39ae1508d2f0736 0x196c565cacb0939) (w 0x39be5f881849cdb 0xe22738cb4b098d 0x8140ee4e738526 0x11a46728e669ceb))) (q (q (w 0xc3422e4ce5878a 0x39de6c2845d8712 0x196a73cc35f1405 0x339273dc2330ad6) (w 0x128c1684ce58482 0x11dc5ea42d195ca 0x39f65e88de697ab 0x8c403c83351841)) (q (w 0x3a0623c83a49cff 0x398a741c21d11cd 0x87c0c24e638e3a 0x3a1e0d381d49d0b) (w 0x12ea744c7070e59 0x35ea745c251161e 0xa646774e8d9026 0x1b9c5da8ded179a)))))) (q (q (q (q (q (w 0x358c1484bcd8dda 0x37b638d893299df 0x261c3768c571799 0x2d3c4614bcd878a) (w 0x396e26d8e5a98af 0x3a3e11b83350935 0xdac1b6840104f1 0xcfc19c82e09d23)) (q (w 0x8dc5668e8e9d27 0x1ef42214e958ad6 0x3a66198849c9d2f 0x239c4a583431825) (w 0xeb410a82330442 0x10fc22282669827 0x3a6e616869084cf 0x30a26f7c43f1bdd))) (q (q (w 0x3a7638f86c308fe 0x3a7e3038ae315c1 0x29aa750c3f503b9 0x9c1b74ea3866e) (w 0x18745698a4e9d4b 0x31845274ad38c26 0x252a753c6130c5e 0x322569c61f15a6)) (q (w 0x3261d685c50e76 0x3972754c2371785 0x2e0c3294e5d876a 0x3a160a28e849707) (w 0x3aae32086490d7d 0x1d8a756c4db0ed1 0x2e8c25a4eaf95c6 0x29aa5d1c24d0976)))) (q (q (q (w 0x18c6164eb1862e 0x153c2a98b6c9d67 0x2d745094b6d8d8a 0x1b2c1908325064e) (w 0x1d863b084649d6b 0x153c5754eb78f16 0x3ad275cc73b0f12 0x230465c4eb596da)) (q (w 0x3af62ea88889d77 0x61a75fc1a314c1 0xbe41464ec197e2 0x3b1605f82e09d87) (w 0x1a32763c6bd15e1 0xd746be4ec980ca 0x2c8457282c49d97 0x337e3618cde9643))) (q (q (w 0x73a766c6c30d11 0x5144a54ecf8636 0x109c2328cde9da3 0x1ad43b34cdf987e) (w 0x3a8e75184b69da7 0x38661d682991c31 0x1c7c1708be11d99 0x79e39381e69d9b)) (q (w 0x303a166c2cd05c1 0x8a44924c0f9632 0x3b5e006828c9dab 0x396a76cca950ed9) (w 0x11dc36a4edb8526 0x3b6635c8ed88dab 0x74a76ec4730421 0x1b0c2444edf8606))))) (q (q (q (q (w 0x3b863648c288913 0x38ca771c7bd1be5 0x11cc1664e338e7e 0x1d7a166c7670d56) (w 0x241a772c6a90c1e 0x33e2773c6b919f2 0x33e44e54eb59d6a 0x3af43b14ee98d72)) (q (w 0xfd45958eb90d1e 0x1c146d7849d087a 0x3af611a87190e76 0x3bae35c8cf91365) (w 0x3bb63b18e9d15c5 0x1d92777c52312c5 0x38ce57187631c66 0x1d7a770ceb91dc1))) (q (q (w 0xa947404eef9dde 0x1a1c1538c2c9d03 0x2cca778c6cb0d12 0x19f2707c6ab1c1e) (w 0xcb46f94ef385f2 0x3bde6c587e69deb 0x73a77cc6071c65 0x2b3424e4efb8d86)) (q (w 0x4945ff4efd846e 0x2ffe6078ba4824b 0x3a6a607c7271d01 0x2fe06180bf064e) (w 0x1a3a629c03b18a5 0xecc57f468f8e0a 0x2de61d98b7895ff 0x2562341c6490d05)))) (q (q (q (w 0x1c3477249598e2a 0x18a62bd86289d03 0x3ba6c1c7231b05 0xeb470940ef86aa) (w 0x2c8e20c8b229c27 0x39aa16fc3b905bd 0x9c47204e9b876a 0x2f363cd8bcc84e3)) (q (w 0x34722e2c3ad0b89 0x32c456c4e418c4a 0x38ce3868e3295b3 0x2272772c70d1df1) (w 0x544fb489d844a 0x2db63608b6c93ef 0x3692168c4ad05a1 0xc7c05f44ad8d26))) (q (q (w 0x2e860018ba0817f 0x13fa064c7970191 0x1bec72944ff8482 0xb3638682cc9b4b) (w 0x3802706c6f11c19 0x10bc57940118022 0xbf469c4e018e22 0x1d9c380859b0ce6)) (q (w 0x1c4430683790df6 0x394e217813306ea 0x3ba4acc95912cd 0x108c16f40ef8afa) (w 0x259e11f8c6485bf 0x3324fbc50b13ed 0x51472440cd8232 0x319623f8da48233))))))) (q (q (q (q (q (q (w 0x3832166cae30599 0x8fc0084da584e6 0x2bac4c18d8e8023 0x1cfc71382e09c1b) (w 0x23e2724c2cd0dee 0x346a77cc3c9076a 0xe9268dc2a10e4e 0x38b277fc6ef0df6)) (q (w 0x30c7264e2d8c6a 0x1aa47168211041a 0xa6423c8eff1876 0x24b430382431c92) (w 0x181e4c083f50806 0x385a047c08f0a39 0x6125ebc47317ae 0x69c1064c3b8452))) (q (q (w 0x2ffe5ff84969c2f 0x3926117823511d9 0x8dc2b580a11d1d 0x192423f8e508143) (w 0x19b43608cd09c9b 0x3a3e2b686689ca3 0x19a2617c6bd185d 0x22aa780c2431c5a)) (q (w 0x290c0c44f038ada 0x3c165378a6d115a 0x208a783c8471096 0x2b62784c331065a) (w 0x1e3c0ee4f0b8836 0xe9421e87729e1b 0x1a342bb86ff0d72 0x6a42d284db0272)))) (q (q (q (w 0x18743938a6d152a 0x3c460b5886a9e1f 0xb82785c7111e15 0x309e388841b184e) (w 0x3c4e37b86e90ec5 0x35f437f835d1d99 0x14da78ac2a1162e 0x5145414f17864a)) (q (w 0x16fc4d84f199d0a 0x2a0e54181849e37 0x39bc1b64f1d8272 0x3c7e1a8813f1cdf) (w 0x30be2218c2f1651 0x2a0e2be813f1505 0x30be1fb8401185d 0x30ba533ca670309))) (q (q (w 0x16fc50e4c2f9dea 0x265a791ca311e43 0x3c9e4d08f258b7e 0x3ca639d87931dd9) (w 0xdaa795c5811711 0x1b7c22687bd1be6 0x1db43b9814900ee 0x1f2c54a81850316)) (q (w 0x2a0c44c888d0f7e 0x16744d287790cb2 0x113611a899d1322 0x1de62fb86090c61) (w 0x1aa41708f2b0c61 0x1e4c3bc875f1c1e 0x113439d8efb1ca2 0x3c9c43d86b90aca))))) (q (q (q (q (w 0x1c3c4d08953131a 0x23d44c589990cda 0x18c61d88ce6889b 0xec43bcc7a10e59) (w 0x3cae2358eb89e4f 0x16fc4e383b113b9 0x1d1c552871b0e5a 0x3cb652b8184954b)) (q (w 0x187c0a28f2f8cb2 0x3cce3d08ce69e63 0x1c3c4c6898f0762 0x1834692444d889a) (w 0x337e66f8aaa9a4b 0x29aa226c44d1341 0x25a279ac4b70676 0x2a4a79bce8514ae))) (q (q (w 0x2486387873b1242 0x11f479cc6c10f21 0x27ac50289bc9e77 0x1eb2502c43d08fa) (w 0x9a432c4f3d88fa 0x3cfe1a583a484d3 0x242a4fdc9fb11d9 0x126a7a0c5f70c12)) (q (w 0x110c77ac4971dea 0x25409881dc9e87 0x3d1e05d82109e8b 0x150c0714f498c72) (w 0x12ea7a5c0bb0422 0x2f02758c4b51d62 0x3cfa7a6c38f0c5e 0x2e7c1b58f3f887a)))) (q (q (q (w 0x279c4968ad30806 0xa84393870f130e 0xed474d8e249e9f 0x3cfc24b4f518542) (w 0x3d444f38a5506d6 0x3cfe150872702f2 0x22ac4a58f3b149d 0x1954309861d1ea2)) (q (w 0x1d543ac8f3f1132 0x1c9c09c81451e9e 0x303430485f70bbe 0x261c5694f3b8c1a) (w 0x281479c4ad38e1e 0x281c55e4a05949e 0x226432a861d15a6 0x303479d81850f7e))) (q (q (w 0x3ce63a385df0c1a 0x232c79dcac91731 0x279c52782350ee2 0x3bfc697843d076a) (w 0x1cbc37d82a10272 0x2a541f64f3f8e76 0x8d40c287e714da 0x3cfc4c389e7149e)) (q (w 0x3c4c3b18ad30e76 0xfb615087270e1e 0x398e73180671185 0xafc6b182fd0521) (w 0x24f42b28f309e7f 0x6143f7884f1b5e 0x2d94110893c9e9f 0xcac17b84731e9e)))))) (q (q (q (q (q (w 0x1d9c1ce843d1e7e 0x1bdc37f82730cda 0xed47a881391cc6 0xa84393870f0b3a) (w 0x1e445f68e549e9f 0x395635787ad1c5e 0x28c442e8c650f59 0x100c4968e5505c2)) (q (w 0x1d9c1b6836b04ea 0xd2c37f870106ba 0x260439383a51dfe 0x5144a58f3d13ce) (w 0xfb4150870f0272 0x2afc3098da298cb 0x395417087ad1836 0x1c0437f8eff1302))) (q (q (w 0x368e39383a506ba 0x252c3b484db1185 0xdac201892d1b46 0x3bfc1a586ff0ece) (w 0xa84393870f074a 0x6143f38a6d07da 0x293a6d1c9e7046a 0x173c2b14d999b32)) (q (w 0x3cdc67581e51046 0x11f44a5832d0c3e 0x36bc20083f71b32 0x2804520843d025e) (w 0x1f9c54a8a6d1002 0x1efc44c87ef109e 0x38c20f2c235030a 0x1ae44b086db047e)))) (q (q (q (w 0x184c60d8791059a 0x1c9c09885650cb2 0x386c351873b1302 0xb4e1698c98859b) (w 0xd3c1fbc2e5065a 0xdac1b78787025e 0x77c166892d0806 0x22643f688a31482)) (q (w 0x1dac11a81850f7e 0x252c2b28cea859b 0x1eb439d8767059a 0x1efc44c81e51b46) (w 0x279c11a8c65030a 0x1c3c79c83ed1e9e 0x17dc65141e5889a 0x10f45ff8a4e859b))) (q (q (w 0x252c78e83a51ad6 0xdac1a586e11e32 0x261c4f382350b9f 0xa84393870f15a6) (w 0x2ffe18b82e09003 0x1bfc1398d7d07c2 0x3d4415f8e6305e6 0x4ba632c2a1076a)) (q (w 0x35ac09c878707ee 0x187430f8a4f1296 0xdac2e7834b069e 0x29041b782a10e4e) (w 0x200463289e7046a 0x7941fa836f04ea 0x220f2c44d0b3a 0xc041708433047e))))) (q (q (q (q (w 0x239c1d2835d1662 0x127424b80cb087a 0x177c2ab83ed07ea 0x19644a5806d0272) (w 0x3a140c581850caa 0x261c4c089e7046a 0xa84393870f15a6 0x18745318f0e8197)) (q (w 0x8d41ce8abd087a 0x4e473181850dfe 0x1c9c2ce83b51ea2 0x28121f6ca950542) (w 0x195449686130c3a 0x177c3068755059a 0xbdc16043f78e4e 0x200615082fd0eab))) (q (q (w 0x1d9c17982f90581 0x306c1ae82e11002 0x1874527873b1ad6 0x4e41fb8b990c26) (w 0x62c0c2894b00da 0x26044f382351d0a 0x2b2442480cb07da 0x209c4168b0d0fde)) (q (w 0xa84387874703ca 0xcac79f40cb889a 0x213c492849b1a52 0x61409787ef0806) (w 0x2ebc6c9847283cb 0x31940f243ed92de 0x289c4cf821f0522 0x300c46f83ed1286)))) (q (q (q (w 0x1bfc336839d087a 0x389473181390dee 0x27741da8987163a 0x1c3c2ce80cb144a) (w 0x32e22682a10e4e 0x7962b2861d1e5d 0x2c7471289bd0272 0x26a44d883b5046a)) (q (w 0x113415080cb1372 0x2a5435c82628197 0x136c446857714da 0xfb630e83850cb2) (w 0x5942398d9310c9 0x8cc49e88db02d6 0x1bfc1ce83ed0442 0x2af473185650272))) (q (q (w 0x279c4af89871ea2 0x1c9c38787470b3a 0x30bc74c43f78542 0x1dc0bc87bd1e86) (w 0x159432c8cb51132 0x281630e8801846a 0x363c2fb86090d7d 0x1d1c5fe8aeb0d82)) (q (w 0x275439d871b12b6 0x1d7c35489c88d7f 0x3a7435f8eab0c12 0x24ec50289d50e76) (w 0x1c0a2813f0292 0x28164df89cd134e 0x1afc569c6131731 0x226430e8b988d7f)))))))) (q (q (q (q (q (q (q (w 0x127c756893a9663 0x275435f829d1d3a 0x1efc53688991662 0x8d450281850fce) (w 0x52440046bf937e 0x8d454189cd000e 0x27540f289d50c3a 0x26fc11a86bf0f26)) (q (w 0x32c4e889a7138e 0x261a065c70f089a 0x303c5a741e58f3e 0x3c4c37d86891186) (w 0x1afe15087270ec6 0x79415087270b9d 0xcc474b479f8e1e 0x62c24e849700ee))) (q (q (w 0x20b458687ef1092 0x19b42b789629003 0x322468d86690dee 0x20043cf4a058496) (w 0x52409f8a011482 0x5144a58c89149e 0x32fa3cfc70f03ca 0x24b4571809d0672)) (q (w 0x15bc3cf88018452 0x92c50286131c5a 0x1afc1fa8e7f11ce 0x26e44f385ff1302) (w 0x5144a58c890272 0x173a541c70f03ca 0x173e0c287e9161a 0x184c716856f1002)))) (q (q (q (w 0x39fc473824b140a 0xa8439386bf07ea 0x79464485ff1302 0x1c9c4e146bf8e1e) (w 0x19b451848018542 0x28160b588011387 0x279c4dc859d0d7e 0x1afe541870f03ca)) (q (w 0x2b84397838f149d 0xe3e2ff870f0ec6 0x1cec3c586130b9d 0x33340978a4f087a) (w 0x2a54427838f07ea 0x3a1410f87e70fde 0xe3c35f894a871f 0x279c15087271506))) (q (q (w 0xe3e38781e51372 0x340988da51001 0x181c51846bf8542 0x3bc2303c1e51372) (w 0x3d2433086ff0012 0x1f42398bd7074a 0x20a435f8a0312ce 0x17fc4c082a10e4e)) (q (w 0x346a330c24b0f2a 0x8a43cf86131386 0x239c1258661125a 0x167409c86071cfe) (w 0x1c3c0f289b90f2a 0x19b44b08a548d7f 0x90c40081310dee 0x181c496816b1c36))))) (q (q (q (q (w 0x17fc0f289b90806 0xe9437f8d1a8c0f 0x4bc2e7843d0c26 0x1674330892d0452) (w 0x92c3ca82a10e4e 0x1c3c0f28e7f11ce 0x1b2c61685768b9f 0x1ad433185030012)) (q (w 0x20c37b866d0ece 0x5ac70d88011b26 0x39fc473824b0b9e 0xa842ce86bf0c0e) (w 0x7943ca89b90bfe 0x14dc51845cf8e1e 0x239c2ce86611aee 0x173c1fa87951cfe))) (q (q (w 0x281438781e513ce 0x173e38781e50b3a 0x3a1478c81bb0fcd 0x173c4a5844f0c5e) (w 0x279c1c78795149e 0x27420ddc70f03ca 0x113406581bb0b7e 0x6ee3d089868197)) (q (w 0x386c1ae8ae51ac5 0xeb42348c43073a 0xe3e4c082a10e4e 0x293c2e7c56507d9) (w 0x2604150859d0192 0x2002064c70f0376 0x2c8470c807d0cda 0x105c61f84a704ba)))) (q (q (q (w 0x17140648429084e 0x28944c082a1075a 0x167438781bb071e 0x3242e78abc8193) (w 0x2894150848d0e8e 0x884064c70f0376 0x28941c7894b028a 0x2d3a2e7c70f0376)) (q (w 0x1bec34488c3182e 0xa8439387631e26 0x358c02c8e788c0f 0x129c5908b15073a) (w 0x181c20b8c3f0942 0x337c1508727075a 0x26043d185c50bfe 0x173e38785cf0376))) (q (q (w 0x2744303c3c51e65 0x113438780cb0b9e 0x17dc304801e8197 0x30ec6d68496803f) (w 0xcc422145cf8452 0x100c6b085ce8cc3 0x4604180108b9f 0x1afe33682850855)) (q (w 0x1ae42bb8a7f1445 0x1b74531876d087a 0x29b4393861d1e1e 0x315c344479f952a) (w 0x132c26388c29053 0x9cc16c88289387 0x345216cc2a10e4e 0x270c1c9847304fa)))))) (q (q (q (q (q (w 0x36321c9c16b02ca 0x248424448299e2e 0x28162ff87951d3e 0x288e1fc84071651) (w 0x198624b86610939 0x2a0e1fe840d1651 0x3b8a58ac51f09b1 0x124436f83511c2a)) (q (w 0x3832248c36f06da 0x1cec38f87950c76 0x1d4c21e8bb09663 0x3b941708ae3092a) (w 0x38f41a583670662 0x9d474882790cee 0x389c3d884911016 0xb246f943678cda))) (q (q (w 0x1ef4164cf430cc2 0x2c5c1ae83a48923 0x1d4e150879e8cc3 0x35f23cfc34f06d5) (w 0x1ae421e86910dfe 0x16a41318a6309b6 0x1c9c5368a950b4a 0x1ae45c285a28d23)) (q (w 0x21ca3d8c77314c6 0x5ac0b288cf0106 0xe7447782370726 0x159437f889d07da) (w 0x398c48888fb0272 0x2c740dd8f511206 0x243477c898703ca 0x23cc39382a10e1e)))) (q (q (q (w 0x167422680cb11f2 0x6ee2be8d3a8197 0x273c0f2cedb04c5 0x356435a444d8d3a) (w 0xce41708ca1034a 0x48457746b5867e 0x280c07383669017 0xb0c16382a30d6a)) (q (w 0xdb41fa82751e8a 0x17fc520821506d6 0x252c38785bf1302 0x16fc1e788e7125a) (w 0x20e45868847119a 0x3a1461d883314de 0xd341c080071ab6 0x52c0c2818700da))) (q (q (w 0x16fc4f343678196 0x1dc03c8367113b 0x32c0a5818700e6 0x29bc6ad889c86cf) (w 0x32c0a583670fce 0x19b470e8a1286cf 0x1c6c16083390d6a 0x202c44086b58546)) (q (w 0xdb41fa82751e8a 0x2c34306896f06d6 0x28944a188df124a 0x34447428c3b1066) (w 0x1dac1a6870f1ab6 0x61410a818700da 0x1ad44324aef8296 0xfd413a8f451016))))) (q (q (q (q (w 0x18344af836b06da 0x169422b81ba8d6b 0x1c5368d8b139e 0x1ad20ddc14b0702) (w 0x88449e81bb104e 0x277446d861d181a 0xd343878aef13ce 0x8540c3806d0ed6)) (q (w 0x1dc03c814b030a 0x1ad60a5818700e6 0x187434e8e5b04c5 0xe246ad829313ba) (w 0x1f9c5378a6d152a 0xd340a583670d6a 0x2cc452743678196 0x16fc35ac9811296))) (q (q (w 0x1c3c74288658bfe 0x29bc458886495df 0x1c3c44e8aef0fce 0x18347944865869a) (w 0x28944b789431452 0x3a1461d8d11124a 0xafa44ec70f0296 0x2bbe195848f1b6e)) (q (w 0x2bbc24e89f30db5 0x196430987910d72 0x8d439d871f0aca 0xe041e78a25149e) (w 0x1fb445187e9161a 0x1efc44c87ef109e 0xe241498d85087a 0x219444e87e714de)))) (q (q (q (w 0x32c1a6814b06ce 0x34c46e0868e93e7 0x1e4c5958eb90c82 0x146427d4aef9452) (w 0x157c14b865b09be 0x186c5f28af11026 0xb9424e45198c2a 0x264a598c40106de)) (q (w 0xa5c0008a430a32 0xe040038be51026 0x2b4c59545198296 0x8d459885191492) (w 0x10f41a6814b0712 0x2e166c28445087e 0x1c6c5c28aef1285 0x361421e834d1162))) (q (q (w 0x213c44c89f315df 0x2c345378a6d10c2 0x1f9c3f687ef0f7e 0xd9c432889d0fd2) (w 0x3bb449e489d8196 0x257c60682210c1a 0x2b4c3c549f38e76 0x29bc44c8d85087a)) (q (w 0x27cc0c287e70f7e 0x27744f5871b0e76 0x219444e89e7157a 0x1c3c0a5874706ce) (w 0x2a5422643678196 0x113630e814b14da 0xc0c3578f0301c9 0x2ecc3b18aa90e7a))))))) (q (q (q (q (q (q (w 0x17fc4c087a31e6a 0x20e446687708607 0x252c6c2862f0ee3 0x1d8c181843d0e5e) (w 0x26043d1870f1e6a 0x66407743038bfe 0x2aa405c8d3b041e 0x6ec4a583890c26)) (q (w 0x209c416821714de 0x30fc6e0892d060e 0xd0c1818429084e 0xe04003898111ce) (w 0x8540c3806d069a 0x339a077c14b030a 0x1e40774217878a 0x52c0c3807300ee))) (q (q (w 0x3be38787a3042e 0x10f45568dc11d45 0x29b454a8d850ef6 0x1fa43f38b0d14de) (w 0x193c246834d01de 0x1e8c10b85ff1302 0x381410740ef8e1e 0x15c42a285430652)) (q (w 0x36c071809d0607 0xa8c4b380b51552 0x3d1440583431406 0x239c4a584290c1a) (w 0x8ac1198221125a 0x61c0c2806d042a 0x3bc51289810296 0x227622687e690cb)))) (q (q (q (w 0x3be0778a2510ca 0x10f40c28a711b09 0xb345128eb90456 0x33dc66f892d0bfe) (w 0x3bc55e8a4f0e3e 0xd9c24686071302 0x32c387814b0e8e 0x111c10f8b4081df)) (q (w 0xd4c173851886cf 0x8d41c3838b025e 0x22643f6886114da 0x1f9c5378c790f7e) (w 0x2baa173c14b1a22 0x3af4173843d15a6 0x213c44c89bd0f26 0x1f9c3f787bf089a))) (q (q (w 0x26a44d882351a22 0x26dc38d86070b7e 0x32c0a580ef1372 0x2c3457740ef8e1e) (w 0x1fb44308a6d0fd2 0x1efc44c87ef109e 0x34443f38a6f1ab6 0x26842df89970296)) (q (w 0x3bc4c780ef0196 0x219607789a085cf 0x17fc66f49f38b7e 0x10f43b88d8494e3) (w 0x18343b18f350e5e 0x8ac46a89190852 0x61c0c28079042a 0x227430e89530296))))) (q (q (q (q (w 0x295c5d3489d8f42 0x24642ef822b030a 0x22744d28cf719be 0x1c3c0a58953132e) (w 0x219417380cb01de 0x3be077898b13e6 0x2432173c89f05fd 0x16742e3486581de)) (q (w 0x337c75c8f40913b 0x204c5d049f39aa6 0x27ea569cbe50f7a 0x24124fdc3f50806) (w 0x112430e87731dce 0x85475a890495df 0x240c2b28b858cb2 0x22c46ad88ef0272))) (q (q (w 0x233446588391592 0xd341c0859d15de 0x23ec481861d0ed6 0x32c43285bf11ee) (w 0x181c47a4aef81de 0x2194577870f17fb 0x3d046c74aef81de 0x2c1c477847f0d82)) (q (w 0x23cc309861f1656 0x303e3c9873b0e1e 0x3aba4fdc70f13f5 0x2e6260bc70f0c1a) (w 0x3a7460b88ed045e 0x29bc56488b111de 0x1cec4798827105a 0xd3447d89fb06d6)))) (q (q (q (w 0x303c3c9873b11ee 0x16fc4818aef1222 0x2ff407788650196 0x32e077870f10ca) (w 0x30b2077cd910aed 0x35dc29b48658032 0x19c68d4aef923a 0x2ff63368d871002)) (q (w 0x1a34344854b10c9 0x1cf42cd8be109a2 0x1c3c37786f90e7e 0x329c51c48658cda) (w 0x324c37b86fb0e5e 0x28e63978a6d152a 0x1c3c57788650ec5 0x2bbe2ff866d1c1e))) (q (q (w 0x335a432c5ff10c9 0x154400c82c10b02 0x14dc400854b0636 0x19b43938d871b1a) (w 0x3a0420e8be113a2 0x2bbc43287630ebe 0x1674518866d1c1e 0x32c087876b020a)) (q (w 0x14de51285ff0e1e 0x144400c801d0989 0x166a577c4d709a2 0x4c654801d0992) (w 0x2682617c5110032 0x8d461a45378a6e 0x27444f387531887 0x14de4d085370c3a)))))) (q (q (q (q (q (w 0x124262bc4cd1915 0x424088814902fa 0x12fc26085a28923 0x1306033839a897f) (w 0x252c1218bfd1461 0x1dac2ce86130c5e 0x2ff2632c10f125a 0x16741218a310cba)) (q (w 0x1976087892d0ed6 0x2ff603984df14d1 0x211c5368a951e99 0x87c5fe87bd0592) (w 0x319432e894b028a 0x27445208a0113ce 0x1eb406581090222 0x14de4d085370ed6))) (q (q (w 0x219232ec64f0b8d 0x95c3b189710d56 0x95c75848659b9e 0x1e3c2338f3498cb) (w 0x31e621481dd1ace 0x166c63c82570b8d 0x183469287630df2 0x27444c0892d0852)) (q (w 0x43c082859d0e1e 0x32263cc5370196 0xe3c609894b028a 0x24b421489a1144a) (w 0x14dc63c87a313a2 0x3264dc80cb021e 0x28e21c7c14917f9 0x16045ef4537854a)))) (q (q (q (w 0x202a51cc60d0e7a 0x1f413a8a0312f2 0x389c5db80091c7a 0xd34518866d0d7e) (w 0x20cc586860d1302 0x184c51c8e2b0486 0x20dc5c68f4d1296 0x24b46ad8839119a)) (q (w 0x11240a58c0311ce 0x2e342248b35144a 0x356c41c88cd106e 0x2e344668d9b0296) (w 0x279c6ad88371072 0x43c08289a10296 0xe0406583cf1372 0x1e8c43240c98192))) (q (q (w 0x1a72432c60d0852 0x29b44e781bb00aa 0x22720ddc61d0296 0x25e6387859d10ca) (w 0x304e21487a318c9 0x41449689791341 0x26e4065810f0192 0x24743a989248193)) (q (w 0x35f401a839292f3 0x5ac6f686ff1916 0xed41508943175e 0x25bc7a689871ea2) (w 0x1c142ce8aa5138e 0x2a9654a8a6d0b7e 0x1d4c1318ee91391 0x2a545368aa50c3a))))) (q (q (q (q (w 0x2ebe7a88986954b 0x1874632cf3b109d 0x27344df89c70922 0x4e40be8baf000e) (w 0x1c143038105154a 0x19b47914aa58b7e 0x1c144e38baf1cc6 0x289c6814c798b7e)) (q (w 0x1b46be83931a2a 0x398c0c486ff0cda 0xa8416c8baf046a 0x1dac2ce83b507ee) (w 0xb6606487050c0e 0xfde4df82351731 0xfdc5d7813905b1 0x1f9c4468c790c3a))) (q (q (w 0x181c065859d154a 0x1dda16cc0c90e0a 0x30344bc83f78c3a 0xb642ef860d124a) (w 0x181c065810f0b7e 0x32216cc0c90e0a 0x26623bbc2d91e4a 0x187413186b919f2)) (q (w 0x12424bcca9514da 0x18744c8898f18ca 0x187454a8c8502fa 0x310c4c7417d92f2) (w 0x324065817d0c3a 0x18c20bec77705b2 0x5f44c687a10e0a 0x37d20bec2d90192)))) (q (q (q (w 0x28743b78a130dba 0x202c72242d98dae 0x28841fa8df31e8a 0xb6462e4491847e) (w 0x381c183829d0922 0x41460188df047e 0xe0400381090222 0x43c492860d12de)) (q (w 0x20e4466877b1286 0x11246ad8837171a 0x52c382860713ba 0x32c064817d132e) (w 0x277a16cc0c90b7e 0x124634e84db1426 0x137c6f68c5709f5 0x20e41c48d3b0086))) (q (q (w 0xc1c14e849110fe 0x257c46d893d1c0e 0x60460682350442 0x36ec32c85df042a) (w 0x52c082859d0aca 0x1c143038381000e 0x6ec4468cd510b6 0xd3408481110c3a)) (q (w 0x344c5b88b348303 0x124630e84491ab6 0x18c60c0814b131e 0x2bbc36289531c65) (w 0x196410a897119f2 0x1cf42cd844d111a 0x183421487630df2 0x1c1408285651232))))))))) (q (q (q (q (q (q (q (q (w 0x1e840c0861d021e 0x32c06482d90c62 0x8c44b2417d82fa 0xb6668b89b28303) (w 0x2a5453685a50dba 0x18742b28659111a 0x4e45d7898a8c63 0x3ac23bbc6310daf)) (q (w 0x26a43d083b10852 0x18343bb8215046a 0x26c44ab87051236 0x3bac13147778b7e) (w 0x216e54a8a6d0c3a 0x159432c888d0dae 0x1ddc115861d0e0a 0x3cd236bc5bf1362))) (q (q (w 0x1e842148e0708da 0x8cc4d4893911ae 0x18c410a82350442 0x255c382891b0c1a) (w 0x52c08285bf1362 0x2232318c6d7134e 0x18742b2865910b6 0x269c0a586310456)) (q (w 0x32c2df89b10dae 0x293a064c17d0192 0x28943878981140a 0x32c08780c9125a) (w 0x29c4492417d93a2 0x18c63878931122e 0x1ad6387821f0d69 0x3a7a36bc43d151d)))) (q (q (q (w 0x2c4461489350d86 0x1ad45a0843d088e 0x2aec3ca83f513ce 0x1834527871f0e76) (w 0x3244968a250e1e 0x304a35ac0cb021e 0x28a44c4886507a2 0x1c3c3188cf70c1a)) (q (w 0x16740be83810d6a 0x32c08780c9020a 0x1cec74e8c1682fb 0x24842448c1687a3) (w 0x72244c73b0c1a 0xd3466145898b12 0x5f4327889c8c63 0x1ad64788e0682fb))) (q (q (w 0x32023bbc14b1855 0x196464f804b0a6a 0x1da431489690312 0x28bc4a781450442) (w 0x12e2ce8a491412 0x322c01f80351a29 0x594731816b10d6 0x16744d283b5175e)) (q (w 0x1c1408789310c1a 0x289c148403f820a 0x361c1628d15067e 0x23ac1da8baf0542) (w 0x216e0368079134a 0x324065803f02f9 0x1efc42d8188807f 0x19641c2889909b6))))) (q (q (q (q (w 0x8840a2859d145e 0x1c1401f8565129e 0x3240be85bf1452 0x27421e8302807f) (w 0xa746f980db1682 0xb5418383390012 0x23ac11f8e070172 0x1b403980790f7a)) (q (w 0x8d45048a491312 0x347c28c43039452 0x36141c4843f088a 0x29b4430884f1132) (w 0x1fb43f787bf14de 0x292418181890fce 0x28a411a834d0296 0x16fc382860713d6))) (q (q (w 0x42408889a50c1a 0x43c498810502fa 0x32401f89d50196 0x2e34564804a8607) (w 0x85c4d2404b8fde 0x20dc4588ab313d6 0xd34181894f0096 0x1d1c514803f13aa)) (q (w 0x16fc38281110192 0x246201fc0cb02fa 0x254c244404b821e 0x1e4c38289870096) (w 0x24944b783d08097 0x223469d89ce8607 0x2d045fe8659088a 0x1d8c62783f50c26)))) (q (q (q (w 0x12260a5873b1242 0x14663608649160d 0x337c48f8c0d0911 0x245c48e8565003e) (w 0x1c0848111021e 0x9cc6f6401f9d3a 0x7c1e8801704de 0xc0c382871b0b3a)) (q (w 0x146408785bf0f26 0x351c44c401f8096 0x15943038659123e 0x187c11087051232) (w 0x249448e834d1226 0x271c1b389dc8607 0x141c32644899286 0x5c6f6464d8a06))) (q (q (w 0x1b0c1e58c1717c2 0x33dc3368cf919ce 0x18343b1841d1242 0xf2e39d87050f26) (w 0x25f4244864d12c6 0x33dc3b183f5083a 0x12c00f83030c1a 0x16fc01f873b0f26)) (q (w 0x1c14065810f0b3a 0x222200fc17d0e36 0x7c4dc403f8c12 0x222435489b28097) (w 0x2a8c4908c4f0c82 0x5f64de89570e8e 0x3a740be85f7007d 0x26f43c9871f0a32)))))) (q (q (q (q (q (w 0x269c4c3898a807f 0x1d8c4d483f51a9e 0x1e4c39d895719be 0x39444d9417d82f2) (w 0x5f42fb86091112 0x26f42b286591132 0xfc49c861f0442 0x16fc4d880c90e1e)) (q (w 0x37201fc01f0096 0x1692025c03b006a 0x5f631380c98af6 0x2092181c66f0fb1) (w 0x327c32c8bd90aba 0x367220ec22f0592 0xfc48644898afa 0x157611f8e068a33))) (q (q (w 0x327c32c8bd918f9 0x23b42ef86b48fb3 0x36ec4778215119e 0xfb437f8ea9083a) (w 0x398c423888d19d6 0xa843a988fb0272 0x167477c8607175e 0x1c3c48488f30cde)) (q (w 0x16fc48185650c3a 0x15f42d2441d8702 0x23d20aac30302aa 0x244447b8105083a) (w 0x107601f80cb0a32 0x1dcc1498e5b0351 0x29b454a8a9714c6 0x1ad6224861d14de)))) (q (q (q (w 0x23bc35a888d1709 0x23ec248813902a2 0x1874387859d0c0e 0x16fc48185651222) (w 0x107447a88f9069a 0x107628c803f11ee 0x1c3c479879713e5 0x261c47a46b58e3e)) (q (w 0x25f23a9c70f0f26 0xf2c16d89630c9a 0x1c3c30683d1182e 0xf2e3c9871f0e76) (w 0x2f945e881531325 0x127421f84450662 0x22340bc8a6d092e 0x42c11786591132))) (q (q (w 0x27ec1e588ed0226 0x23cc337859d091a 0x1d4c47c873b1212 0x240c2b288f7181e) (w 0x10743c980cb0b7e 0x2e0a065c03f0a32 0x23ec66f86b50bbe 0x23cc47b85650196)) (q (w 0x10742df8903181e 0xfe01f870f0a32 0xba2065c33511a9 0x30ca0adc3b302b6) (w 0xe943b1875f06ba 0x170451242e99dfe 0xd221e8c03f0797 0x2d406e4349933e))))) (q (q (q (q (w 0x14662a28686883b 0x1ef2326c4671115 0xf42337c10b0226 0x2a0a1e8c03f0b86) (w 0x1c8c795466f8cde 0x1d4e01482788d6b 0x1dce0c28bf11a85 0x43c42dc8950309)) (q (w 0x21961a6814b0456 0x2c345368a8b06d5 0x22260c287e90fce 0x1c041ce4895821e) (w 0x369c41b48f18de6 0x842479c1511b0a 0x2e47a5820916b6 0x5445dc88b09227))) (q (q (w 0x29b46ea48b1869a 0x1e4473491794de 0xb5416b848a9243 0x24d62c087028917) (w 0x3ae1aa80eb12e9 0x12021aac3c51d11 0x2c724a9c2d505ae 0x3d41b1495f8762)) (q (w 0x23ca07ac7030b36 0x1b840d448f388b2 0x25c6739868c92d3 0x25d633e8dbf0b35) (w 0x25924bcc14b0ee5 0x13c42aa4227844e 0x83c07c81b289e3 0x3c409b497d8422)))) (q (q (q (w 0x27ee52d8d8493e7 0x3a12288c5110991 0x842502c4471dee 0x8ac483406380c6) (w 0x17a432d4a5b9252 0x23fc59a4a638abe 0x23fe22c81511512 0x22344fac22513e9)) (q (w 0x245c4464a71922e 0x2a3e24483029513 0x255a54bc15f188d 0x4b42cd4aa39962) (w 0x1b5e36b8eb8954b 0x37ba47fc62f11fd 0x2ace24e84970662 0x65a2f8c8850be1))) (q (q (w 0x2584694488580f6 0x29b41344abb8c1a 0xd6467a4269952a 0x288c2228e4e960f) (w 0x2752588c8251566 0x336c32c4b359c16 0x2e0e0a68dd696b7 0x2cd2511ca231565)) (q (w 0x16844b84b3589b6 0x298c588497189b6 0x2ee60a58d0e970b 0x2f6608881090f81) (w 0x20ba607c1651e21 0x241a417c8eb1802 0x147c33a4c01807e 0x305e2b88c138a46))))))) (q (q (q (q (q (q (w 0x173a59cc43d1671 0x118476545cf821e 0x3bcc4ba44619642 0x2fb62c08bec92eb) (w 0x3f2614c16b0749 0x15f45ac40fd8806 0x30ec0868a2296b3 0x43461b4c2b8452)) (q (w 0x30ce40888150f6a 0x1a2260ec3431839 0x264a54fc687153e 0x2e046134c439706) (w 0x30dc3de4b818836 0xa9c6144c27821a 0xb041b882c49853 0x3a6074830286e3))) (q (q (w 0x3062181c4d10b35 0xc6c1604c198516 0xb842a88a7f186f 0xd6c1ac84c517c2) (w 0xcac3c34c478dea 0x2a265448cea989f 0x2346117823711a1 0x1b2262bc5c3007d)) (q (w 0x16d419086850a96 0x1e2c3c686f91dfe 0x3a2c49646858e46 0x88410d890d15a2) (w 0x27b2632c9e71302 0xa841da8e9b1612 0x2c2609a8bf693db 0xb125cbc3b1172d)))) (q (q (q (w 0x1bd45d84bf7878a 0x38ec36d4bb18dde 0x120e192848298f3 0x1d92034c0690749) (w 0x1b946d54765884e 0x17141d38a6498fb 0x320601f899a94cb 0x29963d185c514ca)) (q (w 0x108c14384670969 0x29946408c7f074e 0x26021d3c7a30b8a 0x14dc5c045c58b7e) (w 0x28ec1e8853d18fe 0x318452782270fce 0x239c2ff87a30cbe 0x51412b892d04b6))) (q (q (w 0x12345568ea7121a 0x17141d385bf0c9e 0x89c2db8a16844f 0x22416242278b7e) (w 0x170411343a79ac6 0xf463728aa6844f 0x319a29bc5f917d9 0x2bbc50185810e82)) (q (w 0x35fc34686c10546 0x1c7c35f866d0e26 0xa8c3aa86b68a7b 0x17166168d91059a) (w 0xdf438183011775 0x2bdc14e858306b6 0x152c27386891406 0x331a3aac71f1302))))) (q (q (q (q (w 0x311c50182f700ba 0x16043a0870306b6 0x14f433b875515de 0x19b438989810506) (w 0x177229ec71f0d7e 0xf8c1f7896d0efa 0xb0417b86b71d9a 0x13444c086730b8a)) (q (w 0x1d04381805d09d2 0x1a2457785810e26 0x1716336871f0546 0xe144f382151bed) (w 0x252c2b281511162 0x184c717877d144a 0x1d044c085dd1aae 0x299620888648eab))) (q (q (w 0x1d562c085930ea9 0x1234208886515a1 0x2894526897f125a 0x17cc2ea82cd0bf2) (w 0x31941c248658e82 0x252c2b281511162 0x184c717877d144a 0xadc43285dd1aae)) (q (w 0xfbc1f489d10eaa 0x9fc76683e306ba 0x1a2436185c50cee 0x260427482a3142e) (w 0x136c29e89b909a2 0x1c7c33687410e06 0xade57785810e26 0x3fc31e85930bb9)))) (q (q (q (w 0x1c0c15b8a03185a 0x1c4c57785810e82 0x3fe38f86bf0cda 0xade36084e31afd) (w 0x6121f7c6a713b1 0x1f042e2c189004a 0x212c53788ad16fa 0x200c5fc4755908e)) (q (w 0x1f74022804912ba 0x1f9c07585c50312 0x52c30f8917140a 0x3ae38d8c44808b) (w 0x35b22e8c4690ba1 0xd1a20bc73f082e 0x552401c2d705b6 0x2f2c2154155951e))) (q (q (w 0x100c0dc48658516 0x222c19281e692bb 0x12d2502c2d5054a 0x3c40b94a8f961e) (w 0x2b461da8d14954f 0x27ea57bc0350d35 0x2144e149fb869a 0xecc15082c316f2)) (q (w 0x1dac4f64b7982b6 0x2b625c0c7271cba 0x34ea5f6c3b9083e 0x101424a4bf98056) (w 0x1c643c98ee0892b 0x9bc00b8932988b 0x1aa44b0401784e6 0x180a137c60f0ece)))))) (q (q (q (q (q (w 0x844390854d0aa6 0x108c3888aa28c07 0x9b4276460f92ae 0x32ac221426d84e6) (w 0x1c6c2dc801684e7 0x16a2276c98112ee 0x114462f493389ba 0x255c1dd860e92c3)) (q (w 0x1f8e3f18dae8c1f 0x25de19a82310939 0x1d32551c049030d 0x311e35182051d42) (w 0x37ba62fc16f17ad 0x22aa630cab30812 0x1414284850f0b72 0x101469a4c6589da))) (q (q (w 0xc843654c67869a 0x2c3a63fc68d0d0e 0x186c5784c818172 0x19aa644c5e70bc2) (w 0x143c4388b051bfe 0x13b42828509098a 0x19f417c8b548cd7 0x2dec4314b059ace)) (q (w 0x131428287090e8e 0x21c2265c4cb09da 0x319450a866b18ae 0x13b428785050a12) (w 0x280c265c4cb10d2 0x143e38b8aa48a0b 0x24d22d3c6dd0b4d 0x3fc33d466b8e82)))) (q (q (q (w 0xcac58d8a4f0e26 0xa8402e84e70582 0xfc1e78a4d1002 0x279c10f817b0cda) (w 0x14f46ff40ff942e 0x14f447f8a4e8a7b 0x285c07f83a913a2 0x1efc61540ff9342)) (q (w 0x29645bd453d82f2 0x218e35d8cba9003 0x3462434c1090f69 0x33b2438cb0d14ee) (w 0x10fc64449358e26 0x125c32d86590616 0x3a342444a59893a 0x309c5114aa59742))) (q (q (w 0x26246078e669447 0x2cbe03e8b2e9637 0x2d564de82831469 0x2692615c5e70cb5) (w 0x151c06d4b5596aa 0x3196129854781ca 0x32265d38871111d 0x52c0a78bf10311)) (q (w 0x219e20288669927 0x26b64ea89ad069a 0x39ba64cc5c3149d 0xd342dc8a1b0296) (w 0x2752651c91104ea 0xe12653c709130e 0x2d0a654c61b0ab2 0x111403988271a76))))) (q (q (q (q (w 0x10144338c93029e 0x52c51f803f14a2 0x16e41e28a1b13d6 0x328c08481110e5a) (w 0x282464d8ca7069a 0x24441b2870904ea 0x23ac1e2883a9687 0x8ac11989eb1262)) (q (w 0x2d0c21d8989046a 0x1174546483b9222 0x62420787e714de 0x1e41a6814b1926) (w 0x2ec450d82d113aa 0x2b9425185b911d6 0x26241a182ad0952 0x77c48882751492))) (q (q (w 0x28d222ec83b13d6 0x26242588aa904fe 0x370a251c241078a 0x186c0c285c51486) (w 0x16e450d814b1926 0x2e9c68386590bc2 0x29bc5048a490aca 0x2b243f7882714da)) (q (w 0x2fda254c14f105a 0x275458d82990066 0xfd417c8b0f0952 0x9d44c4845d0946) (w 0x27ac3d28a291222 0xa1451a445d9076 0x104425444a39636 0x21ac1af8b968953)))) (q (q (q (w 0x1a5c251827d181e 0x24c425489d50e3a 0x28a4488827508ba 0x117641d89eb0f4a) (w 0x2c3c60780b919fd 0x26244ea882f19ca 0x23ac1a183c503be 0x2e45878c1c8947)) (q (w 0xe413e80db1552 0x3afa254c3430066 0x1a5e4b3886b0242 0x153c16e89150d41) (w 0x68c104820f01f6 0xca403e886b0b06 0x29bc1c482931642 0x2e450d88270296))) (q (q (w 0x105458785b9029e 0x2aa41488c1d07ea 0x128c1a684a90d2e 0x8cc49888eb0686) (w 0x28a422e82150456 0x2af41e287a50f42 0xd9413a898913d6 0x269464c883b1222)) (q (w 0x8d421d42dd949e 0x290c3de8ab288bb 0x6140c485c50212 0x209c5368a6f0296) (w 0x2c34424882d0fde 0x24445048a49029e 0x244422e82750db2 0x2c6c4ea8c9905ba)))))))) (q (q (q (q (q (q (q (w 0x269451a828504fe 0x28fa22eca4f16aa 0x16e450d84a3807e 0xb7422e840514a2) (w 0x2d5464c8365149e 0x1b641b284a285bb 0x28fa22ecc99149e 0x34ea251c709042e)) (q (w 0x16f42e28b5908aa 0x28244ea86979b16 0x20be5368911028a 0x1efc4178d871469) (w 0x226444684db09be 0x187c51f8659070a 0x15944888221028a 0x128c3d28a290db2))) (q (q (w 0x207454544a3929e 0x29a236cc8671aea 0x289c1488b3509f2 0x10f46f382e31b02) (w 0x4240888bd10db2 0x28bc0a2888917fa 0x26b41c085b91436 0x9d45048a491312)) (q (w 0x253c488821f06ca 0x294425189eb080a 0x2694527845d0876 0x87e5aa82dd1932) (w 0xb7603980510311 0x4a21dcec91971 0x117630585f918ca 0x128e30585f90025)))) (q (q (q (w 0x74a27cc66d116d 0xdba07cc0f101f2 0x33236cc10f0822 0x22d40ee40cd847a) (w 0x1c1c6aa481d83aa 0x20ee31f8aee905f 0x2d7448983150e71 0x333c07548b5816a)) (q (w 0x19e2075c66d1936 0x19e60558c530a5e 0x1846281850b0c21 0x1b2c03a8d911675) (w 0x1cac3be8c7f0f56 0x16a2475c54f0e36 0x52c53685bd1752 0x31e19380c69227))) (q (q (w 0x26bc4dd8c571369 0x2d3c0f3494f8b72 0x4da4d6c5b1140a 0xd0c0e649bb801a) (w 0x19ec2938af6839b 0xb62502c2850cee 0x36ec16cc88d152a 0xb62504c94f0e62)) (q (w 0x37b216cc94f0e62 0x2f8471e84d90ce2 0x109420a8b0f013a 0x68c405859b03aa) (w 0x2cbc26585830242 0x88446b89390686 0xb6432c8cd5042a 0x28242ef85eb1236))))) (q (q (q (q (w 0x16e42e189af11ee 0x15944a78957136a 0x132e5a88652882b 0x1e6c38c8b730e59) (w 0xf144c546719372 0x19c63388a2f9372 0x2bde38c8bc710f5 0x27be12889ef1d15)) (q (w 0x297258dc5b91371 0x69c1074b359b7a 0x105425481cc9677 0x246c46b8c691316) (w 0x282416c85eb19aa 0x170c4d788f70c3a 0x28bc4ab87090b72 0x26e44a784591272))) (q (q (w 0x1a720e6c671137a 0x52c59a441589ba 0x26bc47b84a98c3a 0x7344a785b90b86) (w 0x7364dc8671137a 0x1a7609c8e5d1315 0x136c46bce131315 0x2d9c49c869d0b52)) (q (w 0x26d432c88c70442 0x26bc30e82d914ba 0x7344d389b9129e 0x1a7633889bd0aca) (w 0x2c6c34e85c311ed 0x5ac460469d9372 0x1d41ce839b14fe 0x1a7421e88d70e3a)))) (q (q (q (w 0x24e44da81cd134e 0x28bc2b286590442 0x18742e188f705b2 0x19c44de8b1b135e) (w 0x1c1c67340759372 0x26e403a8f1a839b 0xb660d281d280eb 0x1772338cf2d0cb5)) (q (w 0xf42cd469d912e 0x5bc39485b49183 0x31e2a980c691af 0x246e03b807317a1) (w 0x24e62588c81041d 0x83a4abc4490edd 0x1d8475c4a09847e 0x1c8475b47618e42))) (q (q (w 0x1e5c3b04a2f8f2e 0x189411086588ec3 0x2d0e03d841c9637 0xe825a8c23f18bd) (w 0x2d56394835f02d2 0x26ea5b9c5f917bd 0x17e474349bb802a 0x25961198964972f)) (q (w 0x2f8a3ecccad0fb1 0xcee19d8341161e 0x2ea638984d7190d 0x1e2c6c7832516dd) (w 0x15646654bc78e76 0x3ee07d868a97bf 0x1e425f1c3eb17fd 0x1b2a2d7c5ab0b5e)))))) (q (q (q (q (q (w 0x19b47134bf7864a 0x268c1e4890e97fb 0x110c28d8824981f 0x1dbc3a6874f0c56) (w 0x2a5445f8ae71976 0x1dbe39888270f96 0x9a2434c11110d1 0xbcc5ff42698c3a)) (q (w 0x118c6f04ae787c2 0x248a1a0c23f0682 0x2ffe4d78901021e 0x317e26980990a61) (w 0x320609d81411cf9 0x326609d814117a1 0xd5c1bc83950f85 0x73c19283a4872b))) (q (q (w 0x22da0e7c727054a 0x160c3818bbb1c3a 0x1c54393866d06ae 0x1f0e16b82db0036) (w 0xf9c3e181230729 0x1c9c2c1870307e2 0xe5638a83570cda 0xc041f3c12306f9)) (q (w 0xa9417082870cee 0x6c38a83570cda 0x1e0c5fb47c3872a 0x3c407b83a50e06) (w 0x22dc2a5871506ae 0x1c9c33687c30d12 0x19dc180837c81ef 0x30b21bec715050e)))) (q (q (q (w 0xdf417081cf02d2 0x22dc344854b01ee 0x5400d83950f86 0x6e1ab866d0e4e) (w 0x3de33d842b0989 0x1a1c15384c70516 0x6c38a866d0d12 0x14121cac727002e)) (q (w 0x3de38a80f70516 0xa1c1be85910cf5 0x2d3c3c18b170e06 0x22dc03381cf074a) (w 0xd5c33680f7054e 0x1c9c00b801b0e2a 0x6c07b41cf872a 0x378a00dc4ed0cda))) (q (q (w 0x6c143c72709d2 0x252a00dc66d039e 0x1b2a07fc90d01fe 0x1d9a0e7c3910a16) (w 0xcc4169428b8c12 0x1c9c61442d3865a 0x1b04335801886fb 0x2ec2b680de872b)) (q (w 0x141415384f88b23 0x1a1e57786748cd7 0xd7436182e10d5a 0x3bfc1d287890dda) (w 0x19b4393846b0f3a 0x198633082e0874b 0x1c9c6aa8efb04fe 0x76433285308f13))))) (q (q (q (q (w 0x1ab44dd8975014e 0xd7458b859b036a 0x2d2c1cd8b251582 0x2bbc2fe878907a6) (w 0x6c33687270e26 0xa9c00c8067074a 0x141433584ed0b7e 0x20bc6918cf0836b)) (q (w 0x171c3838baf15de 0x19c274801b036a 0x1a1a0dac5050cd6 0xf4e35683a58e26) (w 0x198433685050032 0xa9c27687271df6 0x349a330c50500ce 0x1996153872709ce))) (q (q (w 0x2bbc1d28d3f105d 0x14a4678466b8cda 0xb6c1c845298a5e 0xd745854391969e) (w 0x4740958a028a5f 0xd1c18c897c8d0f 0x43c44d43199006 0x1d963578764868f)) (q (w 0x192e28185070c95 0x1e2637b87431d99 0x11923e1c15d1109 0x1c4c685446589da) (w 0x45c551838a9007 0x45e3ed8afb17a2 0x1f6e1c38df10711 0x221652e83131975)))) (q (q (q (w 0x17ce2f985fd1155 0x181a44dc1a5041d 0x1e5c35a46078e0a 0x22de38b8af48d6b) (w 0x3d22092c24f0249 0x1c5460c49758496 0x219609a886492fb 0x105a2e8c16f0ba1)) (q (w 0x1ca464a441788c6 0x2a8e2c08b7288c7 0x180a145c70f0515 0xe045c046038c92) (w 0x1b8e09886e295eb 0x9ba592c23f17ad 0x1c6c4f6426f8e76 0x2d2e26e8ca893db))) (q (q (w 0x264a19dc2530675 0x88479844bf897e 0x2dce0848f1e9327 0x2e1228ac5151a89) (w 0x359c40e4b81845e 0xeb47084b85840a 0x1e7469b4bd788ce 0x30a600985049833)) (q (w 0x2faa64ac1a70346 0x2c646664beb85aa 0xbe40204c4d989a 0x148428f881d03ba) (w 0x2a6e2088a9a9947 0xf5e1ec83d7070d 0x255a1ecc09b03b1 0x1a5611484490d2a))))))) (q (q (q (w 0x19ea653c91b17c9 0x2b8c6944ca99916 0x330e26980409963 0x17d60d385f50bb9) (w 0x2f824b8c66d12e1 0x2c061dc82c51602 0x2c842a589ad1b21 0x1bfc1ae8a7f1186)) (q (w 0x2c861508bcd076a 0xc94616806716b9 0x331e5a7854b017e 0x1e2a65ccc2d1971) (w 0x2932665c7410c82 0x9143e14ccd8b86 0x32ce3738cb28f87 0x2cfa147c6eb051d))) (q (q (w 0x109c56b46eb86ae 0x1186150846095af 0x185428085631855 0x2b722b1cdc50c36) (w 0xd4c69a4b3f8c3a 0x1d542b1435387f6 0x213c14a87559592 0x52c1968daf156e)) (q (w 0x1d544274295846a 0x171408b47558296 0x226441c87bf16c6 0x2f94411840b0ac6) (w 0x8d41a98dcb092e 0x26a44d382950296 0x26dc4d5894f00ea 0x22f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,3910970977696532963332),(3,1491011),(4,62870599741582824055120008),(5,1805979735667294212),(7,963870386419851397),(8,5131994374424140835061297017135237),(9,119860593524869),(11,135255434117283),(12,119860593524871),(13,127008962437301),(14,119860593524883),(15,76473081297118850762317849),(27,8117414157133615939717),(31,1139537711398584407),(34,16118654181955354913900530910475026457),(37,7674732831760427630725),(47,122607224676495),(48,113260906135695),(49,67102725648525156399890567),(52,74356280566225577106915463),(55,10330320810210796642311),(58,12953485364),(69,554659403773521579766935830664),(71,578524555094182224912445523076310490021892),(72,386605299501656585157741767432309592686596),(73,45199187740554295383354310704821764100),(80,436899745752399889),(89,1008912431551160473),(95,74357461319992923332534415),(98,131401304367238),(99,131402243891334),(100,1540282755714834454),(101,92368640942129),(102,8191345248066774179987),(116,1033125767164584837124),(117,1121527164602982526),(119,8781690628261239111817),(122,41543364945224170936755318475294425268),(123,8449626698791435518086),(124,6936696433976968110220),(125,636378258216773486448148144275),(126,11806208975238309601309),(127,41210753672992058462608433429072822424),(128,116010960257179),(134,14942159953224739758086),(139,6490987622320864712269179835023385),(140,3579082729299630088217),(143,968373436358566035),(146,8117414155484079988869),(147,55617266207344130883035289),(151,19647332235236435579551764),(167,1387141674270367780),(170,6936816843471500443858233213370372),(171,212945636025492529259076435972),(173,1040432130579177619),(186,62870046267194771252543621),(187,1135033015347019909),(188,3547457),(190,1540300897656692758),(192,1261043631469543441),(201,12987070831176628568093),(212,12618144956902162448454),(218,5172586446448372684989348843765892),(220,4685909879624235917343),(221,124826276785102180816461828),(225,11806335077677747380245),(229,67707446749699107198189704),(230,1153058409308528824),(231,9372081034555299414190),(242,7748727289401961281181636551303190),(243,8781690611767021191318),(250,67405731727066671241920652),(255,29319919527921814218211350),(258,16913375373),(267,9445854496202427998377),(271,17047003262),(275,139103321989303),(305,115465033918161135642271766),(306,1130537661654139028),(307,2150098845719631841347876782391300),(308,124834577955048838641868832),(309,1878219305859563570),(310,134155788198051),(311,631425893596569014752557375636),(312,73751264213558706180432020),(313,2576128492272046993798201755557932),(316,160531650748420),(323,1040455773166428295),(324,1062975419295572101),(325,1139548160517578940),(326,810742502202318980),(327,950360688592978068),(328,1026919682631049348),(330,20771337609743961784390301034488389657),(331,161631296610310),(333,59848285192545700758487175),(340,819750800968704134),(341,1035927981531652230),(345,1121523314164293758),(347,1148544913740849359),(356,122113314269300151913193504),(358,139104865722574),(360,636375536251859229494211821730),(361,311992928832496105195936555038),(364,56826413324834500674486412),(366,1261029338288168967),(367,9335065917328211648672),(368,102266259734690),(371,1010252768456969887097486237749),(372,2854839792045954074922703708873050319756689558),(374,15385147558008279416877),(375,128452353101016640017170444),(383,906265805156997944005959802933),(385,9003042553245302628500),(392,14093884496541143916583),(396,36890498918795727779632172291293675664),(413,544751954487240799467821211788),(416,477898356109135971996419629198),(418,864788446912512165),(419,10330415388002196004872),(420,9371810785588147372176),(425,37781330218942360132517910),(426,9445854497301805408425),(433,837769598330101906),(435,26296534923593984560586777),(440,6973684508163130572936),(442,846777897163456660),(446,8523251546600273862791),(447,626465669077027716290032435348),(450,29319919505397767626555414),(455,423386195876323335),(456,9372081034555299676359),(457,571986031110001813932322513032),(458,5172623589183797945817184697991303),(459,8781690634858510205062),(460,240186664709712207524212817951),(461,855785096552431766),(465,66499000599473590939918484),(466,1062975421309206734),(467,55617081717386494491099270),(471,9408708772936409096342),(475,9003042556543501901988),(483,12416393280),(485,16644251744),(488,1153060609405583580),(489,8449626719135353905325),(491,1396149423549374486),(492,66497856833787026402918545),(494,1270082716897075218),(495,124826092160020613624643610),(499,9002857884217955877011),(502,571978473257269585834351525910),(503,6247291675880199660605970904662022),(504,9076897086833086128283),(507,15200689127221835259936),(521,1589822351347335190),(522,103367843486942514576285721),(523,9334921798841399500947),(524,851279847053607069),(525,1139514621721690274),(526,62870046294216368882516103),(527,869298644079460514),(533,125909249327237),(539,1135012671898681500),(541,74357461319984127709347991),(545,14905541226988472623148),(550,124830113842983000930181145),(553,1720444882952609823),(558,547227834528895546174341185669),(560,8523265057949247414408),(561,7932955736241568268447),(562,140200686117036),(563,869299743725289634),(569,860288145685758111),(573,77380661335251488196714671),(577,9372022455321329352886),(578,1144019871287656606),(579,11474446838077608960055),(580,1540282755446136851),(581,1144019320927789214),(584,38386973832963681350492182),(586,11806479192865823432752),(588,1139536614974202029),(591,1148544911861473446),(593,121509860581509),(596,38388006895679900456771609),(598,37782953658532082238308398),(606,38387453493361538668937248),(607,14648255077280829849604),(608,7342659926432953974919),(609,1121500773102297223),(610,887298196832829572),(611,896305396087570564),(612,950348591616016516),(613,37783433305411993916276796),(615,178125984538628),(620,125358017388676),(624,1468220762757849094),(626,74357129229057803783684231),(629,126458200178887),(630,163),(631,126457663250566),(632,589328980125787105439928926342),(636,1040457421293019302),(638,12913288357932668919838),(639,32071438946930506450836585105069342852),(640,15053020595190753755202),(642,9798992004),(644,932334193106534532),(646,14020088505352482988085),(647,990907379897245849),(648,65894242622850078675615876),(650,307041169708493862060008423452),(652,9076838540037863366854),(654,128452353245149422426816524),(660,1121523316177870989),(662,77380587498735597457416340),(663,860288146155643045),(667,140202430685341),(668,345768760463617649278324521429855204778139),(669,227057674674255),(670,71946615370704290957571459192589565958),(671,128452427041132916653998094),(675,7637744768020833730696),(676,14966907031),(680,1108012517093875847),(686,626464157218677831915835392145),(689,1010265462141159845005101645856),(698,15034097808),(699,130857387475110),(707,1116998822943662096),(708,75566055071188231870718099),(712,68009715098090362155139208),(719,1139531116677685405),(723,1540298698364862486),(727,9408965508355027689662),(729,981886983952621719),(734,15237433991081509568537),(738,1261025489527685125),(743,53175367506875337320618076055888175129),(744,7932969247590541836447),(745,124826092304153396034289690),(747,38388007008281438160666684),(749,1139548704904274066),(760,307041169708493860410606764060),(761,136354543149262),(762,75566165760667020611018909),(765,1139547059999326365),(769,77076954032733892203765910),(770,8301958157414907936913),(771,1139547610426122409),(775,1139516819536814132),(776,1135030266232430748),(788,1540281106178498585),(792,11437274089915827871769),(795,1148554259522642124),(805,1144037465621446861),(806,69822587354720235020370070),(814,136353804386401),(816,5172586446448372684998147017162884),(818,9408879933364500881543),(821,5050891988826462662457761843183748),(823,262463237855265752723526688774),(824,29319845686869884097708052),(828,8449383495065305981060),(831,1108016365720461478),(833,9408771818932743168154),(834,77380661294731186580938902),(835,136349710721158),(837,77682892848727232232439986),(839,1148557009912176828),(840,8377207150223629689048501349703702),(842,314473646274561299195126587417),(843,4605569436299408136941458669383741015396106246),(845,9298226478423836270728),(846,619037123143232545580291358899),(847,1062975421309026468),(848,139654017630414),(856,138554371768524),(857,138554371768492),(858,1148557007093506231),(859,138554371571884),(863,127008962322565),(868,131407076245678),(869,139654017433774),(870,7895918079571503816727),(872,77378373727307818400473245),(874,1148522919883980959),(875,51512777764949918573015996796458410015),(876,11363757328497979400217),(881,8449347462419258081413),(885,7932928714644005372054),(924,59847953106111429574983815),(930,1121500773102297238),(937,160531650748429),(938,436943330464094731048757372728776155406342),(944,77078356084376432981581986),(946,9445872497405053116589),(948,12618009843414641926169),(951,51344007512730298545539453113579569196),(952,1400689311288639550),(953,18135916674775919785852948),(955,819741999438700567),(956,9335174032860554731704),(957,14094852773211485429791),(963,19647258394216945212899348),(964,9408970008103478436002),(966,1153061708313116862),(967,108313439240333),(972,140204444229813),(975,1387141674538803220),(984,63477573991950504935607605853692813374),(985,67102393472023290916814995),(986,1769950938648330244),(987,62870636653085369849487502),(988,15385147558008749203476),(989,1751958533056086060),(990,1823994134176776196),(991,3547417),(992,1842008532686258180),(993,6789117975588439728263),(994,9224480056518695641235),(995,9408947493956987871391),(996,37781330218940160975093792),(997,3547445),(998,100615985537171),(999,3318029),(1000,3350797),(1001,14093884496544365551703),(1002,3481873),(1003,1769972931565568044),(1004,8032705751221024314995692940820509),(1005,11438305414230294315014),(1006,19949194611137382822494212),(1007,3318037),(1008,3350805),(1009,11474311698749485088793),(1010,7121262956098378498064),(1013,228704928890912),(1015,3514649),(1016,1540278906014556182),(1017,3219739),(1020,3318043),(1021,3416349),(1022,3514653),(1023,3547421),(1024,9298258017367942111428),(1025,9224480049372071608498),(1026,3547423),(1028,3350817),(1029,8117414157133750182035),(1030,3252517),(1033,3252519),(1035,3350823),(1036,14352044320389790793794),(1037,2555846082366163931527589801771038),(1038,5111711971772587458231506138464396),(1039,14794766178158820032578),(1040,1441249191900184608),(1041,1842030525603495980),(1042,14942340130748496445506),(1044,9371986446865275478185),(1045,3121461),(1047,1121523316177797284),(1048,209463475404832),(1050,3449143),(1052,3547447),(1053,8449613206687204286623),(1057,1724911646188912676),(1058,14093884498193632993367),(1064,77378373727311667563593878),(1065,3252549),(1067,3252551),(1068,3318111),(1069,18135842874288826065534996),(1070,1139536614974398628),(1071,19647258394216945212899336),(1072,3481929),(1073,1720444885033271375),(1074,125906430894213),(1075,37781330218939061262123040),(1076,14499438108649850052614),(1077,1143994578694602878),(1078,963850593599782998),(1079,819735405523927094),(1080,15385147558008749203492),(1081,684627416702812184),(1082,1711436586065240109),(1084,9408965508355497320607),(1085,1121527164602957921),(1086,10330415389651463372805),(1088,1008886589873487968),(1090,1720444885033271343),(1092,232759023736076107084845989908),(1093,8523251547150365327510),(1098,232759023736076107085114449942),(1099,100067639189659),(1101,67102393593621030745907342),(1102,136354475475031),(1105,3481969),(1106,557135889458790364289495687303),(1108,59546533321462762991394950),(1109,136354073264332),(1110,3449113),(1111,1116993323170717828),(1112,28412966809700322802835487),(1114,345764107516461581816024105375965100703879),(1115,103366442524819),(1120,9003002015350158303365),(1121,1040455772025577641),(1128,702640713217089569),(1129,725163654659670032),(1131,8191322758108935544991),(1141,349852148927503761762194933691601900609633),(1144,950363987329343654),(1145,38386604753960420403027993),(1150,9408965514402811355326),(1151,69824827285535),(1157,981897982155882520),(1161,1022612829911044034013405044761),(1162,9224493560170953719986),(1163,15237447501881062907935),(1165,1787965337627672585),(1168,136349105725449),(1177,1540282755446333462),(1178,129757876101284),(1180,302202813305305106477898385022807729979537),(1183,1148555910400819431),(1191,136901278269492),(1192,15053034108739421585474),(1193,864796144030818462),(1194,8449455565305607004329),(1195,14093884496544365289527),(1196,140754468380829),(1198,4685909879623765975069),(1199,1148557009912078519),(1200,1720444884026351671),(1201,77380587633871626778149068),(1202,1261061223655587857),(1203,6383334645262242160775),(1204,12618144956902162350131),(1206,9445881522749135503548),(1208,6288156113455261357939290202890290),(1209,77075810226508334890238102),(1210,8301967182756440096913),(1211,1441187618913198097),(1212,26296350433634148407255060),(1213,563000535318634528),(1214,1062975421308903557),(1215,5172638446277990141194655717916862),(1217,9408979015306290380975),(1219,1153058410180567209),(1225,3579060207449779937300),(1231,1144019871287582878),(1238,76775312909674340047839398),(1245,810733705035423879),(1248,1153058410314866869),(1249,69822218352273219801628804),(1255,15237433991081509568534),(1259,1585389670891126816),(1260,762591013689665897835383635974),(1266,981897982156210240),(1270,631424684191034964569100369974),(1271,633902376256387104909458383001),(1272,11806353092076257116189),(1273,6641530511650326749316),(1274,12986944727638753157151),(1275,67103020661321796974485639),(1277,26296424243129542303227924),(1278,9187347846801680384148),(1279,9003074084491283046569),(1281,136349240836228),(1282,76171329678278180098875525),(1283,1585320401322909721),(1284,67102393467518591576449166),(1285,7047444454062500708488),(1289,1121523316177813670),(1290,981902380337037398),(1297,3568500365629460897857599763771208290642575366),(1299,963857191877664901),(1303,631425893818038048723517841570),(1308,1139532766213562525),(1313,103374594950219900188172295),(1315,136902083264576),(1317,138555176222816),(1321,1396149973036736550),(1322,76473782579684604398510133),(1323,2892057),(1324,32156604310670426799206251203684471897698089664544),(1325,1035913686403522593),(1326,1720444885033271358),(1327,14093884498192558907423),(1328,6383316631413488566420),(1329,1585320400316006429),(1330,37782510923150869070585881),(1331,28412966809682178847457300),(1332,28412966809682178847457288),(1333,633901773675207329297907171490),(1334,3383639),(1335,3383607),(1336,3579082729298489434143),(1337,18740379584583234373206036),(1338,11474446839726003904543),(1339,3416445),(1340,3121505),(1341,37783433354953239219109968),(1342,37783433354953239219109920),(1343,130857387319462),(1344,544759509646406076895413289100),(1345,14905446626656480772125),(1346,28412966863725374375903249),(1347,13023973324872827199510),(1348,3579060207452061884447),(1349,1540282755446104086),(1350,1396149973036736534),(1351,633883637795502612615481524381),(1352,1148557009912430812),(1353,1153061709319864540),(1354,3383679),(1355,7121271975399778410649),(1356,38388006873161902521286687),(1357,11363757328498918924313),(1358,11363568183911840456729),(1359,9076870067985174937806),(1360,77076142159802075190575246),(1361,1126021967331451037),(1362,6937351639313341500753323632287763),(1363,7895918115861831000198),(1364,869299742987010207),(1365,9408979022452780179644),(1366,1116981224716894238),(1367,1540278906014343187),(1368,1157565308677881920),(1369,122113314174702019414515744),(1370,9408979025203170083004),(1372,3137889),(1373,76473782489586229948162196),(1374,141295700901952),(1375,631419243840446821342454792354),(1376,9408668240539762811030),(1377,9408668240540568117398),(1378,38388006895683748747452445),(1379,1008905833676054624),(1380,3514721),(1381,1589806406616612896),(1382,1445708813008764960),(1383,2629941),(1384,9187518980837935972488),(1385,551308944146907815804070701346494366138372),(1386,9445872513898734166197),(1387,633902378470266619079974912173),(1388,73751411801025943365296276),(1389,15033639008),(1390,38388006882169101775986713),(1391,16711483478),(1392,9408979022453115945148),(1393,1139514621251829917),(1394,869296994543542434),(1395,105016045478050),(1396,136349710721076),(1397,9445881522749001416894),(1398,1855536379099480096),(1399,125908712800453),(1400,262470492037476332793191841836),(1401,9002857885867424587923),(1402,1121523313090568342),(1403,77380661416341023655182433),(1404,77380661164109754017243289),(1405,14647012062339038109700),(1406,262472305979671133941301526556),(1407,855784545856987271),(1408,69822587363726335031976072),(1409,9076653869361651695763),(1410,4949474988141426546028659145416852),(1411,3914975527546003575282927209275537),(1412,1031425481885761669),(1413,105015844151461),(1414,3416373),(1415,869298643609600157),(1416,53171269989667405922270528087676682269),(1417,1071983718196240553),(1418,125358352932996),(1419,1148522920622260386),(1420,3137857),(1421,12987079838375883300889),(1422,140204713124024),(1423,1153058410314768553),(1424,9187518986336433758377),(1425,77075699505508196780597405),(1426,549700692145365843257385468049),(1427,9335052421375286984858),(1428,1819512527466643500),(1429,1148557009912316094),(1430,140204712927420),(1431,8523224521153614848135),(1432,96725429056282854917668884),(1433,1139536614974136484),(1434,38388006882169101574660118),(1435,15237582613719651172374),(1436,13024261573393068515350),(1437,67103463518288104782012558),(1438,703187724824897537175839735820),(1439,38388006895679900658098201),(1440,215421214167891416914290016281),(1441,62870046294220767264604295),(1442,37783433305389451108917273),(1443,1391681012522254396),(1444,14020097521897922011165),(1445,436896997912608790),(1446,19647258416744840497987604),(1447,139654017376430),(1448,549710363957796167558068674705),(1449,37783433305410893599178784),(1450,968375087236694163),(1451,38387896215219308503482400),(1452,1540282755445891091),(1453,29319919505398867809271830),(1454,5152286701149998147341654684778638),(1455,1400688211777126460),(1456,37783433282875301464260644),(1457,1396163717401862163),(1458,711652310518341665),(1459,3449175),(1460,3137879),(1461,3449161),(1462,591805161882311353947127013526),(1463,9445881522749001547998),(1464,3137847),(1465,3209972179399069605907),(1466,5829855722268025618455),(1467,636377653753818643135542501545),(1468,8523220013705361375385),(1469,9298258017367942070468),(1470,1396149973036507155),(1471,633883637574137181230851162269),(1472,58492522448082075042694697135748079645),(1473,14647106643980540108804),(1474,623993416772076007855203000468),(1475,39715351877986009869311789911239737490),(1476,75566866777478066511241399),(1477,38388006895682650443800607),(1478,3514711),(1479,26297162157928486959104025),(1480,9334881263145278742681),(1481,7010591510957521100935),(1482,1711437685778513980),(1483,8080394567646874599564),(1484,193520556818464),(1485,37782916796576829731733536),(1486,1589806406750928928),(1487,29319919527907518889558048),(1488,1396277518533058579),(1489,633893309312758013987673882783),(1490,19647332235247982129446932),(1491,193520556802080),(1492,1031445275376517253),(1493,37783433305411993916112928),(1494,38386973855493775927328800),(1495,9187577554022310420630),(1496,9113547359708362563741),(1497,1153060608667295932),(1498,9408708773487305965734),(1499,5131994375935777747448446611333268),(1500,84628017354219986402648089),(1501,1148555905367113890),(1502,37783433354935644885319712),(1503,37783433354935644281241632),(1504,1540298698834763798),(1505,1585320401456857105),(1506,9003042556540749947013),(1507,633902378470275654318923940002),(1508,1022420481855627428),(1509,1022418282630906004),(1510,1148554807130644649),(1511,1711436586065338413),(1512,1787965337157812228),(1513,1121526064957112516),(1514,77077212197062438848536726),(1515,69822587350213886613987490),(1516,15089733919008555704326),(1517,1031427681043259561),(1518,9002839869819446468756),(1519,1585320400450224159),(1520,1040433780048076967),(1521,860284847150874779),(1522,1783483730447679532),(1523,1711436585126035539),(1524,14610298737421724516418),(1525,1135012671898640540),(1526,73751596254952032952402068),(1527,1261083214357930004),(1528,2531609),(1529,828761849185206425),(1530,139654017458350),(1531,139654017433791),(1532,19948973299756890503397382),(1533,552174456161016907438387986568),(1534,1139537714687090857),(1535,7896017197252722999317),(1536,1139509671972495384),(1537,292768062317445137),(1538,92368640614409),(1539,29319845686869884097691656),(1540,1148554257374896158),(1541,9408956492909435797708),(1542,864776896871931929),(1543,1135044007711178776),(1544,18740379517029239962648584),(1545,1099004218328096973),(1546,12987070831177568067609),(1547,9003042556544777068750),(1548,77077323035185856701276317),(1549,9408965504507206557855),(1550,58337681405931763667296401),(1551,37782916796570231319560221),(1552,19647258394216945212882952),(1553,1445673074249875476),(1554,19647332181193240051105812),(1555,1002816059063645395572853194758),(1556,981897982155833478),(1558,117661570228358),(1559,73752887702701769827647636),(1560,136903023714438),(1561,730469250420861735095045865478),(1562,226505905651744),(1563,8818331890087829471368),(1564,1261037034869563397),(1565,10330469431197724491796),(1566,83572548050968),(1567,1139516821281816738),(1568,9150693076925322674342),(1569,119998505593084561081163780),(1570,9408979025202230313134),(1571,7707939642804406692979977426542714),(1572,73752924623186773516009608),(1573,1720444885033402430),(1574,38388006850631809420746777),(1575,53497365864910494728634388),(1576,67102393472023290447011975),(1577,108313439338637),(1578,725166955476254736),(1579,1139547610426015831),(1580,9002857885317668872340),(1581,1117015317564457119),(1582,38385793119740276307787798),(1583,8707854109071897665669),(1584,1000352270420319868178714255392),(1585,53199119357155448965939336),(1586,62569032400989367489888392),(1587,37781330218940160975044630),(1588,869283249304879120),(1589,11437553313092724842521),(1590,1265581322467524670),(1591,208924121587772),(1592,1711436584052031547),(1593,1117010915759415428),(1594,2576128491667288936085707345477676),(1595,1139542110049312935),(1596,1445715960773869616),(1597,1711436584052072507),(1598,1103486374659940518),(1599,9372054001961546662086),(1600,2150098845719631791801134525636612),(1601,77380587498732848476881044),(1602,210015244607582),(1603,1098999269787467924),(1604,37782510945671615986565152),(1605,124809335308436),(1606,10330469432297236119560),(1607,1098999269787074629),(1608,9297974246605583335548),(1609,215419702752330945951726510088),(1610,7600977380114030616710),(1611,38387896201692564689485856),(1612,14647012049144898576388),(1613,16712130686),(1614,1108007568553853078),(1615,1585320401457225760),(1616,626471413061253001856599474333),(1617,343039356096065244229504787093834630758533),(1618,136354073264205),(1619,262463237744553761984097697801),(1620,9003042553244362768532),(1621,122408425186410819356295234),(1622,119688342092277903713206338),(1623,38387896273767753061204000),(1624,9335178530957926088861),(1625,1130504673687797908),(1626,29319919473846178935898120),(1627,56826646987983072070380302455355416580),(1628,609136323133382044984095867014),(1629,1720444885033402462),(1630,66498484090639526938181777),(1631,62870636662092569238446220),(1632,53198639737299335484866695),(1633,7563903741933061734533),(1634,130307430326404),(1635,42207978930738739859051926718686429343),(1636,2576128490155799620174094440783916),(1637,9445881518898898518175),(1638,16912687228),(1640,1148554810150936802),(1641,14020088513050138124341),(1642,1585320401456799761),(1644,515044718053547161499015979150),(1646,29319919527919614859411478),(1647,77078356151939224357576866),(1648,57430433512784046031290513),(1649,76473782561666368001245357),(1651,1153058410180960440),(1652,16643702808),(1653,12986944724889504325663),(1655,564556275143456272935235666085),(1656,1121526065091354820),(1657,9187519006128649724039),(1659,140204712665245),(1660,1121527164602982497),(1661,16710811672),(1662,8449437548707872800916),(1664,704536),(1666,4612122917624860639254),(1667,563003284903133216),(1668,12617964804669589348377),(1670,1116979029519540358),(1672,10330613566177009647636),(1673,103670074941846170930438166),(1674,8523224525001905701000),(1678,1585320401456848913),(1680,9445881514501254799550),(1685,614092615212680991768810037380),(1686,1855516035382657044),(1687,8523224525002509721750),(1689,262470492037476332790507159556),(1690,19647332235249081641074710),(1692,130307430326444),(1693,2435177404754204606468),(1694,74357461301979076927676551),(1696,115457101809195093984813111),(1697,1387141674270367764),(1700,232751467765222564116929134614),(1701,9445746397715199426717),(1702,1445688469291941924),(1704,752184710319382660),(1709,11437553318590417379350),(1710,93696436884977388666396697),(1711,138554371571901),(1713,828759099802173573),(1714,1914090322020401200),(1715,8744747577974843482260),(1716,9372054001961546399910),(1719,8781690619463803961513),(1720,1540282755446358095),(1721,1099004218327728277),(1722,96718677692073663508422681),(1723,864795044384989340),(1724,139654017433777),(1725,119687567288493311217205314),(1726,8523251547150365376678),(1727,1148548762367180998),(1729,77078245444448234050519202),(1730,11437373172956055117849),(1731,1040457421293019305),(1732,1135026966690889852),(1733,15237433991081979469849),(1736,117661570228361),(1738,1108016365720846471),(1739,16040902799),(1743,1139547611432755381),(1744,10330316306611169271816),(1748,6789122481387425939592),(1751,11806353092076257017881),(1752,1387207095547764772),(1753,1112492474403037348),(1754,1157564759124418752),(1756,12987079838376689066064),(1757,1585336894333091927),(1761,17614096554156082120614521895129235460),(1763,15089828501747556081668),(1764,1711436585125765173),(1765,1441220604597878829),(1766,3910970977696532979718),(1768,66498188942734347585355909),(1769,6936696433977169444957),(1772,119687567144360528807575596),(1773,193520556818524),(1774,1108012517094375463),(1775,1711436585125814331),(1778,9408695262138332397718),(1779,14610298723676822274079),(1780,1711436585126035507),(1781,5172633493307947841262007134445718),(1782,9187519004480455884934),(1783,14905446628856175190060),(1784,161632437460998),(1785,14905446628856040955950),(1787,633902376256405123706484179104),(1788,1540278906819895303),(1789,6491138650400161556139184170131487),(1790,1153061707239112815),(1791,1040457421158785193),(1792,1139511872942481555),(1793,53199193144132843315757192),(1796,213308208881668),(1799,9445872502354264948909),(1803,67103463518288104782012566),(1807,76170776127303093832450181),(1808,1116979575516307485),(1809,64685132304258521911074982),(1812,1116980129031184516),(1813,1117016417277452433),(1814,1117016417612955807),(1815,1148554259388268703),(1817,77380587539282836839481501),(1818,58337681405931764137042065),(1819,1148554809681133743),(1820,76171329678278180971315364),(1823,1148557009911980201),(1824,1585336894332592145),(1825,1824032070549258244),(1827,1157562008867946560),(1828,702645111263600673),(1829,9076838540038198575241),(1830,9408965512752537133215),(1832,1148554809681158351),(1833,139100570427549),(1835,815249950523097250),(1836,1261021641035644935),(1839,9408915964910768808070),(1840,5172633493308243056721180897829014),(1841,75264155684703895750516887),(1842,76171071383316655280201876),(1844,135805055565988),(1845,77682892790150197620842646),(1846,29319845686888028388589600),(1848,609126650177158998776142250116),(1850,76171071383307859187179668),(1851,28317999314527931696611639795903146108757618139158),(1853,1585320401322582033),(1855,292766962805800977),(1856,9445872513899338244253),(1857,1116971874639929369),(1860,1153058410315161784),(1863,77379554490089513927573649),(1865,837766848812695697),(1866,436900845264027665),(1868,1441187618913361952),(1874,11363464594521126412293),(1876,1585320401457127441),(1880,5192923329947298464132501670740128),(1881,117661570228367),(1884,9445881522749001294014),(1885,609138741169542762573115752582),(1888,1391626030229389320),(1889,851279296895164548),(1890,6862963503626974257287),(1891,2576140874392338483305826174320684),(1894,77077544414110445611589794),(1895,1040457420286337199),(1896,1116979574845153303),(1897,626473226745166383067648458924),(1898,8264843959344669401113),(1899,810742502202318983),(1900,1860118046267359326),(1902,549700692145365843807275499662),(1903,71635791567149200395419796),(1904,77380661434359820144066734),(1908,9187509973085032554550),(1911,77380587633871626778149073),(1914,122113314174702019548717088),(1917,1148544913941913775),(1918,29319919473864323226796049),(1919,1130507972356915350),(1920,633900261816956547207403921565),(1922,1042470337879146586326182313991),(1923,97019507005258390101475335),(1924,1842030526073356337),(1925,76471347307691621823561876),(1926,544753163818933820264635596944),(1930,77077544224957611994587298),(1936,16711975008),(1937,1867872),(1938,16711483488),(1939,9335174032860554731703),(1946,42540427918928269018182463084981125265),(1954,8117414157133615865989),(1955,67103020796430335752716433),(1957,512564606734553706001419346056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2649691 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211c4258f050ea9 0x26ac4db8235022e 0x52c03a89a9129e 0x52c7834117934e) (w 0x29b43f88386956f 0x13dc0c4438794de 0x8d45d388990f7e 0x2094204808e89ef)) (q (w 0x29dc63087510f9e 0x223c44981790a7a 0x12b42b28ba71132 0x17144b28445087e) (w 0x23e11a818900e6 0x179c2f58aa50fb9 0x6242e28073011e 0x2d9c45688351a22))) (q (q (w 0x34145a589ab136e 0x26c411a894f0296 0x23e03a89a90b7e 0x318450385e71049) (w 0x14f611a884b1122 0x211c4278ac904d1 0x102c2f58e6c84d3 0x104c4fa47f1845e)) (q (w 0x11244f844138c3e 0x269c73189ec9127 0x2abc3ee49f5937a 0x13dc27980730bd6) (w 0x23c68885c50312 0x341429e8b67115a 0xe040a581171696 0x8d44a789ab136e)))) (q (q (q (w 0x1d44d485bf1362 0x23c4fa898a811f 0x23e4d788f70ed6 0x269c4c58e6315e9) (w 0x26bc04789bd167e 0x16fc4d888f7129e 0x361a03ac0751352 0x1dac1c089ed0b62)) (q (w 0x1d62dc8074811f 0x170c03a866d1365 0x1c346714075936a 0x13ce13f8b78822f) (w 0xbdc04480350511 0x13cc15f8d15067e 0x361c0338f1504fe 0x1b0c19442898542))) (q (q (w 0xb845dd8b8889e7 0x23de39d87ae89ef 0x1d2a2acc5590cb1 0x145e2f386530a2e) (w 0x1f024a7c4450f75 0x16c155498b954a 0x269e0a38e588557 0x2f9203ac0751371)) (q (w 0x2df448d817f07ae 0x15c42a189f687af 0x1ec07180db0a4a 0x108c03a49a9816a) (w 0x2fb445b8c908847 0xee44c28717083e 0x1e2a4c2c2a3053a 0xdd24d5c71f0e82))))) (q (q (q (q (w 0x26be38b8bc91ae6 0x4545b184451bb1 0x9e4407880d0fbe 0xcec70142798056) (w 0x2294071433b961e 0x17e41d147df8ada 0x7446708b0e8747 0xcb4578480f847e)) (q (w 0x8d45ce8a06914b 0x11b62368b0e9363 0x20a24d9c6431815 0xa846be8d2f0512) (w 0x108458389fc8513 0x48428248298266 0x1cc42eb49b58262 0x2a6c5f883468baf))) (q (q (w 0x26e657d8cac936f 0x2d5a4deca7518d5 0x27b630e8cdd0dba 0x297a2fac6350be9) (w 0x55231acc6b16e2 0xd7c28241558056 0x5c40b4850493eb 0x16c02c839a82d3)) (q (w 0x27de3898c8680b7 0x29d63eb883d08b5 0x163c43d83911229 0x1e943cd89c718fe) (w 0x10141a589bf06aa 0x1c6c082836f06da 0x2dec28185070cda 0x9d414180750b2e)))) (q (q (q (w 0xe464e9866d0e0e 0xe44552c597105d 0x3ba43e988cd0f96 0x274c4e389d50e62) (w 0x27143d087a50f36 0x8fc0ec4391839a 0x24ec2f583e3123a 0x322446c868b07e2)) (q (w 0x159443d8ecd1326 0x271c3d582351cfe 0x170c2df858f11f2 0x33c45bd82050a56) (w 0x4144e984050b2e 0x256c33687070e36 0xe444df81cd138a 0xa0c03a827f04ea))) (q (q (w 0x2a941418c57154a 0x20fc22f4391938a 0x12746ef891b0616 0x1da4422818b1aea) (w 0x2a543f78849117e 0x20b458687cb14da 0x136c5b9836f104e 0x26fc5098235080a)) (q (w 0xa3403a83c5055e 0x9d41b9803d0d72 0x20bc43d86a305fa 0x165c4e289c719e2) (w 0x19b408285b90b7e 0x6560ca88f9000e 0x20ba1b9c79b0d95 0x19b4383845f9c72)))))) (q (q (q (q (q (w 0x1eda41fc28d0a57 0xb545fa86cb0aa6 0x19dc1808ede954b 0xf044c64af594c2) (w 0x21bc2a880de960f 0x2ac1308955068a 0x2db417089af116e 0x31dc28185450aa6)) (q (w 0x136c3468c7f0642 0x1f4c09c86dd0352 0x24ec5368a9504c6 0x12f432c844f111a) (w 0x394c43289d50c3a 0x123411a8b07163a 0x1ae4327895b0e36 0x12642b288f910f6))) (q (q (w 0x170c2dc89c5007e 0x367c4df41a98cda 0x16e44e2803f0352 0x271a0d4c71b0b86) (w 0x6a60d4844f8b7e 0x2c3a3e9c0670421 0x2a9427f8ded0642 0x24ec48e8343165e)) (q (w 0x2c6c60a88d90fca 0x15944658ac919aa 0x27541c888450c3a 0x1c6c1aa879b078a) (w 0x1ae40d489d312b6 0x1afc336844f10f6 0x16e44e285c311f2 0x193c0d487aa8fcb)))) (q (q (q (w 0x12724aac7e5089e 0xc0c2c44b0798f2 0x2364597886f0b06 0x2474583832b066a) (w 0x1afc5cd85df0bd6 0x163434e868a8607 0x1a8c5e983a50b26 0x1c1c03a84050606)) (q (w 0x8d435c81a913a6 0x170c47c87e5137e 0x1df472885b90722 0x1594336887b0eea) (w 0xc0e227872b12aa 0x2b6433b83010a55 0x255471b83030506 0x19b4383872b0722))) (q (q (w 0x370a181c5b90352 0x264c5a5838f0222 0x8fc49d87770c3e 0xcd448e88d9170a) (w 0x2c1c2ef85eb0bc2 0x1c2b28d071736 0x1d42028235139a 0xe4635189d3137e)) (q (w 0x1f2c5b3896906d1 0x1a7642288cd118e 0x332c30987770709 0xfc41f485650bba) (w 0x27547668789072a 0x136c2a580190d3a 0x9fc1578a131bda 0x164c268858d04ea))))) (q (q (q (q (w 0x10141c88bd30cee 0x73458f819500ea 0x1f944df82350606 0x170c2dc88f9138a) (w 0x274c4ad87070e36 0x113c43d86b90352 0x33ca0cac98d0cda 0x26520d4c2a70982)) (q (w 0x2762153c66d050e 0x2462181c36b0212 0x281c49b85eb0a6e 0x20b45368ac90ed2) (w 0x10144c88303104e 0xfa62e188f48723 0x2eba227c5c3121d 0x19b41f484c19cc6))) (q (q (w 0x19ac00e469d8e0e 0x1f140e787411ca2 0xb5433687070e36 0x73e00d883f05ae) (w 0xe541a583911345 0x136c5a781b50a0e 0x10c67984e7054e 0xb5417181cf0a0a)) (q (w 0x130434e817b107e 0x6c03a87070e36 0x6d62dc866d10f6 0x3532153c72b0f15) (w 0x10145df849d0dbe 0x2c1a1c8c2351346 0x233c61e8405046e 0x1ae40658391089e)))) (q (q (q (w 0xa1413a86a310f6 0x170c00d8075105e 0x6d433684d519e2 0x7dc1538ac28197) (w 0x39406f806103e2 0x2c5c1a287010196 0x31fc15284f71776 0xcc2dc8c2d0d1a)) (q (w 0x33c441786ad050a 0x140c29484d5182e 0x193c33687070e36 0x6d400684ed091a) (w 0x32e0da866d02ee 0x26b206fcefb09ed 0xa846c384c1011e 0x23e3368707076a))) (q (q (w 0x6c065803f132a 0x32e0ca85c30b72 0x27920dac08f131d 0x7c65dd874107a6) (w 0x6520fbc6411c2d 0x1422065c0cb036a 0x140c6798177039e 0x13b43368373169e)) (q (w 0xec40e6879b0f42 0x284c0d48c2c82ef 0x5dc15286c5064a 0xa220bbc3b10b72) (w 0x5dc1d884ed1642 0x654336887b0196 0x5de01f87aa8197 0x18cc4d541a9941a))))))) (q (q (q (q (q (q (w 0x32e0658f24836b 0x32a0e7c2431039 0x398a047c195011e 0x1bb44618d2f0b62) (w 0x1302065c3b50dd2 0x65637f88c30b62 0x1c6c735877f073a 0xa264c382a1076a)) (q (w 0x1c6c1ce81950735 0x36ba0cac2a1076a 0xfc50742a59846 0xbc476942a78f56) (w 0xa9c78583770b2a 0x2b9c2df84ed0f56 0xed4276871b05a2 0x2fdc28189870542))) (q (q (w 0x2d3c46186ff0dee 0x32c1448195064a 0x382153c5b9011e 0xbee4cf82fb094a) (w 0xb8414883e115b1 0x270c0b280f105f6 0xafc16280590112 0xa8427682a71ac6)) (q (w 0x2fdc2a98bf5130e 0x2d3c46186ff1a5e 0x32c1448195064a 0x5d2153c3b5011e) (w 0xb144e183490072 0x6340c7816308c2 0xa9c5bc815b02be 0x154c46186ff1a5e)))) (q (q (q (w 0xc945fb8b4f17ea 0xa841da84ed0512 0xd22144c0cb032a 0x1184162803901ba) (w 0x57c0c6818f1ce2 0xa842768b7902b6 0x24045ff82a4831b 0x6a401f8b65054b)) (q (w 0x65421e85bf0f56 0x261c27682d10656 0xa9e38d82a10196 0xa9c4ed803f1b69) (w 0x2b4406c80d701f2 0x267c0788c590522 0x4e451381730692 0x1c6c150898705a2))) (q (q (w 0x32c0ca84ed15ce 0xfc46882a481af 0x277c2df87ab0352 0x20c0178bdd03a6) (w 0xe4c2398e710062 0x35c0b281fd03e6 0x13b419582d115ce 0x4e421e89870542)) (q (w 0x30b42a0854d031a 0x32c0ca80670b62 0x36d2017c71b076a 0x35e1da8cd91c02) (w 0x199c12f8e010f55 0xbec5eb829101ae 0xafc1d384c702ca 0x1c6c0c6802f1ac6))))) (q (q (q (q (w 0x261c15083b509da 0x15342a08503032a 0x19c06585b1185a 0xbcc17c82be805f) (w 0xafc19f808881af 0x36615083b515a2 0x10140c488710fd1 0x251207cc9031496)) (q (w 0x3e20b9ca0f0826 0x1b44ef817304ea 0xbc453082c5042a 0x166c2ef861101b2) (w 0x13b426384d902b6 0x136c06582a1076a 0x2de206ccc2d0a06 0x1d207cca2704fa))) (q (q (w 0x131c0788bdd01b2 0x11d423e85b301f2 0x2f346c18b1d0b7e 0x4e4616850b005e) (w 0x19c2d886f70dfa 0x1a240f38a7f0a92 0x32c0ca82891626 0x23c38d83b50542)) (q (w 0xa7424f402f89da 0x3d1440585048197 0x3c63cd821681b3 0xbe017808f1391) (w 0x5fc48d8b4b17d1 0x23c4cc40f98212 0x11ac56b402f805e 0x56e2348b92811f)))) (q (q (q (w 0x17ac477824111d9 0x85432c865b0c3e 0x35d458c8a5c82e7 0x6360828bee82ff) (w 0xf9a0cac55110d5 0xd940bb41a986b6 0x65601a819482ef 0xb0c16382f317c1)) (q (w 0xdd41ac835b032a 0x5dc03a8bcb06f6 0x170c384821f0e56 0x341c07c41778e36) (w 0x1c195885f0f0e 0x34142028a490702 0x14f20cac14b046a 0x2d2c1c08007106a))) (q (q (w 0x52c2028d351a0a 0x29620e9c235069a 0x213c44c8af10abe 0x324c3f787bf05ca) (w 0xb04036818910be 0x6540e983890526 0x341469a8445087e 0xfc1a68a51080a)) (q (w 0x2d2c0bb8b1f00ea 0x170c48882350296 0xe04003871b134a 0x27ac017821f1492) (w 0x28a42cb85b91436 0x32630a80c882ef 0x2220bbc5bf02ed 0x1a6c6b3855104a6)))))) (q (q (q (q (q (w 0x1afc33b84d10a56 0x181c38d85c30cda 0x65638483c50b2e 0x24c41158411183d) (w 0x19b433b81950d46 0x170c488821f146a 0x28a42b2860714a2 0x5dc38482170f4a)) (q (w 0xa7419b82be832b 0x65403a8bed03a7 0x26244d283c50b2e 0x164c0bb8709043e) (w 0x6560a58c3a82ef 0x87c0bb882f1469 0x9c45e58e3682ef 0x26ba0f3c70b0266))) (q (q (w 0x19dc41784d11abe 0x388a0fec70b0cda 0xa740658e4d0672 0x4cc13d82710f12) (w 0x1c24276871b03ce 0x97e49f8790842f 0x69438183e303b1 0xbf45c282e10b1e)) (q (w 0x20bc6ff85290c16 0x7c457789e5074a 0x1c6c3368e511c6e 0x5dc29b870909da) (w 0xa964998cb68513 0x277a10bc3c1042d 0x236c10b803f0512 0x8846068233127a)))) (q (q (q (w 0x5ec2ce8177042a 0xb745578d3a854f 0xe244b885c5061a 0x1efc53689131b0a) (w 0x1c44c888d1072 0x19b41a6814b0702 0x247c62a828885a3 0x277c168865b0bd6)) (q (w 0x1c6c1b2801f13d2 0x1594153817b005e 0x1f6c3528de88513 0x1cc48d8c3317d2) (w 0x29dc0c28189020e 0x226444788390f7e 0x34145a585eb0cb6 0x38fc10b89e9123e))) (q (q (w 0x1c2b2828900ea 0x5dc017814b0702 0x236c153859d13c6 0x1efc5368696842f) (w 0xe040038899111a 0x187c1c78b990296 0xa9c0178217127a 0x1e2c71b81f0842f)) (q (w 0x277c21e866d1ca2 0x1c6c58f80751b0a 0x37b20f8c4ed005e 0x277c14980430cda) (w 0x16741a683890fb6 0x277a144c02f0296 0xa2403a81e70506 0x158c2f58817123e))))) (q (q (q (q (w 0x184c0f88ab10e56 0x29bc44c86590cb6 0x25942b387e70f7e 0xe0400382a7042e) (w 0x278c0bb802f0296 0x85e411856283e3 0xda4637849d05ca 0x2c3453b8ac9108e)) (q (w 0x8d4419883714de 0x25443a74289880a 0x31bc2d3882319a6 0xb9430d8a7714da) (w 0x217c53487e90fce 0x12402a81891926 0x10fc14483891a76 0x1c2028b41088a))) (q (q (w 0xd3411a814b0702 0x12144c1110212 0x124649885f05ca 0x52c1c080071a76) (w 0xa2452281110212 0x8d45a0843f088a 0x2acc03987bc8093 0x29bc3f788470312)) (q (w 0x1c0248389106e 0x4241a6814b0702 0x7c1448a450222 0xbc11a817b06ca) (w 0x13c067404983e2 0x1ef453787d50712 0x25946f787e70fda 0xe0400380791806)))) (q (q (q (w 0x362027c565046a 0x25343de823f0086 0xe0400384471bde 0x1f8c6c240cf948a) (w 0x33c02788e8854f 0x192412f404f948a 0x13a067c71b0d82 0x14dc0678d890c16)) (q (w 0xa9c21e8447129a 0x7c017834d0296 0x32f2027c17b06ca 0xcd430588e9047e) (w 0x97e29b80cf1b12 0x29c0ee81ef03b5 0x2ec63140a78c16 0x362419a88e9047e))) (q (q (w 0x14dc12f86d5014e 0x14520f7c32b09da 0x22c467586290a6a 0x7bc4a68a710c3e) (w 0x2e34564818900da 0x123c6c288370fde 0x1241fa8401009e 0x8d40a58381000e)) (q (w 0x29140888109020a 0x5dc0f88289125e 0xd9400f810f005e 0x14dc6c4404982f6) (w 0x2a74412892f0a26 0x299c684861b0c2a 0x33c40887db00aa 0x29144a68def0fae)))))))) (q (q (q (q (q (q (q (w 0x7c11a8381000e 0x1fa4586817b06ca 0xd341c4891714da 0x361421f8445087a) (w 0x52c68887e714de 0x10146a1404f805e 0x213c598804f03df 0x34443f487ef161a)) (q (w 0x5dc017814b0092 0x85a024c1f1046a 0x1efc44c8381000e 0x213c24b843f088a) (w 0xa0c0fe404f8fde 0x13c10bca2d03fb 0x344411a83c1005e 0xa52027c02f0296))) (q (q (w 0x1c2b18823088a 0x38da12fc2350702 0x4cc13883790dfe 0x97a144c3c10e16) (w 0x102c1fd82891256 0x226471f804f07ea 0xbc0a58d110f7e 0x10241988786809f)) (q (w 0x8d4017814b009e 0x158c2f3898a809f 0x29dc5648751054f 0x2adc0128a6f14da) (w 0x217c4238849109e 0x102419886a7093a 0x52c1c080070596 0x97a012c235005e)))) (q (q (q (w 0x2adc3aa8ac9087e 0x8d41c08007109e 0xb4621f83528597 0x1c14a83d7092d) (w 0x1efc0c482cb0702 0xb4412f88991072 0x37ba14ac14b046a 0x290c14a844515a6)) (q (w 0x1efc53681890b8a 0x97c44c888d1072 0x8d41688381000e 0x9410b82958296) (w 0xbc03a8e3f0782 0x17ac20589b0804b 0x2fac37f8378842f 0xf0471f870b1c6e))) (q (q (w 0x1d4012804e8597 0x187c60d894c804b 0x1e2426d83850c26 0x4cc138827b0196) (w 0xbc0a584ed03ce 0x38fc1e085650e16 0x2b641fa8ab2809f 0x41403982cb021a)) (q (w 0x5e43df8d110312 0x8d40178381000e 0x262a065c70b0782 0x2adc53788ad0b8a) (w 0x2c4428088471096 0x22645038a630bc6 0x13c49780cb10fe 0x38fc0128a451696))))) (q (q (q (q (w 0x7c411a804900ea 0xbc0a58381000e 0x1c24078402582ee 0x960bb80250093) (w 0x3a4c06d82b501dd 0x81c74a88cf013e 0x1e1423b86d503f2 0x19044858613087a)) (q (w 0x484645404f8c92 0xc146f68505086e 0xad415d807d0106 0x36c28f85210a46) (w 0x339c38d8b1f01c2 0x2412065c09f0e12 0x200c48240ef9426 0x6942c781d907c6))) (q (q (w 0x8fc3a382e1103a 0x163c34080f4821b 0x30c40ea80ef0b2e 0xcfc06589670402) (w 0x8fc04e810d05ae 0x2c7c3a3859d0702 0x159454488ef0e36 0x182c017870911f6)) (q (w 0x3be19a8efc8197 0x2414351866d0749 0x23b472485eb1736 0x1e0407788cf0196) (w 0x242c0278af70d86 0x13b430986410c92 0x2c7c03a84050b3a 0x159454488ef0e36)))) (q (q (q (w 0x1c24673804911f6 0x310c5f2404f805e 0x111421f83310056 0x125c24e836b06d2) (w 0x22340bc87cb14da 0xe0400386591132 0x9e2065c565069a 0x9e207ac8390662)) (q (w 0x10f43c5878905c6 0xdac1b480f5092a 0x13b40bc88390f96 0x1d4202834d1212) (w 0x8bc027871b163e 0x436017804911f6 0x7c60a984df0b51 0x24143368e510749))) (q (q (w 0x24120fcc105170a 0x1bdc36d86a3074a 0x33c57b878b0d72 0x159438d8495087a) (w 0x67439a83de8403 0xa5c40887f30fae 0xcc4249832d14a6 0x2c3453788490402)) (q (w 0x7c40fc836b104e 0x122432985df0bc2 0x43443f8899114e 0x8541178e490a6e) (w 0xd3448487470196 0x1c6c58f8075080a 0x23ec2b28a8911de 0x676027802f0092)))))) (q (q (q (q (q (w 0x1d4463d86a51149 0xac5c141f98662 0x1c4338d35174a 0x37bc202834d0702) (w 0x179c3288d7b104a 0xe04003833103f2 0x7e630a861b080a 0x205c3f08ba10229)) (q (w 0xbfc35286da822b 0xac08a889f0a02 0x29bc586836b06d2 0x14dc10088471092) (w 0xd341c08007036e 0x159454488ef080a 0x229c30a861b009e 0x1d40ce88bf03f2))) (q (q (w 0x12447d871b163e 0xbc0bb80251212 0x8043f888ec8403 0x242401788bf03f2) (w 0x2c7c03a804911f6 0x940ce85650e36 0x144c485420182ee 0x10f441280cf1356)) (q (w 0x5e408684971566 0x67430d86150402 0x159454488ef009e 0x1c6c58f8075080a) (w 0x24240178381000e 0x940bb804911f6 0x228c17386da809f 0x8bc45d80f5022a)))) (q (q (q (w 0x179c3528b9b0a1a 0xdac1b4802b1072 0x436202834d0f96 0x1404559822f0229) (w 0x186c30a810d104a 0x20e40bc8381000e 0x1f2c1b583690056 0x132a086c405069a)) (q (w 0x32a08ac5e10e66 0x328c62f40cb9212 0x259c0d188730106 0x2745c2881d03aa) (w 0x33c485419d8c16 0x14dc24a843d033a 0x8541178e4901ea 0x43407788cf0196))) (q (q (w 0x23bc1b489090e8e 0xd9441c81791bf6 0xd343e5836b020a 0x9402488fb080a) (w 0x32e2b2802f02ee 0x3d64768e490325 0x245444b85dd0bf2 0x1df43ba82830b02)) (q (w 0x3ac7288677074a 0xe0435189050cda 0x5dc02488fb005e 0x13e02780250e12) (w 0x2bc2075ccf91209 0xcc419681f91ae2 0x334c36d85e10dba 0x229c02787511b92))))) (q (q (q (q (w 0xe0400380cb1132 0x2412086c565005e 0x101408641939bfe 0x43435c80ea821b) (w 0x22fc02787510bce 0x1014065887f1132 0x12447d876b1212 0x1a8c4ff404f8aca)) (q (w 0xfd42f58751120a 0x165c1388ad911da 0x1c2407586c30326 0xa0c48240cb8782) (w 0x22f456480f503ce 0x13c03a83c10196 0x12602488fb0aca 0x5343e583ef0bad))) (q (q (w 0x23341a6840502a6 0x11246a08075166a 0x1c6c3d588fb163e 0x193c0178381000e) (w 0x13e0bb861d0e8e 0x1ae413a88430ed9 0x24143368cf90cee 0xd3439887090d46)) (q (w 0xbba065c61d005e 0x8e413b808d0666 0x332432c88090f82 0x2b240f884890a02) (w 0x17ac2f38a6d0a76 0x116445988bb117a 0x32c2eb874d14f6 0xbc1c08007022a)))) (q (q (q (w 0x1594398861d1212 0x12c419586da811b 0x14ec35d82411142 0x10f422c8cc911de) (w 0x32e4848381000e 0x24142588bf719f1 0x14cc35d86db0656 0xe32075c56502ee)) (q (w 0xcbc184823902a2 0x2bc440486bd0db6 0x5cc32c80eb0a02 0x232c41c88a31592) (w 0x32c52e88cd1192 0x1c53d85e10bce 0x1874484802f0702 0x12342b281770e62))) (q (q (w 0x3b6444640cb91da 0x1d24482865319f2 0x103c1ff84110196 0xbc1a6808d07ea) (w 0x15940bb87310c3a 0xa0c4d7408d891a 0x2404024804e8197 0x16fc481804f8b72)) (q (w 0x19dc3ad8d5e81d7 0x37fc14180cb09a2 0x1c2467389050cda 0x3ac024808c8197) (w 0x16fc48185b91202 0x32c03a803f121e 0x552024c5b91202 0x356c1b4836b02a6))))))) (q (q (q (q (q (q (w 0x231c41c87cb16ce 0x35040dc8ac5119a 0x32e01f8cfa811b 0xf14065804f181d) (w 0x240a027c3c90782 0x13e1e4804f0b7e 0x122065c02b0f79 0x2452024c04f0b86)) (q (w 0x1a22027c73f06c2 0x3ae5f082e1186e 0x2d5a07ac6c11a41 0x43631284590436) (w 0x19aa024c04907d1 0xfa0aac3950a0e 0x5ce38d87a11382 0x1a2a0c9c2451685))) (q (q (w 0x20ba0cec6c31cae 0x3aec66841f9876e 0x80601783810e36 0x2a22096c12d00e9) (w 0x1aa41d242078aca 0x9e63c98bc68473 0x9ee05c847f041d 0x144214bc14b0d99)) (q (w 0x11244f642b58026 0xb964ce8ab28577 0x268a173c44d07ed 0xbbe4ce8995052a) (w 0x1462178c5510839 0xbd405542f98a82 0x30a2055c0e301ba 0x7600e80dd8032)))) (q (q (q (w 0x32540ea80950ae5 0x1aec25e42f5801a 0xbfe0a18c8c85f7 0x2dba0fcc66d03f1) (w 0x265a184c6c10c86 0x16fc03a832f8782 0xd263368b768667 0xccc7928b1f1e46)) (q (w 0xcce03a870b0e36 0xdea1a9ca131439 0x29bc1c4834b158e 0x2b1c16343738fce) (w 0xa4c1b9818900da 0x52c03a870b06a6 0x8a401785b9141a 0xd4e2df89dd0092))) (q (q (w 0xfd420582891249 0x1eac56381e68513 0x16fc199871b163e 0xacc1a941e780ea) (w 0x33440ce80d705e6 0x2b645638bcb051e 0x1c2c0f389250596 0x2c7c3d5876b12de)) (q (w 0x1d42df83330e36 0x2cbc1148c4e81af 0x39fc282892511be 0x41409a81230266) (w 0x2c7c3d5828901ae 0x52c4ee80750e36 0x1242df85b9141a 0x265c1998a4b005e))))) (q (q (q (q (w 0x1d42df832f0b7e 0x1a34663868881af 0x265c0fe8a1c833b 0x35c0b98075077a) (w 0x7f206bc04902f6 0x14120f3c075077a 0x35a409a81230546 0x107c5e484ed17da)) (q (w 0x2832144c4ed03a6 0x16fc06b82b38b72 0x1bfc2a88b0081af 0x27f428282db066e) (w 0x10840998af317da 0x3c4144828109da 0xa2638d870b077a 0x181c2dc81e7141d))) (q (q (w 0x8ac1f642cb95be 0xcbe4c2892f0aca 0x115c22884ad14f5 0x17ac6828b4b13da) (w 0x1cc449385650456 0x79c144861d065e 0xe040038607004a 0xb2c017814b00ea)) (q (w 0x23520f3c0d70092 0xef448c89371052 0x223421e8965182a 0x23fc2268b350fce) (w 0x5cc0bb89a30c3a 0x52c03a84ed0f32 0x79c06b817b0596 0x5da0b9c02f0092)))) (q (q (q (w 0x1694309861d0f16 0x35c38d86f90af2 0x79e01780490296 0xe0400382a70cb5) (w 0xb92144ca6d14de 0x1a9c36d42a7904a 0x159417786b90662 0x268c59f817715ee)) (q (w 0x1f9c4508185131e 0x52c2ce817301ae 0x612165c02f0092 0x2c8c3df82e3052a) (w 0x11414489371132 0x1cc4c7899d1346 0x1d41c0800700ee 0xa562b2814b036e))) (q (q (w 0x166c4d58aef1331 0x2e9c32c85df0c26 0xa540c487bf1132 0x2564099814b0aca) (w 0x2bdc36186c100ea 0x5cc385844d02ee 0x79c38d8017005e 0x16744ac82cb14da)) (q (w 0x5e03a80d70092 0x372a0f3c173131d 0xe04003825f0a7a 0x22643f7884f115a) (w 0xa2212fc99d0f7e 0x1cc20483311596 0x6242e282ef133a 0x16742b2825f030a)))))) (q (q (q (q (q (w 0x52c1688d051696 0x1240178e5303ce 0x1d400b872b01ae 0x5c3958e531346) (w 0x102415341e780ea 0x14dc06e82ef0a26 0x24dc0bb80e7019e 0x1146828b3f0fba)) (q (w 0x263c4ce89a300e6 0x1f9c0c281890b8a 0x2d2c72981e7108e 0xe0400380170e56) (w 0x52c0db817300ea 0x35c024859d005e 0x5c11a898e802f 0x5e06b804902e6))) (q (q (w 0x116729872b12b1 0x2c7c012876b0f55 0x12402281730e36 0x11603a80d70c9e) (w 0x5cc5234017802e 0x37600b8ade819f 0x1eaa0f3c13304e1 0x3804282425f885e)) (q (w 0xb146c887ab09d2 0x1b143618d630d1a 0x4cc138829d0636 0xde4361825e8513) (w 0xa2437f813304e2 0xf040b9864f0e16 0x37438d8075163e 0x4cc03a425f81ae)))) (q (q (q (w 0x1eac2d78a0e852b 0xde416d8d6f085e 0x1bfc14a827117ba 0x1c2c12f887b0dee) (w 0x5c0b980d70c9e 0x1c6c03a8b1f0782 0xa2467c401781ba 0x35c327870b0cda)) (q (w 0x1d458f83c102e6 0x5e00b80dd0e36 0x79a022c045019d 0xbfc4a240cf864a) (w 0x1b4425847f115a 0x10bc1b884970f56 0xde414e831707ea 0x21ec14a86ff04e2))) (q (q (w 0x11411a80cf19f2 0xbc38d83c1163e 0x193c03a870b0092 0x5c21e817301ae) (w 0x33e4067c999008b 0x29c00e40dd81ae 0x29e27686d50a6e 0xe542c5852903b5)) (q (w 0x12041ac83eb122a 0x16e40998201014e 0x1c2c01783810e36 0xc9420c804502e6) (w 0x33c33684ed00ea 0x37400b87830d82 0x30440a58ade814f 0x82c10a823f180a))))) (q (q (q (q (w 0x154c2a7843b0526 0x2fdc5a78d6907d6 0x19b405384850906 0x1c6c06e8325019e) (w 0x1240228017087a 0x5e017838102e6 0x2e0200cc0190569 0x26744c78381000e)) (q (w 0x1efc44c87ef109e 0x29bc5d0891b0312 0x35c6068381000e 0x5cc01780490296) (w 0x11640980171232 0x6540c481071235 0x1c5f480450fce 0x52c06b8c0d0702))) (q (q (w 0x5cc4c7802f0092 0x11600b8919133a 0x29e30a85e303fd 0x1f6c37084f51a11) (w 0x62408380731866 0x20e43df8a6d032a 0x1145318899111a 0x263c48c8b4b014e)) (q (w 0xbc1c080070296 0x1240b98017181a 0x1162dc899501ae 0x33e226861d1869) (w 0x70c0c240dd93b6 0x113417388470fce 0x41e50784490296 0x37408380cf1245)))) (q (q (q (w 0x12401785b9181a 0x5dc00b817301ae 0x193c38587ab0692 0x2c7c1e0817301ae) (w 0x5e022871b00ea 0x33e03a83c103f9 0x9406785b9141d 0x11400b876b1c7e)) (q (w 0x5e06b80750092 0x258417086c302ed 0x11635c802f07aa 0x1a3c3b185d50039) (w 0x33e39d87930e0a 0x5c1b2801f141d 0xaa206bc04902f6 0x37650982af1dae))) (q (q (w 0x1d642a586c5039a 0x33c44178a150d56 0xe042c985f70c12 0x16fc5068cf9005e) (w 0x5ec00b8365003e 0x372083c0d70092 0xbc1c0854b0d8a 0x32e206ec01706ca)) (q (w 0x4ce336800d0d7e 0x33c35483e30729 0xb843658a91178e 0x19b470787050e36) (w 0x160439e880282e7 0xe943548a14832b 0x5cc16d8363032a 0xa341578ded002a))))))))) (q (q (q (q (q (q (q (q (w 0x73470780dd0266 0x25ac01783810e36 0x5ec00b8365003e 0x388a06ec66d0092) (w 0x1b2c6bc8c7f0642 0x14242c1804e8267 0x1b1450982e10546 0x2ff414281330a96)) (q (w 0x3743958793132a 0x33e4336896b0e36 0x7c06b85bf141a 0x1240bd801706ca) (w 0xa8c4ca40dd820e 0x284c170804f098a 0x33e44b5854b0d8a 0xd9400f85bf141a))) (q (q (w 0x10ac024817b002e 0x20bc2c6866d1666 0x2652027c0d701ba 0x5ec00b8365003e) (w 0x33c36541738092 0x3aa0e1c2db07c6 0x5cc0e18be11c96 0x28540ca8897164e)) (q (w 0x20bc599858d009e 0x33e408380dd03f2 0x35c33685bf141a 0xbc1c0871b12d6) (w 0x5c1b2801f0e0a 0x13e2dc804902f6 0x35e2fb86090039 0x2a1c58d40dd99be)))) (q (q (q (w 0x50c312845901d7 0x250c3178634820f 0x121c6ad4173941a 0xf745a241958e62) (w 0x51c011800b0fee 0x2cf40e38143027a 0x1fbc3fe818b030a 0x2a6c20885eb105a)) (q (w 0xbc1a68381000e 0x1241158017021e 0x8e35d8cc88017 0x28620e1c5bf0565) (w 0x16e40e1804f0016 0x1c1c3958a048017 0x624084891a8387 0xcdc67781d2839b))) (q (q (w 0x37da0e9c2d5053a 0x35d20edc79b078a 0x1cc422489571632 0x3940c68b8483cf) (w 0x20b446e87ef047e 0x2c1c1b4832b066a 0x14a430586a304ea 0x14dc50a83a503f2)) (q (w 0x2c491834d06ca 0x305c2028235091a 0x159433687071ca2 0x33e435c81e702ee) (w 0x12400b804f1432 0x16e42df8a0d005e 0x25042238c66831b 0x5c11a818d052e))))) (q (q (q (q (w 0x13c50c8049005e 0x6362dc85bf141a 0x26f40bb80f11329 0x286401780171282) (w 0x1242df8a0d009e 0x16e40c689db0e0e 0x343358a1483cf 0x3c42388ebb1996)) (q (w 0xe0438d8e510f36 0x1c1c00b8365005e 0x16fc5068cf90cda 0x7e62dc818d13b6) (w 0x2c3c43685931015 0x140c36282a316f6 0xf140e18133033a 0x25ac027871b06aa))) (q (q (w 0x283467c866d0e0e 0x2c49182410b7e 0x7e42dc818d13b6 0x2e2dc81e7132a) (w 0x6363a6882b1a85 0x2e2dc800b141d 0x25220e1c91b0311 0x76c5d1817711fe)) (q (w 0x24ac12b87a5078a 0xfd4202841113c6 0x76e005802f002e 0x1efc1c482dd1a75) (w 0x63445f81091072 0x28844ce81db18de 0xe040038699059e 0xbc0a5804f069a)))) (q (q (q (w 0x79e024800b002e 0x29bc1c4830d1b99 0x42453981850fce 0x552001c34d0006) (w 0x1c1c5098d690a96 0x20fc16b836305aa 0x5c1b2804f001a 0x2c2ce8ebb002a)) (q (w 0xbc1c0871b0cda 0x113430e8aec82ab 0x2c024802f004a 0x2e9c2f380f883f3) (w 0x1fbc5648189030a 0x5541498389106e 0x7e44cc899d19f2 0xe0400385651a0a))) (q (q (w 0xbc0a58017069a 0x1f5a07cc0490016 0x2a546a18045081e 0x6143f487e7161a) (w 0x1f6c624881110d2 0x37b434480430aa2 0x36141c48293061a 0xd341c080070e36)) (q (w 0x2c0a5859d002e 0x19b4383802f0092 0x7f62df89dc808b 0x5dc13f8aa902e5) (w 0xf1407882c70962 0x237c4ee834304a6 0x1674024802f124a 0x10141fa87070016)))))) (q (q (q (q (q (w 0x5ce27685bf002e 0x53c171827508bd 0x1cc084817313b2 0x6240c2806d00f2) (w 0x20dc58687ef1536 0xe0400380451066 0xbc0a5804f069a 0x3c94024800b09da)) (q (w 0x19b4383801701f2 0x76c088818c808b 0x1a4c34c8a2103ce 0x5ce0248017005e) (w 0x3c940b980451e41 0x2a6a022c4ed01f2 0x226a07cc10f1d82 0x23ac5528be10aa6))) (q (q (w 0xd0c0ce8133087a 0x1dac2548355078a 0x24ac4f1894911ca 0x8841198cf9004a) (w 0x16fc510822b046a 0x1c6c516899d0cda 0x16740278049005e 0x10520b9c2150016)) (q (w 0x21d42f08af116ce 0x194c28b8451118e 0x115c42288b3111a 0x1cc4226861d0952) (w 0x76e2b28381000e 0x305c032834101c5 0x23540aa8551016a 0x394448c898f126e)))) (q (q (q (w 0x76c0bb80250402 0x1c1c3368cf90d72 0x854276859d0e36 0x5c115864f02e6) (w 0x88411a800b005e 0x19602480450466 0x12a4587843d1839 0x238401283c503a6)) (q (w 0x266449389df128a 0x8d4110823300ca 0xbc00b83650456 0x124005804509da) (w 0x6543698b5e80cb 0x52c2028c5d1aba 0x19479041558e62 0x48457a84fe82e7))) (q (q (w 0x2a6c4928b0f0a72 0x14144198583161a 0xa4c151829d0712 0x1e945028943033a) (w 0xe0438d8355078a 0x13c00b834d06ca 0x124005814b0b3a 0x19b438384ed005e)) (q (w 0xbc3b588ff1e4a 0x3c479241958016 0x3c6383819502ee 0x207409082f11101) (w 0x7410286ad0c16 0x237c35f8537074a 0x16fc4a18c17124a 0x5540bb8e511e4a))))) (q (q (q (q (w 0x10141b382290462 0x1c1c33680f103fa 0xbc38d806502e6 0x854027801706ca) (w 0x116024800b008a 0x19608784110319 0x1b141518b0f01b1 0x67449788e90bbe)) (q (w 0x8cc4a68db90266 0x22341e282150456 0x11344f481f911fe 0x268c012876b0922) (w 0x5c38d866d19f2 0x16fc276802f0296 0x1594024800b0b3a 0x28cc02780451496))) (q (q (w 0x1d2005c04f008a 0x112463340178782 0xd342248ba4804b 0x11621f894e805f) (w 0x1eca024c00b1335 0x904238864702ce 0x3c63248dea809f 0x61a099c6491e8d)) (q (w 0x9920aac0770222 0x2e5c61741738dce 0x2546438ba909a6 0x21f20bbc23f0946) (w 0x186c2ac418d9236 0x6763a28074832b 0x2eaa0e9c35b00e9 0x36a0edc7330bc2)))) (q (q (q (w 0x1d20f3c20f15ce 0x43c59841f98776 0xddc03a41fd8452 0x8061bd807483ff) (w 0x1d2105c3ab00e9 0xd9409b425f86ea 0x99638b8074826f 0x1d208dc11b00e9)) (q (w 0x4d403a41238246 0x9c63888074826b 0x1d2144c71500e9 0xefc03a428d8772) (w 0xa061408074854f 0x1d2154c3a900e9 0xd9421942af86ae 0xad61ac80748567))) (q (q (w 0xf3a141c28300e9 0xd941e642cb86ca 0xa461b28290859f 0x1d2168c3650869) (w 0x10b403a42e5885e 0xbbe1b2889685cf 0x1d2178c41b00e9 0x2f2c03a42ff9792)) (q (w 0x47e08f8074861b 0x1d2190cc8300e9 0x2b5403a432f8986 0xd065f980748667) (w 0x1d21a4ccfd00e9 0x256403a40b38166 0xd566d9807486a7 0x1d21abc3651aed))))))) (q (q (q (q (q (q (w 0xb7c03a435997b6 0xd6e1bf807485bf 0x1d21b1c52d00e9 0x2e4403a4127824e) (w 0xdce729807486e3 0x7a1bac49900e9 0xd94174401f86ca 0xdde1b28c0085d3)) (q (w 0x1d21bcc97d00e9 0xd9401f437b90ca 0xdfe1b289f2807f 0x1d21c8c3651039) (w 0xd9476143938a1e 0xe9e45b8074872b 0x1d200dc01b00e9 0xd9465140f781ee))) (q (q (w 0xeae1b289ba8753 0x2e121dbcb0900e9 0x1bac03a43b986ca 0xef665980748777) (w 0x1d2147c28f00e9 0x6a403a43bf935e 0x6a61b281ce80eb 0xd1a0e7c851151d)) (q (w 0x182c00e436580f2 0x23dc3c643c18bf2 0x27ea1e4c71f0f22 0xad438143cd821e) (w 0xc3433d43cf8e86 0x28945708a4e87a7 0x32721eac61f0c5e 0xcb46e643d78e42)))) (q (q (q (w 0x126c1fc840709be 0x8bc4f8838b070e 0x28ec36083c8865b 0x2904196843d070f) (w 0xb343248a25091a 0x226441c8179111a 0xaec52785650cb6 0xaee51285df045e)) (q (w 0x16a2196c3950cf9 0x2a5453689cf03ca 0xe5600589e683cb 0xf2637286f50401) (w 0xb5c473858718c5 0x23e3cb808e85af 0x34d21eec7051569 0x1a521efc34d0806))) (q (q (w 0xf862248d350dbe 0xf8e508800b142d 0xf9e50b817b19f5 0x1e42022c0451c11) (w 0x17ac3dc43e98636 0x8b432d43ed8822 0x160400c43ef8ad6 0x19c03440198b06)) (q (w 0xa5e14b8b7480d3 0xfde5368a9504c5 0x179c3528be70231 0x46630f8c9f14f2) (w 0x2c340e2802906dd 0x187413140298ff6 0xea20e2ca9514da 0x114a131c09d0102))))) (q (q (q (q (w 0x182c65e43a98c4a 0x1dbc45f887487f3 0xf7a1fdc7310f96 0x9e2203c44702a2) (w 0x1244d042798e32 0x16140d68b268093 0x285c00f8a3a835b 0x7e2df85b70b82)) (q (w 0x2432204c6391d1d 0x7e2e0801f0b7e 0xd6a1e1c3c30091 0x96430781f9025a) (w 0x1aac4cc41f9803e 0x108c12682df1766 0x266212cc7a3003e 0xc6431c801d0d52))) (q (q (w 0x96455484b71e6a 0x2ecc1a9827109da 0x17fc199873d0846 0x7c12682df0f46) (w 0x60c1ea8c6c849b 0xa5c486894b1242 0x41410f843d142e 0x16fc1b181ff0966)) (q (w 0xa34572821504b6 0x2cb40fc827105be 0x1cfc39786fb0846 0x1e8c00f85ff0666) (w 0x16dc02484ed049a 0x60e354801c803f 0xf2a0fcc219080d 0x4a449681ff845e)))) (q (q (q (w 0x2e0430a86588433 0x1594423888d032a 0x93612289a8832b 0x1274195833511ce) (w 0x17041b58b0d1092 0xd340fc894b0432 0x4ac08e8a03020a 0x2ba4094892d0806)) (q (w 0x10f457f80488433 0x192c76e4259892e 0x2d40c980ab013e 0x239c2ab807b048a) (w 0x18744a58ea90cb2 0x26042ce8a4f0372 0x2894457892d0806 0x11f457f89a08157))) (q (q (w 0x2ac2b28ceb1296 0x4a4574884f1592 0x8644e8811d1406 0x280c12c8a250256) (w 0x4a44968403023a 0x4ac10c89d115d2 0x4a449681ff0b82 0x642a0829a8157)) (q (w 0x38a42cd85830992 0x36c04a809d162a 0x266404383390012 0x26042ae80b90e1e) (w 0x150404541938c1a 0x2e419c80090536 0x1ec30689810aba 0x15041d188aa83ff)))))) (q (q (q (q (q (w 0xb3c04e80e305ca 0x2e423c8a0b062e 0x86630689810aba 0x1aa4336832d05c9) (w 0x38bc2758aef04de 0x22d41088133034e 0x2e438782190412 0x3430689810aba)) (q (w 0x22d4099808a8433 0x86439c831d062a 0x12343e1807b03fe 0x18344c0855d0172) (w 0x280a03dc1930b3a 0x150c2b8408b819a 0x25404e8a03019a 0x21c19c800901b6))) (q (q (w 0x157405c807b0092 0x8dc473860d1302 0x8bc49682251296 0x2ac10a85c1144a) (w 0x1bcc37c83e88013 0x7d406d8a0b149e 0x135c04a84910b36 0x38a40c7837313a2)) (q (w 0x2409c819102be 0x18342ae80b90326 0x8dc496894b11ce 0x1704512822f044a) (w 0x2ac4c0870f042a 0x183400880488013 0x12a008ce290156 0x166c28585070ae2)))) (q (q (q (w 0x12e16d81010366 0xe42cd8191051d 0x293c505849118a6 0x274409c827b041e) (w 0x38a4040824502be 0x12fa03dc0b905aa 0x27b42f48be91a26 0x4060538b4b0892)) (q (w 0x1bcc18d83151881 0x264645859b01b6 0x4045278e2f09a6 0x12c03d86130a92) (w 0x2ac520870f1402 0x27440ac81390012 0x38a4040802102be 0x24b412285c1144a))) (q (q (w 0x4e415d80b90022 0x24b42e0815f13a2 0x170415d404b8022 0x314c00c859a80f7) (w 0xe1a04cc0970132 0xf7c527843d0c92 0x166c0c8828f0922 0x25c62980390132)) (q (w 0x27447148139091a 0x2664968a2502be 0xa043e38491149d 0x12344c083451d26) (w 0x3a4c3e387ac8203 0x10426b89991dde 0x1c3c37986f90202 0x63e512848d1302))))) (q (q (q (q (w 0x34e43b383e503cd 0x2664749833f0e7e 0x15140c7859b09ae 0x2ec0ba80db0a86) (w 0x20412289810e1e 0x7ec02f8b26831f 0x134c009857102ea 0x1b22009c2450b36)) (q (w 0xd1408082ad0d1a 0x37e46f8405f891a 0x6545378a6d0712 0xa2c178834d07be) (w 0x260402f80e50a46 0x209440a84d30082 0x29c5208a010a26 0x17e5128b4b125a))) (q (q (w 0x6402f861316b5 0x1bcc37c85790dfa 0x2640c78c2d0026 0x24b4025807b0aca) (w 0x2042e08a250022 0x24055870f048a 0x16740ae8e290272 0x1d8a004c15f13a2)) (q (w 0x4639d8ee106ae 0x8840a1845914e5 0x2a541888a528027 0x280a025c45714de) (w 0x17e024808300fa 0x5da03dc32b01b6 0x2450b40818262 0x2c483400982c2)))) (q (q (q (w 0x29e1ac80488133 0x2ae3448e5f0d19 0x298c03b8afb0fb1 0x1fbc564818b030a) (w 0x7474082b28203 0x332c16a82db019e 0x2c6228eb91656 0x33e3c987190e76)) (q (w 0x2a9a0b0c00b1421 0xcbc0ce850502ca 0x1cec3ca875e82cb 0x5de1228f4682eb) (w 0x1220c7c2c70091 0x74c10041918506 0x38a4628411b8236 0x17ac08641939406))) (q (q (w 0x1cc44e8894b125a 0x2cc2e189a0821b 0x1fc02440b38b82 0x1d7c255876680ff) (w 0x6761618048832b 0x2a32074c02b01d1 0x3b5448141b38ee2 0x8a448641e79c92)) (q (w 0x82c4d041f5925a 0x190c00e41ff8552 0x2c723420b8c7a 0x8661b08416841f) (w 0xc2203ac26500e9 0x1c1413c42258e3e 0x96e125840884b3 0xf4a132c73b145d)))))))) (q (q (q (q (q (w 0x2c4bf42718512 0x3de27680f684f3 0x117206cc23f01b1 0x2f43ef427b812a) (w 0xa06236880e817b 0x2aa014c1130051 0x92419d40ab8e3e 0x3be2b580ee8507)) (q (w 0x24e208cc2210231 0x1d1c623428b8492 0x3fe00580fe852f 0x12214dc33d0091) (w 0x9f402442a9867e 0xace19b804884fb 0x12215dc3430091 0xf1402442c3876a))) (q (q (w 0xb3e1d68048858f 0x122146c28d0091 0xce402442ad855a 0xae615c804885b7) (w 0x122043c0870091 0x20c0244085810a 0x1f603e80488107 0x12216fc3b30091)) (q (w 0xa7402442998532 0xa8e1518048853b 0x122150c2a10091 0xa14024427f84fe) (w 0xac61588048850b 0x12214fc29f0091 0x5c02442a7854e 0xafe15f8048802f)))) (q (q (q (w 0x12215ec2bd0091 0xb0402442c5858a 0xe09e80028093 0xb0614481910cf5) (w 0x27ba184c2a10d19 0x1c9c18443118786 0xa84167839a8613 0x1540aa8d3a862b)) (q (w 0x61c013836c80ab 0x4c417a40278222 0x39405a856f0a0a 0xbd630080db0b22) (w 0x25c154808301c9 0x7d40878772862f 0xc66202890d125a 0x241a18dc0b91411))) (q (q (w 0xcbe005832d8b86 0x8dc496842913cd 0x14c1334333845a 0x166a029c38914a6) (w 0x99e2bf84d30262 0xcde28185fb0e1e 0xce615082cf1769 0x34ec4e884db171d)) (q (w 0x10c183837d18fe 0x2a0458783250d86 0x95c0ee8a9f0a0a 0x1bcc38085790b06) (w 0x444084859b125a 0x9b42818105021e 0x28042fe85b7142e 0x1aa410285c1121a))))) (q (q (q (w 0x19ec0c882850cea 0x141c26887130cda 0xaec07243258b7e 0x61c10a806d1242) (w 0xdb441687ef030a 0x222a19dc34d0296 0x119c1678c2d00ce 0xc9419d433d8612)) (q (w 0x9b4281833d13a2 0x170448685b7142e 0x9d435682051826 0x19d4354867b0322) (w 0x16fc26887130cda 0x334c27a85a684db 0x1fbc45f8105030e 0x20b43e581a914da))) (q (q (w 0x53c18c894b104e 0x1014486814b06ce 0x36c40344187949a 0x19845278bf707f6) (w 0x2a7c61686b9002a 0x61c4e887270612 0x29341368395080a 0x1ab413a82850322)) (q (w 0x19ec35186a9040a 0x141c281866d0cea 0x1c4c2db8a171482 0x170450085fd09a2) (w 0x1a62df8a3b0b7e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,262460819782265593481352388627),(2,3910970977696532963332),(3,1491011),(4,76473708391842318763827265),(5,2040039),(7,963870386419851397),(8,348491518001465400756106920877851969552437),(9,38386973688841894594027540),(11,16711622708),(12,14161658060),(13,127008962437172),(14,14631420108),(15,139103321989175),(17,2576140874392338474293129160089644),(18,38388006751547119590703126),(19,93097618525725993520513029),(20,126032730542822310992363525),(23,38385793119740276307656724),(27,8117414157133615939717),(31,1139537709519003701),(34,32038932580274271418621956),(36,96768164659336),(37,15237582629110666403887),(39,9408807857625299656851),(41,3456759797294058327420343978062528156147007492),(42,5679250496457277828404485644533778),(45,855785096552194183),(47,136349240926345),(48,113260906135695),(49,67102725648525156399890567),(50,37783433354930146722947097),(52,15369773261),(55,10330320810210796642311),(58,103365100068916),(61,74959304431815865608011825),(62,9731907719),(63,10268778631),(64,73752408024273019714281605),(65,9731907717),(66,10268778629),(67,10268844169),(69,614085362985820779364047962244),(70,1416267477408951249535312181486815401545711640),(71,77078356151918331220648109),(72,386605299501656585157741767432309592686596),(73,45199187740554295383354310704821764100),(76,16711352344),(80,436899745752399889),(83,125906699345972),(85,9408879933364970504326),(89,12953264180),(94,557135586046667267725002342535),(95,74357461319992923332534415),(98,131401304367238),(99,131402243891334),(100,1540284404982276118),(101,14942159957622517809158),(102,8191345248066774179987),(103,631425893781144544081746321461),(107,16980353230),(108,8117414156583860052102),(110,77078356151939223418052770),(111,5172618633494262933140270453457058),(116,1365185175439756402694),(117,2576106208444092026863626024591382),(119,436900845264011281),(120,631424986976000288374280937622),(122,9445881510652964102334),(123,1031448569280774196),(124,37780887443024900887068680),(125,636378258216773486448148144275),(126,11806208975238309601309),(127,4685803659666402590414560382140568),(128,71282427402458384661454701247846359060),(131,4685909887870237401113),(134,74960116142604350663925857),(138,4612122919274396909628),(139,9335178527112722612397),(140,4612122915425166286873),(141,9002839860471919697972),(143,968361341596360756),(145,10000425012),(146,8117414155484079988869),(147,55617007907890002828402740),(150,10268876852),(151,19647332235236435579551764),(153,77076658808251026444042385),(154,10000310324),(155,5756068780064155664437),(167,1387141674270367780),(170,1261037034399776773),(171,212945636025492529259076435972),(173,7121271975399778410631),(176,16711860310),(178,616558824106055749874933071924),(180,118209782145156),(185,138003474841748),(186,9408979022453854183644),(187,67103020796429785594249361),(188,3547457),(190,1540300897656692758),(191,314474552489441271389002047513),(192,1261043631469543441),(193,1139541013222342862),(198,983009018435173888415909429253),(199,101166882259080),(200,15369281588),(201,5030587284512937079935909575663748),(202,76473782561670216291983521),(206,101166211170440),(212,41875245954137323693620253704804466741),(214,76472749435906351315771549),(217,38387896201690914952224790),(218,9445881510652964200638),(220,4685909879624235917343),(221,124826276785102180816461828),(225,119996218070688392208891922),(226,15237582622516415488022),(229,67707446749699107198189704),(230,983009018435173888415909462037),(231,5192774760820757443078421294063766),(233,12013690932),(237,4612122919274396745760),(242,124830113842981351662739478),(243,1008892088639037473),(247,11363757335096324431892),(248,1540282755446136839),(250,1116978479695929377),(251,77077101530108795473338518),(252,3210026233041367851037),(254,96725429056282854917644313),(255,12416639028),(256,9002839868169239298100),(258,16913375373),(259,436896996973273119),(261,140202699579596),(263,141303955308608),(267,4612122903329531731993),(268,1139516821147476115),(271,17047003262),(274,9445881522747994726607),(275,139103321989303),(284,9335083949871146320077),(294,67706339868491292473434247),(300,9408979025201693687970),(301,9445746396615620681873),(303,846777896022474804),(305,343039356096065238184764990541848325955637),(306,77078356084380281809150114),(307,9003002018099541287045),(308,11843381705806361255968),(309,1878219305859563570),(311,631425893596569014752557375636),(312,8449491592452016078900),(313,2576128492272046993798201755557932),(316,631425591586592153365460287678),(317,66800272769640569601327237),(318,11611185285),(319,15369347237),(320,477901982886594815883943747725),(321,4462608014786254088084278891085960),(322,15369281669),(323,1040455773166428295),(324,16443547700),(325,36889991858557752255602829653089403025),(326,12953526324),(327,950360687451996212),(328,1026915284114505781),(330,10537312308),(331,940906066828989230396113657978),(332,12282355879),(333,12953460909),(334,15503581351),(335,12282290311),(336,15503646887),(337,15503515783),(338,56826646987983072070371289755791048708),(339,12416393268),(340,11879686289),(341,1035927981531652233),(342,11879637157),(343,12282388532),(344,11208532105),(345,12953460911),(346,12550823988),(347,1148544913740849359),(348,11879620745),(349,12953460881),(350,828759099600830600),(351,101166882275492),(352,125909249589300),(353,16711622839),(354,101166882275464),(355,16711688377),(356,122113314269300151913193504),(357,9150449853405433364533),(358,139104865722574),(359,12953526455),(360,9298023808194401632309),(361,311992928832496105195936555038),(363,614076596539639133972722679824),(364,56826413324834500674486412),(365,11879702673),(366,1261029338288168967),(367,12416639129),(368,102266259734690),(370,139100905775156),(371,139100905906228),(372,2854839792045954074922703708873042622504157237),(374,15385147558008279416877),(375,100067571884085),(376,1139514621251829812),(378,4563977964078353855590918234669192),(380,1108012517094465743),(381,38386973864497126689980448),(383,1022420481855488052),(385,762591013689665897835383693318),(388,127008761233591),(390,1022418281489924148),(392,77380661164105355031191705),(394,1040437629546848406),(395,936843840987472005),(396,614065413200886770986723483670),(397,67102393539577285327405201),(400,77380587498732847335899188),(406,16711991320),(407,2039832),(409,9335169497914979655697),(411,9335169512215879590021),(412,1148544911525994674),(414,571996610354788224737847115938),(416,828760198978150452),(419,10330415388002196004872),(420,8449437548706731819060),(426,1112492474402897972),(434,1261037034668236817),(435,26296534923593984560586777),(440,9334881253798960111668),(441,139100570230836),(442,1139536614974136372),(443,1139494274447351832),(444,1062975421308510260),(445,125906430500916),(447,5756068781163868618805),(450,29319919505397767626555414),(451,77078171594421546039902398),(455,423386195876323335),(456,5111711971772292256281481385705525),(457,990907379897016372),(459,8781690634858510205062),(460,240186664709712207524212817951),(461,855785096552431766),(465,8080520668986331078804),(466,1062975421309206734),(467,103366442246196),(468,1720444883153936415),(469,702645114753835061),(471,9408708772936409096342),(475,1031425481684066356),(476,623993416772075996859885322293),(477,7932928714642998607924),(478,1130504672546816052),(479,1031427681110229044),(480,14832746653),(481,12953526425),(483,12416393280),(484,1112490274037334068),(485,16644251744),(486,26296424243129542303260697),(487,77078097897519442973646900),(488,1153060609405583580),(491,1148539965200187542),(492,66497856833787026402918545),(494,1148557009912299708),(496,2576138386119663353243921593606166),(497,1753174),(499,14362550358),(502,15385147560757058314260),(503,1585320401322614801),(504,9076897086833086128283),(507,15237582622516214161430),(508,7564011834922329342097),(509,51344007512730298545539453113579569205),(515,26296534901074885502820381),(526,62870046294216368882516103),(529,139101174472756),(533,125909249327237),(545,14905541226988472623148),(550,124830113842983000930181145),(561,7932955736241568268447),(562,140200686117036),(563,869299743725289634),(566,7121303503895436451997),(569,860288145685758111),(573,77380661335251488196714671),(580,1540282755446136851),(581,1144019320927789214),(584,38386973832963681350492182),(596,38388006895679900456771609),(598,37782953658532082238308398),(606,38387453493361538668937248),(607,14648255077280829849604),(615,178125984538628),(620,125358017388676),(624,1468220762757849094),(626,74357129229057803783684231),(630,163),(631,126457663250566),(632,589328980125787105439928926342),(633,77077544251975361669415054),(635,5172618633494152180603390147264674),(636,1040457421293019302),(638,12913288357932668919838),(640,15053020595190753755202),(642,9798992004),(654,128452353245149422426816524),(663,860288146155643045),(667,140202430685341),(669,227057674674255),(671,128452427041132916653998094),(675,7637744768020833730696),(680,1108012517093875847),(686,626464157218677831915835392145),(698,15034097808),(699,130857387475110),(708,75566055071188231870718099),(719,1139531116677685405),(729,981886983952621719),(734,15237433991081509568537),(738,1261025489527685125),(743,53175367506875337320618076055888175129),(744,7932969247590541836447),(745,124826092304153396034289690),(749,1139548704904274066),(760,307041169708493860410606764060),(761,136354543149262),(762,9224385467181551575197),(769,77076954032733892203765910),(770,8301958157414907936913),(788,1540281106178498585),(792,11437274089915827871769),(795,1148554259522642124),(806,69822587354720235020370070),(814,136353804386401),(818,9408879933364500881543),(823,262463237855265752723526688774),(824,29319845686869884097708052),(828,8449383495065305981060),(831,1108016365720461478),(833,9408771818932743168154),(834,77380661294731186580938902),(835,136349710721158),(840,8377207150223629689048501349703702),(847,1062975421309026468),(848,139654017630414),(856,138554371768524),(857,138554371768492),(858,1148557007093506231),(859,138554371571884),(869,139654017433774),(872,77378373727307818400473245),(874,1148522919883980959),(875,51512777764949918573015996796458410015),(876,11363757328497979400217),(881,8449347462419258081413),(924,59847953106111429574983815),(937,160531650748429),(944,77078356084376432981581986),(946,9445872497405053116589),(953,18135916674775919785852948),(956,9335174032860554731704),(957,14094852773211485429791),(963,19647258394216945212899348),(966,1153061708313116862),(967,108313439240333),(975,1387141674538803220),(984,63477573991950504935607605853692813374),(986,1769950938648330244),(987,62870636653085369849487502),(988,15385147558008749203476),(989,1751958533056086060),(990,1823994134176776196),(991,3547417),(995,9408947493956987871391),(996,37781330218940160975093792),(997,3547445),(998,100615985537171),(999,3318029),(1000,3350797),(1001,67102725648525156399825031),(1002,3481873),(1005,11438305414230294315014),(1013,228704928890912),(1015,3514649),(1016,4612122911576070422557),(1017,3219739),(1020,3318043),(1023,3547421),(1024,9298258017367942111428),(1025,9224480049372071608498),(1026,3547423),(1029,8117414157133750182035),(1030,3252517),(1033,3252519),(1036,14352044320389790793794),(1037,2555846082366163931527589801771038),(1039,14794766178158820032578),(1040,1441249191900184608),(1042,14942340130748496445506),(1048,209463475404832),(1052,3547447),(1053,8449613206687204286623),(1065,3252549),(1067,3252551),(1068,3318111),(1069,18135842874288826065534996),(1070,1139536614974398628),(1072,3481929),(1073,1720444885033271375),(1075,37781330218939061262123040),(1076,14499438108649850052614),(1080,15385147558008749203492),(1082,1711436586065240109),(1084,9408965508355497320607),(1086,10330415389651463372805),(1090,1720444885033271343),(1092,232759023736076107084845989908),(1097,96718751479049958212427805),(1098,232759023736076107085114449942),(1101,67102393593621030745907342),(1102,136354475475031),(1108,59546533321462762991394950),(1109,136354073264332),(1110,3449113),(1111,1116993323170717828),(1120,9003002015350158303365),(1129,725163654659670032),(1131,8191322758108935544991),(1144,950363987329343654),(1145,38386604753960420403027993),(1150,9408965514402811355326),(1151,69824827285535),(1161,1022612829911044034013405044761),(1165,1787965337627672585),(1168,136349105725449),(1178,129757876101284),(1193,864796144030818462),(1198,4685909879623765975069),(1199,1148557009912078519),(1201,77380587633871626778149068),(1202,1261061223655587857),(1206,9445881522749135503548),(1209,77075810226508334890238102),(1210,8301967182756440096913),(1211,1441187618913198097),(1212,26296350433634148407255060),(1213,563000535318634528),(1217,9408979015306290380975),(1225,3579060207449779937300),(1235,1261038133911388167),(1237,9445881510652762874046),(1240,3579082717203660242969),(1241,1148554259388358860),(1242,10537312390),(1243,37780887443024900887027720),(1244,21103644608692608973194863281422131204),(1246,38388006895662307666550809),(1255,15237433991081509568534),(1259,1585389670891126816),(1272,11806353092076257116189),(1274,100617327526020),(1275,1031445275376910484),(1277,26296424243129542303227924),(1281,136349240836228),(1283,1585320401322909721),(1297,3568500365629460897857599763771208290642575366),(1308,1139532766213562525),(1321,1396149973036736550),(1322,76473782579684604398510133),(1323,2892057),(1325,1035913686403522593),(1326,1720444885033271358),(1327,14093884498192558907423),(1329,1585320400316006429),(1330,37782510923150869070585881),(1332,28412966809682178847457288),(1333,633901773675207329297907171490),(1334,3383639),(1335,3383607),(1337,18740379584583234373206036),(1338,262462633466165444101101944862),(1339,3416445),(1340,3121505),(1342,37783433354953239219109920),(1343,130857387319462),(1345,14905446626656480772125),(1346,28412966863725374375903249),(1349,1540282755446104086),(1353,1153061709319864540),(1354,3383679),(1355,7121271975399778410649),(1356,38388006873161902521286687),(1357,11363757328498918924313),(1359,9076870067985174937806),(1360,77076142159802075190575246),(1361,1126021967331451037),(1364,869299742987010207),(1365,9408979022452780179644),(1366,1116981224716894238),(1369,122113314174702019414515744),(1371,11843201538727830822919),(1372,3137889),(1373,76473782489586229948162196),(1374,141295700901952),(1375,631419243840446821342454792354),(1376,9408668240539762811030),(1377,9408668240540568117398),(1380,3514721),(1382,1445708813008764960),(1383,2629941),(1389,15033639008),(1390,38388006882169101775986713),(1393,1139514621251829917),(1395,105016045478050),(1397,9445881522749001416894),(1399,125908712800453),(1400,262470492037476332793191841836),(1402,604183958513146043694744551572),(1404,77380661164109754017243289),(1405,14647012062339038109700),(1406,262472305979671133941301526556),(1409,9076653869361651695763),(1410,4949474988141426546028659145416852),(1411,33249444896445931912036384),(1413,105015844151461),(1414,3416373),(1415,869298643609600157),(1418,125358352932996),(1419,1148522920622260386),(1421,12987079838375883300889),(1422,140204713124024),(1426,549700692145365843257385468049),(1427,9335052421375286984858),(1428,1819512527466643500),(1430,140204712927420),(1432,96725429056282854917668884),(1433,1139536614974136484),(1434,38388006882169101574660118),(1435,15237582613719651172374),(1436,13024261573393068515350),(1437,67103463518288104782012558),(1443,1391681012522254396),(1444,14020097521897922011165),(1445,436896997912608790),(1446,19647258416744840497987604),(1448,549710363957796167558068674705),(1449,37783433305410893599178784),(1450,968375087236694163),(1451,38387896215219308503482400),(1452,1540282755445891091),(1454,5152286701149998147341654684778638),(1456,37783433282875301464260644),(1459,3449175),(1460,3137879),(1461,3449161),(1464,3137847),(1469,9298258017367942070468),(1470,1396149973036507155),(1471,633883637574137181230851162269),(1473,14647106643980540108804),(1475,39715351877986009869311789911239737490),(1477,38388006895682650443800607),(1478,3514711),(1482,1711437685778513980),(1487,29319919527907518889558048),(1488,1396277518533058579),(1490,19647332235247982129446932),(1491,193520556802080),(1492,1031445275376517253),(1494,38386973855493775927328800),(1496,9113547359708362563741),(1499,5131994375935777747448446611333268),(1500,84628017354219986402648089),(1501,1148555905367113890),(1502,37783433354935644885319712),(1504,1540298698834763798),(1505,1585320401456857105),(1506,9003042556540749947013),(1511,1711436586065338413),(1512,1787965337157812228),(1513,1121526064957112516),(1514,77077212197062438848536726),(1516,15089733919008555704326),(1519,1585320400450224159),(1521,860284847150874779),(1522,1783483730447679532),(1524,14610298737421724516418),(1525,1135012671898640540),(1531,139654017433791),(1532,19948973299756890503397382),(1533,552174456161016907438387986568),(1537,292768062317445137),(1539,29319845686869884097691656),(1540,1148554257374896158),(1547,9003042556544777068750),(1548,77077323035185856701276317),(1552,19647258394216945212882952),(1554,19647332181193240051105812),(1555,1002816059063645395572853194758),(1558,117661570228358),(1562,226505905651744),(1564,1261037034869563397),(1567,1139516821281816738),(1573,1720444885033402430),(1574,38388006850631809420746777),(1581,1117015317564457119),(1586,62569032400989367489888392),(1587,37781330218940160975044630),(1588,869283249304879120),(1589,11437553313092724842521),(1592,1711436584052031547),(1593,1117010915759415428),(1594,2576128491667288936085707345477676),(1598,1103486374659940518),(1599,9372054001961546662086),(1600,2150098845719631791801134525636612),(1602,210015244607582),(1603,1098999269787467924),(1604,37782510945671615986565152),(1607,1098999269787074629),(1611,38387896201692564689485856),(1612,14647012049144898576388),(1613,16712130686),(1616,626471413061253001856599474333),(1618,136354073264205),(1619,262463237744553761984097697801),(1620,9003042553244362768532),(1621,122408425186410819356295234),(1622,119688342092277903713206338),(1623,38387896273767753061204000),(1624,9335178530957926088861),(1626,29319919473846178935898120),(1627,56826646987983072070380302455355416580),(1629,1720444885033402462),(1630,66498484090639526938181777),(1631,62870636662092569238446220),(1632,53198639737299335484866695),(1633,7563903741933061734533),(1634,130307430326404),(1636,2576128490155799620174094440783916),(1638,16912687228),(1641,14020088513050138124341),(1642,1585320401456799761),(1647,77078356151939224357576866),(1652,16643702808),(1653,12986944724889504325663),(1659,140204712665245),(1664,704536),(1666,4612122917624860639254),(1667,563003284903133216),(1670,1116979029519540358),(1678,1585320401456848913),(1685,614092615212680991768810037380),(1686,1855516035382657044),(1689,262470492037476332790507159556),(1690,19647332235249081641074710),(1693,2435177404754204606468),(1694,74357461301979076927676551),(1697,1387141674270367764),(1700,232751467765222564116929134614),(1701,9445746397715199426717),(1704,752184710319382660),(1709,11437553318590417379350),(1710,93696436884977388666396697),(1711,138554371571901),(1714,1914090322020401200),(1715,8744747577974843482260),(1716,9372054001961546399910),(1722,96718677692073663508422681),(1724,139654017433777),(1725,119687567288493311217205314),(1727,1148548762367180998),(1730,11437373172956055117849),(1733,15237433991081979469849),(1738,1108016365720846471),(1739,16040902799),(1744,10330316306611169271816),(1748,6789122481387425939592),(1757,1585336894333091927),(1763,15089828501747556081668),(1766,3910970977696532979718),(1768,66498188942734347585355909),(1769,6936696433977169444957),(1773,193520556818524),(1774,1108012517094375463),(1778,9408695262138332397718),(1779,14610298723676822274079),(1783,14905446628856175190060),(1785,14905446628856040955950),(1790,1153061707239112815),(1793,53199193144132843315757192),(1807,76170776127303093832450181),(1808,1116979575516307485),(1812,1116980129031184516),(1813,1117016417277452433),(1814,1117016417612955807),(1815,1148554259388268703),(1817,77380587539282836839481501),(1818,58337681405931764137042065),(1824,1585336894332592145),(1825,1824032070549258244),(1830,9408965512752537133215),(1840,5172633493308243056721180897829014),(1842,76171071383316655280201876),(1844,135805055565988),(1850,76171071383307859187179668),(1851,28317999314527931696611639795903146108757618139158),(1853,1585320401322582033),(1855,292766962805800977),(1857,1116971874639929369),(1860,1153058410315161784),(1866,436900845264027665),(1868,1441187618913361952),(1874,11363464594521126412293),(1876,1585320401457127441),(1880,5192923329947298464132501670740128),(1881,117661570228367),(1884,9445881522749001294014),(1890,6862963503626974257287),(1891,2576140874392338483305826174320684),(1895,1040457420286337199),(1896,1116979574845153303),(1908,9187509973085032554550),(1914,122113314174702019548717088),(1917,1148544913941913775),(1919,1130507972356915350),(1920,633900261816956547207403921565),(1924,1842030526073356337),(1926,544753163818933820264635596944),(1939,9335174032860554731703),(1954,8117414157133615865989),(1957,512564606734553706001419346056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2649691 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4c01980311951 0x18ec7688a688067 0xb6c65f41878c26 0x39402b80e084db) (w 0x10f437f87b0864b 0x1a4409c839b0742 0x2a5453687270542 0xcfe14282be8677)) (q (w 0xe6a1a1c27d0579 0x32821a2c29f02e2 0x1c34354885d04fe 0x58c14f83ae86a7) (w 0x19b4142842a82c7 0xe8429782c486af 0xa6417043598736 0x2c5c1ae839b06b7))) (q (q (w 0xa7c282436192e6 0xd8e5618ac106be 0x68c0d28ec50a09 0xd221bec20d0422) (w 0x2141a143958322 0xd7c27b85050536 0xa8437686ff0e02 0x58e1e1833902c6)) (q (w 0x19fa1a1c3ff0f3d 0x58c19c82a10d86 0xa8427c41638e3e 0xebe0918504875b) (w 0x26c1d9c07d1981 0x1f3459285050552 0xd640ce43b5847e 0xe7457382be86b3)))) (q (q (q (w 0xf0e27783d6873b 0xd1623582cf0689 0x35c31e81831525 0x3720c1c76104ca) (w 0x22206ec70f044a 0xa6c17040318062 0x1e3425b87430d86 0x6d400e42258f16)) (q (w 0x197c25c426581ea 0xd74170878b0536 0xb3c19c847b0df6 0xf16235871f09da) (w 0x9fc04d82a90609 0xf5613f867687a7 0x14121efc70d0d56 0x3bd21f2c07f010a))) (q (q (w 0x102664083e98f7a 0x7fc14f81710775 0x11f40b7868482e3 0x3c2428043bb8c8e) (w 0x104e01580448817 0xe040038b7d07d1 0x180c0fb801c87d3 0x27405b801c83ef)) (q (w 0x7205bc32501c6 0x2dc192c56f0ada 0x5760ae80c4816f 0x294c15482930579) (w 0xaf6276843d0daa 0x7a40f08619033d 0x78635583d2833f 0x15c21e9c2bb1c69))))) (q (q (q (q (w 0x3942a383050a46 0x13a406344158136 0x18603086890d1a 0x13da063cadb1205) (w 0x31f447886ff011e 0xb3c150833908f6 0x365220bc79708d6 0xaa407244198d86)) (q (w 0xb1220dc23f0136 0x5b439c441f853a 0x108627482a300fa 0x11540f884891a75) (w 0x10b630f8d1c8857 0x2ac02e806706b1 0xa8438f866d09f2 0x2e416d832880cf))) (q (q (w 0xd66361829d08fe 0x32f2217c5271abd 0x1aa40ba424f849e 0xffc63841758e1a) (w 0x10d62028b608867 0x36421bc16d09c9 0x15fc3908e4d15c6 0x141221dc60d0e76)) (q (w 0x1022227c07d0106 0x2741d944098276 0x114e040801d0a0a 0x1b8a22ec2530395) (w 0x108406c445f850a 0x2c9c11c801c88c3 0x1cec06b880305de 0x1e5c06e42398cda)))) (q (q (q (w 0x13a44fa40dd89da 0x1c840b485b51bca 0xaa406d44758542 0x14142ba8083012e) (w 0x80c36a81670aaa 0x16d4360843703e6 0x59e276872109c6 0x93a0f9c1311751)) (q (w 0x4ac282424f8252 0x11e657789f688ef 0x5a60b48b030a09 0x18941d4886315e1) (w 0xb8c1ae835a8753 0xbea171c39f0736 0xbee25e8ec70c42 0x25404d86d506f9))) (q (q (w 0x1f2c598435b89da 0x6b400e447b82f2 0xb843d689b3056e 0x19b41ef8e3306a6) (w 0x50c07541ad89da 0x2c2c15e40eb8c4a 0x39845ea807d0766 0x74639809d0786)) (q (w 0x191c21d823f0102 0x274416586311296 0x1c842dd890d091a 0x157203ec4ed0e76) (w 0x191c1ac8d3d136a 0x20627687210afe 0x11e40d585ab164d 0x138c27489b50a0a)))))) (q (q (q (q (q (w 0x6b4392829d0d1a 0x28c451d83570cda 0x193c24685df0afe 0x40442741ab8b72) (w 0x6120d6c22f1126 0x1efc23d80fd1902 0x252c44c807702f2 0x184c3238659196a)) (q (w 0x43c1178a011482 0x1efc3e585ce81fb 0x102c61042bd82f2 0x2fa41a8834f1236) (w 0x1f3c07680908597 0x11ec1648185184e 0x1dc0bc87bf0ffe 0x196465a889900e6))) (q (q (w 0x100c0878e7f045e 0x37c11c40918aca 0x15942bf80fd056e 0x37e276866d0e4a) (w 0x31cc23982a105d1 0x25740d6894b13a2 0xf7c06f8a4f0f5a 0x28c439283570cda)) (q (w 0x1674680810f1476 0x2804520864f091a 0x1c3c276892d0806 0xba06fc1ab0bbe) (w 0x16e406f40fd8806 0x6ae2ce8d0081bf 0x32620d6c1cd025d 0x2fa40d6813b031a)))) (q (q (q (w 0x213c4568ac917be 0x8d42028d751096 0x5fc08889b8831b 0x1014224802f004a) (w 0x1c4c5184025846a 0x184c6fe8b06805f 0x2f7c32c84ad0816 0xac0848e4282ff)) (q (w 0xda41b582670a0a 0xae1a586ed06be 0x26cc01585ad1bc9 0x99c455402b9402) (w 0x26ac23a86e7035b 0x28ec150802b0f16 0xcc42058b290a66 0x22640bc87cb093a))) (q (q (w 0x110439089d102fe 0x293c21e84470896 0x280452081b9031a 0x8d42b2857f080a) (w 0x11e4518402b8356 0x6363c686c102ff 0x26d40c6816702fd 0x1c842bf864f1a7a)) (q (w 0x59e51d86470a6e 0x99c47384210a09 0x6363098c5b01de 0x2a8c27181ad0a09) (w 0x1bb40c688d71a7a 0x1ca42bf8eff08c6 0x636150816f0f9a 0x28c4389866d07a9))))) (q (q (q (q (w 0x10f42398bbd0d46 0x274451d84ed031a 0x59c5278731004a 0x6ac11a802b1296) (w 0x1ebc2028a011482 0x17ac2f385e1125a 0x193c24685df149a 0x110a012c5b901be)) (q (w 0xae276843d05c6 0x78206fc6451075 0xf420a41678862 0xecc0d1844f0a0a) (w 0xb5411f855d03b2 0x13b404d82a90862 0x6b62db8a24831b 0x122012c5b9004a))) (q (q (w 0x14147678285178a 0x1c3433682871ad2 0x14120dcc2a10e52 0x9542a380b7012a) (w 0x27400e40b7889e 0x95471580b701ca 0xb6c70140b7889e 0x766083894a839b)) (q (w 0x6e60dc82a116a9 0x1dac0f0c2cf1476 0x26d45d485048473 0x10dc65285f084ab) (w 0x290430986170c42 0x28ea133c57f1402 0x159465a89210842 0x2aa47a5845285c7)))) (q (q (q (w 0x1c3c0b382bb089e 0x59e276859f0482 0x28ec4fb80df1a79 0x177c1338cb5020a) (w 0x8cc49085650afe 0x316c1be426791ce 0x1d9c08b86a91552 0x5b40b382670dde)) (q (w 0x167c4058255001a 0x1c3c3a385df0482 0x7642768429036e 0x15944f3823913a2) (w 0x321a0b3ca25004a 0x5b64da85051ba2 0x133a0b3c1671461 0xdbc27d802d805a))) (q (q (w 0xc1c3f68a8310c2 0x86448d82e10316 0x214c28284db01ce 0x32ac6568d3d0b6a) (w 0x43c115857f0c26 0xb820ecc4ed0e4a 0x72c28280b90432 0x92415d84211e96)) (q (w 0x76465a806d1242 0x19b463983df1552 0x4044168a3b06ae 0x8ac5008a4113ce) (w 0x13b45128565021e 0xb8461f81168203 0xe6c37d835d0532 0xb3c234816f0ba2))))))) (q (q (q (q (q (q (w 0x4044e8411789da 0x59c49685e9022e 0x177c01289e7144a 0x4c0f089d08203) (w 0x944f381011296 0x24b40878a250ed6 0x16e44868a3102ce 0x2af40c18a308203)) (q (w 0x944f38101149e 0x40627687470b72 0x83208bc30f1b99 0x31cc0d1880b08da) (w 0x34f4120835704aa 0x59e276857f0e4a 0x279c2ef8a3b1462 0x24b4312894b004a))) (q (q (w 0x29720c1c6130bd6 0x2a5443a8cbb0046 0x1cc4447888d14ee 0x18fc4da84788047) (w 0x28ec0b384210c8a 0x24b401289e70bbe 0x239c4de894b0bd6 0x179c2f0802319aa)) (q (w 0x59e5188a411402 0x28c4336828704a9 0xb3c51d82a116aa 0x177c0c1816713a2) (w 0x17ac496802513ce 0x28944868101149a 0xd5c28241678b72 0x15fc3928d3d0307)))) (q (q (q (w 0x78657d818883b3 0x3d1404a80830505 0x75211cc4ed0482 0x4840d1880b0502) (w 0xf6212ac4ed0482 0x34f2133c42504a6 0x7cc51842818e4a 0x40452685eb125a)) (q (w 0x7ce2ef85b9144a 0x31cc282806307ad 0x191c238804f0482 0xb4088836c80c7) (w 0x2bc049402d899e 0xb427d84e10002 0x1fb458687d510c2 0x239c49089650fd2))) (q (q (w 0x60a1834d0442 0x2741d287410b11 0x1174070844f040a 0x19b415b8061182e) (w 0x412982bb1476 0x252c390892d0b3a 0x638987d1144a 0xb3c1a2846b02d1)) (q (w 0x215c00040618e42 0x140440c8be910aa 0x280452086130c46 0x651285651296) (w 0x1774056819903c5 0x26cc455845d0e82 0x27dc28084d10a66 0x1cc08282bb17b2))))) (q (q (q (q (w 0x6240c288e700da 0x22643df880512ca 0x280452080010cb2 0x50c110857f125a) (w 0x28c451285651296 0x27442f085e70bbe 0x7cc031890d00c2 0x17ac4968167149e)) (q (w 0x279c5128101149a 0x2bc2000c5b9004a 0x1dcc53983ff08aa 0x960a1850117b2) (w 0x945ec840f0ee5 0x2742012c1430a02 0x200fc01f044e 0x35e419f40018b6e))) (q (q (w 0x2d5434484e30a0a 0x19b41508309050e 0xa6c23340938e52 0x6aa056c4ed16fe) (w 0x600080af82f6 0x22643df8921068d 0x252c12488e71cf6 0x24b408780010026)) (q (w 0x37452740e1921a 0xb8405c81ca81bb 0x141455482191e96 0xaec336835707be) (w 0x4e42108a3109da 0x62c0c288e700da 0x252c44c87bf06ca 0x8ac0008013174e)))) (q (q (q (w 0x24b406e80e1021e 0x1faa06eca25121a 0x37452680e187da 0x43c512822b0002) (w 0x28c206ec90d125a 0x105c16781018372 0x59e27680dd13a2 0x8ac00088311691)) (q (w 0x6e61ab8a3082d3 0x29340b48a4f00c2 0x289406e89d102ce 0x37651d890d125a) (w 0x1914171810502fd 0x202c0b68d3d0c26 0x31ac4a582410b3e 0x45d388991072))) (q (q (w 0x1834387857f0852 0x59e3928cf7149e 0x8cc4a5846111cd 0x10a451d81670442) (w 0x28ea0b3ca250c1a 0x59c4e882cf0202 0x20c632410199ee 0x2ec1088c73012a)) (q (w 0x24320b3c2bb0482 0x782080c0dd0202 0xc5f2891b10fa 0xffc20787bf0096) (w 0x2e9c5a98899111a 0x1412025c7310aca 0x5a611c8c7304aa 0x2aa4639808305ad)))))) (q (q (q (q (q (w 0x138c05d81670b6a 0x5a430583c118b6 0x1c9412088e70842 0x12a041c4ed0afe) (w 0x290400080830466 0x24344de894b1402 0x40452680dd1476 0x59c1e0404b944a)) (q (w 0x191c23880630472 0x884119894b11ce 0x13c0ec8a3080c7 0xc3c0cf404f8c8e) (w 0x1fd45f284550716 0xbb40c484331236 0x20e43df880514ee 0x19c444c888f0212))) (q (q (w 0x50c1a68565174e 0x2904000804f1296 0x293c48681b71402 0x12c5278a3b00c6) (w 0x40452680dd121a 0x24c518404b944a 0xa145e2819c809f 0xce463e86ff1462)) (q (w 0xb3c027806108d6 0x12c4e88a3b0542 0x13e5a38d428097 0x239c4908567180d) (w 0xffc2078be480c3 0x5e43df8a2280c7 0x22642228147027a 0x159450389b10ce2)))) (q (q (q (w 0x4201810f046a 0x20e4868a011482 0x1dc3de8def1de9 0x11ec0c589a7027a) (w 0x5e42b282350ce2 0x24e50388990f7e 0x11246ad814707d1 0xe0c200805281bb)) (q (w 0x2840c0897709f6 0x15941a688e71242 0x22643df883902f2 0x444503889116d6) (w 0x28044f380930212 0x20403e40539482 0x1f6387860d0b3e 0x1f43068c8f00a5))) (q (q (w 0x293c08283810e1e 0x444318894b01ba 0x281c44c81791072 0x28944f38093046a) (w 0x14e0008a411402 0x25ec64480451ae9 0x4440298a4d080a 0x281c44c81790126)) (q (w 0x8d45008a410002 0x20c4968a2513ce 0x289402589e7121a 0xf6c0768ca680a7) (w 0x1274338818b0616 0x43c4f881fd038e 0x29aa03ec2350806 0x191422982db15c6))))) (q (q (q (q (w 0x1c3c2cf818d16a2 0x206276823f0c1a 0x20452684051729 0x1ef4073813b1296) (w 0x29043b582c90f5a 0x22640bc82351402 0x2894503888f14ee 0x1eba040c00113ce)) (q (w 0xeec0fb83b5066e 0x13b423e8647047e 0x20c204894a8107 0x11c03b8081149e) (w 0x19c423d818b0272 0x1f4496823500c2 0x5e43df87cb0ffe 0x279c2b28a071132))) (q (q (w 0x45208a01144a 0x28c40c18a3a808f 0x6240a0894b0f9a 0x239a030c04300e6) (w 0x5bc0ab808312ca 0x2894500859d03be 0x37cc74c407393a2 0x1cc4a5844b1bce)) (q (w 0x2f441648ef5149e 0x44408480610f7a 0x24b44e88235008e 0x1efc3e587ff00fa) (w 0x1594503889902f2 0x29045008a2513ce 0x243402580530002 0x195453182728003)))) (q (q (q (w 0x213c44c81fd13e2 0x1fa43f787bf161a 0x2023c403046a 0x13b417040018b6e) (w 0x14e2768aa88097 0x2eea030c4ed0da1 0x13b4571407389da 0x1f627688a880ef)) (q (w 0x30fa040c4ed161d 0x13b4178408389da 0x2862768a6a8127 0x49a06ec4ed157d) (w 0x13b45db40ed89da 0x49e2768cde8203 0x3ac209dc4ed0ab9 0x13b4326413d89da))) (q (q (w 0x50e276828a8283 0x2b9a0a3c4ed0da9 0x13b45f1415789da 0x5a627684f682cf) (w 0x9620b6c4ed1961 0x13b40e7416f89da 0x58e276816282ff 0x8920c0c4ed0679)) (q (w 0x13b4188418389da 0x67e276839c8317 0x20e3c4ed06c1 0x14c25a4001815e) (w 0x1dc16c804a815f 0x9f420a41cf839a 0x7340e780770552 0x14840454077812a)))))))) (q (q (q (q (q (q (q (w 0x106c2a3857104c6 0x22e68682a906b6 0x184120829b015d 0x62dc8000815f) (w 0x125a0ecc00b1455 0x5e43dc88710826 0x25ec32d8899111e 0x100c44941e1880a)) (q (w 0xafc155818e83e7 0x7f6000865c83ef 0x209c353853b1991 0x17b454d806513f6) (w 0xd34398810f0bca 0xc9c3e98c2c80cb 0x2a7c63f8bf70d96 0x204405420585f2))) (q (q (w 0xa8c14e892d1406 0x239c4908577136e 0x293412d85450a82 0x192112c357003e) (w 0x17d457740658822 0x19a410282250dde 0x1e3a112c66d0002 0x75402980810636)) (q (w 0xf52113caf503ae 0x1554362804b1ace 0x141445584e70182 0x89c0d181a5034e) (w 0x165c2c682250cc6 0x1c4c0348b7b1c5a 0x30600f866d06ae 0x28c20a1c1d10285)))) (q (q (q (w 0xd342ef8a3b0182 0x19449688ff1296 0x7f4512801f149a 0x450b890d149e) (w 0x1812032ca011482 0x2dc45581210346 0x23fc5568064834f 0x279c0fe8001142e)) (q (w 0x1b140c04065949e 0xa846b4868905aa 0x28ec0c0c66d0e4e 0x1944e88a310002) (w 0xfc51d406593ce 0x450b8a4d03a3 0x36145b88c4a844b 0x43c1658a9a844f))) (q (q (w 0xb22129c4050452 0x2bf41148253159e 0x1bdc1024229904a 0x1c9c00c85f5040b) (w 0x239c4e8825b1c56 0x5e441c89771aba 0x24b445f82431e02 0x144c28d85ed19a6)) (q (w 0x172c30e8a250452 0x177c5208a010c26 0x12343a387a90e62 0x293c2028c4d1296) (w 0xb22129c001142e 0x8a42b28235159a 0x34c17a4229904a 0x38ac2278b3b01aa))))) (q (q (q (q (w 0x25dc52e88e7087a 0x1f347808179152a 0x22fc4598e2d0486 0x17b46698a25125a) (w 0x177c289851b0bce 0x1014626894b0e62 0x450b8add13a2 0x35603488aa81a7)) (q (w 0xd5c27c8a0309ce 0x27443e68a310542 0x293c626894b15ba 0x2c1401c839084ab) (w 0x14141dc84d70d3e 0x24b201cc713136a 0x17842f28a2504aa 0x94c06982290b92))) (q (q (w 0x285c2028a411402 0x1ea451d890d0002 0x194112848d0e8e 0x1b8418140d3949e) (w 0x14fc2d485a3009a 0x285c50084dd0ab6 0x29dc5b38bcf0002 0x32ec46288c71192)) (q (w 0x34c35d862b07f6 0x19411284050e62 0x293c4868a411402 0x116a026c001142e) (w 0x5546a18343028a 0x221452e8cb70222 0x13ea032c81f1082 0x246c16e823b0ad2)))) (q (q (q (w 0x1f6c54d802d00aa 0x361422b83891742 0x6044e8834d0296 0x28ec4f380650c5e) (w 0x22fc3e587bf1072 0x22e45b58a9514da 0x201c5f488531026 0x14ec5208a01103e)) (q (w 0x450b8a4f1166 0x2b246dd890d1462 0x894398874f117a 0x450b804d149e) (w 0x4441758004805b 0x361422b814f08a2 0x13344e8851d009e 0x285c5208b7b0302))) (q (q (w 0x20e445d87470002 0x1cc43a788bf0f96 0x15843528513149e 0x792002ca310cda) (w 0x285c0c089d10296 0x144f3404f949e 0x28ec0168a310e26 0x160268225121a)) (q (w 0x31d466486bd044d 0xb620783ff0c56 0x18c25f8b691975 0x332422b81550d76) (w 0xb402781b30fce 0x28040c089d10296 0x293c3988a171482 0x103c0008a3b13ce)))))) (q (q (q (q (q (w 0x14112890d1462 0xd34060894a805b 0x60402789d10c5e 0x95c5278001142e) (w 0x28ec208892d0c02 0x2b246dd8a251166 0x1cc4352874b117a 0x24340008a17149e)) (q (w 0xb45188225009a 0x1b62002c00513ce 0x1fcc3da819b04ee 0x52422d8a75107a) (w 0x297444283db0296 0x174c0be862916b2 0x22cc3e58a6d152a 0x1cc45208a01117e))) (q (q (w 0x450b857b0c4e 0x21dc1358062805b 0x52c0d9817d08ae 0x15ec3138731069a) (w 0x13c0c089d0809f 0x2904016874f1462 0x894398804d121a 0x145278a3b13ce)) (q (w 0x2a8a002c001142e 0x24b46a58325040a 0x12343d482a1057a 0x35744e887270e8e) (w 0x281c512824b1072 0x25dc47388bd1592 0x252c5ca88bf02f2 0x450b84051532)))) (q (q (q (w 0x1a4518402d949e 0x28940168e2d009f 0x2e5445e8ac9140e 0x285c2028a991296) (w 0x13451d8a4f0002 0x16002890d044a 0x60c3c686c30101 0xb638f879d04ae)) (q (w 0x2f6433680430155 0x2d2c4bc85011462 0x52c5208a010ca2 0x28c2026c001142e) (w 0x15607a81b501aa 0x10f40268a250f3a 0x28ec1c48d850526 0x285c4e8814b069a))) (q (q (w 0x18b4604404d8002 0x28045128afd005a 0x18e49686131482 0x19632881c31af5) (w 0x350c54d810900c6 0x20cc41b8b0d0fde 0x28ec5208a01009a 0x285c4e8814b069a)) (q (w 0x24846d0404d8002 0x7743f7809b11ce 0x252c2128837020a 0x11c42328d8513f6) (w 0xb412b8063887a 0x179c2f68a25125a 0x177c51d8613009a 0x450b89d10296))))) (q (q (q (q (w 0x95c2688e64809b 0x9d4496867b0cee 0x350c0a78a9b020a 0x19b43898913104e) (w 0x285c0fe8a251462 0x1438f87470002 0x24344e8834d0bbe 0x14026822513ce)) (q (w 0x243451d822513ce 0x52c1a68e76809b 0x1fbc00180648183 0x194430f80c1106e) (w 0x103c1ff814b0bce 0x19dc2cb8d668007 0x19b4389827f1002 0x60c23280659462))) (q (q (w 0x352c2ef871f0e8e 0x279c512879d04ae 0x28040018613125a 0x143b58a171482) (w 0x44e88a3b121a 0x894026841107ea 0x2e3401382a48007 0x20cc41b8b0d0fde)) (q (w 0x8841c78dcc804f 0xe246c280c108aa 0x52c1a685e7004e 0x1eea069c40f07fe) (w 0x220c6c280c108aa 0x52c1a685ef004e 0x11940328d4a81ab 0x35428982650c6e)))) (q (q (q (w 0x34c512879d04ae 0xffc207892d0006 0x28044e8804d0822 0x143b58a171482) (w 0x1d1c486800113ce 0xe2ef8a3b044a 0x7f4512879d0789 0x1964f3804d800a)) (q (w 0x152001ca3b0006 0x21fc41c8d85087a 0x285c4e8814b0b4a 0x1943ce8a3b0002) (w 0x17842e585cd144a 0x89448689e70006 0xc92001c0051476 0x85421e8669036a))) (q (q (w 0x3e43b989fb1242 0x285c0a5834d021e 0x52c03140558002 0x95c0168001142e) (w 0x171a02ac055125a 0x10f41e640638002 0x17cc30080f5125a 0x18da032c001142e)) (q (w 0x1e740328055009e 0x8944f3800500c6 0x13e48689d11476 0xbbc18288030d61) (w 0x99c13a87410b02 0xdb4192856f0136 0x20cc10e8b0d11ce 0x3614539894b0536))))))) (q (q (q (q (q (q (w 0xb421e847108ca 0x27440a5834d0e3e 0x180460c8001142e 0x1fbc6d0402d8e8e) (w 0x26c41b88e71242 0x11c42328d851296 0x7742928265087a 0x95c60c802d020a)) (q (w 0x184c031879d0c02 0x27440a589e7000a 0xfd40008a17121a 0x1561128411125a) (w 0x16f406081550855 0x20e43df8a6d1b16 0x103c0a58899111a 0x15ec26e802480c7))) (q (q (w 0x874542838f030e 0x290450088e71242 0x450b89d10296 0x18dc289863b1296) (w 0x48415d80b6804b 0x18cc31b802507f2 0x9612b8005121a 0x252c04d8e831a91)) (q (w 0x99421e847108ca 0x75c0ee81990a4a 0x940168c19020a 0x28943ce860104ae) (w 0x280402a80631bb6 0x279c002876b1482 0x52c1a680031476 0x450b890d13a2)))) (q (q (q (w 0x13c208892d07ea 0x13451d4003844a 0xb12001c9e70006 0x2f6444440258576) (w 0xb61c78b4b0a02 0x13611a84031129 0x172c21a897b0089 0x22ac299881b0e66)) (q (w 0x29045008a3100d2 0x2aca022c34d144a 0x221c42c8869156e 0xd9c27e8044809f) (w 0x216c027811118ce 0x2744202834d0296 0x28045208001142e 0x211c53787da808b))) (q (q (w 0xe3c3de88151566 0x216c0888109008a 0x52c1a68a411402 0x10140008a1713a2) (w 0x1acc2cb8530808b 0x1a40d382a90352 0xc9430088ab013a 0xb4417987b6809f)) (q (w 0x1f1c2aa84e701b2 0xc9402786c10176 0x1dac022823111ce 0x90c31d8a3b0e3e) (w 0x252c29b8a250c02 0x1234526840506ce 0xc640008a1713a2 0x29340a581fd000a))))) (q (q (q (q (w 0x27444868a3b007e 0xfe0008a170006 0x11600081d1142d 0x4bc3c3834f05a5) (w 0x1994455404f90b6 0x180433680690072 0x90c29b8a310073 0x13c087892d0f9a)) (q (w 0x2894246876b1482 0x77c52684050702 0x1142468038809f 0x1f340fe8a25042a) (w 0x140fa8537007e 0x140278a310006 0x11401f81fd121a 0xa84344404f8006))) (q (q (w 0x9fc0b440558cda 0x3bec36080ff0032 0x1a4033805509f2 0xa84391866d0e26) (w 0x1234002804f1462 0xfc0fe8a250002 0xeb200cca3b0006 0x25d410880b5185a)) (q (w 0x243473f88e70496 0x11452684050002 0x18ec01f847d0006 0x13e0fe8a25000a) (w 0x1f3412185370071 0x2434027810f125a 0x2894001848d000a 0x28c4022803f03fa)))) (q (q (q (w 0x6409c81451296 0x28ec000890d142e 0x1600f85c68007 0x664b28a5719a9) (w 0x7e12080810961 0x1ba01cc6ff017d 0x2fe44e7403f8466 0x1af41b583690afa)) (q (w 0xfdc54585a513a2 0x22343e58a6d0676 0xe1432c84df1132 0x2804527861d1476) (w 0x1162b28001142e 0x11c415980830969 0x13e3cb8af9048e 0x20e416686d713a1))) (q (q (w 0x226409381630e3e 0x252c30f86591476 0xf1c0228797009e 0x293438789e70006) (w 0x1162b28001142e 0xa8c02582190a09 0x19b42bb8b33053a 0xac40cb405586ae)) (q (w 0xd5c02a85771c52 0x13c4a54055848e 0x18e30e861f149e 0x28ec1a681e51a59) (w 0x1960008a17149e 0x166c49683331e19 0x177c0de858311ce 0x65c6dd83e5010e)))))) (q (q (q (q (q (w 0x79471483df111a 0x1c3c00183570cda 0x285c51d8215149a 0x19451881050002) (w 0x293c0018a4d00c6 0x2a5a032c001142e 0xc03289d10542 0x22bc0cb40659476)) (q (w 0x10a43068087024a 0x274449688e70252 0x252c47f821b0446 0x29340018a4f00ca) (w 0x19610a8001142e 0x33dc0278e211259 0x474151850480d3 0x1561ab80550aee))) (q (q (w 0xc526806900c9 0x2d742a68eb280cb 0x1141e3806480df 0x282022c00313ce) (w 0x19625782b3094e 0x28612382510219 0x17ac5a48a791bb5 0x239c1498024816f)) (q (w 0x8c41c8e41071a 0x297c22c85e7119a 0x65c714894b1716 0x6e408a8a411402) (w 0x2dc49681291476 0x2841a6861d0aca 0xc0008a170702 0x9615980808047)))) (q (q (q (w 0x3472030c061015e 0x21c4738a5f1572 0x285c30e80030046 0x2b40bf40238002) (w 0x8c12889d1115e 0x2dc49680611296 0x18743d38a3b0372 0x285c3a380030ed6)) (q (w 0x12a011c64f0002 0xfc405f867b04fe 0x834108858f0b2e 0xd5c3368e29032e) (w 0xacc14e84f2815f 0x7c14d804a817f 0x11c40fd81a5017e 0xf1c0578a30817f))) (q (q (w 0x11c400182470c26 0x450b861f1296 0x2be527871f13ce 0x17ac116872f16a5) (w 0x68c062892d0f22 0x564473820d0422 0xc1f2807f010e 0x30401780ae8183)) (q (w 0x184c2b28a3b0e3e 0x187c4a58471048e 0x8c5278001142e 0x279c0228003078e) (w 0x29b45e0874e805f 0x376c447888d14ee 0x28c34188aa818b 0x38a401b81d50102))))) (q (q (q (q (w 0x40a01bc247017e 0x68c0408aa10072 0x65c1f285831016 0x41238537006e) (w 0xde00181290e3e 0x35fc15180fb0a09 0x28c4389866d0d1a 0x29b426d85a50af2)) (q (w 0x3474111888d070a 0x20201cc71f0aca 0x28e15d83d3083e 0xe425c80250969) (w 0x4a40cb80a311ce 0x3142f5892d04a2 0x960018001142e 0x62c04d803911cd))) (q (q (w 0x1194040829b03ba 0x65c007802508de 0x24b412881290bbe 0x285c0b180c50bd6) (w 0x3e4a580030002 0x19b405582b10ced 0x1b7414b8a310e26 0x223453b8a6d0b4a)) (q (w 0x21c4738d1d111e 0x9444a5800f00fe 0x17ac4968129006e 0xc51d80c50bbe) (w 0x8c5278001142e 0xf1c02289e7005e 0x10943c7400f8006 0x160c405859b03aa)))) (q (q (q (w 0x57c6d440238346 0x274404781c6804b 0x4e4027894b02a2 0x20a017ca4d0e1e) (w 0xe625a84b90566 0x84410485d90749 0x20c3ad83270d8a 0x153c10840458cda)) (q (w 0x1142588d790aa6 0x14c03780550072 0x116123866d07be 0x21c1268687032d) (w 0x1160228a3080df 0xbc51d81511296 0x193c09c8a4d142e 0x65a03fc0010006))) (q (q (w 0xbf420a408187ca 0x1d9c1f288e7125a 0x177c10a82230436 0x19644a586fb06be) (w 0xe84213829b1bb6 0x1c9c0a0888d08d2 0x274419d82a1062a 0x4e42b28a3b00fe)) (q (w 0x2934031870f0c9e 0x285c001802f149e 0xf1c00789e70002 0x184496407f8006) (w 0x293c3d3861d016e 0x450b87470c9e 0x40c3768022811f 0xf9404385830346))))))))) (q (q (q (q (q (q (q (q (w 0x17ac4968129032e 0x8e00182470bbe 0x3040cb8599015d 0x91c00781390c26) (w 0x1c7c238876b0aca 0xc1e3807f011e 0x6c410640a393ce 0x841d285050c82)) (q (w 0x2fa43468b830546 0x28c426d84dd0cda 0x1a8c35280f10b46 0x1d3c3a8872f0dba) (w 0x223c4468a7714da 0x1c7c05181150ca6 0x159404784711476 0x8c1238a411402))) (q (q (w 0x4e400183c700fe 0x450b800f13ce 0x11a418a8a3a8047 0x4e44f3802313a2) (w 0x6045184023801e 0x40018a3b02c6 0x8c4a5815113a2 0x3c4f38001142e)) (q (w 0x1aa435580a8801f 0x209429d888c8047 0x2a0c2f485e30cb2 0x1fe2b2861d037e) (w 0xbea051c3c70005 0x6fc2f485e308ae 0x18741fe840d00fe 0x5cc55d407f8aca)))) (q (q (q (w 0xee0ee83570076 0x4a44058e290101 0x142c22e40818006 0xfac02585b30646) (w 0xaec1e9809b032e 0x3902054c251010e 0x54459b88e7111a 0x2044a584590152)) (q (w 0x4a40ee81d70076 0x177c03f892d04a2 0x279c0018a411402 0x1874327800f07ea) (w 0x450b8a3b0146 0x154518407f949e 0x7142d486b909b6 0x252c30e8a3b0006))) (q (q (w 0x450b8a950ef6 0x4e4022405594da 0x2a543bd894b00aa 0x28ec051888d14da) (w 0x36ec001864f13ce 0x450b8a4f00fe 0x4a46e98b8a808b 0x24b44a5848b02ce)) (q (w 0x28404784b50976 0x11452687a70822 0xfd44f380030aca 0xe04051864f001e) (w 0x1bec6954045949e 0xa840948abb0076 0x2b425a403b8e4e 0x6fc496803b0f4e))))) (q (q (q (q (w 0x36ec32c85df042a 0x28ec0c0833b111a 0x187432783f50aca 0x1144e88a17149e) (w 0x400789e70006 0x45c0f4403b8146 0x201475c843d071a 0x28ec44c871f1072)) (q (w 0x252c1c2865709be 0x13c017806900c6 0x293435a89d11482 0x177c00180a30aca) (w 0xff450b870f1556 0xd3467b892d081a 0x2af44b686b513a2 0x400783f50ed6))) (q (q (w 0xbe01d89e7149a 0x2f543c8815d1135 0x28ec1e08036808b 0x12c5d880450c92) (w 0xf4c159829b00e6 0xec1fa84710962 0xbc208892d04a2 0xc1e389e7001e)) (q (w 0x201405881e2806f 0x10b45a5889915e2 0x66405488e70446 0x179c09481d703ba) (w 0x290450085df0bc2 0x252c30f82510c9e 0x19b46ee838c808b 0x1d2c2568a3108aa)))) (q (q (q (w 0x1b7426d84dd0e3e 0x3242d285a91476 0x223441c8a7714da 0x1146ed8899111e) (w 0x28044e8834d02a2 0xffc01d83f513ce 0xbc208892d081e 0x187c00183c7001e)) (q (w 0x450b80371296 0x3c0b18a3a801f 0x3e01d89e70006 0xbe06681250325) (w 0x7ca01bc3c1049d 0x141201dc22f159a 0x15042a18739019a 0xb6c14e80e30396))) (q (q (w 0x2e4122808700ee 0x24b430681290276 0x252c09c88e70076 0x81c2488e951476) (w 0x112430e80030aca 0x450b8a4d149e 0x34ca022c64f001e 0x9a42af81130e6e)) (q (w 0x7cc01d80fd192e 0x112430e822f0806 0xee2488153029a 0x112402284050119) (w 0x3c001817b069a 0x450b8a4f0c3a 0x13e16f833a808b 0x18741178659111a)))))) (q (q (q (q (q (w 0x21c01240558aca 0x33ac47388d31296 0xb7c027888d1d52 0x285c51d85650c3a) (w 0xc51d8055125a 0x1144e88a4f001e 0x11da012c001142e 0xcd45a64045823a)) (q (w 0x27441a68403045e 0x1c45e8404f801e 0x298c0e08d7b01a2 0x213c3ea8ac907de) (w 0x12740858113109a 0x29045008335009e 0x100c1178001142e 0x51a027c567001e))) (q (q (w 0x2d412682110552 0x6e451d4055848a 0x104269857080c7 0xc5c04b827d0a8e) (w 0x27c07240418552 0x22ac5778b150552 0x6bc0d8859b0096 0x84410682cd0172)) (q (w 0x160c043824502ee 0x44c75284fa80d3 0x35ec2cd8bd1099a 0x2b2432d8a630bbe) (w 0x212c4278b0d16d6 0x125c0a985a11092 0x160c034843d1a6a 0x1140318a0301ce)))) (q (q (q (w 0x2904500856500aa 0x8bc0db864f004a 0x1c3c309834d0806 0x13c47380030012) (w 0x450b800f13a2 0x8bc2b281e0808b 0x29040228a4d0bd6 0x722022c00f13a2)) (q (w 0xdbc3a981a10bc6 0x2f940898029101a 0x111421f83310f7a 0x127424481f10ff2) (w 0x1ffc5368ab313e2 0x223c44681790f96 0x8bc2b286591132 0x290450080450806))) (q (q (w 0x285c00789d103be 0x2e1c43c40298002 0xe7c1af835d0df6 0xa64150872308fa) (w 0x1160af82df1582 0x38bc052812b1985 0x71c042827d008a 0xa40af82df06c6)) (q (w 0x28c2014c003004a 0x94022ca3b00ce 0x252c0fc89d105be 0x450b800f0052) (w 0x2409940298006 0xcd428988e71156 0x2804559849d104a 0x22aa027c23d1482))))) (q (q (q (q (w 0x196c2f88513070e 0x2904500884f1592 0x185430985650c9e 0x1b1c27840558c36) (w 0x40400683570186 0x359c01188ab0aea 0x77455d826f005e 0x15402783f514aa)) (q (w 0x185411e864f091a 0x183438787470c36 0x81c4a586131472 0x9439d8a17001e) (w 0xa449680010252 0x359c0b6400d8006 0x4a4006814708fe 0x8f4012860d0e76))) (q (q (w 0x285c00782071296 0xc014892d0002 0x166c2688a30801b 0x14dc09483c11156) (w 0x9e436086e70df2 0x94001878d1476 0x81c4a58029125a 0x184c0008a1713a2)) (q (w 0x3c246864f0f5e 0x2e9402880e8805f 0x10f43e4886718ce 0x345268405005e) (w 0xd34014800302f6 0x73a006c00f13a2 0x240c6812906b6 0x26043823d0c1a)))) (q (q (q (w 0x10404a81cd0095 0x8f444d82111c52 0x1412017c129010e 0x9e4066817309a6) (w 0x2ec6cb83c11156 0x14dc094802f016a 0x2424687af0f1a 0x285c103894b005f)) (q (w 0x193c0128029125a 0x13e00780010006 0xecc06d82030115 0x1460a3809b0552) (w 0x239c0438009009e 0x193c309800d046e 0x252c11e8025091a 0x285c00789d1040e))) (q (q (w 0xc014892d0002 0x1ef40108022801b 0x29546f781dd1576 0x3bc74a83f50802) (w 0x8f45208a0111ce 0x122400782071296 0x1cec3068a1703e2 0x24b40008129004a)) (q (w 0x73a010c0030052 0x634011ce2f013a 0x4a401080870012 0x8f4012864f0c1a) (w 0x3c4e882071296 0xa44968001142e 0x2aca010c00d0006 0x10140f7814f0196))))))) (q (q (q (q (q (q (w 0x12240f88021149a 0x22340bc87cb14da 0x290450086591132 0x27442b28001142e) (w 0x8a006c00d001e 0x1834004818d0252 0x239a004c087047a 0x252c0068237005e)) (q (w 0x24b450b89d1040e 0x193c00780250052 0x123402880010006 0x239c0048087047a) (w 0x81c4a5800d046e 0xa44968a1713a2 0xc327800f004a 0xbcc5fd40218002))) (q (q (w 0x182c01b81d50722 0x192404e823d0252 0x21c00480211c5e 0x252c006823711ce) (w 0x123400189d1040e 0x450b800f004a 0x26014892d0c9e 0xc00482df0089)) (q (w 0xc1e58001004a 0xb1418f82128007 0xdfc09b808901e6 0xeac2cb8e69007a) (w 0x63c6a882be8013 0x242cd84d70ce6 0xf443b180830942 0x19439686ef0de6)))) (q (q (q (w 0x2616387090f42 0x1ada006c00b1479 0x3e0c786770536 0x24a420885eb16a5) (w 0x2c2b2800d0e62 0x2c50f80218006 0x2752011c2150006 0x286c4988a2914ca)) (q (w 0x4011891114a2 0xda4337836c8047 0xc4c774814b11da 0x2a545ab8caf190a) (w 0xe1437086dd0f96 0x18745d68899111a 0x287c00385650cb6 0x7b4021806b09b6))) (q (q (w 0x8641f9850503d6 0xacc15c82ad0096 0xa1410f80530966 0x39a41ef875d04ea) (w 0x1bbc37886f517a6 0x2474485df0b26 0x58412e82150016 0xb1c01187a10002)) (q (w 0x272a004c00304c2 0x96005832f0296 0x2c1978bb91395 0x149c46082908053) (w 0x1bcc1e889630d5e 0x1c24396818f0dde 0x1c2403282c70f42 0xeac018402f8006))))) (q (q (q (q (w 0x14c2ed82128063 0x65400a805900ae 0x136466280890eca 0x1bcc3964015806a) (w 0xbc01880150b36 0xc16387a10e12 0x22643df8028802b 0x52018c65b005f)) (q (w 0xc42ef825d0012 0x2c50f85651252 0x984000802302c2 0x1962004c003042a) (w 0x1de200ac61d005e 0xc1d8871d0e12 0x860108a3e8047 0x854001800b0046))) (q (q (w 0x2c1308009143e 0x43c65a40098006 0x159400a891100f2 0x8540b08a1f1252) (w 0x4001800b11c6 0x82004c0090c26 0x8600180158016 0x9840048023143e)) (q (w 0x2610a80030016 0x272c4a3810f0025 0x24a451f800b065e 0x23cc4a140138016) (w 0x31c5148925138e 0xc00081610026 0x272a004c0090492 0x23e2009c10f01fa)))) (q (q (q (w 0x278400989090076 0x287c4948a3f000e 0xc005800102c2 0x264a003c2150012) (w 0x43c00589470aca 0xc38e8f268013 0x2e7c613802a8027 0x24416185e9008e)) (q (w 0x1c7400589f9146e 0x52409f81390806 0x8e483861d009a 0x4c51f800b13c2) (w 0x1c2410a800b1252 0xc0008161000e 0x1e001800b143e 0x1c00182150029))) (q (q (w 0x1e001800b143e 0x287a009c00b0045 0x170c00340158016 0x170c00140078006) (w 0x2423480388047 0x4c4f087a10762 0x22643df8bb91396 0x2c2b283770cb2)) (q (w 0xc00081610c3a 0x2c494800714b6 0xc0058a3f0006 0x2600a8002800f) (w 0xc0058007143d 0xc0058a5b0042 0x8c001800b143e 0x22644eb88fc800f)))))) (q (q (q (q (q (w 0x43c53987bf087a 0x1cec1bb80250052 0x4e00589cb0aca 0x28ac21e80cf128d) (w 0x43c0a58a73080e 0x4c005837713c2 0xc0b0800b1396 0x3ae406b40138002)) (q (w 0x264c4a3847d0022 0x1c640058377021e 0x1e4c382800102c2 0xc2b2895f0006) (w 0x2c52d80070026 0x2c49440078006 0x287c01180070006 0x2842003c0030016))) (q (q (w 0x46001800b0002 0x28f408785eb01c1 0x2c52d800b120e 0xc2e180070006) (w 0x24001800b1252 0xa003c0030b7e 0x2ce42594009865e 0x251c03281451636)) (q (w 0x28fc030813d0c3a 0x183467b87a1058e 0xcbc4f085650852 0x5840058a1f147a) (w 0x400180070e12 0x2d6461c87bc8027 0x5e43df8a6d0592 0xe3c32c8899111a)))) (q (q (q (w 0x562b282350c3a 0xb0c4a383671395 0x10f45158b1d019e 0x196444c8179092e) (w 0xf740b783f50c26 0x12342b28015147e 0x8d40058a3713f2 0x287c51e860d065a)) (q (w 0xc0b080070016 0xc2df80130002 0x135c0198e1e8003 0x9b2009c131050a) (w 0x1a842a2854f0286 0x9c1c482930652 0x2e408a80c50bce 0xaec1e9801f07ea))) (q (q (w 0x251c21e88e318d2 0x52c4de84a90032 0x28dc4fc876b069a 0x56a00cc5650c3a) (w 0x7e3e68505053e 0x2a5443a88850751 0x3414447888d14ee 0x51411081191636)) (q (w 0x9ea010c61d0e62 0x8e15d8239089e 0x32ec2ef86cf14f9 0x22345158a950026) (w 0x8c47182331786 0x844a387cd003e 0xb1c2b280191396 0x28dc50f89e10c3a))))) (q (q (q (q (w 0x1c001800b13f2 0x439880110e8e 0x83c163872c8027 0x1c2400589e11936) (w 0x102009c0030026 0x2adc5ec40198262 0x7e20289791566 0x212c6e388ad007d)) (q (w 0x39fc4bb811117b2 0xd8c0b585048043 0x8c22f8a2a8047 0x1f3401088e3089e) (w 0x140400f89cb0586 0x28fc4a38d07104a 0xc00589f9146e 0x8d40008405000e))) (q (q (w 0x187c30d86150026 0x6200fc0110c3a 0x71c1b1823f089e 0x272c4a382c30f9a) (w 0x4e40a58145147e 0x28dc471802d002a 0x1c001800b13f2 0x76c0778d070022)) (q (w 0x4c2028235003e 0xc0058a1f0002 0x600185bf0012 0x1412001c5bf143d) (w 0xfe400e40078502 0xa7453f40098746 0x112425e8a3b0d72 0x19da008c5650c3a)))) (q (q (q (w 0x51c7178aeb0eb6 0x417381910512 0x136c06e8a3a8027 0x187c1cc83850526) (w 0x293c009894b02a2 0xd2c11785650022 0x24b404982e7056a 0x4153819106e2)) (q (w 0x21742e189d10796 0x80412f83c9061a 0xa240c882a70692 0x461f38001025a) (w 0x16ec008832f13cd 0x40bd80b3199a 0xe9c2a885048023 0xb042938d5f001e))) (q (q (w 0x1c94336893506ae 0x414681910512 0x1d43ab88028027 0x67200ac00103a6) (w 0xeba00cc2a30aa2 0x7fc0b88395076e 0x1a00ec001055e 0x1e2bf84d701be)) (q (w 0x28ea00fc5b91499 0x16e451d40218e4a 0xb0400a80068047 0x84011866d126a) (w 0x15fc22480eb1296 0x279c00e89d10322 0x16e400f81ab0aca 0x1064501401d8002)))))))) (q (q (w 0xf3c59980150096 0x8c336893506ae 0xa2400e8a4f0e42 0x16e40c8801f0afe) (w 0x6401140158002 0xd5412f81351406 0x108c146807505fe 0x16e40c8801f002a)) (w 0x562dc81ad0002 0x6c4e8844d1869 0x430e82351476 0x33))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,16711991392),(2,1139547059529457816),(3,8523427204579202424978),(4,62266616406588479379767441),(5,2040039),(6,16913473660),(7,5111771404078734232508134270992520),(8,15369183356),(9,1135034115060064449),(10,15369691260),(11,16711622708),(12,74961849996903252635426841),(13,127008962437172),(36,96768164659336),(45,855785096552194183),(47,136349240926345),(55,41210611584698743130950229599527813265),(58,103365100068916),(61,74959304431815865608011825),(62,7268863929193220677766),(73,139100905914420),(76,16711352344),(83,125906699345972),(89,12953264180),(94,557135586046667267725002342535),(99,15033171992),(118,6789185535630768283700),(123,1031448569280774196),(128,626464157218722868461999202452),(131,4685909887870237401113),(141,9002839860471919697972),(143,968361341596360756),(145,10000425012),(150,10268876852),(171,12819341489),(176,16711860310),(178,616558824106055749874933071924),(186,9408979014206778736845),(200,15369281588),(206,101166211170440),(207,74355911604322505151791268),(221,124826276785102180816461828),(233,12013690932),(236,2040036),(243,1008892088639037473),(250,1116978479695929377),(251,8486331036305200627876),(255,12416639028),(256,9002839868169239298100),(259,436896996973273119),(261,140202699579596),(263,141303955308608),(267,4612122903329531731993),(303,846777896022474804),(310,7674633752569565028492),(312,8449491592452016078900),(324,16443547700),(326,12953526324),(327,950360687451996212),(330,10537312308),(334,15503581351),(335,12282290311),(337,15503515783),(339,12416393268),(343,12282388532),(346,12550823988),(347,1148544913740849359),(351,101166882275492),(352,125909249589300),(365,11879702673),(370,139100905775156),(390,1022418281489924148),(400,77380587498732847335899188),(407,2039832),(416,828760198978150452),(426,1112492474402897972),(427,15504023685),(441,139100570230836),(442,1139536614974136372),(444,1062975421308510260),(445,125906430500916),(457,990907379897016372),(458,1031425482019733556),(459,8781690634858510205062),(473,6493974577307047788679),(475,1031425481684066356),(478,1130504672546816052),(479,1031427681110229044),(480,14832746653),(484,1112490274037334068),(496,2576138386119663353243921593606166),(497,1753174),(526,62870046294216368882516103),(535,138554371514557),(551,9799082121),(642,9798992004),(667,140202430685341),(680,1108012517093875847),(699,130857387475110),(738,1261025489527685125),(795,1148554259522642124),(814,136353804386401),(828,8449383495065305981060),(859,138554371571884),(991,3547417),(1015,3514649),(1016,4612122911576070422557),(1029,8117414157133750182035),(1040,1441249191900184608),(1102,136354475475031),(1151,69824827285535),(1178,129757876101284),(1193,864796144030818462),(1217,9408979015306290380975),(1237,9445881510652762874046),(1281,136349240836228),(1389,15033639008),(1399,125908712800453),(1430,140204712927420),(1434,38388006882169101574660118),(1525,1135012671898640540),(1537,292768062317445137),(1554,19647332181193240051105812),(1611,38387896201692564689485856),(1613,16712130686),(1652,16643702808),(1711,138554371571901),(1714,1914090322020401200),(1812,1116980129031184516),(1830,9408965512752537133215),(1844,135805055565988),(1850,76171071383307859187179668),(1860,1153058410315161784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2649691 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x24080844f0179 0xb94405807d03ae 0x26000824b0bfe 0x113c50186630839) (w 0x17fc0c880750642 0xe5a00ec0010496 0xb6c13686b90766 0xfd404983e1053a)) (q (w 0x244968679003a 0x6c4e883570322 0x92c33683750582 0x2d403d401d8002) (w 0x48c61286791406 0x64400e8105052a 0x92c336837506ae 0x27442248c0311ce))) (q (q (w 0x2200ec0010036 0x239c00e81f5052a 0x112447f8c031296 0x274416083750296) (w 0x289451d866d0036 0x285c008890d0032 0x260008a4d002a 0x6600a80110cb9)) (q (w 0x24c31b89831475 0x28942ff8b2d02ea 0x29340048a4f0032 0x2934002800113ce) (w 0x34002c0150022 0x1400880988013 0x24c18e819e801b 0xabc053839502ca)))) (q (q (q (w 0x400b81910e3a 0x1efc2e281ba8033 0x159432c8899111a 0x24a411589cb0296) (w 0x6450f801d8c3a 0x4400b837306f6 0x540b0800d0016 0x400480050b7e)) (q (w 0x400b8e88801b 0x28fc64d87930023 0x140058009001a 0x65c02f88e6800b) (w 0x325c09c8215046e 0x18743988449166a 0xfd44f38001054e 0x4b4153825f0236))) (q (q (w 0x40c880050512 0x2432004cce9121a 0x2600480c70b82 0x400480b31219) (w 0x24d4217867a8013 0x64400287470512 0xf041c9400d8002 0x14dc0768e4d15de)) (q (w 0x4b41de828f0792 0x91403740158002 0xcd41bc88e71c52 0x10e43f882f30602) (w 0x15944a58015125a 0xad44f38a4f040e 0xc3412f83e315b6 0x16ec2e082a70682))))) (q (q (q (q (w 0x2400287470322 0x243400080b3025a 0x74c09182008013 0x24d40068e74802b) (w 0x64400287470cda 0xb0200cc001052a 0x47c51d866d000e 0x11244a58217125a)) (q (w 0x28942b28005020e 0x26aa00fc0010012 0x82c35b800712a6 0xb04293807515de) (w 0x19b449a82b7001a 0x40c880050e8e 0x1ebc00f8a4f1476 0x141c08747091a))) (q (q (w 0x279c0098a3a800f 0x16dc0028747000e 0x5ec44e4007942e 0x52009c009000e) (w 0x1ae46b240158002 0x15dc3f68569066a 0x113c02e818911ce 0x3dc151804900da)) (q (w 0x149c35b807505ee 0x24d400682c10d46 0x143a38a3b0cda 0x1c004814b0322) (w 0x6451d40078002 0x1c10a81f50c02 0x1e009800902f6 0x149c1aa8551001d)))) (q (q (q (w 0x24d400682c101ee 0x5400287470cda 0x41448191051a 0x1e00389e71476) (w 0xafc0ce815700b5 0x1414000829f03fe 0x7fc0538015076e 0x415782890322)) (q (w 0x274400d8a3a8013 0x16e4003c001000e 0x13446af8676801b 0x1d1c1448271061a) (w 0x7da007c001000a 0x4e5f587f10656 0x1c005800d1421 0x561978006801b))) (q (q (w 0x159414a801311d9 0x143a380c7001e 0x6441df85c30016 0x1c24685bf002e) (w 0xa5400740138002 0x5c0c885c303ce 0x208200cc001000e 0x2fac3f781f7109e)) (q (w 0x3c0828295030a 0x2c00287470296 0x6400983f5001a 0x12340c883bf0b7e) (w 0x272c0008007002e 0x83a002c0070016 0x165c7348011003a 0x5c1df800f052a)))))) (q (w 0x14003800b0322 0xc000800d002a 0x600480070016 0x40ec40039462) (w 0x6 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h36 h44 h52 h56 h58 h59 h64 h106 h108 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u56 (R u52 (R u36 Z2653 36) 52) 56)
  have u50 := (R u56 (R u52 (R u36 Z2659 36) 52) 56)
  have u60 := (R u56 (R u52 (R u36 Z2664 36) 52) 56)
  have u20 := (R u56 (R u52 (R u36 Z2666 36) 52) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2649691 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z765,(R Z4097 u60 60),Z765,Z765⟩,Z1511,(R u106 Z2368 106)⟩,⟨⟨Z178,Z3733,Z178,Z178⟩,Z923,Z1600,Z2633⟩,⟨⟨(R u65 Z450 65),Z3930,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1111 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121)⟩,⟨⟨Z576,(R Z4012 u60 60),Z576,Z576⟩,Z1341,(R u121 (R u106 Z2096 106) 121),Z3251⟩⟩,⟨⟨⟨Z35,Z3524,Z35,Z35⟩,⟨Z784,Z4135,Z784,Z784⟩,Z1538,Z2390⟩,⟨⟨Z290,Z3826,Z290,Z290⟩,Z971,Z1635,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u106 Z492 106),Z3948,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1168 85),(R u101 Z1933 101),(R u121 Z3037 121)⟩,⟨⟨(R Z644 u5 5),(R (R Z4031 u20 20) u60 60),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1391,Z2188,Z3303⟩⟩,⟨⟨⟨Z87,Z3610,Z87,Z87⟩,⟨Z806,(R Z4156 u60 60),Z806,Z806⟩,Z1556,Z2424⟩,⟨⟨Z344,Z3880,Z344,Z344⟩,(R Z1038 u116 116),(R u37 (R u1 Z1677 1) 37),Z2849⟩,⟨⟨Z517,Z3971,Z517,Z517⟩,Z1222,(R u101 Z1985 101),(R u121 Z3143 121)⟩,⟨⟨Z689,Z4051,Z689,Z689⟩,Z1435,(R u108 (R u106 Z2262 106) 108),Z3327⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R u65 Z126 65),(R u65 Z126 65)⟩,Z829,Z1580,Z2469⟩,⟨⟨Z403,(R Z3910 u50 50),Z403,Z403⟩,(R u85 (R Z1075 u69 69) 85),(R Z1791 u51 51),(R u57 Z2928 57)⟩,⟨⟨Z545,Z3989,Z545,Z545⟩,(R u121 Z1280 121),(R u56 (R u36 Z2023 36) 56),Z3206⟩,⟨⟨Z745,(R Z4072 u51 51),Z745,Z745⟩,(R u85 Z1475 85),Z2332,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3475,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z771,Z4101,Z771,Z771⟩,Z1515,(R u106 Z2372 106)⟩,⟨⟨(R Z189 u100 100),Z3755,(R Z189 u100 100),(R Z189 u100 100)⟩,Z928,Z1604,(R Z2642 u116 116)⟩,⟨⟨Z462,Z3934,Z462,Z462⟩,(R u21 Z1130 21),(R u101 Z1894 101),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4016,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R Z1365 u28 28) u59 59),(R u121 Z2109 121),Z3259⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z789,Z4140,Z789,Z789⟩,Z1542,Z2395⟩,⟨⟨(R Z296 u69 69),Z3835,(R Z296 u69 69),(R Z296 u69 69)⟩,Z983,Z1647,Z2796⟩,⟨⟨(R u106 Z498 106),(R Z3954 u51 51),(R u106 Z498 106),(R u106 Z498 106)⟩,Z1180,(R u101 Z1938 101),(R u121 Z3041 121)⟩,⟨⟨Z650,Z4035,Z650,Z650⟩,Z1422,(R (R Z2195 u44 44) u59 59),(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z811,Z4160,Z811,Z811⟩,Z1560,Z2428⟩,⟨⟨Z363,Z3884,Z363,Z363⟩,(R u21 Z1044 21),(R u101 (R u65 Z1703 65) 101),(R Z2853 u120 120)⟩,⟨⟨Z521,Z3975,Z521,Z521⟩,(R Z1232 u120 120),(R u101 Z1995 101),Z3178⟩,⟨⟨Z697,(R Z4057 u50 50),Z697,Z697⟩,Z1440,Z2276,Z3337⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R u1 Z847 1) 21),Z1585,Z2485⟩,⟨⟨(R u1 Z408 1),Z3916,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1079 21),Z1811,(R u121 Z2932 121)⟩,⟨⟨Z554,Z3997,Z554,Z554⟩,(R (R Z1310 u28 28) u58 58),(R u56 (R u36 Z2030 36) 56),Z3210⟩,⟨⟨Z749,Z4077,Z749,Z749⟩,(R u85 Z1484 85),Z2344,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z775,(R Z4126 u51 51),Z775,Z775⟩,Z1519,Z2379⟩,⟨⟨(R Z270 u5 5),Z3760,(R Z270 u5 5),(R Z270 u5 5)⟩,Z934,Z1609,Z2646⟩,⟨⟨Z473,Z3939,Z473,Z473⟩,(R u21 Z1142 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2979 121)⟩,⟨⟨(R u108 Z601 108),(R Z4020 u20 20),(R u108 Z601 108),(R u108 Z601 108)⟩,Z1372,(R u106 Z2152 106),Z3263⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z794,(R (R Z4145 u50 50) u60 60),Z794,Z794⟩,Z1546,Z2406⟩,⟨⟨Z308,Z3868,Z308,Z308⟩,Z1018,Z1653,(R Z2800 u120 120)⟩,⟨⟨(R u106 Z503 106),Z3960,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u56 Z1197 56),Z1957,(R u57 Z3106 57)⟩,⟨⟨Z657,Z4041,Z657,Z657⟩,Z1427,(R u108 Z2205 108),Z3317⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3619,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z815,Z4167,Z815,Z815⟩,Z1566,Z2439⟩,⟨⟨Z379,Z3896,Z379,Z379⟩,(R u21 Z1053 21),(R u106 Z1755 106),(R u56 Z2862 56)⟩,⟨⟨Z531,(R Z3981 u20 20),Z531,Z531⟩,(R u57 Z1245 57),(R u101 Z1999 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z705,(R Z4062 u60 60),Z705,Z705⟩,Z1444,(R u37 Z2296 37),Z3380⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3680,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 (R u65 Z873 65) 85),Z1589,Z2577⟩,⟨⟨(R u65 Z434 65),Z3920,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1103 85),(R Z1815 u100 100),(R u121 Z2936 121)⟩,⟨⟨Z558,(R Z4001 u50 50),Z558,Z558⟩,Z1325,(R (R Z2058 u100 100) u120 120),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z755,Z4085,Z755,Z755⟩,(R u85 Z1493 85),(R Z2354 u42 42),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z780,Z4131,Z780,Z780⟩,Z1532,Z2386⟩,⟨⟨Z286,Z3764,Z286,Z286⟩,Z967,(R Z1630 u64 64),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z486,(R Z3943 u20 20),Z486,Z486⟩,(R u85 Z1158 85),(R u37 Z1910 37),(R u121 Z3026 121)⟩,⟨⟨Z618,(R (R Z4026 u20 20) u50 50),Z618,Z618⟩,Z1384,(R u108 (R u106 Z2159 106) 108),Z3296⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z798,(R Z4149 u51 51),Z798,Z798⟩,Z1550,Z2417⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,Z1027,Z1657,Z2806⟩,⟨⟨Z512,Z3964,Z512,Z512⟩,Z1214,(R u37 Z1962 37),(R u57 Z3118 57)⟩,⟨⟨Z678,(R Z4047 u60 60),Z678,Z678⟩,Z1431,(R u108 (R u106 Z2252 106) 108),Z3322⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R u65 Z116 65),(R u65 Z116 65)⟩,Z822,Z1572,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z396,Z3902,Z396,Z396⟩,(R u85 Z1065 85),(R Z1761 u100 100),(R u56 Z2869 56)⟩,⟨⟨Z539,Z3985,Z539,Z539⟩,(R u121 Z1268 121),(R u36 Z2016 36),Z3198⟩,⟨⟨Z721,Z4066,Z721,Z721⟩,(R u21 Z1452 21),(R u101 Z2317 101),Z3412⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3719,(R u36 Z159 36),(R u36 Z159 36)⟩,(R (R Z906 u20 20) u50 50),Z1596,(R Z2590 u116 116)⟩,⟨⟨(R u65 Z443 65),Z3924,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1107 85),(R u52 (R u36 Z1837 36) 52),(R u121 Z2940 121)⟩,⟨⟨Z564,Z4005,Z564,Z564⟩,Z1337,Z2064,Z3241⟩,⟨⟨Z760,(R Z4089 u51 51),Z760,Z760⟩,Z1503,(R u106 Z2362 106),Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z767,(R Z4098 u60 60),Z767,Z767⟩,Z1512,Z2369⟩,⟨⟨Z179,Z3742,Z179,Z179⟩,Z924,Z1601,Z2636⟩,⟨⟨Z455,Z3931,Z455,Z455⟩,(R u85 Z1112 85),(R u101 Z1889 101),(R u121 Z2945 121)⟩,⟨⟨(R Z587 u44 44),Z4013,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1358,(R u121 (R u106 Z2100 106) 121),Z3252⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z786,Z4136,Z786,Z786⟩,Z1539,Z2391⟩,⟨⟨Z291,Z3829,Z291,Z291⟩,Z972,Z1641,Z2753⟩,⟨⟨(R u106 Z495 106),Z3951,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u85 Z1169 85),(R u101 Z1934 101),(R u121 Z3038 121)⟩,⟨⟨Z645,(R Z4032 u20 20),Z645,Z645⟩,Z1392,(R (R Z2191 u44 44) u59 59),Z3306⟩⟩,⟨⟨⟨Z88,Z3612,Z88,Z88⟩,⟨Z807,(R Z4157 u60 60),Z807,Z807⟩,Z1557,Z2425⟩,⟨⟨Z346,Z3881,Z346,Z346⟩,(R Z1039 u116 116),(R u37 (R u1 Z1678 1) 37),Z2850⟩,⟨⟨Z518,Z3972,Z518,Z518⟩,Z1225,(R u101 Z1986 101),(R u121 Z3144 121)⟩,⟨⟨Z690,Z4052,Z690,Z690⟩,Z1437,(R u108 (R u106 Z2265 106) 108),Z3328⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R u65 Z127 65),(R u65 Z127 65)⟩,Z830,Z1582,(R u108 Z2478 108)⟩,⟨⟨Z404,(R Z3911 u51 51),Z404,Z404⟩,Z1076,Z1808,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z546,Z3990,Z546,Z546⟩,Z1282,(R u56 Z2025 56),Z3207⟩,⟨⟨Z746,Z4073,Z746,Z746⟩,(R u85 Z1478 85),Z2333,Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3488,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z772,Z4102,Z772,Z772⟩,Z1516,(R u106 Z2373 106)⟩,⟨⟨(R Z191 u100 100),Z3756,(R Z191 u100 100),(R Z191 u100 100)⟩,Z929,Z1605,(R Z2643 u116 116)⟩,⟨⟨Z465,Z3935,Z465,Z465⟩,(R u21 Z1131 21),(R u101 Z1895 101),(R u121 Z2976 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4017 u20 20),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1366 u28 28) u59 59),(R u108 (R u106 Z2144 106) 108),Z3260⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z790,(R (R Z4141 u50 50) u51 51),Z790,Z790⟩,Z1543,Z2399⟩,⟨⟨(R Z298 u69 69),Z3854,(R Z298 u69 69),(R Z298 u69 69)⟩,Z988,Z1648,Z2797⟩,⟨⟨(R u106 Z500 106),Z3955,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1182,(R u101 Z1939 101),(R u108 Z3097 108)⟩,⟨⟨Z651,Z4036,Z651,Z651⟩,Z1424,(R u108 Z2201 108),(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z812,Z4161,Z812,Z812⟩,Z1561,Z2429⟩,⟨⟨Z372,Z3885,Z372,Z372⟩,(R u21 Z1048 21),(R u101 (R u65 Z1704 65) 101),(R Z2855 u120 120)⟩,⟨⟨Z522,(R Z3978 u60 60),Z522,Z522⟩,Z1235,(R u101 Z1996 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z698,(R Z4058 u51 51),Z698,Z698⟩,Z1441,(R u37 Z2278 37),Z3339⟩⟩,⟨⟨⟨Z139,Z3668,Z139,Z139⟩,(R u21 (R u1 Z849 1) 21),Z1586,(R (R Z2511 u50 50) u51 51)⟩,⟨⟨(R u1 Z411 1),Z3917,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1082 21),(R Z1812 u100 100),(R u121 Z2933 121)⟩,⟨⟨Z555,Z3998,Z555,Z555⟩,(R (R Z1311 u28 28) u58 58),(R u56 Z2031 56),Z3211⟩,⟨⟨Z751,Z4078,Z751,Z751⟩,(R u85 Z1487 85),Z2345,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z776,Z4127,Z776,Z776⟩,Z1527,Z2382⟩,⟨⟨(R Z272 u5 5),Z3761,(R Z272 u5 5),(R Z272 u5 5)⟩,Z936,Z1614,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z476,Z3940,Z476,Z476⟩,(R u21 Z1144 21),Z1905,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u108 Z606 108),(R Z4021 u20 20),(R u108 Z606 108),(R u108 Z606 108)⟩,Z1373,(R u108 (R u106 Z2154 106) 108),Z3291⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z795,(R Z4146 u50 50),Z795,Z795⟩,Z1547,Z2411⟩,⟨⟨(R Z323 u5 5),Z3873,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1020,Z1654,(R Z2801 u120 120)⟩,⟨⟨(R u106 Z504 106),Z3961,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u56 Z1198 56),Z1958,(R u57 Z3111 57)⟩,⟨⟨(R Z669 u69 69),(R Z4042 u50 50),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1428,Z2214,Z3318⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,(R u1 Z103 1),(R u1 Z103 1)⟩,Z817,Z1569,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z383,Z3897,Z383,Z383⟩,(R u21 (R Z1059 u5 5) 21),(R u106 Z1756 106),(R u56 Z2863 56)⟩,⟨⟨Z532,(R Z3982 u20 20),Z532,Z532⟩,(R u57 Z1248 57),(R u101 Z2000 101),Z3186⟩,⟨⟨Z718,Z4063,Z718,Z718⟩,Z1446,Z2299,Z3390⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3684,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 (R u65 Z875 65) 85),Z1591,Z2586⟩,⟨⟨(R u65 Z437 65),Z3921,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1104 85),(R u36 Z1822 36),(R u121 Z2937 121)⟩,⟨⟨Z560,(R Z4002 u50 50),Z560,Z560⟩,Z1328,(R (R Z2060 u100 100) u120 120),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z756,Z4086,Z756,Z756⟩,Z1496,(R u106 Z2356 106),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z781,Z4132,Z781,Z781⟩,Z1533,Z2387⟩,⟨⟨Z287,Z3769,Z287,Z287⟩,Z968,(R (R Z1631 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z488,Z3944,Z488,Z488⟩,(R u85 Z1159 85),(R u37 Z1913 37),(R u121 Z3027 121)⟩,⟨⟨(R Z639 u5 5),(R (R Z4027 u20 20) u51 51),(R Z639 u5 5),(R Z639 u5 5)⟩,Z1388,(R u106 Z2168 106),Z3297⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z801,(R (R Z4151 u51 51) u60 60),Z801,Z801⟩,Z1552,Z2418⟩,⟨⟨Z335,Z3877,Z335,Z335⟩,Z1029,Z1658,(R u56 Z2814 56)⟩,⟨⟨Z513,Z3965,Z513,Z513⟩,Z1216,(R u37 Z1971 37),(R u121 Z3132 121)⟩,⟨⟨Z681,Z4048,Z681,Z681⟩,Z1432,(R u108 (R u106 Z2253 106) 108),Z3323⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,(R u65 Z117 65),(R u65 Z117 65)⟩,Z823,Z1574,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z400,Z3903,Z400,Z400⟩,(R u85 Z1066 85),Z1765,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z541,Z3986,Z541,Z541⟩,(R u121 Z1271 121),(R u56 (R u36 Z2017 36) 56),Z3199⟩,⟨⟨Z722,Z4069,Z722,Z722⟩,(R u21 Z1461 21),(R u101 Z2322 101),Z3415⟩⟩,⟨⟨⟨Z172,Z3721,Z172,Z172⟩,Z920,Z1597,(R Z2591 u116 116)⟩,⟨⟨(R u65 Z446 65),Z3925,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1108 85),(R (R u36 Z1840 36) u44 44),(R u121 Z2941 121)⟩,⟨⟨Z565,Z4006,Z565,Z565⟩,Z1338,(R u57 Z2076 57),Z3242⟩,⟨⟨Z761,(R Z4090 u51 51),Z761,Z761⟩,Z1504,Z2365,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3467,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z768,Z4099,Z768,Z768⟩,Z1513,Z2370⟩,⟨⟨Z181,Z3746,Z181,Z181⟩,Z925,Z1602,Z2639⟩,⟨⟨Z459,(R Z3932 u50 50),Z459,Z459⟩,Z1128,(R u101 Z1890 101),(R u121 Z2973 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4014,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z1363 u28 28) u59 59),(R u121 Z2102 121),Z3257⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z787,(R Z4138 u60 60),Z787,Z787⟩,Z1540,Z2392⟩,⟨⟨Z292,Z3830,Z292,Z292⟩,Z980,Z1642,(R u56 Z2767 56)⟩,⟨⟨Z496,Z3952,Z496,Z496⟩,(R u85 Z1170 85),(R u101 Z1935 101),(R u121 Z3039 121)⟩,⟨⟨Z647,(R Z4033 u20 20),Z647,Z647⟩,Z1393,(R (R Z2193 u44 44) u59 59),Z3309⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z808,Z4158,Z808,Z808⟩,Z1558,Z2426⟩,⟨⟨(R Z349 u69 69),Z3882,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1040 u116 116),(R u101 (R u65 Z1692 65) 101),Z2851⟩,⟨⟨Z519,(R Z3973 u50 50),Z519,Z519⟩,(R Z1230 u120 120),(R u101 Z1987 101),Z3155⟩,⟨⟨Z692,Z4055,Z692,Z692⟩,Z1438,(R u108 Z2268 108),Z3331⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3663,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R u1 Z836 1) 21),Z1583,(R u108 Z2479 108)⟩,⟨⟨Z405,Z3912,Z405,Z405⟩,(R u21 Z1077 21),Z1809,(R u121 Z2930 121)⟩,⟨⟨Z550,Z3991,Z550,Z550⟩,Z1288,(R u56 (R u36 Z2028 36) 56),Z3208⟩,⟨⟨Z747,Z4074,Z747,Z747⟩,(R u85 Z1481 85),Z2339,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z773,Z4124,Z773,Z773⟩,Z1517,(R u106 Z2374 106)⟩,⟨⟨Z259,Z3758,Z259,Z259⟩,Z930,Z1606,(R Z2644 u116 116)⟩,⟨⟨Z470,(R Z3937 u60 60),Z470,Z470⟩,(R u21 Z1140 21),(R u101 Z1896 101),(R u121 Z2977 121)⟩,⟨⟨(R u108 Z598 108),(R Z4018 u20 20),(R u108 Z598 108),(R u108 Z598 108)⟩,(R Z1367 u59 59),(R u108 (R u106 Z2145 106) 108),Z3261⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z792,(R Z4142 u50 50),Z792,Z792⟩,Z1544,Z2400⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,Z1016,Z1650,Z2798⟩,⟨⟨(R u106 Z501 106),(R Z3958 u60 60),(R u106 Z501 106),(R u106 Z501 106)⟩,(R u56 Z1191 56),(R u101 Z1940 101),(R Z3100 u116 116)⟩,⟨⟨Z654,Z4037,Z654,Z654⟩,Z1425,(R u108 Z2203 108),(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3617,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z813,(R Z4165 u60 60),Z813,Z813⟩,Z1562,Z2430⟩,⟨⟨Z375,Z3886,Z375,Z375⟩,(R u21 Z1049 21),Z1712,(R Z2856 u120 120)⟩,⟨⟨Z528,Z3979,Z528,Z528⟩,(R u57 Z1239 57),(R u101 Z1997 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z700,Z4059,Z700,Z700⟩,Z1442,(R u37 Z2281 37),Z3341⟩⟩,⟨⟨⟨Z141,Z3670,Z141,Z141⟩,(R u85 (R u65 Z862 65) 85),Z1587,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z417 1),Z3918,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1083 21),(R Z1813 u100 100),(R u121 Z2934 121)⟩,⟨⟨Z556,Z3999,Z556,Z556⟩,(R (R Z1312 u28 28) u58 58),Z2046,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z752,Z4083,Z752,Z752⟩,(R u85 Z1488 85),Z2349,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z777,Z4128,Z777,Z777⟩,Z1529,Z2383⟩,⟨⟨Z284,Z3762,Z284,Z284⟩,Z953,(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z481 u42 42),Z3941,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1156 85),(R u37 Z1907 37),(R u121 Z2981 121)⟩,⟨⟨(R u108 Z607 108),(R Z4024 u20 20),(R u108 Z607 108),(R u108 Z607 108)⟩,Z1375,(R u108 (R u106 Z2156 106) 108),Z3293⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z796,(R Z4147 u50 50),Z796,Z796⟩,Z1548,Z2412⟩,⟨⟨Z331,Z3874,Z331,Z331⟩,Z1023,Z1655,(R Z2802 u120 120)⟩,⟨⟨(R u106 Z505 106),Z3962,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u56 Z1202 56),(R u37 Z1959 37),(R u57 Z3112 57)⟩,⟨⟨(R Z670 u69 69),(R Z4043 u51 51),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1429,Z2222,Z3319⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R u1 Z104 1),(R u1 Z104 1)⟩,Z818,Z1570,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z389,(R Z3900 u20 20),Z389,Z389⟩,(R u85 Z1060 85),Z1757,(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨Z533,Z3983,Z533,Z533⟩,(R u57 Z1251 57),Z2009,Z3187⟩,⟨⟨Z719,Z4064,Z719,Z719⟩,Z1447,(R u101 Z2304 101),Z3395⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3716,(R u36 Z154 36),(R u36 Z154 36)⟩,Z883,Z1592,(R Z2588 u116 116)⟩,⟨⟨(R u65 Z440 65),(R Z3922 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1105 85),(R u52 (R u36 Z1828 36) 52),(R u121 Z2938 121)⟩,⟨⟨Z562,(R Z4003 u51 51),Z562,Z562⟩,Z1335,(R (R Z2062 u100 100) u120 120),Z3239⟩,⟨⟨Z757,(R Z4087 u50 50),Z757,Z757⟩,Z1500,Z2359,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z782,(R Z4133 u50 50),Z782,Z782⟩,Z1536,Z2388⟩,⟨⟨Z288,Z3823,Z288,Z288⟩,Z969,(R (R Z1632 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u106 Z489 106),Z3945,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1166 85),Z1931,(R u121 Z3029 121)⟩,⟨⟨(R Z640 u5 5),(R Z4028 u20 20),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1389,Z2170,Z3300⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3608,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z804,(R Z4152 u51 51),Z804,Z804⟩,Z1553,Z2420⟩,⟨⟨Z336,Z3878,Z336,Z336⟩,Z1036,(R u37 (R u1 Z1666 1) 37),(R u56 Z2815 56)⟩,⟨⟨Z515,Z3966,Z515,Z515⟩,Z1219,(R u37 Z1974 37),(R u121 Z3137 121)⟩,⟨⟨Z684,Z4049,Z684,Z684⟩,Z1433,(R u108 Z2255 108),Z3325⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3653,(R u65 Z118 65),(R u65 Z118 65)⟩,Z825,Z1577,(R u108 Z2467 108)⟩,⟨⟨Z401,Z3908,Z401,Z401⟩,(R u85 Z1068 85),(R u36 Z1770 36),(R u57 Z2924 57)⟩,⟨⟨Z543,Z3987,Z543,Z543⟩,(R u121 Z1274 121),(R u56 Z2019 56),Z3204⟩,⟨⟨Z723,Z4070,Z723,Z723⟩,(R u21 Z1467 21),Z2325,Z3417⟩⟩,⟨⟨⟨Z173,Z3722,Z173,Z173⟩,Z921,Z1598,Z2592⟩,⟨⟨(R u65 Z447 65),Z3926,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1109 85),(R u37 Z1873 37),(R u121 Z2942 121)⟩,⟨⟨Z566,Z4008,Z566,Z566⟩,Z1339,(R u57 Z2080 57),Z3245⟩,⟨⟨Z762,Z4091,Z762,Z762⟩,Z1506,(R u106 Z2366 106),Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3472,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z770,Z4100,Z770,Z770⟩,Z1514,Z2371⟩,⟨⟨Z184,Z3752,Z184,Z184⟩,Z927,Z1603,(R Z2641 u116 116)⟩,⟨⟨Z460,(R Z3933 u51 51),Z460,Z460⟩,Z1129,(R u101 Z1891 101),(R u121 Z2974 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4015,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1364 u28 28) u59 59),(R u121 Z2106 121),Z3258⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z788,Z4139,Z788,Z788⟩,Z1541,Z2394⟩,⟨⟨Z293,Z3832,Z293,Z293⟩,Z982,Z1646,(R u56 Z2768 56)⟩,⟨⟨Z497,(R Z3953 u50 50),Z497,Z497⟩,(R u85 Z1171 85),(R u101 Z1937 101),(R u121 Z3040 121)⟩,⟨⟨Z648,Z4034,Z648,Z648⟩,Z1421,(R (R Z2194 u44 44) u59 59),(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z809,Z4159,Z809,Z809⟩,Z1559,Z2427⟩,⟨⟨(R Z352 u69 69),Z3883,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1041 u116 116),(R u101 (R u65 Z1698 65) 101),Z2852⟩,⟨⟨Z520,(R Z3974 u51 51),Z520,Z520⟩,(R Z1231 u120 120),(R u101 Z1988 101),Z3158⟩,⟨⟨Z694,Z4056,Z694,Z694⟩,Z1439,(R u108 (R Z2274 u100 100) 108),Z3333⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 (R u1 Z842 1) 21),Z1584,(R u108 Z2480 108)⟩,⟨⟨Z406,(R Z3915 u60 60),Z406,Z406⟩,(R u21 Z1078 21),Z1810,(R u121 Z2931 121)⟩,⟨⟨Z551,Z3992,Z551,Z551⟩,Z1293,(R u36 Z2029 36),Z3209⟩,⟨⟨Z748,(R Z4076 u60 60),Z748,Z748⟩,(R u85 Z1482 85),Z2343,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z774,(R Z4125 u50 50),Z774,Z774⟩,Z1518,Z2375⟩,⟨⟨(R Z268 u5 5),Z3759,(R Z268 u5 5),(R Z268 u5 5)⟩,Z932,Z1608,(R Z2645 u116 116)⟩,⟨⟨Z471,Z3938,Z471,Z471⟩,(R u21 Z1141 21),(R u101 Z1898 101),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u108 Z600 108),(R Z4019 u20 20),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1369,(R u108 (R u106 Z2147 106) 108),Z3262⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3570,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z793,(R Z4143 u50 50),Z793,Z793⟩,Z1545,Z2401⟩,⟨⟨Z305,Z3866,Z305,Z305⟩,Z1017,Z1652,Z2799⟩,⟨⟨Z502,Z3959,Z502,Z502⟩,(R u56 Z1192 56),(R u101 Z1941 101),Z3105⟩,⟨⟨Z656,Z4040,Z656,Z656⟩,Z1426,(R u108 Z2204 108),(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z814,(R Z4166 u60 60),Z814,Z814⟩,Z1563,Z2435⟩,⟨⟨Z378,Z3895,Z378,Z378⟩,(R u21 Z1052 21),(R (R Z1737 u42 42) u50 50),(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨Z530,Z3980,Z530,Z530⟩,(R u57 Z1242 57),(R u101 Z1998 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z701,Z4060,Z701,Z701⟩,Z1443,(R u37 Z2285 37),Z3378⟩⟩,⟨⟨⟨Z146,Z3675,Z146,Z146⟩,(R u85 (R u65 Z868 65) 85),Z1588,Z2537⟩,⟨⟨Z429,Z3919,Z429,Z429⟩,Z1102,(R Z1814 u100 100),(R u121 Z2935 121)⟩,⟨⟨Z557,Z4000,Z557,Z557⟩,(R (R Z1314 u28 28) u58 58),Z2052,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z753,Z4084,Z753,Z753⟩,(R u85 Z1490 85),(R Z2351 u42 42),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z778,(R Z4130 u60 60),Z778,Z778⟩,Z1530,Z2385⟩,⟨⟨Z285,Z3763,Z285,Z285⟩,(R (R Z959 u20 20) u51 51),(R (R Z1629 u28 28) u64 64),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z484 u42 42),Z3942,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1157 85),(R u37 Z1908 37),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z612,(R Z4025 u20 20),Z612,Z612⟩,Z1378,(R u108 (R u106 Z2158 106) 108),Z3294⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z797,(R Z4148 u51 51),Z797,Z797⟩,Z1549,Z2416⟩,⟨⟨Z333,Z3875,Z333,Z333⟩,Z1026,Z1656,(R Z2803 u120 120)⟩,⟨⟨Z506,(R Z3963 u20 20),Z506,Z506⟩,Z1213,(R u37 Z1961 37),(R u57 Z3117 57)⟩,⟨⟨Z671,Z4044,Z671,Z671⟩,Z1430,(R u108 (R u106 Z2250 106) 108),Z3321⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R u65 Z115 65),(R u65 Z115 65)⟩,Z819,Z1571,(R Z2459 u64 64)⟩,⟨⟨Z391,Z3901,Z391,Z391⟩,(R u85 Z1062 85),(R u106 Z1758 106),(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨Z538,Z3984,Z538,Z538⟩,(R u121 Z1265 121),Z2011,Z3193⟩,⟨⟨Z720,Z4065,Z720,Z720⟩,(R u21 Z1449 21),(R u101 Z2316 101),Z3408⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3718,(R u36 Z156 36),(R u36 Z156 36)⟩,Z900,Z1595,(R Z2589 u116 116)⟩,⟨⟨(R u65 Z441 65),Z3923,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1106 85),(R u52 (R u36 Z1834 36) 52),(R u121 Z2939 121)⟩,⟨⟨Z563,(R Z4004 u51 51),Z563,Z563⟩,Z1336,(R (R Z2063 u100 100) u120 120),Z3240⟩,⟨⟨Z759,(R Z4088 u50 50),Z759,Z759⟩,Z1501,(R u106 Z2361 106),Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3522,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z783,(R Z4134 u51 51),Z783,Z783⟩,Z1537,Z2389⟩,⟨⟨Z289,Z3825,Z289,Z289⟩,Z970,Z1634,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z491,Z3946,Z491,Z491⟩,(R u85 Z1167 85),(R u101 Z1932 101),(R u121 Z3036 121)⟩,⟨⟨(R Z643 u5 5),(R Z4029 u20 20),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1390,Z2183,Z3302⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3609,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z805,(R Z4153 u51 51),Z805,Z805⟩,Z1554,Z2421⟩,⟨⟨Z343,Z3879,Z343,Z343⟩,(R Z1037 u116 116),(R u37 (R u1 Z1672 1) 37),(R Z2832 u51 51)⟩,⟨⟨Z516,Z3967,Z516,Z516⟩,Z1220,Z1983,(R u121 Z3138 121)⟩,⟨⟨Z687,Z4050,Z687,Z687⟩,Z1434,(R u108 (R u106 Z2261 106) 108),Z3326⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,(R u65 Z125 65),(R u65 Z125 65)⟩,Z826,Z1579,(R u108 Z2468 108)⟩,⟨⟨Z402,Z3909,Z402,Z402⟩,(R u85 Z1069 85),(R u36 Z1774 36),(R u57 Z2925 57)⟩,⟨⟨Z544,Z3988,Z544,Z544⟩,(R u121 Z1277 121),(R u36 Z2022 36),Z3205⟩,⟨⟨Z724,(R Z4071 u50 50),Z724,Z724⟩,Z1470,Z2329,Z3418⟩⟩,⟨⟨⟨Z175,Z3724,Z175,Z175⟩,Z922,Z1599,(R Z2593 u116 116)⟩,⟨⟨(R u65 Z449 65),Z3927,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1110 85),(R u37 Z1875 37),(R u121 Z2943 121)⟩,⟨⟨Z567,(R Z4011 u60 60),Z567,Z567⟩,Z1340,(R u121 (R u106 Z2093 106) 121),Z3246⟩,⟨⟨Z763,Z4092,Z763,Z763⟩,Z1507,(R u106 Z2367 106),Z3458⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
