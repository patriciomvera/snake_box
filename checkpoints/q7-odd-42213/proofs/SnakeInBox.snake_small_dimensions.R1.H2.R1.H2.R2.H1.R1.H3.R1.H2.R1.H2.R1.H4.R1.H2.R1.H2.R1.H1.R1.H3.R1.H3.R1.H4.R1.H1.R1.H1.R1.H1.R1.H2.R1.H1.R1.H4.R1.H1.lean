import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2544196 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1499191) (lf 136905372803303) (lf 138550679928886)) (node (lf 96217938911367) (lf 56630687883271) (lf 1859795) (lf 96217938911367)) (node (lf 720660063086346376) (lf 1712209) (lf 3383707) (lf 720660063086346376)) (node (lf 101716168335525) (lf 69825498701903) (lf 3359103) (lf 101716168335525))) (node (node (lf 11074183301) (lf 136901614297269) (lf 68727060930605) (lf 136353804124246)) (node (lf 29139004497941) (lf 1646665) (lf 16980598971) (lf 29139004497941)) (node (lf 8191075032088930599054) (lf 132506252353737) (lf 3178801) (lf 8191075032088930599054)) (node (lf 11879686309) (lf 8265145767599913156766) (lf 100065759117336) (lf 11879686309))) (node (node (lf 40133852209159) (lf 139100906021045) (lf 140203907735783) (lf 40133852209159)) (node (lf 30238650343447) (lf 181425459019852) (lf 210015244501054) (lf 30238650343447)) (node (lf 88521357598865) (lf 188022797295638) (lf 3244363) (lf 88521357598865)) (node (lf 16040452263) (lf 127558517031076) (lf 136349911810076) (lf 16040452263))) (node (node (lf 92918464454789) (lf 860289795624386718) (lf 13577312605488510992432) (lf 92918464454789)) (node (lf 118209782161559) (lf 1679501) (lf 141304224751857) (lf 118209782161559)) (node (lf 10846928735012546469894) (lf 2072795) (lf 3424615) (lf 10846928735012546469894)) (node (lf 12148170899) (lf 1071983720075411622) (lf 126455112319016) (lf 12148170899)))) (node (node (node (lf 9798992004) (lf 170427993604118) (lf 136904835915945) (lf 1835104)) (node (lf 7674566190327676371080) (lf 127007486189767) (lf 1024121) (lf 7674566190327676371080)) (node (lf 828750302635262088) (lf 62128917192781) (lf 3473689) (lf 828750302635262088)) (node (lf 8560081976655523119240) (lf 69825364418591) (lf 83572547584016) (lf 8560081976655523119240))) (node (node (lf 4764803079) (lf 101716973658265) (lf 16175177901) (lf 136354475212896)) (node (lf 10537312403) (lf 12101424440460528091144) (lf 1144052860663316666) (lf 10537312403)) (node (lf 1318945) (lf 8855446076609772716176) (lf 3473719) (lf 1318945)) (node (lf 11611185293) (lf 1585320401457250336) (lf 126454038577176) (lf 11611185293))) (node (node (lf 40134925950981) (lf 1135011022429847708) (lf 140203907735727) (lf 40134925950981)) (node (lf 47832447000599) (lf 14631420108) (lf 140204578824415) (lf 47832447000599)) (node (lf 99517413531813) (lf 122609976631495) (lf 3359063) (lf 99517413531813)) (node (lf 62125695688745) (lf 1612349146718330950) (lf 100066161770526) (lf 62125695688745))) (node (node (lf 110512261111941) (lf 178125984538628) (lf 132507192107217) (lf 110512261111941)) (node (lf 100615985488007) (lf 5302181903) (lf 1157564758855909600) (lf 100615985488007)) (node (lf 127005875314855) (lf 1843357) (lf 3342703) (lf 127005875314855)) (node (lf 837769598330101906) (lf 62129454243881) (lf 100067638165556) (lf 837769598330101906)))) (node (node (node (lf 2483200005) (lf 101717107859607) (lf 16175145129) (lf 2064508)) (node (lf 10134659219) (lf 127007083520135) (lf 25233924200) (lf 10134659219)) (node (lf 981886983818403986) (lf 62128917192721) (lf 3309863) (lf 981886983818403986)) (node (lf 385069) (lf 140202699612375) (lf 1179664) (lf 385069))) (node (node (lf 13355786375) (lf 833265998702641304) (lf 15906480301) (lf 136354877866086)) (node (lf 10268876933) (lf 114912455614661) (lf 139105067180221) (lf 10268876933)) (node (lf 53328528793625) (lf 14698602707) (lf 3342663) (lf 53328528793625)) (node (lf 15906218125) (lf 193520556703776) (lf 139648178307096) (lf 15906218125))) (node (node (lf 40134926082057) (lf 69823216672799) (lf 140203773255855) (lf 40134926082057)) (node (lf 87421443301523) (lf 7315497029) (lf 1153061709118423230) (lf 87421443301523)) (node (lf 11342749829) (lf 122060220711062) (lf 3318163) (lf 11342749829)) (node (lf 132503030849705) (lf 131407277777095) (lf 126454441230366) (lf 132503030849705))) (node (node (lf 110512261243017) (lf 13490495621) (lf 9445818464107210014928) (lf 110512261243017)) (node (lf 6715326495144419672198) (lf 16040730831) (lf 3195139) (lf 6715326495144419672198)) (node (lf 127005875298439) (lf 16980222109) (lf 3482023) (lf 127005875298439)) (node (lf 103915996995749) (lf 66528037642313) (lf 138550545711156) (lf 103915996995749)))) (node (node (node (lf 11074084997) (lf 855785096552431766) (lf 136905372803273) (lf 131954818023496)) (node (lf 7748434236364146507923) (lf 127008023044231) (lf 16712007864) (lf 7748434236364146507923)) (node (lf 12684861581) (lf 132505178595473) (lf 3506473) (lf 12684861581)) (node (lf 1532079) (lf 122609976598687) (lf 138548129792016) (lf 1532079))) (node (node (lf 13356032135) (lf 12819325083) (lf 69826572574799) (lf 139654083887216)) (node (lf 6641530511650192507012) (lf 8560226109437932765320) (lf 1153060609606910140) (lf 6641530511650192507012)) (node (lf 53328528777233) (lf 1613973) (lf 3490121) (lf 53328528777233)) (node (lf 11879702695) (lf 15637979301) (lf 109961632350236) (lf 11879702695))) (node (node (lf 92919001325703) (lf 105015642808479) (lf 1144045712428351662) (lf 92919001325703)) (node (lf 100615985504407) (lf 14027432077) (lf 141304359002353) (lf 100615985504407)) (node (lf 810742502202318980) (lf 1794203) (lf 3490145) (lf 810742502202318980)) (node (lf 132503030833297) (lf 1071984270166999238) (lf 100066832859176) (lf 132503030833297))) (node (node (lf 918828892453707908) (lf 1630279) (lf 9445818464106941382832) (lf 918828892453707908)) (node (lf 1261025489527685140) (lf 13893165199) (lf 3326211) (lf 1261025489527685140)) (node (lf 26940786663433) (lf 69825498701915) (lf 3506553) (lf 26940786663433)) (node (lf 846777897163571348) (lf 16175145191) (lf 123157516910646) (lf 846777897163571348))))) (node (node (node (node (lf 1106053) (lf 34638307581975) (lf 132506789404873) (lf 139650191573046)) (node (lf 113810124955783) (lf 12027736546106405347334) (lf 1859763) (lf 113810124955783)) (node (lf 828750302635278484) (lf 53331750412361) (lf 3211529) (lf 828750302635278484)) (node (lf 97318121808009) (lf 69825498701855) (lf 3383707) (lf 97318121808009))) (node (node (lf 13221798021) (lf 101717107875993) (lf 1639378441399271468) (lf 138552827412566)) (node (lf 99516071190675) (lf 44535120453641) (lf 17114816731) (lf 99516071190675)) (node (lf 8191210140627843104918) (lf 132505178546321) (lf 3309873) (lf 8191210140627843104918)) (node (lf 12685025453) (lf 1843297) (lf 1245208) (lf 12685025453))) (node (node (lf 40134925950983) (lf 139100905971885) (lf 132507192058063) (lf 40134925950983)) (node (lf 47830836387863) (lf 1695949) (lf 1720444884026638398) (lf 47830836387863)) (node (lf 1008894837687255184) (lf 188022327394326) (lf 3293515) (lf 1008894837687255184)) (node (lf 16040583343) (lf 129757540286628) (lf 138548935098396) (lf 16040583343))) (node (node (lf 110510650499205) (lf 1144019321196298414) (lf 13577312605488242360368) (lf 110510650499205)) (node (lf 100615985488019) (lf 5436465223) (lf 141304224751841) (lf 100615985488019)) (node (lf 100617059377319) (lf 1794205) (lf 3457383) (lf 100617059377319)) (node (lf 12550856883) (lf 1908841) (lf 131952670539816) (lf 12550856883)))) (node (node (node (lf 1409359877) (lf 1396149973036613654) (lf 128108608430249) (lf 1884262)) (node (lf 7674638256168252850316) (lf 113812943986823) (lf 991285) (lf 7674638256168252850316)) (node (lf 87421711769747) (lf 53331750395921) (lf 3490073) (lf 87421711769747)) (node (lf 8560118005452542083208) (lf 123710025195735) (lf 85771570872336) (lf 8560118005452542083208))) (node (node (lf 9597689991) (lf 136901614280873) (lf 139104396091565) (lf 138553498501216)) (node (lf 12147925139) (lf 12101532526851584983048) (lf 2072701) (lf 12147925139)) (node (lf 18144022470673) (lf 1761491) (lf 3506487) (lf 18144022470673)) (node (lf 15906218149) (lf 193520556818464) (lf 131951596797976) (lf 15906218149))) (node (node (lf 22541666230281) (lf 1564735) (lf 140203773452495) (lf 22541666230281)) (node (lf 47832446984211) (lf 1679437) (lf 140204578824383) (lf 47832446984211)) (node (lf 11611218085) (lf 122060220809414) (lf 3424599) (lf 11611218085)) (node (lf 62125695639569) (lf 1612349146718330918) (lf 1294366) (lf 62125695639569))) (node (node (lf 92919001391241) (lf 13758963909) (lf 141303419363537) (lf 92919001391241)) (node (lf 118208171532423) (lf 100949364644900102929432590) (lf 1157563659344281824) (lf 118208171532423)) (node (lf 127004935774343) (lf 2072781) (lf 3375473) (lf 127004935774343)) (node (lf 1482805) (lf 66527500755017) (lf 1474612) (lf 1482805)))) (node (node (node (lf 4630814725) (lf 855785096552530086) (lf 16712016073) (lf 2080894)) (node (lf 14161191059) (lf 127008023109831) (lf 17181909224) (lf 14161191059)) (node (lf 1286173) (lf 123709085573321) (lf 3375401) (lf 1286173)) (node (lf 163831125229612) (lf 122610245099679) (lf 123154966773776) (lf 163831125229612))) (node (node (lf 13355835527) (lf 1116994424628740264) (lf 1135039063399170220) (lf 138553901154406)) (node (lf 12147957909) (lf 114912455614601) (lf 17249050861) (lf 12147957909)) (node (lf 53328528793617) (lf 14430134419) (lf 3375433) (lf 53328528793617)) (node (lf 4228259887) (lf 17248821409) (lf 86871887822876) (lf 4228259887))) (node (node (lf 79791760605864921497911300) (lf 105015911309471) (lf 1144046262788341966) (lf 79791760605864921497911300)) (node (lf 100615582834835) (lf 14027432133) (lf 1153061708313116862) (lf 100615582834835)) (node (lf 12148121765) (lf 999917328870719638) (lf 3375457) (lf 12148121765)) (node (lf 132503030849681) (lf 128108608413863) (lf 131951999451166) (lf 132503030849681))) (node (node (lf 6198790635083801870468) (lf 13490495621) (lf 9445818464107210014896) (lf 6198790635083801870468)) (node (lf 7895918115861830975622) (lf 14027448463) (lf 3227907) (lf 7895918115861830975622)) (node (lf 819750800968704134) (lf 1135030266031079580) (lf 3375481) (lf 819750800968704134)) (node (lf 103916265447589) (lf 66528037642281) (lf 139650057355316) (lf 103916265447589)))) (node (node (node (lf 13221568645) (lf 855784546461073558) (lf 136905372803241) (lf 138551887888456)) (node (lf 1220629) (lf 963883583378350214) (lf 140754200363192) (lf 1220629)) (node (lf 105014166282391) (lf 123709085556937) (lf 3522857) (lf 105014166282391)) (node (lf 12483674284) (lf 140202699579551) (lf 139647641436176) (lf 12483674284))) (node (node (lf 7305658333200028598407) (lf 16845889723) (lf 69826572574767) (lf 138555109113976)) (node (lf 1237015) (lf 1044945627757707400) (lf 2089087) (lf 1237015)) (node (lf 53328528744465) (lf 14094467220) (lf 3539273) (lf 53328528744465)) (node (lf 12819243183) (lf 15906414757) (lf 123155772080156) (lf 12819243183))) (node (node (lf 110511187370119) (lf 140200551833775) (lf 1974385) (lf 110511187370119)) (node (lf 118208171548823) (lf 1679557) (lf 141304359002337) (lf 118208171548823)) (node (lf 1368103) (lf 14967070875) (lf 3514795) (lf 1368103)) (node (lf 132503030800529) (lf 1071984270166999206) (lf 1376296) (lf 132503030800529))) (node (node (lf 87420906365063) (lf 47834058006599) (lf 2056419) (lf 87420906365063)) (node (lf 1261021641035644936) (lf 16040845519) (lf 3350935) (lf 1261021641035644936)) (node (lf 10920940892388331929636) (lf 53332690001999) (lf 3539321) (lf 10920940892388331929636)) (node (lf 828761849185206420) (lf 16712016103) (lf 126456051843126) (lf 828761849185206420))))) (node (node (node (node (lf 1204357) (lf 170428463505446) (lf 132506789404841) (lf 1638472)) (node (lf 113811198828687) (lf 12027736550504854511622) (lf 1728691) (lf 113811198828687)) (node (lf 828746454143238280) (lf 62127843434569) (lf 3375385) (lf 828746454143238280)) (node (lf 101716168319113) (lf 69825364451415) (lf 3441023) (lf 101716168319113))) (node (node (lf 7231862348606289805445) (lf 136901614297257) (lf 16980517101) (lf 126458870415456)) (node (lf 10268876947) (lf 57729796874249) (lf 17114816699) (lf 10268876947)) (node (lf 8191210140627843072142) (lf 8855446076609906966728) (lf 3359031) (lf 8191210140627843072142)) (node (lf 11879686285) (lf 53332689952801) (lf 109961363914776) (lf 11879686285))) (node (node (lf 22541666164741) (lf 139100905971869) (lf 132507192058031) (lf 22541666164741)) (node (lf 30238247673863) (lf 1794253) (lf 1720444884026638398) (lf 30238247673863)) (node (lf 1351717) (lf 1540282755446259734) (lf 3342667) (lf 1351717)) (node (lf 16040452239) (lf 129757942939812) (lf 139648446742556) (lf 16040452239))) (node (node (lf 92919001325701) (lf 1144019321196232862) (lf 13577312604388730732592) (lf 92919001325701)) (node (lf 118208171532435) (lf 6376005711) (lf 141303956250849) (lf 118208171532435)) (node (lf 127005338443943) (lf 1843405) (lf 3309933) (lf 127005338443943)) (node (lf 12282388627) (lf 66528037642343) (lf 136350717116456) (lf 12282388627)))) (node (node (node (lf 2483101701) (lf 101717107957927) (lf 16712081641) (lf 1966192)) (node (lf 7674638256168252850312) (lf 127008023060679) (lf 1024053) (lf 7674638256168252850312)) (node (lf 102815008792731) (lf 62128917192777) (lf 3522841) (lf 102815008792731)) (node (lf 8560118009301034123400) (lf 123710025162959) (lf 86871082516496) (lf 8560118009301034123400))) (node (node (lf 10134560903) (lf 136901614280857) (lf 16980484301) (lf 139653010145376)) (node (lf 10537345173) (lf 12101532530700077023240) (lf 17249050875) (lf 10537345173)) (node (lf 53328528793629) (lf 1794259) (lf 3522871) (lf 53328528793629)) (node (lf 12684992653) (lf 1585320401457250336) (lf 136349643374616) (lf 12684992653))) (node (node (lf 40133852274697) (lf 69823216705591) (lf 140203773452463) (lf 40133852274697)) (node (lf 47832447049751) (lf 5436448837) (lf 1153061709118554334) (lf 47832447049751)) (node (lf 99517145063557) (lf 122060220809366) (lf 3473751) (lf 99517145063557)) (node (lf 11215841098488869093392) (lf 1612345848116068390) (lf 117658348077086) (lf 11215841098488869093392))) (node (node (lf 110511187435657) (lf 13758963909) (lf 141303419347153) (lf 110511187435657)) (node (lf 118209782210711) (lf 14027448519) (lf 3162371) (lf 118209782210711)) (node (lf 127005875364007) (lf 1679517) (lf 3441009) (lf 127005875364007)) (node (lf 103916265447603) (lf 66527500754985) (lf 109963242962996) (lf 103916265447603)))) (node (node (node (lf 9463472261) (lf 855785096552530070) (lf 16712016041) (lf 123158724870216)) (node (lf 12013723795) (lf 118211393151111) (lf 140754200363192) (lf 12013723795)) (node (lf 12684894365) (lf 132505178595529) (lf 3424553) (lf 12684894365)) (node (lf 1433773) (lf 140202699612319) (lf 126453501706256) (lf 1433773))) (node (node (lf 11208417415) (lf 12819341499) (lf 1957999) (lf 139653412798566)) (node (lf 12147990677) (lf 1044949476249747652) (lf 17249050813) (lf 12147990677)) (node (lf 18143888220177) (lf 1728709) (lf 3424585) (lf 18143888220177)) (node (lf 7449485359) (lf 1892579) (lf 100066027552796) (lf 7449485359))) (node (node (lf 84122371432583) (lf 140200551866551) (lf 1080995317645164718) (lf 84122371432583)) (node (lf 118207768879251) (lf 1712333) (lf 1148555359906676926) (lf 118207768879251)) (node (lf 11611185285) (lf 1827035) (lf 3440993) (lf 11611185285)) (node (lf 97318390276241) (lf 127008828350631) (lf 138549069316126) (lf 97318390276241))) (node (node (lf 95117487743109) (lf 1679557) (lf 8892402629997261095088) (lf 95117487743109)) (node (lf 1253401) (lf 14966972615) (lf 3252619) (lf 1253401)) (node (lf 1035923583082487942) (lf 1826911) (lf 3449251) (lf 1035923583082487942)) (node (lf 101716973625493) (lf 62129453998121) (lf 1490998) (lf 101716973625493)))) (node (node (node (lf 10000375941) (lf 101717107974313) (lf 136904835670185) (lf 139651399532616)) (node (lf 15944596496403) (lf 1035941177416278150) (lf 17114833147) (lf 15944596496403)) (node (lf 105014031999119) (lf 132505178579145) (lf 3162411) (lf 105014031999119)) (node (lf 3288703013) (lf 140202699514015) (lf 85772107743256) (lf 3288703013))) (node (node (lf 1122313) (lf 12550824091) (lf 69826438291535) (lf 139654620758136)) (node (lf 30238247673875) (lf 1044949476249747592) (lf 210015244632158) (lf 30238247673875)) (node (lf 88521357631641) (lf 1761367) (lf 3162443) (lf 88521357631641)) (node (lf 12819226791) (lf 129757943185604) (lf 126454307012636) (lf 12819226791))) (node (node (lf 110512261111943) (lf 140200551833759) (lf 62129856716849) (lf 110512261111943)) (node (lf 100615582834823) (lf 15906480325) (lf 141304358969585) (lf 100615582834823)) (node (lf 56628003282983) (lf 16846119067) (lf 3539297) (lf 56628003282983)) (node (lf 12282405043) (lf 1044962122311188646) (lf 109962437656616) (lf 12282405043))) (node (node (lf 96217938927759) (lf 56630151028807) (lf 2056403) (lf 96217938927759)) (node (lf 1261025489527685128) (lf 16040714383) (lf 3482023) (lf 1261025489527685128)) (node (lf 10920940888539839889416) (lf 69825498701911) (lf 3187075) (lf 10920940888539839889416)) (node (lf 846776247694688404) (lf 15638257865) (lf 131953610063926) (lf 846776247694688404))))) (node (node (node (node (lf 1204359) (lf 170428463505430) (lf 136904835915977) (lf 1753174)) (node (lf 6493974569610265067656) (lf 118211393167559) (lf 137454121795762) (lf 6493974569610265067656)) (node (lf 828750302635278472) (lf 53331750395977) (lf 3424537) (lf 828750302635278472)) (node (lf 8560118009301034123428) (lf 69825364418639) (lf 3539327) (lf 8560118009301034123428))) (node (node (lf 2617319431) (lf 136901614297241) (lf 16175177933) (lf 131956428636256)) (node (lf 99516339626131) (lf 12101532530700077023300) (lf 16846119099) (lf 99516339626131)) (node (lf 8191210140077751713934) (lf 8855446076609906933904) (lf 3424567) (lf 8191210140077751713934)) (node (lf 12684992677) (lf 193520556818512) (lf 123155503644696) (lf 12684992677))) (node (node (lf 40133852209157) (lf 851282596235411612) (lf 140203907735759) (lf 40133852209157)) (node (lf 47830433718279) (lf 1794255) (lf 141304358985967) (lf 47830433718279)) (node (lf 1315079681447600132) (lf 1540282755446259734) (lf 3359055) (lf 1315079681447600132)) (node (lf 1450033) (lf 1892455) (lf 98966650126366) (lf 1450033))) (node (node (lf 110511187370117) (lf 1613893) (lf 141303419363565) (lf 110511187370117)) (node (lf 118209782145171) (lf 7449747535) (lf 1157564759124345056) (lf 118209782145171)) (node (lf 100616656707719) (lf 2072801) (lf 3211631) (lf 100616656707719)) (node (lf 12550824083) (lf 62129454243913) (lf 138549740404776) (lf 12550824083)))) (node (node (node (lf 4630585349) (lf 105015777091751) (lf 16175145161) (lf 2031736)) (node (lf 7674638256168252833928) (lf 118210990497927) (lf 2039929) (lf 7674638256168252833928)) (node (lf 981886983952629915) (lf 53331750363153) (lf 3178789) (lf 981886983952629915)) (node (lf 8560118009301034107016) (lf 140202833862871) (lf 100065222246416) (lf 8560118009301034107016))) (node (node (lf 11208302727) (lf 136901614182553) (lf 16980484269) (lf 131956831289446)) (node (lf 99516071190661) (lf 12101532530700077006856) (lf 16980599021) (lf 99516071190661)) (node (lf 18144022437905) (lf 1728659) (lf 3178821) (lf 18144022437905)) (node (lf 15906349229) (lf 1585320401457250336) (lf 138548666662936) (lf 15906349229))) (node (node (lf 40134926016521) (lf 69823216672815) (lf 131407143362735) (lf 40134926016521)) (node (lf 47832446984199) (lf 7315529805) (lf 1153061709118554302) (lf 47832446984199)) (node (lf 12148088997) (lf 118211594469526) (lf 3490135) (lf 12148088997)) (node (lf 11216124826914795126800) (lf 13208364209916567142438) (lf 123155906297886) (lf 11216124826914795126800))) (node (node (lf 110512261177481) (lf 1646789) (lf 132507057660081) (lf 110512261177481)) (node (lf 118209782145159) (lf 14966989007) (lf 3187075) (lf 118209782145159)) (node (lf 127005338427527) (lf 2072733) (lf 3457393) (lf 127005338427527)) (node (lf 101716973740197) (lf 57731273269289) (lf 126455917625396) (lf 101716973740197)))) (node (node (node (lf 10000343173) (lf 828762948696850582) (lf 15638012073) (lf 126457259802696)) (node (lf 14161207443) (lf 127007486173319) (lf 17181909176) (lf 14161207443)) (node (lf 10537312397) (lf 114912858284177) (lf 3457321) (lf 10537312397)) (node (lf 1532077) (lf 140202699579599) (lf 136349106503696) (lf 1532077))) (node (node (lf 13355901063) (lf 16845873339) (lf 69826572574823) (lf 138554572243056)) (node (lf 12147925125) (lf 936859236700815496) (lf 16980484285) (lf 12147925125)) (node (lf 53328528777241) (lf 14161584277) (lf 3457353) (lf 53328528777241)) (node (lf 7449468967) (lf 15906709669) (lf 1277980) (lf 7449468967))) (node (node (lf 110510650499207) (lf 140200551866527) (lf 1144046262788145326) (lf 110510650499207)) (node (lf 87421443301511) (lf 15906513101) (lf 141304359002361) (lf 87421443301511)) (node (lf 12148056197) (lf 2056411) (lf 3473761) (lf 12148056197)) (node (lf 132503030833321) (lf 131407143297191) (lf 98967321215016) (lf 132503030833321))) (node (node (lf 95118293082253) (lf 1613957) (lf 9445818464107209818288) (lf 95118293082253)) (node (lf 13745439023113) (lf 16040714439) (lf 3293443) (lf 13745439023113)) (node (lf 1384489) (lf 53332690034775) (lf 3473785) (lf 1384489)) (node (lf 846777897163571364) (lf 66527500509225) (lf 109963377180726) (lf 846777897163571364)))) (node (node (node (lf 11074117765) (lf 101717107974297) (lf 1941613) (lf 123159664394326)) (node (lf 15944596496389) (lf 1035945575865442438) (lf 16980599003) (lf 15944596496389)) (node (lf 7010483411371519295630) (lf 114912724066449) (lf 3309867) (lf 7010483411371519295630)) (node (lf 7315267629) (lf 9371954918371161194702) (lf 86871619387416) (lf 7315267629))) (node (node (lf 22541666164743) (lf 16845856923) (lf 13503584176538181550126) (lf 139654889193596)) (node (lf 47830433718291) (lf 1044949476249731208) (lf 210015244632126) (lf 47830433718291)) (node (lf 88521357631633) (lf 188022797295686) (lf 3195211) (lf 88521357631633)) (node (lf 11745419407) (lf 129757943185572) (lf 131951865233436) (lf 11745419407))) (node (node (lf 84122371432581) (lf 140200551768223) (lf 13577312605488510992464) (lf 84122371432581)) (node (lf 118207768879239) (lf 1941709) (lf 141304358969569) (lf 118207768879239)) (node (lf 56628540153895) (lf 1843419) (lf 3359079) (lf 56628540153895)) (node (lf 12550840499) (lf 1071984270166769830) (lf 123156577386536) (lf 12550840499))) (node (node (lf 113810124972175) (lf 56630687899719) (lf 2056371) (lf 113810124972175)) (node (lf 1261025489527668744) (lf 8781650092566125265038) (lf 3547567) (lf 1261025489527668744)) (node (lf 10920940892388331929608) (lf 53332690001951) (lf 3219847) (lf 10920940892388331929608)) (node (lf 846777897163456660) (lf 15638257833) (lf 136351656640566) (lf 846777897163456660))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1552320c27f067d 0xeac283c5070aea 0x19160ee82148c87 0x22323c2510981) (w 0xd12033c05b00ce 0x3f428285010a92 0xe5c1a5464986fe 0x19362c185488c97)) (q (w 0x153427e85630799 0xfbc0af834509fb 0x160c292464f84fe 0xe0c32346518a0a) (w 0x195624183da8ca7 0x133232bc437097d 0x1934282465988fa 0xd3232ec3410cb7))) (q (q (w 0x160c2c0465f81b6 0x34406b80088cc3 0x2dc138833a8cc7 0x199e11785da8ccb) (w 0x8ac24c46698c1e 0x19b627186088cd7 0x8a42ed466f8c22 0x19ce26b86108ce3)) (q (w 0x160c2a946758c26 0x124a33cc5810cef 0xf94231467b89ae 0x19fe33a860e8cfb) (w 0xef2340c25d0429 0x19dc2a44683882e 0x1a160b483dc8cef 0xd3a2acc55b0ab1)))) (q (q (q (w 0x19a42d14687851a 0x1a2e24e84b88d13 0x66a346c4190935 0x160c2b5468f8292) (w 0x1a4e05985e88d23 0x17ca338c6710bd5 0x154c1d746958166 0x147c2a885428d2f)) (q (w 0x2234cc1930582 0xba419f469b8156 0x1a76147800885d3 0x197a34fc1670431) (w 0x19e4323465f8736 0xdb416443ad875a 0x17a2351c3630d43 0x17622ebc5d70446))) (q (q (w 0x175e2eb8229043e 0xb4e15d82d30579 0x8622ecc1e50011 0x9540cd46a582c6) (w 0x1a9e26b849484ab 0x64a354c5830abd 0x1a442c0451f8a3e 0xa442ec82168b03)) (q (w 0xb6c16445d982d2 0xd02355c3550d23 0x22356c5010a92 0x822357c0df01aa) (w 0x1a6a292c5010a4a 0xb7c16446b1816e 0xafc00c81fc8d67 0x9ac1b582d50492))))) (q (q (q (q (w 0xcb419782c90012 0xd5c24346b5890a 0x9ac00482c903c2 0x1ac435a833b04e2) (w 0x9ac16a82be8d6b 0xcb419782c900ce 0x1ae6137833a8d6f 0x29400446b78d6e)) (q (w 0x1ade35b86bb8162 0xcea080c06d0201 0xcac1a646bd84ee 0x1aae355833a8d7f) (w 0x2dc35e46c18d76 0x1af619580e50012 0x1b0619586c10699 0x7a4361c4ad090d))) (q (q (w 0x66419586c101aa 0xd6c1cf46c182e6 0x47e092811f05ea 0xf4c01c82890d6d) (w 0xe7e13783c086b7 0x121a35bc32d0591 0x1a8c35a46c5894e 0x8840b981950332)) (q (w 0xeaa35ac4990456 0x14062a485010aa6 0x152a2a4c37d067e 0xcfc2c2854b8aea) (w 0x15542ba85348d8f 0x1b261d782ad0aab 0x149a365c49d0999 0x10ca293c5850aea)))) (q (q (q (w 0x1b361de83c10356 0x7fa367c2430335 0x15d428a46d1896a 0x90436745158ada) (w 0x1b4e13b86cc8d9f 0xcfa36ac1dd03f5 0x10b41de46d786fa 0x130633c84c08db3)) (q (w 0x494090823904c5 0x13e627d84f884c7 0x66a27dc1e10131 0x7ec0fc8253034e) (w 0xe9a36dc1dd0c8a 0x156c2a746dd8ab2 0x127c243454f8a56 0x1b8618683b08dbf))) (q (q (w 0x66a371c3d30925 0x153c10446e5894a 0x1b9e06483450a9f 0x4a4098811f0b95) (w 0x30c32446e98746 0x14e62ad85388c93 0x1bae0bf82ad0a32 0x1b9c2fa46ed861a)) (q (w 0x143627f850c8dcf 0x13ce27a84f30001 0x48a27ac64301fd 0x12c07e410d821a) (w 0x190e19886c48247 0x146a362c1dd03ed 0x13fc296451b89fe 0xec42aa82a889ff)))))) (q (q (q (q (q (w 0xc341fa82ac8553 0xec2377c0510a5b 0x4ec15446f18aaa 0x18342c88051061a) (w 0xa9a154c6050bb6 0x14415546f3861a 0x15062a082c08deb 0x155c2b7c5710add)) (q (w 0x14ec28d817c8aaf 0x183402883f50a5a 0x7e237bc6050bb6 0x15c429b46f9834e) (w 0xeba37dc5090a6f 0x88436246fd8aaa 0x1c0628383b08dff 0xefa381c2210c89))) (q (q (w 0x3041054705885e 0x1c2609b85b68e0f 0x2328c65101f9 0x1c1a276c4ef09da) (w 0x15c428b44ef84a2 0xeaa383c5090a2f 0x153c1a1470b826e 0x192609886488a9f)) (q (w 0x14b2386c49d099d 0x181a37ec30d0dfa 0xd84164470f86fa 0xa4c389c36b0e23) (w 0x181a387c70f0e2b 0xf4c24c82110d7e 0x1ba402886fc8e2f 0xbe430685db0c0a)))) (q (q (q (w 0x1ba613c833d0536 0x1c5c30383490d85 0x135c1ea80390dd2 0x168c371870f09c2) (w 0x834107821102d2 0x1b0a107c3d30932 0x83c144836b0d6e 0xf541e98499041a)) (q (w 0x1c54303420f8dc6 0x1c3c0ad82790dce 0x12ac33a85a3041e 0xa2435a420f8dc6) (w 0xd261ea83d30072 0x5cc35ac2210931 0x19ae1e9866a8d6f 0x454133808b0551))) (q (q (w 0x134c26e833b0232 0xf5c13c847d0952 0xbb4163820f0b46 0x45601c829b05ea) (w 0x2408cc2770781 0x454243832f0553 0xf4c0f681f30492 0x83c33586b107aa)) (q (w 0x6f40df8199032a 0x45601c83490372 0x7ec0f6c1e10551 0x55c00441f38d62) (w 0x7c4243832f0d87 0xf4c1ea811503e6 0x137437b41f18072 0x7cc0a281f10952))))) (q (q (q (q (w 0x56c13c8115092a 0x19ac2d183d507a6 0xa6c1638199041e 0x92208ac0390692) (w 0x83c08a82930d46 0x3c208ac199032a 0xd5c24381e10d7a 0xcec1a682db0592)) (q (w 0xf54149832b0d56 0x3c60b680390d62 0x7e40ff81e10d85 0x7b60f781ec83e3) (w 0xcec1dd84750ded 0x5140ab8009065e 0x9e40f881ed03fa 0xf541eb83d302b6))) (q (q (w 0x6e433586b10b46 0x3c414d82ed022a 0x3f2078c0390692 0x3c435b411580a2) (w 0x3c61e980390cd6 0x18420f6c25d09a9 0x1dc04541f1891a 0x83e10781f083e7)) (q (w 0xdf41a28677075d 0xeee37d80fc8693 0xafa335c1d90115 0x794243467784de) (w 0x83c2f546ab865e 0x95c26a40f181e2 0x1ade11685ea841f 0x3c41e986bd8932)))) (q (q (q (w 0x1ba611384988dcf 0xc9237bc0f107a6 0x1bee046808705b2 0x1264249822f0d81) (w 0xf541e980390526 0x1bdc37381eb01e2 0xf562708478845f 0x5041a480cd0b95)) (q (w 0xdbc03c43498252 0xd24046808b00be 0xbe417682c304f2 0x13c0e586ec8693) (w 0xc341fa83490b22 0x181c30285f50c1a 0x65414d827902b6 0xe40bb81730372))) (q (q (w 0x5dc0b981b907aa 0xd2601c829b05da 0x123c1a486690931 0x1bdc07883d707a6) (w 0x19d4249422f845e 0x3c41ad83d3045e 0xb0c1638372845f 0x123411786108693)) (q (w 0x8fc11e8486845f 0x83e252820e847b 0x3c211fc22d0931 0xf4c24c822f0d6e) (w 0x8be110849481e3 0xcea1adc51502fd 0x137c30443d58656 0x3c4371861308f3))))))) (q (q (q (q (q (q (w 0x145621b84bc894b 0x16122c0c58108c5 0xed41ee46c18aea 0xe341a546e387f6) (w 0x39c199834e8dcf 0x1bde195834e8ddb 0x85a37ec4130931 0x115a387c0370072)) (q (w 0xed41ed471585ee 0x15b62ba856c8e2f 0x93412783850d31 0x12f417282cf0842) (w 0x16142318461097e 0x15842c185750ad6 0x10dc0af83cf0abe 0xb3e1c48646849f))) (q (q (w 0x15842ba85850989 0x108605981fa85cb 0x9441c482e50795 0x1186360856085cb) (w 0x1262262c5710ac5 0x15b429a455f87f6 0x158613c83cc8a6b 0x158e1fb83ed0c2d)) (q (w 0xf722b6c4250971 0x2cc19d45718062 0x191e24181f68aeb 0x15d234cc48303f5) (w 0x13e400046c18656 0xed41fc83dc89f3 0x18e40e5859a8e33 0xb9621b82e48e37)))) (q (q (q (w 0x49238ec27f079d 0x8d4132407d80fa 0x95612d825484cb 0x7ea124c1990491) (w 0x704109471f82ae 0x127412d84cf0e43 0x19140de821684b7 0x1914132872383ba)) (q (w 0x191614882bc84cb 0x135237cc6f903f5 0x422392c24b086a 0x1b6c13247278766) (w 0x9960ee81f90e46 0x1b6e2c481cb0b55 0x96e0ee825b0d9d 0xef2394c0350425))) (q (q (w 0xf62395c42704da 0x72c306472d876a 0xfcc30c472f8b22 0x95c268473187ee) (w 0xba2399c6e50336 0xfa412742e9870e 0x13de27b8000849f 0x64a000c4f10001)) (q (w 0x14f416041938a3a 0x147629f82c089e3 0xb0229ec5430581 0x151c17542c18a8a) (w 0x156c28542eb8b06 0x64e2be81928a17 0x2278c57d09e1 0x15fc28e40018afe))))) (q (q (q (q (w 0x13de2a884f68a3b 0x19da29ec5510a79 0x2229fc321081e 0x81a069c0dd01a6) (w 0x944167858709fe 0x95410a4543819a 0x13440e182608a8b 0x7ea2a3c49d0d96)) (q (w 0x156e0ee8551829a 0x7da2bec0bb069d 0x1bc4157457f8042 0x19de24e84d08b07) (w 0xf2a378c0bd09e5 0xd3a39ac43702be 0x27c07f447d88fa 0xccc07280988e6f))) (q (q (w 0x266053810b03c2 0x29e29e85650845 0xb22085c3790755 0x1fc04544238722) (w 0x1ce6146834a8acb 0xada39dc15f0799 0xa1c325473d8516 0x1bc606286f08e7f)) (q (w 0x81a3a0c0ed0b95 0x6d425f47438182 0x136436541b38366 0x1d1612e8676836b) (w 0xe6e2e5839b0c25 0x18323a3c50d0af5 0x1d26308861309b2 0xf623a3c7470921)))) (q (q (q (w 0x144156474b851a 0x1d3e01180088e9b 0x13aa008c01102f9 0x1d4626884d50882) (w 0x1a1a3a9c44109a9 0x14e42bc46878656 0x1d5e076821a8eab 0x1d6619d82db06e5)) (q (w 0xf6a3adc4890c21 0xaba3aec44502da 0x1d861d7875f8aaa 0xd3a3b1c0ab0d71) (w 0xd4a3b2c28f01de 0x15641d847678656 0x1dae1b582c88ed3 0x82a3b6c15f02f9))) (q (q (w 0xcac39c46518ca2 0x1dbe143834a8e73 0x1dc618a831d0591 0x13bc329c5270ca5) (w 0x1dce200849889df 0x12e23bac4a10971 0x12e60cd86cf0856 0x1dde1c083790a79)) (q (w 0xde61c083790a81 0x15f23bcc4ff0409 0x1004249457d84f2 0x1df626e84928ef7) (w 0x3f23bfc4d70d15 0xec2383c17f0e0e 0x9e41a9430b8616 0x141c1d747818176)))))) (q (q (q (q (q (w 0xe9a3c2c0ff0f07 0xa1c164475f8ebe 0x1e2619586648f0f 0x5ca3c5c55d0761) (w 0x1e361ee83d90382 0x1e3e15e801b0569 0x7e23c8c0ab0675 0x70c22a457f8afe)) (q (w 0x1e5616f877e8f27 0x223cbc3570951 0x19e425e47998666 0x7f233cc4370756) (w 0x1384249479b8672 0x173606085cc8f3b 0xf223cfc2f108ad 0xd2a171c2e705c6))) (q (q (w 0x12941ed42e78722 0x15e2252c4bb07b2 0xc3c1d747a18ab2 0x5403c47a38276) (w 0x86200ac08b011a 0x137c24b408b8176 0xb8408b80788f4b 0x22404681a5003a)) (q (w 0x1e60178570803b 0x45e10b802f0209 0x4220d2c7a1075d 0xbd414e405f80be) (w 0xb86199834f069a 0x1540a080d7020d 0x15c621b84c280ab 0x1e86081802d0211)))) (q (q (q (w 0xefa3d3c435041d 0x178a3d4c42902a6 0x3c41ed45e387e2 0xed41df40f187b2) (w 0x1eb61da83bc8f57 0x70c39047af87f6 0x1ec60b886e28e43 0x1ca60ee87290e05)) (q (w 0xd123d9c30108ed 0xed407847b584fe 0xba417547b787f6 0xba6326843904f6) (w 0xab2175c64d0685 0x118425f44398a66 0x1eee07786f68f73 0x1ef60ad80e9042d))) (q (q (w 0x121a3dfc0c90685 0x7843a747c1876a 0x3e23e1c1ff03f2 0x112426947c58142) (w 0x1f2624e84d48f8f 0x112c3e5c28907b1 0x15e42ac83aa8f9b 0xcac32f47cf8922)) (q (w 0x1d563aa82aa8cbf 0x134a3e8c1ab02b1 0x124a3e9c447073a 0xbd41a747d58826) (w 0x50408042f5869a 0x1f5e20c877c8203 0x124a3ecc4d70ced 0xb6c19d47db880e))))) (q (q (q (q (w 0x1f7e149864a8fbb 0x124a3f0c4df0925 0x3241a347e387f6 0x1d0e1288742868f) (w 0xd2a3f2c4e50925 0xdc1a647e78656 0xa541a847e98696 0xcac3f447eb81d6)) (q (w 0xbbc19882c88fdb 0xaf4169834f06a2 0xefa169c02f006a 0x14436447ef884a) (w 0x13343c984d08fe3 0x1fce20a84988f27 0xd4a3fac26f07a9 0x4c41d54295852a))) (q (q (w 0x1dd621287748fef 0x134a3fcc32f0d71 0xad23fdc2ef05e2 0x8b424b42898512) (w 0x1ffe20684928ffb 0x1fa2400c1af0865 0x102424c48038662 0x1e3416983dc900b)) (q (w 0xb4e1da8407051a 0x124a403c0bb040d 0x9bc3d648098832 0x103c13782b48f5b) (w 0x1332143c287062a 0xa741a5480b85ee 0x203e3fd8476901b 0x1afa408c3310699)))) (q (q (q (w 0x12041de40e181c2 0xf043e883bc9027 0x2943fc47d18902 0x45e06e8116814b) (w 0x7ea3fcc169042d 0x7e2051c14f0146 0x53c36a4815843a 0xa643cc4817843a)) (q (w 0x7da3ccc351069a 0x5620fbc14f03be 0x9142db48198046 0xf340db8160848b) (w 0xed434241618792 0xf261f88490836f 0x206e19780ab09f5 0xb2211cc2390221))) (q (q (w 0x18ba189c3130636 0x1c3218dc3eb07e2 0xcc4173481d84aa 0x8e611c812085cf) (w 0x11520dbc3ff036d 0x125a40fc1c505fa 0x9fc32448218442 0x2dc2a8482380a2)) (q (w 0x1c5a2a8c21d03ba 0x9bc15c471782da 0x12f61be84bc904b 0xf2a413c04b01fd) (w 0x7ea414c529098a 0x54c382482b890a 0x20be220870c905b 0x1d8a3a5c3b50e95)))))))) (q (q (q (q (q (q (q (w 0xc341d34763865e 0x20ce17b829a9063 0x126241ac2d70779 0x138c2494837844a) (w 0x20ee05d83409073 0x1ca241ec4610a29 0x136441747298442 0x156e10e855a905f)) (q (w 0x1cd2051c2290145 0x1c170473587d2 0xba61c382e885c3 0xc9e19482c3064d) (w 0xba2051c1e10145 0x17400442e9860a 0x1d042fa43298bca 0x136e26d86ca870f))) (q (q (w 0x1ffa3a0c15f0411 0x196c3df47ff89c2 0x9fc05f83428cb7 0x49c09e8110907f) (w 0x32c1044111824a 0x4f60ce8146824f 0x121a02fc0af00bd 0x113426a4147898e)) (q (w 0x210e244862a9083 0x21162c681390b65 0x211409681330b15 0x118c0cf80a68267) (w 0x77440a458b88be 0x16062c084c2902b 0x20da141c5310505 0xff43a54845882a)))) (q (q (q (w 0x20de20488368e97 0xed40b483ff07b5 0x6ac0d08474908f 0x212e18684629093) (w 0x213609781350b65 0xf72427c21d0d89 0x1502428c16b0532 0x1c7a429c37b06ee)) (q (w 0x1352057c0af043e 0x5cc1f044d584aa 0x215e018829a90ab 0xf6242cc3f907b5) (w 0x81242dc3db0072 0xcac406420582be 0x57c0bf485d8fda 0xa0e27c828290bf))) (q (q (w 0x20661df88190779 0x1082430c2770785 0x15ea10fc1dd043e 0x36410c47798ef2) (w 0x193432048638446 0xa04067834290cb 0x21a6113849690cf 0x1442045c24b0115)) (q (w 0x1a5a0b0c16109ee 0x152c32044f7861a 0x12f61be84bd0b0a 0x1446186837d074d) (w 0x14522a5c37d0cf1 0xa722c2c27f0d8e 0xdf41a346798066 0x9fc1c2833e868f))))) (q (q (q (q (w 0x1b1e18383b08d2f 0x21ae24887690af1 0x13e2436c051055d 0xcfa05fc0bf018e) (w 0xdc14d40c784f2 0x118c0cf845e90df 0x324013820890e3 0xc2618483b0804f)) (q (w 0x422006c00d09e5 0x198428a401b8036 0xce019812090e7 0x2fc27c82810685) (w 0xbe403d829e8503 0x184a43ac2b9011a 0x21de2fa85cb0e8a 0x4f60be813d02fd))) (q (q (w 0x4243cc17107b9 0x1ec01d40118016 0xfe4220872c8077 0x109420783c480f7) (w 0x17d40f685ca90f7 0x1d142e5487d893a 0x2162440c5f510ff 0xf3a42cc3b50882)) (q (w 0xfe41de43cf82be 0x4c007817c9107 0x562007c12709f2 0xed44414885885e) (w 0x10fc0e484649107 0x34400441c988be 0x221e074821881a3 0x1f1a26ac72109a9)))) (q (q (q (w 0x97c0cd472184be 0x20c11c81248f8f 0x10941e2408381ae 0x97c33b40d78822) (w 0x222640f81248473 0x1352445c25f09a5 0x97c42044d5893a 0x37606e869e9083)) (q (w 0x75e0e881d70335 0x207c22a82c70221 0x1a7e0a7884e8223 0x213e12c82530335) (w 0x22361ca839d0591 0x1a12447c1dd0ff1 0x102c342c7f90906 0x224607180088817))) (q (q (w 0x96410c80e981d2 0x156c40a86cf02c6 0x9660b388868433 0x156e0db8715108d) (w 0x436427810d0335 0x102a342c4050d09 0x1c541ed440b8bb2 0x155e2ab84628bb3)) (q (w 0x1c1240ac8570319 0x11141ed48578296 0x13f627e87be910f 0x10e2449c0c901f1) (w 0xefa13dc2e904f6 0x66a174c4250822 0x1b3c0fb86470e0a 0x63e0c5818f0372)))))) (q (q (q (q (q (w 0x7de0ff82390d9d 0x16603280590011 0x7fc12081f70a8d 0x63e0a7818e80cb) (w 0x7e40ff81df0d1d 0xce01b803283ef 0x28c2088059031d 0x109c13683c480b3)) (q (w 0x63e1da82e88147 0x20520ffc1df0335 0x78c32a82f703ae 0x75e0b487f90d0a) (w 0xaec15f82ed053d 0x90621a83de8473 0x22174c7b90795 0xdf42c243cb8e1e))) (q (q (w 0x4ec18883b08873 0x90613c82408c8f 0x1a2a32ac29b07c1 0x1bc43a4685885e) (w 0xbec17e826280df 0xbec33b4263889e 0x1e3217ec49d099e 0x13c2c8468f9066)) (q (w 0x4ec09147058ec2 0x1c3e09d88268247 0x97c36786850e65 0x6e41ef46778cee) (w 0xef444283c08373 0x9cc0ab83c08d0b 0xd601a83dc84e7 0x63a2eec7310bb9)))) (q (q (q (w 0xfcc317418f829e 0x17641ee45e18bc2 0x1cce41482088bb3 0x11cc24f84430591) (w 0x69c0d082db0ada 0xed41df8819077a 0xfb4306860b084a 0x69e1f1817707e6)) (q (w 0x11c236cc26d0db1 0x66c1648445062a 0x10942b68775093e 0x11cc15881b88ec3) (w 0x1d84367844508e2 0xed441683bd04da 0xfdc1f686050c16 0x1f2a0dcc42507c6))) (q (q (w 0xc5416442b18886 0x1ee600181588ec3 0x1f1a120c15b0481 0x213c09247c784ae) (w 0x1eae1fc87aa8f97 0x41a22ac4550e19 0x15c2083c22701b2 0x17ea293c2050a4e)) (q (w 0x15c621a84370f6e 0x1c5a22ac2fd08a9 0x22240f6470d889a 0x19523fcc25d01b2) (w 0x2060428081038a 0x372042c1dd015d 0x87444740af8446 0x28e20780a281bb))))) (q (q (q (q (w 0x217a0e2c4030561 0x8a402c42b187da 0x20e003808280b3 0x98a26ac19509a9) (w 0x6fc04042638896 0x6fe182827a8103 0x69a0ebc40503ad 0x87410c41a78372)) (q (w 0x20e16380828373 0x18ba10cc6770a8d 0x21ba13dc3f507de 0x211c0db81d705ee) (w 0x213c03e810c83af 0x436292850480fb 0x862182c15f0c5d 0x6f442c421989ae))) (q (q (w 0x112c2524547905e 0x1dea32ac3b507f6 0x1a9c30e481589c2 0x7de36781f6904f) (w 0x20a62ef83ed0c49 0x177639885e30bb9 0x1b5c3bc82410985 0x15cc330864d06fa)) (q (w 0x178e24182148483 0x130a3bcc2910011 0x120c21a821b0496 0x9e405d83dd07be) (w 0x193433086d70682 0x102c0eb44c386fa 0x178a069c22301a6 0x156a0ebc0d90446)))) (q (q (q (w 0x12dc1e242238386 0x185a205c69f029e 0x3e22adc61907ca 0xdbc2dc45e38cba) (w 0x1b5e25983bc8cbb 0xeaa416c26f0926 0x155c1d7482f86fa 0xee02b803a8aaf)) (q (w 0x20ce255866f0925 0xebc42fc50701f1 0x21da437c37f0186 0x21bc3c2837506fa) (w 0x21de1b7870890eb 0x1834302830d10ea 0x1e1243ac3fb1066 0x21d433a837d10ee))) (q (q (w 0x18143068051061a 0xed441685db0956 0x168c40a83fb1066 0x1d1c07f48338c1e) (w 0x21d602883f70e8f 0x20cc442c48b0bd5 0x5c4148803a9067 0xed41fe839e8077)) (q (w 0x20cc41b860e9113 0x20de0dd819a9067 0x20e2419c8330be9 0xe543b548398812) (w 0x54408c439d873a 0x2214419488f876a 0x88e11188469067 0x1ab241cc8390c1d))))))) (q (q (q (q (q (q (w 0x3e2356c37d0192 0x19fc356850510ee 0x20e420486090926 0x221406484ab0c1e) (w 0x1ab428244099066 0x8c42af860e9073 0x221420488330402 0x14bc13444098b46)) (q (w 0xf2418681a49067 0xf2613c87be834b 0x2843dfc36f0b6d 0x10262f58409112b) (w 0x171244bc3670c11 0x1e0c07e489986de 0x227620485a29137 0x1ae244fc32d0f81))) (q (q (w 0x1094137840f1026 0x14960af85249027 0x3240af810d01f1 0x12dc3d983a8821b) (w 0x12dc40783a08753 0x178a1d0c4d306c2 0x178e06481370142 0x1812086c1370219)) (q (w 0x11c42ed840f0c9e 0xcf41d087fb03a2 0x109422485cb019a 0x7461b583610592) (w 0x103c32687b50c09 0x6ec1d484730aa6 0xdfc1d1842503a2 0x3341b785b7025a)))) (q (q (q (w 0x17ac36784490b96 0x151c30541bb8c1a 0x17ac30686cf0376 0x6ee306849d0ada) (w 0xf0a0e8c0c90245 0x1f4a1d0c1530f36 0xea625c82c904ae 0x11da224c32d090d)) (q (w 0x10ae177842b0346 0x11ce0ca819704c1 0x153a1ddc3bb0559 0x81a23bc27f02be) (w 0x10343be42078496 0x207421586ca8973 0x57c27e442b888e 0x57c13f84fc8a8f))) (q (q (w 0x5bc14b83e08a9f 0xc6c2ad416f889e 0x18641f486168ab7 0x19341e4427b84f6) (w 0x3f40ad850507be 0x153a1e4c0c90ca2 0x74c00a43df87de 0x4dc2d44015832a)) (q (w 0x1c841d441d38b7a 0x116c0dd8361111a 0x6ee0f5836b093a 0xea62e287450b69) (w 0x1a2c164842b0be9 0x221421286130376 0x66a215c36106d6 0x1dd423d847f0742))))) (q (q (q (q (w 0x1fc00a86cf0ada 0x4e409685910b96 0x122c2f585b70592 0xeac1d381290602) (w 0x15641b7836106d6 0xdf421284910af2 0x562ed81a70856 0x18220d3c6b90c09)) (q (w 0x97c2e54015802a 0x97e1ba837f09a6 0x4b42e5888d1115 0x97e228825f0756) (w 0x172a1d0c1371125 0x4b418085910aca 0xeac1d381290272 0x1b406382b68857))) (q (q (w 0x114600a860c818f 0x1b3a122c2450bd5 0x9142f582c904be 0x12442bc85590916) (w 0xd841b5861307e6 0x172a12fc5db08a2 0xeac1ba837f0cee 0x17ac24885790ab2)) (q (w 0x176c22883f30916 0x172c446867688a3 0x11442f585b7025a 0x1a2c216836f0916) (w 0xafa12fc61304be 0x1b742bc445180da 0x181441d810088f7 0x1b403f801d0203)))) (q (q (q (w 0x181409685910b96 0x16dc16483010622 0xd841b583a70a22 0xeac094864d06de) (w 0x12442b985790ab2 0x168a288c37d07e6 0xeac288854f90ee 0xdf424885790ab2)) (q (w 0x97c2ed860d07e6 0x57c3994015802a 0x5600a860884bf 0x1b5a022c0450e6d) (w 0x20bc3a44511876a 0xe8c00a84ab08b6 0x159624885790ab2 0x14b4153804904d1))) (q (q (w 0x644053456d861a 0x9fc053c1c9087e 0x147429785670ada 0x646186858b09e2) (w 0x49c158800d02f5 0xf3c433815f08ba 0xadc3fc82790bea 0x1274137806d0282)) (q (w 0x13a430285cb0b22 0xf1c43583010622 0x146c27f83a3091e 0x15cc354864d0af6) (w 0x1d240c8837f06ea 0x14e42bb856f06fa 0x150425584910af2 0x363e7837b06ee)))))) (q (q (q (q (q (w 0x1142053c0a70b15 0x164430583fd04de 0x29c18083110c0a 0x64428e8567001a) (w 0xdf41bd83770e92 0x14e42bb856f0f9e 0x3625584910af2 0x15bc2bc85390321)) (q (w 0xa0a053c4910aee 0x3f404e803f0502 0x193405f834301f2 0x15ec28680450ae6) (w 0x1d242d180a70582 0x1f3c1be837b06ee 0x3624884ab001a 0x1efa01fc48b0bd9))) (q (q (w 0xe8c00a8565001a 0xc243a4400d8bb6 0x156400683ab06fa 0x5425584910af2) (w 0x9bc288400d8746 0x2fe1f185dd0bc2 0x109430287ad0c15 0xfb41fb80bf024f)) (q (w 0x542ed800d07c6 0xf340e4400d8746 0x124205fc00f0ad2 0x80c120417b88f6) (w 0x5f40ad84c30bea 0x1eac0a2817b0546 0x19041a0860b07f2 0x19342bd851b067e)))) (q (q (q (w 0x18343a484910ae6 0x54255860d084a 0x156441885db0746 0x2fa0bdc4910af2) (w 0x17d402182d102be 0x9fc3fc852d054e 0x64622d8613078e 0xf8443e815b001d)) (q (w 0x117c0e484350ad2 0x3e255874905a2 0x10bc22f87a70335 0x72624e8841083e) (w 0xb24041844b10a9 0x2104089820106c2 0x80e2e58613093a 0x80c43e844b0e21))) (q (q (w 0x182c1da82cb04f2 0xddc053849d0322 0x15e429c85db06f6 0x13fc28d85730d52) (w 0xdfc2e581290af6 0x12ac1be87490c26 0x341d283a3002a 0x15dc2b7817b06ea)) (q (w 0x2fc43e42038922 0xef423283d102f2 0x10c13382d1001e 0x724101852d054e) (w 0x4a40c8860b076a 0xdd42bd851b09fe 0x184c24e837f0b96 0x1d241bd8377014e))))) (q (q (q (q (w 0xe8c00a84ab06fa 0x176c0bd800d074a 0x15e429c85770ade 0x1efc24885730d52) (w 0xb22007c00d0a9e 0xdac0d081a90856 0x2cc05681590b6e 0x21ec40983610042)) (q (w 0xdf4302860d04de 0xe8c00a84ab0e92 0x3c24885790ab2 0xc7c18b82c88087) (w 0x2fe24585ee814f 0x1fe4446831f018d 0x198c02a82330076 0x40405980b10012))) (q (q (w 0x1814052826f091e 0x12041e1403b893a 0x7400481a7003e 0xc5c03f80830112) (w 0xdd41b584b30592 0x16442e5806d0076 0x4a40898139025a 0xe8c00a848f09d2)) (q (w 0x18141378361014a 0x34021845b0f7e 0x3c24885730c9a 0x561be8872801f) (w 0x36006800f0a9d 0xfb41fb81270c19 0x341f185db07e6 0x3e11481f6801b)))) (q (q (q (w 0x164408080b31109 0x193409681390b96 0x221200ec4910ae6 0x183200fc00d00b2) (w 0x15e42ac801f1062 0x105c15f401f8922 0x1f3a01dc26f00e2 0xea00ec01f003a)) (q (w 0xdbc1d385b90602 0x15e42ac800d003a 0x3a00ec01f0922 0x192007c5c70166) (w 0x53c059801f8da2 0x5dc33885eb0c26 0xdd400682010916 0x1352021c01d06fa))) (q (q (w 0x17242e3800f03ba 0x3424581770bae 0x10c00e837f06ea 0x19626c8880801f) (w 0x17a4349814f003d 0x44200fc1770bae 0x1a940b486ab03c6 0x7b443181d7042a)) (q (w 0x175c00f825d01b2 0x127400780650916 0xdfc1ba800d02ee 0x205a007c043003a) (w 0x180c24585f30d2a 0xdf40068043001e 0x3243e2400f803a 0xebc1518344803b))))))))) (q (q (q (q (q (q (q (q (w 0x214a00fc6c710a6 0x7c02983ab0616 0x27427980010a06 0x3f401387bf0016) (w 0x21dc064817701f2 0x13fc286864d0ab2 0x12442bd85730af2 0x6007800d0b46)) (q (w 0x2092007c00f0b45 0x96434d401f882e 0x8742a881b904ba 0x9e30985cb0bea) (w 0x9a021c417073d 0x343e7837d06fe 0x3c43b88850002 0x3e44e85a88003))) (q (q (w 0x29413787790575 0x1814013c88f00e2 0x6ea029c3e307e2 0x168a032c5f509b2) (w 0x9bc302405980b2 0x1c6006814f01ae 0x32041c00107d6 0x1c202cc88500b2)) (q (w 0x154c07e83af054a 0x41be86ad0a0a 0x1642fa86130192 0x1832032c88500ca) (w 0x14c306407187ca 0x1c6038860a80a7 0x222430683f10c09 0x34044c071029e)))) (q (q (q (w 0x19603288850002 0xfe00083eb007d 0xec1b583610ec1 0x3405f803f0b46) (w 0xfe1b781d28077 0x16440ed832300dd 0xfac32e826f0b96 0x4dc098813b007e)) (q (w 0x3419e803b01ea 0xee094800107c6 0x19401d80830c15 0x3d40c784088077) (w 0xee006803b00b2 0xfe01d80710001 0xfc04480531139 0xee01d8001001a))) (q (q (w 0xfe30583eb0c09 0xfc137840b1109 0xec00083e3001a 0x63c069889c80a7) (w 0x3419e8053111e 0x16601d800107c6 0x2272032c2550445 0x9e4448027029e)) (q (w 0x37444e8065015d 0x215c013829b006e 0x211c0db83b505ee 0xf8c01d805900a6) (w 0x619e800d0002 0x1822006c27f0de9 0xad2000c3670002 0x582013c2bf0062))))) (q (q (q (q (w 0xafa01dc27f107e 0x55c4304053830a 0x18142c2860c80b3 0xea032c37d0c16) (w 0x11c2a9864d0d52 0x9fc36483af0082 0x1be0c985208077 0x1dfa038c0b70e3d)) (q (w 0x8bc12d86ff076e 0x226221872c8107 0xb0c18e84591091 0xfd442540af832a) (w 0xd3c1cc829c817f 0xe40b940c7869a 0x181a069c3db07b2 0x1e0415640d78002))) (q (q (w 0x15e4286853901fa 0x4bc2c840d98af6 0xe343b740dd8b96 0x44617682c88203) (w 0x44e13784170789 0x49e225829307b1 0x4be07780e70011 0x5861da83fb07b1)) (q (w 0x5e603d803910b1 0x5ee0ab86990231 0x3ca0c7c3fb0781 0x13943bd40f38122) (w 0x64e26b84548323 0xa9a0d0c4250f55 0xa720d3c2e304fa 0x22c17541a985da)))) (q (q (q (w 0x13aa045c6610cae 0x7320dbc4d30f92 0x93425f406f80de 0x6ee12885268373) (w 0x1b8c1ed87e10e29 0x3b403e41c987f6 0xf640e08456839b 0x161c28a41d787ba)) (q (w 0x101c3c641db89fe 0x80e358833a83ef 0xb22111c22b1009 0xed4149848706ba) (w 0x206c197823c8453 0x90625184488467 0xad4126c8350d99 0x96e24485ae84b3))) (q (q (w 0xcea13ec0b10675 0x14444d42818772 0xa8e14980888507 0x1f42152c3df0c05) (w 0xbcc04342b184de 0x109c1de408f811e 0xac615886b88597 0x2c605880190e4d)) (q (w 0xb4607280eb0011 0xcac01180210675 0xd7c08082c88047 0xb22080c32b06ca) (w 0xbec1a542e386aa 0xbec1a842f387b2 0x1443b6430b85ee 0xcf602880d8863f)))))) (q (q (q (q (q (w 0xd43c6433f86ea 0xd0614986e6806b 0xae21a1c32f0f21 0xae6191829100ae) (w 0x2042134c2cd04d1 0xed40c743458716 0xdde1c98690831f 0xf02138c27104f9)) (q (w 0x9bc20986b90902 0xcec1d9801a86f7 0x25414084208037 0xecc08187a10012) (w 0x241d987a0812b 0x6a04ac095065e 0x126404a80b11056 0xd2c1b087868037))) (q (q (w 0x1daa04ac32b06d6 0x76c10440b18722 0x20f439a41db82be 0xede20d879c874b) (w 0xd2c05d82790775 0x1b221a5c32b0d7e 0xd2c1ba82830afa 0x2e600180b88697)) (q (w 0x8c21dcc2f50e25 0x1e0a1e3c0db01da 0x48e09d81230622 0x220a1bbc39906ed) (w 0x217c1d843cd884e 0xb9c401829c87a3 0xb9e0768352853b 0x106023804109e5)))) (q (q (q (w 0x9f613b832b04f9 0x21721f2c4291105 0xad21c5c2c70716 0xfae1b5826f0f0e) (w 0xfc61c18131075d 0xed41fe81c107b9 0x102e2298457051a 0x6d622383970369)) (q (w 0xa12151c3f90545 0xa1615382af0052 0x1fda0e6c13f0399 0x39c10b441b8706) (w 0xa2c00f442b83ca 0x9dc1ea401f80ba 0x1afc0488008887f 0x1c05c44478fda))) (q (q (w 0x11261bc83aa8173 0x115a228c4a30f25 0xffc42b44538386 0x68c41b4455876a) (w 0xfdc24841a3846a 0x11661488878846b 0x10cc1ab81c50591 0x1aac1de815305be)) (q (w 0x9cc004826f1112 0x11661fe83b508b2 0x7740fc821109f5 0x1c5c0e1821a8423) (w 0x1cac14d445d82da 0xbdc38a80e70592 0x1c1ee83db0436 0x121c372823b094e))))) (q (q (q (q (w 0x6641da81dd065e 0x2ac1084465832e 0x121c11e823708ca 0x8460ee83b5065e) (w 0x6bc11bc0ab03f9 0x5b40cd8153077e 0x5b610881dd076a 0x132c1df842908a5)) (q (w 0x85c243819b03ea 0x244049845d0436 0xf7417b821103ba 0x2461da816d07b6) (w 0x54c1df81af03f9 0x1b6424f82c88127 0x25c14d84870f2e 0x66c386845d01ce))) (q (q (w 0xf6c17b80910126 0x1c108816d07ba 0xb22048c1dd076a 0x121c19686910596) (w 0xa6c01b821b0476 0x1ea40cd81dd07ae 0x25e22183b50eba 0x5c415481710d85)) (q (w 0x24404b83dd02db 0x55c1544097876a 0x5b41ed41af8012 0xf020b6c091076a) (w 0x121c0a98093066e 0x86c38a84cb04aa 0x5c41ee803708ba 0x2440ee83b5035e)))) (q (q (q (w 0x109422c409382da 0x24c04b826f077a 0x6ba049c3b502da 0x8d2048c3b50122) (w 0x25e02883f70eaa 0x2440b6c29910f1 0x12a2048c3b50126 0x8ec218842d04aa)) (q (w 0xcc436f4093858a 0x86c01b88908423 0x7740ab8153109e 0x8f606b875a8477) (w 0x2441fd82a98c1e 0x1641ab86b2858b 0xdb411d810e8597 0xd7413a80930786))) (q (q (w 0x206c119821b0452 0x121c165800901ce 0xb1414c82930656 0x2440ee83b507a6) (w 0x2002087c6ed0127 0x1640fe84af05be 0x1324229422982ae 0xd4c1f0821b05f6)) (q (w 0x8a210dc0ef02e2 0x43c0044229816e 0xcac243821b0452 0x2441fc81dd076a) (w 0x90c0fe40938126 0x1d6c307410f82a6 0x8a614081fc8437 0x8ce25482c708ad))))))) (q (q (q (q (q (q (w 0xfec30780930479 0x90416440918122 0x151413240938896 0x18ea11dc1dd0df2) (w 0x1a441de423d891a 0x2e2132c4310483 0x9d6196833b06c6 0xb2214cc4df1041)) (q (w 0xb2e1af82c586ca 0x223a17dc26f07c9 0x2dc0bd433787fe 0x2261fc808882f7) (w 0x20a15cc4030571 0xa4c179408389ae 0x361f7800c85e7 0x72203ec13f00f9))) (q (q (w 0xfbc18f41c9876a 0xd76098886e863f 0xf4e2f383f30c6d 0x179a1e6c26d0799) (w 0x9221ebc61b07ee 0xf7c30a4249832a 0x63c1bd861f0c4a 0x55c13b80b707aa)) (q (w 0x1b3414b808886f7 0xb7c19680090592 0x2261da833b0686 0x1fa200dc0b30035) (w 0x10343f243dd871e 0xab413482aa87c3 0x128c1e682c884d3 0xf963fe85ea855b)))) (q (q (q (w 0x1662201c4190fc9 0xc0419187850096 0xa6c01b811e8833 0x1c5417b80810386) (w 0x3241be81da806f 0x128c1ca84d08103 0x243b18158823f 0xae417d888900c6)) (q (w 0x18cc1e983d704de 0x1f02031c5e707da 0x9cc004835703c2 0x1d4a0e1c32d076a) (w 0xdf42ea863f0f8e 0x18c15f41db86fe 0xf5c19183e304de 0x8435c406387a6))) (q (q (w 0xa441648009065a 0x19c15f82bb062a 0xf341378889014a 0x76c05084188573) (w 0xd8c1ab83550b86 0xbec44481570be2 0xc5416483210c56 0xab426741db879a)) (q (w 0x141412586ad0c7e 0x24430081d10792 0x18ac09d81db02b2 0xc8418a846908da) (w 0x9bc44182fb1112 0x16bc03185990096 0x179c1f686330572 0x76e1f183d307ae))))) (q (q (q (q (w 0xe5410781ed03d1 0x5643e085d5000a 0x9e40e1832d0c92 0x1ec22082ad0592) (w 0x22241da87cd02f2 0x166402583cd05f6 0x18cc15c85af00c6 0xf4c1eb85e707da)) (q (w 0x20e40e8400587c6 0x5e6253889e80f7 0x7140cd82c903c6 0xf3417d83b50eba) (w 0x1403d863e8387 0xae42d780630b32 0xfb431981c30c02 0xf8c1e983d70bce))) (q (q (w 0xd7c14482c8800b 0xf340ed80050c56 0xf5c1e983e304de 0x162f383ed0c66) (w 0xed434381c30069 0x18cc0028623051a 0xf8c1e983d707da 0x77410b40058bce)) (q (w 0x1ee02884f480c7 0xe7a0e1c15f05d1 0x71624087d10032 0x19aa01dc7f10075) (w 0xc0c1d741d180ee 0x78e163845083b7 0x117c231819f00dd 0x67e17c867880df)))) (q (q (q (w 0x11220f6c48d0bd5 0x12442bc85590d8e 0xed41fc87a8841f 0x14343788114842f) (w 0x8d443a857b013e 0xa0a107c137041e 0x108a144c13106fe 0x123431b42ad872e)) (q (w 0x78e1c881e28573 0x1d1a17cc6530e85 0xa2c15a42fb8096 0xc863e183d48607) (w 0x9021cac39905cd 0x2243d743af85be 0x2224137827303ea 0x2262af83fb076a))) (q (q (w 0x1b4c13b82df0f5d 0x2416fc3fb076a 0x20621e4c3b50d56 0xbc419243cd8866) (w 0x79419987c0864b 0xfec1da816d0e9e 0xf560f6861087a7 0xf5e2fa8091102a)) (q (w 0x24407a889d07a9 0x128c13282c887ab 0x1ba42d142658dca 0x1bba1eac3fb07aa) (w 0xc341fa845f0a6a 0x75c20f860504f2 0x113422788190816 0x183421a83b5032a)))))) (q (q (q (q (q (w 0x19ec1e443f98bb6 0xbcc1fc845704ca 0x1ba42d1832b108a 0x2441ea860702da) (w 0xfec1da80f10bea 0x8c0ac40f187ae 0x2443d7818f0356 0x8c13b812e8047)) (q (w 0x8441a284e682db 0x1f8c2af820d0d22 0x12941ed816d0046 0xed41fd83d90526) (w 0x11f42638714841b 0xefc40c83d3032a 0x1f8c04883fb076a 0x75c0ca87148423))) (q (q (w 0x182427187e1079a 0x1f8c185821105ba 0xed4011816d041a 0x17d4078809107f6) (w 0x8cc3d883c88047 0x5b60ca81970e2a 0xfec1da84e3079a 0x139a106c7e30122)) (q (w 0x832108c61f113a 0x5b440c420d85ba 0xed410884e3041a 0x2441fd86e90fc6) (w 0x5620b6c7e308f2 0x2443d781ab05be 0x138c30f41ab831e 0x12a41e4420d913a)))) (q (q (q (w 0xb0c16383cd032e 0xfec04883b50536 0x12940b881ab04de 0x6ac0b683db07b2) (w 0xed437487e3041a 0x3c4011809107f6 0x20540f840238bea 0x17d404885eb0046)) (q (w 0xc92011c5f5108a 0x1441a540f185b2 0xa220b8c30d02db 0x50408341978186) (w 0xdc0eb406d80da 0xaf4235879e806f 0x1b8c0fb81c1005e 0xbe1da80230402))) (q (q (w 0x1c1a083c1e1046d 0x344081404b8096 0x5dc247868881a3 0x79c3e04103900a) (w 0x37c00441ab8942 0x79e33687e28383 0x6a0f6c7fd03d9 0x7b424685eb0d6e)) (q (w 0x6e30481e70c22 0x7b62f5822d0abd 0x1e6200dc01b0b45 0x4b41d641c18382) (w 0x184c1e383750b96 0xa4c3ef82f50fce 0x8c1b0836b0592 0x7de195801b0206))))) (q (q (q (q (w 0x1842106c3210bd5 0x504382421186de 0x98c01b422d8252 0x172c1338663045a) (w 0xfd400185430d0a 0x20b4302868f061a 0x8c100860706fa 0x183408185db0746)) (q (w 0x6c3db83fb076a 0x181418681f6806f 0x8442db803705a6 0x157c33d823f0cfe) (w 0x123c30883fb0fc6 0x6c08180230402 0x12340f6401b8c1a 0x3543cc401b8036))) (q (q (w 0x7c435b40378382 0x168c00d8773102a 0x11340ff81468037 0x51e03c86448207) (w 0x50402a805f01a1 0x2ce05985ea80bf 0xbe203802f02c1 0x6ba068c0c90b99)) (q (w 0x5861978481080e 0x1e614880790575 0x101c240833502c2 0xa44137820282c3) (w 0x135c044416182c2 0x1f6c111802f0fb6 0x1e5a017c5eb02c2 0x78406987c10332)))) (q (q (q (w 0x8c10080090d1e 0x172a044c3fb076a 0x82427f8587059e 0x56c131860701a2) (w 0x216c14b81c9006a 0x1a441a0808902de 0xfec16f86cd066a 0x137c1d98613076a)) (q (w 0x88c00d80230402 0xd9c1b2835f0322 0x22630480358fc6 0xefc19a81ef0f81) (w 0xed425684b30f5e 0xcb41d740d187f6 0x54c0f781030126 0xc342c14093876a))) (q (q (w 0x1814306805107ea 0xfec049818f04ce 0x22400d87090f6e 0x34401a84e70692) (w 0x22611185db0fc6 0x9040cd81ef02f1 0x100422284670f56 0x1822049c217076a)) (q (w 0x1dec1a480930f6e 0xd42af8089102a 0x1f9a044c5eb005e 0x1e5c3e040d186ea) (w 0x240cc81e1065e 0xb24221885b01a6 0x8c10085df06f6 0x34e1da84010036)))))))) (q (q (q (q (q (q (q (w 0x34c3db84430125 0x10043bd84dd0932 0x1a42049c0350446 0x1f8c36684e70caa) (w 0x8a2069c3b507f6 0x40e266865908fe 0xd8c1b6809301a5 0x17ac01a808906de)) (q (w 0x2d42f5402f805e 0x2263ca82e2806b 0x1b8c0c087b902e5 0x8c10082f7089e) (w 0x1f02049c02f03d6 0xb2205ac32d093e 0x7a405a8241085a 0x34e19781aa816b))) (q (q (w 0xe0c12884c107e1 0x5be179871282c3 0x222436c80930e21 0x11542af83fb076a) (w 0x66400380b48127 0xed40eb84570536 0x5ac0698008816b 0x2d422785d90336)) (q (w 0xbc0f580230402 0x11541fd83b5102a 0x5ba049c093066e 0x1edc11880930656) (w 0x135c1da83fb0abe 0x8c10081e70fc6 0xbc0f5801b01ea 0x6c0f8802e8037)))) (q (q (q (w 0x1c3c28386468037 0xbe27888328047 0x17aa049c80b0f25 0x3941a640b58456) (w 0x14c05140d38666 0xac2029c31d04da 0x19c11f82390006 0x29413784130036)) (q (w 0xce019829e82d7 0xe5c32582f70d95 0x5ce2bf85ea82df 0x7cc04380310351) (w 0x17aa03bc19f00ee 0xe4414e41798e06 0x7842f54181858e 0x45e1138116831f))) (q (q (w 0x64621d81b308c5 0x6260c481f50319 0x17aa0a4c1490bd5 0x7e42f5418d83f6) (w 0x6ae11085ea8353 0x17aa0e0c1fd0bd5 0x2dc2f540ab8156 0x7260fa85ea816f)) (q (w 0x17aa0a6c14d0bd5 0x7742f541d7843a 0x7860f5824683bb 0x17aa0efc1df0bd5) (w 0x54c2f5414f829e 0x55e0ab85ea82a7 0x17aa0acc1eb02b1 0x1b142f541e78486))))) (q (q (q (q (w 0x7b637f85ea83d3 0x17aa0f7c22f0bd5 0x1b042f541f38aea 0x7de36785ea83eb) (w 0x17aa0fcc7230bd5 0x19942f540998132 0x7f639485ea83f7 0x1f420ffc4210bd5)) (q (w 0x1e242f5420383d6 0x87636a85ea8413 0x17aa110c6b10bd5 0x1a7c2f54085810a) (w 0x86610c85ea8447 0x1022114c2730bd5 0x7ac007422b83d6 0x16602c85ea801f))) (q (q (w 0x17aa0bdc17b0bd5 0xd0c2f540838106 0x24604885ea845b 0x17aa117c2990bd5) (w 0x6bc2f542318476 0x43e08785ea835f 0x2e2119c1eb04e9 0x1c42f540b983d6)) (q (w 0x18e03185ea80e3 0x17aa0e2c1eb0389 0x1ad42f5421f843e 0x41e08385ea846f) (w 0x17aa0f5c1eb0561 0x17c2f54217842e 0x40e08185ea80bf 0x1c4a0c4c1890bd5)))) (q (q (q (w 0xd9c308423b85fa 0x6bc24086b8847f 0xad415f80310442 0x1aa439d4241845a) (w 0x91e01686f68487 0x8f2131c32b0e7d 0xd7c16442658916 0xcac1a082ca84e7)) (q (w 0x109c20783bc84eb 0x53c1e2426d84da 0x1dc415f4289882e 0x72c2ab4291881e) (w 0xa66206867a852f 0x83a14dc4b70865 0x6c4012420f87ee 0x183a012c1550786))) (q (q (w 0xafc0aac4130916 0x6c6052806704de 0x55c02c829b0381 0x1aec00480250362) (w 0x120424282c30516 0x19c15f840f056e 0x86a012c26f014a 0xcb4164841306d6)) (q (w 0x19c13782bf004a 0xb541b94025814a 0xcb4012831300b3 0x1dc416b843282af) (w 0x9bc02186830296 0x10e012832d0902 0x55c056816b0479 0x10e24580430656)))))) (q (q (q (q (q (w 0x1a0c15d82d70221 0xcb4240826f082e 0x2b601280a500ce 0x120415d86d90221) (w 0x19c137804302aa 0x96052832d004a 0x94059816b0551 0x1cf2012c32b015a)) (q (w 0x122c0f94043862e 0x7c2033c26f004a 0x9bc0f982ed0e26 0x1c4c11e40ad804a) (w 0xaec209860e8223 0x24033805b015a 0x9bc0128271014a 0x104c1458110815b))) (q (q (w 0x19c05682bf056e 0x7cc052800900b6 0x96012827104de 0x16e09480330265) (w 0x19e23688090479 0x44c0c286fd0479 0x5c039848b00ce 0xb2419683610d72)) (q (w 0xad416a8323062a 0x103c012826f0576 0x1ce143871280cf 0x1a400b81c50d71) (w 0x60c0ac406984de 0x11b4249823c814b 0x5c01082bf078a 0x111c3fa840f04de)))) (q (q (q (w 0x14c0ac40178fea 0x103c3eb8499015e 0xafc00c823d0146 0xd541b980590146) (w 0x4041468073002e 0x122c033840f04de 0x21240528474802f 0x1dc401082f70472)) (q (w 0x204c21287130456 0x103c137826506c2 0x188401285ad00ce 0x8f200cc0170916) (w 0x122c137801910f6 0x109427084708033 0xacc17b84030692 0x6400d8239053e))) (q (q (w 0x103c1378067002e 0x9b429f8372802f 0x204c0f5848100ba 0xc05c82330d72) (w 0x103c012826f002e 0x2418a801e8007 0x9bc19782c90406 0xc541814017881e)) (q (w 0x2a400440198592 0xd8c00c80170d72 0x9bc207800306da 0x5c0348290802f) (w 0x103c137800306c6 0x6411480088007 0xdb435c83630902 0xc116840f006a))))) (q (q (q (q (w 0x8b4004401784de 0x9a00fc26f0006 0x7ea00cc019063a 0x7a010c2290902) (w 0xc010826f0032 0x12240024019881e 0x374421800590d6 0x7e12d81430066)) (q (w 0x18a42f2810d0bfd 0x181c2e085ad0c62 0xb1c00b8025003e 0xd6404d836106be) (w 0xed401383230602 0x1ae41e281c90796 0x8400487e90906 0xc1aa822d081e))) (q (q (w 0x7e00c832d04de 0xbea002c05b0009 0x164c2ef8829026a 0xc0412d80050b76) (w 0x18f409b8548800b 0x181c2e085ad0c52 0x7c23484cd000a 0xd7c1638017004a)) (q (w 0xd6435c809b06c2 0xed4013832306ae 0x103c01080090fd2 0x9bc0018355045a) (w 0x7e13c8019065a 0x4dc1d885070741 0x17042d686290bfe 0xf2c00280250c0e)))) (q (q (q (w 0x7c23683c50392 0xd7c1638017004a 0xd6435c809b06c2 0x120c01383230602) (w 0x8400487e9076a 0xc1aa822d081e 0x1600c832d04de 0x126423681c90789)) (q (w 0x11bc0c4401f8926 0xc401c80050512 0x840048027003e 0x6419686b9045a) (w 0x16137840f0006 0x48442681330b25 0x1e2c41440338252 0xcc07f87470a1a))) (q (q (w 0x1c3a01cc30104b6 0x165c01980538e02 0xe419485ad0c52 0xf402e802d0056) (w 0xed400f80050576 0xd841af8017004a 0xd641aa86b90136 0x9c1918301065a)) (q (w 0x8b401080190012 0x16137840f0006 0x179409b80530b59 0x17042d686290b2e) (w 0x724236868d0eb6 0x141cf83bd029e 0x26c01383010646 0xcb41b080090d72))))))) (q (q (q (q (q (q (w 0x5c010801906be 0x941378003045a 0x15c0214003881e 0x8240558008800b) (w 0x149428240178fea 0x7e0d580828033 0x13e2010c4d70fa9 0x5bc38940278052)) (q (w 0x66c0a981ec8053 0xae0d581f903ee 0x15bc2b986610321 0x6c1c5402d8aee) (w 0xe642885da8067 0x176a021c0030b49 0x2c01340538446 0x13b2005c2af054e))) (q (q (w 0x982013c0bd018a 0x1bc42244057889a 0x3fc07c86c7008e 0x176a023c50b0ab2) (w 0xdc40f0405b876e 0x6540cc80890592 0x64c17e87d9023e 0x3ca033c4d70036)) (q (w 0x7f40bc800901c6 0x1ce01886f680d3 0x6a2041c14f0bb5 0x414018834f090a) (w 0x57c172403181be 0x28e3f985da8113 0x173c2dd812b0b25 0xfa404440a58266)))) (q (q (q (w 0x2a60af86ea8113 0xfa428a8461079d 0x35417040ad886e 0x942fb40af8036) (w 0x2f60c585da8173 0x2172062c3990fd5 0x6c3a840d58036 0x3ce00d81b681bb)) (q (w 0x176a086c01f0431 0x5242ed411183aa 0x47e20a85da8227 0x176a090c41d0bb5) (w 0xffc2ed412b8822 0x50e20b85da8267 0x176a0a4c4050bb5 0x1ac2ed414b844a))) (q (q (w 0x18603085da80d7 0x176a02ec05d0bb5 0x75c2ed414d829a 0x54e0b185da829f) (w 0x176a0aac1650bb5 0x5442ed415782d2 0x5660b385da82a3 0x176a05ac0b50bb5)) (q (w 0x5dc0ba4163830e 0x59e04183c082cb 0x18120b4c6670931 0x4ac0b3416b804a) (w 0x5d605a849882cf 0x182a0bbc01b0c15 0x1e3c004418384ea 0xed420582f1028e))))) (q (q (q (q (w 0x51e146874b07fa 0x28a0b4c11f02d1 0x45c0044185816a 0xa208bc485065e) (w 0x54408c40298656 0x91a08cc133076a 0x4840ba4151851e 0xd3c13c80ac8243)) (q (w 0xcac3f680eb06ea 0x34613c80d0815b 0x5d61a8819f0249 0xa020c3c27703e9) (w 0x8dc059821f022e 0x1eec0044085810a 0x1d9400b41178796 0xcac03980c68313))) (q (q (w 0x6f40b240738036 0x794073842b042a 0x62e041821c82cb 0x58e10981a302c5) (w 0x221a0c8c1371131 0xf120a4c14902aa 0x20320aac12b0106 0xbdc0c9c38f07ba)) (q (w 0xe3c19587e709a6 0x8843ee8272832b 0x23407880868333 0x10d440f867d038e) (w 0x3c608981e8811b 0x18a089c14d0319 0x3be0a7815901de 0x3c60a781e701e1)))) (q (q (q (w 0x1c720acc06105a1 0x54c0fb418d82b6 0x954097821302e6 0x7740a780f10a8a) (w 0x54e09b830881e3 0x2ec1a882790485 0x82c392825e82e7 0x57c248857b09fe)) (q (w 0xe6c09885a28353 0x37402b84cc8363 0x190a02bc47f03be 0x5cc0d440dd83be) (w 0x143c09e417387da 0x46008802701ee 0x2cc25a80310419 0xc605d8206804f))) (q (q (w 0x13ac2458671004d 0x5bc3ad4027891e 0x122c0fa82db0592 0x9e01381810656) (w 0x2561b582ad0129 0xa52013c025004d 0x1b8430240eb81d6 0x15e42ac86090c1a)) (q (w 0x21dc07bc55b0922 0x123c27586090b46 0x201c3b3413d804e 0x2340ac812482df) (w 0xc3430584d3103e 0x23630486050c1a 0x1f1c088807702dd 0x16442e5808d0496)))))) (q (q (q (q (q (w 0x4ec38481310362 0x13fc2b780f70252 0x168c248857b0aee 0x156c09e86090bea) (w 0xada013c0270976 0x16434e800900ba 0x9ac104822d0d46 0x13ac0f1848b0592)) (q (w 0x123c0138263012a 0x9c24580f0804f 0x6d438840278eb6 0x394004405986d6) (w 0x7740a78112811b 0x136c3ad4095825e 0x9c0c987e705ee 0x122c00b40278656))) (q (q (w 0x9e19580270fd2 0x3c619587df0e25 0x1d6a07bc14d03fd 0x15c07b41258e26) (w 0x13ac32f8671006e 0xc41a9403781e2 0x112c14984ff01e6 0x168424881250af6)) (q (w 0x9c195848f006e 0x4c437040318916 0xde24885790ab2 0x18403a8111010d) (w 0x39417f8009064e 0x3ac08d811d0f8e 0x15e14983530896 0x181430680370c11)))) (q (q (q (w 0x112c07980570b96 0x9c39c832b024a 0x2dc04a40318062 0x3bc21580630012) (w 0x66201bc157029e 0x15e19583dd0682 0x1f040c780390011 0x49c1e086910946)) (q (w 0xf8c08c8083076a 0x122c01b80570062 0x1842013c32b004e 0x1224013803180b2) (w 0xde1108230804f 0x39c00480b70225 0x7740a780ef006e 0x4c41c38352806f))) (q (q (w 0xc34377833d04f2 0xb9a02bc5790a72 0x5cc317405980ee 0x9e413386f30bfa) (w 0x15cc1fb87e703ea 0x9c11a85790a72 0x122c308849d0b46 0x44186830480c3)) (q (w 0xcac08a8875067a 0x15ec28d850d07ee 0x1c22031c027046a 0x1842fa80630422) (w 0x3c430840618916 0x186302803100c2 0x168c11a80570c19 0xfdc07082010656))))) (q (q (q (q (w 0x1843028031004e 0x9c3f48016804f 0x1824244848b0656 0x9c1b3875a804f) (w 0x9c1cb80b0804f 0x1f72013c4890c22 0x16ba018c32b0166 0x4b42e5405786d6)) (q (w 0xe643e540618b6e 0x3b418c807f03a2 0x4cc1df4063827e 0x1de08f849480eb) (w 0x1e00d800702c9 0xcc41c980590399 0xe0c0dd4059827e 0x21e35782f480ff))) (q (q (w 0x10dc0af835b017d 0xcac1dc409587ea 0x13c0e580948163 0x5740d9817e809f) (w 0x38608f8492812b 0xc341e880bb0771 0x183444a88770656 0x39c27380e081cf)) (q (w 0x39e2d183a30c1e 0x39c30784d701c1 0x3441d340e783e2 0x143429b855d0dde) (w 0x22068c30d0a12 0xddc06980eb818a 0xcec1b785b30e26 0x2ec07d809b087e)))) (q (q (q (w 0x4c409b80d10162 0xcac186805102da 0xa2058c01b04f6 0x2c4306402989ae) (w 0x1bbc2aa83a68163 0x1bdc35f827906ea 0x1d042e440d3861a 0x1fb400480e50ba2)) (q (w 0x1d7c29d837509fe 0xcec097826710da 0x2ec07d809b087e 0x3440b6813101a6) (w 0xcac18680510036 0x2c415c801b04f6 0x2c630780e70b46 0x1812051c14b0145))) (q (q (w 0xe3416240b18162 0x2c444b81f081a3 0x34e1b381f08163 0x183a014c02903e1) (w 0x1bea072c0b102d2 0x71c03986f7033e 0xe64439856b017e 0x36c0a0817506ea)) (q (w 0x13c2e5824b0b22 0x89c2fa807f0386 0x6c305843704f6 0x2406f82f4809f) (w 0x125c273827d0e26 0x184c02780af0656 0x2c407280d30c12 0x183c014860d0c1e)))))))))) (q (q (q (w 0xbbc3f340298c0a 0xd8438983eb0f0e 0x1234209861106d6 0x7c2014c0290c1e) (w 0xa4307840d0f3a 0x1640ec807c8053 0x634045404f8726 0x16613f84370d52)) (q (w 0x422039c3b500e9 0x2a202ac0550d76 0x17f203ac3ef04fe 0x10e42dc407d8ae2) (w 0x1fe2df85bd0b8a 0x1824032c0650c25 0x183c00d80290c0e 0x168c32d801c8117))) (q (q (w 0x181c2fa817704fe 0x8ea00ec0290c1e 0x2841ae85d104ba 0xa4303801b001e) (w 0x21fa007c60f09ae 0x168c01d837506fe 0xf9c13f820109ae 0x183c303830d001e)) (w 0x1834045801d0052 0x1f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979533911),(1,1974473),(2,932355636938809479),(3,9187446923794593243177),(5,1012734087889932559898323886098),(6,99135717629532080812924953),(7,344405636707618245678419344829800295694365),(8,6003850750833714470338859465105429),(10,15237582624166085664855),(11,118210989965364),(12,1265568123831263254),(13,2040039),(15,1148557009911996468),(16,140204713124041),(17,4169401032363879858193),(18,1646745),(19,17114521721),(20,14429388853),(21,9335173999871111905332),(22,13909417050859064918063),(23,405366852517666820),(24,118211258556468),(25,1121520016971981000),(26,10537312308),(27,118209781334056),(28,8560329705974397984808),(31,126457259958377),(32,1787969185918369801),(33,132501352284184),(34,10330361346456203501573),(35,1062190940680626183650914017300),(37,257506036793998641153001570321),(39,40047658869512154904747417920039207057),(41,103366374359080),(42,6789122482486937526408),(43,112710143410200),(44,8377090783555639134359324038193225),(45,139104932995112),(46,110510113611816),(47,6789117975588439728180),(48,86871888371745),(49,72845713664078841734471825),(50,9372026979812280901719),(51,77078356174462168283209781),(52,616558824106055749874933071924),(53,84122371432488),(54,9187383872848443678865),(55,7464206541841990534444208680665104),(56,101167016222772),(57,129757875568680),(58,255041945181172799619887079432),(59,140754199969832),(60,8560329705973458960519),(61,29319919442325929816432660),(62,75264487527891005329907766),(63,628946083992553136999522557980),(64,314470925933356879279032705049),(65,11073388584),(66,136901479833652),(67,968389382498361476),(68,38387564200843728721879071),(69,9372026976513746206773),(70,968361341193601156),(71,7637744768020833730696),(72,15503646772),(73,77380661420845722727334087),(74,945875655210623438293335089160),(75,4464440867097980248089),(76,968361341596360756),(81,16711606312),(82,1008893188419747873),(83,119860794826897),(85,10000425012),(86,532362276675236118899892609065),(87,1121514518138265747),(89,10268876852),(90,136901613223976),(91,10000310324),(92,100065826373686),(94,8560118003803140194344),(98,118211392823431),(99,69521167673658756234920070),(104,123710025187543),(106,1121518367436030152),(107,16980295801),(108,62644372528673860516952405679890702344),(110,1017933926738911284),(112,17181909032),(116,100615985488004),(117,968387730009636996),(128,15101255881),(129,633902377916814773215571378228),(131,103365100068916),(133,1585336894333083680),(134,9408979025201693409332),(135,1139508573870653492),(138,10330505466592283009046),(139,7932928714643803881604),(143,16712015912),(144,136902686965800),(145,34155733495824480477560849),(149,16175145000),(161,15638011944),(163,9372026980363044200594),(164,1085494518957334568),(168,118210989990023),(169,12987016787980898770969),(170,1085497265722130472),(176,4685909887870237401113),(177,574461306762619314506298589224),(179,1085491768163991592),(180,16711360552),(181,1253448),(184,4361238033757600764634021211930649),(187,2039910),(188,1121500773102043188),(189,127555697942580),(193,15101255782),(194,16710533160),(195,118207768731700),(196,968389382095953972),(197,828762946682650664),(199,12013690932),(200,9372085469425919336473),(202,77380661330765482835902654),(203,29319661219451688064376857),(208,139104396042404),(209,12819341489),(210,4464621025928227135520),(211,108210962388052655999623236),(213,136901614297140),(215,1044959368162885684),(220,1720444884026351671),(223,38387564205347329960124424),(224,846774597487591476),(233,8486204919017993150497),(237,12986944728737727979552),(238,12282388532),(247,1153058409375260724),(248,2064437),(251,139100905914420),(254,1121500773101920308),(258,1396172513494884393),(263,314473343563527075668684939289),(264,1286268),(267,132506654711860),(278,13154541620),(279,1148554809278128180),(282,206716306792489),(283,136904768413748),(287,1843324),(288,1044949476249731124),(290,139100904914972),(292,138551150108828),(294,9298240004618700071108),(295,2576175538829538314154138227048489),(300,76171182117836390445662404),(308,99143871166973854233985028),(317,1080990367828746281),(321,240188780329932554224498057238),(322,6653437518339196800118881595760708),(331,2292184663456931943279523587686417),(332,140204713124081),(337,132506655056079),(338,628928550730809070446285496345),(342,140202699579596),(352,224306412503116),(360,118208171532420),(372,4685968447862754230310),(373,227054990180374),(380,572010482681241625),(381,36573843150775042707718161),(393,123709689569481),(397,1080990362527146057),(399,89464311009554755215458329),(415,62644230539395197696144454300842852377),(418,123709756727446),(419,103367843486942513972305945),(420,138553499181212),(443,122609976516767),(444,1783495277937418316),(458,7933045821429597528223),(461,122609975935006),(462,140204712911007),(466,4685981958111276490793),(468,633901772863275852881807720476),(477,257515709381291294091886379016),(488,3579028655863706599444),(495,3800421132487614603289),(496,16712081633),(498,140754199715892),(525,1585336894332592153),(540,4685981958111478079561),(543,14429618309),(547,122060220309636),(569,105015575683230),(571,3800421132487614603286),(604,17114800369),(606,4685968447312595968073),(610,3481959),(631,4685909874125201203225),(632,213861052039244),(635,15200626076827186176032),(636,224851335888900),(638,31435871731111196889497625),(640,188572754493472),(646,3547417),(651,3481897),(653,3547433),(655,222105241501740),(662,99136086609449551411879944),(667,3481929),(668,3514697),(670,222657145061452),(672,217709342736460),(675,31435871731111196889522201),(677,4685981958111478079520),(684,3514721),(688,1612398074985766950),(689,1035937873579024425),(695,3481969),(704,314470926191642825358326612016),(706,4685981958111276752969),(753,29319919505384022590332953),(816,3383679),(819,136901614051368),(820,101715094208552),(823,141303955292256),(825,141304358969468),(826,141303955308668),(829,140204713124072),(832,9408668240540568117398),(840,14631420101),(843,12618144960200965808201),(848,14631420061),(849,1687709),(851,1148557009912398008),(852,3383655),(854,15237582615368918556697),(859,136901614051380),(860,14094508180),(862,136904768167988),(863,14899929238),(867,1585320400316342304),(877,8855121781692070961176),(880,1585329197751541792),(882,140204578291884),(888,1787959290313760772),(894,16711753912),(900,85768416796697),(901,1585320401456832537),(903,10330613552982870097937),(905,2072782),(908,132506654916774),(909,9372026932528314458153),(919,131951059410985),(920,1080973869852729385),(925,13208337187766832390185),(934,99135754491495030974652441),(939,7932955736241568268447),(940,9298167939327006572692),(946,968389382095954055),(948,235851754373152),(955,1824027674583752780),(958,140204444623080),(959,1148557009912430780),(977,12986944728737324933137),(978,140204444491960),(990,6789226075724130082855),(992,137454457340082),(995,140200551743647),(1002,17181909193),(1004,1148557009912316094),(1011,14899929286),(1014,14899929223),(1015,1139543212446990500),(1018,14430052500),(1023,16980582641),(1041,31133418915280303409061913),(1043,76473745614119079718666312),(1063,105015642783903),(1074,1860043277261791305),(1076,140754199961753),(1080,13577312605488242360365),(1081,1860056472676524126),(1082,4464440851152645595156),(1089,132506990731460),(1099,2072672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544196,get4 s2544196 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544196 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x3e00781370b45 0x9fc17585530dc1 0x16cc1ce83a8803b 0x12ec00e80c90186) (w 0x16f42ce85bf09ae 0x183c01486070036 0x22c007859d0e12 0x5dc307400f8c0a)) (q (w 0x8143b4852a803b 0x3342e580670496 0x135c24b866908ee 0x22c30780290c0e) (w 0x742fa830d001e 0xf4047401d8c1a 0x14dc0d181ad0a5a 0x10bc29487130efe))) (q (q (w 0x19c12587c7040a 0x164413f84970cd2 0x184306860b0bea 0x6c00e81290272) (w 0x181c007808b09ae 0x21a42db860f0052 0x183c04584d7001e 0x152007c6090c0a)) (q (w 0x7c200ec06b0cce 0xa4303400f801e 0xee1be86128053 0x17ec1d580150aa5) (w 0x178c301860f0036 0x1560b585a2802b 0x2e42d040678542 0xec00a806680d7)))) (q (q (q (w 0x56306800f0052 0x168c030801d0b21 0xe942fa401d8252 0x1834309837d003a) (w 0x5409b813902ee 0x1f5200ac60f0052 0x183c00a801d8ce6 0x152c3054015801e)) (q (w 0x183c00d860d0c26 0xec00e860e8077 0x168c0368590803b 0x7409b813900c2) (w 0xa4007860f002a 0x8fc30485b7091a 0x14164400f891a 0x844007400586c2))) (q (q (w 0x131439d400f891a 0x760018604802b 0x7c430787ff001d 0xa609b8046801f) (w 0xee3d1837501b1 0x8d41fb833f0349 0x2c2984047861a 0xc3c01d400b850a)) (q (w 0x9e438c403b8276 0x99c0be809702b6 0x10940d08883028a 0x15ec28d805107ee) (w 0x9c3034061846a 0x13401d40678c26 0x14f201dc5790ab2 0x1b1c085877703b6))))) (q (q (q (q (w 0x1b64278756809b 0x3a045c3670c29 0x4e4026400f8916 0x61c0438712811f) (w 0x21e00786110656 0x21c04bc0d70c21 0x21600780848143 0x183430484390ce9)) (q (w 0x1ffc1b383e502ee 0x284303860f0c0a 0x3c3088025010e 0x66c00780dc804b) (w 0xa8c0a481670d22 0x21e00783b5042e 0x244031804f0d41 0xaea027c00f01da))) (q (q (w 0x5c0a1828f00ba 0x1ba02ec00f04de 0x6e4438851f011e 0x15cc3308437005a) (w 0x15dc2b785790ab2 0x942d1402d861a 0x3c19c81c080c7 0x23e02e860480df)) (q (w 0x63c08384b10f81 0x14bc02082688123 0xd4c278854104f2 0x42c363809f013a) (w 0xa41bb82d1034e 0x172c35485390ab2 0x124417c85730af2 0xfc3058609026e)))) (q (q (q (w 0xd9c02e832b048a 0x1bc13b8267010e 0x55409587ef0906 0x19c0078083084a) (w 0x3c048403f8002 0x10401c81ae8083 0xf8c18d83b500e6 0xe6007832b0106)) (q (w 0x2741c0802f0015 0xb408581a5013e 0x16dc38481530052 0x4306830d06de) (w 0x12442bc85590a72 0x184401f88970072 0x40338063011e 0x3c01b400b8c22))) (q (q (w 0x184406b800b0bea 0x9441c185808017 0x16a42cf8311086e 0x51c06286db0b12) (w 0x2ac389800507e6 0x9bc00b85ab0b4e 0x10c02b81010fea 0x184401285b10b4a)) (q (w 0x1632014c00f004e 0x1c4c00280c50e1e 0xdac13780170136 0x1e2016c00f0fea) (w 0x18bc1378017076a 0xf8c1f983ed0e62 0x4c407c4037801e 0x1fd4016809b0182)))))) (q (q (q (q (q (w 0x12442bd850d0c0a 0xbea016c01d006e 0x140628593014a 0x5c04d80350e26) (w 0x4043fa836b04de 0xb40458039801e 0x1844014801d006e 0x624035401d8016)) (q (w 0xa6007832b0b4a 0xe42fe80230b1d 0xdc04d8765000a 0x1fd41b5826f002e) (w 0x16007832b0006 0x56c38985610729 0x774195810f00da 0x158c24885730d52))) (q (q (w 0x143024023801e 0x2c00e80250052 0x83c2db40058c22 0x4408a401d86de) (w 0x15ec28d850d10ea 0x64400783f70922 0x7600e863502be 0x12442bc85590835)) (q (w 0x26c011402987ee 0x172c027870910ea 0x182c01d85910052 0x1244150832b0bea) (w 0x9c030801d07ee 0x1844002800b00c6 0x6308800100ce 0x18341b78709008d)))) (q (q (q (w 0x18c30880010656 0x184444b800b000a 0x3c0c24001812e 0x104c0a882ba800b) (w 0x3c1378017051e 0x1e00381168017 0x183a00bc0b7087d 0x183a00ec001000a)) (q (w 0x2c30240018002 0x8c0b8860c8047 0x9ec195836f0e12 0x225c00d800b0ffe) (w 0x7430880630002 0x8e35684f6803b 0xeec0ad803d0179 0x103411b402789fa))) (q (q (w 0xb600781208053 0x1a40fb81bd02c5 0x20c0ee80530316 0xde007811f016a) (w 0x9fc2fe8501068d 0xe61be81370b0a 0xe42fd80230c5d 0x12ec1be807f026e)) (q (w 0x8c337849a8047 0x5ec01680370c0a 0x2d408f805b06de 0x181c031801b004a) (w 0x3c3088001003a 0xde040860c8047 0x29c09b82970b1d 0xdbc1b083010b6a))))) (q (q (q (q (w 0x17f4137824107d2 0x8dc00785f700fa 0xde007803706fa 0x21cc03f85530e15) (w 0xdc209861906de 0xde1be84bb0036 0x29c06481230b29 0x90411b83610bf6)) (q (w 0x185c317826f0826 0x3c00d837d006e 0x4d40e5804a806f 0x29c064815f0b26) (w 0x8dc1b085bb0bf2 0x9bc209824106de 0x189c30a862507d2 0x3c1b3801b006e))) (q (q (w 0x6c1508064806f 0x94c01540398976 0x6ac03880e902f2 0xe242fc85cf03ba) (w 0x189c312858507be 0x8c3ff80370072 0x7430380630036 0x3c308800106ce)) (q (w 0x7bc15286348047 0x103402d82990c3a 0x3c00d800309c2 0x47c01688268057) (w 0x12a016c00f016a 0x4dc38d859b07d2 0x19ec2e280a70c72 0x104c120836f06c2)))) (q (q (q (w 0x57c302800f04de 0xb6016802b0192 0x104c11b867b0c05 0x7c2fb4037801e) (w 0xde00780370c3a 0xd9c31680210c29 0x185c01086348073 0x6c01b8039005a)) (q (w 0xf9c18680268043 0x1a9c2e28639026e 0x20c05a811f06de 0x9fc01580c907be) (w 0x7c2fa4027801e 0x8c01080270c26 0x74303861100c6 0x1da013c00f0002))) (q (q (w 0x7c2fc83df016a 0xd9c013862d09ae 0x184403180230042 0x3c000801d0c0e) (w 0x1f6412b810c804f 0x65c14185d106ea 0x17ec0e980c901c2 0x135c00f830d06de)) (q (w 0x9c31a86250c5e 0x18c011802b0042 0x6c303861106ce 0x3c012801d0002) (w 0x5a00ec4890003 0xd140684017801e 0x6407e401f8d7e 0x6602880c10262))))))) (q (q (q (q (q (q (w 0x156436383790e15 0x11400886f10a32 0x57c09b805101fe 0x73a008c00f07de) (w 0x1340ce830f0a46 0x25418f817f0762 0x143433085170aba 0x4dc02885050a12)) (q (w 0x3f2010c3ef02be 0x4dc02880210022 0x7600e860e8023 0xc400482ad0fd9) (w 0x168a010c00f015e 0x8e007840d0d7a 0x96056808d018d 0x10dc17482510b96))) (q (q (w 0x18141f7832b0036 0x168a013c17702be 0x9c30940218042 0x17d4011860d0042) (w 0x74002800b002e 0x12e435e85b08043 0x843034023881a 0x26407586a28043)) (q (w 0x9243724027801e 0x124c04984730206 0x6c1b484df032a 0x3c06a87e705ee) (w 0x16002801c8057 0x16dc013c0270b95 0x182c0af801109de 0x182430985f50c0a)))) (q (q (q (w 0x6c1f0877d002e 0x1034001845b0042 0xb63038005003a 0x174c2d9813702e1) (w 0x9400885be8063 0xcac27780270062 0x5c302801b04f6 0x460af801d0016)) (q (w 0xba412880250b9d 0x57c0088627086e 0x2c13d80170656 0x74a008c01d0036) (w 0xc340b88161004e 0x3d4008862f0c4a 0x181400d827b0656 0x4600e800b002e))) (q (q (w 0x10dc2e5825105d1 0x60c30682d102be 0x9ec00b8011003e 0x4600e801b0016) (w 0x1ea00cc019004d 0x26c1cd83750262 0xd2406a83550eb2 0xcac25583a30032)) (q (w 0x7400580170c0a 0xaa00cc0110002 0x7c309844705a2 0x4255803301a2) (w 0x2e00e80170016 0x2c30480190c15 0xb4010801b0022 0x181c2fa801d000a))))) (q (q (q (q (w 0x9041af83128017 0x3c00e826f0826 0x3c011801c8023 0x1ae404d83d0802f) (w 0x904180824d0902 0x4255826f0826 0x1ae200cc00f003a 0x5a42d1401f806a)) (q (w 0x4c1554021803a 0x14cc289804902fa 0x1a5c00a854c8027 0x13e41d383070582) (w 0x219421e85530026 0x57c13f837d097a 0x5c06580cf07de 0xc302802108ee))) (q (q (w 0x5600e81770016 0x414397803d00e9 0x168c05986b700be 0x3342e5800f02ee) (w 0x15418684770176 0x5dc00a860d0042 0x182a00ac01d0016 0x14302801787be)) (q (w 0x5400e801b0006 0x7c38440218016 0x104c00c82590902 0x7400084ab04de) (w 0x151c13c8605001e 0x3241ef860d07d2 0x14010800b002a 0x6637e801c802b)))) (q (q (q (w 0x7400d80150c15 0x13941f285a2802b 0x5c007801d0c12 0x6c0018605000a) (w 0x17c3974003803a 0x184c044824f0b96 0x168c05986b70f4a 0x5dc13f860d0002)) (q (w 0x14007801d00aa 0x1822000c0030c12 0xf7c001c6050022 0x54002800b0002) (w 0x17d400e801b0c16 0x4014801c8003 0x28c00e4005801e 0x460fe80088017))) (q (q (w 0x3c0d581dd000d 0x774038800b0c0e 0x3c00e80010356 0x1a040718010800f) (w 0x3c0d581dd04ba 0x6ac00c86048023 0x168a00ac00f003a 0x172a00bc01d010a)) (q (w 0x182c03288230022 0x1c00a80170036 0x77403880050032 0x4005801d0356) (w 0x1ef40094011801e 0xb34116802f0012 0x172c006874d04ce 0x1641c483850a66)))))) (q (q (w 0x9fc0288585037e 0x6413d80030c26 0x183400381770036 0x1c400585a3000a) (w 0x21400881ab03ba 0xe007801d0002 0x44001822f0c11 0x7801d0002)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h58 h59 h64 h96 h106 h108 h110 h114 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2544196 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1341,Z2678,Z4063⟩,⟨Z343,Z1785,(R u121 Z2942 121),Z343⟩,⟨(R Z613 u108 108),Z2011,Z3341,(R Z613 u108 108)⟩,⟨Z1017,Z2390,Z3880,Z1017⟩⟩,⟨⟨(R u65 Z69 65),Z1424,Z2768,Z4130⟩,⟨Z471,Z1818,(R u121 Z3138 121),Z471⟩,⟨Z772,Z2054,Z3545,Z772⟩,⟨(R u85 Z1103 85),Z2430,Z3924,(R u85 Z1103 85)⟩⟩,⟨⟨Z150,Z1533,Z2837,Z150⟩,⟨Z518,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z3234 u59 59) u61 61) u64 64),Z518⟩,⟨Z808,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3665,Z808⟩,⟨(R u85 Z1168 85),(R (R u114 Z2591 114) u122 122),Z3958,(R u85 Z1168 85)⟩⟩,⟨⟨Z179,(R Z1600 u96 96),(R Z2881 u64 64),Z179⟩,⟨Z548,(R u110 (R u101 Z1940 101) 110),Z3301,Z548⟩,⟨(R Z957 u17 17),(R u110 (R u106 Z2361 106) 110),Z3787,(R Z957 u17 17)⟩,⟨(R u121 Z1271 121),(R Z2646 u123 123),Z4027,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2682,(R (R Z4070 u32 32) u96 96)⟩,⟨Z401,Z1797,(R u58 (R u57 Z2947 57) 58),Z401⟩,⟨(R Z617 u108 108),Z2025,Z3436,(R Z617 u108 108)⟩,⟨Z1038,Z2401,Z3895,Z1038⟩⟩,⟨⟨(R u1 Z92 1),Z1434,(R u114 Z2792 114),Z4138⟩,⟨(R u106 Z492 106),(R Z1840 u44 44),(R Z3155 u117 117),(R u106 Z492 106)⟩,⟨Z777,Z2063,Z3577,Z777⟩,⟨(R u85 Z1108 85),(R (R Z2457 u44 44) u46 46),Z3933,(R u85 Z1108 85)⟩⟩,⟨⟨Z157,(R Z1550 u96 96),Z2841,Z157⟩,⟨Z522,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3251,Z522⟩,⟨Z920,Z2207,Z3716,Z920⟩,⟨Z1189,(R (R Z2615 u49 49) u59 59),Z3965,Z1189⟩⟩,⟨⟨Z183,(R (R (R Z1737 u33 33) u42 42) u50 50),Z2888,Z183⟩,⟨Z555,(R u37 Z1971 37),(R Z3315 u96 96),Z555⟩,⟨Z971,(R u110 (R u106 Z2368 106) 110),Z3825,Z971⟩,⟨(R Z1282 u81 81),Z2654,Z4034,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1375,(R u114 Z2686 114),(R (R Z4077 u32 32) u96 96)⟩,⟨(R u65 Z434 65),Z1801,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R u65 Z434 65)⟩,⟨(R Z669 u69 69),Z2031,Z3505,(R Z669 u69 69)⟩,⟨(R u21 Z1044 21),Z2420,(R (R Z3903 u32 32) u96 96),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1441 u96 96),(R u114 Z2798 114),Z4151⟩,⟨(R u106 Z500 106),Z1845,Z3193,(R u106 Z500 106)⟩,⟨Z784,(R u121 Z2102 121),Z3651,Z784⟩,⟨(R u85 Z1112 85),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3939,(R u85 Z1112 85)⟩⟩,⟨⟨Z161,Z1572,Z2852,Z161⟩,⟨Z539,(R u37 Z1911 37),(R Z3260 u123 123),Z539⟩,⟨(R u114 Z925 114),(R (R Z2221 u108 108) u123 123),Z3756,(R u114 Z925 114)⟩,⟨Z1215,Z2626,Z3974,Z1215⟩⟩,⟨⟨Z187,(R u106 Z1753 106),Z2906,Z187⟩,⟨Z559,(R u101 Z1987 101),Z3319,Z559⟩,⟨Z982,(R u110 Z2375 110),Z3830,Z982⟩,⟨Z1319,Z2664,Z4048,Z1319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1392 u123 123),Z2690,Z4110⟩,⟨Z455,Z1811,(R (R (R Z3102 u108 108) u122 122) u123 123),Z455⟩,⟨(R u110 Z717 110),Z2047,Z3514,(R u110 Z717 110)⟩,⟨(R u85 Z1066 85),Z2426,Z3916,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1487 85),Z2814,Z4164⟩,⟨Z506,Z1867,(R Z3206 u122 122),Z506⟩,⟨Z792,(R u110 (R u106 Z2161 106) 110),Z3658,Z792⟩,⟨(R u85 Z1156 85),(R u114 Z2583 114),Z3949,(R u85 Z1156 85)⟩⟩,⟨⟨Z175,Z1596,(R Z2858 u117 117),Z175⟩,⟨Z544,(R u101 Z1935 101),Z3292,Z544⟩,⟨(R Z930 u81 81),(R u110 (R u101 Z2311 101) 110),Z3762,(R Z930 u81 81)⟩,⟨Z1224,(R Z2641 u123 123),Z4018,Z1224⟩⟩,⟨⟨(R Z298 u69 69),Z1765,Z2910,(R Z298 u69 69)⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1997 101),Z3327,(R (R Z588 u28 28) u44 44)⟩,⟨Z995,Z2385,Z3863,Z995⟩,⟨(R Z1337 u122 122),(R u114 Z2674 114),Z4056,(R Z1337 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1358,Z2679,Z4064⟩,⟨Z344,(R Z1788 u33 33),(R u121 Z2943 121),Z344⟩,⟨(R Z614 u108 108),Z2016,Z3352,(R Z614 u108 108)⟩,⟨Z1027,Z2392,Z3881,Z1027⟩⟩,⟨⟨(R u65 Z71 65),Z1428,(R (R Z2778 u50 50) u53 53),Z4131⟩,⟨Z488,Z1825,(R u121 Z3143 121),Z488⟩,⟨Z773,Z2056,Z3550,Z773⟩,⟨(R u85 Z1104 85),Z2435,(R (R Z3925 u32 32) u96 96),(R u85 Z1104 85)⟩⟩,⟨⟨Z151,Z1544,Z2838,Z151⟩,⟨Z519,(R u101 Z1889 101),(R (R Z3236 u59 59) u64 64),Z519⟩,⟨(R Z829 u96 96),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3668,(R Z829 u96 96)⟩,⟨(R u85 Z1170 85),(R (R u114 Z2592 114) u122 122),Z3959,(R u85 Z1170 85)⟩⟩,⟨⟨Z180,(R Z1601 u96 96),(R Z2884 u64 64),Z180⟩,⟨Z550,(R u37 Z1959 37),Z3302,Z550⟩,⟨Z967,(R u110 (R u106 Z2362 106) 110),Z3789,Z967⟩,⟨(R u121 Z1274 121),Z2647,Z4030,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1366 u28 28) u59 59),Z2683,(R (R Z4072 u32 32) u96 96)⟩,⟨Z403,Z1798,(R u58 (R u57 Z2950 57) 58),Z403⟩,⟨Z645,Z2026,Z3437,Z645⟩,⟨Z1039,Z2409,Z3896,Z1039⟩⟩,⟨⟨(R u65 Z115 65),Z1435,Z2794,Z4139⟩,⟨(R u106 Z495 106),(R Z1842 u44 44),Z3158,(R u106 Z495 106)⟩,⟨Z779,(R u121 (R u106 Z2093 106) 121),Z3578,Z779⟩,⟨(R u85 Z1109 85),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3936,(R u85 Z1109 85)⟩⟩,⟨⟨Z158,Z1553,Z2849,Z158⟩,⟨Z528,Z1905,Z3252,Z528⟩,⟨(R u114 Z922 114),(R (R Z2217 u108 108) u123 123),Z3719,(R u114 Z922 114)⟩,⟨Z1201,(R (R Z2616 u49 49) u59 59),(R (R Z3966 u32 32) u96 96),Z1201⟩⟩,⟨⟨Z184,(R u106 Z1749 106),Z2893,Z184⟩,⟨Z556,Z1983,(R Z3316 u96 96),Z556⟩,⟨Z972,(R u110 (R u106 Z2372 106) 110),Z3826,Z972⟩,⟨Z1288,Z2655,(R (R Z4035 u32 32) u96 96),Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1389 u123 123),(R u114 Z2687 114),(R (R Z4078 u32 32) u96 96)⟩,⟨(R u65 Z441 65),Z1808,(R (R (R Z3099 u108 108) u122 122) u123 123),(R u65 Z441 65)⟩,⟨Z671,Z2042,Z3508,Z671⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2421,Z3909,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1442 u96 96),(R Z2803 u117 117),Z4152⟩,⟨(R u106 Z501 106),Z1851,(R u110 Z3198 110),(R u106 Z501 106)⟩,⟨Z786,(R u121 Z2106 121),Z3652,Z786⟩,⟨(R u21 Z1131 21),(R u110 Z2477 110),Z3940,(R u21 Z1131 21)⟩⟩,⟨⟨Z164,Z1591,(R Z2853 u117 117),Z164⟩,⟨Z541,(R u101 Z1932 101),(R Z3262 u123 123),Z541⟩,⟨(R u114 Z927 114),(R Z2222 u123 123),Z3758,(R u114 Z927 114)⟩,⟨Z1218,Z2630,Z3977,Z1218⟩⟩,⟨⟨Z188,(R u114 Z1754 114),Z2907,Z188⟩,⟨Z560,(R u101 Z1988 101),Z3321,Z560⟩,⟨(R Z983 u81 81),(R u110 Z2379 110),Z3858,(R Z983 u81 81)⟩,⟨Z1325,Z2665,Z4049,Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1393 u123 123),Z2691,Z4112⟩,⟨Z459,(R Z1813 u97 97),(R (R Z3104 u108 108) u122 122),Z459⟩,⟨Z756,Z2048,Z3515,Z756⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2427,Z3917,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z139,(R u85 Z1488 85),Z2815,Z4165⟩,⟨Z512,(R Z1868 u108 108),Z3211,Z512⟩,⟨Z795,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3660,Z795⟩,⟨(R u85 Z1157 85),(R u114 Z2586 114),Z3952,(R u85 Z1157 85)⟩⟩,⟨⟨Z176,Z1597,Z2859,Z176⟩,⟨Z545,(R u110 (R u101 Z1936 101) 110),Z3293,Z545⟩,⟨Z936,(R u101 Z2317 101),Z3763,Z936⟩,⟨Z1227,(R Z2642 u123 123),(R (R Z4019 u32 32) u96 96),Z1227⟩⟩,⟨⟨Z331,Z1770,(R u121 Z2939 121),Z331⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1998 101),Z3328,(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1011 u28 28),Z2387,Z3864,(R Z1011 u28 28)⟩,⟨(R Z1338 u122 122),(R u114 Z2675 114),Z4058,(R Z1338 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2680,(R (R Z4067 u32 32) u96 96)⟩,⟨Z346,(R Z1791 u33 33),(R u121 Z2944 121),Z346⟩,⟨(R Z615 u108 108),Z2017,Z3432,(R Z615 u108 108)⟩,⟨Z1029,Z2394,Z3883,Z1029⟩⟩,⟨⟨Z87,Z1429,(R u114 Z2790 114),Z4134⟩,⟨(R u106 Z489 106),Z1837,(R u121 Z3144 121),(R u106 Z489 106)⟩,⟨Z775,Z2058,Z3572,Z775⟩,⟨(R u85 Z1105 85),Z2444,Z3928,(R u85 Z1105 85)⟩⟩,⟨⟨Z155,Z1545,Z2839,Z155⟩,⟨Z520,(R u101 Z1891 101),(R (R Z3237 u59 59) u61 61),Z520⟩,⟨Z883,(R (R Z2195 u44 44) u59 59),Z3670,Z883⟩,⟨(R u85 Z1171 85),(R (R u114 Z2593 114) u122 122),Z3960,(R u85 Z1171 85)⟩⟩,⟨⟨Z181,(R Z1603 u96 96),(R Z2885 u64 64),Z181⟩,⟨Z551,(R u37 Z1960 37),Z3307,Z551⟩,⟨Z969,(R u110 (R u106 Z2366 106) 110),Z3816,Z969⟩,⟨(R u121 Z1277 121),Z2652,Z4031,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1369,(R u114 Z2684 114),(R (R Z4075 u32 32) u96 96)⟩,⟨Z404,Z1799,(R u58 (R u57 Z2953 57) 58),Z404⟩,⟨Z647,Z2028,Z3439,Z647⟩,⟨Z1040,Z2413,Z3897,Z1040⟩⟩,⟨⟨(R u65 Z116 65),Z1436,(R u114 Z2796 114),Z4140⟩,⟨(R u106 Z498 106),(R Z1843 u44 44),(R u110 Z3187 110),(R u106 Z498 106)⟩,⟨Z781,(R u121 (R u106 Z2096 106) 121),Z3579,Z781⟩,⟨(R u85 Z1110 85),(R (R Z2459 u46 46) u64 64),Z3937,(R u85 Z1110 85)⟩⟩,⟨⟨Z159,Z1566,Z2850,Z159⟩,⟨Z531,(R u37 Z1906 37),(R Z3258 u123 123),Z531⟩,⟨Z923,(R (R Z2219 u108 108) u123 123),Z3721,Z923⟩,⟨(R Z1203 u32 32),(R (R Z2618 u49 49) u59 59),Z3971,(R Z1203 u32 32)⟩⟩,⟨⟨Z185,(R u114 Z1750 114),Z2899,Z185⟩,⟨Z557,(R u101 Z1985 101),Z3317,Z557⟩,⟨Z980,(R u110 (R u106 Z2373 106) 110),Z3828,Z980⟩,⟨Z1315,Z2656,Z4038,Z1315⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1390 u123 123),(R u114 Z2688 114),Z4105⟩,⟨(R u65 Z446 65),Z1809,(R (R Z3100 u122 122) u123 123),(R u65 Z446 65)⟩,⟨(R u110 Z713 110),Z2043,Z3510,(R u110 Z713 110)⟩,⟨(R u85 Z1060 85),Z2424,Z3911,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1475 85),Z2806,Z4153⟩,⟨(R u106 Z504 106),(R Z1865 u108 108),(R u110 Z3200 110),(R u106 Z504 106)⟩,⟨Z788,(R u110 (R u106 Z2148 106) 110),Z3654,Z788⟩,⟨(R u21 Z1133 21),(R u121 (R u114 Z2516 114) 121),Z3945,(R u21 Z1133 21)⟩⟩,⟨⟨Z172,Z1592,(R Z2855 u117 117),Z172⟩,⟨Z542,(R u110 (R u101 Z1933 101) 110),(R Z3263 u123 123),Z542⟩,⟨(R u114 Z928 114),(R u110 (R u101 Z2304 101) 110),Z3760,(R u114 Z928 114)⟩,⟨Z1220,Z2636,Z3979,Z1220⟩⟩,⟨⟨Z285,(R u114 (R u106 Z1755 106) 114),Z2908,Z285⟩,⟨Z565,(R u101 Z1995 101),Z3322,Z565⟩,⟨(R Z985 u81 81),Z2382,Z3861,(R Z985 u81 81)⟩,⟨Z1328,Z2666,(R (R Z4050 u32 32) u96 96),Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1422,Z2693,Z4113⟩,⟨Z460,(R Z1814 u97 97),(R u121 Z3132 121),Z460⟩,⟨Z767,Z2049,Z3517,Z767⟩,⟨(R u21 Z1077 21),Z2428,Z3918,(R u21 Z1077 21)⟩⟩,⟨⟨Z141,(R u85 Z1490 85),Z2823,Z4166⟩,⟨Z515,(R Z1869 u108 108),(R (R (R Z3232 u59 59) u61 61) u64 64),Z515⟩,⟨Z804,Z2170,Z3661,Z804⟩,⟨(R u85 Z1166 85),(R (R u114 Z2588 114) u122 122),Z3954,(R u85 Z1166 85)⟩⟩,⟨⟨Z177,Z1598,Z2869,Z177⟩,⟨Z546,(R u101 Z1937 101),Z3295,Z546⟩,⟨Z943,(R u101 Z2322 101),Z3764,Z943⟩,⟨(R u121 Z1265 121),(R Z2644 u123 123),Z4022,(R u121 Z1265 121)⟩⟩,⟨⟨Z334,Z1771,(R u121 Z2940 121),Z334⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z2000 101),Z3335,(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1013 u28 28),Z2388,Z3866,(R Z1013 u28 28)⟩,⟨(R Z1339 u122 122),(R u114 Z2676 114),Z4061,(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2681,(R (R Z4069 u32 32) u96 96)⟩,⟨Z400,Z1796,(R (R (R u121 Z2945 121) u122 122) u123 123),Z400⟩,⟨(R Z616 u108 108),Z2022,Z3434,(R Z616 u108 108)⟩,⟨Z1037,Z2399,Z3886,Z1037⟩⟩,⟨⟨(R u1 Z91 1),Z1430,(R u114 Z2791 114),Z4137⟩,⟨Z491,(R Z1839 u44 44),(R u121 Z3150 121),Z491⟩,⟨Z776,Z2062,Z3575,Z776⟩,⟨(R u85 Z1107 85),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3931,(R u85 Z1107 85)⟩⟩,⟨⟨Z156,(R Z1547 u96 96),Z2840,Z156⟩,⟨Z521,(R u101 Z1895 101),Z3239,Z521⟩,⟨(R (R Z908 u17 17) u50 50),(R (R Z2196 u41 41) u59 59),Z3680,(R (R Z908 u17 17) u50 50)⟩,⟨Z1182,Z2594,Z3964,Z1182⟩⟩,⟨⟨Z182,Z1712,Z2887,Z182⟩,⟨Z554,(R u37 Z1961 37),(R Z3314 u96 96),Z554⟩,⟨Z970,(R u110 (R u106 Z2367 106) 110),Z3820,Z970⟩,⟨(R u121 Z1280 121),Z2653,Z4032,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1372,(R u114 Z2685 114),(R (R Z4076 u32 32) u96 96)⟩,⟨Z405,Z1800,Z3052,Z405⟩,⟨(R Z668 u69 69),Z2029,Z3488,(R Z668 u69 69)⟩,⟨Z1041,Z2414,Z3902,Z1041⟩⟩,⟨⟨(R u65 Z117 65),Z1440,(R u114 Z2797 114),Z4150⟩,⟨Z499,(R Z1844 u44 44),(R u110 Z3192 110),Z499⟩,⟨Z782,(R u121 (R u106 Z2100 106) 121),Z3632,Z782⟩,⟨(R u85 Z1111 85),(R (R Z2460 u44 44) u64 64),Z3938,(R u85 Z1111 85)⟩⟩,⟨⟨Z160,Z1571,Z2851,Z160⟩,⟨Z532,(R u37 Z1908 37),(R Z3259 u123 123),Z532⟩,⟨(R u114 Z924 114),(R (R Z2220 u108 108) u123 123),Z3722,(R u114 Z924 114)⟩,⟨(R Z1206 u32 32),(R Z2619 u59 59),Z3972,(R Z1206 u32 32)⟩⟩,⟨⟨Z186,(R u114 (R u106 Z1752 106) 114),Z2901,Z186⟩,⟨Z558,(R u101 Z1986 101),Z3318,Z558⟩,⟨Z981,(R u110 (R u106 Z2374 106) 110),Z3829,Z981⟩,⟨Z1316,Z2657,Z4043,Z1316⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1391 u123 123),(R u114 Z2689 114),Z4107⟩,⟨(R u65 Z447 65),Z1810,(R (R (R Z3101 u108 108) u122 122) u123 123),(R u65 Z447 65)⟩,⟨(R u110 Z715 110),Z2044,Z3512,(R u110 Z715 110)⟩,⟨(R u85 Z1062 85),Z2425,Z3915,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1482 85),Z2811,Z4163⟩,⟨(R u106 Z505 106),(R Z1866 u108 108),(R u110 Z3204 110),(R u106 Z505 106)⟩,⟨Z790,(R u106 Z2152 106),Z3656,Z790⟩,⟨(R u21 Z1142 21),(R u114 Z2580 114),(R (R Z3946 u32 32) u96 96),(R u21 Z1142 21)⟩⟩,⟨⟨Z174,Z1595,(R Z2856 u117 117),Z174⟩,⟨Z543,(R u101 Z1934 101),Z3291,Z543⟩,⟨(R u114 Z929 114),(R u110 (R u101 Z2310 101) 110),Z3761,(R u114 Z929 114)⟩,⟨Z1221,Z2639,Z4017,Z1221⟩⟩,⟨⟨Z287,(R u114 (R u106 Z1758 106) 114),Z2909,Z287⟩,⟨Z567,(R u101 Z1996 101),Z3325,Z567⟩,⟨Z989,Z2383,Z3862,Z989⟩,⟨(R Z1336 u122 122),Z2667,Z4053,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1423,Z2753,Z4124⟩,⟨Z470,(R Z1817 u97 97),(R u121 Z3137 121),Z470⟩,⟨Z771,Z2050,Z3524,Z771⟩,⟨(R u21 Z1080 21),Z2429,Z3919,(R u21 Z1080 21)⟩⟩,⟨⟨Z149,(R u85 Z1493 85),(R Z2832 u53 53),Z4167⟩,⟨Z516,(R Z1870 u108 108),(R (R (R Z3233 u59 59) u61 61) u64 64),Z516⟩,⟨Z805,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3663,Z805⟩,⟨(R u85 Z1167 85),(R (R u114 Z2589 114) u122 122),Z3957,(R u85 Z1167 85)⟩⟩,⟨⟨Z178,Z1599,(R Z2880 u64 64),Z178⟩,⟨Z547,(R u110 (R u101 Z1939 101) 110),Z3296,Z547⟩,⟨Z945,(R u110 (R u106 Z2356 106) 110),Z3784,Z945⟩,⟨(R u121 Z1268 121),(R Z2645 u123 123),Z4025,(R u121 Z1268 121)⟩⟩,⟨⟨Z335,Z1773,(R u121 Z2941 121),Z335⟩,⟨(R (R Z591 u28 28) u44 44),Z2009,Z3339,(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1014 u28 28),Z2389,Z3868,(R Z1014 u28 28)⟩,⟨(R Z1340 u122 122),(R u114 Z2677 114),Z4062,(R Z1340 u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
