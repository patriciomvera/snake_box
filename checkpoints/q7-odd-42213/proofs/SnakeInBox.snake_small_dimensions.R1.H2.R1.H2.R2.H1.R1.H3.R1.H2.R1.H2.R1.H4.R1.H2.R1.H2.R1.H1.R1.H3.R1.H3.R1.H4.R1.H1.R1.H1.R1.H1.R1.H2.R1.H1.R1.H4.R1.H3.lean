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
private def s2544196 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3375485) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10805813401) (lf 1679557) (lf 909419)) (node (node (lf 110510650499205) (lf 139648446742556) (lf 110510650499205) (lf 110510650499205)) (lf 97318121808009) (lf 1941709) (lf 8892402629997261095088)) (node (node (lf 12147925139) (lf 126455917625396) (lf 12147925139) (lf 12147925139)) (lf 132503030849705) (lf 1540282755446259734) (lf 17249050873)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (lf 12685058221) (lf 193520556818464) (lf 3391803))) (node (node (node (lf 4630683653) (lf 98965710602256) (lf 4630683653) (lf 4630683653)) (lf 29140078370853) (lf 127007083520135) (lf 16980484301)) (node (node (lf 95117487743109) (lf 139648580960286) (lf 95117487743109) (lf 95117487743109)) (lf 1532079) (lf 14966972559) (lf 17181909224)) (node (node (lf 30238247673863) (lf 136351656640566) (lf 30238247673863) (lf 30238247673863)) (lf 12148170899) (lf 1843419) (lf 3350935)) (node (node (lf 33537319477269) (lf 139654620758136) (lf 33537319477269) (lf 33537319477269)) (lf 69823216607263) (lf 1892455) (lf 3244363))) (node (node (node (lf 79187223900077411688054791) (lf 10939990040) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 56628003282983) (lf 12101532530700077006856) (lf 140203907735759)) (node (node (lf 113810124955783) (lf 15435874339) (lf 113810124955783) (lf 113810124955783)) (lf 12684992677) (lf 123709085573321) (lf 16980598973)) (node (node (lf 118207768879239) (lf 16643981379) (lf 118207768879239) (lf 118207768879239)) (lf 170428463505446) (lf 53332690001999) (lf 3490073)) (node (lf 86441664369572614550765582) (lf 140200551768223) (lf 62129454243913) (lf 3440993))) (node (node (node (lf 40133852209157) (lf 86871887822876) (lf 40133852209157) (lf 40133852209157)) (lf 127005875298439) (lf 1695939) (lf 62129722499121)) (node (node (lf 12013723795) (lf 13087604776) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 8265082710607389065360) (lf 1153061709118554334)) (node (node (lf 18143619768341) (lf 126458199326806) (lf 18143619768341) (lf 18143619768341)) (lf 12819325083) (lf 123710025097375) (lf 3162411)) (node (lf 18144022437905) (lf 140750106263712) (lf 136904835915977) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (lf 10805780625) (lf 47834058006599) (lf 2056427)) (node (node (lf 92919001391241) (lf 98966650126366) (lf 92919001391241) (lf 92919001391241)) (lf 1044931881915957412) (lf 5436465223) (lf 2056419)) (node (node (lf 10268876933) (lf 136351522422836) (lf 10268876933) (lf 10268876933)) (lf 11879686313) (lf 118211594469526) (lf 17249018097)) (node (node (lf 102815008792731) (lf 16107044971) (lf 102815008792731) (lf 102815008792731)) (lf 16980091053) (lf 17248821457) (lf 3342661))) (node (node (node (lf 11074084997) (lf 109960827043856) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 127008023044231) (lf 1957999)) (node (node (lf 918828892453732493) (lf 12080930868) (lf 918828892453732493) (lf 918828892453732493)) (lf 1053944579064430754) (lf 53331750412361) (lf 17181909224)) (node (node (lf 47832446984211) (lf 13423370312) (lf 47832446984211) (lf 47832446984211)) (lf 6863008549520194945170) (lf 1843405) (lf 3547567)) (node (lf 10478020867438799912972) (lf 12819292335) (lf 13208364209916567142438) (lf 3359055))) (node (node (node (lf 13355786375) (lf 10201096216) (lf 13355786375) (lf 13355786375)) (lf 56628540137479) (lf 128107132035209) (lf 140203773452463)) (node (node (lf 82209907429036952849072136) (lf 1925283) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906349229) (lf 123709085573265) (lf 16980484285)) (node (node (lf 118209782145171) (lf 17046683715) (lf 118209782145171) (lf 118209782145171)) (lf 1396149973036613654) (lf 69825498701855) (lf 3490079)) (node (lf 105014032031895) (lf 12819243169) (lf 57731273269289) (lf 3539297))) (node (node (node (lf 40134926016521) (lf 98966515908636) (lf 40134926016521) (lf 40134926016521)) (lf 8486322024707295297670) (lf 1925339) (lf 13577312604388730732592)) (node (node (lf 7748434236364146507923) (lf 126455112319016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226767) (lf 1728659) (lf 1148555359906676926)) (node (node (lf 1261025489527685140) (lf 136353804124246) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 9224227824150620029082) (lf 140202699612319) (lf 3309867)) (node (lf 53328528777241) (lf 1614019) (lf 16175145161) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 1335331) (lf 56630687883271) (lf 62129722466349)) (node (node (lf 6198790635083801870468) (lf 109961766567966) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1044931881915941000) (lf 14027448519) (lf 1859763)) (node (node (lf 12147990677) (lf 13087719478) (lf 12147990677) (lf 12147990677)) (lf 132503030833297) (lf 190221820583962) (lf 3162371)) (node (node (lf 837756402579759250) (lf 16912449643) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905971869) (lf 15906709669) (lf 3375433))) (node (node (node (lf 13221601413) (lf 15771762704) (lf 13221601413) (lf 13221601413)) (lf 12148088997) (lf 1646665) (lf 69826572574799)) (node (node (lf 25840603766799) (lf 1335363) (lf 25840603766799) (lf 25840603766799)) (lf 7315267629) (lf 62127843418185) (lf 17114816731)) (node (node (lf 84023517546408279781031942) (lf 15033983072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996881045) (lf 2072781) (lf 3211529)) (node (lf 12684861595) (lf 17114325167) (lf 131407143297191) (lf 3473751))) (node (node (node (lf 13355901063) (lf 123155503644696) (lf 13355901063) (lf 13355901063)) (lf 96218610196615) (lf 1044945627757707400) (lf 9372026984762366017710)) (node (node (lf 7674638256168252850316) (lf 16644333688) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228259887) (lf 114912724066449) (lf 210015244632158)) (node (node (lf 118209782145159) (lf 126457259802696) (lf 118209782145159) (lf 118209782145159)) (lf 100617260679318) (lf 105785658228184424664121374) (lf 3309861)) (node (lf 8191210140627843104918) (lf 17248526513) (lf 66527500509225) (lf 3506535))) (node (node (node (lf 84122371432583) (lf 109961632350236) (lf 84122371432583) (lf 84122371432583)) (lf 10920688686960707141640) (lf 7315497029) (lf 132507192107185)) (node (node (lf 15944596496389) (lf 138549740404776) (lf 15944596496389) (lf 15944596496389)) (lf 1450033) (lf 14161584277) (lf 141304358969585)) (node (node (lf 88520954929301) (lf 15033262176) (lf 88520954929301) (lf 88520954929301)) (lf 68723570810909) (lf 140202699514015) (lf 3211569)) (node (lf 88521357631633) (lf 1613893) (lf 15638012073) (lf 3375481)))) (node (node (node (node (lf 1409359877) (lf 86871082516496) (lf 1409359877) (lf 1409359877)) (lf 1368227) (lf 127007486189767) (lf 16175177901)) (node (node (lf 1155085) (lf 15771877406) (lf 1155085) (lf 1155085)) (lf 1417379) (lf 14966972615) (lf 991285)) (node (node (lf 30238247673875) (lf 126456051843126) (lf 30238247673875) (lf 30238247673875)) (lf 16174686353) (lf 1794203) (lf 3252619)) (node (node (lf 981886983952621714) (lf 136355548954736) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216705591) (lf 129757943185572) (lf 3490121))) (node (node (node (lf 1105927) (lf 139647641436176) (lf 1105927) (lf 1105927)) (lf 12148056197) (lf 12101532530700077023300) (lf 110621361574202983892762670)) (node (node (lf 96217938927759) (lf 14362001443) (lf 96217938927759) (lf 96217938927759)) (lf 11879686309) (lf 53331750363153) (lf 2072701)) (node (node (lf 87421443301511) (lf 1597547) (lf 87421443301511) (lf 87421443301511)) (lf 846776247694688404) (lf 1826911) (lf 3375385)) (node (lf 6936696433977169445004) (lf 140200551866527) (lf 1071984270166769830) (lf 3211615))) (node (node (node (lf 22541666164743) (lf 131951596797976) (lf 22541666164743) (lf 22541666164743)) (lf 127004935774343) (lf 1695949) (lf 1974385)) (node (node (lf 10134659219) (lf 17046986878) (lf 10134659219) (lf 10134659219)) (lf 4228243471) (lf 132506252353737) (lf 1720444884026638398)) (node (node (lf 7896026202252887867526) (lf 136352864600136) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1414164371881811994) (lf 123710025162959) (lf 3424553)) (node (lf 1318945) (lf 140750240579760) (lf 15638257833) (lf 3342701))) (node (node (node (lf 110511187370119) (lf 15771861020) (lf 110511187370119) (lf 110511187370119)) (lf 10920940892388331913224) (lf 14027432077) (lf 141303419314385)) (node (node (lf 99516071190675) (lf 13087703092) (lf 99516071190675) (lf 99516071190675)) (lf 11215841098488869093392) (lf 52232641372183) (lf 17249067249)) (node (node (lf 87971199107220) (lf 138553498501216) (lf 87971199107220) (lf 87971199107220)) (lf 12685107357) (lf 1843297) (lf 3424567)) (node (lf 123705863954585) (lf 13758963909) (lf 136904835670185) (lf 3506553))))) (node (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (lf 123705863938201) (lf 13758931077) (lf 1941739)) (node (node (lf 92919001325701) (lf 10603487262) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289445) (lf 1679501) (lf 9445818464107209818288)) (node (node (lf 99516339658901) (lf 12080472116) (lf 99516339658901) (lf 99516339658901)) (lf 11879702673) (lf 1540282755446259734) (lf 17249050865)) (node (node (lf 32437673631771) (lf 136354877866086) (lf 32437673631771) (lf 32437673631771)) (lf 12685058205) (lf 1585320401457250336) (lf 3277117))) (node (node (node (lf 4630814725) (lf 100065222246416) (lf 4630814725) (lf 4630814725)) (lf 29139809902597) (lf 127008023109831) (lf 16980484269)) (node (node (lf 95118293082253) (lf 11274616867) (lf 95118293082253) (lf 95118293082253)) (lf 1925295) (lf 16040714383) (lf 17181909224)) (node (node (lf 47830433718279) (lf 138550679928886) (lf 47830433718279) (lf 47830433718279)) (lf 12550856883) (lf 16980386011) (lf 3449251)) (node (node (lf 10477894764999764770828) (lf 139654889193596) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 12819325111) (lf 1612349146718330950) (lf 3293515))) (node (node (node (lf 9597689991) (lf 92369177608216) (lf 9597689991) (lf 9597689991)) (lf 30239321546759) (lf 110514274869385) (lf 140203907735727)) (node (node (lf 113811198828687) (lf 15436374118) (lf 113811198828687) (lf 113811198828687)) (lf 11611185293) (lf 132505178595529) (lf 17249050861)) (node (node (lf 118209782161559) (lf 16644595832) (lf 118209782161559) (lf 118209782161559)) (lf 170428463505430) (lf 69825498701911) (lf 3522841)) (node (lf 88521357615255) (lf 12819341489) (lf 62129454243881) (lf 3473761))) (node (node (node (lf 40134925950981) (lf 10469269532) (lf 40134925950981) (lf 40134925950981)) (lf 6715398561535624495238) (lf 1794255) (lf 13577312605488510992464)) (node (node (lf 14161207443) (lf 109962437656616) (lf 14161207443) (lf 14161207443)) (lf 12819226791) (lf 8855446076609906966672) (lf 1153061709118554302)) (node (node (lf 13745439023113) (lf 14362173526) (lf 13745439023113) (lf 13745439023113)) (lf 16845889723) (lf 140202833862815) (lf 3195179)) (node (lf 53328528793625) (lf 1597507) (lf 136904835915945) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 15100813465) (lf 56630687899719) (lf 1941613)) (node (node (lf 110511187435657) (lf 100066161770526) (lf 110511187435657) (lf 110511187435657)) (lf 8560081976655523119240) (lf 6376005711) (lf 2056403)) (node (node (lf 12147957909) (lf 138550545711156) (lf 12147957909) (lf 12147957909)) (lf 132503030833321) (lf 122060220711062) (lf 17249018081)) (node (node (lf 120407194837147) (lf 16108052592) (lf 120407194837147) (lf 120407194837147)) (lf 16980091037) (lf 1153045214564843680) (lf 3211591))) (node (node (node (lf 13221568645) (lf 117657408552976) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 7896134315035445444742) (lf 69826572574823)) (node (node (lf 918828892453707908) (lf 12214255651) (lf 918828892453707908) (lf 918828892453707908)) (lf 1417261) (lf 62127843434569) (lf 17114833147)) (node (node (lf 47830836371463) (lf 14362001475) (lf 47830836371463) (lf 47830836371463)) (lf 1482805) (lf 2072801) (lf 3383707)) (node (lf 88521223397525) (lf 12819292319) (lf 131407277777095) (lf 3211601))) (node (node (node (lf 11208351879) (lf 13087473688) (lf 11208351879) (lf 11208351879)) (lf 88858040197222780681601030) (lf 1044949476249747652) (lf 131407143362735)) (node (node (lf 6493974569610265067656) (lf 16107044899) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218125) (lf 132505178595473) (lf 1153060609606910140)) (node (node (lf 100615985488007) (lf 17047249022) (lf 100615985488007) (lf 100615985488007)) (lf 105015642742935) (lf 69825364451415) (lf 3522847)) (node (lf 122608365592727) (lf 17248542897) (lf 66528037642313) (lf 3359079))) (node (node (node (lf 40134926082057) (lf 100066027552796) (lf 40134926082057) (lf 40134926082057)) (lf 1384489) (lf 1053962173398220994) (lf 132507192107241)) (node (node (lf 1220629) (lf 15771959336) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 14698602707) (lf 141304359002361)) (node (node (lf 1261021641035644936) (lf 138552827412566) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1548349) (lf 140202699579599) (lf 3326251)) (node (lf 53328528777233) (lf 1630403) (lf 16175145129) (lf 3506545)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 303139) (lf 98531217785703672605851654) (lf 13429788191944845393964)) (node (node (lf 7379382255801213173892) (lf 117658348077086) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 385069) (lf 14966989007) (lf 1728691)) (node (node (lf 12147925125) (lf 109963377180726) (lf 12147925125) (lf 12147925125)) (lf 11879653521) (lf 1827035) (lf 3187075)) (node (node (lf 981871590655615122) (lf 16913358972) (lf 981871590655615122) (lf 981871590655615122)) (lf 9298010295745849426076) (lf 15637979301) (lf 3408201))) (node (node (node (lf 11074183301) (lf 131951059927056) (lf 11074183301) (lf 11074183301)) (lf 11342749829) (lf 44535120453701) (lf 69826572574767)) (node (node (lf 43432789811215) (lf 1597603) (lf 43432789811215) (lf 43432789811215)) (lf 7315234853) (lf 62128917192781) (lf 17114816699)) (node (node (lf 87421443301523) (lf 15435874371) (lf 87421443301523) (lf 87421443301523)) (lf 103366241173668) (lf 1679517) (lf 3522833)) (node (lf 10805813397) (lf 17114325151) (lf 1071984270166999238) (lf 3490135))) (node (node (node (lf 13356032135) (lf 126454038577176) (lf 13356032135) (lf 13356032135)) (lf 127005338443943) (lf 1044949476249747592) (lf 8855513644349823500462)) (node (node (lf 7674638256168252850312) (lf 16912449571) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449485359) (lf 132506252353741) (lf 210015244632126)) (node (node (lf 6715326495144419672198) (lf 13422649416) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104465886920854) (lf 123710025195735) (lf 3211559)) (node (lf 8191210140627843104910) (lf 17248526497) (lf 16175145191) (lf 3539303))) (node (node (node (lf 92918464454791) (lf 117658213859356) (lf 92918464454791) (lf 92918464454791)) (lf 10920940892388331929636) (lf 12249124497688531337228) (lf 141303419347177)) (node (node (lf 29139004497941) (lf 139649252048936) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688745) (lf 1613973) (lf 141304358969569)) (node (node (lf 88520954929289) (lf 15772418144) (lf 88520954929289) (lf 88520954929289)) (lf 68723570745373) (lf 9371954918371161194702) (lf 3309873)) (node (lf 10805829789) (lf 42336097181701) (lf 136905372803273) (lf 3424633)))) (node (node (node (node (lf 4630585349) (lf 9663963152) (lf 4630585349) (lf 4630585349)) (lf 1466531) (lf 113812943986823) (lf 139104396091597)) (node (node (lf 24740957921293) (lf 131951999451166) (lf 24740957921293) (lf 24740957921293)) (lf 1532077) (lf 16040714439) (lf 1024053)) (node (node (lf 47830433718291) (lf 12214689846) (lf 47830433718291) (lf 47830433718291)) (lf 8855234388183685070992) (lf 16846151899) (lf 3260675)) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (lf 69823216705567) (lf 127558517031076) (lf 3539273))) (node (node (node (lf 2617319431) (lf 85772107743256) (lf 2617319431) (lf 2617319431)) (lf 6641602578041397330052) (lf 12101424440460528091144) (lf 140203907735783)) (node (node (lf 113810124972175) (lf 14362632278) (lf 113810124972175) (lf 113810124972175)) (lf 12685025453) (lf 62127843385361) (lf 208915598770236)) (node (node (lf 100615985504407) (lf 1925315) (lf 100615985504407) (lf 100615985504407)) (lf 103366241058964) (lf 53332690034775) (lf 3408153)) (node (lf 1302559) (lf 105015642808479) (lf 1071983720075411622) (lf 3318163))) (node (node (node (lf 40133852209159) (lf 136349643374616) (lf 40133852209159) (lf 40133852209159)) (lf 100617059360903) (lf 1679555) (lf 62129856946257)) (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (lf 91277957943850287122137102) (lf 132505178546321) (lf 141304358985951)) (node (node (lf 7896026205551489900678) (lf 138551887888456) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12819341499) (lf 140202833862871) (lf 3457321)) (node (lf 18144022470681) (lf 140750240579744) (lf 136905372803303) (lf 3211631))) (node (node (node (lf 110512261111943) (lf 131951865233436) (lf 110512261111943) (lf 110512261111943)) (lf 97318121824421) (lf 1679557) (lf 141303419314353)) (node (node (lf 10268876947) (lf 109963242962996) (lf 10268876947) (lf 10268876947)) (lf 11216124826914795126800) (lf 188022797295686) (lf 17249067233)) (node (node (lf 84122707067016) (lf 139653010145376) (lf 84122707067016) (lf 84122707067016)) (lf 16980091067) (lf 53332689952801) (lf 3473719)) (node (lf 10805829777) (lf 1646789) (lf 9150666052579047833768) (lf 3539321))))) (node (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (lf 10805813393) (lf 1613957) (lf 1958123)) (node (node (lf 110511187370117) (lf 10940039198) (lf 110511187370117) (lf 110511187370117)) (lf 128104984289417) (lf 15906480269) (lf 9445818464106941382832)) (node (node (lf 10537345173) (lf 15772057652) (lf 10537345173) (lf 10537345173)) (lf 16174686383) (lf 122060220809414) (lf 17249050849)) (node (node (lf 50029859676187) (lf 138553901154406) (lf 50029859676187) (lf 50029859676187)) (lf 16980091061) (lf 1585320401457250336) (lf 3547567))) (node (node (node (lf 9463472261) (lf 9664225296) (lf 9463472261) (lf 9463472261)) (lf 10773096719422698307588) (lf 118211393151111) (lf 15906480301)) (node (node (lf 112710479126669) (lf 11275624488) (lf 112710479126669) (lf 112710479126669)) (lf 1532067) (lf 8781650092566125265038) (lf 2097401)) (node (node (lf 47832447000599) (lf 139650191573046) (lf 47832447000599) (lf 47832447000599)) (lf 12282388627) (lf 2072795) (lf 3482023)) (node (lf 10478020867438799962132) (lf 12819325087) (lf 1612349146718330918) (lf 3342667))) (node (node (node (lf 10134560903) (lf 98966247473176) (lf 10134560903) (lf 10134560903)) (lf 56628540153895) (lf 114912455614601) (lf 132507191861423)) (node (node (lf 927837191354310790) (lf 1925155) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906218149) (lf 114912858284177) (lf 141304224653501)) (node (node (lf 100615985488019) (lf 16912449603) (lf 100615985488019) (lf 100615985488019)) (lf 170427993604118) (lf 53332690001951) (lf 3391773)) (node (lf 122606352326807) (lf 12819341473) (lf 66527500755017) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 10940022812) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707362447522) (lf 1925327) (lf 13577312605488510992432)) (node (node (lf 12013756563) (lf 117659019165736) (lf 12013756563) (lf 12013756563)) (lf 11745419407) (lf 1761491) (lf 1153061709118423230)) (node (node (lf 10330320810210796666888) (lf 15772336214) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550824091) (lf 140202699612375) (lf 3244331)) (node (lf 53328528793617) (lf 565315) (lf 128108608430249) (lf 3441009)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (lf 15100813457) (lf 47833655336967) (lf 68727060930637)) (node (node (lf 110512261177481) (lf 10603749406) (lf 110512261177481) (lf 110512261177481)) (lf 1044928033423917192) (lf 5302181903) (lf 2056371)) (node (node (lf 99516339626117) (lf 139650057355316) (lf 99516339626117) (lf 99516339626117)) (lf 11879686289) (lf 999917328870719638) (lf 17248952545)) (node (node (lf 102815008776339) (lf 16643981419) (lf 102815008776339) (lf 102815008776339)) (lf 103915996946589) (lf 1892579) (lf 3227975))) (node (node (node (lf 10000375941) (lf 123154966773776) (lf 10000375941) (lf 10000375941)) (lf 11611218085) (lf 8486430125394151096454) (lf 62129856897103)) (node (node (lf 1171471) (lf 12215148598) (lf 1171471) (lf 1171471)) (lf 3288703013) (lf 62128917192783) (lf 16980599003)) (node (node (lf 47832447049751) (lf 14362894422) (lf 47832447049751) (lf 47832447049751)) (lf 1387141674136010772) (lf 1843357) (lf 3490055)) (node (lf 10537361557) (lf 17114325175) (lf 131407277777063) (lf 3359063))) (node (node (node (lf 13355835527) (lf 109961363914776) (lf 13355835527) (lf 13355835527)) (lf 88859811084653856798556166) (lf 936859236700815496) (lf 140203773255855)) (node (node (lf 7674566190327676371080) (lf 16107462768) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8707709976289488437388) (lf 123709085556937) (lf 2089087)) (node (node (lf 118208171532423) (lf 117661166649416) (lf 118208171532423) (lf 118208171532423)) (lf 104465887019174) (lf 69825364418639) (lf 3178789)) (node (lf 7010483411371519295630) (lf 17248542881) (lf 66528037642281) (lf 3424615))) (node (node (node (lf 79791760533807327459983364) (lf 10469531676) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26940786663433) (lf 5436448837) (lf 141303419363565)) (node (node (lf 15944596496403) (lf 131952670539816) (lf 15944596496403) (lf 15944596496403)) (lf 16040452239) (lf 14430134419) (lf 141304359002353)) (node (node (lf 1261025489527685128) (lf 139652339056726) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 33539064504349) (lf 122609976598687) (lf 3457327)) (node (lf 53328528744465) (lf 1728707) (lf 16712016073) (lf 3539313)))) (node (node (node (node (lf 873787397950718084) (lf 83572547584016) (lf 873787397950718084) (lf 873787397950718084)) (lf 319523) (lf 98531217821735768159698950) (lf 16980517101)) (node (node (lf 7379454313395251101828) (lf 123155906297886) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10994736881380318609442) (lf 16040730831) (lf 137454121795762)) (node (node (lf 6641530511650192507012) (lf 117659958689846) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16174686377) (lf 1794259) (lf 3195139)) (node (node (lf 981886983952629915) (lf 17046683755) (lf 981886983952629915) (lf 981886983952629915)) (lf 1564735) (lf 15906414757) (lf 3424585))) (node (node (node (lf 13221798021) (lf 136349106503696) (lf 13221798021) (lf 13221798021)) (lf 12148121765) (lf 44535120453641) (lf 69826438291535)) (node (node (lf 87420906365063) (lf 13422362659) (lf 87420906365063) (lf 87420906365063)) (lf 7315365933) (lf 53331750395921) (lf 16846119099)) (node (node (lf 100615582834835) (lf 15436636262) (lf 100615582834835) (lf 100615582834835)) (lf 103366241173652) (lf 2072733) (lf 3277077)) (node (lf 12684894365) (lf 105015911309471) (lf 1071984270166999206) (lf 3539287))) (node (node (node (lf 7305658333200028598407) (lf 10201423896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100616656707719) (lf 1044949476249731208) (lf 9372026984762365821102)) (node (node (lf 7674638256168252833928) (lf 16912769148) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3154436111) (lf 123709085556881) (lf 210015244501054)) (node (node (lf 7895918115861830975622) (lf 15772221512) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855784546461073558) (lf 140202833862875) (lf 3309863)) (node (lf 8191210140627843072142) (lf 17248428193) (lf 16712016103) (lf 3178861))) (node (node (node (lf 110510650499207) (lf 123155772080156) (lf 110510650499207) (lf 110510650499207)) (lf 10920940888539839889416) (lf 1712333) (lf 141303419347153)) (node (node (lf 29139004465157) (lf 100067638165556) (lf 29139004465157) (lf 29139004465157)) (lf 62125695672361) (lf 14094467220) (lf 17249067257)) (node (node (lf 720660063086346376) (lf 131956428636256) (lf 720660063086346376) (lf 720660063086346376)) (lf 11658900734477227884572) (lf 8265145767599913156766) (lf 3522869)) (node (lf 88521357598865) (lf 1459208065340948484) (lf 136905372803241) (lf 3449251)))) (node (node (node (node (lf 4630618117) (lf 10939924496) (lf 4630618117) (lf 4630618117)) (lf 1859747) (lf 127008023060679) (lf 139104396091565)) (node (node (lf 42333143965709) (lf 136350046027806) (lf 42333143965709) (lf 42333143965709)) (lf 1925293) (lf 13893165199) (lf 2039929)) (node (node (lf 30238650343447) (lf 15772074038) (lf 30238650343447) (lf 30238650343447)) (lf 12282405043) (lf 14967070875) (lf 3293443)) (node (node (lf 18143888236565) (lf 139654083887216) (lf 18143888236565) (lf 18143888236565)) (lf 69823216672815) (lf 129757540286628) (lf 3162443))) (node (node (node (lf 2617434119) (lf 86871619387416) (lf 2617434119) (lf 2617434119)) (lf 1368103) (lf 12101532526851584983048) (lf 132507192058063)) (node (node (lf 113811198713999) (lf 15033172003) (lf 113811198713999) (lf 113811198713999)) (lf 11879686285) (lf 62128917192721) (lf 17249050875)) (node (node (lf 118208171548823) (lf 16107044931) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 69825498701915) (lf 3424537)) (node (lf 34636831121431) (lf 140200551833775) (lf 1908841) (lf 3375457))) (node (node (node (lf 40134925950983) (lf 138548666662936) (lf 40134925950983) (lf 40134925950983)) (lf 127005875364007) (lf 1794253) (lf 62129856913489)) (node (node (lf 12013707411) (lf 100066832859176) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 132506252353681) (lf 141304358985919)) (node (node (lf 7896026205551422750854) (lf 139651399532616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685107355) (lf 123710025162911) (lf 3506473)) (node (lf 18144022470673) (lf 1153025970829394080) (lf 132506789404873) (lf 3285391))) (node (node (node (lf 84122371432581) (lf 136349911810076) (lf 84122371432581) (lf 84122371432581)) (lf 92919941079177) (lf 15906480325) (lf 9445818464107210014928)) (node (node (lf 99516339626131) (lf 117659824472116) (lf 99516339626131) (lf 99516339626131)) (lf 11879702697) (lf 188022797295638) (lf 141304224751857)) (node (node (lf 87971199107208) (lf 15435915366) (lf 87971199107208) (lf 87971199107208)) (lf 103916399665309) (lf 193520556818512) (lf 3506487)) (node (lf 123705863954577) (lf 13490495621) (lf 1925227) (lf 3187075))))) (node (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (lf 15100813469) (lf 1630279) (lf 1925347)) (node (node (lf 110512261111941) (lf 92369580261406) (lf 110512261111941) (lf 110512261111941)) (lf 792726454291169416) (lf 1695823) (lf 9445818463007429755056)) (node (node (lf 99516071190661) (lf 131953475846196) (lf 99516071190661) (lf 99516071190661)) (lf 132503030849681) (lf 122060220809366) (lf 141303956250849)) (node (node (lf 87421711769747) (lf 139653412798566) (lf 87421711769747) (lf 87421711769747)) (lf 12684992669) (lf 193520556703776) (lf 3178821))) (node (node (node (lf 10000343173) (lf 13087408144) (lf 10000343173) (lf 10000343173)) (lf 10773132750418740527108) (lf 127007486173319) (lf 9298240007368015970476)) (node (node (lf 918828891648401540) (lf 12080021539) (lf 918828891648401540) (lf 918828891648401540)) (lf 1925307) (lf 1712209) (lf 2040040)) (node (node (lf 47830836371475) (lf 13422362691) (lf 47830836371475) (lf 47830836371475)) (lf 12550824083) (lf 1794205) (lf 3514795)) (node (lf 10478020867438799962124) (lf 17114325179) (lf 1612345848116068390) (lf 3490125))) (node (node (node (lf 11208302727) (lf 100065759117336) (lf 11208302727) (lf 11208302727)) (lf 56628540203047) (lf 128106595147913) (lf 140203773452495)) (node (node (lf 1187857) (lf 1335403) (lf 1187857) (lf 1187857)) (lf 12684992653) (lf 132506252353743) (lf 17249050813)) (node (node (lf 118208171532435) (lf 16913031292) (lf 118208171532435) (lf 118208171532435)) (lf 1396149973036613654) (lf 69825498701903) (lf 3522845)) (node (lf 87421577519247) (lf 17248542909) (lf 66527500754985) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 92369446043676) (lf 40133852274697) (lf 40133852274697)) (lf 8486285992611741450374) (lf 1794243) (lf 13577312605488242360368)) (node (node (lf 14161240211) (lf 123156577386536) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 1794259) (lf 1153061708313116862)) (node (node (lf 10330320810210796666888) (lf 131955757547606) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16845856923) (lf 122610245099679) (lf 3260715)) (node (lf 18143888220177) (lf 581699) (lf 16712081641) (lf 3457393)))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (lf 8264866511433774596240) (lf 56629748359175) (lf 68727060930605)) (node (node (lf 110512261243017) (lf 13087522846) (lf 110512261243017) (lf 110512261243017)) (lf 1044931881915957384) (lf 100949364644900102929432590) (lf 1859795)) (node (node (lf 10537312389) (lf 12214362166) (lf 10537312389) (lf 10537312389)) (lf 16174686381) (lf 1794139) (lf 9482770506747171700960)) (node (node (lf 120407194820755) (lf 16644923512) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971885) (lf 15235326117) (lf 3342663))) (node (node (node (lf 11074117765) (lf 126453501706256) (lf 11074117765) (lf 11074117765)) (lf 99517145063557) (lf 8486466157489704943750) (lf 62129856897071)) (node (node (lf 17043571204103) (lf 1597475) (lf 17043571204103) (lf 17043571204103)) (lf 4094042157) (lf 53331750395977) (lf 16980598971)) (node (node (lf 47832446984199) (lf 15033172035) (lf 47832446984199) (lf 47832446984199)) (lf 103915996995749) (lf 16980385997) (lf 3178761)) (node (lf 10537361549) (lf 12819226783) (lf 128108608413863) (lf 3424599))) (node (node (node (lf 11208417415) (lf 117657945423896) (lf 11208417415) (lf 11208417415)) (lf 100617059377319) (lf 8560226109437932765320) (lf 9372026984762366017742)) (node (node (lf 7674638247921714299016) (lf 16643981347) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1433647) (lf 132505178579145) (lf 69826438225983)) (node (node (lf 118209782210711) (lf 123158724870216) (lf 118209782210711) (lf 118209782210711)) (lf 104465887019158) (lf 69825364418591) (lf 3227941)) (node (lf 8191075032088930599054) (lf 12685025441) (lf 62129453998121) (lf 3457383))) (node (node (node (lf 79791760605864921497911300) (lf 13087506460) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 57727112241161) (lf 7315529805) (lf 132507192107217)) (node (node (lf 29138736029715) (lf 136350717116456) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715618958) (lf 1728661) (lf 17249067261)) (node (node (lf 1261025489527668744) (lf 126458870415456) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 33538661785629) (lf 140202699579551) (lf 3178801)) (node (lf 88521357631641) (lf 1859779) (lf 16712016041) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 85771570872336) (lf 1089541) (lf 1089541)) (lf 1351843) (lf 118211393167559) (lf 16175177933)) (node (node (lf 7379454317793297612932) (lf 126454441230366) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1433773) (lf 14027448463) (lf 1024121)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (lf 132503030800529) (lf 2056411) (lf 3227907)) (node (node (lf 981886983818403986) (lf 17047576702) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638576148511) (lf 129757943185604) (lf 3457353))) (node (node (node (lf 7231862348606289805445) (lf 138548129792016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185285) (lf 57729796874249) (lf 69826438291503)) (node (node (lf 96216999387271) (lf 13423108168) (lf 96216999387271) (lf 96216999387271)) (lf 7315234829) (lf 62128917192777) (lf 9372081034554964132026)) (node (node (lf 118207768879251) (lf 1925187) (lf 118207768879251) (lf 118207768879251)) (lf 99517749035156) (lf 1135030266031079580) (lf 3277079)) (node (lf 10537312397) (lf 140200551866551) (lf 1044962122311188646) (lf 3440987))) (node (node (node (lf 1122313) (lf 15771828248) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 12175328519692063703106) (lf 9372022478413690945710)) (node (node (lf 1543675923) (lf 17046683683) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 132505178579089) (lf 1720444884026638398)) (node (node (lf 7896026205551489900690) (lf 131954818023496) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 4228358203) (lf 123710025195679) (lf 3375401)) (node (lf 8191210140077751713934) (lf 104466222547104) (lf 15638257865) (lf 3309933))) (node (node (node (lf 92919001325703) (lf 126454307012636) (lf 92919001325703) (lf 92919001325703)) (lf 10920940892388331929608) (lf 15906513101) (lf 132507057660081)) (node (node (lf 10182836931262867980292) (lf 12080144436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 62125695639569) (lf 1761367) (lf 141304358904033)) (node (node (lf 720660063086346376) (lf 136354475212896) (lf 720660063086346376) (lf 720660063086346376)) (lf 12685107381) (lf 9371954918371161129118) (lf 3359031)) (node (lf 10805829785) (lf 13758963909) (lf 132506789159081) (lf 3473785)))) (node (node (node (node (lf 2483200005) (lf 92368640737296) (lf 2483200005) (lf 2483200005)) (lf 1351717) (lf 118210990497927) (lf 132507057627309)) (node (node (lf 86321394720901) (lf 138549069316126) (lf 86321394720901) (lf 86321394720901)) (lf 1433763) (lf 16040845519) (lf 25233924200)) (node (node (lf 47830836387863) (lf 131953610063926) (lf 47830836387863) (lf 47830836387863)) (lf 12550840499) (lf 16846119067) (lf 3326211)) (node (node (lf 18143888187405) (lf 138555109113976) (lf 18143888187405) (lf 18143888187405)) (lf 69823216672799) (lf 129757942939812) (lf 3195211))) (node (node (node (lf 4764917767) (lf 10200834072) (lf 4764917767) (lf 4764917767)) (lf 30239724216359) (lf 12101532530700077023240) (lf 132507192058031)) (node (node (lf 96217938911367) (lf 15033720928) (lf 96217938911367) (lf 96217938911367)) (lf 15906250925) (lf 101553310987325458780586000) (lf 139105067180221)) (node (node (lf 100615582834823) (lf 16107724912) (lf 100615582834823) (lf 100615582834823)) (lf 34638307581975) (lf 53332690034719) (lf 3473689)) (node (lf 86441664369572614550798358) (lf 140200551833759) (lf 66528037642343) (lf 3408225))) (node (node (node (lf 22541666164741) (lf 139648178307096) (lf 22541666164741) (lf 22541666164741)) (lf 127005338427527) (lf 1925325) (lf 62129856716849)) (node (node (lf 10403111059) (lf 11274838056) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 8855446076609906966728) (lf 140204578824383)) (node (node (lf 1253401) (lf 123159664394326) (lf 1253401) (lf 1253401)) (lf 16845873339) (lf 140202833862863) (lf 3522857)) (node (lf 53328528793629) (lf 140750240481440) (lf 132506789404841) (lf 3342703))) (node (node (node (lf 92918464454789) (lf 138548935098396) (lf 92918464454789) (lf 92918464454789)) (lf 128104447402149) (lf 13758931085) (lf 9445818464107210014896)) (node (node (lf 10537312403) (lf 123157382692916) (lf 10537312403) (lf 10537312403)) (lf 97318524493969) (lf 188022327394326) (lf 141304224751841)) (node (node (lf 87971199090824) (lf 15772467302) (lf 87971199090824) (lf 87971199090824)) (lf 139100906021045) (lf 1585320401457250336) (lf 3522871)) (node (lf 15100813471) (lf 13490495621) (lf 893035) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21f24d2c40b09f5 0x1fd43e049a78a6a 0x160439ec73d1353 0x26b618e834e9357) (w 0x436086822f0675 0xaa24d7c39f0da9 0x14021d3c3a70762 0x5b439c872b0f5a)) (q (w 0x14024d9c5451363 0xe0c19a49b58a8a 0x26e62b58504936f 0x1e444ddc80b0f59) (w 0x172421e8501137b 0x1f3c2d349bf8816 0x1404392c7b10e4a 0x270620585c9048a))) (q (q (w 0x1ce44e1c80b0eed 0x5a44e3c343138b 0x272e2a489ae9393 0xd02401c8051005) (w 0xa544e6c39d047e 0x1c643a68765044a 0x438887170e26 0x274634885b4939f)) (q (w 0x1b824e9c62b0da5 0x26ec39c49d58d16 0x1b524ecc4fd13af 0x1c8e3d78723101a) (w 0x524edc80b1011 0x13fa4eec1330272 0x1c8c27e49df825a 0x156420b850a8e47)))) (q (q (q (w 0x44c1fe84f493c3 0x1f8e40187e293c7 0x27961928323032d 0x242a4dac11f1369) (w 0x25e24f3c9070c2a 0x227a4f4c7010e16 0xaa24f5c97903fe 0x5f24f6c3a5075e)) (q (w 0x8c414649ef83ee 0xfec118859e93e3 0x1efc402874493e7 0x25dc0ff889c8e8b) (w 0x1bd438089a293eb 0x27e640587bc93ef 0x27f62c289fb9012 0x199a4ffc5e10d4d))) (q (q (w 0xecc3724a018b7e 0x2682502c56f1407 0x281e4fb899f0dde 0xd3a504c3bf06a5) (w 0xfec2284a0b877e 0xfec30a8596941b 0x28462f88596941f 0x16da4fcc9f90f59)) (q (w 0x1f1c3e24a1384ae 0x285620e85088f8b 0x1b2a393c7271021 0x107c2854a178d56) (w 0x286e2f986a89433 0xaa250ec10b10d1 0xb541a04a1f8612 0x1d142c342d985b2))))) (q (q (q (q (w 0x42c46d41a38346 0x288640587e08e8b 0x2422511c5f90d4d 0x1a343654a258216) (w 0x28a6085890c944f 0x1e8a515c10b120d 0xa5422b87690f76 0x28be12a8350945b)) (q (w 0x404518c3210669 0x28d608080149467 0xf62246c48d09f5 0x107c00a4a37862a) (w 0x28ee114833a9473 0x28f60fb83b307bd 0x1dae14a87210ed5 0xeac51fc25506a5))) (q (q (w 0x8a41d383d89483 0x27ec4d74a43870a 0x41450e4a458b06 0x291e15c82a8943b) (w 0x250e46889430029 0xd4a524c41f0a11 0xedc1544a4b849e 0x28e61f58a38876f)) (q (w 0x293611883150521 0x293e10b82190519 0x1f2a3f9c7f50fe5 0x1a4c1a84a519016) (w 0x295630a867e94a7 0x20223b4c7690529 0x9641474a219442 0x20243684a578bca)))) (q (q (q (w 0x13f2404c72b0a72 0x1ef452cc72b0f5a 0x5fa52ec58514b7 0x5252fc2010206) (w 0x4dc447c885111e 0x224a530c13d0282 0x298445d892d13ba 0x86c1a888ac93bb)) (q (w 0x150c52e4a618432 0x17dc18a828e94c7 0x8041c583e094cb 0x1cac3bb834494cf) (w 0x28d60898a3494d3 0x5f2535c3fb09e9 0x101427a4a6d8116 0x29c6272850694df))) (q (q (w 0x1a52539c69b10b9 0x14742b946bd8d7a 0x29d60ea81cd0932 0x1a5253bc3fb0b35) (w 0x1ef42c04a798d6a 0x13ec3d6872b14f7 0x166253fc54314fb 0x1fd43d74a81843e)) (q (w 0x13ec541c80d0f5f 0x1cac3d684fa950b 0x1e563fa87948e57 0x2a1e21f87ad8f82) (w 0x1aac3704a898b0a 0x20343fa87789517 0x2a3603488148ef3 0x165c2cd82c50c4d)))))) (q (q (q (q (q (w 0x2a461c782a8951f 0x2a4e3f287f50eb1 0x1ba21bfc37f1521 0xc7419b4a918d1a) (w 0x2a5e2a184fa952b 0x1b5254cc6210b2d 0x1c8438f4a9b93f6 0x1c8619080e88e3f)) (q (w 0x15f254ec3230d29 0x2a864088a9f8f8a 0x1df4551c7c70f65 0x28c607e8a30954b) (w 0xaa2553c3950da9 0x1ab434a4aa98646 0x2ab625b85869557 0x19fc248861f08d5))) (q (q (w 0x19f230fc3eb0d0a 0xaa2557c685057e 0x2a941a24ab18d66 0x26ce08f89b2954b) (w 0x1d0a559c7c70f31 0x2ad60b787438e52 0xf841ef838713d9 0x12f42c24ab783e6)) (q (w 0x2aee25385869573 0x1c5e38c87170001 0x1c6617182dd07b1 0x5b24d5c9ab02dd) (w 0x13ac53c4abd80ca 0x974554834e94f3 0xc741994abf8432 0x1d664d487589583)))) (q (q (q (w 0x1dfa3afc7290ebd 0x94c154477f8e52 0x12dc2e7843e9353 0x1dd2562c06b1587) (w 0x1eb42c347298e52 0x87c1f8859a8eeb 0x2b2625b8438958f 0x10f23b2c7650529)) (q (w 0x1e8422b4acb80d6 0x2b361bb82a88f43 0xdf61c6837d0551 0x1f0c3f3c7e90fcd) (w 0x2b462c38669159f 0xcd2569c0330669 0x1fa43cb4ad58582 0x207a56bc73f0f2f))) (q (q (w 0x161a56cc06b00ce 0x2b760b78adb8e7a 0xd1a56fc6230b31 0x27140b64ae1823a) (w 0x1c4c388800095c7 0x1c4e0c381d08e23 0xf5a570c39f15c1 0x1fa43ad4ae58756)) (q (w 0x1b42573c73f0eb7 0x16023d9c7b30e4e 0x2a9427f4ae983d2 0x2ac63048ab095d7) (w 0x5b2576c0651055 0x7ec1eb4aef8242 0x26ce0f189b295e3 0x247a579c6ab0dc5))))) (q (q (q (q (w 0x1840b74af5824a 0x2be6202859a95ef 0x1ba257dc06b02d9 0x14e42834afd877e) (w 0x2c0634d892295ff 0x1612581c0a301a1 0x5b24fcc50113f2 0xc440684b0595ae)) (q (w 0x2c261fd8454960f 0x2c2e0b6811703a9 0x2c36472854311e5 0x2c3e27483250d29) (w 0x2c4607f818701d1 0x1f22589c3b90dd1 0x16bc3534ab5956a 0x2c5e03e80cc962b))) (q (q (w 0x34c065847909bd 0x2c6e40587569633 0x1c0435047778eee 0x11642318536963b) (w 0x2c8606d81ce963f 0x1a52591ca7112c9 0x2c4a592c36706ca 0x23c0bf4b138d66)) (q (w 0x74c0998196964f 0xe045664b2983aa 0x2cae032882c959b 0x1662596c69b1345) (w 0x9da597c59b08fa 0x139427a4b319526 0x2cd609d834e9667 0x2cde34284770cfd)))) (q (q (q (w 0x9da59ccae702dd 0x55259dc5cf00d6 0x2b3259ec011001a 0x2cfe1ef83db0606) (w 0x1b2c1ed8623074d 0xe9a5a0c6ab070a 0x2d0e1ed83e1061a 0x74a5a2c4bb087d)) (q (w 0x2e40694b478186 0x2d2e31586d09693 0x60e0c181851459 0x1b440c2ca210ccd) (w 0x1fd440686d09443 0x1fd44064b4d8f9a 0x2d4638586a4969f 0x1c9e3a087270da9))) (q (q (w 0x16da5a9c7070d45 0x5525aac5d50b1a 0xaa25abc0050006 0xaec18d4b598c92) (w 0xc6e1ef83db05c2 0x2b025adc5590a09 0x1422569c31d15a6 0x2d7e0a48b5d89da)) (q (w 0x250a5b0c4e50a11 0xae419d4b638292 0x139c0cb4b6587c2 0x1ac032882896cf) (w 0xe144c98acc96d3 0x2db63e387d096d7 0xde61bc83870551 0x16725b7c5630dc9))))))) (q (q (q (q (q (q (w 0x17b43534b7187e2 0x1e665b6879896e7 0x2b5e21f8ad702cd 0x2db6028805306a1) (w 0x28d25bac49b0ca9 0x16342da4a3587d6 0x2de6171826696ef 0x294e3498a53069e)) (q (w 0xe641ce854b1459 0x1b44245846f0c1e 0x203433386650da6 0x1f3440587f50fc2) (w 0x18ac12285a90f96 0xd3c5b68b7896f7 0x2de60a1850906a2 0x41c0bf8029066d))) (q (q (w 0x2dfe2a789ae96fb 0x1f343fa880d0db1 0x2e0618283de8db3 0xf7c1f083a906f1) (w 0x2e1608583369707 0xe7c2a786d90b49 0x2d3e5a787cc8db3 0x27b25c3c7b109f5)) (q (w 0x2e261ed83e1061e 0x162a3e7c7e90f9d 0x50c5304b8b8aba 0x162a5bccb7914c3) (w 0x1f2a5c6c4c70ab2 0x2c40c147cb9636 0x2c6e1d988888163 0x5e25c7c4070b75)))) (q (q (q (w 0x13d25c8c17d004e 0x17543534b938056 0x2e5e0858334972b 0x2b344f682dd07bd) (w 0xc344f64b998702 0xbba5cdc3db07c2 0x2e644f683030172 0x2e665cd8381159a)) (q (w 0xe8c1d4830f0551 0xd325cec3db07c2 0x26ec3f84b9f84ba 0xaa25d1c4fd1743) (w 0x6241b44ba58746 0x2ea61d6834c974f 0x2eae2e885c712a1 0x1b2a5d6c20b02f1))) (q (q (w 0xb7c5234baf8c2a 0x2ec602485b6948f 0xcd419d831f148d 0x42c27a4bb387c2) (w 0x2ede015859a976b 0x16645dcc6910665 0x2ef634883369777 0x1b8a5dfc4e51769)) (q (w 0x13643424bc185c2 0x12140554bc38bd2 0x1c7e38f8000978b 0x6940d4809b0305) (w 0x174c2db409b83ba 0x1a42204bc78b1a 0x2f2e1828acc9793 0xf841ef83a91599))))) (q (q (q (q (w 0x1b6631586d8979b 0x34a5e7c40b0b51 0xef41db4bd1816a 0x2f4e11c8336876f) (w 0x1b8c5eac2e70699 0xd421dec6ab077a 0x2f5e18e89ad05c6 0xcda5ecc42108a5)) (q (w 0xc0ae4ad595aa 0x18ac3324bdb800a 0x2f7e16e835297bb 0x169a5f0c3b71359) (w 0xbdc42c4be38816 0xeb44d64be5902a 0x2fa605d84a497cf 0x266a5f5cab10dc5))) (q (q (w 0x55a5f6c83705ee 0xf7a0abc15b0016 0xd320adc1ff13da 0x1fd43e64bef809e) (w 0x85c10d8b848f9b 0x2fc61708ab08feb 0x2fce1c4837b0551 0x2fd65f982e115e5)) (q (w 0xf7a5fbc58d0b65 0xd4a5efc3a917be 0x1e143a54bf98756 0x1b943218ab08e97) (w 0x17344ab4bfb8dce 0x4b44914bfd8ba2 0x2f2c5ce4bff913e 0xc3c1f04bcb979a)))) (q (q (q (w 0x1a242ce4bcd8702 0xaa41dc86e49803 0x180c3654c039562 0xf6c19a8bb30d1a) (w 0xc840ae4bb3870a 0x8641324c05863a 0xca610d832884cb 0x195a35bc6090d6d)) (q (w 0x181432746578c0a 0x10be1f5842e8c9f 0x1942329c6050ca5 0xfac21646518c0a) (w 0x10ae1f5842a885b 0x9a2131c21904c5 0x86413342698432 0x1956302865484cf))) (q (q (w 0x8ea313c6030c4d 0x85c523423b842e 0x2dd63028b74948f 0x184a081c103136d) (w 0x85412546138bfe 0x93610a824c8497 0x10521fac3e507e9 0xf9c209441587ce)) (q (w 0x18e630086388827 0x89a112c2130449 0x52c52042278426 0x290603d8a56936f) (w 0x2e6a30fc29d0c3d 0x15342464a5783f6 0x2e6e1e88bf4891b 0x290a5ccc1fb1731)))))) (q (q (q (q (q (w 0xcf45bc4a43842e 0x2dee2e18b7a96f3 0x24e7c213139d 0x1c54000471d8e3a) (w 0x638d80008e2b 0xa52020c72d0081 0x1d8c14a471b8ec2 0xa563b382948e5b)) (q (w 0xd6216dc76d05b5 0x1e7422b43598f02 0x1d8e3cf84568ec3 0x115a3b3c7a308ad) (w 0x1e9c23944578f4a 0x123e3d4848e88e7 0x123a288c7b70a21 0x20141ac448f9016))) (q (q (w 0xb6e3f482da86b3 0x1d223a0c7c70e81 0x1f1c02047498f8e 0x11ce3e384728083) (w 0x1cca3a3c7850e8d 0x1ff438d47338f0a 0x1d863fe87608e37 0x1cb238ac7ff0e29)) (q (w 0x1ffc3b1472d8ffe 0x1d3e3f7874e8ec7 0x23b6c7ef0f19 0x1f7414a40018fba) (w 0x1c763dd871c852b 0x523b3c7bb0ecd 0x118400a47819276 0xfb61f6801488c3)))) (q (q (q (w 0x521f4c3e90029 0x24e400a4785915e 0xf8e1f180148f1b 0x521f5c3eb0029) (w 0x116c00a43ef87de 0x119e233801488b7 0x523cec8e10029 0x251c00a479f9252)) (q (w 0x1e964a580148f47 0x523d3c93f0029 0x244400a47a9925a 0x1eee49a80148f6f) (w 0x523e3c84b0029 0x23e400a47dd9262 0x1fbe41380148fd3 0x11aa00ac86f0029))) (q (q (w 0x22cc23540138026 0x26004846a8ffb 0x1ff2007c00f08d5 0x23243c0446b9192) (w 0x1e1610887848f03 0xf8a3c6c8c70f19 0x8741f743e39162 0x1e76452879c87df)) (q (w 0x1e8a3cfc8b70f3d 0x23643d247a391aa 0x1e9e46687a68f4b 0x1eda3d4c8bb0f51) (w 0x230c3dd47b7915a 0x1f1e42087c68f77 0x1fa23eec8bf0fb9 0x20743f747e99152))))) (q (q (q (q (w 0x5643280148fdf 0x2e6a3fecabf06a5 0x1bbc5a047ff8786 0x13642f48b08900b) (w 0x3c00989429017 0x250a40ec98f0012 0xd0a413c13f026a 0x21be409884b8efe)) (q (w 0x22b6096839f16fe 0x22be1188321066d 0x1e72459c3b7069d 0x2402463c0fb0212) (w 0xcda470c9070c56 0x2c40e048f9845e 0x2c60e080b3037e 0xf7a059c2bb17e1))) (q (q (w 0x1ffe5f987ff0762 0xf6c181830d1749 0xea41ef491187c2 0x24445f983031253) (w 0x1ffe3ff83da925b 0x32a498c1170a11 0xcca49ac2df05d2 0x12dc22049398066)) (q (w 0x1dd63ba84409277 0xaa249fc6ab0dc9 0x1c5a4a3c30d0606 0x9142d2494b8232) (w 0x14f436a4abf8c56 0x2d06078816e9613 0x9ca5cdc31f174d 0x1fb25f8c2150426)))) (q (q (q (w 0x51c0744bf58e86 0x61c1908c0789da 0x251c41a40fd81fa 0x1cda604c8d1131e) (w 0xd0a098c1310002 0x1f5c309416182c2 0x27ec2c047378ece 0x302e1d5834e8faf)) (q (w 0x303e18e8c0d829e 0x1602608c75b0fed 0xecc4454c138a7a 0xeb44504c15924a) (w 0x207260acc150756 0xecc49f4c178aca 0x600087349833 0x141223fc47f0155))) (q (q (w 0x18ac2d24735883a 0x307612285a69837 0x307e080811307c5 0x26e2610c41b0899) (w 0x149440e4c23882e 0x2072612ca170902 0x1c72613c56d0ace 0x90c1a24c2981da)) (q (w 0x2400787a49857 0x20406a4c2d932e 0x1bbc49f409f813e 0x2f4603a8bd0985f) (w 0x1b52618c3b307b9 0x4844a5439b8736 0x30ce3778c189297 0x30d610281f31031)))))))) (q (q (q (q (q (q (q (w 0x286261bc11d0685 0x276c36a4c39829a 0x30f61ca83dc9877 0x142a524c14d1491) (w 0x2f444a14c3f8ada 0x3ac27a409f813e 0x51c0a6894297a3 0x2d8e0a88b629883)) (q (w 0xb4616882d30da5 0x27b2621c6ef142d 0x3ac0b74c458146 0x31260f98c30988f) (w 0x1dba618c6f91861 0xd02625c2fb0e36 0xc7419a4c4d8732 0x31463768a8a989f))) (q (q (w 0x29c2629c3bf127d 0x45c5384c55829e 0xf641c08bfa98af 0x1e8a62cc6f9075a) (w 0x9d262dc1510292 0x30c262ec2150426 0x407b4c3183f6 0xe141c1887e8003)) (q (w 0x317e1c28c4e81ef 0x227a630c7430ff5 0x1a12631c9a30ade 0x1ac13a4c658c76) (w 0x31a61c28ac098cf 0x24f2635c3ad07b1 0x1b42636c9450e06 0x1c0c4ce4c6f8c02)))) (q (q (q (w 0x1be44d14c718dde 0x1a7a638cc711336 0x31ce0b68c6198c2 0x1b9a63ac7f90d3d) (w 0x1fdc34f4c778c76 0x31ee13a8c798eb6 0x177463ec41d0b65 0x1ac21f4c7f8c76)) (q (w 0x606b80009903 0x1102641c03507d1 0x1645774c858972 0x7e00f827495df) (w 0x2852643c63b0dd1 0x44c3d14c8989ca 0x323663081689917 0x1fe2647cae704f1))) (q (q (w 0x23545b54c919566 0x85c6414b6b870a 0x324e029850c9907 0x45c64ac5390a15) (w 0x32562038c94992f 0x268c44f8c631405 0x20e418c899c9933 0x327608e83449937)) (q (w 0x14da64fc53510c1 0x285a650c4f508f6 0x3421c7c38f0c3a 0x132c0e781af835e) (w 0x53405a800f0ada 0x2ec26580d09947 0x205c29a8836994b 0x32a600983ea994f))))) (q (q (q (q (w 0x7cc5fd830f07b9 0x1e82655c6f90766 0x1cf40b64cad8eda 0x18fc12e85b4995f) (w 0x31641878bfa9963 0x1ea262cc6f9075a 0x25940098009001e 0x32d61d483d89967)) (q (w 0x161465bc7ad0881 0x27e0f8809e9973 0x29aa65dc6890dd1 0x5442844cbd8202) (w 0x13942864cbf883e 0x2a1e54385869983 0x142a661c23d04e9 0x161a662cc41184e))) (q (q (w 0xe9c5fd4cc78f8a 0x1e5c2204cc98df2 0xe9c5f54ccb8e7e 0x2fae37c830f060a) (w 0x313a666c3b30dcd 0x330a667c3830222 0x1f2c13a4cd1843e 0x3356298881c99a7)) (q (w 0xe7c08e872702d9 0x335e12282748e4f 0x169a571cae3068d 0x7ec1ee4cd399a6) (w 0x139439a4cd98632 0x336e20b85048e6b 0x2b8266ec6290da1 0x207266fc16d138a)))) (q (q (q (w 0x47466f4ce18c7a 0x130c267881c99bf 0x33963bc89ca99c7 0x1abc3654ce795c2) (w 0x1f5e3eb86d499d3 0x268a378c6f10d49 0x1b2a675c89f0a92 0x33b6154837f0c3a)) (q (w 0x1f4a677c00f1905 0xf045fd47d38efe 0x151c29e876699e3 0x151c29e87a099e7) (w 0x33de3bf834099eb 0x30b64cb80131859 0x223267cc4071261 0x15fa67dc9490ade))) (q (q (w 0x1d040b24cfd8f86 0x2b9c0b64cff8efa 0x137a680c27715cf 0xbac5664d038922) (w 0x7ec52b8b99167e 0x12d625a85869733 0xc3e18783050551 0x341630486e1132d)) (q (w 0x341e10d82170665 0xe9a682c6051a09 0x1a3419b438f871e 0x342e38486a49a13) (w 0x14323c5c78b0829 0x343e08b8d0d880e 0x5bc688c73d0b09 0x345621485089a27)))))) (q (q (q (q (q (w 0x5265bccb70af9 0x218268bc1110226 0x34660888d17029a 0x20a268dc3830675) (w 0x22dc4aa88911732 0x105c20f8ca89a3b 0x4c00787a69953 0x2b3c2c14d1f9316)) (q (w 0x278a691c6691a43 0x15b42824d2589ca 0x1f242c34d27882e 0x345e0808d169a53) (w 0xfac10d8aab08d5 0xb9c1314aab87de 0x114a695c5b70b66 0x112a696c07509b6))) (q (q (w 0x1a52697c4530056 0x40427a46db8db6 0x24e649c83349a63 0x2a2c699c2eb0ca5) (w 0x145c35b4d35927e 0x34e627683ec9a6f 0x16044fdc9fb0da1 0xcd269ec62b1a77)) (q (w 0xdfa69fc11106fa 0x13cc19c4d4197ae 0x351608e88929a87 0x1a926a3c77704e9) (w 0x125432a4d498e02 0x32160338c849a97 0x10ea6a6c1110671 0x9241a24d4f880e)))) (q (q (q (w 0x1da43b2871d1296 0xf9421c89269aa3 0x940684d5387ce 0x93c1a64d5581a6) (w 0x356627286949aaf 0x16d26adc5650a09 0x10b258ac5b3162a 0x6622d5c5ab0936)) (q (w 0xd8c35b419981be 0x1f143fc46dd8dba 0x357e04588e29abb 0x35862f987090d51) (w 0x7b46b1c4b90b09 0x34c01280aa9acb 0x45c1a94d6781a2 0x3526b5c23d1ad3))) (q (q (w 0x13042c54d6d8156 0x1bfc3524d6f8ac2 0x1bce37986a49ae3 0xb424181b70155) (w 0xb606680d3057a 0x5fa0dbc499085d 0x2d926b9c085020e 0x2d9637d83a70702)) (q (w 0x24a23ffc3ad0ffd 0x2e741bd8bf3061e 0x35d63498bb4973b 0x2faa6bbcb7d0056) (w 0x1242164beb8c76 0x2ec60238bb09af3 0x1a926bdc6170d0d 0x11c0bd4d7d8dea))))) (q (q (q (q (w 0x14d44334d7f86a2 0x360e52d85809b03 0x310a6aecd5d0b09 0x190c5f983d90ce2) (w 0x1bbc3ff467195e6 0x36163778af28fff 0x5fa5cec7031739 0x1243ce4d8780fa)) (q (w 0x362e29c857c9b13 0x10b26c6c07907d9 0x1f43ce4d8f8932 0x5e40bf81330272) (w 0x364e09c817c9b23 0x1b5a6cac07103ea 0x2b3c2c34d978c56 0xe9c1ed4d998cce))) (q (q (w 0x17144744d9b979a 0x1140bf4d9d91c6 0x36861e98d9f82f2 0xd40bf83d30675) (w 0x2ef42cd4da38056 0x369e34c88da9b4b 0x36a630c82350b31 0x16626d5c5cb11d9)) (q (w 0x16342cb4dad8b1a 0x36c630585d51b5f 0x26b25eac2eb17a9 0x16925f7c31d17de) (w 0x127c3294db3969e 0x19c449f83bd0b5a 0xef65d483ad1b0a 0x99a2d6c40b0a01)))) (q (q (q (w 0xbc43324671809e 0x13c3ce4db58c52 0x36de1a7834d01b2 0x36e62ea858d1629) (w 0x1a8a6ddc12509f9 0xafc1ec4dbd8baa 0x1024246848e9b7f 0x2ac2246c9bb0c62)) (q (w 0xedc37386e517aa 0x7ec4a383d6891f 0x370e01780ca9b83 0x13fa6e2c6f50dc9) (w 0xe8c5234dc79376 0xd4c16e82669b93 0x37266e48ac09b97 0x7526e6c791087d))) (q (q (w 0x2d2a6e7c3530096 0x2d3c3694a839506 0x24b6106892c9ba3 0x360a6e9c15116c1) (w 0x13642c54dd58a76 0x376610a83409baf 0x20926edc12509fd 0x1fc26eec16d00ce)) (q (w 0x163434a4ddf9386 0x378e0f485869bc3 0x19c14783131049 0xc846414de580ae) (w 0x22326f3c33b066a 0x5a20c5c86d0316 0x7a40c54de981e6 0x36c1f1418b83c6))))))) (q (q (q (q (q (q (w 0x24cc60e88de9bd7 0x12dc49e85db0bea 0xf941f385bd0872 0x36e22fac7cf0f2e) (w 0x190c3734ded8c52 0x1b9c17681d49bdf 0x37ae0848dea9be3 0x4b42a281df1b05)) (q (w 0x237c526893c9be7 0x16f42e885cb00ae 0xf941f384390876 0x293634c88f68877) (w 0xf941f385cb1591 0x376c5d0869e9beb 0x277e1f389de9743 0x191c6fbc4190b65))) (q (q (w 0xc7c19081969bf3 0x37f6118833a9bf7 0x1bb46ffc63b0dc1 0x17342e3893d1266) (w 0x204436a4e018d56 0x381634b89449c07 0x381e3fc87c50b01 0x7e40c94e098d3e)) (q (w 0x324421e41f98406 0x382e2af86e68407 0xf8a706c52b1289 0x10f2707c0130012) (w 0x1a5c7064e1180ae 0xd741c181969c1b 0x384c11c833a9c27 0x381270acdeb07c6)))) (q (q (q (w 0x38540728335070a 0x174421e4e159bd6 0x8ea70bc3e507ce 0x7dc0bc4e19858a) (w 0x38761f38c1c9c37 0x146434c8e1511ed 0x387e648869e9c2b 0x385e03585d11c2e)) (q (w 0x249a710c26f0d3d 0xf8c0738e1714d6 0x307c6fe88df0472 0x388e34b8945070a) (w 0xc7c1908535032d 0xe1460f8e230672 0x24ca711c697128a 0x388c4244a15942a))) (q (q (w 0x1b9a70ac5191c2a 0x1b2a711c6410ae2 0x188c3558e258712 0x36c08783e29c4f) (w 0x385670a8a4c81b7 0x1aa2714c4c90b15 0x17b43504e2b8bde 0x38be4eb81689c5b)) (q (w 0x12642844e319bb6 0x14ac4974e338a0e 0x38be71785029c6b 0x1a8271bc6eb127d) (w 0x7a47184e398bc2 0x2502718c12507ce 0x38f670a8e3b9a92 0x328271fc47b09e9))))) (q (q (q (q (w 0x379446f4e4189ca 0x37960b685f500d6 0xfb41fe8239006d 0x37944938ca101ce) (w 0x15c3d888b1047a 0x264092874302da 0x376c3da8747034e 0x307c720892b07ce)) (q (w 0x25140c0869b11ee 0x2bac436892f03d2 0x390449583e7024a 0x251434d88f7183e) (w 0xdac6fd83348133 0x1a6c47b8c1f0132 0x18fc3404099928a 0x379634d88f6834f))) (q (q (w 0x65c1ae8dfb866a 0x37ac650869301ce 0x2664a280991092 0x37ae4998e1d11bd) (w 0x1a4c0d889391bc9 0x36c4a2840509ea 0x250471e809907c6 0x379648785191c2a)) (q (w 0x379407281b11bf5 0x1464487809901b6 0x38f44a28e151282 0x36e2e48e1c8133) (w 0x3961b383610dc9 0x18ac5a58b4f0b45 0x1c1c35241b187ce 0x25045a8809886cf)))) (q (q (q (w 0xe7c61b40999c2a 0x379634d89448e0f 0x141a6fdc4e50a09 0x24ca70ac50500a2) (w 0x1e445288e1d0baa 0x17b4493806b087a 0x16f448783e507ce 0x38f42f788de9c7b)) (q (w 0x179c0d8893c9c7b 0x4140c981bb19f6 0x1094499800f1c7e 0x142429c851d0852) (w 0x21240a084e51c2a 0x26400589371c7a 0x10942854e3d8b7a 0x24f2721c14d1c83))) (q (q (w 0x139470a4e458b82 0x38f671e86a69c8f 0x1662724c14d0a19 0x13c2844e4b8c2a) (w 0x393e37a8dbc9c9b 0x178449385f5170d 0x17d62a186a707ce 0x25242fa870b125d)) (q (w 0x24ac4878e4f1b7a 0x4e40ea45f59c7a 0x5b20fcc00b03f2 0x7f46ee4b8780ce) (w 0x391421c4ddd83b2 0x37742c584a7098e 0x1ed43d887430f2e 0x15841f283e71bb6)))))) (q (q (q (q (q (w 0xd840fc8849024a 0x64c0cb85610182 0x1464294852d001e 0x24bc385800b126e) (w 0x6c20fcc92b1266 0x34cc37241b18a9e 0x1c2c71644c78dc2 0x26449781f9124e)) (q (w 0x7e62fa890f1c7a 0x376a699c3fb0b2d 0x4940b64ddd87ce 0xd741b083d89c5b) (w 0x39162f786a69c7b 0x354a727c5431695 0x2acc5b98927096e 0x24f42e18e1d0fa2))) (q (q (w 0x1a9472288df0e12 0x243c2fa893303f2 0x37d42e58e1e83f3 0x24f43768e048beb) (w 0x31b270fc9270bea 0x1e5c6fa8e518d2e 0x387c4a48a970f62 0x27c26fac3e7124e)) (q (w 0x24cc46f825900f6 0x31b447b862b0b9a 0x1a5c34c85bd0da2 0x2a8c3f888110d3e) (w 0xf9c2a18a971376 0x25243778e0493e3 0x250404c8df513e2 0xfec59949f183f2)))) (q (q (q (w 0x25242a4888c9beb 0x3c29c8c231872 0x24dc71f85190b02 0x15b40074e1f89ca) (w 0x142c29885191ca7 0x5342fa8927083e 0x1bbc4a4839f111a 0x24dc34b894518da)) (q (w 0x394272bc9411cab 0x1d247014e518bea 0x6fe0f18549037e 0x1d2636a85391871) (w 0x25240df888d10de 0x249c34b89450dde 0x2640c08e571ca2 0x212448789f11256))) (q (q (w 0x28520dfc1f91282 0x1a5c63685bf09ca 0x39543a44a158d3e 0x4744468e51124e) (w 0x249c50a87f113b6 0x29c23a4c1171ca2 0x47408b874919f6 0x2856212850c8e93)) (q (w 0x2644248749037d 0x24ac48781f91282 0x394c0c941bf93e2 0x107c298850b0a3a) (w 0x17d449341938016 0x1ae463685350326 0xf5a0c9c141126e 0x64c702474993da))))) (q (q (q (q (w 0x27c40df892b1282 0xcd20c9c1f90132 0x2c0cb836506ba 0x1a6447b810b0a32) (w 0x6fe34b89450a6a 0x2621b2c1d90b01 0x6fe0fc8941037e 0x37f24f8c7f10d3d)) (q (w 0x33ee34b8945070a 0x12e46b287ad0875 0x2e6471e81908877 0xc54088843b104a) (w 0x17d446f893d19f6 0x10ee49b88b11c2e 0x17dc53280531a59 0x387c4954d2d80f6))) (q (q (w 0x1f140b489df01d6 0x1fc43fc87431376 0x24f42df869f0ff6 0x24cc08e81e31a5a) (w 0xc4c5cc8a41111a 0x28324efc9371162 0x1a7c49585bd083e 0x1f044dd87f31bba)) (q (w 0x14c2294a0d8f7a 0x12f449e85f714ca 0x7b45068585094e 0x249c03d89df104a) (w 0x2baa4efc00b0876 0x26c44dd87f11c42 0x29061f381251bba 0x1d40658c4507b9)))) (q (q (q (w 0x209405a8189128e 0x7b44468e1310da 0x7640f1818b03d2 0x62e00589371162) (w 0x1d0c02b8c4714d5 0x24ac3e48a0d09ca 0x237c0c58a410b02 0x2c21d892713be)) (q (w 0x10ee2b68c388317 0x29324efc1e30b01 0x6420c5c8490316 0x14d449f80e50766) (w 0x14c4720800e81cb 0x22340a689370a32 0x2c07289490a92 0x33ea072ce050a72))) (q (q (w 0x380471888df01d6 0x23dc29a869f10da 0x1a644a487f1128a 0x37742a189bb0d2e) (w 0x62c29c80e51256 0x38144a040e59092 0x64c0df80e48317 0x243c0fc89410132)) (q (w 0x39621084508133 0x30e204cc0991c69 0x2640c541918aba 0xc54343409983f2) (w 0xc8427680e88317 0xc3a074c13701f2 0x3c70741938d5e 0xa2417183de837f))))))))) (q (q (q (q (q (q (q (q (w 0x13b630a8ce883f3 0x1a0a0dfc937037d 0x5047204a4185be 0x311e1658626988b) (w 0x166a674c4e914d5 0x12543734cfb8b1a 0x10642254d2d8926 0x380e2728b5a9c03)) (q (w 0x250206dc0db1265 0x189a707ce0d0d4a 0x1c2c7074e1f8592 0x3852706ce0d1282) (w 0x3ec1f14e0f89d6 0x38c62f186a69c43 0x168c3e88ab31aa5 0x26f46a94e358b82))) (q (q (w 0x249c25b89a50b82 0x175406d88de937b 0x354c3c88a510bde 0x243c35389270b7a) (w 0x2dcc49340db96e6 0x383449780db096e 0xf9c3158e3481b7 0x27f436b4d53924e)) (q (w 0x36c2f3893c9c6b 0x29406a40db8d4e 0x385c49340a589ae 0x38f62f585e911be) (w 0x390634384950cfd 0x14c418781bf1c7a 0x18545d784ed0d5a 0x36c4a089371162)))) (q (q (q (w 0x38f41c28a4c9c7b 0x36c4a0894518da 0x36c4a086970cb2 0x394634b89409c7b) (w 0x14e42c04e5381b6 0x283455d844c9cab 0x14d443681e907f6 0x1a6447b8c1f0836)) (q (w 0x25142988525037e 0x24f42fa89271ca6 0x3834497890f1c7a 0x31d2506c0db1282) (w 0x5bc46f87410b9a 0x307c506805700f6 0x24f42fa892701d6 0x7a434c88f71c7a))) (q (q (w 0x36c4a0853510da 0x38344978e53128a 0x113c20c8932941b 0x15c25385bd0b7e) (w 0x1fc40b685870d3e 0x1ed44dd87430f7a 0x37d44958ddd024a 0x6fc43681e9141a)) (q (w 0x251429285350a62 0x17d449383fb1ca6 0x24bc4878e3d127a 0x283606d89411c1a) (w 0xfec55dcbbf1499 0x383449785f5124e 0x283442480db1282 0x31d61fd844a983f))))) (q (q (q (q (w 0x377620b84c30bd2 0x212406d8abb1281 0x191433f4abb941a 0x11840a085089c7b) (w 0x22c434c88f701d2 0x212406d89410132 0x294470e4099941a 0x1a7c46f89330fe2)) (q (w 0x243c2de85eb0ba6 0x19f270ec0db1282 0x26424d849118da 0x185455d84051c3a) (w 0x307c49e84e50d72 0x2662988525037e 0x129c37686410cf9 0x2acc54b84391292))) (q (q (w 0x1a7c3f887f91376 0x383449783e507ce 0xf9630a80db1282 0x16342cc82311499) (w 0x17442e288df1266 0x36c4a0861507ca 0x29aa1f2c93d1c3a 0x106c01488df9c42)) (q (w 0x167c22584550d1e 0x185455dc3fb0b2e 0x38741f289270986 0xf965068849127a) (w 0x29ac01480791c41 0x167c248868f08a2 0x2aee1fd8abb0b2e 0x1e404289d511bd)))) (q (q (q (w 0x112c2288493092a 0x126c37048df87f6 0x237e35588df0932 0x209404584c508a9) (w 0x237c4a48a7f03d6 0xf9c1fd8abb0d86 0x24ac1f285f5124e 0x6fc29a886d0132)) (q (w 0x383449785310a4a 0x283442480db1282 0x17c42eb8dea904b 0x1a7c3f88a510b7a) (w 0x17d449388250b7a 0x24bc04c892b07ca 0x243c06d89411c1a 0x2662988525037e))) (q (q (w 0x1e40dfc4930899 0x29ba1f2c1410a16 0x26470245f58212 0x160204cc0db1282) (w 0x10b428240db8a8a 0x14dc2318513104b 0x34b4341486d9c7e 0x243e275850691bf)) (q (w 0x29c2506c10902f5 0x1a3c2cb4a6f8286 0x166c70c859694ff 0x33a260fc68f1577) (w 0x1e40be4c6d81f6 0x2ed43648a7e9bd7 0x23dc18e810b066a 0x26434b8699128a)))))) (q (q (q (q (q (w 0x381435389409c0b 0x25242a189bc9c0b 0x38366b886eb125e 0x26f26bfc13f1afd) (w 0x2524379892f0a8a 0x294c09d888d0362 0x1a4c272892b1afe 0x24cc04c88b109ea)) (q (w 0x5f41e683528363 0x374c0248053111b 0x38346f249bd827e 0xf8c47b89bd1256) (w 0x6c407d81090216 0x24cc04c86a50b7a 0x17bc5ca85ed127a 0xcd20d8ce050bce))) (q (q (w 0x23dc18e810b1a82 0x22c434b8699128a 0x6c44a08099126e 0x26f618e8bd29163) (w 0x1a6447b8a538212 0x4fc09a83e30132 0x6c44a080991162 0x22c637e86a28363)) (q (w 0x354a47bc3ad06a5 0x95c1a84d41896e 0x25246a0892e9aa7 0x1a946be89330e16) (w 0x6c41fd8927172a 0x342c72841b19ca2 0x317a0d8c1b1127a 0x251452689338216)))) (q (q (q (w 0x285a49ec0990362 0x24f471d4a4d9b7e 0x22c20d8c1b1128a 0x3e419b48b18bb6) (w 0xb0c11d493d8462 0x6360c683689a83 0x21226dfc2311529 0x11326f2c1b11c2e)) (q (w 0xee45cd4e058102 0x141c2148d389737 0xb8432a4d398a16 0x8c418f83329c1b) (w 0x287e17e8a1e9c2f 0x38661cc839d1459 0xb0470ec0350475 0xb5c12542c18b2e))) (q (q (w 0x284a125c5a30b4e 0x13145f442d78b1a 0x38862e5869e97d3 0x2400780130f8d) (w 0x4043904e3b90ae 0x3645904e5189d2 0xd861b081969643 0x394e26084cd001d)) (q (w 0x395e2e285cb1301 0xd0a72cc3b715e5 0x39764e18e5b824a 0x347a72fc53510f5) (w 0xa1a68fc98b0012 0x356a730c033004e 0xd840e74d5b89d6 0x12e40f2858486c3))))) (q (q (q (q (w 0x3996312859c9cc7 0x89216bc5d905ad 0x1c743a7812f1856 0x194a112c7690eca) (w 0x104a3a7c2ed0946 0x150c27e4e678912 0x39ae3de857c9cd3 0x1692736c69b114d)) (q (w 0x3643c24b4d969a 0x39c65698e6f866a 0x39ce02285ef051d 0x1e125d2c2351749) (w 0x39de06c8e758226 0xa0e02782831ce5 0x23023e5c7cb0b49 0x2b9c62e4e738baa))) (q (q (w 0x16f42f688b500d6 0x1ac20589b29cf3 0x76c73c86a69cf7 0x8e43c281451106) (w 0xe0c431804f022e 0x12dc5434e79952a 0x13c73b8e789cfb 0x39c618e804f1ce2)) (q (w 0x39de2a781e30fad 0x22e473b8b511179 0xcd406c878502a2 0x235c566888315a6) (w 0x2ea41ca83a90756 0x23141088e71069a 0x37241474e71863a 0x2fbc022804f0506)))) (q (q (q (w 0xcd419980d90f0a 0xa0e18e88c515a6 0x2b346abc3a91aad 0x84473888a30506) (w 0x2b32141c31d118a 0xa0c5eb88c50422 0x39c62a485809b93 0x2f5c1088ba51359)) (q (w 0x372419988c50506 0x8545f14283863a 0x2f8e5288ba59ce6 0x152444183951669) (w 0x1f3c4078b4b0da6 0x2cd610a862b0b4a 0x16f459a85e71195 0x22f4141883f063a))) (q (q (w 0x35f446b88c116a2 0x2302141cb950d4e 0x175c59ac8cb1836 0x306e2de82150bd2) (w 0x2e146e4c5931769 0x84c10a8c669ce7 0x17642f58b3498cf 0x306c45a8c671146)) (q (w 0x1fec3af85bd042a 0x23e259ac7f114a2 0x54451748f98226 0x306e34b88ce945f) (w 0x24e47374c678506 0x39de1188c689cdf 0x234a73ccc6711a6 0x20fc73fcc671266))))))) (q (q (q (q (q (q (w 0x84437783bc9d03 0x319c469831d118a 0x235c59a869e877b 0xa0c4678e81077a) (w 0xbdc5f843bd8b7a 0x2e74105883e966b 0x2cd413a88cb00ca 0x24b440d8213042a)) (q (w 0x24b646282110e0a 0x552633c69711a5 0x23e2740c25501be 0x9745bb4e83863a) (w 0x1a5c62f88d296ef 0x39d2742c283119e 0x2f5c74280d904b6 0x39d41d4834c9ceb))) (q (q (w 0xfec2274e75863a 0x1a5c50788d29d0b 0x23042c683bd141f 0x232c2e888b50b8e) (w 0x233c73c88a30b9a 0x76c43143bd8506 0x3ac44181691a7e 0xc747378c4f0296)) (q (w 0x39d44628acd022e 0x1a7c3fd87430422 0x20fc1de8283119e 0x150c36848639cfe) (w 0x24b64968c669cff 0x276c36a83951359 0xa0c467869f0fe2 0x150c5f388d7077a)))) (q (q (q (w 0x2f9c46b892d117a 0x1a7c3fd875f10c6 0x233c73c88a3077a 0x185446942838506) (w 0x54473743bd8d2e 0x8d415483a3135a 0x23141088acd1582 0xa0c45c8e75063a)) (q (w 0x218e032816e8507 0x36b2496c10b1765 0x171446082310c2a 0x1f3c2d24c678b7a) (w 0x1a4c19b4e6f8ef6 0x172c63388ca9ceb 0x39e64e189f098cf 0x319e63385d11145))) (q (q (w 0xaa450f82530511 0x228c46082311c2e 0x188c46585cd0b7e 0xe1446282110c2a) (w 0x8d456f4e878b7a 0x3a2e2f688b49d13 0xd12746c1f707b5 0x16345074e8f9cf2)) (q (w 0x319c2e388b51182 0x232a507c69f0b7a 0x283e34f8a0f0b9a 0x2eba748c63b15e5) (w 0x27cc45a4e93870a 0x16f463383bd1146 0x37621dec69f141e 0xf621dec3bd1bbe))))) (q (q (q (q (w 0x23141088e930326 0xe541de4193870a 0x233c14188ab0326 0x39e46ec41938d4a) (w 0xf6436583951d0e 0x385c1998a1f0d1a 0x22ac46282110462 0xe1435288cf0506)) (q (w 0x27ce17883d8877b 0x1d7c6ec8bf1072a 0x283c2e687fb0efe 0x22ac1c283bd1146) (w 0x233c0c988cb0506 0x17c45dd41938d4a 0x163463e43bd8462 0x2eee0f58ab8941f))) (q (q (w 0x2fc440d82f115e1 0x2ae440d4af1966a 0x22e240dc1d903f6 0xf5c092881b15fe) (w 0x42c50f8693107e 0x8c46fe8e170666 0x45c4418af11146 0x37641a28395073e)) (q (w 0x1fe43bf875f0f8a 0x233c46b869f0ff6 0x8541c287010dde 0xa0c45588c50422) (w 0x8460c9852b117a 0x206e4e9862b1b65 0x64c10887031195 0x22d474383bc8423)))) (q (q (q (w 0x233c2e685cb1146 0xe1438187011196 0x199a0c9c2110326 0x14e437342119526) (w 0x1de436943bd8c52 0x18ac3e58c5c917b 0x175445188c100d6 0x1f2e2de82150bde)) (q (w 0x391c462c5391695 0xc843e78785101e 0x2ed473985a51b46 0x230441f862b0216) (w 0x85427285d50f96 0x1a9c2de8d7d11ae 0x3a2c35287091196 0x1f3c5d247858d4e))) (q (q (w 0x27ba3e5c5bd0ef6 0x220c092883f022e 0x22ac10a8345025a 0xa0e3c288b90506) (w 0x15c13a8be30ead 0x84c10a87cb0506 0x22d42de87851172 0x17bc45142138bda)) (q (w 0x9d2109c6a70426 0x42c59342159822 0x13a465e42838416 0x1d260fb87488f0b) (w 0x5ba3e5c3771c2d 0x12dc2be483f83ce 0x2b341d38b809107 0x306a451cd9b179a)))))) (q (q (q (q (q (w 0x64e0c988d30426 0x126c21542139cda 0x22d650988ab8b6a 0x1d5a45cc1e301b5) (w 0x1a6446748c194d2 0x233e191834c9197 0x2a5a46bc313051d 0x190c5f94a93880e)) (q (w 0xbfe17f8b4895e3 0x2bfe29c84a70b09 0x234a59ac3ad1b09 0x9d2109cd490426) (w 0x13742c548d380ae 0x229c10988ca9693 0x6c442441938326 0x84e2428c468363))) (q (q (w 0x3a42424c6ef1c4d 0xc6461848a78dda 0x2e062e18abe9197 0x290a5d2c0d91a31) (w 0x17fc39b4a438dde 0x228e37c88a28e6f 0x7e21c7c6f9071d 0x153424641f985fa)) (q (w 0x15360f88ca2891b 0x123249ec3211279 0x23441a448d8956 0x1ec4a14be391de) (w 0x3645ae4bf191de 0x64c0788c2896bb 0x306e0098cee9823 0x21325d5cbab1b39)))) (q (q (q (w 0xd12546cb69151a 0x275c6ed4b69848a 0x102c08d84fe93af 0x30c62f782889853) (w 0x1fc2169c2d30b49 0x4940b5472b8e56 0x31763558694988f 0x319e0a081370f49)) (q (w 0x15463b187b90aa1 0xd123dcc40b09fd 0x7bc0cb47d38fa6 0xd120f7c1d503ae) (w 0xab41134c7d8252 0x328e0838d86844f 0x32f609b80f902f1 0x21b2677c20b02fd))) (q (q (w 0x2f6c1438acd04a6 0x32840fb83cf08d2 0xc003817f02f6 0xe0c1c2831d0106) (w 0x278c085822f0676 0x263a117c8f90d26 0x119c29b486d8d2e 0x15144b648f988b6)) (q (w 0x150c4504d198a92 0x1ba268ccd191126 0x153c27e4d878c92 0xa1a6cec12d1b37) (w 0x1a5c4bc4da384a2 0x376634b89769b67 0x1dc50f8da30551 0xc8465088f908d2))))) (q (q (q (q (w 0xddc1c1821b0d26 0xcec19b8381070a 0x8be118822f0216 0x218247cc69712d5) (w 0x205a6d1c81903d6 0x368e6d181df03ca 0x2d662dd860516b1 0x12f44aa89471051)) (q (w 0x4c3f74ddf896e 0x389e418800f0012 0x2dba736c6eb1515 0xac439b4b6f8766) (w 0x2d2a739c6630cce 0xf045a349fd93fa 0x3a1e08088ae968f 0x3a2e02280490a15))) (q (q (w 0x38120c2c1850dad 0x152c3684e0587fa 0x366e08f8d9a9d23 0x60a749c78f0825) (w 0x64c04d41838326 0x2dee0c98b7a8137 0x1c52388c1930e21 0x64c38f47158326)) (q (w 0x1c5e0c987168e3f 0x1da238ec1930e39 0x64c05847698326 0x1dae0c9876a8163) (w 0x1c6a3b2c1930ec9 0x64c396471b8326 0xa560c982948e5b 0x28b2098c1930261)))) (q (q (q (w 0x64c6254a2d8326 0x60c980009897 0x35424a5c1931295 0x64c70c4d518326) (w 0x64e0c982249c33 0x15da112c5130ae9 0x175c5074e958a26 0x95c2ec85b4941f)) (q (w 0x12e441b4e978b1a 0xae43404e9992b6 0x1c443974e9b858a 0x1d4274ec06f0e5f) (w 0x12dc3334e9f8e3a 0x2400787dc9d43 0x115a751c9730026 0x127c71d4ea58e3e))) (q (q (w 0x1bbc6c2893f0a26 0x3a9e1c28c430902 0x1a7a754c5251c75 0x16923f2c7e50fe6) (w 0x1a7c12287f114a2 0x3a9c42483a69d57 0x3612753c84110ae 0x11d42264af195e2)) (q (w 0xfdc71f80271d5b 0x7840f388609d5f 0x26a610c89a89d63 0x142a073c0e716cd) (w 0x32a5b3cd39085a 0x32e03e89470142 0x3ace16482bf07b9 0x3ad612c84290b6d)))))))) (q (q (q (q (q (q (q (w 0x3ade2a0853b0f41 0xd4c459824f1551 0x3ae61db86e89553 0x2275dc2cb0151) (w 0x8f45c74d059a0a 0x3afe1e586a49d7b 0x3b064c5831511d5 0x3b0e30186090d95)) (q (w 0x3b162e885cb1d81 0x10aa763c699131d 0x174c2da4ec98092 0x3b3634b89929d97) (w 0x263c1e583c31d86 0x379c6ba43c39d7e 0x3afe0858d9f066a 0x164c2da80530b65))) (q (q (w 0x1a4c19084f51906 0x181c302833b066a 0x1e843b684129d9f 0x39262148e488827) (w 0x5fa768c6991209 0x1e02769c17d01b2 0xd0276ac135027e 0x171c7604ed7848a)) (q (w 0x180c6994ec18b7e 0x17b42cc4d338c0e 0x9cc59d821f12aa 0x2dc276cc6070c06) (w 0xe143654b71843e 0x1a5c34c8993120a 0x5b276dc6030c12 0x3b6c4c741e183c2)))) (q (q (q (w 0x3b3276fcd0b1dbb 0x263c76f8ee18e06 0xd3448e4edf9a16 0x1e02771c23d048a) (w 0x3b96769817d0282 0x168434e83fb0bf5 0x3b5419486949dcf 0x5f4085810909e2)) (q (w 0x3b6442b817f1da6 0x16642ce8ee7131e 0x9cc13b821f00ae 0x181c30182a70c12) (w 0x3b66475898b0b86 0x215c0bf81091da9 0x15c475895500d6 0x34cc4aa4ee787f6))) (q (q (w 0x247477383529a67 0x3b9e11e88eb048a 0xa7411d831d1dc5 0x3b8e4758245123a) (w 0x263c77182391da1 0xcc76a4ee38bda 0x2554035885702fe 0x3b9c2cb859d1dc6)) (q (w 0xd4c303860300ae 0x8f44758245123a 0x22640a78cb29dab 0x18ac51085490a86) (w 0x1bd475189971bbe 0x232417885fb0e16 0x11a4232845f054e 0x23ac4c585c30b42))))) (q (q (q (q (w 0x87c2cc859d07f6 0x24741a98ed504f2 0xbc476c823d048a 0x170c1e186070c06) (w 0xf544758edf1316 0x199c5b98dde87ab 0x1bd475189970c56 0x1fb434f898f0e16)) (q (w 0xf543ad875f0fee 0x117c15388c905e2 0x262c2e1846908ca 0x20921eac8eb1dbe) (w 0x3b723f6ce4709ca 0x183c51648c987aa 0x23241ea86a49443 0x232637a86e287ab))) (q (q (w 0x3b926efc0fb0f01 0x9da76ac17f0212 0x19c41a74ed9848a 0x2dac7614edf869a) (w 0x9da771c2a31326 0x19c41a648c19182 0x33ba338c31d135a 0x3b0a773c0850212)) (q (w 0xa8c4c98b6b0dde 0xf0c464886c9d87 0x3b6a774c6090c0a 0x263c77489930dde) (w 0xf0c30286091192 0x12f43f28a008787 0x3b0476d87051d46 0x11941898e2705e2)))) (q (q (q (w 0x265c315845f08d2 0xf5418a898b0786 0x35244c743c39326 0x35621e1c9930786) (w 0x1f9618e86070c12 0x21b2141c283045d 0xf0e1ea83c31c8a 0xf561e185d512fd)) (q (w 0x25fc3038605162a 0xc4c4184a018786 0x320421f88eb00ce 0x3566500898f1d8a) (w 0x3a4a760c06504ed 0x280476e4e938e3e 0x9e45b8843c9db7 0x181c301895500d6))) (q (q (w 0x21e25b8c8eb0b7a 0x175c4bf4ee98a6a 0x2e3c5b84eeb8786 0x3bac4aa8b3b047a) (w 0x181c30282f111d6 0x1fec3af867b1316 0x25fc34f87f91566 0x263c2de8edb0786)) (q (w 0x11942348e3b1402 0xf0c4bf85d908be 0x356420385b28cf7 0xc54713898b0976) (w 0x19ec30386050626 0x3b1434f87f91566 0x28044c783c312fe 0x117c23284691c76)))))) (q (q (q (q (q (w 0x1ac540827896e3 0x1fec3af8b7111d6 0x180c1788ec50d3e 0x38ec500898f0c0e) (w 0x19ec22f846508d2 0x165a33dc67b1a66 0x3b1a5b8c5991c3a 0x25fc3038605162a)) (q (w 0x6040e84d598786 0x35641ea8ec69c3b 0x3566202859c87ab 0x2daa762c12909f9) (w 0x263c0858ecf0d2e 0xa8c1ea8a01120a 0xf0e1e1897f0cf6 0x1fea1eac31d1709))) (q (q (w 0x4246ef467b99ee 0x33de0a783529403 0x1b26efc9bb1349 0x1ac13c406d8e5e) (w 0x35a61ca8d688e5f 0x99c13280531ba5 0x39360298e4c9d9f 0x10b276dc76b0fbd)) (q (w 0x18bc5164eeb80a6 0x150c25b89fc9ddb 0x92c38e87549ddf 0x1e040388ee49de3) (w 0x3b961048cbd1946 0x2692779c38310f1 0x150c73f880d0f5e 0x16a467c83449cff)))) (q (q (q (w 0xeac67b4ef5848a 0x1dfc3e68ef5123a 0x15dc5a58813101a 0x139476787ed0a72) (w 0x23ac23484650546 0x18ac73f89650bde 0x1c2c4b985e71316 0x255435286f5132e)) (q (w 0x16f42ea897f0bda 0x78c4fe42a38d4e 0x150c2be4cf78a92 0x14da77bc4b71d9f) (w 0x5e277cc4f5020a 0x150c69e4efb820a 0x102c5428b4a9a7b 0x2ad655a8aac950b))) (q (q (w 0x3b1a77ec04d0859 0xa8c76e4ec78546 0x1f963f289649dbb 0x262a436c2a310d9) (w 0x3b86151898f1dc2 0x18d62a386350da1 0x2c4276ecee11db9 0x2c462748325028a)) (q (w 0x1fe2770c4af0b0d 0x13ea663c69f198e 0x14ac4b94eff8912 0xa8c4c78ecd12e7) (w 0x12fe03284be9d9b 0x3ba2780c06b0881 0x196c3684ee983d2 0x264c7748edd0b0a))))) (q (q (q (q (w 0x1734663465b90ae 0xa8c4c78edd1e07 0x14d40d488789e0b 0x29ac15b82b501d6) (w 0x12dc25989550e6e 0x1fec3a389371e0a 0x151c29e89931dd2 0x196c2a1896509ca)) (q (w 0x1fc44ed87f90f8a 0x263c2e688570d3e 0x241215bcedd0546 0xadc766465b9d8e) (w 0x33442ce42b791d6 0x3c0420383f10b76 0x283c4aa806b1902 0x1814331862b12fe))) (q (q (w 0x1fec3af86070c06 0x1fdc3f387f91566 0x3b742e688570d3e 0x3822301c2a3131e) (w 0x263c76e86078b9a 0x215c4c98ee90546 0x12dc39a895490f3 0x25fe5ee866912fe)) (q (w 0x2472301c60312c9 0x28b4369839918aa 0xbd430184b30cbe 0x259444c897f05e6) (w 0x14f42a385430a92 0x17f415b88790a72 0x1f9c3f889db126e 0x1734766869f0fee)))) (q (q (q (w 0xa8c4c78edd11d6 0xade151898f0d2e 0x264a301c12516d1 0x3b0c32d465f90da) (w 0x1c7a15bc2b7132e 0xada32dc11b0246 0xade151898f0d2e 0x13ea43cc6330ec9)) (q (w 0x1574538497f880e 0x264a763c14f19a3 0x144215497392e6 0x199c15886629e0b) (w 0x2e8e5d1869e9e0f 0x34ce2de85cb1a65 0x3c26151898f1dba 0x1fe43e28ee90b01))) (q (q (w 0x263c7668f090d3e 0x1a5c4c988570546 0x1c5a785c2a3131e 0xec1a24f0d881a) (w 0x12cc2c3403b824a 0x150c76189969e1f 0x35b2788c9731e16 0x20c404689e303f6)) (q (w 0x2ab425384bd12aa 0x14d42a488990b0e 0x25942728ec3132e 0xf0c22f829d1e22) (w 0x1fe43e28f0b056e 0x3b74151898f0d3e 0x215c4b989931dd2 0x34cc151898f1da2))))))) (q (q (q (q (q (q (w 0xa7676e82a3131e 0xa7215bc72d0ea5 0xa76151898f0d2e 0xf7a126c2b70499) (w 0x29444f842b78756 0x111c221859e8ea7 0x197c499829c8887 0x2a5c6568e6690af)) (q (w 0x2c2425984ad0486 0xe542be867b1b2e 0x24dc2fe838507ae 0x1fe43e285430786) (w 0x26ec6ce889903ee 0xa743f889db1d9a 0x215c48e865f1dee 0x265c34f87f90f8a))) (q (q (w 0x17f6151898f1d9a 0x21b44c987031dc5 0x17f647585fd1316 0x17f232fc9db1695) (w 0x3b342bc829d045e 0x17f6151898f1da2 0x24142fe86971d85 0x263c34c82a3131e)) (q (w 0x19ee3f285fd8546 0xf5a3f2c1790539 0xf0c0ec81eb1de6 0xf0e76685811d9a) (w 0x1f141e18ee51061 0xa8c4c7869f0ff2 0x3b4414e85fd12ca 0xf0e1ca82a3131e)))) (q (q (q (w 0xa7408583650fc9 0x1a7c3fc87c51d9a 0x212a1b2c2a3131e 0x1a7c1b287fb022e) (w 0x19ec4c7891d0786 0xa8c4c78ed10546 0xd96253844c8547 0xa7215ac2b50cd1)) (q (w 0x80477d43c39402 0x181430486e88cf7 0x2c8a302c2a30a72 0x182615185390bfa) (w 0x3b5401281b90a6d 0xf1c37783cd0786 0x15244cb8d050c0a 0x4dc0cc88990f02))) (q (q (w 0x14e4304813d0282 0xa9c2fe89650546 0xa74234846508be 0x967848ecd0af2) (w 0x66602c812302d5 0x196c38f841109fd 0xa8e0328278853b 0xa9e4918bf9113d)) (q (w 0x9da1e1c6631311 0x1e0a113c275044e 0x2fea14ac375052a 0x112a1baccab070e) (w 0x1e8a1c3c5dd09b2 0x3a9c42f445f80f2 0xd3a232c84510ba 0x2f9c4914469875a))))) (q (q (q (q (w 0x9842db45fd9346 0x1826553834e8c0b 0xe8c1d482190551 0x1e06012834f06a2) (w 0xf6a00fc019003d 0x188c2ce47838756 0x211462f88468fcb 0xd5e1ab86d49063)) (q (w 0x215e2e9863b17ed 0x1d92436c3ad15e5 0x167a44cc2f505e6 0x2492475c6150bd2) (w 0xcea482c90d18be 0x24144d1491d96d6 0x24de0178d40920b 0x25ea4aac3ad185d))) (q (q (w 0x8641a649658e0a 0x1bbc4b249738436 0x262e31d86e292cb 0x263e2c6863b1d95) (w 0x16a24c9c3ad0dc9 0x31a447f4997848a 0x264a500c979122e 0x1bbc48688f50d56)) (q (w 0x174c2cb4aa7921a 0x8c00d82749647 0x241a00dcc7d0e3e 0x2fee4868901131e) (w 0x941058b6507b5 0x32ae311823a96cb 0x241c591c58d1645 0xe9a656c90113ce)))) (q (q (q (w 0x9415443a7804a 0x27b601289ec8553 0x1ff2521c0251485 0x9455b47fd804a) (w 0xdf6012837c956f 0x2b32547c025151d 0x941bc4acd804a 0x2016012880486f3)) (q (w 0x2e225c1c0251705 0x945e54b89804a 0x291e0128a469797 0x295a1dbc025076d) (w 0x940ad4a57804a 0x2fce0128bf282b7 0x300a1bfc02506fd 0x945f04c03804a))) (q (q (w 0x2cfe0128b3e97c3 0x22459c0251165 0x944884009804a 0x2d0e0128b429223) (w 0x3a4a3c025128d 0x94009400f804a 0x33b60128cec8027 0x33222a6c0250a99)) (q (w 0x9469f4cc9804a 0x2e660128b989a0b 0x228a187c025061d 0x941c748a3804a) (w 0x2fae0128bea871f 0x1ffa5cec0251739 0x9465447ff804a 0x123e012848e9953)))))) (q (q (q (q (q (w 0x3962699c0251b81 0x9450f4d3f804a 0x35060128e52943f 0x306a3a4c0250e91) (w 0x9475c4c1b804a 0x32e01280ca9adb 0x2bc24d4c0251351 0x945544af1804a)) (q (w 0x2224619890c804b 0x18e417986689553 0x19245b54c338cc6 0x1bec1d986e707b6) (w 0x394e09987a29b83 0xf5a5e5c70d1795 0x243f44e5985e2 0x3ae662789169d4f))) (q (q (w 0x386451683970aa1 0x28b600987a28aa3 0x13342608d410012 0x4c00787ba9d87) (w 0x7cc40b4ecb8012 0x8345a44ecd83f6 0x4c0078ea69693 0xf8418483a69d4f)) (q (w 0x45c0bc4ed187b6 0x27b450f83d69dab 0x290c18f8a1e9dbb 0xe14683833b066a) (w 0x3b8e1bd8a1e9487 0x22240fb8a3d1da2 0x28da772c6ef1152 0x4c3ce438f871e)))) (q (q (q (w 0x287c1ef4ee98012 0xe241bd83a71de7 0xe3a768c6ef1da2 0xe3e1c28d070dde) (w 0x3bee3a4822d0521 0xf841ed83a3143d 0x2fcc50f89289e13 0x37ba494cf0906f6)) (q (w 0xf041544f0b8782 0xd861b081d49e23 0xda41a681c31d01 0x9601282a90646) (w 0x33ea0e1c5f11b49 0x3c51643698bb2 0x18542cf4a2d8012 0x85c19b4cfb8bd6))) (q (q (w 0x1d3c0ea4da58436 0x37c61e08df08e9f 0x300a6c3c3c11b0d 0x8c41b44df19be2) (w 0x86459e83509d03 0x28fe09f8a3e967b 0x3c4e180830b0551 0xaa278ac2311581)) (q (w 0xada1dac3bb076a 0xe446fe42b79dc6 0xbf418480248723 0xd92012c3ad07b2) (w 0xd960b7858500ae 0x15d21ddc5fd1215 0x3b8e49f8af3093e 0x24009800f0029))))) (q (q (q (q (w 0x3c5e08b8be6802b 0x113a0e1c2310385 0xc943f44f1988ee 0x3ba60078ee89e37) (w 0x199a1d1c3a30551 0xc746a9462f8c5e 0x354c3488a129e3b 0x20c6418885c9427)) (q (w 0x29a76ec1891db9 0x6e41eb84830626 0x25e2053cedd13da 0x235276ec91718be) (w 0x3c2278fc21718d2 0x15c14342b7856e 0x1c140ff82b69e13 0x17c450f8290856f))) (q (q (w 0x27b2790c2310f96 0x3a3674683e10612 0x19fa1d1c3a90745 0x3c8e48389e70bd6) (w 0x3c960a2814b0fb9 0x3a5a793c6330da5 0x284a794c2d716ea 0x5144a14a138bbe)) (q (w 0x22ac2db4f2b8296 0x3cb65ba85b49157 0x2f82567cacf0ccd 0x77c44e4be1904e) (w 0xc7456a87809e5f 0x3cce6ab8acc9e63 0x3cca79acb4f0b51 0x3b241474f33863a)))) (q (q (q (w 0x3cde2f186a29d93 0x2d2c3688ded1201 0x3ce61168ade9bdb 0x3cee09981391285) (w 0xe0c0868a3b014d 0x28ee31f85b4814f 0x3cf626484d51039 0x2e6e1548ab11735)) (q (w 0x5a2392c7251bb5 0x158440e4f3f824a 0x3d0e32286829e83 0x20727a2c0771285) (w 0x2f8c4ac4f478ad2 0x3d2e02389429e93 0x373624684091b99 0x3d3630a85eb0b31))) (q (q (w 0x385c5dc8adf0551 0xa3414882dd06fe 0x45c0ec8d829e9f 0x1e8a7a8c17b02fe) (w 0x9a27a9c08300ee 0x293c7a74f5580a6 0x8a41544f4f8462 0x3d5e19a833b063e)) (q (w 0x28827acc1e31b05 0x22bc1f44a218c1a 0x3d620e1cda50386 0xe2c43448af8a8a) (w 0x3d6632686e89b4b 0x10fa665cccb02d9 0x33c46014f5b8f2e 0x20c03b83ee9807)))))))))) (q (q (q (q (q (q (w 0x24f42f58f4f1e9a 0x16347a64cf18462 0x3d1e2b88f469e9f 0x148e291852f1d4d) (w 0x274424d8f131d91 0x95c6a98a130646 0x274609c8e528a5f 0x114422a8491085d)) (q (w 0x354e3478a8e9427 0xfaa6e8cdd10b49 0x8f41a24e5396da 0x5140a587a29d93) (w 0x198c1f88db09ebb 0x3d7e2a18a849b63 0x3d860f684bd0b0d 0x233e50f83cb119d))) (q (q (w 0x34b440e86b116dd 0x158c0ff858b08ea 0x4d41a84b6f8766 0x85c10c82889ec7) (w 0x3d9e34885ba9ecb 0x281c382854312ed 0xc4c5724f698d72 0x3dae21585ba95cb)) (q (w 0x3bca7b6c6471515 0x3a341c4837b13da 0x314c4d04e8d83ee 0x2682629c5390a86) (w 0x314c44e4ef392aa 0xe8c1ec4c538a8a 0x3dc618a861d1edf 0x9649486ab0049)))) (q (q (q (w 0x1e927b9c08d0521 0x2dd46dc4f758272 0x348669086629eef 0x3de610b8f4d1199) (w 0x9e2552caa509f9 0x101c57547598eb2 0x3dee2da85b3047a 0x2f227bec04d0855)) (q (w 0x21241d34f7f8972 0x3e0e0348ac29f03 0x1aac371849f127d 0x2af60f68abc9f0b) (w 0x1cf4431c1ed10c5 0x1ff27c3c1ed1572 0xdec4a34f898712 0xeac0fd891107be))) (q (q (w 0x323e647816a9f17 0x3b7a291cd6f0a45 0x3a9a38cc34d0e32 0xb9c3294d6f8a26) (w 0x3e3e31e85b89f1b 0x27b27c8c61d074d 0x3e4e36583d90c3a 0x3e564538f91142d)) (q (w 0x20727cbc0bf0551 0x2fcc50b84810a26 0x24fc6c28f850c92 0x234442483a71f33) (w 0x1e0e0fb87829f37 0x32ae2cb8cab0b35 0x18ec4538f910cfd 0x8e42cd48a797d6))))) (q (q (q (q (w 0x19743684f9187fe 0x1ef4408857d0cbb 0x16da7cec9bb1546 0x18a433f4f9f809e) (w 0x306c26186869f43 0x165c356830f07f2 0x8747254fa38b32 0x238a7d2c5bd042e)) (q (w 0x287c1474fa797fa 0x1a247d14fa9949e 0x3e8e30a8baf09da 0x3eae47985cd1339) (w 0x3b8a7d6c6491b09 0x3b8e7c0893f0a26 0x293e45b808f149d 0x3ebe48385cd11b5))) (q (q (w 0x3d3a7d8c0eb18bd 0x26a41444f4f8462 0x1f2c1188f39143e 0x293c42049a98b1a) (w 0x2fcc31f8a54949f 0x26027d9c3151eca 0x21627dac8e90b9a 0x3ede420884d1f46)) (q (w 0x26a7dccfa31121 0x2dda04dc1a9013a 0x3cb42db409d85c2 0x3eee1d1834c9e5b) (w 0x2fcc1c483a71f59 0x3e8e2f48fa29f5b 0x253a737ce6f0689 0x23327dec9751f46)))) (q (q (q (w 0x1e7a7d2c5cd1f4a 0x3efe0098009001e 0x3e4474483a31b6d 0x23742c68c5f063a) (w 0x3f062de88e31f6a 0x25ca7e1cfa312b9 0xadc4444fc58756 0x23b42df8fc0856f)) (q (w 0x13b41874fc1914a 0x3e3e20c8f8e9f8f 0x37da54cc3f91531 0xb7433f4df78c7a) (w 0xae42cc4fc985ce 0xee478842b996e2 0x36b62e98dac9e23 0x2bca7e5c4c50199))) (q (q (w 0x15c47df46538ca6 0x1de46cb4fcd8ad2 0x3e1432947799dae 0x3f3e72e87388ca7) (w 0x3bb27e8c64916ed 0x1d3c57e462d8c5a 0x3daa3a7c3bf0276 0x3bb606180bf05da)) (q (w 0x3aea23fc03108fd 0x17747c74485890a 0x2d1e2b88b469d77 0x37da7b5c21d1ef1) (w 0x16fc5ee4df78bba 0x3b662e38ed897bb 0x32b2036c1b100d9 0xf9c7494cad8d72)))))) (q (q (q (q (q (w 0x2cf610d8b3c9d27 0x229a5cdc37d1735 0x341c7ab48a78df2 0x32e00380ca9eaf) (w 0x2d92209c3e70825 0x17fc5104b658df6 0x3dc63818f709443 0x26a25b7c6fb16dd)) (q (w 0x180431649a98bb2 0x3bb61728eec8c5b 0x1822169c24705a5 0xecc1ba46098d1a) (w 0x37060ff8dc086eb 0x92255c4ab1b99 0x177c29740258dde 0x122e2458efe8a5f))) (q (q (w 0x32a058c1dd0161 0x7cc05340cb8412 0xdd637c8374814f 0x22ba2b1c5631b81) (w 0x1ac62348af823e 0x373624885b29b83 0x3bfe2e785c91301 0x25727bcc2311e99)) (q (w 0x1a341aa4f8f8bda 0x155e2ab8f409fa7 0xb5c297849b1e09 0x120450b452f9d2e) (w 0x7be1e081ee9e0b 0x18e27a0ca690e71 0xf047ac4edb9db6 0x3adc53e4f598ae2)))) (q (q (q (w 0x1c5c38f878f1cce 0x294c56a8be08f1f 0x3f2a5f0c8d1063a 0x191c58a4e678176) (w 0x1dea58ac58d0baa 0x171c4b74fcb8fce 0x171c4764fd591ce 0x17344ba4fd78b7e)) (q (w 0x36ac7d34fd991ce 0x3e944524dab97fa 0x16341608dac9f4b 0x3e9e21083ea8583) (w 0x87446c863b0b69 0x241f74fdb8432 0x3ca27eec00f0026 0x16fc4804f2985d6))) (q (q (w 0x16fc4a84fdf920e 0x27640b44fe192ae 0x21c27f1c11b13b3 0x1b0c2cb4fe58a6a) (w 0x3fa62a185809fcf 0x20727f5c53510e9 0x10643578a9d09ce 0x23445bb85b30552)) (q (w 0x165c53b82c51532 0x2a762eb858d07f6 0x3ba27f6c52b12ed 0x20ea7f7c5250a62) (w 0x2b3c2c24ff18a6a 0x3fce1d68f84959f 0x14e42a185451551 0x20b47c588949feb))))) (q (q (q (q (w 0x3fde45f81e703b6 0x16147fcc73d02d1 0x21aa7fdc545023e 0x175458e4ffd8a6a) (w 0x14942008ce0963b 0x18542cb82b90cfe 0xae64cc858d0ba6 0x113c06682ed16e9)) (q (w 0xbc4fd8585094e 0x29dc65586290052 0x16342eb83fb153a 0x12dc6894ce19342) (w 0x22e444e4fff80d6 0x18a40fd89fb2003 0x3ffc4ac8a9d19c2 0x3e6c4d08f87106a))) (q (q (w 0x1964629885b11de 0x7a44d342b98572 0xae642d82b913f7 0x165c1628b570ff9) (w 0x29dc0fd83cd1956 0x163467085d707f6 0x1bbc27b8fff12b2 0x23bc7b48f87106a)) (q (w 0x248415c87031332 0x216c4fd8b1d10b6 0xae658e8fed163a 0x1744162cc6102dd) (w 0x1a6447a4a9d80d6 0x32b41fd88fa98a7 0x2a742d08ce18d32 0x26544a4878e9ed3)))) (q (q (q (w 0x14e42a184b312aa 0x16042c3805f0236 0x1f140cc816f02d2 0x1a7c3fd87f90e86) (w 0x2a742d08f690b9a 0x75405c8bf28237 0x12b47498a968333 0x27623c7c5430b0a)) (q (w 0xae27b4c545023e 0x314c15c8da70236 0x14d4432411b8572 0x400e34c88689f0f) (w 0x3382802c6470dd1 0x2432803c69f0b9a 0x174480350098d32 0x1a6448350078d3e))) (w 0x40367fa84fca017 0xae429a81e92005 0x11b8236 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194611138482535448580),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(13,556753465871342752221904209435695251767302),(15,10920940888539839766533),(18,631425892489687806388143931544),(22,7674566192526900969608),(29,11437373169105750794247),(32,129659876868988179732037639),(54,21761550277852453192908804),(76,1491011),(77,386578382675321619935310031556661039235089),(78,1044962119425335471),(79,5030552625516973389041000359534712),(82,72845344589573134576918664),(83,6678482552090996744340),(88,389300641935232441916208542080267184160785),(89,9408970012502665863330),(101,6862968002277859770501),(109,1585320400987095071),(114,8560329692229227577479),(115,116010960257179),(116,968373436022988947),(123,103915996545052),(126,968373436358566035),(129,99517748977817),(134,846776247090651269),(141,42041521049025602651858638889373868052),(152,212945636025492529259076435972),(171,963870386419859607),(173,9445746372424016085151),(176,11437260579115603533845),(193,2150128559605231334346751075393563),(194,314470926191642825358326612016),(197,9445818463007429755049),(198,75564874335441879278280851),(200,1013428127148531847),(201,421967749017640905964235219188644524998660),(204,5131999332532265356726569031352465),(209,29319402748837683754336268),(211,72846488539946319787458735),(215,62870636594536925292011662),(216,548888),(219,1035950524204638342),(223,8228180212511533465736),(225,7416406362082459566212),(240,10330316306611169271816),(247,42373645600374282755757428710665502862),(252,9445777897071450554528),(257,13909313446075121041416),(264,10957874947021486030896),(265,138554573168781),(266,13909313428480787251208),(274,1008928926440472734),(275,732948758678933967724783665156),(279,123157450399897),(285,810742502202318980),(293,886453928013460628651850924038),(294,262474118076930293647676858374),(305,819750800968704134),(306,1035927981531660455),(307,1035923583082487942),(308,1035927981531652230),(321,110513066680473),(330,37480611392548597035008028),(334,1012738319093439244299231444996),(337,89464347790445215033270289),(339,9297906693159451541534),(340,102266259734690),(346,111225344837124888237309997),(347,626465668708074813820261269534),(348,5132021612429883136225857138769940),(352,72846488539946318512423080),(354,4464580457792821952520),(360,210015244132399),(361,13208337187765825708079),(363,127006882062505),(364,170427993677839),(365,128452426897000134244352014),(383,62870599741582824055120008),(391,132503634845858),(397,77380107968956423587758224),(404,837769598330101906),(427,1720444882952626235),(428,1878035133500973082),(432,549711269803552101045015560334),(434,58491711386937065727840588273484505108),(435,16712081633),(436,127006747730084),(442,9408924967158731235485),(444,103915527094429),(446,851279847053607069),(447,1139514621721690274),(451,8892371098750475092164),(455,1148557009375109289),(456,1139510222869733524),(461,1720444882952609823),(465,105015642783906),(467,140200551743650),(474,860288145685758111),(475,1148522920622260386),(477,9297834622371274080308),(478,1153061705090981983),(481,111230030337156604477898832),(490,100617461989529),(497,80273342496835),(498,64987400661665223802036359),(500,887298196832829572),(501,896305396087570564),(502,950348591616016516),(503,124804368744580),(506,178125984538628),(521,262474119257666047147497807878),(522,12027736550504854511622),(533,963883583378350214),(534,1035941177416278150),(535,1035945575865442438),(541,968387732828315783),(545,1062960026334036105),(555,15053020595190753755202),(557,923326993851793540),(559,76169742915970285777748092),(560,932334193106534532),(562,684616420914790424),(563,986377388634980484),(564,140200014921878),(565,119860593524899),(569,15827792847988184350732),(575,108313439338637),(578,130302598054029),(581,188022327484495),(582,15237582624165011775561),(583,77380661294713593589498018),(597,38387564205347329960124424),(602,1585320400316006417),(607,6815127335798129937043953392230409),(611,77380661420845722727334094),(630,1153060609002537147),(648,230903750811674),(657,633901772974145481704836685876),(663,72846303991423745291264162),(678,4888600521324470866560491344502919),(680,144295676237479092629783422816950273032236),(683,9150598493085333971064),(689,9408879932813000040572),(725,1076488417469587590),(726,12618036868861838041110),(762,14094114949),(766,9297974247153996890166),(769,11437445244293988294681),(770,8560329705973257527431),(771,4464621025928226873376),(772,14094442976435948740702),(777,1639378441399271468),(783,633898146676441616215547707565),(787,1135039063399170220),(790,279808000370424893023302664236),(791,111225344837137533896097839),(794,1720444883556900943),(796,13503584176538181550126),(807,1144046262788341966),(808,1144046262788341934),(809,77380661434356521609183406),(810,1144046262788145326),(811,1144045712428351662),(813,15089828501747556081668),(814,14093884491596227657809),(815,1860056472676524126),(824,8486358058453056209064),(829,10537345174),(859,1144052860663316666),(862,1157564207623454898),(876,314470925970277389024216006687),(877,9482774996051469942962),(878,1157563659545428159),(888,17114800369),(889,17114800353),(899,1396185707164459033),(904,1751936540138848260),(905,67102393472023290916814995),(906,1769950938648330244),(907,1787965337157812228),(908,77379738813397469150724264),(909,1751958533056086060),(910,1823994134176776196),(911,1842008532686258180),(912,7748447747163028619411),(913,572008835561537558),(914,31435871731111196889497625),(915,38386863008365907464626184),(916,3547445),(917,207264250781766),(918,1769972931565568044),(919,89464347903039054343864345),(921,3547409),(922,127008492937417),(923,37480722203628425615786028),(926,2892057),(928,3514649),(929,3547417),(930,756688860037414952),(931,3547421),(932,6936768499818081542297),(933,3547423),(935,5172633491494854327295388845072537),(937,24093073512),(940,13023869716791220797448),(941,3481897),(943,3547433),(944,14352044320389790793794),(945,14499618272979467206722),(946,1783483730447679532),(947,14942340130748496445506),(948,1819512527466643500),(949,1842030525603495980),(950,3252551),(954,31435650338658765123092488),(955,2548009),(956,38387564200847577482453033),(959,3547447),(960,100617260728470),(961,1153024870982082713),(962,13490364563),(965,14462706768234515324934),(966,80273342496875),(967,3925396682323124114668144108955897834246291460),(970,3449161),(971,3481929),(972,2941257),(974,756685010740740136),(975,900800198816596040),(976,14610298737421724516418),(977,1134987379439861884),(978,1143994578694602878),(979,1080944183911415920),(980,963850593599782998),(982,2892105),(983,3449175),(985,188574767890526),(987,819735405523927094),(988,1540287703248609302),(989,1035908187637710950),(994,3514721),(995,684627416702812184),(997,12550840489),(998,3449191),(999,3481959),(1001,197366028484630),(1003,572010485298741280),(1006,1008886589873487968),(1009,3121521),(1010,1139534963693428900),(1011,3481969),(1012,810728206269186100),(1014,1035949974515990728),(1015,657604719426961424),(1017,3449209),(1018,12148039833),(1022,1040435979809554582),(1023,1148557005482639520),(1025,3416445),(1026,1148557005348421792),(1028,227064117452910),(1029,132506252288136),(1037,4685981958661636341798),(1038,1117012568181407864),(1042,69521425950599287018160262),(1043,9150409303414520447096),(1048,5608476799325899751448),(1055,10330307299411780313096),(1060,17114833069),(1061,238048428613654),(1067,140203907670214),(1073,10330613552982870097937),(1078,1153061709319880887),(1079,210560637919254),(1084,119688342123810798424244268),(1089,1585329197751713865),(1094,9482450703888252321928),(1095,711649014467035166),(1100,14610330271413866733609),(1105,1148550408278655136),(1107,9408979020804318355618),(1109,70126220951341722898841734),(1110,69824827285535),(1111,53332152672281),(1112,139104932995303),(1113,9408663734191759048854),(1114,4706091024657542299553403883536518),(1116,1585320400987086873),(1118,170982581846078),(1120,31434100668023791245508616),(1122,1720497661725778023),(1123,756688860038086696),(1124,1148555360645005502),(1125,1148550408748392593),(1127,9482450709936640147618),(1129,10921089541962360733732),(1131,1044928033423761544),(1135,633902378027517763353822347440),(1136,8855473082259450224692),(1141,1139543210366369956),(1147,140200014823574),(1148,138552827387990),(1154,9371612591466857545780),(1159,122060489285782),(1160,9445579743085422968977),(1166,815247201072742524),(1172,9445872477061671829664),(1174,9445872475961690423449),(1176,118211594469399),(1177,139100503318681),(1178,7047444454062500708488),(1179,98967322140813),(1180,103366241173637),(1181,99136086640987943144554504),(1182,99517144965267),(1183,1153061709319749822),(1185,1116972980930379896),(1187,102266460979345),(1189,14647012062339038109700),(1194,140204712902839),(1202,141304223744096),(1209,12752183459),(1215,188029843783767),(1221,9445881521099398504638),(1223,140203907670182),(1225,1153061709118423223),(1227,108202919607636518030991401),(1234,1540287703718486089),(1235,139104864895004),(1236,1139537711465832610),(1237,3579091706258489769992),(1238,104465887043734),(1239,1720444882952577055),(1240,28412966809682178847457288),(1241,3579060201952221798408),(1242,12618009843414641926169),(1243,100616656642183),(1244,1148536116574019782),(1245,3383639),(1246,100617461858437),(1247,255044061059611549399232200712),(1248,31133308234815862091358230),(1249,3383607),(1250,2547993),(1251,154485544902678),(1252,2287643980713353723924),(1253,1720444883153903647),(1254,1396185707164590121),(1255,421971238626495623837783320726126714732548),(1256,9297875169613139968124),(1257,1720444884228038718),(1258,1153061708313116883),(1259,1265559328744988697),(1260,3468379716618840883220),(1261,3383679),(1262,689133764974657566),(1263,1585320401456848921),(1264,1013428127551529110),(1265,115462211281029),(1266,981885336094474395),(1267,1067452076055724084),(1268,141303955292256),(1269,1134995625105686558),(1270,105014904504479),(1271,87421443293320),(1272,27649843304),(1273,140750240579633),(1274,1116981226327769118),(1275,141303955308668),(1276,29319919505397767626555414),(1277,9335169459981828497433),(1278,38387564200849228897583136),(1279,16711999689),(1280,8264880003536931700788),(1281,1153061709118423199),(1282,1153061709118365855),(1283,141295700902008),(1284,1148518521434792086),(1285,1148518522240098454),(1286,84122706968709),(1287,130857387614409),(1288,1062973770363863209),(1289,70126184003803232857030790),(1290,8191322758109539254407),(1291,1153061709319864508),(1292,999917328266346631),(1293,140754200436937),(1294,84122639171612),(1295,102266461036706),(1296,309519165997544756919495245870),(1297,16711753897),(1298,1116976830227611700),(1299,1153060608666992819),(1300,1143998427991883828),(1301,1080948033208582196),(1302,1135026966690889852),(1303,968374537145360519),(1304,103366241001619),(1305,12617949331),(1306,896315842521899142),(1307,1153054008510218409),(1308,7933005284632488460420),(1309,8892375605650314879142),(1310,1153061704151851161),(1311,855784545856987271),(1312,77380144857966262831538351),(1313,1148557005348479124),(1314,38386973864497125079121951),(1315,105015844151461),(1316,968389382095757447),(1317,855784546259771542),(1318,9445881522745243041965),(1319,1044928033221836824),(1320,3383655),(1321,100617461899397),(1322,9445872508952140120240),(1323,1153024869572796561),(1324,227055460081686),(1325,194070111248406),(1326,3579091736498750619670),(1327,99516339658888),(1328,968374536138596406),(1329,4685909891720205828118),(1330,1085478022457639048),(1331,1153060604640207001),(1332,227052842434582),(1333,14094508180),(1334,905311496300576913),(1335,122060220588185),(1336,14899929238),(1337,138548666081304),(1338,5152286701149998147341654684778638),(1339,127558517072036),(1340,1017933926738911410),(1341,226505905651744),(1342,436900846740488224),(1343,129757943062724),(1344,129757943185445),(1345,1544804498760589406),(1346,4685981958111276752969),(1347,31435650338658765257310216),(1348,257520848090832965900962103304),(1349,1153061709319880926),(1350,900803498021822473),(1351,9298240004618700030148),(1352,1148548761762906291),(1353,1540340482491293783),(1354,100617461989524),(1355,1540300898059345990),(1356,1139538264241840329),(1357,194072325898302),(1358,4464440851152645595156),(1359,235851754487888),(1360,210562987049040),(1361,3514711),(1362,423386197419933718),(1363,9335052399378812026932),(1364,9335052399378812010526),(1365,626461136084909589234153734276),(1366,1585329197751541792),(1367,9445818464106941382829),(1368,1148555905367113890),(1369,3514697),(1370,34155733401243940500439048),(1371,1153018272503029917),(1372,12987016787982039646225),(1373,8560307171481238175876),(1374,10330613552982870114321),(1375,108203546837467972772487209),(1376,103366375415972),(1377,99136086609449551411879944),(1378,99136086609449551411879961),(1379,127558515990565),(1380,99136086640987943144570948),(1381,99135754459968184181399577),(1382,103915996954786),(1383,279807698175895012607363776544),(1384,34156139369260888378179616),(1385,103366375415941),(1386,99517749108884),(1387,2109568691251538281200733216997384),(1388,756683907134595081),(1389,154487893917728),(1390,3579028655863706583048),(1391,1139538264241578148),(1392,11437553313091718209561),(1393,18740379517029239962648584),(1394,6936800023366071476369),(1395,1337586683192983560),(1396,1585320401456832537),(1397,391851654179504150),(1398,7895855029175781105673),(1399,10330424401798990340103),(1400,9408979020801499439266),(1401,1153061709319880894),(1402,8855256872091256037399),(1403,10330505461644010881029),(1404,127558516768901),(1405,10330505466592283009046),(1406,9408965508355497320607),(1407,1585389678407458848),(1408,138550679355445),(1409,62870636653085369849487502),(1410,1481701871268839432),(1411,72845455256526777146785932),(1412,1720444883154198590),(1413,5679624391829790533496166651469832),(1414,9371909852130196578344),(1415,137454121574547),(1416,100615985537171),(1417,1148548761762881695),(1418,140204444541135),(1419,62870046267194771252543621),(1420,4868332964281059952614886513688712),(1421,1148522920419950622),(1422,16980582631),(1423,138553499181212),(1424,8191075032088595030158),(1425,132506990731460),(1426,124258908332187),(1427,905316444572688532),(1428,4503234731298638601069813579325582),(1429,8264789916147530276873),(1430,139654889193525),(1431,127558517104804),(1432,13614165527149926465544),(1433,14430011540),(1434,140204713033911),(1435,9445818464106941358256),(1436,1337586683192967176),(1437,89464679944432381115809817),(1438,963870936511266968),(1439,9445588749185166082193),(1440,10330320812410021150725),(1441,9445881487009235861649),(1442,99136086640974748803276808),(1443,9408771818932743168154),(1444,1153054010859307153),(1445,1720444884228038750),(1446,4685968447862754492454),(1447,3137895),(1448,2040033),(1449,136905372795105),(1450,136904701427878),(1451,963857191877664901),(1452,631419243840446821342454792354),(1453,1013428127752904902),(1454,118210788761747),(1455,118210789040275),(1456,14430027926),(1457,9150553435095270719608),(1458,77077322882042025806602388),(1459,549710364806472495737670254724),(1460,1396172513025007638),(1461,103915996954748),(1462,109413689344135),(1463,1148554259522117752),(1464,8707908162161353261224),(1465,2040009),(1466,1144046262788087982),(1467,1071984270166646959),(1468,69521167673649411661299865),(1469,172884213875445638383925584918761343156265),(1470,815249399827603589),(1471,1720444882482815007),(1472,13208440776058034642985),(1473,9445557221238995419293),(1474,99517749035161),(1475,10330505461644010897425),(1476,9445818436614452674719),(1477,9445746393866908729503),(1478,9445818456958974943392),(1479,1071983720075149383),(1480,87971199107205),(1481,115458654150789),(1482,2040039),(1483,103366241173657),(1484,1153021021282099345),(1485,77075699505508196780597405),(1486,1139543209158131872),(1487,1040435979809603759),(1488,4464580488032411901977),(1489,544992735825420310),(1490,7932915186250788618268),(1491,75564874335441879278280861),(1492,140200014921894),(1493,1035937876733272169),(1494,123705327009940),(1495,1153060609606951100),(1496,1044962122310688903),(1497,9445872475961690423444),(1498,115461875736729),(1499,1044959369370869893),(1500,124807187701924),(1501,12987016787982039621649),(1502,124806717800596),(1503,118210654806169),(1504,9445881521095975510191),(1505,9445818464106471563440),(1506,1067447680156934276),(1507,132506654916774),(1508,99135754491495030840434705),(1509,8892344054061624213664),(1510,1153054007906115744),(1511,108202919607636519171989542),(1512,14094467093),(1513,99517748904069),(1514,131403921899695),(1515,100617462079638),(1516,8560329696077853819015),(1517,963870386419851397),(1518,111225861422538290866479152),(1519,1153022121666150550),(1520,77078171409751417705103480),(1521,9150490359409638965264),(1522,8855121781692070961176),(1523,140200014946454),(1524,71939277553794800009076881),(1525,1148550411634221218),(1526,9298239956233342033961),(1527,104465887043719),(1528,74960817064825511073480744),(1529,139100905914530),(1530,3023129),(1531,130857454854342),(1532,100616455315606),(1533,6641575533350331662388),(1534,1080973869852729385),(1535,9297978755151536250903),(1536,138004548583588),(1537,77380661380303426583543967),(1538,7896021713497137275014),(1539,7932901679850289528979),(1540,1116994974048518160),(1541,100617260621974),(1542,118209782366367),(1543,118209782390943),(1544,14942159953224739758086),(1545,1585336894333083680),(1546,105011816611870),(1547,77078171589914098054824056),(1548,1153061709319749791),(1549,981897982156251301),(1550,13208337187766832390185),(1551,8560239617486827618436),(1552,7674777890300112208007),(1553,1148536116574019785),(1554,77380661434360918045065336),(1555,9150589481488032718968),(1556,12618036865012607426579),(1557,1396146123806261255),(1558,1144034165945630846),(1559,140204712902846),(1560,1121493075581255844),(1561,61151911480016112704235382378603331625),(1562,88521222373392),(1563,1396149973036556313),(1564,999917328266420359),(1565,227057674731582),(1566,1153024870512328767),(1567,968387732626989206),(1568,9150553421901131186296),(1569,140204713017532),(1570,999917328669024391),(1571,10330568524683177787400),(1572,9445881487010175377565),(1573,33853833920188962826453008),(1574,1396185707433091110),(1575,103366375415956),(1576,1148557009375576286),(1577,100067638714422),(1578,122060220588191),(1579,14899929111),(1580,9408924967160140701858),(1581,9298127387684947132540),(1582,1148557008368713906),(1583,139100503318676),(1584,18858582120),(1585,9298163434072474353694),(1586,77380661380308928101482672),(1587,9371914347487110922366),(1588,139100503318692),(1589,1153061704957354160),(1590,13490135187),(1591,210015244607582),(1592,141295700902000),(1593,4464580457792821968904),(1594,127557309112518),(1595,9445881516150925017278),(1596,19932323944),(1597,4464580462741496823816),(1598,1396163716931960851),(1599,9408924972110828986569),(1600,99135754491495030974652441),(1601,108312969494662),(1602,99135754568056224505602065),(1603,9408965510005369061566),(1604,127008023060630),(1605,9297974246605583335548),(1606,4464580457792821968916),(1607,257506036793989630105254789128),(1608,3088713),(1609,8191322758106854899847),(1610,118207567093831),(1611,118210788319255),(1612,77380550740367529594552350),(1613,1144011620587798544),(1614,1396146123605008409),(1615,139098824359964),(1616,9298167939327006572692),(1617,815239503753126021),(1618,72845418376549429549342860),(1619,79173158928400),(1620,65894390187793823386845316),(1621,76473118397796776538341508),(1622,9334935305787561263156),(1623,1589788262325731336),(1624,8892375605650314944687),(1625,981902380337037398),(1626,1153024870982221999),(1627,31435650401713008532815880),(1628,257520848090832965900827885576),(1629,1148548762098712766),(1630,968373436425642131),(1631,968389382095954055),(1632,122060220711062),(1633,10921224649951181832200),(1634,74961333834901890245099640),(1635,544992736026689568),(1636,1148550411030200482),(1637,257515709381282286892631638024),(1638,1153061708313116831),(1639,12282405021),(1640,123709487833238),(1641,31435871654534059164729352),(1642,1139547059797999736),(1643,89464348038150891455676424),(1644,9445818437715709124753),(1645,999917328870793417),(1646,210022760964190),(1647,38385424085766964454301704),(1648,9334863215757930315848),(1649,9150670547930928717944),(1650,1400689309610598431),(1651,4685909874125201203225),(1652,13490094227),(1653,9372080983420290474079),(1654,633901773896662832675353378978),(1655,123705326993544),(1656,1139543209023971481),(1657,122408425186410819356295234),(1658,119688342092277903713206338),(1659,38387564200849227957657625),(1660,118211593429015),(1661,1139543210030604452),(1662,1909579574627926048),(1663,11474018942780788867080),(1664,257506036793998641153001570312),(1665,8855446076609772716231),(1666,815249400767201437),(1667,12617949347),(1668,138000857333908),(1669,2040049),(1670,999917328870326343),(1671,999917328869679127),(1672,1265564827913945120),(1673,29319919473846178935898120),(1674,1040449725516660871),(1675,99515802632220),(1676,1144031963700273247),(1677,99516809453716),(1678,9445633785175398924304),(1679,1080983771162443888),(1680,279807698323500492044639010848),(1681,279807093712985205292776423456),(1682,118210990350469),(1683,968389382498754719),(1684,237501021814816),(1685,70126220951332925597876358),(1686,1153061706366836926),(1687,1044949476249747589),(1688,115461875736723),(1689,7010609527005029589137),(1690,77380661434356521609445582),(1691,139654890217658),(1692,8523395679379461947524),(1693,572017632325910560),(1694,4685981958111478079520),(1695,77380661434355418943291554),(1696,1013429776953188487),(1697,887312492833161380),(1698,7895918079571503816727),(1699,11474343210751126437896),(1700,2072825),(1701,1144046262788169902),(1702,846776247694688413),(1703,12101960372664677203976),(1704,421967749342159459622661945971799740268548),(1705,9298240004617693397188),(1706,7674638256168252850309),(1707,100617260753065),(1708,129757540024453),(1709,140202431144134),(1710,1697910392141512736),(1711,6198795139233184546856),(1712,16712081609),(1713,12986944728737324990481),(1714,12986944728737324933137),(1715,515044718053547161499015979150),(1716,100616454529047),(1717,104465885880343),(1718,77078245444448234050519202),(1719,1004415980292964404),(1720,16980582625),(1721,905323041642455173),(1722,107764287692953),(1723,815239503753060485),(1724,1035941177416278153),(1725,9445818460806795862192),(1726,2089209),(1727,824256598612541575),(1728,139099495530524),(1729,436900846740176918),(1730,140204713033918),(1731,9408965504507206557855),(1732,7342560826347343609896),(1733,193529012559952),(1734,63778253305456582278062212),(1735,1035950523265114246),(1736,50780788098074475718909992),(1737,720663361822457991),(1738,87421443252359),(1739,14093884491596093440062),(1740,34156213156237183216386080),(1741,1540300897387798553),(1742,1540300897387995167),(1743,87971199090823),(1744,1157529018351911047),(1745,711654512695975969),(1746,1139514621653581852),(1747,98967321780264),(1748,1085495068713197741),(1749,1080973873006977129),(1750,132506990731428),(1751,129757943226564),(1752,911199133069215622283706105925),(1753,138553498476640),(1754,13577880095875534782568),(1755,57430728741758966143418408),(1756,16712057063),(1757,1540282755446136857),(1758,17181909223),(1759,100617462030484),(1760,84628017435285879810891796),(1761,53198824209243672341971077),(1762,1148555360644874430),(1763,227054990180374),(1764,1049454174046298265),(1765,69520245214845237038596230),(1766,8781695141208057848015),(1767,67102393575606632236368007),(1768,4685968447862754230310),(1769,118210789040263),(1770,436899197472735254),(1771,9445818456959444656288),(1772,136354475253856),(1773,1540278906014588953),(1774,132505581248713),(1775,1860043277261791305),(1776,137454457340082),(1777,1585320400517308441),(1778,66525352976425),(1779,887312492832915590),(1780,10330415389651731947542),(1781,905311496300576903),(1782,115461603062463553040269364),(1783,9445881516150320775343),(1784,633902377326244210292368334998),(1785,436896996301987869),(1786,14430052500),(1787,1085494518957596873),(1788,9408884439714182586569),(1789,14899929286),(1790,103366241099924),(1791,9445881521099398504670),(1792,8560329696078257004740),(1793,123709488226502),(1794,936859236700397701),(1795,207264452165664),(1796,544992736026804256),(1797,9445881514501254799550),(1798,1144046262788145329),(1799,122060489285767),(1800,12101681162681919782980),(1801,981888634763567250),(1802,122060220809351),(1803,103366643851433),(1804,2576128490155799620174094440783916),(1805,87421443293332),(1806,8191210140627843072027),(1807,1135039063399170237),(1808,206716307120201),(1809,9445881516149314142367),(1810,1153060609606910125),(1811,981897982155816976),(1812,9445746397715132317841),(1813,17181909161),(1814,10330568524683647590408),(1815,28412966809682178847457300),(1816,16711999657),(1817,118211594543254),(1818,38387453493361538668937248),(1819,1148557009912316094),(1820,140754200355017),(1821,981897982155882520),(1822,77380144848956864486310063),(1823,14094540948),(1824,9445818463007429746864),(1825,999917328669073543),(1826,2039977),(1827,14899929223),(1828,8523395679382683246727),(1829,1139543212446990500),(1830,118211594215559),(1831,14093884491596093464663),(1832,99516138307731),(1833,7342628397935618048132),(1834,193529012559904),(1835,1080990362527146057),(1836,104466222415921),(1837,1396163717401862169),(1838,1860034479021023257),(1839,139104327958556),(1840,792726454291046533),(1841,12986944728737324982289),(1842,1017926228882333860),(1843,62569327476838052316414088),(1844,1540300898059345942),(1845,226505905651792),(1846,1148557009912447198),(1847,4058752127205888016406),(1848,1585336894332600351),(1849,61147003104704681136571173945312116802),(1850,116010624778388),(1851,139100503318697),(1852,20871848040),(1853,31133418915280303409061913),(1854,34155991763769906499420168),(1855,4685968447312595968073),(1856,127006747828393),(1857,100617462030469),(1858,1044949476249747592),(1859,12148088979),(1860,1139538264241643693),(1861,122060220211335),(1862,9445872469364620648601),(1863,544992733207773206),(1864,1720444884026613847),(1865,30830486416546749686530052),(1866,1144037465621381278),(1867,130857387352233),(1868,9298059812248247607377),(1869,8892402627796626940069),(1870,178283314408939000453610389508),(1871,1319590975911280644),(1872,111225344864159682557190192),(1873,1008926177124515936),(1874,262470492037476332790507159556),(1875,981897982156111924),(1876,1139523969113849880),(1877,4464607518978239553577),(1878,923348437818704008),(1879,945868635180155013),(1880,711654505246302225),(1881,1153051809486839968),(1882,8560329705974398263431),(1883,119687567288493311217205314),(1884,8264988121267559989302),(1885,1085494517682479270),(1886,1071983720074371111),(1887,103366241026201),(1888,89464347790445215167488017),(1889,9298172442926567202940),(1890,1540282755446136851),(1891,123709488029855),(1892,170435509936150),(1893,1035947774888738918),(1894,88521356574736),(1895,1585336894333050960),(1896,1148557004543115424),(1897,87971199082632),(1898,87971199090711),(1899,1396172513494884393),(1900,89464975227449398050234376),(1901,311994441502579288907440308268),(1902,8264956577926615924790),(1903,8486358058452854882472),(1904,1585320400316342304),(1905,77380661434347724442189982),(1906,77078355863674758847954974),(1907,123708548259973),(1908,981897982156013608),(1909,1035941177416278183),(1910,69823804974946434722029711),(1911,38387564200849228427763744),(1912,59485062437010571816014483202435497988),(1913,9335169516062693638264),(1914,7261870225919165879793970097610793),(1915,12987079847173117632585),(1916,76170591758966841065111705),(1917,574461004235953446478306025608),(1918,1035941177416278159),(1919,1080990361453142057),(1920,99135754491495030840434713),(1921,4464621025927287349280),(1922,1153061709319610556),(1923,13577312605488242360365),(1924,792726454291169289),(1925,9445881516150320652447),(1926,119989097659022580941733892),(1927,1585329197751574560),(1928,1148522919883980959),(1929,1085469776657326242),(1930,103366375415977),(1931,140200014946327),(1932,71637415024765417651994760),(1933,6752319077325906935860),(1934,1040432131384615062),(1935,100617461981308),(1936,905323042246508680),(1937,633897237842002364171157372980),(1938,8264965591174996852832),(1939,1720444884227702831),(1940,76775645059171650532466857),(1941,9150409306713055330424),(1942,76775645027646455489609894),(1943,9150296695278269636637),(1944,100617461874836),(1945,851280947035054242),(1946,14130701413602044723238),(1947,140754200354985),(1948,1139538264241578153),(1949,9150301217023463555192),(1950,9150598490336890331256),(1951,10330568524683647590420),(1952,154485075001366),(1953,77380144848943670346776751),(1954,74959636504734939191738488),(1955,9408956492908697215096),(1956,9150202119684417191952),(1957,9150337241971252297848),(1958,1139543212043870372),(1959,1139543212379513001),(1960,5645370294073274646615),(1961,9297920205609078169724),(1962,1035937327917416615),(1963,846776247426293908),(1964,1148555357825917087),(1965,15680200880999730036744),(1966,9297983259302731743356),(1967,4685981958111478079561),(1968,1585329197751148561),(1969,824256599484997779),(1970,127555161366691),(1971,1071983718196207782),(1972,3579060181061500870676),(1973,139099563647088),(1974,9445881522747994783951),(1975,9445579743086362591394),(1976,76473450488725301366169762),(1977,8560194570494699405457),(1978,76772656299278158145814654),(1979,9372067517708566585518),(1980,1139543212043968681),(1981,71939646596776401702412310),(1982,963883583378350223),(1983,99135754568056224505733137),(1984,140204712648866),(1985,99136086609449551411879953),(1986,1153061709319626942),(1987,16979877916),(1988,9335092937277245415574),(1989,9445872477061202043025),(1990,1080995317645164711),(1991,1144051210187161672),(1992,1044959371854258309),(1993,633901773896662833774529364127),(1994,77380661434357071432089762),(1995,6862963503626974257287),(1996,633902378470284654369205141624),(1997,9445881522749135708280),(1998,12655038453846882656350),(1999,8560329705973257265287),(2000,9445818463007429492847),(2001,9445872508949656731810),(2002,1139503075641204841),(2003,8523301094991194112132),(2004,1044937379474096264),(2005,9372026945722454581353),(2006,1148557008704086178),(2007,8855247895680609230900),(2008,139100503318549),(2009,77380587593332633263120553),(2010,8855473075661977755750),(2011,633901773232341336545229864984),(2012,5192923329041046798747005285367838),(2013,824256599887757474),(2014,633901772937193436863435374664),(2015,981897982156275784),(2016,5132043895652821588354626824355880),(2017,633902076238798201873140531272),(2018,12282257567),(2019,9445872508948784226466),(2020,9445818463007429484711),(2021,3023159),(2022,9408843892472384053320),(2023,1265559328208117785),(2024,1148545463831945391),(2025,1130507972356915350),(2026,8486511172590022500448),(2027,1080956277666685031),(2028,8855446054064213532768),(2029,1085495069048594558),(2030,124809201172684),(2031,8855473082259047522356),(2032,8855473093254163800136),(2033,3468379716618840866835),(2034,139101643276316),(2035,1157564208026239172),(2036,1585336894333050912),(2037,139103254085660),(2038,139104864895072),(2039,139102046715944),(2040,139098421690392),(2041,1153061709319626935),(2042,9334863202562649808948),(2043,633901772937170882576112656409),(2044,1589788262325731348),(2045,29319661219429147404869652),(2046,139100435169308),(2047,279803768797938268057018507284),(2048,106394622422782645644222489),(2050,9408965504507206820030),(2051,13873091053099475058729),(2052,139650057355385),(2053,131953475919984),(2054,103372492440253356550029334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544196,get4 s2544196 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544196 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2112801c25d0551 0xae408d900f8d32 0xae634c82b88237 0x23fa803d0071b4d) (w 0x46c15c90118a56 0xae605d81d48237 0x404e2c685d714ed 0x2ec0ea849301a5)) (q (w 0x1884200859ca02b 0x406634c88fea02f 0x335280dc5431b05 0xb7c154501d8a4a) (w 0x352c24885ba85bf 0x163412b88b49a97 0x3d6e7ad873e916b 0xa1a79bc7011e6d))) (q (q (w 0x398427a802b1906 0x3cac3498323143e 0xeac5fc834d028a 0x2fe64688257136e) (w 0x1a1e18a8f710d0d 0x256441a8be311ad 0x1a1c4cc84b7097a 0x944d08a63094e)) (q (w 0x234412b826b09ee 0x1cc45a46879e6e 0xdec1078fa9011a 0x95c49486870716) (w 0x3cdc5fc897711a2 0x12f47a4468789ee 0x2664531828f096e 0x1a1c3818a07119e)))) (q (q (q (w 0x234412b826b0d72 0x78c2ec8f3712ee 0x25dc5fc889d023e 0x2482343c52b1e6e) (w 0x1a1e08d86871e6e 0x22d629285310029 0x2be2467c5311d4d 0x3a5a46bc58d0466)) (q (w 0x152c28849299e52 0xdb41b787688a23 0x39864dd8e6897f3 0x9259ecfc51679) (w 0x2a5a012cb3d1f5a 0x3a5c20386290f66 0x23fc7fa890d05ae 0x3c6a3d9c52b0d32))) (q (q (w 0xe8c1a9834d00a2 0x163416b8f3911ae 0x943d94b3d84ae 0x314c343811b09ee) (w 0x2e3c27d40258d0e 0x403a343c6d70c52 0x38c442d47b3804a 0x9608d80250f66)) (q (w 0x14ac08dd00d11fd 0x1ece09287f11376 0x3c8c31e85251835 0x3d342008703062a) (w 0x388465689070b1a 0x23fa5c7c5a10d72 0x21a4629c52b03d2 0x1fec3a181690a6a))))) (q (q (q (q (w 0x940928699171e 0x46c38285229e37 0x5a46ce81d91112 0x1fec3f887431376) (w 0x3fc3f4411b824a 0x1b443148f7a8a47 0x3fd427e8aa31022 0x4942c6852b11fe)) (q (w 0x9434c88fb0bca 0x3da458d47059e36 0x23fc75381e91f0a 0x21a429585250a62) (w 0x1c1448686ef0a6a 0x46c47d47058d32 0x3eb45a1411b8d32 0x208408d890d0dde))) (q (q (w 0x236c4548dc100ca 0x311c0b481d90d32 0x1c1480387fb0e86 0x46e01281250b42) (w 0x150c382c12514b1 0x1dfc40986d49637 0x3c6e4fd81689687 0x2682791cb1b0e71)) (q (w 0xe547348a071f32 0x1ce44e189bb1cb6 0x3c6c46881250d72 0x46c092852b12ee) (w 0x396a012cb1d004a 0x1a6442d411b9686 0x396e0128b43908a 0x36e237fc6ff1b79)))) (q (q (q (w 0x1bfc428854319ba 0x216266ec0251cb6 0x20443e288b11dee 0x1c0471c884d19ba) (w 0x9472d86ff10a2 0x14c458a8e3a9163 0x396c458885f0a4a 0x172c3314025804a)) (q (w 0x337634c89769163 0xfa272dc97f05ad 0x1004235800f0026 0x1a644d34f1b880a) (w 0x13ea794c02501e6 0x1e1c1fa43e787ce 0x388425b8d5c9e93 0x3dc629a88689abb))) (q (q (w 0x3fd42a782b711fd 0x179459e42b79152 0x14ac47f8d5d11f6 0xade62982b71152) (w 0x357427e81230f1d 0x14ac47f8ff503d2 0x1fc43fc89bb0f8a 0x3b407882b7200e)) (q (w 0x242447a80250b42 0x3ca47b88f29120e 0x22a42ef8b3c856f 0x3dc47fa8ae88f1f) (w 0x1fe43e2852b11fe 0x23d415b878f200e 0xade2d08f291212 0x64a3c7c4071bb5)))))) (q (q (q (q (q (w 0x2c6c3f841938442 0x1a7c7ce84fc8443 0x14ac47f8ff50442 0x3382110c125120e) (w 0x404259ec5a1171e 0x196459e87f11636 0x1ecc80342218442 0xadc79489090442)) (q (w 0x150c53d42218b42 0x1ece3de8ef6856f 0x3c02110cb1d0441 0x39843de4b3d8b9e) (w 0x314e39c816c971f 0x64e19e80990325 0x3a72670c6991331 0x376e04c88dd0076))) (q (q (w 0x88474ec5351101 0x5b27bdc02501e6 0x1ac25b8f999a22 0x21c408f81e30a8a) (w 0x3e7643d886110ce 0x39b632385711cd9 0x39b429a80f31169 0x3cde79b8f9c9cdb)) (q (w 0x21d479b85db114d 0x11742ba45db90ca 0x14d42ed48a788b2 0x3dec3758e391cda) (w 0x3ca401280f30dfe 0x3a9c2b88aa8804b 0x24340dd85250a62 0x23fa110c0250442)))) (q (q (q (w 0x884444852b115e 0x14944674221804a 0x1bfe2a584fc8bb7 0x19a4333861110f1) (w 0x18463d088990962 0x21e638b812b09f9 0x233e58e82211685 0x3782554c3990c21)) (q (w 0x2d40664b1d89ce 0x38e60418f449687 0x1c8e1cf812d0e45 0x30aa736c6991285) (w 0x337447f4c2b825e 0x3ca61d187fc99bb 0xf7c1f082e317e5 0x17a453f8a6a9e6f))) (q (q (w 0x407253fc61507f6 0x9145344f458ae2 0x9147a081689ef7 0x3eb47ca4f9d824a) (w 0xecc7118fee9f2b 0x3f163558bae9f53 0x15d252ac5bd14a9 0x1b9c29286c911be)) (q (w 0x7a407989d891bf 0x12842b94ff5824a 0x1e42803c1d1039a 0x1a425c843f1bbe) (w 0x2e72806c40b0b92 0x7a47ce500f83ee 0xaa432188de9f3b 0xdec45483a7061e))))) (q (q (q (q (w 0x15e45d783850712 0x3f0a46fc6ab09ee 0x3f0e09688d91382 0x1ce40b480eb1bf9) (w 0x28dc42f83951cba 0xe147e188f3045e 0x18fc1544fc3825a 0x3f1c276867f1d12)) (q (w 0x261c30a858d0ba6 0xe1446c85791f86 0x243429a888103be 0xaa42b48f0a9f87) (w 0xe241bd88a91d4e 0x3f141d98e23070a 0x3e1468f4f0b8a62 0xecc78585250a62))) (q (q (w 0x40460928abc9e17 0x167280fc2290665 0x27b411a8d439a86 0x3f1c344868d07b2) (w 0xe1446c8615175e 0x1a3480f5021921a 0xc5451b8f9313da 0x3c2c8104f93870a)) (q (w 0x20d40338958a03f 0x408e0fb892ca043 0x2bc61c483a715e1 0xee61dc83bf0651) (w 0x38dc3ff81c51411 0x3d6c0b74a098766 0x2c16582843e9c6f 0x102c7adc24515d5)))) (q (q (q (w 0x409e1ca8342a04b 0x3d0a814c49f0d05 0x40ae1bd8bf3061e 0x3362816c5551bfd) (w 0x79c44a882d13da 0x2c12817c8bf03b6 0x174c253896f0816 0x245c33f8683024a)) (q (w 0x40bc1548cb50c8a 0x1ac6a18235117e 0x14c47518b9710a2 0x1744344868d0d5a) (w 0x3ef45d78fc709da 0x21d445f8659070a 0x27627dec6150a6a 0x388a4ecc54f03b6))) (q (q (w 0x14c47514e238766 0x38f4154502f8a4a 0x1a243578f391e26 0x2fca789c5eb0c2a) (w 0x382a71ec3151c7a 0x79c5c350318762 0x86c1c28332a067 0x42c48e5035842e)) (q (w 0x3e047c2902e923b 0x1c9281bc97b117e 0x102c3925039848a 0x1934818503b848a) (w 0x97c21385baa063 0x1a64553503d8c96 0x3f8672b8fe0954f 0x254281fc46b07d9))))))) (q (q (q (q (q (q (w 0x3bfe77f89570b86 0x23b447185c111d1 0x26ec3c750419dfe 0x5b411e87390b72) (w 0x40ea3c7c12515c6 0x1340ea4ae38b92 0x41161828bf2a087 0x2e72823cf0b11bd)) (q (w 0x3f0c45050498412 0x196427b901f1a32 0x21dc0f488529f87 0x22e40ef883aa03f) (w 0x1a6446f504b8b02 0x411a46fc8f31f52 0x411e1958fa98cb2 0x412c41e81e910c1))) (q (q (w 0x21040f48864a09b 0x413e34c8fa890cb 0x314a828c5431c0d 0x9be5528b1b04de) (w 0x3e82552c3851b4d 0x16f41c28d3b1f8e 0x1fcc34c869f11b6 0x229430a85810f82)) (q (w 0x221c8118da698a7 0x314c0f481df1086 0x14d443388df0a86 0x3ea448648df914a) (w 0x8d41544c538d32 0x13b47e38c69196a 0x23647e18385124a 0x314e629832b208e)))) (q (q (q (w 0xb1e06882c71acd 0xe14454902b1d4d 0x85c6a188a89b4f 0x1b4431486831f8e) (w 0x369c5d786890d1a 0x1a6429885250c2a 0x276c3e2857d094e 0x150c34f87f10ff2)) (q (w 0xb044804c5398a6 0x19fa160c615070a 0x3f1c5d58fbf0c7a 0x14c434c82c11f46) (w 0x171c2e88fa50a4a 0x185446f8c530b7a 0x16041ca8a9a8583 0x1a747de8cdc91bf))) (q (q (w 0xaa2160c2c111ce 0x77c4434c53860e 0x2f46b34cdd8b02 0x19343734da7928e) (w 0x3e861c48bf3074e 0xe241bd8da717e5 0x3cfe0f48f3e9b4f 0x3e9642c8ab91029)) (q (w 0x3ef641d81eb1029 0x3ef40f481ed194d 0x22c4bf844ca08f 0xb041c2900a92ff) (w 0x251c0fd82c6a0a7 0x36961c28da4a0ab 0x28a448250578d32 0x22a47d08ea6920b))))) (q (q (q (q (w 0x14e434c8fa1870a 0x1a7c3fc87c50b02 0x2ec82a50598b9a 0x3464616883906f6) (w 0x129c25e905911b2 0x1fe43e285810b0e 0x14c42e684f70d3e 0x2a9482985350a4a)) (q (w 0x3a9c2b88888954b 0x36940ef83851f42 0x3e8629885250d32 0x369c1d784931651) (w 0x217c41c88a10172 0x2fcc0f481eb03be 0x23644408c2d06f6 0x14d429285311f42))) (q (q (w 0x3fba552caa503b2 0x22944798f811f0a 0x18a44f986649653 0x11324f9c3b30dce) (w 0x12641fd8da78116 0x89440c8891209a 0x129c0ef81eb09ee 0x11327d0c5390afa)) (q (w 0x389c71d808b07d6 0x3c0048f1b0026 0x3e842b88fcd08d6 0x14e42be84a7096e) (w 0x1b9a2b8c1eb03d2 0x22147c083dd1b6a 0x182c0ef857113e6 0x149429a8a170c42)))) (q (q (q (w 0x3e047c2457183b2 0x15c445a8f8713e7 0x3c2c77145718a6a 0x1a6416084f7119a) (w 0x13dc4428ee2942f 0x160429c85451832 0x173434f87f90f8a 0x15c260ccb29142e)) (q (w 0x1fe43fb87c50fce 0x2ca450b85cd0d3e 0x20e22b8cc19154a 0x408c42f8f6114ae) (w 0x1fe43e280db1142 0x24344ce88d90d3e 0x228206dcfab0d32 0x7a40ef84652046))) (q (q (w 0x1ae448685351102 0x15c406d869911b2 0x25fa06dc2c1154a 0x8241ef45718802) (w 0x1a647d78e08942f 0x3b3a552c3850a86 0x1a7c594c7f90f8a 0xb1c2b888fa9833)) (q (w 0x26ec60c84a7096e 0x22243f883030172 0x2fcc34f88451042 0x3ebc0f481eb03be) (w 0x1a646d289071152 0x7641c2838b0a86 0x15c616080db154a 0x1fe24bfc3fb12fd)))))) (q (q (q (q (q (w 0x12dc5944a9f953e 0x2ca66ba8b96954b 0x1c8c7b48fb111b9 0x646ed4c198a86) (w 0x5b479f8ec51572 0x1dfc3a189bb0f8a 0x150c3fd87f10ff2 0x298a6bac125067a)) (q (w 0x13f455188110cba 0x35740928d750d3e 0x2ae232ec54311da 0x295c3fc881f0f8a) (w 0x221c32e8fc10d3e 0x219c59488431832 0xfec34c88db0a6a 0x22944768d5d11c6))) (q (q (w 0xfec5944c198a86 0x1a6434f89071b56 0x2bd40b64d759c0e 0x1fec075874318be) (w 0x255c34f806b153a 0x4941374af59b56 0x9843d3426f8a86 0xc741d18101069a)) (q (w 0x3e44137891f18be 0x3f5c7da858d1d12 0x2bd4828869f0b7a 0x35d442c8699120e) (w 0x15c460c8543119a 0x306430382c101b6 0x15c406d85430582 0x181e130834c84df)))) (q (q (q (w 0x24443c185351b45 0x408c4834af583b2 0x247c39186991136 0x2bd6466854315ea) (w 0x2bd442c81e91cbd 0x2a4e549844c95eb 0x1d145d94c198116 0x30623a2c8a511b6)) (q (w 0x24b447d882107f6 0x15f425e84a703b2 0x2e5c454492d8a86 0x1f1477b892d0436) (w 0x1a7c3f887f91376 0x76434c87450b9a 0x210c0f48d808e8b 0x411c52b904c925b))) (q (q (w 0x1fe43e2853510ca 0x1d1449685cd0d3e 0x150c16086b915ea 0x36e137857101b6) (w 0x39ba137cd071151 0x129c4bf4571848a 0x1d166ae858511c6 0x24b606d83852031)) (q (w 0x5b24bfc0db206d 0x295e0ec81fb1656 0x408c76e88ad1129 0x2bd645f86b90216) (w 0x14022b8c62b0ae1 0x163409283451d7a 0x2cac3678e5c9657 0x1dfc30586650c52))))) (q (q (q (q (w 0x1f9c3f889bb0ff6 0x15c44b7869f0fee 0xc0c4164665824a 0x27b4154806507ba) (w 0x350c10f823504f2 0x1994365868d0d5e 0x295c2b8896f0b1a 0x22fc0928d9d112a)) (q (w 0x26ec3fd875f0e86 0x2bd4428869f0fe2 0xe8c6b581688ccb 0x8d40758ff704e6) (w 0x245c5008edd043e 0x1d0c45f86b90cca 0x214434f87fb0ebe 0xf72332c8ff15ea))) (q (q (w 0x367444a8a57204e 0x1fec3a1877f024a 0x214434f87f11376 0x8d47b74af595ea) (w 0xbc457a89171402 0x1ae434c88ff0cca 0x25d47ec88e7117e 0x36c4bf892d0582)) (q (w 0x3ae206dc0db1fd6 0xb40bf42c18216 0x13f409388788ccb 0x24b62a18ae890f3) (w 0x5d24bfc29b1a65 0x24b442c4af580e2 0x12cc2be492d98e2 0x17e02f8b408967)))) (q (q (q (w 0x36da595cc6f1329 0x404c62f831d0472 0xeac32f88e9119e 0x197445c88dd110e) (w 0x2ae440f87451086 0x1fc43fc89bb0f8a 0x357447188f30d3e 0x23b427b86ef161a)) (q (w 0x19762bc80db0e06 0x3ed43a2c58d1fcd 0xfec32e85bd1fae 0x1bbc5868d5d11c6) (w 0x36c38188ed09ee 0x104a32ecd810af2 0xfe27d84fd007e 0x2b0c21c806307e9))) (q (q (w 0xa4c39b4413896e 0x104c2058c330c72 0x1d843b187870fb6 0xa4e25b8e730c02) (w 0x36543d2810902fd 0x20e40fb8c6d0116 0x104e3778d1912ba 0xa4c27b8cc7097a)) (q (w 0x1fdc3f3854318e2 0x1ae434f87f91566 0x6c470485410a76 0x1bbc4ca47db82be) (w 0x2acc6f282929573 0x1a7c3fb87e70ff2 0x16414e8e928527 0x13fc0b4816d01da)))))))) (q (q (q (q (q (q (q (w 0x17c3f889bb0cb6 0xa7622b87fb0e86 0xa7404c89551291 0x1a6423282931572) (w 0x150c2a0853b18e2 0x1ae43ed8e090a72 0x333c489429d8d3e 0x254442688cf024a)) (q (w 0x1bbc74e44ff90e2 0xa7470485430cb7 0xa7632e857901b6 0x16042a18f0f18e1) (w 0x1a7c3fc87c5053a 0xa762bc80db0d72 0x36ac7da83fb0e89 0x171c38185bd0e8b))) (q (q (w 0x15e406d865d053a 0x197618f8d32853b 0x1a7a3edc7c51ded 0x1c0c47688f3154a) (w 0x2a962bc80db0dde 0x25fe1d5897f0ff9 0x1b545cb83950cb9 0x226c3638699120e)) (q (w 0x276c0f581df1066 0x1ae4638869f0fe2 0x1c0c72f8703119a 0x1fe43e288828cbb) (w 0x17ea5a0c69f1573 0x87c2ce859f0b1a 0x19a413c83f10c16 0x10c417b80691792)))) (q (q (q (w 0xa745a0865c9767 0x34ca32ec57901b6 0x2e5c18f8343072a 0x1dfc34c890d070a) (w 0x2d0646c869f0ff6 0x305409d8f8912fd 0x1ee44c38b41124a 0x236434f87f11376)) (q (w 0x1f7c2d38c3292ff 0x241200dc1b10036 0x19a4136801b0d32 0x2b0c21c805d08e2) (w 0x1d7c3bf897f09f2 0x13dc68c85450ff6 0x150c2a0853b0526 0x1fdc3f3815f0d72))) (q (q (w 0x1fc452887f91566 0x31c45d988390d3e 0x1c0c32e85430af6 0x36c34e86b90dde) (w 0x1fec3af829d0af2 0x1fdc3f387f91566 0x1a7a00dcaa50d3e 0x36ec48f405d953e)) (q (w 0x26944c088cf199e 0x24b442c854310f6 0x1fc44dd86b918e2 0x6c34f87f90f8a) (w 0x9b62bc80db0e06 0x1f140f48ef710bd 0x3a72149c69f0ff2 0xa4c55c84f98a86))))) (q (q (q (q (w 0xa7406d86ef04da 0x6e2bc801b0d3e 0x1992136c70311d9 0x15f468f84a70176) (w 0x20cc44d808b0a62 0x1f140ec81eb03be 0x31c42a1869f0ff2 0x397c29287030d72)) (q (w 0x15e406d870312ae 0x30b2149c01b053a 0x5ea268c4d1098a 0xfac2808109022e) (w 0x13442268d95080e 0xfec636808b0a4a 0x257446c88391142 0x60480344d18dde))) (q (q (w 0x143c5848511072a 0x13dc2be84ad007e 0x13f408b8b2b0af2 0x764448865f007f) (w 0x1bbc0ef89bb0fe6 0x1f1425987f113b6 0x24020c0c69f0ff2 0x369c40c44ad8d32)) (q (w 0x197c2be803f094e 0x6041fd84fb080e 0x1fcc0ec84b309a2 0xa4c3fc87c513b6) (w 0x1a7c3f889bb0036 0x7ac2bc80db0dde 0x104a01fc29d03be 0x13dc0f5803f0a86)))) (q (q (q (w 0x15e406d801b053a 0x22c2628a92807f 0x1ae429a8ca7116a 0x15f20c0c3fb1376) (w 0x1f147f28181097a 0x1a7c3f882930ff2 0x36c377803f1d3a 0x3a742a1801b0af2)) (q (w 0x15e406d86ef007e 0x606347859c807f 0x3f9a149c5430cbd 0xa4c429858d0bae) (w 0x2164426885f07f6 0x104e38186ef03d2 0x150c14984ff09f9 0x1bbc4dd895d12ae))) (q (q (w 0x12ce2bc80db0e06 0x15e406d87031cbd 0x15e432d80da89a3 0x16342eb859689f7) (w 0x14d43618293203e 0x12cc26883fb09f6 0x15e406d801b0826 0xa7434f87f1007e)) (q (w 0x1c0c7eb87448037 0x6c2de857901b6 0xfe18e8c5c8037 0x3f0a14ec07d0f3d) (w 0x104e34c87031f52 0x23c3f78313050d 0x86446688b7097a 0x44003800d042e)))))) (q (q (q (q (q (w 0x13460848f748967 0x62a27dce8d1111 0x1a6427d418b8e06 0x19647b58cf10e06) (w 0x38240ef84fb8036 0xa3c1298bf289ff 0x2a1448085d91df6 0x3b941898089121a)) (q (w 0x241c44488a91042 0x6c2bc822f0d32 0x13fc70481eb03be 0x13ec39184128a1f) (w 0x1cac20589808827 0x21ec1c8890689f7 0x104c34c8a1d1106 0x1fe43e2801b0a1e))) (q (q (w 0x14bc48043918d3e 0x13dc4d2869911ea 0x10c434f87f11376 0x6c32c8f6b19e2) (w 0x396c27d44138722 0x1fc44dd801b123e 0x220c20983910d3e 0xe4634f87f90f8a)) (q (w 0xfec04785f108a9 0xf5c1ca8c3a8827 0xc4c17f8bf309f7 0x2244414895d0112) (w 0x129c25984131da2 0x77c0f584ff0afa 0x1fc400d8e0903b2 0xe4434f87f90f8a)))) (q (q (q (w 0x21c4253841285ff 0x6c17f85350afa 0xe4434f87f90f8a 0xe4611788fa85ff) (w 0x12ce1178ee51219 0xf0e2ff86010785 0x6c2bc86990965 0xbfe17f85450a86)) (q (w 0x27bc76984d1164d 0x327a259c08f03ee 0x37a2268c83d03d2 0x10d428044ff824a) (w 0x290c48144358b0a 0x3b8475b84348a1f 0x160425a8eb6886b 0x1c54398843500de))) (q (q (w 0x1be00c80ed0e2e 0x143c0378a431ee1 0x5a40b680eb0076 0x49419e809904d6) (w 0xf741898816886b 0x13441d986ef0a6a 0x7a40f181ed1b4a 0x26ec3e2843503b2)) (q (w 0x1fc43fc877f0e86 0x1a64232869f0ff6 0x1b3417f801b0d72 0x12d63818f92886b) (w 0x7ec268c31309f5 0x21141c284b51f4a 0x1fe441e87c50d32 0x6c34f87230fe2))))) (q (q (q (q (w 0x10d442f85431082 0x29c80444b585fe 0x265446c806f1102 0xec27e85431a32) (w 0x1f140b4816d01d6 0x1fe43bf87431376 0x49434f87fb0fe2 0x6c13584f7096a)) (q (w 0xee21a833d0132 0xe1429a84d11f79 0x1a7c3f88699108a 0x150c01d81d90036) (w 0x1be17f843510be 0x1bc34f87050fe1 0xec03781e909f2 0x39dc422403b886a))) (q (q (w 0xbfc01d88470036 0x17c4742406f8d32 0x1ec04387a6814f 0x14e401d8aa685ff) (w 0x3c8221ace090a86 0x305449f44b5811a 0x4043d244d18dde 0x24947418c5f136e)) (q (w 0x134629c84d11a32 0x134227cc5f114ed 0x13dc70485430a8a 0x10d621a803b0036) (w 0x10d40f4803b1ff9 0x2b94410403b80de 0x6c82b86991112 0x7b40f181e903b2)))) (q (q (q (w 0x134601d806f086a 0x313c43089b71a2d 0xec26883850a6a 0x1bc21a81e903c6) (w 0x413c805403b8036 0x1be01d85bf0dde 0x299422882e71ea9 0x244c52a83fb011e)) (q (w 0x1c0c2e285a10b7a 0x3f245324435862a 0x224430a8bf3011e 0x3a3421a87231f72) (w 0xec2e285bd0036 0x133c75444358e06 0x3edc30a818b1c7a 0x16fc3818435109a))) (q (q (w 0xec2e285bd149e 0x10d603790090036 0xec21a85bf2015 0x150c0379008886b) (w 0x1bbc827406f886a 0x13dc7468ee2886b 0x1346377801b0af2 0x293a27dc8cf10a5)) (q (w 0x6c80584d10b96 0x1bc27d803b0b7a 0x1c8c4c34435886a 0x306a268c919112e) (w 0x165c2928f130a62 0x163430a8baf1e9a 0x134438185bd1f66 0x1c0c7b28e8d1a32))))))) (q (q (q (q (q (q (w 0xec2de84f7062a 0x402c287c01b09f6 0x10ba297c06f086a 0x11444f784910272) (w 0x13441fd808f0826 0x13462de84f71fc2 0x31b41fd8fa708a1 0xe422bdc8d7011e)) (q (w 0x16f42bc857b0d32 0x134401d85cb0036 0x6c29785cb149e 0x143c27d803b0b7a) (w 0x25721c8c06f086a 0x267425984d18b96 0x143c1c885431a32 0xec00d84f7086a))) (q (q (w 0x3f7a037c06f09f6 0x149475343918d32 0x3e8c0c58e3d099e 0x1ae445489e711f6) (w 0x1c0c2e285bf0b7a 0xe4401d801b0d32 0x1bc0af82210076 0x1bc0af8221095a)) (q (w 0x247c2e5891280df 0x404c10b857a8443 0x3de41c28bb8886b 0x12b6037801b0462) (w 0x8c41c28bb909f1 0x23344d444b39fc2 0x172c45b89a889f7 0x12cc118901309f6)))) (q (q (q (w 0x12b4037803b0036 0x10bc298800e80df 0x104c29284510922 0xe42256c3fb011e) (w 0xe4601d801b0966 0x21ea259c4d11339 0x165a268c8710b96 0x3c6c004800f07de)) (q (w 0x149423a84950026 0xc54381818b0cfe 0x6c2de84fb8c2a 0x241f6450f8076) (w 0x261c2e2895c8a5f 0x24042e288fa8af7 0xe4628783908cb7 0x233a32ec3b71251))) (q (q (w 0x199680984350462 0x34467865d147d 0x199421580511e3a 0xb5c2c6849b1e72) (w 0x1bc28783911d2e 0x13dc00d803b0b7a 0xee38180da8037 0xea037c40b1595)) (q (w 0x6c80c403b8a56 0xe463a9899685af 0x3c943ee81d91b9d 0x44c0808851153a) (w 0x3b7416083ab01d6 0xb5c1c28391122e 0x18ac29c854f112a 0x36c35c8965150a))))) (q (q (q (q (w 0x6c4a7840b11ce 0x36ac00d896f12ea 0x47c6e342c18076 0xb0629582c08723) (w 0x143e00d852b11cd 0x1b1c00d8b292031 0x36c160885107f6 0x12fc13c465d8036)) (q (w 0x1cdc3b182b30f56 0x2f74333846f0916 0x1f9c4dd87fb0ebe 0x276c3158e910fee) (w 0x2fa2159c69f0fe2 0xb0c2218651118a 0x359c06980d1052e 0x20b40fd80bb098a))) (q (q (w 0xacc44a82f105ee 0x1ae44b286ef1b36 0x25d44b8892f0862 0x1a7c3f889db1376) (w 0x14d4298902f0d86 0xb0400d80db0cba 0xee287803b1fae 0xace22a80490895)) (q (w 0x217a160c5390cbd 0x52c1aa42c39452 0xee295803a8887 0xec237c52b12dd) (w 0x40d4454403b8036 0x12fe08987c68917 0x143e26184cf0011 0x19762058c291de1)))) (q (q (q (w 0x1a64428822f11fd 0x1c16295801b0076 0x1c94623823d1e11 0x253c3fd840b0e86) (w 0x2ee407584f90d3e 0xe145008a1f1bfa 0x1a6447f82310f96 0x13e600d88bf0d72)) (q (w 0xfec67d82312031 0x16fc2e28975129e 0x1c14295801b09f2 0xee00d846f0076) (w 0x47c237c1db02d9 0xcc30387dc89f3 0x280476e831d0756 0x3b74080832b122e))) (q (q (w 0xa8e17b82a28c0f 0x16ec251849f03a5 0xd0c0cb823d072a 0x1a44190831f068a) (w 0x16d4029842a8e0b 0x2bdc38e47238b66 0x984221472b9822 0xaa481e87dc8887)) (q (w 0xc8418f82350472 0x22fc2c68b970676 0x1c5c55481608e63 0x5620b0cb3b0486) (w 0x7542dd80df009e 0x124c681849503a6 0x37e05d89ed1ace 0xc84382842707d1)))))) (q (q (q (q (q (w 0xb346a1859d0062 0xc62c680df046a 0x674178851102c1 0x20b401880f101da) (w 0x24bc27b819b2066 0x295c4ba88bf12e2 0x3704092806b02da 0x3fac4a7873110a2)) (q (w 0x1494298902f0d86 0x12343f38d9d112a 0x1dfc3a1875f1376 0x1fec3f887f70fe6) (w 0x1ae476e8c5f1c42 0x259447385d10076 0x25d44a782d7070a 0xc600d80db0e06))) (q (q (w 0x22543a18dc10c0d 0x2a7471081db0ff6 0x42c088885110ea 0x1c0c4ba803101d6) (w 0x239c06d803b0d72 0xc600d894f05ae 0x22fc01d89a92031 0x356200dc0310036)) (q (w 0x14ac00d40318472 0x14ac36180da8037 0x19942c683fb0b2e 0x6e00d803b0bae) (w 0x1ef44dd8a510cb9 0x2a242c2805b00c2 0x1c6c3b7403b8816 0x37e08b8b0481b7)))) (q (q (q (w 0x48c02c84111361 0x48e1cc86d480b3 0x32c42d9861f0551 0x1b8c34486b10d66) (w 0xeb437c863b17d6 0x10742f285b682c3 0x262425b83c28487 0xb5e0898bd2859b)) (q (w 0x37ea1e1c0851419 0x18f45fb46078922 0x9ee13d83d88c3f 0x256a32ec5cf1d41) (w 0x10b2332c9791016 0x1b0e28385090ada 0x16d42d9805304c5 0x1cde1bb830e8e63))) (q (q (w 0x1d165e68b8902b6 0x2acc0b68d0f087d 0x1d4e3fd87f90e86 0x1a523b1c11702d5) (w 0x27623b7c21b043a 0x126c34147ab823e 0x22d62ac8cda8fe7 0x16342dd82192005)) (q (w 0x78603281e0918b 0x10b2482c09502fd 0x38a2494c491001e 0x1ac657492d8ab2) (w 0x191c21185b2925f 0x5440a483e8927f 0x5b400c816892e3 0x92420887248033))))) (q (q (q (q (w 0x13d428a85368823 0x206409987ee8a2b 0xa72045c08b010a 0x22c44888290266) (w 0x22e0bf81791b3e 0x63214ec38913d9 0x263a0c6c6af06f6 0x2be21bdc85700a6)) (q (w 0x14124bfc239177a 0x1e724d4c3eb07da 0x1e9c3d187bb1e9e 0x1a5c3f485c50ba2) (w 0x26de34c869f1c42 0x2eca4ecc6970f45 0x1f643094a018976 0x2540ba47d98ed6))) (q (q (w 0x28fe191830e941b 0x552521c37907b5 0x2b347ab4a4f81b2 0x86410e85b694ab) (w 0x3a9a52bc8bb083a 0x23f2532c56b0aca 0x13bc7a84a938036 0x2a9e2f38aba954b)) (q (w 0x3d92554c06b18e5 0x8642dd4ab9862a 0x24744544abb843a 0xa7c10b86970d32) (w 0x2b2e34d87e8923b 0x1dba572c69b11a9 0x1eda57bc6ab09ca 0x34003801114c2)))) (q (q (q (w 0x8647bb8b5494c3 0x1bac3294b09853e 0x102c25b89f8964f 0x2cae30a8dac9653) (w 0x87410c800d1155 0x2d0634b88d49157 0x2aea5d9c8bb0036 0x363c2844be9883a)) (q (w 0x2fde272814314de 0x2eba60cc4eb08d5 0x1672614c6ab0dda 0x30ce10e82170c2a) (w 0x30ee124840f0b51 0x311e2b3856d08d5 0x87410b85e914ed 0x31be0f58d6298bb))) (q (q (w 0x31c6352870115c9 0x39b2639ca210cc5 0x34008800718e2 0x327e2f68a7698e3) (w 0x276c4e98d691b8d 0x1fd63fa88a8994f 0x86c6388b851151 0x168a638c841042e)) (q (w 0x1a643f445a38b7a 0x87410b8b2e99b7 0x2aaa597c5990c4e 0x442dd84231832) (w 0x87410c800d000e 0x1a5c78f8cda9557 0x30660038011001a 0x178c2038ac50f39))))))))) (q (q (q (q (q (q (q (q (w 0x18a446185b51576 0x276c3ca86d71b2e 0x78c2c287bd0f82 0x87410c8a610f8e) (w 0x23642a48395096e 0x25cc1d5888f075a 0x1c3db8c1911a2 0x230a2f1c011001a)) (q (w 0x178c45d8a851612 0x223c2a48c1911a2 0x25cc1d683ab11b2 0x1c00886590f6e) (w 0x2c5421545e3801a 0x8640068b0916aa 0x22941898c308daf 0x2ca40f690390fde))) (q (q (w 0x1eec2e08c710816 0x1c00886590dae 0x10c410c8217001a 0x2cba461c4f70bc6) (w 0x25ce10e82170532 0x230c530c6971285 0x2aee0068011000e 0x250c55d801b11a9)) (q (w 0x3400380111186 0x6c36b88d09187 0x49463846d789ee 0x3532461c5e31186) (w 0x219434c88a90706 0x85c10d891d1aba 0x36e06d82f890cb 0x1e7449d806b18e1)))) (q (q (q (w 0x16742de85ef07e2 0x1e5435d860b12e6 0x15f43df87c11006 0x122c13788d506d6) (w 0x3400380110cb2 0x234425b821d042e 0x1b041c9426f90ca 0x2b9214cc2a50532)) (q (w 0x13943b782990716 0x7ec3f742998656 0x221417882f707ba 0xe5464e8b3b0dea) (w 0x2d2c76b824511b2 0x17542f787bb0f3a 0x1c008865912e6 0xe545934393801a))) (q (q (w 0x1eec32f8ed711b2 0x1964562840716aa 0x86400680070022 0x38ac45246c1853e) (w 0xa641c987010d82 0x1dfc3af89db0f2a 0x15f43e487bd0f82 0x230c3d485e3096e)) (q (w 0x9bc0068011000e 0x9be638886511a2 0x14140a985ab1999 0x31c437a8a7102be) (w 0x2984272800d0022 0x3400380110f52 0x14e42f1833d0862 0x19644b988d504de))))) (q (q (q (q (w 0x1e7481d8c7082a7 0x23442ea85ef0f76 0x1c00881531682 0x25cc2de85e3001a) (w 0x118c35b41538cb2 0x139415287ed0ede 0x2c2453042998862 0x23642a187a90532)) (q (w 0x4432c88d502a6 0x9bc29c800d000e 0x2aac5ba850482a7 0x405c29c829f0cb2) (w 0x13940a9821d042e 0x9bc46c85430f52 0xa660068011000e 0xe4e0a986990915))) (q (q (w 0x1e742d187991589 0x1a8428285ef080e 0x18ac1c988d10e02 0x139414c87bb18e2) (w 0x4446c85430f52 0x9bc29c800d000e 0xecc593429982a6 0x6c36b888511a2)) (q (w 0xa7c57b88bb0a8a 0xe4e1cc86d2853f 0x19640a9829f0531 0x1cd20a9c26f0862) (w 0x34ea137cbe9093e 0x14e4623888f03c6 0x9bc3dd862b18e2 0x1c0088153116e)))) (q (q (q (w 0x14c420b8505001a 0x23642728153116e 0x1c00d87a915ee 0x11aa137c00d0022) (w 0x250c298826f0a4a 0x2d040068011000e 0x3400380111286 0x87410b8c9e84df)) (q (w 0x54e1378153116e 0x8760a98b51117d 0x22fa137c39f0ef1 0x250c5a081530a56) (w 0x340088007043a 0x14a4290846a82a7 0x8f42dd87ba843b 0x1b4c1a386290c56))) (q (q (w 0x143408b814f0f6e 0x54c1f683eb07de 0xfb41f585088533 0x2bfc226429f82a6) (w 0x9f422845a38a0a 0x1e743dd8a770486 0x16f42e685bf1f7e 0x119c1f7869f1c42)) (q (w 0x116c23083eb07d2 0x15dc4d4424382a6 0x178e0a785088b57 0x1eda360c5391351) (w 0x13dc0a189dd073e 0x14d44ec46d7853e 0x119c0b681e9002a 0x1d0c0a9845b08c2)))))) (q (q (q (q (q (w 0x1b5c3e389b70ff6 0x273a3b7c9430f3e 0x2cec13a82f50046 0x1dbc19f81210232) (w 0x1dfc1f1878d0732 0x1ac49d87fb0ebe 0x1e7c4db87f91566 0xf8e4a186d70f8e)) (q (w 0x250c08b89ad19b5 0x362c286476f8f6e 0x5b40f1888f029e 0x12dc1f187b70ede) (w 0xe540a983ed07d6 0x1f143fd874300d6 0x1f1c3cf89b70ff2 0x223a1f1c9430dae))) (q (q (w 0x45c0de850d0aba 0x3a8c5e8816b153a 0x26dc3fd874307c6 0x1e7c4a1879d00d6) (w 0x16f42eb85d50bb2 0x11841f683eb07d2 0x1f1c0a9845b08ce 0xb9c32a41bd8dae)) (q (w 0xcd21f1c5b70b66 0xf8a3b7c31d159a 0xfbc1f586cd037a 0x6f60a984610cb2) (w 0x1a7c3f888090a09 0xd3413d8ac08ef3 0x1de213dc31d1e66 0xfac5a889430b7e)))) (q (q (q (w 0x1eec315815307da 0x1f147b04779837a 0x1e362df869f0ff2 0x1fbc3c686a51039) (w 0x1edc1cf888f1732 0x1b5c3e3839504f6 0x1de475181bd0f76 0x54c233845b08c2)) (q (w 0x1fc4160850c84f7 0x250c2b8869f022e 0x54c1f683eb0d4a 0x1eec13d879d0b86) (w 0xe1435b42c1837a 0x19c438c86950542 0x9ec16087b7063a 0x54c23383ed07de))) (q (q (w 0x9ee0de83950d9a 0x1de43668c0f0b55 0xb060a9846708c2 0x1fbc1c286af1a65) (w 0x196434e878d0e1e 0x1b5c3e383950d9a 0x1de475181bd0f76 0x54c233845b08c2)) (q (w 0x1edc1cf888f04f6 0x2dcc7df45718582 0x203c17887e71d42 0x14e40e28b4b07ae) (w 0xddc31585050a12 0x1c0435b86a70b7a 0xfbc34a8571103a 0xe5436683ed07d6))))) (q (q (q (q (w 0x1de475181bd0f76 0x54c233845b08c2 0x1edc1cf888f04f6 0x3bd43ce41c58582) (w 0x20343bf87cd0bde 0x14e42de8b4b1026 0xfb41f585050d4e 0x6f43dd862b02a6)) (q (w 0x1fba2b8c2c10f6e 0x1c3c3c683851a66 0x71418f85711286 0xb043db839f111e) (w 0xe54366865904f6 0x6f43dd86d70f8e 0x116c23087791d46 0x71666d815308ce))) (q (q (w 0x38ac2f78701151d 0x20741f483ef0cb2 0x116c2338461038a 0x204c5a5427b82a6) (w 0x24c41a242c18efe 0x26a429c82c08ae3 0x9ec3ce82450ae2 0x1eec1f683eb0f6e)) (q (w 0x15da0dec153037a 0xfb41f589a90bc6 0x54c233846116a2 0x20740de827b8d9a) (w 0x119c22d8461038a 0x21bc36a41bd82a6 0xfb41f58509022e 0x54c13d87b7037a)))) (q (q (q (w 0xf6c52383e0838b 0x54c36081c484f7 0x14ac3d18a61038b 0xa642de8e788ae3) (w 0x18ac44787bb0b66 0x1b4c29c85490c52 0x6f41f583ef0daa 0x7144a185711d46)) (q (w 0x54c233846108b6 0x16fc1f187ba837b 0xfac1f786590b7a 0x250c366815308c2) (w 0x276c0de4299838a 0x7144a1869f0fe2 0x35f43d241bd8532 0x369c3f741c5837a))) (q (q (w 0x129c25b84bd1f7e 0x11841f583e908ce 0x90a14cc15308b6 0x7144a18539153e) (w 0x1e942ad8ea30532 0x119c22d8461037a 0x15c2d1429982a6 0x45c3a187c502da)) (q (w 0x90c14f87fb0ff2 0x3efc1f683eb07d2 0x15bc44781e31aba 0x250c14c87c70a72) (w 0x1e942ad8ea3038a 0x116c2308467037a 0xfb41f5850502a6 0x1a341a741bd82a6))))))) (q (q (q (q (q (q (w 0xf6a0e2c3ad1326 0x2ce37383df0166 0x32aa121c5ed151d 0xfbc34d87a30bda) (w 0x54c135832b07d2 0x11842338fbf1cda 0x138a14cc15308b6 0x17c42258451011a)) (q (w 0x3efc1f583e90cb2 0x54c22d846108ce 0x1e8a046c2990f3a 0x23414cc52b0d36) (w 0xa7e00d89d8811b 0x90c40e45719286 0xfa41f786590d2e 0x116c23084671f7e))) (q (q (w 0x1a922d1c6b902a6 0x131a2f1c31d0d7a 0x112c35586eb0bc2 0x14e42a184a70f4a) (w 0x1d0c3e485810b0e 0x7a42f187b71e7e 0x3ac68b87c71d46 0x207427a8bb50a56)) (q (w 0x19642d187a30036 0xfb41f583e907de 0x119c7df81bd1966 0x1fa40a9845b08c2) (w 0x3a043ce408d811a 0xfa42e085cf0f76 0x2a3a2d1c08d02a6 0x333c00a45e18bde)))) (q (q (q (w 0xa8476f45e383d2 0x1bcc34a86dd0d6e 0x40ec3db831d0d4a 0x17be3ce83ef0b42) (w 0x1eea357c5d51a55 0x168c29585ef172a 0xfb45da87c71c8a 0x6f4659808d07d2)) (q (w 0x54c233845b08c2 0xfac1f786ae8bdf 0x2312357c1531c8a 0x2b5415086bd97aa) (w 0xc7400a8d171a0a 0x66c35c8536802b 0x1b5e2ea83e28d83 0x1b043d1403f807e))) (q (q (w 0x19643578015007e 0x17bc1f683eb07de 0x54c233845b08c2 0x1f0c2f18aac802b) (w 0x40e421f87b70f2e 0x12dc00a87bb0816 0x1f1c03585ef1d46 0x32cc1f683e9176a)) (q (w 0x119c22d8461037a 0x1e742d1808d02a6 0xfe56580159c8a 0xfa422d86b90bc1) (w 0x168e32c83ef02a6 0x3d7c3d286eb1c55 0x38c43dd8d711d46 0x116c23081bd1966))))) (q (q (q (q (w 0x1e8c046815308ce 0xa643f445a38b46 0x1b5c3dd4299802a 0xfbc32c87a51ebe) (w 0x3a8c0de8cb307d6 0x119c22d84610532 0xca2046c08d02a6 0x2bcc15082e71412)) (q (w 0x131c2ba83b9164e 0x1bac65586950baa 0x23401f87a30d56 0x196400a85a30532) (w 0x6f41f683e907de 0x15c40a9846708c2 0x118422d81bd1966 0x385201fc15308ce))) (q (q (w 0x154c70a408d8ab2 0x1a5428f8012837b 0x2c9214cc58d0846 0x26621dcce5109d2) (w 0x95414345718b9e 0x168e34b885c8aeb 0x13d22f0c11d1579 0x13c5d445e38212)) (q (w 0x1ea22f7c31d17ce 0x1ea2357c135027e 0x1ea2038c07d00e2 0x13d2041c0770106) (w 0x1b5e19d86c18b26 0x1a4c36ecdc90d4d 0x36843d246eb972e 0x164c353470189d2)))) (q (q (q (w 0x8e438086dc8ef3 0x243451486eb0d4a 0x1bae118890c8dbb 0xb9405f834d02b1) (w 0x11642b981d303a2 0xf4c1c18e130a2a 0x22bc4508acd078e 0x13a427386c712da)) (q (w 0x217c46c84f509ca 0xcbc5a8877912f6 0x268435289a10662 0x1b1e5738278817f) (w 0x78c380c06b1f31 0x187e211861e8ef3 0x1b5a3c6cae312b9 0xcd43dbc6a70d26))) (q (q (w 0x2b8c7c786a68f77 0x2e544c347cd9342 0x1f3647989a10f9a 0x3ac72385391ffd) (w 0x1b5c7c787a5133a 0x1a9c27282390bce 0x30523f7ca3312da 0x26847c784b71ff6)) (q (w 0x20242f3899c9013 0xcd43d280eb17de 0x249418e8ad30d4e 0x23cc42f87ef0f9a) (w 0x1b7437580bf1466 0x1eea375c9a1121a 0x1bac0f488810222 0x243436e80bf10be)))))) (q (q (q (q (q (w 0x2d444bd40bf9342 0xd1205fc9a1017e 0xfec60f46dd9a8e 0x1eee30b85968dd7) (w 0x1a9a3e6c30306f1 0x352459647ef8d82 0x1bae3758a6a9013 0x25ea407c567121d)) (q (w 0x20244d048658a56 0x21be2a28b289013 0x15062a084a913f1 0x16c1248f4102d9) (w 0x51c0a687a48493 0x2fe40480be910b 0x14a429088b51859 0x3ad4479480989ca))) (q (q (w 0x16f42bd85d10b1a 0x14ac4d1488f92ba 0x8cc3d248c38d2e 0x25742e8888f11e6) (w 0x23cc1189008911f 0x3eaa462c95d0ba2 0x14c41188c2d1bba 0x1a644d1890d0a4a)) (q (w 0x2fc34f88c50d2e 0xd9464b8168918b 0x1a64161436583d2 0xd92161cdf5017e) (w 0x40444087a5083e 0x25ec34c890d0222 0x1d0c3e282c31012 0x2fc46287fb0ff2)))) (q (q (q (w 0x37d401980eb07f6 0x9e44f68e588587 0x7640ed875f1142 0x23644628a9d0ff6) (w 0x257403580bf043e 0x23cc440888f0586 0x8d408881010662 0x2fc16180eb0462)) (q (w 0xcc605f885f2012 0x162c29085291251 0xcc434c8a289013 0x230c05f4331817e) (w 0x1e546a78bc6923b 0x1dd43e0857b0966 0x15c4ae827d0b0e 0x1e5c29c8cfc9253))) (q (q (w 0x2542e88bc91d16 0x20e425c892911e6 0x764104817b12ba 0xd463383f102f2) (w 0xb0c19884e509ea 0x247648e897b017e 0x142428984991e35 0x3c6a494c4e51a72)) (q (w 0x38434a85170c3e 0x15ec259888f1252 0x163c01a84e511b2 0x16cc24f85048967) (w 0x1c5c077890c8af7 0x14fc47987a10462 0x1604035805b095e 0x1f140b680190b0e))))) (q (q (q (q (w 0x32343fd87f90e86 0x25744a48995118a 0x2fc16186c10966 0x221445081e3022e) (w 0xcc427284f5006a 0x268a00cc91d10be 0x121c00c40ef8d2e 0x6605f88c312f6)) (q (w 0x3c6a29fc697017d 0x14fc4d185250032 0x6619884e509ea 0x14fe32c8c9b0d01) (w 0x221624d849f0a15 0x10e621c8c950af9 0x2d9c0558e8b019d 0x144c14b830705da))) (q (q (w 0x221460d86570a4e 0x129c25b899d0a7e 0x1f1464288390872 0x257446287f91566) (w 0xfc471f891d10be 0xb0c36084b30b2a 0xd400c8929017e 0x236419884e509ea)) (q (w 0x64461897a8033 0x1ac66b4019817e 0x16c01e816c819f 0xb0e0358752807b) (w 0x3e7c69543078a72 0x10e62118b5a8663 0x34c2259c5210011 0x1d4227453f89d2)))) (q (q (q (w 0x223e26d86578842 0xdce1b9860f0d75 0x644b6801b01dd 0x11b41fa4019817e) (w 0x3be2a9890e817f 0x178a450c5671e35 0xe1470f48c387fa 0x23665ca8984918b)) (q (w 0x243e2bc89e90d49 0x31d248ec6f718c9 0x105c00449318bda 0x25ce29289499952) (w 0x144c24984751d4d 0x13542648ea69327 0xc6e18d86e289ab 0x15644cac5291d4d))) (q (q (w 0x50409b87e89353 0x9143e98b80939f 0x22a44f985da8fa7 0x28a616083449413) (w 0x2dcc47d4a47848a 0x2aae5ca8900953f 0x141408b84071609 0x2a2255dc4e514e2)) (q (w 0x2aec29c870119f2 0x2b4e00181149597 0x37b2572c6971215 0x2f22573c7bd13b6) (w 0x16a22bfc57f0f5a 0x16a62e48ac50f32 0x34423cccd7d1211 0x2af60f68abd097a)))))))) (q (q (q (q (q (q (w 0xf621bac56f06e9 0x14e455d4a3f947e 0x2aee2e7806b0e02 0x3b02579c5ed11f5) (w 0xcfc36a4aff85ee 0x15b44504b0984ea 0x14e462b8e6e9143 0x2a7a58ac245169a)) (q (w 0x242458a88fd1cfe 0x238258ac799121a 0x24242d08b151a16 0x24245558799121a) (w 0x152462a8888962b 0x12dc55d4b278a72 0x211444481e3153e 0x242408b8143029e))) (q (q (w 0x2a7e54f89089577 0x32e407583f11665 0x12dc0f1806b1ffe 0x24345738582965f) (w 0x2b9c0ef886895cf 0x12dc59788450cf6 0x24245938abb153e 0x2c5447a8799121a)) (q (w 0x238479a8b4a953f 0x142420385af1202 0xd4c349823d0d4e 0x2a7c44483ab1816) (w 0x1e644868b271576 0x19644848b1511ea 0x238473f8af2953f 0x1a9c5ca86591202)))) (q (q (q (w 0x1e644868a9f11fa 0x342c48347999212 0x2aaa3ccc9090f32 0x1aa438489070b86) (w 0x1e6648487990b7a 0x1e6446d8e451211 0x2e2418283788f33 0x173c17a866891c3)) (q (w 0x46e2a1811a953f 0x1f365c187cd1221 0x24243cc8b5111fd 0x24465498ae48f33) (w 0x2a4e1828bf31f8d 0x385471986171add 0x273c11d87e90b3e 0x139427a810901f6))) (q (q (w 0x28760cd8a1c9557 0x374283851b0d29 0x38434a40dd81b2 0x37427a85171252) (w 0x2c8a06ec58d09ca 0x141e78d80e18c2e 0x1fa406e861f1d4e 0x236c4838eb511ae)) (q (w 0x196c2e885cb0b1a 0x196e2de88a911f6 0x1cd420e89930895 0x264e7fc85869253) (w 0x37742edc5db15c9 0x196c1fd89291fbe 0x32b4572465b8b7a 0x10e429089949253))))) (q (q (q (q (w 0x1406e499589ca 0x195415083289577 0x29942dd8dd30d2a 0x393470a84290a36) (w 0x236a28dc45d09ca 0xda447d81e9153a 0xcc39a8869108a 0x144c29380eb0212)) (q (w 0x146c3f4840509ea 0x163427288a91576 0x14221b4c99511fe 0x1fa408a8429139e) (w 0x21140f48a9c822b 0x236c47d811501f6 0x16742ec85d70066 0x14cc24088690b2e))) (q (q (w 0x3a9c78d8e3f01d6 0x23fc2c684e506d2 0x1de44224115932a 0x17d44e7436991b6) (w 0x222447d84b706d2 0x14e42b685d90bae 0x108c08b85050af6 0x265447f81151c66)) (q (w 0x456483858d09ca 0x24a21b4c5491ab9 0x19642d080dd1e36 0x3ad446b87e90c3e) (w 0x22a42c681150ba6 0x37478d84f48a37 0x279a06ec4e501f6 0x19642c68b710d2e)))) (q (q (q (w 0x15ee28d81150ba6 0x18642cb8abb1e35 0x187c2c688a90af6 0x10f22bdc1150ba6) (w 0x1d7c5598275158e 0x1ac34f87fb0ff2 0x215c11e88fb080e 0x16844868bfb18fe)) (q (w 0x17d62e986590b1a 0x1de632c85a11251 0x1db415682d10ec9 0x9dc13a88f50726) (w 0x8f41308629082a 0x3c045e385b30912 0xe4214806b087a 0x10141fd87e911f6))) (q (q (w 0x276c559877907e2 0x1fec3f887f90ebe 0x168427b89030d3e 0x17d42bd85d30b1a) (w 0x196c08a851b11b6 0x37468a8466882b 0x22a42028f1b139e 0x186455540dd89ca)) (q (w 0x211406e85d31646 0x174c30f851b082a 0x383c21640dd822a 0x2da447a41159ab6) (w 0x1056454811712e2 0x10b644481e31c11 0x10f420384150a15 0x1fec3fc877f1566)))))) (q (q (q (q (w 0x1ac1f8865b0d3e 0x122671985da882b 0x146e20284e50bc5 0x7a4663457b939e) (w 0x215c1bd842a8bb7 0x17d637c8dfe8bc7 0x3a9a3b6c5491489 0x27544dc47798a4e)) (q (w 0x2c8a3f4c4950922 0x1a3c12146198c32 0x3a9a121ca6b07f6 0x2a4a454c5670ada) (w 0x2e416348d78e06 0x27ca47ac30303f6 0x78c2c249038dde 0xb9c2db49298a92))) (q (q (w 0x195420e858d0bae 0x2146c642e78c9e 0x25c61fe844c8c9f 0x2656320856b18a1) (w 0x38d230fc5d30c3d 0x17ac27d49cf873e 0x277a27dcaad120e 0x5241a849078a92)) (q (w 0x106c05349d5864a 0x14ac57240a780f6 0x279e0848b9293bf 0x1a7a4f9c4051665) (w 0x14c44854a658cb6 0x13942444a938d2e 0x1e62244c7990af6 0x43c291457b8d3a)))) (q (q (q (w 0x38fc454842c8a47 0x196c244884509ca 0x10b629c857b1212 0x144c21689a911fd) (w 0x7a427d88da885b 0x240447d8869082a 0x3741fd84050a6a 0x122442286971216)) (q (w 0x1fe43e2857b1212 0x242421688ff14ca 0x277c27284f50af6 0x242206ec57b1212) (w 0x1de220ac57b1526 0x22a40a6850b084a 0x37429189071112 0x1a7c3fc87c5082a))) (q (q (w 0x242432d8489108a 0x2c56944258af6 0x13ee62b8c8c885b 0x196c422886903d2) (w 0x10942bd890901d6 0x7a472a848901ba 0x1fe43e2842510d2 0x196c24488450d3e)) (w 0x212c57b1212 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19949194611138482535448580),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,9187293780513253261425),(12,17047003262),(13,16979533911),(15,10920940888539839766533),(18,76473081297118850762317849),(22,7674566192526900969608),(24,129757540163717),(29,1159778962777560040827400522064850776775458841),(30,10330505465492771381255),(31,80273342496881),(32,129659876868988179732037639),(44,31133308234798268361678855),(46,544992736026804304),(47,10330361346456203501573),(54,21761550277852453192908804),(55,812120101642940573180854870041),(56,7895895594564756512854),(65,7895967656007152246870),(69,5903647235698736742416),(70,1013428127752904839),(76,1491011),(77,386578382675321619935310031556661039235089),(78,1044962119425335471),(79,5030552625516973389041000359534712),(82,72845344589573134576918664),(83,936862535436804231),(88,389300641935232441916208542080267184160785),(89,77380661425339424065208480),(95,178126320082948),(101,6862968002277859770501),(103,732891939128613175295111102489),(109,32038674262801896899411984),(110,118209580793908),(111,373889326887302676429458841608),(112,132506654974148),(114,8560329692229227577479),(115,116010960257179),(116,968373436022988947),(119,123709756727446),(123,103915996545052),(126,968373436358566035),(129,99517748977817),(134,846776247090651269),(138,77077507502626044510847176),(141,4685909891718998056985),(145,1720444882952609847),(152,212945636025492529259076435972),(169,1335409),(171,963870386419859607),(173,9445746372424016085151),(176,9408924972660920082594),(192,129756533653668),(193,2150128559605231334346751075393563),(194,314470926191642825358326612016),(197,9335137998565172445353),(198,9334908288042517389459),(200,1013428127148531847),(201,421967749017621098016838501415330152333316),(204,5131999332532265356726569031352465),(209,29319402748837683754336268),(211,72846488539946319787458735),(215,62870636594536925292011662),(216,548888),(219,1035950524204638342),(222,1013430327111729287),(223,8228180212511533465736),(225,7416406362082459566212),(226,1153061707239055510),(240,10330361345906179227665),(247,42373645600374282755757428710665502862),(252,9445777897071450554528),(257,13909313446075121041416),(264,10957874947021486030896),(265,138554573168781),(266,13909313428480787251208),(270,15101182115),(272,8855337975369738035254),(274,1008928926440472734),(275,732948758678933967724783665156),(279,123157450399897),(285,810742502202318980),(289,9298280541411916456084),(292,31132533327427036212543495),(293,886453928013460628651850924038),(294,262474118076930293647676858374),(305,819750800968704134),(306,1035927981531660455),(307,1035923583082487942),(308,1035927981531652230),(310,1157564203730337832),(311,38387564200847577012576287),(317,1153024871183458464),(321,110513066680473),(329,15237582624166085664855),(330,37480611392548597035008028),(332,571993285661201328016884719763),(334,1139515721770090655),(335,657599221734514775),(337,89464680084040120937947153),(339,9297906693159451541534),(340,102266259734690),(345,1044949476249731207),(346,111225344837124888237309997),(347,1855552871975280672),(348,67103020796430335752716433),(352,1400689310684733534),(353,62644372528673860516952405680494739481),(354,4464580457792821952520),(355,515044718533180521813973803150),(358,13577884560991651110985),(360,210015244132399),(361,13208337187765825708079),(363,12148162693),(364,170427993677839),(365,128452426897000134244352014),(367,860289795288826018),(371,9372026984761090752713),(383,8855342471824217809008),(387,62644230539395197696144454300842852377),(391,132503634845858),(397,633902378359568138588464087184),(404,837769598330101906),(408,70126220951332925597876375),(427,1720444882952626235),(428,1878035133500973082),(432,549711269803552101045015560334),(434,58491711421600293596428781249555013652),(435,16712081633),(436,38387859393790403114434591),(441,1711436585461194781),(442,9408924963310440538269),(444,103915527094429),(445,140203907670151),(446,851279847053607069),(447,1139514621721690274),(451,8892371098750475092164),(455,1148557009375109289),(456,1860034479557697561),(457,1720444884026351671),(461,1720444882952609823),(465,105015642783906),(467,140200551743650),(474,860288145685758111),(475,1148522920622260386),(476,1017916332270862483),(477,9297834622371274080308),(478,1153061705090981983),(481,110511187476613),(490,100617461989529),(497,76775645027646455489872070),(498,64987400661665223802036359),(499,188022797295683),(500,887298196832829572),(501,896305396087570564),(502,950348591616016516),(503,124804368744580),(506,178125984538628),(520,3837386685925652897799),(521,114362699554969),(522,13758791732),(530,968372884454776884),(533,963883583378350214),(534,810733705035423879),(535,1035945575865442438),(538,1044962120633229465),(540,1040455223410835663),(541,968387732828315783),(545,8523251546600273862791),(555,15053020595190753755202),(557,923326993851793540),(559,76169742915970285777748092),(560,932334193106534532),(562,684616420914790424),(563,986377388634980484),(564,140200014921878),(565,119860593524899),(567,10330316308810393894920),(569,15827792847988184350732),(575,108313439338637),(578,130302598054029),(580,118209580834868),(581,16979877940),(582,15237582624165011775561),(583,77380661294713593589498018),(597,38387564205347329960124424),(598,76473118415821072061767833),(601,123708884222085),(602,905323042246508689),(607,6678405983749633261592),(611,77380661420845722727334094),(616,8855337961076086874140),(618,8302016732799110881332),(630,1153060609002537147),(636,10330568511489306730504),(637,67103315633556345967550484),(639,84628017354219986402648089),(643,1085494518420717773),(647,1085487370991116421),(648,1891581668591591450),(650,9298167931629485654164),(653,14429659269),(657,810734254589788212),(663,65894242622850079749456006),(671,13154820243),(672,29319661214948090383171606),(678,4888600521324470866560491344502919),(680,144295676237479092629783422816950273032236),(683,9150598493085333971064),(689,9408879932813000040572),(696,9150665990448251215913),(698,6752301057431852613767),(701,16711581748),(703,2109610787560103656659582642814993),(721,138548666638360),(724,2292184663154700393794776561139737),(725,42207532665729141430889152901534498948),(726,12618036868861838041110),(749,4464580493530640916505),(752,84628386289094863456772113),(753,9408924972110023606472),(759,140200014946439),(762,1148555360108077278),(766,9297974247153996890166),(769,11437445244293988294681),(770,8560329705973257527431),(771,122060220801231),(772,14094442976435948740702),(776,4416048466056957611287766147088211074752135209),(777,1639378441399271468),(780,132506654900397),(783,132506655056079),(787,1135039063399170220),(790,279808000370424893023302664236),(791,111225344837137533896097839),(794,1720444883556900943),(796,13503584176538181550126),(807,7785431311701242953865),(808,1144046262788341934),(809,77380661434356521609183406),(810,1144046262788145326),(811,70126220870269782511984775),(813,968372884052189236),(814,111225344864155832655675433),(815,1860056472676524126),(818,9298244455434923278408),(824,8486358058453056209064),(829,10537345174),(835,7748727289405614060789395989651518),(855,7896030706402270937174),(859,1144052860663316666),(862,69822771831168171773386924),(864,128107198849172),(865,69521167673658756234920070),(867,257506036793989633953746829320),(875,1049454174516191380),(876,314470925970277389024216006687),(877,9482774996051469942962),(878,31434100636496944452255752),(885,8560194572693655421060),(888,17114800369),(889,17114800353),(895,1540300897656692758),(896,240188780329932554224498057238),(898,3456929962904943368284155977807455041161191446),(899,1396185707164459033),(904,1751936540138848260),(905,67102393472023290916814995),(906,1769950938648330244),(907,1787965337157812228),(908,77379738813397469150724264),(909,1751958533056086060),(910,1823994134176776196),(911,1842008532686258180),(912,7748447747163028619411),(913,71939646596776410226475208),(914,31435871731111196889497625),(915,38386863008365907464626184),(916,3547445),(917,8215069157966257656968425051930630),(918,1769972931565568044),(919,89464347903039054343864345),(920,71939646596776408078729384),(921,3547409),(922,127008492937417),(923,1085471426193268898),(926,2892057),(928,3514649),(929,3547417),(930,77380144799389228018696351),(931,3547421),(932,6936768499818081542297),(933,3547423),(935,5172633491494854327295388845072537),(937,62644372528673860516952405679890702344),(940,13023869716791220797448),(941,3481897),(943,3547433),(944,14352044320389790793794),(945,1261090910469521416),(946,1783483730447679532),(947,14942340130748496445506),(948,1819512527466643500),(949,1842030525603495980),(950,4685909887870237409311),(951,824258249289384084),(954,31435650338658765123092488),(955,2548009),(959,3547447),(960,100617260728470),(961,1153024870982082713),(962,13490364563),(965,14462706768234515324934),(966,628933990896997336276363714585),(967,4827787959666002072814074915397640),(970,3449161),(971,3481929),(972,12080578612),(974,756685010740740136),(975,900800198816596040),(976,14610298737421724516418),(977,1134987379439861884),(978,1143994578694602878),(979,1080944183911415920),(980,963850593599782998),(981,4685864824934183936020),(982,2892105),(983,3449175),(985,15200689136018263826505),(987,1121499673456435348),(988,1540287703248609302),(989,1085495068713394372),(994,3514721),(995,684627416702812184),(997,12550840489),(998,9445557213542279782545),(999,3481959),(1001,4685981958108659130390),(1003,572010485298741280),(1004,37480722275684918933962796),(1005,15827878434524388581449),(1006,1008886589873487968),(1009,3121521),(1010,1139534963693428900),(1011,3481969),(1012,9445881505704490705103),(1014,1035949974515990728),(1015,136903291871380),(1017,77380144848943670346965168),(1018,10939998260),(1022,1040435979809554582),(1023,1148557005482639520),(1025,3416445),(1026,1148557005348421792),(1028,77379738971042148947386528),(1029,132506252288136),(1031,120410952949910),(1037,4685981958661636341798),(1038,1117012568181407864),(1042,69521425950599287018160262),(1043,9150409303414520447096),(1048,5608476799325899751448),(1055,10330307299411780313096),(1060,17114833069),(1061,238048428613654),(1067,140203907670214),(1073,10330613552982870097937),(1074,139654956302432),(1078,1153061709319880887),(1079,279805582297411222430007156758),(1084,119998505593084561080967172),(1089,1585329197751713865),(1090,131406069620886),(1094,9482450703888252321928),(1095,72846340961473637003698311),(1100,14610330271413866733609),(1104,122609976516767),(1105,1148550408278655136),(1107,1008928926440464542),(1109,1044962121505898659),(1110,69824827285535),(1111,53332152672281),(1112,111225640025578960065265737),(1113,9408663734191759048854),(1114,1013428127752904905),(1116,1585320400987086873),(1118,170982581846078),(1120,31434100668023791245508616),(1121,115462211051653),(1122,1080994216388567221),(1123,756688860038086696),(1124,1148555360645005502),(1125,1148550408748392593),(1127,1139537711398584407),(1129,10921089541962360733732),(1131,139104395600034),(1132,138555176222822),(1135,860257354326458400),(1136,77380144583206000410222749),(1141,1139543210366369956),(1146,62871669742819338093822097),(1147,140200014823574),(1148,138552827387990),(1153,140204712779938),(1154,495226796502223160088556781700),(1155,1585336894332592153),(1159,16711950460),(1160,117659824758836),(1166,77077913376038260135559344),(1172,12987079838375883300889),(1174,9445746393866841620625),(1175,13023730101353877544982),(1176,136903157948614),(1177,139100503318681),(1178,7047444454062500708488),(1179,98967322140813),(1180,103366241173637),(1181,99136086640987943144554504),(1182,99517144965267),(1183,9408884439714182652111),(1185,1116972980930379896),(1187,102266460979345),(1188,8043748802220925706402),(1189,14647012062339038109700),(1194,140204712902839),(1202,141304223744096),(1208,936859236700323973),(1209,9335020887380594319522),(1215,127555496738949),(1221,9445881521099398504638),(1223,140203907670182),(1225,3579028655863706599444),(1226,1148557009375387855),(1227,108202919607636518030991401),(1234,1540287703718486089),(1235,139104864895004),(1237,3579091706258489769992),(1238,104465887043734),(1239,1720444882952577055),(1240,28412966809682178847457288),(1241,3579060201952221798408),(1242,12618009843414641926169),(1243,13872609142651317329993),(1244,1148536116574019782),(1245,3383639),(1246,100617461858437),(1247,255044061059611549399232200712),(1248,31133308234815862091358230),(1249,3383607),(1250,2547993),(1251,154485544902678),(1252,2287643980713353723924),(1253,1720444883153903647),(1254,1396185707164590121),(1255,314470019017617724775464173599),(1256,9297875169613139968124),(1257,1720444884228038718),(1258,118209782268051),(1259,1265559328744988697),(1260,1134987379439861881),(1261,3383679),(1262,689133764974657566),(1264,1013428127551529110),(1265,115462211281029),(1266,981885336094474395),(1267,115458989695109),(1268,141303955292256),(1269,1134995625105686558),(1270,105014904504479),(1271,87421443293320),(1272,27649843304),(1273,14429618309),(1274,1116981226327769118),(1275,141303955308668),(1276,29319919505397767626555414),(1277,9335169459981828497433),(1278,38387564200849228897583136),(1279,16711999689),(1280,500950148459655933251004264184224936173585),(1281,1153061709118423199),(1282,1153061709118365855),(1283,141295700902008),(1284,1153061709319405620),(1285,1148518522240098454),(1286,4056897916946212136454856104788100),(1287,130857387614409),(1288,1062973770363863209),(1289,70126184003803232857030790),(1290,8191322758109539254407),(1291,1153025970023899281),(1292,999917328266346631),(1293,140754200436937),(1294,86321931657268),(1295,102266461036706),(1296,309519165997544756919495245870),(1297,16711753897),(1298,1116976830227611700),(1299,1153060608666992819),(1300,38387564200847577012551702),(1301,1080948033208582196),(1302,1135026966690889852),(1303,968374537145360519),(1304,103366241001619),(1305,12617949331),(1306,896315842521899142),(1307,1153054008510218409),(1308,7933005284632488460420),(1309,8892375605650314879142),(1310,1153061704151851161),(1311,77380144641767090760868002),(1312,77380144857966262831538351),(1313,9445588745336875384989),(1314,38386973864497125079121951),(1315,38387564200847577012576278),(1316,968389382095757447),(1317,855784546259771542),(1318,9445881522745243041965),(1319,7895918115861831000198),(1320,3383655),(1321,100617461899397),(1322,815247201408401556),(1323,1044962120633180246),(1324,227055460081686),(1325,194070111248406),(1326,3579091736498750619670),(1327,99516339658888),(1328,1116972980930379901),(1329,4685909891720205828118),(1331,1153060604640207001),(1332,227052842434582),(1333,14094508180),(1334,905311496300576913),(1335,122060220588185),(1336,14899929238),(1337,138548666081304),(1338,5152286701149998147341654684778638),(1339,127558517072036),(1340,1017933926738911410),(1341,226505905651744),(1342,436900846740488224),(1343,139104395796628),(1344,129757943185445),(1345,1544804498760589406),(1346,4685981958111276752969),(1347,31435650338658765257310216),(1348,257520848090832965900962103304),(1349,1153061709319880926),(1350,900803498021822473),(1351,9298240004618700030148),(1352,1148548761762906291),(1354,100617461989524),(1355,1540300898059345990),(1356,1139538264241840329),(1357,194072325898302),(1358,4464440851152645595156),(1359,111225344855139287552073769),(1360,210562987049040),(1361,3514711),(1362,7785215124621719486551),(1363,75264524619575474135564420),(1364,36573843294895179055702038),(1366,1585329197751541792),(1367,9445818464106941382829),(1368,1148555905367113890),(1369,3514697),(1370,34155733401243940500439048),(1371,1153018272503029917),(1372,132506721788067),(1374,34155733495824480477560849),(1375,108203546837467972772487209),(1376,103366375415972),(1377,99136086609449551411879944),(1378,99136086609449551411879961),(1380,99136086640987943144570948),(1381,35727261950257228509371432712771149832),(1382,103915996954786),(1383,279807698175895012607363776544),(1384,34156139369260888378179616),(1386,99517749108884),(1387,2109568691251538281200733216997384),(1388,756683907134595081),(1389,154487893917728),(1390,3579028655863706583048),(1391,1139538264241578148),(1392,11437553313091718209561),(1393,3800421132487614603289),(1396,1585320401456832537),(1397,391851654179504150),(1398,7895855029175781105673),(1399,10330424401798990340103),(1400,1148557009375174818),(1402,5903647236803349586055),(1403,140204712845475),(1404,127558516768901),(1405,10330505466592283009046),(1406,9408965508355497320607),(1407,89464680084040121072164881),(1408,138550679355445),(1409,62870636653085369849487502),(1410,257515709381291294091886379016),(1411,72845455256526777146785932),(1412,63476640706440619343634452076992585736),(1413,5679624391829790533496166651469832),(1414,9371909852130196578344),(1415,137454121574547),(1416,100615985537171),(1417,1148548761762881695),(1419,62870046267194771252543621),(1420,4868332964281059952614886513688712),(1421,15237582615368918556697),(1422,137454457413810),(1423,138553499181212),(1424,8191075032088595030158),(1425,132506990731460),(1426,124258908332187),(1428,279805582297442755326731616278),(1429,139104396042404),(1430,139654889193525),(1432,13614165527149926465544),(1433,14430011540),(1434,140204713033911),(1435,9445818464106941358256),(1436,1337586683192967176),(1437,89464679944432381115809817),(1438,99136086532888357612363801),(1439,9445588749185166082193),(1440,16912769145),(1441,62870046294216368882516103),(1442,99136086640974748803276808),(1443,9408771818932743168154),(1444,1153054010859307153),(1445,1720444884228038750),(1447,3137895),(1448,2040033),(1449,136905372795105),(1451,963857191877664901),(1452,631419243840446821342454792354),(1454,118210788761747),(1455,118210789040275),(1456,14430027926),(1457,9150553435095270719608),(1458,77077322882042025806602388),(1460,1396172513025007638),(1461,103915996954748),(1462,109413689344135),(1463,1148554259522117752),(1465,2040009),(1466,1144046262788087982),(1467,1071984270166646959),(1468,69521167673649411661299865),(1469,172884213875445638383925584918761343156265),(1470,815249399827603589),(1471,1720444882482815007),(1474,99517749035161),(1475,10330505461644010897425),(1476,9445818436614452674719),(1477,9445746393866908729503),(1478,9445818456958974943392),(1479,1589840493960421398),(1480,87971199107205),(1482,2040039),(1483,103366241173657),(1484,1153021021282099345),(1485,77075699505508196780597405),(1486,1139543209158131872),(1487,1040435979809603759),(1488,4464580488032411901977),(1489,544992735825420310),(1490,7932915186250788618268),(1491,75564874335441879278280861),(1492,140200014921894),(1493,1035937876733272169),(1494,123705327009940),(1495,1153060609606951100),(1496,1044962122310688903),(1497,14362632313),(1498,115461875736729),(1499,1044959369370869893),(1500,124807187701924),(1501,12987016787982039621649),(1502,124806717800596),(1503,118210654806169),(1504,9445881521095975510191),(1505,9445818464106471563440),(1506,1067447680156934276),(1507,132506654916774),(1509,8892344054061624213664),(1510,1153054007906115744),(1511,108202919607636519171989542),(1513,99517748904069),(1514,131403921899695),(1515,100617462079638),(1516,8560329696077853819015),(1517,963870386419851397),(1518,111225861422538290866479152),(1519,1153022121666150550),(1520,77078171409751417705103480),(1521,9150490359409638965264),(1522,8855121781692070961176),(1523,140200014946454),(1525,1148550411634221218),(1526,9298239956233342033961),(1527,104465887043719),(1528,74960817064825511073480744),(1529,139100905914530),(1530,3023129),(1531,8486470657789723353222),(1532,14905446626656480772125),(1534,1080973869852729385),(1535,9297978755151536250903),(1536,138004548583588),(1537,77380661380303426583543967),(1538,7896021713497137275014),(1539,7932901679850289528979),(1540,1116994974048518160),(1542,118209782366367),(1543,118209782390943),(1544,14942159953224739758086),(1545,1585336894333083680),(1546,105011816611870),(1547,77078171589914098054824056),(1550,13208337187766832390185),(1551,8560239617486827618436),(1552,7674777890300112208007),(1553,1148536116574019785),(1554,77380661434360918045065336),(1555,9150589481488032718968),(1556,140204713058492),(1557,1396163716931985415),(1559,140204712902846),(1561,139104395755683),(1562,88521222373392),(1563,1396149973036556313),(1564,999917328266420359),(1565,108202919607636518232317959),(1566,1153024870512328767),(1567,968387732626989206),(1568,9150553421901131186296),(1569,140204713017532),(1570,999917328669024391),(1572,9445881487010175377565),(1573,33853833920188962826453008),(1574,1396185707433091110),(1575,103366375415956),(1577,8892168410377017901201),(1580,9408924967160140701858),(1581,9298127387684947132540),(1582,16174882979),(1583,139100503318676),(1584,18858582120),(1585,9298163434072474353694),(1588,139100503318692),(1589,1153061704957354160),(1590,13490135187),(1591,12986944728737324965905),(1592,1335320),(1593,500916415587240220985275169935878724730926),(1595,9445881516150925017278),(1596,19932323944),(1597,4464580462741496823816),(1598,1396163716931960851),(1600,99135754491495030974652441),(1601,108312969494662),(1602,99135754568056224505602065),(1603,9408965510005369061566),(1604,127008023060630),(1605,9297974246605583335548),(1606,4464580457792821968916),(1607,257506036793989630105254789128),(1608,3088713),(1609,8191322758106854899847),(1612,77380550740367529594552350),(1614,1396146123605008409),(1616,9298167939327006572692),(1617,815239503753126021),(1618,72845418376549429549342860),(1619,1022593786930862528104986501190),(1623,1589788262325731336),(1624,8892375605650314944687),(1625,981902380337037398),(1626,1153024870982221999),(1627,31435650401713008532815880),(1629,1148548762098712766),(1630,968373436425642131),(1631,968389382095954055),(1632,122060220711062),(1633,10921224649951181832200),(1634,74961333834901890245099640),(1635,544992736026689568),(1636,1148550411030200482),(1637,257515709381282286892631638024),(1639,12282405021),(1640,123709487833238),(1641,31435871654534059164729352),(1642,1139547059797999736),(1644,9445818437715709124753),(1646,106391670943718207530532893),(1647,38385424085766964454301704),(1648,136355548889141),(1649,9150670547930928717944),(1650,1400689309610598431),(1651,4685909874125201203225),(1652,13490094227),(1653,9372080983420290474079),(1654,633901773896662832675353378978),(1655,123705326993544),(1657,122408425186410819356295234),(1658,119688342092277903713206338),(1659,38387564200849227957657625),(1663,11474018942780788867080),(1664,257506036793998641153001570312),(1665,8855446076609772716231),(1668,138000857333908),(1669,2040049),(1670,999917328870326343),(1673,29319919473846178935898120),(1675,99515802632220),(1676,1144031963700273247),(1677,99516809453716),(1678,9445633785175398924304),(1679,1080983771162443888),(1680,279807698323500492044639010848),(1681,279807093712985205292776423456),(1682,118210990350469),(1683,968389382498754719),(1684,237501021814816),(1686,1153061706366836926),(1687,1044949476249747589),(1689,7010609527005029589137),(1690,77380661434356521609445582),(1691,139654890217658),(1693,572017632325910560),(1694,4685981958111478079520),(1695,77380661434355418943291554),(1696,1013429776953188487),(1697,8707881119672935268516),(1698,7895918079571503816727),(1700,2072825),(1701,628946084029563747881694118054),(1704,421967749342159459622661945971799740268548),(1705,9298240004617693397188),(1706,7674638256168252850309),(1707,100617260753065),(1709,140202431144134),(1710,4464621025928227135520),(1711,6198795139233184546856),(1712,16712081609),(1714,12986944728737324933137),(1715,515044718053547161499015979150),(1718,77078245444448234050519202),(1721,905323041642455173),(1723,815239503753060485),(1724,1035941177416278153),(1725,9445818460806795862192),(1726,2089209),(1727,824256598612541575),(1729,436900846740176918),(1730,140204713033918),(1731,9408965504507206557855),(1732,7342560826347343609896),(1736,50780788098074475718909992),(1737,720663361822457991),(1738,87421443252359),(1740,34156213156237183216386080),(1742,1540300897387995167),(1743,87971199090823),(1744,1157529018351911047),(1745,711654512695975969),(1746,139100904914972),(1748,1085495068713197741),(1749,1080973873006977129),(1751,129757943226564),(1752,911199133069215622283706105925),(1753,138553498476640),(1756,16712057063),(1758,17181909223),(1759,100617462030484),(1760,84628017435285879810891796),(1761,53198824209243672341971077),(1762,1148555360644874430),(1763,227054990180374),(1765,69520245214845237038596230),(1766,8781695141208057848015),(1768,4685968447862754230310),(1769,118210789040263),(1770,436899197472735254),(1771,9445818456959444656288),(1772,136354475253856),(1774,132505581248713),(1775,1860043277261791305),(1776,137454457340082),(1777,1585320400517308441),(1778,66525352976425),(1779,887312492832915590),(1781,905311496300576903),(1783,9445881516150320775343),(1784,633902377326244210292368334998),(1785,436896996301987869),(1786,14430052500),(1787,1085494518957596873),(1788,9408884439714182586569),(1789,14899929286),(1791,9445881521099398504670),(1792,8560329696078257004740),(1793,123709488226502),(1794,936859236700397701),(1796,544992736026804256),(1797,9445881514501254799550),(1798,1144046262788145329),(1799,122060489285767),(1800,12101681162681919782980),(1802,122060220809351),(1803,103366643851433),(1804,2576128490155799620174094440783916),(1805,87421443293332),(1806,8191210140627843072027),(1807,1135039063399170237),(1808,206716307120201),(1809,1153061708514320543),(1810,1153060609606910125),(1814,10330568524683647590408),(1815,28412966809682178847457300),(1817,118211594543254),(1818,38387453493361538668937248),(1819,257515709381291294091886362632),(1820,9150346253019401756792),(1823,14094540948),(1824,9445818463007429746864),(1825,999917328669073543),(1826,2039977),(1827,14899929223),(1828,8523395679382683246727),(1829,1139543212446990500),(1830,118211594215559),(1831,14093884491596093464663),(1832,99516138307731),(1833,7342628397935618048132),(1834,193529012559904),(1835,1080990362527146057),(1840,1860056471602651158),(1841,12986944728737324982289),(1842,1017926228882333860),(1843,62569327476838052316414088),(1844,1540300898059345942),(1845,226505905651792),(1846,1116972980930379829),(1847,4058752127205888016406),(1848,1585336894332600351),(1850,116010624778388),(1852,20871848040),(1853,31133418915280303409061913),(1854,34155991763769906499420168),(1857,100617462030469),(1859,12148088979),(1860,1139538264241643693),(1861,122060220211335),(1863,544992733207773206),(1866,1144037465621381278),(1868,9298059812248247607377),(1869,8892402627796626940069),(1870,139654956302364),(1871,1319590975911280644),(1873,1008926177124515936),(1874,262470492037476332790507159556),(1875,981897982156111924),(1877,4464607518978239553577),(1878,923348437818704008),(1879,945868635180155013),(1880,711654505246302225),(1881,1153051809486839968),(1882,8560329705974398263431),(1883,119687567288493311217205314),(1885,1085494517682479270),(1886,1071983720074371111),(1887,103366241026201),(1889,9298172442926567202940),(1891,123709488029855),(1892,170435509936150),(1893,1035947774888738918),(1894,88521356574736),(1895,1585336894333050960),(1898,87971199090711),(1900,89464975227449398050234376),(1901,311994441502579288907440308268),(1902,8264956577926615924790),(1904,1585320400316342304),(1907,123708548259973),(1908,981897982156013608),(1909,1035941177416278183),(1910,69823804974946434722029711),(1911,38387564200849228427763744),(1913,9335169516062693638264),(1915,12987079847173117632585),(1916,76170591758966841065111705),(1918,1035941177416278159),(1919,1080990367828746281),(1920,99135754491495030840434713),(1921,4464621025927287349280),(1922,1153061709319610556),(1923,13577312605488242360365),(1926,119989097659022580941733892),(1927,1585329197751574560),(1928,1148522919883980959),(1930,103366375415977),(1931,140200014946327),(1932,71637415024765417651994760),(1933,14631420101),(1936,905323042246508680),(1937,10367642179909596930073),(1938,8264965591174996852832),(1939,1720444884227702831),(1940,1040432130780577942),(1941,9150409306713055330424),(1942,76775645027646455489609894),(1943,9150296695278269636637),(1944,100617461874836),(1945,851280947035054242),(1947,9445872473213246914720),(1949,9150301217023463555192),(1950,9150598490336890331256),(1951,84628386433217747979804692),(1952,154485075001366),(1953,77380144848943670346776751),(1954,9408979024652004483192),(1955,9408956492908697215096),(1956,213310356627460),(1957,9150337241971252297848),(1958,1139543212043870372),(1961,9297920205609078169724),(1964,1148555357825917087),(1965,3800421130838347161622),(1966,9297983259302731743356),(1967,4685981958111478079561),(1968,1585329197751148561),(1969,824256599484997779),(1971,1071983718196207782),(1974,9445881522747994783951),(1977,8560194570494699405457),(1981,1860043274644168726),(1982,963883583378350223),(1983,99135754568056224505733137),(1984,140204712648866),(1985,99136086609449551411879953),(1986,1153061709319626942),(1987,16979877916),(1989,9445872477061202043025),(1990,1080995317645164711),(1992,1044959371854258309),(1994,9445881522748665946274),(1995,6862963503626974257287),(1996,29319919473846178935914504),(1997,9445881522749135708280),(1998,255044967753895180733608304660),(2001,9445872508949656731810),(2006,1148557008704086178),(2010,8855473075661977755750),(2013,824256599887757474),(2015,981897982156275784),(2018,1153061709319905468),(2021,3023159),(2023,1265559328208117785),(2024,1148545463831945391),(2025,1130507972356915350),(2026,8486511172590022500448),(2027,1080956277666685031),(2029,1085495069048594558),(2030,124809201172684),(2032,1080990367828877417),(2033,3468379716618840866835),(2036,1585336894333050912),(2038,139104864895072),(2039,139102046715944),(2040,139098421690392),(2041,1153061709319626935),(2042,29319919505384022590332953),(2047,279803768797938268057018507284),(2048,106394622422782645644222489),(2050,9408965504507206820030),(2054,31133418946813199529615377),(2055,9335137969423416287385),(2056,84628386433217748785111057),(2057,15503794340),(2058,512564606734553706001419346056),(2059,139103389196452),(2061,572010484828733462),(2062,139104865599608),(2063,8486204919017993150497),(2064,9150485859658302169097),(2066,3800421132487614603286),(2067,170437120548886),(2068,77380144848951916751347888),(2069,633901773564598933446817456290),(2070,77380661420846272550281435),(2072,1153061707440578735),(2073,10330505459994743455761),(2076,31435871731111196889522201),(2078,1040455772629491847),(2079,65894242622850078675615876),(2080,1080990367829262441),(2081,67102725648525156399890567),(2082,1139543209560907938),(2084,9335137969423416238225),(2085,106391228194838840737456159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2544196 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de62a985591d4d 0x196c42281db09f5 0x13ee24480eb1212 0x208426a80bb0059) (w 0x5ac0ec81e700ae 0x3ac2448845191a 0x196c34f87fb0e86 0x20840fe802c89ab)) (q (w 0x1274248805700ce 0x764590836083fb 0x127447d81fd02de 0x135408b850b13c2) (w 0x222434f87fb0e86 0x196c244884509f6 0x3a9c0cd80eb1212 0x23fc3bc80dd0af6))) (q (q (w 0x23fc2908415084a 0x385429141fd884a 0x23fc3bc81fd10d2 0x139406e8415084a) (w 0x7f60f68b8681bb 0x301a1b0ccf50b01 0x1a5c3cc4415831e 0x122635884c6884b)) (q (w 0x1fea263c6f918ed 0x195226ac69f1096 0x4f44f744fb85d6 0xd6c15d82de8a47) (w 0x14242238d788577 0x174434f42df9c66 0x196e332899a86b7 0x28b2332c4210c09)))) (q (q (q (w 0x120431385171bee 0x404c5878597046a 0x19947c887a307f6 0xd523bcc5d70b1a) (w 0x1e6612e8b7705d6 0x1a541af8101189d 0x208618e858d09d2 0xb24422c1010671)) (q (w 0x97415482350b32 0x2084008831d0b1a 0xc7406c835084bb 0xb2419c484b84ba) (w 0x4a164c2350b32 0x1a5469b8a990d5a 0x1e640a480e30856 0x212c16482a91fa2))) (q (q (w 0x9742db85b50936 0x163400580111042 0x2cac466425d863a 0x22aa410c21702a6) (w 0x212e0a988cd18ba 0x139c78d87bb001d 0x1441aa83630d2a 0xaa418e85b10856)) (q (w 0x212c2c68cb11b52 0x29843d145b18c7a 0xfa23ddc2610472 0x1eea434c59b15f2) (w 0x21a430a866d0d46 0x9742d885b704c2 0x320c2cb884b0b1a 0x16c42db826110d2))))) (q (q (q (q (w 0x16c6425825d0b1a 0x9841f5823910d1 0x9742c685b50b66 0xfc3d347bb9096) (w 0x222643482390f4f 0x8d416484f10b35 0x2dd436f83b70d2a 0x16dc028879906aa)) (q (w 0xc742c6888904c2 0xb263dd884b04ba 0x19b43bc86a314c1 0x3e441fd85970c2a) (w 0x1eec16485b10cca 0x15da164c25d0b1a 0x118442b814f070e 0x322439a888908ce))) (q (q (w 0x3e4420e83fb14ae 0x13dc12e858d0cca 0x8544db44f18592 0x1ac35189430ba2) (w 0x16cc3e3866d047a 0x1e7c5df8597178e 0x8e4641879d07d6 0x21a4444821f0462)) (q (w 0x13c42c682c904ba 0x1744101835a842b 0x263c69b420380d6 0xa940a988cd1042) (w 0x139434a82150432 0x8562c6831d0592 0x85412ec4290c09 0x233210ac58d0592)))) (q (q (q (w 0xedc35b42a582a6 0x11741b186250c42 0x8e4201859c8593 0xd441d5815486c7) (w 0x55618e834d16da 0xc745298f631ca5 0x1440a283ea8807 0x8e411a83b506aa)) (q (w 0x1a5c4cd43b5863a 0x2b322bbc01b09e3 0x554519834d0752 0x1a5c4784155863a) (w 0x552302c01b0b63 0x174c15285af0806 0x12040044155842a 0x652201c0310a2e))) (q (q (w 0xb242ce8533076a 0xd5414c851f0802 0xfac0a48e510772 0x108c27286950806) (w 0x16342d781550852 0x8542e982a5063a 0xa662408e1e82ab 0x2b541bb86bd1599)) (q (w 0x174c152831d189e 0xb260808155042a 0x23921dac4810b39 0x8d473243b98c0a) (w 0x2b3411a8ac08807 0xa94175851f8746 0x163413085bb0ba6 0xc741a6821502aa)))))) (q (q (q (q (q (w 0x44c4de415584c2 0x8542e981550f4e 0x8d43f241558592 0xb2634d899e842b) (w 0x25622d7cf1b0b2d 0x15c66d588ef0ae2 0x139c27a85270859 0x3ec08484608c43)) (q (w 0x12fe08084be8213 0x24b230cc3fb0c31 0x3cc41f4625841a 0x116422e85728ccb) (w 0x4e609c8af488bb 0x8e419a8321007d 0x2bdc5a045738676 0x2332336c3a71766))) (q (q (w 0x20720a9c15318ba 0x74a351c5210a52 0x4ec0be46b78312 0x1af67ed82a482fb) (w 0x3ed236fcc330549 0x1bbc7f947799fae 0x1eee37c8e228f33 0xa923e3c6fb2061)) (q (w 0x50c35747e59572 0x20861d48a4a8d5f 0x32a25fc10b097d 0x17c421a40cb8536) (w 0x20fe089897e886b 0x6f20c6c3a50319 0x177444741bd89d6 0x71637a81c489d7)))) (q (q (q (w 0x147a2eec56b0fd1 0x7dc0be451f8752 0x1fa63778f9482fb 0x3cda425c7031f45) (w 0x17fc3ec42198432 0x1be2e4806e8bff 0x37c2303c4930c0d 0x1c0c81547d9854a)) (q (w 0x10d621a84ac90d3 0x1502256c70d0e89 0x172406744098812 0xf9e1f38878819f) (w 0x9222a0c5452095 0x77404d42498242 0x18462e786108137 0x2802382c4630e09))) (q (q (w 0x17144c2474584d6 0x17344cd487992b6 0x16fc4c2488f91e2 0x82c6eb45bf9336) (w 0xfe407048a98e1a 0x1bdc358902c81c3 0x2ac416e85b49157 0x17147df48cd8d12)) (q (w 0x172c4cd45c59d96 0x243d348db92b6 0x256c2e888f091f7 0x24062a489ce91ff) (w 0xcea496c69b1309 0x156c70a4107820e 0x26a623a8b8a92ff 0x17122ffc5ff0cc5))))) (q (q (q (q (w 0x19fc24a85310a4a 0x16f430a818b0e06 0x62e7f08bab062a 0x10f22e2c01b11e1) (w 0x28b205fc43f017e 0x242a33fc6b101c2 0x17cc5a949b78d32 0x26f603388368be7)) (q (w 0xd1e59d8777068d 0x23123bbc065106d 0x29dc19c859d0bd2 0x278c11c86930d1e) (w 0x14fc46a87a3146a 0x40e447849cf87f6 0x202c22a85bf0be2 0x148476183fb0b42))) (q (q (w 0x26da4efc90f133e 0x1242178459139e 0x243c4cf85a113be 0x3a3a4e7c40712d6) (w 0x16f42f888f1048a 0xfec2908ec30896 0x494487899f139e 0x287c14449cf92d6)) (q (w 0x8c42f889df8f96 0x8f412288f113df 0x235434c890b1d1e 0x277e11889de9403) (w 0x242a525c1ed106d 0x3d4a52bc6990462 0x4941dd4a659d0e 0x8cc1484a93822e)))) (q (q (q (w 0x136c3bb8d129557 0x342c4cd4777894e 0xbdc0364ab18b9e 0x291a036c27504e6) (w 0x117a139c1250a86 0x15a4372445f810a 0x3d7c4ad4a478d62 0x29946774ab9930a)) (q (w 0x18fc4cd4a65845e 0x2ffc4e08d5d130a 0xd4c4ad82ef1246 0x151402380790086) (w 0x31b404a4abb913e 0xf3c1e28abb0f46 0x23c419a82d716d6 0x7640bd8bad12f2))) (q (q (w 0x2aee0bc81f70412 0x256c47f8e990afd 0x2ed43d183f100f2 0x2aec349832113ce) (w 0x7dc41b889f0a8a 0x5e40bd81d90412 0x15fe5d6897911e2 0x15fa241c48301a1)) (q (w 0x1edc5cb457f94ca 0x267c352817907a6 0x2a94535457f8afe 0x7dc44f854502e6) (w 0x1ede10589790afe 0x15143db8e9914b9 0x8240fb8979113e 0x15fc08b81d90416))))))) (q (q (q (q (q (q (w 0x129c0d3899a8f6f 0xc0c0ef805d1aba 0x132405e80d080bb 0x26120d3c5211e36) (w 0x25e42a2805d137e 0xfc423f8595034e 0x13a429f83030d82 0xcdc5be87a3012a)) (q (w 0x21fc27b81bb180a 0x23fc2bf811711e2 0x2dac6cf895b14ca 0x5fc02b8ebf0702) (w 0x35dc4e8405d8f6e 0x15fc0bf805d113e 0x367c3d1405d8f6e 0x23620d3c7851ae6))) (q (q (w 0x281c4cd8543150a 0x267c35289e90e12 0x1edc0d3895b00ba 0x1e8c3c2823a80bb) (w 0x13ac30c90130102 0x261444788ff07f6 0x37820d3c8f10b8e 0x3e443d185170642)) (q (w 0x321a23fc4e70b1a 0x150c44f89a31e22 0x1152275c8d50a8a 0x136c2de83fb034e) (w 0x29aa0d3c88f11fe 0x28b43d184e70066 0x115422884c30842 0xfec8098c6d08be)))) (q (q (q (w 0x3cc3bb459581c2 0x145c289887f09d6 0x404c11c890b0a4e 0x28b426c89790c32) (w 0x1b8a275c0e10986 0xe5458d89a30cfe 0x248c808878f0e72 0x7b4275823b02aa)) (q (w 0x130c337867512f2 0x2c8c30c901309b2 0x69c41b806507f6 0x171c4c2859510ba) (w 0x16f444788ff11e2 0x2c4c57e832889d7 0x378444f80050ad2 0x11fc27389b30476))) (q (q (w 0x18ec33f8a2d080e 0x16346fc837b10ae 0x19407086192026 0x165442e81a7106e) (w 0x23fc47885c7130a 0x4042002c5bd111e 0x1ad458e43299e46 0x37dc1548a2d0646)) (q (w 0x18642c688d51962 0xca44d1451781c2 0x21740d38837000a 0x261428b89230b2a) (w 0x223c47f88f10b8e 0x380451640058b7a 0x13ac00289790a42 0x223c2de83fb01c2))))) (q (q (q (q (w 0x23c42e3898511fe 0x322428b8330800b 0x25ac0d3c41d0b1a 0x23fc2e38985000a) (w 0x1647885bd111e 0x8f422780570db9 0x27c2194cebb0986 0x28b429089791636)) (q (w 0x87c42e81250652 0x404c1fd859501c2 0x145c49181a712d6 0x1447888571346) (w 0x28b423f89b6834f 0x69c20c842101c2 0x165c2408a8e81c3 0x3842c683fb034f))) (q (q (w 0xfe478c85968653 0x11fe5b58ac0889f 0x13ae38b8eb70b01 0x145e0a081370f45) (w 0x35dc28b805d12d5 0x14b4085817902fe 0x16564bc820b12f2 0x25ac602810300b9)) (q (w 0x5fc6bb851713a2 0x186608581791b3e 0x1c840c781871941 0x1e1422f466f89d2) (w 0x3a2a22fc10b02f6 0xac65080950a26 0x15fc4b58bbf09ca 0x16542bc82090402)))) (q (q (q (w 0x117c085817b0c32 0x3a1c7a9817a88bf 0x145a22fc45f0216 0x1744b58bbf080a) (w 0x117c0b9810b14be 0xa473a405d8c32 0x37aa22fc10b13ce 0xc741a8457f8282)) (q (w 0x1e8c02285748b2b 0x100420145759042 0x9144c789848c33 0x8c47b9467f847a) (w 0x304408c8c8c8d6b 0x1e3e52b8a768eef 0x26aa3dbc3891499 0x1bbc504482180d6))) (q (q (w 0x109448580dd121a 0x109627b891081bb 0x3742447c20914d9 0xc4462948d9848a) (w 0x23fe0138b328623 0x1a3c60f802914ed 0x14ee29d8a7c9217 0x2c1a437c11f10dd)) (q (w 0x3a7c113490d8146 0x5862e981609223 0x16124d5c4b71bc5 0x109448449b38952) (w 0x37447e44258af6 0x21c55540dd884a 0x15ee08f8500884b 0x2f12307c60f153d)))))) (q (q (q (q (q (w 0x11c13448fd8596 0x1226231848884d3 0x36a484c2f11aa9 0x36e33186670562) (w 0x2522158c49d1df9 0x26de24e82b108d6 0x26fe19080f90669 0x1db60ef876d1229)) (q (w 0x24d406984790155 0xe0415d82e908f3 0xc0c23c42bb959a 0x1cdc1ef4479852e) (w 0x2eba39bc70907b6 0x1c0c1c28b970d1a 0xecc61b889293a3 0x228c06e49e9872a))) (q (q (w 0x16342e987309147 0x2bb476c47318c76 0x3724f8c2f10632 0xe1406e4a09959a) (w 0x297634d80dc949b 0x157e2aa855f1965 0x3a0c23f81010ae9 0x23543e58a1f1b7e)) (q (w 0x29545198c8a8aeb 0x27ba3e5c8d5159a 0x248a4f7c01b11aa 0x217452b85751742) (w 0x256c205887900ba 0x15d600d898513de 0x23542ba85d913bd 0x94c3e549df8036)))) (q (q (q (w 0x102c4c289ef84b2 0x4944ef823d15d6 0x295e00d805d10ba 0x277e00d89ef13bd) (w 0x10940e1810107dd 0x295c4ad85f10f1e 0x15d400d82fd04a2 0x3c844ad41c393be)) (q (w 0x70c3e5804714ae 0x277c2ba801b11aa 0x93c12a87ca8387 0x277c2ba81c31246) (w 0x102c66941c38036 0x3b0c226457580d6 0x7a4704478f8a42 0xfec3c789790a86))) (q (q (w 0x333c43f857512b6 0x17442e88f1000a 0x17bc4d1847f043e 0x26140238053047a) (w 0xc7449c87a304c2 0x11fe46a8acd1466 0x248c44f8f5d054d 0x268c23f87ab054f)) (q (w 0x24e407587a30bde 0x23545668a33189e 0x248c667887f063a 0x2e8a23fc05d10ba) (w 0x45c16b82a70a9e 0xc745d483531346 0x18ac32d42a79246 0x39a43dc85a500ae))))) (q (q (q (q (w 0x1d7c4dd8a5104ea 0x15d634f87fb0fe2 0x87c2ba816318f5 0x1ee4535895a8aeb) (w 0x2a4c34f87f11376 0xb5c3d184e90aea 0x2174153823d0656 0xc74075833700ba)) (q (w 0x7ec6e145759246 0xa9c12d85748b4b 0xea418e8b9f130a 0x11fc47880051246) (w 0x1ac3c2895a8aeb 0x17be02e885d11e2 0x1e8a32dc23d18f5 0x169441b45ef8bde))) (q (q (w 0x196c02b80650bde 0x17442e88f1043e 0xb74172825b000a 0x17be0808c8a8b4b) (w 0x96c2f785a5066d 0x1e143d145a5863a 0x227c3d585fd16ae 0x196c035895b0b4a)) (q (w 0x15d42f78337043e 0x11fc1d482a704b6 0x17442e88f1000a 0x248c667887f063a) (w 0x229c29b425b89ee 0x232437a86b1091e 0xc744878ccf11aa 0x11fe5b9895a854f)))) (q (q (q (w 0x266c15389a31dde 0x25e40f484f71a16 0x21fc02e885d121e 0x18ac56742a7999e) (w 0xa9c16b8f5c8aeb 0x2e7c5eb8bd5130a 0x267c18e82970752 0x17bc28f8bee854f)) (q (w 0x96c46a82a70ede 0xd4599425b9246 0x54462d85ef066e 0x17ba01ac96b063a) (w 0xd41a88f311c9a 0xc7412d896b09ca 0x64444f40359246 0x7a40ed895b12f2))) (q (q (w 0x6460b5816900d6 0x27b456682350665 0x272212dc8d5075e 0x96c44f811d03b6) (w 0x21fc02e885d072a 0xaea12dc0eb0222 0x20dc02b8935005e 0x23544e381e102da)) (q (w 0xf145b58383072a 0x217407b81db023a 0x2b544f6889f00ba 0x23c446a8335066e) (w 0x271c0c8402f806a 0xd412d802e8323 0x203c30c800e805f 0x474719889f13da)))))))) (q (q (q (q (q (q (q (w 0x23540758191022e 0x7861ca805d10ba 0x27b456682350675 0x256a12dc8d5075e) (w 0x271c0b6806b1bea 0x227a153c11d03b6 0x784153825b84b6 0x7861ca805d10ba)) (q (w 0x33ac44f81e30e4d 0xe9c4f6806b1346 0xcec6fa823512b6 0x21fc296811112f2) (w 0x217446a81e101ee 0x49426a41e180ba 0x17442e81e112d6 0x30dc12d41e1872a))) (q (q (w 0x39e41ca805d10ba 0x1a4434981e10bde 0xd400288f1005e 0xcec2e98298805f) (w 0x261411c883f0062 0x35420f0c341048a 0xd1415683990232 0x9140678ed91346)) (q (w 0x256c4c286e300d6 0x17a42e986730cd6 0x2dac24082cf1c3e 0x8e441f80310676) (w 0x1fec3bf875f03c2 0xc843d180170d3e 0x25144c8868d0d22 0x7862f7805d10ba)))) (q (q (q (w 0x175c194425b85ae 0xa9e63c80ce8533 0x163411e86c10b69 0x378469b864918f6) (w 0x87c19a8b6b06ee 0x21744ad806b066e 0x256c153898500ba 0x96c3d184e90f0a)) (q (w 0xcdc10f805d10ba 0xd4002802f03c2 0x3a0f0c5ef11e2 0x642046c1bd011a) (w 0x227c075811d073e 0x3854046855d1c7e 0x14b44bf887f1346 0xd402e885d11e2))) (q (q (w 0xd92046c4e503c2 0x107c1fd87430f8a 0x1a7c4ad87fb0ff2 0x44443f81e9153a) (w 0x17442e897901d6 0x17454e885c8323 0x1f14770836084b7 0x89a15dc69f0ff2)) (q (w 0x26143cd82450ebe 0x14342038429017e 0x1d443c482bb18c6 0x3c4608894b0e3e) (w 0x264419581e904b6 0x1ac2728039128a 0x25e40c88df512b6 0x217408c811d022e))))) (q (q (q (q (w 0x10a45ac40bf80ba 0xc3c16e89850e1e 0xf6c1eb82a70552 0x1a4418f821f046a) (w 0x21fc19a833b03e6 0x47444f80bf01ee 0x37d44ad869d11aa 0x2fe02e885d0322)) (q (w 0x2d64706870f07b1 0x40f421485bb178e 0x1b741548985047a 0xc7c10f8235054e) (w 0x235419a833b0d22 0x17442e806b0d3a 0x3dc0f48aa884b7 0x37d44ad80bf04b6))) (q (q (w 0x23c404689790322 0xd4002805d10ba 0x2aa2046c1e1005e 0x49450040bf824a) (w 0x25e40f480bf12b6 0x96e14c89848323 0x7a405f895b0322 0x217400288f112f2)) (q (w 0x273c12d419180ba 0x25ac0c8805d10ba 0x184212dc035011a 0x3b4078854b0e2e) (w 0xd0c6e084fd0732 0x1dfc3a189bb0fce 0x12ac3fd87f10fee 0x12b44d1899b0d3e)))) (q (q (q (w 0x264444f89eb0ac6 0x15e409288d5128a 0x2174571898500d6 0x318427c429980ba) (w 0x96c4ad806b0532 0xe400288f10322 0xd4046896b03c2 0xa8a0c8c05d10ba)) (q (w 0x1fec4cd88370ebe 0xf5c34f830f128e 0x78602e885d11aa 0x2fb44c285e901c1) (w 0x19436e86c7048a 0x81405f883712b6 0xc7c10f81e103b2 0x21fc08883350676))) (q (q (w 0x25ac092819101ee 0x2174478802f011a 0x1601a800500ba 0x312a017c4951521) (w 0x174c6d4408d989a 0x18ac73740bf8b1a 0x6460758df481c3 0xd620f0c6b10dc9)) (q (w 0x252c57d425b8732 0x2a743fd80f10e86 0xa660f482bb06b6 0x1e443f08db10881) (w 0x281c4cd8b1b096e 0x36e46de8d0b0c52 0xa9e4cf890f12f2 0xaee0f185450e01)))))) (q (q (q (q (q (w 0x2b8c4c28ab1054d 0x2174478895b00d6 0xd4002899f00ba 0x266c13989a2854f) (w 0x27fc6b08d7d130a 0x17442e88f1054e 0x144cf890f12f2 0x45c51442a7806a)) (q (w 0x101c6fd85090a72 0x261431582450b52 0x268c2ea895b1336 0x35f43538b731a16) (w 0x25e4153896b09ca 0xd4002899f121e 0xa9e02e88f110ba 0xaa216ec1e306d1))) (q (q (w 0x27b435b432986be 0x25321acc947061a 0x15ac60b435f8036 0x5ce0b98d7686cb) (w 0x364a1b4c8e1156d 0x1a6c4cd43c580f2 0x4ce09987a68853 0x5c44d643c5878a)) (q (w 0xc741e683d3066a 0x2dcc4ab41718d4a 0x159424444419a16 0x158e34d895a8913) (w 0x1c1a2d2c94b19e9 0x19416245d599ca 0x91c16882da8bfb 0x91e1ce82d90c6e)))) (q (q (q (w 0x338216cc5651a3d 0x308c16c42db8882 0xb6629884e514e2 0x35cc65e857f0f4d) (w 0x18666cf87a68aff 0x259a31bcd250f4d 0x106c22545778aee 0x266429584f08c93)) (q (w 0x15dc4cc465b8882 0x14c44cd466b8882 0x15b42b386971a3e 0x37469287a71872) (w 0x51c1c2866e8ce7 0x37433981011466 0x26644ab82db0cd6 0x2cca337c65b0882))) (q (q (w 0x20144ce46739bce 0x271c34b839f1336 0x6440b446b7854a 0x216408e86b70323) (w 0x26644ba81e50afe 0x1b762c683308d6f 0x1de44ce82d9083a 0x1a7c1cf899b0b7a)) (q (w 0x47419e89c70d2e 0x64216cc7410ff2 0x15fc42c81e3023a 0x19bc44d89570cd6) (w 0xb6c06e865b12ea 0x19ac2bf885905b2 0x2664337889b12ae 0x15fe16d80dd0882))))) (q (q (q (q (w 0x15fc18985f10d69 0x19bc44d86b71066 0xb6c06e865b0cd6 0x12d22bfc44112ae) (w 0xb6c06e8957054a 0x9440888a54896b 0x28c417f87a7051e 0x57c1078383021a)) (q (w 0xa0c42c410d854a 0x19bc32d8957021a 0x12d416d80dd0afe 0x287a086c9570be2) (w 0xa9408683cf1c2e 0x4362bf82db01ba 0x76408e82d90321 0x28ac6fa41919332))) (q (q (w 0x15fc086819110b2 0xb6c335866f1136 0x18da086c9570882 0x147c4d681510292) (w 0x3744cc8577054a 0x43448f89570882 0x32fc19287a6821b 0x139464483c316f2)) (q (w 0x1a6408641918286 0x372086c4411332 0x12840e642838d32 0x11c22642d983a2) (w 0x14422642db80a6 0x5440a487a685ff 0xc542fb84248943 0x12d651f8718884b)))) (q (q (q (w 0x380a2bbc5290965 0x15de2bb857f882e 0x372a1c3c419070d 0x7fc5ab8bc30792) (w 0x6dc24d88a90b16 0x109400184d90e1a 0x6de1fe84b3070e 0x13640db85e91a5d)) (q (w 0x6de08685770a52 0xd4a1c3c6971459 0xa0a1e4c047008a 0xd414143fd8386) (w 0xcf434b83fd87fa 0x14ac47c44198a56 0x3bc4a444198832 0x3a077c14916be))) (q (q (w 0x6f60a881bd13c2 0x6f429580ef13b1 0x139445a821c81df 0x3be0db841901de) (w 0x3ba0dbcc5901b9 0x1a5c4ad40ef8a52 0x3be29580ef037b 0x1a6406e89330379)) (q (w 0x106666780dc843b 0x22442a481e311bd 0x10961d6895d0756 0x3362259cced01b9) (w 0x21c444888290716 0x1c0c0f481e303da 0x3740aa818a8717 0xa0a0c5c6990d3e))))))) (q (q (q (q (q (q (w 0x22442a1894d181e 0x1fe43e289070b02 0x2134212838b0316 0x2bc47e2418b929e) (w 0x1c0c45b818b12ba 0x3bc086821d037a 0x25ac0e1800481df 0x28bc6ab87ca800b)) (q (w 0xcf401a8005063a 0x217201ac0dd0d2e 0xe14425418b80ba 0x43406e80350916) (w 0x6c4b0403581de 0x70e00d895e81df 0x75201ac6990069 0x243c4bc421d80a2))) (q (q (w 0x7862aa81e08507 0x2e7a1c2c69b0505 0x15b4286438b8752 0x2b2a212c4230753) (w 0x155625b848b80d6 0x2bea2bbc3ad0f6d 0x162e4ad889f03c6 0x2c5a15dc11f0575)) (q (w 0x1a6c4b546378412 0x16e2335cd490cb7 0x2112337c63d0846 0x19468046b58642) (w 0x3740888d1a8d6f 0x4ce09981788e33 0x75238ac7150f15 0x191c705472783f6)))) (q (q (q (w 0x1e260ef8a448edf 0x30fa339c67301b9 0x77c3eb478b827a 0x1eae2a4839f0f1f) (w 0x4ca3dbcbb117b1 0x4ce0fa8d951946 0x21ca085c10b01b9 0xf040e947cb8a6a)) (q (w 0x28c5cd43c18172 0x3512051c3c10372 0x350429747d7824a 0x1142297c4cd0982) (w 0x40fa402c4211762 0x2c6c15b480f8012 0x33415e80aa856f 0x3c47d42bd81a6))) (q (q (w 0x211629c8dfa9067 0x2a2a419c0131065 0x372425c6470ad6 0x4742c541118222) (w 0x203e007880e8b17 0x229e3be874102d5 0x22a629285311065 0x15241cf8a9b1251)) (q (w 0x238667a8122916f 0xda2266c4cd1065 0x3d821b4c1f30e12 0x3d2247dc8630e7a) (w 0x183470c47618ec2 0xc461888d54921f 0x21a2494c38301b9 0x2a845a549338996))))) (q (q (q (q (w 0x8d41c08332926b 0xc7c1d28ba69273 0xd640d743838706 0x2ec77441af83a6) (w 0xe9629985271606 0x210c4abcebf01b9 0x271e0ec81e90d36 0x210c586813d0cf5)) (q (w 0x23a425e81ed126a 0x239c68588ed172a 0x19ee6be88f316a2 0x129c3038ecf11c9) (w 0x3ba433d881f074a 0x271c43385330a4e 0xf2c4e988110f8a 0x22941ca83c713da))) (q (q (w 0x2d444738b9511d2 0x35f44798d0b11da 0xb21d2c6a503b2 0x24c407f810f1b12) (w 0x24d447184a70486 0x1ae44728b0d1ebe 0x23cc4768b9511d2 0x15b40d742438a66)) (q (w 0x207c05d82430c0e 0x14cc293867b1dd2 0x2d444738d0b114a 0x6be1d281d91afa) (w 0x207c6ca88c71b21 0x219c0f481eb1086 0x7645a888e7035e 0x12dc6af817e835f)))) (q (q (q (w 0x219c40f8935020a 0x77c0f285491086 0x23a40d7888703c6 0x239c68588ed172a) (w 0x7646be88f316a2 0xfc6928a5c835f 0x221c58f81470fda 0x152453884e51c2a)) (q (w 0x1ae469d8539161a 0x2e54474862b11ce 0x242456c424391e6 0x2a1c421803f1b32) (w 0x7cc09e8147096e 0x101c4db88e32082 0x139470a8949110e 0x15243038a711bf6))) (q (q (w 0x34ec7748539161a 0x239c45285330a4e 0x23cc5ca88e90c56 0x2d446be81af0486) (w 0x24020d7cd0b11da 0x352447842438c56 0x2a6c5dd41af835e 0x126c54543a5873e)) (q (w 0x3fbc1e5c56b1372 0x1bbc00d88e509ca 0x181e2d881af11de 0x19ee0d7869711dd) (w 0x1c4a474c13d1c35 0x7cc1d9856f028e 0x242634584f48e27 0x23cc0d7860711dd)))))) (q (q (q (q (q (w 0x23bc6ee83b88c0f 0x51c3ce43b9835e 0x3fbc2d849318a16 0xee61dc81af11de) (w 0x24d61ef904507b5 0x108422182611ecd 0x19ec29588f084c3 0x175421d88868887)) (q (w 0x14e4498443b9086 0x241c2c08e05110e 0x129c25e87c5103e 0x7a434f8cc70ff2) (w 0x239c30383b911da 0x23947f784170886 0x219c0d788ef0b8a 0x207e33d88f10a6a))) (q (q (w 0x207c42188c71be9 0x6bc47785c511ca 0x105c1f2481f8cf6 0x23741fd843b07cb) (w 0x181c7f7881f197e 0x171447284e511e2 0x239c0d788ef0cf6 0x1284198443b8886)) (q (w 0x1074809858d0066 0x16f43bc8df51912 0x19ec2e288e50876 0xcc61dc81af11de) (w 0x12dc32c8dab0bb5 0x6bc477833111c6 0x10ee30f8baa8773 0x1e72221c53511e1)))) (q (q (q (w 0x139471f8eaf16ba 0x17140228eac8b8b 0x308c7748b6107ee 0x3504473467b89ca) (w 0x2374421844d0baa 0x32fc0a08045110e 0x6fc77447799492 0x1de43ce85c5004e)) (q (w 0x13942828b3316ba 0x13cc6fa41bf96c2 0x13942828513037e 0x356c33d41bf91e6) (w 0x14ac2d841bf837e 0x190c52086e28b63 0x19ee2b78c028b8b 0x7523bcc9ad01b9))) (q (q (w 0x4520d5c1d70356 0x37208ac4630aca 0xb4433343218642 0x6c4c8479d8c66) (w 0xe361c680dc903f 0x372114c22901b9 0xccc06e41038206 0xcde19b80dc8667)) (q (w 0x37219ac33501b9 0xe0406e437786ee 0xce619c80dc8703 0x37219dc33b01b9) (w 0x40406e40f981f2 0x44e08980dc8203 0x37218ec31d01b9 0xc7c06e432f865e))))) (q (q (q (q (w 0x8c611880dc863f 0x37211ac23501b9 0xcac11d42398472 0xdf61be80dc8477) (w 0x372463ca9501b9 0x2f9c06e48dd979a 0x24c65da80dc91e7 0x3724d6cbbf01b9)) (q (w 0xdfc06e49b795aa 0x26e65e980dc86ff 0x3724e3cb3f01b9 0x2ef406e49cf9772) (w 0x3f607e80dc93b3 0x3724efcc0501b9 0x31a406e49ef98be 0x1e163c280dc93ff))) (q (q (w 0x3724f1c9e301b9 0x345c06e40f781ee 0x28a65cc80dc9403 0x372515cbef01b9) (w 0x35cc06e4a2d9a3a 0x28c65d280dc945f 0x37251fcde701b9 0x2e1406e40e981d2)) (q (w 0x1c8639080dc9483 0x372522c32b183d 0x24f406e4a559a4a 0x8be11780dc927b) (w 0x37252bcca301b9 0x28d406e4a5d9d0e 0x19c633880dc946b 0x372529ca5301b9)))) (q (q (q (w 0x3b7406e4a5f96ca 0x29b679980dc94cb 0x37253ecf2101b9 0x2e6c06e4a919e2e) (w 0x2a5678a80dc9527 0x37254dcbcb01b9 0x3a2406e438f871e 0x2a865f080dc953f)) (q (w 0x372552cf9101b9 0xcac0124aa9972e 0x2aae6a180dc804b 0x372382c70501b9) (w 0x20fc06e40318062 0x12b625680dc907f 0x233a553c32b154d 0x5406e48cf8656))) (q (q (w 0x1b5e36b80dc802b 0x372462c8c501b9 0x28cc06e453f8a7e 0x24de19589369467) (w 0x3720aac15501b9 0xd8c06e451f8a3e 0x222644480dc86c7 0x1882201c40301b9)) (q (w 0x12fc06e46218656 0x10b6195842c897f 0x3722b9c57301b9 0x85406e42d785ae) (w 0x16562ca80dc842b 0x37202ec05d01b9 0xcac4854ab19a12 0x41e08380dc9217))))))))) (q (q (q (q (q (q (q (q (w 0x37222fc45f01b9 0x5c406e43d587aa 0x62e0c580dc82e3 0x37239bc73701b9) (w 0x1406e49d193a2 0x1ad635a80dc800b 0x3720b9c17301b9 0x26fc06e45ef8bde)) (q (w 0xcae19586ea937f 0x372153c2a701b9 0x4cc06e40bf817e 0x28e05180dc8267) (w 0x372375c93901b9 0x1cc44b040dd8706 0x1cc65ef8a428707 0x24e613b8ebd087d))) (q (q (w 0x52e0a581450f51 0x20ca332c0670cc9 0x2ad2521c5270a66 0x229c1a24abb80d6) (w 0x1d47028942914f 0x1acc18f86949583 0x130626084cc8d2b 0x1a8a0cac5190329)) (q (w 0x108444444cd88b2 0x14fc2c685d70896 0x22243478a6a958f 0x112c22a8049146a) (w 0xc741aa4acb8a7e 0x2302566c69b06ab 0x2b32460c125048a 0x25a446089210a3e)))) (q (q (q (w 0x216c2de8ac71306 0x2b2c2f888ef05ee 0xfec32c85210982 0x2072460c8d10d36) (w 0x20d446084cd13c2 0x15c5608079008a 0xb6c34d853f089a 0x148432c84c107f6)) (q (w 0x6061098180899b 0x8e4089803709ea 0x28224f0c53f1286 0x7d444e4ac791ea) (w 0x20d42a2811702ea 0x3e0c4d287b900ae 0x1f445598aa3087e 0x102c2e084b7183a))) (q (q (w 0x10fe4ec859a83eb 0x7d44d08aa11241 0xed20fac69b1ebe 0x28321dac401065e) (w 0x207418281f7194a 0x61c0c782a90156 0x234479d872106ba 0x294c413418f9286)) (q (w 0xc744db83a306a6 0x30742d38921047a 0x234411788ef0b92 0xd763d887cf0816) (w 0x28e05183c106f9 0xdf64b48df512b1 0x11341e0c04516c1 0x29544a1841f0b4f))))) (q (q (q (q (w 0x11d44cf869b0202 0x13cc4b489590a62 0x15c67f87068e43 0x2274249844d023a) (w 0x309c40e89491342 0x3ac279872106ca 0x144c4b4895911a2 0xdf643e837d03d2)) (q (w 0x1c1e28984751039 0x308a390c20b145d 0x3b47f147b989ca 0x283634c82c8934b) (w 0x148427288b51065 0xe1c35148b58a52 0x14a445a85f30afe 0x5e21c3c52b0a42))) (q (q (w 0x7dc51783c50216 0x1b841e686e8878b 0x12141b180a8879b 0x276410082090702) (w 0x2141ff833b006e 0x228a042c239145e 0x159437040a98412 0x3b1c49143638d62)) (q (w 0xffe4bc889f12d6 0x245c0a786990ef1 0xffc295895f112a 0xffc00d83fc87ff) (w 0xe861ca83a1073a 0x39c21fec2e7141d 0x1bbc2bb43ff83be 0x185c2f48596890b)))) (q (q (q (w 0x1be463543f987f2 0x1c0c49a4577862a 0x228e29a896a8aff 0x22d62f882310b3d) (w 0x24f4117808319dd 0x1a5c4b440838216 0x28be526896b1afa 0x2b2e181820907ad)) (q (w 0x2b3637c830507b1 0x1bd40ec8f0312d1 0x25a2569c3d907ae 0xb844648d8511f2) (w 0x20ac4b384bd15a6 0xe9c1548acb159a 0x8d4346831f12be 0x28bc19d833514be))) (q (q (w 0x20c472810b1176 0x1d6c3fb8e2085c3 0x253403485cd04f2 0x28be36b86a69193) (w 0x2322566c10b12d2 0x274447c48c985ee 0xcec10f88c912ce 0x1a5c45148c98216)) (q (w 0x1c405b8acb08f2 0x2b34464882b0412 0xc7c3d482a914d6 0x28cc11c82350d26) (w 0x42c45d833b066a 0x2772038c08311ca 0x5e452b86af0eda 0x367c48240b78412)))))) (q (q (q (q (q (w 0x12dc05b840507a6 0x1c2c384895f12ce 0x1a5c4b489310d4a 0xb844b680830216) (w 0x29344b5892910e6 0x36843524083929a 0x1ea434b810b12d2 0x20c34984e905ae)) (q (w 0x20e0388a4d12d6 0x33bc0288ead0a29 0x29ac3d4864f02f6 0x20c1fd8c6d010a) (w 0x42c0388929149a 0x19ac4b440719176 0x21603880838d32 0x2de2f4850f08a9))) (q (q (w 0x1c0c49a829d1711 0x143e6a4896a853b 0x1c228acbdb1721 0x19ae4b4850f0d36) (w 0x17342e3838312cd 0x2ac418d438391ca 0x20e04182e08637 0x12d2170c6c90c4d)) (q (w 0xe3c47c44b5946e 0x15a4449438f92ce 0x34b42c28cb303c6 0x1abe29c84a709ae) (w 0x1b9a1c7c699071d 0x1fe43e286f91caa 0xf7a3b6c5bd0d3e 0x1dfc4f4876d03b2)))) (q (q (q (w 0x213c48a869f0ff6 0x1db637c86850b7a 0x1a0c37386170abd 0x27a43b6895f0df2) (w 0x245434f87fb0efe 0x1be434285bd109e 0x1f243a185e08edb 0x7b42b485851126)) (q (w 0x136c267882b1966 0x20aa2b4c539094e 0x1fe43e286af1aca 0x34b42b4894d06b6) (w 0x134c2af45698a72 0x157e373856912be 0xec43eb838309a9 0x1be42af83950766))) (q (q (w 0xec6472884f122a 0xe0c4b08c7913e1 0x245445d830517d6 0xec43b644d591ca) (w 0x24421d8c84f09aa 0x21cc415805f00ca 0xf7462488cb03b2 0x1d7c1d986991412)) (q (w 0x1f5c09081190e86 0x91434f8e6f0ff6 0x18ec32189610706 0x239426a83b10c52) (w 0x24ac45d8915071e 0x20c42789670df2 0x18ec34c86708107 0x361447c4383875a))))) (q (q (q (q (w 0x23e21c1c3ad0706 0x1be41c1864310da 0x29b21c1c08312ce 0x20c1c185770d32) (w 0x25a2041c9671176 0x259c37c80830d4a 0xe0e0ff84ac8107 0x29aa14cc5d10531)) (q (w 0xecc5ed438f820a 0xb2c01b43b182f6 0xec201bc2370b3a 0x140a11bc6e91ada) (w 0xbdc5bd42cb9506 0x260c4908835133e 0x18dc34c898d12d2 0x189c2ce89370032))) (q (q (w 0x1a3c01b815f0362 0x64c03643b189ca 0xe643ab8c7d1856 0x236414982c1073a) (w 0x25dc31582450a86 0x25a44c189211342 0xec42958699131a 0x57c2188331021a)) (q (w 0x8dc00b84070b7a 0x1a3c01b868b09ca 0x127420d810907d6 0x1164226849b0932) (w 0x11542f685e90bae 0xfec636864f0826 0x153c165406d82a6 0x6c4c189a1113a)))) (q (q (q (w 0x3b9c08b8201163e 0x5f404283c302fe 0x10c411b806d021a 0x17a42f684e50d16) (w 0x126c20384550bae 0x4241f580370932 0x54c327844d0836 0x1b61fd868f18da)) (q (w 0x8e401882e10671 0x4241f5803700da 0x1a3c34984590836 0x193c22a85e9089a) (w 0x1b61fd8c6d02a6 0x10bc02884ef02f5 0x113422a85d709ca 0x1b40a9864f07f6))) (q (q (w 0x11d429b406d98da 0x5f65b982c8810b 0x18ba160c4910011 0x1a640be42cb85e6) (w 0x11dc248880e82fb 0xfec2f88a1108a2 0x54c32784e70d1e 0xb02170c06d18da)) (q (w 0x1a3c2288a451532 0x24841cf88d88583 0x3cec413862b113a 0x266435c817b140e) (w 0x18ac2a18ace8763 0xf0c11b89a08787 0x7ac17b83b1006e 0x26644c1883510fa))))))) (q (q (q (q (q (q (w 0x1a6433588ef12ee 0x14d4277868f09ca 0xbdc1e140378d16 0x260c41a887d03d6) (w 0x19ac47789771332 0x2a2c00c8699046f 0x1a3c2ce8535006e 0x281c545403789ca)) (q (w 0x1f8414983b19342 0x260c41a82f70cd2 0x19ac47789771332 0x124c01b860b0d32) (w 0x175c4548495098a 0xb042de85ed0bd2 0x13941fd817d0d72 0x1b429784a70c9e))) (q (q (w 0xb8463684e702a6 0x14d411b83b0806f 0x40c04242938d72 0x172081c4a70526) (w 0x1c400d82938d2e 0x11442de85d70206 0x125426284910926 0x11d45b9880f0986)) (q (w 0x1b429782e1006e 0x1a4c27384e50c9e 0xde63683fb02a6 0x14a46a08c211065) (w 0x1e9c03c83fb0a42 0x1b601b88c318da 0x392081c4c51841 0x144c04240e58bae)))) (q (q (q (w 0xf94285844d1152 0xb0603c8141083e 0xfec01b86991261 0x10d451182c885c3) (w 0x1b416089310be2 0xe3c4618c6d0f4e 0xec617083fb006e 0x1244028888f09c5)) (q (w 0x230c63687a700da 0xb221e1c03708ea 0xa840f743e59152 0x310a0f7cafd04ca) (w 0x1f9c165809b06d6 0x1f243e1860b0e8e 0x26342a285831a46 0x15204dc1eb05ee))) (q (q (w 0x26c44e8f3b03de 0x20d411b89a10d56 0x124c58f8495092e 0xf942318487098a) (w 0x26644c1887d11de 0x11442de85ed12ee 0x57c0d884a70786 0x39453580eb1262)) (q (w 0xb04170866b00f2 0x230c63687a700da 0xec41fd8037071e 0x12f40f5858680ab) (w 0x17b420d83e480db 0xb8402a8455089a 0x24c463687a700f2 0x15601b88c307f6))))) (q (q (q (q (w 0x1154225807907d5 0x11440478aa680f3 0x54c1f5894307de 0x230c1fd893118da) (w 0x23e02a85e9006e 0x14941648d0b00a9 0x11d4498808f001e 0x230c2f480790986)) (q (w 0x54c1fd8c6d006e 0xdc498869900aa 0x18542d7403787f6 0x25a202ac5371fba) (w 0x14940be40798d4e 0x11d426c84c300aa 0x23e2f483fb0896 0x17a4298852500a9))) (q (q (w 0x242c535409b9bba 0x3961fd8087004e 0xb220bec2810475 0x1a641c3809b1ac2) (w 0x3a6c0be86808137 0x338c019849b1426 0x29fc30a901d004a 0x17a41fd8a0d0a4a)) (q (w 0x25a401b885b011e 0xb220bec09b0d32 0x1a641fd817d11d6 0x185437e867c82fb) (w 0x111424d85f3163e 0x5f45ca8a13085e 0x17a41fd808f0136 0xfe44058536811f)))) (q (q (q (w 0x29fc195868f00f6 0xc216862114d6 0x17a401b83fb011e 0xfb426180a6811f) (w 0x54c274880f148a 0x192204dc5e907f6 0x39b2053c00f0986 0x112c2cb86751436)) (q (w 0x29ac07f83eb07de 0x149c05381530136 0xfec2f4808f0a66 0x26c07280b68137) (w 0x17a41fd808f0a4e 0x29c5528460811f 0x29ac293868f101e 0x17a40a981110a66))) (q (q (w 0x26e1fd808f0a7e 0x118422584d900a9 0x17a40a983eb08b6 0x26c1fd808f0a7e) (w 0x29c26782b280ab 0x2a9434789e2814f 0xfec0538054816f 0x1562f4808f016e)) (q (w 0x2482053c6970009 0x260c4bb88ef1f3a 0x29c03c887d10b6 0x1494290809b006e) (w 0x29ac729858d01d6 0x2dc2338e150d22 0x144c29f81530bd2 0x15427383fb011e)))))) (q (q (q (q (q (w 0x161c39e8f3e80f3 0x19dc14740a783d2 0x1240298079116a 0x2dc23382b30d4e) (w 0x23c02a853f02a6 0x20b2029c3fb0bd2 0x7640e78eb11b46 0x1d0c6948fd480f3)) (q (w 0x168c03c816f058a 0x2b6c43140e5894e 0x25dc41a807902fb 0x10c0728bf110b6) (w 0x114402b807b008a 0xdc2c686a700a6 0x3ac29285210136 0x139c28c851314d6))) (q (q (w 0x119c15984db094e 0x14fc0a980b700aa 0x14e1fd85e9011e 0x23bc0f4817d10b5) (w 0x21f442d8977106a 0x1e434b82a680f3 0x165c11886751436 0x129c26d805314ee)) (q (w 0x119c53580eb0566 0x15429084e70a4a 0x23c29f809b016e 0x17a401b83fb02a6) (w 0x156525885c80a7 0x1e627484e7101d 0x29f2047c1c31b65 0x14b44bb409b80f6)))) (q (q (q (w 0x29ac49b8180816f 0x278401680cd0626 0xfec00180811aaa 0x14842608fed03b2) (w 0x25dc35180bb00a6 0x76c44e81e7106a 0xdc42d80b710fa 0x1e9c5908ce8805b)) (q (w 0x2ec01682bd00ea 0x20d429486a30aae 0x21f40ed81e7113a 0x25dc29084c1016e) (w 0x76401b885b00a6 0x33607f8ce8805b 0x1132072c0750205 0x27c1ac84991582))) (q (q (w 0x33452184c50176 0x76402983fb02a6 0x78c44e81ed106a 0x216c01681e910fa) (w 0x3343d3402d806e 0x27e029808100ea 0x25a408f8caf1171 0xb401b885b1bea)) (q (w 0x2fc2081c52d12ee 0x40c075810f11f6 0x26642968977019a 0x15c01b885b00a6) (w 0x33644e809f106a 0x40e24981ad039d 0x6ac17583b30ca1 0x12f4689417d894a))))) (q (q (q (q (w 0x5f429c856112ee 0x26641fd844b0bae 0xb401b885b00a6 0x250c20d80c101d6) (w 0x11408180ff021e 0x3fc08789430182 0x33404f883500ae 0x26842a18e3481ff)) (q (w 0x18a41ca83b3097a 0x14b425281d512ee 0x170c2ba41039332 0xeac130810f9306) (w 0x1f243a190111242 0x25dc4d084bd0b0a 0x14e42b08f47093e 0x1145f882f70206))) (q (q (w 0x2c00180c10836 0x43a060c4591332 0xa4477901305ee 0x266425e802d010e) (w 0x38b4490410380a6 0x1d0c08189431622 0x40e25e85850f92 0x15847a389771342)) (q (w 0x216c02989990a72 0x20d402b802d006e 0x43e6fa896908b2 0x26644d085430205) (w 0x20d402b802d00a6 0xdc42d8df512d2 0x2a3c2518cba8207 0x2440c385f103a6)))) (q (q (q (w 0x14c01b83fb1286 0x2b4585409188b2 0x216c3a187330192 0x2b43e48f60815b) (w 0x24404388ef05ee 0x12f408183b30a6a 0x304087852d12ee 0xdc42d80531332)) (q (w 0x27c41a8057005a 0x3fc6fa8969019a 0x29ac29a8d528123 0x116407f80910892) (w 0x14c521805307f6 0x27e29a82c88123 0x25a408f85451f31 0xb401b885b1bea))) (q (q (w 0x266425e889d00ae 0x25dc102883500a6 0x6cc04881f3040e 0x3e0461740918122) (w 0x14e42a189a1015b 0x1f2401681530b02 0x5bc34d899f0e86 0x21f40798057005a)) (q (w 0x30601b885b0122 0x2b1c18180b90905 0x1e12064c1fb1412 0x3d8441a40cd8182) (w 0xe406687a70102 0x26344a08f0f09d6 0x3b40298999005a 0x216c048887d01e2)))))))) (q (q (q (q (q (q (w 0x393c4d04081806e 0x5544798983019b 0x5b408b81251242 0x1f243de874313b6) (w 0xb402989990102 0x30401b885b00ae 0x1aec33082788103 0x231c2e1821f0b0e)) (q (w 0x27bc0aa899f1306 0x2ec429f894281ff 0x260c2c685d7154a 0x3041fd89210c06) (w 0x2040b787391386 0xb401b885b00ae 0x28cc1b580fe8207 0xb5c1e489430202))) (q (q (w 0x1f24081851f063a 0x1cfc3a188030eb6 0x54c040816f0e76 0xdc42d8057005a) (w 0x20606080531332 0x8c44a18101087d 0xcc42f8809b010e 0xfec0a980c10102)) (q (w 0x38cc80e82c88103 0x13941fd853f01b2 0x26e04089691bea 0x32fc745837d1241) (w 0x1394013809b0f4e 0x10c404089691bea 0x24401b885b00a6 0x24628f83548103)))) (q (q (q (w 0x266429588c1133d 0xe1c029803700ae 0x11c41a808112ee 0x9c3d38075008a) (w 0x1a6c19c402780a6 0x1e9a03ac59d1c3e 0x111c03a8029099a 0x267c349868f151e)) (q (w 0x9c294852b14d6 0x25dc029899907f6 0x14ac16440278102 0xfec013853f00eb) (w 0x360a013c08112ee 0x1de2040c545023e 0x14ac4f0409b8942 0x25dc29084c105b6))) (q (q (w 0x24445989a11a7a 0x554375898307f6 0xc7416b809b12d2 0x266401680270a3e) (w 0x2782048c15300a6 0x1484260852b05fe 0x306013805307f6 0x2274060808112ed)) (q (w 0x26c4b480911e56 0x14c18e851f05ae 0x54c016803710b6 0x298c25386568103) (w 0x2af44c188350bae 0x1b72048c54304e6 0x3b427540c18bae 0x1ef479f805f1e1e))))) (q (q (q (q (w 0x91453480d98e72 0x2a4c7ac8a4281ff 0xcec19a82350d1a 0x3fc43e81111252) (w 0x2444d080c11306 0x26641fd84f702ae 0x263442d894100a6 0xdc0408921005a)) (q (w 0x9c0a98a7d11de 0x2460288039022e 0x1394088837d0a09 0x14404889691bea) (w 0x204490885b0862 0x4043d34091806e 0x3060298df514aa 0x3fe2e1841101fd))) (q (q (w 0x260c2c685d7034d 0x24a4526887d01fe 0x3044b481591466 0x26641fd81170122) (w 0x263442d894100a6 0xdc0408921005a 0x9c0a98a7d11de 0x28cc24088c48123)) (q (w 0x37e480e410380a6 0x21f458d80d8821f 0x2a3c08785351342 0x250c01c8421089e) (w 0x175c55285970206 0x216c4a083fb0b1a 0x204490802d131a 0x54c53e88ef006e)))) (q (q (q (w 0xe60298999004e 0x290c3e28f592001 0x8d41a282a90efa 0xcd419d868d063e) (w 0x91409281111252 0xe44c182731342 0x9c0a98a7d11de 0xdc42d80811242)) (q (w 0x21f206cc0531332 0xe44c180d901fe 0x25040298999024a 0x2484016898d10b6) (w 0x29f447780370102 0x286201cc02702a6 0x37d4060811106fa 0x10c4048803912d2))) (q (q (w 0x204490803710b6 0x1a8c20d89e08073 0x1484260844d0a56 0x25dc01383fb00a6) (w 0x1d44bb40398072 0xe2048c0390103 0x1bbc50140d98592 0x268407fc6ab113a)) (q (w 0x43e7bd87388207 0x45c3338bf502c9 0x142c315806505ee 0x124c4c188ef106a) (w 0x175c2f884a7098a 0x2684228844d0b7a 0x3ac80e87b9082e 0x14c4cc83fb1bea)))))) (q (q (q (q (q (w 0x9c016803710b6 0x3fa44d0402781b2 0xb427f892112aa 0xdc42d80d90072) (w 0x1ce4048802712d2 0x19606c89a70f7a 0x49449089550199 0x3fd42a28102819b)) (q (w 0x39844d089551242 0x24429a887d019a 0x944c180531332 0xdc42d80d90072) (w 0x1944ed802712d2 0x3363cc88a880cb 0x14e44cc8b4b1341 0x334490410393b6))) (q (q (w 0x16043e4874309fe 0xb4081853510fa 0x944c180530122 0xdc42d80d90072) (w 0x19429c802712d2 0x244032853914f6 0x141c7744027805a 0xce2016cbab0876)) (q (w 0xb46d54065846a 0x1a7c6488c84805b 0x181401688e48123 0x33634b8442805b) (w 0x8d42538f430551 0x2aac7f7802d198e 0x13b4344868d0d5a 0x9b430a88d7175e)))) (q (q (q (w 0x16c447388a511da 0x36634b88f1149a 0x239c06683b910cd 0x1a6406c41038b62) (w 0x33443381e90206 0xb206cc5b111ce 0xb634b88f10a4a 0x40e29c856d19b9)) (q (w 0x1e2c0bb84071c21 0xffc443813d03ee 0x31140848b3307e2 0x1f143038fef0206) (w 0xb434f87f91566 0x33443380d91086 0x16c447388a511c6 0x1a5c478860511ca))) (q (q (w 0x3fbc20b81be805b 0x1a5c478860511ca 0x6bc477402d805a 0x12dc458402d805a) (w 0x1fc44ed879c819b 0xce206cc7f70fce 0x300436541038472 0x1b7c4f68623046a)) (q (w 0x16b44b44109949a 0x12546e6415792b2 0x359c05e82a882b3 0x191c32940bd88b2) (w 0x5de69f83b70c9a 0x27220beceb50059 0x6060f1811d073e 0xb403f80731285))))) (q (q (q (q (w 0x6ae3aa824a834f 0x1e3a0d6c0531099 0x3fc429588510a92 0x20f41d6885f072a) (w 0x1a5c42d41af8756 0x2104539851e8367 0x2a5401641af835e 0x4640908710837f)) (q (w 0x1ac59c80ce8387 0x1844a58360839f 0x1f140b781691dc2 0x51452741ef8e82) (w 0x81e51587790f4e 0x18ac11bc8bd0685 0xddc0ca80e88477 0x1fd451f83e91252))) (q (q (w 0x3a608588e9135a 0x5ec024c04916c1 0x3a20bdc10b0282 0x1c44d6817b080a) (w 0x3a6148802c80e3 0x26a0bdca4d0669 0x1204621409b8a3e 0x2ac43714195949a)) (q (w 0x98634883348497 0xcda132c2310059 0x3e607c826d8642 0x2672153c3a30ef1) (w 0x247c43d889b0f56 0x41e11c81068567 0x1e9a160c51f0ef1 0x38e4148407780ee)))) (w 0x8c649e82310bd6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,19949194611138482535448580),(2,1135024762164027444),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,9187136147929091153972),(12,17047003262),(13,16979533911),(15,10920940888539839766533),(18,9335092916379678318617),(19,16644644984),(22,1376296),(23,9408839391622005768371),(24,129757539770420),(26,100613435031624),(27,1646745),(28,136352931708980),(29,1159778962777560040827400522064850776775458841),(30,10330505465492771381255),(31,80273342496881),(32,129659876868988179732037639),(36,118207567437959),(41,1974473),(42,9297843639466133823521),(44,31133308234798268361678855),(46,138548733771828),(47,10330361346456203501573),(50,846774598091571252),(54,1585329197751181329),(55,99135717629532080812924953),(56,10268360756),(58,136354542321717),(59,8855198347840048930948),(60,14161658060),(64,136347495694389),(65,140202094755926),(66,1135030266031120540),(69,5903647235698736742416),(70,51510160980015761200673883918822588432),(71,123159664599136),(72,36573843402999164714557457),(76,1491011),(77,8855405529916656091188),(78,1044962119425335471),(79,136349978918965),(81,42373645461717139747662525823989194804),(82,72845344589573134576918664),(83,29319661219441791654371348),(84,9408924934172778307636),(86,140204712902818),(88,389300641935232441916208542080267184160785),(89,77380661425339424065208480),(91,136349978919008),(94,4219253760957356236317245979197585),(95,132506654711860),(96,118210989965364),(100,62871116218891140573831220),(101,779206857906569349),(102,111225640025578960065405001),(103,89464311009554755215458329),(108,13909417050859064918063),(109,61146779990770191806619566153929130000),(110,1126002721851416628),(111,373889326887302676429458841608),(112,38387564205356124442247190),(114,932355636938809479),(115,116010960257179),(116,1044931881580167208),(119,1139537163924217958),(123,103912170749980),(124,90170222338100),(126,968361341596360756),(127,9408979024651937054750),(128,10000425012),(129,846774596413726772),(131,103364361756724),(132,9445872484209973780532),(133,10268876852),(134,16107044936),(135,1265568123831263254),(136,10537312308),(137,10000310324),(138,1148544363515273416),(141,4685909891718998056985),(145,1720444882952609847),(152,212945636025492529259076435972),(153,8855153311843909509172),(156,5903674260050381250695),(165,7896030709700805820502),(169,1646755),(170,15503646772),(171,846825948168123464490605592598),(172,1044962122311278799),(173,9445746372424016085151),(176,1148550411634270370),(184,1121496923334975540),(185,689133765310586932),(187,633902378470248612377576964258),(189,139100167503924),(190,8560329705974397984808),(192,4685909874124731392020),(193,2150128559605231334346751075393563),(194,314470926191642825358326612016),(197,138546787024920),(198,1139513522008613011),(199,1520415933333479220500014202137422460340114412885026734132),(200,8855405539813670322329),(201,421967749017621098016838501415330152333316),(202,140204712763444),(204,5131999332532265356726569031352465),(209,29319402748837683754336268),(211,9150242665829321605160),(213,1000363754440829448009365651462),(214,132501352284184),(215,105015642619928),(216,548888),(217,136349643415576),(219,9408924967160140546100),(222,138551887863880),(223,103366374359080),(225,14351864157159685283844),(226,1148554809076801686),(231,255037713018322819097787834388),(240,1153061707440677054),(247,71282427402458384919758670520266203156),(250,337585532473096484893949480218887270768681),(252,9445777897071450554528),(254,10330613570575056158737),(257,4464440867097980248089),(259,594275903398918904926748835892),(264,10957874947021486030896),(265,138554573168781),(266,1139534963693428788),(268,1153060604640288928),(270,67102725648525156399825031),(272,8855337975369738035254),(274,1008928926440472734),(275,732948758678933967724783665156),(276,95119098552372),(279,123156644962356),(280,74962292939476990254055476),(282,11611185204),(283,572017629976780822),(284,11074052148),(285,4685981958109129007126),(289,314470925933356875430741934111),(291,128462463042712374295846959),(292,3800358072195683131399),(293,77380661366775034978402356),(294,262474118076930293647676858374),(301,15385156547615750807578),(302,8560329705974398378119),(304,124807187431476),(305,819750800968704134),(306,11073388584),(307,1035923583082487942),(308,1035927981531652233),(310,90169886793780),(311,38387564200847577012576287),(313,314470925933356879279032705049),(317,1153024871183458464),(321,138555176222816),(329,138548733747252),(330,37480611392548597035008028),(332,21103948867120188807617410311779491865),(334,1139543207748829343),(335,657599221734514775),(337,89464680084040120937947153),(338,1966243),(339,824253300681654324),(340,102266259734690),(344,126457260597391),(345,76775644802426337248542817),(346,111225344837124888237309997),(347,4685909891718528106521),(348,67103020796430335752716433),(349,29319661219451688064376857),(350,515044717463179285298995593348),(352,100616186806324),(353,62644372528673860516952405680494739481),(354,4464580457792821952520),(355,515044718533180521813973803150),(356,138555109081141),(357,111225344837137533896089641),(358,13577884560991651110985),(360,210015244132399),(361,13208337187765825708079),(363,11946467380),(364,7637807818416556556438),(366,38387859393790403114426393),(367,8597218684474540343433),(371,9372026984761090752713),(387,62644230539395197696144454300842852377),(391,132503634845858),(392,596749969941091719748711989381),(397,42540468473834888141138846391588749364),(398,12282388532),(399,12550823988),(400,12013690932),(404,1130507421997170850),(407,103915862663220),(409,103366039732276),(410,103366039601204),(411,97867541938228),(412,846774597487591476),(413,103365100077108),(419,2292093043198753985496359578574870),(427,1720444882952626235),(428,549698878387692532640177594510),(429,206716306792489),(430,56995680911503358138243223752578506804),(431,1139528366891671624),(433,1153061708313092311),(434,9408956492909435781240),(435,16712081633),(436,1121528809239339165),(441,1711436585461194781),(442,9408924963310440538269),(443,12685107252),(444,103915527094429),(445,140203907670151),(447,1139514621251829812),(448,12684992564),(449,1085491216127352884),(450,138555175993397),(451,15101255881),(453,127005875388591),(454,103915459944500),(456,1860034479557697561),(457,1720444884026351671),(461,1720444882952609823),(464,4686031507602916499503),(465,105015642783906),(466,314470925711982422001839218705),(467,140200551743650),(468,7933045821429597331606),(474,1017926228412620852),(475,1148522920622260386),(477,9297834622371274080308),(478,1153061705090981983),(480,118210788663431),(482,1080974422159073332),(484,104465886683271),(485,9445881522746920943823),(486,1148555359906676897),(490,100616321048628),(497,76775645027646455489872070),(499,14648255077280829923332),(500,887298196832829572),(501,896305396087570564),(502,950348591616016516),(503,124804368744580),(506,178125984538628),(510,9372026980363044241609),(511,1585336894332592157),(513,1017926228882333748),(516,3579060206902842753046),(522,8080642276071874658451),(524,12282208308),(530,8523364151436311257238),(532,138554572144693),(533,963883583378350214),(540,1040455223410835663),(544,16711024712),(555,15053020595190753755202),(557,923326993851793540),(558,1144037465621446861),(559,84121834528820),(560,932334193106534532),(562,684616420914790424),(563,986377388634980484),(564,140200014921878),(565,119860593524899),(567,10330316308810393894920),(569,15827792847988184350732),(572,472945991415284149890908749956),(575,138555176222792),(578,140204712583341),(580,9445881515601102069975),(581,4361238031037259339522879969820697),(582,15237582624165011775561),(583,77380661294713593589498018),(592,1080982120351064196),(597,38387564205347329960124424),(601,633901773896662832674883518516),(602,77380144821912175702892706),(607,81922609283096),(611,1148550411634589886),(616,8855337961076086874140),(630,1153060609002537147),(632,138554572218480),(636,10330568511489306730504),(637,1144046262788145343),(639,84628017354219986402648089),(643,1085494518420717773),(647,136903559970902),(648,1891581668591591450),(650,7896026206651404198021),(651,9298127371192272715900),(653,14429659269),(655,105015642701876),(657,118208171548808),(669,436899197473046560),(671,13154541620),(672,12987210473002788118559),(678,4888600521324470866560491344502919),(680,144295676237479092629783422816950273032236),(682,4361238033757600764634021211930649),(683,9150598493085333971064),(689,138551887462453),(696,1117024662406365289),(697,846758102799622196),(701,12617996332615759814681),(703,1139543209627893920),(709,46528091514915948631836379312331939865),(714,100616455241780),(722,21103644608692608973194863281422131204),(723,7933036810931808010375),(724,2292184663154700393794776561139737),(725,42207532665729141430889152901534498948),(727,1062977070576648398),(735,9298240003512342618217),(738,77380661420846272885686447),(746,572010482681241625),(749,4464580493530640916505),(750,1153061706769506511),(753,9408924972110023606472),(759,1134989028707237940),(762,1148555360108077278),(766,36573843150775042707718161),(767,61147003104704681136526135748672733228),(772,14094442976435948740702),(775,111225787599515054718165033),(776,539068416266718458408634578121970246172713),(777,1639378441399271468),(780,8855157815443536887940),(783,132506655056079),(786,1153045214095073425),(787,1135039063399170220),(790,279808000370424893023302664236),(794,1720444883556900943),(796,13503584176538181550126),(810,1144046262788145326),(813,138552827101237),(814,111225344864155832655675433),(815,1860056472676524126),(818,10330505473189151449105),(821,117658012811350),(822,140200551743609),(823,8892375605649576943782),(825,968377283910877236),(829,77380661380299578292846751),(831,77078319244881443110068263),(835,7748727289405614060789395989651518),(842,1148542163887808564),(849,136354543026296),(858,103365100068916),(859,257506036793998641153001570321),(862,127558852305022),(864,128107198849172),(865,69521167673658756234920070),(867,257506036793989633953746829320),(875,1049454174515920948),(876,314470925970277389024216006687),(877,9482774996051469942962),(879,16980148387),(885,11946795060),(888,17114800369),(889,17114800353),(895,1540300897656692758),(896,240188780329932554224498057238),(898,421988520639291050457201501006548221460502),(899,1117015317161820280),(904,1751936540138848260),(905,1148536113151058067),(906,252565762797351157964002607108),(907,1787965337157812228),(908,11007139892),(909,1751958533056086060),(910,1823994134176776196),(911,1842008532686258180),(912,1013420427345698868),(913,71939646596776410226475208),(914,31435871731111196889497625),(915,8191210140077483237518),(916,3547445),(917,8215069157966257656968425051930630),(918,1769972931565568044),(919,89464347903039054343864345),(920,77378263042332079800164502),(922,127008492937417),(923,9187564020682030579764),(926,2892057),(928,3514649),(929,3547417),(930,61151141169391593414181528538412556305),(931,3547421),(932,6936768499818081542297),(933,3547423),(935,5172633491494854327295388845072537),(937,62644372528673860516952405679890702344),(940,13023869716791220797448),(941,3481897),(943,3547433),(944,32039854985043497856811012),(945,1261090910469521416),(946,1783483730447679532),(947,14942340130748496445506),(948,1819512527466643500),(949,1842030525603495980),(951,9445881510652964102334),(954,31435650338658765123092488),(955,67294621715684885394545247845221556230),(956,104465886789684),(959,3547447),(960,100617260728470),(961,1153024870982082713),(962,13490085940),(964,38386973864497125079113757),(966,628933990896997336276363714585),(970,3449161),(971,3481929),(972,140204712779959),(975,900800198816596040),(976,14610298737421724516418),(977,1134987379439861884),(978,1143994578694602878),(979,131951194325124),(980,963850593599782998),(981,572010482681241629),(982,2892105),(983,3449175),(985,15200689136018263826505),(987,8560329705973928763527),(989,140203907473567),(994,3514721),(995,140202833731759),(997,139102582915100),(998,9445557213542279782545),(999,3481959),(1001,4685981958108659130390),(1004,633902377990552182424838856854),(1005,15827878434524388581449),(1006,1008886589873487968),(1009,3121521),(1010,15570641059),(1011,3481969),(1012,1148557009375518882),(1014,1035949974515990728),(1015,136903291871380),(1017,77380144848943670346965168),(1018,10939998260),(1022,1040435979809554582),(1023,1148557005482639520),(1025,3416445),(1026,8560329705973458960519),(1028,77379738971042148947386528),(1037,4685981958661636341798),(1038,1117012568181407864),(1039,68177841971287),(1040,29319919442325929816432660),(1042,69521425950599287018160262),(1043,9150409303414520447096),(1048,5608476799325899751448),(1049,131956026753228),(1055,15570346036),(1058,14430027871),(1060,17114833069),(1061,9445881522747994726607),(1067,140203907670214),(1073,10330613552982870097937),(1074,139654956302432),(1076,76473450484232698465853602),(1079,279805582297411222430007156761),(1084,9298194951023394496617),(1089,1585329197751713865),(1090,131406069620886),(1092,72544109484030537740894260),(1094,9482450703888252321928),(1100,14610330271413866733609),(1104,122609976516767),(1107,2029312998639262662664),(1108,16980508878),(1109,1148550411634614491),(1110,69824827285535),(1111,53332152672281),(1113,9408663734191759048854),(1115,4685909887870237401113),(1122,1080994216388567092),(1123,100616321007668),(1126,631425288912419899384035377314),(1127,1139537709519003701),(1129,10921089541962360733732),(1131,139104395600034),(1133,9298239987019668201577),(1134,1153054007369138228),(1135,860257354326458400),(1136,8032780027623381437812186888495159),(1145,140200014692404),(1146,62871669742819338093822097),(1147,140200014823574),(1149,4169401032363879858193),(1150,130302598029444),(1151,118210654445701),(1152,38387453493353840409575455),(1153,140204712779938),(1155,1585336894332592153),(1156,16845930644),(1158,72845455256526777952116878),(1159,172884213875453066930966378404622432133164),(1166,77077913376038260135559344),(1172,12684861492),(1174,138553900974133),(1175,13023730101353877544982),(1176,115461875507252),(1177,76473450484232147501858961),(1180,446499651663900788226638423720145010892808),(1181,99136086640987943144554504),(1183,9408884439714182652111),(1185,1116972980930379896),(1187,102266460979345),(1188,8043748802220925706402),(1189,14647012062339038109700),(1195,103364831682612),(1202,141304223744096),(1208,936859236700323973),(1209,9335020887380594319522),(1215,1148541614467727495),(1221,9445881521099398504638),(1223,140203907670182),(1225,3579028655863706599444),(1226,1148557009375387855),(1227,108202919607636518030991401),(1234,3468379716619109343251),(1235,139104864895004),(1236,9445746393866707402911),(1237,12987016787980630335513),(1238,118210654576692),(1239,1720444882952577055),(1240,28412966809682178847457288),(1241,12986944728737727979552),(1242,12618009843414641926169),(1243,97868145918004),(1244,97866468073524),(1245,3383639),(1246,9297807599670575439881),(1247,103364361871412),(1248,31133308234815862091358230),(1249,3383607),(1250,2547993),(1251,9445588738739671277620),(1252,2287643980713353723924),(1253,1720444883153903647),(1254,1396185707164590121),(1255,124807187562548),(1257,1720444884228038718),(1258,118209782268051),(1259,1265559328744988697),(1260,124805576818740),(1261,3383679),(1263,7896012694752540540980),(1266,981885336094474395),(1267,115458989695109),(1269,1134995625105686558),(1270,105014904504479),(1271,139100503048244),(1273,14429618309),(1274,1116981226327769118),(1275,141303955308668),(1276,29319919505397767626555414),(1277,9335169459981828497433),(1278,38387564200849228897583136),(1279,139100503179316),(1280,81922609283100),(1282,1153061709118365855),(1283,141295700902008),(1284,103915527094324),(1285,1148518522240098454),(1287,130857387614409),(1290,8191322758109539254407),(1291,1153025970023899281),(1294,86321931657268),(1295,102266461036706),(1296,309519165997544756919495245870),(1297,16711753897),(1298,1116976830227611700),(1299,1153060608666992819),(1300,1153010575720194100),(1301,104465886666804),(1302,9445633725250673033232),(1303,1121511768553848884),(1304,7932780077155946315804),(1305,12617670708),(1306,896305396288897076),(1308,7933005284632488460420),(1309,8892375605650314879142),(1310,1153061704151851161),(1312,97867541979188),(1313,16107815069),(1315,1153061707037786271),(1316,968389382095757447),(1318,16980090932),(1320,3383655),(1321,100615582687284),(1322,118210989957172),(1324,227055460081686),(1325,194070111248406),(1326,11342602292),(1327,77077322882031579842117684),(1328,1116972980930379901),(1329,4685909891720205828118),(1330,8264807945942893772852),(1331,1153060604640207001),(1332,227052842434582),(1335,122060220588185),(1336,14899929238),(1337,138548666081304),(1338,5152286701149998147341654684778638),(1339,127558517072036),(1340,1017933926738911410),(1344,129757943185445),(1346,4685981958111276752969),(1347,31435650338658765257310216),(1348,257520848090832965900962103304),(1350,900803498021822473),(1351,9298240004618700030148),(1352,140200013889559),(1353,77075441242078467832651828),(1355,1540300898059345990),(1356,1139538264241840329),(1357,8892344054060349128756),(1358,4464440851152645595156),(1359,1139538264241578036),(1360,77078171409736024206540852),(1361,3514711),(1364,103366039642164),(1365,8707881119672733827124),(1366,1585329197751541792),(1367,9445818464106941382829),(1368,137999716352052),(1369,3514697),(1370,34155733401243940500439048),(1371,1153018272503029917),(1372,623991300413729154540505931863),(1373,34155733401248888772567060),(1374,34155733495824480477560849),(1375,108203546837467972772487209),(1377,99136086609449551411879944),(1378,99136086609449551411879961),(1379,515044718533117470869434802228),(1380,99136086640987943144570948),(1381,855787295038709905),(1384,34156139369260888378179616),(1387,2109568691251538281200733216997384),(1389,154487893917728),(1390,3579028655863706583048),(1391,1139538264241578148),(1392,11437553313091718209561),(1393,3800421132487614603289),(1396,1585320401456832537),(1399,10330424401798990340103),(1400,1148557009375174818),(1404,127558516768901),(1405,10330505466592283009046),(1407,89464680084040121072164881),(1408,138550679355445),(1410,257515709381291294091886379016),(1412,63476640706440619343634452076992585736),(1420,4868332964281059952614886513688712),(1423,138553499181212),(1425,132506990731460),(1426,124258908332187),(1428,279805582297442755326731616278),(1429,139104396042404),(1430,139654889193525),(1432,13614165527149926465544),(1433,14430011540),(1434,140204713033911),(1435,9445818464106941358256),(1438,99136086532888357612363801),(1441,62870046294216368882516103),(1442,99136086640974748803276808),(1443,9408771818932743168154),(1444,1153054010859307153),(1445,1720444884228038750),(1447,3137895),(1448,2040033),(1449,136905372795105),(1456,14430027926),(1457,9150553435095270719608),(1460,1396172513025007638),(1463,1148554259522117752),(1465,2040009),(1471,1720444882482815007),(1478,9445818456958974943392),(1479,1589840493960421398),(1482,2040039),(1486,1139543209158131872),(1495,1153060609606951100),(1496,1044962122310688903),(1499,1044959369370869893),(1501,12987016787982039621649),(1504,9445881521095975510191),(1507,132506654916774),(1511,108202919607636519171989542),(1518,111225861422538290866479152),(1521,9150490359409638965264),(1522,8855121781692070961176),(1525,1148550411634221218),(1529,139100905914530),(1531,8486470657789723353222),(1532,14905446626656480772125),(1534,1080973869852729385),(1540,1116994974048518160),(1542,118209782366367),(1544,14942159953224739758086),(1545,1585336894333083680),(1546,105011816611870),(1554,77380661434360918045065336),(1555,9150589481488032718968),(1556,140204713058492),(1557,1396163716931985415),(1562,88521222373392),(1565,108202919607636518232317959),(1566,1153024870512328767),(1568,9150553421901131186296),(1569,140204713017532),(1581,9298127387684947132540),(1585,9298163434072474353694),(1591,12986944728737324965905),(1592,1335320),(1593,500916415587240220985275169935878724730926),(1600,99135754491495030974652441),(1601,108312969494662),(1606,4464580457792821968916),(1607,257506036793989630105254789128),(1609,8191322758106854899847),(1612,77380550740367529594552350),(1614,1396146123605008409),(1616,9298167939327006572692),(1619,1022593786930862528104986501190),(1626,1153024870982221999),(1627,31435650401713008532815880),(1631,968389382095954055),(1632,122060220711062),(1633,10921224649951181832200),(1634,74961333834901890245099640),(1635,544992736026689568),(1636,1148550411030200482),(1637,257515709381282286892631638024),(1640,123709487833238),(1642,1139547059797999736),(1644,9445818437715709124753),(1647,38385424085766964454301704),(1649,9150670547930928717944),(1651,4685909874125201203225),(1653,9372080983420290474079),(1655,123705326993544),(1657,122408425186410819356295234),(1658,119688342092277903713206338),(1659,38387564200849227957657625),(1665,8855446076609772716231),(1669,2040049),(1670,999917328870326343),(1676,1144031963700273247),(1680,279807698323500492044639010848),(1683,968389382498754719),(1686,1153061706366836926),(1687,1044949476249747589),(1689,7010609527005029589137),(1690,77380661434356521609445582),(1700,2072825),(1701,628946084029563747881694118054),(1706,7674638256168252850309),(1710,4464621025928227135520),(1714,12986944728737324933137),(1715,515044718053547161499015979150),(1725,9445818460806795862192),(1726,2089209),(1727,824256598612541575),(1729,436900846740176918),(1731,9408965504507206557855),(1740,34156213156237183216386080),(1742,1540300897387995167),(1743,87971199090823),(1745,711654512695975969),(1746,139100904914972),(1751,129757943226564),(1753,138553498476640),(1760,84628017435285879810891796),(1762,1148555360644874430),(1763,227054990180374),(1768,4685968447862754230310),(1769,118210789040263),(1770,436899197472735254),(1772,136354475253856),(1775,1860043277261791305),(1776,137454457340082),(1777,1585320400517308441),(1778,66525352976425),(1783,9445881516150320775343),(1785,436896996301987869),(1786,14430052500),(1789,14899929286),(1791,9445881521099398504670),(1798,1144046262788145329),(1799,122060489285767),(1802,122060220809351),(1804,2576128490155799620174094440783916),(1806,8191210140627843072027),(1807,1135039063399170237),(1808,206716307120201),(1810,1153060609606910125),(1815,28412966809682178847457300),(1817,118211594543254),(1819,257515709381291294091886362632),(1823,14094540948),(1824,9445818463007429746864),(1825,999917328669073543),(1826,2039977),(1827,14899929223),(1828,8523395679382683246727),(1829,1139543212446990500),(1830,118211594215559),(1833,7342628397935618048132),(1835,1080990362527146057),(1840,1860056471602651158),(1841,12986944728737324982289),(1843,62569327476838052316414088),(1845,226505905651792),(1853,31133418915280303409061913),(1854,34155991763769906499420168),(1866,1144037465621381278),(1870,139654956302364),(1873,1008926177124515936),(1874,262470492037476332790507159556),(1877,4464607518978239553577),(1881,1153051809486839968),(1892,170435509936150),(1894,88521356574736),(1895,1585336894333050960),(1898,87971199090711),(1900,89464975227449398050234376),(1901,311994441502579288907440308268),(1904,1585320400316342304),(1909,1035941177416278183),(1910,69823804974946434722029711),(1913,9335169516062693638264),(1915,12987079847173117632585),(1916,76170591758966841065111705),(1919,1080990367828746281),(1920,99135754491495030840434713),(1922,1153061709319610556),(1923,13577312605488242360365),(1926,119989097659022580941733892),(1927,1585329197751574560),(1933,14631420101),(1938,8264965591174996852832),(1939,1720444884227702831),(1940,1040432130780577942),(1941,9150409306713055330424),(1942,76775645027646455489609894),(1943,9150296695278269636637),(1949,9150301217023463555192),(1950,9150598490336890331256),(1952,154485075001366),(1954,9408979024652004483192),(1955,9408956492908697215096),(1957,9150337241971252297848),(1958,1139543212043870372),(1965,3800421130838347161622),(1966,9297983259302731743356),(1967,4685981958111478079561),(1974,9445881522747994783951),(1982,963883583378350223),(1983,99135754568056224505733137),(1984,140204712648866),(1986,1153061709319626942),(1987,16979877916),(1989,9445872477061202043025),(1990,1080995317645164711),(1995,6862963503626974257287),(1997,9445881522749135708280),(2006,1148557008704086178),(2013,824256599887757474),(2021,3023159),(2023,1265559328208117785),(2025,1130507972356915350),(2032,1080990367828877417),(2038,139104864895072),(2047,279803768797938268057018507284),(2050,9408965504507206820030),(2054,31133418946813199529615377),(2055,9335137969423416287385),(2057,15503794340),(2058,512564606734553706001419346056),(2059,139103389196452),(2061,572010484828733462),(2062,139104865599608),(2063,8486204919017993150497),(2064,9150485859658302169097),(2066,3800421132487614603286),(2067,170437120548886),(2068,77380144848951916751347888),(2073,10330505459994743455761),(2078,1040455772629491847),(2081,67102725648525156399890567),(2084,9335137969423416238225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2544196 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4de09b81411285 0xa461008a1d1b3d 0x22b418287491139 0xb6e46889a10e1e) (w 0xbdc03680690eb1 0x26642b88acb106a 0x234416d86f9074e 0x1ae42bc895904d6)) (q (w 0x97e12f85ba85b7 0xc4422e8f3b03a9 0x24a403884f7158e 0x1c3c50480b906ee) (w 0x29340fb88d1138e 0x1e441f818e85c3 0xb8426584d70cf2 0x8c451280370272))) (q (q (w 0x20d460489c70e1e 0xddc4f681f70af2 0x360a03cca4d11a2 0x21f40f585431daa) (w 0x24a403881f7144a 0x1e61c080791342 0xcd209cc1f712ad 0x2f041ec418f8d1a)) (q (w 0x8d4118c3a70552 0x85c0c7831f05c3 0xb6c43e42eb8676 0x15cc01382a90522) (w 0xb41758a07046a 0x35f44bb8921045e 0x87c038831f063a 0xcec10b8a5f0d9a)))) (q (q (q (w 0x1be417042919552 0xcec10b818f1332 0x35f4554831f0522 0x8c437782928523) (w 0xc7c19d8217031e 0xcec11a82911552 0xb6e00d80708523 0x18a4203825f0551)) (q (w 0x24044fc82350ae6 0x9847af84b71306 0x97e0968543042e 0x97c130c03712b1) (w 0x227443e892103be 0x5ec18f8d4912ee 0xcec148801905b6 0x5ee02e807113de))) (q (q (w 0xb6c0bd8d491331 0xacc4ba417b80ba 0x2aa43498a2e84bf 0x22744d789208567) (w 0x24645bf889685b7 0x204216dc2db172a 0x150c7af82db0fb6 0x91436c42db80e2)) (q (w 0xb6c159826085c3 0xbae722802c85b7 0x204c3bf8349048a 0x153c4d7839f12de) (w 0x245c44a8b95025a 0x6403882db12ee 0xb6e148833b04be 0x1a5c16d831d1551))))) (q (q (q (q (w 0x41c30c417b82f6 0x41e0bd8201137e 0x367c0bc89df0669 0x41c105807109ee) (w 0xa43d341078272 0x245a09ccd9f02fe 0x21f20bdc895115a 0xb6e490889d0f56)) (q (w 0x80400c817b0d2e 0x1c4148895703ee 0x406a17fc33b063a 0x24844bb889d025a) (w 0xbfc02e80190036 0x7dc0ec833b063a 0x2aa4038829112ae 0x5ec4bd42918566))) (q (q (w 0xc7c554417b80e2 0xa44105870d04f6 0x572083c33b020e 0x9ee03884f70f0a) (w 0x9ee13d87f50705 0x9142de8daf1305 0x1e9a138c27104f2 0x1c840bc827b0f0a)) (q (w 0xb1a13dc20b1b3e 0x13d471f8f1b0992 0x251c4e382e90a42 0x57400880e31412) (w 0xddc494807109ee 0x82c0bc8d9f020e 0xc640e583de81c7 0x5e407181331692)))) (q (q (q (w 0x367c04a40e38416 0x72e1058cef08be 0x72a071c27b01c6 0x2f441941cb84f6) (w 0x72c29085290b12 0x38c1e8870d054a 0x41c1bb83811252 0x117c03b40bd8416)) (q (w 0x2f43868cef14ba 0x38e52e815c80ef 0x13dc10b828102b6 0x7e4504415b8702) (w 0x13dc071415d8fca 0x1fd44f640e380e2 0x57414283df01c6 0x367c0bf817902b6))) (q (q (w 0x1dc105838100e2 0x138203bc107017a 0x2cdc3428d2d00a6 0x28241d380a90c86) (w 0xc3c03b81070702 0x41c1bb815f18e2 0x2f669682248153 0x2f434185910495)) (q (w 0x28241d386431bde 0x41c1c0807109ee 0xc3c51e80a900ee 0x2a63fa810706ee) (w 0x2f60838a4d0525 0x36640ab84090c71 0x1dac2b889590fbe 0x18340588397006e)))))) (q (q (q (q (q (w 0x200c4dd86bb06e6 0x1f243df87bd0e96 0x4b425e82f71776 0x227441a89990a8a) (w 0x25dc4c6892110fa 0x8bc352802d017a 0x28f41ef81d90412 0x1c427b815f0362)) (q (w 0x293402e892906d6 0xe041d386cd00ee 0x1fd450482cf0152 0x37cc44e40b1820e) (w 0x25dc071c92110fa 0x20b20adc0711252 0x368c44a887503ba 0x1a9434b815a82bb))) (q (q (w 0x41c03b8a4d00ba 0x8e479d817882b7 0xf3c18d86a5017a 0xddc50f89470152) (w 0xe043fa83a70162 0x25da054c15b020e 0x1a9434b807980f2 0x1dc0838a4d00ba)) (q (w 0x14c4a740b18152 0x72e16d89a082b7 0x41c49480bd12ee 0x1a9405880a900ee) (w 0x1dc366817a8153 0x25ec37a8dd88163 0x17403b80a90162 0x8ba058c107149a)))) (q (q (q (w 0x2f4071417b80ee 0x2a449480710dea 0x244a071c0b1020e 0x3bfc045895105c2) (w 0x12dc65b408b8cb2 0xfc400c80c70116 0x14fc5208eff012a 0x544ef80570f0a)) (q (w 0x367c0bf81790a2a 0x34641e9822f005a 0x2e5403884f70162 0x2a403b86590e1e) (w 0x560838a4d01c6 0x5412f87090395 0x2a403b81071252 0x17434b80e30162))) (q (q (w 0x25200ac107149a 0x4cc6cf817f08be 0x5408383d3078a 0x2762045c0a90e12) (w 0x25634789310b1e 0x7340ea80e70db5 0x7d44c140b19dda 0x26e44ac8f3b0162)) (q (w 0xb419784f7004e 0x16646c385fa8163 0x9c1da88c51e8e 0x2540588ab11482) (w 0x1741bb892900e2 0x5ec1e983c7149a 0x1be44cc87f51412 0x41c03b801500f2))))) (q (q (q (q (w 0x5ec04580bd0152 0x1dc117808a802b 0x1e405e897680f3 0x1cda00ac077002a) (w 0x4d409c407782e2 0x1a943bc807707a6 0xe043fa83a307aa 0x98203bc015020e)) (q (w 0x2a5a03cc077017a 0xf54550801906ba 0xe2c03b89830816 0xc7408387f51412) (w 0x1c403c80bd002a 0x6605e807712ee 0x4fc3d3817319dd 0x82c3fa8a9b026a))) (q (q (w 0x82c0bc8019002a 0x1aea00ac10b0032 0x2cc6e24019900e 0x2d3c4cb40718dea) (w 0x1de31585c31696 0x32c06a84970189 0x1f41048297061a 0x1f65a8891680f3)) (q (w 0x2e5409e82df0a45 0x279c28b82de8117 0x3934446409589ca 0x2a6272814317ee) (w 0x2a4491826f05d5 0x268c35287091336 0x227c6be8ceb130a 0x25414184e50116)))) (q (q (q (w 0x2565ca8d490d4e 0xb40c8826f1245 0x227c67580951446 0x268c384899b0116) (w 0x13946be86a50d4e 0x2e546a489850506 0x3d7c01b895a8117 0x1a7433587091336)) (q (w 0x268c1418b95130a 0x266a04ac08b1afa 0xdc4ad8f5f0bce 0x35f44d180950d52) (w 0x19ac5ca89850506 0x22e6a4869d0116 0x19aa01bc0371225 0x25629c854314de))) (q (q (w 0x22e00a869b0115 0x1a12054c28d0059 0x18ec2f18beb0922 0x2c62e986f910ae) (w 0x15ac49f86890be9 0x2f60968a688167 0x3160928ec90b69 0x31e2b685671d45)) (q (w 0x3892065c53112e5 0xe8479340e38c3a 0x17042e5898281cf 0x4ce34b818a820f) (w 0x245209acde5124d 0x156423541398036 0xd9c530413f8aa6 0x1e9c72587a30f4e))))))) (q (q (q (q (q (q (w 0x37ea0b8cc8307de 0x100409f8203080e 0x31c42f5802d07e2 0xd9c4a183e902e2) (w 0x4fe1c3879f0f4e 0xa7c46883670f4d 0x4fe1f4813f0f52 0x3e1a0b8cd0b0f4d)) (q (w 0x235409f87dd03d2 0xce209fc3e918e2 0xb454e80eb149a 0x235409f8f4d18e2) (w 0x54c3cf86970d32 0xfa410d81711286 0x4fe1f787a71906 0x30a20a9c7a30dbe))) (q (q (w 0x1e8c3d3815315e2 0x54c46b83d882e7 0x1e8c52687a70e06 0x16ac381810882f3) (w 0x4fc3d3869902f2 0x14ac0a9846708c2 0x1e8c00d87a902e6 0x4240b8881c8213)) (q (w 0x54c22d846108ce 0x5c62fb802c8213 0x11920a9c01102a5 0x57c0124173802a) (w 0x5e6193818c804b 0x52a0bdc56d1c85 0x124c383414b829e 0x31e2ae80c68317)))) (q (q (q (w 0x141a0c6cb950fd9 0x8143e6419188b2 0x77618e8fba8397 0xb2a0fac6011db5) (w 0xc03c41f98b86 0x1e615288888007 0x11e2102c1f306b1 0x24a4064420b85d2)) (q (w 0x86e4948ac68193 0x64a051c1f10145 0xca40c741938446 0xb2111c68d136e) (w 0xc2c01642258612 0x8ae115802c845f 0xb2114c2290059 0xc4c016424b85fa))) (q (q (w 0x98618a802c84bf 0xb2137c5f90059 0x1764016427b8bd6 0xa162f8802c8503) (w 0xb2146c5df0059 0xc5c01642918bca 0xa7e180802c8527 0xb2044c0890059)) (q (w 0x1cc016407f80fe 0x1ee03d802c80e7 0xb2127c24f0059 0x94c016425184a2) (w 0x96612c802c84a7 0xb212bc2570059 0x8cc016422d845a 0x21e043802c8467))))) (q (q (q (q (w 0xb213ec27d0059 0x954016427f84fe 0xa26144802c84ab 0xb2143c2870059) (w 0xa2c016428f851e 0x98e1358262805b 0x17ea133c26b04cd 0x9ac04b428b84d6)) (q (w 0x9ae32c8744812f 0x422159c56f1981 0x179c53042c78d2e 0x166a165c1090f4e) (w 0x1a6c08442cf84ca 0xb1c353894285bf 0x95c2db42cb8596 0x250c5a98ef885c3))) (q (q (w 0x1ae409f87a7058e 0x119c22d83ed0212 0x12d2084c27f042e 0xb8c131413f875a) (w 0x9fe13d82ce842f 0x18ec35e83eb0b65 0xa343d283ef0f4e 0x144430842c78f4e)) (q (w 0x674076871704b6 0xcf404c80f10342 0xa44ea82ca84b7 0x2e5404588528053) (w 0x8bc14f82a885d3 0x25a4205857a845f 0x10042cf429f92b2 0x1443fe42fd8c2e)))) (q (q (q (w 0x14617083a30856 0x256441a90211689 0xbfe205839085c3 0x9642d80250591) (w 0x10e06a804301a1 0xd441ca86910d0d 0x95c52c811706a6 0xa1a06ac9db1376)) (q (w 0x1484419422b8456 0x1edc69782ca8603 0x175c2c682e7092a 0xa0a173c41d141e) (w 0x35fc16543038a6a 0x2be2182c69309d2 0xc26140858d0466 0x6a2185c41f0781))) (q (q (w 0x101c03b41a9803a 0x391c0a685390a12 0x47411b407789ca 0x9bc3534237873e) (w 0xc36203884484df 0xc3e28582b103a9 0x1b02188c4051359 0x1a9c08583d5060a)) (q (w 0x374c165430594a6 0x32fc06043139ca6 0xae01588fe862b 0xcda024c0450091) (w 0x99a18bc32104ca 0x5244ea834f05c6 0x93c15442e3864a 0x22cc1db832306a6)))))) (q (q (q (q (q (w 0x6247cb82ca8637 0x7460e881d5030e 0x23a191c265118d 0x23e045897709ee) (w 0x95c147c28d051d 0xe0508002864f 0x3a8a050c1010595 0x65645f81951206)) (q (w 0x174c30f85250b5d 0x1fca194c6150b1a 0x40a4286432b8922 0x299a197c32b0996) (w 0x93c0ee433184c2 0x17120eec3811412 0x186c782837f08ea 0x340a943458d56))) (q (q (w 0x8a43364153800e 0xaa411480e886a3 0x75a1aac251008e 0x1acc6608197009a) (w 0xecc1ba8a47029a 0x54c44f8c9918c6 0x1a640b9404d8016 0xd76029895a86b3)) (q (w 0xce21b0c1bb0b15 0x326411a868d0702 0x6ee0a981bb0cf6 0x227c64e89c506c1) (w 0x91434c85ef0376 0x6ee1ac89850862 0x6dc20c85651941 0x13940a986990bde)))) (q (q (q (w 0x5820ddc1bb1246 0x19fc64e415382a6 0x5861b087391386 0x227c63183b3098d) (w 0xd64218816086ef 0x6ec0a9892306ee 0x1774342415386ba 0x14c43c41618c82)) (q (w 0xf641a8833a8377 0xd660f48e9c86a3 0x12cc1288049050d 0x44c346831f0596) (w 0x293435a833b0666 0x94c51d404984c2 0x2934365435d851a 0xdf648188a886ef))) (q (q (w 0xb2a1c5c84b1151 0x26004800f0026 0x3e13d82650b3d 0x4e2ad897f1049) (w 0xe3e78d8617001d 0x18ec48e8aaf1199 0x1f1c11183cc8723 0x25fc24d8a351012)) (q (w 0x156c2728dfb0026 0x261457189228447 0x28d471f8300872f 0x1dbc0f088328603) (w 0x946128809283c3 0x221d0c5290011 0x7fc4d48521171a 0xe8629083a0874f))))) (q (q (q (q (w 0x8b42cc43b1971a 0xb344a9422d8c46 0x9540a88594859b 0x23e047895e876b) (w 0x2f3a157c2af0569 0x2ec00442b5847a 0x1c00682ca876f 0x92c54940078022)) (q (w 0xecc0f983d7044a 0x46295885c801b 0xee644f81e310b9 0x240c2448f050011) (w 0x32152c2a50dde 0x7a4787400d9252 0x23e04788508783 0xe4449f84d30011))) (q (q (w 0x1bdc2ad8dff0d12 0x2cc00443919156 0x2ce31d86f906c6 0xf0e42c85cb1099) (w 0x1bb41a283630011 0x2cdc0594345932a 0x98437c863b051a 0x2cd47c688f68167)) (q (w 0xf1631685fe86c7 0x2a62133c2e504cd 0xaa21e3c58d0bae 0x12240ca43cd8d2a) (w 0x1920cac6cd12ca 0xc7c53c4065871a 0x12845008102871b 0x89a081c31d02a2)))) (q (q (q (w 0x7c0e181630e9a 0x3f4c0258266803f 0x58e09d81d50e9e 0x211a0e1c3ad142d) (w 0xdec10b4267802a 0x190c1bf4217931e 0x28521a2cc29068a 0x3f84663437b829a)) (q (w 0x1cc03f87a686ff 0xf462928008879f 0x5fa1e9c531132a 0x19cc16581b50056) (w 0x385418b847b0a6e 0x13944d6810b022a 0x3bac027850c8057 0x4560a382ca809f))) (q (q (w 0x34d20bfc6990265 0x1a5c0b941b58dde 0x88a1eac6cd0d32 0x240a111c0070df6) (w 0x12dc1bf43e5800e 0x6d21bfc3d503c6 0xf2e27286ef0796 0x88c4bc837f113d)) (q (w 0x1ba21bfc6990796 0x1a5c1bf43e98cda 0x21fc25b85da86ff 0xf547f0897907d7) (w 0xdfc00683cb0446 0x13c434b80070d32 0x361e581bd0796 0x3470a86990181)))))))) (q (q (q (q (q (q (q (w 0x1bbc1c5400d89ca 0x63c32383e886ff 0x24a40888a430452 0xe2e34c800d0e32) (w 0xe2c1bf869707d5 0xdfc39a81bd001a 0xdfc1ea8db3001a 0x341bf84f1001a)) (q (w 0x37ec21c83008717 0xc0600384e512fe 0x3784190817d058d 0x24fc2cd8f1b0d62) (w 0x16f418482650b1a 0x3434c83010716 0xa1a006c4e50d9a 0x1b840398641009e))) (q (q (w 0x83c089868d0596 0x28cc1a887190666 0x33241c0822911ba 0xac27282610df2) (w 0x1a6400683d300a6 0xe041ec402b800e 0x98437c8cc90766 0x1c34c800d0056)) (q (w 0x13e3bb872a8057 0x163405f82530799 0xac34c8007131e 0x582015c00d09ca) (w 0x1b84359822f04f6 0xe1c27280130c82 0xe42009c0070dee 0xac0098007051a)))) (q (q (q (w 0xf940da400d801a 0xce40178d548027 0x6240e38239128e 0x51c051803f1486) (w 0x21fc07b8a31029a 0x20dc0ec81e90a1a 0x2b0c13582c3080e 0x139434e899b096e)) (q (w 0x1fec3af806b0ba2 0x1fdc3f387f91566 0x2b444f83b306b6 0x1c00686cd02e6) (w 0x1be402681528057 0x1fec3a183610056 0x5cc056895b06b6 0x1c34c800d0d9a))) (q (q (w 0xc7416b84a08057 0xac49183bb036e 0x1c34c86cd015a 0xac70a80c08057) (w 0xae34b869909ca 0x1a641e9837f0329 0x474237402f8056 0xac0178db2807f)) (q (w 0xbe34d887e8057 0x2ccc1f882030265 0x1a6451a852b080e 0xac2728dfb12fe) (w 0xe1c0de8007001a 0xdf2006c02b0a56 0x14c4004402b800e 0x136006856b0aca))))) (q (q (q (q (w 0xee46ae838f1335 0x14e4026897900ba 0x1594004856f0ab6 0x1a5c34c800d0ad6) (w 0x13940858e3e80bb 0x24298817e8147 0x2b6006856b0aca 0x7a40f1853310c1)) (q (w 0x1fe43e285810012 0x15ac29c80ad0d3e 0x1744006856f0aca 0x1a6405140ad80ba) (w 0x342b585650012 0x342ad80ad10a2 0x47447989168267 0x15bc44a816d022e))) (q (q (w 0x1a7c3fd874300d6 0x2b402e85d10266 0x17634c800d0ab6 0x1740ed853310e9) (w 0x156c05688950266 0x15ac2b280090ade 0x14c442e405d801a 0x17402681bc815b)) (q (w 0x107423a844a809b 0x9ec6bd405d87ee 0x28e42d382ca8267 0x38fc29f8111010a) (w 0x13452a853107ee 0x242ad84e50d32 0x1c006856b0aca 0x1363818330801b)))) (q (q (q (w 0x7c405283b701a5 0x2960448293010b 0x34e00381f70539 0xf5a0a9c24f17e5) (w 0xbcc32e41618402 0x3c1c1e241738c66 0x12e4052883482ff 0x276c31a40a5894e)) (q (w 0x12a42a385850f7a 0x6460c8881c8313 0x41c0cac02712b1 0x6de1408598836b) (w 0xb8a0c8c61f0321 0xb2005cb950016 0xb2c04e8233176e 0xa042c6825d1e5a))) (q (q (w 0xcac286402d84ae 0x7cc1d783dc813b 0xb412b89d4837b 0x71e16a824c805b) (w 0x139472483090595 0xb2c8218cc083e3 0xecc38981f31882 0x1e5c49c42298ade)) (q (w 0x2e458c422f8eb6 0x27b40bc90150552 0x1634184822d0596 0x8ce003825f0502) (w 0x1d0c1c9866501b5 0x1fac40887d105a6 0x2ab40f78d990f92 0x12dc07981e90c56)))))) (q (q (q (q (q (w 0x4e2b58012849b 0x25044c6824d12b1 0x260c00989a1004e 0x75a009c999036a) (w 0x15b428689e50562 0x22740a783ab181a 0x24844ac84b719ee 0x21c4b841d79306)) (q (w 0x38cc2828b630316 0xac4d081d71292 0x22a429880131242 0x21f44cc84e50a4a) (w 0x4e4bb885b000e 0x264c44e81170751 0x7a44ac84b70302 0xe945f1408781e6))) (q (q (w 0x14e40c58453113a 0x21c39a82911a4e 0x2482043c42309ca 0x22a44d08087005a) (w 0x25dc009899906fe 0x4e164885b10fa 0x4a016c1470a19 0x17461340138a6a)) (q (w 0xb2202ec7350522 0x4cc47a40138026 0x12e441a8cd917e6 0x7a41308993094e) (w 0x3cc0c0889d0e06 0x21e003895910fa 0x2fe40fd8e1d0349 0x91c332872b106a)))) (q (q (q (w 0x1f243e187430e8e 0x9240798941131a 0x33640fd81988267 0x4cc2c384b9106a) (w 0x1df40c0889d0e06 0x7a44c681ef1022 0x4ce00380f31282 0x4ca0ccc56d2039)) (q (w 0x21f404381170232 0x27480e408792b2 0x27b44e4861d022e 0x9840cc8087072a) (w 0x60444e870303d2 0x1c272887d01e6 0x466720901c810f 0x1c0c130827b0c2a))) (q (q (w 0x4074613809c8267 0x272430e81170a62 0x1394381839513da 0x34bc662409d800e) (w 0x5c429280cb19c6 0x60444e80870a62 0x21e003887d01e6 0x268457889951849)) (q (w 0xb240038703010e 0xd4c0a983d8810f 0x1c0a783ab0197 0x32e00380ca829f) (w 0xe8c30e832f2039 0x139438182610196 0x1b244994153800e 0x8aa0b8c007203a))))) (q (q (q (q (w 0x5c41ec83a30696 0x9840a98b6300fe 0x53c10780070e06 0x1c5ce82610e06) (w 0x260c04389210592 0x1fe009885b12ee 0x1a1417780b909c1 0x94c31f866f166e)) (q (w 0x45c4534087851a 0x108c337850d047a 0x14c480e9021184e 0x2740438bf319b2) (w 0x53c490828d09ca 0x7a400382610e06 0x21f402e80f312ee 0x176009807f10b6))) (q (q (w 0xa2410780730051 0x98412b8327173a 0x2482014c007051a 0x17444e80290302) (w 0x216c43e80f312ee 0x4c03f80b31342 0x22009c5350592 0x2b72014c5330a4e)) (q (w 0x256441a90210972 0x4e00982c880bb 0xb22039c09f10f9 0x2aec4ac407f87a6) (w 0x21f40f480f3004e 0x2664009897710b6 0x7ec14e4087813e 0x26844cf8907113a)))) (q (q (q (w 0x1d0c03f869b0f92 0x256402e806b02de 0x25dc0f480870026 0x9c003885b01e6) (w 0x1a8a009c09f10fa 0x1c154405d8c4a 0x21e00389ec80ff 0x282204ec007156d)) (q (w 0x1c1bc409f800e 0x2e60038bf28167 0x11820a7c007128d 0x1c6644153800e) (w 0x6060038b9c82e3 0x123a0ccc0070ffd 0x1c69941a5800e 0x83e0038a3483af))) (q (q (w 0x2a4a115c0070745 0x1c54d4249800e 0x93e0038f8a849b 0x3eb212ec0070fd1) (w 0x1c7c0428d800e 0xa4e0038af08523 0x403a154c00710d1 0x1c82442c3800e)) (q (w 0xb4e0038f28858f 0x147a0e5c0070395 0x1c46b42d5800e 0x816003820485c7) (w 0x19ea177c0070afd 0x1c1b44301800e 0xcbe0038a28864f 0xa72198c0070705))))))) (q (q (q (q (q (q (w 0x1c064429d800e 0x86e003821a8193 0xa9a199c0070e61 0x1c16042a7800e) (w 0x2c600380b08583 0x8c2038c00700e1 0x1c0bb4231800e 0x74600381d082ef)) (q (w 0x14209fc007027d 0x1c04d4051800e 0xd2e00383748137 0x122189c0070625) (w 0x1c0ee4049800e 0xc6e003831a83bb 0xd121a8c00706a9 0x14ac0094007800e))) (q (q (w 0x2cc432e40138592 0xd162e7862b048a 0xd4e2728e331151 0x1e2209ec013027a) (w 0x12dc09e889d0a92 0x4f64cc897712b2 0x4f4490814306a5 0x3f2c0b9413d8026)) (q (w 0xac4d04143939a 0xb2443e813d0057 0x97c143413d804e 0x1d603a813c86ab) (w 0x2214285818b0d05 0xb8c30a81370656 0x1494298881d0a36 0xb2400980750e06)))) (q (q (q (w 0x2e4019820a8027 0xbbc1f08175050e 0x98410480890432 0x1d604383da8067) (w 0x4de03482f70689 0x4e16485350025 0x36643e18629045d 0x8261c98768827b)) (q (w 0x2740f9822500e9 0x82e1c980da80eb 0x7e417982411661 0x904168827683f3) (w 0x8be5ca892c8433 0x21da120c2eb0025 0x5341a942d18a6a 0x2b14186857c85df))) (q (q (w 0x1cfc3a187970f92 0x1eb42be430d896e 0x29c42038539158a 0x222a1a9c4b716c2) (w 0xb7c0a3889716d2 0x1e6c29c877f1c8e 0x12841f88f01196e 0x5ac07589f309ea)) (q (w 0x122c0f18353022e 0x12dc0358b95061a 0x1d8c1a942df89ca 0xb7a186c06b061a) (w 0x35242148b951dfe 0xb7c6a48a7285bf 0x4a120c0130482 0x90612085631a92))))) (q (q (q (q (w 0x4c1208d490709 0x54c0a08e328483 0x4c04582408283 0x54c5b9801282a7) (w 0xa2413480e882a7 0x54c2f380128483 0x4c0a987090d42 0xbb410e842a8027)) (q (w 0x1c8c1f184fb0caa 0xad4653415382b2 0x566205862b14a2 0x16d414b864b00a1) (w 0x163414082571e5a 0x260c7af897680a3 0x4c4b488cf0a56 0x26844cc899f032a))) (q (q (w 0xe7411f8346832b 0x65210ec2f3024a 0x93c44e41958d36 0x26ec27f89b51242) (w 0x1f243de90210e86 0x7a425b8aad150e 0x6d443e89770816 0x233c29a852b1306)) (q (w 0x26644b4899f140e 0x4c4ac81950d9a 0x25a20cac69b10b6 0x6520dac013004a) (w 0x16340db4195804e 0x4c7178968836f 0x26843dd8cd4847f 0x3cc0f4823f0a86)))) (q (q (q (w 0x14d44bb887d0a4a 0x216c00989690a56 0x260c20582c9032a 0x8fe4ac801312d2) (w 0x93e0fe873d1ac9 0x32a11fc1b5047d 0x65416482610e06 0x49449083ab022e)) (q (w 0x4c4b4885b047e 0x3364154901c8197 0x129c25c8615106a 0x21f407981e91c6e) (w 0xeac0ca87030a6a 0x102c11f81251242 0x216c035801312d2 0x25644c180cb0b92))) (q (q (w 0x14c04081b50592 0x14c0ca40cb832a 0x1d9c21b81aa832b 0x3b8420489f91baa) (w 0x16c205898d1282 0x47c07984ff02ce 0x22742a2885b03c6 0x1cc00989690196)) (q (w 0x1d0c3e787bd1cf6 0xa7c3da87b11376 0x22742a2885b1306 0x4c4ac89690196) (w 0x6540098969004a 0x298c4d040258102 0x256425b801312d2 0x92c05c83da80b7)))))) (q (q (q (q (q (w 0x1bbc51e81f70766 0x14e42a280fe80e7 0x260a065c01312d2 0x1bbc0658b291f36) (w 0x4c4b4899f00b6 0x5e43d3405b92b2 0x2b7c129825900fe 0xa04184858d0b72)) (q (w 0x3cec13e817481ff 0xa0418480ff0b72 0x254779416783ee 0x16c4cc40958a72) (w 0x2684039889c80b7 0x1eca0bcc5430a8a 0x5e4009896914b2 0x25a44d08025133e))) (q (q (w 0x6564ac89990026 0x269a0d5c82702e9 0x21f20dac89d03be 0x8fe29a80731e5e) (w 0x16e407d82590211 0xc2414080ff02ce 0x267c11f819481f7 0x12747be40ff804a)) (q (w 0x3fc02d410994ea 0x25a473087b281ff 0x59e4cc89590026 0x281c1d9828d07b5) (w 0x40944c181671342 0x4c4b48959133e 0x3fe07f805b03b2 0x302429a81eb10f9)))) (q (q (q (w 0xb4c14d838907ae 0xeac4d08f5f1306 0x3fc49081990276 0x4c4cf802512d2) (w 0x16c0ec89591332 0x9c4cf805b036a 0x18542e9811880b7 0x25a44e0898305c6)) (q (w 0x398a07fc9590026 0xb1c44e883514b6 0x256407f89210586 0x4c4b48543004a) (w 0xa4c09f40ff80a6 0x14c06581568277 0x24845b4877d1546 0x268412e89830276))) (q (q (w 0x16c381813301fe 0xb6a02dc013133e 0x2ca065c1f70402 0x1d604e80750496) (w 0x1b202dc69b00b5 0x1a417b81eb027a 0x2482036c5cf096e 0x260c0b1840b1eb6)) (q (w 0x276012801312d2 0x20d4059c3190385 0x26ec49087bd1cc6 0x9420581571eb6) (w 0x4c4b4854512b2 0x121418d40ff8df2 0x1cc44e812d1242 0x2e209dc99f022e))))) (q (q (q (q (w 0x4f61ed83df0496 0x7540e6851d0b5d 0x2e436282ed0c96 0x127c0ea40b98b1a) (w 0x2e41eb8e0d0946 0x21c08480fb027a 0x7dc2c68281045a 0x260c096889d0173)) (q (w 0x4ec4cc89a11ebe 0x15e408b899f12d2 0x3ee4ac8013004a 0x248406a87bd1105) (w 0x26647af898301f6 0x26844cf817912b2 0x4c4b480250276 0x3546ef898281f7))) (q (q (w 0x20d44908e630f7a 0x13444e8033025a 0x268407d870301a6 0x45c4cf81790276) (w 0x25a44ac802500b6 0xce013869b0026 0x13627a83f1196d 0x1bbc4248f450fb1)) (q (w 0x5d419f88d281a7 0x64c19680eb0daa 0x1d7c39489db0246 0x220c3e487bd0efe) (w 0x45c4c685430286 0x4a401989590b9e 0x16c096889d03ee 0x356012801312d2)))) (q (q (q (w 0x7dc06a80d31341 0x944b4812d113a 0x267c4cc805b022e 0x279416c40d58026) (w 0x3ee0fb83ab069e 0x18c07a81a9196d 0x77c1cd87690e3a 0x3ec44e81270256)) (q (w 0x1d1c4ed87e702e6 0x21f43e487bd0f86 0x407429285351106 0x3d7c4c182d30556) (w 0x45c4c689411342 0x26642e784b712d2 0x94009809512b2 0x1e641698362812b))) (q (q (w 0x3544908095090a 0xcc02d8117133e 0xa7416440958d36 0x227401281f701ab) (w 0x4260098969025a 0x49e20585c91511 0x49c4c180e305a5 0x398c3de89db0c12)) (q (w 0x227441a80690972 0x60416182c703b2 0x26842a1899f0e06 0x45c012869b00d3) (w 0x2484009896912b2 0x16c01980950212 0x14e4806898281c7 0x1a34372898b106a))))))))) (q (q (q (q (q (q (q (q (w 0x1be423483ad0166 0x254084892101c6 0x94009896912b2 0x9c019805b022e) (w 0x1c740318b088067 0x48c15787690326 0x1dfc3af89db0fce 0x3bdc3e487bd0f86)) (q (w 0x50c2e784b70a86 0x74202dc12f0252 0x39844b44095810e 0x45c05c40b38026) (w 0x26ec6ce889d0166 0x15e47af89830f7a 0x25644cc8ef7004a 0xb2400989691342))) (q (q (w 0x149c0528ece8167 0x20443e2837110fa 0x32c1eb83950daa 0xdac1308025067a) (w 0x4cc4cf85430066 0x25a44d089590166 0x22414740a58026 0x55c41a823d1306)) (q (w 0x22740968e630692 0x1dfc3d787c5014a 0x1b54409880d1022 0x98406583d7072a) (w 0xdac012833d0166 0x26842a189590066 0x260a052c01312d2 0x25644cc8f5f00a2)))) (q (q (q (w 0x237a028c9691342 0x1c0c0c083d903b2 0x2ce1308543133e 0x20d404480030355) (w 0x20443e28e63020a 0xeac11586d5113a 0x21f41008161072a 0x14413080b306e2)) (q (w 0xdac01280a51242 0x26842a189590066 0x2e3a001c01312d2 0x26344a08ef700b6) (w 0x268400989690066 0x3544cc89590006 0x94456889d03ee 0x14600989691342))) (q (q (w 0xfcc00e81830345 0xf9c03180f5196e 0x149407d889d03be 0x66c52c8117203a) (w 0x5cc1578765052a 0x276c24687e706ae 0x3bdc3de87c31376 0x944c68941133e)) (q (w 0x173c25b85430066 0x4c4b489990006 0x14449089591342 0xf6c0f288de803b) (w 0x1e0c1008835113a 0xdc4387887d0396 0xdac012801d0d72 0x26842a185790066))))) (q (q (q (q (w 0x144490801312d2 0x21f452d8c6e803b 0xb1c08b8201106a 0x25644cf80690302) (w 0x7434d89a10a86 0x9400180511242 0x272001c01312d2 0x3d1c7b680d3022e)) (q (w 0x7601281f70766 0x2b4469082f303e9 0x151409681df1382 0x762e7801d113a) (w 0xe541a481c70381 0x1f243bf874b1f0a 0x27e45948583081a 0x4ec11f8179113a))) (q (q (w 0x1e64490898d00e6 0x12dc00e84b7133e 0x3c144ac80251332 0x121c4b48c430c16) (w 0x14d443e836f06da 0x281c61287991242 0x4c019836b0d9a 0x3fa00ec003133e)) (q (w 0x4cc44e8983025a 0x248400e87bb04ba 0x267c5038c250f32 0xcc1b5801312d2) (w 0x9c34d80030d9a 0x89431340038102 0xa00ec0e90b32 0x2ae44cd40259a92)))) (q (q (q (w 0x196c0018b950d36 0x941c28b2d0026 0x275c27f40278006 0x146009865a8067) (w 0x24b4205803314e5 0xce001808b172a 0xcc0f4808b14e5 0x2c04001802500a2)) (q (w 0x26f456b4033804a 0x1c444f811703f6 0xec29c8545038a 0xeb4205833d128a) (w 0x3cc2e084b70d36 0xec0358e368077 0x12dc20585c101e6 0x29ca01dc22f14e6))) (q (q (w 0x9c214803b03d2 0x9402880330006 0x9401780030116 0x9c0128562804f) (w 0xc0128384804f 0x22c42f4025804e 0xbe045885c804f 0xa019c037108d)) (q (w 0x213a012c02516e6 0x22c42c40378cd6 0x2e5429a89848077 0x143c7af830280a3) (w 0x16c29a895a80b7 0x16c29a89a280b7 0xee4437405b80a2 0xa0c017895b113e)))))) (q (q (q (q (q (w 0x1bd4045853500ea 0x143c012805100b6 0x2202dc0130006 0x16a031c52501ca) (w 0x9202dc00304de 0xcca028c00300a2 0x72c0f9805501be 0x1ac44f8c1513ee)) (q (w 0x12dc205839715c6 0xa0c4ad8e7b1ebe 0x4c28780250a6a 0x22c5ca805b1dfe) (w 0xba009c0510006 0xc01280130a6a 0x266a009c00316e6 0x4e01280130a6a))) (q (q (w 0x4a012c4af150d 0x22c42640138d36 0x1463c68986805f 0x90202ac08b1079) (w 0x14c4ae405b852e 0x1c6193886a80d3 0x1ce08f854f1361 0x2e5403acb5112dd)) (q (w 0x4c68580028103 0x15c0a382328007 0x7c47248ecd102e 0xfc445080911276) (w 0xa042c688610b36 0x220443b84d10baa 0x4e272843110f6 0xcf404c81e903dd)))) (q (q (q (w 0x18c42a386d08113 0x184011893a8117 0x359429c875280c3 0x17441838d5c8123) (w 0x392204ec4b706b6 0x3bc4c240a58a72 0x1fc44ed80e68167 0x32e295896a8173)) (q (w 0x1d843d08f0d0879 0x35672482ca81a7 0x2460f684b90121 0x2492041c08312d9) (w 0x25aa06fc915001a 0x2f1a071c9a3001a 0x9d4101823d080e 0x2cac591821f07e2))) (q (q (w 0x1d7c03585d10c2a 0x242072c35b0ff6 0x19e3fc87c500ce 0x2464af800d12f5) (w 0x1d9a073c1391245 0x3b846098cf31366 0x524192878081df 0x3d629883d081e7)) (q (w 0x29445e783bd1bbd 0x32e065895e81f7 0x38c065800d10c9 0x259c006899c81ff) (w 0x4262b682b8820b 0x258a01ac0351225 0x14ac4a7411f903e 0x49e00d80ca8247))))) (q (q (q (q (w 0x2572094c1bb0b7d 0x21ca095c94d001a 0xa096c881001a 0x7ac07740038d32) (w 0x42c18b8140825f 0x42e001831109ca 0xc1209cc62b1d55 0xc00a413b8006)) (q (w 0x1fc001838c827b 0x187c1ae827f1e36 0x4fe001858d017e 0xc7450582d71eb9) (w 0x174409f41418006 0x4a64ad88db0252 0x11c2f7826d0595 0x98441f828901d2))) (q (q (w 0x50e001826504f6 0x2c7c70a8a491d29 0xc27283870182 0xf0406c817e8293) (w 0x1f140f484b71826 0x18ac3fb87e70ff2 0x3242f7857282af 0x12ec1878837029a)) (q (w 0xaac7838087094e 0x326001855d12b6 0x36c5ee84b10c25 0x1dc43ea81e705f2) (w 0x1da4396871b009e 0x25e44f580b90192 0x30ec1c9889f02ae 0x21742d0862b046e)))) (q (q (q (w 0x21fc0718991128a 0x29443fd87430252 0x1fdc3f387f113b6 0x1c640a4895b1c42) (w 0x266c4b5800d04ca 0x13e001813d0286 0x745198bb10595 0xc24167847d1c3e)) (q (w 0x9942c68281036e 0x7740df40b98006 0x2e44c2804f1246 0x232027c0030286) (w 0x1dfc272899100ce 0x1fc44ed8219048a 0x1ac76c80cf055a 0x2361ad87fb0ebe))) (q (q (w 0x2344bc870d074d 0x19641228ae1113e 0x2361ad87fb0efe 0x251414c802910fd) (w 0xfc4f540c99322 0x1c3429683b110fe 0x261430f80c912f2 0xd6c3fd8743011a)) (q (w 0x14c4ad812900d6 0x4f4071896b10ba 0x173409c408d809e 0x44458f41299336) (w 0xc1c38df507fa 0x35541318d4a8287 0x392410282cb037a 0x3dc2b680bb01fa))))))) (q (q (q (q (q (q (w 0x1c3c44f81d910fe 0x175404e82990192 0x26444a2869d0af2 0x266c19e800d09ca) (w 0x10e41d0409d8006 0x9ac41b809d12f2 0x26142c6814312b6 0x1d7c55987e70252)) (q (w 0x1a7c3fd87f90fee 0x1a74046899b0b9a 0x3427280e310ba 0x13e027813d12d6) (w 0xc7416082d718b5 0xc4b5804f1246 0x13c27b8004809f 0x1ec22840058006))) (q (q (w 0xfec0608285083e 0x1c0c024404f8006 0x213c03dc2650093 0x36a046c0030036) (w 0xe4c7838769025e 0x1fc44ed862b01b2 0x1fdc3f387f90f8a 0xa040be409d896e)) (q (w 0x12fc41d809d10a6 0x214419d8535139e 0xf0c7108011149a 0x6c4132808d10b2) (w 0x2134006885f10aa 0x1400d884f009e 0xc8a008c003027a 0x4442383b5097e)))) (q (q (q (w 0x1400d813d109e 0x13cc19c40118006 0x1ec002408d8006 0x1afc6f0407b8006) (w 0xb2a04ec3210d6a 0xcec448811305de 0x48c52685d50d6a 0x1400d812b00f6)) (q (w 0xc027801104ca 0x1a44526808c80f7 0x185413d8e4b001e 0x236001800f84ca) (w 0x1e204ec0030139 0x16340db809d02fa 0x139413285bd1cae 0x12dc105409d8006))) (q (q (w 0x4c43d862b048e 0xcec03380eb0112 0x15e41668a4d0a6a 0x13c00684e504ca) (w 0x1fc44ed87fb0efe 0x1fdc3f387f91566 0x4e001809d0d3e 0x8dc44a80c71c29)) (q (w 0x25d4272896f0c56 0x44c16589cf202e 0x99452686b50676 0x2ec405440898006) (w 0x224054c28104b2 0x273c19d81130596 0xc1328a4d0d6a 0x1404680130a56))))) (q (q (q (q (w 0xa1a009c01100f6 0xf3c29c81171926 0xb2c6ae8c8d04be 0x3ac08981e91072) (w 0x14d419d812d00ce 0x41407f8a4d0d6a 0x23404e869f0026 0x994002801b00f6)) (q (w 0xc00684e50022 0xc8c16b80a08027 0x1ee001831d076a 0xaf429c8d030a19) (w 0x2d46ae83cf022e 0x208c64682cb03f6 0x3ac089888b03d2 0xb74435901700ce))) (q (q (w 0x1ad429a89cf0676 0x38842958a4d122e 0x244c48f80df0442 0x13c009808d00f6) (w 0x994002801b09ca 0x273a009c0030022 0xd7c1428a77149a 0xc002801304ca)) (q (w 0xc00780048113 0x14d44d58872801f 0x38843fc87c5024e 0x6c044800f12ce) (w 0x3e0098011000a 0x18ac1cf85490309 0x2054429883d097a 0x1734173817b17ca)))) (q (q (q (w 0x214408080f500c6 0x37d41fd80c110b2 0x21340d680ad070e 0x34002813d10be) (w 0x45428640118006 0xc4195856d06f6 0xb8c1bb868901ea 0x56c2ea88910e06)) (q (w 0x14ac30a805300d2 0x4e001800d09ca 0x18c0bd88631031 0xfec06080eb01ea) (w 0x1a60018df50a62 0xfec060858d1009 0x17342e38bfd1302 0x5a2044c0030b7a))) (q (q (w 0x1a4075811d03c6 0x169432f40699bea 0x23619e80990fa6 0x139420288a101a9) (w 0x192c25384a4813b 0x331c211856d0186 0xce418f80f500fe 0x15b426f40a18006)) (q (w 0x15c72481fb1686 0xb1416588fd1052 0x284075811310c6 0x405c04e859d042a) (w 0x17c04689510b1a 0x14d443881e90782 0x1fc42bc84e50d6a 0x29344a987f90f8a)))))) (q (q (q (q (q (w 0x6c09585d51122 0x1a7c3fd874300d2 0x452050c0030112 0x2b62b681091c92) (w 0x17c046895101ea 0x14d443881e90782 0xa8c043882903f6 0x28410f82350472)) (q (w 0x4ac4a985d51122 0x1d0c3af87c500d2 0x1fec3f887f9021a 0x224272801b0d3e) (w 0x17f2034c0030026 0x18c0bd882d02ba 0x304075811101ea 0xe1c6fa853107f6))) (q (q (w 0x1a409180a18006 0x1400880130112 0xc540194011801e 0x4e00184e5109a) (w 0x28448f88fb1045 0x2240758cbf00c6 0x37d429883fb0182 0xce00184e500a6)) (q (w 0x44c165817b01e9 0xd2031c0030202 0x4f400980330cb2 0xd6002800f0022) (w 0x27bc034c1130135 0xcc48980350113 0x1409e80110026 0x2a32008c003001e)))) (q (q (q (w 0x8d413a808719b2 0xffc555883d043e 0x2ebc513883b0d12 0x9143818a4d0a6a) (w 0x10c430a832910a6 0x1fec3af800d10be 0x174434f87f90f8a 0x2afc42940138006)) (q (w 0x1fc4528800d10be 0x174400988590d3e 0x274450802c8067 0x2b2420389cb107a) (w 0x65a016c4e507e2 0x74c0a38035964a 0x76428680870176 0x331c2118539107a))) (q (q (w 0x149407a888307fe 0x1f14006885f09ca 0x20ec25b869f0ff2 0x7342b380348137) (w 0x14d410a809a806b 0x2054019858d005a 0x1a74009885904d6 0x1fec3af800d10be)) (q (w 0x1fe455987f113b6 0x174434f87f70fce 0x29341ec40138006 0x211c0d7870305c6) (w 0x20c2016c0130006 0x4c423802d00d2 0x4f40078011000a 0x14ac42840138006))))) (q (q (q (q (w 0x4e002813d0026 0x33c4be829910ed 0x289c3448aab043e 0x1c0c5268535175e) (w 0x1fec3af8431026a 0xc30a85d10d3e 0x2a7400f8afa805b 0x1d7c3a18431026a)) (q (w 0xc2e8869f0ff6 0xb44c3824506b2 0x1a0c2658822805b 0x8d403f8645196a) (w 0x1a2407a80671556 0x29342768baf144e 0x1854272870305c6 0x14072802d0006))) (q (q (w 0x1744009869f001a 0x232006c00f0022 0x24ec03080cd08e2 0x33c29a887b0c56) (w 0x2acc3af87f100d6 0xb3414c87fb0ff2 0x174434f87f70fce 0xce2016c431026a)) (q (w 0x42411c81170e0a 0xc27280f5015a 0xd605a80348067 0x4045188a010a1a) (w 0xfc410a80870066 0x2b1449d81fb080e 0x14d443d8861102e 0xb4168858d00ce)))) (q (q (q (w 0x13942ea82991b4a 0x1fec3bf813500d6 0x10c416687f91566 0x174434f87f70fce) (w 0x40c160402d8006 0x4c2030c00310d6 0x27bc01e891f05ba 0x1d4407580d7044e)) (q (w 0x17c0778a9d15f6 0x293429a806103d2 0x4d4035801b005a 0x1f143fd875f0e86) (w 0x1f9c21882cd0ff2 0xc2e8869f0fee 0x14d44d5812c805b 0x6c006802d020a))) (q (q (w 0x1a7c3fc87c5000a 0x3c00885d10026 0x289c3448aaa801b 0x87c3818a4d175e) (w 0x1a7c3fd875f019e 0xb600186150ba2 0xb8c52682d507b1 0xb448b803d8e06)) (q (w 0x3429580e512de 0x1400780110026 0x174409c402d8006 0x80c0a38d0c80c3) (w 0x13941f888a1013a 0x45c01a8e4880cf 0x404089816b0596 0xd600184e501d6)))))))) (q (q (q (q (q (q (w 0xd4019842301e9 0x16340338215010e 0x22540fd806112de 0x21d4135803f105a) (w 0x14d42958a4d12ea 0x1dfc03580050d3a 0x2acc3fd875f0e86 0x1a7c3fb87e70ff2)) (q (w 0x3c00885d10026 0x46001802d001a 0xc48b806914c9 0x1400680110a56) (w 0x14ac0484011805a 0x1400d800d0022 0x4614c87ca801b 0x4e00d892b109e))) (q (q (w 0x3c009803d01cd 0x14c002835f023e 0x20c001813d001a 0x1400d800d0cb2) (w 0x252c47088988027 0x3d2016c16d04f2 0x7ec01680571cce 0x8e415180ab1056)) (q (w 0x175c1e38a9f043e 0x234059858d2026 0x21cc0f48f0f00be 0x47c2ea88930a6a) (w 0x1fec3af87431256 0x1fe43e287f113b6 0x4c4b385cd0d3e 0x6c006884f001e)))) (q (q (q (w 0xb6001813d000a 0x12c29c87271a31 0x5a408b85951696 0xa8c16581e91056) (w 0x8e4075810110e6 0x27bc20c82d5043e 0x1d0c0aa80b313fe 0x1fc44ed87fb0ebe)) (q (w 0x4c4b385cd0d3e 0x6c006884f001e 0xc366813d000a 0xb4008835e8027) (w 0x24ac08f801301ce 0x6c006884f001e 0x3d2007c13d000a 0x25b437782911f0a))) (q (q (w 0x34002801b001e 0x1400d800d0196 0x360018048800b 0x107c2f6830b08a1) (w 0x3e00183fb0182 0x21fc07b81110dad 0x1a9c4cd855503d2 0x4f442e84e51a16)) (q (w 0x3c4ad85c90506 0x267c1758b95130a 0xc4a008c003000a 0xbac42d400b8016) (w 0x27ca009c005027a 0x18c44e401b8226 0x260c15289a10486 0x266425b807b1242))))) (q (q (q (q (w 0xcec0278959001a 0xc1328a4d05d6 0x44c0f489430152 0x14d44e7833b10fa) (w 0x440028a4d0d6a 0xc175801304ca 0x4400282eb1fda 0x1434620889c801b)) (q (w 0x1a0c122818b19be 0x1fc65a86451242 0x7a40188aab046a 0x3d443e86890656) (w 0x13b41bb8a271306 0xca417189a10a6a 0x139430a80070e06 0x25dc4ac806b149a))) (q (q (w 0x1e00180390a56 0x1d5c60889db0411 0x1432009c0cf039e 0x1e480b814d184e) (w 0xb600184e50d22 0xb419c80eb1569 0x103c009821f0d6a 0xbd42d4889d080e)) (q (w 0x29341a282450486 0x18ac1458941131a 0x1ac2e784b703f2 0x26644c1853510fa) (w 0x25642958977000e 0x3409e885b0072 0x4e00180050022 0x4a016c0030111)))) (q (q (q (w 0x2484295897713f6 0x4f442d8007005a 0x4e0028011001a 0x30c41a81fb03a5) (w 0x21c03f806d032e 0xc7c10a852501ea 0x405c19c809d184e 0xe44ac8a4d0d6a)) (q (w 0x21f42c6852b12ee 0x109480e40338006 0x139401982391882 0x2944a140338006) (w 0x3ac08081131ffe 0x227427285350066 0x12dc0168921116e 0xe44ac80071332))) (q (q (w 0x27ec001852b12ee 0x216c29589770026 0x14008800d027a 0x4f442d80070056) (w 0x35240068011000a 0x12dc05340078022 0x2664490887d01d6 0x4cc0df85350676)) (q (w 0x293401c895904ca 0x36001852b12ee 0x2aac41080eb0d81 0x1a24345854303d2) (w 0x289c08c89a110fa 0xb8c614853506ee 0xe44ac86150e06 0xc2958977149a)))))) (q (q (q (w 0x4940aa89208023 0x150c7af87011306 0x260a009c003096e 0x5dc7b6892115c6) (w 0x3c1461288491e8e 0x7a40098a071342 0xaec44e853510fa 0x340088999096e)) (q (w 0x25a4526852b12ee 0x216c4cf803912b2 0xc0038005027a 0x12006c2eb000b) (w 0x50444f401188fe 0x143c00883971cf6 0xa0c09e885d000e 0x340028b95130a))) (w 0x266c7af8010801b 0x261400689a31a16 0x142878b950506 0x7800e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,19949194611138482535448580),(1,53),(2,2031740),(3,2064508),(4,14631420108),(5,9187446923244501762089),(7,16711868617),(9,41208644032491820984117443021739655193),(10,1253428),(12,235303877836860),(13,14429495348),(14,623994323909315712177851662376),(15,49183545378065376905500901325257498645),(18,31435650325147966375198728),(19,139654687866904),(20,1687709),(23,136902620020760),(24,129757539770420),(27,117655797940248),(28,136352931708980),(29,136905304703000),(31,10330424396301230874632),(32,129659876868988179732037639),(33,7674638256168252833927),(38,519979550592545124914953789448),(39,14430052392),(40,628943060570866151695617171481),(42,136899801104408),(44,31133308234798268361678855),(45,70126183859674299342553128),(46,9445849982156366028920),(47,10330361346456203501573),(50,801735851965055028),(55,99135717629532080812924953),(56,9187564016283781873692),(57,38386604821502869941461000),(58,136904633532512),(59,532362276675236118899892609065),(60,8855482114748747661364),(62,136901412257846),(64,16710942816),(66,596752993067360545410701729928),(67,12819202207),(69,1720444884227989583),(71,123159664394264),(74,67101729389236637372956804),(75,7379382251952721133609),(76,1491011),(79,12685000756),(81,118211258556468),(88,1148550411634524360),(91,136349978919008),(92,138554573119528),(94,1860034478551121951),(95,132506654711860),(98,767594764003532546839159431193),(103,89464311009554755215458329),(105,3657466509564386250613744959008080756058685444),(110,1126002721851416628),(112,38387564205356124442247190),(116,1044931881580167208),(119,1002837821979234539649605582880),(121,118209782317203),(124,90170222338100),(125,8377269068684285231402574584291366),(126,968361341596360756),(128,10000425012),(131,1117019159009239113),(132,64987400612104734696980625),(133,118211392774184),(134,16107044936),(135,1265568123831263254),(136,10537312308),(137,10000310324),(138,968361341193601156),(141,4685909891718998056985),(155,314470925933356871582451310609),(157,16711606425),(159,132506655055912),(165,824246153117728854),(167,12483698833),(169,345766766337638051012813225885758664212639),(170,15503646772),(172,1022593785491953435013055963209),(184,140203907596460),(196,4685936918815461416992),(198,1121518367436030152),(199,138001326964788),(200,9150670555078358392952),(210,9445881505702342967468),(211,9150242665829321605160),(215,105015642619928),(217,136349643415576),(219,129757875568680),(223,103366374359080),(231,255037713018322819097787834388),(235,855787295776956561),(240,77380661375804778315612350),(254,10330613570575056158737),(259,594275903398918904926748835892),(263,109411407282228),(264,10957874947021486030896),(265,138554573168781),(267,9408924972108479905833),(268,945875655210623438293335089160),(269,7674764372901677375540),(270,314470925342952964936547246105),(273,9408875429215654707252),(275,732948758678933967724783665156),(276,77078171553854511421358200),(280,9445881521095841366188),(282,11611185204),(284,11074052148),(285,4685981958109129007126),(288,70126183859674299409661992),(292,9408623198495705374772),(293,11879702568),(294,1085491217536647220),(295,3579091728798478155793),(296,495228912380657396922425835560),(298,100616522227752),(301,21093618308843306097826110360489117334444537105238887059595270),(303,11879456808),(304,16174686248),(306,11073388584),(307,100059182432280),(309,7464738912279246670979978561396753),(312,49186466465990533247032908791467507720),(313,314470925933356879279032705049),(317,16175145000),(320,15638257704),(323,792724804889280552),(324,1044931881714614312),(325,9150666052579047833641),(339,100616857894964),(344,126457260597391),(345,1148536115768320150),(347,4685909891718528106521),(349,29319661219451688064376857),(350,515044717463179285298995593348),(352,12282150964),(357,9798992004),(359,1044959371517657128),(362,12819292212),(363,11946467380),(365,74960116142604350663884897),(368,6653244428708837631189820144926745),(372,16710942744),(373,2039848),(382,132506722082980),(383,15237474523479363805209),(384,9445881516149850865823),(390,64983932205336275280142356),(391,569519521387264314457717989526),(392,118207768731700),(398,12282388532),(399,12550823988),(400,12013690932),(407,140748159852596),(408,132506251943988),(410,103366039601204),(411,97867541938228),(412,846774597487591476),(418,2576145825246059492003441606467592),(421,1148550410560331933),(424,70124560519169264784408616),(426,747687707828879400),(434,9408956492909435781240),(435,16712081633),(441,1711436585461194781),(457,1720444884026351671),(467,1153054010859249823),(472,1153054010859249824),(484,104465886683271),(506,178125984538628),(513,1017926228882333748),(522,8080642276071874658451),(524,12282208308),(530,8523364151436311257238),(540,1040455223410835663),(544,16711024712),(555,15053020595190753755202),(569,15827792847988184350732),(597,38387564205347329960124424),(636,10330568511489306730504),(648,1891581668591591450),(669,436899197473046560),(672,12987210473002788118559),(678,4888600521324470866560491344502919),(680,144295676237479092629783422816950273032236),(682,4361238033757600764634021211930649),(683,9150598493085333971064),(714,100616455241780),(724,2292184663154700393794776561139737),(775,111225787599515054718165033),(783,132506655056079),(787,1135039063399170220),(794,1720444883556900943),(849,136354543026296),(858,103365100068916),(859,257506036793998641153001570321),(865,69521167673658756234920070),(867,257506036793989633953746829320),(885,11946795060),(888,17114800369),(889,17114800353),(895,1540300897656692758),(896,240188780329932554224498057238),(898,421988520639291050457201501006548221460502),(904,1751936540138848260),(906,252565762797351157964002607108),(908,11007139892),(911,1842008532686258180),(914,31435871731111196889497625),(915,8191210140077483237518),(919,89464347903039054343864345),(928,3514649),(929,3547417),(941,3481897),(943,3547433),(944,32039854985043497856811012),(948,1819512527466643500),(954,31435650338658765123092488),(959,3547447),(960,100617260728470),(970,3449161),(971,3481929),(983,3449175),(989,140203907473567),(994,3514721),(1009,3121521),(1011,3481969),(1015,136903291871380),(1025,3416445),(1037,4685981958661636341798),(1040,29319919442325929816432660),(1055,15570346036),(1110,69824827285535),(1111,53332152672281),(1115,4685909887870237401113),(1123,100616321007668),(1145,140200014692404),(1156,16845930644),(1158,72845455256526777952116878),(1159,172884213875453066930966378404622432133164),(1172,12684861492),(1175,13023730101353877544982),(1185,1116972980930379896),(1189,14647012062339038109700),(1234,3468379716619109343251),(1237,12987016787980630335513),(1240,28412966809682178847457288),(1245,3383639),(1249,3383607),(1257,1720444884228038718),(1261,3383679),(1274,1116981226327769118),(1278,38387564200849228897583136),(1282,1153061709118365855),(1285,1148518522240098454),(1296,309519165997544756919495245870),(1301,104465886666804),(1302,9445633725250673033232),(1315,1153061707037786271),(1324,227055460081686),(1344,129757943185445),(1346,4685981958111276752969),(1351,9298240004618700030148),(1352,140200013889559),(1366,1585329197751541792),(1369,3514697),(1370,34155733401243940500439048),(1374,34155733495824480477560849),(1389,154487893917728),(1390,3579028655863706583048),(1392,11437553313091718209561),(1393,3800421132487614603289),(1396,1585320401456832537),(1399,10330424401798990340103),(1404,127558516768901),(1407,89464680084040121072164881),(1410,257515709381291294091886379016),(1423,138553499181212),(1438,99136086532888357612363801),(1443,9408771818932743168154),(1448,2040033),(1457,9150553435095270719608),(1463,1148554259522117752),(1465,2040009),(1482,2040039),(1496,1044962122310688903),(1540,1116994974048518160),(1544,14942159953224739758086),(1545,1585336894333083680),(1555,9150589481488032718968),(1557,1396163716931985415),(1562,88521222373392),(1566,1153024870512328767),(1568,9150553421901131186296),(1593,500916415587240220985275169935878724730926),(1600,99135754491495030974652441),(1607,257506036793989630105254789128),(1616,9298167939327006572692),(1633,10921224649951181832200),(1637,257515709381282286892631638024),(1640,123709487833238),(1644,9445818437715709124753),(1651,4685909874125201203225),(1658,119688342092277903713206338),(1669,2040049),(1676,1144031963700273247),(1700,2072825),(1706,7674638256168252850309),(1715,515044718053547161499015979150),(1726,2089209),(1760,84628017435285879810891796),(1763,227054990180374),(1768,4685968447862754230310),(1777,1585320400517308441),(1799,122060489285767),(1804,2576128490155799620174094440783916),(1807,1135039063399170237),(1828,8523395679382683246727),(1845,226505905651792),(1853,31133418915280303409061913),(1854,34155991763769906499420168),(1874,262470492037476332790507159556),(1881,1153051809486839968),(1892,170435509936150),(1904,1585320400316342304),(1919,1080990367828746281),(1920,99135754491495030840434713),(1933,14631420101),(1938,8264965591174996852832),(1941,9150409306713055330424),(1950,9150598490336890331256),(1952,154485075001366),(1955,9408956492908697215096),(1957,9150337241971252297848),(1967,4685981958111478079561),(1983,99135754568056224505733137),(2023,1265559328208117785),(2050,9408965504507206820030),(2063,8486204919017993150497),(2064,9150485859658302169097),(2067,170437120548886),(2073,10330505459994743455761),(2078,1040455772629491847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2544196 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x160038d490009 0x1ada003c2730219 0x144c707400d85ee 0xc4407c80090596) (w 0x28c00182650216 0x83412840118006 0x20fc144824101d2 0x9ec130870d0762)) (q (w 0x440278265027e 0x540d940118006 0xae34b8004802b 0x12016c3210829) (w 0x2be200ac003002a 0x1c7a019c0030472 0xcda01ac45701e2 0x1c6201ec3210202))) (q (q (w 0xc00d40498006 0x309c39380928037 0xebc1a882e51882 0x20fc07482db0542) (w 0x12413082410512 0x544bb815f067a 0x9ec17e802b0072 0x12e001813f04ca)) (q (w 0xd94130805b02e1 0xbf409f804b1342 0x99419e899904f6 0x243a025c0030056) (w 0x18d44e986630a7a 0xcf404c862b13fa 0xac439382e0809f 0xecc2b782b3080e)))) (q (q (q (w 0x41c08b811d113a 0x3b24143405392b2 0x5b402b902104be 0xdcc02789a100a6) (w 0x200c4ed87950fce 0x1f043e1877f0e86 0x378c3e487bf0f7a 0x21f4083898303d2)) (q (w 0x196425b80490172 0x1435c89770096 0x25644c68265002a 0x12e001802b0072) (w 0x2664025833d0021 0x1a8a008c02b12d2 0x2272027c9830872 0x14e08b811d19a2))) (q (q (w 0x27d42ae8c41061d 0x15e41ca839f113a 0x2684029823b00b7 0x196405c89830446) (w 0x25a4025801b0022 0xe400a80050d72 0xf2008c0030056 0x3d2c144403d8006)) (q (w 0x9ec130883f01d2 0x12e0018265007a 0xd52029c4bb1995 0x1e440b682e100ae) (w 0x1c9411e8dc70e72 0x256408389830816 0x2ec400e4057824a 0x6dc167807908fa))))) (q (q (q (q (w 0x1435c858d0502 0x760018265007a 0x8f412f81a7050d 0x102c0f38725106a) (w 0x74083898300ae 0x12c01e887d1332 0xe44ac80110092 0xc00a82650056)) (q (w 0x260c30f80288023 0xc64299854c803b 0x2acc1658f7f106a 0x43ae80170042) (w 0x25dc19e8099003e 0x3f42e482450a5a 0xc090887d0a4e 0xab46098e188003))) (q (q (w 0x1f2413b8ee10682 0x1cfc3a189c30eb6 0x6240e7816f0e72 0x914035833d0132) (w 0x243404340178b92 0xa405d84cb0212 0x400b81ed106a 0x22740f9898d022e)) (q (w 0x14b44bb824519ce 0x310404a400190fa 0x2ec265890d1aaa 0xc642998029184e) (w 0x408781fd106a 0x25dc673889d03e6 0x6122887d0a5a 0x4740f1810f02d9)))) (q (q (q (w 0x26841a5889d002f 0x14b44bb806b0002 0x2564008801d10fa 0xac01c801510fa) (w 0x30f46e840018006 0x18ac38782f1186a 0x1b341a288b7026e 0x12dc2e7806b0d72)) (q (w 0x7600182451252 0xce200bc06b002d 0x8a411c8af90d22 0x744d08017113a) (w 0x4400285a10516 0x14b44bb811112b2 0x44cc8039002a 0xc015887d1252))) (q (q (w 0x6e40e48eb2802f 0x310401882130c4e 0x7cc0148533084a 0x1b3445b870f113a) (w 0x5408884e50d72 0x44cc84b7000a 0x14b44bb803912b2 0x260c2c6887d1252)) (q (w 0x76001802b002e 0x4740f18adb02d9 0xa434690048063 0x8a42b782390672) (w 0x2684018889d0766 0x24a400b8983003a 0x25dc0008999096e 0x1ac43e81110a5a)))))) (q (q (q (q (q (w 0x44015803912b2 0x2ba2000c003002a 0x1d743e28ee119ea 0x5bc02f801f1296) (w 0x7a4035833d0132 0x5e00185c9048a 0xab425c877305f5 0x33c13b858701de)) (q (w 0x276c3ad87c90432 0x26439c873f0e86 0x9140f4806b067a 0x5c0b6401d8b92) (w 0x5e0f4806b003a 0x2478d86890805 0x1eec5028301148e 0x7600186f90766))) (q (q (w 0x227408e8f41007d 0x266400b89a1003a 0x54000806b131a 0xac01c8959048a) (w 0x89a00ec0030022 0x84608875f0ea2 0x2b743ba87c9081e 0x7425b8aad1cfa)) (q (w 0xcf404c82450b92 0xe4008895900d6 0x400a81e90056 0x1594374401d8006) (w 0x64431d82170d62 0x83c01682ca803f 0x159c6208e490a1a 0x13942e981910066)))) (q (q (q (w 0x1c52010c0030b1a 0x1d0c4ed8aef0116 0x1f243de80ed01e2 0x173c5568e7d156a) (w 0x26416d80211332 0x444ac806b067a 0x540f480390336 0x25a400e89830002)) (q (w 0x2272010c0030056 0x5b401f81170566 0x39f43e484070e86 0x7c4cc85cf155a) (w 0x744c180211342 0x2564035833d03d2 0x400a80110072 0x76001802b12d2))) (q (q (w 0x1c44057840f0081 0x3b407882270e9a 0x1df43ad874102ca 0x76408e8ae10ef6) (w 0x1741d8889d106a 0xcf404c870d074e 0xc2e4824500d6 0x7c40d8998803f)) (q (w 0x172412285a100b6 0x88c4d0401f92b2 0x4400a85a1003e 0x25dc00d80010072) (w 0xc0158969003a 0x139400e8977009e 0x16e2000c02b12d2 0x7604b8047084e))))) (q (q (q (q (w 0x20d418c84cb0109 0x22b42a1889d049e 0x2c44d0401f824a 0xcc00e801f0043) (w 0x260c2c685d30c7a 0x244ac801115c6 0x427b85330a4e 0xac01c801502be)) (q (w 0x374604401d8006 0x764494868b07ba 0x1c3c127804d072a 0x1b342a1811b0026) (w 0x444092806b0d72 0xaec44e85cf0af2 0x266401c8959096e 0x400a8005003a))) (q (q (w 0x7e001802b0022 0x40f45a3818700f1 0x19419c82490b26 0xecc374868d1212) (w 0x191c7a3892903e6 0xaec44e801f1342 0x2400e8999096e 0x260c2c685330a4e)) (q (w 0x4400a800115c6 0x444015803912b2 0x7601580b70006 0x1a8a00fc1e9056d) (w 0x1ce44e180c50c7a 0x174c00f89770b1a 0x2b8c4c1801d10fa 0x401c89590022)))) (q (q (q (w 0xa6001802b002a 0x20d426e821b19b1 0x1c3409280292066 0x2274043801f12ee) (w 0x7443e80bf115a 0x25640008ae31306 0xac00a80110072 0x7c4bb85290006)) (q (w 0x54000801d10fa 0x3f3c01f401f8056 0x7c0104029873e 0x4571898309ee) (w 0xe44ac8011002a 0x4a00fc0030056 0x79c029401383d2 0x2642a883428043))) (q (q (w 0x2a04363402d867a 0xb415582f50c4e 0x270c4dd8a590dfe 0x5b466587390962) (w 0x1ac255821d024a 0x163454783f10b9e 0x12c423980188063 0x1bfc75240198c1a)) (q (w 0x2644e189bb1856 0x1984780403f867a 0x1d5c3c886bb0e5e 0x68400c803f1002) (w 0x49407680f1033e 0x662e7806b0956 0x1bfc78084b10059 0x270c4dd8a590f2e))))))) (q (q (q (q (q (q (w 0x323c39c873f05ea 0x87409280191b82 0x662e7806b0956 0xafc4a181530085) (w 0x84c70f86270d6a 0xc400c821f0b32 0x2a3c1f88021106a 0x13dc4c686b90066)) (q (w 0x173c57189830b1a 0x155c09289f50d9a 0x1ac014889d0a52 0x2664002801312ee) (w 0x400e887d003e 0x54008803912b2 0x359a00cc0030056 0x53c05a8e190556))) (q (q (w 0x1ad418f89430686 0x26420285930672 0x27d4255898d067a 0x26ec37f89c30032) (w 0x129c10d84b10e72 0x4940358029113a 0x173c3f3826b106a 0x14a439f875b0f2e)) (q (w 0x7c4cc801312ee 0x2564000801d10fa 0xac00a80110072 0xbc46b340218006) (w 0x87c11a86c70063 0x2405d87050672 0x129c203821b0a42 0x2b8c4c18ccb087a)))) (q (q (q (w 0x14a401489f5113a 0x7443e801312ee 0x9ac41a87391386 0x7c4cc85cf0fce) (w 0x5b439f875b0f2e 0x4092801100d6 0xac01c8959002a 0x243c33140338006)) (q (w 0x101c25286290da6 0xcf404c8b050c1e 0x1f9c39c89db0b9e 0xfe035816d0e7e) (w 0x8c01682f5191d 0x10cc3b0850101e2 0x2405d803f0962 0x20d401985211e7a))) (q (q (w 0x1e5c3f386ff04d6 0x1cfc4e189bb0eb6 0xcf404c816d0e72 0x12ac10e8125131a) (w 0x227429485570b9e 0x4c4bb806b0052 0x21f400f8999000a 0xe44ac8001003a)) (q (w 0xc01580150022 0x30ac12d816a805b 0x1e543bf87430fd6 0x4943cd87931566) (w 0xce2e7806b0956 0x183435d87e30cc5 0x684388878707ea 0x31ca01fc0ed01e2))))) (q (q (q (q (w 0x276c3f386ff0726 0x370439c873f1376 0x2ec2528629007e 0x10342908f3d0012) (w 0x26459e8c81080e 0x12ac10e8125067a 0x20d42ab85cf00d6 0x1ebc288403f83ce)) (q (w 0x3c40ce80d30dfe 0xc4138404181da 0xc10f82350b22 0x189c15f80d08063) (w 0x2ec018859d0426 0x843ad85210012 0x12c40208dc10e7e 0x20d4019803f094e))) (q (q (w 0x14a400c802d03ce 0x263419e80990d72 0x12ac57189830b1a 0x27d44bb889d0b9e) (w 0x266403580290026 0x21f40088005003e 0x44ac8125003a 0xc00a802b0072)) (q (w 0x198c36784fc8013 0x2641a183991442 0x1ac255821d067a 0x6609286ff0b9e) (w 0xaf4022902703a9 0x14a42ab8019094e 0x1f9c1358835016a 0x270c4dd875b0f2e)))) (q (q (q (w 0x37044a187390e7e 0x2407581010226 0x2274009897713ea 0x26642e7806b0052) (w 0x21f40088005003e 0x44ac8125003a 0xc01580150072 0x4e4e190268013)) (q (w 0x1bec009852903c1 0x1d0c3e48aad12ee 0x260c035816d0e72 0x4400f899915c6) (w 0xe40008959024a 0xac00489a1002a 0x2dbc44e40018006 0x40f481db12ee))) (q (q (w 0x7443e80091342 0xb2a000c0150056 0x3a4144883f008e 0xb5c0a882ca8013) (w 0x21cc37582a701e6 0x22008c003063a 0x99401e827b04c2 0x92c14340098006)) (q (w 0x99416a809f0792 0x250c0018255037e 0xc74132803d05ae 0xc01580011242) (w 0x1e0416b8b628027 0x248418e89690dd6 0x6600180010056 0x1644d280351041)))))) (q (q (q (q (q (w 0x150c0c4853b004a 0x102c2e4806b03d2 0x22740ec8072803b 0x7e0018331049a) (w 0x1d840118cc30b29 0x1bc6408f2b08da 0x153c3ab8791113a 0x2a1425581590a96)) (q (w 0x744bb801f1332 0x17240358941131a 0x6420580150026 0x5544c1803912b2) (w 0xc7416b841910fa 0xc000802b1242 0x13e417f8738803f 0x26844798f2b113a))) (q (q (w 0x106443e82d7003e 0x2564009806b0032 0x5544c1831d0072 0x5401580011242) (w 0x45436140018006 0xe7c02a801380ee 0x13945ca862b1ba2 0xba4122802f0b92)) (q (w 0x342c01d8d7d004e 0xbac007801b04ce 0x1a7401b80030002 0xbac00040158002) (w 0x7e68580008033 0x257467380131121 0x2d446be8245129e 0x13945ca8951021a)))) (q (q (q (w 0x4443f787188043 0x1552011c00309ca 0x9644d886103d2 0x4c4c4801710f5) (w 0x13946738023004a 0x6c0108b951dfe 0x5e1228001001e 0x37441cf80131129)) (q (w 0x91400b89750c56 0x3c77f801b09ca 0x407a009c001172a 0x26044b785550046) (w 0x3bfc272815f0026 0x3c00d8021172a 0x4e0008b510002 0x3ac6be830d1339))) (q (q (w 0x2c7c0c685131942 0x139435c85790046 0x4007801b0042 0x25ea002c013000a) (w 0x2d4400040179afa 0x6c00280168037 0x6400f80150026 0x8c43540058002)) (q (w 0x247c03e855503d2 0x3c77f80051226 0x540008b9509ca 0x2b72002c019003e) (w 0x24a443981e91822 0xbd40fd83d70ed2 0xd14415840f05e2 0x258c25b81370b52))))) (q (q (q (q (w 0xe641ca894d00d6 0x37441cf8893073a 0xc12285c30c56 0x12ec1088afe801f) (w 0xcbc1ef882b05e2 0x3c4af870b03fe 0x37441ca839f1126 0x2dcc4b6894d0c56)) (q (w 0x259c2e182451afa 0xc0008b9512c2 0x63c18f8230801f 0x1c644948235066a) (w 0xc00086f50222 0x1400789148027 0x26400a801f0032 0x45b9802e800b))) (q (q (w 0x3d7c6be8026801f 0xba400f803b001e 0x2007c001000a 0x2f43de401596e6) (w 0x3451640178a82 0x4c43881e9002e 0x170c00a80510dea 0x2b8c122810d000e)) (q (w 0x4940af8001172a 0x6400f8005001e 0xc7c0eb40078006 0x407c0888929066a) (w 0x2af43808395105e 0x4940af85430236 0x2e5425b82bb112e 0x24bc556400d8006)))) (q (q (q (w 0x344c38013203e 0x1c4c0801512a2 0x57c092801f0032 0x140008b95001e) (w 0x41b3808e800f 0x2b8c1b3896e801b 0x19642208019001a 0x3627b8001172a)) (q (w 0x4007cb51011d 0x3844ae401389ee 0x170c00a894f0de6 0x45718245021a) (w 0x140098125001a 0x1c03a80070032 0x222a003c001172a 0x249473d801d00e2))) (q (q (w 0x196400486f10882 0x2e5448c891b0132 0x1c13380050002 0x35f449240098006) (w 0x247c00a89131ebe 0x2e5448c80050012 0x1c03e8001000e 0x2c17540058002)) (q (w 0xc7416b869d006e 0x2532003c0030002 0x26001831d0016 0x2a006ca2b0595) (w 0x1c02005c003063a 0x45c0a581e91a32 0x10641608d7d0022 0x1c0058967096e)))))))) (q (q (q (q (w 0x6400f80150012 0x4002831d05ae 0x51400640078006 0xc18e83bf1416) (w 0x260473d889a8013 0x5144578890801b 0xb541608a2b0596 0x5418e82d7005e)) (q (w 0x39aa008c0030002 0x69411e80fb0a72 0x1bac013834d0dea 0xec7af84b7035e) (w 0x6477f831d05d2 0x409d8015172a 0x2182009c0030022 0x12dc3e282bb1356))) (q (q (w 0x87c13a800d0eba 0xb2c463823d028a 0xb045158207069a 0x4c035841905aa) (w 0x3bfc00384f70022 0x4ec5ca801f002a 0x64000831d05ae 0x257a003c003000a)) (q (w 0x64005800716a2 0x4002831d05ae 0x2d444ba400d8006 0x2a142a788948023) (w 0xb044a7897b1e4a 0x204006801516a2 0xc7416b801f0022 0xc0008005000e)))) (q (q (w 0x76c29c89b08023 0x102c0358875034a 0x225420c86eb0dea 0x2a443798009129e) (w 0x34040800f0022 0x6400380150016 0x4002831d05ae 0x6)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h44 h58 h59 h64 h92 h96 h106 h108 h110 h114 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s2544196 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3873,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u96 Z815 96),(R u114 (R u106 Z1755 106) 114),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z180,Z3960,Z180,Z180⟩,Z1027,(R u110 (R u101 Z1939 101) 110),Z2908⟩,⟨⟨(R u106 Z495 106),Z4043,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1215,(R (R Z2195 u44 44) u59 59),(R u96 Z3303 96)⟩,⟨⟨Z618,Z4150,Z618,Z618⟩,(R u96 Z1537 96),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3591⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3901,(R u1 Z44 1),(R u1 Z44 1)⟩,Z894,Z1801,(R u114 Z2796 114)⟩,⟨⟨Z285,Z3980,Z285,Z285⟩,(R u85 Z1066 85),(R u101 Z1999 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z520,Z4062,Z520,Z520⟩,(R u121 Z1271 121),(R u110 (R u106 Z2356 106) 110),Z3328⟩,⟨⟨Z683,Z4166,Z683,Z683⟩,Z1573,Z2594,Z3665⟩⟩,⟨⟨⟨Z113,Z3921,Z113,Z113⟩,Z943,(R Z1844 u44 44),Z2840⟩,⟨⟨Z344,Z4003,Z344,Z344⟩,(R u85 Z1107 85),Z2042,(R u110 Z3194 110)⟩,⟨⟨Z547,Z4097,Z547,Z547⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2387,Z3437⟩,⟨Z749,Z1599,Z2653,Z3760⟩⟩,⟨⟨⟨Z156,Z3940,Z156,Z156⟩,Z982,(R u101 Z1894 101),Z2875⟩,⟨⟨(R u65 Z446 65),Z4021,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1159 85),Z2059,(R Z3258 u123 123)⟩,⟨⟨Z566,Z4126,Z566,Z566⟩,(R u85 Z1487 85),Z2417,Z3517⟩,⟨Z782,(R u96 (R Z1658 u92 92) 96),Z2681,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z820 96),Z1770,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z184,Z3964,Z184,Z184⟩,(R Z1037 u92 92),(R u37 Z1959 37),(R u121 Z2939 121)⟩,⟨⟨(R u106 Z500 106),Z4047,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u96 Z1219 96),(R (R Z2220 u108 108) u123 123),(R u96 Z3308 96)⟩,⟨⟨Z647,Z4154,Z647,Z647⟩,(R u96 Z1541 96),(R u110 Z2475 110),Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3906,(R u65 Z64 65),(R u65 Z64 65)⟩,Z920,Z1811,Z2806⟩,⟨⟨(R Z297 u69 69),Z3984,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 (R Z1075 u69 69) 85),Z2016,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z528,Z4080,Z528,Z528⟩,Z1282,(R u110 (R u106 Z2366 106) 110),Z3339⟩,⟨(R Z697 u46 46),(R u96 Z1584 96),(R Z2619 u59 59),Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3926,(R u65 Z118 65),(R u65 Z118 65)⟩,Z956,Z1863,Z2850⟩,⟨⟨Z378,Z4008,Z378,Z378⟩,(R u85 Z1111 85),Z2046,(R u110 Z3204 110)⟩,⟨⟨Z554,Z4101,Z554,Z554⟩,(R (R Z1367 u25 25) u59 59),Z2392,Z3465⟩,⟨Z762,(R u96 Z1640 96),Z2657,Z3764⟩⟩,⟨⟨⟨Z160,Z3944,Z160,Z160⟩,Z988,(R u101 Z1901 101),(R Z2885 u64 64)⟩,⟨⟨Z455,Z4027,Z455,Z455⟩,(R u85 Z1169 85),(R u121 (R u106 Z2100 106) 121),(R Z3263 u123 123)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4130,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1496,Z2424,Z3524⟩,⟨Z790,(R u101 (R u65 Z1692 65) 101),(R u114 Z2685 114),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,Z830,Z1785,Z2769⟩,⟨⟨Z188,Z3969,Z188,Z188⟩,(R Z1041 u92 92),(R u101 Z1985 101),(R u121 Z2943 121)⟩,⟨⟨(R u106 Z504 106),Z4052,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1224,(R (R (R Z2299 u41 41) u46 46) u61 61),Z3317⟩,⟨⟨(R Z665 u69 69),Z4158,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1545,(R u114 Z2580 114),Z3652⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3913,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u114 Z924 114),Z1818,Z2814⟩,⟨⟨Z308,Z3991,Z308,Z308⟩,(R u21 Z1080 21),Z2023,(R u121 Z3143 121)⟩,⟨⟨Z538,Z4086,Z538,Z538⟩,Z1331,(R u110 (R u106 Z2372 106) 110),Z3352⟩,⟨(R u110 Z707 110),(R u96 Z1588 96),Z2639,Z3721⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3931,(R u65 Z129 65),(R u65 Z129 65)⟩,Z968,(R Z1868 u108 108),Z2854⟩,⟨⟨Z403,Z4012,Z403,Z403⟩,(R u21 Z1131 21),Z2050,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z558,Z4107,Z558,Z558⟩,(R (R Z1391 u92 92) u123 123),Z2406,Z3495⟩,⟨Z773,(R u96 Z1647 96),Z2667,Z3791⟩⟩,⟨⟨⟨Z172,Z3949,Z172,Z172⟩,(R Z1010 u28 28),(R u37 Z1911 37),Z2889⟩,⟨⟨Z470,Z4032,Z470,Z470⟩,Z1182,(R u106 Z2152 106),Z3295⟩,⟨⟨Z592,Z4135,Z592,Z592⟩,Z1519,Z2428,Z3546⟩,⟨Z805,Z1712,(R u114 Z2689 114),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3897,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R u65 Z868 65) 85),Z1797,(R u114 Z2792 114)⟩,⟨⟨Z247,Z3976,Z247,Z247⟩,(R u85 Z1061 85),(R u101 Z1995 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z515,Z4058,Z515,Z515⟩,(R u96 Z1228 96),(R u110 (R u101 Z2311 101) 110),Z3322⟩,⟨⟨(R Z670 u69 69),Z4162,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1566,(R (R u114 Z2589 114) u122 122),Z3658⟩⟩,⟨⟨⟨Z88,Z3917,Z88,Z88⟩,(R u114 Z929 114),(R Z1839 u44 44),Z2832⟩,⟨⟨Z334,Z3997,Z334,Z334⟩,(R u85 Z1103 85),Z2029,Z3158⟩,⟨⟨Z543,Z4093,Z543,Z543⟩,(R Z1339 u122 122),Z2382,Z3432⟩,⟨Z718,Z1595,(R Z2645 u123 123),Z3752⟩⟩,⟨⟨⟨Z149,Z3936,Z149,Z149⟩,Z972,(R u101 Z1889 101),Z2859⟩,⟨⟨(R u65 Z434 65),Z4016,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1143 21),Z2054,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z562,Z4111,Z562,Z562⟩,(R (R Z1470 u25 25) u61 61),Z2413,Z3510⟩,⟨Z777,(R u96 (R Z1654 u92 92) 96),(R u114 Z2677 114),Z3817⟩⟩,⟨⟨⟨Z176,Z3956,Z176,Z176⟩,(R Z1015 u28 28),(R u101 Z1935 101),Z2902⟩,⟨⟨Z488,Z4037,Z488,Z488⟩,(R Z1203 u32 32),Z2188,(R u96 Z3299 96)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4139,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R u96 Z1529 96),Z2435,Z3575⟩,⟨Z810,(R u114 Z1750 114),Z2693,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,Z816,(R u114 Z1757 114),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z181,Z3961,Z181,Z181⟩,Z1028,(R u110 (R u101 Z1940 101) 110),Z2909⟩,⟨⟨Z497,Z4044,Z497,Z497⟩,(R u96 Z1216 96),(R (R Z2196 u41 41) u59 59),(R u96 Z3305 96)⟩,⟨⟨Z621,Z4151,Z621,Z621⟩,(R u96 Z1538 96),(R (R Z2459 u46 46) u64 64),Z3602⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3902,(R u1 Z45 1),(R u1 Z45 1)⟩,Z897,Z1808,(R u114 Z2797 114)⟩,⟨⟨Z287,Z3981,Z287,Z287⟩,(R u85 Z1068 85),(R u101 Z2000 101),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z521,Z4063,Z521,Z521⟩,(R u121 Z1274 121),(R u110 Z2358 110),Z3333⟩,⟨⟨(R Z693 u46 46),Z4167,(R Z693 u46 46),(R Z693 u46 46)⟩,(R u96 Z1580 96),(R (R Z2615 u49 49) u59 59),Z3668⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3922,(R u65 Z115 65),(R u65 Z115 65)⟩,Z944,Z1848,Z2841⟩,⟨⟨Z346,Z4004,Z346,Z346⟩,(R u85 Z1108 85),Z2043,(R u110 Z3198 110)⟩,⟨⟨Z548,Z4098,Z548,Z548⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2388,Z3439⟩,⟨Z751,(R u96 Z1634 96),Z2654,Z3761⟩⟩,⟨⟨⟨Z157,Z3941,Z157,Z157⟩,Z983,(R u101 Z1895 101),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z447 65),Z4022,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1166 85),Z2061,(R Z3259 u123 123)⟩,⟨⟨Z567,Z4127,Z567,Z567⟩,(R u85 Z1488 85),Z2418,Z3519⟩,⟨Z784,Z1659,Z2682,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z822 96),Z1773,Z2753⟩,⟨⟨Z185,Z3965,Z185,Z185⟩,Z1038,(R u37 Z1960 37),(R u121 Z2940 121)⟩,⟨⟨(R u106 Z501 106),Z4048,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1221,(R (R Z2221 u108 108) u123 123),(R u96 Z3309 96)⟩,⟨⟨Z648,Z4155,Z648,Z648⟩,(R u96 Z1542 96),(R Z2486 u108 108),Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3908,(R u65 Z65 65),(R u65 Z65 65)⟩,Z921,Z1813,Z2811⟩,⟨⟨(R Z298 u69 69),Z3985,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1076,Z2017,(R u121 Z3132 121)⟩,⟨⟨Z530,Z4083,Z530,Z530⟩,Z1288,(R u110 (R u106 Z2367 106) 110),Z3341⟩,⟨Z698,(R u96 Z1585 96),Z2626,Z3690⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3927,(R u65 Z126 65),(R u65 Z126 65)⟩,Z957,(R Z1865 u108 108),Z2851⟩,⟨⟨Z400,Z4009,Z400,Z400⟩,(R u85 Z1112 85),Z2047,(R Z3206 u122 122)⟩,⟨⟨Z555,Z4102,Z555,Z555⟩,Z1384,Z2394,Z3467⟩,⟨Z769,(R u96 Z1641 96),Z2664,Z3784⟩⟩,⟨⟨⟨Z161,Z3945,Z161,Z161⟩,Z989,(R u101 (R Z1904 u69 69) 101),Z2886⟩,⟨⟨Z459,Z4029,Z459,Z459⟩,(R u85 Z1170 85),(R u121 Z2102 121),Z3291⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4131,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1500,Z2425,Z3525⟩,⟨Z792,(R u101 (R u65 Z1698 65) 101),(R u114 Z2686 114),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R u1 Z836 1) 21),Z1788,(R Z2778 u50 50)⟩,⟨⟨Z189,Z3971,Z189,Z189⟩,(R u21 Z1044 21),(R u101 Z1986 101),(R u121 Z2944 121)⟩,⟨⟨(R u106 Z505 106),Z4053,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u96 Z1225 96),(R u110 (R u101 Z2304 101) 110),Z3318⟩,⟨⟨(R Z666 u69 69),Z4159,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1551,(R u114 Z2583 114),Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3914,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u114 Z925 114),Z1819,Z2815⟩,⟨⟨Z309,Z3992,Z309,Z309⟩,(R u21 Z1083 21),Z2025,(R u121 Z3144 121)⟩,⟨⟨Z539,Z4089,Z539,Z539⟩,(R (R Z1336 u92 92) u122 122),(R u110 (R u106 Z2373 106) 110),Z3399⟩,⟨(R u110 Z710 110),(R u96 Z1589 96),(R Z2641 u123 123),Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3933,(R u65 Z130 65),(R u65 Z130 65)⟩,Z969,(R Z1869 u108 108),Z2855⟩,⟨⟨Z404,Z4013,Z404,Z404⟩,(R u21 Z1133 21),Z2051,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z559,Z4108,Z559,Z559⟩,(R (R Z1392 u92 92) u123 123),Z2409,Z3500⟩,⟨Z774,(R u96 Z1648 96),(R u114 Z2674 114),Z3792⟩⟩,⟨⟨⟨Z173,Z3951,Z173,Z173⟩,(R Z1011 u28 28),(R Z1931 u46 46),Z2896⟩,⟨⟨Z471,Z4033,Z471,Z471⟩,Z1189,(R u110 (R u106 Z2161 106) 110),Z3296⟩,⟨⟨Z596,Z4136,Z596,Z596⟩,Z1520,Z2429,Z3550⟩,⟨(R u96 Z806 96),Z1725,Z2690,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3898,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R u65 Z873 65) 85),Z1798,Z2793⟩,⟨⟨Z261,Z3977,Z261,Z261⟩,(R u85 Z1062 85),(R u101 Z1996 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z516,Z4059,Z516,Z516⟩,Z1231,(R u101 Z2316 101),Z3323⟩,⟨⟨Z671,Z4163,Z671,Z671⟩,Z1569,(R (R u114 Z2591 114) u122 122),Z3660⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3918,(R u1 Z91 1),(R u1 Z91 1)⟩,Z930,(R Z1840 u44 44),Z2837⟩,⟨⟨Z335,Z3998,Z335,Z335⟩,(R u85 Z1104 85),Z2030,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z544,Z4094,Z544,Z544⟩,(R (R Z1340 u92 92) u122 122),Z2383,Z3433⟩,⟨Z724,Z1596,(R Z2646 u123 123),Z3756⟩⟩,⟨⟨⟨Z150,Z3937,Z150,Z150⟩,Z979,(R u101 Z1890 101),Z2862⟩,⟨⟨(R u65 Z437 65),Z4017,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1154,Z2056,Z3240⟩,⟨⟨Z563,Z4112,Z563,Z563⟩,(R u85 Z1475 85),Z2414,Z3512⟩,⟨Z778,(R u96 (R Z1655 u92 92) 96),Z2678,Z3820⟩⟩,⟨⟨⟨Z177,Z3957,Z177,Z177⟩,Z1016,(R u110 (R u101 Z1936 101) 110),Z2903⟩,⟨⟨(R u106 Z489 106),Z4038,(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z1206 u32 32),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u96 Z3300 96)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4140,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R u96 Z1530 96),Z2444,Z3577⟩,⟨(R u96 Z811 96),(R u114 (R u106 Z1752 106) 114),Z2698,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z817 96),(R u114 (R u106 Z1758 106) 114),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z182,Z3962,Z182,Z182⟩,Z1034,(R u101 Z1941 101),Z2910⟩,⟨⟨(R u106 Z498 106),Z4045,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u96 Z1217 96),(R (R Z2217 u108 108) u123 123),(R u96 Z3306 96)⟩,⟨⟨Z622,Z4152,Z622,Z622⟩,(R u96 Z1539 96),(R (R Z2460 u44 44) u64 64),Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3904,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z906 u50 50),Z1809,(R u114 Z2798 114)⟩,⟨⟨Z288,Z3982,Z288,Z288⟩,(R u85 Z1069 85),Z2009,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z522,Z4064,Z522,Z522⟩,(R u121 Z1277 121),(R u110 (R u106 Z2361 106) 110),Z3335⟩,⟨(R Z694 u46 46),(R u96 Z1582 96),(R (R Z2616 u49 49) u59 59),Z3670⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3923,(R u65 Z116 65),(R u65 Z116 65)⟩,Z945,Z1851,Z2842⟩,⟨⟨(R Z352 u69 69),Z4006,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1109 85),Z2044,Z3199⟩,⟨⟨Z550,Z4099,Z550,Z550⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2389,Z3452⟩,⟨Z757,(R u96 Z1635 96),Z2655,Z3762⟩⟩,⟨⟨⟨Z158,Z3942,Z158,Z158⟩,Z984,(R u101 Z1896 101),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z449 65),Z4024,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1167 85),(R u121 (R u106 Z2093 106) 121),(R Z3260 u123 123)⟩,⟨⟨(R Z586 u28 28),Z4128,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u85 Z1490 85),Z2420,Z3521⟩,⟨Z786,(R u37 (R u1 Z1666 1) 37),Z2683,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z823 96),Z1774,Z2767⟩,⟨⟨Z186,Z3967,Z186,Z186⟩,(R Z1039 u92 92),(R u37 Z1971 37),(R u121 Z2941 121)⟩,⟨⟨Z502,Z4049,Z502,Z502⟩,(R u96 Z1222 96),(R Z2222 u123 123),(R u96 Z3310 96)⟩,⟨⟨Z656,Z4156,Z656,Z656⟩,Z1543,(R u121 (R u114 Z2516 114) 121),Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3909,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u114 Z922 114),Z1814,Z2812⟩,⟨⟨Z300,Z3986,Z300,Z300⟩,(R u21 Z1077 21),Z2019,(R u121 Z3137 121)⟩,⟨⟨Z531,Z4084,Z531,Z531⟩,(R (R Z1309 u25 25) u28 28),(R u110 (R u106 Z2368 106) 110),Z3347⟩,⟨(R u110 Z704 110),(R u96 Z1586 96),Z2627,Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3928,(R u65 Z127 65),(R u65 Z127 65)⟩,Z959,(R Z1866 u108 108),Z2852⟩,⟨⟨Z401,Z4010,Z401,Z401⟩,Z1128,Z2048,Z3211⟩,⟨⟨Z556,Z4104,Z556,Z556⟩,(R (R Z1389 u92 92) u123 123),Z2399,Z3488⟩,⟨Z771,(R u96 Z1642 96),Z2665,Z3787⟩⟩,⟨⟨⟨Z163,Z3947,Z163,Z163⟩,Z995,(R u37 Z1906 37),Z2887⟩,⟨⟨Z460,Z4030,Z460,Z460⟩,(R u85 Z1171 85),(R u121 Z2106 121),Z3292⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4132,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1506,Z2426,Z3540⟩,⟨Z795,(R u101 (R u65 Z1703 65) 101),(R u114 Z2687 114),Z3832⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3895,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R u1 Z842 1) 21),Z1791,(R u114 Z2790 114)⟩,⟨⟨Z190,Z3972,Z190,Z190⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z506,Z4055,Z506,Z506⟩,(R u96 Z1226 96),(R u110 (R u101 Z2307 101) 110),Z3319⟩,⟨⟨(R Z668 u69 69),Z4160,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1553,(R u114 Z2586 114),Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3915,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u114 Z927 114),Z1825,Z2823⟩,⟨⟨Z331,Z3993,Z331,Z331⟩,(R u21 Z1085 21),Z2026,(R u121 Z3150 121)⟩,⟨⟨Z541,Z4090,Z541,Z541⟩,(R (R Z1337 u92 92) u122 122),(R u110 (R u106 Z2374 106) 110),Z3417⟩,⟨(R u110 Z713 110),Z1591,(R Z2642 u123 123),Z3724⟩⟩,⟨⟨⟨Z139,Z3934,Z139,Z139⟩,Z970,(R Z1870 u108 108),Z2856⟩,⟨⟨Z405,Z4014,Z405,Z405⟩,(R u21 Z1141 21),Z2052,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z560,Z4109,Z560,Z560⟩,(R Z1393 u123 123),Z2411,Z3505⟩,⟨Z775,(R u96 Z1652 96),(R u114 Z2675 114),Z3810⟩⟩,⟨⟨⟨Z174,Z3952,Z174,Z174⟩,(R Z1013 u28 28),(R u110 (R u101 Z1933 101) 110),Z2899⟩,⟨⟨Z476,Z4034,Z476,Z476⟩,Z1195,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u96 Z3297 96)⟩,⟨⟨(R Z612 u92 92),Z4137,(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z1524 u32 32),Z2430,Z3570⟩,⟨Z808,(R (R Z1737 u42 42) u50 50),Z2691,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3899,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 (R u65 Z875 65) 85),Z1799,Z2794⟩,⟨⟨Z262,Z3978,Z262,Z262⟩,(R u85 Z1064 85),(R u101 Z1997 101),Z3052⟩,⟨⟨Z518,Z4060,Z518,Z518⟩,(R u121 Z1265 121),(R u101 Z2317 101),Z3325⟩,⟨⟨Z672,Z4164,Z672,Z672⟩,Z1571,(R (R u114 Z2592 114) u122 122),Z3661⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3919,(R u1 Z102 1),(R u1 Z102 1)⟩,Z936,(R Z1842 u44 44),Z2838⟩,⟨⟨Z336,Z3999,Z336,Z336⟩,(R u85 Z1105 85),Z2031,(R u110 Z3187 110)⟩,⟨⟨Z545,Z4095,Z545,Z545⟩,Z1341,Z2385,Z3434⟩,⟨Z730,Z1597,Z2647,Z3758⟩⟩,⟨⟨⟨Z151,Z3938,Z151,Z151⟩,Z980,(R u101 Z1891 101),Z2865⟩,⟨⟨(R u65 Z440 65),Z4018,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1156 85),Z2057,Z3241⟩,⟨⟨Z564,Z4113,Z564,Z564⟩,(R u85 Z1481 85),Z2415,Z3514⟩,⟨Z779,(R u96 Z1656 96),Z2679,Z3823⟩⟩,⟨⟨⟨Z178,Z3958,Z178,Z178⟩,Z1018,(R u101 Z1937 101),Z2906⟩,⟨⟨Z491,Z4040,Z491,Z491⟩,(R u96 Z1213 96),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3301⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4148,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1532,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3578⟩,⟨Z812,(R u106 Z1753 106),Z2700,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u96 Z819 96),Z1765,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z183,Z3963,Z183,Z183⟩,(R Z1036 u92 92),Z1958,Z2911⟩,⟨⟨Z499,Z4046,Z499,Z499⟩,Z1218,(R (R Z2219 u108 108) u123 123),Z3307⟩,⟨⟨Z645,Z4153,Z645,Z645⟩,(R u96 Z1540 96),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3905,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z908 u50 50),Z1810,Z2803⟩,⟨⟨(R Z296 u69 69),Z3983,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1073 85),Z2011,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z525,Z4079,Z525,Z525⟩,(R u121 Z1280 121),(R u110 (R u106 Z2362 106) 110),Z3337⟩,⟨(R Z695 u46 46),(R u96 Z1583 96),(R (R Z2618 u49 49) u59 59),Z3677⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3924,(R u65 Z117 65),(R u65 Z117 65)⟩,Z954,Z1854,Z2849⟩,⟨⟨Z353,Z4007,Z353,Z353⟩,(R u85 Z1110 85),Z2045,(R u110 Z3200 110)⟩,⟨⟨Z551,Z4100,Z551,Z551⟩,(R (R Z1366 u28 28) u59 59),Z2390,Z3458⟩,⟨Z761,(R u96 Z1636 96),Z2656,Z3763⟩⟩,⟨⟨⟨Z159,Z3943,Z159,Z159⟩,Z985,(R u101 Z1898 101),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z450 65),Z4025,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1168 85),(R u121 (R u106 Z2096 106) 121),(R Z3262 u123 123)⟩,⟨⟨(R Z587 u44 44),Z4129,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u85 Z1493 85),Z2421,Z3522⟩,⟨Z788,(R u37 (R u1 Z1672 1) 37),(R u114 Z2684 114),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,Z825,Z1775,Z2768⟩,⟨⟨Z187,Z3968,Z187,Z187⟩,(R Z1040 u92 92),Z1983,(R u121 Z2942 121)⟩,⟨⟨(R u106 Z503 106),Z4051,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u96 Z1223 96),Z2276,Z3311⟩,⟨⟨Z657,Z4157,Z657,Z657⟩,Z1544,(R u114 Z2577 114),Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3911,(R u65 Z67 65),(R u65 Z67 65)⟩,Z923,Z1817,Z2813⟩,⟨⟨Z305,Z3990,Z305,Z305⟩,(R u21 Z1078 21),Z2022,(R u121 Z3138 121)⟩,⟨⟨Z532,Z4085,Z532,Z532⟩,Z1319,(R u110 Z2369 110),Z3351⟩,⟨(R u110 Z706 110),(R u96 Z1587 96),Z2630,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3930,(R u65 Z128 65),(R u65 Z128 65)⟩,Z967,Z1867,Z2853⟩,⟨⟨Z402,Z4011,Z402,Z402⟩,Z1129,Z2049,Z3231⟩,⟨⟨Z557,Z4105,Z557,Z557⟩,(R (R Z1390 u92 92) u123 123),Z2401,Z3491⟩,⟨Z772,(R u96 Z1646 96),Z2666,Z3789⟩⟩,⟨⟨⟨Z164,Z3948,Z164,Z164⟩,Z999,(R u37 Z1908 37),Z2888⟩,⟨⟨Z462,Z4031,Z462,Z462⟩,Z1180,(R u110 (R u106 Z2150 106) 110),(R u96 Z3294 96)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4134,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1517,Z2427,Z3545⟩,⟨Z804,(R u101 (R u65 Z1704 65) 101),(R u114 Z2688 114),Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,Z3896,Z35,Z35⟩,(R u85 (R u65 Z862 65) 85),Z1796,(R u114 Z2791 114)⟩,⟨⟨Z191,Z3974,Z191,Z191⟩,(R u85 Z1060 85),(R u101 Z1988 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,Z1227,(R u110 (R u101 Z2310 101) 110),Z3321⟩,⟨⟨(R Z669 u69 69),Z4161,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1565,(R (R u114 Z2588 114) u122 122),Z3656⟩⟩,⟨⟨⟨Z87,Z3916,Z87,Z87⟩,(R u114 Z928 114),Z1837,Z2824⟩,⟨⟨Z332,Z3994,Z332,Z332⟩,(R u21 Z1086 21),Z2028,Z3155⟩,⟨⟨Z542,Z4092,Z542,Z542⟩,(R (R Z1338 u92 92) u122 122),(R u110 Z2379 110),Z3427⟩,⟨(R u110 Z715 110),Z1592,(R Z2644 u123 123),Z3737⟩⟩,⟨⟨⟨Z141,Z3935,Z141,Z141⟩,Z971,(R u37 (R Z1888 u5 5) 37),Z2858⟩,⟨⟨(R u1 Z408 1),Z4015,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1142 21),Z2053,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z561,Z4110,Z561,Z561⟩,(R u21 Z1449 21),Z2412,Z3508⟩,⟨Z776,(R u96 (R Z1653 u92 92) 96),(R u114 Z2676 114),Z3816⟩⟩,⟨⟨⟨Z175,Z3954,Z175,Z175⟩,(R Z1014 u28 28),(R u101 Z1934 101),Z2901⟩,⟨⟨(R Z484 u42 42),Z4036,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1201,Z2170,Z3298⟩,⟨⟨(R Z613 u108 108),Z4138,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u96 Z1527 96),Z2432,Z3572⟩,⟨(R u96 Z809 96),(R u106 Z1749 106),Z2692,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3900,(R u1 Z43 1),(R u1 Z43 1)⟩,Z883,Z1800,Z2795⟩,⟨⟨Z284,Z3979,Z284,Z284⟩,(R u85 Z1065 85),(R u101 Z1998 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z519,Z4061,Z519,Z519⟩,(R u121 Z1268 121),(R u101 Z2322 101),Z3327⟩,⟨⟨Z682,Z4165,Z682,Z682⟩,Z1572,(R (R u114 Z2593 114) u122 122),Z3663⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3920,(R u1 Z103 1),(R u1 Z103 1)⟩,Z941,(R Z1843 u44 44),Z2839⟩,⟨⟨Z343,Z4000,Z343,Z343⟩,(R u85 Z1106 85),Z2033,Z3193⟩,⟨⟨Z546,Z4096,Z546,Z546⟩,Z1358,Z2386,Z3436⟩,⟨Z747,Z1598,Z2652,Z3759⟩⟩,⟨⟨⟨Z155,Z3939,Z155,Z155⟩,Z981,(R u101 Z1892 101),Z2869⟩,⟨⟨(R u65 Z443 65),Z4020,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1157 85),Z2058,Z3252⟩,⟨⟨Z565,Z4124,Z565,Z565⟩,(R u85 Z1482 85),Z2416,Z3515⟩,⟨Z781,(R u96 (R Z1657 u92 92) 96),Z2680,Z3825⟩⟩,⟨⟨⟨Z179,Z3959,Z179,Z179⟩,Z1019,(R u101 Z1938 101),Z2907⟩,⟨⟨(R u106 Z492 106),Z4041,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1214,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3302⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4149,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1533,(R (R Z2457 u44 44) u46 46),Z3579⟩,⟨(R u96 Z813 96),(R u114 Z1754 114),(R u37 (R u21 Z2710 21) 37),Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
