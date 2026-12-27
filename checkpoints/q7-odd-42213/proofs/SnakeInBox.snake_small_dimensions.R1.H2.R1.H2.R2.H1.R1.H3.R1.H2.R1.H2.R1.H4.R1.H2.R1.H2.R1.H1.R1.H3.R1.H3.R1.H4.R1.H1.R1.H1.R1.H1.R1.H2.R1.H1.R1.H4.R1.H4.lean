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
private def s2539998 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 131952670539816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940888539839889416) (lf 53331750395921) (lf 1720444884026638398)) (node (node (lf 6198790635083801870468) (lf 15033262176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879653521) (lf 53332690034775) (lf 3162411)) (node (lf 87421443301523) (lf 1564735) (lf 66528037642343) (lf 3252619)) (node (lf 1318945) (lf 44535120453641) (lf 140203907735759) (lf 13087506460))) (node (node (node (lf 9463472261) (lf 139650057355316) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 123709085556881) (lf 141304224751857)) (node (node (lf 113811198828687) (lf 16912449643) (lf 113811198828687) (lf 113811198828687)) (lf 170428463505446) (lf 140202833862871) (lf 3547567)) (node (lf 7896026202252887867526) (lf 140200551768223) (lf 132506789404841) (lf 3441023)) (node (lf 123705863954585) (lf 1044949476249747592) (lf 62129722499121) (lf 10603749406))) (node (node (node (lf 9597689991) (lf 15033172035) (lf 9597689991) (lf 9597689991)) (lf 15906218149) (lf 14094467220) (lf 3293443)) (node (lf 1220629) (lf 2039989) (lf 193520556818512) (lf 3490125)) (node (lf 87421711769747) (lf 1613893) (lf 893035) (lf 123154966773776)) (node (lf 1351717) (lf 14027432133) (lf 2056419) (lf 12215148598))) (node (node (node (lf 40133852274697) (lf 126457259802696) (lf 40133852274697) (lf 40133852274697)) (lf 16040452263) (lf 1794203) (lf 3424537)) (node (lf 10537312389) (lf 33539064504349) (lf 129757540286628) (lf 3539297)) (node (lf 10537361549) (lf 98531217821735768159698950) (lf 132507057627309) (lf 117657945423896)) (node (lf 56628540153895) (lf 16040730831) (lf 16980598971) (lf 16107462768)))) (node (node (node (node (lf 1597573) (lf 100067638165556) (lf 1597573) (lf 1597573)) (lf 11879653543) (lf 62128917192721) (lf 1153061709118554302)) (node (node (lf 86321394720901) (lf 138553498501216) (lf 86321394720901) (lf 86321394720901)) (lf 12550840499) (lf 69825498701911) (lf 3178801)) (node (lf 118208171548823) (lf 69823216672799) (lf 66527500754985) (lf 3449251)) (node (lf 18144022437905) (lf 12101532526851584983048) (lf 140203773452463) (lf 126454307012636))) (node (node (node (lf 10000375941) (lf 117659958689846) (lf 10000375941) (lf 10000375941)) (lf 1053944579064430754) (lf 132506252353681) (lf 17249050849)) (node (node (lf 7674638247921714299016) (lf 136355548954736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282388647) (lf 140202833862815) (lf 3342663)) (node (lf 13745439023113) (lf 2105535) (lf 16712081641) (lf 83572547584016)) (node (lf 123705863938201) (lf 1679555) (lf 13577312604388730732592) (lf 123155906297886))) (node (node (node (lf 13355835527) (lf 1925187) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488437388) (lf 188022327394326) (lf 3482023)) (node (lf 29139004497941) (lf 2039977) (lf 193520556703776) (lf 3424599)) (node (lf 837756402579759250) (lf 1646789) (lf 1925347) (lf 138548129792016)) (node (lf 10773132750418740527108) (lf 1679557) (lf 1859763) (lf 13422362659))) (node (node (node (lf 79791760605864921497911300) (lf 136352864600136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 16980386011) (lf 3391773)) (node (lf 1237015) (lf 16980091067) (lf 1612349146718330918) (lf 3506535)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 9298240007368015970476) (lf 15771828248)) (node (lf 127005338443943) (lf 13893165199) (lf 9372081034554964132026) (lf 16912769148)))) (node (node (node (node (lf 1335443) (lf 117659824472116) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 114912858284177) (lf 141304359002361)) (node (node (lf 1171471) (lf 131956831289446) (lf 1171471) (lf 1171471)) (lf 6863008549520194945170) (lf 69825364451415) (lf 3473717)) (node (lf 100615985488019) (lf 17114325175) (lf 62129453998121) (lf 3187075)) (node (lf 53328528777241) (lf 110514274869385) (lf 9372026984762366017710) (lf 136349911810076))) (node (node (node (lf 13221666949) (lf 131953610063926) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 1761491) (lf 17248952545)) (node (node (lf 1543675923) (lf 139654620758136) (lf 1543675923) (lf 1543675923)) (lf 16711606453) (lf 140202699579599) (lf 3457353)) (node (lf 1261021641035644936) (lf 1153025970829394080) (lf 16712016041) (lf 10939924496)) (node (lf 15100813457) (lf 1794255) (lf 132507057660081) (lf 136350046027806))) (node (node (node (lf 7305658333200028598407) (lf 16643981379) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3154436111) (lf 122060220809366) (lf 3490055)) (node (lf 99516071190675) (lf 4228341787) (lf 15638225061) (lf 3440987)) (node (lf 1286173) (lf 1613957) (lf 68727060930605) (lf 10200834072)) (node (lf 12148121765) (lf 15906480269) (lf 991285) (lf 15033172003))) (node (node (node (lf 110512261111943) (lf 126458199326806) (lf 110512261111943) (lf 110512261111943)) (lf 11215841098488869093392) (lf 2072801) (lf 3227941)) (node (lf 47830836387863) (lf 12685058205) (lf 128108608413863) (lf 3285391)) (node (lf 87421577519247) (lf 118211393151111) (lf 69826572574799) (lf 139648178307096)) (node (lf 127005338427527) (lf 8781650092566125265038) (lf 17249050861) (lf 100066832859176)))) (node (node (node (node (lf 1409359877) (lf 15772057652) (lf 1409359877) (lf 1409359877)) (lf 1417379) (lf 123709085556937) (lf 141304358969569)) (node (node (lf 113810124972175) (lf 16107044971) (lf 113810124972175) (lf 113810124972175)) (lf 12148056213) (lf 123710025195735) (lf 3473719)) (node (lf 118208171532423) (lf 140200551866551) (lf 15638257865) (lf 3416479)) (node (lf 88521357631633) (lf 1044949476249747652) (lf 1974385) (lf 10940039198))) (node (node (node (lf 2617319431) (lf 13422362691) (lf 2617319431) (lf 2617319431)) (lf 11879686285) (lf 14430134419) (lf 3195139)) (node (lf 10403111059) (lf 16711606441) (lf 9371954918371161194702) (lf 3195211)) (node (lf 720660063086346376) (lf 1614019) (lf 132506789159081) (lf 9664225296)) (node (lf 1351843) (lf 1053962173398220994) (lf 8892402629997261095088) (lf 11275624488))) (node (node (node (lf 22541666164741) (lf 17046683715) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 1794139) (lf 3277077)) (node (lf 12147925139) (lf 12550824091) (lf 15906414757) (lf 3440993)) (node (lf 10478020867438799962132) (lf 47833655336967) (lf 16175177933) (lf 100065759117336)) (node (lf 1368103) (lf 5302181903) (lf 17249018089) (lf 1925155))) (node (node (node (lf 110512261111941) (lf 136353804124246) (lf 110512261111941) (lf 110512261111941)) (lf 132503030849681) (lf 1679517) (lf 3424553)) (node (lf 47832446984211) (lf 16980091037) (lf 1044962122311188646) (lf 3457393)) (node (lf 8191210140627843104918) (lf 8486430125394151096454) (lf 110621361574202983892762670) (lf 92369446043676)) (node (lf 1384489) (lf 62128917192783) (lf 69826438225983) (lf 117659019165736))))) (node (node (node (node (node (lf 1106053) (lf 136350717116456) (lf 1106053) (lf 1106053)) (lf 10920940892388331929608) (lf 62128917192777) (lf 1720444884026638398)) (node (node (lf 7379454317793297612932) (lf 15772418144) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16174686377) (lf 69825498701915) (lf 3244331)) (node (lf 100615582834835) (lf 34638576148511) (lf 62129454243913) (lf 3375481)) (node (lf 18144022470681) (lf 57729796874249) (lf 140203907735727) (lf 109961632350236))) (node (node (node (lf 10000343173) (lf 12214362166) (lf 10000343173) (lf 10000343173)) (lf 1925295) (lf 132505178579089) (lf 141304224751841)) (node (node (lf 82209907429036952849072136) (lf 16913358972) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 170428463505430) (lf 123710025162911) (lf 3178821)) (node (lf 7896026205551422750854) (lf 1564861) (lf 136904835915977) (lf 3473791)) (node (lf 10805829777) (lf 1044949476249731208) (lf 13577312605488510992464) (lf 13087522846))) (node (node (node (lf 10134560903) (lf 15033983072) (lf 10134560903) (lf 10134560903)) (lf 12684992653) (lf 1761367) (lf 3326211)) (node (lf 15944596496403) (lf 16711590057) (lf 193520556818464) (lf 3359055)) (node (lf 102815008792731) (lf 1459208065340948484) (lf 909419) (lf 15771762704)) (node (lf 29140078370853) (lf 1712333) (lf 2056403) (lf 1597475))) (node (node (node (lf 40134926016521) (lf 13422649416) (lf 40134926016521) (lf 40134926016521)) (lf 16040583343) (lf 16846151899) (lf 3473689)) (node (lf 12147990677) (lf 33538661785629) (lf 129757942939812) (lf 3359079)) (node (lf 12684861595) (lf 118211393167559) (lf 16980484301) (lf 123155503644696)) (node (lf 56628540203047) (lf 14027448463) (lf 17114816731) (lf 16643981347)))) (node (node (node (node (lf 1204359) (lf 12080144436) (lf 1204359) (lf 1204359)) (lf 97318121808009) (lf 101553310987325458780586000) (lf 1153061709118423230)) (node (node (lf 95118293082253) (lf 139653010145376) (lf 95118293082253) (lf 95118293082253)) (lf 12148170899) (lf 53332690001951) (lf 3309873)) (node (lf 100615582834823) (lf 12819325087) (lf 57731273269289) (lf 3473785)) (node (lf 53328528793625) (lf 12101532530700077023240) (lf 131407143362735) (lf 10469859356))) (node (node (node (lf 11074117765) (lf 123157516910646) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 8855446076609906966728) (lf 141303956250849)) (node (node (lf 7674638256168252850316) (lf 138554572243056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282290327) (lf 140202699612375) (lf 3375433)) (node (lf 10330320810210796666888) (lf 1548465) (lf 16175145161) (lf 85771570872336)) (node (lf 10805813393) (lf 1794253) (lf 132507192107217) (lf 126454441230366))) (node (node (node (lf 11208417415) (lf 1597547) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 1540282755446259734) (lf 3514795)) (node (lf 29138736029701) (lf 2039961) (lf 17248821457) (lf 3473751)) (node (lf 981871590655615122) (lf 13490495621) (lf 2056427) (lf 139647641436176)) (node (lf 11611218085) (lf 15906480325) (lf 1728691) (lf 13423108168))) (node (node (node (lf 84122371432583) (lf 138551887888456) (lf 84122371432583) (lf 84122371432583)) (lf 62125695688745) (lf 2072795) (lf 3522845)) (node (lf 30238247673875) (lf 103916399665309) (lf 1612345848116068390) (lf 3539303)) (node (lf 1302559) (lf 118210990497927) (lf 1957999) (lf 131951596797976)) (node (lf 127005875314855) (lf 16040845519) (lf 2072701) (lf 17046683683)))) (node (node (node (node (lf 1597587) (lf 123157382692916) (lf 1597587) (lf 1597587)) (lf 385069) (lf 132506252353743) (lf 141304359002353)) (node (node (lf 17043571204103) (lf 136354877866086) (lf 17043571204103) (lf 17043571204103)) (lf 1482805) (lf 69825364418639) (lf 3359031)) (node (lf 118208171532435) (lf 12819226783) (lf 66527500509225) (lf 3219847)) (node (lf 53328528777233) (lf 114912455614601) (lf 8855513644349823500462) (lf 138548935098396))) (node (node (node (lf 13221798021) (lf 136351656640566) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 1794259) (lf 9482770506747171700960)) (node (node (lf 10134659219) (lf 139654889193596) (lf 10134659219) (lf 10134659219)) (lf 1499305) (lf 122609976598687) (lf 3490121)) (node (lf 1261025489527685128) (lf 1597507) (lf 15638012073) (lf 92368640737296)) (node (lf 1335331) (lf 1925327) (lf 141303419314353) (lf 138549069316126))) (node (node (node (lf 1122313) (lf 16644595832) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 118211594469526) (lf 3178761)) (node (lf 10268876947) (lf 1414164371881811994) (lf 15235326117) (lf 3211615)) (node (lf 18143888236565) (lf 1630279) (lf 62129722466349) (lf 10939990040)) (node (lf 11611185285) (lf 1695823) (lf 1024053) (lf 15033720928))) (node (node (node (lf 84122371432581) (lf 14362173526) (lf 84122371432581) (lf 84122371432581)) (lf 11216124826914795126800) (lf 1843357) (lf 3309861)) (node (lf 30238247673863) (lf 16980091061) (lf 127008828350631) (lf 3375473)) (node (lf 105014032031895) (lf 127007486173319) (lf 69826572574767) (lf 86871887822876)) (node (lf 127005875298439) (lf 1712209) (lf 16980484285) (lf 11274838056)))) (node (node (node (node (lf 2483200005) (lf 131953475846196) (lf 2483200005) (lf 2483200005)) (lf 1532077) (lf 132505178579145) (lf 17249067257)) (node (node (lf 113811198713999) (lf 16108052592) (lf 113811198713999) (lf 113811198713999)) (lf 846776247694688404) (lf 140202833862875) (lf 3506487)) (node (lf 118209782210711) (lf 140200551866527) (lf 15638257833) (lf 3506557)) (node (lf 10805829789) (lf 936859236700815496) (lf 62129856946257) (lf 92369580261406))) (node (node (node (lf 2617434119) (lf 13423370312) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 1728709) (lf 3227907)) (node (lf 12013723795) (lf 16711606425) (lf 8265145767599913156766) (lf 3244363)) (node (lf 1269787) (lf 1630403) (lf 136904835670185) (lf 13087408144)) (node (lf 1368227) (lf 7315529805) (lf 9445818464107209818288) (lf 12080021539))) (node (node (node (lf 40133852209157) (lf 17047249022) (lf 40133852209157) (lf 40133852209157)) (lf 12819243183) (lf 190221820583962) (lf 3277079)) (node (lf 10537345173) (lf 16845856923) (lf 129757943185604) (lf 3473761)) (node (lf 10478020867438799912972) (lf 56629748359175) (lf 16175177901) (lf 10201096216)) (node (lf 30239724216359) (lf 100949364644900102929432590) (lf 17181909224) (lf 1335403))) (node (node (node (lf 110511187435657) (lf 138552827412566) (lf 110511187435657) (lf 110511187435657)) (lf 11879686289) (lf 2072733) (lf 3457321)) (node (lf 47832447049751) (lf 103915996946589) (lf 1071984270166769830) (lf 3482023)) (node (lf 8191210140627843104910) (lf 8486466157489704943750) (lf 140203907735783) (lf 98966515908636)) (node (lf 57727112241161) (lf 53331750395977) (lf 210015244632158) (lf 123156577386536))))) (node (node (node (node (node (lf 1204357) (lf 138549740404776) (lf 1204357) (lf 1204357)) (lf 10920940892388331913224) (lf 53331750363153) (lf 141304358887647)) (node (node (lf 24740957921293) (lf 131956428636256) (lf 24740957921293) (lf 24740957921293)) (lf 16174686353) (lf 53332690034719) (lf 3309867)) (node (lf 118207768879251) (lf 69823216705591) (lf 62129454243881) (lf 3408249)) (node (lf 18144022470673) (lf 12101532530700077023300) (lf 132507191861423) (lf 117658213859356))) (node (node (node (lf 11074084997) (lf 13087719478) (lf 11074084997) (lf 11074084997)) (lf 1532067) (lf 132506252353737) (lf 17249050873)) (node (node (lf 6493974569610265067656) (lf 17046683755) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 170427993604118) (lf 140202833862863) (lf 3211591)) (node (lf 1253401) (lf 1564849) (lf 136904835915945) (lf 3506559)) (node (lf 123705863954577) (lf 12175328519692063703106) (lf 13577312605488510992432) (lf 109961766567966))) (node (node (node (lf 11208302727) (lf 15435874371) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 188022797295686) (lf 3350935)) (node (lf 29138736029715) (lf 16711590041) (lf 1585320401457250336) (lf 3211601)) (node (lf 120407194837147) (lf 13758963909) (lf 1941739) (lf 131951059927056)) (node (lf 29139809902597) (lf 15906513101) (lf 2056371) (lf 1335363))) (node (node (node (lf 40134926082057) (lf 15772221512) (lf 40134926082057) (lf 40134926082057)) (lf 16040452239) (lf 14967070875) (lf 3490073)) (node (lf 12147925125) (lf 12685107381) (lf 1892455) (lf 3424615)) (node (lf 10805813397) (lf 127007486189767) (lf 16980484269) (lf 126454038577176)) (node (lf 56628540137479) (lf 14966972615) (lf 17114816699) (lf 16644333688)))) (node (node (node (node (lf 1335431) (lf 13087703092) (lf 1335431) (lf 1335431)) (lf 11342749833) (lf 123709085573321) (lf 1153061708313116862)) (node (node (lf 112710479126669) (lf 15435915366) (lf 112710479126669) (lf 112710479126669)) (lf 12550856883) (lf 69825498701903) (lf 3375413)) (node (lf 118207768879239) (lf 17114325179) (lf 66528037642313) (lf 3506553)) (node (lf 53328528793617) (lf 12101532530700077006856) (lf 140203773255855) (lf 15771861020))) (node (node (node (lf 13221601413) (lf 126456051843126) (lf 13221601413) (lf 13221601413)) (lf 3288703013) (lf 8265082710607389065360) (lf 17249018097)) (node (node (lf 7674638256168252850312) (lf 139654083887216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 855784546461073558) (lf 122610245099679) (lf 3408201)) (node (lf 10330320810210796666888) (lf 2105521) (lf 16175145129) (lf 86871082516496)) (node (lf 15100813469) (lf 1925325) (lf 141303419363537) (lf 15771877406))) (node (node (node (lf 13355901063) (lf 16107044931) (lf 13355901063) (lf 13355901063)) (lf 4228259887) (lf 1540282755446259734) (lf 3547567)) (node (lf 29139004465157) (lf 16711491737) (lf 1153045214564843680) (lf 3490135)) (node (lf 981886983952629915) (lf 13490495621) (lf 1941613) (lf 85772107743256)) (node (lf 12148088997) (lf 1941709) (lf 137454121795762) (lf 14362001443))) (node (node (node (lf 110510650499207) (lf 139651399532616) (lf 110510650499207) (lf 110510650499207)) (lf 62125695672361) (lf 1794205) (lf 3490079)) (node (lf 47830433718291) (lf 139100906021045) (lf 13208364209916567142438) (lf 3309933)) (node (lf 34636831121431) (lf 127007083520135) (lf 69826572574823) (lf 136349643374616)) (node (lf 127004935774343) (lf 14966972559) (lf 208915598770236) (lf 17046986878)))) (node (node (node (node (lf 873787397950718084) (lf 126455917625396) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736881380318609442) (lf 123709085573265) (lf 17249067261)) (node (node (lf 87420906365063) (lf 138553901154406) (lf 87420906365063) (lf 87420906365063)) (lf 1387141674136010772) (lf 69825364418591) (lf 3408183)) (node (lf 118209782145171) (lf 17114325167) (lf 16175145191) (lf 3375485)) (node (lf 53328528744465) (lf 128106595147913) (lf 9372026984762365821102) (lf 139648446742556))) (node (node (node (lf 7231862348606289805445) (lf 138550679928886) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315234829) (lf 1728659) (lf 3162371)) (node (lf 10403094675) (lf 1499289) (lf 140202699579551) (lf 3539273)) (node (lf 1261025489527668744) (lf 565315) (lf 136905372803273) (lf 98965710602256)) (node (lf 303139) (lf 1794243) (lf 9445818464107210014928) (lf 139648580960286))) (node (node (node (lf 22541666164743) (lf 16912449603) (lf 22541666164743) (lf 22541666164743)) (lf 4228243471) (lf 122060220711062) (lf 3211529)) (node (lf 99516339626131) (lf 12685107355) (lf 15906709669) (lf 3318163)) (node (lf 18143888187405) (lf 47834058006599) (lf 13429788191944845393964) (lf 92369177608216)) (node (lf 12148056197) (lf 5436465223) (lf 2039929) (lf 15435874339))) (node (node (node (lf 110510650499205) (lf 15772336214) (lf 110510650499205) (lf 110510650499205)) (lf 11879702673) (lf 16980385997) (lf 3309863)) (node (lf 47830433718279) (lf 12684992669) (lf 1071984270166999238) (lf 3408241)) (node (lf 7010483411371519295630) (lf 127008023044231) (lf 69826438291535) (lf 10469269532)) (node (lf 6715398561535624495238) (lf 53331750412361) (lf 1153060609606910140) (lf 13087604776)))) (node (node (node (node (lf 4630683653) (lf 136351522422836) (lf 4630683653) (lf 4630683653)) (lf 1925293) (lf 114912724066449) (lf 17249067249)) (node (node (lf 96217938911367) (lf 16643981419) (lf 96217938911367) (lf 96217938911367)) (lf 1499191) (lf 123710025195679) (lf 3522871)) (node (lf 118209782145159) (lf 140200551833775) (lf 136905372803303) (lf 3359103)) (node (lf 88521357598865) (lf 8560226109437932765320) (lf 62129856913489) (lf 98966650126366))) (node (node (node (lf 4764917767) (lf 14362001475) (lf 4764917767) (lf 4764917767)) (lf 12684992677) (lf 1728661) (lf 3252619)) (node (lf 14161240211) (lf 1482921) (lf 9371954918371161129118) (lf 3293515)) (node (lf 32437673631771) (lf 1728707) (lf 9150666052579047833768) (lf 109960827043856)) (node (lf 1466531) (lf 7315497029) (lf 9445818464106941382832) (lf 12080930868))) (node (node (node (lf 40134925950981) (lf 117661166649416) (lf 40134925950981) (lf 40134925950981)) (lf 16040468655) (lf 1827035) (lf 3375385)) (node (lf 10268876933) (lf 9224227824150620029082) (lf 129757943185572) (lf 3490145)) (node (lf 88521223397525) (lf 56630687883271) (lf 139104396091597) (lf 13087473688)) (node (lf 56628003282983) (lf 14027448519) (lf 17114833147) (lf 1925283))) (node (node (node (lf 110512261177481) (lf 139652339056726) (lf 110512261177481) (lf 110512261177481)) (lf 16174686381) (lf 1135030266031079580) (lf 3506473)) (node (lf 47832446984199) (lf 139100905971885) (lf 1071983720075411622) (lf 3506545)) (node (lf 8191210140627843072142) (lf 1646665) (lf 132507192058063) (lf 100066027552796)) (node (lf 10920688686960707141640) (lf 62127843418185) (lf 210015244632126) (lf 126455112319016))))) (node (node (node (node (node (lf 1335429) (lf 139649252048936) (lf 1335429) (lf 1335429)) (lf 92919941079177) (lf 62127843385361) (lf 1153061709118554334)) (node (node (lf 42333143965709) (lf 136354475212896) (lf 42333143965709) (lf 42333143965709)) (lf 12282405043) (lf 53332690001999) (lf 3457327)) (node (lf 87421443301511) (lf 69823216672815) (lf 66527500755017) (lf 3424633)) (node (lf 53328528793629) (lf 99135754491495030974873608) (lf 140203773452495) (lf 123155772080156))) (node (node (node (lf 13221568645) (lf 109963377180726) (lf 13221568645) (lf 13221568645)) (lf 1925307) (lf 132505178546321) (lf 17249050865)) (node (node (lf 7674566190327676371080) (lf 17047576702) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396149973036613654) (lf 123710025097375) (lf 3227975)) (node (lf 18143619768341) (lf 1564833) (lf 128108608430249) (lf 3539327)) (node (lf 15100813471) (lf 1695949) (lf 13577312605488242360368) (lf 117658348077086))) (node (node (node (lf 13355786375) (lf 15436636262) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 188022797295638) (lf 3449251)) (node (lf 15944596496389) (lf 1384601) (lf 1585320401457250336) (lf 3359063)) (node (lf 120407194820755) (lf 13758963909) (lf 1958123) (lf 136349106503696)) (node (lf 10773096719422698307588) (lf 14027432077) (lf 1859795) (lf 1597603))) (node (node (node (lf 79791760533807327459983364) (lf 131954818023496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8781505959783715618958) (lf 1843419) (lf 3522841)) (node (lf 6641530511650192507012) (lf 12685107357) (lf 1612349146718330950) (lf 3457383)) (node (lf 10537312397) (lf 113812943986823) (lf 15906480301) (lf 10201423896)) (node (lf 88858040197222780681601030) (lf 16040714439) (lf 16846119099) (lf 16912449571)))) (node (node (node (node (lf 1597575) (lf 109963242962996) (lf 1597575) (lf 1597575)) (lf 15637749925) (lf 132505178595529) (lf 1148555359906676926)) (node (node (lf 918828892453707908) (lf 15772467302) (lf 918828892453707908) (lf 918828892453707908)) (lf 12282388627) (lf 69825498701855) (lf 3391797)) (node (lf 118209782161559) (lf 12819292319) (lf 66528037642281) (lf 3539321)) (node (lf 18143888220177) (lf 128106595147973) (lf 9372026984762366017742) (lf 131951865233436))) (node (node (node (lf 11074183301) (lf 15772074038) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 8855446076609906966672) (lf 17249018081)) (node (node (lf 7674638256168252833928) (lf 138555109113976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499317) (lf 140202699612319) (lf 3424585)) (node (lf 1261025489527685140) (lf 2105505) (lf 16712016073) (lf 9663963152)) (node (lf 10805780625) (lf 1695939) (lf 141303419347153) (lf 131951999451166))) (node (node (node (lf 13356032135) (lf 16107724912) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 122060220809414) (lf 3383707)) (node (lf 10182836931262867980292) (lf 1116992775226982552) (lf 1892579) (lf 3539287)) (node (lf 981886983818403986) (lf 1679557) (lf 68727060930637) (lf 86871619387416)) (node (lf 11342749829) (lf 1679501) (lf 1024121) (lf 14362632278))) (node (node (node (lf 110511187370119) (lf 123159664394326) (lf 110511187370119) (lf 110511187370119)) (lf 62125695639569) (lf 1843405) (lf 3178789)) (node (lf 30238650343447) (lf 12685058221) (lf 131407277777095) (lf 3211631)) (node (lf 86441664369572614550798358) (lf 127008023109831) (lf 62129856897071) (lf 138548666662936)) (node (lf 127005875364007) (lf 16040714383) (lf 16980598973) (lf 98967321215016)))) (node (node (node (node (lf 1089541) (lf 12080472116) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 132505178595473) (lf 141304358969585)) (node (node (lf 96217938927759) (lf 139653412798566) (lf 96217938927759) (lf 96217938927759)) (lf 12148170917) (lf 105785658228184424664121374) (lf 3424567)) (node (lf 100615985488007) (lf 17114325151) (lf 16712016103) (lf 3391869)) (node (lf 88521357631641) (lf 128107132035209) (lf 9372022478413690945710) (lf 10603487262))) (node (node (node (lf 1105927) (lf 139650191573046) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 14698602707) (lf 3187075)) (node (lf 12013707411) (lf 2039991) (lf 140202699514015) (lf 3162443)) (node (lf 10268876937) (lf 581699) (lf 136905372803241) (lf 100065222246416)) (node (lf 319523) (lf 1925339) (lf 9445818464107210014896) (lf 11274616867))) (node (node (node (lf 40133852209159) (lf 16913031292) (lf 40133852209159) (lf 40133852209159)) (lf 91277957943850287122137102) (lf 999917328870719638) (lf 3522833)) (node (lf 10537312403) (lf 12819325083) (lf 15637979301) (lf 3375457)) (node (lf 33537319477269) (lf 56630687899719) (lf 16980517101) (lf 98966247473176)) (node (lf 6641602578041397330052) (lf 6376005711) (lf 25233924200) (lf 15436374118))) (node (node (node (lf 110511187370117) (lf 131955757547606) (lf 110511187370117) (lf 110511187370117)) (lf 16174686383) (lf 2072781) (lf 3375401)) (node (lf 47832447000599) (lf 16980091053) (lf 1071984270166999206) (lf 3441009)) (node (lf 8191075032088930599054) (lf 7896134315035445444742) (lf 69826438291503) (lf 10940022812)) (node (lf 8486322024707362447522) (lf 62127843434569) (lf 2089087) (lf 109962437656616)))) (node (node (node (node (lf 4630814725) (lf 138550545711156) (lf 4630814725) (lf 4630814725)) (lf 1433763) (lf 132506252353741) (lf 17249067233)) (node (node (lf 113810124955783) (lf 16644923512) (lf 113810124955783) (lf 113810124955783)) (lf 34638307581975) (lf 123710025162959) (lf 3391803)) (node (lf 6715326495144419672198) (lf 140200551833759) (lf 132506789404873) (lf 3383707)) (node (lf 10805829785) (lf 1044945627757707400) (lf 62129856716849) (lf 100066161770526))) (node (node (node (lf 79187223900077411688054791) (lf 14362894422) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11611185293) (lf 1613973) (lf 3260675)) (node (lf 7748434236364146507923) (lf 1482905) (lf 1843297) (lf 3342667)) (node (lf 50029859676187) (lf 1859779) (lf 1925227) (lf 117657408552976)) (node (lf 1859747) (lf 12249124497688531337228) (lf 9445818463007429755056) (lf 12214255651))) (node (node (node (lf 22541666230281) (lf 123158724870216) (lf 22541666230281) (lf 22541666230281)) (lf 12819226791) (lf 2056411) (lf 3408153)) (node (lf 12147957909) (lf 1548349) (lf 127558517031076) (lf 3514795)) (node (lf 10537361557) (lf 98531217785703672605851654) (lf 139104396091565) (lf 109961363914776)) (node (lf 30239321546759) (lf 14966989007) (lf 16980599003) (lf 16107044899))) (node (node (node (lf 110512261243017) (lf 126458870415456) (lf 110512261243017) (lf 110512261243017)) (lf 132503030833297) (lf 1826911) (lf 3522857)) (node (lf 84023517546408279781031942) (lf 9298010295745849426076) (lf 1908841) (lf 3539313)) (node (lf 8191210140077751713934) (lf 44535120453701) (lf 132507192058031) (lf 10469531676)) (node (lf 10920940892388331929636) (lf 62128917192781) (lf 210015244501054) (lf 15771959336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e4245ac3570889 0x1c2436c48b788f6 0x130c330c6611173 0x22f618485fe9177) (w 0xc3618683150451 0x197432786c70895 0x230624588bf8266 0x113a461c48b0895)) (q (w 0x1c7c36348c58962 0x192437384ea918f 0x78422586498d96 0x1a4a464c3570a16) (w 0x233632e88cb8e3e 0x22f2467c12f0546 0x1c6438b48d1891e 0xc1c0ed82a08e2f))) (q (q (w 0x1a0c0e3821511a7 0x18ec31b863d0cde 0x17f246ac0010c6a 0x170c30348d78ada) (w 0x236e463865c91b3 0x1c842ff48dd888e 0xa8a323c6c90c8e 0x1c7c38e48df81f6)) (q (w 0x404083801491c3 0x239607d844891c7 0x239e24f836308a9 0x23a6072834b0881) (w 0x230a37ac7170de9 0x155c40f471781e2 0x18bc44448c39036 0x69c3d948eb8c4a)))) (q (q (q (w 0xc4c11448ed9112 0x1c6433448ef8616 0x221c0d387b08cd3 0x186c31288b291e3) (w 0xb2c163880291e7 0x23de38f86d691eb 0x23ee26388f98e3a 0x114247ec3210451)) (q (w 0x1e744108431096a 0xc5c30548ff9022 0x22c2481c4b51203 0x241647988af0c2a) (w 0x241e3af852f0ed9 0x136a484c349073d 0x14cc26d490b8aae 0x243e47b86c6921b))) (q (q (w 0x114a36ec6df0db9 0xb243b6491186d2 0x1d52489c8f50eaa 0x17d248ac2bf057a) (w 0xdac22a49178bba 0x95412882a09233 0x95638f86f284a3 0x1fba48dc5c50be9)) (q (w 0x208248ec2bf058e 0x1b5435e491f81be 0x248610a83a50d0a 0x1112491c0d90029) (w 0xdac00a43d987b2 0x131447c88bc924b 0x11b423c83b8924f 0xe7c1e083a09253))))) (q (q (q (q (w 0x1a3e38c868e9257 0x214e3f288530029 0x8a2496c36b08a5 0xcec49243198632) (w 0x1c1e3848706924b 0x852497c71f0dc5 0x95438e46858d0a 0x11fc38e85fa84ab)) (q (w 0xf241dc471d8c9e 0x1b1c223493188ba 0x24d636b89338c9e 0x1e8c00a4937898e) (w 0x43408287a38f32 0x238c3d349398212 0x238e49c87cf107e 0xa4249cc489126d))) (q (q (w 0xb2416081f50442 0xd4400a493b8376 0xee422f85cd0176 0x21940dd84410792) (w 0x193c34982a4927b 0xc401784de927f 0x114449e80b3002a 0x248a018c4310376)) (q (w 0xf2426d492381ca 0x219422e83b9079a 0x13c19d83770062 0x1102018c4f309e2) (w 0xd44220493d8692 0x250e21884509283 0x1dba498c9310881 0x24c422849458ba6)))) (q (q (q (w 0x252623284b8928f 0x252e0be817507ca 0x17324a6c34909bd 0x18944a2494f8bce) (w 0x1b5c26149518bb6 0x2556363864f12a7 0x25662448957888a 0x24ec05d80b7128d)) (q (w 0x13c44a842a98552 0x10c4154493b8eae 0x186c11085e88553 0x1d5a4a3c1bb03ea) (w 0xcec4944951928a 0x256e0e084dc9253 0x1c84364c7090d91 0x24ea4afc44512bb))) (q (q (w 0x1c24357493b8582 0xe2c4b1c6d912c3 0x181a4b3c4c712cb 0x1c2434b49698bba) (w 0x17fc15086978e42 0x25b6031872892d7 0x136c26f82410ad1 0xbf617e822892df)) (q (w 0x1bde37b87090cf1 0x183a176c2ed05f9 0x23dc34942fd8b8a 0x25c6244844491ef) (w 0x17fa4b9c56309b5 0x1914321497591f2 0x191614685cc8c87 0x1b324bbc6dd0981)))))) (q (q (q (q (q (w 0x25e634d86cd8dbe 0x17324bdc0b90241 0xc244b5497d8bbe 0x100c264496b891e) (w 0xf742b083b892ff 0x158619d85bd0b6e 0x7d24c0c4f10bb5 0x8a2104c2590412)) (q (w 0x25e415242598bca 0x122407b844b12f3 0x230607888c09307 0x199a4c2c6df0d65) (w 0x261e09a86678c9a 0x13224c4c409098d 0x18ec000498b87e6 0x22ec09a463b8c7a))) (q (q (w 0x22ee02f81328c7b 0x19e24a7c437129d 0x193433f46799172 0x1936326869c8cff) (w 0x1a7620185110715 0x258c26448b980ca 0x7041a084de931b 0x26462018384931f)) (q (w 0xe92341c6830429 0xb9411446bb8d76 0xbec175822885cb 0x1be637d86f885d7) (w 0x26562d489938db6 0x198c4cbc6fb0d61 0x13224cdc1351333 0x267e09a899d8cc2)))) (q (q (q (w 0xa9a4d0c56509b9 0x71446a49a381de 0x269e4668132934b 0x18d631b86350001) (w 0x268a31bc14102f1 0x1bec33d49a98612 0x130a4d5c6630cf7 0x25e422449ad8322)) (q (w 0x9662a58258935f 0x4ca4d8c05f0e7d 0x62c46049b381e6 0x26d62ee86089183) (w 0x20a2104c1bb0411 0x16c09a49b7856e 0xc1413689a49373 0x80c10080eb01e6))) (q (q (w 0x1a4c33e82a50542 0x1aac359864f0c96 0x192e03285110d3a 0x137a327c6251301) (w 0x1b1c22449a586a2 0x26ee03281328d8f 0x22aa4dec31f0c1d 0xb2431688050c96)) (q (w 0x174c45087e710aa 0x251a325c1d906a6 0xb2415485cd08be 0xcec325882f0553) (w 0x20d2325c431009e 0x192c01849478ba6 0x24ec279836906de 0x260c41a464b8c9e))))) (q (q (q (q (w 0xd4c32585d310f6 0x192e327893b03b2 0x192e32585d311e5 0x243e225890f098d) (w 0x266409949838912 0x9fe13f80aa9333 0xe8a4dfc2b70c95 0x3a40be49c18692)) (q (w 0x122440349c38266 0x50405f49c58ff2 0x5f43ce49c781ae 0x1c5c0c0830101d2) (w 0x1b2c26385ff0896 0x1c2437d86d90e42 0x100c45c86af0d62 0x18b4410881b0912))) (q (q (w 0x204440787ef0c36 0xb0449d8353137e 0xd941b783e907ca 0x5ec4bd817c8d5f) (w 0x6040c583010f3a 0x100c22589830c8e 0x18b4410881b0912 0x204440480f70c36)) (q (w 0x1c5e18d860e8d63 0x7ac32586b1101d 0x24ec02783530d5e 0xdbc1f483e50582) (w 0x1b820f5c98106ca 0x130c06086af930e 0x1144032847f1262 0x10c415c82ab0fde)))) (q (q (q (w 0x2064027833b06ee 0x24a43bd81910552 0x10c401889bf1032 0x24ec279833b06ee) (w 0x7ac2ed82c10c9e 0x2702018c04f09e2 0x4cc264805307e6 0x1c7c0c8865d0dae)) (q (w 0x3dc49486c70ef6 0x192c40488111032 0x176c160893b06a6 0x13c4018836903d6) (w 0x1aaa018c2cb056e 0x1cc05341eb8e3e 0xaae38f86768553 0x18942ed42b98d26))) (q (q (w 0xe9c1d8847c89e3 0x2d605a817689e7 0xb6616d82d90b99 0x53a325c5e50e2d) (w 0x193e0be817b0202 0x1d02172c2ef05c9 0x174c459469380be 0x1b1e1e584dc8d63)) (q (w 0x18bc445471789be 0x80a494c9810062 0x941d146f78dee 0x24ee21884409263) (w 0x24a64c0861b1251 0x25ee2de83c50b6d 0x80a4c0c9ab0269 0x5ea4c1c51100ca))))))) (q (q (q (q (q (q (w 0x15b42fd49878142 0x4f409f8920937f 0x4fe12a85a6827b 0x13e212ac7090e41) (w 0x113a4e4c517099e 0x10e422949cb893e 0x273e2188452939b 0x2746032805f0e79)) (q (w 0x274e17988a305c9 0x8a24eac6df0dd1 0x182a173c2e705ea 0xd0427049d78952) (w 0x1ace4ea86b293b3 0x248a4eac3e70b29 0x133c27b49238676 0xc1c248892093b7))) (q (q (w 0xf5c1dd8551060a 0x169c2d285fd0bf6 0x1c7c38486f30e42 0x78427686e30dca) (w 0x125445e49dd8ada 0x1c243908602917b 0x1b92301c4e90dca 0x1bec373425584aa)) (q (w 0x277e25184cc8dcf 0x2786209849f0999 0x1e72155c2ab0dc5 0xd4c27e49e3862e) (w 0x7641a984f893cb 0xb760a182dc93cf 0x27a6289850910c1 0x219a4f5c5570be9)))) (q (q (q (w 0x13e24f6c87706ae 0x37c22049ef808e 0x27ce26784fc93e3 0x27c24fac5c10c11) (w 0xf4404749f78862 0x190e321800093f3 0x5640ad80850279 0x145427c4085830a)) (q (w 0x8ec270413d899e 0x27f6031838c93f7 0xc624ffc0950159 0xdb41d04319863a) (w 0x140018122863b 0x28062b685a48247 0x1daa501c35709d5 0xfc2502c72904de))) (q (q (w 0x9643044a078132 0x1d2413788aa9413 0x1b8c0f583889417 0x1b8e38486e483d7) (w 0x1b9617b82e90451 0x962384c4cf09e9 0x2836306860b0b06 0x283e289850f10cd)) (q (w 0x138247ec8fd1419 0xc6c3054a118b82 0x7da509c2590452 0x6f414841f78376) (w 0x17a62a585e88523 0x163a2cbc5470b2d 0xcec1bd458f8a8e 0x164e2a3859286f7))))) (q (q (q (q (w 0xde22c8c5470b21 0xcec1bb43798676 0x7d60dd81f486ef 0x15a22cac5470b29) (w 0x6e40eb45698a8a 0x27562a389d483af 0x79a2aac5410aa9 0xcd41a141e7836e)) (q (w 0xd8619b83608687 0x15e21afc33706bd 0x6d40e345798a86 0x7260da81c8838f) (w 0xf622b0c21d0ac1 0x14144ee43d98926 0x23560da88d493bb 0x2320c6410001))) (q (q (w 0x18fc00046398c72 0xfe328803e8003 0x95a10ac6810429 0x1a7c16942578d0e) (w 0x18fe35b83a485a7 0xe92328c6b90749 0x1afc1d246818d7a 0xefe36083be874b)) (q (w 0x116a1edc6c307b5 0x1c7c1ed445b8da2 0xb4e38c82d287b7 0x199212bc6fb04ad) (w 0x1b7c33646658dbe 0xfe36f803e8cdb 0x19aa1dfc6df077d 0x1a8432b466b8d42)))) (q (q (q (w 0x85638882148caf 0x18e231fc7110c7d 0x1c4c32846398e26 0x19c638086708ca3) (w 0x2343c7010d4d 0x1b5432040018de2 0x1a0636a86808c83 0x521d7c3af0029)) (q (w 0xce400a433d867a 0x1a7e3e180148673 0x52350c84b0029 0xcec00a43338666) (w 0xcfe19f80148677 0x521d4c3a90029 0x1fd400a43b5876a 0x1ade41d80148d4f))) (q (q (w 0x5235cc8570029 0x213c00a46bd90b6 0x1b0641f80148d7f 0x52361c8250029) (w 0x1d7400a46d1908e 0x1b7e42180148dab 0x52378c80d0029 0x1e0400a46fb8e76)) (q (w 0x4e00983b8802b 0xee2380c7c70771 0x3c1dc40098012 0xee63ee8700801f) (w 0x1a820d9c1b30d3d 0x1f14199469f8fb6 0xcfe0df833e8667 0x1ada350c7b90d4d)))))) (q (q (q (q (q (w 0x1fa435c46a78f96 0x1ae63f686bc8d6f 0x1b0235ec7e10d7d 0x1f0436146bf8f9e) (w 0x1b0e3eb86d08d83 0x1b7a368c7530da9 0x1ef437846d58fa6 0x1bc639886fa8dbf)) (q (w 0x270200ac7770029 0x214a37dc4250a56 0x227c004800f0026 0x42c08188528e03) (w 0x42e32682a28207 0xc2445e87118e4e 0x374350471381f6 0x15b440a471981a6))) (q (q (w 0x15ac2fe471f9036 0x114a398c5c109fa 0x100c1c6473b81d2 0x1e064c6838c8ebb) (w 0x8a23e0c5dd0c15 0x18ea3e1c27b04ea 0x78427447c781d6 0x120c2ff47db8ada)) (q (w 0x1fd606381348fbb 0x7fa406c28905b9 0x1bfa412c1b7036a 0x44c05f483b8cce) (w 0x504145883f8872 0x1f0c3a340d581aa 0x196a421c7e5113e 0xa8a07fc0ff0002)))) (q (q (q (w 0x1bb42aa4127824e 0x23e426145558d02 0x1bb624184c28cb7 0x1e7a423c4b50f81) (w 0x1ed2425c837062e 0x212e425830f0622 0x1f02427c4ab0e01 0x432c4857862e)) (q (w 0x19661b4844e8003 0x13aa42dc56d09d1 0x123c30048bd83c2 0x394199498d8612) (w 0xd9c1cd49c181b2 0x285e1b188c4942b 0x245c1e6846b0e01 0x12cc25687009433))) (q (q (w 0x287606186409437 0x1ae250fc1df0549 0x28864538009001e 0x2260448075015d) (w 0x27fa511c6150f81 0xc5c19849ff80da 0x1f1e07987c6944b 0x1cb2513c61510ad)) (q (w 0xa8a514c1ab0336 0x46448c4a2b81de 0x28b618083309233 0x1152496c1191259) (w 0x27fc4294a2f8966 0x30422040898112 0x44c08c885293ff 0x93412785fc9463))))) (q (q (q (q (w 0x28ce30a8916849b 0x4d251ac08b11dd 0x66c5124a378182 0x289630e8a249473) (w 0x28ee13982150d11 0x25a251ec3050541 0xc7c3e04a3f8c26 0x290e08d89429483)) (q (w 0x802522c0e91285 0x2892523c1b7036a 0x40674a258346 0xbcc17887928003) (w 0x2926333870e819f 0x292e45984b50f65 0x2132526c0650401 0x17ea527c8550c4e))) (q (q (w 0x189c4564a518a86 0x18744594a538c2a 0x175a529ca531156 0x29560998a499492) (w 0x183252bc70d0bad 0x1c2c2eb4a598af6 0xda427a4a5b8cf6 0x297e2bd851f14bb)) (q (w 0x2530c0650715 0xcc19c40018162 0x2996202838c94c7 0x8024d9c0551365) (w 0x11fc522401b8036 0x29a62bd860e94cf 0x1ada535c4311221 0x29240974a6d81ca)))) (q (q (q (w 0x29c64d5820494df 0x274a539c9850e19 0x298a4e9c2f30fd2 0x11fc22a4a638372) (w 0x29d253bc0e914eb 0x29e60748a7586a6 0x22cc3d98a4b1201 0x1d2c14288ac94f7)) (q (w 0x29fe07782a494fb 0x11f2540c47b0ee5 0x2aa541c4410792 0x12cc20b817702c2) (w 0x58608c8095001e 0x2a1604c84170155 0x2a1e395847b0e91 0xcc2544c0130675))) (q (q (w 0xc5c0cd8a0d04fa 0x19840994a8b8c3a 0x15fc0f784f6951b 0x2400786be951f) (w 0xe32548c8750026 0x6640444a9392c6 0x2a562e0860e8113 0x114a54bc0d91279)) (q (w 0x115a54cc36b023a 0x25942644a9b8862 0x2a760ec820092cb 0x2a7e5188a1b08a9) (w 0xe32550c6dd0991 0x2822551c663132e 0x187413e8277061a 0x2a9618b860c9413)))))))) (q (q (q (q (q (q (q (w 0x1c0254ec1c11539 0x7841004aa788ee 0x269e4d382a69553 0xa14555c1a30661) (w 0x19662188658955b 0x17ea557c363089d 0x23344d44ab18ad6 0x15f43804ab38266)) (q (w 0x2ace0778ab2956b 0x2ade207841b0e01 0x26a455cc69711a1 0x2af62f085f49577) (w 0x298a32dc65b0bfd 0x170427b4abf801e 0x147430b857b0c0e 0x181c2e084f49583))) (q (q (w 0x1474560857b0062 0x19343754ac18c2e 0x2b161908a0c9587 0x2b1e24684830d01) (w 0x2b2624684830d75 0x288645380131441 0x176a565c3530e75 0x185c2ed4acd8a3a)) (q (w 0x216425a87a0959f 0x1a6c332812a95a3 0x2b56308891695a7 0x10aa4d5c9ab0265) (w 0x10042644ad787ba 0x9f413b82288803 0x1a96352836084fb 0x3a456cc35308ad)))) (q (q (q (w 0x2b7633084c695b7 0xdd42294adf826a 0x2a4e54984c095c3 0x2b8e07180e50029) (w 0x38c57181190ee5 0xd8c1b58a8895cb 0x4c00786bc9513 0x264c2624ae79136)) (q (w 0x10c44744ae98b52 0xd8c259844e95d7 0x2bbe37084c895db 0xee2571c0d915c5) (w 0xcfc19d81bd12fa 0x13d413081f492fb 0x9c1cc4af189f2 0x36422040278742))) (q (q (w 0x2bd6131859295e7 0x2b5257bc7c112d2 0x2b0c1534ad5879a 0x2bee22f85e895f3) (w 0x17ea57ec4390679 0x2bfe26188f991f2 0x10fc14d4b018ada 0x2c1607787a69607)) (q (w 0x2992583c3e10b29 0x38c14d4a6580c2 0xcd41c288389613 0x840554b0b866e) (w 0x10c42e64b0d815a 0x2c46255844e961f 0x24a627a892909ed 0xf9c1bc4b138bee))))) (q (q (q (q (w 0x1b743864b1589de 0x2c6620284c6962f 0x840474b1b832a 0x2ba010c0ab015a) (w 0x10342664b1d811e 0x59c0474b1f894e 0x2b411c8029079e 0x15ec5044029814e)) (q (w 0x282658a860682cf 0x16fa4f7c04513dd 0x11ec3bc4b218ab2 0x24d649a84c29647) (w 0x26d258bcb17098d 0x13bc2c94b258c2a 0x1bc19e44ef87ce 0x11441f28378964f))) (q (q (w 0x1802594c43908a6 0x264c2644b2b8ada 0x141c3fe4b2d8b4e 0x17443f74b2f8fee) (w 0x156c0e884dc9663 0x2cd628688009667 0xc627a803109ed 0x136a59bc4cf09b9)) (q (w 0x2cee28b8b39899e 0x9542744b3d8a9a 0x2d061ab844a967f 0x2d0e2b582690b49) (w 0x2d1628b84cf0061 0xf6a5a3c0f7088d 0x231c2b8835507b2 0xf6e30d860a87b3)))) (q (q (q (w 0x17f25a4c6ab0715 0x4744e74b4b84aa 0x2d3e2408934969b 0x11225a8c1b70541) (w 0x18439c4b5381ee 0x133c2e64b558266 0x2d660c884c896af 0x5163bf81450f41)) (q (w 0x5125adc0c9025d 0x2d120a2c18b0322 0x160c3064b5d8ad6 0x1834132817c96bf) (w 0x2d8e2e8880a96c3 0xcd419b850d1321 0x239619b88e496cb 0x161c5b3c36509e9))) (q (q (w 0x2dae23b801296d3 0x181a5b6c47b0efd 0x21143098b6f8af6 0x17742878509109a) (w 0x2dce39285fe96e3 0x130a5bac5cf10a9 0x175c5bbc70d0dba 0x6a40d0814a96f3)) (q (w 0x6a653983888343 0x21525bdc4a50c19 0x241994b7d88e2 0x2e062098b7f8026) (w 0x2df25c1c0530711 0xbc40a74b7d8b9e 0x144c1c44b8585aa 0x2bc25c3c335066e)))))) (q (q (q (q (q (w 0x75a5c4c369099e 0xcdc45e4b8b8482 0x2e0620f8b80917b 0x2e362e882bf1015) (w 0x2e1c539ca730bad 0x175a5c3c0650a26 0x24f441c4b8f83f6 0x75419980bd170e)) (q (w 0x2e464e082bd0fe6 0xa24145847b029d 0xbcc4e08b910536 0x21125c8c5cf10aa) (w 0x2e443ad49119222 0x18325c8c461171a 0x17d25c9c581096e 0x2e562b285dd05ee))) (q (q (w 0x13325c8cb9116c5 0x14bc2ed4b97882a 0x22e44b1897e9733 0x155c4268b991072) (w 0xb243f985f5066e 0x236c0974b9b8c4a 0x2e6e0c88b9a973b 0x21045cd82cb0eb5)) (q (w 0x53c16a82db08e2 0x2144230847b0efe 0xf942294b9b9722 0x2e8641e8b9f88a2) (w 0xcdc0c88b9d0891 0x2e9623888409747 0x2e8e07b80c91746 0xb044058ba116da)))) (q (q (q (w 0xf3400982cb0eb6 0x2f442486250bea 0x14d45674b6d8172 0x11365ce844c959f) (w 0x202c07b81910192 0xcdc16582c10eb6 0x177442c8ba50912 0x11442598b6a973b)) (q (w 0x2e7441e884916d7 0x2e405e877f029a 0x2db65b6847b0bc2 0x176a5cec6110f81) (w 0x2dac41e4ba18a46 0x1dfc0a6880b1746 0xb2c3ad82f905e6 0x2f405c8b6d05aa))) (q (q (w 0x118441188491736 0x110205ecb9110a2 0xb04405414d8792 0x2dae42a82d58ba6) (w 0x2db616285d31015 0x2e6e42288bd0fe5 0x2e4442880bd16d5 0x2e4628588bc817b)) (q (w 0x23f642487c511f9 0x182a5c0c8491701 0x176a16dc2db05ae 0x9542734ba38c32) (w 0x2e9e19b856d137e 0x28aa5d4c5170bb5 0x18ac2ed4bab8612 0x202c2e988548c57))))) (q (q (q (q (w 0x2ebe218844e975b 0x2ec6227804d08a1 0x22f45d9c5171089 0x1941c486ab125e) (w 0xcd419b852f1072 0x1fca5dac4ff1046 0x2ed65da8bb78a62 0x2b442948ba71099)) (q (w 0x53406d814b02d6 0xdd41b88845001e 0x2ec4229847f08ca 0x2ed43ad810d0862) (w 0x13fc05e800b1092 0x2ee61b88454976b 0x140c4264bbb8232 0x2efe2188bb0977b))) (q (q (w 0x2f062e982c31015 0x213442c8505174d 0x1fcc2ed862d0c36 0x2f45df847f0592) (w 0x10dc0074ba7976a 0x24ac229845507be 0x24ae022804b0742 0x12f25e1c11908ad)) (q (w 0x119427d860507d6 0x114c5d881190096 0x12f62e383750bb6 0x12f42ed862316d5) (w 0x18162ab84dc897b 0x12f427c804b139d 0x2ed45d3884506ea 0x12c22944bd817a)))) (q (q (q (w 0x186630c8ba8974f 0x2ea25dac56703ad 0x18945b54bc58c36 0x5f25e3cba916d7) (w 0x68600581a1020e 0x2d525e4c0610265 0xe125aac181034a 0x13341f98413177a)) (q (w 0x1b2c333899716aa 0xcd419b8b530d9e 0x6843ad80f7094e 0x53c253809f05ae) (w 0x11bc239800f0296 0x18bc005884908c2 0x68641e88451082 0x2bd63038af50c15))) (q (q (w 0x68441c862f1731 0x208c25e80bd1082 0xd2426d41a1978e 0x2ef619b8b5296ab) (w 0x2b416d823911f9 0x213404a819d014e 0x1e843ad88590e72 0x1014201805308fe)) (q (w 0x23945de897107e6 0x1b341c28389116a 0x142c5c886e9130a 0x4ca472c335066e) (w 0xb243f948fd81ee 0x2f45cc883911ca 0x211441184bd107a 0x26fa472c1a1178e))))))) (q (q (q (q (q (q (w 0x2f0442a4bcb8912 0x2f2a5e6c6111783 0x2f3442c897112ba 0x257619b862d109a) (w 0x18445b6cb6d10a9 0x2ef44b8875b10b2 0x141445e86e90d9a 0x25743f9862d109a)) (q (w 0x2f1c42281a111ca 0x208c19b84bd107a 0x2d942868a728343 0x23962e78a4e897b) (w 0x143c4aec2bd0fe5 0x173c2e88a4f1016 0x25c446387030bae 0x18545ba4a73866e))) (q (q (w 0x6844288a7310b2 0x2d961a4893a94e7 0x11845e3c4b3001d 0x20e41b5845508ee) (w 0xc243d08119097a 0x2154527861510b2 0x21445e6c8490b9e 0x239625e88e4979f)) (q (w 0x123c0b7866d16e5 0x11fc48c416f8316 0x1e84388866d8bfe 0x215430a885902de) (w 0x2f3c47288390b9e 0x29cc41e80bd0276 0x684428875b1046 0x1404218891082df)))) (q (q (q (w 0x24462eb85cf149e 0x239441c8bcd0cd9 0x1c0c47080ef0f42 0x3a447288391222) (w 0x19b456889428cdb 0x115a336c0ef01d2 0x19b40b748e586e2 0x68442880bd0eb6)) (q (w 0x5be539883d1046 0x11542328bc70295 0x52e005836b08ee 0x11ec0a584bd1071) (w 0x43442485eb149e 0x119619781388297 0x20f4428814b16e9 0x68405e8a7302de))) (q (q (w 0x6845c688508297 0x19b638185d682df 0x2422488cb8712b9 0x175c41e84ff06d6) (w 0x1b644638707177a 0x2e3c4d74a738dae 0x2ef445f88c70e06 0xcc245fc33701ee)) (q (w 0x1f0c03680a5146a 0x1dfc39c80950286 0x6440ca87a1170a 0x1f140c0818b028a) (w 0x24f20a2c00b1092 0x10c43338053146e 0x130c41e86e114e6 0xaf43f98145117e))))) (q (q (q (q (w 0x24620a2c9111072 0x62c26148bf8966 0x1d6c0a28b629223 0xb6c18b8148828b) (w 0x3a0a4c47b0f82 0x212423084771772 0x216424787a10232 0x2dd423f800b0292)) (q (w 0x175c5b8895c8293 0x216438188551016 0x122446385cf0ba2 0x11fc0a4883d177a) (w 0x21420a2c75b028a 0x5bc0a2414996ea 0x68442880bd0296 0xdb41cf40bd9046))) (q (q (w 0x2f605e8ba4828b 0x5220a5c5c31761 0x16fa05ec1a1017a 0x3c5c041498506) (w 0xa2c21c80be82df 0x2dfa05fc10501a2 0x155c55e40d1801e 0x104c424816e8343)) (q (w 0x34642480d082df 0x2ee212dc25b0b75 0x91c2b442db821a 0x257621a893c8827) (w 0x183251ac4cf09bd 0xe6251bc3df07c2 0x10c44e54abd86ca 0x20e45c8884495a3)))) (q (q (q (w 0x21425b8c5350a3a 0x1e825b9cb7d0bb6 0x2eb453f85dd13ae 0xa8418082cb0eb6) (w 0x78445e86eb0c9a 0x21445b984ff0582 0x21645db882316fa 0x2dfe5be885116e6)) (q (w 0x2dcc5be853110a1 0x69c4ef883c9703 0xc243ad87a101ee 0x78415082a50596) (w 0x2df44288b810fe6 0x15b427386eb0c9a 0xcdc5b984ff16fe 0x21445b98bb31046))) (q (q (w 0x14a42ed47a196fa 0x21443d0884d16e7 0x9142b447a196fa 0x214431787a096ff) (w 0x10dc5d847a196fa 0x2e360698332970b 0x2e440ec89c91089 0x1aac33f892f0406)) (q (w 0x9bc03183870d6a 0x213441c87390a22 0x5bc206841507ba 0xfcc19a833701a2) (w 0x2df442887a108ce 0x2e043f9416f9046 0x5be3d084cb02de 0x132e37489851615)))))) (q (q (q (q (q (w 0x24bc5c88b3b1089 0xcdc03183870d56 0xb243f98511066a 0xfcc5be88511046) (w 0x106441c83c50782 0x108439c841f109a 0x2e420b7c7a102de 0x208c28b88450996)) (q (w 0x14bc41c840309fe 0x176c5db816f1082 0x24ac27c438796d6 0x133c291836915e2) (w 0x132e47d86008783 0x18843d0c5350bb5 0x21541c3884d11f7 0x14a442642d585aa))) (q (q (w 0x18845b6492b870e 0x24ac2ed8387109a 0x108c04680ae9257 0x213431685da811b) (w 0x7ac5b84b0b870e 0xcdc0328b0b09fe 0xe1c4268823066a 0xb5441c892b0eb6)) (q (w 0x176c3108bc083d7 0x21340f587f30a6e 0x2e1c41c41eb870e 0xb56296852b0fe6) (w 0xe1e2df83e10b6d 0x11dc13e80d105aa 0x155c4f581a10bbe 0x7ac42888490f8a)))) (q (q (q (w 0xb541798b6285ab 0x7ac4288855149e 0x7ac42885cf0b32 0x7ac2e7885085ab) (w 0x24ae23f84c28a6f 0xd24539898b0735 0xd9c23d877f0322 0x3442e8880b1382)) (q (w 0x14dc42a847708d6 0xb5442684bd1072 0x21440b788411046 0x143c52b4a7383d6) (w 0x1c409a87f30cca 0x3044e08a7300a6 0xb5442684bd1072 0x1dfc0c885d11016))) (q (q (w 0x21540f5885108f6 0x27060b788410a6e 0x14041ce83651089 0x175c02983f309fe) (w 0x1b5c38181330992 0x3dc36788c70cce 0x27045b2883d177a 0x11dc068877f0322)) (q (w 0x14dc42a846b08f6 0x213425e88390692 0x5bc420882305aa 0x131a16ac1eb10a2) (w 0x27dc5b1453788fe 0x12f441c83491383 0x7ac428816f1082 0xe624fbc2d50eb6))))) (q (q (q (q (w 0x103c2958a578692 0x27044284a7386c6 0x270616a875b03d6 0x114a585c5850b6d) (w 0x202c05f83af021a 0x214405e87c50ba2 0x2f616a875b03d6 0x2114381892f1179)) (q (w 0x14b428a85d70fe6 0x7ac428882309fe 0xf7452785b4817f 0xd4405f80bd07ce) (w 0x10c42f585571382 0x11ac06889f7109a 0x16042da40bd88ee 0xe1442c83f30c26))) (q (q (w 0x1c34463898512e2 0xcd419b85d70e06 0x7ac428816f1082 0x7345b143358aae) (w 0x1fcc42284cf09ba 0x155c19a85130a0e 0x213405f81eb10a2 0x1f165c6893c866b)) (q (w 0xe8c2e38367004a 0xd2426d84e30732 0x20e420785570fe7 0x1d6c42680bf066a) (w 0x1bc5c640bf85aa 0x171c1cf893d004a 0x1fcc26d84e307ba 0x23643e243358692)))) (q (q (q (w 0xf7c1f0806f00ee 0x1f161a48399073e 0x1fce1f283e70c0d 0xe8a3e2c5dd0f8a) (w 0x64c39c807b0822 0x17c43e2885912b2 0x20e419b8349066a 0x2f441e80bf097a)) (q (w 0x11ac068847b0efe 0x21440b7884108ee 0xb5616a875b03d6 0x13fc29985191735) (w 0x13fc2eb8703125e 0x2fc25e883905aa 0x5bc42080bd107a 0x34441181eb10a2))) (q (q (w 0xe6a05ec47708d6 0x115403780bf87be 0x3744a040d1821a 0x214405e8b7482df) (w 0x122c26140bd83d6 0xb561bc844e83d7 0x114219aca370b75 0x171c26d44bd886e)) (q (w 0x137c5c584da8e73 0x25723e2c5c70eff 0xabc5b1480b81a6 0xaec4284823817a) (w 0x75a411c0bd1046 0x2e1c3ad4845847e 0x1d41cd484d9046 0x203618d880c917b))))))))) (q (q (q (q (q (q (q (q (w 0x1154228837515f9 0xc1418389209283 0x27de01981d69383 0x79a11ec4db047a) (w 0x79e27384eb04a6 0x175a129c411140d 0x4c36844eb8a1a 0x281e3b48009001e)) (q (w 0x53a05ac0b30169 0x106400742d785ae 0xc644da4a4f881a 0x2cee07b82a295fb) (w 0x11ec3c74b639196 0x2b9a5b6c0c916d7 0x2c42573c89b0012 0xb5c0bb4b11886e))) (q (q (w 0x159e2b384e085af 0x19c407e8a1f038d 0x71e34286830c82 0x19c613283ef0b25) (w 0x111a5b8c3d506bd 0x174c3dd4b758912 0x193439388d696fb 0x2e1e2e987e69703)) (q (w 0x13a20d9c0d90365 0xd5c46042ab8556 0x100c4b24b8b80ca 0x2e3e24784c2971b) (w 0x1f52501c1b71405 0x14643ef885b90b6 0x2e4627f81b70a56 0x29360da81b71499)))) (q (q (q (w 0x276a5cdc5cf0fc5 0x296c52641ef83de 0x2e961a4839c93b7 0x4d25d6c4890bf5) (w 0x2e243ea4bb380be 0x1edc28985090f92 0x155c59b4b8989fe 0x13fc28387d5039a)) (q (w 0x1a6437384e8976f 0x14345db87de9773 0x2ef6465866c976f 0x2ede5db85130f6d) (w 0x143c5e0c2bd0f6d 0x2f362ab87df178f 0x26825e7c0f70549 0x276c3f149a183a2))) (q (q (w 0x13fc5e087510582 0x6dc5de82a49783 0x2e443f54bd189fe 0x24bc5a88301108e) (w 0x175c38787030c9a 0x3dc07787cd0f2e 0x13fc5e087c917a2 0x1f8c3a882af0f7e)) (q (w 0x2aac3974b918582 0x804412805f04d2 0x6dc2eb870f0cfe 0x170c49641b5836a) (w 0x2e245e687c90bea 0xaf43db81b5176e 0x1d44157830105e6 0x6d616087e30f9a))))) (q (q (q (q (w 0x2bac49e89190365 0x1f242ff847f0862 0x1c0c39385d7176e 0x6d45a888cb0c9a) (w 0x1f8c3e682af0f7e 0x25ac3cb41b38582 0xabc3df81b70366 0x1f220d9c4710fa2)) (q (w 0x6d62eb8bb716ca 0x2d443cb8301108d 0xcfa397c1b714fe 0x11ac06c8a17001e) (w 0x2534218847715d6 0x6d45db82990f92 0x1cbc46587030bae 0x1f643e681b30fd6))) (q (q (w 0x1f8c3a882af0f7e 0xe720d9cb910582 0x64409980531316 0xd4c1a4847b0eea) (w 0x175c5db87c916a6 0x19945c884710fa2 0x1c0c34d86dd0d9a 0x6cc07b82a51196)) (q (w 0x1efc16087e30ea2 0x26d20d9c1b7055e 0xafc0d941b58af6 0x175c31287e28367) (w 0x1dd60d988cb0e06 0x26223cbc4cf14b9 0x15b459f47d18326 0x29ac42d47d991ae)))) (q (q (q (w 0x1f3438187c9125e 0x1edc07b85d713b6 0xb0415e87510fc6 0xabc3df81b7057e) (w 0x18543f5482581d2 0x6dc3ba82a5104a 0x1dd60d982af0f7e 0x6cc3ba86270fbd)) (q (w 0x1f7c5e387e28eeb 0x1dd40d986270c4a 0x15b41558a468367 0x145c3db87d500ca) (w 0x1dd627f81b70a62 0x2f3a412c47f137d 0x193415241b7836e 0x10d454b48478e4e))) (q (q (w 0x235e0c7813490b7 0x2e6a48cc4030981 0x6ce0d987e70582 0xf9c1bb496b96fa) (w 0x7ae0c581ea9317 0x19da4edc61b0bb5 0x17443f14a47927e 0x25ac27887e68fc7)) (q (w 0x25c61a9897092d7 0x6dc3a8c2cb0ea1 0x1f2450186eb0c9a 0x1efc28b852f0faa) (w 0x6de4b584ff056e 0x131a3eac5830dc9 0x1f8a4b5c47f07e6 0x6de0d987bb036e)))))) (q (q (q (q (q (w 0x6cc3dd8621170d 0x232c3974a0396e6 0x29343ba86770fd6 0x174c3f3852f0f92) (w 0x6dc3e685db09fe 0x6cc3dd8a030fbe 0x6dc3128b86836f 0x6cc3dd82b70f7e)) (q (w 0x1cbe3128b98836f 0x1d440db82c90f6d 0x16fc1f08596836f 0x9544df47518b6e) (w 0x1eec0db87e284ab 0x208c3ad41b38366 0xf461e88412836f 0x6d2209c6151729))) (q (q (w 0xa1451241b58c26 0x1dd628287da8eb7 0x2b923dbc00b1651 0x15042aa47bb8166) (w 0xf6624983d88aab 0xf620b0c19902c1 0x1f43a343d987ee 0x1c442944939006)) (q (w 0x2cc4e647bf9006 0x6cc0638a1c8f93 0x1f7e0098abe8f9b 0x1d7a3f1c9e9165d) (w 0xa923f3c9d112da 0x18845b947eb83c2 0x236e46d8b529047 0x4c2127c24f09d1)))) (q (q (q (w 0x1b4c24b496d81ee 0x2b0c15244978ca2 0x5fc0cb814e8da7 0x3e4152419782fa) (w 0x72611681c8939b 0x2746247848b10f9 0x27443d384890f69 0x125624a844693a3)) (q (w 0x173c44449e981f6 0x1cb40c987729407 0x61c0c6872a943b 0x4c378418d943a) (w 0x28763a1800f0012 0x275a512c61112d1 0x8bc2aa49d7862e 0x261a526c5a30b4e))) (q (q (w 0x11c22a49878642 0x4fc3004a5d8086 0x22f61a588bc827f 0x125254bc4910bf5) (w 0x1aa41af449581e2 0x2160d980849557 0x18d24eec1b313b9 0x6cc31c46358366)) (q (w 0x190e0d986428c73 0x190231dc1b30c75 0x6cc34246418366 0x1a0e0d986828d0b) (w 0x3fa10ac1b30429 0x6cc49040ff8366 0x28ee0d98a3a9243 0x1f1a000c1b30001))))) (q (q (q (q (w 0x6cc4e047c78366 0x6ce0d981c69383 0x1e5a0e3c45d0975 0x8dc2dc47978a32) (w 0x18d43294abf8482 0x19ca572c0690ca7 0x100c2d34b298c82 0x2400786d4965f)) (q (w 0xe9259fc8830026 0xfac5034b518c86 0x185459287c108ba 0x2df61798a33079a) (w 0x13a25c3c46b140d 0x175c0f08703125e 0x2df4209830c9713 0x1d3a5bec7530ed2))) (q (q (w 0xc4418b875911be 0x1f5459248df8602 0x2e461e1839a8fab 0x2e561a2814d0046) (w 0x6260c4818f0ee5 0x2e6e4a0837908a9 0x916122823b0661 0x7b60f6837509f1)) (q (w 0x2ede24384810d75 0x27925e0c3190c1d 0xa0c3ff4bc783b2 0x152c2fa4bcd9136) (w 0x14345e64bcf8a8a 0x174444f4bcd8a26 0x2f4e28a84f697a3 0x13d25eac5cf1145)))) (q (q (q (w 0x15242a384f7009e 0x1aec343835e97af 0x2f0e1ba8bc286bf 0xa825ecc5d11031) (w 0x7844d14bdb83c2 0x15242a28b549347 0x219429784dc96ab 0x15140ff89830382)) (q (w 0xb044fb4bdd8a92 0x87429484db09ba 0x27625efc5490a8a 0xbcc2fa49d98382) (w 0x173c2e888a31032 0x2f8644f85450a96 0x189c5ea4be397be 0x2f7c44f8be317cb))) (q (q (w 0x2d565aa886497bf 0x2f8e5df843105a9 0x24825f3c32d17c1 0x29e42fd4be98aa2) (w 0x24bc47082a509da 0x7845ee86771196 0xb2c15b8a07105e 0x14141db83b3075a)) (q (w 0xae45ee4a798ada 0x20bc07b81e1054a 0xeb416582b7140e 0x21d428283b70766) (w 0x2f9c3ff826914f2 0x229a53ccbdf1136 0x152c1968a790c12 0x80a53cc3250a8e))))))) (q (q (q (q (q (q (w 0x18945e74bdd83c2 0x291e523820297bf 0xaf41648bd11031 0x18545e74a7994f2) (w 0x88e11188a313a6 0x228a104c2b70411 0x274e5ef88190ba6 0x2f3e53c8517111d)) (q (w 0x2f3c27b8bd70411 0x29e444785490a8e 0x2f3e07b893e8413 0x1ffc03082810e85) (w 0x227c5e68a610716 0x190c5554bd78412 0x2f7e1048be09557 0x19410289d90711))) (q (q (w 0x13fc2a4854510ca 0x11ec3c649d98ffe 0x29e428c888e97cf 0x7644f289d897d7) (w 0x1ffc5f588651306 0x226c2a4854704d2 0x2614387867f0b66 0x29e444785d70e1a)) (q (w 0x82444f84ff17be 0xeb41d983b7140e 0x16ce53c888f0a36 0x101c5eb835309e9) (w 0xa041418a1d1136 0x26142d985490a8e 0x223c5e685d70e1a 0x281c104889f14f2)))) (q (q (q (w 0x27661d683b3076e 0x1ffc032895b0409 0x175c387867f13b2 0x15242a28269179a) (w 0xedc5038209113e 0x2d542d983ad0766 0x27dc26d42098b66 0xb2c5e843b789ba)) (q (w 0x4ec0bc45b38412 0x27961a884e093b3 0x206207cc0f9088d 0x82610485b3057e) (w 0x19a2d9c8c71169 0x19410240678ca6 0x27de0278ba68ca7 0x228c16085d31031))) (q (q (w 0x22d253cc5db0c4a 0x12245d687210d92 0x100c24484c0974f 0x29e4294889a979b) (w 0x2f7e2448b0097af 0x257e1ab895f137d 0x1824160832313a5 0x152c53c85d9114e)) (q (w 0x1abc4bf45d98a8e 0x274e5c08bda8d5f 0x2c3c14880bb0f6d 0x89c2a58ba710ea) (w 0x14bc43282c10a92 0x223c2ec8bd70ada 0x89e15b8a790a2e 0xa942a5cac309d9))))) (q (q (q (q (w 0x2f8a3dbc0f706ae 0x1eb43db88750946 0x89c44189d30612 0x223c432856d03c2) (w 0x1ffc41785170a5e 0x13fc1d982c9056e 0x2f5c3b485d914f2 0xece0248378844f)) (q (w 0x2f44113c2cb044d 0x1ede1138be08bb3 0x226a4e9c7c70d05 0x226e113889f17ca) (w 0x15d624685750bf5 0x271a3dbc89b0f6d 0x44621a828f0222 0x1c32147c3fb0991))) (q (q (w 0x111244dc5d71542 0x11c444149c787aa 0x89c44f8bd51107 0x102e02f840a94f3) (w 0x2f9a1c6c0650719 0x166c2fd4aa18322 0x228c55087b7098e 0x143c44d459b8ed2)) (q (w 0x2b0e113889f0f6e 0x30423d815b0f19 0x155449e82350466 0x2b0c20183ff10ca) (w 0x2a84387866b1092 0x10c424684831146 0x1b742cd848910ea 0x175c38188e10e1a)))) (q (q (q (w 0x89c44f850f0ed2 0x176440c42338f6e 0x1ffc1198a78846b 0x13f454e84e08467) (w 0x29841c683530682 0x223c3cb886500ca 0x15142a385a30ada 0x2614387867f0a92)) (q (w 0x175c38586f90e1a 0x227c3db850f0ed2 0x143c5bc4545844e 0x89c44f87b70a8f) (w 0x15263b488a31542 0x223c201865910c9 0x21d22cdca010b52 0x290c41745458a8a))) (q (q (w 0x167c49085fd060a 0x9ac136854507fe 0x123c43a87ad0b36 0x11fc241848d0912) (w 0x212429f82330a92 0x1c2c37c870311c2 0x1ffc2878a790bae 0x173c113889f0f6e)) (q (w 0x1faa119c227113e 0x88c11a448381ee 0x190a119c233114e 0x8ca11ac0ed01ea) (w 0x8ce113889f0b9e 0x111229fc5730d05 0x220c451454586a6 0x13fc2868b548a93)))))) (q (q (q (q (q (w 0x89c44f87b70ae7 0x1b7455084c28b37 0x29e42cd85d70e1a 0x228c3b48227113e) (w 0x166e113889f0b9e 0xa922cfc3590c75 0x132201cc0f70072 0x88c45345d987fe)) (q (w 0x1e362a4859b0912 0x1f447481a31639 0xfcc20488650e86 0x123c3d684c912fe) (w 0x10c411188a708f6 0xeb410e878d10ea 0x1b742cd82330412 0x89c44f85d70e1a))) (q (q (w 0x15244518aa10f6e 0x89c44f8bd90ed2 0x1edc113889f0ae6 0x826113889f0b9e) (w 0x138a10ec92f0cd9 0x822111c3950722 0x23844df4209857e 0x227c1048bd88467)) (q (w 0xfcc1cd4209844e 0xe460248176844f 0x3d602a80f50261 0x8d4321835d0891) (w 0x152602f8204875b 0x80a2b9c5a31131 0x28320e4c2010392 0x1ada17aca8b05ea)))) (q (q (q (w 0x2df43b8459b80de 0x20d2336c7570ede 0x6400d4743855e 0x1da60e188d48037) (w 0x1d623c6c56509c1 0x1c223d6c757055e 0x1a0a3dbc5150af6 0x138a3ffc26d04d6)) (q (w 0x20da40cc5570a56 0xac422482f855e 0x21261888a22908b 0x219630a86291115) (w 0x21d60e182e30529 0x220e267857b17a5 0x13b2447c3110c15 0xabc409489f83c2))) (q (q (w 0x177444748a39056 0x136a453c8211012 0x18544534a0d8b82 0x145426d48a79042) (w 0x2054441881a9487 0x15940eb4a799042 0x290e2678a428acb 0x2a2e40a88c31036)) (q (w 0x8a2186c2090619 0x82447742298412 0xbae10482ea91df 0xb924b7c20912dd) (w 0x82417342e58412 0xc66104831885cf 0xbb2372c2090dc9 0x82450942ed8412))))) (q (q (q (q (w 0x2610480089427 0x3a3e1c2090f85 0x824009400f8412 0x58610481608027) (w 0x59a13ec20904f9 0x82454441678412 0x2a761048afc9513 0x293a1e0c2090781)) (q (w 0x8243ef4a4f8412 0x2a861048bc08fbf 0x2082104c2090fa9 0x1d623eac79d144e) (w 0x16a2513c2af057e 0x2b0e2d1857904d6 0x125a57ec0090dbd 0xc0e4e089210606))) (q (q (w 0x1b0a24bc0130d6d 0x24860048013001e 0x2bf6009800f15f9 0x2c3e00480130d41) (w 0x8a258ec32116bd 0xb5c0be4b558642 0x2d7e083809f05af 0x125a51ac51b1469)) (q (w 0x2d8224bc009001e 0x28d25b0ca130642 0x14c1134b81839a 0x2e9e09a84c7044f) (w 0xdea5e0c743103d 0xfac25d47f38fe6 0x525e8c7c1136a 0x2f4e0048013001e)))) (q (q (q (w 0x169a587c00f161d 0xabc415456f8ade 0x230c29685b697ab 0x155c5064bd79036) (w 0x2f664ea84f6941b 0x20524c9c9930b4d 0x2d764df85fb16ba 0x406080810710a5)) (q (w 0x1c02083c57f09ed 0x20325f0c4150842 0x2d4a406c22904b2 0x3dc09746498c92) (w 0x2f9e253870097cb 0x1c025f5c5850b75 0xd545a44bed895e 0x14b426e4b4987b2))) (q (q (w 0xf2c2b44bef8aae 0x62c49a43cb89ba 0x2fa62a78be8926b 0x1e745f8c31707b5) (w 0x24d6245893497e7 0xe425fac2f90ef5 0x16343074391809a 0x2a8e551813297ef)) (q (w 0x284a5fcc9970715 0xd1c2714a13958a 0x12943804ac58ab2 0x133c5f74bfb8936) (w 0x2fb625b8bec97fb 0x2fce23f848b17e5 0x11a6234847515f9 0xe7c1d183dd06f5)))))))) (q (q (q (q (q (q (q (w 0x2ffe2e3896e88eb 0xa925a5cb4b09d1 0xd0459e4c0183b2 0x12244af4b3d8b46) (w 0x65420484c892bf 0x1c042f189d69807 0x69c26683c3146e 0x13f24ebc3170952)) (q (w 0x2640564c058b92 0x18a42448886980f 0x25a2314c5eb120a 0x29044584c098b0e) (w 0x122c3d8847f0912 0x302e4ea8b449483 0x1da247bc8f70981 0x25e42234769838a))) (q (q (w 0x3036134820492f3 0x13d40ec8353135d 0x1241bb4c0f89ee 0x304e20289fc9823) (w 0x1f0260ac4130619 0x305e2ee860907d6 0x22ea4c5c98b15e1 0x6545d948bb832a)) (q (w 0x6544c486611767 0x29c653881309833 0x69c3128b1f08d1 0x2c7e22e8afc88d3) (w 0x306e16082b71011 0x245c60ec55f0619 0x2741144c1f836a 0xf3422e8700813b)))) (q (q (q (w 0x305c2c486e5122e 0xc34610c7c1164a 0x2f32611c7e50826 0x159426f4995932a) (w 0x30742db456589b6 0x6d60b3857b036a 0xd361a681d509bd 0x13042cec59d0bf5)) (q (w 0x231c36686d70e4a 0x309602584f8983b 0x16fa613c56b0b6d 0x9f41a387df081e) (w 0x16fe26e84db0bbe 0x13fc0dc81bf0c09 0x30ae50787f69853 0x27ac0d085c10b7d))) (q (q (w 0x143c45645bf8aae 0x16245924c2d900e 0x1f0422e8bd0964b 0x7345fe4bd1982a) (w 0x30be163875297fb 0x30c63fe850f1121 0x1d4c3af85bf0ed5 0x56c04380849867)) (q (w 0x21e5ec84f8810b 0x1b9417b830d1649 0x16fe29585be82b7 0x217a592cbb90549) (w 0x1f825dcc8850b7e 0x1a9a5ecc50f1852 0x30a60098009001e 0x21b261ac2af0fe1))))) (q (q (q (q (w 0x68413e4c378b7e 0x25ce1a389729873 0x30ee2bd857d1441 0x203a5b3c57d16cd) (w 0x8dc26e4c3d959e 0xc6c5aa4c3f876e 0x2cde28a8b3696ab 0x26d2620c411014d)) (q (w 0x12dc6144c438b26 0x2d143b24c45895e 0x2caa623c56b0ada 0x310a34bcbdb0d2e) (w 0x2d8c32e4c43982e 0x2b162958ac49893 0x2d9a4c3c4b7130d 0x14045004b678a3e))) (q (q (w 0x2f762848bdc9403 0x2a2a033c1b700cd 0xcdc5554a8b8bd6 0x2036175880c9557) (w 0xd7a0dac61d0369 0x2c5af4337866e 0x2d7e2a08be886bf 0x93a4ebc61f13ad)) (q (w 0xc5c17a424f83c6 0x2d261fb8b4885eb 0xd7a1ebc3d7138d 0x187417a435f8762) (w 0x24d6078893485eb 0x180a4b6c06512d9 0xf7427a46038ada 0x14442858890938f)))) (q (q (q (w 0x312e0e68bee97d3 0x2f9a626c52f10d9 0x14ac485449d893a 0x2f9e1e689169217) (w 0x19720cbc321032d 0x2be43ba4c4f927e 0xc845fb4af983c2 0x2edc4ab4bf7896e)) (q (w 0x18ec32186a916e2 0x1aa604c8c408c87 0x133c28b85871625 0x2c4e3108acc92af) (w 0x2dc63fd850910fd 0x310628085091001 0x31463fd850f1109 0x2cd65078b351855))) (q (q (w 0x2cda5eccbd90f71 0xcea11ec4cf047a 0x2419f4c2b86da 0x2052629c00f0026) (w 0x4ba62ac81b0a02 0x11ec3c148dd91ba 0x31662f884da98af 0x130a62dc3490bb6)) (q (w 0x11ec3c34c5d8912 0x1914219870098bf 0x13d411483650bc2 0x9044b987e503de) (w 0x133c1a484db129a 0x11c444341ef8a32 0x11ac23b8b0e8c8b 0x264e4c984c698c3)))))) (q (q (q (q (q (w 0x1f52631c311182d 0x319623f84890916 0x319e2f588eb0bb5 0x131c634c661025d) (w 0x1fc2635c48b01e2 0x212c5ce4c6d856e 0x2b7c23f8489106e 0x11ec3be4c6b98d6)) (q (w 0x100c635819118df 0xadc418882700ca 0x145c6338c5b1626 0x1d6262dcc6d099e) (w 0x2ad262dcc5b056e 0x30fc2db846b069e 0x133c28a855709b6 0x9944ea4ab59152))) (q (q (w 0x131c1f9839d014e 0x15ac012802b11f2 0xd240f7894d0aca 0xae45884cf0a32) (w 0x30fe032840315bd 0x68c47c81eb0f61 0x21a40f7802b0ad6 0x22c460c8747187e)) (q (w 0x29043b688031846 0x22da0f7cab50b32 0x1db40f788f98322 0x21a4197802a83df) (w 0x30643a38615187e 0x189c45488030c52 0x316c3b6883303de 0x191462d876d11f2)))) (q (q (q (w 0x292409a402b98b6 0x18a6032851303df 0x203a520c5d11011 0x29262e88a8b0692) (w 0x190a55ac62909ca 0xffc42488a510b2 0x164076847f0912 0x4d409784c30992)) (q (w 0x1c3433386dd01ea 0x2ad428785d70e1e 0x1b92076c62909ca 0x190e0be80f5812e) (w 0x2ad624580f111b9 0xac59880ed0055 0x1dda076c02b1482 0x17443bd4c1988f6))) (q (q (w 0x319e2c3860e98b7 0x31ae2eb850f1491 0x31aa636c5d11041 0x206a635c5d70a26) (w 0x31942234c718ba2 0x11ec0c88c5a98e7 0x281a076c0ed0056 0x1d5a62dc46b08ee)) (q (w 0x3b601580ed0ba2 0x2cc2015c5d10055 0x11c44094c6b98d6 0xae076802b18eb) (w 0x2532076c09902f9 0x2b263bc4cf0a32 0x31e604c817d07be 0x31ee2b1834f09c1))))) (q (q (q (q (w 0x2a9a63ec5d11025 0xf7427e4c7f88d6 0x2fe43314c81960e 0xacc164883297f3) (w 0x11dc5e94c838056 0x11dc57e4c8588d6 0x133c0e789a4990f 0x116e248845a9913)) (q (w 0xb8617082e30d09 0xaa171c8c716e9 0xae6418a410566 0x231c2388c731025) (w 0x1f7a520c0f70e06 0xa0c5eb857d08d6 0x133c5f7834f0c4e 0x17ac2758a8b1036))) (q (q (w 0x6444094bd789ca 0x4bc23d877b08e2 0x17445eb870f0cce 0x1b7a639c02b01ee) (w 0x15ac6074c8381ae 0x111c36687250bf6 0x133c238881318ca 0x1744407852701ee)) (q (w 0x278a607cc730056 0x2bf40c88c17156a 0x11c423584771026 0x208430a847b0ef6) (w 0x175416785d1181e 0x24ca4f1c02b053a 0x17fa55ac48901ee 0x4ba607c64d0e4e)))) (q (q (q (w 0x2ad432e4c7391f2 0x241461088b09917 0x231c59d830116ea 0x3dc2f5865d1196) (w 0x11c44438c730fca 0xae01589e301ee 0xac4f1c6251751 0x2cee6078b3a8057)) (q (w 0x316a5bac2e30cb9 0x1db246fc8df182e 0xac607c7570ba2 0x188e3118ba898e7) (w 0x1d8c2448ab11689 0x2ac60158c730c46 0x1b745898bcd0ed5 0x2e843af8ab10e4a))) (q (q (w 0x31cc31187630c4a 0x161c62d4ab18056 0x281a62dc47f144a 0x1dc4235847712ae) (w 0xae0158c731562 0x221a558c50d0b45 0x4c19c4c738ba2 0xd441a783b9001e)) (q (w 0x3242e888b6991b 0x1a8c1a14c8f8056 0x13ac2018b169923 0x324e23d877a962f) (w 0x204c6498c651359 0x31ac38686dd08e2 0x323c40e88090566 0xd4c5a94c9589ca))))))) (q (q (q (q (q (q (w 0x6ce0e181b296a7 0x111a0e1cab50e05 0x31940e185d7183a 0x3dc40d84711026) (w 0x13945eb8a488387 0x1c0c55a8c749493 0x70e0e185991492 0x20740e18a4118d5)) (q (w 0x70e2728c95191e 0x317a520c48912a5 0xac3118a498192 0x1b5c5e64bd78386) (w 0x32415b8c6e983b 0x812632c02b0386 0x193418287690ffe 0x111c31d86cf0c8e))) (q (q (w 0x19dc35588b906b2 0x122414e80bd01ee 0x3dc49980650a22 0x11ec3bc878b0912) (w 0xb2406280cb0192 0x2e8462b40cb96da 0x70c5eb80cb0c4a 0x2c4c632802b0192)) (q (w 0x100c49b40cb8386 0x14441c646478912 0x24de29184f08f17 0x324c0c88647101e) (w 0x204c15b880901ee 0x197409946478c46 0x191c589881a97af 0x6ca065c0cb0386)))) (q (q (q (w 0x22a20d9c29d017a 0xe457241c38ba2 0x1e52323c0bd0fe2 0x3240658ae588f6) (w 0x2b740994c658056 0x122c032840318d7 0x1de43c180f10316 0x289263ac78f0ee6)) (q (w 0x3212512c587096e 0x2896512847b0192 0x6d263ac2c918e9 0x1ddc3c38c750a3a) (w 0x18445d08a2508f6 0xac064862318ca 0x12dc3ea41b5991e 0x5ac235847715fa))) (q (q (w 0x32e0da80cb1042 0x1e7423889351025 0x321a065c1b50196 0x124422347d588d6) (w 0x169c2a9853e8923 0x1aec3ff83fd0b52 0x154e0658c0e8a7f 0xc1429f4935856e)) (q (w 0x311c54b8601144b 0x6dc5e686db0df2 0x18ec28884890ece 0x24fa066c0cd036e) (w 0x1d3406680fd03be 0x23841ec80f908f6 0x1d8c3b58489118e 0xb243aa8c1d0c46))))) (q (q (q (q (w 0x1dac31187630ee2 0x1d5c01589350eb2 0x1d7a015c5530196 0x32c2a9802b126e) (w 0x237a015c5531626 0x1dac20188f70c2a 0x1d7c311876318b6 0x154c01586111742)) (q (w 0x3362a98b130196 0x29a2a9c43316ad 0x17444294623812a 0x3f607e8a1e8ecf) (w 0x24f246fcc731025 0x155c1a4852b0e72 0x23de25b8c7e8e73 0x307a49ac1e1127d))) (q (q (w 0x2e4c630415b82b6 0x17744f54937862e 0x17cc19a84ba943f 0x237219ac60d08d6) (w 0x237607b81910192 0x5e40ba83ed0971 0x12e62d986d687db 0x2c4e3f68507186d)) (q (w 0x5f2607c7e51841 0x25c63c81751292 0x8a42c183349293 0xba43de830d04fa) (w 0x12fc4f582f305ee 0x30da19ac5dd0886 0x307e07d87ed1192 0xbcc60f82bd100d)))) (q (q (q (w 0x26842bf8228983f 0x145461c81a10b6e 0x307c44b8557099e 0x307e41082f30fda) (w 0x2bf411484af1639 0xbcc17b82e90f7a 0x11dc50f83171726 0x11dc60b8ae6943f)) (q (w 0x287e18b8a1f08d6 0x22ea58ec0f71175 0xe2c07b86b50cce 0xafc20280630ee2) (w 0x1382610caad0e96 0x23bc0e88b039606 0x171462588071842 0x155c4f583570b82))) (q (q (w 0xbcc3f68b13186e 0x11dc61d4b139042 0x145461c85b708d6 0xbcc58988970aae) (w 0x2c4e50f88210fda 0x30863a3806110d1 0x82617b830d0411 0x276a61bc4330b99)) (q (w 0x2d8c5eb49db8a5e 0xc6c18f82909877 0xc7e5fc81348637 0x25b24ccc9990715) (w 0x26ba5bac0f716ea 0xa8a4d7c35703c2 0x9f45f54bf98602 0x2ab213ec2e90dca)))))) (q (q (q (q (q (w 0x63c3d4874111de 0x2662623c7d30306 0x14541f9887f06ae 0x20ac2db85bb01ee) (w 0x311c11482af0b0a 0x19458181d10fa6 0x11dc59f82bf0ec6 0x144c2e085c50bbe)) (q (w 0x2ee44f58c390342 0x1e1c3e9859905e6 0x2e4a5dcc55708f6 0x11dc59f4b93862e) (w 0x2c2c3724c4788d6 0x63c5e44b0b8506 0x305460b8c469897 0x192262dc88b0fa6))) (q (q (w 0xd5c3244c6583c2 0xdcc27e4c7383c2 0x229a0f8c58b03e2 0x3dc61d48a78ba2) (w 0x31d61dc833c9877 0x2fa4433850510c1 0x2be61848af897d3 0x197427d88c716a5)) (q (w 0x3dc4d3813303b2 0x2d4e2858c72934f 0xcd2643c04902f9 0x307c3da4c8f943e) (w 0x16642218b1313a2 0x1e240c887649627 0x7ac0c3874c983f 0x6443be4c958986)))) (q (q (q (w 0x174419a4a27944e 0x323a19ac807126e 0x323e14989378b32 0x32543a781910ee5) (w 0x1d4c0c88776992f 0x2dde2448b768eef 0x25e455a81fb17ad 0x25e61798b3083f7)) (q (w 0xbcc57f8c39184d 0x17442eb87ef09fe 0x155c26186d90e0e 0xafc5984bd78f72) (w 0x12245eb81910eaa 0xcd623d8779066a 0x24de2e889371041 0xa4c6478b13105d))) (q (q (w 0x90c0104937926e 0x9f457e42438156 0x1ef2589c2f30f7a 0x16ec61c81b91606) (w 0x17042e285fb0ad6 0x11ac2ab8b1313d6 0x13041f985d108ee 0x1c0c38688e10dba)) (q (w 0x24de49b84890bae 0x155c179823d1029 0x30a42be85b6847b 0x8f42df8c390fc6) (w 0x2f6423584770ba2 0x24dc27f85090a26 0x237a11ec557066a 0x8f43fd85d51772))))) (q (q (q (q (w 0x130c0c3879a847b 0x1f0c04d8020866b 0xc342c6860c8137 0x1b9246fc2f70dca) (w 0x26e17b82e90136 0xcc217bc19117c9 0x24de1678317033e 0x1ca2589c0f7104d)) (q (w 0x2a1a598c74d0326 0x2cc65988191032a 0x151603d85450735 0x2ee611e82f318e1) (w 0x2f5e3e181a30485 0x2bf25ecc2f317e9 0x237e17987bd11be 0x1b74261847f0ba2))) (q (q (w 0x2f9628785d70e1a 0x1d2c174809917ad 0x2f943f689d11442 0x130c26483f30812) (w 0x110c2eb870d0dba 0x11ec23584770a1e 0x1e724bcc9791772 0xbcc46f8afd096e)) (q (w 0x11ac2e88bd9030e 0xf7c32748df88ee 0x1ed404b809b0626 0x64c0c387710e96) (w 0x288417486e50322 0x11dc46f87ed0f2a 0x25e40c0847b08d6 0x305460b8c608137)))) (q (q (q (w 0x24da174c7b9100e 0x18342b585a504d2 0x1ec1cd464f862e 0x325c1f2834911bf) (w 0x110c0e3872d0f4a 0x13041f981870326 0xcec1cd493788fe 0x4c50e8a0700f6)) (q (w 0xee40078009191a 0x100c49b84b7188a 0x64423f84c107e6 0x2d0c30649378326) (w 0x193c3cc8c150662 0x15340c38937111e 0x11ac23d89170ac6 0x305a2b1c1810bba))) (q (q (w 0x321460c864f982a 0x2f422b1c47b0ac6 0x8f422187e1143e 0x1e645e8488f8ba2) (w 0x11fc24588570886 0x175c38686dd0986 0x215e174888f0a1e 0x24de24582bf1929)) (q (w 0x25e60c882bf0cd9 0x321250ec5eb0ee6 0x15ac0c8860d096e 0x9a415f85a516fa) (w 0x24dc50e83170662 0x1c2c36e86f90ac6 0x15342ea85d70e1a 0x143c2e8847b122e)))))))))) (q (q (q (q (q (w 0x60404d82e9111e 0x30c31d409b90ae 0x20dc17b89b3018e 0x12041ff86bb055e) (w 0x1dc426184c9090e 0x1c3433386dd057e 0x216445285d70e1e 0x208423d8795115a)) (q (w 0xba661682e90ba2 0x208423d89790f29 0x26c17485d10bd6 0x1ec1d1409b847a) (w 0x15161a4854485d3 0x191a2b1c9770e19 0xbdc07c89890032 0x199c46386dd0266))) (q (q (w 0x1c3c381870d0c9a 0x3e607b829d0912 0x1b34392859d1271 0x3dc07c85d7088e) (w 0x3e62448801162e 0x1de415f8755186a 0x16762e887ef08f6 0x191e2e882bf1035)) (q (w 0x7ee24480f703f5 0x175c0fd82af1061 0x1dac2e8881b16ee 0x8f404d859d0c8e) (w 0x122411e859d0a8e 0x6445b541fb8136 0xe6a2a3c6470ed6 0xd2403d859d92e2)))) (q (q (q (w 0xfcc15f880f0e6a 0x215e24484c10812 0x215a447c2bf0f79 0x1c3446386dd179a) (w 0x247428785d70e06 0x64459148578ba2 0x8cc60f49178eaa 0x12242fb802b08f6)) (q (w 0x840298c0c8057 0xd940e081d1073a 0xd2404c8c770a32 0x307c55a875f140e) (w 0x289c0c084890466 0x130464b83f3055e 0x11ec23584771662 0x19fc36e8bcd0056))) (q (q (w 0x175c38787030e1a 0x151c42b89170a1e 0x26c244823d0bd6 0x784592402b83f6) (w 0x1fdc1f985448137 0x31f20fdcb17098e 0xe7a2a2c02b05e6 0xac62d454786ce)) (q (w 0x68c349813290af 0x15b404d46938302 0xa945e3844a8137 0x2d8a48bc4cf01ee) (w 0x16942b589170bf2 0x231c387864d0a9a 0x175c38586f90e06 0x169607b809b10fe))))) (q (q (q (w 0x17c19882750e81 0x74410288ef0452 0x17142f08b030382 0x21fc26785a50bea) (w 0x27a43d486930136 0x19fc33387d301ee 0x175c38188c70e1e 0x204c45182bf0ec6)) (q (w 0x1a4c5fc83308137 0x193407b89e90f52 0x1c0c463870f0cce 0x228c15f87630bae) (w 0x1744409809b04d2 0x8f44428c510ff6 0xae01588570a8a 0x25404dc32d0159))) (w 0xffe1ff84c0847b 0x22922a2c0590fe9 0x5a594a2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194611138482535448580),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,10920940888539839766533),(16,515044718053547161499015979150),(19,1044949476249747589),(20,7674566192526900969608),(21,9445872499601592754263),(24,9187550532977523703905),(28,11437373169105750794247),(31,129659876868988179732037639),(51,21761550277852453192908804),(66,386578382675321619935310031556661039235089),(67,76775645027646455489609894),(68,5030552625516973389041000359534712),(70,72845344589573134576918664),(77,9482563290579864764552),(78,6862963503626974257287),(90,8191075032088595030158),(94,1491011),(95,8228180212511533465736),(101,9335092931777203462169),(102,1139537711398584407),(103,103915996545052),(104,64987400661665223802036359),(106,968373436358566035),(118,67103020796430335752716433),(122,9334903770697719488655),(124,326698988608178038631100915794144705880089),(126,1396163716931985415),(127,212945636025492529259076435972),(128,9150301217023463555192),(129,9150409303414520447096),(131,8892375605650314879142),(133,238048428613654),(136,100615985537171),(145,963870386419851397),(147,11437260579115603533845),(158,132506654916774),(159,314470926191642825358326612016),(162,8560329692229227577479),(164,9445818463007429755049),(165,138003609215111),(166,14094540948),(173,9445881522748665946274),(176,4888600521324470866560491344502919),(179,1148550411634221218),(183,14094114949),(196,711654505246302225),(198,711654512695975969),(203,42373645600374282755757428710665502862),(208,1153060609002537147),(212,13909313446075121041416),(217,421967749017621098016838501415330152333316),(218,76473081297118850762317849),(219,548888),(225,136355548889141),(227,1008928926440472734),(228,732948758678933967724783665156),(235,810742502202318980),(243,886453928013460628651850924038),(245,1585320400987086873),(246,8560329705974398263431),(247,4464580457792821952520),(248,1040455772629491847),(250,819750800968704134),(251,1035927981531660455),(253,3925396689136228995920081917208574237679616032),(260,1148557009375174818),(266,1751958533056086060),(270,24093073512),(273,1062960026334036105),(275,905332389906620425),(276,102266259734690),(281,1860056472676524126),(282,15089828501747556081668),(286,77681158476437948933931143),(289,515044718533180521813973803150),(290,1153051809486839968),(294,210015244132399),(295,13208337187765825708079),(296,170427993677839),(297,71939277553794800009076881),(298,1616862092798517342),(299,128452426897000134244352014),(300,1148555905367113890),(301,77380144857966262831538351),(318,633901773564598933446817456290),(319,72845455256526777146785932),(327,1585320400316342304),(328,837769598330101906),(340,62870046267194771252543621),(341,1337629569448730662),(348,2548009),(361,1878035133500973082),(362,69521425950599287018160262),(363,549711269803552101045015560334),(364,124258908332187),(365,999917328669024391),(366,75564874335441879278280861),(368,14905446626656480772125),(369,1860056471602651158),(370,103915996954786),(371,103915527094429),(372,8560226109437798195345),(373,851279847053607069),(374,1139514621721690274),(378,9408924967158731235485),(379,84628386433217747979804692),(382,1148548761762906291),(385,144295676237479092629783422816950273032236),(390,140200551743650),(396,1148522920622260386),(397,9408699764088759378066),(398,8560329696077853819015),(399,257515709381291294091886362632),(409,80273342496835),(410,106391670943718207530532893),(411,262474119257666047147497807878),(412,887298196832829572),(413,896305396087570564),(414,950348591616016516),(415,124804368744580),(417,178125984538628),(422,1044959371854258309),(431,67103020661321796974485639),(432,12027736550504854511622),(443,963883583378350214),(444,1035941177416278150),(445,1035945575865442438),(451,9445818463007429746864),(454,99135754491495030840434713),(456,8191250673024489439367),(466,15053020595190753755202),(468,923326993851793540),(470,1012738319093439244299231444996),(471,932334193106534532),(473,1035941177416278159),(474,986377388634980484),(475,8707908162161353261224),(476,119860593524899),(479,15827792847988184350732),(480,9187518998432269648040),(485,76171182117836390177013924),(488,138554573168781),(491,188022327484495),(492,15237582624165011775561),(493,1148555360644874430),(502,5152286702359477369278495146066070),(511,1585329197751713869),(512,1585320400316006417),(517,6815127335798129937043953392230409),(521,17114833069),(550,28412966809682178847457300),(557,1891581668591591450),(562,1157509226941284488),(564,76473745582594431814721588),(570,70126184003803232857030790),(577,11437445244293988294681),(584,1540300897656692758),(585,9150490359409638965264),(586,1540300897387798553),(587,1135026966690889852),(590,9150598493085333971064),(604,1589827299619561545),(606,122060489285782),(613,38387453493361538668937248),(629,206716307120201),(631,1080995317846433966),(632,16980582632),(633,138553499181212),(667,1585389670891126816),(671,4416048466056957611287766147088211074752135209),(674,10330361346456203501573),(675,8560221605838170685575),(676,89464347790445215033270289),(677,11474370266987869290534),(681,137454457413810),(682,37480722203628425615786028),(688,633898146676441616215547707565),(689,207264452165712),(690,76473118397796776538341508),(691,1017926228882333860),(692,1135039063399170220),(695,111225344837137533896097839),(697,111230030337156604477898832),(698,1720444883556900943),(700,13503584176538181550126),(711,1144046262788341966),(712,1144046262788341934),(713,1080995317645164718),(714,1144046262788145326),(715,1144045712428351662),(717,76169742915970285777748092),(718,846813858430293966681604366423),(719,119989097659022580941733892),(722,210023767433310),(729,1860043277261791305),(735,9445872508949656731810),(748,1585329197751574560),(756,1144052860663316666),(769,38387564205356127059689510),(770,1139543212446990500),(780,140204444541153),(785,62870046294216368882516103),(788,4464440851152645595156),(789,136905372795105),(794,1751936540138848260),(795,67102393472023290916814995),(796,1769950938648330244),(797,1787965337157812228),(798,3579091706258489769992),(799,14352044320389790793794),(800,1823994134176776196),(801,5131999332532265356726569031352465),(802,139104864895072),(803,131951663980656),(804,31435871731111196889497625),(805,1148548761762881695),(806,3547447),(807,1153061709319626914),(808,14499618272979467206722),(809,89464347903039054343864345),(811,3547409),(812,127008492937417),(813,572010485298741280),(816,2892057),(818,3514649),(819,3547417),(820,3416349),(821,3547421),(822,684616420914790424),(824,131957436235919),(828,2892073),(829,3481897),(831,3547433),(832,14942340130748496445506),(833,1783483730447679532),(834,1819512527466643500),(835,3252551),(839,3416373),(841,693314127786279090031830442006),(843,38387564200847577482453033),(846,99136086609449551411879944),(847,80273342496875),(848,756685010740740136),(850,14462706768234515324934),(851,900800198816596040),(852,62569327476838052316414088),(855,34155733401243940500439048),(856,139654889193525),(857,2941257),(859,1134987379439861884),(860,1143994578694602878),(861,14610298737421724516418),(862,1080944183911415920),(863,963850593599782998),(864,819735405523927094),(865,1035908187637710950),(867,1044959372122824868),(868,3449175),(870,3514711),(872,684627416702812184),(873,197366028484630),(874,1008886589873487968),(878,3514721),(879,810728206269186100),(881,3449191),(882,139100905914530),(883,3481959),(886,1585336894333083680),(888,657604719426961424),(890,3121521),(891,13614165527149926465544),(892,3481969),(893,132506252288136),(896,1117012568181407864),(899,3449209),(900,130857454854342),(904,210560637919254),(905,69824827285535),(907,127558517104804),(908,756688860038086696),(910,227064117452910),(911,8855473082259450224692),(919,16980582601),(920,115461677079162465094197310),(924,139104395796628),(925,118211594469399),(929,138550612820022),(936,633902075796053850299794063534),(941,1148550408748392593),(942,99136086640987943144554504),(947,1116972980930379829),(948,421971238626495623837783361260723659489286),(954,13208440776058034642985),(955,734172511369699361),(959,8560307171481238175876),(960,31435650338658765123092488),(965,99136086532888357612363801),(966,1139534963693428900),(971,130857387614409),(976,140754200436937),(977,711649014467035166),(982,83566508015640),(987,140203907670214),(989,7932915186250788618268),(991,74960817064825511073480744),(992,1153061709319749822),(993,102266460979345),(994,8560239617486827618436),(995,14647012062339038109700),(996,118210788761747),(998,14942159953224739758086),(1000,12987016787982039621649),(1002,139102046814260),(1004,4685981958661636341798),(1005,108203546837467972772487209),(1006,1720444883154198590),(1007,981897982156251301),(1009,1035937876733272169),(1011,900803498021822473),(1013,1396172513025007638),(1017,77380661420840224095264902),(1023,14610330271413866733609),(1029,13490135187),(1030,77075699505508196780597405),(1036,1139543210366369956),(1041,16980582641),(1042,1720497661725778023),(1047,139650124464182),(1053,3023129),(1055,7932901679850289528979),(1057,1116994974048518160),(1058,98967322140813),(1059,210560168017942),(1060,140204712902839),(1061,105011816611870),(1062,66525352976425),(1063,77078171589914098054824056),(1065,1116972980930379896),(1069,13490364563),(1074,141304223744096),(1082,11363433064927097757716),(1089,140203907670182),(1095,10939998260),(1101,544992736026689568),(1103,108202919607636518030991401),(1105,123151745204276),(1107,9335052399378812575798),(1114,1540287703718486089),(1115,139104864895004),(1116,99136086609449551411879961),(1117,10330613552982870114321),(1118,936859236700397701),(1119,968387732828315783),(1120,3579060201952221798408),(1121,1067452076055724084),(1122,1148536116574019782),(1123,3383639),(1124,31133308234815862091358230),(1125,3383607),(1126,2547993),(1127,2287643980713353723924),(1128,1720444883153903647),(1129,1396185707164590121),(1130,421971238626495623837783320726126714732548),(1131,10330307299411780313096),(1132,1153061708313116883),(1133,1265559328744988697),(1134,29319919505384022590332953),(1135,7674750867053080682641),(1136,3383679),(1137,689133764974657566),(1138,8191322758109539254407),(1139,1013428127551529110),(1140,115462211281029),(1141,141303955292256),(1142,1134995625105686558),(1143,105014904504479),(1144,1116981226327769118),(1145,141303955308668),(1146,10268639272),(1147,9408979024652004483192),(1148,9335169459981828497433),(1149,139104932995273),(1150,10330568524683647590408),(1151,6641503475754548494366),(1152,1153061709118423199),(1153,1153061709118365855),(1154,141295700902008),(1155,1049422284114690072),(1156,127556839325832),(1157,1139543212044132548),(1158,1062973770363863209),(1159,29319919505397767626555414),(1160,1585320401456848921),(1161,8053391384),(1162,12147032088),(1164,1585329197751713865),(1165,1153060608666992819),(1167,1143998427991883828),(1168,1035947774888738918),(1169,896315842521899142),(1170,7933005284632488460420),(1171,38386973864497125079121951),(1172,9187550532977523703934),(1173,193529012559904),(1174,968389382095757447),(1175,3383655),(1176,8560226109437798293637),(1177,227055460081686),(1178,1860043274644168726),(1180,4685909891720205828118),(1181,14430011540),(1182,14094508180),(1183,227052842434582),(1184,8523395679379461947524),(1185,14899929238),(1186,138548666081304),(1187,138550679355445),(1188,345764107516461582118808967110381446242440),(1189,5152286701149998147341654684778638),(1190,127558517072036),(1191,1017933926738911410),(1192,138550545940504),(1193,226505905651744),(1194,188572754493472),(1195,140204444541135),(1196,572010484829044768),(1197,129757943185445),(1198,13490094227),(1199,4685981958111478079561),(1200,3449161),(1201,2892105),(1202,31435650338658765257310216),(1203,257520848090832965900962103304),(1204,1153061709319880926),(1205,1585389678407458848),(1206,84628017435285879810891796),(1207,9298240004618700030148),(1209,1139538264241840329),(1210,194072325898302),(1213,9445818464106941358256),(1214,626461136084909589234153734276),(1215,1585329197751541792),(1216,1337586683192967176),(1217,89464679944432381115809817),(1218,3514697),(1219,9408771818932743168154),(1220,12987016787982039646225),(1221,4848070369274782622717381442863238),(1222,14093884489946423025695),(1223,127558515990565),(1224,99136086640987943144570948),(1225,279807698175895012607363776544),(1226,2576145826757475129042745399255088),(1227,3481929),(1228,257515709381291294091886379016),(1229,1481701871268823048),(1230,154487893917728),(1231,3579028655863706583048),(1232,1139538264241643693),(1233,93695551328666361425813529),(1234,127558516768901),(1235,4827787959666002072814074915397640),(1236,11437553313091718209561),(1237,1337586683192983560),(1238,1585320401456832537),(1239,3800421132487614603286),(1240,7895855029175781105673),(1241,10330424401798990340103),(1242,1153061709319880894),(1243,136903559659574),(1244,10330505461644010881029),(1245,10330505466592283009046),(1246,9408965508355497320607),(1247,1720444884228038750),(1248,2576128490155799620174094440783916),(1249,5679624391829790533496166651469832),(1250,9371909852130196578344),(1251,8781695141208057848015),(1252,136904701427878),(1253,1013428127752904902),(1254,1396163716931960851),(1255,14430027926),(1256,1144031963700273247),(1257,2150098843603716468584700197396484),(1258,1144046262788087982),(1259,1148554259522117752),(1260,8191210140627843072027),(1261,17114800329),(1262,172884213875445638383925584918761343156265),(1263,9445746393866908729503),(1264,9445818456958974943392),(1265,16980582631),(1266,129757540024453),(1267,1044962122310148135),(1268,1540300897387995167),(1269,1153060609606951100),(1270,8855401035659521876039),(1271,1044962122310688903),(1272,115461875736729),(1273,130857387475110),(1274,1153061708313157822),(1275,118211594215559),(1276,1067447680156934276),(1277,1017921279804940452),(1278,99135754491495030840434705),(1279,14094467093),(1280,111225861422538290866479152),(1281,138553498476640),(1282,8855121781692070961176),(1283,981897982155882520),(1284,633902378359536630985406341254),(1285,9298239956233342033961),(1286,1139548710609158340),(1287,1080973869852729385),(1288,138004548583588),(1289,77380661380303426583543967),(1290,7674777890300112208007),(1291,1148536116574019785),(1292,77380661434360918045065336),(1293,9150589481488032718968),(1296,1144034165945630846),(1297,140204712902846),(1298,36176269033938596751669380276946625124369827291177),(1300,88521222373392),(1301,1396149973036556313),(1302,1153024870512328767),(1303,968387732626989206),(1304,9150553421901131186296),(1305,140204713017532),(1306,127006747730084),(1307,1153061706366836926),(1308,9445881487010175377565),(1309,33853833920188962826453008),(1310,1396185707433091110),(1311,1148557009375576286),(1312,1855552871975280672),(1313,132506990731460),(1314,14899929111),(1315,31434100668023791245508616),(1316,9335061360393679216661),(1317,9298163434072474353694),(1318,61147003104704681136571173945312116802),(1319,1013429776953188487),(1321,141295700902000),(1322,4464580457792821968904),(1323,127557309112518),(1324,9445881516150925017278),(1325,19932323944),(1326,122060220211335),(1327,9408924972110828986569),(1328,99135754491495030974652441),(1329,108312969494662),(1330,99135754568056224505602065),(1331,14429184023),(1332,9408965510005369061566),(1333,127008023060630),(1334,9297974246605583335548),(1335,4464580457792821968916),(1336,257506036793989630105254789128),(1337,132505581248713),(1338,118207567093831),(1339,118210788319255),(1340,6641575533350331662388),(1341,77380550740367529594552350),(1342,1144011620587798544),(1343,1396146123605008409),(1344,139098824359964),(1345,9298167939327006572692),(1346,72845418376549429549342860),(1347,79173158928400),(1348,65894390187793823386845316),(1349,9334935305787561263156),(1350,1589788262325731336),(1351,8892375605650314944687),(1352,981902380337037398),(1353,31435650401713008532815880),(1354,1148548762098712766),(1355,1720444884026613847),(1356,968389382095954055),(1357,122060220711062),(1358,77380661434355418943291554),(1359,74961333834901890245099640),(1360,77078245444448234050519202),(1361,257515709381282286892631638024),(1362,1153061708313116831),(1363,1139547059797999736),(1364,89464348038150891455676424),(1365,30830486416546749686530052),(1366,9445818437715709124753),(1367,999917328870793417),(1368,111225640025578960065265737),(1369,38385424085766964454301704),(1370,15237582615368918556697),(1371,9150670547930928717944),(1372,1400689309610598431),(1373,4685909874125201203225),(1374,8560329696078257004740),(1375,8892402627796626940069),(1376,9408961006405741690977),(1377,61151911480016112704235382378603331625),(1378,132504910110884),(1379,122408425186410819356295234),(1380,119688342092277903713206338),(1381,118211593429015),(1382,140754200436967),(1383,140204444623049),(1384,123709488226502),(1385,11474018942780788867080),(1386,1148557009912176828),(1387,8855446076609772716231),(1388,999917328870326343),(1389,999917328869679127),(1390,1265564827913945120),(1391,29319919473846178935898120),(1392,1040449725516660871),(1393,99515802632220),(1394,139654956302364),(1395,1080983771162443888),(1396,279807093712985205292776423456),(1397,118210990350469),(1398,968389382498754719),(1399,237501021814816),(1400,70126220951332925597876358),(1401,115461875736723),(1402,77380661420845722727334094),(1403,77380661434356521609445582),(1404,38387564200826135596228630),(1405,139654890217658),(1406,981897982156111924),(1407,572017632325910560),(1408,4685981958111478136864),(1409,8707881119672935268516),(1410,7895918079571503816727),(1411,1144046262788169902),(1412,846776247694688413),(1413,5192923329041194570882719658877090),(1414,7674638256168252850309),(1415,981897982156013608),(1416,140202431144134),(1417,7379517332449589927959),(1418,1076488417469587590),(1419,4464621025928227135520),(1420,12986944728737324990481),(1421,12986944728737324933137),(1422,84628386433217748785111057),(1423,1004415980292964404),(1424,9445818460806795862192),(1425,139099495530524),(1426,4058752127205888016406),(1427,63778253305456582278062212),(1428,1319590975911280644),(1429,14093884491596093440062),(1430,34156213156237183216386080),(1431,111225344864159682557190192),(1433,1085495068713197741),(1434,1080973873006977129),(1435,132506990731428),(1436,129757943226564),(1437,4685896380920115945497),(1438,911199133069215622283706105925),(1439,1008926177124515936),(1440,12618036868861838041110),(1442,136905171460193),(1443,1540282755446136857),(1444,38387564205347329960124424),(1445,4685968447862754230310),(1446,118210789040263),(1447,436899197472735254),(1448,262470492037476332790507159556),(1449,3800421132487614603289),(1450,1148522919883980959),(1451,137454457340082),(1452,1585320400517308441),(1453,10330415389651731947542),(1454,945861452287701426506088300596),(1455,309519165997544756919495245870),(1456,633902377326244210292368334998),(1458,14430052500),(1459,1085494518957596873),(1460,9408884439714182586569),(1461,139104327958556),(1462,9335133426783810166805),(1463,9445881521099398504670),(1464,8486511172590022500448),(1465,17181909233),(1466,314466089639674506419445637140),(1468,544992736026804256),(1469,9445881514501254799550),(1471,1135039063399170237),(1472,127006747828393),(1473,12101681162681919782980),(1474,122060489285767),(1475,1139523969113849880),(1476,4464607518978239553577),(1477,31133418915280303409061913),(1478,34155991763769906499420168),(1479,1585336894332600351),(1480,923348437818704008),(1481,1153061708514320543),(1482,945868635180155013),(1483,9445746397715132317841),(1484,17181909193),(1485,549710364806472495737670254724),(1486,1148557009912316094),(1487,118211594543254),(1488,140754200355017),(1489,140204444549345),(1490,1044949476249747592),(1491,58491711386937065727840588273484505108),(1492,17181909223),(1493,1396185707164459033),(1494,1720444884026662999),(1495,14899929286),(1496,122060220809351),(1497,10330613552982870097937),(1498,8744680027829260558468),(1499,119687567288493311217205314),(1501,999917328669073543),(1502,20871848040),(1503,14899929223),(1504,138546787041332),(1505,8523395679382683246727),(1506,17114800359),(1507,1071983720074371111),(1508,10330505461644010897425),(1509,14093884491596093464663),(1510,12987079847173117632585),(1511,1860034478551121945),(1513,981897982155915292),(1514,123157449801782),(1516,139100904914972),(1517,1396172513494884393),(1518,89464975227449398050234376),(1519,4685981958111478079520),(1520,9150598490336890331256),(1521,1035949974515990728),(1523,1153061709319610556),(1524,1080990367828746281),(1525,77380144848943670346776751),(1526,9408956492908697215096),(1527,1139543212043870372),(1528,1148555360644874399),(1529,631424987086559104494945886260),(1531,1148555357825917087),(1532,170437120548886),(1533,9408956494009484279928),(1534,1139543212379513001),(1535,9298240004617693397188),(1536,170435509936150),(1537,1585329197751148561),(1538,1071983718196207782),(1539,62871780364728738858016904),(1540,9445881522747994783951),(1541,76775977105068577468563553),(1543,77380661434360919722803320),(1544,963883583378350223),(1545,99135754568056224505733137),(1546,140204712648866),(1547,1153061709319626942),(1548,16979877916),(1549,16710549556),(1550,15200689136018263826505),(1551,8486204919017993150497),(1552,9150485859658302169097),(1553,9445881522749135708280),(1554,8560329705973257265287),(1556,981897982156275784),(1557,8523301094991194112132),(1558,9372026945722454581353),(1559,11342733336),(1560,8855473075661977755750),(1561,633901773232341336545229864984),(1563,137454121869490),(1564,9445872508948784226466),(1565,3210012722241076404232),(1566,9408961006402317910068),(1567,279803768797938268057018507284),(1568,1080956277666685031),(1569,77380661434356521609183406),(1571,139103254986848),(1572,1265559328208117785),(1573,10330505459994743455761),(1574,1144051210187161672),(1575,154485075001366),(1577,124809201172684),(1578,8855473082259047522356),(1579,139101643276316),(1580,1157564208026239172),(1582,1585336894333050912),(1583,139103254085660),(1584,139102046715944),(1585,1153061709319626935),(1586,31435871731111196889522201),(1587,9408965504507206820030),(1588,1589788262325731348),(1589,29319919473846178935914504),(1590,139650057355385),(1591,139100435169308),(1592,131953475919984),(1593,31435871731112846156963865),(1594,65894242622850078675615876),(1595,15503794340),(1596,512564606734553706001419346056),(1597,139103389196452),(1598,123157382897760),(1599,139104865599608),(1600,628946084029563747881694118054),(1601,6641535013599545688116),(1602,139102046617628),(1603,67102725648525156399890567),(1604,127558852354181),(1605,10367642179909596930073),(1606,14631420101),(1608,213310356627460),(1609,139100300935196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539998,get4 s2539998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8cc3fe82af0199 0x7ec3aa80f90fe2 0x231c36e89890e66 0x201c2eb87030e1a) (w 0x20042218615138a 0x3e625f802b0c4e 0x30c40fdc4cf18b1 0xd2407c84ff1882)) (q (w 0x18544e28b170fee 0xac31388010886 0xcda07ccb23097e 0xf62228447007a) (w 0x1a741c2805d0685 0x84c2aa405d8806 0xd5c109cac30af2 0x194435186ef00ba))) (q (q (w 0x100c52685430c7e 0xfa41968b0c80bb 0x8f41cd86b906f6 0x67c1a4880b00f6) (w 0x18544e8886d0e96 0x226c1f98409066f 0x294c02e844309ca 0x261438586f90912)) (q (w 0x12042f585d70e1a 0x4940db8b79090e 0x84e1098a4c8af3 0x1d2c28c834905d1) (w 0xba630a833710da 0xba219bc5190745 0x15e410983f30812 0x17422186510dde)))) (q (q (q (w 0x1224243848114a6 0x1be409281b716f2 0x175c38689850e16 0x185445242138bd6) (w 0x2de424482130af3 0x2614426805c8427 0x175c38586f90e1a 0x1541d68aaa80bb)) (q (w 0x112409781330186 0x151438188c7046a 0x1561d2870f0cce 0x15405e884910b1) (w 0x1744336805d0af2 0x1224243848114a6 0x17ac1098b7908fe 0xabc41340558bae))) (q (q (w 0x21843af80cd01ee 0x84e30a8ae480bb 0xac02a8b790912 0x294a02ac0f9097e) (w 0x15426184890bb2 0x17ac2eb870d0dba 0x7ea02ac4bf0056 0x7ee59a8c310692)) (q (w 0x154284862709fe 0x15625f802b01f2 0x246207cc6270c8d 0x175c11ac70d0dba) (w 0x138c267853c874b 0xd042a681c109c2 0x18c4fe85a9040a 0x3e21d6c37d04de))))) (q (q (q (q (w 0x3e625f802b074a 0xe962e882bf1041 0xac30a80f90912 0x2d1c41840f9897e) (w 0x22d444880cd055e 0x17ac529876b0912 0x3e42eb8703118e 0x112625f802b0c4e)) (q (w 0x1b740c88bcd0ee1 0x2b92240c5d70e1a 0x112424082350912 0x175c02a802b0c2a) (w 0x200207cc4bf01f2 0x26404d42358c4e 0x11dc2608ae707e6 0x61c3a287af00f6))) (q (q (w 0x1c3436e81810326 0x17ac52984890bae 0x219c5b5846b0c4e 0x15425f802b0c4e) (w 0x1044510409b81f2 0x3a4232441d883a 0xd4c19d844b01ba 0x11ac20e839b047a)) (q (w 0x1ed41a4880b00f6 0x185443687ed0e96 0xc0409d83ec847b 0xf422c87dd08b6) (w 0x12fc22184c107f2 0xf622380e90b4a 0x1c1c0c087a50466 0x238430a8187118e)))) (q (q (q (w 0x1c3436e83ff0e06 0x174440a413b8bae 0xfcc46f872c87db 0xd4c11984c1007a) (w 0x8f409d8349088a 0x2384383818107fe 0x3e404d870d0dba 0x18542eb8703118e)) (q (w 0x61c0c984bf0056 0x11ac20e403d80aa 0x1224174886d0e96 0x1542218193007a) (w 0x12fc015861501f2 0x1ec208859c807b 0x17ac23d8a87190a 0x130203dc349118e))) (q (q (w 0x1b7462b807b0812 0x175c381809b0e1a 0xac30a803d15ca 0x2b9424480f9097e) (w 0x12fc0158615007a 0x1ee2e384e0807b 0x316204dc4890465 0x26c3b284cf0a32)) (q (w 0x1dac3af87710692 0x4ee31386150322 0x122404d805d088d 0x1854463886d10ce) (w 0x17625f802b0c4e 0x12fc015862716d5 0x12fc109802a847b 0x133c28c84da8427)))))) (q (q (q (q (q (w 0x11ec2f8809b183e 0x17411e83490426 0x12fc01580f90276 0x1542eb8703007a) (w 0x189c62081fa807b 0xf427f84bf0056 0x1563138148807b 0xe8a02ec2c70079)) (q (w 0x3e61a4807f0a66 0x4ee2a085430ae5 0x5263a781911501 0x112a0fdc0f716b5) (w 0x205a109c4c70702 0x2edc109423d857a 0x10045db4213851e 0x195410980690986))) (q (q (w 0x64061863b0c72 0x1a415e8c9280d3 0x4bc0998039047a 0x3dc14e80bd03f2) (w 0xcc4140872a8073 0x52418b861508f6 0x6440c5819517b2 0x231c36e80390302)) (q (w 0x1c0c386864d0cce 0x174433685d70e1e 0x17dc02e803d0bd6 0x174448a87568073) (w 0x1a602e803d03f2 0x111c24482bd18d9 0x3dc2eb8703118e 0xe601c803d00d2)))) (q (q (q (w 0x1a62e8805d0f5a 0x229a0a4c5331749 0x2de4244847f0072 0x185442587c08427) (w 0x253211ec47f105e 0x122c11e42c78a66 0x84c01c8b790912 0x64401c8c6e8427)) (q (w 0xf201cc0690426 0x2e1a01cc0390566 0x155c02a8b0b0836 0x189c02e875f1866) (w 0x141c27f8c2f0a02 0x31c2034c03d0072 0x1a601c80690a02 0x174109c0cd0ec9))) (q (q (w 0x30ac1cf405d80d2 0x322403f880b0692 0x8f6286886c80d3 0x2bf2174c5d118a9) (w 0x154585841b08d6 0x1ef4461880f0b7e 0x141c28084ff0bd6 0xe401e85d10c4e)) (q (w 0x494065803905d2 0x49406583ed00ba 0x6e4034403980ba 0xaf401e405d98ee) (w 0x11dc00740398072 0x11ac1cf83dd06f6 0xf61a4807f01f2 0x136a034c23d1159))))) (q (q (q (q (w 0x3234004800f067e 0x11ac1e183e10026 0xa0c31380550b6e 0x2419e40558aae) (w 0x225c283886c8197 0x2054283880e847b 0x1740e680cc85d3 0x189c015438198ee)) (q (w 0xe463e43ed88e2 0x2f5410e889e87f3 0xac432856d07f2 0xe442f83570ff6) (w 0x2cd401c887f110a 0x1fea10ec47107da 0x31f21ffc03908e2 0xe43b18039057e))) (q (q (w 0x1b1420582048803 0xf5c2aa86510462 0x19fc50085a70776 0x1c2c37c88c70e1e) (w 0x1c0c470856d152e 0x209412942318bae 0x85c11f82230b22 0x104401080ad0156)) (q (w 0x9bc3a081a30132 0x125411887a904d2 0xdf42f588650c2a 0x231c44288811082) (w 0x17c42eb870311c2 0x100423d8477188e 0x310410e80390056 0xe6210ec3ff07da)))) (q (q (q (w 0x1dc2111c3a3008e 0x45c1564231923e 0x876238821c822f 0xe410e847110fd) (w 0x8fe15e87bc843b 0x94e207841b0011 0xe42e882bd1025 0xf5e10683a28777)) (q (w 0x87610e84710775 0x15221f6c1830265 0xfac0bd43ff84de 0x76418084fd07de) (w 0xa2415282a3029e 0xdda200c5c90516 0x102e27a84f7009e 0x10763e689b90c81))) (q (q (w 0x49a08bc1f3022d 0x260c0ef863b144a 0x2e40258120824f 0xf840bd817d09fa) (w 0x23bc01083df15ae 0xdcc19c404b8132 0x1384016828b0802 0x12c0e882491606)) (q (w 0x116c093402d899e 0x31c061815304d2 0x5446258741005a 0x1f4c44088410886) (w 0x1940998693110a 0xafc3b1896d01ee 0x311c2f88c5f10be 0x27a43d4846b08ee))))))) (q (q (q (q (q (q (w 0x19fc46383d90df2 0x1c2c383864d0cce 0xabc275870f0e06 0x1fec289821d17aa) (w 0x217c1fc82f310ca 0xe40158627110a 0x7544f2402d8776 0xb6238802c8073)) (q (w 0x136c23885f10055 0x14641c084cf0692 0x1a22015c02d043a 0x1aac1c4402d842a) (w 0x2e64af876a8097 0x8a2090c3050bfd 0x179454784f50ac2 0x59c30485c10bc6))) (q (q (w 0x49e188861d0af6 0x77e1b4852709f1 0x4ee44c84030275 0xc3c0be80f51559) (w 0x8562be870881eb 0xe9c20d8597157d 0x174c402421d842e 0xe062888b2e8493)) (q (w 0x7d21ddc10f0559 0xf6627b84f5009e 0x26140998adb0715 0xfe6387870d0cce) (w 0x11160de81bf0b99 0x2aba224c3e70b75 0x3c1bc4459893e 0x127c5cb448187ba)))) (q (q (q (w 0xd2429984e2892b 0x161c1b784f48a83 0x47408a83388a87 0x4cc00c812e8a93) (w 0x7941ae86488033 0x1556165881c86bb 0x15863db804f1105 0x15ce19d833d089d)) (q (w 0x1adc3618bfd0d41 0x1b7c28385130d7a 0x17442eb84eb0b9e 0x16762e786b68af3) (w 0x137a1d6c4070759 0x12ac57e45a58a2e 0xac40845b78962 0x1906294877e8b7f))) (q (q (w 0x13f2323c06514a9 0x223a328c1bf0376 0x174c36f46558ba2 0x1a4e2e987e88d13) (w 0x1b162ee84310889 0x1c00882bb0d81 0x302c4e442bb801a 0x310a377c21f0376)) (q (w 0x100c48747098c22 0x155c59b474586ae 0x1ebe2e787e88eff 0x19423e0c7cf0056) (w 0x6e426e47dd86d2 0x10dc1dc47f5837e 0x177430989ea886f 0x6e42ab84e0904b))))) (q (q (q (q (w 0x12cc1dc482f837e 0x14ac4a64841895a 0x2c62425c1bf0372 0xb2c3a948578326) (w 0x22665af85a29103 0x4400388810ecd 0xf741bc4881801a 0xec42318be286f3)) (q (w 0x14bc4a648a78bd2 0x1d4c440888e916b 0x139e27f84e68ea7 0x1c5a440c5d10dbd) (w 0x13742b481bf0372 0xdbc21b897c8e2f 0x34003801109fa 0x191a21bc1bf0376))) (q (q (w 0x214c3508b350316 0x1b4415b82b30f46 0xab41dd80e90236 0x1c0de80110b32) (w 0xab61be81bb001a 0x4400387c110a5 0xab615682b7001a 0x341ddc2af1101)) (q (w 0x1a82323c0070022 0x194429283531172 0x2cac2b587d709ee 0x1b6447089610c02) (w 0x1b440c584c70dae 0x100c0df81bb0576 0xc443f6848f0602 0x1f94156830f0f46)))) (q (q (q (w 0x3400386c10c8e 0x255c1bb42ad8022 0x6ec00686ef1392 0xc4616487b88577) (w 0x140c3a9835718ca 0x442cc82bb0d86 0xab41be800d000e 0x86438b45258886)) (q (w 0x214a300c1bf0372 0x1c29286478b9e 0x1fa2328c00d0022 0x149442986510056) (w 0x149600680070022 0x110c01582bb0fc9 0x1ef41788b088577 0x195458b87770ba2))) (q (q (w 0x9c2328c1b9037a 0xb043de402d805a 0xbfa138c6510fca 0x86611282190bde) (w 0x111410c82f90d25 0x1bc210cc2930862 0x9a413783310346 0x29fc4c1861b0f32)) (q (w 0x2f6c0f087ed0602 0x14c436186a1137e 0x442cc86010a2e 0x1c2217cc00d000e) (w 0x8cc5ed87ed0602 0x22e41a989c90d86 0x3400380110b32 0xbe4188821f0376)))))) (q (q (q (q (q (w 0x19fc47089610432 0x1b8436b86d90c9a 0x1afc15684030982 0x3400880070a4a) (w 0x1d4c32887e504e2 0x47c58a8aa48377 0x186c4a18125089e 0x10c400680110ea6)) (q (w 0x4435f86470433 0xa741be800d000e 0x1fa40dd847f055a 0x1d4a138c5990c02) (w 0x14c436186a118e6 0x9c43d787e50a2e 0xab400680070022 0x9c62cc860109fe))) (q (q (w 0x2f8c22283b10bd1 0xdf4156c431044a 0xbe4377864685f3 0x9c43f684890d7e) (w 0x1c00885990fd2 0x9c60dd847f001a 0x166421b89d5089d 0x6e463d847f043e)) (q (w 0x1afc2188271037e 0x1c0dd87ed0912 0x8fa17cc00d0022 0x15343fa853d0ba2) (w 0x175c38586f91562 0x100c1be85990baa 0xbe4361856d0a06 0x1fb400680070022)))) (q (q (q (w 0x139c35988b8847f 0x113c29883530d42 0x8fc3f286250bb6 0xbe436187530ada) (w 0x1fb424486bf0862 0x11fc00680070022 0x1c2211fc2710376 0xaec3cc87e5062e)) (q (w 0x1b143e7848b0056 0xc142fe421f843e 0x9c410f823e8577 0x6ee0dd837d0b32) (w 0x87e3ee83eb0cb1 0x21043d1818b15fd 0x1b0c2b6875308fe 0x440dd87cb043e))) (q (q (w 0xd8c227800d000e 0x10c40dd87cb08ee 0xac35f86c50fda 0x87e0068011000e) (w 0x11dc10f846b0771 0x34008800710a6 0x1c00888530f5e 0x6e445a421f801a)) (q (w 0x6ec3e581b9837e 0x12642f441bb843e 0x10c42228225055a 0xadc2508218837f) (w 0x6fa10cc62f0bb6 0x31cc35f821908e2 0x140c3a982c90d42 0x2ea415b86c30d82))))) (q (q (q (q (w 0x1a9c0dd87d30c5e 0x4400680070372 0x6fe0d389de8373 0x1f4a10cc3090d2d) (w 0x214c3d781bb08e2 0x3400880070372 0x76427e86c28373 0x17f4153856b0ada)) (q (w 0x115c074811b0d82 0x6e419e833b067e 0xcf419d84528377 0x25ac1cd421f8372) (w 0x81c1cf423f889e 0x1a84361894d03be 0x13fc28785011852 0xed419f85d709d6))) (q (q (w 0xea41d7833b0672 0x12d408f41df8372 0x9c623f8572840f 0x43c47183090d81) (w 0x1672156c21f0886 0x4cc0c88bd308f6 0x6e41d483af076a 0x1b442bc870f0cce)) (q (w 0xbe642986a7055a 0x804136801f11a9 0xa7c07980eb1306 0xccc34f830505f2) (w 0x1d74387867f0c9a 0x15e4386898500ca 0x214c15686d10d4e 0x1b041dd8852853f)))) (q (q (q (w 0x128c3d1429f853e 0x18a4074816d08ae 0xa7c59f89ff0262 0x1942bc870f0cce) (w 0x146c35388530d42 0xce427f85190a2e 0xed41d7833d0676 0xab436881b90752)) (q (w 0x13d4130859482db 0x17dc0b6829f89f2 0xebc2cc833f0676 0x1c74227416d8372) (w 0xb0442985d70e06 0x15b40dc833d0676 0x5b436186a10a0a 0x1c02156c881057a))) (q (q (w 0xed41d782ad0592 0x26fa17cc1b90752 0xa9217fc64d0e4e 0x11fc17f43118e76) (w 0x1a840f083110ae6 0xcf419d86c105f2 0xadc0dc816d0d86 0xea41d782ad0e02)) (q (w 0x17fa0b6c1b9076a 0xcec22980e90e22 0xadc360816d067a 0x9c60dc82710372) (w 0xab623886b70c8e 0x13d40dd84ff1779 0x15ac2b687a30d86 0x17fc2fe847f091e)))))))) (q (q (q (q (q (q (q (w 0x2cfc0b6833b067e 0xea41388853055a 0x5b60dc83b5075e 0x13fc280829f0d85) (w 0xebc19d833f0b32 0x9c442985f70372 0x1c0c470816c8377 0x6ec13888530bae)) (q (w 0x15cc103845282db 0x49419e833b056e 0x6ee0dc816d0d72 0x281a103c4a1089d) (w 0xed41d781bb0596 0x1bc20ddc1b90752 0x100c2048c2911be 0xcec19c83b507e6))) (q (q (w 0x9c60dc83a9075e 0x214c23f856303bd 0x128459f82710376 0xea41d7816d0d72) (w 0x8fa138c1b9076a 0x199c36e813300a6 0x87c387870d01d2 0xcf419d833903be)) (q (w 0x1e8c0c58b171852 0x9c4368847f096a 0x128459f81bb10a6 0xebc1da816d0d72) (w 0xcec22781b90752 0x2bc20b6c1b9067a 0x14bc4b741bb8a46 0x1adc297856483bf)))) (q (q (q (w 0xa4c19c833f0ba6 0x30a43b381b903f2 0x6e41d483af076a 0xe7c03e842e843f) (w 0xce42cc85330732 0xebc1da8c290676 0x87c35081b90752 0x87e2e986b680fb)) (q (w 0x1f603e823f88e2 0x214c138c02b0b39 0xa1e14385cc855b 0x16642e781df0e01) (w 0xed46148339067e 0x17ac0dc83a9075e 0x18442918af483bf 0xfcc35c83990bba))) (q (q (w 0x130c264847f0912 0x1b0417b86670dc2 0x1b4459f81910562 0x27c423880c115c6) (w 0x1adc01587010882 0xcec19c859903be 0x30a40b68a91067a 0x6e41d483af076a)) (q (w 0x1a8203ec07d0dbe 0x140c28886c31702 0x77e03e81b90672 0x1a8463982b10d81) (w 0xac428b8af085f3 0xcec19f82f90d86 0x27c436882c303be 0x2a4403e8339067a))))) (q (q (q (q (w 0xed41d483af02da 0x145c14f41df8372 0xc4611b89fa85f3 0x1b7a1ddc1df0d11) (w 0x1b0a11fc1df047e 0x166435c895f05f2 0x5b4548833b067e 0xea41d7823f167e)) (q (w 0x1f603e81b9076a 0x1c2411082b70521 0x145c57a84bb0636 0x177430885650b9a) (w 0x8fc03e83bb0d6e 0xcfc2cc81df0592 0xebc0b6833d0672 0x2a4415681b9076a))) (q (q (w 0xed41d783a902da 0x178c61b407d8372 0x77e2e7876e82db 0x110211fc0ef1175) (w 0x135c22042ad81ba 0xc6e4d5820485f3 0x62c1ddc06518d5 0x8561b78214885f)) (q (w 0x85c11b82410ea1 0x22c41608820846f 0x12ee23886b0886f 0x174c4798c4d0bb5) (w 0x174c48244e786fa 0x14963168b7289d7 0x1e540648191133d 0x1942e988b308f6)))) (q (q (q (w 0x21b429288ad0806 0x222c3b8880709ce 0x1f1225dc8b10976 0xf8c05244e78692) (w 0x15960d58563815e 0x12ea273c4e71279 0x176a25dc8b10596 0xfd4487420f841e)) (q (w 0x313c0994487890e 0x83a0f2c05703ca 0x83e45884bb09d6 0x12ee08981190d71) (w 0x10c4019802f0881 0x83e107843689d7 0x11bc23384591441 0x7b440344378862))) (q (q (w 0x13fc11e8513099e 0x11c4459457990da 0x73c35c45e98b9e 0x21b42898579100e) (w 0x201c0e68c6c839f 0x30b22bcc86d0a26 0x11dc0e68a2114e6 0x1744459882108d6)) (q (w 0x83c2eb85790b9e 0x2e9c53b812e8af3 0x174411845ef8322 0x17ba118cb65041e) (w 0x3643ca86b906d6 0x222c2e8882101c6 0x199c36e8231086e 0x83c2bc870f0e1a)))))) (q (q (q (q (q (w 0x2d9401780c10692 0x83c14c8c6c8463 0xe961d2820e886f 0x114c22e83e51919) (w 0x32322f7c4311282 0x2ec2e6845f042a 0x8f403481cf0bde 0x134c01984310fda)) (q (w 0x13d41f5844e80d3 0x18ec0628820839f 0x121440386bb039a 0x130c032805707f6) (w 0x1b7409980190992 0x29bc387870d0cce 0x21b442c88a50af2 0x83c11882f900d2))) (q (q (w 0x12ec3da818b01d2 0x10dc21884410066 0x22ca00cc3a50ee2 0xf4c00c40c58b9e) (w 0x6610785e91116 0x323211ec5cf041d 0x8f4459846b0032 0x6621b84310882)) (q (w 0x8f62cc8a7d0b71 0xfee1f383eb08a9 0xe161c28a750981 0x2e6c0478a5d0151) (w 0x117410b827904ca 0xfec3ef859708da 0xfcc20188ad047a 0x1b74532874b070a)))) (q (q (q (w 0x21b42bc870d130a 0xd040a683a50ee2 0x8c417c806909b2 0xcc00c85ef041e) (w 0x1fb421b84310882 0x642f4888a8033 0x1945544019841e 0x15c01d81328067)) (q (w 0x1a603283f88077 0x3094578423188fe 0x11e42368008847b 0xe161b789ca84f3) (w 0xe721d2c43515e5 0x10de213836d00da 0x6443e802b0189 0x126425e4019841e))) (q (q (w 0x83e26785a4818b 0xab2242c4ad1919 0x133c494434b8696 0x1dc19b837a8977) (w 0x14bc52b43378006 0x2a241b18008897b 0x2bf226cc46b09a7 0x11741ef85798786)) (q (w 0x2f3c4f3844a8b2f 0xe322d2c0f7118e 0x169435586f3167a 0x133c16487ef1836) (w 0x2d142b584030a2e 0x108420a8afc8bd3 0x1086238881e882b 0x17fe10181e11029))))) (q (q (q (q (w 0x127c300c46f15f9 0x43408286de8ca3 0x78436987748cab 0x1ef432787d48d13) (w 0x1a5e40f86110d27 0x1332369cb99101d 0x2052377c32707c2 0x148c3f780ef15f2)) (q (w 0x176c3ab82c91836 0x1a5c41086250596 0x1bc640f88fb1036 0x1bc43ce8aed0fa9) (w 0x1bc6407881f0862 0x1c260f082ff0549 0x1c24388c8231035 0x208423488130912))) (q (q (w 0x18945d088150d2e 0x3dc40f87ef101e 0x1d5c60d86f11022 0x1c4c3ce44698596) (w 0x306c378881108d2 0x1dd2234c6971042 0xb24234425584aa 0x20844af871088d3)) (q (w 0x1a5e234881f0d2e 0x1a5c40a82cb0199 0x44c2b94697903e 0x26622b9c9410232) (w 0x250c22780e906a6 0x2b2c4b346f18862 0x1c46378847f0776 0x19440d85110806)))) (q (q (q (w 0xb243f7843108d2 0x39a234c6971022 0x208c23446978006 0x11a63bd881f0322) (w 0x11a623482cb0ead 0x11a6234847b103d 0x108623484211025 0x206a234cba91029)) (q (w 0x2ea42ff471796e6 0x17fe2d386ff0cfe 0x6c426684670829 0x18bc2ff826f0e6a) (w 0x1444165875700ca 0x13340d887348bff 0x1c7a38ec3f3080e 0x1fbc60d85ff1752))) (q (q (w 0x206c317871d0592 0x13341ee85788bff 0x23642f1844f064e 0x18bc250860d0c0e) (w 0x2d4c30c88148af3 0x1e7230cc2cb0eae 0x11fc25186030612 0x203c40481e10bfe)) (q (w 0x16643178b99056e 0x17fe3f788150a0a 0x170c0a58b15040d 0x1bbc305414b8942) (w 0x2e645d1814b15ea 0x2e8a0a5c4a10c5e 0x15e45d4814b0a52 0x17fc38b414b8c5e))))))) (q (q (q (q (q (q (w 0x1b4a103c62f0592 0x1fbc3178c1b16a6 0x204440a82cb0eae 0x207a103c2c9040e) (w 0x23845ae45798b9e 0x180e5e685ff8dae 0x142c45c86b309d9 0x13041f984bc89db)) (q (w 0x102456e44bd8bfe 0x2052359c1951176 0x17a62888b530bd2 0x17a4377c9db101d) (w 0x1d5c16487ef103a 0x17a640e8c1b0596 0x11a238bc9f50061 0x186c5cc880f16a6))) (q (q (w 0xb243f78c1b1022 0x11a640e82cb0eae 0x16da17ac4b505e9 0x2b040b3851d12f6) (w 0x204c30d87bd0af6 0x313c4dd471d8296 0x784567873b901e 0x62c38e881501de)) (q (w 0x204c3de82f50f3a 0x306c40e84690296 0xb243f7474b903a 0x1d2e40e874b0ea3) (w 0x1d2e3a585550ead 0x1cd4359c0ef0d65 0x11fc25a87c30f3a 0x1ef4304860d0bca)))) (q (q (q (w 0x204c3a5881b0c36 0x15543ab84690296 0x207416487ef1836 0x176c277844e8eeb) (w 0x1e72277c60b0b86 0x13bc23f84b50d66 0x2e8440744ef9036 0x1ace37f86671376)) (q (w 0x1acc1c083c1101d 0x1e742c9818b01de 0x179430584b50962 0x97427787350f86) (w 0x306c3f787750ad6 0x186c3de82c9056e 0x52c409874b1036 0x15543ab881d08d2))) (q (q (w 0x1bc212ec32504d2 0x144403283bb08fe 0x1d5c0c580ef0dde 0x204c3a5881b0aaa) (w 0x13be40e84690296 0x186c27784030da5 0x52c409874b1036 0x207460d881d08d2)) (q (w 0x9940b1817a89df 0x66c306833105ce 0x13bc3ce8317096a 0x2074234861b0f7a) (w 0x58e40e875104ba 0x9764bf852f101d 0x3bc47f44698bb6 0x31a423444ef81d2))))) (q (q (q (q (w 0x2e141c78a0888d3 0x2a0c2db8b110bc6 0x10842f5814d1276 0x11a21c7c5db0862) (w 0x17dc277838f0182 0x64460d84430c36 0x58c3bd82cb0eae 0xe3e40e814b1026)) (q (w 0x17dc3d084ef0e75 0x58c3bd81910886 0x52c40982cb0eae 0xb243f781e10c36) (w 0xe3c40d871d102a 0x30f20a5c81d1836 0x306c3f7875716a6 0x2b3440a82c90596))) (q (q (w 0x52c408881d0c36 0x52c30c8810871f 0x207416487ef1836 0x204c40e861b0da6) (w 0x199c370825c88d3 0x178c54180c105ee 0x17a42ed8bf30b86 0xb2c60d87570322)) (q (w 0xe3c40d8469097e 0x58c3bd814b1022 0x207421085eb0c36 0x15ac4238bac8297) (w 0x1cd414284270b7a 0x206c32e85351176 0x20540f08709179e 0x122416487ef1742)))) (q (q (q (w 0x306c07b814b1042 0x58e40e82cb0eae 0x1224366872516b9 0x58c316881b088e) (w 0x3dc0a588210912 0x207416587571836 0x18b4301881a82c7 0x20740a588210912)) (q (w 0x203c5a988151752 0xb243f78c1b02c6 0x58e40e82cb0eae 0x141444f83530979) (w 0x203c1e088150e3e 0x130439084030dc6 0x149440d85ff16ba 0x306c16487ef056e))) (q (q (w 0x58c408814b1042 0xd4c44f425d903a 0xf062598484871f 0x15cc2758351041d) (w 0x123c3ce847f0f7a 0x20740b1881104ba 0x2c92210c14b1042 0x206c38f8505148a)) (q (w 0x108440a81e10a4a 0x58c408825d08fe 0x20841648c1b0fde 0x16a20b1c81d0296) (w 0x2cea12ec51104da 0x18bc5d444218912 0x20740b18813040e 0x15e20a5c14b1042)))))) (q (q (q (q (q (w 0x1b9461c41638b7e 0x156458f420784ee 0x1b7c2718bb1173e 0x374069865503ae) (w 0x1732234c4310882 0x2cc05b845108c6 0x17bc05d85cc816f 0x10c405b844108be)) (q (w 0x156452140b7899e 0x2bf4242cc8d0177 0x322436f80b7042a 0x133c3f7881b03da) (w 0x203c17485130a1a 0xe62174c4ff0f7a 0x12f632c83690b2e 0x15e2275cc690991))) (q (q (w 0x315453984ef8faa 0x13fc1748349097a 0x12f6545857885d3 0x10c41c284670c01) (w 0x15ce00280b68aab 0x17342ca82210521 0x118c2db84fd169a 0x10c44fb8bb106ea)) (q (w 0x18a43f744638756 0x1d5c51a880f0322 0x37401786590ef6 0x110422e846d0182) (w 0x15cc23186df06a2 0x204c26784310f7a 0x195422944638aaa 0x114e36f80e706ea)))) (q (q (q (w 0x34c3ab81910c51 0xbc3f7880f08a6 0x136c270851b0a32 0x30423c83cd0ef6) (w 0x118c57e8c8d029a 0x155440984cf0862 0x1fbc217875688a7 0x10bc0b78654885f)) (q (w 0x14643ce880f0806 0x73c23f84b30a36 0x2e7c1b780e9089e 0x10c42aa881308a6) (w 0x2c5a0b7c81b099e 0x323425e442f891e 0x8542cc84e5016e 0x14540f68c890dbe))) (q (q (w 0x7b63de84cf02de 0x34c05b8c8d0881 0x173c46140b78862 0x14542cc84cf076e) (w 0x3232229c1ed02de 0x114c2ad84db0ae6 0x145410a84cf0f7a 0x263c1c4445382de)) (q (w 0x1c3433f89850402 0xd4c03285d70e1e 0x297c3db81d9101e 0x133c272882114f2) (w 0x12f2231c5150b32 0x1a0a25ec59909ca 0xaec343822d049a 0xd8410182011012))))) (q (q (q (q (w 0xf540ec81f30ad6 0xe241c6813d09ea 0x203c01b837500ca 0xd041a883490dbe) (w 0x19fc4708985097a 0x175c38787030e1a 0x133c2728443102e 0x1fbc23184530a2a)) (q (w 0xd86174816f03da 0x195405b8ae10769 0x10c43de8351191a 0x290c2ad8468816f) (w 0xd843ab80b70a2a 0x5bc28a821503da 0x15243f58808816f 0x2de20b7c7bd01d2))) (q (q (w 0x11520f6c79d0316 0x26141c4835302de 0x175c387870d0c9a 0x5be032834105d2) (w 0x13ba1b0c48108a9 0x10c41564375973e 0xf5632a82ad86a2 0xdda229c1911135)) (q (w 0x2dba231c7b70ac2 0x11b457e44698c3a 0x12f62ad8a428903 0x13be1d8849917c5) (w 0x13d625684b315f9 0x90a103c627040d 0x90e13a81a3012e 0x11dc1a484d30731)))) (q (q (q (w 0x146e30a864e89fb 0x1526247818b098d 0x133c28c826109f1 0x13e62c7859506d2) (w 0x28fa2aac077164d 0x8522adc5810962 0xc2426542158a2a 0x206c29680548ae7)) (q (w 0x123c488405592fe 0x1c41b381488b03 0x15e623885788293 0x175a2c7c3511275) (w 0x11dc40f459785d2 0x10c41ba45b78b9e 0x52a1bac14b07aa 0x38464143d58baa))) (q (q (w 0x250c059833a8b7f 0x7b22e6cbaf177e 0x1d5c218814d09ea 0xf5440e82e906ea) (w 0x194440941ed88fe 0x1fba0f6c45d03da 0x1dec0b7819100aa 0xd4423d8815101e)) (q (w 0x173c40f80b70692 0xf5440e83750eae 0x204c2cb870d0dba 0x11041ea881d03da) (w 0xf5440e85790862 0xf542db881c80ab 0x11541b88480816f 0x16043ce84f50232))))))))) (q (q (q (q (q (q (q (q (w 0x1b7405b80550b7e 0xdd43ab85d70e1a 0x5be1ea881d05d2 0x29ba0f6c00b0d2d) (w 0x1dec0c88371948a 0x207406082e90eae 0xdd402a816f07aa 0x5bc3bd81911256)) (q (w 0x1d5c2eb870d0dba 0xf5440e82e906ea 0x126424f8afc82df 0x1d5c0c183708903) (w 0xdd4060881d05d2 0x105404c802886e3 0x6040c780530e6a 0xdd43ab8a6f0262))) (q (q (w 0x175c38786670182 0x694014441585d2 0xf7402980610e6a 0x2d416b41a587d2) (w 0x203c0d281350302 0x3a422a88e707d2 0x175c3878667082a 0xdd43ab83710f3a)) (q (w 0x544060881d05d2 0x120402a83d515fa 0x119c05b816f1026 0x16fa0d2c16f1026) (w 0x12040d2877b1762 0x15405b816f1026 0x6545e440558862 0x5be56484c2816f)))) (q (q (q (w 0x52a0a3c147107d 0x178c57a414b8b9e 0xb5e30e8a58834b 0x42e2eb810b0e1d) (w 0x175a174c2630b29 0x3243c243718a26 0x36414d43758ec2 0x137c4d28338882b)) (q (w 0x13d603e86bc8903 0xdc2240c48103aa 0x6a603285130352 0x22aa2bcc1b90fc1) (w 0x16de01585978b9e 0xac2dfc5cf1009 0x159a2f7c7f90bd3 0x5b4007456783a2))) (q (q (w 0x7443c6416d8b0e 0x18062e988ae8bff 0x7b2301cc8d09b5 0x1866219844108da) (w 0x32343018bb5041d 0xeba30dc517099e 0x12f2069c0d301ba 0x6c424a40dd8692)) (q (w 0x125606488d68363 0x1eba25dc5170975 0x12f618687c10d8a 0x6e60dc884b0fc1) (w 0x18be233846f0e01 0x15e2327c14302f5 0x31046184651905e 0x1a1e30a8c628cab))))) (q (q (q (q (w 0x17234bc61d1725 0x147c21b405d8a66 0x56e30a815a886f 0x2d820e7c36f039d) (w 0x189c13e451f8af2 0xf602e803c84fb 0xca02ec355090d 0x3cc0f240338a16)) (q (w 0x2160c2808483cb 0x1002243c5110a7d 0x7e41d644018762 0x21ac2838894875b) (w 0x201428788aa8a0f 0x22ac28088948a7f 0x2ee1a380ba8a03 0x1ace435850d1155))) (q (q (w 0x201235ec00909e9 0x15ca362c86b0a26 0x174c44a4573891e 0x155c50889ea8da7) (w 0x12845d846df8c4e 0x1bbe294862a8dc7 0x2012378c3c313bd 0x2ec24b46ff8056)) (q (w 0x11bc24b471d8bc6 0x14d629a862a8e3f 0x282c44a81e11305 0x18ae3778ba91156) (w 0x30ea390c2c91009 0x162412c473580ca 0x260c15c82a684b3 0x6fc3788360854f)))) (q (q (q (w 0x3143d988ed0946 0x31625f80e901de 0x18ac0d884ef0e3d 0x31415286990cf6) (w 0x1dbc1be8b5310f6 0x139425f88eb0596 0x2e62062c72103c2 0x21ac25f81bf91d6)) (q (w 0x23ac5d440c5818a 0x3160628895097e 0x31415cc2b71069 0xd8602f8748818b) (w 0x2b7a277c18b0f65 0xd861f9842706c2 0x8040ff826f00cd 0x3dc244870880cf))) (q (q (w 0x1de03b859a8b13 0x166e30b857b0e2d 0x18ae2f184af0c15 0x1c2644a895f10d5) (w 0x75a38bc3cf0155 0x31dc03a86b710b6 0x1b141a4843701ba 0x201428488950a7e)) (q (w 0x117c1458b56886f 0x10cc267834d0d6e 0x22cc5aa8a688e3f 0x1fa424584890f66) (w 0xd2421b83a28e77 0x14fc362842709fe 0x10cc017893c886f 0x103c1b684970d6e)))))) (q (q (q (q (q (w 0x202c03b83a3073e 0x1de05d834918ee 0x1e4c39d80c906c1 0x207c236845f08ba) (w 0x222406e8c7703aa 0x2ec2078497084a 0x22cc38e860886c3 0x269c32e8301156a)) (q (w 0x75c1578835163a 0x16bc444819506c2 0x31dc212840f0b56 0x17c1a48a4301ba) (w 0x1dc3b784370e92 0x1b144028509112a 0xa421b0c4ff0a7e 0x14257864b137a))) (q (q (w 0x23040eb8b570f66 0x125c1a9871f0866 0x15843db857b0e3a 0x37463b84cf16d2) (w 0x10dc3a4805f0176 0x142444a80770ede 0x13fc29f86c5100a 0x1c766458b1c8c97)) (q (w 0x125c14685e70aa5 0x1fa45478b670452 0x37605d80dd099e 0x1d24325871d1165) (w 0x20d403b876f086e 0x2014284889501ba 0x1de27f853f0d8a 0x22242338abd092d)))) (q (q (q (w 0xd2405d836100ee 0x2254362853f09fe 0x8f203bc8050a12 0xda42678a6b01ba) (w 0x142444a807710f6 0x201427f853f0d8a 0x136c1e6896e80ef 0x18ec5db84c28177)) (q (w 0x784441889481bb 0x19431e428d83b2 0x208430a869286c3 0x1560a5881f00aa) (w 0x2d2a0a5c44302c5 0x19e41ff416383c2 0x1f14012894c886f 0x144c530453f8b8e))) (q (q (w 0x9fe045827e8aa7 0x49a2f3cb290391 0x100c5ac41278a2a 0x192e1fa84c68c7b) (w 0x52e1ea814b1039 0x1560a580551021 0x9720a5c0f10895 0x91c4fc425d8aa2)) (q (w 0x6961d881a487ab 0x168c2d3822f0059 0x8be1f483b2805b 0xf1c21583df06bd) (w 0x25403580ad014a 0xc5c51587a686bf 0x268c3d343b38602 0xf621e3c301062e))))) (q (q (q (q (w 0x15462bd84cf0a2a 0x9a414289b117b9 0xb9617280548cf3 0x152179c2f300a9) (w 0x129454846938ba6 0x13c1cf44a58936 0x1c7606c8a6c8d8b 0x5ba38fc56d1325)) (q (w 0x175c38686dd051e 0x1d2e0f08bce8e77 0x28ea17ec3e105f9 0x14545994751947a) (w 0x9ec1984757899e 0x178c305477585de 0xb4e18282d28eef 0x31c33387c71375))) (q (q (w 0x1cec1b886290e1e 0x122c1dd473b8322 0x62c217477b8316 0x9ec477864e885f) (w 0xac42e427b8f86 0x1e36258884e8c9f 0x18943ccc5d31155 0x1e8e16080548f3b)) (q (w 0x13d20d2c4ab0349 0x2e623d7c0e101ae 0x1e763d188670f3a 0x2b223dac5d310d5) (w 0x14943ce47bd8f8e 0x1f0655c8baa8f3b 0x95a3e5c05f03dd 0x9442bb81e3049a)))) (q (q (q (w 0x1e740e141e3860e 0x9462db88768387 0x165a12bc3670731 0x15de3ce88a908e2) (w 0x9463ce82511151 0x19540f782271135 0x13d463b819106d6 0x38c06c82990f1e)) (q (w 0x2bac5b283490182 0x15415f876b057a 0x221412888670386 0x70e3ce88a90aee) (w 0x152113c2bd00a9 0x174402a4251855e 0x47408a84f4855f 0x4761b18ad0822b))) (q (q (w 0xaba2bbc5cf092d 0x1d0c15742bd857a 0x165e2e7886a855f 0x1dba2dbc5d104a1) (w 0xac4384743857e 0x1f5e015886e8fab 0x83a3eec94700a9 0x75c28b84cf0796)) (q (w 0x189416087dc8797 0x1340be47dd9752 0x144459e875c8fbf 0x133c018856b0806) (w 0x15a41db40318a2e 0x265c37c80308fc3 0x1f7615b87dc8063 0x1dda3f6c0c51111))))))) (q (q (q (q (q (q (w 0x174c3f6449b8936 0x1fbe4aa844a8eef 0x122c41b8bf10f3d 0x115a3fac47f0912) (w 0x203e1b788098966 0x26ea388c0650e21 0x204643587b30316 0xaa23bdc0f10ef5)) (q (w 0x174c43d41af835e 0x15f41b784fa8553 0xe842d68b069027 0x27240dd8261008a) (w 0x6ee26787dd053a 0x2d12130c28b0829 0x18b456644158afe 0x2c16082908b5b))) (q (q (w 0xb243ee829d15e2 0x86c4ea8afb16ae 0x13742f88569042e 0x6426785170976) (w 0x16b45d483c90876 0x10ee16086928793 0xf261e48019041d 0x6ea25dc6390d49)) (q (w 0x1f7414e83d913aa 0x6ee5d48517099e 0x249a1ecc58716f5 0x42451745f1830e) (w 0xc240c3865a8c73 0xeac30d465b891e 0x12cc5d7416d82da 0x85c1e543ab86de)))) (q (q (q (w 0xb2c4f189508c37 0x1b1c10746938582 0xc764f7831c841f 0x1e1206fc0df00a9) (w 0xc840bd46a588f6 0x22c4064321812e 0x2c12363c32102d2 0x293c065481581ee)) (q (w 0xe7a065c419081a 0x31d240bc36d13de 0x2ad4520481b8012 0x29c11c808e903b) (w 0x3c35e4239815a 0x207e23f8bae8d7b 0x83a35ec0130d79 0x25a2107c517099e))) (q (q (w 0x152410c5870962 0x3bc40840e381c6 0x206e007881a9047 0x20be56a845d0d79) (w 0x20fe34d86650261 0x210623584770d79 0x123c18489750a91 0x1c9c3268baa8a93)) (q (w 0x48656481208e4f 0x83c1e2893103ad 0x85c3f083b7068e 0xa4c5e282c90376) (w 0x133c29189e30f46 0x1ddc3d141bb8b5a 0x106435e420f93c6 0x278c21d887a876f))))) (q (q (q (q (w 0x201428887108833 0x1a4c0c884030592 0x10ec0dd886b0862 0x16b4455452393c6) (w 0x83c20c843b0a46 0xeac08f441993c6 0x140018279173e 0x1a4c09287dd053a)) (q (w 0xb2430d40058862 0x16b40e78bc50b2a 0x142678517168a 0x278c3d182930862) (w 0x10642e989e30f26 0x198460140058f46 0x14107411f9766 0x163d189e30552))) (q (q (w 0x272404383e702d9 0xf2c10d8291042e 0x1e8c14989e30006 0x6ec28b898b0016) (w 0xa7426780050886 0x18fc64840878fba 0xa94018869882db 0x7e4032808703b2)) (q (w 0x1a4c2cc87dd01ee 0x2d1400281bb10d6 0x1c844f1843b0fda 0x1cd2018c9e30876) (w 0xc0418b880509de 0x143ee859b0592 0x6ec43586930fda 0x278c01888ab0a3a)))) (q (q (q (w 0x20444668baa810f 0x133c2d241cf8f66 0x2a1424b420f8912 0x11b447784790116) (w 0xa1420a82e7155a 0x83c32e88bb0e92 0x3243c981cf0336 0x18b4164880516ea)) (q (w 0x22ac28e80870792 0x1e8c3f687e910d6 0x1407b81bb13c6 0x10ec01887dd0d26) (w 0xc61618054800b 0x44c22840878ba6 0x153c4e0408b8872 0xd1c1eb8ac48377))) (q (q (w 0xc27341cf8836 0x11042aa82c508ea 0x202c1a4852f000a 0x86e1788054841f) (w 0xb0402a84710491 0x9e61c8837a8493 0xbc4144830b05b9 0xb0e393898c8523)) (q (w 0x13aa162c56d0ae5 0x11ec3bc81910192 0x10c44208b9f01d2 0x2e643fb88010806) (w 0xb0402a82cb0eaa 0x1fec21d88050c4a 0x237216ec5250492 0x149442042e788fe)))))) (q (q (q (q (q (w 0x1fda185c43b100a 0x143fe895f1732 0x25d43e843919002 0x14941c843ab8612) (w 0x1fe431282490ff6 0xe4621d880505ba 0x3dc0648191119d 0x305c48987790602)) (q (w 0xc2c1c8880708f6 0x1fc402a82dd0ff2 0x201431282b70582 0x175412487fb0876) (w 0x23141f389688493 0x10c463082c18962 0x200c30a802b0ff2 0x200a16ec5bf0492))) (q (q (w 0x18da185c2490b9e 0x66c18b84b50226 0xf262e184408723 0xbc619882f1059d) (w 0x201c12482dd1005 0x200c53985ee85bb 0x44c35043cb8492 0x31842df43d788aa)) (q (w 0xf2e1e582491006 0xdb408b81f31809 0xc2c2388804822f 0x1f0445f879a83e7) (w 0x11fc1eb44158eaa 0x160426188bd0f36 0xfcc20486dd0e66 0x6442eb889b0e1a)))) (q (q (q (w 0x1fec16e83cb1002 0x1fe4630836303e6 0x1de412488030dfe 0xf5e185880508f6) (w 0xf5c3aa871916c9 0x92440186ff0ff2 0xd8c06843d78616 0x1fc41a4841501a3)) (q (w 0xb7463083d71532 0x1bfc3fc8431100a 0x1fec12488030616 0x45411e41f383e6) (w 0xda463b84cf005e 0x13fc32a8b6514d6 0xc2c37f87f903e6 0x7ce1e582491006))) (q (q (w 0x100c2cc8b3508a5 0x92440181f30fee 0xc2e10a87e2847b 0x1a821e5c47b1009) (w 0x10c40a68b950f92 0xf5c0218b9087af 0x285c58789cf068a 0x293c3fd44158862)) (q (w 0x1fc43aa839b0f82 0x2a6408680430f36 0x2fc5874419925a 0x106435083d70046) (w 0x10c4227893b0f92 0x10fc5b240bf939e 0x10c4227845d017e 0x2c4420a40bf900e))))) (q (q (q (q (w 0x11c42df40bf817e 0x160c12d860887af 0x105625a8a1284b7 0x5760bf815d02f9) (w 0x2282145c28b00a9 0xafc02a44198056 0x84614c8210857f 0x15217dc2fb00a9)) (q (w 0xbbc02a42b18562 0xa6e14d805485df 0x152073c29301cd 0x39402a40d981b2) (w 0xa6614c805481cb 0x15214bc29700a9 0x73402a42898512 0x7460e88054839b))) (q (q (w 0xb3a0eac1d500a9 0xa4c0eb42cf8526 0xbae175805483af 0x15221cc9f100a9) (w 0x35402a42ed85da 0x10ee42d805481ab 0x152228c8e900a9 0x2b8c02a40cf819e)) (q (w 0x125e3dd805488a7 0x152277c2930f89 0x248c02a451795d6 0x148e40680548a3b) (w 0x1522b9c9a100a9 0xa4c0da434d869a 0x166e5818054836b 0x152109c2930425)))) (q (q (q (w 0xe402a44018802 0x169614986408073 0x152066c2930199 0xe9402a4287850e) (w 0x16b61498844874b 0x152240c48100a9 0xa4c30c45678ace 0x7b614981ec8b7f)) (q (w 0x14fa2f7c5ff00a9 0x1d0c02a453f8526 0x18263ba80548bff 0x152130c26100a9) (w 0xa4c27346198e3a 0x139e3ab80548527 0x15230dc6c700a9 0x84402a42918522))) (q (q (w 0x8462a8887080ab 0xe2e1018bc70715 0x210224ac0610929 0x11e435e4551982e) (w 0x194357463788da 0x14bc43b885d0c7f 0x7042f984e30a52 0xb7c238886f052a)) (q (w 0x29941688a3a852b 0x56415082030eba 0x19a4465867b132e 0x4d432f865d0cc6) (w 0xd2442e850b00ca 0x21bc0c882950682 0xb7c372824b08e2 0x21c40f087cf10e6)))))))) (q (q (q (q (q (q (w 0xdd43c28875000a 0x1fe43d189b7024a 0x266c3ae424b8592 0x11c443742958322) (w 0x1945b98877052a 0x1fe400288710a16 0xa5631283410592 0xb4615288d313a5)) (q (w 0x1e1414a834910b9 0xa563d1812506ea 0x305c4f5882f0c15 0x1f3c43e85dd182a) (w 0xaac10046418c4a 0x75a155c5050ada 0x21dc36f8529046e 0x5c0e280590556))) (q (q (w 0x1894002887103c2 0x1e8c4db86410bee 0x27aa11bc2c90ff2 0xb4232ac529141a) (w 0x1b9c32687230576 0x14142b684e90dd6 0x190411b865510ee 0xdd443a824b052a)) (q (w 0x49441e88730f0a 0x1fe44db81e10f46 0x189400288710592 0x1a5423d868f046f) (w 0x9b402c82d08497 0xaaa0ffc1ff0402 0x11ec11b405980b2 0x2b541048550846f)))) (q (q (q (w 0x1e9c60b862b1522 0x7843e78a7f078e 0x21c416487f9136e 0xa5643e8625000a) (w 0x21dc2b5850509d1 0x190460a8209136a 0x21f414a86990dce 0x1fe44db81e10f9e)) (q (w 0x189400288710592 0x1e7428281fe852b 0x8dc348867b0066 0xc1407580f30ed2) (w 0xa5412582a1054a 0x7843d1883d10e6 0x21c416487f9136e 0x7fe3d182a9000a))) (q (q (w 0x31211bc83f0549 0x22f442940c588e2 0x10341db424b80da 0xaae1d3862e852b) (w 0x14641cc836d0901 0x24f2168c3a5099e 0x11c28e84810b8e 0xdb61d283990746)) (q (w 0xdd607b81e1148d 0xdd41dbc2511065 0x13fc168889310f2 0x14cc401826f0eda) (w 0x1664233829506da 0xb463f285d30692 0xb4415588e70e01 0x92c03780430e8e))))) (q (q (q (q (w 0x174c1d2839b00a6 0x119c2cc82950692 0x1ee1e8807a8557 0x75407280350882) (w 0xb921bac3a510a6 0xc8417543c78486 0x2d9443442eb8c36 0x10c4e7432190f2)) (q (w 0x214c1b5840d8736 0x22bc2e980d90a2e 0x21e443484770786 0x2b4c5d544e9887e) (w 0xf7c1cd80ef00a6 0x1c0426988b10f62 0x10fc274878d1436 0x21e443487e50182))) (q (q (w 0x1e44190819108ba 0x11741e187008643 0x13a62188a16887f 0x1af22a8c5d10c01) (w 0x11bc233843108b2 0x4742bb862e88b3 0x119c23784590a6a 0x12ac303411d88e2)) (q (w 0x13e43cb44598bc6 0x186e0c38b8e8aef 0xd1c2ac852b09b5 0x7fc1658760868f) (w 0x14cc0e684e283ff 0x195616588788c83 0x94c1d1465f8ba2 0x84443b42538a56)))) (q (q (q (w 0x8463fc850f0a12 0x15a232fc65f057d 0x12bc3d346698be6 0x28dc2638a910316) (w 0x108e23f83f30846 0x1b7430e892b0c19 0x1a3e27f85d70e1a 0x6040c882f10f09)) (q (w 0x19342ea83b30d1e 0x1d8441485d70e1e 0xbc630e85bd09fe 0x16ec30685590949) (w 0xecc178886f0c3a 0x20a42eb870f0c9a 0x18742de84ff0ec2 0x1b84333823e85e3))) (q (q (w 0x65425784c70f4e 0x109c20d873f1522 0x1cfa11fc47f07e6 0x1c3436e84231636) (w 0x28dc11f885d06e2 0x107c252423f88fe 0x8fe306823f10de 0xc5440a82110215)) (q (w 0x187411f8301062e 0x42e3fc87611052 0x8444388a5b0cf1 0x20a43e7827702ce) (w 0x42c178423f8ff2 0x179a085c761047e 0x1e1439f854500be 0xcc451c875b0302)))))) (q (q (q (q (q (w 0x19fc18b85d105ca 0x205407980eb0cce 0x7842eb8b250e1e 0x15ec2c188710422) (w 0x1fe411f810b0ad6 0x20f43e78829057a 0x197c3b088770c3a 0x7fc43c410b8b6e)) (q (w 0x1cea085c10b0423 0x36c49e423f8a26 0x119418b812284ef 0x138412380348247) (w 0x2a84091403583a6 0x74e3f981238c1e 0x1d1c457826f13b9 0x227443c88931066))) (q (q (w 0x640d782bd8ba2 0x6dc2b484e10b5a 0x10c42e38035024a 0x3f40d98066835f) (w 0xc1c1828677139a 0x12240b1809b05fe 0x22c4443856d03c2 0x227443c88931066)) (q (w 0x70c0d784710ba2 0x13fc092837d03e6 0x10c40e9801706a6 0xcec2e380350b86) (w 0xf941f4836701a6 0x14641d3839b07ce 0x3e41d1852f0a56 0x6e41a4880b0aaa)))) (q (q (q (w 0x19a414d4067856a 0xd403381d50072 0xe9c1b380d30676 0x14ac1cd85c70b96) (w 0x202c0dc85550746 0xaf400c40678692 0x67c19381c70c1a 0x4940db846503e6)) (q (w 0xad421e81390862 0x164c054837d0386 0x13840eb82170622 0x14bc23b846f079a) (w 0x13419b83530a56 0x1464218837b0092 0x15541a4839b0746 0x206c15f83cf0372))) (q (q (w 0x171c405843300ce 0xf0c23e404d81f2 0x10cc02680cb00cf 0x15a2054c1b91016) (w 0x24340e58ab7078a 0x171c1a482c7059a 0x180207cc04d0866 0x6e405480db041e)) (q (w 0x22054c0f90862 0x9ac2b740db87ba 0x2a62e880a881f3 0xe7c1e283dd1035) (w 0x171c1a48533121a 0x202c0dc85550866 0x25cc06d41af809a 0x36e2e3839f09de))))) (q (q (q (q (w 0x1ec4419830902c5 0x241408081030ada 0x40e45485eb08ca 0x6ce2b684891325) (w 0xd40d981231161 0x1e440c9826f0206 0x221c45488930e8e 0x10c42e886551006)) (q (w 0x170c23d843d0b8e 0x64c13781b2806b 0x22a444987470f22 0x40e32a8803110e) (w 0xd44b480190ba2 0x10c42e384e108f6 0x22c448289688033 0x9bc2d486f30136))) (q (q (w 0x221c45488930e8e 0x15342e886551006 0xf8420883df0032 0x14bc29585191082) (w 0x2a42f580db09fe 0xfcc2aa84310692 0x10cc0dc804d0196 0x6615f81af1016)) (q (w 0x11bc5278a150d79 0x13d4037834908ce 0xd600c834b1016 0x512026c4111429) (w 0x117403340a98a32 0x34422a839b1082 0x32e037810d06d6 0xd2400c85d10871)))) (q (w 0xf4166860081a3 0xd406584390a66 0x9dc1a5880b09ea 0xf606883490032) (w 0xf7442082cb0c01 0x6406883490872 0x1b7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19949194611138482535448580),(2,2040039),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,14161617049),(13,10920940888539839766533),(16,515044718053547161499015979150),(19,1044949476249747589),(20,7674566192526900969608),(21,16979533911),(22,61146779990770191806619566153929130000),(24,16711491636),(25,89464311009554755215458329),(26,131956496474265),(28,129757539770420),(29,10330505465492771381255),(30,131954885599385),(31,129659876868988179732037639),(37,15200585531234789654536),(38,7637857377802727260295),(42,70124191552762044386181172),(44,314470925933104650760589877253),(46,3579060206902842753046),(51,1135030266031120540),(52,62644372528673860516952405680494739481),(59,1134999473396588649),(61,9298239993071814344845),(62,80273342496881),(66,47189743978921096183509524786616369169),(67,16711491709),(68,5030552625516973389041000359534712),(69,122060220391571),(70,72845344589573134576918664),(77,15237582624166085664855),(78,6862963503626974257287),(84,1040442027995627655),(90,8191075032088595030158),(91,10330613570575056158737),(92,594257162724064806676216750104),(93,1135039063063806148),(94,1491011),(95,968384434092179496),(98,16711950460),(101,594278926635886234168181596295),(102,1139537709519003701),(103,103912170749980),(104,13490135161),(105,932334193576419462),(106,968361341596360756),(108,10000425012),(109,1080978823024533657),(110,58488181990140950046975194948603789316),(111,10268876852),(113,10537312308),(114,10000310324),(115,5756068780064155664437),(118,67103020796430335752716433),(122,42540427911501232876318991093052129425),(124,111225344837137533896089641),(126,1396163716931985415),(127,212945636025492529259076435972),(128,9150301217023463555192),(129,22655951781149819198931113412450725785306477166672),(131,8892375605650314879142),(133,140202094755926),(136,100615985537171),(138,1080982120351064196),(139,71939609568160480696197255),(142,15101255881),(143,4169401032363879858193),(144,8032780027623381437812186888495159),(147,1148550411634270370),(157,13577884560991651110985),(158,132506654916774),(159,314470926191642825358326612016),(163,8080642276071874658451),(164,936862535436804231),(165,12617996332615759814681),(166,14094540948),(173,1148557009375518882),(174,67102393467518591308046478),(176,4888600521324470866560491344502919),(177,38387453524891682654838825),(179,1148550411634221218),(182,32039854985043497856811012),(183,980554901272097694701622673440),(196,711654505246302225),(198,711654512695975969),(203,42373645600374282755757428710665502862),(208,1153060609002537147),(210,9445881515601102069975),(212,4464440867097980248089),(216,1153045214095073425),(218,9335092916379678318617),(219,548888),(220,1646755),(221,172884213875453066930966378404622432133164),(223,136902687555680),(225,16107044936),(228,732948758678933967724783665156),(230,11342749748),(231,1085495067304075433),(232,11611185204),(234,11074052148),(235,774711505958502453),(239,138548666638360),(241,128462463042712374295846959),(242,3800358072195683131399),(243,886453928013460628651850924038),(245,1585320400987086873),(246,702645114753835061),(247,4464580457792821952520),(248,1040455772629491847),(249,13490257960),(250,819750800968704134),(251,1035927981531660455),(253,84628017354219986402648089),(255,16711860310),(259,139104395600034),(260,1148557009375174818),(264,14362280022),(265,9334737104521325355032),(266,132506655056079),(268,38387564200847577012576287),(269,12684861492),(270,628946386297930151885490462885),(271,1134987379439861813),(273,1044949476249731207),(275,1384500),(276,102266259734690),(279,126457260597391),(280,62644230539395197696144454300842852377),(281,1860056472676524126),(282,1157564203730337832),(283,2029312998639262662664),(284,515044717463179285298995593348),(286,6198614968853300748313),(287,21103948867120188807617410311779491865),(289,62871669742819338093822097),(290,1153051809486839968),(292,16711483432),(293,614081131044651487698590179448),(294,210015244132399),(295,13208337187765825708079),(296,1499188),(297,8892312538760843690117),(298,4685981958111276490793),(299,8560226112736668975239),(300,9408970012505484394658),(301,77380661420846272885686447),(302,111225787599515054718165033),(304,103365100068916),(312,657599221734514775),(315,115462211084441),(316,569519521350397852855865434266),(317,549698878387692532640177594510),(318,76473450484232698465853602),(319,72845455256526777952116878),(323,1126024165750923316),(324,12550823988),(325,12013690932),(326,77078319244881443110068263),(327,1585320400316342304),(328,1126002721851416628),(329,8560194566095243345973),(330,1080987620258488521),(331,12013838388),(332,11074183220),(333,846774597487591476),(335,76775645027646455489872070),(339,2292093043198753985496359578574870),(340,138552827101237),(341,614086268979384843823926411377),(342,14429659269),(343,138546787590198),(344,16711606324),(348,138555176222774),(349,1720444884026351671),(351,1253428),(352,9445881522746920943823),(353,4685968444011242053657),(354,314470925933356875430741934111),(355,124258304204964),(359,1116992774421545013),(360,41210631941392304630815014112490299400),(361,15385156547615750807578),(362,69521425950599287018160262),(363,1148550411634589886),(364,124258908332187),(365,999917328669024391),(366,11275321384),(368,14905446626656480772125),(369,1860056471602651158),(370,103915527094324),(371,67401193503709283850887193),(372,1144046262788145343),(373,42373645461717139747662525823989194804),(374,1139514621251829812),(375,12684992564),(377,16980090932),(378,9408924963310440538269),(379,84628386433217747979804692),(380,128107198849172),(381,103915459944500),(382,9408839391622005768371),(385,144295676237479092629783422816950273032236),(389,72845713664088188186992745),(390,140200551743650),(392,124257968726189),(396,1148522920622260386),(397,257506036793989633953746829320),(398,8560329705973928763527),(399,257515709381291294091886362632),(400,5030589750115670165186199121485849),(409,80273342496835),(410,106391670943718207530532893),(412,887298196832829572),(413,896305396087570564),(414,950348591616016516),(415,124804368744580),(417,178125984538628),(419,132506319429833),(421,115462211051653),(422,1044959371853865012),(430,3837386685925652897799),(431,39881383628527908515178591336019402887),(432,29319919442325929816432660),(438,72544109402987188280639540),(440,206716306792489),(442,623996742055967701241324044340),(443,963883583378350214),(444,1035942826683719814),(445,1035945575865442438),(448,111225344864155832655675433),(450,1040455223410835663),(451,9445818463007429746864),(453,446499651663900788226638423720145010892808),(454,99135754491495030840434713),(455,108206203155103788065808425),(456,1148536113151058067),(466,13154541620),(468,923326993851793540),(469,314470925711982422001839218705),(470,61151141169391593414181528538412556305),(471,932334193106534532),(474,986377388634980484),(475,136347495350324),(476,119860593524899),(477,240188780329932554224498057238),(479,15827792847988184350732),(480,122609976516767),(483,515044718533117470869434802228),(484,16845930644),(485,92369513840680),(488,138554573168781),(490,130302598029444),(491,123706333405224),(492,9445881510652964102334),(493,1148555360644874430),(502,10330316308810393894920),(508,62644372528673860516952405679890702344),(509,131406069620886),(511,89464680084040120937947153),(512,421988520639291050457201501006548221460502),(517,71939646596776410226475208),(518,7933036810931808010375),(521,17114833069),(522,77380661380299578292846751),(524,68177841971287),(526,8215069157966257656968425051930630),(528,4685909891718998056985),(535,38387859393790403114426393),(539,106691873013548586677510161),(540,115461875507252),(541,13490085940),(543,1117015317161820280),(546,16778936483),(548,77380144848943670346965168),(550,28412966809682178847457300),(552,115462210887732),(553,81922609283100),(556,1153061708313092311),(557,1891581668591591450),(561,9408924972110023606472),(564,1148555360108077278),(570,70126184003803232857030790),(576,72544109484030537740894260),(577,11437445244293988294681),(578,1085494518420717773),(579,539068416266718458408634578121970246172713),(584,1540300897656692758),(585,9150490359409638965264),(586,10330505473189151449105),(587,7932780077155946315804),(589,1153061707440677054),(590,9150598493085333971064),(604,1589827299619561545),(605,252565762797351157964002607108),(606,140200551743609),(613,38387453493361538668937248),(617,8043748802220925706402),(620,9335020887380594319522),(627,132506654711860),(628,140202162643145),(629,3579028655863706599444),(630,2292184663154700393794776561139737),(631,8560239617486022017077),(632,16980582632),(633,138553499181212),(634,131951194325124),(636,9372026984761090752713),(638,76473118361778426759159970),(640,9298240003512342618217),(643,9298194951023394496617),(651,118210989957172),(653,140204712779938),(654,896305396288897076),(655,633902377990552182424838856854),(657,77075441242078467832651828),(658,2040049),(666,136905372737737),(667,1585389670891126816),(671,70125482968978886080143413),(672,129755862343844),(673,9408884439714182652111),(674,10330361346456203501573),(675,8560221605838170685575),(676,4685909887870237401113),(677,11474370266987869290534),(680,16913465397),(681,99136381680793537099407385),(685,1148557009375387855),(688,140203907670151),(689,7637744768020833730696),(690,7637744766371566289032),(691,1017926228882333748),(692,1135039063399170220),(697,1139538264241578036),(698,1720444883556900943),(699,9372026980363044241609),(700,1966243),(704,1585336894332592153),(708,314470925933356879279032705049),(711,14429618309),(712,1144046262788341934),(714,1144046262788145326),(715,138551887863880),(717,8707881119672733827124),(718,1134987379439861881),(719,119989097659022580941733892),(722,75264524619575473329963061),(726,92370050850869),(729,1860043277261791305),(731,1499257),(735,986396080735313973),(742,999917325649092740),(748,1585329197751574560),(756,92367097618472),(759,1139534963693428788),(760,38386973864497125079113757),(767,138546787024920),(768,138555109081141),(769,1062977070576648398),(770,1139543212446990500),(772,9445588744786985230388),(780,1134989028707237940),(781,1585336894332592157),(785,62870046294216368882516103),(788,4464440851152645595156),(789,1153061707037786271),(791,136354543026296),(794,1751936540138848260),(795,16107815069),(796,968387732626989209),(797,1787965337157812228),(798,12987016787980630335513),(799,34155733401248888772567060),(800,1062960026132750388),(801,5131999332532265356726569031352465),(802,139104864895072),(803,1116972980930379901),(804,31435871731111196889497625),(805,12986944728737727979552),(806,3547447),(807,1139528366891671624),(808,16980148387),(809,89464347903039054343864345),(810,117658012811350),(811,3547409),(812,127008492937417),(813,572010482681241629),(816,2892057),(818,3514649),(819,3547417),(821,3547421),(822,684616420914790424),(824,131957436235919),(829,3481897),(831,3547433),(832,14942340130748496445506),(833,1783483730447679532),(834,1819512527466643500),(835,140204712779959),(836,4685981958108659130390),(843,140203907473567),(846,99136086609449551411879944),(847,80273342496875),(850,139102582915100),(851,900800198816596040),(852,62569327476838052316414088),(855,34155733401243940500439048),(856,139654889193525),(857,9298239987019668201577),(859,1134987379439861884),(860,1143994578694602878),(861,14610298737421724516418),(862,131956026753228),(863,963850593599782998),(864,819735405523927094),(865,1035908187637710950),(866,8560194581489681236103),(868,3449175),(870,3514711),(872,684627416702812184),(873,138553900974133),(874,1008886589873487968),(878,3514721),(881,1148541614467727495),(882,139100905914530),(883,3481959),(886,1585336894333083680),(887,16712081633),(888,9445746393866707402911),(890,3121521),(891,13614165527149926465544),(892,3481969),(893,132506252288136),(896,1117012568181407864),(899,3449209),(900,623991300413729154540505931863),(904,4361238031037259339522879969820697),(905,69824827285535),(907,7674768869354546274446),(911,2576145825548512415943817095938080),(919,16980582601),(920,115461677079162465094197310),(924,139104395796628),(930,279805582297442755326731616278),(933,15237474523478155927577),(936,51510160980015761200673883918822588432),(937,1335320),(942,99136086640987943144554504),(947,1116972980930379829),(955,138555175993397),(957,29319661219451688064376857),(959,139104396042404),(960,31435650338658765123092488),(965,99136086532888357612363801),(971,130857387614409),(972,138554572144693),(974,16711024712),(976,140754200436937),(977,2039860),(982,83566508015640),(983,131951932645510),(986,138551887462453),(987,140203907670214),(990,21103644608692608973194863281422131204),(991,74960817064825511073480744),(992,572010482681241625),(993,102266460979345),(995,14647012062339038109700),(997,36573843150775042707718161),(998,14942159953224739758086),(1000,12987016787982039621649),(1002,1139537163924217958),(1003,1139533865389334624),(1004,4685981958661636341798),(1005,108203546837467972772487209),(1007,67102725648525156399825031),(1009,1035937876733272169),(1011,900803498021822473),(1013,1396172513025007638),(1014,138555176222816),(1015,3579091736498079531030),(1018,75567051024171495647273014),(1023,14610330271413866733609),(1028,7933045821429597331606),(1029,13490135187),(1031,8523364151436311257238),(1032,5679698671254388260722213331869718),(1033,8892375605649576943782),(1035,8560329705973458960519),(1036,1139543210366369956),(1037,981900731069595794),(1038,4685909891718528106521),(1039,14430027871),(1040,9445881522747994726607),(1041,46528091514915948631836379312331939865),(1042,140204713058492),(1053,3023129),(1056,16980508878),(1057,1116994974048518160),(1060,140204712902839),(1062,66525352976425),(1065,1116972980930379896),(1067,12986944728737324965905),(1074,141304223744096),(1082,11363433064927097757716),(1089,140203907670182),(1100,500916415587240220985275169935878724730926),(1101,544992736026689568),(1105,123151745204276),(1107,76776087835072066945089722),(1115,139104864895004),(1116,99136086609449551411879961),(1123,3383639),(1124,31133308234815862091358230),(1125,3383607),(1126,2547993),(1127,2287643980713353723924),(1128,1720444883153903647),(1133,1265559328744988697),(1134,29319919505384022590332953),(1136,3383679),(1138,8191322758109539254407),(1141,141303955292256),(1142,1134995625105686558),(1143,105014904504479),(1144,1116981226327769118),(1146,10268639272),(1147,9408979024652004483192),(1148,9335169459981828497433),(1150,10330568524683647590408),(1152,1153061709118423199),(1153,1153061709118365855),(1154,141295700902008),(1155,1049422284114690072),(1156,127556839325832),(1157,1139543212044132548),(1159,29319919505397767626555414),(1161,8053391384),(1164,1585329197751713865),(1165,1153060608666992819),(1168,1035947774888738918),(1170,7933005284632488460420),(1174,968389382095757447),(1175,3383655),(1177,227055460081686),(1178,1860043274644168726),(1180,4685909891720205828118),(1181,14430011540),(1182,14094508180),(1183,227052842434582),(1185,14899929238),(1186,138548666081304),(1187,138550679355445),(1188,345764107516461582118808967110381446242440),(1189,5152286701149998147341654684778638),(1190,127558517072036),(1191,1017933926738911410),(1193,226505905651744),(1196,572010484829044768),(1197,129757943185445),(1198,13490094227),(1199,4685981958111478079561),(1200,3449161),(1201,2892105),(1202,31435650338658765257310216),(1206,84628017435285879810891796),(1207,9298240004618700030148),(1209,1139538264241840329),(1213,9445818464106941358256),(1215,1585329197751541792),(1216,1337586683192967176),(1218,3514697),(1219,9408771818932743168154),(1224,99136086640987943144570948),(1226,2576145826757475129042745399255088),(1227,3481929),(1228,257515709381291294091886379016),(1230,154487893917728),(1231,3579028655863706583048),(1234,127558516768901),(1236,11437553313091718209561),(1238,1585320401456832537),(1239,3800421132487614603286),(1241,10330424401798990340103),(1245,10330505466592283009046),(1246,9408965508355497320607),(1247,1720444884228038750),(1248,2576128490155799620174094440783916),(1249,5679624391829790533496166651469832),(1251,8781695141208057848015),(1255,14430027926),(1259,1148554259522117752),(1260,8191210140627843072027),(1261,17114800329),(1264,9445818456958974943392),(1269,1153060609606951100),(1270,8855401035659521876039),(1271,1044962122310688903),(1273,130857387475110),(1281,138553498476640),(1282,8855121781692070961176),(1283,981897982155882520),(1287,1080973869852729385),(1292,77380661434360918045065336),(1293,9150589481488032718968),(1297,140204712902846),(1300,88521222373392),(1302,1153024870512328767),(1304,9150553421901131186296),(1305,140204713017532),(1313,132506990731460),(1316,9335061360393679216661),(1317,9298163434072474353694),(1326,122060220211335),(1328,99135754491495030974652441),(1329,108312969494662),(1331,14429184023),(1336,257506036793989630105254789128),(1337,132505581248713),(1341,77380550740367529594552350),(1343,1396146123605008409),(1350,1589788262325731336),(1353,31435650401713008532815880),(1354,1148548762098712766),(1356,968389382095954055),(1357,122060220711062),(1358,77380661434355418943291554),(1359,74961333834901890245099640),(1361,257515709381282286892631638024),(1363,1139547059797999736),(1366,9445818437715709124753),(1368,111225640025578960065265737),(1369,38385424085766964454301704),(1370,15237582615368918556697),(1371,9150670547930928717944),(1373,4685909874125201203225),(1375,8892402627796626940069),(1378,132504910110884),(1379,122408425186410819356295234),(1380,119688342092277903713206338),(1383,140204444623049),(1388,999917328870326343),(1391,29319919473846178935898120),(1394,139654956302364),(1396,279807093712985205292776423456),(1398,968389382498754719),(1399,237501021814816),(1402,77380661420845722727334094),(1403,77380661434356521609445582),(1408,4685981958111478136864),(1414,7674638256168252850309),(1415,981897982156013608),(1417,7379517332449589927959),(1419,4464621025928227135520),(1421,12986944728737324933137),(1422,84628386433217748785111057),(1424,9445818460806795862192),(1430,34156213156237183216386080),(1434,1080973873006977129),(1436,129757943226564),(1439,1008926177124515936),(1440,12618036868861838041110),(1444,38387564205347329960124424),(1445,4685968447862754230310),(1447,436899197472735254),(1448,262470492037476332790507159556),(1449,3800421132487614603289),(1455,309519165997544756919495245870),(1458,14430052500),(1462,9335133426783810166805),(1464,8486511172590022500448),(1471,1135039063399170237),(1473,12101681162681919782980),(1476,4464607518978239553577),(1477,31133418915280303409061913),(1478,34155991763769906499420168),(1486,1148557009912316094),(1487,118211594543254),(1495,14899929286),(1496,122060220809351),(1497,10330613552982870097937),(1501,999917328669073543),(1503,14899929223),(1504,138546787041332),(1505,8523395679382683246727),(1509,14093884491596093464663),(1510,12987079847173117632585),(1516,139100904914972),(1518,89464975227449398050234376),(1519,4685981958111478079520),(1520,9150598490336890331256),(1523,1153061709319610556),(1524,1080990367828746281),(1525,77380144848943670346776751),(1526,9408956492908697215096),(1527,1139543212043870372),(1528,1148555360644874399),(1531,1148555357825917087),(1532,170437120548886),(1533,9408956494009484279928),(1535,9298240004617693397188),(1536,170435509936150),(1537,1585329197751148561),(1539,62871780364728738858016904),(1540,9445881522747994783951),(1543,77380661434360919722803320),(1544,963883583378350223),(1545,99135754568056224505733137),(1546,140204712648866),(1547,1153061709319626942),(1548,16979877916),(1550,15200689136018263826505),(1551,8486204919017993150497),(1552,9150485859658302169097),(1553,9445881522749135708280),(1567,279803768797938268057018507284),(1569,77380661434356521609183406),(1572,1265559328208117785),(1573,10330505459994743455761),(1575,154485075001366),(1577,124809201172684),(1582,1585336894333050912),(1584,139102046715944),(1586,31435871731111196889522201),(1587,9408965504507206820030),(1589,29319919473846178935914504),(1595,15503794340),(1596,512564606734553706001419346056),(1597,139103389196452),(1599,139104865599608),(1600,628946084029563747881694118054),(1603,67102725648525156399890567),(1606,14631420101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65a091c8410c01 0x5164de81f70442 0x3e404282df1465 0x1b6c2a6866b0df2) (w 0x122c2628ae90dc2 0x2160c9826f113a 0x1ec4080814500a1 0x40c45885dd010a)) (q (w 0x13cc1f083e30e8e 0xec41e9841107be 0x224c3c888030246 0x13fc29788871152) (w 0x6dc1f980db073e 0x24f40608439024a 0x34432a806f0152 0x202c27a80350196))) (q (q (w 0xd2400c82770696 0x64c2644035807a 0xd9c091403d8812 0xd41d1839b0a5e) (w 0x202c27a806f01a2 0x641a583490872 0xe64037833a806b 0x1fc2d240518746)) (q (w 0xcec429833f073e 0xd2421c880b0372 0xd429580190696 0x1804292803480df) (w 0x10e4037800f08d6 0x14ac028840f0786 0xd2440580190696 0x63201ac0350372)))) (q (q (q (w 0xd2028c18104f2 0xd2400c84390ba2 0x314c2ab86028033 0x1e84300403588fa) (w 0x8342a0406f8b5e 0x8c04085d100de 0xd4219846b127a 0xf0c2128427081e)) (q (w 0x641a4839f0732 0x11ac01a406f8a56 0x1fe539852b08ee 0x1e4011853f1279) (w 0x82c0eb40858692 0x16bc2ed86008153 0x8c01783a309c6 0x17345b2852b0692))) (q (q (w 0x75a065cb650372 0x14ac567821d039e 0xe8c0128601158a 0x117423e8067158a) (w 0x4741b4807f0196 0x1744037852b0692 0x2afc05485b880ff 0x2adc01783e708ea)) (q (w 0x1ce42ab8c7f036a 0x14ac1a4855108d6 0x21e400c876d00de 0x1802017c07f0ba2) (w 0x17441a4802f1032 0x155c31085b4805f 0xe4c1f3853509e6 0xbc002847506f6))))) (q (q (q (q (w 0x14ac1a4806f00fe 0xd1c37d847c805f 0x1ce414985c700e2 0xc0f685bf127a) (w 0x14ac00c8349005e 0xcf42078148805f 0x6e421a881b09de 0x95a037c52b0692)) (q (w 0x20203fc00f081e 0xe644a68427041a 0x35c19d833f073e 0x640dc806f127a) (w 0xbc23c846d00fe 0x94a037c3490a56 0xbc236806f010a 0xeba017c52b0692))) (q (q (w 0x171c40d807f069a 0x38c23c893d08da 0xbc1d2852b0372 0x109401a406f8692) (w 0xcec1d483af0732 0xbc1d2852b0372 0x88a01ac06f0692 0x114203fc07f0836)) (q (w 0xd2042c34d0b8e 0xbc042834900fe 0x173c03b40358a56 0xa6427140779136) (w 0xbc295893d00ff 0x2a601a84330692 0x1f2a028c05100ed 0x1d043fd8b71031e)))) (q (q (q (w 0xfcc0ef80510f0e 0x22c40c8895880a3 0x8443c8876d110e 0x2a42d5860700a2) (w 0x119c1d8806f0032 0x118449e80c108d6 0x133c111842708be 0x14ac04283b51762)) (q (w 0xbc22e83a50372 0xd4c01a84330692 0x132433082f680a3 0x1db444388330322) (w 0x1de00c82110f22 0x14403fc5af00fd 0x2141da8223127a 0xbc1d281b90a56))) (q (q (w 0x14601a84330692 0x15203fc07f0bb5 0x13c02886410b62 0xed4111807f008e) (w 0x24f41d281b9010a 0x14ac01780350866 0x6343a040478692 0x13e0c081770312)) (q (w 0x7bc3338aef16e1 0xfcc0ef804f026a 0x13c4ce8bb280a3 0x1efc3b688870e8e) (w 0x1c4021804100a2 0x1fc023839f00a6 0x119c0378019099e 0x117449e80c108d6)))))) (q (q (q (q (q (w 0x109c1f9843308c2 0x21401a83b50446 0x14ac01783a50372 0xa644a640478692) (w 0xd4219893d008e 0x280a017c52b005e 0x11cc44340358fae 0x24f42d6807a808f)) (q (w 0xdd401480a70502 0xd240018075161a 0x119c14a86450302 0x221c3178099005e) (w 0x60c3d8818f0e8e 0x643b680470f22 0x13d405a895c8053 0x264014823900da))) (q (q (w 0x1d1c237862f093a 0x1e440c1818f0f62 0x221c2338295008e 0x60400c876d005e) (w 0x13e06b895c8053 0xe6a028c06d0099 0x22413d83e50496 0x13c31b84110132)) (q (w 0x60401783490372 0x62c3d881950e8e 0x1db401481910f22 0x13c27a40298032) (w 0x1be017807500da 0x21e40788a8d03d5 0xa400c876d16ca 0x1efa038c473110e)))) (q (q (q (w 0x1c406080e1023e 0x22a42398887009e 0x14c00c876d005e 0x13e3d8806f0e8e) (w 0x1c61ef815f02ed 0x57413183170b21 0x102456f407b87e2 0x1ec23f84a7110e)) (q (w 0x22a41a483990a32 0xa400c876d005e 0x214c1b3809f0182 0x10c03880d701c2) (w 0x35c0708853013e 0x13c037874700a6 0x22c424484ca80e3 0x15ac18083170812))) (q (q (w 0x11cc1f8817d110e 0x141438f407b9152 0xc3c08b807f9126 0x1b843338b1d1066) (w 0x221c4588409098e 0x11fc2538bed07d6 0x10c3df826f00f6 0x2c001809f06ce)) (q (w 0x1fa001c3a71152 0x944018c7704de 0x22a4204802900f2 0x23f4419407b805e) (w 0x199c03d88530222 0x1ee20484c70dc2 0x129c5f688871162 0x1db401788a908fe))))) (q (q (q (q (w 0x1d1c02980290032 0x1fe5b28879074e 0x22a4458848900f5 0x1d1c0298029005e) (w 0x643b68b6510f2 0x25bc1f78a9480f7 0x2040a0853302f6 0xbc00c834910a6)) (q (w 0x2444e14081874e 0x1db433386570146 0x2143708c02810b 0x20403c880304de) (w 0x102403d831708f6 0xc03f8473110e 0x643b6802f1152 0x1bc3a380530052))) (q (q (w 0x1c45b28879009e 0x24f423d8bfe8007 0xe9c0388003072e 0xbc31b802f0692) (w 0x13e23d86008007 0x21e4078848b18d5 0xa400c876d16ca 0x22a420487b100a6)) (q (w 0x221c0d58747005e 0x594001819b035a 0x305451140038006 0x11fc24488b100df) (w 0x1b8401481b90986 0x4d42e988af0cce 0x1e4406480530052 0x1c600c876d0006)))) (q (q (q (w 0xf1c13a80970e2d 0x10ea03cc1a305ca 0x300c3a3407b80e2 0xdc03d84f500ea) (w 0x227442885d901ba 0x30c01788a90052 0x1db40018791018e 0x2f2c45840378032)) (q (w 0x1ee07b83b680eb 0xdc37086670266 0x643b680530052 0xe94429403780e2) (w 0x133c28c834d13de 0xd2441984831126 0x4d432e88cb00e2 0x643b68053006e))) (q (q (w 0xde03882510052 0x1c401b822703e5 0x2e7c63f8600806f 0x10c41a483a50166) (w 0x1c601b887916ca 0x2a6452e83211065 0x10c4011807109ea 0xdf401b887916ca)) (q (w 0xc00c876d005e 0x11c416888ae8007 0xbc00c80531152 0x1d1c0018887023a) (w 0xbc01184f500da 0x2dfc2e9829a8047 0xaac27a403789c2 0x25bc1ca8037004a))))))) (q (q (q (q (q (q (w 0x24f445785cb0b8e 0xd24011846f08e2 0xc443802f1152 0x2fec30f84cc8047) (w 0xde2388600804b 0x221c1a48023074a 0x30c06e40038006 0x1b5c17b85450bb2)) (q (w 0x113a011c93f0cba 0x36427a406d8642 0x1c60178b650a2e 0x1fe26785190175) (w 0x11c4317836706e9 0xbc23382950736 0x214a040c0030692 0x98402a80e50d8a))) (q (q (w 0x15a45bf823b0536 0x151c4294055879a 0x31fc14d826101ca 0x172402a80858be6) (w 0x14cc0e68641058e 0x156001802f0692 0xdac1f9825100ed 0x394429839f06da)) (q (w 0xa6c13080c101c6 0xd240dc808516fe 0xf340408003005e 0x199c58e83b680ef) (w 0x104426487470dc2 0x154401802907e6 0x20444380190eda 0x22663283b6810b)))) (q (q (q (w 0xd4c1b288930a0a 0x31fc43c8085073a 0x74414c856916ca 0xbc454834900ee) (w 0x200c00180190eda 0x253203bc3cd00aa 0x222042c5c9052e 0x22a4282808986a6)) (q (w 0x132421b87468123 0x2441ce83f30822 0x22a4443850518fe 0x183c33880a4813f) (w 0x18cc186832f065a 0x28c57a80748147 0x104431b843f011e 0x19fc47083ff0e8e))) (q (q (w 0xf0c26486e10dae 0x221c449850507e6 0x2241ce40a39152 0x141443c809f0146) (w 0x74414c889316ca 0x170426781c103aa 0x21403b84db09c6 0xbc45483490372)) (q (w 0xc01480190eda 0x1de02a88030102 0x13621a804d10a5 0x13414384831065) (w 0x193433f83ff0e8e 0xfc2026c4c30dc2 0x148c2c680a10122 0x13423f848b0f62))))) (q (q (q (q (w 0x13fc1e488871152 0x22a44438bdf1162 0x6e41e480a2809b 0xc014802f0692) (w 0x1db45b288790a32 0x13427940858032 0xd7407b8022809b 0x2274428883303c2)) (q (w 0x944011c76d1006 0x13431b80898f22 0xa41a481b9010a 0x13fc02a88030006) (w 0x7440ea81c11126 0x221c00c876d09a2 0x21e401788a90102 0x1dc28c829916ca))) (q (q (w 0x13423d8088809b 0x22a414c8b6510f2 0x221c0148019005e 0x224c27f80550102) (w 0x1d1a026c0770a32 0x19941888565163a 0x138434d856907a2 0x11e414d85c9054a)) (q (w 0x38c10d847b0c6e 0x8c0f080f70f22 0x22a41a482511066 0xa400c876d005e) (w 0x200c04088870006 0x146444984ff00aa 0x20ca011c04d00ee 0xdac54c80e300da)))) (q (q (q (w 0x21e45b2843100e2 0xdf404088870046 0x221a011c0190eda 0x156011804d806e) (w 0x2402036c6010045 0x1de2ee87b10c2a 0x24d432e40819162 0x169c41d812a810b)) (q (w 0x15b402f826f01d2 0x224c401874708aa 0x14cc1f9841107be 0xe7c1cd84ff0a32) (w 0x31fc27483631162 0x22a41a48b650182 0xa400c876d005e 0x22c2001c06d0006))) (q (q (w 0x7ec419884918ba 0x1db403680230052 0x15400188790032 0x1b445b86d70cba) (w 0x20cc424807480bf 0x122c040407581ee 0x22c4424883311ba 0x11ec3c8807505c6)) (q (w 0x224c01788a900aa 0x1db40368023036a 0x238400188790032 0x1a1c420405f80be) (w 0x22a44df88b080eb 0x20ca040c8e108fe 0x1b8433381fb00ea 0x20423d87910986)))))) (q (q (q (q (q (w 0x224c01780550052 0x1db40368023036a 0x11fc00188790032 0x17c23f895300be) (w 0x2c3a001c02900aa 0xa63f1830b090a 0x2cd202ac1d10535 0xa62f487f90052)) (q (w 0x8a202fc5cf0795 0x226c0e883f317d6 0x177c2cd8c610052 0x27ac0d085c10b8a) (w 0x200411a8557040e 0xbcc1eb87fb0f72 0x1de2036c5cf100a 0xf5c3fd805f047a))) (q (q (w 0x2042e8806c8103 0x1fec02f87790322 0x11ac014406d87ae 0xcd2014c5cf100a) (w 0x2e0a040c47f0966 0x67c31c813906a6 0xd0430d879b0212 0x20416d80d31276)) (q (w 0x261436e82dd18c2 0x1d5401485d70e1a 0x1fdc02f877900da 0x1fe41eb87fb0f72) (w 0xa62e788050bd2 0x1fe46308363017d 0xa42e788050bd2 0x2bb423586bc8053)))) (q (q (q (w 0xb04420405f88ee 0xa4124880280db 0x2062018ab08053 0x21e2044c0190ee1) (w 0x2482048c8691682 0x271a04fc701000a 0x3dc22640a387c2 0x29e0ce835e814b)) (q (w 0xc642c685871885 0xc2446740a9953a 0x79a059c18b01de 0xbc3af40b58cea) (w 0x2fe2e7876c8177 0x32e07580f30c69 0x34603289810065 0xa3c02d87c702dd))) (q (q (w 0x199436e8135025e 0xbcc1e68a3281a7 0x36e0e6802881af 0x376082810d10a5) (w 0x20cc3d8865b0f21 0x13fc59c889281c3 0x4060fe820503c2 0x1ea43c381850e81)) (q (w 0xbc42f4103831a 0x43638d85ec820b 0x16f2088c019104d 0x15ec231816707ba) (w 0x45e28a861d0f6e 0x12c42a185c108d1 0x3dc60084f68247 0x51623b84d88273))))) (q (q (q (q (w 0x526281850d1125 0x1e120aec5cf0bfd 0x213441c415f8056 0x59e015882882cb) (w 0x5be24c849f0771 0x1adc27a86ef0c8d 0x298c19f84f50c0a 0x6a41a98bae82ef)) (q (w 0xa41a0834f02de 0xce40bb87530a5a 0x1a9c27a86ef10a6 0x1bbc27a416f823a) (w 0x5bc35f82710fca 0x18142ce416f8672 0x13fc27a833f14c6 0x142c043802882ef))) (q (q (w 0x5dc3f280050d86 0x1adc19c81b90d4e 0xcfc53184ff0c0a 0x181410f408789ea) (w 0x13d419f8a630a52 0x111430b88a682ef 0x1411284310bb6 0x19240f08028830b)) (q (w 0x21c15880310d82 0x61435f83570ea6 0x14a419f8a630c0a 0x1a9c00286c309ea) (w 0xc60bb83390372 0x5bc36a81911831 0x21e19c87530fd2 0x18a406082f30535)))) (q (q (q (w 0x21c5f787530052 0x1a9c2e785d10fd2 0x6f401888530372 0xcfc27a8a630672) (w 0x21e35b86510063 0x20920b7c2cb0ecd 0x1adc27a80870412 0x8fc12886c082ef)) (q (w 0x89c014890b0d4e 0xc4199833f0d3e 0x1adc23886d509ea 0x5dc35c80150ba2) (w 0x1ada0c2c6b708f6 0xadc360418988f6 0xd5c3f780f7031b 0xc449d86bf0912))) (q (q (w 0x1e7404f81770d72 0xebc1da81850e02 0x64403e80870752 0x11c436a8189002a) (w 0x39c3d140158d6e 0x6143808189002a 0xea41da83af024a 0x5bc15f4015810e)) (q (w 0xebc00a8a07013f 0x5604383a9076a 0x21a073c5390051 0xafc33640878022) (w 0x5de09281b482df 0x10fa0c2c4b31775 0xe9c242418987be 0x3e628280f8832f)))))))) (q (q (q (q (q (q (q (w 0x13f20cec5790901 0x66c13d41ab8372 0x1e610d8078835b 0xbaa0d7c21b078d) (w 0xa0c01441b38332 0x6de2988028836b 0xa20dcc53b0051 0x148401441bd8a5a)) (q (w 0x72e2938028838f 0xa20e6c2c90051 0x89c01441cf8566 0xa60f4802883a7) (w 0x75a0efc1f903e9 0x7e429e41d783f2 0x20e0fc808283cf 0xeb20f4c1f9059d))) (q (q (w 0x12d454d41eb8b32 0x7ce2e7801483db 0x5427a85290c8d 0x7de06d84de83eb) (w 0x7dc00ac5d30029 0x7e60fa8031067e 0x7e40eb82991275 0xcfc26d84df0482)) (q (w 0x77a018c1f50062 0x6f40fb41d784be 0x7e45a9879c83eb 0x1b0c04f86d100fa) (w 0x27e429818d000a 0xc604f80310d7d 0x116c243409f83e6 0x54c061863b05a6)))) (q (q (q (w 0xa7405e80c702ae 0x141658764831b 0x21e41ab814a83e7 0x5dc300414b90d2) (w 0x10405541778eda 0x9643054041815e 0x9c04f40af8c1a 0x133c27c83e1063a)) (q (w 0x7de1b487970a32 0x207a036c43100d9 0xd4c2a541f986a6 0x1154117817c83fb) (w 0x83654c80708417 0x5040a1809d0061 0xd2018c17902fa 0xd616588870886))) (q (q (w 0x1f4c06b851b167d 0x8542358602813b 0x35e2ab84cf0a2a 0x96a0bcc3dd0891) (w 0x15745f382ed0786 0x34043420f8bba 0x1240bf4087800e 0x4642f28a9b029e)) (q (w 0x292c18b82f50c56 0x2c04387b314f6 0x1262e8816e8017 0x208a0bfc02f10d5) (w 0xbbc14d421182d6 0x105453d81d10b8a 0x8420b5c08702d6 0x5ac3d98a7f119a))))) (q (q (q (q (w 0xdf40f085d10c32 0x5ae1578049112a 0x29fa043c087024d 0x84432e88cb051a) (w 0x292c18b82d6824f 0xdf409342178f66 0x21c41a82170092 0x141a024c17f02d6)) (q (w 0x6445724087805e 0x71c0148106824f 0x5ae17985f4820f 0x21020bfc51b1081) (w 0x4c04f42179042 0x138a004c009001e 0xb52007c1bd01b6 0x3a009c4a10dc6))) (q (q (w 0x1832007cc8d0ab2 0x2d4c41a40db864e 0x126c35e421d912a 0x11bc004421f87b2) (w 0x119c4f080088443 0x8820d3c1a70de2 0x88e4f0822188ce 0x21ba09dc13b10c5)) (q (w 0x2640044035806a 0x1c006809e844b 0x62c3b740078022 0x6442ec400d8f66) (w 0xd601a87628023 0x187422c81230011 0x116400441238af6 0x83e2ad8613041e)))) (q (q (q (w 0x15ec0e3897b0245 0x25ca091c1b50c3a 0x272113c4cf0a32 0x2762fb8865034a) (w 0x2ba02ac2fb00a9 0xa244a740af897a 0x4a433781c8834b 0x75a00dc01b0196)) (q (w 0xbb2065c8830ac2 0x4a6412820f0b06 0x220ebc11911c9 0x11dc2ad820f88d6) (w 0x8d6089809e845f 0x2bda11ec5d102b9 0x1c28d42418c2a 0x92e2e881d28493))) (q (q (w 0x90210bc615042d 0xbf458642418492 0x5c40ea87c30536 0x6cc03e86370286) (w 0x33c24b81190226 0x6040c884570f26 0x7ac03483530e92 0x175445584030d3a)) (q (w 0x19fc03285130862 0x1be438689850e1e 0x1ecc18b83710e16 0x92c2fb816f00de) (w 0x2c0244069800e 0x199c10880690c3a 0x1bc43583710e1e 0x174412585f702de)))))) (q (q (q (q (q (w 0x17440378bc1000e 0x2ec4038400b800e 0x173c2e884310016 0x8bc10b809c8017) (w 0xfb2024c00b0ba2 0x124501406981de 0x174c3c9400b8016 0xd040d4815c8093)) (q (w 0x147423883531276 0x10c45d786e30ba2 0x165c003824b0016 0x2e0058471023a) (w 0x22037c00702fd 0x2c25884ab08ee 0x2c5c00788aa80fb 0x1f444482bf001a))) (q (q (w 0x2425a84a108fe 0x174400584b10956 0x37c0a6400d8b9e 0x11dc11e400f8862) (w 0x2c25884ab0012 0x62c23c8772813b 0x1b7426180090322 0x11fc04e85d70e1a)) (q (w 0x2c25a84ab0962 0x3a04ec00d0a26 0x12c425580090ba2 0x128404e87630016) (w 0x3bc451400f8016 0x19425a87a90266 0x3c2eb870f0cce 0x128404e800d0a26)))) (q (q (q (w 0x1e1a006c5d10016 0x3c006818308f2 0x12d4250809d0f52 0x2c25884ab0012) (w 0x3e23b876e801b 0x36006807d0b2d 0xd141b483c30731 0x2760de8b2080fb)) (q (w 0x19c492840d013d 0xd140a683a501c6 0x1744006851708ee 0x12ac00484a10862) (w 0x2e003800b0962 0x66404682250159 0x1b5c4708574801b 0x19e1fa848d098e))) (q (q (w 0x21a2046c1970e01 0x23206fc1490006 0x5e422b408d842a 0x66c18983308287) (w 0x27c6438a9a8293 0xc5c1c8819b1462 0x265c1c5414d896a 0x123c10c415d8cf6)) (q (w 0xaec24a802c82df 0x1c94374824f0cce 0x34c59686e10dfa 0x3240c8856d12fe) (w 0x12c4120402d8806 0x2274016886882e3 0x5c4458800310a2 0xb645480df1126))))) (q (q (q (q (w 0xb40b8c1cf1065 0x221c3b687911082 0x1ec40748808805b 0x21a420180b309d6) (w 0x124a0bfc0c90322 0x6241d087b10756 0x19640e58aed08fe 0x5c41b7843102fe)) (q (w 0x22a410b88411162 0x1db43c88887005a 0x44c22b402d8c02 0xb623d802c82ff) (w 0x19640e5807d1435 0xb6016860080fb 0x2ab4372809d0485 0x13ac1f984050e8e))) (q (q (w 0x1ec43138191036a 0x21a43c880c90166 0x27640ac409d800e 0x10743a382e10346) (w 0x199c33581e3092a 0x214444e86e10db6 0x190a0acc1e50192 0x10143a38aad0346)) (q (w 0x1ec431381590992 0x34c392869b0166 0x3244288191113a 0x12cc63f40d3800e) (w 0x3a407580d282b3 0x2764348791013a 0x157c074814318fd 0x27418088ef119e)))) (q (q (q (w 0x189c0c881b502b2 0x1e4406480b30f62 0x31fa04ec0070862 0x6f42ab80d3870e) (w 0x50a075c627036a 0x3a423b8c7f1436 0xc0447788cf0abe 0x50e00384310c4e)) (q (w 0x51455b8027153d 0x27423b80e708d6 0x1e4406480b30f62 0x156c50c4027800e) (w 0x189c01388b10412 0x224c0b88601000e 0x9e016876d110e 0x16f413380970859))) (q (q (w 0xa42bf881312f6 0x3a411b4029838e 0xdbc409845703b2 0x11dc63f8c211436) (w 0x50c01486e5155a 0x73c41981c70862 0x64400381b50c4e 0x1e4403e80c9110e)) (q (w 0xa601680270eda 0x1ec40e780b31065 0x1e4406488870052 0x9c09188b10eda) (w 0x9e23d8601005a 0xa623c846d0011 0x1d1c6108405133d 0x9c300402d90d2))))))) (q (q (q (q (q (q (w 0x1f60278790804f 0x22ba04bc22f0c01 0x18fc434409d88f6 0x1e440c880c90006) (w 0x22a401388870eda 0x46c07a40b3809e 0x189c3d881a303d2 0x1b8445888af0b02)) (q (w 0x11fc33380970ba6 0xb40328361026a 0x644059802710d2 0x1c3b680c9110e) (w 0x9e02787910006 0x8a2016c1b10c5d 0x1c477404f800e 0x2ce00387c2812f))) (q (q (w 0xeba073c0070679 0x1c26940f5800e 0x48e003851c8237 0x56a0a1c0070a45) (w 0x1c60a4145800e 0x56e003827c82b3 0x6b20cbc007040d 0x1c20a4199800e)) (q (w 0x1e60038078835b 0x45a0d7c007035d 0x1c0544117800e 0xc600380308153) (w 0x2ba0d8c00705e9 0x1c09440af800e 0x18042388026800f 0x78437b8380804f)))) (q (q (q (w 0x2102094c5110ada 0x6d621881b3973e 0x17c2084c0270212 0x100c08487b1091e) (w 0x426454888710d2 0x424419810f0369 0x1bc4584109804e 0x18043c8810900df)) (q (w 0x16ea01bc0370006 0x5e41fd84550312 0xab40cb855701ba 0x189c23584770e02) (w 0x9e3008027006e 0xde031826f0251 0x9e300847b004d 0x19fc4b086f903d5))) (q (q (w 0x1b6c2b5815c81bb 0xaec3424109965a 0x9ac0ee86f6821f 0x93410140f981f2) (w 0x734013415d83ba 0x71e23d8788837b 0x6ca0dbc1b70bb5 0x7e426041b381d2)) (q (w 0x199c4cb86e11172 0x3d20e5c4030cc6 0x21041e0808b030a 0x163c220847b0ee6) (w 0x6d407481310182 0x1c440c581910396 0x2fa4218840300ca 0x1844036408b800a))))) (q (q (q (q (w 0x8dc07481b480db 0xadc41840f583c2 0x224403280f5039f 0x22e0458b6d000a) (w 0x11fc45c89630981 0x100c4e7894306a6 0x1eac3f5879e81eb 0x19345df80150226)) (q (w 0xe3454986b508fe 0x163c22081150682 0x3d407481310182 0x140e587110316) (w 0x2fa4218840300ca 0x560458799000a 0x3a45d781fd0fd5 0x1d3c42081b50966))) (q (q (w 0xadc3ac81e102de 0x143b2876b0ada 0x22c03687708117 0x251400a800517d2) (w 0x5601381bd002a 0x12cc373838f175d 0x3a43f588410d32 0x2fa416187a5036a)) (q (w 0x21842b6875f037a 0x544338027000a 0x22c15b88268117 0x21b2045c027002a) (w 0x54013808b00da 0x6da00ac0150f6a 0x543bb80270c4a 0x6cc11b406d804e)))) (q (q (q (w 0x10c415b882b03c2 0x11c4524800510fe 0x19401380150eee 0x11c43bb406d80da) (w 0x9c00a806d0ec6 0x217c23887b480db 0x9c165801500da 0x46c1ef8bae802b)) (q (w 0x11dc23588410356 0x17e218805e80db 0x1a243e381c500b1 0xa7405e88750d06) (w 0x58c183830503c2 0x1faa02cc5050ada 0x22e465823314ce 0x2d9402c87af0f25))) (q (q (w 0x1ecc218892d1142 0x2254045868d02de 0x18dc3c94059800a 0x10c457680590192) (w 0x1444a816f0f66 0xdf40e1872f1166 0x5bc02f874e80b3 0x1643b287710ede)) (q (w 0xdf40e18027000a 0x9c0df81bd002a 0xae202cc5d3002a 0x1642e9852f00da) (w 0x544ed8015004e 0x5600a8019004e 0x176c00a8529004d 0x5601380150c5a)))))) (q (q (q (q (q (w 0x165413287df06ed 0x28c205829f05d2 0xc1c0ed82a6804f 0x5c202cc26b01ee) (w 0x1b84032866703f6 0x644201897f12ca 0x37c3c8888706ae 0x33423d84711126)) (q (w 0x21a44548879115e 0x17e2e9876d002a 0x1b600a817710f1 0x131a02fc00300bd) (w 0x113443c408b8972 0x1a5c55340a3802a 0x64405184891162 0x221c3c8846b0192))) (q (q (w 0x5443c847108f6 0xd5c300805f0eda 0x21a400a88791126 0x2dc3308b1a8147) (w 0x28e03680a2819b 0x1db405180f702e1 0x31fa06fc01510f2 0x155c3a38aad02b6)) (q (w 0x64418f83f3080a 0x189c23d87910192 0x3dc419830f00be 0x5443c83570146) (w 0x37c285876d00ca 0x1b430088691126 0x1b602f802f009a 0x2d202fc02f00bd)))) (q (q (q (w 0x243c5a786810706 0x2274428828f00ba 0x7ec096805706ae 0x1db40c580f10192) (w 0x21e403687b10916 0x1b5c5c5807d002a 0x1b2c46386670dce 0x1db4449814b0d9e)) (q (w 0x21e403687b10916 0x21e40bb801510d2 0x15e026805f002a 0x5443c89391161) (w 0x1da02ec8690806 0x5443c847f0916 0x1d14611889280bf 0x22bc02e861500be))) (q (q (w 0x22a4434801510f2 0x1ec40c388b680bb 0x252c1f48c1080db 0x1f647a805680ef) (w 0x5443c82e31839 0x303a051c8a910d2 0x28c4588905062e 0xad441989af1126)) (q (w 0x21e443488af00ae 0x174036807d002a 0x34a02ec003115e 0x1b60cb85570a2a) (w 0x21e446480a39126 0x20ca05ac869002a 0x122402b80b5056a 0x2d6017801510f2))))) (q (q (q (q (w 0x1b34017805f0121 0xad441987eb0d36 0x2d445881451126 0x22bc02e862701d6) (w 0x1762e98057002a 0x9bc0c981090079 0xf6288840300c6 0x1b8436c80dd0db5)) (q (w 0x122443485110fa2 0x27ca02fc01510f2 0x252463c81df0b2a 0x18e0cf8077014e) (w 0x17842fa854d1329 0x9a4059832b065a 0x22bc15a84bf00c6 0x257c44985110806))) (q (q (w 0x21a445488791162 0x17d41ee873080c7 0x1b5c12380ad11c2 0x31fc5e685630132) (w 0xc8c19280a703be 0xc041898329012e 0x1e4402f874700c6 0x67c03e80e9097e)) (q (w 0xad441980fb0f62 0x224c457805700ba 0x5443c88b112be 0x22bc23d88691152) (w 0x11041a08a9280c7 0x1ac03980e680ef 0x27402f87908123 0x1dc21a80910e8e)))) (q (q (q (w 0x12240318053026e 0x5443c80571162 0x21a445485110806 0x23dc28f405f80fa) (w 0x3a402f86150826 0x20cc07d87b1033e 0x22bc02b805d056a 0x28a02fc01510f2)) (q (w 0x21e445786d70b66 0x301a031c869002a 0x1f61428c7f082e 0xd5c2d983410095) (w 0x34c449844109fe 0x27c2ab806d086a 0x1ac0398053026e 0x215c3a3828500fa))) (q (q (w 0x67c458848900c6 0x1e4443c886900ae 0x12e00a88af08f6 0x189c025869718fd) (w 0x20cc07d87b100be 0x22bc02e8057056a 0x174c001801510f2 0xc604b80308007)) (q (w 0x20b2001c0030099 0x12e00281f301ee 0x140f981fb1059 0x1e544af8782809b) (w 0x1d7a02bc78f0f12 0x1764af82e31626 0x142e987091155 0x1ac400a82a90006))))))))) (q (q (q (q (q (q (q (q (w 0x18e165800280bf 0x199c0fd82b71059 0x100c10984c70dc2 0x7fc244800512be) (w 0x73a035c003002a 0x1dac4f680c9014a 0x1224002806b1122 0x1ae001801503fe)) (q (w 0x1ac0c880b9183d 0x1400a81ff00ae 0x19740fd406b8006 0x1d7c0c8805d104e) (w 0x144308867056e 0x540ff805700d6 0x73202bc003000a 0x21b441b805d96a6))) (q (q (w 0x1402b88970ee2 0xadc001801503fe 0x236c0fd40578006 0x1b615b800280d7) (w 0x2d4c039c2b71055 0xd442f887f039a 0x1400a81ff00ae 0x1ddc02f80578006)) (q (w 0x15e031800300ae 0xc04370853707b5 0x13406488cf0cce 0x12e2ee82130096) (w 0x122c5f8806b0e9d 0xd5c04585dd08fe 0x22a025c4030096 0x14025882d0fea)))) (q (q (q (w 0xf6a025c4030bba 0x233c052830108fe 0x27b441880c901ee 0x1402588910ed6) (w 0x542ee800303fe 0x2102025c05700ea 0x61c3a78bf1096e 0x1774001804b0322)) (q (w 0xadc3be404b80ae 0x1e240e68b53009b 0x7fc002804b0e9a 0x2e72025c0150006) (w 0x3dc467830105ce 0x209a02fc1910192 0x1d7c3c1805f00ea 0x540ff80570096))) (q (q (w 0x12e00182cb0006 0x1cc002805d10fd 0x7fc025803510be 0xaa2025c003002a) (w 0x1ac4a24057802a 0xb2c00286d306ae 0xb2c4a2405d8006 0x12c02b805d0322)) (q (w 0x1b402589470006 0x1ed202bc04b0092 0x1dda02bc0570096 0x12e02b80030096) (w 0x15e001801503fd 0x197446587eb0399 0x1444b80f703f6 0x1762448089106e))))) (q (q (q (q (w 0x20b4261809b0dad 0x237441b8003000a 0x18e00c821280bf 0x2c04035c2cb0ee1) (w 0x1dba031c00300c6 0x17403180758596 0x4443ac40638006 0x17402f806280fb)) (q (w 0x70c02580570006 0x1d6202ec04b06fa 0x122448982550596 0x6440f981c300d6) (w 0x15c025837d00ba 0x6e42ed40578006 0xc4ed805680bb 0x15e2e9806d0096))) (q (q (w 0x1e242c489db0f29 0x1894024405f800a 0x1e3c026805f00ba 0x12400c874c8093) (w 0x543c2804b0006 0x23ac02e401980ae 0x197446585d30fd6 0x12607b800510fe)) (q (w 0x31941a9852f1211 0x1443f81cd0a0a 0x3dc024813100a6 0x21bc3c380730192) (w 0x12c00c8035110a 0xc0628003002a 0x73400140198ba6 0x142788894806b)))) (q (q (q (w 0x11ac02880088093 0x21ac15b821c8097 0x540ff801908f6 0x160018005006a) (w 0x64002847b00e9 0x14bc02440058006 0x11ec00c40498006 0x22cc2c482b8809b)) (q (w 0x12402689db0fda 0xc0ff8035000a 0x241c2ed4015802a 0xb2c00a80750c4a) (w 0x16001800506fa 0x64002847b1155 0xbc43640058ba6 0x1ecc3898834802b))) (q (q (w 0x1429280028033 0x15c424685fa8007 0x16c00f875c800b 0x2c6c23f83f8806b) (w 0x144c1188b168093 0x2f0a026c40306e2 0x1f5444a405188fe 0x16e0af879280af)) (q (w 0x1761aa83f70aa5 0xe2202fc47110f5 0x18e0b686bb0b3e 0x122035cbc3013d) (w 0x21f2024c195080a 0x2c43d406d8216 0xd4c09e40739166 0xd0410081a903b2)))))) (q (q (q (q (q (w 0x155c3bf8a430382 0x1c3c33f80650a26 0x184024407586e2 0x222a024c70d0dba) (w 0x20d2030c86f0016 0x192c340408982ce 0x22e14786ed158e 0x21ba048c477041d)) (q (w 0x2c456405f80be 0x12cc076409b90ee 0x28e2db8826813b 0x217a052c41910e5) (w 0x21c28040a788e2 0x2174005886c810f 0x1e540058784815b 0xe2e88002816b))) (q (q (w 0xafa05cc56d1711 0xc0d240c58006 0x41c0fa8c8d009e 0xc26784e7042a) (w 0x21ac35980870a26 0x326239805a810f 0x1d4206ec00303a5 0x193421888a10092)) (q (w 0x1c0c470815d03c2 0x1945ee8033045a 0x37e1b8870f0cfe 0x37c4448631034d) (w 0x16640f089a90f66 0x37e1b8870f0c9a 0x215411f80290f25 0x1a447640e79142)))) (q (q (q (w 0x18c423982230f26 0x225410a80e71112 0xdc4387866701be 0xbc435808700ca) (w 0x314039887b0ede 0x143c05c408781ba 0x38c27940df9156 0xc08e8b650aee)) (q (w 0x2c340ef8c8081d7 0x2f0c0cc809f0292 0x33c259809901aa 0x18cc3d981810f26) (w 0x1f04026823f01ce 0x228442a85d5097e 0x22ac14e800b0862 0xe14110404d8006))) (q (q (w 0x7ac3a4804d1112 0x225426780eb10d6 0x19fc4c286f901be 0x175c387870d0e16) (w 0x175404388ab0a1e 0x2c21880730ede 0x2f0406e80c510f6 0x1e4556404d8006)) (q (w 0x16c62587490852 0x25c444863108e6 0x22cc3338019156a 0x139c08b870f0e06) (w 0xbc435821d06e2 0x94441a80f703a6 0x3143b7804d0886 0x1d2c41a40198006))))) (q (q (q (q (w 0x143c2eb870304a2 0x1ce001876f03a6 0xd24039807f00ad 0x13422180191156) (w 0x63402d4073818a 0x22845e6888908e6 0x1be436e87070e0a 0x17432680fd0e16)) (q (w 0x4cc4b6870d130a 0x175c387866700ca 0x20d407b81d30a1e 0x176001844304a2) (w 0x172c5fb80550285 0x16c22083c90052 0x20443ae81910682 0x194099896d0182))) (q (q (w 0x22cc41a80f70cce 0x1c3c386898500ba 0x64455850f0bae 0x74c128807310d6) (w 0x134062876f0886 0x1824057405b8006 0x1a43d984a9062e 0x16c444861f0192)) (q (w 0x1d240c0805d1166 0x87403281eb0266 0x261437c807310d6 0x1c3438586670cfe) (w 0x22ac28785d70e1e 0x94441a80f70032 0x1754026844303a6 0x6600180c50ede)))) (q (q (q (w 0x15b4184848f027d 0x1ca43b2874f0812 0x143c0fb8185140a 0x1d8c06c80910096) (w 0x2d941a480710ed6 0x1d7c05d800f023a 0x2c00c80c50ee2 0x8d422b400f8006)) (q (w 0xe40bc84b303ae 0x65c0b585c10122 0x4143e087a50c4e 0x11c42ab802f002a) (w 0x56001800b0862 0x12c0c28bb30e59 0xd2403880c10122 0x1360018b6508ee))) (q (q (w 0xd2403884cf102d 0x143c2848a0f1122 0x4ba02dc00309fe 0x13406080ef0316) (w 0x1ef4119404d96ca 0x17614e80bd0d12 0x10c41a883c100d5 0x162c1f983f080d7)) (q (w 0x226c1b784b30142 0xa6c1448091009e 0x12cc21540738006 0x14c5e181a30c46) (w 0x7bc04f83d50e7a 0x1cc06080e51766 0x31ec03584e10bde 0x151402e8861099e))))))) (q (q (q (q (q (q (w 0x11ec3c181910022 0x1c0c25f843104c2 0xbcc431870d0dba 0xac05687c10f4a) (w 0x175c3878667009a 0x8d2039c00300b6 0x1e6259809d1786 0x151402e88610122)) (q (w 0x11ec3c181910022 0xffc04b873d0346 0x1cc0e081d103aa 0x2b443187c10f4a) (w 0x199c33f86dd009a 0x1c3c381870d0386 0x16c218802b0bae 0x1f2a008c003002a))) (q (q (w 0x12c0c287410206 0x1c406080e30122 0x4745b284770692 0x44053804d8006) (w 0x64007801500b6 0x83403e400f81ba 0x4600184310ebe 0x134418811f0e6d)) (q (w 0x16c0608a990096 0x2d9423b834900e2 0x28c0018431005e 0x37400780c50022) (w 0x2ab43f3400f8032 0x7040e88201012e 0x170430d859b0e9e 0x11ec4f5891b0e9a)))) (q (q (q (w 0x1d940f0862705e6 0x1dc41be855701ae 0x1b74387867f0016 0xc28985d70e1a) (w 0x1dc43ed87648023 0x175c381892f0016 0x5628980110ed6 0x1d3c03583c102fd)) (q (w 0xd044c8835311a2 0xb640a7404b8862 0x2640bd8113009b 0x1d3c0c08457012e) (w 0x186c44d836f08fe 0x10c423580911232 0x1c3436e800b0ee2 0x16e3a684030bae))) (q (q (w 0x1360ba84ad0099 0x12c23d85ef00b5 0x7ac3948015099e 0x1dc42ea80110ed6) (w 0x2384387867f0016 0x1be438689850e06 0xc28985d70e16 0x37400780190f5a)) (q (w 0x1d8a008c003018a 0x64062801108e2 0x223411f87888023 0x17042cd81c10066) (w 0xbcc23d89eb1236 0x19fc1be81650c4e 0x155c28985d70e1e 0x6c4dd40158006))))) (q (q (q (q (w 0x199c1be81650c52 0x144c2eb870f0cfe 0x225c0f081270006 0x105c39b4015802a) (w 0x13c2c282510b76 0x244024859b03a2 0x6844f5891b0b82 0x10c4313819705e6)) (q (w 0x1d400a80030aae 0x442eb800b0032 0x2e06e800f0a26 0xd404083bd00b9) (w 0x11ec3c7856d0eba 0x19fc38180650066 0x8fc387870d130a 0x175c38586f90276))) (q (q (w 0x561be81650a26 0x75407484010535 0x10c40488079013a 0x25402640358006) (w 0x125c22984570097 0x17bc04b803501b2 0x1d740d183530682 0x1e3c3b9872b1172)) (q (w 0x71c267804908f6 0x1f0411f8bd9002a 0x19340b280650862 0x4ec38689850e1e) (w 0x175c38586f906fa 0x1df200ac0030a26 0x3fa024c00304a2 0x94401d8831085e)))) (q (q (q (w 0x26ec33980b10392 0x6442a2808b0c52 0xac00a847b0092 0x19fc333816500ca) (w 0x4ec38686dd0e1e 0x175c38586f906fa 0x2d200ac0030a26 0x5404d847b0c7a)) (q (w 0x1b7400c802b0016 0x144c00885d70e1a 0x166a005c0dd001e 0xbcc4f5891b0b82) (w 0x19fc01981c10c4e 0x155c28985d70e1e 0x1d443f88a30006 0x3c008800b08e2))) (q (q (w 0x56001801901ba 0x2b6201dc5130171 0xf0403581a90226 0x2f0a024c4310682) (w 0x4c404f80e90096 0x10c406080d901ca 0xdbc048404b8006 0x17bc04b804b006a)) (q (w 0xec43f84cf0092 0x1a43a087a90346 0xbcc442878703d6 0x642ea847b08e2) (w 0x19fc333864d00ca 0x1be438689850e1e 0x144c00885d70e16 0x5400580dd001e)))))) (q (q (q (q (q (w 0xc451400f8006 0x64005800f08e2 0x3c2388060801f 0x2e00c802b0016) (w 0x1d84007c23f0d49 0x222008c02b107a 0x29406e801104a2 0x2c01780190c9e)) (q (w 0x16640368003018a 0x4600c802b0016 0x8143e381210ffd 0x1aa404840158266) (w 0x1cfc0d1801500a6 0x7040ea83ff011e 0x31dc28c82270ae6 0x151402e8057099e))) (q (q (w 0x11ec3c281910bb2 0x20f405287c10f4e 0x2384387867f0cce 0x175c38686dd0e06) (w 0x37400888770a1e 0x64015800b0ec2 0x942008c003018a 0x3c32740158006)) (q (w 0x29400a80890022 0x2c3b080dd107a 0x3e06280190056 0x18540ac8c170121) (w 0x64015800f10fa 0xac005805f0016 0x1e8c457400b8032 0x163a007c0030016)))) (q (q (q (w 0x28c43d8401181ca 0x7840c48ab308ae 0x9442c288330b76 0xe42cd81d1009e) (w 0x1e442e081790322 0x5ac48d88930122 0x65c458847b0342 0x155c003862701ae)) (q (w 0x21a403282f30862 0xc0118471110e 0x1f34470810e800f 0x6601980d10cee) (w 0x31ec08c8a1b08ad 0xc21885c9033a 0xa6c06086ae8057 0x640e082610056))) (q (q (w 0x13b43d8835306b6 0x4a40f082c504da 0x79c428889d05e6 0x144420180f90ada) (w 0x224c23d879100ca 0x11c444380071152 0x3143b6802310d2 0xc005800f01ba)) (q (w 0x20cc238888711f2 0x3c062876d002a 0x68c0bd40198016 0xf40a780a10e8e) (w 0x11ac0488097009e 0x1ac50d82890bde 0xbcc1308c7b0536 0x11c4443802310d2))))) (q (q (q (q (w 0xae0018791099e 0x754518880f18fd 0xae00184310056 0x39461f805110a5) (w 0x11ec01580c101b2 0x20cc2a487b10862 0x1c4548403002a 0x11c4443802310d2)) (q (w 0x221c00c88f90006 0x374062876d08e2 0x1c037800b001e 0x3c00580c50eda) (w 0x1e00187a301ba 0x166c1b080c105f1 0x17042e184890322 0x246c06988b10f22))) (q (q (w 0x65c412847b02d6 0x8c43485570c4e 0xc238888705e6 0x122403d83ba801f) (w 0x224a00ac0030806 0x2a4604883316a6 0x2f9c50c841317da 0x64400a89051162)) (q (w 0x1dec3d8847b0f22 0x37400788a90806 0x21e41798471110e 0x1db4457802310d2) (w 0xc003800b018a 0x2fa003c0030f46 0x173c003400b857e 0x661458146801f)))) (q (q (q (w 0x2e001800b000d 0xae00181d51349 0x18ba008c0030021 0x82a017c893070a) (w 0x1ec447884a31462 0xd625f83010612 0xa201dc4071545 0x58201ec893042a)) (q (w 0x304c3a3828508f2 0x5c00e8985013e 0x2f400d80010cfa 0x7842398887053a) (w 0x1e4423680d50a16 0x2702000c00301e6 0xa3c150822d0dda 0x232c33d86e10406))) (q (q (w 0x4d432e86630cce 0xa7405e806701a2 0x5e28581e100ca 0x105c04e827f012d) (w 0x6543a380290132 0x22740748001002e 0x78455d87b10336 0x63c88473110e)) (q (w 0x9fc5868a310061 0xa450d8099082e 0x2dc3a3828508f2 0x1ec40cd8001010a) (w 0x1e4423988871576 0x214099400183c2 0x1ec400bc0ef0316 0x19400088b10362)))))))) (q (q (q (q (q (w 0xf43c88473110e 0x2c3c8886901ba 0x6001800f0046 0x9a45148a2d1695) (w 0x152401b856d0c66 0x1942f585f70252 0x78410d84030a22 0x19400b40318006)) (q (w 0x26942e4829a802f 0x5c3d8814d03aa 0x13940f380311162 0x38c43480dd000e) (w 0x8c0058473110e 0x1e4410d80011152 0x91200bc003001e 0xf442b4816902e6))) (q (q (w 0x11e44078a310072 0x18cc3d8819b0052 0x10c42f585f70a92 0x100c003800b01c6) (w 0x8c43480011152 0x1e4410d8473110e 0x3c00b8893099e 0x267409940318006)) (q (w 0x319a01bc0ef0316 0x75414d80290b8a 0x1ec418b814d096a 0x224c01888b1006e) (w 0x22a4201821b002e 0x38c23988870002 0x8c43480650f22 0xc00580dd001e)))) (q (q (q (w 0xa3c56489ac8003 0x6c3e3867d0dba 0xa7405e81350a8a 0x142c0f0819100ca) (w 0x1a2c13940178006 0x1324045822d080a 0x1b840ae80330406 0x198c33388e10cf6)) (q (w 0x19414e80bd0cba 0x6e28581e10322 0x19400d80170265 0x17042b340178322) (w 0x6b43158009191a 0x187418b86971206 0x313c034401b8006 0x22c400d87b101de))) (q (q (w 0x19444e88a9002e 0x21a40f0800b0002 0xc06e800f0046 0x19fc33981c8802f) (w 0x1b841ad801d0f9a 0x25fc5c6899f0f02 0x78428580170806 0x21a4032829d017a)) (q (w 0x644007802301ba 0x5e00180010016 0x32c2f184ab0c1d 0x27a00dc08d0af6) (w 0x2f0c22b81230032 0x23401584ad1462 0xc26784310a2a 0x26cc00284ba8033))))) (q (q (w 0x30c063866711c2 0x2e3435786e10dae 0x64454851112fe 0x19414e80bd01c2) (w 0x8c0a880dd10d2 0x224c000800b0322 0xc0078879002e 0x3a40f687b0800b)) (q (w 0xd4c333813300d2 0x14444bf8b8d0dc2 0x14458801b1152 0xa740c880171126) (w 0x374011886900ca 0x3c43c80010016 0x58006 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136353870700572),(1,53),(2,136345952108599),(3,124),(4,14631420108),(5,2031640),(6,596752993067360545410701729928),(7,121),(8,1761413),(9,77077507516134644034158792),(10,41208644032491820984117443021739655193),(16,515044718053547161499015979150),(17,136352931708980),(18,77078171598917448884289656),(19,345766766337638051012813225885758664212639),(21,15571107973),(22,9445849982156366028920),(23,9150598488687689793638),(26,41210733380679236764733111220908318775),(29,2292169798806215226293158798303240),(31,129659876868988179732037639),(32,7674638256168252833927),(35,136349978919008),(42,801735851965055028),(44,314470925342952964936547246105),(49,3657466509564386250613744959008080756058685444),(52,10330424396301230874632),(59,519979550592545124914953789448),(65,7379382251952721133609),(75,12819202207),(89,12483698833),(94,1491011),(102,3579091728798478155793),(108,10000425012),(109,1153061708313116833),(110,40),(113,10537312308),(114,10000310324),(126,1396163716931985415),(128,49186466465990533247032908791467507720),(134,235303877836860),(139,1148550411634524360),(156,767594764003532546839159431193),(161,9408623198495705374772),(182,32039854985043497856811012),(198,21093618308843306097826110360489117334444537105238887059595270),(206,8855482114748747661364),(211,1153054010859249823),(215,7674764372901677375540),(221,172884213875453066930966378404622432133164),(228,732948758678933967724783665156),(232,11611185204),(245,7464738912279246670979978561396753),(248,1040455772629491847),(269,12684861492),(271,77380661375804778315612350),(273,1153054010859249824),(284,515044717463179285298995593348),(302,111225787599515054718165033),(304,103365100068916),(324,12550823988),(328,1126002721851416628),(333,846774597487591476),(349,1720444884026351671),(385,144295676237479092629783422816950273032236),(397,257506036793989633953746829320),(417,178125984538628),(444,1035942826683719814),(454,99135754491495030840434713),(475,136347495350324),(479,15827792847988184350732),(484,16845930644),(488,138554573168781),(512,421988520639291050457201501006548221460502),(528,4685909891718998056985),(557,1891581668591591450),(584,1540300897656692758),(590,9150598493085333971064),(627,132506654711860),(692,1135039063399170220),(791,136354543026296),(794,1751936540138848260),(806,3547447),(809,89464347903039054343864345),(818,3514649),(819,3547417),(829,3481897),(868,3449175),(881,1148541614467727495),(890,3121521),(892,3481969),(905,69824827285535),(957,29319661219451688064376857),(965,99136086532888357612363801),(977,2039860),(1004,4685981958661636341798),(1038,4685909891718528106521),(1057,1116994974048518160),(1065,1116972980930379896),(1100,500916415587240220985275169935878724730926),(1123,3383639),(1125,3383607),(1136,3383679),(1144,1116981226327769118),(1177,227055460081686),(1197,129757943185445),(1200,3449161),(1206,84628017435285879810891796),(1207,9298240004618700030148),(1215,1585329197751541792),(1218,3514697),(1219,9408771818932743168154),(1227,3481929),(1228,257515709381291294091886379016),(1236,11437553313091718209561),(1248,2576128490155799620174094440783916),(1259,1148554259522117752),(1328,99135754491495030974652441),(1336,257506036793989630105254789128),(1361,257515709381282286892631638024),(1366,9445818437715709124753),(1444,38387564205347329960124424),(1448,262470492037476332790507159556),(1449,3800421132487614603289),(1455,309519165997544756919495245870),(1471,1135039063399170237),(1495,14899929286),(1520,9150598490336890331256),(1526,9408956492908697215096),(1532,170437120548886),(1572,1265559328208117785),(1573,10330505459994743455761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539998 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x18d4049835b007d 0x30c06381c90cde 0x1a6c33d86650256 0x60407789a90d32) (w 0xb411187b10e8e 0xa7405e8631034e 0xc28581e100ca 0x5c3ec88a8802f)) (q (w 0x142c0f084e5006a 0x36c012401790d2 0xde41d383e70c3e 0x12843718013175e) (w 0x2c27280171162 0x4218802301ba 0x21e400288870022 0x221c0178003001e))) (q (q (w 0x3c43c8431000a 0x1141b984fa8003 0x105c00640058106 0x1ec40668747050a) (w 0x3607b87130912 0x34008c1171161 0x14542be802b000a 0x3745a98893099e)) (q (w 0x11e4236800910d2 0x2c09280010886 0x16001800f0046 0x170c19882911085) (w 0x1dc18081810436 0x108400a8633019a 0x1942f585f70912 0x144425f80e301ee)))) (q (q (q (w 0x21a4201877b0f62 0x1c00288a90046 0x3c06e80010016 0x5040ce400d8006) (w 0x50c26b81f1130e 0x17141e480550536 0x86c0cd83170c1e 0x34458858717da)) (q (w 0x22a4201877b0f62 0x11e42368009000a 0x45a98893099e 0x8c43480dd0016) (w 0x11c00180e3001e 0x64440e4005801e 0x4e42be862e801b 0x221c267865d1196))) (q (q (w 0x143c88515001a 0x21a406e8b531126 0x3c00580010046 0x6bc55640138006) (w 0x4c62587470852 0x34443863101ee 0x139c38987b1012e 0x2d4c44980050f22)) (q (w 0x37401188690002 0x11bc001800f0016 0x143c8800d110e 0x36007800b0002) (w 0x4e1848c4900d1 0x224c221800d0021 0x374005800116a6 0xc007802310d2))))) (q (q (q (q (w 0x460c88014801b 0xa8a00ac18f0075 0x5e14e80bd0606 0x9b42b4895b0635) (w 0x24cc24880170456 0x19741fe88cb118e 0x16407b81331546 0xd0428880651692)) (q (w 0x43200cc4cf12de 0x6e2a783fd077e 0x231c07e849116a1 0x7614e80bd1196) (w 0x17b432985a10719 0x7438a86770d56 0x31c0aa81570036 0x1945a480f70186))) (q (q (w 0xff400b401b8a22 0x24cc4cb8491071a 0x198c13688cb118e 0x6c4b68a710cba) (w 0x1945a4805901ee 0x9c020401b8a22 0x15a4130823b10a6 0x70426e83d116fe)) (q (w 0x543a380190036 0x17ac015896f0682 0x224c2678443113a 0x23c42fb851116a6) (w 0x1ec4237849d01ee 0x4444380650026 0x1e4400688a9000e 0x8c4348001000a)))) (q (q (q (w 0xc007800b01ba 0x27041158020802b 0x214c15180b3012a 0x135c14d82610512) (w 0x227414e80bd06a2 0x232c00a88f11692 0xff432e88c70922 0x4c3d883f3035e)) (q (w 0x7ac3a380f700ca 0x19ec4cb85110df2 0x44443846f0cc6 0x143c8800d1152) (w 0x37401188690002 0x66001800f0016 0xc6c00dc2690041 0x100414d81c103a2))) (q (q (w 0x6bc23380090132 0x2a8c1c483f306a6 0x23c43d88b531126 0x44443846f0026) (w 0x197446580050f22 0x144437c81eb0e8e 0x19ec4cb800d1152 0x37403281330cc6)) (q (w 0x21a4005800101ee 0x76001800f0046 0x15ac2fe81bb0b45 0x266412e835307e2) (w 0x2384288829d017a 0x4cc33186f90cba 0x9b4538402180ca 0x112c063801f002e)))))) (q (q (q (q (q (w 0x841fe837f02da 0x119c5f080090132 0x12440f58747003a 0x231c33d89970df2) (w 0x4cc32e86631196 0x3dc44e829d017a 0x12742888b4900b2 0x19400987b108de)) (q (w 0x22a40038011110e 0x40028791001a 0x2c06e802310d2 0x4c200bc003001e) (w 0x199c37e80fd031a 0x1ab44c289610c9a 0x1945a480f70d6a 0x1bd42d1401d8a22))) (q (q (w 0x1a8c1a1854f0bda 0x30c06381570c6a 0x124415d8898803f 0x198c46388e10df2) (w 0x15ac00f896d0cba 0x2f84004809907e2 0x29841a9835908ce 0x3dc14e80bd0f16)) (q (w 0x14440328b4900b2 0x7e0c78747093a 0x18c24886c908b5 0x8606180c702a6) (w 0x74426a801b0201 0x2aa00dc0030382 0x13841e885690476 0x119c00480990036)))) (q (q (q (w 0x25b433180190cf6 0x7c1f983fd0042 0x5c0c78747003a 0x2f42f5846f002a) (w 0x224c267889d053a 0x1ec42888b4916a6 0x4c00888f1110e 0x1c00688a900ca)) (q (w 0x3dc002879101ba 0x3c011800110d2 0x111a004c0030016 0xc145af85a30bf2) (w 0x16414e80bd0546 0x124428880651692 0x2fe40be401581ee 0x541f982390086))) (q (q (w 0x1d1c04a846f093a 0x19ec4cb86f903d6 0x197433188cb118e 0x364072896d10a6) (w 0x221c47880090182 0x19400987b10022 0x1c00688a90a22 0x3dc002879101ba)) (q (w 0x2c011800110d2 0x2fe2003c003001e 0x11bc10f40099196 0x25fc443861f0012) (w 0x4cc32e86670dc2 0x22a45a9889300ca 0x21a407b80dd001a 0x22c400580230002))))) (q (q (w 0x6001800f000e 0x60c44389d70f61 0x1c45880010322 0x2c00780050f22) (w 0x400783b68003 0xc3d140018006 0x2 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have good : Claims4 f s2539998 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4030,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1013 u28 28),Z2026,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z188,Z4135,Z188,Z188⟩,(R u96 Z1225 96),Z2383,Z3517⟩,⟨Z539,Z1553,Z2652,Z3854⟩,⟨Z777,Z1825,Z2840,Z3948⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4049,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),Z2052,Z3301⟩,⟨⟨Z346,Z4158,Z346,Z346⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2414,Z3620⟩,⟨Z562,Z1599,Z2680,Z3883⟩,⟨Z810,(R Z1869 u108 108),Z2875,Z3967⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4085,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1109 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3325⟩,⟨Z459,(R u96 (R u92 Z1433 92) 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3677⟩,⟨Z645,Z1712,(R u37 (R u21 Z2710 21) 37),Z3909⟩,⟨Z883,(R u101 Z1932 101),(R u121 Z2939 121),Z3986⟩⟩,⟨⟨⟨Z159,Z4107,Z159,Z159⟩,(R u85 Z1168 85),(R u110 (R u101 Z2311 101) 110),Z3434⟩,⟨(R u106 Z503 106),Z1506,(R (R u114 Z2592 114) u122 122),Z3764⟩,⟨(R u110 Z706 110),Z1791,Z2795,Z3930⟩,⟨Z945,(R u101 Z1987 101),(R u121 Z3138 121),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1020 92),Z2031,(R Z3259 u123 123)⟩,⟨⟨Z284,Z4139,Z284,Z284⟩,(R u121 Z1268 121),Z2388,Z3545⟩,⟨Z545,Z1572,Z2656,Z3861⟩,⟨Z782,(R Z1842 u44 44),Z2850,Z3954⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4055,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2057,(R u96 Z3306 96)⟩,⟨⟨Z402,Z4162,Z402,Z402⟩,(R u92 Z1369 92),Z2418,Z3651⟩,⟨Z567,(R u96 (R u92 Z1639 92) 96),(R u114 Z2684 114),Z3895⟩,⟨Z816,(R u101 Z1890 101),(R Z2885 u64 64),Z3972⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4092,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1128,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3335⟩,⟨Z471,(R u96 (R u92 Z1438 92) 96),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3719⟩,⟨(R Z665 u69 69),(R u114 (R u106 Z1752 106) 114),(R u101 (R u85 Z2745 85) 101),Z3916⟩,⟨(R Z908 u50 50),(R u110 (R u101 Z1936 101) 110),(R u121 Z2943 121),Z3993⟩⟩,⟨⟨⟨Z164,Z4111,Z164,Z164⟩,Z1182,(R u110 Z2358 110),Z3452⟩,⟨Z512,(R u96 Z1530 96),(R (R Z2616 u49 49) u59 59),Z3791⟩,⟨Z718,Z1799,Z2803,Z3935⟩,⟨Z969,(R u101 Z1997 101),Z3155,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4040,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,Z2044,Z3291⟩,⟨⟨Z300,Z4150,Z300,Z300⟩,Z1282,Z2394,Z3568⟩,⟨Z550,(R u96 Z1586 96),Z2666,Z3866⟩,⟨Z790,Z1848,Z2854,Z3958⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4061,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),(R u121 (R u106 Z2093 106) 121),(R u96 Z3310 96)⟩,⟨⟨(R u1 Z408 1),Z4166,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1424 92),Z2425,Z3656⟩,⟨(R (R Z589 u28 28) u44 44),(R u96 Z1656 96),(R u114 Z2688 114),Z3899⟩,⟨(R u96 Z823 96),(R u101 Z1895 101),Z2901,Z3978⟩⟩,⟨⟨⟨Z139,Z4097,Z139,Z139⟩,(R u21 Z1141 21),(R (R Z2219 u108 108) u123 123),Z3347⟩,⟨Z488,(R u21 Z1461 21),(R u114 Z2571 114),Z3737⟩,⟨Z671,(R u114 (R u106 Z1758 106) 114),Z2768,Z3920⟩,⟨(R u114 Z927 114),(R u101 Z1941 101),(R u58 (R u57 Z2950 57) 58),Z3999⟩⟩,⟨⟨⟨Z177,Z4126,Z177,Z177⟩,(R Z1203 u32 32),(R u110 (R u106 Z2367 106) 110),Z3491⟩,⟨Z519,(R u96 Z1538 96),Z2630,Z3823⟩,⟨Z761,Z1809,Z2814,Z3939⟩,⟨Z981,Z2009,(R u110 Z3198 110),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4045,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1061 85),Z2048,Z3296⟩,⟨⟨Z335,Z4154,Z335,Z335⟩,(R u92 Z1328 92),Z2409,Z3577⟩,⟨Z556,Z1592,(R u114 Z2676 114),Z3875⟩,⟨Z805,(R Z1865 u108 108),Z2859,Z3962⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4079,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1105 85),(R u121 Z2106 121),Z3319⟩,⟨(R u65 Z443 65),(R u92 Z1429 92),Z2429,Z3663⟩,⟨(R Z613 u108 108),(R u101 (R u65 Z1692 65) 101),Z2692,Z3904⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R Z1904 u69 69) 101),Z2908,Z3982⟩⟩,⟨⟨⟨Z155,Z4101,Z155,Z155⟩,(R u85 Z1156 85),Z2276,Z3417⟩,⟨(R u106 Z495 106),(R u85 Z1490 85),(R u114 Z2586 114),Z3760⟩,⟨(R Z694 u46 46),Z1774,(R u114 Z2791 114),Z3924⟩,⟨Z936,(R u37 Z1971 37),(R u92 Z3096 92),Z4006⟩⟩,⟨⟨⟨Z183,Z4130,Z183,Z183⟩,Z1218,(R u110 (R u106 Z2373 106) 110),Z3510⟩,⟨Z528,(R u96 Z1542 96),(R Z2644 u123 123),Z3829⟩,⟨Z773,Z1814,Z2832,Z3943⟩,⟨Z989,Z2019,Z3231,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4031,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1014 u28 28),Z2028,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z191,Z4136,Z191,Z191⟩,(R u96 Z1226 96),Z2385,Z3521⟩,⟨Z541,Z1565,Z2653,Z3858⟩,⟨Z778,Z1837,Z2841,Z3949⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4051,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1068 85),Z2053,Z3302⟩,⟨⟨Z378,Z4159,Z378,Z378⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2415,Z3632⟩,⟨Z564,(R u96 (R u92 Z1633 92) 96),Z2681,Z3884⟩,⟨(R u96 Z811 96),(R Z1870 u108 108),(R Z2880 u64 64),Z3968⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4086,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1110 85),Z2170,Z3327⟩,⟨Z460,(R u92 Z1435 92),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3680⟩,⟨Z647,(R (R Z1737 u42 42) u50 50),(R u37 (R u21 Z2716 21) 37),Z3913⟩,⟨Z894,(R u110 (R u101 Z1933 101) 110),(R u121 Z2940 121),Z3990⟩⟩,⟨⟨⟨Z160,Z4108,Z160,Z160⟩,(R u85 Z1170 85),(R u101 Z2316 101),Z3436⟩,⟨(R u106 Z504 106),Z1517,(R (R u114 Z2593 114) u122 122),Z3784⟩,⟨(R u110 Z707 110),Z1796,(R u114 Z2796 114),Z3931⟩,⟨Z954,(R u101 Z1988 101),(R u121 Z3143 121),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,Z2033,(R Z3260 u123 123)⟩,⟨⟨Z287,Z4140,Z287,Z287⟩,(R u121 Z1271 121),Z2389,Z3550⟩,⟨Z546,(R u96 Z1582 96),Z2657,Z3862⟩,⟨Z784,(R Z1843 u44 44),Z2851,Z3955⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,Z2058,Z3307⟩,⟨⟨Z403,Z4163,Z403,Z403⟩,(R u92 Z1375 92),Z2420,Z3652⟩,⟨(R Z586 u28 28),(R u96 (R u92 Z1643 92) 96),(R u114 Z2685 114),Z3896⟩,⟨(R u96 Z817 96),(R u101 Z1891 101),Z2888,Z3974⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4093,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R (R Z2195 u44 44) u59 59),Z3337⟩,⟨Z473,(R u96 (R u92 Z1439 92) 96),(R u110 Z2475 110),Z3721⟩,⟨(R Z666 u69 69),(R u106 Z1753 106),(R u101 (R u85 Z2746 85) 101),Z3917⟩,⟨(R u114 Z922 114),(R u101 Z1937 101),(R u121 Z2944 121),Z3994⟩⟩,⟨⟨⟨Z172,Z4112,Z172,Z172⟩,Z1189,(R u110 (R u106 Z2361 106) 110),Z3458⟩,⟨Z515,Z1532,(R (R Z2618 u49 49) u59 59),Z3792⟩,⟨Z724,Z1800,Z2806,Z3936⟩,⟨Z971,(R u101 Z1998 101),Z3158,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4041,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1044 21),Z2045,Z3292⟩,⟨⟨Z305,Z4151,Z305,Z305⟩,Z1288,Z2399,Z3572⟩,⟨Z551,(R u96 Z1587 96),Z2667,Z3868⟩,⟨Z792,Z1851,Z2855,Z3959⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4062,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),(R u121 (R u106 Z2096 106) 121),Z3311⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 (R u92 Z1425 92) 96),Z2426,Z3658⟩,⟨(R (R Z590 u28 28) u44 44),Z1659,(R u114 Z2689 114),Z3900⟩,⟨Z830,(R u101 Z1896 101),Z2903,Z3979⟩⟩,⟨⟨⟨Z141,Z4098,Z141,Z141⟩,(R u21 Z1142 21),(R (R Z2220 u108 108) u123 123),Z3351⟩,⟨(R u106 Z489 106),(R (R Z1470 u25 25) u61 61),(R u114 Z2577 114),Z3752⟩,⟨Z672,Z1765,Z2769,Z3921⟩,⟨(R u114 Z928 114),Z1958,(R u58 (R u57 Z2953 57) 58),Z4000⟩⟩,⟨⟨⟨Z178,Z4127,Z178,Z178⟩,(R Z1206 u32 32),(R u110 (R u106 Z2368 106) 110),Z3495⟩,⟨Z520,(R u96 Z1539 96),Z2636,Z3826⟩,⟨Z762,Z1810,Z2815,Z3940⟩,⟨Z982,Z2011,(R u110 Z3204 110),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4046,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1062 85),Z2049,(R u96 Z3297 96)⟩,⟨⟨Z336,Z4155,Z336,Z336⟩,(R Z1339 u122 122),Z2411,Z3578⟩,⟨Z557,Z1595,(R u114 Z2677 114),Z3878⟩,⟨(R u96 Z806 96),(R Z1866 u108 108),Z2862,Z3963⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4080,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1106 85),(R u110 (R u106 Z2148 106) 110),Z3321⟩,⟨(R u65 Z446 65),(R u92 Z1430 92),Z2430,Z3665⟩,⟨Z618,(R u101 (R u65 Z1698 65) 101),Z2693,Z3905⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1908 37),Z2909,Z3983⟩⟩,⟨⟨⟨Z156,Z4102,Z156,Z156⟩,(R u85 Z1157 85),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3427⟩,⟨(R u106 Z498 106),(R u85 Z1493 85),(R (R u114 Z2588 114) u122 122),Z3761⟩,⟨(R Z697 u46 46),Z1775,(R u114 Z2792 114),Z3926⟩,⟨Z941,Z1983,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4007⟩⟩,⟨⟨⟨Z185,Z4131,Z185,Z185⟩,(R u96 Z1222 96),(R u110 (R u106 Z2374 106) 110),Z3512⟩,⟨Z531,Z1543,(R Z2645 u123 123),Z3830⟩,⟨Z774,Z1817,Z2837,Z3944⟩,⟨Z999,Z2022,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4032,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1015 u28 28),Z2029,Z3245⟩,⟨⟨Z261,Z4137,Z261,Z261⟩,(R u96 Z1228 96),Z2386,Z3524⟩,⟨Z542,Z1566,Z2654,Z3859⟩,⟨Z779,(R Z1839 u44 44),Z2842,Z3951⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4052,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1069 85),Z2054,(R u96 Z3303 96)⟩,⟨⟨Z400,Z4160,Z400,Z400⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2416,Z3644⟩,⟨Z565,(R u96 (R u92 Z1637 92) 96),Z2682,Z3885⟩,⟨Z812,(R u37 (R Z1888 u5 5) 37),(R Z2881 u64 64),Z3969⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4089,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1111 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3328⟩,⟨Z462,(R u92 Z1436 92),(R (R Z2459 u46 46) u64 64),Z3690⟩,⟨Z648,(R u106 Z1749 106),(R u101 (R u85 Z2736 85) 101),Z3914⟩,⟨Z897,(R u101 Z1934 101),(R u121 Z2941 121),Z3991⟩⟩,⟨⟨⟨Z161,Z4109,Z161,Z161⟩,(R u85 Z1171 85),(R u101 Z2317 101),Z3437⟩,⟨(R u106 Z505 106),(R u96 Z1527 96),Z2594,Z3787⟩,⟨(R u110 Z710 110),Z1797,(R u114 Z2797 114),Z3933⟩,⟨Z956,(R u101 Z1995 101),(R u121 Z3144 121),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 Z1029 92),Z2042,(R Z3262 u123 123)⟩,⟨⟨Z288,Z4148,Z288,Z288⟩,(R u121 Z1274 121),Z2390,Z3563⟩,⟨Z547,(R u96 Z1583 96),Z2664,Z3863⟩,⟨Z786,(R Z1844 u44 44),Z2852,Z3956⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4058,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1077 21),Z2059,(R u96 Z3308 96)⟩,⟨⟨Z404,Z4164,Z404,Z404⟩,(R Z1393 u123 123),Z2421,Z3653⟩,⟨(R Z587 u44 44),(R u96 (R u92 Z1650 92) 96),(R u114 Z2686 114),Z3897⟩,⟨(R u96 Z819 96),(R u101 Z1892 101),Z2893,Z3976⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4095,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1131 21),(R (R Z2196 u41 41) u59 59),Z3339⟩,⟨Z476,(R u92 Z1440 92),(R Z2486 u108 108),Z3722⟩,⟨(R Z668 u69 69),(R u114 Z1754 114),Z2753,Z3918⟩,⟨(R u114 Z924 114),(R u110 (R u101 Z1939 101) 110),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3997⟩⟩,⟨⟨⟨Z174,Z4113,Z174,Z174⟩,Z1195,(R u110 (R u106 Z2362 106) 110),Z3465⟩,⟨Z516,Z1533,(R Z2619 u59 59),Z3816⟩,⟨Z730,Z1801,Z2811,Z3937⟩,⟨Z972,(R u101 Z1999 101),(R (R (R Z3182 u46 46) u61 61) u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4043,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R Z1059 u5 5) 21),Z2046,(R u96 Z3294 96)⟩,⟨⟨Z331,Z4152,Z331,Z331⟩,(R (R Z1309 u25 25) u28 28),Z2401,Z3574⟩,⟨Z554,(R u96 Z1588 96),(R u114 Z2674 114),Z3873⟩,⟨Z795,Z1854,Z2856,Z3960⟩⟩,⟨⟨⟨Z87,Z4063,Z87,Z87⟩,(R u21 Z1086 21),(R u121 (R u106 Z2100 106) 121),Z3317⟩,⟨(R u65 Z437 65),(R u96 (R u92 Z1426 92) 96),Z2427,Z3660⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),Z2690,Z3901⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1898 101),Z2906,Z3980⟩⟩,⟨⟨⟨Z149,Z4099,Z149,Z149⟩,(R u21 Z1143 21),(R (R Z2221 u108 108) u123 123),Z3352⟩,⟨Z491,(R u85 Z1481 85),(R u114 Z2580 114),Z3756⟩,⟨Z682,Z1770,(R Z2778 u50 50),Z3922⟩,⟨(R u114 Z929 114),(R u37 Z1959 37),Z3052,Z4003⟩⟩,⟨⟨⟨Z180,Z4128,Z180,Z180⟩,(R u96 Z1216 96),(R u110 Z2369 110),Z3505⟩,⟨Z521,(R u96 Z1540 96),(R Z2641 u123 123),Z3827⟩,⟨Z771,Z1811,Z2823,Z3941⟩,⟨Z983,Z2016,(R Z3206 u122 122),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4047,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1064 85),Z2050,(R u96 Z3299 96)⟩,⟨⟨Z343,Z4156,Z343,Z343⟩,Z1341,Z2412,Z3579⟩,⟨Z558,Z1597,Z2678,Z3880⟩,⟨Z808,Z1867,Z2865,Z3964⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4083,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1107 85),(R u110 (R u106 Z2150 106) 110),Z3322⟩,⟨(R u65 Z450 65),(R u96 (R u92 Z1431 92) 96),Z2432,Z3668⟩,⟨Z621,(R u101 (R u65 Z1703 65) 101),Z2698,Z3906⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1911 37),Z2910,Z3984⟩⟩,⟨⟨⟨Z157,Z4104,Z157,Z157⟩,(R u85 Z1159 85),(R u110 (R u101 Z2304 101) 110),Z3432⟩,⟨(R u106 Z500 106),Z1496,(R (R u114 Z2589 114) u122 122),Z3762⟩,⟨Z698,Z1785,Z2793,Z3927⟩,⟨Z943,(R u101 Z1985 101),(R u121 Z3132 121),Z4008⟩⟩,⟨⟨⟨Z186,Z4132,Z186,Z186⟩,(R u96 Z1223 96),(R u110 Z2379 110),Z3514⟩,⟨Z532,Z1544,(R Z2646 u123 123),Z3831⟩,⟨Z775,Z1818,Z2838,Z3945⟩,⟨(R Z1010 u28 28),Z2023,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4033,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1018,Z2030,(R Z3258 u123 123)⟩,⟨⟨Z262,Z4138,Z262,Z262⟩,(R u121 Z1265 121),Z2387,Z3540⟩,⟨Z543,Z1571,Z2655,Z3860⟩,⟨Z781,Z1841,Z2849,Z3952⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4053,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1073 85),Z2056,(R u96 Z3305 96)⟩,⟨⟨Z401,Z4161,Z401,Z401⟩,(R (R Z1366 u28 28) u59 59),Z2417,Z3645⟩,⟨Z566,(R u96 (R u92 Z1638 92) 96),Z2683,Z3886⟩,⟨(R u96 Z813 96),(R u101 Z1889 101),(R Z2884 u64 64),Z3971⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4090,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1112 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3333⟩,⟨Z470,(R u96 (R u92 Z1437 92) 96),(R (R Z2460 u44 44) u64 64),Z3716⟩,⟨Z657,(R u114 Z1750 114),(R u101 (R u85 Z2742 85) 101),Z3915⟩,⟨(R Z906 u50 50),(R u101 Z1935 101),(R u121 Z2942 121),Z3992⟩⟩,⟨⟨⟨Z163,Z4110,Z163,Z163⟩,Z1180,(R u110 (R u106 Z2356 106) 110),Z3439⟩,⟨Z506,(R u96 Z1529 96),(R (R Z2615 u49 49) u59 59),Z3789⟩,⟨(R u110 Z715 110),Z1798,(R u114 Z2798 114),Z3934⟩,⟨Z957,(R u101 Z1996 101),(R u121 Z3150 121),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4038,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1030 92),Z2043,(R Z3263 u123 123)⟩,⟨⟨(R Z298 u69 69),Z4149,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1277 121),Z2392,Z3564⟩,⟨Z548,(R u96 Z1585 96),Z2665,Z3864⟩,⟨Z788,Z1847,Z2853,Z3957⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4060,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),Z2061,(R u96 Z3309 96)⟩,⟨⟨Z405,Z4165,Z405,Z405⟩,(R u96 (R u92 Z1421 92) 96),Z2424,Z3654⟩,⟨(R (R Z588 u28 28) u44 44),(R u96 (R u92 Z1651 92) 96),(R u114 Z2687 114),Z3898⟩,⟨(R u96 Z820 96),(R u101 Z1894 101),Z2899,Z3977⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),(R (R Z2217 u108 108) u123 123),Z3341⟩,⟨(R Z484 u42 42),(R u92 Z1444 92),(R u121 (R u114 Z2516 114) 121),Z3724⟩,⟨(R Z669 u69 69),(R u114 (R u106 Z1755 106) 114),Z2767,Z3919⟩,⟨(R u114 Z925 114),(R u110 (R u101 Z1940 101) 110),(R u58 (R u57 Z2947 57) 58),Z3998⟩⟩,⟨⟨⟨Z176,Z4124,Z176,Z176⟩,Z1201,(R u110 (R u106 Z2366 106) 110),Z3488⟩,⟨Z518,(R u96 Z1537 96),Z2626,Z3820⟩,⟨Z747,Z1808,Z2813,Z3938⟩,⟨Z980,(R u101 Z2000 101),(R u110 Z3194 110),Z4017⟩⟩⟩,⟨⟨⟨⟨Z35,Z4044,Z35,Z35⟩,(R u85 Z1060 85),Z2047,Z3295⟩,⟨⟨Z334,Z4153,Z334,Z334⟩,(R u92 Z1316 92),Z2406,Z3575⟩,⟨Z555,(R u96 Z1589 96),(R u114 Z2675 114),Z3874⟩,⟨Z804,Z1863,Z2858,Z3961⟩⟩,⟨⟨⟨Z88,Z4064,Z88,Z88⟩,(R u85 Z1103 85),(R u121 Z2102 121),Z3318⟩,⟨(R u65 Z440 65),(R u96 (R u92 Z1427 92) 96),Z2428,Z3661⟩,⟨(R u92 Z605 92),(R u37 (R u1 Z1672 1) 37),Z2691,Z3902⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1901 101),Z2907,Z3981⟩⟩,⟨⟨⟨Z150,Z4100,Z150,Z150⟩,Z1154,(R Z2222 u123 123),Z3399⟩,⟨(R u106 Z492 106),(R u85 Z1487 85),(R u114 Z2583 114),Z3758⟩,⟨Z683,Z1773,(R u114 Z2790 114),Z3923⟩,⟨Z930,(R u37 Z1960 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4004⟩⟩,⟨⟨⟨Z182,Z4129,Z182,Z182⟩,(R u96 Z1217 96),(R u110 (R u106 Z2372 106) 110),Z3508⟩,⟨Z522,(R u96 Z1541 96),(R Z2642 u123 123),Z3828⟩,⟨Z772,Z1813,Z2824,Z3942⟩,⟨Z984,Z2017,Z3211,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4048,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1065 85),Z2051,(R u96 Z3300 96)⟩,⟨⟨Z344,Z4157,Z344,Z344⟩,Z1358,Z2413,Z3591⟩,⟨Z559,Z1598,Z2679,Z3881⟩,⟨(R u96 Z809 96),(R Z1868 u108 108),Z2869,Z3965⟩⟩,⟨⟨⟨Z113,Z4084,Z113,Z113⟩,(R u85 Z1108 85),(R u110 (R u106 Z2161 106) 110),Z3323⟩,⟨Z455,(R u96 (R u92 Z1432 92) 96),Z2435,Z3670⟩,⟨Z622,(R u101 (R u65 Z1704 65) 101),Z2700,Z3908⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1931 u46 46),Z2911,Z3985⟩⟩,⟨⟨⟨Z158,Z4105,Z158,Z158⟩,(R u85 Z1166 85),(R u110 (R u101 Z2310 101) 110),Z3433⟩,⟨(R u106 Z501 106),Z1500,(R (R u114 Z2591 114) u122 122),Z3763⟩,⟨(R u110 Z704 110),Z1788,Z2794,Z3928⟩,⟨Z944,(R u101 Z1986 101),(R u121 Z3137 121),Z4009⟩⟩,⟨⟨⟨Z187,Z4134,Z187,Z187⟩,Z1224,Z2382,Z3515⟩,⟨Z538,Z1551,Z2647,Z3832⟩,⟨Z776,Z1819,Z2839,Z3947⟩,⟨(R Z1011 u28 28),Z2025,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
