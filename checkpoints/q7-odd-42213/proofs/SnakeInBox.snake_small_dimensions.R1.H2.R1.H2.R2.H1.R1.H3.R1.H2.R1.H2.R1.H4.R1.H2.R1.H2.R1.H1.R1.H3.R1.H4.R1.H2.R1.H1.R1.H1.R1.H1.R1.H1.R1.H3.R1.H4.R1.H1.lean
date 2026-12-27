import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2617527 : Store4 := (node (node (node (node (node (lf 57349) (lf 12684992677) (lf 136904298930329) (lf 3416479)) (node (lf 113811198828687) (lf 2039989) (lf 123710025195735) (lf 3359063)) (node (lf 10671546515) (lf 125358017388676) (lf 68726792429613) (lf 116558433779736)) (node (lf 6509830175) (lf 123709085573265) (lf 16712114405) (lf 136353804124246))) (node (node (lf 11074117765) (lf 16040583343) (lf 1810525) (lf 3326235)) (node (lf 10134659219) (lf 4094124085) (lf 123709890961617) (lf 3309923)) (node (lf 1269787) (lf 1794253) (lf 7584210991) (lf 126454307012636)) (node (lf 123705863938193) (lf 14698586323) (lf 17249018073) (lf 123705863938193))) (node (node (lf 13355835527) (lf 97318390276241) (lf 105181121517887267174711324) (lf 3522869)) (node (lf 46730922074117) (lf 139100905971869) (lf 130307497435301) (lf 3506553)) (node (lf 88521223397517) (lf 13758931085) (lf 132507192107217) (lf 117659019165736)) (node (lf 125906229436549) (lf 119311307415701) (lf 1711436585126035516) (lf 125906229436549))) (node (node (lf 756688309946753158) (lf 1387141674136125460) (lf 139103053652125) (lf 3195211)) (node (lf 6641530511650192507012) (lf 4094042145) (lf 1108016365720617126) (lf 83572547584016)) (node (lf 88521357615247) (lf 16040730831) (lf 2056437) (lf 1867876)) (node (lf 385069) (lf 122609976533143) (lf 141304224751857) (lf 385069)))) (node (node (node (lf 1204357) (lf 15906349229) (lf 6376104027) (lf 3383707)) (node (lf 82209907429028706310520840) (lf 12148088985) (lf 123710025097375) (lf 3539287)) (node (lf 118208171532423) (lf 56630687883271) (lf 132507057823917) (lf 126454038577176)) (node (lf 2214797329) (lf 132505178579089) (lf 16980549813) (lf 131956428636256))) (node (node (lf 13221798021) (lf 3288719401) (lf 68725718605909) (lf 3178789)) (node (lf 14161240211) (lf 4094074909) (lf 8302034753247350751392) (lf 3285391)) (node (lf 120407194837147) (lf 6241787981) (lf 132507192058063) (lf 98966650126366)) (node (lf 29140078370853) (lf 14698569875) (lf 8389615707) (lf 29140078370853))) (node (node (lf 1122313) (lf 1080961229026328744) (lf 139103053766869) (lf 3408193)) (node (lf 46732801122309) (lf 1135011022429913244) (lf 1099004218327990436) (lf 3375485)) (node (lf 103914654638229) (lf 1695823) (lf 132507057660081) (lf 131952670539816)) (node (lf 1026919682631049348) (lf 9003002018649834406036) (lf 139105067180221) (lf 1026919682631049348))) (node (node (lf 112709673787525) (lf 12685058197) (lf 53332690034775) (lf 3342667)) (node (lf 17044108140551) (lf 175926021586976) (lf 8121098343) (lf 98965710602256)) (node (lf 122606218076311) (lf 13893165199) (lf 2056439) (lf 2064508)) (node (lf 1532077) (lf 9076770979996205891734) (lf 141304157634800) (lf 1532077)))) (node (node (node (lf 872488965) (lf 4228259887) (lf 14832853203) (lf 3326229)) (node (lf 7674638247921714299016) (lf 16845873339) (lf 1008928926708908190) (lf 3342685)) (node (lf 1253401) (lf 127007486173319) (lf 139104127590605) (lf 86871887822876)) (node (lf 88521357631641) (lf 1080978823360118928) (lf 16712130775) (lf 131956697071716))) (node (node (lf 4764803079) (lf 3288702993) (lf 68725987057741) (lf 3244331)) (node (lf 29138736029715) (lf 8389107741) (lf 9445746396616225063072) (lf 3506545)) (node (lf 837756402579759250) (lf 7315628109) (lf 131957436039342) (lf 123155906297886)) (node (lf 55528894275589) (lf 1531274456545771588) (lf 16980599003) (lf 55528894275589))) (node (node (lf 22541666230281) (lf 1482931) (lf 139103322218709) (lf 3547567)) (node (lf 117108525670547) (lf 4228243487) (lf 7449927751) (lf 3506557)) (node (lf 8117414157133615939724) (lf 6375989319) (lf 9445818464107209818288) (lf 117659824472116)) (node (lf 127004935774343) (lf 1761367) (lf 9445872513900345000124) (lf 127004935774343))) (node (node (lf 112710479093893) (lf 1466535) (lf 53332690001951) (lf 3211601)) (node (lf 10256777031044682629126) (lf 55531042021381) (lf 7584129065) (lf 123154966773776)) (node (lf 8191210140627843104918) (lf 1712209) (lf 2056419) (lf 126458065109076)) (node (lf 3288703013) (lf 136903762043093) (lf 3187075) (lf 3288703013)))) (node (node (node (lf 4630814725) (lf 16040468655) (lf 14967070875) (lf 3408153)) (node (lf 1543675923) (lf 12550824091) (lf 1585320401457250336) (lf 3440993)) (node (lf 1261021641035644936) (lf 745549) (lf 1135039063399170220) (lf 116558702215196)) (node (lf 123705863954585) (lf 5704933395) (lf 2023639) (lf 136355548954736))) (node (node (lf 9597689991) (lf 7583703057) (lf 68725718556701) (lf 3375413)) (node (lf 15944596496389) (lf 95509714816837451367415836) (lf 6778806341) (lf 3375481)) (node (lf 51129237069845) (lf 15906513101) (lf 62129856946225) (lf 136350046027806)) (node (lf 125905424130181) (lf 1531274456545656852) (lf 2072701) (lf 125905424130181))) (node (node (lf 84122371432581) (lf 1482805) (lf 139103322218653) (lf 3227975)) (node (lf 117108257235077) (lf 12819325087) (lf 1108016365720846534) (lf 3408255)) (node (lf 52231030431767) (lf 7449731087) (lf 1007667) (lf 136351522422836)) (node (lf 1384489) (lf 1540282755446259734) (lf 210014909087838) (lf 1384489))) (node (node (lf 87420906365063) (lf 1368215) (lf 6376087583) (lf 3424597)) (node (lf 10671562903) (lf 125907840311429) (lf 68727060930661) (lf 86871619387416)) (node (lf 1318945) (lf 62128917192721) (lf 1859763) (lf 123159664394326)) (node (lf 7315365933) (lf 136903762043033) (lf 3260675) (lf 7315365933))))) (node (node (node (node (lf 155655) (lf 11611185293) (lf 1008925627905638552) (lf 3449251)) (node (lf 927837190414786694) (lf 1384601) (lf 123710025195679) (lf 3408215)) (node (lf 118208171532435) (lf 1630279) (lf 13429734148748914294828) (lf 117657945423896)) (node (lf 2214830105) (lf 132505178595473) (lf 16712114389) (lf 138552827412566))) (node (node (lf 13221601413) (lf 16040452239) (lf 53332555817045) (lf 3440925)) (node (lf 10403094675) (lf 8389107771) (lf 123709890961569) (lf 3178861)) (node (lf 10404369013426366930962) (lf 1794255) (lf 7449927759) (lf 131951865233436)) (node (lf 123705863905425) (lf 14295916691) (lf 1153058410315284696) (lf 123705863905425))) (node (node (lf 13355901063) (lf 132503030833321) (lf 123709890978005) (lf 3277117)) (node (lf 46732801155093) (lf 139100905906333) (lf 1099008066820260036) (lf 3539321)) (node (lf 103914654638235) (lf 15906611405) (lf 132507192107185) (lf 123156577386536)) (node (lf 810742502202318980) (lf 121510330671253) (lf 141304224768237) (lf 810742502202318980))) (node (node (lf 756688309946753156) (lf 1387137825643986964) (lf 8265136760400524181660) (lf 3244363)) (node (lf 1237015) (lf 1441185969645944864) (lf 9076870067985174806694) (lf 85771570872336)) (node (lf 105014166282395) (lf 14027448463) (lf 2007267) (lf 1884262)) (node (lf 483373) (lf 9076798002144061571270) (lf 141304224751841) (lf 483373)))) (node (node (node (lf 1204359) (lf 15906218125) (lf 6241869907) (lf 3178761)) (node (lf 114910844559503) (lf 136351522816152) (lf 122610245099679) (lf 3178845)) (node (lf 14429708439) (lf 1468229558850871302) (lf 139104396091597) (lf 131951596797976)) (node (lf 53328528744465) (lf 132506252353681) (lf 16443547861) (lf 136354475212896))) (node (node (lf 7231862348606289805445) (lf 3288719377) (lf 53332555767885) (lf 3227941)) (node (lf 7748434236364146507923) (lf 8389107765) (lf 9445746397716005191840) (lf 3342703)) (node (lf 120407060603027) (lf 7315529805) (lf 132507192058031) (lf 1294366)) (node (lf 29139809902597) (lf 981902380739747986) (lf 8389615675) (lf 29139809902597))) (node (node (lf 22541666164743) (lf 1466419) (lf 121510733455517) (lf 3440961)) (node (lf 83417800140907063963435012) (lf 1135011022027194524) (lf 9003074083391570215076) (lf 3391869)) (node (lf 6936696433977169445004) (lf 5436465223) (lf 1153054011731837136) (lf 136350717116456)) (node (lf 127005338443943) (lf 9002984002601856041108) (lf 141304224653533) (lf 127005338443943))) (node (node (lf 95118293082253) (lf 12148056213) (lf 6510338139) (lf 3490125)) (node (lf 47830836387863) (lf 175925887369248) (lf 7584145449) (lf 1179664)) (node (lf 122608365592731) (lf 16040845519) (lf 2023651) (lf 117661971955796)) (node (lf 1532079) (lf 9076798002144061472918) (lf 141304157569248) (lf 1532079)))) (node (node (node (lf 2483101701) (lf 7449485359) (lf 14832853147) (lf 3211543)) (node (lf 7674638256168252850316) (lf 12819325107) (lf 1843297) (lf 3318163)) (node (lf 18143619768341) (lf 127008023044231) (lf 139104127590573) (lf 92369446043676)) (node (lf 88521357631633) (lf 1728595) (lf 2040055) (lf 136354743648356))) (node (node (lf 1543626759) (lf 7583703085) (lf 53332555702301) (lf 3260715)) (node (lf 46730922074131) (lf 33538661785629) (lf 194620404039779) (lf 3539313)) (node (lf 981886983818403986) (lf 100344827939109294114897932) (lf 131407076245678) (lf 125354929586206)) (node (lf 10773348923201055662084) (lf 1531274456545771540) (lf 16980598971) (lf 10773348923201055662084))) (node (node (lf 9740061023700435124228) (lf 12148170899) (lf 123709890928797) (lf 3178821)) (node (lf 117110136283283) (lf 516143) (lf 131407143526599) (lf 3539325)) (node (lf 8117414155484147122316) (lf 7449731143) (lf 1153054011731607728) (lf 123157382692916)) (node (lf 15503581351) (lf 1540282755446358086) (lf 9445872513899808129212) (lf 15503581351))) (node (node (lf 112711552966797) (lf 1466519) (lf 6510338127) (lf 3293521)) (node (lf 87421443301523) (lf 1459221259950268420) (lf 8120999977) (lf 131951059927056)) (node (lf 8191210140627843104910) (lf 62128917192783) (lf 2056403) (lf 131955623329876)) (node (lf 4094042157) (lf 119311441764505) (lf 3195139) (lf 4094042157)))) (node (node (node (lf 9463472261) (lf 11745419407) (lf 14698569883) (lf 3424537)) (node (lf 1812127763) (lf 16845856923) (lf 1585320401323032608) (lf 3490145)) (node (lf 1261025489527685128) (lf 745551) (lf 1135037413527748780) (lf 117658213859356)) (node (lf 123705863954577) (lf 6107619411) (lf 2039929) (lf 138554572243056))) (node (node (lf 11208302727) (lf 97318524493969) (lf 105180088500219139439820828) (lf 3391797)) (node (lf 29139004497941) (lf 139100906021045) (lf 7315693637) (lf 3408249)) (node (lf 85837127663781805736280084) (lf 14027432077) (lf 62129856716849) (lf 98967321215016)) (node (lf 99517413499013) (lf 121510599237843) (lf 1711436586065690716) (lf 99517413499013))) (node (node (lf 92918464454789) (lf 33538661834773) (lf 139103053717709) (lf 3293511)) (node (lf 117108525670533) (lf 12819226783) (lf 1108016365720846502) (lf 3441023)) (node (lf 86441664369572614550798358) (lf 100949364644900102929432590) (lf 679987) (lf 1736788)) (node (lf 11342766245) (lf 119311441748167) (lf 210014909087806) (lf 11342766245))) (node (node (lf 96217938927759) (lf 1107989973884518550) (lf 6376054863) (lf 3473749)) (node (lf 118208171548823) (lf 125908377182341) (lf 68727060930637) (lf 92369177608216)) (node (lf 2214846493) (lf 12396716473473078771788) (lf 1728691) (lf 125358687682646)) (node (lf 11879686309) (lf 136904298930389) (lf 3293443) (lf 11879686309))))) (node (node (node (node (lf 141838207991812) (lf 15906218149) (lf 1117012018962530456) (lf 3514795)) (node (lf 927837191354310790) (lf 2039977) (lf 123710025162959) (lf 3424599)) (node (lf 14429642899) (lf 56630687948871) (lf 139104396091621) (lf 123155503644696)) (node (lf 53328528777241) (lf 132506252353741) (lf 16980549861) (lf 125359358771296))) (node (node (lf 11074183301) (lf 8781505959783715618958) (lf 68725987057755) (lf 3522845)) (node (lf 12013707411) (lf 68723570860085) (lf 123709622460577) (lf 3309933)) (node (lf 87421711769747) (lf 14631420108) (lf 7449927727) (lf 136349911810076)) (node (lf 725166411895472272) (lf 14698602707) (lf 2056315) (lf 725166411895472272))) (node (node (lf 13356032135) (lf 132503030833297) (lf 139103322218715) (lf 3350935)) (node (lf 29139004465157) (lf 851282596235411612) (lf 1099008066820260004) (lf 3187075)) (node (lf 86322065875085) (lf 15906480269) (lf 141303419363537) (lf 125355600674856)) (node (lf 1026919682631073957) (lf 9003002018649834406084) (lf 141304224768221) (lf 1026919682631073957))) (node (node (lf 1155085) (lf 1387141674136010772) (lf 9298154428528259072156) (lf 3260747)) (node (lf 17044108140563) (lf 175926021685296) (lf 8121016421) (lf 86871082516496)) (node (lf 122606352326807) (lf 14966972615) (lf 2007251) (lf 1966192)) (node (lf 163831125229612) (lf 8191327264458147414166) (lf 141304224686305) (lf 163831125229612)))) (node (node (node (lf 9798992004) (lf 8707709976289488437388) (lf 6376087635) (lf 3522833)) (node (lf 6493974569610265067656) (lf 12819341499) (lf 122609976598687) (lf 3277149)) (node (lf 14429642887) (lf 127008023109831) (lf 139104396091565) (lf 136349643374616)) (node (lf 6509830169) (lf 1080987069898670284) (lf 16443547829) (lf 138553498501216))) (node (node (lf 1105927) (lf 7583703087) (lf 68725987057749) (lf 3309861)) (node (lf 1220629) (lf 4094009373) (lf 9445746397716005126304) (lf 3457393)) (node (lf 120409073885339) (lf 6241755205) (lf 132507191861423) (lf 116558836432926)) (node (lf 55528894308389) (lf 1744981) (lf 1007707) (lf 55528894308389))) (node (node (lf 13745036271621) (lf 3959857203) (lf 139103053766813) (lf 3506497)) (node (lf 86321931657363) (lf 1564735) (lf 1099008066820014244) (lf 3416479)) (node (lf 8117288054694580748428) (lf 6376005711) (lf 1153054011731837104) (lf 1474612)) (node (lf 11342766215) (lf 9003002017000365523092) (lf 9445872513900345131228) (lf 11342766215))) (node (node (lf 112710479126669) (lf 103915996881045) (lf 53332690001999) (lf 3359055)) (node (lf 47830433718279) (lf 1613893) (lf 8121016361) (lf 116557896908816)) (node (lf 7010483411371519295630) (lf 14966972559) (lf 2023635) (lf 123159530176596)) (node (lf 12483674284) (lf 9076798001593970114710) (lf 141303889133792) (lf 12483674284)))) (node (node (node (lf 4630585349) (lf 7449600047) (lf 14967070931) (lf 3277079)) (node (lf 7674638256168252850312) (lf 12819325083) (lf 1585320401457348688) (lf 3375457)) (node (lf 18143619751945) (lf 117661570228358) (lf 139104127393965) (lf 98966515908636)) (node (lf 123705863954589) (lf 5839167571) (lf 16577781975) (lf 131956831289446))) (node (node (lf 4764852231) (lf 3288670225) (lf 68725987057693) (lf 3309867)) (node (lf 29139004465171) (lf 68723570810925) (lf 15504023779) (lf 3391859)) (node (lf 981886983952621714) (lf 14027432133) (lf 1974385) (lf 126454441230366)) (node (lf 95119098552453) (lf 1531270608053633044) (lf 16846119099) (lf 95119098552453))) (node (node (lf 84122371432583) (lf 1532083) (lf 139103322218701) (lf 3227973)) (node (lf 86321931657349) (lf 516127) (lf 127008828350631) (lf 3359103)) (node (lf 8117414157133615890572) (lf 5302181903) (lf 1153054011597390000) (lf 126455917625396)) (node (lf 15503515783) (lf 1540282755446358038) (lf 9335178535360133824700) (lf 15503515783))) (node (node (lf 918828891648401540) (lf 1564839) (lf 6510338079) (lf 3375445)) (node (lf 10268893331) (lf 125908377247941) (lf 8121098281) (lf 138548129792016)) (node (lf 8191210140627843072142) (lf 53331750412305) (lf 2056371) (lf 136353669906516)) (node (lf 7315267629) (lf 136904298930391) (lf 3227907) (lf 7315267629)))) (node (node (node (lf 11074084997) (lf 16040452263) (lf 16846119067) (lf 3490073)) (node (lf 3422740499) (lf 9224227824150620029082) (lf 123710025212121) (lf 3514795)) (node (lf 1261025489527668744) (lf 181425459019852) (lf 1957999) (lf 123155772080156)) (node (lf 88521223381137) (lf 5839151123) (lf 3080313) (lf 138555109113976))) (node (node (lf 13355786375) (lf 132503030849705) (lf 105181121531399715726983196) (lf 3424565)) (node (lf 46731190542357) (lf 139100906021021) (lf 6778560549) (lf 3424633)) (node (lf 85837127663781805736230924) (lf 14832738501) (lf 13577312605488510795824) (lf 1376296)) (node (lf 125906229502117) (lf 119311307530437) (lf 1711436586065690684) (lf 125906229502117))) (node (node (lf 756683911430455428) (lf 11363464594523139899412) (lf 121510330736797) (lf 3342663)) (node (lf 117110136348821) (lf 105015844126878) (lf 1071983720075411622) (lf 3506559)) (node (lf 86441664369572614550798350) (lf 14027448519) (lf 1666398938913718322) (lf 1753174)) (node (lf 11879653543) (lf 122610110881991) (lf 210014908956734) (lf 11879653543))) (node (node (lf 113810124972175) (lf 1482921) (lf 6376054815) (lf 3490133)) (node (lf 10268893319) (lf 125358554316997) (lf 68727060930605) (lf 98966247473176)) (node (lf 2214846489) (lf 12396716465226540220432) (lf 9224480056518695862450) (lf 126458199326806)) (node (lf 12685025453) (lf 123709622493337) (lf 3326211) (lf 12685025453))))) (node (node (node (node (lf 1106053) (lf 12684992653) (lf 1117015867454570648) (lf 3547567)) (node (lf 82209907356971112272592904) (lf 2039961) (lf 123710025162911) (lf 3490135)) (node (lf 10671546503) (lf 47834057990151) (lf 132507057823949) (lf 125354526933016)) (node (lf 6509830173) (lf 123709085556881) (lf 16980549845) (lf 126458870415456))) (node (node (lf 13221666949) (lf 1450033) (lf 53332555816989) (lf 3359007)) (node (lf 10403111059) (lf 4094074925) (lf 9445746397716005191888) (lf 3211631)) (node (lf 102815008792731) (lf 5436448837) (lf 13503521126143398363182) (lf 92369580261406)) (node (lf 1351717) (lf 14430134419) (lf 1024123) (lf 1351717))) (node (node (lf 7305658333200028598407) (lf 132503030800529) (lf 123709890977949) (lf 3375425)) (node (lf 46732801187861) (lf 1135011022429913260) (lf 1062975421309026468) (lf 3219847)) (node (lf 103914386186381) (lf 8707854109071898083468) (lf 132507191877809) (lf 126455112319016)) (node (lf 1026915284316102788) (lf 8117540287063797563540) (lf 141304224768189) (lf 1026915284316102788))) (node (node (lf 86321394720901) (lf 12685058213) (lf 1826911) (lf 3293515)) (node (lf 47830433718291) (lf 175926021685280) (lf 6913040425) (lf 92368640737296)) (node (lf 87421577519247) (lf 16040714439) (lf 2007219) (lf 2031736)) (node (lf 1433773) (lf 9076798002144061571222) (lf 141303956250849) (lf 1433773)))) (node (node (node (lf 1089541) (lf 1433647) (lf 14967087323) (lf 3178773)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 1008928926708973774) (lf 3293533)) (node (lf 7895918115861830975622) (lf 118211393151111) (lf 132507057627309) (lf 138548666662936)) (node (lf 6509830161) (lf 1008921229322190992) (lf 16712130791) (lf 126459138850916))) (node (node (lf 1543577607) (lf 3288703017) (lf 53332555767837) (lf 3162411)) (node (lf 15944596496403) (lf 8389107757) (lf 9445746397715736690848) (lf 3482023)) (node (lf 120409073901723) (lf 7315497029) (lf 131407143362735) (lf 117658348077086)) (node (lf 55528894341157) (lf 51132995510293) (lf 1007675) (lf 55528894341157))) (node (node (lf 22541666164741) (lf 3557187603) (lf 123709890928845) (lf 3522881)) (node (lf 117108257235091) (lf 516155) (lf 1892455) (lf 3441021)) (node (lf 8117414157133615939732) (lf 7449747535) (lf 1085498367919390896) (lf 116560312827956)) (node (lf 15503532199) (lf 9003002018649834291348) (lf 9445872513900345131196) (lf 15503532199))) (node (node (lf 95118293049477) (lf 9002857884217955877012) (lf 6510338135) (lf 3178833)) (node (lf 10256524826167014998022) (lf 55531042086981) (lf 8121098341) (lf 117657408552976)) (node (lf 8191075032088930599054) (lf 16040714383) (lf 2023603) (lf 125358553464916)) (node (lf 1417261) (lf 123709622509781) (lf 3162371) (lf 1417261)))) (node (node (node (lf 4630683653) (lf 11879702695) (lf 16846151899) (lf 3375385)) (node (lf 7674638256168252833928) (lf 16845889723) (lf 1585320401457348640) (lf 3408225)) (node (lf 1261025489527685140) (lf 126457663250566) (lf 1080994217999302828) (lf 1277980)) (node (lf 88521357598865) (lf 6107603027) (lf 2023655) (lf 138553901154406))) (node (node (lf 4764917767) (lf 7583703081) (lf 68725718556749) (lf 3326251)) (node (lf 46732801122323) (lf 68723570810909) (lf 1876069) (lf 3252619)) (node (lf 1286173) (lf 14832771277) (lf 62129856946257) (lf 131951999451166)) (node (lf 125905692598437) (lf 12544200348022960848916) (lf 138555311210682) (lf 125905692598437))) (node (node (lf 92918464454791) (lf 1466515) (lf 123709890863261) (lf 3293509)) (node (lf 117108525703317) (lf 4228341791) (lf 131407143297191) (lf 3383707)) (node (lf 1302559) (lf 7449862223) (lf 1007699) (lf 131953475846196)) (node (lf 1035923583082487942) (lf 1540278906820018198) (lf 9445872510601273245884) (lf 1035923583082487942))) (node (node (lf 918828892453707908) (lf 1564823) (lf 6376087639) (lf 3391829)) (node (lf 87421443301511) (lf 117111747289221) (lf 1941613) (lf 85772107743256)) (node (lf 8191210140077751713934) (lf 62128917192781) (lf 1859795) (lf 138552693194836)) (node (lf 7315234853) (lf 123709622509721) (lf 3252619) (lf 7315234853)))) (node (node (node (lf 13221568645) (lf 12819226767) (lf 9224371956933029675162) (lf 3522841)) (node (lf 5570224147) (lf 1548349) (lf 123710025179297) (lf 3539297)) (node (lf 7969714099905612644488) (lf 1695949) (lf 7584211047) (lf 125354795368476)) (node (lf 123705863938201) (lf 14430150867) (lf 16712114393) (lf 123705863938201))) (node (node (lf 10134610055) (lf 132503030849681) (lf 105181121531399715726917660) (lf 3506485)) (node (lf 29138736029701) (lf 139100905971885) (lf 59930162274341) (lf 3449251)) (node (lf 88521223397525) (lf 15906480325) (lf 141303419363565) (lf 116559507521576)) (node (lf 125905692565637) (lf 121510599237829) (lf 1711436586065559612) (lf 125905692565637))) (node (node (lf 756688309476966532) (lf 1387141674136125476) (lf 139103053717661) (lf 3162443)) (node (lf 117110136283269) (lf 4228358177) (lf 1108012517094375590) (lf 3539327)) (node (lf 88521357615255) (lf 14966989007) (lf 2023669) (lf 1835104)) (node (lf 792726454291169416) (lf 119311441649815) (lf 210014103650366) (lf 792726454291169416))) (node (node (lf 113810124955783) (lf 1482905) (lf 6375989279) (lf 3539285)) (node (lf 14429659287) (lf 116561924366468) (lf 68726792429645) (lf 1245208)) (node (lf 2214846481) (lf 132506252353743) (lf 16980582645) (lf 131955757547606)) (node (lf 15906250925) (lf 136903762026649) (lf 3350935) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7e182846d07a5 0xf523d0c5a70bb9 0x155c1d847a3872a 0x155c2ee47a58b76) (w 0x182434083d88f4f 0x15842e947a98c2e 0x11c41ec45d38bae 0x1eae06182608baf)) (q (w 0x1b2a3d6c6d70d01 0x1ec634b87af8d9a 0x13fc21884970b76 0x12c027800489ff) (w 0x131c2b184cc8f67 0x15bc2bc84da898f 0x15be28f85da899b 0xf2428280270601))) (q (q (w 0x161c2d885cd078a 0x28c09847b58742 0xa3c09a47b7827e 0x185a3dcc14d02aa) (w 0x1ef61ea87bb8f5a 0xf523dfc4830649 0x34400647c18ab6 0xf141e480270f87)) (q (w 0xf3c2b283c68f8b 0x17342b983c8878f 0x165418b43cf8b0e 0x1b523e3c3e507ce) (w 0x1f2e36487c98dae 0x169c23e85bf0bba 0xf942b683ea8f9b 0xfae07585d687cb)))) (q (q (q (w 0x15b630486d50bbd 0x1dcc3bb85050edd 0x1d9c1ff875a8baf 0x10043af47cf8dfe) (w 0x1ae23e8c6ff0ece 0x1f4e2ce86d50dae 0x188a2b6c56d0c8d 0x97409e863d0d7e)) (q (w 0x1f56366864884bb 0x1a523ebc6c70cc1 0x1f6e36a87d98dae 0x168a3eec57f0b45) (w 0x1b542ee47df8b06 0x1d6a3f0c6470c12 0x18f23f1c75f07fa 0xfdc3ae47e58d7e))) (q (q (w 0x1b3433b47e78ebe 0x16723f5c6970fd3 0x1a023f6c6030d7a 0x1a7434d47d98fb2) (w 0x18ea3f8c64d0fdf 0x169c2ec47f38faa 0x1fde35f86788feb 0x4f609e83b70c46)) (q (w 0x17621dbc48707cd 0x1fee1e987f98aae 0x1a623fec6050db9 0x169c2ed46998fda) (w 0x200632482ea8fff 0x1672401c6d70c8d 0x1fb432548058d76 0xba2403c2e90fdb))))) (q (q (q (q (w 0x202636a86090c8e 0x992077c61301dd 0xb8c309c64b0fca 0x202e0c8816e85c7) (w 0x174a406c5590bb1 0x161c3ba480f8a0a 0x161c3a748118afe 0x1a4c33348138b12)) (q (w 0x20560f2831d0c6a 0x1fea40bc0d30019 0x18da1aac35506b2 0x7b21acc1e50bfe) (w 0x161c1e446378b66 0x1174192481988be 0xa0c39d481b8896 0x207e366863a903b))) (q (q (w 0x2086230850b0ba5 0x208e33e869d0c7d 0x177a401c8030da9 0x1fcc17548259012) (w 0x20a634e867c904f 0x20ae0cf81910e61 0x20b632586bf0d79 0x16741da87e90d75)) (q (w 0x67c08f482f872a 0x20ce2d685dc9063 0x107a41ac5590bb9 0x113419248378b62) (w 0x20ee2ad83b49073 0x173231ac63503c9 0x4ac20f483d8ace 0x1564131412b8752)))) (q (q (q (w 0x180436a863b0bba 0x20fe32386490c12 0x210628682430aa9 0x1f1a421c30d0eb9) (w 0x1b3a422c39f04f2 0x206c3e248478fca 0x212635f86ce8f8b 0x994425c8470b7d)) (q (w 0x1cf42be81ad0b4a 0x213615b828504e2 0x21343a680df102d 0x130c1e58761015a) (w 0x116c1a1833d0ed2 0x1c5c210840f064a 0x37e1cf85830f8a 0x992207c4351099))) (q (q (w 0x205e0d68237104e 0x7740ed820d03d9 0xaa440b873d0396 0x17842d985c70eca) (w 0xd043b0840f0ed2 0x105c19282f5067e 0x34c052874d0afa 0xf140568027001a)) (q (w 0x1c5c0c280df0792 0x160c2d188450f8a 0x163c18a875b073e 0x16fa052c4d5008a) (w 0x169c2df40df886a 0x103e2d385bc83bb 0x1c022e3c2350dc9 0x1f5436547c5850e)))))) (q (q (q (q (q (w 0x123a422c2e70fab 0x5d40b683650832 0x15f42e283c88833 0x17162da857c891f) (w 0xadc21a884b04bd 0x11bc1e9484b8b4e 0x213e3048681109b 0x1be2428c55b04c1)) (q (w 0x1f5c35348538302 0xb4c3ebc527063a 0x215e35f868490ab 0x1adc2fa48598db6) (w 0x2176002863110b7 0x130c26482050a31 0xaec15f81ec90bf 0x1442d866290c3))) (q (q (w 0xb4c293485b863a 0x169c3d088638bb2 0x180436585be90cb 0x1ec63d885be90cf) (w 0x198a434c2fb10bd 0x213c33a486b8d6e 0x4a4226841e909f 0x21be28884c490db)) (q (w 0x7b2438c19302e9 0x20e2439c2bd0586 0x9c1a3483988c2 0xc940f6800d0a2a) (w 0x54409481270146 0x145641c887302aa 0xc9400685b10255 0x20e428a806d00ce)))) (q (q (q (w 0x83243ac1930a2b 0x28c0f6800d004a 0x17540aa81510b66 0xe3419c833b0116) (w 0x20c04288730a2a 0x17f2045c8390436 0x94c055420d8bfe 0x145624985ea84a7)) (q (w 0x130a2fec2550af9 0x1a1a2ffc3b105da 0x13c438348778d3a 0x16fc16f87a090f3) (w 0x1a5436486db092e 0x1a0434286090c06 0x10b42d3839507a6 0x21f62d385ba90f7))) (q (q (w 0xeca43fc5b10af9 0x168a440c42f018e 0x1fc417348838806 0x16042d14885892e) (w 0x222642285be910f 0x9843f9c7f305cd 0xd7428783249117 0x125a446c5530a9a)) (q (w 0x7fc2a547b18f62 0xfc42d1488f8aa6 0x223c28d48918b06 0x1f542de451b8a96) (w 0xaac44ac2eb1127 0x16f429b8498912f 0x1b54365869b0bb2 0x193430486010c0a))))) (q (q (q (q (w 0x22662d386470c92 0x226417582370e79 0x16f244cc74d0556 0x226244dc2ab09fa) (w 0x225244cc46f031a 0x154c2a5822709ee 0xc5426b835d0eca 0x634022874d0556)) (q (w 0x1d742d382811132 0x181c30f4895839e 0x2254448875a8c3f 0x1c5244ac6ff0b1e) (w 0x1fdc36740bd817a 0x16fc2ab83b29133 0x180c30286cf0cfa 0x1231ec63d0c7e))) (q (q (w 0xeca33ec5f70bea 0x1b3c2ad86030cf2 0x180e31e85bf04c2 0xeca33cc5810985) (w 0xeca367c395109e 0x18ec33b82630ab6 0x22761558602909f 0x225437f80c3085a)) (q (w 0x169c44e48958b4e 0x228621680c3113f 0x5c2451c41d0155 0xa043a648a5824e) (w 0x46a44ac895114f 0x11d439748a980a2 0xe942e248ab88de 0x22be01481c2915b)))) (q (q (q (w 0x10b43a680c31139 0x22c61ac86aa913b 0x22ce1b884f70a9d 0x1bfc2d382811139) (w 0x22d619785ba913b 0x176a45bc1cb03d9 0x181c32048b9859a 0x190617887608c0f)) (q (w 0x213a42ec85d03c9 0xbb426448bb8186 0x19dc45d83b9034e 0x18f413048bb8186) (w 0x18c40f2463d8ab2 0x22fe0e7873c917b 0x1d92460c6630639 0x23163b088c389e2))) (q (q (w 0x1b2c1d885570b7d 0x1ab2463c6010cee 0x16cc2fe46ad8d5e 0x154c447821703da) (w 0x223e094841e8d5f 0x232631d86cd0c31 0x174c13382010385 0x19e401482ff067a)) (q (w 0x712466c5111197 0x23120e2c2670402 0x16c419288cd0a16 0x76c39e82710afa) (w 0x230a466c57f0b1e 0x20e423183370a96 0x1d842e785d30b62 0x1cf446688cb038a))))))) (q (q (q (q (q (q (w 0x163c2d183db03b6 0xeb426a84d70926 0x1cf20e2c57f061a 0x20ec1314463918a) (w 0x25a465c63b0cee 0xaa437587170326 0x192408e82eb00a2 0x30c46586010c32)) (q (w 0x1cf43b2874d046e 0x19e402f82ed066a 0x80c2488463037e 0x9e40f687c703f6) (w 0x11424981d30502 0x69c0ed818d09aa 0x16cc18683250dfe 0x13542c7857d0b62))) (q (q (w 0x178413885a10afe 0x19e4231405f838a 0x17c1d3800d0052 0x17840ed84d5008a) (w 0x1444231405f838a 0x170c2be83a5064a 0x163c0ed827100be 0x17842bf830d09aa)) (q (w 0x30c131405f838a 0x2f606180bc837f 0x15f414c829302ed 0xde437541c58b66) (w 0xa4e033815483b7 0x1246192886f08c5 0x1312437c535074a 0x7b423188cb8a26)))) (q (q (q (w 0x15fc2c781c503a6 0xc3426a886f0a6a 0x21be0e7805f0afe 0x86c04181930115) (w 0x192436688ba8107 0xaa440b82eb0ec2 0x30c0418717085e 0x124c43782810e9a)) (q (w 0x15fc18684d5008a 0x1bfc11b818d0a6a 0x1242041c1cf0e7a 0x135408580830916) (w 0x14d402f857f061a 0xbb41da4083839e 0x1d3423180c30992 0x1b5433b87a70502))) (q (q (w 0x191c32486090c02 0x1cac16a847505d2 0x1cf40c682370106 0x15fc37f84d50a6a) (w 0x174a02fc1cf00be 0x142c19b888d03fa 0x16c42d9832503da 0x1abc0e982710afa)) (q (w 0x1d942f085a307b6 0xc3426a84d70b1e 0x1202fc05f0afe 0x1da2041c5f10bde) (w 0x176202fc89d00be 0x21341a786870ffa 0x11b40df84990ab2 0x198c179831d035a))))) (q (q (q (q (w 0x17d42f885f70ca6 0x13c07380050bde 0x47408b83b50096 0x185c31c86750d2a) (w 0x10ac0c680c3072a 0xe54426408b8846 0xf6e21784968437 0xf62236c46f10f5)) (q (w 0xc0c236449181c6 0x19de45086fe88db 0x11b433b82810ea1 0x772236c05f0ed2) (w 0xec233bc6010d96 0x6b43bd468785da 0x1ff606188bb109e 0x1cbc37788750e35))) (q (q (w 0x144154846706e2 0xba424b849b02b2 0x1a5c08b811d05d6 0x1ff430086190c92) (w 0x74c3a082371086 0x15fc26a8045039e 0x17843bf80c3031a 0x56606183030d9e)) (q (w 0x22c02983750639 0x17c42fb860b0cc6 0x5400285ef0bea 0xed424c80e701da) (w 0x19d434a8117023a 0x213434086090c2e 0x634181839508de 0x564211842b0186)))) (q (q (q (w 0x56635f861a8117 0x17be08b83758c96 0x11b4453808b0eb9 0x15fc44186ff00be) (w 0x163c1d6805f08da 0x824162405f8926 0x1734439828f0117 0x11b62be83bb0ba2)) (q (w 0x85429382cf1161 0x1d922f8c5d90bba 0xf4418a835d0aa6 0x1c5a30dc4d7008a) (w 0xb54154872b10e2 0x1bac11b82e905d6 0x198e1b483650e7a 0x12641bc874d062a))) (q (q (w 0x9e414086470d2a 0x98a367c04504ea 0x2fc0d5811d1192 0x17dc2fa80050f66) (w 0x6343a681e50c62 0x16cc0f681ef0e7a 0x3b42be82cf05a6 0xe4c2ad839d0f4e)) (q (w 0x1a0436a83d307b2 0xc0c23786cf0c12 0x9c414083d109aa 0x1bfc0c6857f0b1e) (w 0x17de0e9861b0beb 0xb8a2fac1d30be9 0x1c5c16a81ad0176 0x21cc3a6872b0ec2)))))) (q (q (q (q (q (w 0x11b42e88177053e 0x1abc28285730776 0x9c413c87650a96 0xb8e0c6822704ea) (w 0xa7c304864705d5 0xeec42685d10d02 0x1d2435783930ae6 0xda41ae836505c6)) (q (w 0x124c1818403062a 0x634113804507a2 0xa042d186ff09aa 0x163c26b857f03a6) (w 0xb8e0e785f50bee 0x1d6c1ddc3f10eb9 0x163c2d1805f05c6 0x17c3ad42e38afe))) (q (q (w 0xc341cf87c688db 0x17d602282790eba 0xeee233846f0776 0x126416683790cc5) (w 0x17de323869505d2 0x4ca30dc5a105c5 0x714247813f0146 0x1cac1c9817502ee)) (q (w 0x182434083eb109a 0xc0c11b874d0bee 0x6341b283690646 0x1d941e883150e7a) (w 0x17d41b280a4838b 0x17c26a8045038a 0xb8c23683bb0bc2 0x9d413c81cf0dfe)))) (q (q (q (w 0x15fc2c7861b04e2 0xbec26441c58502 0xeee0a1817685c7 0x181434d846f092d) (w 0x123e05f811c87d7 0x12642de82271165 0x191c34a86c905d6 0x17d6022831489ab)) (q (w 0x16fa2fbc06b0125 0x18ec36582610ab2 0x1f6424c46018c02 0x914049460587b2) (w 0x186e0e287688c13 0x1c42052c3f10149 0x9c42be463182a6 0x198e23787408c77))) (q (q (w 0x125c34dc46f1085 0x19dc37f818d0d2e 0x15f2357c61b0556 0x2192365c3a304ae) (w 0x1b1c36b86a70daa 0xc742d3866109aa 0x14d41a484cf0d36 0x1abc21884250a2a)) (q (w 0x71426b861b0556 0x2aa26ac6ff031a 0x186e0688515824a 0x1d3234dc3a304ae) (w 0x1da226ac28109aa 0x7160e284d5112a 0xc5226ac8910629 0x71402f86ff014a))))) (q (q (q (q (w 0x98202fc04508da 0xa1c02f40a58ab2 0x7162f0855280bf 0x53a236c45f0791) (w 0x1fcc12f46a78252 0x1b3e1b283148d5f 0x854293c8b10a4d 0x7e429b82a5069e)) (q (w 0x16fc24a85d90f42 0x1b2434a86db0b76 0x1a0434286d70d7e 0x86e21685a70436) (w 0x15f229bc39f07cd 0x86a14cc29b0532 0xf84367421b88de 0xf8614782c68537))) (q (q (w 0xbaa340c0e307ad 0x7a41654685846a 0x17bc17542c98592 0x11f416a85dc8597) (w 0xadc21c86028bdf 0xecc44c85be8d7f 0x147c2ec46cf8872 0x163c25a84de8dab)) (q (w 0x24003810e8ddf 0xe9424083e28eff 0x1f1e02886ea8f67 0x136a3ecc3670a61) (w 0x121425747f3896a 0x115c25844af86fe 0x120422384aa8ffb 0x13e627c85bc902f)))) (q (q (q (w 0x137a427c07b0449 0x212435e48658606 0x1ae2424c5bf0d7b 0x49c14e486f8f5a) (w 0x14de1f7853690e3 0x1d8a43ac51d09b1 0x14142e7487b89da 0x223601e84de9107)) (q (w 0x1e42106c20d0009 0x5d244ac4f509e6 0xb543e6489980f6 0x2276148857c8f9b) (w 0xf52327c6510c9d 0x11f42f7885990b2 0x922459c5a71163 0x11441e448bb83f6))) (q (q (w 0x21d61818874919b 0x17ba467c4b509b1 0xb5440348d18b4e 0xc74435865491a7) (w 0xb54404465585e6 0x13d43b2480991a2 0x17342b884ca90d7 0x8410181c691ab)) (q (w 0x22462c88890838f 0xb8a465c5851195 0x161446a42e38b16 0x1afe06386be91ab) (w 0x21a21aac47b06a9 0x17ec00248698b16 0x17ce2f980048bf7 0x792002c5f90009)))))))) (q (q (q (q (q (q (q (w 0x18cc0f245f98c5e 0x18be32f831c83cb 0xc72319c6610639 0x199c18e465f8cca) (w 0xc76334831c8cc3 0xd6a199c66b0665 0x1a84259435b8cda 0x157635a855c8967)) (q (w 0xd6a313c6d70c4d 0x1b342ae435b8dae 0x187634e861c8abb 0x1892199c69d0665) (w 0x194430646258ca2 0x17e636285f88c1b 0x17ca317c6c50c5d 0x1b1c31945f38d8e))) (q (q (w 0x18ae35b862a8c67 0x12328c6b70cb1 0x1aa40f240058d52 0x1966354865e83cb) (w 0x196a32bc6930cad 0x1a4c339465b8d26 0x1996349868e8cbf 0x19822fdc6930bf5)) (q (w 0x191431046618d26 0x184632286108c43 0x1d82322c3210f69 0x93442e466789e6) (w 0x9840d58669849e 0x3d4006466b84ca 0x165c26f40f581fa 0x1742336c1cf01fb)))) (q (q (q (w 0x15cc339c5170412 0xf241e3868f867e 0x1a4e22883cf0b0e 0xb542ce882d05cd) (w 0x1d82350c2a90d3b 0x19cc2e646a989de 0x1ad60e784da8ce7 0x216a35bc45f0ba5)) (q (w 0x982362c399072e 0x1b1e40f87e91076 0x174c2e881ff0c6d 0x180e31e860283ff) (w 0xc7231bc46b1065 0xfa21bbc37306ee 0x2e408e463d8ae6 0x122c1d2886c8d9b))) (q (q (w 0x1430a46d78b62 0x11ac24b400581e2 0x45a30ac42301e3 0xeca3dac0b301ca) (w 0x1a543f487c90f4e 0x1742416c4970d2e 0x79432148338b66 0x109c07841e58572)) (q (w 0x117c06e83c881e3 0x2bc2fd40dd8b12 0xb5e16b85dc8573 0xf2227cc5a709f1) (w 0x16ac2df4643815a 0x40c084800c90bb 0x84410985da8207 0x84410985de90db))))) (q (q (q (q (w 0x2366128826e91af 0x19be1be862f0cdd 0x2172427c2db109d 0x30408e485d8546) (w 0xbbc36248db809e 0x1b0a177c3b30772 0x16bc2ee46c58c3e 0xe7c1e648dd859e)) (q (w 0x12641a785d891bf 0xb3c17348e188e6 0x2396014800c91c7 0xeca473c1d304f5) (w 0x45a04fc0b3013e 0xb342ee48e98c3a 0x23b6085827a91d7 0xba2477c2450aa1))) (q (q (w 0x147447742d185a2 0x22e628e88b891df 0x1bd6371845f0de9 0xc9e193832b0f49) (w 0xcae33086a50a05 0x18d2151c2a311c5 0x136a3d2c229045e 0x1d9a471c52b03a6)) (q (w 0x193c17348f18cce 0x23d63f082e691e7 0xec247bc8dd1029 0x192c1734397872e) (w 0xdd408e48f982b2 0x23f62d985d491f7 0x7b247fc51d0bb1 0x16cc26f84d9043a)))) (q (q (q (w 0x174c2e8850d0ae2 0x211642281dc9203 0x2242481c5b30b9d 0xd3424b49058bc2) (w 0x24262738762920f 0xba2485c52b09c1 0xa0447848fb91f6 0x24362d387b091e3)) (q (w 0xcf4192490f88ea 0x2222488c3c90796 0xb9a444c4350562 0x210c27048939126) (w 0xfc41e449138a52 0x1fc424b4915873e 0x245e21684968fe3 0x1e523eac7d505d5))) (q (q (w 0x11d4412491989e2 0x1fac1d9491b85aa 0x3248ec4970fd7 0x1f6c2ec491f874e) (w 0x1ec04947db892e 0x1e40464921847e 0x249616a88249247 0x14c21e1c3c304dd)) (q (w 0x8ac168492786c2 0xbcc32b86a485a3 0xecc0fc80170a06 0x241e483849a9253) (w 0xbaa495c04903bd 0x3041dc492d8462 0xaac2de43b985e2 0xa6e021829a925f)))))) (q (q (q (q (q (w 0x24c04a801b00ed 0x2560c383da80ef 0x17321edc5830795 0x14142e649318bca) (w 0x24d61ae83149267 0x3ee1fb80fb076d 0xb8a01dc03b1119 0x155c1ea488d803a)) (q (w 0x1d142778748926f 0x87426b81d68e93 0xd9418b41d7808a 0x194c179493987ce) (w 0x6f426246538106 0x17c26d493b8a12 0x11c424c493d89b2 0x12d4262493f8302))) (q (q (w 0x250e25a86789283 0x1bba4a2c39f07d1 0x12d449e494783aa 0xd541ad49498b1e) (w 0xd6e010808c86ab 0x25124a5c4510ba5 0x5a40a6494d821a 0x1f4c2ed416582ca)) (q (w 0x10341d941698b4e 0x21bc2ce440d8812 0x253e25a857c90df 0x23a431f49518b02) (w 0xf1401383c891d3 0x2524aac58312a7 0x88c0ba409588de 0x17941c584ac92af)))) (q (q (q (w 0x1c603887b892b3 0x5d233bc6770d75 0x31c130495b86c6 0x257e360859c92bb) (w 0xfa24b0c86f07ad 0x8140e149638b2a 0x130626083cc92cb 0x175233bc6770b39)) (q (w 0x23324b3c58708be 0x6c08f49698b0e 0xfa200dc0d502aa 0xf9a4b5c3e706ca) (w 0xeda4b6c59107e2 0x163c2d143b787ea 0xf2419e83ca92df 0x25c60c084968797))) (q (q (w 0x98a443c58f110d 0x10c1f349738c0e 0xe7c1f8897587c6 0x179c2d149778b22) (w 0x13124bcc59107ea 0x654255497b8a0a 0x25fe13384c492fb 0x2606282850b0601)) (q (w 0x11b2187c30f07d9 0x24ca236c58701ae 0x18744af49338b0a 0x260e0be82e692bf) (w 0xbaa4c2c3a30791 0x141448147ed8fda 0x261e25a84c89207 0x220a41bc481106d))))) (q (q (q (q (w 0x178c3ee48838b0a 0x160c06b89149313 0x263625a84c29317 0x15324c7c1a7098d) (w 0x61c17349918a5a 0x265618b83e29327 0x203a4cbc3a507cd 0x166413d49998bca)) (q (w 0x11442c383c49337 0x267e1258260933b 0x70a350c17b0d41 0xaac17349a18406) (w 0xf9c189891e9347 0x14c248fc59507ca 0x8f42a649a58432 0x269e2e988730a56))) (q (q (w 0x17f24b0c39512c1 0xfec3ef45fd8b2e 0x19e410088ae8fbf 0x203c2e68571098a) (w 0x19b24d4c5e10a0a 0x169c3ed49ab896a 0x63442947db885a 0x7b443988fc90a7)) (q (w 0x2dc064820c91fb 0x231e21688c6935b 0x20de22283a5106d 0x7b2099c2950265) (w 0x17341048295851a 0x19a413049af8ba2 0x4ce099816e8cd3 0x37e2d382b701bd)))) (q (q (q (w 0x16c0da824103bd 0x79c0f582c6836b 0x26c61a5830a856f 0x26ce31c87c911a1) (w 0x21bc1ea87d30f4d 0x1ec23e9c47d05aa 0x22ca437c4350562 0x23e408b48b3872a)) (q (w 0x14411a88fa91f3 0x1674362811c91f7 0x257e4af81168d8b 0x1fca3e9c0eb0fa5) (w 0x1fe41ea47f383a6 0x146028811c8ff3 0xfb24dac1bd1195 0x14c2269c57d09a6))) (q (q (w 0xcfc17f49b786de 0x169c23785d89373 0x72e0e5890a9377 0x136c485c3670629) (w 0xc0c34049bd8cda 0x1a1e21086868d03 0x82e1a2820b0a2d 0x250a4dfc4590ba1)) (q (w 0x15cc1e649c1877e 0x27161af84b09387 0x11024e3c2d505cd 0x63424b49c98652) (w 0x155c42649cb88de 0x1fca4e6c8e10696 0x95443847f38b2e 0x273e01482fe90e3))))))) (q (q (q (q (q (q (w 0x274628583850aa9 0xe7c2c383ef1199 0x24562c18914919b 0x24f24b6c39f12d9) (w 0x16441db493d8b1e 0x240e2c28902876f 0x25324a8c58f12a1 0x1124322494d8b32)) (q (w 0xb460bf82d08c8b 0x246a444c1871111 0x16044d4491b8302 0x23ee0c488fa9353) (w 0x18a269c59509a5 0x1382030c061000e 0xc9a031c4dd0ad6 0x13cc3c74327886e))) (q (q (w 0x10ac18e44dd89da 0x2e415c44e18846 0x274e43d873c8573 0x5524eac7c70dfd) (w 0x275e2e9820b8416 0x15524ecc1b104c5 0x9924edc50d048a 0xa7c1d988239046)) (q (w 0x27762e685cf0842 0x273a4efc33f0ba5 0x278e26289e1867a 0x1e8a4f2c4050955) (w 0x249a3ddc1170f76 0xafc2e949e78432 0x39c1ea42bf8a1a 0x10dc45a83b093d3)))) (q (q (q (w 0x32a45ac7af0fd2 0x1d924f5c0830c1e 0xde43b249ed8d52 0x27164e284aa86f3) (w 0x27be1c284570959 0x16724cec3ef1339 0x62449648499092 0x87c1038294925b)) (q (w 0x5c4405814d029e 0x16b423b85d8843f 0x5be0cd816e852b 0x202e075847d0ff1) (w 0x20524f8c65d0615 0x1eaa4f9c47708f6 0xe0419247ab849a 0x15dc1e649f5870e))) (q (q (w 0xca424b49f78ac6 0x17843ee43298932 0xb544c147dd8b22 0x1c341f987809307) (w 0xfc41ff870293f3 0xfe438049f993f2 0x35400649fb8ed6 0x60444549fd819a)) (q (w 0x27fe16a8475106a 0x2724500c6590d19 0x574019820c9407 0x31409c80b502b6) (w 0x56c019815c816b 0x272405b89ad0246 0x18bc310868b016a 0x1264194834f063a))))) (q (q (q (q (w 0x1fbc3238627092e 0x177c0c082e70c9a 0x17742d786370f42 0xce4ff82d508ea) (w 0x2d633782311029 0x3162cd89f913f5 0x1b7a091c4b50d69 0xb54019813991e6)) (q (w 0x20c30540338302 0x108c48e405380a6 0xcf44ef415b88d2 0x8c62ba883c82bb) (w 0x30c305c0bb0e31 0x189e45b80628c43 0x1a2e317868b0875 0x1eea077c5f301dd))) (q (q (w 0xb122f9c17d01d6 0x27aa35ac1e703d6 0xaa44ae483d8132 0x25762cb812291e7) (w 0x136201ec03d0629 0xc2a4e4c4db008a 0x15ba328c8c10ca2 0x277e3e4856f8b4e)) (q (w 0x27c24f5c61f0231 0xc0c24849f1841a 0x165c271849184f6 0x27ee01382fe93f3) (w 0x22be26288af0985 0xc524ffc38b0a95 0xe7c4ce4a0587ea 0x161c1cf8952933b)))) (q (q (q (w 0x5f41744a0788a2 0x10844e54a0985aa 0x283634385d49417 0x9ea4cac9751329) (w 0xba2507c2cd01c6 0x18ac45e4a11831a 0x16a421485ba9427 0x285602283168b77)) (q (w 0xbaa50bc1a704c9 0x6b412f47f18fe2 0x15bc40182e49433 0x286e02083168adf) (w 0x176250ec24d04bd 0x12a250fc4730a46 0x2886229848707de 0x1e922fcc5f90d45))) (q (q (w 0x40430d4a238bf6 0x83230dc3a304ae 0x16f2512c0e701da 0xc522d5c5ab054a) (w 0x169c36a4a278086 0xdde1bb84989453 0x268a515c2ed105d 0xb3c31a49a3831a)) (q (w 0xe5445a4a2d85a6 0x28c61a78814945f 0x220228ac2570a29 0x126a479c8f30ab6) (w 0x7240ef4a338842 0x12c0768118946b 0x28e62fd8a2c946f 0x11ec1e983530fe9)))))) (q (q (q (q (q (w 0x1964346843e9477 0x19664d883d2887f 0x1a3621485a91091 0x138251ec5010b79) (w 0x16942ec44e1944a 0x543294a3f8baa 0xd4400a86549483 0x472521c3d70232)) (q (w 0x10345214a45802a 0xecc1da832d0f46 0xaa4132440d872a 0x6bc1324a43835a) (w 0xabc51e41af854e 0x291e0ea84de947b 0x992524c27f0e1d 0xb5a525c1a9054e))) (q (q (w 0x1e402342d78b5e 0x1e633084b2808f 0x12ce3c284590e3d 0x16be3af84590e2d) (w 0x2872526c505098d 0xcb43294a1d854a 0x2352527c3b3076a 0x1414407829f142e)) (q (w 0x294e0cc871094a3 0x992010c0211341 0x18b2159c1a90566 0x130a179c2f30cae) (w 0x8d4370462d8ae2 0x268628981c28caf 0x213a04cc09901dd 0x74c11f80ef8a56)))) (q (q (q (w 0x1fc0998174909f 0x30c394407f81ee 0xaac2e040f78df2 0x170601883d68267) (w 0x18d252ac55904bd 0x1d4a52bc2a1054e 0x16fa52cc7050186 0x31c37e4a5b94aa)) (q (w 0x1c1a37ec0bd0dee 0x294c38e4a5d8186 0xa9c40a482b9056 0x21cc11d808c94a7) (w 0x19c0a6815502ce 0x8f412181ec94bf 0x1ac09381ec94c3 0x298e4398155029e))) (q (q (w 0xb6616d82d903d9 0x174a532c0c90131 0x49410f4a678402 0x29a600c8a4e843f) (w 0xca4512834b0639 0x44c06084990c2a 0x3cc10f461588de 0x87e083800c81e7)) (q (w 0x3041064a6b8202 0x14842ed40b38166 0x1b542d6843e841b 0x1f6409145ad860a) (w 0x97a091c5971356 0x14e417246d583ee 0x16f444d8a2d0bb6 0x12b2536c5a70556))))) (q (q (q (q (w 0x7b2537c5e506fe 0xb92452c2d9114a 0xb6c4ab4a7190da 0x255e33684db0fb2) (w 0x24cc28285850c59 0x29d63ec84da94e7 0x1fbc3d1861507a5 0x10fa30ac39510ee)) (q (w 0x10bc3f5443f865a 0x1b3a3f5c395012a 0x26fa158c5a70562 0x6dc46546cf8bc6) (w 0x29de29584da937f 0x24ca53cc48914dd 0x144c0f64a7b8bca 0xcf619e82fe94fb))) (q (q (w 0x1aca53fc9b90989 0x147426d46b38c9e 0x27ac3444a818bb6 0x131401389b893d7) (w 0xbfc42f49b98992 0x25f622c897c9507 0x18a538c2d314e1 0x20a42064a858a3a)) (q (w 0x18e431f87ad0c3a 0x2a1e00c86c6881b 0x992238c47112e1 0x31c3f5497191d2) (w 0x103620682608fd7 0xbfa2fcc5f90a05 0x196424a4a89870a 0x2a2e16d827a8cb3)))) (q (q (q (w 0x12c2546c1cf0246 0x5f408b4a8f870a 0x2a4e094814c9523 0xc26184830510b5) (w 0x6ca42dc3031509 0x2a161308263054e 0x6ca54ac23b03d9 0x170408c4a139426)) (q (w 0x170607686190d06 0x10fe1da843f0765 0x1382546c5971519 0xe541da83b305e2) (w 0x111422a832489c3 0x17ce23e85f2952f 0x15e412a8a7703d9 0x2a662cb82d904f6))) (q (q (w 0x99254dc3850649 0x207c3f486c714d2 0x2a76175864914d3 0x240254fc01304c9) (w 0x2a420e5c1cb10e6 0x21cc2e8490181d6 0x2a8647f893c9523 0xd961b2835d0959)) (q (w 0x7fa551c0410629 0x1f644a341ff8842 0x22a60c588a8954b 0x273a0c5c18b00a1) (w 0x27ac3d1445588aa 0xace159866a93d7 0xed2553c60704c9 0x88c20c4aa9897a))))))))) (q (q (q (q (q (q (q (q (w 0x130c4d084c89557 0x26b432e49a18b0a 0x19661ca83b30cb2 0x13cc38984590e85) (w 0x13cc3c244b38966 0x16144bd4aad8e86 0x1d2644a874892f7 0x1c2a44ac86b0e79)) (q (w 0x17fa557c6fb09ea 0x203c44184210ae2 0x137a2ffc5850a0a 0x21941e94ab194ea) (w 0x7b455584de90cb 0x2aae12a8271099a 0x1b0c329861f1489 0x194e073859d105e))) (q (q (w 0x1b02464c8c904c9 0xaa44114a458c2a 0x2ace21085af0766 0x174c55ac50d03d9) (w 0x17442b885b311c6 0x100c2498ab3156f 0xf441d681110186 0x1bfa55cc74d072a)) (q (w 0x6b455c8abb850e 0x1d9c3a6858f12de 0x14340fe854c9573 0x66c3df8170957b) (w 0x45c28587c701c6 0xa3c0c18931023a 0x21cc0f687170b66 0xc520b8c52b0a52)))) (q (q (q (w 0x18c54c8abf820e 0x21cc0ca81d314f2 0x256453c87be9583 0x24c43e3850b0336) (w 0xb140c185b3023a 0xb640b88ac10e2e 0xe2c4ea811c82e3 0x7f438b85550306)) (q (w 0x18740b8850d0586 0x9942f9863f0e56 0x1bfc24980c31566 0xf441d682870806) (w 0xa7c3a6896f072a 0x1d343b081ad1572 0x15c447141718ece 0x1efe2cb85d511fa))) (q (q (w 0x5c4498c5e10ecd 0x153610b854c82e3 0x15fc3b3495994ee 0x21c40f6417182e2) (w 0x30c0c6891c90e3 0x242648487609567 0x8742a6417182e2 0x2ae640188348a9b)) (q (w 0x250a561c1fb0aa9 0x13124f1c4b513c6 0x15ac44188af0402 0x178428285850ad2) (w 0xdac12288a48ad7 0x152c2aa86e10a5a 0x5e40c788531072 0x125c37b80e306e2))))) (q (q (q (q (w 0x1fac3d184951566 0xa1c2f0850508de 0x1fa434b86750f5a 0x26a421083950766) (w 0x38c0b787c68ceb 0x484107853306de 0xacc2a58117023a 0x127415481830276)) (q (w 0x1d7c2d7872b0942 0x19d43e88901146e 0x19fc30f86070c4a 0x278c21083950766) (w 0x168c1d685051352 0x5c42c285e10ad6 0x5be06186fe8243 0x4863a682870242))) (q (q (w 0x5c64578ac30989 0x7ee45781fb0989 0xace2d8844d0ba9 0x48639e81210ecd) (w 0x168c1b7c2870805 0x238c0f6444d8b26 0x2b022b5c5710b66 0x189643982c30a56)) (q (w 0x19e4262815d139d 0x17842bf88830ae2 0xb640ba415d8a0a 0x1e8e07c811e8ceb) (w 0x1e3a3f5ca4b0cd5 0x231241cc79109d6 0xb6447349e38242 0x15c42d28aa091cf)))) (q (q (q (w 0x278e4f1873c9543 0x2aae16c85791555 0x2a7253ec5b314f9 0xe5416580ed01ce) (w 0x144c16c88708597 0x11842e648718baa 0x124c22644618a22 0x11362bf83d1075a)) (q (w 0x8dc17488db1471 0x27aa46dc61f0c9e 0x103251cc0ed0096 0x19aa206c24f01ce) (w 0x17041728a4b05a6 0x19fc3f4864f0c0e 0x2a761658183087e 0xe0407189d513d5))) (q (q (w 0x122404084ad02ea 0x144c19281ed05b2 0x174c2d885b30a22 0x1c5c2d781950d9e) (w 0x4442bf829f0552 0x12d43b149eb8ebe 0xcb400785ad1342 0xecc1da8a4f05da)) (q (w 0xb4c3f5863f1052 0x1a0c36c82e507a6 0x16e41ca8a690c92 0x60c2068237096e) (w 0x1cac51c89eb0596 0x103625b82370be6 0xd7428f84d90ec5 0x1ab4192853d06c2)))))) (q (q (q (q (q (w 0x16c41b884f70a22 0x12b42e9867b0ae2 0x16bc21f81950d9e 0x16e414f82a90e2e) (w 0x2a7411b875f0afe 0x1034233847b08ee 0x1d9439582370b26 0x12dc2dc83950be6)) (q (w 0x4844f18abb089a 0x203412f440d8e7a 0x1d942758762887f 0x1f444b7873d0b5b) (w 0x48420680c3089a 0x13ac328440d8afe 0x1a7c426849906e6 0x39c15388db0d12))) (q (q (w 0x56c3dd82cb0856 0xe540c68ab31472 0xdda0adc23708de 0x56c55d42cb86b2) (w 0x1d7c39e84b70eca 0xdc04c415b8bc6 0x56c0618aba8133 0x48609089e3081a)) (q (w 0x1d320adc04b0235 0xce433941218242 0x10040cf84b086ef 0x174453e85d2881b) (w 0xa34162444d90e6 0xdde1bb85cc8be7 0x268233dc1d31515 0x299c46546ad85fe)))) (q (q (q (w 0x8b452b46cf8a26 0x1fae0d4825e8fa3 0x1134406caab11cd 0x165c25a85850d9e) (w 0xa4e06a829291b7 0x222a473c7c91069 0x165c33d49a19572 0x2a420d83aa8cf7)) (q (w 0x207c41a82608153 0xb9432386490f92 0x17f4054829c8837 0x15400649e384aa) (w 0x281e1f78a0693d7 0x28824e8c5e513a1 0x165c4714a21832a 0x11862c2846091c7))) (q (q (w 0x113251cc0c314c9 0x2c03f444d8b0a 0x21c62c2887080ff 0x1fa520c0311481) (w 0x334079407f8646 0x21c6439887081e7 0x482527c19314bd 0x25fc44141218502)) (q (w 0xd7426c4a5f8a0a 0x174c2d98ab494cb 0x482533c8730ba2 0x165c4ab4121850a) (w 0x15d413d4957839e 0x4843b34a698ad2 0x29f61b38a268243 0x1084176862d0ba9))))) (q (q (q (q (w 0xb6444c88a48c5b 0x2a2e0c181169133 0x177a4d0c9a105cd 0x63437b487590ea) (w 0x21e437d4a9d830e 0x16408f48798e16 0x2aae0ca84ac80b3 0x2092559c3810959)) (q (w 0x3ac45845218a42 0x2ad62f0896e9163 0x7540f681bb0019 0x49c0af827b0cf6) (w 0x54c0aa8163024a 0x4960e3859704a2 0x272c00b809907a9 0xecc1d8846f109a))) (q (q (w 0x55c09284210966 0x1eb435d87e9072a 0x167436087ef0d72 0x26616081370242) (w 0x125a092c6670e79 0x1084259846f10a6 0x4842ce86c10fde 0x1c9c27987328377)) (q (w 0x8a411781e48967 0x234c4e382d70df6 0x5e425987d308fa 0x71c04c81bb02aa) (w 0x1b0c32782590b72 0x4dc2ce86b90f92 0x4842c482c111b2 0x130c34387be8133)))) (q (q (q (w 0x26428284b5037a 0x167435d87e9072a 0x4842c482c111b2 0x1d1427287468133) (w 0x18b41d9413789ba 0x1aec3f48395105e 0x1e1a0ddc1210b3a 0x1c220e3c74309da)) (q (w 0x11bc30a86fb09da 0x4dc28281bb038e 0x1b042c482c10132 0x1c7a04cc1210b3a) (w 0x2ab404a871309e6 0x4de2ce86c10fde 0x130c133856b1419 0x165c25a8941136a))) (q (q (w 0x1c820f2c5050b12 0x71c04a871309da 0x1fbc04c813703ca 0x167435d86c10fd2) (w 0x4842cd828b072a 0x49428281ba812b 0x162404a80ad04d2 0x256090859b0516)) (q (w 0x1e2204cc46f0c29 0x194a09bc74309ea 0x2643dd80370856 0x11bc42689cb031a) (w 0x1b043d687ef026e 0x2abc25b859d0d72 0x4841ca80950e92 0x2660928120812b))))))) (q (q (q (q (q (q (w 0x12d44da856b14bd 0x2644e985890b2e 0x4842cd828b0bca 0x2560908895012a) (w 0x177c51c82df0149 0xd4c49f84990bb2 0x1f2436186070696 0x213401b86c10fde)) (q (w 0x1ae43d6846f07aa 0x1942052c3950b3a 0xdc32c842b0846 0x2134052839507aa) (w 0x1aec3f4839508de 0x1b043f786b90f5a 0xd4c2f840a58b3a 0xe54237884d147e))) (q (q (w 0x55209bc5d50b4a 0x1d4c063871d1056 0x17542d285ef026e 0xec42ff84210bca) (w 0x2b43f487ad0f92 0x167441786bb0d72 0x22bc0f782010406 0x14d404a839504fe)) (q (w 0x130c1768941099e 0x2642828585096a 0x225409089d30242 0x15a453b40958242) (w 0x250410088ae8133 0x21d41e94137896a 0x25820e3c2d508fa 0x2a6433680e30606)))) (q (q (q (w 0x13943b141e5839e 0x1942211c12104d3 0x2943af44b38696 0xb342ef40a5899e) (w 0x18c2bc851d04f6 0xf5418180e309be 0x165c3d687c9109a 0x2943a644dd88de)) (q (w 0x158c0f240a58242 0xa7c2e98ab70a1a 0xecc25e842104ca 0x165c04a8395105e) (w 0x1aec3f486c30c0e 0x1bfa0f2c1210b3a 0x17fe06184bd8506 0x1d3404a85e503ca))) (q (q (w 0x72a0f2c761014a 0x1c5c1e985630606 0x1a8423e81c70b5e 0x1ae43d687c90e56) (w 0x124c04a83950b3a 0x1d342cb81210bca 0x1d8421181e5014a 0x141422c89a6814b)) (q (w 0x69c52641e58bca 0xed414f82ed04ca 0x14142c283950376 0x1aec3f486c30c0e) (w 0xf4a0ddc1210b3a 0x17fc0dd442389a2 0x2963a680a5012a 0x1264520834b09c1))))) (q (q (q (q (w 0x1eb43f7811d109a 0x39c215861f0fd2 0x1b0c35d86b90d82 0x167441787bb123a) (w 0x6ee2378395031a 0x296052827d0129 0x1624430883303d9 0x9a6134876089c3)) (q (w 0x16262b885630ba1 0x17fe38f84ef0e45 0x185605289ed0241 0x252316c2210245) (w 0x18b413d46538506 0x261c0d382630496 0x1614052882f05da 0x38c0e7859712ba))) (q (q (w 0x2544d5830312c2 0x167436186070c2a 0x1d34329816f0242 0x296052876482df) (w 0x29430ac4e90ec5 0x1d92052c12102de 0x9f4052416f8c2a 0x6b44b94095812a)) (q (w 0x19bc24c40a58d3e 0x1fbc470818b0652 0x18e431f87c90c3a 0x137431c461584c6) (w 0x299c14f81d304ca 0x194e2cb845f156e 0xca424c80f10965 0x1eb43f785c1109a)))) (q (q (q (w 0x99431c863f103e 0x133c32987170552 0x2543ad846f031a 0x155c1cd86148967) (w 0x1d840d684b30ab6 0x63429a874d0e7a 0x238442a44b388de 0x12ca2e0c7a70bb2)) (q (w 0x12ce49880951022 0x1d9c3ad87df0ebd 0x194e3128ab68c2b 0x1c7422f884f14cd) (w 0x185232cc7310de2 0x1e2a343c597012a 0x12cc34385e10bca 0x1ef408b44b38dfe))) (q (q (w 0x1c8641f8a108d0f 0x93c07388e904c5 0x1d2647085f08e8f 0x1a7c52582630ab2) (w 0x185c30f881f0f92 0x1c823ddc1ad0c32 0xa8415387a5145a 0x1e9440047bd835a)) (q (w 0x268413282cf103e 0x28dc02785fb0f7a 0x1d1c23787bb023a 0x1eee278818d035a) (w 0x28b452b88271495 0x1d1c39085fb05a6 0x13c025846f031a 0x28b429086348e43)))))) (q (q (q (q (q (w 0xe7407386868a43 0x1484150841a8d0f 0x1c840d485fb145a 0x1a1c11b804b009e) (w 0x45a20dc18d08de 0x6c433445218f52 0xf4a0d7c1af04ca 0x196c33089b10816)) (q (w 0x1c8607683d48363 0x6c633081b10816 0xb9a205c7bb0ec1 0x102c39e47a9945a) (w 0x1f7a205c74d099e 0x1dcc3c487bb8bc6 0x178c30a47998f32 0x1eec3c246158ebe))) (q (q (w 0x1e623dec7930ede 0x2542cb87bd09e2 0x1cfc3dd87428f33 0x25420587990e96) (w 0x12cc43c85970966 0x292c14a82ca8817 0x187c40f87c90d3e 0xb3c16986190c2e)) (q (w 0x11bc20d8825023a 0x26a44e084028597 0xb2a20dcab50a0a 0x106c3b28237031a) (w 0xf4424989490a3a 0x163c04a88110c2a 0x4dc4cc42cb8816 0xe04254440b8a0a)))) (q (q (q (w 0x1cf416587668837 0x2062165c6ff0e9a 0x154a259c0d10746 0x941e347998a56) (w 0xa2a3dec2fb05c6 0x1b02165c2cb0b36 0x257a1f5c59d07d6 0x1fbc50547bf81d6)) (q (w 0x1262400c59d0d82 0x1f441744825939a 0x12c23e8ca2d05ce 0xc44f84827880a) (w 0x93c3e083d706a2 0xd4614f82610ab6 0x20ce2f7847d126d 0x1f6241fc9a503bd))) (q (q (w 0x15d426d866d0cf6 0x73c2cb85d10b12 0x21561428766909f 0x21d60e785971379) (w 0x268243cc5a50bdd 0x249c26d48d985aa 0x175401189c291d3 0x65406d820b02aa)) (q (w 0x163c3dd492788a2 0x215642a82ca8f77 0x98447082d314a5 0x156c2ab839b0f4e) (w 0x11bc26e88dd0652 0x1ae43e486c30c0e 0x6342ce86c10fde 0x1d3c49bc76d1263))))) (q (q (q (q (w 0x116c192474f812a 0x272c38e493f8892 0x2adc4b9c42108be 0xaa436087ef1363) (w 0x2ada4dec5970b3a 0x20062cb87531002 0x60c5458a0f05cd 0x98412589b11383)) (q (w 0x193c30f86070fde 0x16744de86c30d82 0x1d3c0e785971002 0x89c4954801839e) (w 0x1962495c2eb023a 0x2704495818d0312 0x984132824b034e 0x1b0c327861f0c0e))) (q (q (w 0x19660e785970b3a 0x210454c80e312bd 0x11bc34c849906e2 0x73c32c8753031a) (w 0x187c480415782ae 0x19662ce86590d86 0x1d4c394818d0f7d 0x200414f81570cb2)) (q (w 0x176a0abc1cf0e9e 0x29a4071811705be 0x19b428e87d90442 0x17442c485a509b6) (w 0x187c0e7859712e6 0x1fbc35c87c90d86 0x73c3a782a90d82 0x1a0442742df8b3a)))) (q (q (q (w 0x1cc422f85890cda 0x2704495818d0e3a 0x994125855b034e 0x1d3c2cb82df04c2) (w 0x1eb4303864f039e 0x1b0c30f89010d72 0x16c53542df8b3a 0x21cc11d867b03be)) (q (w 0x62438e87310de2 0x69c4e0892b031a 0xa7c13082650496 0x187c303890105be) (w 0x165c2ce86c30c9e 0xc0c29042df839e 0x1624427866d01c6 0x11bc34c89cb0842))) (q (q (w 0x14860c687bf0e52 0x6c4119c2331459 0x193c3d682eb05ce 0xdcc2ce86c30d72) (w 0x1a644e584990652 0xa7c0c684cf08de 0xb7c3a987570a42 0x25449b415782ae)) (q (w 0xb7e0e789308363 0x136a1b9ca171255 0x15c42d28a691172 0x165c54c850d0baa) (w 0x12452786f08a43 0x45c08c80db0312 0x1c7429080e314d6 0x1fbc35c87c912e6)))))))) (q (q (q (q (q (q (q (w 0x1cc40e781b10d82 0x1b0c30f890105be 0x267c4e041b18b3a 0x181c0d882df8552) (w 0x1674361864f0c3e 0x3ba0d8c597039e 0x1c743788873048e 0x24ac0c681890e62)) (q (w 0x6c414f8265034e 0x187c303890105be 0x165c2ce86c30c9e 0xe6c2e040ef839e) (w 0x1ae43e484dd0aae 0x11bc34c83290b3a 0x14d40778753031a 0xb8a077c1cf099e))) (q (q (w 0x17b20d8c4b50372 0x21540ab859b01de 0x133424840ef8596 0x1764166851d00c6) (w 0x11bc26e85570f4e 0x55e3e487ad0b2e 0x3bc2c389371025 0xb2c0e78855012a)) (q (w 0x29e42d8832481df 0x11640ca88210ba2 0x114455b44918e32 0x1c62248c5970922) (w 0x1f6226ec45108b2 0x19b411082dd0922 0x16242d98a6909b6 0x13740e785970ba2)))) (q (q (q (w 0x5ac2b889568923 0x80c10281510baa 0xba411381df0392 0x9ec54682cd124e) (w 0x5ae0ca81cf0b2e 0x19b40d38367107d 0x92c2bc84cd04c6 0x5ac2ff41c9839e)) (q (w 0x72426e875b151a 0x10f4199416b8092 0x54008853b0a72 0x17ec2ed89f308ee) (w 0x8b42ac88350cca 0x69c39b82630fa2 0xba411381df02d6 0x17940e4827b059a))) (q (q (w 0xa7c15382a10922 0x39c076804906e6 0x16e408b811d01c6 0x1f243608493012a) (w 0x187c16f89010d72 0x167436186070c9e 0x21d20b5c597039e 0x12442c4866d0086)) (q (w 0xcce04a84dd07a2 0xdce192848313c9 0xb345408571135d 0x73c2cb827b0cf6) (w 0x18c2a389e6887b 0x119c18181df095a 0x4643e083d70092 0x257439944918ab6))))) (q (q (q (q (w 0xb944368221035e 0x10f4166828d05ba 0x124407180ed04f6 0x9941258559034e) (w 0x2404199829f04c2 0x165c0e782df09ba 0x15c447441af812a 0x81410185d5012e)) (q (w 0x9040e7859703be 0xa3654689ec8483 0x15e40e4803b10e9 0x181c14681c98b2e) (w 0xa361e8859d0d86 0x5440ef81271529 0x6d45278067004a 0x54638c86ed001a))) (q (q (w 0x145c4fa8345011d 0xa742ea812f02ce 0xd6c0ef41678b66 0x59c0f6823b00f6) (w 0x6c449386e3036a 0x40408381cf001a 0x41c26e81cf02a2 0x3c1a882770202)) (q (w 0x40408c8049001a 0x25414680e3020e 0xb7c35c87ad099e 0x165c0e7864f0c3e) (w 0x167436186070392 0x18b44ae415187a2 0x59c277873282cf 0x1b0c30f89010e6e)))) (q (q (q (w 0xfc04741b58b3a 0x29c0a28339021e 0x16cc14e820b0a2e 0x9ec12081ed11fa) (w 0x28d201fc597039e 0xfc0f381458476 0x165c0e7827b0efe 0x26ac53e895c807f)) (q (w 0xb0c0a288728417 0x464024820b007e 0x6d413d80e30efe 0x7240a887110dca) (w 0x5e40c481af0bca 0x1f243d683d102d6 0xb7c26e89010d72 0x1b0c303864f0c3e))) (q (q (w 0x2542cb81cf0b3a 0x3bc16588550e9a 0x269c2858372807f 0x5160ca8a970bca) (w 0x5143ec8abf0cf5 0x240416f872d0e32 0x1b0c327861f0c0e 0x136c336859d06ce)) (q (w 0x158c2b385871026 0x2541e880ef007e 0x73c2cb88550b36 0x8cc175403f8596) (w 0x78452b40ef85ce 0x17ec077c7d101de 0xfe01f86fe82a3 0x9820b5c1cf02ad)))))) (q (q (q (q (q (w 0x5ac35c41af849a 0x29d437741b58b3a 0x78642d87f88393 0xa9c13281f105d5) (w 0x161c22f8a908417 0xd744fa83908467 0x29844e8423b866a 0x16c426d8529064a)) (q (w 0x9062b485710b66 0x22dc192836109c5 0x12b416183350476 0x15cc2d883cd13ae) (w 0x275c1bb82bd0ae2 0x65422884ad0b0e 0x8ee38b872b0b2e 0x1c5c39586250ba1))) (q (q (w 0x12dc11d81cf0482 0x161c05d80ad07a2 0xa36228847d08ce 0x255a165c6b50245) (w 0x12d44d588750086 0x136c1b3832485bb 0xf3445b82f509be 0x15a42b985b30b62)) (q (w 0x194a16fc4b50b0e 0xcce38f87330b2e 0x1c5c395819505b9 0x79438b423b8476) (w 0x1144146823b0666 0xfc05d80ad07a2 0x79623e84670b0e 0x20641e3868f079d)))) (q (q (q (w 0xf44203845f0b0e 0x154c0838934851b 0xb0c11e852b1532 0x161c55b81cb14ce) (w 0x72e22f81cf0b2e 0x88c42783bb11b5 0x2574091816714d6 0x117c0e5828d0362)) (q (w 0x11f40f2871d0e62 0x2ec05683d108ce 0x27e20b3c587007e 0x15c42ba85a511fe) (w 0x27dc12a89f88363 0xc7c19f82c50a62 0x173433982090d6a 0x7962c381b10ba2))) (q (q (w 0xb6c2ee85a5135d 0x1eb43e481e5059a 0x1f4c2ce87110d72 0x7962c38725039e) (w 0x1eb43e488eb0361 0x15ec13d41b18b4a 0xcfc1a283cd02ca 0xb0c0d882d90b9a)) (q (w 0x120c4eb86b9064a 0x127c2ce85970912 0x8ec3b3872b117e 0x7642c380bb07a2) (w 0x8ee056869308a2 0x79411d87d30ecd 0x114405d80ad096e 0x1c7c3e9823a83cb))))) (q (q (q (q (w 0x174211dc0bb0f26 0x1b3c2c382cb05be 0x1fea146c451096a 0x26ac4ae83030a3a) (w 0xb7e22882de8597 0xc940ef83a10981 0x21d41b382190076 0x165c4d5895d0246)) (q (w 0x118415e88b7096a 0xa3416f85d10b9a 0x79411d84b50d9e 0x161c01f80ad07a2) (w 0x7841ec412388a2 0x143454c80e303c3 0x1eb43e481b10b9a 0x16743e986b90e22))) (q (q (w 0x72c39541e58e4a 0xc0c313421987a2 0x1f2440583d90a3a 0x260a11dc0eb0f5a) (w 0xaf410c823b0c8e 0x9042e8829f0586 0x73c0f284510b0e 0xfc05d84510246)) (q (w 0xe4c43241238b0e 0x19cc19f83cd13ee 0xb2c2c3845f0b9a 0x1eb43e481b10396) (w 0x16743e986b90e62 0x1e2c38e8597039e 0x2ec05683d10246 0xc92091c167007e)))) (q (q (q (w 0x74c533416785ea 0x45402581508397 0xa2a025c0b1017e 0x10144be41158246) (w 0x8c40b2867a8247 0x21cc41383390676 0x6c4192846113ae 0x48c23384890906)) (q (w 0x1f4c396819507a2 0x48e0e780950eea 0xf440918a790289 0x1dd43e9872d032a) (w 0x137435c828b012a 0x1dd43b687190b3a 0x2ec0568095022a 0x6d43b34115807e))) (q (q (w 0x54208ac28b022a 0x2c405f80ed0226 0x51605d87168247 0x6541e882dd13d9) (w 0x7820a2c467028a 0xf620a8c1cf0226 0x48c2fd811b0062 0x1eb430f80b1017e)) (q (w 0x1ae4361864f01de 0x1f240a887650b3a 0x5142ce86b90f5a 0x3bc3e9872a81df) (w 0x1d9c01f81150bda 0x51644a876681df 0x2543ad40ef81de 0x59627a873e82a3))))))) (q (q (q (q (q (q (w 0x1d7a0d8c2c31531 0x3be08a80ef0bca 0x136c439853f0ba9 0x7862b9857714ee) (w 0x117c0f084071031 0x73c35c859d0e4a 0x124c1e8859702d6 0x17b405d80ad0b0e)) (q (w 0x6d43ba416b8926 0x3bc145809502d6 0x3be3a6803f022a 0x56a08ac57b0cf5) (w 0xe6c337415b81da 0x22a41ea87f906a6 0x3ba0b5c46f07b2 0x25430a41cf850a))) (q (q (w 0x786077858f0b36 0x118a0f2c3fb0ebd 0x11bc3fc851d1292 0x231210cc7c90f5a) (w 0x1c5c395845f10e2 0x2ec0ab8aa103a6 0x1cf4075846f0f92 0x12c39e42198432)) (q (w 0x191c0c6811b0eca 0x2032025c2190c2e 0x1bcc0c98a6303ce 0x48c2c787230e6e) (w 0x125c24c842106f2 0x12c07180eb0226 0xf4410c86470d2a 0x11bc24980bb015a)))) (q (q (q (w 0x7840e780ef007e 0x74c11987168097 0x2ec3e481571542 0x8fc2a9412388de) (w 0x1c5c3e38a670a56 0x46c21083710e7a 0x11bc05d84970932 0x2adc0e581b082af)) (q (w 0x38c07587170e56 0x63424b81570842 0x178409186170d2a 0x15fc0f0846f0096) (w 0xfc05d80ef0b1e 0x1e9201fc151039e 0x12e17582e7059e 0x23a01fc03f0e99))) (q (q (w 0x23e1808023003e 0x3ae23b839b07a9 0x298a01fc03f0dfd 0x1e8c3dc40ef8326) (w 0x1b9a091c023003e 0x1cc20a8c2370472 0x55e07180f91066 0x22a0d8c2db14d1)) (q (w 0x9ec2e885cd04aa 0xa0c44a408b94d2 0x201a0e7c767007e 0x2a6a0f0c2d502f6) (w 0x114425889c50c8a 0x1c9a10cc5e507fa 0x20aa119c7130d42 0xa7c15485d110f2))))) (q (q (q (q (w 0x271c2e387ec8473 0x1b0c32782330472 0x5e42ce86b90f92 0x8640d18199033e) (w 0x11442c3803f0506 0x1e4a119c1cf0bca 0xa0c53d874b1432 0x207c2f788350b4a)) (q (w 0xb9c32386490f92 0x1c9416a847d0552 0x5e422882330e72 0x73c10c819f0332) (w 0x4540f64233807e 0x1be011806f079a 0x1bc00681d50a41 0x1a6c0aa814f024e))) (q (q (w 0xa7c154871d01ae 0x2543f1406f8b0e 0x7a403a4115807e 0x3409a834100aa) (w 0x53c1e3811f0742 0x11b4259801b02aa 0xaa4037871d01ae 0x15cc321401b853e)) (q (w 0x4dc0d385d504ca 0x6c55685051282 0x29942a7401b8b0e 0x2ab425a850503f6) (w 0x112422d83250a52 0x161c14181150036 0x55c2cb86c30c0e 0x167435c87ad0f92)))) (q (q (q (w 0xd4c293401b807e 0x177c3d383d311ae 0x20ac16a847d11a6 0x1eb415482a1054e) (w 0x5e42ce86b90f92 0x8d4141874280ab 0x271c39881970de2 0x6c0bc80550fda)) (q (w 0x193c29a803f099e 0x8cc3c5859d0d86 0x8d440e401b839e 0x1ca40d186e903c2) (w 0x8640cf87150332 0x6c3a98759007e 0x1eec3af401b839e 0xa0c0b2401b8036))) (q (q (w 0x6c04a87730eea 0x11542614055807e 0x161425a840b1282 0x1cfc27985d70ede) (w 0x16e402a85350506 0x6c3ba876d007e 0x16144a04055812a 0x6c3e2805480df)) (q (w 0x6e01f8111012a 0x207c3d687c104c1 0x15608b86190c2e 0x15203ac505026d) (w 0xf0c26540558176 0x14340fe8550822b 0x53e2ad884c826b 0x2ec0abc8c90239)))))) (q (q (q (q (w 0xefc33c41658552 0x29cc2d88166832f 0x16c449941cf9266 0x250c29483bf02ce) (w 0x161c55a85051292 0xf340568a5083c3 0x26440f642198b0e 0x15c42d989bf14c2)) (q (w 0x3820e7c1cf0a0a 0x6b40b242338142 0x15c44bf41658306 0x1414499880f1352) (w 0x8ee15f84e08473 0x9060f3823f00ed 0x2892114c22905d1 0x24b205cc18b0172))) (q (q (w 0x62e3378815055a 0x126419480f1139a 0x1b0c360864f0fde 0x11bc3e488dd0f5a) (w 0x8a61698228851b 0x1de049820700ed 0x176215ec28f02d9 0x240c2d281ed11de)) (q (w 0x89c2a842cb9106 0xb7624c87ed06e2 0x1b9437080f902e9 0xb7e1b1835f0706) (w 0x1b9437080f904f5 0xb142268217047e 0x63c16f81350aa2 0x147416e8179031a)))) (q (q (q (w 0x177401985d9059a 0x1fbc10c816708de 0x1ae436086070f92 0x8c412c859d0d86) (w 0x16942b985690a0a 0xa7c49985b10b66 0x9b41e64135901e 0x274a10bc58711aa)) (q (w 0x85c0b3852d12b2 0x141439d82178476 0x16c42b985710ad2 0x86609a880f1266) (w 0x161c03a84ed0ea9 0x85c10c8135101e 0x15a42b885730b62 0x4d62828933101e))) (q (q (w 0xb142f980f90579 0xb2c12c8077048a 0x1bdc37a807d0482 0x61c0c7893f0e22) (w 0x125424b837102f2 0x1fbc238846f1396 0x167435c86c10f92 0x117c21085050b72)) (w 0x10bc13508b6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3172975101312455720964),(13,1139537711398125655),(16,98967322140813),(25,53330340913183),(29,1108012517093875847),(30,117661570228361),(31,1139537711398584407),(35,59847953106111429574983815),(37,1819630175344992288),(40,10330361346455935025169),(41,1475820599486753849348),(42,232759023736076107085114449942),(44,65287897906426778783719557),(47,1121523314164293729),(48,92369178460297),(49,130857387475110),(55,1139540463600836772),(56,4462669916623847844076646281920645),(58,626471413245770012427306827944),(59,515044718533180521813973803150),(60,3763586205431351590988),(63,67103020661321796974485639),(65,213856219611140),(69,42540427923887283726365847542163538070),(71,68916446482411162749247630),(74,16979255381),(76,9261351019521152245926),(79,12544200348019135275027),(82,13023856208741721776148),(84,117661972979867),(89,1842018978516606982),(90,277325772619590373231051546670),(92,8296198803635194060135481552855057),(94,810733700538114069),(98,1121515609998917656),(110,9335025395928627847325),(111,1711436584387518493),(117,188022595969046),(119,76472675441731484377055377),(120,1585320401255530525),(121,67103500276667713489936531),(122,10268893316),(123,6641539518845151330325),(125,9076811512392851906713),(126,127008761233574),(129,118208171532420),(138,40546241087151246373718810008516706468),(144,139096274690133),(145,36558191984228425040572666752892289157),(146,15302197369),(149,9224371956933029240979),(153,1711436585126035509),(154,42540427911503349861792066125106520151),(155,73753182900152591254454440),(156,210560637960224),(158,1866192158128120523177374324523020),(162,16644964520),(167,1540284404713701427),(168,92368641335345),(171,18135842811238431282331656),(172,3449113),(173,10330568516987066195975),(174,9335174030110769184956),(178,3726481016211514793992),(179,1031444175731146949),(180,68727597809726),(181,520008286831365794236531905751313534885910),(183,16108011641),(184,5192901046120487420537419228151976),(197,53171391684125934600489791185282637849),(203,75264340165662031348441301),(215,1387141674538803220),(216,1130499724878798998),(218,1040424430776098903),(221,4464548962836026695700),(223,11363577184513824161817),(226,9335174030111373131952),(227,945889562248446120847043346463),(228,616568497357503289397765062822),(229,633901773675301928532467572893),(231,633901773933556344464890044585),(235,131404995559591),(237,79172421296209),(238,208915598639164),(240,633901773859769369270167445601),(242,136903762026592),(253,73753182891143742128267432),(255,77380587606819239265419357),(261,11807303344999421444116),(262,1720442135448633391),(267,42540427911503349603334961269807177781),(269,37782695435645196773670965),(271,87421309042820),(276,175925014896672),(281,6641530511650326749316),(284,633901773859782885566607753384),(285,9445872508950931742894),(288,596749970605233053198149886094),(297,7748447747163028619411),(302,1866130252360779871084523250941964),(308,15436906617),(326,8377568606951263071215863761969177),(329,66497856775238581711151237),(330,210014103625815),(332,9076897086833086128283),(333,14966907031),(337,175930249535520),(344,562996688168656916),(345,9335151509363181977757),(347,138551150149807),(348,1823973793681547270),(351,9445872508950931742893),(356,138551150149788),(360,175925014814737),(363,210013029621791),(364,12819202207),(369,1031448573777313925),(375,841829755485587614731245502468),(377,1319609671501783044),(388,31133160660864922755940356),(391,74357129229057803783684231),(398,224306412503116),(403,14021056788617746849869),(404,1585320401457225760),(405,33853944789827131569438764),(414,121510263562372),(426,8377581055865370199753447348756550),(428,224854020571180),(434,9445746396615621009568),(439,1121519467081941204),(442,2629913),(459,1531274456948449348),(475,9187491976835109216406),(476,12544240884268098854917),(483,990910679573102740),(485,9002984002601856114836),(493,9187451443338951557268),(496,1135011022027194523),(498,999917878962077846),(501,544988887400505376),(518,77380439947315850935247001),(519,208915598770236),(524,554661822473859659052858130574),(525,68010268698602297288294545),(529,12618072902607129206866),(543,115463779462994131352461348),(583,10330415389651463372805),(599,77380144799408473029337248),(601,1139529467276009619),(606,1384472),(611,129757741613220),(614,130857387319462),(617,5071206587893929989214439466221718),(618,77380440041887594685456518),(624,9445872497403442348204),(636,1711436585461653564),(639,37783433323428041827393568),(650,7748348669620493910163),(653,77380550699847784177729740),(659,33854018585804027250196524),(667,9076811516241478590614),(678,1153054011597119655),(686,1878068121400131634),(693,9335183040059608457388),(694,176478999003198),(695,4612194981814290841648),(708,1153060608063275196),(725,1711436585125765173),(726,16108011561),(727,139103052759068),(733,1711436585126027349),(738,74357940935341590908985522),(745,1153060608667254972),(747,8744711522236567945300),(760,115456917283210310982418476),(762,117661570228391),(763,62870636653085369849487502),(764,33853944789819433645621292),(765,222652312633348),(766,9224471042172615540923),(768,15385147558008749203476),(769,4612100396326377136148),(770,29319919505397767626555414),(771,3547445),(772,72845455256526777146785932),(773,7822122094977765023765),(774,3547409),(776,3350805),(777,1445688469291827220),(781,117108659953811),(782,3514649),(783,3547417),(784,954848886466486293),(789,3252517),(791,213861052039244),(792,544750442628953971534915158044),(793,216060075294796),(794,222105241501740),(795,210013231210558),(797,9224480056518695862439),(798,9261373529272213880982),(800,125350030385157),(802,9445872508950864920789),(807,3547457),(808,3763541157889266212870),(810,3689754181594427990020),(811,684626311486185496),(813,3318087),(815,3318097),(816,222657145061452),(817,963862685744357416),(818,3318109),(819,15301812265),(820,762589200042650530362150666244),(821,762589200042650530363560067078),(823,4132476041012858945552),(826,8191129075834550403214),(827,68727597662268),(828,1121526064957112516),(829,1040429382202810518),(830,218254266122244),(834,1441184868859117585),(835,3468379716618840866835),(837,29017651170518961356374044),(838,563016479982395452),(844,2891897),(846,66524480274463),(848,66524010504221),(851,66499000599473590939918484),(852,15301812337),(854,626466879220458553219195666564),(855,2287666510258040504352),(857,3023169),(858,103915929854108),(859,9445872506201682968733),(862,3121529),(863,563017029335293981),(866,544953148775759880),(867,15384967400829514850324),(869,9224480056518695886995),(870,10330320812410021150725),(871,9445872502354264948909),(874,11363685274753373192237),(875,1139531116677685405),(887,1121523316177813670),(890,8154420226473410658320),(894,810733705034899477),(912,12617996332616565071879),(931,26296092093637178211598355),(932,7748752015258965038000574357143584),(972,9445818460257039810735),(975,12618036870511105556559),(976,210015110283326),(980,1819630175345016864),(981,11363577188362718978073),(982,3383639),(983,3416445),(984,37783433305411993916112928),(985,9076811514592278274246),(986,10330559504839942021139),(987,837758051981418645),(990,8449626720235536687237),(993,959353042293014660),(994,136903425425432),(996,3383679),(997,3137917),(998,563000536795152415),(999,119305065365528),(1001,66526292205593),(1002,209460992016416),(1003,33854018585810625662386222),(1004,131957435981998),(1005,4612181467719021535264),(1006,1139547611097399511),(1007,1153058410315129045),(1008,176479804309566),(1009,119307280056404),(1010,3449141),(1011,119307280056406),(1012,3416405),(1013,11363464594523139973161),(1014,66524480405536),(1015,3514721),(1016,3579091739246187642912),(1017,130857387729071),(1018,210015110414430),(1019,3449173),(1022,77379554463061318959366301),(1023,210015110414398),(1025,3137857),(1026,3407993),(1027,66524614623264),(1028,562997785398607903),(1031,9445872508951536042172),(1032,139104663568468),(1033,139104663273524),(1034,3320765255823988736044),(1035,77379554476576516559077533),(1037,121510330744989),(1039,3416373),(1041,1535760461839237140),(1042,945892588104166464654378917920),(1044,3514709),(1045,725163659088871452),(1046,29319919527918514005606420),(1047,544983389372448788),(1048,68010047053911997807755400),(1051,1139534415481462938),(1052,1080990369707753513),(1053,1531270607113969684),(1054,15717068780757343856017412),(1057,127007486173270),(1058,563000535117430816),(1059,3121461),(1060,563017031751532604),(1061,4612122896731656716317),(1062,1540284404713799750),(1064,1387154318989631508),(1065,86871619936289),(1067,3449175),(1068,1724930340168548374),(1069,127004733988935),(1070,208915598639163),(1071,76171329727819428086251716),(1072,139100905971886),(1073,945896811228035281817214500927),(1075,1878069772278267964),(1076,76171182104325592368906373),(1077,16107118633),(1079,4612235510914549547037),(1081,139100905914525),(1082,1040455773099204742),(1083,3514711),(1085,15436029993),(1086,208915598770268),(1087,76473634987712128990462130),(1088,12544222866021097578525),(1089,9445872513900143747260),(1090,3579091739246321958944),(1091,1153058409308528856),(1092,563017030140674077),(1093,2287666510258040471572),(1094,1031448573777092741),(1095,75566055071195379098968221),(1096,140754200223957),(1097,4612235516959716245536),(1098,16107503737),(1099,4612235516959112167456),(1100,67101729389236637372956817),(1101,14020088513050473570349),(1102,74357940935336641697374386),(1103,563000536660877332),(1104,563003285439946777),(1105,75868175800576053846638739),(1106,67101803230256677629698198),(1107,2039860),(1109,117658348167263),(1110,74357940935341591244529842),(1111,73753182891143742128226472),(1112,549486988798189593),(1113,562997787881627670),(1114,15385147574503101579341),(1115,1040433780048076967),(1117,1080961229026295973),(1118,217707194990636),(1119,15503515688),(1120,217709342736460),(1121,16106954793),(1122,16107995177),(1123,15385147560759206117436),(1125,1139536614974136484),(1126,1139534415213011092),(1127,1108016365720871110),(1128,210015110225951),(1131,210013029539887),(1132,3468258130974243807252),(1135,9003002018100078477460),(1136,14094897806459651350560),(1137,132506655146159),(1138,108312969494662),(1139,227055459876915),(1142,9076766462650535428255),(1144,15302303785),(1145,12545173132139743846429),(1146,549490835746947104),(1147,115455884166449796097622060),(1148,2287666498711490576404),(1149,279245718563225617),(1153,9445872508951535780027),(1154,1139547611097391317),(1155,1585320401323024416),(1156,15436906537),(1157,131406002446470),(1158,4612122919274463854624),(1159,4612122918172804513823),(1160,73752518749803148616515732),(1161,9076883578782781587542),(1162,1121517267924459668),(1163,12987070831177568526368),(1164,1080990361252044841),(1165,60479649480735),(1166,29319919527918515347783700),(1167,8523395679932774531204),(1168,72845455265533977341075596),(1169,53198639737299335484866695),(1170,495447639278747679),(1172,56494461720635688689786308427396980797),(1174,1441184869127495697),(1175,1711436586065690677),(1177,9445872513900143747292),(1180,609136020532996765652402487430),(1181,9003096601389706944685),(1182,1121527164602957921),(1183,139103053717710),(1185,1121526065091354820),(1186,9076770979996407218326),(1187,1121523316177813639),(1189,9445872506202488479932),(1190,972895731307823239),(1191,75566940623003906559590578),(1192,9224493560170953719986),(1193,9003002018649834406021),(1194,9187469459386929922181),(1197,67103094659984316997820566),(1199,544953148775776276),(1200,544983389372465174),(1201,8523368657784919343254),(1202,1067452079008948356),(1203,9335178530960543547549),(1204,9335065929974743187604),(1205,9076770979996205965462),(1206,1121518367436087446),(1207,1153058410180960472),(1208,18135842811238431282348052),(1210,9076798002144061571207),(1211,1121518367436087431),(1212,1121530463808921815),(1213,1139543212245663908),(1216,1139543212782297220),(1217,175925887229977),(1218,9003002018649833898131),(1219,1099005318040944804),(1220,1139547611433017560),(1221,9187469458837173674137),(1222,1099008066954502340),(1223,129757741613093),(1225,1441205211233746973),(1226,74357424408491479600349390),(1227,9076798003793396162710),(1228,9335137994716412084412),(1229,968378385436033174),(1230,1139534415213011140),(1232,3468267142023198539796),(1233,11806479210458009477145),(1234,131957436039345),(1238,1842018980395655174),(1241,169882935812127),(1242,1139536614974202029),(1243,131957435777167),(1244,9003042556543971393685),(1245,1720443784515035223),(1251,175925887238175),(1252,1108016365720846471),(1254,945892588104166460805685567520),(1255,116561924366501),(1256,1139543211977056432),(1257,15436415097),(1258,83572547723273),(1260,11363649242107861958661),(1261,9445872508950126370961),(1262,42540427933790804630471768255534235668),(1263,1860055373164896318),(1264,121510263562405),(1265,5071206585475893846513996392792251),(1268,12617996332616565071891),(1269,689131017068421252),(1270,16107995257),(1271,77380144799411770892746909),(1272,3763487110841554223108),(1273,3505273228957730586668),(1277,116561924366485),(1278,86321931657350),(1279,9445818464107209957521),(1280,191870819483724),(1281,307037240588872628475169177628),(1282,9187491977934352736390),(1283,1139534415213011077),(1284,175925081923609),(1288,1441205211233648665),(1289,30225285519868054475153412),(1290,126457663250599),(1292,11363649245956354228265),(1293,126457663250575),(1294,1387177408666705956),(1295,1720442134777831503),(1296,8302003224201131188381),(1297,2140043011473245519876),(1298,1842020078028251140),(1299,117661570228375),(1300,1720443784716410974),(1301,887275652884635668),(1302,27112497196),(1303,15385147574503235821645),(1304,33551012273072582468943916),(1305,1585388571379499040),(1307,10330568516986596392967),(1309,14094852772111974023247),(1310,1711436586065633325),(1312,3689691127350883926025),(1313,11363649242107258052628),(1314,113944837590415298802163733),(1315,1108012517094375559),(1316,138550612819992),(1322,1387176309222187044),(1323,222105442885678),(1324,8264952076524132671509),(1325,114859316620739711664037924),(1326,8412399899736201928725),(1328,132503634845865),(1331,77380587606848379209236637),(1332,138001461330070),(1333,10671546500),(1334,122115602805093649393524789),(1335,76473450434700800018735264),(1336,1720550987703746607),(1339,9076883578784056729766),(1341,9335178533710396661980),(1343,73752924623208215871783044),(1345,623995533130296754883110994052),(1346,762659319474213650280250245124),(1347,126033652911562739270451205),(1348,8892344070006422151300),(1350,72544072604061986840633494),(1351,77380144799410672119685280),(1353,66499000473372251483439244),(1355,139103322218702),(1356,8892371069611067826326),(1357,1085491219885859022),(1358,85772108308513),(1359,11363464594521126412293),(1361,117661570228367),(1362,75264487784653366614147207),(1363,1950091627557322772),(1364,12544240880419606929428),(1365,77379554490089513994674333),(1368,9076879075184429351078),(1369,77379554490089513927573649),(1370,9335174031760842088664),(1373,2039832),(1374,9445872508952139767981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2617527,get4 s2617527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2617527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2041c1823f00ed 0x24fc38886f510c2 0x6040c3818f0e2a 0x10842dc83eb02f2) (w 0x7b203bc45b08be 0xe0c03e81bd0482 0x24fc38886f5022a 0x6040c3818f0e2a)) (q (w 0x15c42ba83eb02f2 0x85c03b88831206 0x4d4210845f08b6 0x49428285870b72) (w 0xdf203bc8950ebe 0xca451689cd0cbe 0x1f243f782e70932 0x8bc11a864f0f5a))) (q (q (w 0x1fb436186b90d82 0x2842040c46f0b3a 0x198c14682d311ae 0x1b0c32783d10a6a) (w 0x4560c386b90f92 0x19ba09aca010881 0x273418e816b0172 0x61407883290932)) (q (w 0x13c36640b988de 0x85e027848e82d7 0x8663e487ad1049 0x167436087ef0d72) (w 0x61c15480808463 0x1f240ac80b88103 0x62c323864b0f5a 0x8d440382cf05a6)))) (q (q (q (w 0x11bc07884990cde 0x213205cc699031a 0x23841a586db10ae 0x8c2078c46f0932) (w 0x8bc175418b88de 0x1a641944231855a 0x1942120c46f030e 0x9161e983d5006e)) (q (w 0x125a136c09d0ab9 0x259a146c469084e 0x37616080dd0ae6 0x1c5c040827f0e99) (w 0x17c2040c73d0a6a 0x259c0f787c90b4a 0x167403a88af0d72 0x14d42c3818b04fe))) (q (q (w 0x274c25a84cf0a0a 0xc92156c1250102 0x153c16083830566 0x79c11f852b115e) (w 0x63c39586eb01de 0x130c17a82ad0302 0x117c06b89d3096a 0x4942c385050102)) (q (w 0x4542ce4081912a 0x3be04086fb0e26 0x1c5c120818b0171 0x2040778a9d0dfe) (w 0x37401f40b98a6a 0x166c1e889d3080e 0x49424985050172 0x1dc2cd85ed0102))))) (q (q (q (q (w 0x130a03bc46f0926 0xe34040c339066a 0xa54268884c8173 0x108c14a40dd8736) (w 0x8f43cc40ef8736 0xa0c03b41158476 0x7c428e843e847f 0xdc41138a2d0a9e)) (q (w 0xca43f682e70cc2 0xaa4146818b0932 0x1b0c303864f030e 0x1ae43e486c10fde) (w 0x1d8a120c46f0b3a 0x12641948a0301de 0x3be237818b092e 0x904077818d0dfd))) (q (q (w 0x8fc3d687c90fde 0x1d342ce86b90d82 0x9a428280950b72 0x1dc0da807704fa) (w 0x28e05180e081df 0x3b40d980830c51 0x45c1058265049e 0x193c15480bb04c2)) (q (w 0x167436186070c3e 0x20c54f811c8107 0x181c30f82a90176 0x5ba041c59d0d86) (w 0x6d403b40ef81de 0x41c13d407781de 0x62e05f85fa81df 0x20a0d9c39d13d1)))) (q (q (q (w 0x73c53d40838306 0x5bc3af85e508a2 0x6d613489d300ee 0x73e26c85f509b5) (w 0x6e03b801b0369 0x3ba03bc0770ebd 0x7ac11d40ef83aa 0xf413381de83d7)) (q (w 0x2984295837f00c6 0x161c2e8823b022a 0x114415f81eb116e 0x29dc270403d8bca) (w 0x22dc01e85690ae2 0x179422882bf03d6 0x1dc0da83d10036 0x225201ec12513da))) (q (q (w 0x153404c41159332 0x179425a8a7b0a0a 0xf40da8861112a 0x45403b801b08a2) (w 0xf601e807708a2 0x6e01e827d0035 0xf8a01ec2ab1125 0x262203bc39f07de)) (q (w 0x14a4467409987ea 0x6d62b283e2822b 0xf20f5c02f0009 0x246a01ec17d05aa) (w 0x21441d9423b846e 0x7862f081e0847f 0x24ba120c0c3022d 0x110c254428d89ee)))))) (q (q (q (q (q (w 0x122420d42ad8906 0x12244ad84a88567 0xa3c0a18130857b 0xe4215fc15f014e) (w 0xb0619083230c8a 0xc8c1c887dd0eb9 0x1acc29e42c58642 0xb06160875a8597)) (q (w 0x129c3b382c50242 0x48622284ab0336 0x254162c01b0eb5 0x285411281ec85bb) (w 0xc8c4cb83e50b2a 0xe442a485410eba 0x4bc0af816302c2 0x48416e83210646))) (q (q (w 0x82425384ab0336 0x16c422285cd0ba2 0x4bc41b875c825f 0x1d72097c12105ba) (w 0x159420f815f07ce 0x48416e812f0abe 0x48622284ab0b62 0x4c41f2800b062d)) (q (w 0xc5a097c28f057e 0x157c4ca415f92ea 0x265a097c12f0ba2 0x20dc097859501fe) (w 0x12ac0cf8121074a 0x1d7422285b10646 0x238c0f64161812a 0x14341f18975062e)))) (q (q (q (w 0x16242e885d30abe 0xe9441b812d0286 0x11142d884ab0646 0x50e04a875c825b) (w 0x48425581a5025a 0x1114253838b02c2 0x89613c84da82c3 0x174c0f485850a2d)) (q (w 0x29c15f81310ba2 0x20dc0978595132e 0xe440d08143074a 0x16c4190832302c2) (w 0x48422284ab094e 0x145c1c581a48287 0x17442e981e90b0a 0x265c05382bf0262))) (q (q (w 0xc84191812f0b2a 0x111425384ab0b62 0x4be41b83a50242 0x4bc0d0812d0721) (w 0x129c25583210646 0x68c160412d888a 0x12ac253812d025f 0x12aa096c143088a)) (q (w 0x50c22284a7025e 0x107c15d87b6825f 0x6c1d089690ea2 0x1daa098c4450b62) (w 0x4c439687010fa6 0x4bc2d888130ba2 0x4b422284ab0242 0x28c20f412d8286))))) (q (q (q (q (w 0x161c1d0896912a6 0x68409682590eb6 0x129c2d8812f0582 0x28e0a184450956) (w 0x25a420f828f0f6d 0x4b622285b10742 0x4b43ba85930b45 0x16c405188110ba2)) (q (w 0x50c09084450956 0x4860be869c8147 0x22ba096c04504f5 0xc92097c4c50406) (w 0x1204051413186ba 0x50e2af81b48147 0x320b0c5690c79 0x43608681a3820a))) (q (q (w 0x6963fa885b07a5 0x45c08e802f05dd 0x163c46741b58772 0xa3e15a87ea8407) (w 0xafe2b3857b0795 0x8ae115822d0cdd 0xca116c2a90065 0xcc39642c18556)) (q (w 0xb7e11b856e85bb 0x1fd2174c1890d09 0xa3426342ef88ce 0x99413081a70ab2) (w 0x179c4b7428d8556 0x13244b286788603 0x141403743338b02 0xce6198868a80df)))) (q (q (q (w 0xf1a19dc9df0c8d 0x163c0e4435188a6 0xd4e18f85308393 0x12041adc4430955) (w 0x1460c4805086bb 0x17ec1cd84770e41 0x30c05d80b10876 0xc521b1c665017e)) (q (w 0x42c44c436586ca 0x136410e853086e3 0xfc41ed421d89be 0xd461fe835086e7) (w 0x1fe244819900fd 0x20221bbc48112e9 0x63c342417f82fe 0x207c3d78a5a831f))) (q (q (w 0x2c40d6874686f3 0xe46186811486fb 0x265a1cec5070985 0xaac35743b98916) (w 0xa401283728777 0xdac1f14373873e 0xf921e1c59509b2 0x2a3a1e7c36706d6)) (q (w 0x7d43f643db889e 0x12d407e41f983f2 0x3ce0c880f287c7 0x5360a683e102a9) (w 0x129a1f0c481132d 0x261a1f5c37f0bce 0x1ebc14644078b02 0xa3636186bb0c0e))))))) (q (q (q (q (q (q (w 0xf22205c48b02cd 0x35c1a8441b8896 0x1eb43e481c686a3 0xc9c34c849a838f) (w 0x11bc4864327885a 0xc8422b80708847 0x5fe11a817e80e3 0x247a11ac3891241)) (q (w 0x1c07041038206 0x1664085853681c3 0x10fe189894c887b 0xd92054c0a90531) (w 0x12d410184db008a 0x10742db40458b1e 0xe42101c2990afa 0x141c4c643918b2a))) (q (q (w 0xfb2221c1670883 0x21f2222c10b0b32 0x2052224c3b10976 0x14fc2e8444d8f3e) (w 0xb542ef44518baa 0x5c32a445588ea 0x118643185dc802f 0x258a1b8c19306e1)) (q (w 0x35c41844638626 0x25b4050800c88d3 0x112c447446d92ee 0x38600580e088e3) (w 0x237a247c44b1525 0x2452248c58b05f6 0xe7c1f8895508da 0x12560d084a888db)))) (q (q (q (w 0x31c24dc8511101 0x1a5c3f4869f0c0e 0x127e1108530818f 0x67c00480d500e1) (w 0x8c1a082fe80e3 0x28b419886608983 0x176c2de85bf08f6 0x1f2436982950fea)) (q (w 0xa562d386390c0e 0x21ba10cc46f0431 0x1a41a344c7830e 0x3a433e406985ee) (w 0xea42e240e581ca 0x94e13c8252868f 0x74c3f9822104f5 0x242c07e42218b2e))) (q (q (w 0xea61d3800b096a 0x278c1338a7f0991 0x15cc004858d096a 0x136a133c3a70746) (w 0x165c13382750752 0x41418a4267896a 0x136c13d83670753 0x15f414b800b01fa)) (q (w 0x165c25a825104ce 0x9ac4dc44cb8b1a 0xa64265825301a6 0x163425a859704ce) (w 0x9bc06989b884a7 0x7b40de84c50412 0x163412884b503a6 0x142424f40d384a6))))) (q (q (q (q (w 0x9ec0f6826b098a 0x163412880a10442 0x136c07e836704a6 0x99e2cb84b501a6) (w 0x6f4262820904dd 0xea411042098b1a 0xd9c133820903da 0x94c06980fd09b6)) (q (w 0x94425a85970016 0x7b41d5889c8017 0x26e4284832304de 0x1c0e084c5062a) (w 0xcf426140d38b1a 0x2184282856b08a2 0x10c18882210a62 0x165c0ea80fd09b6))) (q (q (w 0x12d44da858d04a2 0x1d7a129c00b001a 0x167435c87c91376 0x11bc0c687da84cf) (w 0x99c3ba878b0e1a 0xc9c40a426784fe 0x1aec15787e90f5e 0xb4c424846b08e6)) (q (w 0x10b43ed859d059e 0x1dac3bc818d02d2 0x169c13387030f02 0xc5407e416984fe) (w 0x21840e987f30a5e 0x1c0e089b904de 0x163412884b504a6 0x167452281ba84a7)))) (q (q (q (w 0x1e0c3c6846f1492 0x5a4129879d0eee 0x146415d81ec82d3 0x26e417c820904de) (w 0x70406984c9098a 0x13643f981d5001a 0x94425a859709b6 0x822069c00b0b1a)) (q (w 0x94425a81bd1372 0x150425341bb8b1a 0xc8417f84c30a7e 0x15f41d584150822) (w 0x9ec2028169052e 0x10c3ec828104fe 0x12d42cb81d501fa 0x1474005858d04a2))) (q (q (w 0x7b4005800d01a6 0x104425341bd8376 0x15042be8325082a 0x146414885290a7e) (w 0xbe41378169080a 0x132426289b90502 0x7b40de827f0382 0x163412884b50b2e)) (q (w 0x6ec12980d30a3a 0x88451380fc82d3 0x12d40b481d30a5e 0x24ea069c0d304a2) (w 0xe7419241698b1a 0xa5c2be83a102ce 0x135c18a804304f6 0x5a40f6858d04a2)))))) (q (q (q (q (q (w 0x165c06984b511c6 0x70400641698a52 0x32104c1d5037b 0x754104825385c6) (w 0x2c0b484df0413 0x5a62cb80d3096a 0x94e00681c104a5 0x2c25a820909b5)) (q (w 0x1f62104c59701a6 0x75407e80430442 0x2c12884b504a6 0x8240b4820901a6) (w 0x12d4005825281a7 0x165c1898a4682d3 0xaec29485188413 0xbe413784c5064a))) (q (q (w 0x12d4006802711ca 0x6f426442538b1a 0x6ec0f688ad04a6 0x165c26f84d903a6) (w 0x5a4005858d04a2 0x6f625a80d30412 0x74c53b85c90a31 0x22b41d281ed0afa)) (q (w 0x26e417c826f064a 0x340e084c9098a 0x163412885970376 0x12d410481690016) (w 0x2e06981bd061a 0x14c2069c3a510fd 0x1caa0b4c5b70646 0x6ee3b4875d11a2)))) (q (q (q (w 0x1d02077c59701dd 0x130a0dec73f012a 0x3820e0c58b02ce 0x15ec15f83c508ba) (w 0xd141a0894284a3 0xd5c20487d684a7 0x17742ed82130a72 0x1f24361864f05ca)) (q (w 0x169c49783310d72 0x1aec3d782ab03ba 0x5ac0ad867c8427 0x26344f0806e84cf) (w 0x162c4a7426b8a0a 0x1e8410a87f484df 0x9fe41183b4842b 0x2ad2093c12702e5))) (q (q (w 0x121c21e41738afe 0xa4e0ce8292852f 0xe7214cc3a506ed 0x166447642bb8b02) (w 0xb961fe8468857f 0x1d2188c3a108e1 0x160411c40758b0a 0xc8618683c28473)) (q (w 0x48a0e4c4b50391 0x8ac05a4027804e 0x4645208960816b 0xecc19686c30c3e) (w 0xe542ce86bb0fd2 0x28ac1464123905e 0xa362ce80c30457 0x263a115c22b0b39))))) (q (q (q (q (w 0xebc099837909ee 0xc9e15587af05da 0x840a6820102a9 0xec400b83b28403) (w 0x16ec4948396802f 0xe5418c84290d1a 0x167435d87af0fd2 0x111c2418aaa8633)) (q (w 0xcf6157892c865b 0x16ec18c84bb072d 0x1aec3d787e90852 0x140451643418b3a) (w 0x1aec3d78213125e 0x1fa422443458b4e 0xdde3f480170f5e 0x289405982f1105d))) (q (q (w 0x1e42ae439781da 0x5141e8887480f3 0x166c0b789ed096a 0x92c0838a8c873b) (w 0x11f423b872b00f2 0x28ec1ce81d1034a 0x1ae451787ad0f92 0x133c2d3859d0d76)) (q (w 0x27b40b78769096e 0xe542cd8095028a 0x516005874c820f 0x51404a822b0ed1) (w 0x118423b831c82df 0x5bc4d6839d8d56 0x1eb43e48a3b028a 0x167435d86b9145e)))) (q (q (q (w 0x41c29a83950b4e 0x2543b4802d099e 0x26b4144874c82df 0x19f2144c125005a) (w 0x20bc32084b904da 0x25841cb86ff0512 0x1d8432888c1063a 0x1f240d28a3b08ee)) (q (w 0x1aec35c8a2f0f5a 0x1da40e885a70b3a 0x254016816f024a 0x2582016c4cf072a) (w 0x2304328867d013a 0x49407684bc82df 0x2241708086834b 0xa4c0aa86eb00ca))) (q (q (w 0x1bfc079800d01aa 0x258401a80310232 0x157414f816f034a 0x190425d84b9081e) (w 0x183430f84cf105e 0x10843b087af0d86 0x1cac1bb84390e2e 0xd04319867106f6)) (q (w 0x14d42d386bb145e 0x1ae43d687c91476 0xe5404a87690b3a 0xc1a280ca8063) (w 0x9f43a640358002 0x49401a80c300cb 0x18bc30786610ec2 0x10e438b81950062)))))))) (q (q (q (q (q (q (q (w 0x119c23e872b06ee 0x1aec51784cf048a 0x28ec29a83410b4e 0x167435c87ad0f92) (w 0xb41ca80950ed2 0x3201ac493020e 0x20f4043c0f3001e 0x26b405989610dfe)) (q (w 0x65401880350ca2 0x119c23e87170e56 0x91418e84210872 0x14d4249834106ee) (w 0x28bc01684cf020e 0x1f2451d85a70d76 0x1da42ce86b90f5a 0x2292018c395012a))) (q (q (w 0x140c07c88e303de 0x20ac395825b081e 0x20bc35187170196 0x184421c846708fa) (w 0x91432a80790c5e 0x28ec517839d002e 0x1f2418c86ff0b4e 0x1ae43f487af0f5a)) (q (w 0xe54249859d0d76 0x12dc26781070a6a 0x40018031096a 0x48c06181448003) (w 0x12dc001800101da 0x8ac0a240018062 0x28ec517831d0166 0x14d41ca83190b4e)))) (q (q (q (w 0x401884b7020e 0x1aec35c87c90f5a 0x21c39540038b3a 0x119c23e816f0e2e) (w 0x91403c84210872 0x169c51d8a2f06ee 0x1eb43e483190dfe 0xc2ce86bb0d72)) (q (w 0x41c29a83950002 0xc425b802d099e 0x1d32000c0950ed2 0x9a44e9827d051a) (w 0xe00080950ed2 0x1bfc000828313a5 0x200c4c140018006 0x17944a5400391a2))) (q (q (w 0xb60688984802f 0xc604a801b0ee1 0xd616a87e1138d 0x1e61a7834d0fe9) (w 0xd6a043c87312cd 0x57c0a140898906 0x32e18a821c8167 0x3460948447083d)) (q (w 0x185c30f869f0431 0xe94245844481e7 0x4662378214820f 0x1ff2091c2f7078d) (w 0x16044bc4125832a 0x2ce2b280b28253 0x8a451e8a3b11ed 0x193c3d787ad0f92))))) (q (q (q (q (w 0x169c34f86970d2a 0x8bc3ea8a3c8287 0x200c08c415f855e 0x1fbc10c416f8452) (w 0x221a0d2c6470c9a 0x1ac30442158bd6 0x16606a80588457 0x125206ac5670ba9)) (q (w 0xda450d425b88a6 0x12640f98a3084db 0x235c31b82d70652 0x1f243f789c708aa) (w 0x1b0c35c86c10c9e 0x60616a8181100e 0xc920f9c3ef06b9 0x1a9a13ec48d0916))) (q (q (w 0x83419542898896 0x1e842ed8357102a 0x91651d8244841b 0x32146c01b0eb9) (w 0x113c091429388c6 0x91623782448247 0x1dba157c0db0f85 0x150c0fd42e189ce)) (q (w 0x34624180d083f7 0x182a0dac9070369 0x99205ec74d017a 0x7de15a840f03ee) (w 0x1df209ac3290269 0x2f44b840318062 0xbd428c40bd84b2 0x12d42c08407098a)))) (q (q (q (w 0x24bc42382648633 0xc660e183188653 0x2a22135c26b0471 0x10c0ba43458052) (w 0xb2e16582ea82eb 0x181c42b814f04bd 0x53e4dd86df0db6 0x7860f0858104d5)) (q (w 0x12a135c2a10f55 0x18c2025c22914ae 0x22ac39684c7077e 0x4140508101014e) (w 0xef445186ca8143 0x28417f83250782 0x239419a85a70582 0x155409b812f0052))) (q (q (w 0x1d34294858f098a 0x24f4005828503f6 0xc92050c581096a 0x22b420140a7868e) (w 0x29c00682fb064a 0x284284850703da 0x238c24985810b1e 0x44425a893d0a52)) (q (w 0x286005874d1142 0x69c0a9814f0e35 0x13dc2628137025e 0x169420e88931112) (w 0xefc1de816704de 0x100c18182cd0782 0x8244a3804304f6 0x16042c780a103aa)))))) (q (q (q (q (q (w 0xaac294851d0926 0x44425a893d050a 0x1684005874d031a 0x1f244dd876a8143) (w 0x24bc2be86c90742 0x7b42d388ad0b6a 0xaec27b8509064a 0x16042c780a11286)) (q (w 0x24f429488e30a3a 0x2c3a688a1096a 0x1c6c0c9872e8143 0x53c160884b011a) (w 0xe3c104803b0082 0x4bc47281a7066a 0xc0c33c84c50aaa 0x9c40f686ef0a12))) (q (q (w 0x284125825704aa 0x1474249858f0b42 0x7ec155852911c6 0x160425a893d050a) (w 0x802020c00b0e9a 0x64c33c84c50782 0x16fc37084f70842 0x1ebc37b818f125e)) (q (w 0x1b7c36c84c70c9e 0xb044dd846f0df2 0x16041ff86fb0b4e 0x3143e2874d0556) (w 0x1da402086fe811b 0xbbc0814041850e 0xde436c89bb0e06 0x28616086f90556)))) (q (q (q (w 0x2b4381829504c9 0xe8447283c90412 0x1c0437b81c10c36 0x284210842d086a) (w 0x1d3415582c10df2 0x131401481a70016 0xd2c19540a1896a 0x1ebc3f785bd0932)) (q (w 0x1b6436e84250862 0x26ec237814f0846 0x105c2db40a78b4e 0x95c1d3895107ce) (w 0x1d74104810d11ca 0x7bc050818d014e 0x22bc0d3802903d2 0x221c29f8679098a))) (q (q (w 0xaac0208285050e 0x163c29a85290ed2 0x2c3a68581096e 0x10625a893d0a3a) (w 0x250a050c2fb0eb5 0x1ef443482fb0686 0x163c365800d096a 0x852053c4b50b02)) (q (w 0x232062c0410926 0x24f428e800b075a 0x124c1b780c5096a 0xa1c387408d818a) (w 0x1b2a046c285011a 0x12d42c0858f02d2 0x2c18c81e903ce 0x414552800c820b))))) (q (q (q (q (w 0x444201831903ce 0x124c0058285011a 0x31402084b5127a 0x41628c88ae811b) (w 0x44624b83790d2d 0x95c11083531505 0xfc4104810d001a 0x12d449e8581011a)) (q (w 0x1dca046c0c50082 0x225a097c79b1142 0x5443b4818d0b4e 0x88c04886ff025e) (w 0xfe41f88531134a 0x2e412980c5127a 0x12d42498581063e 0x744a184f70082))) (q (q (w 0x23417c84070372 0xc7c065800b0e9a 0x1c02084b50b1e 0x26dc49e40b9811a) (w 0xd841c640c5896a 0x4bc0628090825f 0x24624984b5127a 0x1bfc3b488a10141)) (q (w 0x160425a80b910be 0x2c3a6808d0082 0x28cc2e84041850e 0x1ac43f782cb053e) (w 0x2294429408d8a7a 0x76c0468179153a 0x22ec046c09102a2 0x13dc2898021003a)))) (q (q (q (w 0x14742c08943080e 0xa1400586ad127a 0x23200ec4b50082 0x131446584f70492) (w 0x74472801f0046 0x1ab42d08573074e 0xc7c1e7836b07da 0x137c10e81d304f2)) (q (w 0x24f428e85810b1e 0x82400582850082 0x104c045401d896a 0x1caa00fc1770dae) (w 0x7c011c73d0476 0x8a00fc5a107ba 0x34c139801f0772 0x88c4578511064a))) (q (q (w 0x75c3ec849f03ce 0x16042c7801d061a 0x10425a893d0a3a 0xfc3ae800b050a) (w 0xf3a00ec00b0082 0x743b2401f84f2 0x1ef4006401d850e 0x22bc2e185cb0d96)) (q (w 0xe7c190853103ce 0x16041f888910412 0x163c25a800b050a 0x22e01f875c8047) (w 0xa1c011800b0082 0x10425a893d003a 0x178414281e0803b 0x57200ec041003a))))))) (q (q (q (q (q (q (w 0x8e005828500ea 0x239412b83a712a1 0xfa2020c4b50412 0x24541407584f2) (w 0x1c065408d8756 0x217c10281c3063e 0x16042c78943080e 0xfd43af4091896a)) (q (w 0x2e62d383288143 0x3163ad82ab0186 0xdcc37f874d0ed2 0x101c0d382050386) (w 0x2c143894309ee 0x178c1fa80a28197 0x250c28883250ebe 0x7a051c0cb061a))) (q (q (w 0x137c26c821d0142 0x7e25a858f0146 0x34c3ec81e70209 0x9e4377830d064a) (w 0x12d42c0858f04e6 0x43417c82250016 0x28e00f84b50b1e 0x32e06983e10bd5)) (q (w 0x1d7a097c2f90649 0x22bc0f485b70bc6 0xbfc1d3833f0afa 0x32c0b3812f001a) (w 0x1604104888704e2 0x136c051801f0016 0x12d42c784d9061a 0x1f640b040cb8142)))) (q (q (q (w 0x1314457804103ce 0x10600584b50b02 0x119c398817d1249 0x8dc19289970772) (w 0x4de3a187890e0a 0x41410e81e70fb1 0x10419f81370bc6 0x14740508887079e)) (q (w 0xa1c00f80a30196 0x2c25a85810b1e 0x2342be401f803a 0x9c41918041814e) (w 0x7242988169128e 0x4140f381e90fb2 0x12d42c0858f0bc6 0x17aa046c8870016))) (q (q (w 0x232050c779007e 0x29c541408d867e 0x14c40b48947063e 0xa40f381e90fb2) (w 0x178c04684c5115e 0x221c25a85810142 0x24ba046c00b050e 0x98427b80a18ab2)) (q (w 0x69c30386d1098a 0xed413f867f1052 0x28e15580c3072a 0x1de2053c00b0121) (w 0x1cb201fc03f0bc6 0x16dc02040cb8006 0xc7c191810503d2 0x13640ea8271062a))))) (q (q (q (q (w 0xfc053808d09b6 0x16042c78287110e 0x18ea01fc00b096a 0x240f483ab0b6e) (w 0xc7c19182ff020a 0x16041fd8a050122 0x136c0ea84d90016 0x16da020c4b50b1e)) (q (w 0xef4082895103d2 0x1354048831f0646 0x100c25a85810b1e 0xfc02085eb04e2) (w 0x136c0ea84d90016 0x2812020c4b50b1e 0x9c44a8408d86ce 0x7a400481690756))) (q (q (w 0xc7c19181051506 0x163c26f821d03a6 0xfec00584b50b02 0x22bc19f8104814f) (w 0x24405387d903ce 0x29e00584b50b02 0x22bc082833f0121 0x12d42c087d903ce)) (q (w 0x1db41de857c8123 0xbb40f480a302d2 0x9c418f885f020a 0x24426f821d03a6) (w 0x163c02080a70e0a 0x1da401f84b50b02 0x7400f800b0e9a 0xfe143801f0eba)))) (q (q (q (w 0x7c01f82870115 0x65c011401f8016 0x178428281730472 0xa1c52c4023896a) (w 0x24bc369860704ca 0x1d343b682ab0b4e 0x24bc0e386c8807f 0xaac12f85590ab6)) (q (w 0x169c01e40419366 0x1060208703007b 0x10439680f70171 0x452020c74d0556) (w 0x111c093832506d2 0x28e2da89e28123 0x127404882c908ca 0x24600584b50946))) (q (q (w 0x1d3415586fd0171 0x2e60ca814c814f 0x24405c80a70eb5 0x10041fa804105b2) (w 0x8401281ed007e 0xaec27b8509034e 0x163c4a184070666 0x12d4471800b0b02)) (q (w 0x860f280230ed2 0x96262834502e1 0x128425285410089 0x28a01fc5e707ea) (w 0xdac26f832504ea 0x12b402283650592 0x12d42c0858f029a 0x1daa020c0070016)))))) (q (q (q (q (q (w 0x6ea022c7010196 0x24606186c70db2 0x1c0c37c817f0dc1 0x68402280910df6) (w 0x1d3414f82c9032a 0x154c1138896808b 0x16942da812f0a52 0x1bba048c00b0e9a)) (q (w 0xeac13a8323140a 0x1140488951053a 0xbb4011804102f2 0x27ec27b84c10802) (w 0xbfc003800904aa 0x7b4054803f0a0e 0x2c2f380250a12 0x160425a83f511c6))) (q (q (w 0x10444a8403f8b1e 0xa440a540418b6a 0x1041d584650bfa 0x24054803f0946) (w 0x7b44fd82ff04aa 0x130401285090a0e 0x16042c783f50bce 0x8c25a88e30016)) (q (w 0x1da40f280210ebe 0xc043af400b8046 0x7400f85810016 0x6cc133400b850a) (w 0x7e1c384b0803b 0x8614284f10e79 0x2c01088c50e89 0x2841304021850a)))) (q (q (q (w 0x8601087648047 0x1d32012c10d0525 0x184c174403f91e2 0xdfc28d40418186) (w 0x1c5a022ca05063e 0x21643fa40918d7e 0x34419289ef08ce 0x147429485710aee)) (q (w 0x2860ca806301fa 0x1162f3808d0089 0xf5c21088670d05 0xe54050830306ca) (w 0x43c3ad81950eba 0x169c003800901c6 0x1d3414382ab04f2 0x842f387df0502))) (q (q (w 0x27bc192408d8b1e 0x46c32b40a3902e 0x29e327861f05d6 0x23e402082d50dc9) (w 0x69c3ad86ff0186 0x107c0a0813f0056 0x129c1c282fd064a 0x29c36981dd0842)) (q (w 0x5e40d089d500c2 0x3f4190829b0146 0x42c2b085630aca 0xaac046897907ea) (w 0x38c2c787df0016 0x179c140874d03b2 0xae13c82870042 0x163c3ef80910eb5))))) (q (q (q (q (w 0x179c140874d0b4e 0x22a015c02b0042 0x15fc4bc82870502 0xae010802b0ed2) (w 0x15fc4bc82850379 0x1862c785e70fbe 0x1afc1ca80a10e25 0x25e40228741021e)) (q (w 0x24071800b12de 0xa043a685a7000e 0x1f7c39f8279050e 0x1da4142858f0bce) (w 0x116010802b00c2 0x23e2003c0070629 0x42c39382d502fa 0x136c07e8529000e))) (q (q (w 0x30c15580450ac6 0xa1413c86fb0e7e 0x38c2c787df050e 0x1da42f382810e9a) (w 0x1e010802b00c2 0x10c29481a3144d 0x163c2b180fd09b6 0xae13c8021000e)) (q (w 0x1d7415580030e55 0x1c0c45986f8808b 0x340778045808a 0xa043a6800701c6) (w 0x1d6c13b8273050e 0x179c3ef802b12f2 0x112003c58f0042 0x22c3b480070202)))) (q (q (q (w 0xa1c01589790eb6 0x1d34071858f0fbe 0x1d7c01085e70502 0xae0058760800f) (w 0xa54375851d13fd 0x99402084f70a02 0x1d7401581ad018a 0x30c3b482ab0e7a)) (q (w 0x1f7c143875b0116 0x179c140874d0b1e 0xae14280210ebe 0x1cac022c17d11b1) (w 0xeea030c2ab0186 0x260c16a864711ce 0x1dbc39681ad02fa 0x119c15580610e7e))) (q (q (w 0x15943b483e7076e 0xac4bc83f50fba 0x163c3ef80070016 0x1d7c2f382810e9a) (w 0xa1c37f82850042 0xae0a180f0800f 0x26ec15583790db1 0x1bec3838703035a)) (q (w 0x18621688a1050e 0x12c0ad818b04c9 0xdf4327861f0c0e 0x63415581ad0dbe) (w 0x1dbc3b5873f1376 0x2c3b480610f8a 0x160c14282810e9a 0x158c49e851d0afe))))))))) (q (q (q (q (q (q (q (q (w 0x17c03a4061800e 0x268a03ac0070b1e 0x177a046c7c50ada 0x23421681dd0f96) (w 0xf9c13d8467059a 0x243c37c408d8556 0x214c155842d1142 0x244160872c8123)) (q (w 0x167c03a808d0216 0xa043a6858f050e 0x14742c185670aca 0x1840038563127a) (w 0x20b2030c57f0ed2 0xcc16a829f03fe 0x12341af872b038a 0x9e42bb83ed08ce))) (q (q (w 0xc34489893d03a6 0x30c1e8858f0a52 0xfc43ad86ff031a 0x1d34030828712de) (w 0x23600380210502 0x247424b855b0149 0x173c2698abc8123 0x111402f8a990a1a)) (q (w 0x842b885790aee 0x2860858061000e 0x31c30e88290369 0x21cc13287170c7e) (w 0x1baa051c0c3053e 0xb3419b88fb13b6 0x173c2d88a69064a 0x6b454c850d0146)))) (q (q (q (w 0x42c061818d0842 0xc9428589dc8147 0x111408385730726 0x28447180a300be) (w 0x24423384750e56 0x1bfc0c680c30842 0x1d6c3b0873d035a 0xa1c142896f07e2)) (q (w 0x84140874d00c2 0x17e04680070016 0x18fc0028829013d 0x290c05e802f009e) (w 0xaa40b2842f045a 0x6343ad80c30e2e 0x19ec395408d835a 0x18c14f83df0066))) (q (q (w 0x238c29585790b12 0x17c04681cb14ce 0x1da437f873d0ec2 0x1c00583d107e2) (w 0x25bc14282810e9a 0x17e0108061050e 0xa04045c08b0ed1 0x1d6a02fc05f050e)) (q (w 0x1c3ae83f11142 0x1d3402f806112de 0x23614386ff0502 0x28ec1ea803713e1) (w 0x1a0c36c846f0436 0x180c1bc80b70192 0xaac3e7842d072a 0x166c37d8707035a))))) (q (q (q (q (w 0x1d34003800b099e 0xa1c4b782850502 0xde046805f00c2 0x18634b86d90e91) (w 0x205405f83070bf5 0x207c50e82650c6a 0x5bc27f842500c2 0x6341be87b102be)) (q (w 0x6b423785a70556 0x156c01540918e9a 0x207c50e8a190a4e 0x53c0af84ff00c2) (w 0x10940b781ad0122 0x169c155818d0f62 0x1d84015c46f0e9a 0xdc29a800b099e))) (q (q (w 0x1c140805f011a 0xa1439e40378042 0x18a01bc03700bf 0xfa030c529061a) (w 0xa1437f873d1142 0x18e003800b050e 0x1084006854500d1 0x77412b84cd0dd6)) (q (w 0x1924369899b05d2 0x268440f8607059a 0x119c28780ad04ca 0xee44b683251222) (w 0x6b4395810b1532 0x1cf448982c10556 0xa1403a843f0e9a 0xe7c2c183f10502)))) (q (q (q (w 0x1d843ae875b031a 0x84005858f0dfe 0xa1c0318037000e 0xdc2f0876880c7) (w 0x18e03180378042 0x2aec142802b0e79 0x2c26782590ec2 0x18c01080070a6a)) (q (w 0x1e82003c8a7006e 0x27aa005c9a31006 0xf12010c11f00b2 0xae2c1839f07e2) (w 0x1cc0aa816302a5 0xe8420d403788ba 0x7e0d0801e80b3 0x16f2031c2a11115))) (q (q (w 0x13e2034c2b50daa 0x1dea039ca290f96 0xb203ac733090e 0xcec4c1402d88a6) (w 0x16443d9408d85aa 0x7e22b801e8123 0xc9204fc4750301 0x19c46f82f7091e)) (q (w 0xfaa033c1931036 0x84422640a1890a 0x268c175855b049a 0x1934130820b084a) (w 0x187440f86010f5a 0x63415586190c2e 0x29619388c68147 0x186405184310c01)))))) (q (q (q (q (q (w 0x16a421287b08147 0x1a62ad8068814f 0x1f7a054c58b0885 0x2ec10540b78bce) (w 0x7c452a40b98306 0xa9c0fc82eb125e 0x31612c828a817b 0xb1a063c2590385)) (q (w 0x96415b40cb84b2 0x38e12c86b481a3 0x532077c2590465 0x96412840f184b2) (w 0x38612c80e081ef 0x2762045c2590115 0x6fa07ec2f11076 0x4c082c3b50ab6))) (q (q (w 0x1c3b84107802a 0x2a1c132410d8eea 0x1b0c30386bb0192 0x1eb40ac801c821f) (w 0x28b200ec6470c96 0x230400e89930462 0x109c23781870cc2 0xae4343401d8866)) (q (w 0x28b445e815b0cfa 0x8c4114816b059e 0x740d280f31326 0x1a1a00ec46f030e) (w 0x1ebc01140af815e 0x6544f74023903e 0x281c4c0899c81e7 0x2543b44017802e)))) (q (q (q (w 0x207c3f4823e812b 0x46e1988502822b 0x292093c8e11029 0x296216889f0556) (w 0x46a09bc09f0b39 0x78c50e85ab035a 0x1aec3d786c30c0e 0x4fe1d083248237)) (q (w 0x2ca021c0430259 0xa8c09340b38abe 0x1fb4218842503ea 0x774497818d14e2) (w 0x1b0c32785a70556 0x1b043f786b90f92 0xb5409c41278b3a 0x6ba096c17b11a2))) (q (q (w 0xb543d041398542 0x29605288048283 0x131417681a70209 0xc5a082c0c30986) (w 0x16441fa80910532 0x2622048c0070646 0x32407e41438b22 0x1eb43e482448193)) (q (w 0x52e2448ab281fb 0x53610b85fb0095 0x1cf402d80570019 0x19e06d806680b7) (w 0x1e4291847b06a9 0x1cf203cc7c90f5a 0x13c0ab406580ca 0x10bc38b404f817e))))) (q (q (q (q (w 0x1c3b141518eb6 0x2e4108866882a7 0xbc327860705ce 0x1b144af87ed0d86) (w 0x2e605d82a90b3a 0x214c398817d0e09 0x566299854a82af 0x2a2080c1010a29)) (q (w 0x66c15940a9863e 0x52e0cd814a82bf 0x3da0b0c9170129 0xd0404a40f78ace) (w 0x8e155802282c7 0x29c2004c009004d 0x67401040278b4e 0x1e618280788043))) (q (q (w 0x1cf2060c0c1020d 0x91c39e41078486 0x5a611e873c82cb 0x1cf202bc0570e79) (w 0x74439e416b8506 0x5c60db873c82df 0x1cf20b9c1b90e79 0x77c39e4177839a)) (q (w 0x31e0ec80c682f7 0x31202ec1d900b9 0xaac05140c583b2 0x130c10280c68147) (w 0x1af409341818992 0xcf43d441878b3a 0x56c0a641898312 0x59445f817a829b)))) (q (q (q (w 0x41c0b8817a82b7 0x1b0c0098aa682e3 0xaa42ce80b90d8a 0x47205cc1830176) (w 0x30c08a861903d6 0x156c09e409b8136 0x4c00a801104ba 0x1fdc3f2849a8023)) (q (w 0x4404d813b0c46 0x30c08a8619023a 0x41c0b481ec8023 0x5621681328027) (w 0xe7c17b80db0799 0x2861fa80a08137 0x41e3b584870e59 0xe604b80390125))) (q (q (w 0x24e058824f04c5 0x25e22e82f5078d 0xb8a099c9391289 0xc5a09dc4b502e6) (w 0x4f618f83cb01c2 0x2aa099c39f0265 0x6ba055c3a30406 0x22fc1f14169854a)) (q (w 0x60e02b892282f7 0x62e16985250ffd 0x130c4bd89d1139d 0x24cc14885710026) (w 0x4e2c28505101e 0x1b3c014c029018d 0x7cc1ed8324818f 0x22f20c7c3ef095e))))))) (q (q (q (q (q (q (w 0x3a4072805305a2 0xbcc54240538f6a 0xecc1da842b0032 0x5a42fc80228033) (w 0x66554801881cb 0x5bc02b8109008d 0xcbc2fc40478626 0x10b400a88c710ba)) (q (w 0xc3a00ac2ab0f5e 0x1b40c140578212 0x64c0338325001a 0x9b40ba831680cf) (w 0x42606d849081d3 0x199a0b4c0d90019 0x402054c87b0152 0x1bfa066c3a7019a))) (q (q (w 0x64049410182d6 0x3040028399013a 0xbc30387e90033 0x1b1436186bb013e) (w 0xf440c6859d12be 0x24e3ad81010186 0x12340a382350649 0xb6c03d837102da)) (q (w 0x64c08588730586 0x123433a407b8dae 0x42c1c1807d0456 0x28642fc407d8326) (w 0x934031409d851e 0x3062ba80d480c7 0x19a06ac05f0ecd 0x19e30d816500fa)))) (q (q (q (w 0x1f607780e10265 0x2422070c2c10e55 0xac246848b02ce 0x3843ad800708da) (w 0x108406a842d0ece 0x3be246840a81c3 0x1d9c00385ad01a9 0x25ec01486788203)) (q (w 0xa628289330ae2 0x1dca0a3c1530ecd 0x139c0a3415389d6 0x42c0d8416581aa) (w 0x24cc2a6829f05ba 0x24143b785d702ba 0x1da42bf85e114ce 0x3843b381010a6a))) (q (q (w 0x1f20b2c1650842 0xe7c1f8891512aa 0x5b62c8800700fb 0x15c42d986cf03d9) (w 0x1dbc0ae893301c6 0x1dda071c5e102da 0x164400380e300fa 0x59421084e7050e)) (q (w 0x51c3b380e101aa 0x1784014407d8202 0x299c0f387610053 0x1da4210857f0bc2) (w 0x1f41d6815109ce 0x3843b381470202 0x25e43b6407d81aa 0x3862bf85e11122))))) (q (q (q (q (w 0x147c0ab89250e61 0x1e143c480ef046e 0xac44884670bc6 0x54c003876308da) (w 0x1d8c27380070ec6 0x262c0a940e3800e 0x17c003876301c6 0x38603e842101c2)) (q (w 0x1e1402280ef0e61 0x38e23382ab0e0a 0x1d603a80450e0d 0xaac1e880e30252) (w 0x25e43c3415188ce 0x160c056815109ce 0x1c236802b122a 0x1db409482e082a3))) (q (q (w 0x2a6a0a8c151021a 0x2842f3840d0122 0x17a0abc98b0eda 0x38a0a8c15702a2) (w 0x1c3c3878900e6 0x38e23387690556 0x1d623382ab00e9 0x55e38580450e6d)) (q (w 0x1cc38480450e69 0x119c155807502ae 0x1214240848702ce 0xac48a80ad01c6) (w 0x1da400383d108da 0xaf407483e4808b 0x1cb416681950216 0xf4404682df020e)))) (q (q (q (w 0x1dcc1fa82ab000e 0x4343b6805f0e02 0xa1c3b48151008a 0x11603e842101c2) (w 0xc92039c07d0ebd 0xfd40a140e18a22 0x164404c807281c7 0x1441ba82e88133)) (q (w 0x141c490815880a3 0x3a60c9838900da 0x1b9203aca5d00e9 0x6b401a86f90082) (w 0x119c15585a700ea 0x129c09284b102f2 0x2441928385003e 0xf4409480a10bce))) (q (q (w 0x4c200fc3f50842 0xf841f285770102 0x12a42c8810b076e 0x20e42c0848707ea) (w 0xd60ca88c3000e 0x1c2c37c82d505bd 0x1d627587648083 0x191c27e87c90419)) (q (w 0xb54504803d00c6 0x1cd4061823702fa 0x12dc03a87090f2a 0xf62d38035000e) (w 0x230c399808d0f21 0x1e3a020c2ab0082 0x1c01e80411232 0x10a4210801f006a)))))) (q (q (q (q (q (w 0x11404c8769086e 0x7e02f828700e6 0x1da40b680e30ed9 0x119c0a08106806b) (w 0xe1431c84a70f92 0x2443b783251486 0xf4409480a10bce 0x188402f815307ea)) (q (w 0x4343b687190e02 0x1da201ac16d006a 0x1c5a01ec75f01c6 0x108401a803d0872) (w 0x7e143801f00fa 0x5c2f28149031d 0x7c3b34017919a 0x3cc5378324803f))) (q (q (w 0xd62f28487032a 0x3201ec03b00b9 0x12d410482af0922 0x161c36b80668083) (w 0x4430c8240808b 0x460c280c3022a 0xdc2031c30d01c1 0x17940094067890e)) (q (w 0x42009c459002e 0x1bfc38b82a9045a 0xac22e813c8023 0x10c07b83248057) (w 0x4cc1dc896b01de 0x42c166896d128a 0xb04155872b108a 0x1644003818d0ed2)))) (q (q (q (w 0x10e1f887dd073e 0x251413e80ef0055 0x260c398810b12da 0xaac2df86d30c9e) (w 0x1f7402187690b4e 0x1644003839f07e2 0x1baa015c5810252 0xcc028872b00f6)) (q (w 0x30c3b4815d053e 0xf443ad80111142 0x1d7a008c02b00be 0x4637f80110252) (w 0x17c00880071211 0xa1c00f87670202 0x28c08b40118ece 0x6341548054803f))) (q (q (w 0x7e0c6801e8057 0xa242da82070195 0x16f2019c311091e 0x10e2d381dd0672) (w 0x2a6202ac2cf1445 0xda4551405f917e 0x33c0b440738832 0x8bc0d6801480eb)) (q (w 0x1fc408886970422 0xaac2168161110a 0xe40424015812a 0x3440fe806b0bee) (w 0xf2201cc15501e2 0xb4010406b827e 0x23c004858b01ea 0x67c18f832306da))))) (q (q (q (q (w 0x35c1a883fd04b6 0xb60d5804e8043 0x22143f880ed00a9 0x15609a8496809f) (w 0x2d2008c0110eb9 0x193c36e82eb143e 0x18141ec868910ee 0x7c05f80b10612)) (q (w 0x108c21880a70b4e 0x11bc00582cf0556 0x1adc1618028803f 0x14143b385e108be) (w 0x9c33540298202 0x74016804e80f7 0x634154802b015e 0xa438b401d88de))) (q (q (w 0x53a014c0d50ec2 0xc2418e81a90a46 0x10c451285fb0c6a 0x39c07682d3059e) (w 0x2c21180a7005a 0x6343b482ab003e 0x139c014400b88de 0x4406a801d028e)) (q (w 0x35408085350016 0x1d7a005c011028e 0x164c080800b016e 0x54005c75b0ece) (w 0x11bc0808535031a 0xc9200ac01101aa 0x52c1c580e9065a 0x1cac37587610bce)))) (q (q (q (w 0x139c003875f0e2e 0xac400a81010ece 0x180c21080511162 0x51c06a80c30556) (w 0x2c1ca80950b4e 0x1d9c14386ff0022 0x2e0188796800f 0x12d40bd80630209)) (q (w 0x1fa436186070b0a 0x284c13240118d76 0x2e400340158f56 0x281c2598024803b) (w 0x1a9200fc3ef073e 0x16ac08d833106c6 0x1ae43d686bb0f5e 0xd2012c0070b3a))) (q (q (w 0xdc53440298dae 0x1b5c1618087064a 0x103a015c1e70216 0x29aa016c2b50a02) (w 0x28f454c87850276 0x1db451688bf03de 0x49c1b187870e62 0xcc435c87ad0426)) (q (w 0x169c49782ab0cee 0x1c2ce86bb0f5e 0xd602d815a8063 0x3201bc06d0071) (w 0x21c06d85710412 0xae0f3861b0056 0xe62d380691099 0x16144c68a97018d)))))))) (q (q (q (q (q (q (w 0xe4425a806f0a0a 0x7c3af404f8bca 0xaa00fc7170eb6 0x184085805f0a1a) (w 0x24c45f87170e56 0x62015c0070ed2 0x186c0204019805e 0x117c3b280070d52)) (q (w 0x24c38b872b0056 0x472015c0070ed2 0x63406182410032 0x7404f802a8033) (w 0xae3b180070b3a 0x18ac006800f1509 0x34c45e812b0496 0x4410784810b62))) (q (q (w 0x82455880c304d6 0x12d42c288bf003e 0x181c29a84ef0d52 0x16bc2ca859d0d86) (w 0x1c3af801d0e2e 0x45c029811c801f 0x5f4061826b0192 0x4c395875b0ec2)) (q (w 0x3c3b28029002e 0x1d7c00e85af0e2e 0x181c30f864f0ed2 0x167435d87e90d86) (w 0x1d743b1802b000e 0x2e045800a801f 0x3e003800f07a2 0x24c22d809b0019)))) (q (q (q (w 0x1d7c192856704ae 0x19c36b848d1336 0x11c1b8810b05b2 0x260c38b86eb0e56) (w 0x193c153801d125a 0x1c0f7859d0d86 0x3e0078763117e 0x1da2008c2d9057d)) (q (w 0x2e003800b001e 0x312007c4f5000d 0x2e003800b0b36 0x11bc0c681b30299) (w 0x1eb4361861f0c9e 0x5e003859d0d72 0x2c00fc4e9000d 0x3bc02b800c8053))) (q (q (w 0xae1cf81670922 0x44130829f0181 0x5dc0028171049e 0x424375800d009a) (w 0x117c022861b0a0a 0x1d9438b872b04d2 0xbc02483d1000e 0x237a002c117023a)) (q (w 0x186c00280ad0056 0x9a42cc845f0dae 0x7409b87170e56 0x1b0c303861f099e) (w 0x161c0c680070b3a 0x1c049800b0052 0x461468006800b 0xa63ae80950eb5))))) (q (q (q (q (w 0x15200cc0190ed5 0x254237821901ba 0x4400e81370032 0x1fa436186070c3e) (w 0x1ae43e487ad0d76 0x6342ce86c10fde 0x1600380050016 0x1c00284ed0015)) (q (w 0x1d840098764800b 0x1400e875f0e2e 0x2c00384e909ca 0x1d7400d8028800b) (w 0x1d72002c007000a 0x13b40024011858a 0x163b480070016 0x7da005c007030e))) (q (q (w 0x1aec3d786c30c0e 0xf4c076830a8027 0xc6c23b839b01d6 0x30c08780148033) (w 0x196c33280190876 0x29b444d808309f6 0x9c33b84f9081e 0x181c32782ab0b4e)) (q (w 0x1ae43e487ad0d86 0x1c2ce86bb0f5e 0x5cc10f401b803e 0xb401a805f0ec2) (w 0x62451686eb03de 0x1d6c10983630c36 0x1d8c39587650e2e 0x6c35c87ad0c9e)))) (q (q (q (w 0x103c19886c30006 0x19dc2ce86bb0f5e 0x7e00380010556 0x197434880190875) (w 0x7c09c801306b2 0x9c3d686070002 0x1b0c32786b90f92 0x1aec3d7840f0662)) (q (w 0x1c15586770b3a 0xc06180308033 0x28ec2f840038556 0x4c13089f30ab6) (w 0x1e2410982cf0006 0x9c2d387ad0c0e 0x1b0c32786b90f92 0x1aec3d7840f0662))) (q (q (w 0x1c15586770b3a 0xc00e80188007 0xe002800b0036 0x1e8408980bd1459) (w 0x10c1b1847701d6 0x1b0c303864f0176 0x1ae403c87c90f5a 0x1aec3d7840f0662)) (q (w 0x415586770b3a 0x13942fc4019800e 0x62c30381390026 0xcc435c86c30f92) (w 0x167435d87af081e 0x7600382ab0cee 0x6c00e80190ebd 0xe002800b0006)))))) (q (q (q (q (w 0x1ebc23c847f0085 0x260c16a864911ea 0x2ec06182ab02fa 0x210c19240198b4e) (w 0x1dc0ca80330246 0x121c1f781030b2a 0x1d8c39587170eb6 0x16e400c80ad0eba)) (q (w 0x30c001800b000a 0xdfc059401b8176 0xe7c25583c90bd2 0xfbc510819508a6) (w 0x1cac38b875b090e 0x1c2cd80190eba 0x2b400580050b72 0x30c00d84cf0176))) (q (q (w 0x66005875f0006 0x6e1558121000d 0x99425f80270029 0x181c01186c70f92) (w 0x1aec35c80130c9e 0xaac2ce810f0d86 0xa5c3ad4015800e 0x5400d875d0e56)) (q (w 0x1d7c00280190006 0x6c39540038016 0x2e002875d052e 0x9c0d684f501c9) (w 0x193c30387c904ca 0x1b0c35d86b90026 0x30c2ce889f086e 0x2c3ad82ab000e)))) (w 0x5c0050006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123703179010133),(1,83566440808473),(2,83571205644313),(3,983093),(4,544759511712617055186221998213),(5,1013393484813869081),(7,7583735849),(8,139102583201876),(9,1697925782552551444),(11,436896996167852057),(16,557139516457749766241967612049),(18,20771459301727517779307730661254832149),(19,1720550987905073199),(20,14363033724),(27,343041183845441347176671408848061754122293),(28,7708162493466406194449857638735917),(29,1108012517093875847),(30,74357461319954437875204137),(31,15301247017),(33,940872212330932198388464582684),(37,1819630174875230240),(39,626470506182461410584700559401),(44,9002997515050206601364),(46,648593671881523241),(50,426024),(53,73752592536779443186270356),(55,1139543212379906212),(56,8301958157964865118341),(57,67707742001203571661725846),(58,117108257235078),(61,63477127932411746811197660565772337158),(63,8301967165713808564359),(68,77379554476576516424859807),(75,8449581680390233628820),(78,419248647505930095806747381927993737068585),(82,8449171802239359688757),(84,8892312545358517313577),(85,5111776360372363238108241299931283),(102,968361341596410003),(111,1711436584387518493),(117,188022595969046),(125,9076811512392851906713),(126,1022576255145159753912852037708),(140,1720443783642538031),(147,14020088512499644014617),(150,562997786203906077),(151,1031444175261311109),(155,8120967199),(162,15504023604),(175,8302025743848468373649),(177,544997133670604885),(179,1031444175731146949),(181,1253416),(191,562997784928837649),(192,73752924623199415415775273),(231,9076870067985174937806),(238,208915598639164),(260,127008761372807),(342,68010158000121807321170079),(363,210013029621791),(370,8301994186211859808392),(424,1013427027301343385),(433,8215222669483448878810430521417749),(456,1085494519158989007),(476,9076784491345179041942),(496,9076811514592278274198),(544,9003096602489420095684),(659,33854018585804027250196524),(771,3547445),(783,3547417),(807,3547457),(819,15301812265),(848,66524010504221),(875,1139531116677685405),(976,210015110283326),(982,3383639),(983,3416445),(996,3383679),(998,563000536795152415),(1009,119307280056404),(1011,119307280056406),(1012,3416405),(1077,16107118633),(1085,15436029993),(1094,1031448573777092741),(1107,2039860),(1114,15385147574503101579341),(1138,108312969494662),(1145,12545173132139743846429),(1167,8523395679932774531204),(1175,1711436586065690677),(1245,1720443784515035223),(1252,1108016365720846471),(1278,86321931657350),(1307,10330568516986596392967),(1309,14094852772111974023247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2617527 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x1aec3d781270ebd 0x1400580070b3a 0x4c155807a8017 0x181c30f864f146e) (w 0x167435c87c90d86 0x28ec0214013800e 0x274089855b01d6 0x9419883630096)) (q (w 0xaac0ee892f004e 0x1b0c303864f0b4e 0x1f243d686bb0f5e 0x2ec003859d0d72) (w 0x1c00084930026 0x3c00280030016 0x5c3af40058006 0x1bfc001800b000a))) (q (q (w 0x1609b80068007 0x1a005c16b0005 0x174005400f8d42 0xc07f83f7023e) (w 0x1c422b89fd006e 0xe140078717033e 0x1d7c1f0804f064a 0x3fc2cc872b000a)) (q (w 0x82443583910006 0x1c43d8667096a 0x33438b40058016 0x1fa422088f311ca) (w 0x1aec2c2806f0c0e 0x2942ce87690d86 0x12d4104886b0006 0x2c3ad887b0cce)))) (q (q (q (w 0x4bc220400f800e 0x121c07d891f0aca 0xc94054800f0ebe 0x199c1c880050772) (w 0x1c005886b10f6 0x1600180ff0b32 0xc9447986d70e2d 0x3c3b486070fd2)) (q (w 0x1cac05286c30d76 0x199c09b83910b3a 0x1f9c3ad886b10f6 0xf44001800507e6) (w 0x25a002c0070016 0x1640b3400f81ae 0xe0401040138b16 0x14008401588a6))) (q (q (w 0x1d72008c3ad000e 0xe42934017800a 0x13640e783030692 0x13d400282d70b2e) (w 0x1ebc361860709da 0x21ec25a87ad0d76 0x26ec28e811908de 0x5c2ce86b90f92)) (q (w 0x2c00380110ed2 0x3e403984d88033 0x6439581910b2e 0x1e8428e8717059a) (w 0x1423789bb01be 0x1f2435d87af0926 0x1da400b859d0d72 0xc43d84b50022))))) (q (q (q (q (w 0x1c333800b000e 0x3c03540198016 0x1c5c210801501ae 0x5fc09687cd0dd6) (w 0xeb415587e3002e 0x1d7c2c580110ed2 0x3e001800b0032 0x4c004815f0079)) (q (w 0xd4422982e500b2 0x162c1d687e301ae 0x3e443d8597096a 0x1c007872b0332) (w 0xc00c875f0016 0x3412b80aa8013 0x4408f803b111a 0x12d42c583ad0fc6))) (q (q (w 0x66407c887b0b2e 0x2c003800f0e56 0x3600180190ebe 0x59c15685450111) (w 0x1d40c0807f1392 0x664004800d01b2 0x12d42cb800f0e56 0x1d7c2c5886b10f6)) (q (w 0xc1d680190fc6 0x1c333800b000e 0x3f43af40038016 0x169c35d86b9116a) (w 0x16741ca800102c6 0x13d4014875d0eb6 0x1c001800b09da 0xe0328001800a)))) (q (w 0x16000814510f5 0xfa003c001114d 0x1400140018002 0xa002c0070ece) (w 0x50002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h32 h36 h44 h52 h58 h59 h63 h64 h92 h100
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u91 := (R (R (R Z4053 u27 27) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2617527 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1107 85),Z2268,Z3331⟩,⟨Z346,(R u92 (R u91 Z1424 91) 92),Z2409,Z3716⟩,⟨(R u91 Z550 91),(R (R Z1761 u97 97) u100 100),Z2771,Z3929⟩,⟨(R u32 Z787 32),Z2046,(R u121 Z2974 121),Z4130⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1170 85),Z2329,Z3449⟩,⟨(R u65 Z434 65),(R u32 Z1501 32),Z2472,Z3773⟩,⟨Z618,(R u101 Z1891 101),(R u63 Z2815 63),Z3954⟩,⟨Z818,(R u121 Z2096 121),(R u92 Z3097 92),Z818⟩⟩,⟨⟨(R u65 Z127 65),Z1220,Z2354,Z3570⟩,⟨Z474,Z1545,Z2586,Z3863⟩,⟨Z699,(R u101 Z1938 101),Z2888,Z4024⟩,⟨Z929,Z2158,(R (R Z3184 u58 58) u64 64),Z929⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z1311 u28 28) u58 58),Z2375,Z3663⟩,⟨Z506,(R u32 Z1620 32),(R Z2645 u116 116),Z3895⟩,⟨Z752,(R u101 Z1987 101),(R u121 Z2931 121),(R (R Z4106 u36 36) u100 100)⟩,⟨(R u21 Z1044 21),Z2214,Z3301,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1111 85),(R u37 Z2278 37),Z3341⟩,⟨Z376,(R u92 Z1434 92),Z2417,Z3724⟩,⟨Z556,Z1785,Z2792,Z3933⟩,⟨(R u32 Z794 32),Z2053,(R u121 Z2979 121),Z4137⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1187 32),Z2335,Z3488⟩,⟨(R u65 Z450 65),(R u32 Z1512 32),Z2483,Z3823⟩,⟨Z648,(R u37 Z1907 37),Z2838,Z3964⟩,⟨Z894,(R u121 Z2109 121),(R u57 Z3111 57),Z894⟩⟩,⟨⟨Z141,(R Z1230 u96 96),Z2361,Z3615⟩,⟨Z479,(R Z1549 u96 96),(R Z2591 u116 116),Z3873⟩,⟨Z709,Z1958,Z2901,Z4030⟩,⟨(R Z934 u81 81),Z2166,Z3193,(R Z934 u81 81)⟩⟩,⟨⟨Z286,(R u92 Z1326 92),Z2383,Z3670⟩,⟨Z517,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u52 Z2652 52),Z3901⟩,⟨Z763,(R u101 Z1997 101),(R u121 Z2935 121),(R (R Z4112 u36 36) u100 100)⟩,⟨(R u85 Z1062 85),Z2220,(R (R Z3312 u96 96) u127 127),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1131 21),(R u101 Z2307 101),Z3420⟩,⟨Z402,(R u85 Z1482 85),(R Z2432 u127 127),Z3749⟩,⟨Z565,Z1810,Z2796,Z3940⟩,⟨Z804,(R Z2060 u100 100),(R u121 Z3028 121),Z4144⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1196 32),Z2343,Z3521⟩,⟨Z462,(R u32 Z1516 32),Z2487,Z3831⟩,⟨(R Z665 u69 69),(R u37 Z1913 37),(R (R Z2856 u117 117) u127 127),Z3972⟩,⟨Z903,(R (R Z2138 u44 44) u58 58),(R u121 Z3137 121),Z903⟩⟩,⟨⟨Z158,(R u121 (R u91 Z1265 91) 121),Z2367,Z3620⟩,⟨Z492,(R u32 Z1561 32),(R u52 Z2600 52),Z3878⟩,⟨Z721,(R u37 Z1969 37),Z2909,Z4040⟩,⟨Z972,Z2170,Z3207,Z972⟩⟩,⟨⟨Z291,(R u92 (R u91 Z1369 91) 92),Z2389,Z3690⟩,⟨(R Z538 u27 27),Z1732,(R u52 Z2660 52),Z3909⟩,⟨Z773,Z2011,(R u121 Z2939 121),Z4117⟩,⟨(R u21 Z1077 21),Z2252,Z3318,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1159 85),(R u101 Z2317 101),Z3433⟩,⟨(R u1 Z408 1),(R u85 Z1490 85),(R (R Z2460 u44 44) u64 64),Z3760⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1875 37),(R Z2803 u117 117),Z3950⟩,⟨Z810,(R u57 Z2074 57),(R u121 (R u91 Z3041 91) 121),Z4162⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1202 32),Z2348,Z3563⟩,⟨Z470,Z1525,(R u52 Z2544 52),Z3858⟩,⟨Z678,(R u101 Z1934 101),Z2863,Z3978⟩,⟨Z925,(R (R Z2143 u44 44) u58 58),Z3158,Z925⟩⟩,⟨⟨Z178,Z1288,Z2371,Z3645⟩,⟨Z500,(R u91 Z1591 91),(R Z2641 u116 116),Z3882⟩,⟨Z743,(R u37 Z1974 37),(R u57 Z2925 57),Z4047⟩,⟨Z989,(R (R Z2195 u44 44) u59 59),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z989⟩⟩,⟨⟨Z331,(R u92 (R u91 Z1375 91) 92),(R u63 Z2398 63),Z3710⟩,⟨(R u91 Z544 91),Z1757,Z2764,Z3919⟩,⟨Z777,Z2031,(R u121 Z2943 121),Z4124⟩,⟨(R u21 Z1085 21),Z2259,Z3323,(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1108 85),(R Z2271 u100 100),Z3333⟩,⟨(R Z349 u69 69),(R u92 (R u91 Z1428 91) 92),Z2412,Z3718⟩,⟨Z551,Z1765,(R Z2776 u53 53),Z3930⟩,⟨(R u32 Z789 32),Z2047,(R u121 Z2975 121),Z4131⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1171 85),Z2330,Z3454⟩,⟨(R u65 Z437 65),(R u32 Z1504 32),Z2474,Z3810⟩,⟨(R Z643 u5 5),(R u101 Z1895 101),(R u63 Z2823 63),Z3957⟩,⟨Z821,(R u121 Z2100 121),(R Z3099 u116 116),Z821⟩⟩,⟨⟨(R u65 Z129 65),Z1221,Z2356,Z3602⟩,⟨Z475,Z1546,(R Z2588 u116 116),Z3864⟩,⟨Z700,(R u101 Z1939 101),Z2889,Z4025⟩,⟨(R Z930 u81 81),Z2161,Z3186,(R Z930 u81 81)⟩⟩,⟨⟨(R Z193 u100 100),(R (R Z1312 u28 28) u58 58),Z2377,Z3665⟩,⟨Z512,(R u32 (R Z1627 u28 28) 32),Z2646,Z3896⟩,⟨Z753,(R u101 Z1988 101),(R u121 Z2932 121),(R (R Z4107 u36 36) u100 100)⟩,⟨(R u21 Z1046 21),Z2217,Z3302,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1112 85),(R u37 Z2281 37),Z3351⟩,⟨Z389,(R (R u92 Z1446 92) u96 96),Z2421,Z3742⟩,⟨(R u91 Z557 91),(R (R Z1788 u33 33) u36 36),Z2793,Z3936⟩,⟨Z795,Z2057,(R u121 Z2980 121),Z4138⟩⟩,⟨⟨Z87,(R u32 Z1190 32),Z2340,Z3491⟩,⟨Z455,(R u32 Z1513 32),Z2484,Z3825⟩,⟨Z651,(R u37 Z1908 37),Z2839,(R (R Z3969 u36 36) u100 100)⟩,⟨Z897,(R Z2112 u97 97),(R u57 Z3112 57),Z897⟩⟩,⟨⟨Z149,Z1235,Z2362,Z3616⟩,⟨Z480,(R Z1552 u96 96),Z2592,Z3874⟩,⟨Z718,(R u37 Z1959 37),(R Z2906 u116 116),Z4031⟩,⟨Z969,Z2167,Z3198,Z969⟩⟩,⟨⟨Z287,(R u92 Z1328 92),(R u63 Z2385 63),Z3677⟩,⟨Z519,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u52 Z2654 52),(R (R Z3906 u36 36) u100 100)⟩,⟨Z766,(R u101 Z1998 101),(R u121 Z2936 121),Z4114⟩,⟨(R u85 Z1066 85),Z2221,(R (R Z3314 u96 96) u127 127),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1133 21),(R u101 Z2311 101),Z3424⟩,⟨Z403,(R u85 Z1484 85),Z2435,Z3756⟩,⟨Z566,Z1811,Z2797,Z3943⟩,⟨Z805,Z2064,(R u121 (R u91 Z3029 91) 121),Z4145⟩⟩,⟨⟨(R u1 Z99 1),(R u32 Z1197 32),Z2344,Z3522⟩,⟨Z463,Z1517,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3832⟩,⟨(R Z669 u69 69),Z1931,(R (R Z2858 u117 117) u127 127),Z3973⟩,⟨(R Z906 u17 17),(R (R Z2140 u44 44) u58 58),(R u121 Z3138 121),(R Z906 u17 17)⟩⟩,⟨⟨(R Z164 u36 36),(R u121 Z1271 121),Z2368,Z3632⟩,⟨Z495,(R u63 (R u32 Z1562 32) 63),Z2632,Z3879⟩,⟨Z722,(R u37 Z1970 37),(R Z2910 u116 116),Z4041⟩,⟨(R u91 Z980 91),(R (R Z2191 u44 44) u59 59),Z3208,(R u91 Z980 91)⟩⟩,⟨⟨Z293,(R u92 (R u91 Z1370 91) 92),(R u63 Z2390 63),Z3694⟩,⟨Z539,(R (R Z1735 u33 33) u36 36),(R u52 Z2662 52),Z3914⟩,⟨Z774,Z2019,(R u121 Z2940 121),Z4120⟩,⟨(R u21 Z1078 21),Z2253,Z3319,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1167 85),(R u101 Z2320 101),Z3434⟩,⟨(R u1 Z417 1),(R u85 Z1493 85),(R (R Z2461 u44 44) u64 64),Z3762⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1879 37),(R Z2804 u117 117),Z3951⟩,⟨Z812,(R u57 Z2076 57),Z3052,Z4163⟩⟩,⟨⟨(R u65 Z117 65),Z1214,Z2351,Z3564⟩,⟨Z471,Z1533,(R u52 Z2553 52),Z3859⟩,⟨Z694,(R u101 Z1935 101),Z2869,Z4017⟩,⟨Z926,Z2144,(R (R Z3179 u58 58) u64 64),Z926⟩⟩,⟨⟨Z179,Z1294,Z2372,Z3649⟩,⟨Z503,(R u91 Z1596 91),(R Z2642 u116 116),Z3883⟩,⟨Z747,Z1983,(R u57 Z2928 57),(R (R Z4103 u36 36) u100 100)⟩,⟨(R u92 Z1017 92),Z2198,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u92 Z1017 92)⟩⟩,⟨⟨Z334,(R u91 Z1393 91),(R u63 Z2399 63),Z3712⟩,⟨Z545,Z1758,Z2767,Z3922⟩,⟨(R u32 Z780 32),(R Z2032 u36 36),(R u121 Z2944 121),Z4125⟩,⟨(R u85 Z1103 85),Z2261,Z3325,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1109 85),(R Z2273 u100 100),Z3337⟩,⟨(R Z352 u69 69),(R u92 (R u91 Z1429 91) 92),Z2413,Z3719⟩,⟨(R u91 Z554 91),Z1782,Z2790,Z3931⟩,⟨Z790,Z2051,(R u121 Z2977 121),Z4133⟩⟩,⟨⟨(R u65 Z69 65),Z1180,Z2332,Z3458⟩,⟨(R u65 Z440 65),Z1507,Z2479,Z3816⟩,⟨Z645,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u63 Z2824 63),Z3958⟩,⟨(R Z824 u96 96),(R u121 Z2102 121),Z3105,(R Z824 u96 96)⟩⟩,⟨⟨(R u65 Z130 65),Z1224,Z2358,Z3613⟩,⟨Z476,(R Z1547 u96 96),(R Z2589 u116 116),Z3866⟩,⟨Z702,(R u101 Z1941 101),Z2893,Z4026⟩,⟨(R Z931 u81 81),Z2164,Z3187,(R Z931 u81 81)⟩⟩,⟨⟨Z247,(R (R Z1314 u28 28) u58 58),Z2380,Z3666⟩,⟨Z513,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u52 Z2649 52),Z3897⟩,⟨Z757,(R u101 Z1995 101),(R u121 Z2933 121),(R (R Z4110 u36 36) u100 100)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2218,Z3304,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1128,(R u37 Z2287 37),Z3399⟩,⟨Z400,(R u85 Z1475 85),Z2426,Z3746⟩,⟨(R u91 Z558 91),Z1808,Z2794,Z3937⟩,⟨(R u32 Z796 32),(R Z2058 u100 100),(R u121 Z2981 121),Z4139⟩⟩,⟨⟨Z88,(R u32 Z1191 32),Z2341,Z3495⟩,⟨Z459,(R u32 Z1514 32),Z2485,Z3829⟩,⟨Z654,(R u37 Z1910 37),Z2842,Z3970⟩,⟨Z898,Z2117,(R u63 (R u57 Z3117 57) 63),Z898⟩⟩,⟨⟨Z152,(R u57 Z1242 57),Z2365,Z3618⟩,⟨Z486,Z1553,(R Z2593 u116 116),Z3875⟩,⟨Z719,(R u37 Z1960 37),(R Z2907 u116 116),(R (R Z4038 u36 36) u100 100)⟩,⟨(R u91 Z970 91),Z2168,Z3205,(R u91 Z970 91)⟩⟩,⟨⟨Z288,Z1331,Z2387,Z3680⟩,⟨Z521,Z1712,(R u52 Z2656 52),Z3907⟩,⟨Z771,(R u101 Z1999 101),(R u121 Z2937 121),Z4115⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2222,(R (R Z3315 u96 96) u127 127),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1144 21),(R u101 Z2313 101),Z3427⟩,⟨Z404,(R u85 Z1487 85),(R (R Z2456 u44 44) u64 64),Z3758⟩,⟨Z576,(R (R Z1813 u97 97) u100 100),Z2799,Z3944⟩,⟨Z807,(R u57 Z2067 57),(R u121 Z3039 121),Z4150⟩⟩,⟨⟨(R u1 Z101 1),(R u32 Z1199 32),Z2345,Z3524⟩,⟨Z465,Z1518,(R u121 Z2516 121),Z3835⟩,⟨(R Z670 u69 69),(R u101 Z1932 101),Z2859,Z3974⟩,⟨Z921,(R (R Z2141 u44 44) u58 58),(R u121 Z3150 121),Z921⟩⟩,⟨⟨Z172,(R u121 (R u91 Z1274 91) 121),Z2369,Z3635⟩,⟨Z496,(R u63 (R u32 Z1563 32) 63),Z2636,Z3880⟩,⟨Z723,(R u37 Z1971 37),(R Z2911 u116 116),Z4043⟩,⟨(R u91 Z982 91),(R (R Z2193 u44 44) u59 59),Z3209,(R u91 Z982 91)⟩⟩,⟨⟨(R Z296 u69 69),(R u92 (R u91 Z1372 91) 92),(R u63 Z2392 63),Z3707⟩,⟨(R u91 Z541 91),Z1755,(R u52 Z2665 52),Z3916⟩,⟨Z775,Z2020,(R u121 Z2941 121),Z4121⟩,⟨(R u21 Z1080 21),Z2255,Z3321,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1168 85),(R u101 Z2322 101),Z3437⟩,⟨(R u1 Z420 1),Z1496,Z2462,Z3763⟩,⟨(R (R Z591 u28 28) u44 44),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2806,Z3952⟩,⟨Z814,(R u57 Z2080 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4165⟩⟩,⟨⟨(R u65 Z118 65),Z1215,Z2352,Z3566⟩,⟨Z472,Z1536,(R u52 Z2557 52),Z3860⟩,⟨Z697,(R u101 Z1936 101),(R Z2883 u64 64),(R (R Z4022 u36 36) u100 100)⟩,⟨Z927,Z2145,(R (R Z3180 u58 58) u64 64),Z927⟩⟩,⟨⟨(R Z190 u100 100),(R Z1309 u28 28),Z2373,Z3651⟩,⟨Z504,(R (R Z1603 u96 96) u127 127),(R Z2643 u116 116),Z3885⟩,⟨Z748,(R u101 Z1985 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4104 u36 36) u100 100)⟩,⟨(R u92 Z1020 92),Z2201,(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u92 Z1020 92)⟩⟩,⟨⟨Z335,(R u92 (R u91 Z1422 91) 92),(R u63 Z2401 63),Z3713⟩,⟨(R u91 Z546 91),(R (R Z1759 u97 97) u100 100),Z2768,Z3923⟩,⟨(R u32 Z783 32),(R Z2034 u36 36),(R u121 Z2945 121),Z4126⟩,⟨(R u85 Z1104 85),Z2262,Z3327,(R u85 Z1104 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1110 85),(R Z2274 u100 100),Z3339⟩,⟨Z375,(R u92 (R u91 Z1430 91) 92),Z2415,Z3722⟩,⟨(R u91 Z555 91),Z1783,Z2791,Z3932⟩,⟨(R u32 Z793 32),Z2052,(R u121 Z2978 121),Z4134⟩⟩,⟨⟨(R u65 Z70 65),Z1182,Z2333,Z3460⟩,⟨(R u65 Z443 65),(R u32 Z1511 32),Z2482,Z3820⟩,⟨Z647,(R u37 Z1906 37),(R Z2829 u53 53),Z3963⟩,⟨Z883,(R u121 Z2106 121),(R u63 (R u57 Z3106 57) 63),Z883⟩⟩,⟨⟨Z139,Z1227,Z2359,Z3614⟩,⟨Z478,(R Z1548 u96 96),(R Z2590 u116 116),Z3868⟩,⟨Z705,Z1957,Z2895,Z4027⟩,⟨(R Z932 u81 81),Z2165,Z3188,(R Z932 u81 81)⟩⟩,⟨⟨Z284,(R u92 Z1325 92),Z2382,Z3668⟩,⟨Z516,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u52 Z2651 52),Z3900⟩,⟨Z761,(R u101 Z1996 101),(R u121 Z2934 121),(R (R Z4111 u36 36) u100 100)⟩,⟨(R u85 Z1060 85),Z2219,Z3307,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨Z35,Z1129,(R u101 Z2304 101),Z3412⟩,⟨Z401,(R u85 Z1481 85),(R Z2429 u127 127),Z3747⟩,⟨Z560,Z1809,Z2795,Z3938⟩,⟨(R u32 Z797 32),(R Z2059 u100 100),(R u121 Z3027 121),Z4141⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1193 32),Z2342,Z3517⟩,⟨Z460,(R u32 Z1515 32),Z2486,Z3830⟩,⟨Z660,(R u37 Z1911 37),Z2851,Z3971⟩,⟨Z901,Z2135,(R u63 (R u57 Z3118 57) 63),Z901⟩⟩,⟨⟨Z155,(R u57 Z1245 57),Z2366,Z3619⟩,⟨Z489,(R u63 (R u32 Z1557 32) 63),Z2594,Z3876⟩,⟨Z720,(R u37 Z1961 37),(R Z2908 u116 116),Z4039⟩,⟨(R u91 Z971 91),Z2169,Z3206,(R u91 Z971 91)⟩⟩,⟨⟨Z290,Z1339,(R u63 Z2388 63),Z3689⟩,⟨(R Z533 u27 27),Z1729,(R u52 Z2658 52),Z3908⟩,⟨Z772,(R u101 Z2000 101),(R u121 Z2938 121),Z4116⟩,⟨Z1076,Z2250,Z3317,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1156 85),(R u101 Z2316 101),Z3432⟩,⟨Z405,(R u85 Z1488 85),(R (R Z2458 u44 44) u64 64),Z3759⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1814 u97 97) u100 100),(R Z2802 u117 117),(R (R Z3949 u36 36) u100 100)⟩,⟨Z808,(R u57 Z2070 57),(R u121 (R u91 Z3040 91) 121),Z4152⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1200 32),Z2346,Z3525⟩,⟨Z469,Z1519,Z2541,Z3854⟩,⟨Z671,(R u101 Z1933 101),Z2862,Z3977⟩,⟨Z922,(R Z2142 u58 58),(R (R Z3155 u117 117) u127 127),Z922⟩⟩,⟨⟨Z173,(R u121 (R u91 Z1277 91) 121),Z2370,Z3639⟩,⟨Z498,(R u63 Z1569 63),Z2639,Z3881⟩,⟨Z724,(R u37 Z1972 37),(R u57 Z2924 57),Z4046⟩,⟨(R Z985 u81 81),(R (R Z2194 u44 44) u59 59),Z3210,(R Z985 u81 81)⟩⟩,⟨⟨(R Z298 u69 69),(R u92 (R u91 Z1373 91) 92),(R u63 Z2394 63),Z3708⟩,⟨Z543,Z1756,Z2753,Z3918⟩,⟨Z776,Z2025,(R u121 Z2942 121),Z4122⟩,⟨(R u21 Z1083 21),Z2256,Z3322,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1169 85),Z2325,Z3439⟩,⟨(R u1 Z421 1),Z1500,Z2468,Z3764⟩,⟨Z613,(R u101 Z1889 101),(R u63 Z2811 63),Z3953⟩,⟨Z816,(R u121 Z2093 121),(R u92 Z3094 92),Z816⟩⟩,⟨⟨(R u65 Z125 65),Z1218,Z2353,Z3569⟩,⟨Z473,Z1544,Z2560,Z3861⟩,⟨Z698,(R u101 Z1937 101),Z2887,Z4023⟩,⟨Z928,Z2154,(R (R Z3181 u58 58) u64 64),Z928⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z1310 u28 28) u58 58),Z2374,Z3661⟩,⟨Z505,(R u32 Z1609 32),(R Z2644 u116 116),Z3886⟩,⟨Z751,(R u101 Z1986 101),(R u121 Z2930 121),(R (R Z4105 u36 36) u100 100)⟩,⟨(R Z1038 u116 116),Z2205,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z1038 u116 116)⟩⟩,⟨⟨Z344,(R u92 (R u91 Z1423 91) 92),(R u63 Z2402 63),Z3715⟩,⟨(R u91 Z548 91),(R (R Z1760 u97 97) u100 100),Z2770,(R (R Z3928 u36 36) u100 100)⟩,⟨(R u32 Z785 32),Z2045,(R u121 Z2973 121),Z4129⟩,⟨(R u85 Z1106 85),Z2265,Z3328,(R u85 Z1106 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
