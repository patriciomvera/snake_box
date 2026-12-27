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
private def s2639297 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 57349) (lf 57349)) (node (lf 88521357631641) (lf 15301697636) (lf 88521357631641) (lf 88521357631641)) (lf 745551) (lf 1108016365720617126)) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (lf 483373) (lf 132506252353681) (lf 1080995317913600174)) (node (node (lf 10182836931262867980292) (lf 126454307012636) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1466419) (lf 1117015867454570648) (lf 1024123)) (node (node (lf 981886983952629915) (lf 117659824472116) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100906021045) (lf 6376054863) (lf 3326229))) (node (node (node (lf 873787397950718084) (lf 3391829) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368227) (lf 136355548954736) (lf 1368227) (lf 1368227)) (lf 6241755205) (lf 8120999977)) (node (node (lf 87420906365063) (lf 3441023) (lf 87420906365063) (lf 87420906365063)) (lf 7315234853) (lf 8043744303020015894674) (lf 1153054011731837104)) (node (node (lf 117110136348821) (lf 126454441230366) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136010772) (lf 1810525) (lf 139105067049149)) (node (node (lf 103914654638235) (lf 15033983072) (lf 103914654638235) (lf 103914654638235)) (lf 21475229728) (lf 1843297) (lf 3490079))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (lf 125905424130181) (lf 7449731143) (lf 2056427)) (node (node (lf 114910844559503) (lf 138548129792016) (lf 114910844559503) (lf 114910844559503)) (lf 7449468967) (lf 1761367) (lf 2056439)) (node (node (lf 118207768879239) (lf 14362001443) (lf 118207768879239) (lf 118207768879239)) (lf 16711491737) (lf 105181121531399715726917660) (lf 141304224751857)) (node (node (lf 1302559) (lf 15301640264) (lf 1302559) (lf 1302559)) (lf 55531042021381) (lf 9445746397716005126304) (lf 3260715))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (lf 127005338427527) (lf 1712209) (lf 139104127393965)) (node (node (lf 10134659219) (lf 1925272) (lf 10134659219) (lf 10134659219)) (lf 7583703087) (lf 9076798002144061571222) (lf 16980549845)) (node (node (lf 1269787) (lf 13087604776) (lf 1269787) (lf 1269787)) (lf 9224227824150620029082) (lf 139103053717661) (lf 3318163)) (node (node (lf 7010483411371519295630) (lf 123159664394326) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 98531217821735768159698950) (lf 1099008066820260036) (lf 3391803)))) (node (node (node (node (lf 548871) (lf 3408201) (lf 548871) (lf 548871)) (node (lf 123705863954585) (lf 138553766936676) (lf 123705863954585) (lf 123705863954585)) (lf 1679555) (lf 6913040457)) (node (node (lf 9887797121271134814221) (lf 3506553) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1532077) (lf 1728595) (lf 7584210993)) (node (node (lf 99516071190675) (lf 138548935098396) (lf 99516071190675) (lf 99516071190675)) (lf 417811) (lf 6376087579) (lf 1007675)) (node (node (lf 18143888236565) (lf 12080472116) (lf 18143888236565) (lf 18143888236565)) (lf 139100905971869) (lf 123710025195735) (lf 3293463))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (lf 29140078370853) (lf 14832771277) (lf 7583899689)) (node (node (lf 96217938911367) (lf 85771570872336) (lf 96217938911367) (lf 96217938911367)) (lf 11879686285) (lf 1531274456545771588) (lf 1153054011597390000)) (node (node (lf 2080563219) (lf 138549069316126) (lf 2080563219) (lf 2080563219)) (lf 103915996995749) (lf 68725718605909) (lf 141304224522429)) (node (node (lf 121506572230797) (lf 15436636262) (lf 121506572230797) (lf 121506572230797)) (lf 581699) (lf 1585320401457348640) (lf 3227941))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1543577607) (lf 1543577607)) (lf 8412490009117514285188) (lf 100949364644900102929432590) (lf 68727060930605)) (node (node (lf 6493974569610265067656) (lf 1335448) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702671) (lf 1540282755446358038) (lf 2056419)) (node (node (lf 84122774184073) (lf 15301640227) (lf 84122774184073) (lf 84122774184073)) (lf 4094124083) (lf 123709890977949) (lf 141304157634800)) (node (node (lf 10551960966121102983182) (lf 16107044936) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 125907840311429) (lf 6913040483) (lf 3375413))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (lf 26940786663461) (lf 53331750395977) (lf 1957999)) (node (node (lf 12013723795) (lf 86871887822876) (lf 12013723795) (lf 12013723795)) (lf 7583703081) (lf 123709622509781) (lf 16443416757)) (node (node (lf 10404369013426501156891) (lf 123156577386536) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8389107771) (lf 9298167940976811278492) (lf 3416479)) (node (node (lf 8191210140627843072142) (lf 15772336214) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 127008023044231) (lf 9003074083391570215076) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 123705863938193) (lf 136354877866086) (lf 123705863938193) (lf 123705863938193)) (lf 1794255) (lf 7584145449)) (node (node (lf 95118293082253) (lf 3375485) (lf 95118293082253) (lf 95118293082253)) (lf 1925295) (lf 6107619411) (lf 141303419363565)) (node (node (lf 86321931657349) (lf 98966650126366) (lf 86321931657349) (lf 86321931657349)) (lf 837768498751226002) (lf 16846135515) (lf 1135045110511911098)) (node (node (lf 33537319477269) (lf 138550545711156) (lf 33537319477269) (lf 33537319477269)) (lf 1135011022429847708) (lf 123710025097375) (lf 3277083))) (node (node (node (lf 78582687194285503361908741) (lf 3539287) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894341157) (lf 15906480325) (lf 1925227)) (node (node (lf 927837190414786694) (lf 9664225296) (lf 927837190414786694) (lf 927837190414786694)) (lf 12684992653) (lf 1531274456545656852) (lf 811059)) (node (node (lf 47830836371463) (lf 12080930868) (lf 47830836371463) (lf 47830836371463)) (lf 170427658059798) (lf 53332555767837) (lf 9445872513900345000124)) (node (node (lf 121506572181645) (lf 16107724912) (lf 121506572181645) (lf 121506572181645)) (lf 1630403) (lf 123710025212065) (lf 3309863))) (node (node (node (lf 2617434119) (lf 3342691) (lf 2617434119) (lf 2617434119)) (lf 2751782919) (lf 14027448463) (lf 132507057823949)) (node (node (lf 7674638256168252850312) (lf 1597592) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452263) (lf 119311441748167) (lf 1859763)) (node (node (lf 14563877015) (lf 16107044899) (lf 14563877015) (lf 14563877015)) (lf 12685107379) (lf 123709890928845) (lf 3162371)) (node (node (lf 105014166282395) (lf 123159530176596) (lf 105014166282395) (lf 105014166282395)) (lf 1026932878448541828) (lf 7315693667) (lf 3522869))) (node (node (node (lf 84122371432583) (lf 3482023) (lf 84122371432583) (lf 84122371432583)) (lf 10920688686960707141640) (lf 62128917192721) (lf 7449927759)) (node (node (lf 1220629) (lf 98966515908636) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 123709622509721) (lf 2039929)) (node (node (lf 102815008792731) (lf 15771959336) (lf 102815008792731) (lf 102815008792731)) (lf 8389107765) (lf 6510338139) (lf 3383707)) (node (node (lf 2214846493) (lf 125359358771296) (lf 2214846493) (lf 2214846493)) (lf 4899528773) (lf 6912794663) (lf 3473729)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 16643981419) (lf 319523) (lf 319523)) (lf 1053962173398220994) (lf 8121098341)) (node (node (lf 918828891648401540) (lf 3539325) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288703013) (lf 14295916691) (lf 141303419347153)) (node (node (lf 117108257235077) (lf 116558836432926) (lf 117108257235077) (lf 117108257235077)) (lf 11363464594523139899412) (lf 14967070875) (lf 1711436586065559612)) (node (node (lf 85837127663781805736280084) (lf 14228676692) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4094042145) (lf 1008928926708973726) (lf 3490077))) (node (node (node (lf 10000375941) (lf 3342685) (lf 10000375941) (lf 10000375941)) (lf 95119098552453) (lf 1695823) (lf 1007723)) (node (node (lf 82209907356971112272592904) (lf 125353990062096) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1433647) (lf 9003002018649834406036) (lf 2056437)) (node (node (lf 87421443301523) (lf 589859) (lf 87421443301523) (lf 87421443301523)) (lf 20804059158) (lf 68725718556749) (lf 210014909087838)) (node (node (lf 8117414157133615939732) (lf 16913031292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 46734412161093) (lf 123709890961617) (lf 3522857))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (lf 88859811084653856798556166) (lf 16040845519) (lf 132507057627309)) (node (node (lf 1812111379) (lf 15033630816) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715618958) (lf 122609976533143) (lf 16712114405)) (node (node (lf 10805780617) (lf 16912449571) (lf 10805780617) (lf 10805780617)) (lf 12819325083) (lf 123709890863261) (lf 3227907)) (node (node (lf 122606218076303) (lf 15772319828) (lf 122606218076303) (lf 122606218076303)) (lf 47833655336967) (lf 7315693637) (lf 3473719))) (node (node (node (lf 92918464454789) (lf 3506547) (lf 92918464454789) (lf 92918464454789)) (lf 11879653541) (lf 132505178595473) (lf 132507192058063)) (node (node (lf 29139004465157) (lf 116558702215196) (lf 29139004465157) (lf 29139004465157)) (lf 132503030833297) (lf 136903762026649) (lf 17249018101)) (node (node (lf 120407194820755) (lf 12080144436) (lf 120407194820755) (lf 120407194820755)) (lf 68723570810925) (lf 6510338127) (lf 3391763)) (node (node (lf 2214830097) (lf 131956428636256) (lf 2214830097) (lf 2214830097)) (lf 647245) (lf 1108016365720846534) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 88521357631633) (lf 15772450916) (lf 88521357631633) (lf 88521357631633)) (lf 745539) (lf 9076870067985174806694)) (node (node (lf 24740957921293) (lf 3424633) (lf 24740957921293) (lf 24740957921293)) (lf 483375) (lf 1080987069898670284) (lf 1076488969238724782)) (node (node (lf 10182981046450943836164) (lf 15771861020) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 434227) (lf 1117015867454554264) (lf 8389615707)) (node (node (lf 981886983818403986) (lf 123157382692916) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021021) (lf 6376054815) (lf 3211543))) (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 138554572243056) (lf 1466531) (lf 1466531)) (lf 7315497029) (lf 6778593321)) (node (node (lf 113809185431687) (lf 3506559) (lf 113809185431687) (lf 113809185431687)) (lf 7315365933) (lf 1744981) (lf 1085498367919390896)) (node (node (lf 6641530511650192507012) (lf 15771877406) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12685058227) (lf 53332555817045) (lf 141304224719037)) (node (node (lf 103914386186389) (lf 15301640259) (lf 103914386186389) (lf 103914386186389)) (lf 175925887369248) (lf 53332690051153) (lf 3522847))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 5302181903) (lf 1941613)) (node (node (lf 114908697043081) (lf 10470227996) (lf 114908697043081) (lf 114908697043081)) (lf 7449468943) (lf 52232641470487) (lf 2023651)) (node (node (lf 118208171532435) (lf 14362632278) (lf 118208171532435) (lf 118208171532435)) (lf 12080971928) (lf 105181121517887267174711324) (lf 141304224751841)) (node (node (lf 18144022454295) (lf 15435874376) (lf 18144022454295) (lf 18144022454295)) (lf 97926681079912863791333380) (lf 9445746397715736690848) (lf 3309867))) (node (node (node (lf 13355835527) (lf 3211631) (lf 13355835527) (lf 13355835527)) (lf 783718705347707014) (lf 53331750412361) (lf 8855504637150434525356)) (node (node (lf 10403094675) (lf 16107372656) (lf 10403094675) (lf 10403094675)) (lf 3288703017) (lf 9076770979996205891734) (lf 16980549813)) (node (node (lf 32437673631771) (lf 11274879016) (lf 32437673631771) (lf 32437673631771)) (lf 1548349) (lf 139103053652125) (lf 3326211)) (node (node (lf 8191075032088930599054) (lf 125358687682646) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 127008023109831) (lf 1099008066820260004) (lf 3440955)))) (node (node (node (node (lf 548883) (lf 3424585) (lf 548883) (lf 548883)) (node (lf 123705863954577) (lf 15435915366) (lf 123705863954577) (lf 123705863954577)) (lf 1794253) (lf 6913040425)) (node (node (lf 86321394720901) (lf 3539321) (lf 86321394720901) (lf 86321394720901)) (lf 1925293) (lf 5839167571) (lf 62129856716849)) (node (node (lf 117108257235091) (lf 10603487262) (lf 117108257235091) (lf 117108257235091)) (lf 12550840499) (lf 104576584825608357357961242) (lf 16980599003)) (node (node (lf 51129505521691) (lf 15772057652) (lf 51129505521691) (lf 51129505521691)) (lf 139100905906333) (lf 123710025195679) (lf 3326231))) (node (node (node (lf 2483200005) (lf 3408215) (lf 2483200005) (lf 2483200005)) (lf 29139809902597) (lf 15906513101) (lf 8120770601)) (node (node (lf 113810124955783) (lf 86871082516496) (lf 113810124955783) (lf 113810124955783)) (lf 12684992677) (lf 1531274456545771540) (lf 1007715)) (node (node (lf 47830836371475) (lf 11274616867) (lf 47830836371475) (lf 47830836371475)) (lf 12685058213) (lf 68725718605853) (lf 139104127525053)) (node (node (lf 121508719730843) (lf 876611) (lf 121508719730843) (lf 121508719730843)) (lf 680003) (lf 12986944728738600452128) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3195235) (lf 4764803079) (lf 4764803079)) (lf 8412526040113556504708) (lf 14027448519) (lf 110016382146554406048989228)) (node (node (lf 7674566190327676371080) (lf 11275534376) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040468655) (lf 1540278906820018198) (lf 2056403)) (node (node (lf 10268893333) (lf 15302156388) (lf 10268893333) (lf 10268893333)) (lf 8254890043) (lf 139103053766869) (lf 141304157634784)) (node (node (lf 10551960966121102950414) (lf 16643981384) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 125908377182341) (lf 106993846205060452603936802) (lf 3391797))) (node (node (node (lf 7305658333200028598407) (lf 3309935) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670247) (lf 44535388905489) (lf 7584211047)) (node (node (lf 12013756563) (lf 10469269532) (lf 12013756563) (lf 12013756563)) (lf 7583703057) (lf 136903762043093) (lf 16712130791)) (node (node (lf 10404369013426366930962) (lf 125355600674856) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723570860085) (lf 9298167940976408625308) (lf 3449251)) (node (node (lf 8191210140077751713934) (lf 131955757547606) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1035945575865442498) (lf 1099008066820014244) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 123705863905425) (lf 138553901154406) (lf 123705863905425) (lf 123705863905425)) (lf 1925327) (lf 8121016393)) (node (node (lf 112710479126669) (lf 3391869) (lf 112710479126669) (lf 112710479126669)) (lf 1532067) (lf 5839151123) (lf 132507192107217)) (node (node (lf 99516339658901) (lf 10603749406) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 14832853147) (lf 2072701)) (node (node (lf 51129505521685) (lf 589891) (lf 51129505521685) (lf 51129505521685)) (lf 12819316910) (lf 122610245099679) (lf 3326235))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (lf 55528894275589) (lf 13758931085) (lf 893035)) (node (node (lf 927837191354310790) (lf 9664266256) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906349229) (lf 117112149942421) (lf 679987)) (node (node (lf 5838725143) (lf 548899) (lf 5838725143) (lf 5838725143)) (lf 20804157478) (lf 68725987057741) (lf 9445872513899808129212)) (node (node (lf 121508719730829) (lf 16643981379) (lf 121508719730829) (lf 121508719730829)) (lf 1728707) (lf 123710025179345) (lf 3326247))) (node (node (node (lf 4764917767) (lf 3391845) (lf 4764917767) (lf 4764917767)) (lf 6912548903) (lf 14966972615) (lf 132507057823917)) (node (node (lf 7674638256168252833928) (lf 1245256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226767) (lf 122610110881991) (lf 1728691)) (node (node (lf 10805780629) (lf 16107462768) (lf 10805780629) (lf 10805780629)) (lf 12685107355) (lf 139103322218709) (lf 3187075)) (node (node (lf 87421577519247) (lf 125358553464916) (lf 87421577519247) (lf 87421577519247)) (lf 1630279) (lf 6778806341) (lf 3359031))) (node (node (node (lf 92918464454791) (lf 3539313) (lf 92918464454791) (lf 92918464454791)) (lf 11342766245) (lf 101553901350691461298487368) (lf 7449927727)) (node (node (lf 29139004465171) (lf 10469531676) (lf 29139004465171) (lf 29139004465171)) (lf 132503030849681) (lf 136903762043033) (lf 3080313)) (node (node (lf 120407194837147) (lf 131952670539816) (lf 120407194837147) (lf 120407194837147)) (lf 4094009373) (lf 53332690001999) (lf 3293453)) (node (node (lf 53328528793629) (lf 126458870415456) (lf 53328528793629) (lf 53328528793629)) (lf 5436416071) (lf 61029808136231) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 16644923512) (lf 417827) (lf 417827)) (lf 1679437) (lf 7584129097)) (node (node (lf 918828892453707908) (lf 3359103) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094042157) (lf 14698602707) (lf 141303419347121)) (node (node (lf 117110136316053) (lf 117658348077086) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674136125476) (lf 14698569883) (lf 14020088513050138345532)) (node (node (lf 85837127663781805736230924) (lf 14362001475) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 175925887369248) (lf 1008928926708908190) (lf 3522845))) (node (node (node (lf 11074117765) (lf 3211615) (lf 11074117765) (lf 11074117765)) (lf 125905692598437) (lf 5436465223) (lf 1941739)) (node (node (lf 82209907429028706310520840) (lf 126453501706256) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 3288719399) (lf 9002984002601856041108) (lf 2007267)) (node (node (lf 118207768879251) (lf 1335368) (lf 118207768879251) (lf 118207768879251)) (lf 12148088985) (lf 68725718556701) (lf 25636585582)) (node (node (lf 8117414157133615939724) (lf 14227767368) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 55531042054213) (lf 9445746397716005191888) (lf 3162411))) (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (lf 96218610196615) (lf 14966972559) (lf 139104127590605)) (node (node (lf 1812127763) (lf 15302066276) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 135804653068439) (lf 16712114389)) (node (node (lf 14563942553) (lf 16912769148) (lf 14563942553) (lf 14563942553)) (lf 16845889723) (lf 139103322218653) (lf 3252619)) (node (node (lf 105014031999119) (lf 131955623329876) (lf 105014031999119) (lf 105014031999119)) (lf 56630687948871) (lf 6778560549) (lf 3506487))) (node (node (node (lf 92919001325701) (lf 3539315) (lf 92919001325701) (lf 92919001325701)) (lf 11342749833) (lf 132506252353741) (lf 132507192058031)) (node (node (lf 46731190509573) (lf 117658213859356) (lf 46731190509573) (lf 46731190509573)) (lf 132503030800529) (lf 136904298930329) (lf 17249018073)) (node (node (lf 120409073901723) (lf 13087703092) (lf 120409073901723) (lf 120409073901723)) (lf 68723570810909) (lf 6510338079) (lf 3178773)) (node (node (lf 6509830173) (lf 136354475212896) (lf 6509830173) (lf 6509830173)) (lf 630851) (lf 1108016365720846502) (lf 3227973))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 548869) (lf 548869)) (node (lf 123705863954589) (lf 131956697071716) (lf 123705863954589) (lf 123705863954589)) (lf 12175328519692063703106) (lf 7584145509)) (node (node (lf 42333143965709) (lf 3449251) (lf 42333143965709) (lf 42333143965709)) (lf 10994736881380318609442) (lf 1008921229322190992) (lf 1974385)) (node (node (lf 10182981059645083369476) (lf 131951865233436) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 3959857203) (lf 1794139) (lf 8389615675)) (node (node (lf 981886983952621714) (lf 125356405981236) (lf 981886983952621714) (lf 981886983952621714)) (lf 103915996946589) (lf 6375989279) (lf 3227927))) (node (node (node (lf 872488965) (lf 3490133) (lf 872488965) (lf 872488965)) (node (lf 1859747) (lf 138555109113976) (lf 1859747) (lf 1859747)) (lf 7315628109) (lf 8121098313)) (node (node (lf 96217938927759) (lf 3539327) (lf 96217938927759) (lf 96217938927759)) (lf 11879686309) (lf 51132995624981) (lf 9445818464107209818288)) (node (node (lf 7822230220957683957892) (lf 131951999451166) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12148170917) (lf 68725987057755) (lf 141304224653533)) (node (node (lf 121506572230805) (lf 15302418532) (lf 121506572230805) (lf 121506572230805)) (lf 1597507) (lf 53332690051105) (lf 3244321))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229436549) (lf 7449862223) (lf 68727060930661)) (node (node (lf 114910844559501) (lf 10604445726) (lf 114910844559501) (lf 114910844559501)) (lf 11879702695) (lf 52232641372183) (lf 2023635)) (node (node (lf 118208171532423) (lf 15033172003) (lf 118208171532423) (lf 118208171532423)) (lf 16644473000) (lf 123709890978005) (lf 141304224686305)) (node (node (lf 52229017165847) (lf 876616) (lf 52229017165847) (lf 52229017165847)) (lf 125908377247941) (lf 9445746396616225063072) (lf 3326251))) (node (node (node (lf 11208417415) (lf 3244399) (lf 11208417415) (lf 11208417415)) (lf 1035923583015338118) (lf 62127843434569) (lf 9298240007368015970476)) (node (node (lf 12013707411) (lf 16644243576) (lf 12013707411) (lf 12013707411)) (lf 7583703085) (lf 9076798002144061472918) (lf 16443547861)) (node (node (lf 50029859676187) (lf 116559507521576) (lf 50029859676187) (lf 50029859676187)) (lf 4094124085) (lf 9298167940976811344076) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 126458199326806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 118211393151111) (lf 1062975421309026468) (lf 3522875)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490121) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521223381137) (lf 15772467302) (lf 88521223381137) (lf 88521223381137)) (lf 1925325) (lf 8121098343)) (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (lf 1433763) (lf 6107603027) (lf 7584194609)) (node (node (lf 99516339626131) (lf 10940039198) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 14967087323) (lf 16980598971)) (node (node (lf 33537051025429) (lf 131953475846196) (lf 33537051025429) (lf 33537051025429)) (lf 851282596235411612) (lf 123710025162959) (lf 3162395))) (node (node (node (lf 4630683653) (lf 3424599) (lf 4630683653) (lf 4630683653)) (lf 55528894308389) (lf 14027432077) (lf 13282196226605658701896)) (node (node (lf 113811198828687) (lf 92368640737296) (lf 113811198828687) (lf 113811198828687)) (lf 11611185293) (lf 1531270608053633044) (lf 1007699)) (node (node (lf 5838659603) (lf 11275624488) (lf 5838659603) (lf 5838659603)) (lf 9002857884217955877012) (lf 53332555767885) (lf 9445872513900345131228)) (node (node (lf 103914654638229) (lf 1925187) (lf 103914654638229) (lf 103914654638229)) (lf 811075) (lf 1585320401457250336) (lf 3211559))) (node (node (node (lf 1543626759) (lf 3228003) (lf 1543626759) (lf 1543626759)) (lf 1368103) (lf 14966989007) (lf 110016824881924623630434348)) (node (node (lf 7674638247921714299016) (lf 12080840756) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819226791) (lf 1540282755446259734) (lf 2056371)) (node (node (lf 10805780631) (lf 15436374118) (lf 10805780631) (lf 10805780631)) (lf 11585104750433446281242) (lf 121510733455517) (lf 141304157569248)) (node (node (lf 88521357615255) (lf 16912449608) (lf 88521357615255) (lf 88521357615255)) (lf 1026937276964839618) (lf 15504023779) (lf 3424565))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (lf 3288670245) (lf 62128917192777) (lf 7584211023)) (node (node (lf 14161240211) (lf 10940022812) (lf 14161240211) (lf 14161240211)) (lf 91882494582086001678942224) (lf 119311441764505) (lf 16712130775)) (node (node (lf 10404369013426501148690) (lf 126455112319016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4094074925) (lf 1826911) (lf 3514795)) (node (node (lf 1318945) (lf 136353804124246) (lf 1318945) (lf 1318945)) (lf 963883583311200390) (lf 1892455) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 725166411895472272) (lf 16107044971) (lf 725166411895472272) (lf 725166411895472272)) (lf 1794243) (lf 8121016361)) (node (node (lf 95118293049477) (lf 3416479) (lf 95118293049477) (lf 95118293049477)) (lf 1925307) (lf 14430150867) (lf 132507192107185)) (node (node (lf 117108525703317) (lf 13087522846) (lf 117108525703317) (lf 117108525703317)) (lf 33538661834773) (lf 14967070931) (lf 1711436586065690716)) (node (node (lf 51131384569877) (lf 1597512) (lf 51131384569877) (lf 51131384569877)) (lf 12819316894) (lf 122609976598687) (lf 3391773))) (node (node (node (lf 11074084997) (lf 3178845) (lf 11074084997) (lf 11074084997)) (lf 88255274378863047984037892) (lf 15906611405) (lf 909419)) (node (node (lf 44533509398543) (lf 116557896908816) (lf 44533509398543) (lf 44533509398543)) (lf 15906218125) (lf 9003002018649834406084) (lf 1666398938913718322)) (node (node (lf 5838659591) (lf 1335363) (lf 5838659591) (lf 5838659591)) (lf 20804157462) (lf 53332555702301) (lf 9335178535360133824700)) (node (node (lf 6936696433977169445004) (lf 16644595832) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1859779) (lf 123710025113761) (lf 3375401))) (node (node (node (lf 4765048839) (lf 3211625) (lf 4765048839) (lf 4765048839)) (lf 6912598055) (lf 16040714439) (lf 139104396091597)) (node (node (lf 1204243) (lf 14228324436) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 119311441649815) (lf 9224480056518695862450)) (node (node (lf 10268876937) (lf 16643981347) (lf 10268876937) (lf 10268876937)) (lf 16845873339) (lf 123709890928797) (lf 3195139)) (node (node (lf 122606218076311) (lf 126458065109076) (lf 122606218076311) (lf 122606218076311)) (lf 47834058006599) (lf 6778806309) (lf 3408183))) (node (node (node (lf 92919001325703) (lf 3359091) (lf 92919001325703) (lf 92919001325703)) (lf 11879653543) (lf 132506252353743) (lf 7449731119)) (node (node (lf 46731190509587) (lf 13087506460) (lf 46731190509587) (lf 46731190509587)) (lf 97318390276241) (lf 136904298930389) (lf 17249018103)) (node (node (lf 102814874558611) (lf 136350717116456) (lf 102814874558611) (lf 102814874558611)) (lf 8389107757) (lf 6510338135) (lf 3211535)) (node (node (lf 2214846481) (lf 15033262176) (lf 2214846481) (lf 2214846481)) (lf 4899528713) (lf 127008828350631) (lf 3522881)))) (node (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 811043) (lf 16912449643) (lf 811043) (lf 811043)) (lf 5436448837) (lf 7584129065)) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (lf 7315267629) (lf 14430134419) (lf 132507057660081)) (node (node (lf 99516339626117) (lf 123155906297886) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674136125460) (lf 16846119067) (lf 1711436585126035516)) (node (node (lf 88521223397525) (lf 14362894422) (lf 88521223397525) (lf 88521223397525)) (lf 21475328048) (lf 1008928926440472734) (lf 3359007))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (lf 99517145063557) (lf 7449747535) (lf 1958123)) (node (node (lf 114908697059469) (lf 131951059927056) (lf 114908697059469) (lf 114908697059469)) (lf 3288719375) (lf 9003002017000365523092) (lf 2007251)) (node (node (lf 87421443301511) (lf 14227767331) (lf 87421443301511) (lf 87421443301511)) (lf 16711590057) (lf 68725718491165) (lf 25636585566)) (node (node (lf 8117414155484147122316) (lf 14362001480) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 46734143692805) (lf 8302034753247350751392) (lf 3195179))) (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (lf 127005338443943) (lf 16040714383) (lf 139104127590573)) (node (node (lf 3422740499) (lf 15436284006) (lf 3422740499) (lf 3422740499)) (lf 3288719401) (lf 9076798002144061571270) (lf 16712114357)) (node (node (lf 14563877001) (lf 98967321215016) (lf 14563877001) (lf 14563877001)) (lf 12550824091) (lf 139103053717709) (lf 3260675)) (node (node (lf 122606218043535) (lf 136353669906516) (lf 122606218043535) (lf 122606218043535)) (lf 56630687883271) (lf 13134568224772871192612) (lf 3522871))) (node (node (node (lf 92919001391241) (lf 3252619) (lf 92919001391241) (lf 92919001391241)) (lf 792726454291169416) (lf 123709085556881) (lf 132507191861423)) (node (node (lf 46732801187861) (lf 123155772080156) (lf 46732801187861) (lf 46732801187861)) (lf 797232803100295312) (lf 1117015867454570708) (lf 1153058410315284696)) (node (node (lf 837756402579759250) (lf 12080185396) (lf 837756402579759250) (lf 837756402579759250)) (lf 95509714816837451367415836) (lf 6376087639) (lf 3277077)) (node (node (lf 6509830161) (lf 138553498501216) (lf 6509830161) (lf 6509830161)) (lf 745549) (lf 1071983720075411622) (lf 3260741))))) (node (node (node (node (node (lf 155655) (lf 3375433) (lf 155655) (lf 155655)) (node (lf 88521357598865) (lf 136354743648356) (lf 88521357598865) (lf 88521357598865)) (lf 1695949) (lf 8121016421)) (node (node (lf 9887797121270329483268) (lf 3473785) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433773) (lf 1080978823360118928) (lf 62129856946225)) (node (node (lf 86321931657363) (lf 136349911810076) (lf 86321931657363) (lf 86321931657363)) (lf 483379) (lf 6376104027) (lf 1007707)) (node (node (lf 1286173) (lf 126455917625396) (lf 1286173) (lf 1286173)) (lf 139100905971885) (lf 105784551419033653416149022) (lf 3277079))) (node (node (node (lf 1409359877) (lf 3539285) (lf 1409359877) (lf 1409359877)) (lf 1351717) (lf 14027432133) (lf 8121098281)) (node (node (lf 113810124972175) (lf 10201726992) (lf 113810124972175) (lf 113810124972175)) (lf 12685025453) (lf 51132995510293) (lf 1153054011731607728)) (node (node (lf 1237015) (lf 136350046027806) (lf 1237015) (lf 1237015)) (lf 12148170901) (lf 53332555816989) (lf 141304224653501)) (node (node (lf 103914386186381) (lf 15435874371) (lf 103914386186381) (lf 103914386186381)) (lf 565315) (lf 1585320401457348688) (lf 3178789))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (lf 6641602578041397330052) (lf 7449731087) (lf 68727060930637)) (node (node (lf 114909770817673) (lf 1245219) (lf 114909770817673) (lf 114909770817673)) (lf 12819243183) (lf 1540282755446358086) (lf 2023603)) (node (node (lf 711652314142883974) (lf 15033720928) (lf 711652314142883974) (lf 711652314142883974)) (lf 16644374680) (lf 139103322218715) (lf 141303956250849)) (node (node (lf 10551960966121102983190) (lf 1925192) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 117111747289221) (lf 1859683) (lf 3178801))) (node (node (node (lf 13355901063) (lf 3260783) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 53331750412305) (lf 9298226494919463764140)) (node (node (lf 10403111059) (lf 16912679036) (lf 10403111059) (lf 10403111059)) (lf 3288670225) (lf 9076798001593970114710) (lf 16443547829)) (node (node (lf 10404224882845128286226) (lf 117659019165736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094124061) (lf 9298167940976811344028) (lf 3375365)) (node (node (lf 8191210140627843104910) (lf 14362173526) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 127007486173319) (lf 1099004218327990436) (lf 3277117)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 123705863938201) (lf 131956831289446) (lf 123705863938201) (lf 123705863938201)) (lf 1695939) (lf 7584145481)) (node (node (lf 112709673787525) (lf 3219847) (lf 112709673787525) (lf 112709673787525)) (lf 1532079) (lf 5704933395) (lf 13577312605488510795824)) (node (node (lf 117108525670547) (lf 92369580261406) (lf 117108525670547) (lf 117108525670547)) (lf 12550824083) (lf 14832853203) (lf 16846119099)) (node (node (lf 51129237069845) (lf 136351522422836) (lf 51129237069845) (lf 51129237069845)) (lf 1135011022429913260) (lf 123710025162911) (lf 3244315))) (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (lf 29140078338053) (lf 14832738501) (lf 13282196226605658701864)) (node (node (lf 783713206245908614) (lf 98965710602256) (lf 783713206245908614) (lf 783713206245908614)) (lf 15906218149) (lf 12544200348022960848916) (lf 1007667)) (node (node (lf 2080563207) (lf 12080021539) (lf 2080563207) (lf 2080563207)) (lf 3422871575) (lf 68725987057749) (lf 9445872513900345131196)) (node (node (lf 103914386137229) (lf 16107044931) (lf 103914386137229) (lf 103914386137229)) (lf 1614019) (lf 1585320401323032608) (lf 3227943))) (node (node (node (lf 4764852231) (lf 3309923) (lf 4764852231) (lf 4764852231)) (lf 3154452519) (lf 16040730831) (lf 139104396091621)) (node (node (lf 7674638256168252850316) (lf 1245251) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11745419407) (lf 12617996332616565440534) (lf 1859795)) (node (node (lf 10268893321) (lf 1925283) (lf 10268893321) (lf 10268893321)) (lf 12819341499) (lf 139103053766813) (lf 141303889133792)) (node (node (lf 88521357615247) (lf 117661971955796) (lf 88521357615247) (lf 88521357615247)) (lf 954875284410613892) (lf 1876069) (lf 3506485))) (node (node (node (lf 40134925950981) (lf 3457393) (lf 40134925950981) (lf 40134925950981)) (lf 3288670217) (lf 53331750363153) (lf 7584210991)) (node (node (lf 7748434236364146507923) (lf 92369446043676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524493969) (lf 136904298930391) (lf 16577781975)) (node (node (lf 87421711769747) (lf 11275165736) (lf 87421711769747) (lf 87421711769747)) (lf 4094074909) (lf 53332690034775) (lf 3547567)) (node (node (lf 18144022470673) (lf 138552827412566) (lf 18144022470673) (lf 18144022470673)) (lf 1035941177349128326) (lf 7449927719) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 16108052592) (lf 303139) (lf 303139)) (lf 1925339) (lf 6912811049)) (node (node (lf 112710479093893) (lf 3441021) (lf 112710479093893) (lf 112710479093893)) (lf 1053944579064430754) (lf 14698586323) (lf 141303419363537)) (node (node (lf 99516071190661) (lf 10603790366) (lf 99516071190661) (lf 99516071190661)) (lf 33538661720085) (lf 16846151899) (lf 1711436586065690684)) (node (node (lf 85837127537679366701088780) (lf 14227767363) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12819218590) (lf 1008928926708973774) (lf 3440925))) (node (node (node (lf 13221568645) (lf 3277149) (lf 13221568645) (lf 13221568645)) (lf 99517413531813) (lf 15906480269) (lf 876643)) (node (node (lf 26940249612297) (lf 117657408552976) (lf 26940249612297) (lf 26940249612297)) (lf 8707709976289488437388) (lf 8117540287063797563540) (lf 2023669)) (node (node (lf 10256777031044682629126) (lf 1597603) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 170427658059798) (lf 68725987057693) (lf 9445872510601273245884)) (node (node (lf 8117288054694580748428) (lf 16912449603) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1613893) (lf 141302345490593) (lf 3457321))) (node (node (node (lf 9597689991) (lf 3228009) (lf 9597689991) (lf 9597689991)) (lf 6912532487) (lf 13893165199) (lf 139104396091565)) (node (node (lf 1543675923) (lf 14362542166) (lf 1543675923) (lf 1543675923)) (lf 16040452239) (lf 122609976631495) (lf 16980582645)) (node (node (lf 119307280490633) (lf 16644333688) (lf 119307280490633) (lf 119307280490633)) (lf 12819325107) (lf 139103322218701) (lf 3219847)) (node (node (lf 105014032031887) (lf 14227955796) (lf 105014032031887) (lf 105014032031887)) (lf 56630687899719) (lf 59930162520101) (lf 3424567))) (node (node (node (lf 84122371432581) (lf 3391859) (lf 84122371432581) (lf 84122371432581)) (lf 11342766217) (lf 123709085573265) (lf 110620845065368920025317422)) (node (node (lf 46732801122323) (lf 10469572636) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833321) (lf 123709622493337) (lf 16712130777)) (node (node (lf 120407060603027) (lf 138549740404776) (lf 120407060603027) (lf 120407060603027)) (lf 8389107741) (lf 53332690001951) (lf 3522833)) (node (node (lf 6509830175) (lf 15772418144) (lf 6509830175) (lf 6509830175)) (lf 12101424440460528091144) (lf 131407143297191) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 16913358972) (lf 1351843) (lf 1351843)) (lf 6241787981) (lf 8121000009)) (node (node (lf 9961593105863934074886) (lf 3408255) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4094009381) (lf 14698569875) (lf 1153054011731837136)) (node (node (lf 117108525670533) (lf 125354929586206) (lf 117108525670533) (lf 117108525670533)) (lf 1387137825643986964) (lf 9224371956933029675162) (lf 141304224768221)) (node (node (lf 88521223397517) (lf 15033172035) (lf 88521223397517) (lf 88521223397517)) (lf 21475328032) (lf 1004422578034032798) (lf 3440927))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (lf 125906229469349) (lf 5436465167) (lf 1925347)) (node (node (lf 114908697059465) (lf 136349106503696) (lf 114908697059465) (lf 114908697059465)) (lf 7449485359) (lf 9003002018649834291348) (lf 2007219)) (node (node (lf 118208171548823) (lf 14228414548) (lf 118208171548823) (lf 118208171548823)) (lf 16711590041) (lf 105180088500219139439820828) (lf 25636487262)) (node (node (lf 8117414157133615890572) (lf 15033172040) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 55531042086981) (lf 9445746397716005191840) (lf 3244331))) (node (node (node (lf 10134610055) (lf 3309933) (lf 10134610055) (lf 10134610055)) (lf 127004935774343) (lf 8781650092566125265038) (lf 130307497500845)) (node (node (lf 82814444134824463330082835) (lf 1245291) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719377) (lf 8191327264458147414166) (lf 16980549861)) (node (node (lf 7969714099905612644488) (lf 11274838056) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16845856923) (lf 121510330736797) (lf 3293443)) (node (node (lf 122608365592727) (lf 138552693194836) (lf 122608365592727) (lf 122608365592727)) (lf 98531217785703672605851654) (lf 130307497435301) (lf 3359035))) (node (node (node (lf 756683911430455428) (lf 3375481) (lf 756683911430455428) (lf 756683911430455428)) (lf 385069) (lf 132505178579089) (lf 131407143362735)) (node (node (lf 46732801122309) (lf 125354795368476) (lf 46732801122309) (lf 46732801122309)) (lf 1080961229026328744) (lf 1008925627905638552) (lf 2056315)) (node (node (lf 981871590655615122) (lf 116560312827956) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665309) (lf 6376087583) (lf 3293461)) (node (node (lf 10625756950164884652048) (lf 126459138850916) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 647235) (lf 1108012517094375590) (lf 3293509))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131a513c1f1073d 0x15844834a2987ae 0x28ae1b1836f0e6a 0x28b603880770041) (w 0x1322517c7010e79 0xab40da4a318916 0x1ab42544a338556 0x1cf251bc715146b)) (q (w 0x19c22f4a398d5a 0xb2c0c2859103d2 0x214a51dc28f058e 0x10cc04c4853912a) (w 0x1cdc35c8732947b 0x1cde44e88288e67 0x28ba51fc89d0fa5 0x22544494a418af6))) (q (q (w 0x17aa522c8411487 0xcca2f2c5e50d76 0x1efc11a8285049e 0x1d643a9875b0f4e) (w 0x1cea2f5c00d0ea2 0x1041e84a478cd6 0x1cb425a84b90c9e 0x292624b86e10e16)) (q (w 0x6760ce80e302f9 0x6dc0df83530309 0x293635783349497 0x22843ed8a4f8e7a) (w 0x20b4417876b0eda 0x16442c5841894a3 0x295635984c894a7 0x12e4020810f0041)))) (q (q (q (w 0x1af425b4a57896a 0x1b2c25c44b7897e 0x2966370872d097f 0x4cc52dc3030669) (w 0x297e187839294bb 0xfba530c48b0955 0x298e26f84e10dde 0x2244532c89d1135)) (q (w 0x29a638c873d14cf 0x82535c7010b06 0x132a536c139027a 0x29c62458a6f8266) (w 0x4cc2c18a510991 0x1b142724a738916 0x226c39f44df89be 0x193c4c244e58ee2))) (q (q (w 0x274a53ac98d1322 0x29de4ed89df0c9e 0x272c53cc4fb137d 0x1e5253ec8d314f7) (w 0x21fa3cac841112a 0x29fe379889b113a 0x1faa540c11b0971 0x207a541c39b09ca)) (q (w 0x1e5a542c829113a 0x1fb23cbc7cd110a 0x223c4084a87912a 0x259427b89689513) (w 0x2a3644e883e9517 0x2a462d68a8f9136 0x21d63b888750d69 0x1bf2549c6d70df9))))) (q (q (q (q (w 0xcfc4ba4a958db6 0x226c39e4a978676 0x1f3254cc7eb0ee2 0x13c44de4a9b910a) (w 0x22544104a9d937e 0x1782550c841153f 0x220c3794aa38c9e 0x2a344144aa58ed6)) (q (w 0x20fa553c4c7151b 0x1dc43e444e589ca 0x211642388449553 0x2ab62d68aab8fe6) (w 0x1ce2557ca870f95 0x22144114ab18e02 0x1db43e7831e9567 0x163c2704ab5904a))) (q (q (w 0x131c3568738956f 0x2aee3b688a29573 0x1cf2421caa51085 0x1c0439d4abd9522) (w 0x25741a0898e957f 0x1ba45404ac1952e 0x8fc50182969503 0x1faa11bc21f046e)) (q (w 0x22043794ac3913a 0x2b1e4108ac58ed2 0xe84564caa50fdd 0x1dc43f583a09597) (w 0x2b3e39d8acd9136 0x782568ca3f0fd5 0xd044774ad38402 0x46c47c4ad5920e)))) (q (q (q (w 0x15d42d54ad791e2 0x2b6e3c1813695b3 0xc7c562cac50f95 0x8040f14add8606) (w 0x2b863e9833295bf 0x16ba571c303063d 0x1e5629881970f2a 0x257218cc3030631)) (q (w 0x2642572c9650236 0x2772573c6dd0dae 0x1cca574c98f0236 0x1d843c44aeb8c9e) (w 0x1e263b687988ec3 0x1e6636b86e113b9 0x1cc439986e114ed 0x1b8c370897e95db))) (q (q (w 0x1f0c41e881695df 0x2ae2578c285080a 0x1cc2221c443088e 0x1d943e24ab986c6) (w 0x225444047c5850a 0x125425c4af38f96 0x2bde51c84c695eb 0x2be61c486e30e61)) (q (w 0x28ba57dcaad0741 0x57a57ec5ab151e 0x21f43c24aff8402 0x44c08a897e8f0b) (w 0x19ac39f4ad795ae 0x158437084b89603 0x15342af84189607 0x2c1e100890e960b)))))) (q (q (q (q (q (w 0x1f2a3c5c7650f15 0x26d40104b09912a 0x1af439849b592ae 0x2c3632a87329617) (w 0xd044e54b0f8ac6 0x211c3e74b1192c6 0x2ad42564b13904a 0x13cc4de4b158606)) (q (w 0x2b0c44d4b179396 0x2c6e566873e9633 0x239a58ec8471049 0x16dc3984b1f8a5e) (w 0x83c100891c9643 0x2c9644288829647 0x2a7c44047ef8fde 0x122c593c6f3095a))) (q (q (w 0x2cae107815e9653 0x1cf2596c58f09bd 0x193c34f4b2f8e0e 0x2cce357873c9663) (w 0x16ea59ac70b0a3d 0x153c20c4b378aae 0x2cee35984ac9673 0x78a3e1c7c30509)) (q (w 0x10bc20c4b3d82e6 0x5dc28f4b3f8a1a 0x19a439f4177893e 0x2d0e51c84c89683) (w 0x2d160a0813b0041 0x243648689150041 0x245609f81410276 0x250c4ce8a6d1235)))) (q (q (q (w 0x2b441cf4915922a 0x2d1e54d889694db 0x225a52bcb0514ad 0x2d1c38c4b05910a) (w 0x2d2e3f6839e9693 0xc745a6c7cb0ed2 0x1c625a8c303169f 0x42c0104b538a6e)) (q (w 0x2abc18e4b558232 0x2d66380871896af 0x246c068814f03d1 0x7b40fe81f7116e) (w 0x2d76380871696b7 0x295c1e385110ad1 0xc6a5afc4bb0972 0x2d7c36a4b4d969a))) (q (q (w 0x52c09d8b450622 0x12ec59f84b896c3 0x1c425aacb55167f 0x2d8e148828f0a2e) (w 0x28b25b2ca670e2d 0xc9c36a4a2d82de 0xc9e1488b63167e 0xcc459fca3f1121)) (q (w 0x14dc09387010e32 0xc9c4618a6306ee 0x239c46a849514ae 0x1382193c2910686) (w 0x2902198c49516aa 0x1fac5aac7711136 0x1c6459f833296cf 0x2da61b88b3f8e02))))) (q (q (q (q (w 0x2dae46a833f12fd 0x12540a58b5f1689 0xc4438f86d4968b 0xcc40a5813b0972) (w 0x15b439e471f892a 0x49c3578a6316bf 0x1f4c44d83390666 0x298e1d087eb0ee2)) (q (w 0x2b82534c70114d1 0x2db63e48ae18ee2 0x1fac1cf4b6f8636 0x444083802096e3) (w 0x29b6536833296e7 0x29b25bac5e311b5 0x7ec1b78b778606 0x2dee543889296f3))) (q (q (w 0xc0c5b44b7d873e 0x2dfe28c859696d3 0x2e060f481e108a6 0x1f74267876f1061) (w 0x2e165ab83a29707 0x29b25c3c70f0da9 0x2d2418d4b8983f6 0x2e362ba84c69717)) (q (w 0xc725c7c7711052 0xc0c5c44b918d66 0x7ac4624b89849a 0x2e56181831c9727) (w 0x825c4c36f1711 0x12e4270804101c2 0x12542888517096a 0x2e265c488cc972f)))) (q (q (q (w 0x49c0f681e91189 0x2e6e1268b689733 0x218a5cec1f71189 0x2e7e33b84051512) (w 0xec41f6849514ad 0x238a52bc0690442 0x20bc57b4ba18c52 0x1f6c3b5876d1142)) (q (w 0x2e8e2ba83330fae 0x295c1f188d70606 0xf4c4668b891186 0x2e2636d88e1049a) (w 0x125446181fb14c5 0x9341d883ed14ae 0x20b252bc8e100d2 0x2e964508a63910a))) (q (q (w 0x1acc5d3c73d098e 0x2e8e2ba8ba30d5e 0xc0436a8b970e21 0xba44718741064e) (w 0x235c1f1849514ae 0x232c131828f1746 0xec437e8b89067a 0x93411086eb07a6)) (q (w 0x128c47085f500d2 0x7dc1d043278db6 0x202e442880a94af 0x1f5a5c4c24d1745) (w 0xccc5cbc8a1110a 0x18a44654ba98e7a 0x2eb643e87589757 0x17842f382af0cc9))))))) (q (q (q (q (q (q (w 0xe041c38296975f 0x345d688129763 0x2e2446b4bad880a 0xc9e1e9832709d6) (w 0xc6a522ca450e31 0x21f44094b898606 0x2ed65c7881e9767 0x2ede12683d31745)) (q (w 0x2ee60b9854f0a3d 0x7ec0fb88c3118a 0x5cc4624bbb8e16 0x14c42bd851f1186) (w 0x2ef62d785ad0a42 0x2eec5de8ae1107d 0x126c38586d50602 0x93437583b10832))) (q (q (w 0xc9c46a88e10bea 0x1b5c5db88d707c6 0x2b863a088e308da 0xeec46d865b0bc1) (w 0x196c2f14bbb876e 0x9cc30d88db177b 0x1b5c2fa86291196 0x2f061818332977f)) (q (w 0x2b825e1c61b11b5 0x2b863a088e3177e 0x109c21585e11785 0xe2c14b4bbf8906) (w 0x2f1e0df8bc58706 0x238a59cc5631671 0x2a3c39e4bbf977e 0x2af62bd8abc9793)))) (q (q (q (w 0x7a40f183590725 0x1d8e3b287629797 0x93419e8b691199 0x1d9646a88e70a5e) (w 0x1d925e6c61b11c5 0x8841314765864e 0x1d945e8c069179f 0x29045cc4bd395c2)) (q (w 0x210444f83390b5e 0x19dc39d4b998faa 0x15e43eb876b1142 0x4025eacba90666) (w 0xc2425484ab077a 0x1dec4318bd50d66 0x1eec3de87530eae 0xa8c1b48377050a))) (q (q (w 0x208444987150e32 0x2e7a5ebc7010a5e 0x1cec23484630ae2 0x1da444f8b99145e) (w 0xb3c1668b6917ae 0x1a143808bd30572 0x237c463824d0bda 0x2354473852f119e)) (q (w 0x169a5e9cae1064e 0x29042bd88a3108a 0x12a41db85e097b3 0x232c5e98ba097b7) (w 0x20ba570cae10eca 0x2f763ed8bd3908e 0x236a5efc6ff0e79 0x146c36a4be18c3a))))) (q (q (q (q (w 0x1dac4508a2e97c7 0x2f9e2638be5905a 0x2f9a570cae111a5 0xb141314be78916) (w 0x1c5423086430d46 0x88441f88910b4e 0x2fae2b68a2e97d3 0x1d945f487711136)) (q (w 0x1d0447387010a5e 0xc9c46a85f700d2 0x1c523b2cae10ada 0x2f044664be98e02) (w 0x1f4c31488cb067a 0x11b42d3883f0ee2 0x238c570856d049a 0x179c46d4bed8eca))) (q (q (w 0x2fb65f688d297df 0x234c466833d1755 0x164c049841897e3 0x2efc45388c501a6) (w 0x16b40f681fd03ee 0x9dc3e98771107e 0xec41a18bc104ea 0x23842fa824d0b42)) (q (w 0x234c23684530ada 0x238c5f8831311c6 0x1b5c29888c30eca 0x2b845f6852f11ce) (w 0x114c1f6832711aa 0x9de03483b115c2 0x12aa3b2c70b0da9 0xa5a570c53101fa)))) (q (q (q (w 0x1c2c38684190cc2 0x2ce45e287330e62 0x1bac27f86fc8cc3 0x190c3508ba09673) (w 0x1a9c4714bbf91a6 0x1da45cc862908c2 0x1c045df87151126 0x2e6646988d50a5e)) (q (w 0x1cc42bd85131725 0x1b5418083231752 0xba45ea43238e16 0x7b43ab83a110c6) (w 0x10143f581e91022 0x15ec2bc8771118a 0xccc5d487d30ae2 0x19da5dfc8cf11be))) (q (q (w 0x1d5c1d0886305d2 0x10140f4881103da 0x15c42bd8579118a 0x226c3f6873d0e76) (w 0x207c41087710ed2 0x2eec5df86b30952 0x238419184190836 0x2fba191c8cf11be)) (q (w 0x207c25483b70776 0x1b543e983250ee2 0x1ab435786ff0666 0x2f3446d43238646) (w 0x1c2c20c865b0caa 0x230c1c48af90e66 0xec419185210a62 0xb145cc88e711c2)))))) (q (q (q (q (q (w 0x98c15c82cf059a 0x17b4466833d1196 0x17dc034824d0442 0xf8c19388d50bea) (w 0x134c26a84d111a6 0x1bac5db88d70dfa 0x1984461432384ee 0x23841b8836f11ce)) (q (w 0x239c2978b3e864b 0x29b40fd88c30cc2 0x8841a1825d064a 0xc0c18988e1049a) (w 0x1c042bd8ba8864b 0x134e31188da89a3 0x235c1f183b10649 0x23541918277176e))) (q (q (w 0x93459f4277864e 0x208c25486b306e2 0xdc438c88970ed6 0x14bc46983bb0e02) (w 0x1b7446686d911b6 0x235413b86d711ce 0x188c4654277864e 0xc9644887188647)) (q (w 0x16a4193caab073d 0x198655385a889ab 0x131a3abc6d90df9 0x2df438c4aa78916) (w 0x1dc43e98bc096fb 0x291652285a88ee3 0x2e6636d84eb0df9 0x98a5dbcbdd0999)))) (q (q (q (w 0x1c5a5ddc2c504ea 0xdc45364bbf96f6 0x259c31489ea979b 0x2fb65ee833697ab) (w 0x192438b4bef899a 0x2036423880c97e3 0x26ea5f9c6870e2d 0x18744ed4bf58c46)) (q (w 0x2fe61dd84a897ef 0x12c4559cab3112d 0x179c32183b70e2a 0x1ab42554bfb8bc6) (w 0x1db444b88250e32 0x1db63e687cf0ed6 0x1d663ad87590019 0x1acc3b588230955))) (q (q (w 0x1db438c831d112e 0x1dae36c85e08eb7 0x1f362458bb50955 0x1c62411c3710eb5) (w 0x1c04411482586e2 0x2ed631189849047 0x10ac3334bfd92ba 0x2812333c6a10d4e)) (q (w 0x30064b58bff8c52 0x300430d862312e5 0x12a42ec87149807 0x15d42bd891a980b) (w 0x302624d8b86980f 0x25f2605c043048d 0x303e4ae8c0d976a 0x304623086430d45))))) (q (q (q (q (w 0x12c2609c4230e29 0x1dbc3dc4c1581e2 0x1f763b787dc8f73 0x263260bc25d052d) (w 0x306e4ae8c198c52 0x1f425ffcbff1381 0xef44e0476f8ede 0xedc2f347d18782)) (q (w 0x1db418e4c1d844e 0xa1260fc6af0edb 0x188c50247bf8f7e 0x204c2024c218c52) (w 0x270430e89c89027 0xe141bf82969847 0x12a43568718870b 0x30963b488211126))) (q (q (w 0xcb2437c87110dd 0x5cc28f4c278d9a 0x30ae30d89729853 0x25ca616cc2312c5) (w 0x2cec18f4c2f9842 0x30c63b487cb1042 0xc42617cc2f1391 0x186c4c24c3381d6)) (q (w 0x30de5998332986b 0x30e623684711165 0x178a61dc08b037d 0xedc2564c3d8cba) (w 0x310629684a8987f 0x1d463a987510019 0x1f223a9c5310f99 0x21c43db4c438e6e)))) (q (q (q (w 0x20bc55d87388f6f 0x21c62458b8c905f 0x132a55dc5310b51 0x18745114c4597da) (w 0x31262ba8be6988f 0x2d62625c377073d 0x1fb4626c7691126 0x12a2628c39f189f)) (q (w 0x5cc20c4c53876e 0x315e31489bc98ab 0x18a44be4c5992ce 0x31765d1898098b7) (w 0x2eea62fc5750cc1 0x2a1c4104bbb8442 0x2a1e1d883ec9043 0xfb2561cac31051))) (q (q (w 0x31861d886a70896 0x12e2631c6291375 0x27aa632c0f10a42 0x2e8c4b34c5998b2) (w 0x31a61e585e698cf 0x3042631cc6313b5 0xe8c2d6871705b6 0x30463f5883f1122)) (q (w 0x2a1a635c6291209 0x5bc0dc4c6d80d2 0xc74357871898df 0x1da43e5889318e3) (w 0x1e36446878c8ed3 0x1f2e2668a8d0b59 0x12da449c6291399 0x188c47f4a8d8796)))))))) (q (q (q (q (q (q (q (w 0x30066158c0098e7 0x3ba615c57512cd 0x2e641f64c7582de 0xddc6284c778762) (w 0x1c6e380871a98f3 0x32406880930905 0x2aac2d74c7b841a 0x1d0462d898c98fb)) (q (w 0x1bc419f8ac11322 0x2f5458b4c5b84ee 0x317619f8c5c97ab 0x93462d86fd09e6) (w 0x2b9c13b83d30dd6 0x31fe0fd8c5e98b7 0x32a3a9c0fd0ea5 0x188c6164c8180ee))) (q (q (w 0xc0c5d44c838b9e 0x2ef460585e0990b 0xf3c2f34c0b8cb6 0x1b541888011048e) (w 0x321e60584190e16 0x344064842d0905 0x321c24d84189913 0x320c5ff4c0b9816)) (q (w 0xa4438f8c0b1907 0xec41898287051e 0x1d04034822104c6 0x321e27983410dfa) (w 0x2c425fbcbf713a5 0x1c7c6058c871802 0x98c143828f0522 0xf8c37e83410e82)))) (q (q (q (w 0x1bac378822109e6 0x9dc2fa80690762 0x27aa38fcc5b0626 0x1f40684b119746) (w 0x302e1a082769803 0xf4c5888ba318ad 0x321e3a086a69623 0x98c63382c51622)) (q (w 0xf4c110824d1816 0x1c7c1f6844b0bee 0x12e238fc0690762 0x5cc0dc4b118ac2) (w 0x784516815e9817 0x24a44608a2d827e 0x19da633c1f703fa 0x15ec39f85ad087a))) (q (q (w 0x223c4318a2d1252 0xd9446082850f7a 0xe8453682e705c6 0xec41108b7318ce) (w 0xc0c50e895900d2 0x1fac1e98ba313de 0x22843e9889d107e 0x9345e087d7110a)) (q (w 0xe8417388c08faf 0x24243eb81ed041a 0xae416782cd16f2 0x1fac1a0826312ee) (w 0x27bc3e984f3113a 0x1d345d18bc10d0a 0x1a41e98221049a 0x3f45ab47d38b42))))) (q (q (q (q (w 0x60c07686d48faf 0x9dc2f687d2945b 0x24a23e9c71f18b6 0x114c62281e90266) (w 0xfb416782cd0916 0x54413189ef13be 0xd0427984f902b6 0x1c7c18187d30dfa)) (q (w 0xf4c3758221049a 0x316c13b80690762 0xa1c3338c468e3f 0xd045dd826312ee) (w 0x9dc2fb80690442 0x1b5c36c8a09143e 0x188c4bb47d38e3e 0x1be43e94b57939a))) (q (q (w 0x3f43b6471f8e3e 0x188c4de476d86f6 0xdec0f98a448fa7 0x2de62978b9a96e7) (w 0x9346424b9b8e3e 0x114c1f64c478e02 0x28b63888a2c98b7 0x804516851d17c5)) (q (w 0x98a5f1cc33145b 0x311c38f4c678682 0x322e24a84e0988f 0x32364ec89e909f2) (w 0xcc61d883e30661 0x246c5c08be303d5 0xa3c16782cd0662 0x88427c834104c6)))) (q (q (q (w 0x16842fa80690dd6 0x2f8e38f871304ee 0xdc40f481ed14d9 0x98c18182cf059a) (w 0x32345f189190682 0x2e6c623856d0aea 0x1a43758221049a 0x1be4189871f04ee)) (q (w 0xc0c2ba8bee9737 0x93448c813f139e 0x32125f1c12707a6 0x2fbe380824d0aea) (w 0x2fbc5ad83031799 0xec412683ed0896 0x2d825adc0691776 0xb345ad83e3092a))) (q (q (w 0xd04131828f059e 0xec4375822109f2 0x9dc2d085f500d2 0x1be4189871f0e26) (w 0xd7436a4b5b9736 0x2de45f14b6186be 0x2e6c38f827716b6 0xec426c8c5a96b7)) (q (w 0xfb25bcc06909b3 0x2d6c2098923027e 0x1a41d88b9b16f2 0x29946084b5b84ee) (w 0x1d341b881f70e7a 0x15ec38087130b42 0x2d6e5ad871f0bee 0x30cc26b8b630da9)))))) (q (q (q (q (q (w 0xa3c09f81e103d2 0x1014544883a89af 0x2a260458c809077 0x78a5b1c353071d) (w 0x2f742654b7982de 0x7ac51684d69737 0xc0409389110ada 0xccc19c8a410e7a)) (q (w 0x2f5c44a87d5113e 0xa3c15c82cf059a 0x9341a086f904c6 0x24bc4c580690442) (w 0x1d3434287011312 0xcfc4be85a10e26 0x1b5418084d083d7 0xcc409f8b451222))) (q (q (w 0x7ac4bf86db092a 0x13cc1f1833f1316 0x1bac2f68221049a 0x16842fa80690762) (w 0x2d6c38f871304ee 0xf4c1268c5c83d7 0x7ae0f58b5b04ee 0x319a131c2fb1801)) (q (w 0xcc613b80690442 0x318a268c4f91529 0x134403484c118c2 0x1b643338bf689af) (w 0x135c4e784f30dfa 0x13444b284d10e26 0x1bc46248bd489af 0xfb422586a709e6)))) (q (q (q (w 0xfb61d883d309e6 0x199c6418b6912b9 0xfb437e833f0db2 0x135c2978713049a) (w 0xa44162825d00d2 0x9dc0f58331050e 0x7ae38f86eb0bee 0x9de1d08ad10671)) (q (w 0x7a40f2845718a9 0x178a198c3b114a6 0x112c2de43ed8862 0x17d62aa845309af) (w 0x12ea2fbcab30951 0x14ec3b64667892a 0x1db62c1873c8e3f 0x28b61bd853b0eb5))) (q (q (w 0x14ec5308ab30e31 0x2ca559c37b01fa 0x2940684b45859e 0x2da6335873896b7) (w 0x2bc25e6c53b0955 0x17fa0b1c16302ca 0x13720b2c6eb0b9a 0x162426e4bd58b1a)) (q (w 0x2a142554bd78936 0x11543404a859462 0x2fbe15681be97c7 0x2fde338867315e1) (w 0x226a600c583145d 0x15b42e1489b9552 0x262c52989109553 0x11d42e14a5392f6))))) (q (q (q (q (w 0x311e2c785c29823 0x315623a858d0b85 0x316e2c485490b7d 0x12ba62ec6450e2d) (w 0x2c144414c619626 0x21fa582c7191107 0x5c41b04c638e6e 0x320e5d28a3098cf)) (q (w 0x6e2642c4e91915 0x18544e14c8b82e2 0x193c3974c8d8c56 0x160c6418c00991f) (w 0x1742ff4c838266 0x324e2b681e89923 0x1ba424a811b0975 0x325e21585c4992b))) (q (q (w 0x3264cc4370135 0x20c0b147638ec6 0x20e0f781990336 0x58e2e686ef0bfd) (w 0x34264dcc83124d 0x63c0e34c9d8142 0x207c3cf84ad0952 0x20a4416889d110a)) (q (w 0x20a624583bb0992 0x133a416c66b1505 0x20b2442c8a317a6 0xb9c45e482d85d2) (w 0x1fdc3fa48bd85d2 0x2a0e24080d28feb 0x132264fc6ff0e69 0x1c042c1876d174a)))) (q (q (q (w 0x328e15282fe9943 0x16fa652c5530971 0x3f45e64ca78ada 0x32a62e685f8979b) (w 0x12ea542c48b1509 0x1c045594cab806e 0x1e8e3fb87a2995b 0x23da5b2cb65145d)) (q (w 0x1fea657c9cd06ee 0x1fee1e184051766 0x30025d9c7f50741 0x189c4e44acd959a) (w 0x1b242f44cb18c56 0x92265ac72d1967 0x28f265bc03b055a 0x1845a24a3d807a))) (q (q (w 0x32de10f8cb6968b 0x1c42188c2230621 0x18f434147118c82 0xfae1d883ea8d07) (w 0xf321f7c3b107dd 0xecc25043cd875e 0xf3e1d783ce8943 0x9921e8c3af07a1)) (q (w 0x18f434042658442 0x198e31d86628d03 0x922332c63b0cc9 0x87c1234249843e) (w 0x92e10f824a848f 0x30ca5ccc6ed1731 0x13b464a4c3386ba 0x2f8e31e8be2992b))))))) (q (q (q (q (q (q (w 0x192a326c6330c99 0x86412c464b8c66 0xf0e1d383c284b3 0xf7a1f0c3a907c1) (w 0x18d433b43df8752 0x172e31b85ca8cef 0x2ef211ac2170469 0x1b7c61e4bbd8dbe)) (q (w 0x2a261068a88987b 0xce2634c6e518d1 0x1b7c65a4cb98266 0x2bb63898aec996b) (w 0xcc2516c0fd1459 0x10545244331840a 0x28ae3708a2a9493 0x2dca221c5810885))) (q (q (w 0x18d45fb4b738a6e 0x28ee1648a3a97ef 0x322f5c2170bd5 0x1d54006475f8ebe) (w 0x363ae800c8eab 0x37a018c7670061 0x1eec14240df8ef2 0x1d9e3de82848ebb)) (q (w 0xd32142c7c10509 0x1f841a647798fbe 0x1ef63f1834c8f77 0x10121a6c7e50699) (w 0x204420247c1901e 0x1f8640a84048fbf 0x10123f1c8170809 0x206c22444059032)))) (q (q (q (w 0x142e419850a8893 0x172a3f2c84d0b95 0x212c2e5480f90a2 0x172e42785ca9023) (w 0x1ad240ac8770d69 0x21e435a481790f6 0x1e7644e879c8d6b 0x11223bcc89d0ef1)) (q (w 0x225406f4449913a 0x1eee44a87ba81bf 0x1e8240ac8951029 0x211c28547a1908e) (w 0x1e6e3fb879a8a17 0xd323bbc7f70eed 0x22343ae434d8fee 0x1f0644687c08ebb))) (q (q (w 0x1d9a3aac88f0ea9 0x223c3ef4767911e 0x1fde44788108fbf 0x1eba3d4c87d0f51) (w 0x21f440147af90fa 0x204643e88569007 0x219a3f2c87d0fc9 0x21a43fe481990d2)) (q (w 0x36434800c8ffb 0x1f82142c8690509 0x20f43b947e190d2 0x1dfe41e877e8ee7) (w 0x1d7a3ffc83d0ffd 0x20f43f1475f907a 0x1e4e3f487928fc7 0x1e023d9c7e90f65))))) (q (q (q (q (w 0x103c01047818fd2 0xece1d98020881f 0x821d7c3af0041 0xec401043a5874a) (w 0xed61da80208763 0x82204c4090041 0x25840104415882a 0x206e4d280208fd3)) (q (w 0x82419c9950041 0x26e4010483d9332 0x212e4d88020908f 0x82426c99d0041) (w 0x2344010484f9352 0x215e4d0802090a3 0x82433c97b0041 0x7c20c402191ea))) (q (q (w 0x21a649b8418803f 0x106200ac0150831 0x253c434401b8036 0x88e1118c328833) (w 0xed21d2c9350749 0x87440743b5844a 0x172e10e85ca901f 0x1f923fbc21d0fed)) (q (w 0x24b43f447e5843a 0x206e4a5881a8fd3 0x20f2434c93b1065 0x256c423483d927e) (w 0x212e4a9884a908f 0x213a426c9431099 0x2324428484f929a 0x215e4a3885690a3)))) (q (q (q (w 0x82433c93110cd 0x102c524402191da 0x21e60fb8abc90ef 0x17a243dc0171475) (w 0x1484367871d0c86 0x21f637284b70976 0x223652e8ad10735 0x223e1b783711211)) (q (w 0x225631586211381 0x5400d801f1369 0x4cc19a489d9436 0x22943ee833491a3) (w 0x4cc1818c0111db 0x1c3417b838c91eb 0x193c399872d0d52 0xacc39849378dbe))) (q (q (w 0x10c4365894f8cc6 0x296437084b9096e 0x1fbc1cf49618aa6 0x4643f447ef8de6) (w 0xdbc3f7497b8216 0x124c1ec8758932b 0x261a4ccc4c9099a 0x26324cec98d0cd6)) (q (w 0x187c48b49a194ba 0x18944e049a5923e 0x187c4dd49a98c32 0x186450749b193a6) (w 0xddc47849b98c0e 0x253c3964a3b86e2 0x292623a85ba929f 0x12dc5408499075d)))))) (q (q (q (q (q (w 0x25f430f8984957b 0x282430f89cc9867 0x22361b7888c9977 0x289a65eca511461) (w 0x1cca65fc3771592 0x19a439d4cc18ac2 0x1b2437f86031987 0xb1c16980c8998b)) (q (w 0x123c2468bac998f 0x2a7c59d831c975b 0x307c3ad4cc99612 0x2cbe2b88b2e8eb7) (w 0x2ee2345c68b0e7d 0x2ee638585930936 0x307e24e814301dd 0x332e086816f061a))) (q (q (w 0x15c45978a8f0b51 0xc2419a4a8f8a46 0x189c30e8a06999b 0x299451c84aa999f) (w 0x16a4420883f153e 0x334e386873099a3 0xdf61be82850fcd 0x2d7a3f3c4330135)) (q (w 0x1cfa5afc4e10dfe 0x49c5274cd58af6 0x335e26e84e30ada 0x33662ca85931139) (w 0xcda66dc6af0665 0x1e8c0e34cdd84a2 0x293e5328a4e99bf 0x3386424883f0fba)))) (q (q (q (w 0x1c5c50e45ab8b56 0x3172671c6330c72 0xf41e84ce58e02 0x18e438a4ce78866) (w 0x33ae183881499d3 0x1c62676c59509bd 0x290c5f44cef8e0a 0x33ce15f873a99e3)) (q (w 0x33d61d583a70951 0x33ca67bc2bf0e7d 0x1f1a66dc2bb19b6 0xa743264cf98eba) (w 0x33a63198ce88c9b 0x33ba67dc29b0e39 0x5ac0e44cef86d2 0xcb4366873099fb))) (q (q (w 0x19343e288608d9b 0x18d439c464d8c66 0x1c2439e4cff8c72 0x1b3637186cc9a03) (w 0xe7a681c4950979 0x10f439c4d0586c6 0xeba683c5790b5a 0xda41cf4d098086)) (q (w 0x33f615e8cfc9a17 0x5400f801b1035 0x343e32587149a1b 0x222267dc29d19f5) (w 0x87c6844d11901a 0x344e384873a9a13 0x34560538479019d 0x345e3f1885f0c95))))) (q (q (q (q (w 0x212268cc86d0ced 0xb8c3e14d1b9766 0x6c4264d1d85ba 0x347e4f4801f002a) (w 0x281c690c6231395 0x34963fa839e9a47 0x2bc254cca99073d 0x12342544d279a02)) (q (w 0x34ae38687349a53 0x1fac527ca3f149d 0x2272697c3a11a5b 0xb4414b4d318e16) (w 0x1b2438685ff0bf2 0x34ce39987310cae 0x12e425d842f07a1 0x34de386872e9a6b))) (q (q (w 0x301269cc7411731 0x270a602ca9f1486 0x19ec3004d3b8c16 0x34fe3808a449a7b) (w 0xf426a0c01b1a11 0x12ec2178d43802a 0xddc5be4d458972 0x2efc1cf4b7d8a6e)) (q (w 0x15e42b887e2977f 0x3526532873a9a8f 0x12e261bca65186d 0x1cfa6a5c49509d6) (w 0x30846114d4d914a 0x354629b85a89a9f 0x354e27386cf0bfd 0x35563f58a3f0669)))) (q (q (q (w 0x17fc2fc82d1179d 0x35662bd8b1a9aaf 0x12aa6adc2e91a5d 0x357e2d48d5d9542) (w 0x6fa6b0c49d0765 0x2940674d638126 0x18744f54d6585e6 0x35a630589e49acf)) (q (w 0x265a6b5c2df0741 0x10c41e84d6d99ea 0x35c61e983f69adf 0x192c1e187ff10bd) (w 0x1ffe25582a3005a 0xcca67cccf905d9 0xcc0674d7384aa 0x109c44e4d7581a2))) (q (q (w 0x35e65638cf49aef 0x13626bdc3710e2d 0x102c2b344d980ce 0x217432545678ad6) (w 0x35f609a82588ad7 0x33c06880330135 0x36060fd8aba9aff 0x7940f182d30161)) (q (w 0x360e40a889e8163 0xe561ca828f072d 0x17e22d805f0165 0x1fa21cbc6db0975) (w 0x2c826c2c139027a 0x1d1439645b18b62 0x361e25086d49643 0x1cb26c4c553096d))))))))) (q (q (q (q (q (q (q (q (w 0x228c39f4d8b8c9e 0x363e1a981829b1b 0x2ada6c8c05d07dd 0x17926c9c4f1027e) (w 0x16c6484d958c86 0x365e32885e49923 0x20fc6ccc7370991 0xdec5344d9b8b52)) (q (w 0x1c43f44d9d8a6e 0x138422983ee9b3f 0x1bb424e84e31b43 0x3696309896c9b47) (w 0x1fe41e14da792c6 0x15d44b44da98ea2 0x36b632e87349b57 0x36be32982430bc5))) (q (q (w 0x1fa26d8c62512e5 0x17ea6d9c1070222 0x36320f5c5f903d6 0x3636514866b17a6) (w 0x36d60fb85770b59 0x31226dbc5cd0bc5 0x17343b54db987ae 0x138a6dec6431b77)) (q (w 0x1ab46cc4dbf892a 0x36662d68879107e 0x7aa5e4cbc90b51 0x11226e0c6eb0b9a) (w 0x1cdc33683d50886 0x154c399444394ca 0x370e15380c88893 0xe8a6e2c4911b35)))) (q (q (q (w 0x1cea67dc37519f6 0xcca6e3c70114fe 0x372e10c8dc98436 0x268a6e6cc630de5) (w 0x2b1c25446198c32 0x374631089a29b9f 0x21fa6e9c701136d 0xcd46eac6f3147e)) (q (w 0x173436a4dd78606 0x268a6edc6d91bb3 0xfbc6ed8ddd8c46 0x1bb41a084dd12be) (w 0x377e4c98dd71366 0x1f6c3d0857b038d 0x13840938dde9bc3 0x1c0440a4ddf8dda))) (q (q (w 0x10446ef88ce9bc7 0x88c28c851b0a3a 0x13cc4674ddf8626 0x12e26efcddf1bcb) (w 0x1b6c6f3c4b50082 0x37ae19f88ce9bd3 0x377e6ef8ded92f2 0x31e629d81f118f1)) (q (w 0x244a6f7c52f19e9 0x25e26f8c8f302e6 0xc0c6f14df3867a 0x37de3a389ae9beb) (w 0x160c6fcca51099d 0x37f607183a49bf7 0x37f26ffc57514a1 0x13e436d84b91bd2))))) (q (q (q (q (w 0x1cea700c5130a36 0x227c448839d17e6 0xdc440a88750fda 0x1c041d683ab0606) (w 0x380e19f897897e7 0x1d0c4d789b717e6 0x19a46e04e058e8e 0x382639f89a31c0f)) (q (w 0x4cc60085831109 0x16fa442c3ab0752 0x17dc5ac4e0b8412 0x5cc479853b06ee) (w 0xe9c1d588851226 0x382e27d8e0a8bef 0x38364cf8743119e 0x382a707c3a910e2))) (q (q (w 0x7ec2d44e0b8e86 0x384e2ba8d809c23 0x383c39b883f1c1a 0x144c28c817311e6) (w 0x1d0c27d85be9c1b 0x7b40fb899f119e 0x133c41887a3038e 0x383448981330b06)) (q (w 0xeac1d485f7136e 0x17de289851902c2 0x17dc4cb8e01119d 0x380629d8cf48bef) (w 0x17de6ef85f71335 0x266a6efcb130639 0x4646fe4e0d971a 0x383e5c7887e9bfb)))) (q (q (q (w 0x383c4cd4e158de6 0x37f425c84ed0de6 0x37ba707c3ab0752 0x378c4404e17958e) (w 0xc0c1d683ab0de6 0x268c30f89929bc7 0x386e4bc86e71c33 0x7ce2bb81f31b35)) (q (w 0x21d470ec87f0de5 0x388627b8a809c3f 0x3862563cac71c01 0x1a343264e238dbe) (w 0xa6c1b283170bba 0x2f041d0839f0576 0x23cc0b9891303ee 0x2a7c4298ae1095a))) (q (q (w 0x222c44087f50fba 0x265c4d189790de6 0xeac37086df0dc6 0xfec1d683a71266) (w 0x18944c9464d936e 0x38960fd839e8d1b 0x38a63fa8e2786de 0x268a682cd050e69)) (q (w 0x38b63278e2b8c3e 0x38be0fb81fb1be1 0x264a718cac91a09 0x26bc7178e311c5a) (w 0x144c28e864d0d1a 0xd8c3f7464d936e 0x14743a287311c63 0x1a344d74e338a26)))))) (q (q (q (q (q (w 0x19344cf8e331c6b 0x37f425c4e33936e 0x37c271bc5130a36 0x170271cc1f503f2) (w 0x26bc71dc7450902 0x7b471c88b10d1a 0x26dc28985191c66 0x1382326c64d133e)) (q (w 0xcd44cd812709e2 0x388c3264e3391a2 0x19362fb89b3136e 0x7b4380887516e1) (w 0xc0c1d683ab0b7a 0x378c3264e3d86e2 0x233a71fc5f71366 0x29c44cd4e339c66))) (q (q (w 0x386a720c3a909e2 0x386e2fb89b31c7e 0x1a344588481135d 0x257c68e8acb1c72) (w 0x4042de877f0676 0x38844cb84ad1c82 0x38cc183830312f2 0x1f7454f8737041e)) (q (w 0x222c440887f11e6 0x24cc1d586f3197e 0xe9c00580051356 0x244c28985190a36) (w 0x17dc4d9864d119e 0x38fe27b8e369c67 0x233c71f8ac7132d 0x1934719817311e6)))) (q (q (q (w 0x2b1e70d85f71366 0x29be1d583a914dd 0x1bbc4d386131325 0x244c537899b1c67) (w 0x1cdc70088f302e6 0x1bcc440887f153e 0x233c71f89971366 0x17dc3268e1b158e)) (q (w 0x13840938dd6958f 0x38dc54086b712f2 0x144c28c851b09da 0x5cc62588f29c37) (w 0x1fd439b8a6f1226 0x266c379888b10fe 0x385c4cb88cf1c36 0x1934563899f1c5e))) (q (q (w 0x2f1a2fbc5f71366 0x26b449a808b014a 0x9146e8895e8c9b 0x60c1ae832d0676) (w 0x4140cb435d874a 0xb9c3b9877f010e 0x144d589331a3a 0x3852563c3fb0016)) (q (w 0x525e3c3ab0752 0x32406980a708fe 0x26bc45880770116 0xb6c4d682e905ce) (w 0x337c4184dd18402 0x67c1b388f299bf 0x1dd406680d10ece 0x2d4458809f00fa))))) (q (q (q (q (w 0x222442285ad08c2 0x26ac49983ff0de6 0xe7c14d82db0012 0x1e8c0e482bd013a) (w 0x7dc3fa83a102c2 0xc1c1358332813b 0xb9c04f87750ece 0xa6c15e809d12be)) (q (w 0x1e8c1cf83a10392 0x24cc1ff87f50fba 0x7dc0b080091356 0x27444586f2813b) (w 0x2d61e58d42813f 0x267c489857b013d 0x4dc3c287be813f 0x24cc6eb8365033f))) (q (q (w 0x1dd600580091356 0x14c44cb84951c1d 0xcec4af47858a42 0xdf43c284a9158e) (w 0xe9c4d589330756 0x2a7c3cd899b02c2 0x1dd44bc86e31102 0x21fc53287dd19b6)) (q (w 0x1fd41cf8acb0536 0x1e164db86f31116 0xeb41d5834b19d5 0xc04684832c958f) (w 0x20543748c951996 0x25e44cb8ad711e6 0x1dd470b83770e02 0xeb41d58cdb0f0a)))) (q (q (q (w 0x29943ee81c11336 0x2b2c14d836310fe 0x222c3fa839f158e 0x3223c2c6f31102) (w 0x19345e28ceb85e6 0x189429089af037e 0x26dc4408a9f1ada 0x265c4c98e170de6)) (q (w 0x22c03b815f09da 0x22c40b783a50222 0x7b40fd81fd11e6 0x1e1409f89ad126a) (w 0x27e4cd899f013e 0xc0c1b888750649 0x27a192c3ad0756 0x386204fc99f178e))) (q (q (w 0x37f43c2c4b90dca 0x1cb2707c4f1092a 0x184c4d34e159c5a 0x135e2c684d69c37) (w 0x54717c0971495 0x38de4d683a502fe 0x187c36a85cd1345 0x13842b6873d0dfe)) (q (w 0xfbc71b80e701d6 0x264c2788cd709ae 0x1b7c71540eb9b26 0x13845f589b71c7f) (w 0x3ac26b8e3701ce 0x21fc3ee8a6519ae 0x264c27886f31116 0x25e2075ce331b26))))))) (q (q (q (q (q (q (w 0x13842d889950dc6 0xd4c1af80e7136e 0x23cc0c0817f197e 0x244c07581ed041e) (w 0x3ae71984f11b26 0x16c6107820902fd 0x16f423a8625135d 0x1bca66bce370b1a)) (q (w 0x1b423083f71a22 0x4fc2c7815f0b7a 0x3ac24e85b119ae 0x264c27883a70752) (w 0x2c9e0788b2681d7 0x265c1d383ab01d6 0xea46fd40eb9c1e 0x133a66bc1330756))) (q (q (w 0x337e1d583a919be 0x82448981330b06 0x3ac4cd816103da 0x37ee53789129a23) (w 0x383e1d583a90995 0x26da71bc62b12bd 0xcec3a289791bea 0x18ac312895f135e)) (q (w 0x264c6fac3ad0756 0x52721c6f31102 0x18944d7847b08ea 0x264c4d68e430b82) (w 0xeac1d484c70ada 0x27c075899b1a22 0x64c1cf4d118bee 0x2a7c6b68195832a)))) (q (q (q (w 0x1bcc44588810fea 0x390e4cb83a71652 0x23cc72184f70f09 0xe9407180ed02de) (w 0x3ac4cd8dfb1a22 0x3ae6e685f7013e 0x148427b8d79132d 0x7c00a83a48f0b)) (q (w 0x10a46fdc4751a23 0xa1c04d4e45935a 0x7c0538bcb019e 0xd72723c01101ce) (w 0xb6c2b68e471b1e 0x1fd4532839d145e 0x224448988b10dd2 0x7c40fc89791132))) (q (q (w 0x3144192871903da 0x26dc479870106ee 0x26b42a985510aaa 0x27c0758e450a42) (w 0x318418e409f8bee 0xc0c07e836f06bb 0x35e2630c3a70756 0x3ac04f89970a42)) (q (w 0x31366268880813f 0x25e204fc09f1c69 0x23cc4cb811718c2 0x38c0d28dfd074a) (w 0x27e0758521013e 0x132a075c0fd0639 0x18ac4c941179b9a 0x35e637784e298c3))))) (q (q (q (q (w 0x91a630cc6112bd 0x5bc4794d8f855e 0x37ee23d8dfa9b9b 0x1bca6fec5df0979) (w 0x158439a4c4d989a 0x47c1d24e478dc2 0x365438e4e4981c6 0x37366e689129b2b)) (q (w 0xc72725c6e11949 0x27c4674e4d8ede 0x164421580b4813f 0x39242df85c51b12) (w 0xd4c0c28183040a 0x37a436587310e5a 0x26b43a184f50aa6 0x257a05ac3a50dae))) (q (q (w 0x337a727c3410c46 0x264a66fc1330aee 0x393e1e589a31c9e 0x4642b08e51896e) (w 0xd044af4e5389f2 0x393e72783a49cab 0xeac1d481271bf1 0x148462f899a9bf3)) (q (w 0x393c1cb84b7092a 0x13e472988f303f6 0x2d44cf88cf0232 0x2d61d283ab0752) (w 0xdbc2578821073d 0x20861d383ab01fa 0x23cc29881fb1bda 0x336c2bd819e9c9f)))) (q (q (q (w 0xcd438485a906da 0x21d4420839f0742 0x2a7c3fa87dd14ca 0x317c2548827103e) (w 0x26ac49983ab0752 0xeb41d3800b0012 0x1cdc438419f8606 0x13cc254899b103e)) (q (w 0x394e1d383ab0752 0x4fc4cd85751bf1 0x44403b8e5302be 0x7f448988cf1162) (w 0x25e40cf81ed03ee 0x21d20cfce4f1bd6 0x37e61d683ab0dfe 0x4440df803302bd))) (q (q (w 0x394e2bd8afa8067 0x22c4489847105d6 0x13cc019820d0402 0x1d044d788cf074a) (w 0x16b272bc09f1366 0x20fc45183a10d16 0x20c439b8bd30fea 0x244a345c8710aea)) (q (w 0x49c09f83351bc2 0xea4345899b1cae 0x26bc467830302c2 0x378604f89b30e82) (w 0x7f40df808b1161 0x374472a4e5783da 0x37e40c287eb0742 0x395c6f087310e1a)))))) (q (q (q (q (q (w 0x44418186d70bee 0xe9404f89b3119e 0x1bb427986fc9ba3 0x21c4561839e9bc3) (w 0x1b5c1d48de11336 0x264a6f0c997119e 0x39664af8e578c52 0x37843a089af0682)) (q (w 0x13cc0af4de1919e 0x293c43881271336 0xea41ce87eb0e6e 0x1dc32680c905b6) (w 0x37840fe85a51162 0xd4c0d381a1030a 0x233c0888dd106c6 0x67c2908deb12f2))) (q (q (w 0x2d44cb83a51c9e 0x67e2fb809f1366 0x17142c8842b0029 0x19363a184fb1c16) (w 0x264c6e8c61b1345 0xd44d78cb51bc3 0x540af847b084e 0x19342e2859103aa)) (q (w 0x68c46784fb1c16 0x6140c182050ab6 0x382e3a189ad06a6 0x614102864d119d) (w 0x156c39987310e1a 0x382c3a186d7135a 0x393e27d88ce8c9b 0x396e19e862912bd)))) (q (q (q (w 0x22c40fc882112f2 0x264c7228477135e 0x148472785910b86 0x391410488ce9c8b) (w 0xd7c3988557002a 0x1934479818302fe 0x67c4cf87431c16 0x17dc4d680b5132e)) (q (w 0xe9404f89b30dae 0x67e72b89ae816b 0x138a326c4770b85 0x1382705c4e108a6) (w 0x382a722c6ed09d6 0x26b400f88cf09e6 0x395e37680e701da 0x1d0432d8de1135d))) (q (q (w 0x1b5c72ec7310e6a 0x20864108e029cbf 0x267c4cb88f303f6 0x14842ab855d0ac6) (w 0x380e72b88cf1cbe 0x158c4cf8c7f11e5 0xeac1d485210aae 0x317a63fc6d71cba)) (q (w 0x373262fc3ab0752 0x395e0fb8dcd83f6 0x193262fc52118be 0x7e448988b10b22) (w 0x66272ec1ed03e2 0xdbc07e831d0f2e 0x233c19f89790606 0x154c47989971cba))))) (q (q (q (q (w 0x317c4cf87430ab6 0x1a2a0ccc1610a42 0x267c4d78cd71b9a 0x12e43a18741132e) (w 0x3b41d481990e62 0x37b20ccc6d701c6 0x2b844bc468b8606 0x233c27c833f132e)) (q (w 0x267c1d5882b153e 0x244c0b78b8d11e6 0xea44cf8e5719be 0x7c0cc81610756) (w 0x66472789ad18fe 0x380c4cd8c7f003e 0x1f2418e4199935a 0xdbc07e879790ea))) (q (q (w 0x31fe1d683ab0606 0x32944cb4cdf9bda 0x337e36b8e4f19be 0x5bc6e6ccd71225) (w 0x38c0768cdf11e6 0x266c27786fc99bf 0x337e36b874319be 0x138427184530b35)) (q (w 0x335c4cd88cf09e6 0xdbc6f64e039226 0x1cf445287f5073e 0x37942704e5d8ada) (w 0x2e9a72ec99b1cba 0x5bc4798e5d0aea 0x337c4cf8e571c06 0x39c07683ab0752)))) (q (q (q (w 0x2ade2778ab699bf 0x265c701c55d1a95 0x1b0437f8cde9cbb 0x1bac37e41998332) (w 0x12e462f899e99bf 0x38c36b84f9194a 0x14842574c5f81da 0x1d0c3e7872d163a)) (q (w 0x31fc4cf831d0dfe 0x317c4cb875301fa 0x1b5c1d383ab0752 0xcfc4bc830306c6) (w 0xeac07e835c895f 0xacc257435d874e 0x5bc479833f071a 0x2f4c53744af86a6))) (q (q (w 0x25e418188d10fb6 0x12bc48981810712 0x1d0c2cd44af86a6 0x114c36b816f0dfa) (w 0x1bb427984e109c6 0x20823a9c0e701da 0x2adc4cf8e570a62 0x3b437688f30302)) (q (w 0x7c3a98e5d01ce 0x13cc27084e308a6 0x26b4257899b0dda 0x39c07680e30dae) (w 0x380a0c0c19906a6 0x13d465241998dae 0x60446744af8dae 0x27c4d985f7016a)))))))) (q (q (q (q (q (q (q (w 0x12e421784ba816b 0x1d4e38083248303 0x233c410c33f12f2 0x267c4db88f30a6e) (w 0x2d441089b694df 0x3942410c09f1366 0xe9472488210a42 0x208604f89b309f2)) (q (w 0x34a55bc89916b1 0x20844674c5f85f6 0x27c4d980b514de 0x31fe27c88ce9043) (w 0x395c701c37118a1 0x3b436d84b90a42 0x39244108c7f1bda 0x26dc04f89b314de))) (q (q (w 0xe7a410c99f016a 0x1a2c43a4a6f9aaa 0x26dc1d683ab0e02 0x26dc4cf8def103e) (w 0x7dc2d4468b932e 0x394617383a09c93 0x208404f868b1365 0x26b46fd468b816a)) (q (w 0x28bc1818d829043 0xeb41d5833f12f2 0x38f26fdc56d0e02 0xc944d785211042) (w 0x13ec19f897917e6 0x183c4c943258e02 0x26da71ec6eb134e 0xc964db8dfb064a)))) (q (q (q (w 0x1c046fdcd83145d 0xeb41d5856d1caf 0x17dc1924e5d8606 0x1a2c05a809f1366) (w 0x2d61818814813f 0x1ad2192c6eb0ead 0x1c041d683ab0606 0x1a2e2a884b68bef)) (q (w 0x138204fc09f119d 0x6a35ac4dd00ce 0x198a3abc47b08ea 0xf9426f4e5f8862) (w 0x1bf2731c1451cc3 0x379636b86ed1bca 0x26ba732c341119d 0x13ac35a4e678c1e))) (q (q (w 0x264a734c6ed092a 0xd044af8e6b8c2e 0x39944af4e6d919e 0x11643404e6f8c2e) (w 0x39c62ff85f904c2 0x3782739c44d0035 0x97c72c4de18b9a 0x37864d78de10bfe)) (q (w 0x37941f486ed0e82 0xfa43768de09bcb 0xa5c24a8b609bc3 0x37bc2f18243132e) (w 0x1f7454f8bc112f2 0x1a4439d88a5113e 0x267c3808dc10cd2 0x1bb44d689350e8e))))) (q (q (q (q (w 0x207a73ac6d90b9a 0x267c3808def1a92 0x1bf4334899709de 0x1b6473a85f91732) (w 0x264c31189a30b9a 0x934130825f12be 0x37944db83e90dda 0x5142734d499bc2)) (q (w 0x290439c89130ada 0xeac2978c05113e 0x1d1c37e4c058e02 0x166a6f7c6ed09de) (w 0x39a4271851903aa 0x265a0eac6ed09d6 0x37bc4cf81d5180a 0x1b3c4d186690cf2))) (q (q (w 0x17fc0b286010d76 0x37944db8de11a92 0x39c20eac3e90dda 0x138c26f86bd1bde) (w 0xfa42ff806509de 0x193c2f14c058dda 0x39b40ea89a69a93 0x19427141d5813e)) (q (w 0x379610785be9bc3 0x179c736c65f048d 0x268c30e895e9ce3 0x233c6e089af0682) (w 0x1cfc4db86690e82 0x15d45e988a3145e 0x39d61d583a9171a 0x2fcc4bc8e5b1325)))) (q (q (q (w 0x1d0c3a389b7135e 0x39d673a899f1cb7 0x244c73bc2050b7d 0x29c447985210ada) (w 0x2f4c70084a9154e 0x31242fb899f163a 0x1b5c4bc8997136e 0x39d437e86dd0db6)) (q (w 0x266c1d383ab0752 0x267a2fbc6eb03aa 0x188c7044c499c9e 0x2f4c451834112be) (w 0x16842ba887109fe 0x265c4c9899b0752 0x7542fb8c7f1892 0x17de3a38e6683ab))) (q (q (w 0x1bf2624c32b0bc5 0x38262578c7f8d8a 0x399e327865507a1 0x1464226847b0035) (w 0x269a73ac5bf0b8a 0x1f741994e6f9cde 0x75473789929cf3 0x39be1298ba883ab)) (q (w 0x28ba5d1c2531745 0x2e345d28e7b8aea 0xeac1d48741136e 0x89c078887c9cfb) (w 0x26ca43ec31b063a 0x26da73fc1d5178e 0x14740c14e819cba 0x15ec04e4e838e1a)))))) (q (q (q (q (q (w 0xa6c298837d0eea 0xe7c67a8cdb158e 0x1fd43ee8a9f14ca 0x2b2c445888110fe) (w 0x2764d589330de6 0xdf637081151621 0x16bc0cb846f010d 0x41454085211326)) (q (w 0x1df43b9836f12f2 0x2b1c14d82850f86 0x2994422839f19b6 0x22243fa87dd0f36) (w 0x2b2c445888110fe 0x144d589330de6 0x12540b083fb0016 0xdf4479899709da))) (q (q (w 0x2744cb849509da 0xdf2043c7131336 0x19da04ec49509da 0xccc40c82c10bde) (w 0x1cfc09b86af0f0e 0x33d42d28a4f0e7a 0x21fc3ee8a9f14ca 0x265c379888b1102)) (q (w 0x7dc0fd88f3013a 0x1d2c3a78685010e 0x26cc005800907fe 0x57a082c99b0b42) (w 0x65e1d383ab164e 0xeb41d583031c3d 0x39fc08288ce850b 0x144c00d410583aa)))) (q (q (q (w 0x1ba454083e50302 0x15b44bc84df0236 0x26b43808a2f050a 0x299427684950282) (w 0x23ca1ffc6f310fe 0x26dc043809d03f6 0x2c2a043c4c107fe 0x38fc39643ff8d96)) (q (w 0xe244bc83031bf2 0x18944d78e2d0e66 0x148429888f31326 0x220443f8a9f19ea) (w 0x265c70b86f3136e 0x7544d9809f010e 0x2f1c4cd4087820a 0x146c28984b8820b))) (q (q (w 0x26cc04381048eeb 0x378c4bc408783aa 0x264c1f48e1a820b 0x21e04388ce8efb) (w 0xe3428d8e21119d 0x1cb41a982b30306 0x1b842a98e830e62 0x20663a28e348f37)) (q (w 0x26cc04f80170f36 0x1e6e043899f03aa 0x23ca540c6df1b15 0x7544d9879b1c86) (w 0x75471189b28f37 0x37e470a89ae958f 0x4044c983030c4a 0x35b42a088390f02))))) (q (q (q (q (w 0x2ca4440887f153e 0xe9c00580050de6 0x128c389840307f6 0x1e6c2ad8187158e) (w 0x7544d98087133e 0x26cc043899f1032 0x10c4739400583aa 0x2e39685c50b7e)) (q (w 0x4f40af80751cb1 0x1d144d78cd71226 0x12e46c486cb0016 0x1b8427b81150eea) (w 0x26b41078005132e 0x267c3cd855b013e 0x5fa002c8cf010e 0x1862005c5190b1e))) (q (q (w 0x1b2c35a417f8cb6 0x1d1473a43fb8d82 0x186664b87328807 0x1af4271805d032d) (w 0x5040bf87350d6e 0xd7c4cb8403135e 0x6c2ad809d06a6 0x163400585b1030a)) (q (w 0x5c4d685190b1e 0x1df426f400b89e2 0x233c27881410016 0x26cc04f80051336) (w 0x16043899f03aa 0x2e2788e330d69 0x12044588e390fdd 0x16fc2de83770e92)))) (q (q (q (w 0x244c0b9820911e6 0x14644d989b7110a 0x39046f8417f8a26 0x21fc54f87371c02) (w 0x13dc37989971102 0x26dc005899b02fe 0x233c28c851b1366 0xfa412f81628017)) (q (w 0x1bcc6318e0e82c7 0x5fe09381411336 0x4544bc8a3b1729 0x65c07889970236) (w 0x1bcc445876f02be 0x65c03a8e36832f 0x5c2d8819782fe 0x1d5c4d7435f919e))) (q (q (w 0x26b46fa86250b82 0x22043c280170b62 0x21fc39b84c70ada 0x13c44cd83a90de6) (w 0x2c467899306be 0x7544d98005136e 0xeac043899f013e 0x2e707899a800b)) (q (w 0x21e3798df51101 0x37e404fc7c90635 0xd8c2f1872d044e 0xc0c57586df0c9e) (w 0x7546f189b683ab 0x173431289af0f0a 0x187c4d18613134e 0x21e4678993010e))))))) (q (q (q (q (q (q (w 0x257c043833b12f1 0x21e46789930c56 0xd7e467833b18c1 0x100e3808a7f0e79) (w 0x17142b68745136e 0x6c41045198b7a 0xc3424e80ee8b63 0x12e2084c13b0212)) (q (w 0x32fc47947578932 0xb6c56547759226 0x34423c2c6a90efb 0x2b241d1479b8036) (w 0x20863278d369033 0x16c623a89ad0b61 0x39823cdc9ad0f35 0x22162c688398282))) (q (q (w 0x179a563c2b50cc9 0x162459a4ac98b9a 0x4fc093800a9617 0x2c4636f8c8e8017) (w 0x265c1d383ab164d 0x31866ef84ac964f 0x318e23d85590a31 0x37d43278e810b7d)) (q (w 0x187c01d89a30bca 0x12044c98a3d0132 0x318c28c81b90562 0x3f4479820f036e) (w 0x2a7c6b684ad0a42 0xeac37988cf1102 0x265c4bc8005074e 0x2c9e043835f164e)))) (q (q (q (w 0x323e2c4858d0f35 0x233a593cb271c69 0x131c4cd4c97841e 0x1cdc2b68589197f) (w 0x1bcc37f887f0a3e 0x141d583a9050a 0x155428c85b1092e 0xd7c4bc8c9718c6)) (q (w 0x2c9c34689af010e 0x15b42c78cbe8a33 0x2c2631c3ab0752 0x57c02b8451017e) (w 0x318c2de800b03c6 0x244c07888cf0412 0x141b78a27063a 0x14644798303010e))) (q (q (w 0x1cdc445876f0fea 0xd7c4bc86f310fe 0x2c2a98dd28017 0xd7c4bc8b27050a) (w 0x21e1bd835c8017 0x2e0c52e451991e6 0x1b2c3964b278266 0x109c21584b51707)) (q (w 0xdbc5a74c638dc2 0x32fe70285ba992f 0xcfc4bc8303010d 0x15644cb89b711e6) (w 0x21e29085510aae 0x8242cf4cbf997e 0x26dc5f989ae99af 0xe6a67ac7430e8e))))) (q (q (q (q (w 0x66417389970fae 0x167c1a0815312be 0x23cc1b78e5d136e 0x824109820f1162) (w 0xc0c67a85c503da 0x32fc043833f12f2 0x2fc2043c40b080e 0x21c467419986ea)) (q (w 0x1462043c00b1366 0x244a1cdc5210a92 0xea42c58519964e 0x14622cfc56d0756) (w 0xea42cf879b0b22 0x323c4cd856d0756 0x1d4c4db45199bda 0x265a3ebc5210aa6))) (q (q (w 0x23cc3eb836f06ba 0xc0c29088cf041e 0x16ec2e18deb12f2 0x2c4d980870a32) (w 0xd761598664810f 0x2c4d98e5b010d 0x18a46fb86fc810f 0x146600589b31326)) (q (w 0x269a0cfc5b1033d 0x2c4d986eb1cd6 0x265c181839a8faf 0x1b7436d851f12f2) (w 0x1f5c28c86b90d7a 0x2c4d98005033e 0x1d0c5494519810e 0x26cc28c89b70faf)))) (q (q (q (w 0x147c0cf49138016 0x151c0cf4b27800a 0x244c36086c5164e 0x67e0438519136e) (w 0x266c3cd858b1b99 0x21c0cf8c8f089a 0xcf42cf8978833f 0x167e647899b0a33)) (q (w 0x147c4cb839b136d 0x1ae435e86db0dae 0xcf44bc83030dfa 0x2c4d9859f000a) (w 0x37ca1cdc19f12be 0x26cc1cd859f99ea 0xe6e0cf895f0016 0x244e37e86d91ba1))) (q (q (w 0x16c44d789930b3e 0x21c00589b30736 0x269a1cdc19f12be 0xe6a2cfc6eb0c1e) (w 0x2c9e00589b31c7a 0x25e45f8c7011459 0xcf44db899711e6 0x147c2a385450a92)) (q (w 0x1459389af0b62 0x1b040cf895f010e 0x2c4d9839b0d8a 0x113428c879a8b63) (w 0xe6c376899b0b62 0x2c4d9819f12be 0x167c489419f810e 0x264c00589b3135e)))))) (q (q (q (q (q (w 0xe6e043819f08f6 0x17dc4d38dbb1ba1 0x10ac4c989af0736 0x21c0cf842708f6) (w 0x26cc727800b1366 0x399472c400b8016 0x67e1b8831a810f 0x1cfa1cdc7dd1a99)) (q (w 0x15d472b45199522 0x2c4cf83ad0756 0x352a2cfc99b0606 0x23cc2d8c6db022a) (w 0x14842978537132e 0x267c19f89790ea6 0x26bc3a089b70016 0x39f44cd45f7810e))) (q (q (w 0x26bc005899f0bee 0x1b646ee45f7810e 0x257c489c6fd0ea7 0x2a464c985f70682) (w 0x2a443758ba3134d 0x257c005899f0752 0x1bb44894a918682 0xd044af8a911336)) (q (w 0x264a2fbc9930bee 0x13cc2cf47538ea6 0x167e19f89790bee 0x266c1d583a9171d) (w 0x17dc005899f09e6 0x1cb436481d49227 0x244c40f8d6d0a42 0x268c2cf89b70c9e)))) (q (q (q (w 0x264c19f89790c46 0x13cc4cd8e7d09f2 0x2c4cf8087135e 0x21e72a87530bee) (w 0x75623f809301a5 0x1a82043c087119d 0x33e22cfc6a9089e 0x26ca2fbc9ab1266)) (q (w 0x1d4e4c980871c56 0x26ca489c5cd0bc1 0x1792499c0870d1a 0x3c456e89ab844e) (w 0x26cc64a84bb12f2 0x125446784ed010e 0x2c9e33e86a09523 0x222c0058e29133d))) (q (q (w 0x323e04389b30de6 0x5fc26f856d1c21 0x323c4bc8109081e 0x24d43798889108a) (w 0x26cc005899f000a 0x386a0bfc8cf010e 0x2a441e5817f07c6 0x21c4d9864f1326)) (q (w 0x158447986e10a42 0x24cc4d788cf09da 0x1d4c2ae854b0f36 0x2c5e3899e82ff) (w 0x5fc4cd80871366 0x21c6f189b282ff 0xe923cdc17f136e 0x26cc1e58993032e))))) (q (w 0x1408484ed010e 0x26cc70c88cf192a 0x81c3ba4005810e 0x21c4d988cf041a) (w 0x32f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,7933059317932277866563),(5,1843267),(6,14794586003383372529668),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(24,124521868339641412000743429),(25,544758906216522944908151144581),(47,1004398385019674767),(65,25942836127355921462632720756362311845709443399697),(67,2039875),(78,1139528917520195737),(79,1855516035382657060),(88,549707643026093256057979797638),(90,1878068121400131637),(111,126033542186047456325828627),(117,11363577188362316300317),(130,98964436099139),(132,968373436022988947),(139,544983389171138582),(177,1040457422433755271),(178,1121523316177813670),(187,9224371956933029240979),(191,139103053717571),(192,9002984002601856114836),(202,175928101806101),(203,88520417845315),(204,1711436586065731629),(206,837758051981418645),(207,1387177408264028196),(234,72845344589573134576918664),(245,9187586565073077551201),(249,29319845718422569682706454),(273,12081062043),(282,10773348923201055662084),(283,6863004042621361627236),(291,810742502202318980),(292,1026915284316102788),(293,1026919682631049348),(300,10847144907794660253702),(305,72845455238512379174199438),(306,126455515504774),(315,26390829465622),(322,67078330015797),(392,102266662445202),(396,1387141674136010772),(401,92369178107977),(402,1153058409308528856),(403,23689920544),(408,579423947990079194407487381654),(422,15975429839976319565850),(430,1135039063399170237),(431,12147695683),(446,9335025395928627650713),(450,8633927506343123763357),(458,1564830),(459,9187451443338951557268),(461,20871757918),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(481,11953940561512800755716),(486,125358554316997),(487,116561924366468),(488,125358017388676),(495,12027736546106405347334),(496,12027736550504854511622),(501,126458200178887),(502,9003042556543501901988),(503,126457663250566),(509,1130525566757953671),(511,1153060607593439420),(513,8389599326),(514,15053020595190753755202),(516,923326993851793540),(519,932334193106534532),(522,986377388634980484),(524,119860593524899),(545,124825760262757319745069129),(548,9445872506202488479932),(592,981902380739747986),(599,9335174021313602404500),(603,990910679573102740),(607,9261364524272049627284),(616,1153058410315030681),(617,125354526711849),(618,436900847075950624),(619,68010194893611054185111712),(620,14966907031),(623,999917878962077846),(626,23690330206),(645,129661795582611912733114394),(652,495449291633590304),(691,1135030266232471708),(693,14315177864286972772396),(719,1153054011597381808),(725,3579091739247529689110),(728,9187469458837173674137),(741,1819510331262394434),(754,129757741613220),(757,421967749281312230811522458248172875595780),(762,68010047306143267042885789),(763,277318820447446740839849852944),(780,633901772974231069891986161824),(805,13429734148748914294828),(806,77379554490087314904318097),(816,29319919527919614859722784),(817,1080994217999302828),(818,1135039063399170220),(819,9002984003701568995476),(827,13503521126143398363182),(832,131957436039342),(833,131407076245678),(837,8302007727800557535380),(838,8121098307),(858,9076798002144061571207),(870,77380587498732848476881044),(904,138555311210682),(909,1711436585126035516),(911,562996686222671901),(921,1153060608667254972),(923,3383639),(936,14351864145614343290884),(937,1867843),(938,14499438098204019703812),(939,9003002018649833898131),(940,14647012050793696116740),(941,4612100396326377136148),(942,14352044302795457003554),(943,14942159955973048942596),(944,3318039),(945,15089733908562725355524),(946,76473634987712128990462130),(947,14499618255385133416482),(948,15385147558008749203476),(949,1121526064957112516),(950,210014908899359),(951,3547445),(952,27716395046),(953,3318029),(955,3547409),(956,15237560077027937501210),(958,11879260192),(959,3318037),(960,3350805),(962,9445818463005818429472),(964,3514653),(965,3350807),(966,3186971),(969,3350811),(970,240186060246653767126660317196),(971,36875853429412795251048468),(972,139104663568468),(973,121510329606197),(974,3383583),(976,3514655),(977,3547423),(980,3252517),(983,3252519),(985,3350823),(987,3481897),(988,3547433),(989,15385134029617613914138),(990,15495814494059871223834),(991,14610298719827390726178),(992,14352044320389790793794),(993,14905446625006743552034),(994,15089914065743839068194),(997,29319919505397767626555414),(998,3579082729299831734292),(1000,125350030385157),(1001,117654522871849),(1003,1139547611433017560),(1006,3547447),(1007,14499618272979467206722),(1008,14794766178158820032578),(1009,14942340130748496445506),(1010,1787985133870800962),(1011,887303695062114436),(1012,756685010740740136),(1015,8120664096),(1018,3547457),(1019,1769970735361318978),(1021,2150183033198643116711202311913476),(1022,3285317),(1023,462802630415447561746729438637236268081213),(1025,3252551),(1029,3449161),(1030,3514697),(1031,1837524729771876418),(1032,3252585),(1033,14610298737421724516418),(1034,1878068121400131634),(1035,1945622115810689074),(1036,66524480405536),(1037,1026900988382969956),(1040,77380587606848379813331131),(1041,563000536660877332),(1042,1711436586065559605),(1044,2048756128993477216201435653578774),(1046,4169428083101051199520),(1047,188574432346206),(1049,729663412976517192),(1052,8191327264457945718919),(1053,12950091770787864870978),(1054,954843394345042004),(1057,2891897),(1058,3514721),(1059,1134987379439861884),(1061,1080944183911415920),(1062,963850593599782998),(1063,1035908187637710950),(1064,83572682702980),(1065,3416421),(1067,1008886589873487968),(1075,810728206269186100),(1076,80273342496840),(1079,3481969),(1080,1540284404713824326),(1082,1860053722890649650),(1083,77380587593326035388268757),(1084,67076719509535),(1085,4564081965550534640428572447301767),(1086,63144577348983256523580516646682796082),(1089,3121529),(1090,8302007728900203028615),(1094,3209972185996139421725),(1095,138548934582325),(1097,138546787524649),(1098,15301812265),(1101,3137845),(1102,1117012568181407864),(1118,131951059410985),(1128,170430141186079),(1142,25703104534),(1146,68725315641375),(1158,711649014467035166),(1161,1099008066954502340),(1162,689133764974657566),(1179,5192923329040936262423041348542620),(1191,633901773896676373164203933900),(1200,633901773527669425848832401556),(1213,7859069664260307075112),(1226,66524010512413),(1228,8052963392049551181626759792738308),(1230,1080990366486618164),(1232,11438062288574054326303),(1234,125354929758238),(1236,15301812337),(1237,129757741613093),(1240,125358553636948),(1242,1116972980930379896),(1244,131956831363173),(1299,175925887229981),(1300,12618036868861838114889),(1301,626473226892776360600414953525),(1302,563017029335293981),(1303,25636610142),(1304,1540282755446382614),(1305,6383316631413488566420),(1306,1531291499445788740),(1307,114860497212369227316109380),(1308,25636356179),(1309,98966516506685),(1310,108313439240333),(1311,3383607),(1312,210015110307871),(1313,3416445),(1314,37783433305411993916112928),(1315,210014909112423),(1316,77380144799411771899838671),(1317,544759509646406076895413289100),(1318,20804755478),(1319,27716730902),(1320,23019110422),(1321,8302039248048467902494),(1322,1540282755446104086),(1323,175928370397215),(1324,77380587570808037050065044),(1325,20804182038),(1326,170430141210655),(1327,105015374364819),(1328,1531274456680013844),(1329,3449175),(1330,3383679),(1331,3137917),(1332,68725785722940),(1333,563000536795152415),(1334,32988704587808),(1335,32988704538646),(1336,1540278907021344799),(1337,5839167519),(1338,8744567407048492089396),(1339,8744711522236567945300),(1340,1121515614495309896),(1341,977365239832772680),(1342,119305065463880),(1343,3137657),(1344,9445872513900143747292),(1345,72846082459336082153635976),(1346,3468402264857574031380),(1347,117661570228358),(1348,7674552683927042113669),(1349,8006643616846426308648),(1350,8449599696438547349637),(1351,53332421550112),(1353,1153060609539883224),(1354,1153058410315055317),(1355,99516070953000),(1356,67076518019104),(1357,3449141),(1358,977365238222078024),(1359,3416405),(1360,2892117),(1361,9335151512112632447172),(1362,3448953),(1363,1540282755446382662),(1364,9445746394416664543327),(1365,2892097),(1366,1445708813008764960),(1367,2629941),(1368,210015110414430),(1369,4612235505416387600413),(1370,1535756613347213332),(1371,237502900961340),(1372,9445872513900344999997),(1373,12986944728738130296861),(1374,4462664967282317123048100322132100),(1375,25636610158),(1376,84120693014568),(1377,2810177),(1378,2531449),(1379,1135039063399170189),(1380,1099005318040944804),(1381,8120565792),(1382,562997785398607903),(1383,67077591662624),(1384,2629943),(1385,57429843203460139597349006),(1386,702645662562713628),(1387,689132662241525788),(1388,12986944727638753280032),(1389,14462634679850460397574),(1390,66524010545172),(1391,67101249760377172994998414),(1392,12544222866021097578525),(1393,169328347742228),(1394,6198795141428650868776),(1395,136905640345652),(1396,9150274193224595308596),(1397,9445872508951536042172),(1398,633901773896568258178059108436),(1399,139104663273524),(1400,2150158270771006118241827568320546),(1401,3088693),(1402,9003002018649968648340),(1403,1720563080452825158),(1404,9445872513898734067869),(1405,436900846270545952),(1406,4612122919274464018464),(1407,65287861030954679275782280),(1408,210014305050718),(1409,9335025395928627650708),(1410,1697925787183448124),(1411,6198831174628346757150),(1412,3416373),(1413,76472860116370793573269658),(1414,9445872508950931939516),(1415,9445872508949925167261),(1416,9445872513900143747260),(1417,2793781),(1418,3136315825087020564500),(1419,977365239832690760),(1420,3137857),(1421,60479448154144),(1422,3514709),(1423,1134990675491397717),(1424,76473782561672966145056988),(1425,725165861937872926),(1426,3449209),(1427,9445818463005751771311),(1428,544983389372448788),(1429,68010047053911997807755400),(1430,8302007728899599098006),(1431,25636380763),(1432,9445872508952140095696),(1433,25636356147),(1434,9335052421375286984858),(1435,77380587521269540660576461),(1436,633900564749437274058326179992),(1437,1531270607113969684),(1438,67103463383179566070808718),(1439,563000534983131174),(1440,25637544030),(1441,1720563080452825110),(1442,113260906135695),(1443,3121461),(1444,1391681012522254396),(1445,27917778976),(1446,270245118056103968),(1447,270245118056071188),(1448,32988905865236),(1449,14020088513049399885853),(1450,227057540538399),(1451,138549740404837),(1452,208915598639164),(1453,62870636662092569238446216),(1454,208915598770236),(1455,115461677146726358398419094),(1456,9076897086833086128283),(1457,1135011022027194523),(1458,563017030879133756),(1459,176480005660703),(1460,1720442135448969310),(1461,136903425425460),(1462,20737048614),(1463,270245118056120356),(1464,27649343520),(1465,37783433305411991298629661),(1466,9003074081738141663332),(1467,32988905914400),(1468,67101286662874168734933134),(1469,3121473),(1470,563017030140428317),(1471,1008928926440472731),(1472,554661822473859659052858130574),(1473,9445872510601273245907),(1474,2213848007116409012244),(1475,74357940935341590908985522),(1476,169328817643556),(1477,37783433282875301464260644),(1478,1540284404713799750),(1479,1860039978257104966),(1480,1387154318989631508),(1481,67102393444997844392067102),(1482,169328817643540),(1483,3137847),(1484,140754200223957),(1485,1400667318371532822),(1486,86871619936289),(1487,2271904730338006202848682145497134),(1488,131951596478505),(1489,463924093772152873),(1490,3137879),(1491,549490837424848966),(1492,67076517937190),(1493,92369178206281),(1494,2150145892881844370974053398265860),(1495,623995533130319274531454812356),(1496,9335106447525834768546),(1497,29058531360),(1498,1026919675986346025),(1499,1400671166997774358),(1500,1139531116677685405),(1501,11879637126),(1502,1139536614974398628),(1503,563017030878855200),(1504,20804182054),(1505,125354527039561),(1506,9335106447525364908189),(1508,549492487162134560),(1509,8191138083033805144206),(1510,12544348966810663952413),(1511,95668787273862),(1512,109413085282471),(1513,3514711),(1514,74357239914028594649227462),(1515,9076811514592278274246),(1516,563003285909930015),(1517,841872979896949730667626405970),(1518,2810167),(1519,25637642334),(1520,125354527039529),(1521,131957435981998),(1522,23019364446),(1523,563001636306985030),(1524,208915598770268),(1525,25637412989),(1526,188569599918102),(1527,66497856833789775383339156),(1528,68725181423645),(1529,68727060586549),(1530,116555011227689),(1531,274853821881965740856030101538),(1532,12544240884268099321929),(1533,4949474988139360190908788021829652),(1534,1026919682361860148),(1535,131956696973353),(1536,210015110225951),(1537,131956697530441),(1538,9187519004481194483847),(1539,117658348167263),(1540,74357940935341591244529842),(1541,66499000599473590939918484),(1542,125356405588009),(1543,125356406538292),(1544,77380144799411771631329440),(1545,14020088513049064480837),(1546,1531305793096949828),(1547,70730683680981960566825122),(1548,1080962871514791977),(1549,1080962877890306100),(1550,1099004218326949925),(1551,7932901679850289528979),(1552,131956696752169),(1553,131956696743977),(1554,15385147558010427047996),(1555,9261364506677514371220),(1556,75566055071195379098968221),(1557,963862685744357416),(1558,131956697530440),(1559,131956697530480),(1560,15384967400829044949012),(1561,125356406153268),(1562,1026919678670872628),(1563,227069955653670),(1564,79172421296209),(1565,66497856775238581375606917),(1566,1139536614974136484),(1567,1531332180906229780),(1568,12544222866021097775172),(1569,2810165),(1570,3210102802481169088534),(1571,77379554463065167451390111),(1572,9003074083391570157749),(1573,175930249314333),(1574,68727597662268),(1575,176480005619772),(1576,68725651243040),(1577,1531332181376016466),(1578,77380144799408473029337248),(1579,117655328178217),(1580,131955758006358),(1581,77379554476576516559077533),(1582,14020088513050473963580),(1583,72845455238512378637287560),(1584,25692699239116721896177684),(1585,77380587498748243787522253),(1586,9002984002601855197205),(1587,75564874335441879278280861),(1588,1031448573777313925),(1589,1080949677375168540),(1590,117661570228391),(1591,66497856775239681491239059),(1592,114859316620739711664037908),(1593,1026906481846722588),(1594,63475173286816934754680979),(1595,77380440041887594685456518),(1596,68725181243421),(1597,4868332964280174423327107244474504),(1598,1445708812874547232),(1599,1153058410180837587),(1600,62870046267194771252543621),(1601,68725315903519),(1602,9076811516241478590614),(1603,9335174030111373131952),(1604,594278926303732231058777817224),(1605,66497856896837421320347796),(1606,15436029993),(1608,1108012517093875847),(1609,7010483411371250794591),(1610,968391031027835033),(1611,238718270189051924),(1612,1067447680156934276),(1613,9150296698028592652373),(1614,62870636594538024132477063),(1615,9335151509363249086587),(1616,562997787680301078),(1617,1080961229026295973),(1618,76473561115161943271424148),(1619,9445746396616224669791),(1620,1108016365720871110),(1621,73752444949314401467441285),(1622,562997787881807901),(1623,138548934672445),(1624,16107118633),(1625,9261364533069014925476),(1626,77380587570812985120686244),(1627,125355601207437),(1628,170430141087775),(1629,138553766936697),(1630,51682885672982),(1632,9445872506201682968733),(1633,25637544058),(1634,14094443011076001415334),(1635,7047444454062500708488),(1636,15384967400829514850324),(1637,968373436358566035),(1638,20803928083),(1639,136354743590953),(1640,3579091739247865233428),(1641,9445872510600199241915),(1642,210014103674911),(1643,68010305583082145873928345),(1644,9150589481488032718968),(1645,210027525054511),(1646,1396143375027191815),(1647,1153058410180960472),(1648,23690199062),(1649,208924121587772),(1650,1711436585461653564),(1651,15302434957),(1652,208915598762076),(1653,72844237712862870622011528),(1654,7969961827575153287318),(1655,208915598639163),(1656,229256563884124),(1657,210014908588079),(1659,210013029539887),(1661,14020966716625668907040),(1662,389329884951174369968181175419464501657618),(1663,25636462686),(1664,25636356155),(1665,9003002018100078477460),(1666,96723400747705694110318624),(1667,14094897806459651350560),(1668,108312969494662),(1669,175930249535520),(1670,8634103167071704154212),(1671,7708216907519667890909368912805932),(1673,25636487227),(1674,72845418376549429549342860),(1675,2271899778577775274351287710793772),(1676,15053047628335000698926),(1677,23689822240),(1678,14905446625006944854050),(1679,981902380337037398),(1680,136347495735337),(1681,136354743648297),(1682,29058629664),(1683,63472786966907651102848931731830308898),(1684,1531274456948449348),(1685,9335151509363249086651),(1686,21542715414),(1687,51680267993110),(1688,9335183041156771053688),(1689,348491185552484634634873119233963940348066),(1690,73752887684684622807072900),(1692,1139547611097391317),(1693,126450615779369),(1694,9076883578782177681574),(1695,4612122919274463854624),(1696,70730204155725630730969234),(1697,8634103167071704154309),(1698,4949487368146208612756414021615764),(1699,14942340134597927993410),(1700,9335151512112632447140),(1701,9187577547977144311956),(1703,16107995177),(1704,12987070831177568092189),(1705,74357461301979076122427542),(1706,21542354966),(1707,9076838540037124849798),(1708,495449288546189343),(1709,508958437691097110),(1710,1589821251701587988),(1711,29319919527918515347783700),(1712,968389929234120836),(1713,66498484090639526938181777),(1714,72845455265533977341075596),(1715,1080981565091790889),(1716,1035945568818085929),(1717,175925014822929),(1719,130307430326404),(1720,12101960372664677203976),(1721,170431214927919),(1722,7674638256168252850309),(1723,9150566960191495512184),(1724,8523368657784919343254),(1725,1711436586065690677),(1726,88859811269304740122779671),(1727,515044718053547161499015979150),(1728,1585320401457291293),(1729,1724945734069534770),(1730,6198822165229935296552),(1731,5071211541165059919798140304507026),(1732,9335065929974743072916),(1734,4169428083102863474761),(1735,1067452079008948356),(1736,126457663250569),(1737,9076811512392851906713),(1738,114856402354971225879183420),(1739,1085493418036592804),(1740,29319919505397765076410390),(1741,29319919527919614859411478),(1742,563003286043926557),(1743,50780529785106249844555816),(1744,609136020532996765652402487430),(1745,75264118746180299598749830),(1746,1035920281392717864),(1747,126455112474664),(1748,2028429149014349121198275170451460),(1749,1008898681883779112),(1750,76473782561666368001245357),(1751,9003096601389706944685),(1752,1080956277666422824),(1753,6198813158030546354216),(1754,1585320400987488287),(1755,1099008066954502308),(1756,4612149942521160179785),(1757,1121526065091354820),(1758,1121523316177797229),(1759,9076770979996407218326),(1760,1121527164602982497),(1761,57128128270896396512624776),(1762,29319919527921814218211350),(1763,8389599342),(1764,20804059171),(1765,2539555),(1767,544986138151632964),(1770,2547833),(1771,8120606742),(1772,75566940623003906559590578),(1773,75567051312475548071641266),(1776,74356907868128918665224327),(1778,77379554490089514531528857),(1779,9003002018649834406021),(1780,9187469459386929922181),(1783,1121530463808921815),(1788,227065996009522),(1789,4612235511464305770546),(1790,604186376475677435718452682900),(1791,188572754436118),(1793,68725651185696),(1795,1121523316177100897),(1796,633901773859782876769642258580),(1797,9076770979996205965462),(1798,12618536770069408038979),(1801,1585320400987529245),(1806,3375225),(1808,8302025742199402438809),(1810,175928370495517),(1811,175928370438173),(1815,4462669916623847844076646281920645),(1816,12684566560),(1821,76473450434700800018350225),(1826,9187478466036428849302),(1827,9335178530960543547549),(1828,1585320401457348639),(1829,9335065929974743187604),(1830,1950091627557437460),(1832,175924612169745),(1833,436893147541536799),(1839,1080994217999245484),(1841,8191327264457945768071),(1843,1139543212782297220),(1844,1121518367436087431),(1846,71637304344289428509073540),(1847,549495785696673833),(1848,4949494796088970878297956299374724),(1851,77379554490089514531545245),(1852,29058547750),(1853,210015110307927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2639297,get4 s2639297 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2639297 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65c458846f1325 0x267c00281ed0b5e 0x1bcc44488450016 0xea470680871366) (w 0x1cdc005899f0756 0x21c4d986f310fe 0x26dc290879b12f2 0xfbc26e400582fe)) (q (w 0x146e7899682ff 0x26cc1d383ab0a42 0xd7c4d94005810e 0x26dc0828197810e) (w 0x2dc2082c0871366 0x17da1afc36f03f6 0x13b457a43a58532 0x9a41d245f78236))) (q (q (w 0x2f040fe839d0576 0x1c241b1831b1a0a 0xc0c1428df90e6a 0x1f743b7819712f2) (w 0x1bcc445887f0fea 0x21c4d9800b133e 0x26bc32786df000a 0x26cc34681050ea6)) (q (w 0x126c2704005810e 0x179c6c785e08017 0x2a8a043c6bd0d9e 0x1d1457541058dbe) (w 0xa16286859a832f 0xe962a986e10969 0x16f2346c40b0b35 0x7c44ca47538ada)))) (q (q (q (w 0x1e6e29087348eeb 0xe7a458c2ad048d 0x7c41e48cf86e2 0x23ce4ec801b002a) (w 0x137c27083e91ac1 0x24c0db49338dde 0x2cfc2d28ba8932b 0x1a024cdc70114da)) (q (w 0xbc43504a918596 0x2a8e3998bc50cf6 0x2a1a08bc48b022d 0x2bd62fd85fd0dde) (w 0x2f1e21285070809 0x91a54ac4f51529 0x1dac1558c8f8086 0x2bac39686c90bc6))) (q (q (w 0x22aa65fc7410c9e 0x34aa67ac1fd03ee 0x1d8a67cc297178a 0x3092682c0f701fe) (w 0x7c4284d118a5e 0x34de47080150036 0x2c2e2a3849b1615 0x283a6a6c3590305)) (q (w 0xa5a6b6c6130c4a 0x1d8c5e34d8b869e 0x1c6418e87170056 0x4f457f4dcd8636) (w 0x35366a681e29ba3 0xdee380837b16a5 0x8d25a9c3790e31 0x1d7c3d4813519ba))))) (q (q (q (q (w 0x132a66ec7c30f7e 0x1f7439b833700aa 0x374e09a888b10fe 0x22946eec5751685) (w 0x377e3ed87dd17a6 0x67e10b821b033d 0x378e3ed8bd31461 0x20526f5ca5d0266)) (q (w 0x250437684e10912 0x1f545d4856d0aea 0x87410d82190666 0x122c6fd4ded8e02) (w 0x13e44a0893d0aea 0x86c3808ded09e6 0x7b40af4ded843a 0x1fac13883a100da))) (q (q (w 0xccc3ec8a3f0f6e 0x8641a0892b05d2 0x3c4036c2170436 0x25643a089510df6) (w 0x1b44a846fb9bda 0x1bec4a284fb0e8e 0xcfc497406d81e2 0x8646ef83368df7)) (q (w 0x67c37d47b78436 0x1edc4a2874312b2 0x250419b87d51612 0x49c10d8219027e) (w 0x15ec0fb8d5a8f6f 0x1d0c3a0894512a2 0x1f54584819f12b2 0x8641a0892b0672)))) (q (q (q (w 0x356e5328c008fb3 0x49c3db87d91215 0x2912036c06d0df6 0x254237dc53706ee) (w 0x18a449c47b78c52 0x200c43247d99256 0x120410980d09217 0x8646ea83329bbf)) (q (w 0x193c6db4ded8436 0x2fb42644df1847e 0x37ce1218c3c97db 0x25526fac33f118d) (w 0x37d66fa8ded9bda 0x1cea6fbcdd5066d 0x10c41e74df9972e 0x38062978a609bf7))) (q (q (w 0x34f2702c46f0b5d 0x112c57a4d3d84ba 0x11545434e0d8bfa 0x67a708c5fb1c1f) (w 0x67e6fa892f1612 0x8640cf87d51b91 0x37262908c52833f 0x385621b82b50cc5)) (q (w 0x1eda70bc5750b4d 0x14845fc89491622 0x2a7c18d83630e62 0x86c6e587d51612) (w 0x1ede6fa892f042e 0x1bfc40a87d51781 0x24bc10e821b0432 0x1b5c3db421d9bea)))))) (q (q (q (q (q (w 0x2564245821d1bda 0xd044958939033e 0x231a10ec8c71bda 0x85c10d831f00da) (w 0x1f22036cdf5125e 0x24bc10c806d0ee2 0x37b410e87719bea 0x1ede2ad8730843b)) (q (w 0xdbc398856111d5 0x1f54584831b06c6 0x86c10c86c10666 0x1b846fa892f042e) (w 0x67c4ac821d127a 0x85c26888c6842f 0x2f0210bc21d127a 0x1dc410b421d8fba))) (q (q (w 0x1dc62b08730842f 0x37b2475c2ef16b5 0x11342e24217842e 0x24e6562831a9257) (w 0x150a4a4c7071029 0x1ab45c64543883e 0x12aa562cd070876 0x67c4ac4d079626)) (q (w 0x13cc463419f8dae 0x1bb437e82171282 0x67e0cf82171282 0x1dbc1b8852f156d) (w 0x1d1c0368959128a 0x37d4497819f0e82 0x67e1b8899a80db 0x1d043a38959128a)))) (q (q (q (w 0x37d4497821b0432 0x2504036893d1732 0xd043ec406d842e 0x1b60368951118e) (w 0x86410bcdd51781 0x37d4497806d12aa 0x86602183ce80db 0x86e32a847b0d51)) (q (w 0x170a30cc5570c31 0x32923ecc2130902 0x231e24a86e109d2 0x6fc25b86e519cd) (w 0x1b9425c492f8972 0xeb42e5493d8aaa 0x1f961d687e48b97 0x1fda407c3ad101d))) (q (q (w 0x77402f43ad875a 0x1fde21b8ac680bf 0x39124a0c6db1a95 0x1ba42fb4945892a) (w 0x7ae37581ea8bef 0x20824a8c42918c5 0x1bac6ed48218dbe 0x25663198bc692ab)) (q (w 0x223243bc54b10ed 0x5c6d1488d83e2 0x2b1e0fa8d6a9337 0x2af243dc41110f5) (w 0x7ec5be4abd8236 0x2f1e0fb8d5896fb 0x3312631c6d9197d 0x16042214ca58d82))))) (q (q (q (q (w 0x32fe2ba8d988887 0x16662cc84110b39 0x16762fe86c30c01 0x110a2fec5751b19) (w 0x18844ff444388ca 0x14b420244658c2a 0x1b2c6fe46018a46 0x158439887330d9a)) (q (w 0x3502662c1210712 0x10c6b74ce7803e 0x1b3439986cb097a 0x1584090838915f2) (w 0x32346d34d418dc2 0x356670a81be9a97 0x4b46b5cbe51461 0x4d45f284ca9b1b))) (q (q (w 0x143bd875107b2 0x6342854d9980da 0x33a418a84050202 0x227c4518a43102a) (w 0xf541eb880f0e7a 0x4d43b18be5098e 0x35ac0368d99000a 0xef41dd848b1b1a)) (q (w 0x2994517418d8772 0x1c640c684aa97cb 0x122c5f28891103e 0x12a45f2881e831b) (w 0xc7a0c6c48b031a 0x1b46d44be58466 0x12ac58983209ad7 0x1cb4397852106c6)))) (q (q (q (w 0x4410281849b1b 0x32dc12481bd037e 0x6f633c81ea830b 0x926385854f15f1) (w 0x8626ccc4310e65 0x369e2f18da3885e 0x2fe42568d050c01 0xd241994da980da)) (q (w 0x34365018d0c8693 0xe1e32b83870e65 0x49600b800f0249 0x35ac20285290951) (w 0xcda6e5c06d0ec6 0x12a26edc12d0612 0x290c54f85391826 0x1d443bd81009827))) (q (q (w 0xf4425e4ded80da 0x288c31289cc9beb 0x281430f89c89bfb 0x184c5094e159352) (w 0x386e2c18b429c33 0x187c4df4e1f8266 0xc0c0cf4e2393e2 0x24ae49585be833f)) (q (w 0x38a609681351bd9 0x1702715c55b0e69 0xe92716c47b0ab2 0x2c143794e3389d2) (w 0x38d61ba8718960b 0x35561818d550739 0x6e416982b11b15 0x362e0f28adf036e))))))) (q (q (q (q (q (q (w 0xcd41998051026d 0x16402e84de9c6f 0x1c1c2be87389c73 0x38fe40283de9c7b) (w 0x1b42be858115e1 0x390e3fa839c9c83 0x11dc00a4e459132 0x1b3c25e4e4f88fa)) (q (w 0x107c2d44e558d76 0x1d045494e578b5a 0x1b40414a938dda 0x2fde0368bf68107) (w 0x323a8c06d0ea1 0x1b43aa400d80da 0x2eb60368bac8eab 0x1d623b1c06d0ec5))) (q (q (w 0x1b43af475980da 0x1f0e03687c28ebf 0x1efa3e2c06d0f89 0x1b43ae47bf80da) (w 0x1d9e03687668ebb 0x349a4ccc06d1331 0x1b45784d2780da 0x34760368d1c95e3)) (q (w 0x34126e6c06d1b99 0x1b466e4d0580da 0x239427689ec80db 0x13ac27c88d699bb) (w 0x13cc46a4cdd99ba 0x4444da4e59939e 0x7dc5a74e5b820e 0x96272ec57b1666)))) (q (q (q (w 0x20da730c75f0f62 0x1d8a732c5430fc2 0x3cc0e381c9009a 0x722735c0f9031e) (w 0x5ac026c1c7009a 0x39ac2a180f71a0a 0x10143e08793106a 0x16a42d68e57087a)) (q (w 0x21143f5879d0c6a 0x1d6443245438fe6 0x2e3422083d90cee 0x337472c48659452) (w 0x142a14e598de2 0x1cf43848e5d073e 0x1cfc0fb8a2f165e 0x349445245438af6))) (q (q (w 0x150e0fb85431a4b 0x397615782a50d45 0x39ae11a875f0f55 0x1d643e1878f19f9) (w 0x160439f478f8ebe 0x15bc2918d5e99fb 0x39d62ba873e9ce7 0x7c00a801b10ad)) (q (w 0x1d8c2024e7d93ee 0x35c029843b1cff 0x28c42d3802d077e 0x211425584a9098e) (w 0x22844518a9f14c6 0x10ee2ba848b113e 0x3a062b1854f1a6d 0x2f026a8c1fb1aa1))))) (q (q (q (q (w 0x3a0e12a86731bf2 0xc7a6ccc42f1b31 0xacc0df4e85845a 0x88460b4e87856a) (w 0x3b428d8182982f 0x50471c815e9d13 0x1f0441a853e9c73 0x24cc1f784de8a7f)) (q (w 0xc740158e6a9d17 0xb045e04e6b8636 0x14e42948af11b8e 0x131a746c37906d6) (w 0xe32747c58107aa 0x17fa748c287051e 0x3a4e377825f07d2 0x19da6f6c0d71bd9))) (q (q (w 0x3f46384e95857e 0x31c65218b090a76 0x3a5e21a842b0b79 0x3a6619a8ad1144d) (w 0x39fa075c36f01d5 0x1b441b04e9b8772 0x8642f143618d92 0x18fc31d840d0bc2)) (q (w 0x3a7e12685fa9d3b 0x17e2750c05d150d 0x3424751c5fb00d2 0x18fc31e8ea29d4b) (w 0x204c40183de9d4f 0x3aa630989c69007 0x3aae38085750319 0x104c20686071a19)))) (q (q (q (w 0x183c4e34417882e 0x3abe1298bc09d5b 0x2bc2758c701148d 0x1d8c71f4eb38c92) (w 0x287c72389029c7f 0x3ade11385e29d6b 0x323e2f18c8f0bc1 0x3ae631f863b0516)) (q (w 0x2f3a75dc12d0991 0x120434f4ebd80ca 0x18f40f589f70e8e 0x271a75fc63f0c76) (w 0x286c4b88ec18c56 0xa2c17e82ff1d7e 0xb47144ebf8522 0x18c5e54ec38952))) (q (q (w 0x7dc6974ec580ce 0xec2697c5750266 0x8340af8111020e 0x3b2631289c69d8f) (w 0xa4450182370bc5 0x8de31f863b052a 0x30da765c737154d 0x30de445887f0fba)) (q (w 0x9d475f4ecd8de6 0x7b47628af49d9f 0x27a470f8acb1246 0x3b3c2fd859d0dde) (w 0x18fc20982910c7a 0x21fc532873705b6 0x9d42fd49238de6 0x248c50d86eb1d9f)))))) (q (q (q (q (q (w 0x248e75f863f0c7a 0x379a719c4951c65 0x3b462a986e1092a 0x21fc39b8a6515ed) (w 0x17ec3758a1b0de6 0x18f403483e913d2 0xf4c491856d0c7e 0x18fc31e8ece95ef)) (q (w 0x2bdc54386ef1d7e 0x18f42ce4af78826 0x1bac7668a1a9d7f 0x18f475f824d0bf2) (w 0x2bdc491856d0c7e 0xdbc1b88eb49247 0x2bde31d864106c6 0x122c2f08dc90e69))) (q (q (w 0x2bdc50f89d90dbe 0x18ec320836306e2 0x22c1e746418c7e 0x148448181bf147a) (w 0x2ca46128c7101e2 0xedc4ec8a1f071e 0x178c2f286e50dbe 0x19041d181ed04f2)) (q (w 0x18ec20682950516 0x1fd418982db0c7e 0x1bcc4408a9f1116 0x171417d8748881b) (w 0x6fc2788a3d018a 0x3c448189f711c2 0x33246388d110a42 0x276450f838f184a)))) (q (q (q (w 0x179437286df076e 0xe8c0f682790bc6 0x18fc31d82950516 0x3a72062c31305b6) (w 0xdc457b8a1f0dbe 0x1bc420689e9018a 0x1bcc440888b0fea 0x3164918a0d082e)) (q (w 0x8de50186e7046d 0x2834062898b0c0e 0xdb43e240c59246 0x28e4514427986ca) (w 0xe72145c73714ca 0x16046e64295955e 0x10366828958871f 0x1c5c5ac82570ce2))) (q (q (w 0x2f0439d873d063a 0x28fc5328b091486 0xc0c1ce87eb0fda 0x238220bc3710e02) (w 0x31450d86418682 0x283430b89c6818b 0x31606289711246 0x2b6a481c6b502fd)) (q (w 0x14a438a49238eaa 0x36440af49d98e06 0x1a46f04adb89c6 0x31c63e2886c95ef) (w 0x28326c8c06907dd 0x3a9c5e74dc98c22 0xa4431e86eb0bf6 0x19044b88dc90c7e))))) (q (q (q (q (w 0x18f406286a1142e 0x3ab450642918c76 0x37263028a0c8c83 0x18fc31e81eb0c81) (w 0x1d0c4fb8741142e 0x94c0cf46418522 0xcfc4b8898b1bc3 0x18f40f58a0d0682)) (q (w 0x3a763208a1f0c7e 0xc7419a80d71cd5 0x317412b83031d5e 0x1c041b88bc10332) (w 0x290c452876f0fba 0x262a0ccceb1113e 0x1bac5068199067e 0x3a744fb8747142e))) (q (q (w 0x26b41488641143e 0x17ec1268bc09d4f 0x3724756c63f0c7a 0x1c0462e88990fba) (w 0x3a9c19f898b06e2 0x3a744fb8747142e 0xa461488641143e 0x280c36c83411d71)) (q (w 0xa46470833f0522 0x385a320c2270641 0x4542b44a0388da 0xcca6e4c4b5072e) (w 0x29544764e178602 0x3a765178a5111db 0xc6a753c3630739 0x391462e4eb5845a)))) (q (q (q (w 0x3ac458c839c9c8b 0x3afe03183ee9d73 0x25c2766c3bb0959 0x19c439c4237846e) (w 0x1d7442e4ecf8af2 0x15f42c088129da7 0xa447608a1a9dab 0x9443ac497192e2)) (q (w 0xba41ce4ec18f7e 0x1c141b587169daf 0x3b6e0338a869db3 0x16ba76ec70116d1) (w 0x1d9c3d64edf8a5a 0x122c6094ee184b2 0x3b9601b84b69dc7 0x3742773c11f1519))) (q (q (w 0x1af42704ee980e2 0x18ac30f82369dd7 0x8de4e382911436 0x3aa61488ea91435) (w 0x3b261488ec91435 0x28bc028812d071d 0x290c5328bc1066a 0x220443f87dd0ede)) (q (w 0x1c041b886f31116 0x285c3508745143e 0x18ec318863d1d92 0xc0c4fb80c5135a) (w 0xa4450d82371316 0x1bbc6ea8eac818b 0x3aa450680c513d2 0x8dc4c582911436)))))))) (q (q (q (q (q (q (q (w 0xdb4117831a818b 0x9643d687670eaa 0x1cfc5c682c10be6 0x2f0409681351472) (w 0x26b43188303149e 0x15d45328d010e6e 0x10f457840c5818a 0xe3e29081b8845f)) (q (w 0x15dc0998a5511a1 0x18c609a8758887b 0xe745e082690635 0x18ee3fa87dd0ede) (w 0x1e1e71b800d0f0d 0x39424d6c46d0b4d 0x3144c549f783fa 0x25c413388e10676))) (q (q (w 0x222c3ee89e90ede 0xa4450d86f310fe 0x28347498af4818b 0x2f0412689c70c26) (w 0x1f7406282371316 0x18f44b886f31116 0xa4450d863f0826 0x6460c8839c818b)) (q (w 0x110455842379596 0x1502148c581098e 0x2c12209c7e1106e 0x18fe294863d8e06) (w 0x238639a86ff0e71 0x35ea4b8c7050e2d 0xc824c5c6330c72 0x16724e3c36d0462)))) (q (q (q (w 0xda44b849e99682 0xef41ea8e7e92e3 0xd2e1a58874941b 0x180250bc4411005) (w 0x18dc43a4a1b8ec6 0xdb41904a1f8c72 0x1c1c2024b418452 0x1cfc39e84411bab)) (q (w 0xc0c11485ea9d53 0x3ab632e85e88bd7 0x1aa2f5c22d0bd5 0xf541e14ec98142) (w 0x20d441b87c10ffa 0x172a2a0c4210a82 0x14a440947fd8fc6 0x156c47f48358a72))) (q (q (w 0x156c47b483793e2 0x193c2f24eed937e 0x70e0e187789ddf 0x12ac25684211ad5) (w 0x3bc635787148843 0x2bac1b186411969 0xf6450646418c9e 0x8244744a0d8772)) (q (w 0x22c601d88b0996b 0x3332779c6c90bc1 0x19741234ccd825a 0x29d436f89129deb) (w 0xa5a77bc985130e 0x3145e24297818a 0xe160628384978b 0xcc25d7c0c5175d))))) (q (q (q (q (w 0x3145d84331818a 0x5606280149763 0x7a00dc0c50035 0x314699401f818a) (w 0x35160628d449a67 0x2a8a6a1c0c51a85 0x31467c4aa3818a 0x393e0628e4e99f3)) (q (w 0x339a6c5c0c51b15 0x31460b4ce7818a 0x305e1838874818b 0x305a1a5c3070695) (w 0x544334c178e0a 0x3bee00f88469df3 0x5400f801b109d 0x374e1818dd29dfb))) (q (q (w 0x6c77c4eff9a0a 0x194c2f24ef9803e 0x7c3f44f018476 0x35340f44f03802a) (w 0x3bfa6a6c13d0156 0x22c0224eff8916 0x1c761b8871c9e0b 0x3bea783c6af0635)) (q (w 0xe7277dc0150036 0x3c2618d8e6b0532 0x3c2e1b2836d0f85 0x1c62786c37711dd) (w 0xf642654f079e0e 0x84c2408c5e9e1f 0x230c07e88cc98bf 0x3c3e09a8f0e9e23)))) (q (q (q (w 0x2c8e5918cb511f9 0x32d610082071151 0x32d4474820d1155 0x2c1e58388ee9157) (w 0x32d6373823f1591 0x74c5e282ef0191 0x3c4e04581b7037e 0xa5a78ac0a50191)) (q (w 0xa5a78bc2f105ee 0x6fc0dc809102e2 0x2a40354f19978a 0xaac3994f1b84b6) (w 0x3c7e0b78d8a9e3b 0x3c861b682310635 0xa5a781c01b1e05 0xae4645cbc51916))) (q (q (w 0x3c7e09c8f1e9e47 0x3a6a792c2c104b1 0xe141964e9b877a 0x3ca6337873a9e4f) (w 0x252278fc01d1e3d 0x164477c4949901e 0x11d42e04f2b8b16 0x3c0414b4f2d8e8a)) (q (w 0x3cc6679839c9e5f 0x3dc07f87591069 0x3bca799c4ad0952 0x3cd6540864f0dbe) (w 0x3c965e08f250e7d 0xeec74d87631291 0x38442ff4949877a 0x3cde5f185fa9c23)))))) (q (q (q (q (q (w 0x122c70985311ab9 0x3ce674d84ac9abb 0x261a3dbc7430f6d 0x1ce65b487391c0e) (w 0x26d25b4c23b1879 0x17ea703c139027a 0x152444e4f3b8cf6 0xb3c16681e89e7b)) (q (w 0x11dc23e889c9e7f 0x38160fe8e049e83 0x3d0e2bb81f71b35 0x3d163a284810b89) (w 0x104a7a3c5911139 0x16447964f49877e 0xbc433e86a49e97 0x26d27a6cbb10e56))) (q (q (w 0x37fc5184f4f80ea 0x1d145404f518aea 0x3d5632e82969ea7 0x3aaa7abc2c703d1) (w 0x4e448f4eab8a5e 0x10c43324f599036 0x37ec2f14f5b8bc6 0x171466b85ba9ebb)) (q (w 0x1cb4203840b0856 0x19a42fd4cd7929e 0x280a7b0c73b1ebf 0x1f5419a4aa19542) (w 0x178c0208dfa9ec7 0xae414b4dfb8bce 0x3ace3238eb29ecb 0x7a7b3c13910cd)))) (q (q (q (w 0x1cea7b4c5490ab2 0x16745084f6b8582 0x3dbe12083ce9edb 0x1b243b585e3084e) (w 0x39da7b8c6d90e5a 0x11d47a64e778ab6 0x3cf62ac8f3c9e9b 0x3cea7b9c2cd1e75)) (q (w 0x1c347bac297018a 0x155c77c4f778d92 0x8cc58a4f798a8e 0x16041ea8be69ef7) (w 0x3df6334859c97cf 0x3c227bfc6871af5 0x205a7c0c7f50ede 0x179a7c1cd05101e))) (q (q (w 0x39227c2c6b70d86 0x2aac1d14e498aee 0x3f46ae4aab8b5e 0x2c4e58980ea9f0f) (w 0x2292570c30315c2 0x15dc6f54f899f02 0x3e360938f509f17 0x3e3e29c852915e1)) (q (w 0x36f2769ced30c95 0x28347994dbd876e 0x2a7c53184c707aa 0x4c444f88a10a52) (w 0x30042c18a6b0256 0x2c4c5e64a6b9942 0x11d444e4b138606 0x362c2e08173179b))))) (q (q (q (q (w 0x32861078e2d12ae 0x38b65ac8a671cf5 0x3aa799c47b0b89 0x2f744684f919612) (w 0x5cc0db4a7194e2 0x3e4e3758e1097bb 0x3c927cac3d31ef9 0x1d5451f8a650f5a)) (q (w 0x2c5418f83bd0f92 0x3e443ea4f978606 0x10fc1618d269f23 0x1e8c45181cb0e7e) (w 0x28c420f883117a6 0x15d42458cbf1e86 0x12b220fc1f7151e 0x2a7c18f8421005e))) (q (q (w 0x378c46844219612 0xe826f1c577087f 0x378a7a1c1fd05d6 0x1e343d34de38266) (w 0xd9411a852302d2 0xc09680df06da 0x108418e831f0956 0x2b841818b09153e)) (q (w 0x3df45084f998916 0x3e6e2918a0c9efb 0x3ac2568f490955 0x15027a4cb09153e) (w 0x12b425584cb005e 0x2a7c5e980eb063e 0xcd43ea87db1612 0x3dea265c3030916)))) (q (q (q (w 0xbbc14b43c18782 0x14b4754454185ea 0x2f4c45284a910e2 0x1f543ed87dd153e) (w 0x2ab47a14f7b8916 0x3c927cec47103fa 0x2994438873f0be6 0x3e7e5e08f258e6e)) (q (w 0x3e86424883f0fba 0x1d545e087ad1e49 0x209c40f82330fba 0x4d424584ad162a) (w 0x3d8a792cf51025a 0x122c2c0857d1e92 0x155c44e4f498606 0xf746224f638a8e))) (q (q (w 0x2a1c3014c4584ae 0x150c1b6841e9f47 0x1fac3ce81c8883f 0x15f42654fa582d6) (w 0x3d4c23d8d308997 0x1b246a44d319e96 0x3c5a7d3c6df1ea6 0x34c47a986a90e1a)) (q (w 0x6fa698c9570c9e 0xedc01e8c6106c6 0xedc6304fa9879e 0x3f468380ea9f57) (w 0x3eb6290855b120e 0x1bfc1b18f890e79 0x3ebe1818a8115d6 0xe0c5e28f17164d))))))) (q (q (q (q (q (q (w 0x208478b859e9f63 0x339a2cfc64f1f62 0x3cd4385847508f6 0x339e7a98fa7126e) (w 0x2f1a7a4cf490995 0x1d7c3e1866f05c2 0x150c098836d06ca 0x110c0028f389f63)) (q (w 0x16b4420883f153e 0x3ce62458e7308da 0x3ece11383b71591 0x34ce69e8bc51a65) (w 0x20c469ec7dd14b5 0x170a7dacf0f026a 0x3a047d74fb789f6 0x1d8c407459f8b3e))) (q (q (w 0x1e5c1de83bb1f73 0xeec792479798c2 0xe343984f258aea 0x6c14783310e16) (w 0xf9c5f182d500ce 0x9cc0b285fb1f26 0x36ec2f3865d0cb6 0x12b425583b70a42)) (q (w 0x1b5c375848b0982 0x10ec7544fbb8b9a 0x87c6a489528877 0x3e4c00783ce9f7b) (w 0x89c1268ac9177a 0x17ae11585ea9f7f 0x2e32622c1351889 0x1f243838737141a)))) (q (q (q (w 0x122c18e8c610f2e 0x12ac7cd84ac941b 0x1f3c39b8b1d171a 0x17aa7cdc48b0f92) (w 0x209c40f87dd0696 0x3a6c44f8b2e8697 0x3f0630084a91292 0xd2a55acab50955)) (q (w 0xc7418f822b1f72 0xd2e18188270ede 0x3ee614b867f1a6d 0x3f0e229844b0b81) (w 0x35ae6b5841d0b4d 0x19fc22c845d1795 0xb5c5c081649f8b 0x3f1e34082d105aa))) (q (q (w 0x2a862458aa10955 0x355a7e3cfc51f8d 0xb440b24fc99c1e 0x3a6a7e5c681150e) (w 0x160c21f4e9b874e 0x5a63c68168887f 0x1fe2613ccb7184d 0x1c2c398416982d2)) (q (w 0x32de2ed84ac8ff3 0x3f364c6860f12f9 0x341e07f8d0717c9 0x2fb221fc133087d) (w 0x10fa5f6c13504a2 0x100421d443f8606 0x3fc6828e3f07f2 0x178477a85e687f3))))) (q (q (q (q (w 0x188c50344018dbe 0x281c30d8a208877 0x3bd603285fe9c7f 0x35227e7c43f1189) (w 0x18844a58d498dbe 0x188610f8225125a 0x92a7e8ccb112c5 0x1b9c6f84fd38c9e)) (q (w 0x66c04280829be3 0x14843648bda8107 0x1b7c3278aeb1622 0x66e3078a20810b) (w 0x281a5edcf370bfd 0x18844a94fd58dbe 0x21a2310c62704ce 0x3f5e00f80150036))) (q (q (w 0x176e56e85db1651 0x27fa7ecc0b51311 0x19027edca050c1a 0x185c50846418a42) (w 0x3f7e3148a209fbb 0x2b727f0c60f1421 0x1aa27d9cb291f66 0x14846e74fe38caa)) (q (w 0x19e420c82969b9f 0x1c2c38681eb0cf6 0x3f9632a86570d92 0x1f0a7f3c657052d) (w 0x3c841278fe99a02 0x1f743b788a31782 0xfe45c6883117a6 0x8b4683875f156a)))) (q (q (q (w 0x122c181857517da 0x1cc21fccf51025a 0xfe429087331fca 0x264c4be8cdf14fa) (w 0x341e2f689cb138a 0x1cfa5adc2f316b5 0x1cdc5328b8d142e 0x1f245f6852d0a46)) (q (w 0x29ec18d857507f2 0x341c1b183430606 0x25f44e08cdf045a 0x122c4e589c51326) (w 0xf4c5c743f98bda 0x295c1618fa4942f 0x34743e18791178e 0x2a3c098875f001a))) (q (q (w 0x7dc20f836d06ca 0x3fc7c385750a86 0x1d044e5400d81ee 0xb1435042c387f2) (w 0xb0c36b89ca87f3 0x29e653c83428587 0xb0e1618d3b1381 0x1a7a53cca790df9)) (q (w 0xb441fc4b8f8cfa 0x2c6658c8b3287f3 0x36ea683ca6d073e 0x178a69dc5cd1b4e) (w 0x3e966478da78556 0x1b7c36086c31622 0x3aba361c7410c9e 0x122c25588270fba)))))) (q (q (q (q (q (w 0x3dec4228d6a9fd7 0x34145e085750fb6 0x31147f580ff01ee 0x27144e1830304a6) (w 0x173c245800514f2 0x193c6318d3b0a42 0x1b7c3a086c30946 0x178a161c97d0586)) (q (w 0x1cd2152cc8f054a 0x3e5253cc70b0a9e 0xb0c4e54d6b849a 0xd2c53042c392c6) (w 0x93c4324feb8916 0x1cdc53283330e7e 0x3f04413881f0fba 0x10e47f580ff1a0a))) (q (q (w 0x1cc4290854f1a1a 0x1b5c34285ed1fca 0x15d41818bed1402 0x3e1c47f8b0f0916) (w 0x21967a8812d0e82 0x34327e0c3d71745 0x1cbc53c86c9037a 0x2c3c7e089ff10ca)) (q (w 0x1d0436b862311fe 0x1aa0decf87000a 0x206c166883f142e 0x11840778ad30b4e) (w 0x32464381a70116 0x7f445c80a505e6 0x2f141b1857509aa 0xe72432c2011296)))) (q (q (q (w 0x2e3441887f504d6 0x18047bd83d50666 0x3f045068d05094e 0xc0c5f68f51025a) (w 0x219253cc48b0aea 0x7ac0ae86d10d9e 0x19ec0788a7919be 0x49c0968a0d13fe)) (q (w 0x2fb47e08bc511b6 0x23fc48f83031ea2 0x150c3118a011296 0x15d47c381bd06c6) (w 0x143a086d70916 0x19a4126859c837b 0x2ccc39f83d30666 0x1f7439b8a65171a))) (q (q (w 0x21962ba8827103e 0x6f616181bd1769 0x27fa506c6230585 0x236c27d8cdf0c2e) (w 0x1b5c1618a0d13e2 0xd0a0dec1bd0e82 0x862506ccdf09f6 0x1b243b585e31b32)) (q (w 0x193c3a086d71622 0x22ec0528cea94f3 0x6cc2ba84d503fa 0x3e2c4808921178a) (w 0x1484245894d15c2 0x5740ad861706c6 0x1bf426085a109fe 0x128c53c87410dae))))) (q (q (q (q (w 0x13ec30b89f2976b 0x318c69d8bb50686 0x1b0c36b86fd0c9e 0x260a5dac4a30e82) (w 0x261c1a184fb1f82 0x1b0c69d86fd176a 0x128c0de864f18c6 0x6f63a086d70586)) (q (w 0x10e4398870b1e05 0x4d45fc8da90a42 0x1b5c5878f5110ca 0xeec4af896f0e82) (w 0x2ed62458ae111de 0x34147308f7b0665 0x3dc6158f51026a 0x2f1463082b901fe))) (q (q (w 0x13042f68bb506c6 0xeec4af892d12de 0x122c57088ef0606 0x25b25dac60912da) (w 0x2ed44b48a0d0c12 0x2ed64ae87410dae 0x2b434f844d03c5 0x153c5e28f030cfa)) (q (w 0x243c47781ab0ac6 0xf5c4b48a7115c2 0x56c27d81510606 0x34ec37e896d0686) (w 0x193c63186c314f2 0x25744968bb512d6 0x128c36b8741037a 0x19da0dec2c30916)))) (q (q (q (w 0xf5450d4a7187aa 0x2e3407f80f707b2 0x2a7c53184ad0952 0x19a4470889f1142) (w 0xf3c21385630d46 0xa941c583b70086 0x173464785e10bc6 0x193c36f848b0946)) (q (w 0x148c69343d98aea 0x15d43e68b410a5a 0xc743578ece91c3 0xf647ee48e191c2) (w 0x28644fd8f87120e 0x25d43118a071366 0xf660de82c3131e 0x209c3b78eb70641))) (q (q (w 0x241c07e836f0956 0x2bac36485210ab6 0x193c36f848b1622 0x286e3a28623140e) (w 0x323a5a0c5810825 0x156c1c58a810d92 0x188c503864f0dbe 0x25d41ec8a1b0e8a)) (q (w 0x2ed616181bd131e 0x36341138db71fb9 0x193c36f848b0e42 0x286c3a28623140e) (w 0x1c346d3838c8e43 0x1b7c3908a810d92 0x1d143118a070c9e 0x263c48380fd1436))))))))) (q (q (q (q (q (q (q (q (w 0x6f44ba83d9176a 0x15d459941bd8586 0x122c255881f14ca 0xe362458ab50587) (w 0x23fa1ecc1bd1845 0x18144b547218c3a 0xf661ec89628c0b 0x34c06582c905fd)) (q (w 0x2ed63af8f0a9437 0x2bc2611c7ed0739 0x3d52693c4390572 0x1fb41d04d3b8e1a) (w 0x37c0b483c29b1b 0x10842568003025a 0x2b841b28d8d153e 0x14b473983031bc6))) (q (q (w 0xc0c5c2848b1abe 0x196c2b1872c81bf 0xf0e21087d482d3 0x19a43358dc111b9) (w 0x369e30888dc9b1b 0x14c3ee8a1f0bd5 0x2a141618827103e 0x1484255838d0f9a)) (q (w 0x122c1b183650e62 0x1cf437f80050aea 0x10843f6889f073a 0xc0c7a88135025a) (w 0xba400285750916 0x173c36b89631392 0x1bfc3db88f68587 0xe7439e836306de)))) (q (q (q (w 0x4b421087ed113e 0x1b5c2458cbd17da 0xdbc611438d8606 0x4b409a88f70842) (w 0xe342b684cb1cee 0xba4181843f122e 0x29f44e289c9137e 0x173c389848b000a)) (q (w 0x258c0de83d90586 0x1cfc33683de8587 0x1cdc5328eaf171a 0x34143f58805147e) (w 0xe361818bed073a 0x93c39f8b971781 0x2fb43af8f0b0cde 0x3dc07f848b062a))) (q (q (w 0xe344e28575000a 0x1424589c905d2 0x2c0218ac9630aea 0xc6a1c6ceaf172e) (w 0x18444e144cb8bd6 0x258c402c9c90bd7 0xb0c18a8a7d19be 0x3702161c6d7037a)) (q (w 0x7b44e183159f8e 0x37c48b838d024e 0xc0c6f18f5117da 0x144b189c905d2) (w 0x173c24584c10aea 0x37e3a189bf0e86 0x2a1601b80350bcd 0x36a646e81ed0629))))) (q (q (q (q (w 0x49c4e182010629 0x378c7a8838d122e 0x130447b88d30606 0x258c2ba80fd0e86) (w 0x1d0c4df80df1392 0x37e0de83d90586 0x25f2161c611130d 0x3c7e440df81be)) (q (w 0xf66215894e871b 0x253e27d820f0b89 0x2f143988d3b0e65 0xf661ec872c9a77) (w 0xc543148f8b1249 0x130466f815102b6 0x128c59c8e739842 0x2ae259cc6d70982))) (q (q (w 0xae439e88e10dfe 0x14843b788a31a76 0x28a43e6883117a6 0x254c50a8a0f07ae) (w 0x1431485750916 0x2ce463586d71842 0x18a44fc48e19f0e 0x1002470c8e11573)) (q (w 0x13ec66f4b39879e 0x238436b8a0c98d7 0x28360088b3891c3 0x39de32e8f1d1879) (w 0x18a4767c617141d 0x94c73c88309e3b 0x28a65078a290606 0x3c7273cc30301d5)))) (q (q (q (w 0x39cc4fc48e191c2 0x3c745d086290dae 0x1b5c6358ba09ce7 0x83c6534f559ce6) (w 0x18a44828a290ab6 0x39cc7aa8ba109f6 0x238624588e101fa 0x56c18a8f8b121d)) (q (w 0x186c4b58cdf02a2 0x31ac4b984c112d2 0x56e47086d70686 0x56c514c60f12d9) (w 0xc520adc8e112e6 0x130410088e19f1a 0xef40184c6b93f2 0x1d7c044806f0456))) (q (q (w 0x1f0c2968a650ee6 0x357c17382dd0e7e 0x4c4095836d06ca 0x150c0fb841f178e) (w 0x37043348c6b124a 0x28147c389050aea 0x27e4471848b0c46 0xc67678a15135e)) (q (w 0x3b3c4928c6b1841 0x241401888e3001a 0x28544d789f91f0e 0x36314815b0e86) (w 0x3c25683b70801 0x10e42218fcb103e 0x25a46e0848b0982 0x25b42e6815b0e86)))))) (q (q (q (q (q (w 0x25cc30d896b0c1e 0x2c1c4704031801a 0x1be4b484c1121e 0x2f1c044c2e11e15) (w 0xc43f1806f0a86 0x25ac4b68dc10cd2 0x3e1c4af861b0c1e 0x232c55085230a5a)) (q (w 0x25bc4b9874312d2 0x32fa018c00d02b6 0x28a2095c1f71f62 0x232c4b5812b00de) (w 0xc407f80f70c36 0x25cc4b48f8708da 0x1d0c006896f12be 0x156c69d400d82b6))) (q (q (w 0x3edc2ab8f2a8063 0x82427d87430b8a 0x37c0068c1a80df 0x8a418d400d837a) (w 0x4ae0888c3a81bf 0x6f44ba861d1441 0x396c0af415b801a 0x100658c8b4e877b)) (q (w 0x128220fc00d1395 0xc72076c0ed0a36 0x1fb45328b091666 0xc7228dc39d0fd6) (w 0x107a3b9c303052a 0x107e51089750c52 0x26d2470c1bd001a 0x6f420f49af80e2)))) (q (q (q (w 0x2a416b8fa2883f 0xf43f340ad815a 0x2c662748ed08fcf 0x86a60dc6e71989) (w 0x1b5c3db421b8e8a 0x308603e8c5e8f6f 0x5a261dc2251f79 0xeac5d641698dbe)) (q (w 0x317e3778d52975b 0x3bda635c0051bd9 0x1b7c69d4ca78e26 0xc636f8030997f) (w 0x200a3fdc3a70ff5 0x5c6a648038752 0x34ee3198eb2998b 0x632056c2cf0159))) (q (q (w 0x8046c5418d8e02 0x354e3a28f4c9a9b 0x3c4a6afc3a91d51 0x2eb46e54d8b8026) (w 0x25261d38948975b 0x30ea60dcc1b1a81 0x10446624c3b8dbe 0x35060838f1e998b)) (q (w 0x362a6afccff1abd 0x18444fc4d8b8406 0x193c6248b109b97 0x39ce30e88e29bdb) (w 0x3aa6006833f11a5 0x193c53c832b1b6d 0x3f0466f88dc9d67 0x3b3e26084ff11b2))))) (q (q (q (q (w 0xcfc3118eb311b5 0x236a759c6d70946 0x185c46e4ed18c12 0x3ace759833f1def) (w 0x29943b18d5f154d 0x1fac09a812d0e6e 0x2e826afc39d197a 0x232a759ceb3067e)) (q (w 0x11dc7814f13867e 0x3aa47598f129e3f 0x1c347f34ea9801a 0x3ace5e287310e66) (w 0x1413387410b3d 0xc7a2cfc8db1192 0x1dbc54f8421196e 0x234a210c8311056))) (q (q (w 0x1aa265bcea90682 0x7a2795cf7105e2 0x19c16a88eb0b66 0x3e4c0b285fb1922) (w 0x1734375825d014a 0x3c9446c4f4d8416 0x99c1a08005119a 0x183c6d48f389eab)) (q (w 0x4d4096859f11c6 0x3d4446288c3024e 0x236421f8ae10aea 0xd0446688df11b6) (w 0x32dc7aa848b0982 0x30fc5644ae19d52 0x3aca6d4c48b10ca 0x398446182b90ab6)))) (q (q (q (w 0xc0c1e0812d01d6 0x232452d8bc11e1e 0x1f743b78737119a 0x209c40f834111c6) (w 0x122c76686090c36 0x1d0c00282670dae 0x36ec1b18faa8783 0x3ce6251864f14f2)) (q (w 0x1dbc5e08fbf063d 0x3ce47dd88270fba 0xc0c21f85cd118a 0xd0446688db11ba) (w 0x1b5c24584c10946 0x14845304f398e86 0x1f3c1db8b1d1e6a 0x29e41b1831d18c2))) (q (q (w 0x233446d88e30606 0x3ce4307848b0946 0x2b843a183410782 0x3aa419e8ea9196e) (w 0x1c2c2a38cd68783 0x2b862c58f4694c3 0x272a65bc3c111c9 0x238413389b31e4a)) (q (w 0x335e1e0898f13f6 0xf4c12685f11ef9 0x227c5c68bc10e7e 0x122c7cc84210faa) (w 0x4d42ba83031366 0x1cd2210cf51025a 0x35242908f258d92 0xf5c51087cd0c9e))))))) (q (q (q (q (q (q (w 0x89c6d48a110c1e 0x3e6c18e831f06c6 0x26cc7a8812d0842 0x1b7c1818a1904ce) (w 0x27ec66b83c1140e 0xf040e088e1131e 0x44404c81ba8843 0x195c6508e3b02e6)) (q (w 0x1ccc0938ae1113a 0x3d2c4838a5b161e 0xd8c1b787dd0e8a 0x186c63088271442) (w 0x8244e583bb1d9a 0xc0c2108fad196e 0x6ee24583c1131e 0x32f23e6c7451a61))) (q (q (w 0x37ec7d44cd79e92 0x1b7c2518ac9177a 0x15f45a04da98b9a 0x2c5455a8f970772) (w 0x122c0c38da9044e 0x4d4096830304ce 0x2bc255ac71319ae 0xb8438387090886)) (q (w 0x1e5c3e483b905ca 0xdbc0758c610ee6 0x183c5088ab5120e 0x335c09681351396) (w 0x168450c89b30e26 0x6ec50387cd1442 0x122c4c783031f5a 0x23842108cb70412)))) (q (q (q (w 0x186c4e541bb8782 0x6ec21f89268843 0x3b6a0ddc3c1131e 0x3bcc39a444388aa) (w 0x19da3cbc521076e 0x30fc2f047cd9216 0x193c24585cd10ca 0x3f045088623140e)) (q (w 0x6ec371833b12ea 0xf044fd8cb71396 0x57c0b789ae90cb 0x44c1c481b90066) (w 0x357455089070a42 0x128c26084fd0376 0x22fc1038f51024e 0x32dc4328a211f3a))) (q (q (w 0x272c53989270aea 0x2ec2019c3c113f6 0x11ec6cc869f0cf6 0x36dc2f08245079e) (w 0x193c3a286e30b9a 0x2a5c1e08d2090cb 0x25d2470ccb70376 0x281c19d88651fba)) (q (w 0x6ec4ab84a311c2 0x288465b80331396 0xf044e586290782 0x238654b88e48067) (w 0xce1e081bb0066 0x6ee5088609140d 0x33e21e0c17303c9 0x10041cf490b851e))))) (q (q (q (q (w 0x2a5e0fd88c28803 0x2e8436b87411d9d 0x2a8625188d31196 0x25aa55ac62313fd) (w 0x2d064b68b158c12 0x320c8c1910741 0x25d2006caa1067e 0x34550ca071a42)) (q (w 0xd9c68e81909743 0x1d7c42484d50fea 0x3ec70981fb0a62 0x10cc0df41918aea) (w 0x17342f083cf0ac6 0x193c4e58fc11422 0xe2437180f10946 0x29cc49389070402))) (q (q (w 0x35c0c88c6b0046 0x4d41898a191366 0x6462ba8cbd0066 0x288461fc6291395) (w 0x107c5d0819118c3 0x344ba89fb068e 0x11c463e8f42801b 0x2b0c1d0419183fa)) (q (w 0x15dc0fb813314aa 0x1dc0af43479bc6 0x1c341578184883f 0x61612487330d9a) (w 0x2412124c4d311a5 0x3f44be44718c22 0x3f448044d391ee 0x29563378b1a8d9b)))) (q (q (q (w 0x56e754815b140d 0xe242ad818515f1 0x6fc6138e2a830b 0xe242ad86e31ab2) (w 0x23920c2c1850e8a 0xcc0788185041e 0x56e0ad8ea9001a 0x29ea0c2cf571795)) (q (w 0x25d400685a10c46 0x29ee75488e5140e 0x3042561cea91395 0x2be62ab8f6315c2) (w 0x17142df847b15c1 0x2be61048af91743 0x160c0f881331051 0x29ec5618af9124e))) (q (q (w 0x23944838a07001a 0x25d20adcea902b6 0x20a65108ea9199e 0x20a20adcea902b6) (w 0x3aa4006815b0e8a 0x6f44328fdc82b7 0x56c4ba89570946 0x3f7c754800d1396)) (q (w 0x3675489751396 0x56e5108c3f12e9 0x6f6339839b1ae5 0x23741cdc74119bd) (w 0x13fc30d860911c6 0x128c26088db11a6 0x80c18a44ff8dae 0x17f47ce88dd114e)))))) (q (q (q (q (q (w 0x49c09a859f11c6 0x234c07b85751ea2 0x130427f85cf119a 0x2364788800d0916) (w 0x37ac46644ff8066 0x236427f88c50aee 0x16cc6148d3689ff 0x8147a586c90d9e)) (q (w 0x19ec4628f3b190e 0xbc43758cdf04ba 0x10fc7598aa30caa 0x186c30488e311ba) (w 0x23344648f110ab6 0x3436b874311a6 0x3caa2cfc03309fe 0x106c6af45b38c9e))) (q (q (w 0xcc4175856d1e16 0x19c45381e90ebe 0x2b47a682d5008e 0x9742fd8f930bfe) (w 0x237437585cd064a 0x8142d988e30c1e 0xc415c843f118a 0x3fc469859f11b6)) (q (w 0x232446f88cd01ee 0x13fc3a1855b000a 0x3c4400684a30982 0x3e842d643318066) (w 0x1cea27fc1fd08de 0x18e431a86371b06 0x341a083308b3f 0x2382198c00d067a)))) (q (q (q (w 0x272a2d9c00d04ce 0x13fc45f45fd8662 0x57c3af807d0f62 0x15d47a88127026a) (w 0x249c10089b304ce 0x27ec00680f11f16 0x128c26085fd09fa 0x3f448380ff01ee)) (q (w 0x13f6198803311ca 0xcc427e85b3131d 0x284432a8aa289fb 0x281c650860915c2) (w 0x1d1457c8d3102a2 0x13fe2ad820f12ae 0x28fc58487eb1e11 0x39847858bc10faa))) (q (q (w 0x3ed43d8c75f0606 0x17345b48c8b0572 0x186c3078a071422 0x10fc49384ff1442) (w 0x26cc13380f10916 0x3fc07b8a1912ae 0x3f4483855b041e 0xcc472800d09fa)) (q (w 0xcc44c785fd0662 0x3419885b2801b 0xce44a8962801b 0x11944b5860712d9) (w 0x2ca43cb84aa8663 0x1bcc4408a9f0916 0x187c4b54465801a 0x34019c8950066))))) (q (q (q (q (w 0x32c46d88fd089fb 0x16ce310892c89ff 0x2e3461b8d6b0e7d 0x21fc53287370aea) (w 0x1b7c6e787348bfb 0x109c1e746218c9e 0x9845dd86a30f2f 0x1c3414b867b1e76)) (q (w 0x37cc19586210d82 0x17841db8043068a 0x122c25185cd1b6e 0x1b7c00685b30de2) (w 0x346a584fd0c9e 0x2ca460e832089fb 0x222c3b780fd06de 0x13f427f48298de6))) (q (q (w 0x1b0479d44fd801a 0x25a431589be90cb 0x36dc1558c8e91c3 0x122c2fe4a7b8b9a) (w 0x5ec28f4ac38de6 0x187c30389c295f3 0x1772613c00d183b 0x1aac1df84a912b2)) (q (w 0x33f439d8317080a 0xb041ce8e3d0e7e 0x3fc6828e6119b6 0x2f042ed8dd3199a) (w 0x17b42458ac313ea 0x222c3ee87f5000a 0x29944408853153e 0x260a1dfc6f310fe)))) (q (q (q (w 0x17f44f845dd8bfa 0x122c37985dd077e 0xefe00684fd04ce 0x322a355c2051e45) (w 0x3bb455182b90cae 0x3fc2698e610412 0x333446980f101fa 0x24ec5e085db1ba6)) (q (w 0x17b427e82670916 0x187c1df87450b42 0x1bcc44587dd000a 0x214e0068c33001a) (w 0x5cc25680f11a99 0x343474789490b16 0x8245878f4b1382 0x236c1b1883711fe))) (q (q (w 0x3334784812701d6 0x1cdc52d83031ba6 0x1fd43ee876f153e 0x1bcc445888110fe) (w 0x268c500894b130a 0x13f4133848b10a6 0x1d142d085ed001a 0x10fc4d243bf877e)) (q (w 0x20dc5398910906f 0x309c1dfc3bf001a 0x27fc30989c0906f 0x341df883710a7) (w 0x20de15c87b0877f 0x27d447e8cf91ba6 0x2a7c25485210bfa 0x1407b80ff1102)))))))) (q (q (q (q (q (q (q (w 0x122c59488290de6 0x2da42f685cf04ce 0x1b7c32785e1076e 0x13f42e686851876) (w 0x17743794959801a 0x341df848b12b2 0x193c2ad8aa292b3 0x309e3a286851876)) (q (w 0x309c6738557079d 0x178412089590e8a 0x13f425185cd1b6e 0x25661df864f0dbe) (w 0x3bba613c0ff1769 0xd8c1db8321044e 0x1b7c2458465095a 0x2a7c445876f0c9e))) (q (q (w 0x119600686f31102 0x398263ec613137d 0x2f0439f85f10582 0x15d45c68a4f00a6) (w 0x1427e82670916 0x299439b888b0fba 0x328600686f310fe 0x374c12a8bb51f01)) (q (w 0x27cc4fa8bc10606 0x119407b80ff1942 0x1bcc002888b0fba 0x173c27e82670916) (w 0x9560068959077e 0x2ed64c3861312f9 0x95612a800d12b2 0x1fd41818dd31e11)))) (q (q (q (w 0x3286379888b0ede 0x3dc54f808506c6 0x1bcc00284651102 0x13f4133800d0916) (w 0x9543a283bf0b9e 0x2160068959176a 0x95646d860711b9 0x388c1dfcac30019)) (q (w 0xcec12a4465801a 0x21427e800d08ca 0x211470988c284ab 0xe2437988d91112) (w 0x3bbc36483b70c42 0x95419d823f1a92 0x21427e800d0916 0x2ec4669829684ab))) (q (q (w 0x307442944658dc6 0x236c30f88d28c43 0x24ea4acc00d10a7 0x2562561c94b0c3e) (w 0x256604284fd0676 0x6c00f80150769 0x155c3648b111aa6 0x30ec7d38d490a8e)) (q (w 0x9543a28959047e 0x21627e8685010a 0x1cc212ac9b91fb5 0x3e624acc6c90d76) (w 0x378c2ed88811ba6 0x176e181848b0de6 0x26e60428e150019 0x32de4c6860d130d))))) (q (q (q (q (w 0x32f64f9860d13f1 0x34379848b0bb9 0x12a420e868e8bbb 0x33f42908643080a) (w 0x19bc17087310e5e 0x32843d8870706c6 0x13f413386f10e9e 0x21fc5328a9f0dbe)) (q (w 0x27d44fc888710de 0x203c05a86ff1ba6 0x1bcc44089b90b9e 0x3fc245800d010a) (w 0xefc7d98eff01ee 0x26e436f85ed0bba 0xefe00686f3000a 0x1d543d685751f3d))) (q (q (w 0x1f742ed80f701fe 0x1bcc43f8dd31116 0x35b465b8cbd0916 0x99c0068005077e) (w 0x25f21dfc08509fa 0x270a2edc98d0c4a 0x3eca2eec9c90c1a 0x1cbe00689b90dbe)) (q (w 0x83c41bc8371915 0x238c4928dd30ab6 0x28544a989a1120a 0x173c04282670916) (w 0x222c3ee8005077e 0x13f45b485ed0de6 0x26e42e686df1052 0x3fc07b80f1001a)))) (q (q (q (w 0x1aac7e748878e5e 0x237c6e9855b0f62 0x99c2458f111192 0x1bcc00283bf0b9e) (w 0x13f42e68b690bda 0x3dc078800d1372 0x20da355c72f01fe 0x3bb448b893b1646)) (q (w 0x374c50f88d109a6 0x99c24586ab0606 0x141df85a10b9e 0x1bcc43f888b0fba) (w 0x20a427e8b690bda 0x3c44dc85cd0dbe 0x189439780ff01ee 0x3d9a1dfc00d110e))) (q (q (w 0xefc2ed44d3827a 0x17721dfc00d010a 0x2141df85dd9ada 0x21447143bf801a) (w 0x21431288d2810b 0xefc27e833b001a 0xefe3a086fc810b 0x1f0a27ec62311a5)) (q (w 0x1aae1b2836d14aa 0x1aaa397c49918e9 0x1d0c54a46ab8112 0x152c2ae8f028f63) (w 0x43c24c8b029053 0x221e33d86a6906f 0xf2c634803f096d 0x26e656285ac9343)))))) (q (q (q (q (q (w 0xe823b8c7711185 0x25f2044c39f0112 0x6fa52ac95d0c56 0x32a562c08b023e) (w 0x322e0b981d31c9e 0x32de2c880a703d1 0x26fa65ec62b1375 0x11340684ab99572)) (q (w 0x334e05381e9199f 0x2272417c82f098d 0x9f266bc54b0aba 0xb1c14b4ce79522) (w 0x34c630d8a0699fb 0x3c2c0b880951ec9 0x47c3af81b9037e 0x1bac3d840958046))) (q (q (w 0x1e603c8d8a9aa7 0x35662e6824118d1 0x357e2a9855b11f1 0x322a6b5cd6f0e69) (w 0x1f0a645c08b040a 0xf426b6c36706e6 0x18944714d83884e 0x147a6d4c8d31b17)) (q (w 0x1cc7644dcf8b16 0x378e182831c9ba7 0x26d4637c10f18dd 0x384e79b81649bd7) (w 0xb0469b841b15e1 0x1cec1f3857d0b02 0x1bfc3858ca50e7a 0x329612688df000a)))) (q (q (q (w 0x329439887451b15 0x4b404a885111a6 0x31bc52d8bc1026a 0x237c4648005040a) (w 0xc0c46888c50dc2 0x15841b6836506c6 0x21446a836f1186 0x1bfc2ba873c994b)) (q (w 0x15d451c85fc9c77 0x23642fec87f14ca 0x2e5465288e50de6 0x21fc3ee876f14ca) (w 0x329647286f31116 0x38f61b682e50ee5 0x1332652cca51199 0x15609a833700aa))) (q (q (w 0x1bac04287b111a9 0x2f946218b8c866f 0xb042ce8e6107a6 0x2f046668135049a) (w 0xc0c00285ed14b6 0xdbc3b844cd8cd2 0x2c2418e877186c6 0x370446d84cd0faa)) (q (w 0x38ec51c873f0cd2 0x235437085750606 0x1a02621c267010a 0x3f940f581ed1f8a) (w 0x1cc439989590742 0x39841b182b90576 0x142f68be5063a 0x3ebc1138ce69c77))))) (q (q (q (q (w 0x3e4c22a8c91063e 0x236c2e68dc102ca 0x1bac00284c11c76 0x21446a86e10aea) (w 0x33343b787f504ce 0x49c18188d1118a 0x2f041268a5b026a 0x339e62188a50fba)) (q (w 0x14842b08a970b51 0x310c451884519ce 0xd0c04288d50aea 0x2334652833711b2) (w 0x4d4096875e9887 0x2c245e98be51bba 0x236c26687d50fb6 0x19bc6c68e3d0f86))) (q (q (w 0x1cf451c873f0e12 0x15d418188df000a 0xc545e144cd84ce 0x11b43e1c5ad03da) (w 0x49c46988e311b2 0x21144688a5b118a 0x133445288a30fba 0x23642ba83030982)) (q (w 0x35f45e044cd91c6 0x36345f04be594b6 0xc5446d4be18e7e 0x296c74281ed024e) (w 0x1fd43ee876f0742 0x34bc4628be1114a 0x238c26688cb05d2 0xc0c2608c430e82)))) (q (q (q (w 0xcdc46c8575119a 0x13f44654315994a 0x13363708770866f 0x1b0436486ff1ec1) (w 0x1dc678b821a89fb 0x243a5f0c2eb1031 0x350c25e4c43917a 0x329637086cb0e16)) (q (w 0x106400d801f075d 0x23da673c3cb078a 0x131a697c9050c4a 0xe721d4c3a90756) (w 0x13fc0ad43ab862e 0x276c31289ba82b7 0x35f62ed898e9a87 0x32965878f4b1949))) (q (q (w 0x112c1e8800f18ed 0x19543278c871caa 0x258263bc2f11e76 0x25863a184f5064a) (w 0x23da6c6c62912d1 0x36344df4c7398e6 0x37fc5cb8b429b1b 0x31da71dc57514b6)) (q (w 0x1bac5518d3304ba 0x1d042b08eb30cf6 0x258263bc3430dae 0x258636b84f50736) (w 0x3be2699c49719cd 0x32a742c54b0aba 0x12f2754c03d006e 0x2e0e213842b1706))))))) (q (q (q (q (q (w 0x2f926c5cd8b11c9 0x2e0a3d7c7bf0f5e 0x362c4694b838dc2 0x336c134825897cb) (w 0x40c1b782370636 0x1d443aa877b0f5a 0x29943b787f5000a 0x1f745e0830310fe)) (q (w 0x329211bc6f31116 0xd8c2668205032e 0xac07c831b1186 0x296c09a812d046e) (w 0xc5407885ed0606 0x1f7404288d50aa6 0x2394379888b0ede 0x23645f28745119a))) (q (q (w 0x1d443bd8102994b 0xac18d4d8b800a 0x35c09884cd1b16 0x1db470d8b330dfe) (w 0x21fc3b7873714ca 0x235437987751116 0x1d142c188cd010a 0x236465288c51b52)) (q (w 0x362a098c8e5062a 0x124c75d44cd804e 0x32961018f188927 0x386e469862b11c9) (w 0xc6c1b18e671c8d 0x8c01584b70d96 0x230c6c585611606 0x8da75dc8d501e2)))) (q (q (q (w 0x13042808ebb01f2 0x1dbc2d080850bda 0x21fc39b80550926 0x15d4379888b0fba) (w 0x4c45f2830311ca 0x2e32098c8cd062a 0x28e439f824d1f2a 0x28fc39b8a650666)) (q (w 0x20fc3e145018aea 0x49c09988c50a02 0x11b42ba84c11c76 0x21446a896111b2) (w 0xc5418188e301e2 0x1f0e4698131119a 0xd7e181850106bd 0x230a280c24f1781))) (q (q (w 0x23343e18c7706be 0x4c44b088d91192 0xc54078808511aa 0xba417588ac8263) (w 0xd7e31289f8862b 0xf9c301845d00d5 0x25861b78b948f87 0x28406540218042)) (q (w 0x3aee4b088e898ef 0x2412767c96111ed 0x1894767496192c2 0x1bcc445876f12c2) (w 0x39361818e4c92c3 0x58438584971b9d 0x34438487bd1e82 0x1eb445f87670142))))) (q (q (w 0x96416d82eb05ca 0x1fb45e0839d0576 0x1f245848a9b147e 0x99c2a985ed172a) (w 0xc0c0238a211432 0x20c44528e1f124e 0x26d456a836f1c9a 0x4540aa815312c2)) (w 0x4c4078810b0232 0x3dec34504ce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(5,9076798003793396162710),(6,139096274690133),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,93093044152076665566437396),(24,77380587539285585618550941),(25,15302197369),(38,10551960966121102983175),(42,12618969113984703545351),(47,122607224676495),(54,3456759802112935745219127364654724322785640452),(55,626472923812645110623591669812),(60,5131994374424140835061297017135237),(65,3166850113202627106908418604445470220431294481),(66,16979255381),(67,8449559153044570308740),(68,14906410425567597207584),(74,164643002765990450574990197118850543018461476044292102),(78,1139528917520195737),(79,1855516035382657060),(86,74357461319992923332534415),(88,549707643026093256057979797638),(90,1878068121400131637),(98,1040433780048076967),(111,11363464594523139973161),(117,1387155418031472669),(118,117661972979867),(130,1139543212245663940),(132,968373436022988947),(139,544983389372465174),(146,954862087519248519),(149,66497856775238581711151237),(152,1139537711398584407),(173,16644964520),(177,1040457422433755271),(178,1121523316177813670),(180,9445872513899338244253),(187,9224371956933029240979),(191,609136020754362200886062203014),(192,9002984002601856114836),(194,8191151593832687255694),(198,4612109407375734775881),(200,62128917282833),(202,175928101806101),(203,9335137994716412084412),(204,563012082741035061),(205,1117024657037123657),(206,837758051981418645),(207,68725986730022),(221,1117019166726881353),(222,56631157473327),(225,1022575346901097381969671741463),(234,72845344589573134576918664),(245,1121527164602957921),(249,29319845718422569682706454),(267,8120606758),(268,116561924366501),(269,1139543211977056432),(270,29058572326),(273,12081062043),(279,2251609936497483573855380341899308),(282,10773348923201055662084),(283,299612320214753906279078477828),(291,810742502202318980),(292,15302066217),(293,1026919682631049348),(298,131956832239737),(300,10847144907794660253702),(305,72845455238512379174199438),(306,126455515504774),(315,26390829465622),(316,1842030525804879918),(322,1008928926910234782),(325,1860043277261791305),(328,14094852772111974023247),(330,20737130544),(331,102266259734690),(338,73753182891143742128267432),(353,1035926877925441577),(392,102266662445202),(394,92368641335345),(396,1387141674136010772),(401,92369178107977),(402,1153058409308528856),(403,23689920544),(408,126459139391609),(411,11275534437),(419,436896998315393055),(420,170428396429350),(421,464162762820157606665100910309029334630406),(422,15975429839976319565850),(430,1135039063399170237),(431,1080987063992189001),(432,1022421581635739802),(445,1711436584387518493),(446,9335025395928627650713),(450,851279847053607069),(451,9445872508950931742893),(454,74357756490422700509298821),(455,6936696433977169444957),(458,1564830),(459,9187451443338951557268),(461,9335174031760842088664),(466,9335065929974743187652),(468,188022797295683),(469,1441181021038223381),(470,216060880781411),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(478,5030572420165411300775202015723640),(479,9335174032860555124952),(480,67103463518288104782012566),(481,423327881523802620236784059633297164222470),(486,125358554316997),(487,116561924366468),(488,125358017388676),(492,633901773896676373164203933905),(495,12027736546106405347334),(496,12027736550504854511622),(501,126458200178887),(502,9003042556543501901988),(503,126457663250566),(508,1153054011597119655),(509,1130525566757953671),(511,1153060607593439420),(512,423371353878691860),(513,8389599326),(514,15053020595190753755202),(516,923326993851793540),(518,2211017883516157902312198535028742),(519,932334193106534532),(521,2515281263158786803703400460992540),(522,986377388634980484),(523,4612149935922680864816),(524,119860593524899),(527,65287897906426778783719557),(528,136347495833701),(541,1117018059967111209),(542,1540401503373287455),(543,47834460495903),(545,131406002446487),(548,9445872506202488479932),(562,77380587498728999716487330),(568,1080949679388434460),(585,188022797295635),(592,981902380739747986),(599,9335174021313602404500),(603,990910679573102740),(607,9261364524272049627284),(613,422001312409900258163981400172167417708550),(614,3099179116718851170310),(616,1153058410315030681),(617,6641544022998964535348),(618,436900847075950624),(619,68010194893611054185111712),(620,14966907031),(623,999917878962077846),(626,23690330206),(638,210023567122598),(639,16107503737),(640,170427859460137),(645,129661795582611912733114394),(652,495449291633590304),(653,423371353878822932),(671,2150173130585465956269840052797468),(672,837766848812695697),(673,53330340913183),(691,1135030266232471708),(693,14315177864286972772396),(716,123160269340830),(718,130857387475110),(719,7181320242),(725,3579091739247529689110),(728,9187469458837173674137),(729,139099496538233),(741,222108194734179),(749,131953475919924),(750,16108011641),(754,129757741613220),(757,126451421085737),(762,68010047306143267042885789),(763,990910129817165977),(766,207273444778071),(768,123314344747336099095494722),(770,1026913081601351720),(780,77380587521266241387331744),(784,15436906617),(792,14647106643978392584196),(797,1950091627557437481),(798,563016480049553468),(799,563016479982395452),(800,6247616059698279057977398100664340),(805,13429734148748914294828),(806,77379554490087314904318097),(816,29319919527919614859722784),(817,1080994217999302828),(818,1135039063399170220),(819,9002984003701568995476),(827,13503521126143398363182),(832,131957436039342),(833,131407076245678),(837,8302007727800557535380),(838,1008928925903593630),(853,122105677222671446645841952),(858,9076798002144061571207),(865,76473745681695617137934504),(870,8486204891529061244949),(893,4612235510914549547037),(904,138555311210682),(909,1711436585126035516),(910,1711436585126035509),(911,562996686222671901),(912,1026906484531077148),(919,64381867651527906635710611),(921,1153060608667254972),(923,3383639),(924,7748497031952146771630088902131764),(936,1751936540138848260),(937,8302025743848535490655),(938,1769950938648330244),(939,9003002018649833898131),(940,1787965337157812228),(941,4612100396326377136148),(942,1751958533056086060),(943,1823994134176776196),(944,3318039),(945,1842008532686258180),(946,76473634987712128990462130),(947,1769972931565568044),(948,15385147558008749203476),(949,1121526064957112516),(950,210014908899359),(951,3547445),(952,76473450434691451887886498),(953,32988905996308),(954,66524010504221),(955,3547409),(956,15237560077027937501210),(958,11879260192),(959,3318037),(960,3350805),(962,9445818463005818429472),(963,767548818697252899169624965124),(964,3514653),(965,3350807),(966,3186971),(967,214020291254243630300573368649344037237683911177322500),(969,3350811),(970,240186060246653767126660317196),(971,116562259910788),(972,139104663568468),(973,9335178535360133562461),(974,3383583),(976,3514655),(977,3547423),(980,3252517),(983,6287809451251164726921714462982184),(984,1139547611433017557),(985,3350823),(987,9335178538108174434461),(988,3547433),(989,15385134029617613914138),(990,42041865998560712719907512842078314549),(991,1783483730447679532),(992,14352044320389790793794),(993,609136323133350497794323972231),(994,1842030525603495980),(997,29319919505397767626555414),(998,12064675088394053337134),(1000,125350030385157),(1001,117654522871849),(1003,1139547611433017560),(1004,77380144799411771630887057),(1006,3547447),(1007,14499618272979467206722),(1008,14794766178158820032578),(1009,14942340130748496445506),(1010,218259904036963),(1011,108313439338637),(1012,756685010740740136),(1015,8120664096),(1018,3547457),(1019,138554573168781),(1020,9445872510600199495868),(1021,262473514794756239832910438404),(1022,262474119626695511910847709250),(1023,462802630415447561746729438637236268081213),(1025,262474119257666047147497807878),(1026,131956830961705),(1029,3449161),(1030,3514697),(1031,224307217989731),(1032,3252585),(1033,14610298737421724516418),(1034,1878068121400131634),(1035,1945622115810689074),(1036,66524480405536),(1037,1026900988382969956),(1040,9445872508951535780027),(1041,563000536660877332),(1042,1711436586065559605),(1044,9335047913926496157736),(1046,4169428083101051199520),(1047,4501501001627026997318),(1049,729663412976517192),(1050,119688268305299409180672066),(1051,1139529467276009619),(1052,8191327264457945718919),(1053,12950091770787864870978),(1054,954843394345042004),(1057,2891897),(1058,3514721),(1059,1134987379439861884),(1061,1080944183911415920),(1062,963850593599782998),(1063,1035908187637710950),(1064,83572682702980),(1065,15302066297),(1067,1008886589873487968),(1074,9261351019521152245926),(1075,810728206269186100),(1076,80273342496840),(1079,3481969),(1080,1540284404713824326),(1082,1860053722890649650),(1083,9445872508950864920789),(1084,67076719509535),(1085,557135889458790364289495687303),(1086,63144577348983256523580516646682796082),(1089,3121529),(1090,8302007728900203028615),(1091,9445818460257039810735),(1094,391842307860848669),(1095,138548934582325),(1097,138546787524649),(1098,15301812265),(1101,3137845),(1102,1117012568181407864),(1109,725163654659670032),(1112,98967322140813),(1118,131951059410985),(1123,1139534415213011092),(1127,175930249486368),(1128,170430141186079),(1136,123156577591392),(1141,62870599741582824055120008),(1142,1725066680080195606),(1145,981901280825409620),(1146,68725315641375),(1153,74357424408491479600349390),(1157,626471413061253009003425054877),(1158,711649014467035166),(1161,1099008066954502340),(1162,689133764974657566),(1169,25994340227052891329839108),(1173,9445746396616225054880),(1175,544758907139085345617897300116),(1177,69823657410009289765077124),(1179,5192923329040936262423041348542620),(1180,544968543817842724),(1182,69219305180665321144688788),(1184,1121517267924459668),(1186,1121518367436087446),(1188,567608602364085761357231041505196649889798),(1191,77380439947315850935247001),(1192,9445872495206566863053),(1194,9224493560170953719986),(1196,1153060608063275196),(1208,208915598770235),(1213,7859069664260307075112),(1221,208915598762037),(1226,66498483964537087903039633),(1228,983027757818548728225922727940),(1229,9187514495383337353363),(1230,1080990366486618164),(1232,8449626720235536687237),(1234,125354929758238),(1236,15301812337),(1237,129757741613093),(1238,12987016787982040137801),(1239,74959046177398833338679416),(1240,125358553636948),(1242,1116972980930379896),(1244,945892588104166464654378917920),(1251,1387164214124453908),(1260,1711436585126027349),(1268,1720502064537452638),(1275,175928370339857),(1281,12987016787981905879113),(1286,626466879220458553219195666579),(1291,1860096054021251154),(1293,594274089346039146732810502280),(1295,227056332455986),(1299,175925887229981),(1300,1035920280855846952),(1301,626473226892776360600414953525),(1302,563017029335293981),(1303,25636610142),(1304,1540282755446382614),(1305,6383316631413488566420),(1306,1531291499445788740),(1307,114860497212369227316109380),(1308,25636356179),(1309,98966516506685),(1310,108313439240333),(1311,3383607),(1312,210015110307871),(1313,3416445),(1314,37783433305411993916112928),(1315,210014909112423),(1316,77380144799411771899838671),(1317,544759509646406076895413289100),(1318,20804755478),(1319,27716730902),(1320,23019110422),(1321,8302039248048467902494),(1322,98967321780276),(1323,175928370397215),(1324,77380587570808037050065044),(1325,20804182038),(1326,170430141210655),(1327,105015374364819),(1328,42540427918934314938710264423535788185),(1329,3449175),(1330,3383679),(1331,3137917),(1332,68725785722940),(1333,20771337584984557126104729577002016799),(1334,32988704587808),(1335,32988704538646),(1336,906205962775484170202218291246),(1337,5839167519),(1338,8744567407048492089396),(1339,8744711522236567945300),(1340,9335174030110769184956),(1341,73753182900152591254454440),(1342,119305065463880),(1343,3137657),(1344,9445872513900143747292),(1345,72846082459336082153635976),(1346,1099004218327507077),(1347,117661570228358),(1348,7674552683927042113669),(1349,8006643616846426308648),(1350,8449599696438547349637),(1351,53332421550112),(1352,131957436039345),(1353,1139547611097399511),(1354,1153058410315129045),(1355,85772108308513),(1356,67076518019104),(1358,977365238222078024),(1359,3416405),(1360,136354744041592),(1361,5192923329041194566386265514852509),(1362,3448953),(1363,1540282755446382662),(1364,9445746394416664543327),(1365,3579082725449863135264),(1366,1445708813008764960),(1367,2629941),(1368,210015110414430),(1369,4612235505416387600413),(1370,1035953265466482729),(1371,237502900961340),(1372,131956428505129),(1373,12986944728738130296861),(1374,544758907138954726934582444164),(1375,25636610158),(1376,84120693014568),(1377,15302156409),(1378,66498779238544706290983045),(1379,175925014814737),(1380,1099005318040944804),(1381,8120565792),(1382,562997785398607903),(1383,67077591662624),(1384,2629943),(1385,57429843203460139597349006),(1386,702645662562713628),(1387,689132662241525788),(1388,12986944727638753280032),(1389,40878426359450087458638480498427609236),(1390,66524010545172),(1391,67101249760377172994998414),(1392,9150598493085333971064),(1393,169328347742228),(1394,6198795141428650868776),(1395,136905640345652),(1396,9150274193224595308596),(1397,9445872508951536042172),(1398,633901773896568258178059108436),(1399,139104663273524),(1400,262470492037476332793191841836),(1401,3088693),(1402,8781690634858308878470),(1403,9076770979996205637767),(1404,75566055071195379099197599),(1405,436900846270545952),(1406,4612122919274464018464),(1407,65287861030954679275782280),(1408,210014305050718),(1409,9335025395928627650708),(1410,563017031751532604),(1411,6198831172421740118044),(1412,3416373),(1413,1139534415481462938),(1414,9445872508950931939516),(1415,9445872508949925167261),(1416,9445872513900143747260),(1417,562996688168853533),(1418,1026913080930017320),(1419,977365239832690760),(1420,1139534415213011077),(1421,60479448154144),(1422,3514709),(1423,1134990675491397717),(1424,76473782561672966145056988),(1425,725163659088871452),(1426,3449209),(1427,9445818463005751771311),(1428,544983389372448788),(1429,68010047053911997807755400),(1430,8302007728899599098006),(1431,25636380763),(1432,9445872508952140095696),(1433,25636356147),(1434,9335052421375286984858),(1435,77380587521269540660576461),(1436,626466879220458553219195666564),(1437,1531270607113969684),(1438,67103463383179566070808718),(1439,563000534983131174),(1440,1035953269895667752),(1441,1720563080452825110),(1442,113260906135695),(1443,3121461),(1444,1391681012522254396),(1445,27917778976),(1446,270245118056103968),(1447,270245118056071188),(1448,32988905865236),(1449,14020088513049064284205),(1450,227057540538399),(1451,138549740404837),(1452,208915598639164),(1453,72845455265533977341075592),(1454,208915598770236),(1455,115461677146726358398419094),(1456,9076897086833086128283),(1457,1135011022027194523),(1458,563017030879133756),(1459,176480005660703),(1460,1139536614974136489),(1461,136903425425460),(1462,20737048614),(1463,270245118056120356),(1464,27649343520),(1465,37783433305411991298629661),(1466,9003074081738141663332),(1467,32988905914400),(1468,67101286662874168734933134),(1469,3121473),(1470,68727664812061),(1471,1008928926440472731),(1472,554661822473859659052858130574),(1473,77380587498746594251612308),(1474,2213848007116409012244),(1475,74357940935341590908985522),(1476,169328817643556),(1477,37783433282875301464260644),(1478,1540284404713799750),(1479,9445818463005819134127),(1480,1387154318989631508),(1481,67102393444997844392067102),(1482,169328817643540),(1483,3137847),(1484,140754200223957),(1485,1400667318371532822),(1486,86871619936289),(1487,2271904730338006202848682145497134),(1488,5192910949640395834672099385139320),(1489,463924093772152873),(1490,3137879),(1491,549490837424848966),(1492,67076517937190),(1493,92369178206281),(1494,3791296842547965798876687812898302277837701124),(1495,76171329727819428086251716),(1496,1139514621721690274),(1497,29058531360),(1498,126455917781044),(1499,1400671166997774358),(1500,1139531116677685405),(1501,11879637126),(1502,1139536614974398628),(1503,563017030878855200),(1504,20804182054),(1505,125354527039561),(1506,1139514621251829917),(1507,60479649480735),(1508,549492487162134560),(1509,8191138083033805144206),(1510,74962293160180313788874872),(1511,95668787273862),(1512,109413085282471),(1513,3514711),(1514,74357239914028594649227462),(1515,9076811514592278274246),(1516,563003285909930015),(1517,9076879075184429351078),(1518,66499000473372251483439244),(1519,25637642334),(1520,544997681345593361),(1521,131957435981998),(1522,16644964504),(1523,562997787882020937),(1524,208915598770268),(1525,25637412989),(1526,3468379744108309454855),(1527,66497856833789775383339156),(1528,68725181423645),(1529,68727060586549),(1530,116555011227689),(1531,33551491928950896100589612),(1532,12544240884268099321929),(1533,4949474988139360190908788021829652),(1534,1026919682361860148),(1535,131956696973353),(1536,210015110225951),(1537,131956697530441),(1538,9187519004481194483847),(1539,117658348167263),(1540,74357940935341591244529842),(1541,66499000599473590939918484),(1542,125356405588009),(1543,125356406538292),(1544,77380144799411771631329440),(1545,15385147574503101579341),(1546,1531305793096949828),(1547,1860055372158091323),(1548,1080962871514791977),(1549,1153060607123431581),(1550,15436030053),(1551,7932901679850289528979),(1552,8892344046363163631756),(1553,27917778992),(1554,15385147558010427047996),(1555,2150145887743282344719585862893574),(1556,75566055071195379098968221),(1557,963862685744357416),(1558,131956697530440),(1559,131956697530480),(1560,15384967400829044949012),(1561,125356406153268),(1562,1026919678670872628),(1563,25300811814),(1564,79172421296209),(1565,139103590178928),(1566,1139536614974136484),(1567,136347495833641),(1568,12544222866021097775172),(1569,8855193846989065691166),(1570,463918595878305799),(1571,77379554463065167451390111),(1572,9003074083391570157749),(1573,175930249314333),(1574,68727597662268),(1575,176480005619772),(1576,68725651243040),(1577,1531332181376016466),(1578,77380144799408473029337248),(1579,117655328178217),(1580,131955758006358),(1581,77379554476576516559077533),(1582,14020088513050473963580),(1583,8523395679381877997718),(1584,136355548954665),(1585,76473745654667421699965096),(1586,9002984002601855197205),(1587,75564874335441879278280861),(1588,1031448573777313925),(1589,1918587497101152796676),(1590,117661570228391),(1591,66498779238544706425299091),(1592,1652879341253935148),(1593,125354794885148),(1594,63475173286816934754680979),(1595,62870046294216368882516103),(1596,68725181243421),(1597,4868332964280174423327107244474504),(1598,123153423327328),(1599,1153058410180837587),(1600,62870046267194771252543621),(1601,68725315903519),(1602,9076811516241478590614),(1603,9335174030111373131952),(1604,594278926303732231058777817224),(1605,557121078272726585324201902213),(1606,15436029993),(1607,73753182891143742128226472),(1608,1108012517093875847),(1609,7010483411371250794591),(1610,968391031027835033),(1611,238718270189051924),(1612,1067447680156934276),(1613,9150296698028592652373),(1614,62870636594538024132477063),(1615,9335151509363249086587),(1616,2454419176346871337269434459160594),(1617,1080961229026295973),(1618,626464157218677831915835392145),(1619,76471790025011701868167220),(1620,1108016365720871110),(1621,73752444949314401467441285),(1622,562997787881807901),(1623,138548934672445),(1624,16107118633),(1625,9261364533069014925476),(1626,1040457421158785193),(1627,68009715161141307633746065),(1628,170430141087775),(1629,138553766936697),(1630,116556353404969),(1631,77380587539282836839481501),(1632,9445872506201682968733),(1633,25637544058),(1634,67103020661321796974485639),(1635,7047444454062500708488),(1636,15384967400829514850324),(1637,968373436358566035),(1638,20804460563),(1639,67405252188283597323616392),(1640,3579091739247865233428),(1641,512564606734553706001419346056),(1642,210014103674911),(1643,9335169515514951745656),(1644,9150589481488032718968),(1645,210027525054511),(1646,119311306784854),(1647,1153058410180960472),(1648,23690199062),(1649,208924121587772),(1650,1711436585461653564),(1651,1031444175731146949),(1652,208915598762076),(1653,72844237712862870622011528),(1654,7969961827575153287318),(1655,208915598639163),(1656,229256563884124),(1657,210014908588079),(1658,86871083065377),(1659,210013029539887),(1660,626471413061253001856599474333),(1661,14020966716625668907040),(1662,860289795288826018),(1663,25636462686),(1664,25636356155),(1665,9003002018100078477460),(1666,15089819494550180372486),(1667,51681073348640),(1668,108312969494662),(1669,175930249535520),(1670,1026940575633997924),(1671,7708216907519667890909368912805932),(1672,15385147560759206117436),(1673,25636487227),(1674,72845418376549429549342860),(1675,2271899778577775274351287710793772),(1676,15053047628335000698926),(1677,23689822240),(1678,1819512527466668073),(1679,981902380337037398),(1680,136347495735337),(1681,136354743648297),(1682,25703186464),(1683,512560070679870683213390626860),(1684,1531274456948449348),(1685,9335151509363249086651),(1686,21542715414),(1687,131951865307164),(1688,1117018059967438921),(1689,1031441426817859781),(1690,73752887684684622807072900),(1691,119860593524888),(1692,1139547611097391317),(1693,309519165997544756919495245870),(1694,29058572310),(1695,4612122919274463854624),(1696,67103500276667713489936531),(1697,131955623403604),(1698,604183655986736918782690312340),(1699,14942340134597927993410),(1700,1139543212245663908),(1701,15436415097),(1702,4503239674595318867594980774559892),(1703,16107995177),(1704,1585335794821480477),(1705,1139547610426384597),(1706,32988905996310),(1707,9076838540037124849798),(1708,1040457422299537541),(1709,227057540456479),(1710,436896998315237396),(1711,1139534415614607388),(1712,968389929234120836),(1713,66498484090639526938181777),(1714,72845455265533977341075596),(1715,1080981565091790889),(1716,1035945568818085929),(1717,626473226745166383067178696836),(1718,1819512527667970077),(1719,130307430326404),(1720,12101960372664677203976),(1721,170431214927919),(1722,7674638256168252850309),(1723,9150566960191495512184),(1724,8523368657784919343254),(1725,1711436586065690677),(1726,136355549446196),(1727,515044718053547161499015979150),(1728,1585320401457291293),(1729,125358352932996),(1730,6198822165229935296552),(1731,5071211541165059919798140304507026),(1732,9335065929974743072916),(1733,3099179116718851145732),(1734,123156577525856),(1735,1067452079008948356),(1736,126457663250599),(1737,9076811512392851906713),(1738,114856402354971225879183420),(1739,1085493418036592804),(1740,1153060606586691772),(1741,29319919527919614859411478),(1742,563003286043926557),(1743,50780529785106249844555816),(1744,609136020532996765652402487430),(1745,121510263562405),(1746,1035920281392717864),(1747,126454038667305),(1748,16107372665),(1749,1008898681883779112),(1750,76473782561666368001245357),(1751,9003096601389706944685),(1752,1080956277666422824),(1753,6198813158030546354216),(1754,1585320400987488287),(1755,1099008066954502308),(1756,4612149942521160179785),(1757,1121526065091354820),(1758,1121523316177084485),(1759,9076770979996407218326),(1760,1121527164602982497),(1761,57128128270896396512624776),(1762,29319919527921814218211350),(1763,8389599342),(1764,343046003027137383000660290911573294743705),(1765,1080987062784229417),(1766,34714098371530974360876913147404806476809793323014),(1768,65287861030954679141466247),(1769,59848063818106017361830023),(1770,15053097165180512075842),(1771,8120606742),(1772,75566940623003906559590578),(1773,170430141087763),(1774,1720563080654151702),(1775,72846082459332233862955144),(1776,563006584780136489),(1777,1387141674538803220),(1778,77379554490089514531528857),(1779,9003002018649834406021),(1780,9187469459386929922181),(1781,41210530526864477580279434190676590712),(1782,633901773896676373714026905781),(1783,1121530463808921815),(1784,9335137995816191828137),(1785,1139536614974202029),(1786,604183656060510382628975837316),(1787,66523809234966),(1788,20871856238),(1789,9003042556543971393685),(1790,138554572243065),(1791,188572754436118),(1792,12544348973408069525524),(1793,68725651185696),(1794,1585320401322975249),(1795,9150301217023463555192),(1796,633901773859782876769642258580),(1797,9076770979996205965462),(1798,8781690634858510205062),(1799,131406002446470),(1800,9076838540038198575238),(1801,616568497357503289397765062822),(1802,16107995257),(1803,20805214246),(1804,1135033558257049673),(1805,16644243497),(1806,3375225),(1807,210029672849439),(1808,8302025742199402438809),(1809,125359358943328),(1810,175928370495517),(1811,175928370438173),(1812,26296571781038489540403204),(1813,76473782561670216627486877),(1814,563003285909987388),(1815,4462669916623847844076646281920645),(1816,12684566560),(1817,1139534415213011140),(1818,1711436586065559597),(1819,11438233373678686683154),(1820,67103352950413652806238343),(1821,53332152852502),(1822,62125964107796),(1823,1117024664285020233),(1824,262472003526792244406432153644),(1825,29058629680),(1826,4612235519711112560688),(1827,9335178530960543547549),(1828,1585320401323089951),(1829,9335065929974743187604),(1831,1013429776952729733),(1832,175924612169745),(1833,436893147541536799),(1834,1022438075987951764),(1835,1585320401457225760),(1836,136903760986196),(1837,9150292209824074612856),(1838,1085498366040055973),(1839,1080994217999245484),(1840,252559716987521837668862312452),(1841,8191327264457945768071),(1842,20605184100368234344513846969725632540),(1843,1139543212782297220),(1844,1121518367436087431),(1845,51177306242105847302383458256748167174),(1846,71637304344289428509073540),(1847,549495785696673833),(1848,4949494796088970878297956299374724),(1849,131951596707881),(1850,210014103674967),(1851,9445872502354264948909),(1852,169330495365149),(1853,210015110307927),(1854,1008926177124515936),(1855,262470492037476332790507159556),(1856,1139532215585317016),(1857,67077121941551),(1858,9335047913926496256052),(1859,8744747577974843482260),(1860,116010960257179),(1861,549710667369995814319500083332),(1862,51510120437479476006584577754678140981),(1863,1540278906820091977),(1864,103915929854108),(1865,1040455773166313607),(1866,13503521126143398363185),(1867,8744770122914773704864),(1868,270243467513536534),(1869,262470492295739760873408970758),(1870,68725785681942),(1871,1108016365720846375),(1872,117661570228361),(1873,1108016365720846471),(1874,74357719596934551949320338),(1875,21476384816),(1876,7674732831760427630725),(1877,563003285574426697),(1878,76473561133181838197891236),(1879,170431214952489),(1880,210015110439015),(1881,633901773675301922482066571421),(1882,11363649245956354228265),(1883,1099008066820259877),(1884,563012082740985904),(1885,11363906003911672315924),(1886,95668787273879),(1887,126457663250575),(1888,2150098843603384418182525842767876),(1889,56494056017969720086977076164397555733),(1890,8191250680721137983623),(1891,4381493223491685054086858595696774),(1892,59847953106111429574983815),(1893,1860038328989687878),(1894,12544240880419607224340),(1896,125354526957641),(1897,277331515939669825596911108140),(1898,14610298740171107565634),(1899,175929444237353),(1900,1711436585125765173),(1902,1720443784716410974),(1903,12986944723789992796192),(1904,262474118076930293647676858374),(1905,15385147574503235821645),(1906,8117540287059636330629),(1907,8449599696438547423365),(1908,65287861030954679141539975),(1909,9076901588234093125782),(1910,1139532208202645532),(1912,1711436585126035507),(1914,9076838540037124710535),(1915,126454038339625),(1916,981897982156111924),(1917,1135026966690889852),(1918,1035947774888738918),(1919,123626574292487311370657813),(1920,1085493417432424617),(1921,981897982156013608),(1922,59243416400319521383055493),(1923,114859316620739711664037924),(1924,53175367061162516977590561641689399302),(1925,1819512527668027438),(1926,756690507694317608),(1927,1540278906820042759),(1928,810733705034899477),(1929,136901345738792),(1930,53199193144132843315757192),(1931,1085469776657326242),(1933,59848285192545700758487175),(1934,131956830969897),(1935,68010121075103512023670824),(1936,1387164214124494893),(1938,9335151509363719110844),(1939,604169449632427742867517317268),(1940,210014909112367),(1942,76473450434700800018735264),(1943,72846230123374959975014562),(1944,1720550987703746607),(1945,77380144799410672119685280),(1946,9445872508951536042180),(1949,9076883578784056729766),(1950,9150598491985956544632),(1951,8191142590481790394518),(1952,9150598490336890331256),(1954,76473450434699700238286993),(1957,76473450434699699634307231),(1959,74959636504734939191738488),(1960,53332153114646),(1961,9335178533710396661980),(1964,68914417101837637952241694),(1965,623995533130296754882104098980),(1966,73752924623208215871783044),(1967,1108012517094113391),(1968,14094420484831191548026),(1969,9335169517714511872120),(1972,1013431426018943123),(1973,210014908571687),(1974,9150657026134043983974),(1975,8449563661043385049253),(1977,9076883578784056860847),(1978,609139345632452554493869236386),(1979,626473529050466815860102471842),(1980,9335065932723052249140),(1983,114852565098909483380678705),(1984,8782530966338520241272636886368262),(1985,588028202835370778104799794103038349844486),(1986,135805055565988),(1988,7768410486155936720075274322067462),(1991,2535563671855448907461402672087084),(1992,1400666216913584157),(1994,127004733988935),(1998,62128917299217),(2002,73753182891143742732271784),(2003,9335137994716412084388),(2011,77380439947316950446899353),(2012,591805162288193768964094181528),(2016,463924093772177449),(2017,9445746396615621009568),(2018,8818584112557280452758),(2020,74357756490422700509298822),(2022,131953475772468),(2025,76473450488720902581428356),(2026,1139547061609234532),(2027,119860593524808),(2028,15385395272484083482706),(2030,1117019159478738985),(2031,1117024657036877865),(2032,1117019159479066697),(2033,9445872508950126633136),(2036,14906689644895398117420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2639297 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13041d982211c21 0x38524b0c6cf0d8a 0x339c70a4a9b8796 0x258412f80750f86) (w 0x1b3c3628d891536 0x13dc72584970932 0xbac44649618262 0x83c45f892715aa)) (q (w 0x3d3a446c2130412 0x2884446815f00f6 0x1ef4725849912c2 0x4c427b834504ce) (w 0x4cc5278e1c8f7b 0x1ef46be488d8b06 0x1bcc57980208f7b 0x387c75d4021936a))) (q (q (w 0x21fc3b7873714ca 0x3a624b0c6f31116 0x241c493830306de 0x454010813d12c2) (w 0x49c078810b0232 0x258622785f88043 0x272a54dcd3d1115 0x28844da83cb1a62)) (q (w 0x36240938a9b0de6 0x13dc0108e4b0932 0x19c77a4a9b8262 0x392c36286cf1536) (w 0x1ef409884f70042 0xdbc47e40219afa 0x1ef60788115172a 0x27ec4fc8625137d)))) (q (q (q (w 0xebc1d240218042 0x5400f84190766 0x24ac43b847b0036 0x1d1427b85530b8a) (w 0x23a41b7839e9537 0x1fd43ee830311a2 0x8240f686f31116 0x4c40108a9b041e)) (q (w 0x1fac51f8a5c91a3 0x241c579c36f073e 0x8240f688d1124e 0x4c40108a9b041e) (w 0x1f163e28d1891a3 0x28e42638cf70882 0x2c8c2c18acb0e7e 0x1cdc1b7836506da))) (q (q (w 0x7b4379887f14ca 0x391c1568fd29647 0x3c5c03a84fd04fa 0x2540b88857068a) (w 0x15840dc8c6f037e 0x141b1836f11fa 0x21fc532894713ea 0x1dbc3de8a5d123a)) (q (w 0x296c09a8ccd0262 0x222c3ee8bc1049a 0x8da04ac9fb0de6 0x1dbc5ca831b0056) (w 0x8de18186f31116 0x4d411b8b230129 0x17b40428a5b199a 0x1f744fa86850262))))) (q (q (q (q (w 0x23444fd86f31116 0x223448840958042 0x263c0988a9b0412 0x8601080951306) (w 0x363204ac3d10749 0xe6c6a989f90682 0x4c4370802109f2 0x357c57589b08043)) (q (w 0x1d14042836306de 0xe940428d42874b 0x296c6668135046e 0x17b4379888b0fba) (w 0x844ee89d112fe 0x1b7c6db43a5810a 0x357c49588f28f7b 0x23461b1836f0c32))) (q (q (w 0x23e214ac2951d69 0xa541b788d1041e 0xc0c4e98a6105d2 0xe6c192896513b6) (w 0x1b5c27d87430682 0x844bf89d1074a 0x8609880850982 0x12d21d2c5fd0de5)) (q (w 0x2346370854b092e 0x29ea530c6171395 0x2edc52e4b238c9e 0x2dfc0f44bb78266) (w 0x2dfe0528cd303c2 0x10f651f87370879 0x195e32b82a70d49 0x1cb46f48d6f0969)))) (q (q (q (w 0x1b245884cd38dc2 0x34c636186fc9a33 0x1b0436286f719a5 0x3cd43858ce68def) (w 0x11643524cd39502 0xa5a69ec4751e5a 0x1c345b48f17164e 0x2eda593c64f0d92)) (q (w 0x379c04a4bb78b06 0x334a04ac5530dc2 0x3840914cd3964e 0x318c3648c489aa7) (w 0x31263278a8115d6 0x258a04ac6cb0129 0x254404a4d5f8c16 0x2562a986e107b2))) (q (q (w 0x2a043d8c6c10f61 0x1b847044d8d8aa6 0x10641d94dcf89ea 0x1b843d887309c13) (w 0x3c7440247b18aa6 0x387e5148962900b 0x1192726c80512e6 0xbcc6bf4e99870e)) (q (w 0x35b41cf4eb5850e 0x3b3e16e83a09d77 0x29c6bf4ebb9d76 0x3b6e09088c29aff) (w 0x4cc52888ed1685 0x11043e683de91db 0xccc5c685f30582 0x4d451c873f1666)))))) (q (q (q (q (q (w 0x39221efc5751bba 0xf7a220c43d107e 0x387451f873714ca 0x17ce179829687bf) (w 0x23b23e6c4931b15 0x1dc6cf48ed8b06 0x6c23c80d094a3 0x5cc3f4809300e2)) (q (w 0x6e409581bf18de 0x1cdc4dc4b43822a 0x211443f89b994ca 0x29475a4b8d9112) (w 0x15d45c686f29b3f 0xdcc17183a2971b 0x132402988029c3b 0x37440a4eef898e))) (q (q (w 0x3c66446890e9de7 0x193c6db832b14f5 0x3ad472e829694f7 0x339c05384790cf2) (w 0x29ec39a870d0e16 0x17841e28db7040e 0x22b4370864f0b9a 0x16a42d6852108de)) (q (w 0x16cc6a58f191086 0x258c47781fb0066 0x1a1431583de94f7 0x1cf253dca7b1d6b) (w 0x1c1c5d34ba5974a 0x395c73283f30922 0x1c4c5c685a90b5a 0xfce4b78005010a)))) (q (q (q (w 0xbcc64783891685 0x22b46528287014a 0x243c42183f303fa 0x16cc4b1888d160e) (w 0x4546a585cd030e 0x1b843278a7b0ac2 0x1a141ef42f38066 0x13fc75a82f287bf)) (q (w 0x234a1f9c8cb05e7 0x15d417983f30c56 0xfce0158d8a85e7 0xdb439f82c10f5d) (w 0x33fc68082371782 0x12460968630846f 0x1782318c13111b9 0x120c3d7c42b084e))) (q (q (w 0xf7e30983de94f7 0x17825a1c3a50bb9 0xcec4694b8d9caa 0x395630982f3174f) (w 0x2e9a732c33b11c5 0x8da5d3ce650c4a 0x29942ba80550926 0x222c43f87dd0e6e)) (q (w 0x2144c386f30606 0x1561ef82f304ce 0x395411bc33b11b9 0x2d0c1d282f300aa) (w 0x3a64178888680ab 0xf7e30988d285e7 0x38c091449391ba 0x221e1b78a2681c7))))) (q (q (q (q (w 0x30ec2a98cd31ea5 0x26fc5a1c7450d0a 0x352c02a85dd0c26 0x2d0c3104cd38c42) (w 0x1544f98d4b0bba 0x31b42fd4cd399a6 0x846694c6d8bf2 0x1547114e5580aa)) (q (w 0x3ad6648815e9ccb 0x3c66149828f1d31 0x1674750832b04f9 0xbcc78b867b08ea) (w 0x1cc419d88c91d32 0xe1c78c80c50dc2 0x1192179c7450aa6 0x1b2c79d8e211192))) (q (q (w 0x31417986c10d92 0x1d142a983871e32 0x399466984c11caa 0x3e92179c0331c2a) (w 0x35c6c543878e4e 0x1c9e2ef832c88cb 0xd7a470c05511c1 0x26fc4708e551be2)) (q (w 0x15666982f300aa 0x17a21afc19709fd 0xfe443248e18796 0x1d142e68f530c9e) (w 0xbcc6698bb109fe 0xfe602a8e550aa6 0xd7a432c24511c1 0xbcc02a855307f2)))) (q (q (q (w 0xb2c13e435f8b66 0x1545a18ba687f3 0x156179835f1caa 0x66e4e5819b1421) (w 0xbce1b781fb1699 0xd7e4e18d5f1381 0x25722d9c60f12e5 0x1d743e348e18c2e)) (q (w 0x185c55a42ed85da 0x25d21afc35f1682 0x15455047c79e26 0x15412487c69543) (w 0xd7c37584d10262 0x22a2124caa10e82 0x300a1afc1fb03fa 0x9261248c2d0492))) (q (q (w 0x8cc3b383650635 0x3c8412c8e610f5a 0x2f046668335026a 0x8ce18187dd0ede) (w 0x16e43b3c5130ac9 0x34c0df81b50852 0x220e4418d7a8f8f 0x1f5a44bcaa5112d)) (q (w 0x19e465448a989de 0x2a9635e84dc9543 0x150a55acb910955 0x1c5a5a0c929111e) (w 0x93419983071a76 0x19a44c285cd0bf6 0x31742c2857f130e 0x28bc523873b1e52))))))) (q (q (q (q (q (q (w 0x291e3a3898d0e02 0x290c5238a411305 0x1fac3f68a3f14ca 0x3142523c377144e) (w 0xddc5c8c1fb0a6e 0x2f3c0938f3e974f 0x17ec12680690672 0x19a44c285cd0bf2)) (q (w 0x28bc39d8c5d0ada 0x1fb451f8a651486 0x3ae41ce89870fd6 0x8244c6870105d2) (w 0x24445d389830e8e 0x26444ae8377148e 0xd0437a800511e2 0x93c7604a47867e))) (q (q (w 0x1de4601cbc1049f 0x28fc0028719031e 0x8ac1148a430fd6 0xc0c18e80f30636) (w 0xba41ce87ed1612 0x30b43828c02985b 0x1fac51f800501e6 0xc6c1158229063a)) (q (w 0xe743f68b090606 0x190c6bd422b85d2 0x24042e685e30e02 0x338c113822b11fe) (w 0xc0c14a86f90636 0x3abc3f68a431612 0xba41ce87eb147e 0xb5c649422b911e)))) (q (q (q (w 0x19a45f1873f05aa 0x49c12681650bf6 0x17341048a5b1782 0x28244fe89291426) (w 0xa5434286f50456 0x28fc7578a650606 0x223c174839d0fd6 0x19a458d422b948e)) (q (w 0x25142fd856d1807 0x296c5e08127049a 0x173407581f113be 0x28244848a1313de) (w 0x1fb458483030dea 0xe743f58a3f14ba 0x16146e64c2d911e 0x296c517812f0252))) (q (q (w 0x362a094c3030e02 0x1d6440988350a56 0x338c094452b800a 0x290c757822b185a) (w 0x1fb451f8a651612 0xba41ce82950fd6 0x291c181888f000a 0x23f43a389048253)) (q (w 0x27f43a38a228457 0x1de4114824e985b 0x64c3f58b4d14da 0x3cc181818f032a) (w 0xd34265422981f2 0x62412887dd0ede 0x2d646288b3f1132 0x1c0418180f30452))))) (q (q (q (q (w 0x62c3bc8af08313 0x35ec2838445084a 0x2264517873b16b2 0x1dbc16e82e314ca) (w 0x2d3c18e87730f92 0x28540c4c7010312 0x6220c5c3030e8e 0x8ac616818b13ea)) (q (w 0xc0c44780050252 0x3dfc39d4129948e 0x1f243b78a651132 0x1c04181831d0ee6) (w 0x2d342e68eb68313 0x31740c9864312d6 0x62e3808b591af6 0x3ca4114c0511cc1))) (q (q (w 0x1f745328a5b1782 0x3e40c588991122 0x6644b6818901e6 0x25a43a389730e02) (w 0x14094897711de 0xc0c44786f90682 0x15142de4129948e 0x150c474418b8b16)) (q (w 0x291c4478b411722 0x108c325422b8252 0xd6417c8296869b 0x32dc05381e31bbe) (w 0xd66109847516b6 0x17e2211c1fd0b59 0x2892265c5fb17a2 0x5f237cc00d1936)))) (q (q (q (w 0x73407383530342 0x104443b84869683 0x2f464ee8b918816 0x2c7a986ef0375) (w 0x2c2c0e689cb090e 0x10445e8808513da 0x82c2dd870b0816 0x278a0ddc5470b7e)) (q (w 0x2a4c4de89e50c12 0x1044243839b1ea6 0x1c2c2a386d70816 0x29dc30489d497a3) (w 0x2e444dd86850736 0x1c4c2058411090e 0x1cb45e8800d0dae 0x16ec38581bb0dae))) (q (q (w 0x6ee2a385bf0416 0x121c649cf531361 0x102c208808500aa 0x324a64dc5470e16) (w 0x1044649c4871722 0x27aa65bc70b0816 0x187c4f14be197c2 0x6414b4cd3937a)) (q (w 0x1bbc6c883ef05b2 0x334c208800b09be 0x121c7a9869d0d26 0x5ec0e681d1039e) (w 0x6ec64d840b0822 0xacc2dd85bf0416 0x1c2c2a3872d0e62 0x2f847a98cd282f7)))))) (q (q (q (q (q (w 0xd8c0bd8b0b116e 0x6ec64d870b0e62 0x16ec2df820b03da 0x1384669417b8a8e) (w 0x1af436f851f039a 0x6ec64d817b0d6e 0x16fc2dd870b0416 0x5c1f7417b8a8e)) (q (w 0xd4c5a0817d09be 0x73635a83ee8377 0x6ec39886b71205 0x30cc1818df68377) (w 0x3c643498e0d049a 0x2d040be89590e66 0x2c35a812701ce 0x126c58581bb0dde))) (q (q (w 0x121c7a9820f02f6 0x10442dd85bf0426 0x334c20585470e16 0x104410984871ea6) (w 0x16fc2dd870b0816 0x51a0e7c0850a8e 0x1cc435b800b0d6a 0x16fc24d8b0b0342)) (q (w 0x151c385817702f6 0x51c0428cd2828f 0x73c0bd85bf042a 0x16ec240870b1ea6) (w 0x18944de41a18a8e 0x74604289eb039f 0x1ccc14486df0cc5 0x39c5a0817d0e62)))) (q (q (q (w 0x2c2c0dd86ef0016 0x121c10881d10936 0x1c2c20584110342 0x5ec2a385bf0b76) (w 0x198c24082148343 0x1cc439982890dbe 0x2c0738b4102fa 0x102c20881bb0dde)) (q (w 0x151c2dd85bf0e16 0x51c585849b02f6 0x5f62408bd0828f 0x27ac192860f13c9) (w 0x1cb4159817d0cc6 0x27b44de86d70e62 0x16ec385840b028e 0x5f60d080850a8e))) (q (q (w 0xd041cd8d6912cd 0x3d4c4f689e30dae 0xc0c7c88a5a83a3 0x1bbc0a6800a8417) (w 0x74424d8b0b0376 0x5f41078213090e 0x102c20880850342 0x151c2dd85bf0e16)) (q (w 0x26c43cc417d82f6 0x3d4c0058b410e62 0x6ec5c884870dde 0x2c2c0a3820f0426) (w 0x1c2c20584110936 0x5ec2a385bf0b76 0x84c649414782fa 0x16fc385840b0822))))) (q (q (q (q (w 0x6860be85470b76 0x6720ddc547196d 0x392c4c0851f0702 0x151c3858055092e) (w 0x1c2c577873111aa 0x151c2df817b0342 0x147a0e8c17d028e 0x125c7258de701c6)) (q (w 0x7441898d430dc2 0x6840dd84810422 0x151c2df85bb0e16 0xd4c0ce40e382fa) (w 0x1c2c24b8e4b0a3e 0x28e4267419d8a8e 0x1e7c3d08a631146 0x160c09983d7038e))) (q (q (w 0x1bac28f89d502c2 0x26ec4ee86fd0d8a 0x1cc40ce8919139e 0x1c2c0a380e30f32) (w 0x5ec2a385bf03da 0x18944f540e382fa 0x5ee16a8392828f 0x5f64698bab11c5)) (q (w 0x26020ceca55131d 0x1e620d0c97f010a 0x20f2006c9ed001a 0x26ea0ddc055010a) (w 0x298450841c78c1e 0x84e31589bc83a3 0x214479421592ce 0x1b3c30142b39a3e)))) (q (q (q (w 0xfba16cc6ef09ba 0x38ca267c44b0036 0x6c00f8419075e 0x198e23e8e4f11e6) (w 0x38a326c58d0c99 0x1adc55240e38b12 0x1e7e306884e8d3b 0x137c27185150b35)) (q (w 0x19243228e6a8f43 0x2ac47ca84c68c93 0x179c01b827c9207 0x1bac6544a558482) (w 0x37e1bc80de954b 0x2ac636086cb16bd 0x6ae0d583530721 0x13721c8ca7f19b5))) (q (q (w 0x1cea53fc3b10766 0xc0c116831b1136 0xdc442883410fd2 0x206c334870110ce) (w 0xc942fd88470dba 0xed43a38a9319be 0x3912577c4ef0dde 0xdbc2a14b418e02)) (q (w 0x2e461b8854296bf 0xe725d5c61713a9 0xba475c4bd186e2 0x21402a89d097c3) (w 0x24e61b889389927 0x326e4c080550341 0x1daa65bc74719bd 0x350e36c85e71b1e)))))))) (q (q (q (q (q (q (q (w 0x206a20cc5490831 0x1b643f48d5f8c16 0x6644258def0682 0x6419f8867126a) (w 0x39826b4c01d0026 0x363e02880d70056 0x2e2418e82690576 0x1f743b7839d14b6)) (q (w 0x67c66188a50fea 0xdc438089350606 0x17ec5f18aef128e 0x4c00e894d0bfe) (w 0xa3411282210032 0xd0449642698dda 0x35a44a3819f04a6 0x7419f886704d2))) (q (q (w 0x254a134c0190026 0x4c1a087e90c52 0x256c549801d0032 0x74279886904d2) (w 0x24ea134c0190026 0x19e45434aef8c12 0x1bac2ff8d698bf6 0x8941108aef129a)) (q (w 0x2bbe00c895704d2 0x643758d6902c9 0x3c226b4c2250442 0x2f046668eaf04ae) (w 0x22643fa87dd0ede 0x213c38083030e2e 0x193c4ad83711ad2 0x252c36c85e30c86)))) (q (q (q (w 0x24d4112821f15de 0xcfc43382691286 0x74009801912ae 0x24d61a0895684d3) (w 0x6449a86110fd1 0x9a44a9801d0026 0x8845ed49359192 0x2534375828d044a)) (q (w 0x9a64ab8269126a 0x193c3de49359192 0x87c5f18ac30f7b 0x1bbc2fd85ff051a) (w 0x4c4ad81bb109a 0x8841128019003a 0x10662ac84188377 0x17ec577c6691b8d))) (q (q (w 0x35a611082250dde 0x6ea6c8cce707a1 0x38426b4c94d1ad2 0x37c611282210032) (w 0x60c27b85550b79 0x1674208845703ce 0x251c1048af51c1a 0x28bc2fe86690ada)) (q (w 0xa4c11282211b8e 0x64379887f14ca 0x3e145614947803a 0x251c57a8407079e) (w 0x371c446890d0cd2 0x35a44a18df10726 0x894110821f0376 0x4c4a68293051a))))) (q (q (q (q (w 0x161a0ddc01d0032 0x184c43442939076 0x6ec00c8013003a 0x161e49a88c90377) (w 0x87c36f864f0bd1 0x3fc3c3421f844a 0x12aa41dc30301ee 0x78a446c0f7091e)) (q (w 0x2c626f80b108ae 0x26d2486c44b07dd 0x183c42749358c4a 0xee43238a36928f) (w 0x33c6678888095eb 0x384a6b4c555096d 0x1a145ed4df18dd6 0x1bac14682250442))) (q (q (w 0x89621485be8443 0x4c00e8221128d 0x21a2110c93b0032 0x18ac434428d8c4a) (w 0x38362a285be9bef 0x189449d4e118b12 0x740098221136a 0x3f0c54342218032)) (q (w 0x1bb427784dc9277 0x391643489351c27 0x2cb6278813f1659 0x3912727c28d1369) (w 0x391611083b30762 0x227272ac6251fad 0x105426d8e550fae 0x13c41108409081e)))) (q (q (q (w 0x1bbc3cf89b489b7 0x136c271879f8dda 0x105469b84f11c8a 0xecc204840f0762) (w 0xcfc44e44db8442 0x1f7452d88671caa 0x138c0938a2f114a 0x15b469b84f10f3e)) (q (w 0x105426d88471c8a 0xecc204840f0762 0x13cc72744db8442 0xecc1d884e31c8b) (w 0x34dc48a879f0442 0x105426d8e7d03ee 0x13041108409081e 0x24567228d3689b7))) (q (q (w 0x29ba722c5290e31 0x2bd2727c30306e2 0x102448a4af58a72 0x24561108415081e) (w 0xe8417483410fd1 0xa3444e8a4f0fd6 0xecc1d884e3024e 0x103c2048d3709b6)) (q (w 0x15b448a8221082a 0x1e7c26e428d8f3e 0x8841d983b1122a 0xb44340428d851a) (w 0xe5a168c5ff0bf2 0x88441944db89d6 0x1a1437582d08f3f 0x88420783b1076a)))))) (q (q (q (q (q (w 0x2fba48ac79f128e 0x17a674385e90556 0x251e36d84f91b91 0x1e7e3cf89151269) (w 0x331248ac4f71ad1 0x1ad249ac5910412 0x3f459d4bef8b12 0x2cee54f8b0901d6)) (q (w 0x33165848a431e0d 0x31fe3708c7f0971 0x3226b4c3e31541 0x2a228c0d308a2) (w 0x339c7508dc98b26 0x5646488fc51aae 0xdc45a641598b9a 0x39861748bd09cab))) (q (q (w 0x15ce2b984630f95 0x1a0226dc49509b5 0x154c7a947cb850e 0x14342298ce69ccb) (w 0x1bbc24a893309c6 0x17e422c84dc9cd7 0x3bd46ab4e7d8dde 0x157c2a680149d6f)) (q (w 0x1bbc1f18bd49d73 0x3b062a88f3297ab 0x3bd6151829d1031 0x3c1e07080e70369) (w 0x350278cc3031271 0x2d8c0df4d418402 0x3dbc4894b63836e 0x190278ec6df0f7a)))) (q (q (q (w 0x190625684ab076e 0x16ea791c5890015 0x2b22795c4750e8e 0x164c6734ac98db2) (w 0x3cd62a684b89e5b 0x3c12698c7411a61 0x45448a4f378796 0x2dfc1628ec8922b)) (q (w 0x3f5279cc0a11702 0x111439d4f3f8dae 0x144532852b145e 0x14f43f5802b01e6) (w 0xe7c72a8b4f14de 0x1c041818a6d18a2 0x28cc1234f4386ee 0x3d1e0fa8e509467))) (q (q (w 0x138a68dcd1b0b5d 0x10442b44f498276 0x15d469f4f4d880e 0x11342148ef89a7f) (w 0x2b5c25c4f4f8a1a 0x3d5625185210a6e 0x294a345c3c50d15 0x3d5e2df85c508f6)) (q (w 0x23c40fc8a3b18a1 0x3be445789910a92 0x11ec23a84811ef2 0x7041048f570a42) (w 0x28ec5344f6589f6 0x3dbe30b89869ecf 0x15b452985591ecd 0x3d940378fb71322))))) (q (q (q (q (w 0x70427d8f570a42 0x2e5c65c406f8412 0x24446f789811802 0xd044ae825300de) (w 0x13ec19289870db2 0x53422584de80df 0x5362c6892b0b76 0x1bc529c6111319)) (q (w 0xc944c3834112ba 0x34c4529406f89f6 0x261c4ae806f1322 0x1b6427d83250682) (w 0x1bc3a38fcc80df 0x1fd475381be94a7 0x28bc03f88a50126 0x24cc083856d02be))) (q (q (w 0x17a45b1407f851a 0x44404bc0970792 0x3c8c77c855900fe 0xba42e689911262) (w 0x38ba03fc20f12ba 0x6fa65cc40b0ab2 0x342401e85e306ba 0x32e477c8baf0a92)) (q (w 0x4fc09d814b051a 0x30146ab83e300fe 0xd043758747131a 0x291c10786d90b9a) (w 0x1d0c27d8a53130e 0xa1c265407f80de 0x2a1c2f184550cca 0x3adc0338baf1a12)))) (q (q (q (w 0x25a146c0110b9a 0x25e2e6828d0ab2 0x10c43fb835d1e0d 0x39c5198ac90bc6) (w 0x52c033809710ce 0xd0437587471d6e 0x291c10786d90b9a 0x1bc3a18a53130e)) (q (w 0x17d41e7409780fe 0x52e6488d57150e 0x52c0af8115079d 0xd043758747175e) (w 0x291c10786d90b9a 0x1d0c27d8a53130e 0x52e04b807f00de 0x323c03482871be1))) (q (q (w 0x173436c8431150e 0x39c46dd428d880e 0x52c20382d1051a 0xd04375806f0e8e) (w 0x294c4c385cd0db2 0x2a140af407f80fe 0x83c04b807f0222 0x294c4c385cd148e)) (q (w 0x13ec36c806f0e86 0x1bc1a08c0e80df 0x1fe088815e80df 0x34a04bc2d70165) (w 0x4ec43340398072 0x19c433414b8282 0x34d436784991d6e 0x1b6c27c83410dd6))))))) (q (q (q (q (q (q (w 0x17342218eb6851b 0x260c0a5828d1b82 0xa361a086eb00de 0x30321aec62312f9) (w 0xd044ae83970796 0x7aa1cbc4f9051a 0x1b3c24a8eb71c1e 0x1bac0378983072e)) (q (w 0x7ae146800f0682 0xa3609884f90649 0xe5e37e84f30685 0x99c3788ac11199) (w 0x110e470897c8863 0x261c14687411831 0x25f44ae82490886 0x10c44c884c10342))) (q (q (w 0xa3623f8fe28343 0x24cc0a2814314fd 0x48e00781228887 0x25f42188f6f12b9) (w 0x17d41cd8c188beb 0x2b9c4c888cd09e6 0x25740d0898112fa 0x10c45fe41a18862)) (q (w 0x3ccc77c45f592fa 0x23860718c551ef2 0x28ce23a847b1df1 0x261441f8a650e71) (w 0x1c04297861b0b4e 0x2d8239cc46d0342 0x1ce44bf40ed81da 0x261623f8ef88e73)))) (q (q (q (w 0x2a942fd80691275 0x2eea49dc6eb0b9a 0x1a62fc85fb00d2 0x2d8436a851d0e21) (w 0x2a160b881b494a7 0x39ea552cd5b10fd 0x145c36a4ae794ca 0x39607080e509c2)) (q (w 0x144473580e90da9 0x125407284b90976 0x14462e686ef0dca 0x244a28bc6ef1ad1) (w 0x2eee6738b618ca2 0x219c28885171df2 0x25744c68e931ab2 0x2ed431586250b9a))) (q (q (w 0x30cc372893112fa 0x2ff427688cc97fb 0x3016008851097fb 0x137a04bc45d012d) (w 0x5c0088933121a 0x5e40b78568981b 0x20fa0bcc4d303c6 0x219a269ce491ab6)) (q (w 0x1dc063807102f2 0x2fe2148f4f017e 0x24c4279814b1819 0x31e038807710ce) (w 0x263c06384d31301 0x18ac4c18f4f0a42 0x1f405f895d1222 0x32a2063c99112fa))))) (q (q (q (q (w 0x112c5da8c330dde 0x25720bccc9b089e 0x30cc315864f1e3a 0x25f424184d3976a) (w 0x5e47bc8e850852 0x134e269897c82f3 0x28c4016805318d5 0x12ac2548053898e)) (q (w 0x210441f8a9f0e6e 0x303624585750b4e 0x41c077830f052d 0x24c41e788671e02) (w 0x1f1c1b18b04981f 0x25740058c0f0222 0x2f406080a10dde 0x2ed461980c70c56))) (q (q (w 0x1c044be84850906 0x144c0f281e305a6 0x30344c0813f1e9e 0x2f644888201030e) (w 0x260c290899108c2 0x10a42b284110a1e 0x5e42b388cd12fe 0x152451d8c4c817b)) (q (w 0x25f4312898d1466 0x3060bc89910a42 0x210c2d340bd817a 0x260c29084610aea) (w 0x2f45fe89810182 0x4fc5ec8910817b 0x15ec57e40c18016 0x5e603788cc818f)))) (q (q (q (w 0xb4e4c180bd131e 0x20fc5328e7b0341 0x1bb427980c0890b 0x6842d784851302) (w 0x4fc00540c1919a 0x2602005c6ed09e6 0x15344bf800b181a 0x7ec0fb88f11222)) (q (w 0x148423088cd0182 0x2f44c782d31e9e 0x2b040f582c28183 0x11e405f898d02be) (w 0x159408a84f91df2 0x168406085690402 0x684389842905a6 0xb4a05fc0bd131e))) (q (q (w 0x2b6405e898f090a 0xb4c290846103fa 0x2fc22089108587 0x233429082c3115e) (w 0x125426e40bf85a6 0x2fc4c086ed0587 0x15947a788cd09f2 0x68438982d30b42)) (q (w 0x3be422580bd131e 0xb0a05ec4290182 0x2fa205fc6ed09d6 0x304a060c4a90bb2) (w 0x1cec19a8bf70d66 0x165477c42c38e02 0xb43fd42d38b26 0x143e526873a890b)))))) (q (q (q (q (q (w 0x1a323e3c10b10cd 0x29c77c468d880e 0x29361dc8c409087 0x169a56cc07118ed) (w 0x26a2d3c57908c6 0xfa46bc4afd8562 0x303608c8caa97b3 0x672607c1191dc9)) (q (w 0x52403d803709b6 0x2d5443f41498296 0x6042868d9096ab 0x219c085894109b6) (w 0x30342718e0b00ba 0x263c36d86ed128a 0x524276849517fa 0x22bc23780c68293))) (q (q (w 0x3d3422b80c79512 0x7ac389814107de 0x12546f480bd0a42 0x260c0fb81a109da) (w 0x25f409f891100de 0x138e0a58119131e 0x166c2b4845b018d 0x25f427184dd0a1a)) (q (w 0x260c29080bd03ee 0x1bc6f487130302 0x263c0d086db0dda 0x52c08c84ed092a) (w 0x2f65fe813f1222 0x2bfa063c1151655 0x13820a5c8f115ae 0xa1425c44e38dde)))) (q (q (q (w 0x2e9c2518ad70296 0x25140378e0b1306 0x263c0d086db0dda 0x13b40a480bd17fa) (w 0x3841d8406f892a 0x2f605f8e69128a 0x3be205fc06f1199 0x153461441498aa2)) (q (w 0x48e00b81228297 0xa162c4858d1df1 0x25022b4c54d17b9 0x12542758de9017a) (w 0x5262a28148817b 0x26a2cdccdd0971 0x26e06680d1041a 0x83c00881111971))) (q (q (w 0x2cae2e68b6895ff 0x2da601e8433079d 0x25dc5eec34111cd 0x26e62ba89b897fb) (w 0x30361a782a719f9 0x1bea60cc24d1ebd 0x127c5c346fb83f6 0x30a63738dae970f)) (q (w 0x1bca425c79f1095 0x8844a94c4199e2 0x1d9624d876492a7 0x212a63bc5831635) (w 0x235a08ec10d023a 0x259a654c8d5010a 0x3ab2655c965010a 0x178265cc6e70486))))) (q (q (q (q (w 0x27b2678c6e519ce 0x2b2267ec9dd010a 0x17346738cf11cda 0x10dc2198dba9a63) (w 0x2a9e5d28aa6886f 0x2e7a5d2c6890e75 0xafc34384450a0e 0x1fd41ce873d0e76)) (q (w 0x338c43f8a651116 0x1c046bd84250e26 0x2204521837116b2 0x15142a88f028d0f) (w 0x244c6d187bc9ab3 0x88461d4d5b8c9e 0x30ee3728dd88443 0xe4674a839118e1))) (q (q (w 0xdd41ce829d0e2d 0x15142a8889c853b 0x2b360f88acc98e3 0x313e1bb8c4f0739) (w 0x79a5cdcb9b0671 0x87c4a94d6982e2 0x3636b800c843f 0x9a21cdc6d70735)) (q (w 0x164c00541bb8376 0x4ae106812a8017 0x373a134c4291705 0x1d0c3d84b838e86) (w 0x219637388648f63 0x3d225f7c49b17dd 0x13dc0634d79893a 0x52e24b814a818f)))) (q (q (q (w 0x2c9a0cccbf30331 0x1b7c59142218442 0x2c9e36c8c489647 0x3dda331c4770cc5) (w 0x47c79b4bf38d82 0x36461f18e7c9893 0x110a0a6c4f10299 0x18d43e244438dde)) (q (w 0x1bd637a86f68f8b 0xe1a37bc7451a79 0x17346f843878e46 0xf561ea85728e47) (w 0x37b21d4c3a91331 0x16441ac45738dbe 0x26667058ada86b3 0x20ea041c1ef0105))) (q (q (w 0xb2405941ef800a 0x2732164c0d30196 0x18dc7ec483b9c32 0x190c4d546378c72) (w 0xedc253871d198a 0x6fa253c3711486 0xaae4588b630556 0x1c763fb8e8716c5)) (q (w 0x12123fbca3d16c5 0x121625484ab19d2 0x26ae78882051189 0x3bba56dc6431225) (w 0x1ffc6944cc599fe 0xff4294863f13b2 0x22045218a9f0916 0xb1426543fd8de6))))))))) (q (q (q (q (q (q (q (q (w 0x2202162c6a30bf6 0x2a94379463f984a 0x1ffe1078205118a 0x27641fe85d91a51) (w 0x22045218a9f0a52 0x2a7c0604aa58de6 0x290c54f84851486 0x33a623a845e8183)) (q (w 0x6fc107893911cd 0x184c4804cff81e2 0x314c65a4d3d91ee 0x2fc444085db153e) (w 0x3854378815b0de6 0x2cf25f8c53b0bba 0x2cf6543801b00c6 0x3c9a629c0151095))) (q (q (w 0x176c373823f023a 0x1bc40ad83010606 0x974199811d9c2a 0x1f746978953049a) (w 0x1bc40ad86f31116 0x1ff440a43018bba 0x8fc7ad47fd943e 0x176c14386e7196a)) (q (w 0x15f43fe8303023a 0x254c00283011206 0x38542e685cf02b6 0x2fc469785dd0bda) (w 0x1c044408ee30de2 0x21fc39b8a650522 0x122c0428dfd0de6 0x32d411f8f5c823b)))) (q (q (q (w 0x1ff2180c5cd0dce 0xc042ed80050606 0x3c12f89030afa 0x1cdc5328291023a) (w 0x1bcc440887f1dc6 0x37f42e785ed0e02 0x128c0ad8e150bba 0x47624586f1010a)) (q (w 0x240c148857d0fc5 0x205439b8a650b96 0x220443f8ee30c6e 0x17b424587010de6) (w 0x252459445cb800a 0x141818eff199a 0x3a3c44587dd1102 0x122c379887f0e6e))) (q (q (w 0xbec2408c9c9293 0x1d44848b630132 0x239c07e85210412 0x2ca42548f0101e2) (w 0x101420d83b9079e 0x252440780b50e0e 0x21fc54f87371d1e 0x122c25186f31102)) (q (w 0x173c023800f023a 0x24a44e68a1d000a 0x17b42e5843f010a 0x3c180825f0b9e) (w 0x2cf204cc3030946 0x1a8c2ce865107ce 0x5c43348a331e2e 0x4f46a6873b02e6))))) (q (q (q (q (w 0x148447887ff119a 0x2ca425480f101f6 0x101418487631d36 0x160c2be89110ffa) (w 0x29944818e8f0ada 0x21fc54f8ee30e6e 0x25e438086f31102 0x2644c4899112fa)) (q (w 0x128c260825f0602 0x17b408e848b010a 0x173c023800f0032 0x3b14138890e8133) (w 0x1d640f6802b004e 0x204c15c82c10742 0x18d43e283910b3a 0x17b439d829d0cd2))) (q (q (w 0xc1c3808005008e 0x3b8c2b6857d0ffa 0x122c38089030522 0x1fd453980050bda) (w 0x1cdc4408a430f72 0x1f74666887f14ca 0x25da2e5c6f31116 0x172a3ffc9cd0c56)) (q (w 0x2143ff811d0d0a 0x243a2e5c0990b9e 0x9c0f682711796 0xe443ac83a10056) (w 0x15f431a83071026 0x1cec14e83330ada 0x1841308ddb145e 0x1a142e5824d00ca)))) (q (q (q (w 0x1fd402385ed023a 0x290c44587b90fba 0xa4438088811dc6 0x1bcc43f873714ca) (w 0x1ffc0028c830916 0x3a6a032c0850132 0x9c22e5c96312de 0xbc0148d1d065e)) (q (w 0x200c5d687e3022e 0xc242e5862b138a 0x12ac29487fd060e 0x17b400280651652) (w 0x222c3dc85cf008e 0x1c044408ee3153e 0x21fc39b8a650522 0x21404c87ff0de6))) (q (q (w 0xcec46d40298916 0x268c20289491866 0x11c2f6861f1402 0xa4438088811dc6) (w 0x299439b89030afa 0x32ec24586f310fe 0xa4019825f010a 0x26619d8c3280cb)) (q (w 0xc2601980471a0a 0x1f442e98ef30eb1 0x45c46983091652 0x27044018813080a) (w 0x15f403289c51326 0x1cdc53289030522 0x1bcc440887f1dc6 0xcc65d825f0e02)))))) (q (q (q (q (q (w 0x122c04280470052 0x37408b40298bda 0x19640988030eb2 0x20405d83990171) (w 0x44409581bf1166 0x12c4698d4110d2 0x19409a8117009e 0x174c5ae881506c6)) (q (w 0x17b459487d10bb2 0x2704521888b0eee 0x30429d88f70a42 0x1f7c40e8473134a) (w 0x3b8c4c98aa5138a 0xa4434287011102 0x1bcc43f873714ca 0x12e24580851976))) (q (q (w 0x1c4c986870201 0x27143e0877b0002 0x23dc102804b1326 0x160c4d280c10a76) (w 0x3b8c2f68cc50ada 0x1a1455287011102 0x21fc39b8a650522 0x122c0428cbb0de6)) (q (w 0x13e2d0811d0052 0x2066a0802310d1 0x341408b88d318d6 0x814025804f1006) (w 0x15b42c188f7134a 0x331420285210a76 0x27144c98aa50182 0x17b408e86850b42)))) (q (q (q (w 0x1c044408ee30052 0x21fc39b8a650522 0x122c0428cbb0de6 0x13e2908d408097) (w 0x26401940b98952 0x2fa45a9864a8133 0x3dc682852b10c2 0x15aa05dc70101fe)) (q (w 0x2fa458287510546 0x1c0429d80fb01ea 0x3d637988811486 0x47434280bb0131) (w 0x1c044408ee31486 0x21fc39b8a650522 0x122c0428cbb0de6 0x187c46d89a31402))) (q (q (w 0x37474d40998096 0xfc429481170ffa 0x2a7c2458b290956 0x1cf206ec61f1dc6) (w 0x37207dc4050afa 0x187c50089a30132 0x122c39b82910096 0x1bcc440887f14ca)) (q (w 0x17b40428cbb0e02 0x21fc39b804b1e1e 0x3c3a025c48b0de6 0x1bcc43f87370916) (w 0x1ac405a81008133 0x1ff43c0853b1652 0x3b8c07d84850ff6 0x27141fe87010522))))) (q (q (q (q (w 0x290c39b8a650132 0x1bcc440887f153e 0x17b408e86850916 0x1c004804b0b9e) (w 0xe9c06e40078002 0xa4438088811652 0x1bcc43f8a650e6e 0x2e443340098916)) (q (w 0x28bc011802d0ada 0x23c44888ccd0202 0x3ec07a80bb0f02 0x1419d86370012) (w 0x290c54f888b0fba 0x21fc53287370522 0x22043808ee30916 0x17b43428c830de6))) (q (q (w 0x8c18040998b9e 0x1a1c66688cd0ec6 0x128c04c88df01f6 0x222c3ee80050bda) (w 0x21fc53287370522 0x22043808ee30916 0x13c3f440998de6 0x4042e580230952)) (q (w 0x33342b6857d11de 0x28bc07a80bb0f02 0x25bc487800901f6 0x1a1464180991196) (w 0x1f7400285cf0bda 0x18ac5218a9f1116 0x21fc53287370522 0x22043808ee30916)))) (q (q (q (w 0x12c00380290de6 0x20448b4009823a 0x15b42c1806511ee 0x3bbc3fe85210a76) (w 0x1c041488ee30182 0x244e283fd11a6 0x220443f873714ca 0x122c00380050de6)) (q (w 0xa42f6811d0d0a 0x3ea003c04b0b9e 0x5c479740099baa 0xae467f81b916d2) (w 0x328412c8363062e 0x222c3ee85cf1782 0xc0c53989290412 0x2a7c254852101e2))) (q (q (w 0x1eb407e89091102 0x2ca407b80ff0eaa 0x18ac4a480090772 0x3a3c50e8a651e1e) (w 0x122c379887f0e6e 0xcec4c889cd0bda 0x474025895b0ffe 0x21400389b70946)) (q (w 0x1e042800711ce 0x3c3c4a482371769 0x3b8c4d380091a96 0xa4450587011102) (w 0x1bcc43f873714ca 0x1c042883b0916 0x3a3418e40098c26 0x1dbc3ee83031dfe))))))) (q (q (q (q (q (q (w 0x1cdc53282911116 0xa624586f310fe 0x234c014833b1769 0x264c1fe80c1080a) (w 0x29941488009138a 0x220443f8ee30e6e 0x307441d87010de6 0x47434280071a96)) (q (w 0x2e22003c0850916 0x1dbc1bc8b5d0542 0x264408a431116 0xe7a014c57b0a31) (w 0x2144e9404b9a5a 0x343a032c9e3009f 0x1fd42978701053a 0x20644f8a43114a))) (q (q (w 0x26fa04cc4691dbd 0x15246f240b98c2e 0x3063a284488177 0x24ac2de84750e91) (w 0x299466186a281bb 0xe7c5df87eb0c86 0x43c3ab40f58e02 0x8fc3cb82c481f7)) (q (w 0x36dc2e686ef048a 0x3942080c6e71226 0x894623410f83f2 0x11f477e41178b1e) (w 0x316c32685c5023b 0xd0a11bc21109de 0x279404289d5022a 0x8de2ad8743046e)))) (q (q (q (w 0xa8e042805513a9 0x156c2e28c5b0cc5 0x3d142ee43018422 0x2842184c55b0422) (w 0x316c197c7430bba 0x2144f2855b1e8a 0x11dc08e43998422 0x47419785c4823b)) (q (w 0x8442ad8f450732 0xe6627888dc865f 0xcbe04289e5065e 0xc043a183091421) (w 0xc0619789d509d2 0x1504039825b04f9 0x1cb41c182370bbe 0x234420a87b10062))) (q (q (w 0x47404a811f0e16 0x306c7a280fb18fe 0x28443a184f50b8a 0x1b8418089e500aa) (w 0x2534108832f13aa 0x3c420040318ab6 0x2484257836303ea 0x1c2c2c585150e62)) (q (w 0x24ac2df8efd0ada 0x3401888bb0ab6 0x1d0c60d898709ea 0x2144ea82a31422) (w 0x6b43d8411d93ca 0x1d0c4a8811d1706 0x27541518a1109ea 0x2a5208ec9e5010a))))) (q (q (q (q (w 0x17140d687b70d82 0x13d42ad8743023a 0x2144ea82a31422 0x27545088b8313ca) (w 0x4764f280850546 0x146a11bc20f11b9 0xe24507898705d6 0x15b430c847b06c6)) (q (w 0x171449585bf1dfa 0x22ec2ad80f1046e 0x13bc3a180e30062 0x39c4cd425b823a) (w 0x163c2da8a4b036e 0xfbc70940e789de 0x1cb436580e707f6 0x1b5c2ad842b085a))) (q (q (w 0x101c277874301c6 0x156c4a788dc81cf 0x53446e43018e86 0x156c18080e71dfa) (w 0x474277874301c6 0x196c12a40e784b6 0x28442ad8733161e 0xfec0bf425b81ce)) (q (w 0x5fe36586c1080e 0xd8c180c1f51531 0x15b42c7892104b6 0xc445d86ff02fe) (w 0x1dc41984031823a 0x253412d838304aa 0xc40738a1102d2 0x3bf411b892a8063)))) (q (q (q (w 0x4742ad80e30062 0x28443a285dc8063 0x4741cc803101ce 0x2600486f28063) (w 0x39e4bb805512c9 0x383208ec2010781 0x73434e41698b16 0xc943148c2c82ff)) (q (w 0x2ff42d086231412 0x2ff430b8a1309f6 0x1c444aa41cd91ce 0x7360e689cc846f) (w 0x9560b985490a3d 0x289212dc7f513ed 0x3b2a184c1cd000e 0x30dc43f8a130be2))) (q (q (w 0x28942ba86f3074a 0x2732197c30913fa 0x29c431643318c2e 0x3abc28088711cea) (w 0x216c51f873714ca 0x2f4c438438390da 0x9c43ed862d07ea 0x34741278501037a)) (q (w 0xc6c1b2836d1e16 0x3dc07f875f10b6 0x34141c187c90f6a 0x15d4245830317da) (w 0x93c13683aa849f 0x2fb468283830fd6 0x28742ba848b0606 0x1bc418489fd136e)))))) (q (q (q (q (q (w 0x3aba127c991065e 0x9b618186170786 0x350c56481110555 0x12ac2568521076e) (w 0x9b4509834b0b9a 0x239c09689090402 0x24a41278e3b1aba 0x2644181843f17da)) (q (w 0xcbc24589b7143a 0xc244fe857512ee 0x239a127cb571412 0x224c127832f067e) (w 0x19c5c0424f92ee 0x115405682d5150e 0x2a1c6ab406797c6 0x2da411d8b62815b))) (q (q (w 0x1b6438e8dbb0bc6 0x2f74127426d8b9a 0xcec3ff424f865e 0x50409d884684e3) (w 0xcfc1388a248613 0x125c2a28e2084e3 0x12342478e9a865f 0x38da1a5c4b10956)) (q (w 0x123424784050f16 0x2fc4bf43838d66 0x19a455f43998a5e 0xeae1e384b6874f) (w 0x37ba1dcc2f90be5 0x1af40bf43c18db2 0xf0e29d8c4e82ff 0x2f221f8c53b18a1)))) (q (q (q (w 0x6821fac1f70af6 0xe660bc89830732 0x25721fec12f0ebd 0x59a1aec43106ba) (w 0x12ac42e80d90f1a 0x345c1c1864b0a16 0x38d438a85a70836 0x290c42282d319de)) (q (w 0x228c48887dd153e 0x28bc1fa88a5113e 0x26244be87390df6 0x13040bc898312f2) (w 0x25fc380856d0732 0x3661ae81a1017e 0x37020b3c25b1149 0x299430b8987074e))) (q (q (w 0x25741cc84a9103e 0x5e44c1897d0862 0x138424485f50342 0x1bc4bf80d90dda) (w 0x16bc12d884880df 0x57c45781ed08de 0xd401f800f1d8e 0x1bc1db85e7010e)) (q (w 0x1b3c37e8a470bea 0x24c427084df0d7a 0xe6437681a10e26 0x25f406c843112ba) (w 0x1be46681791306 0x21e20384110ac9 0x244406cc70107e9 0x684466806f027e))))) (q (q (q (q (w 0x1be0bc89830732 0x1fac3f988451371 0xddc29b8aaa84b7 0x32446ab42d383f6) (w 0x1d34192435d9d42 0x14bc24584a88707 0x59e0b38e7a8733 0x261c45581eb02bd)) (q (w 0x23b40b3897f15ae 0x5e44c18eab1f82 0x2b0403789810342 0x7ae4be86f1119a) (w 0x34d425d81591b81 0x1dc03888670932 0x244445786db0dd6 0x23b40b3897f130e))) (q (q (w 0x5e44c18eab1f82 0xd0403789810342 0x5540a786f11582 0x53e4be81eb119a) (w 0x7ec0378d3f1301 0x6840a7853706ee 0x25f2037c1791306 0x5e44c181a11d56)) (q (w 0x13cc4c084f912fe 0x217c040406f80de 0x1be03788cc8103 0x6720a7c6e51b6d) (w 0x1bc6be415980de 0x67636f8dac82f3 0x31d20d0c111083d 0x15d420141eb8d7e)))) (q (q (q (w 0x22bc17d86a0874f 0x260c0ac8e050e96 0x1c4c444884512fa 0x290c0378be90c86) (w 0x263c37986691102 0x3a7c1a4440580de 0x19bc69d86ef0b9a 0x10144c6899d186a)) (q (w 0x2c145f48dc70cd2 0x222c3ee89790e02 0x21142d388811486 0x2994597897d1112) (w 0x263c4c186f310fe 0x184c653434980de 0x25fc5fc84a9076e 0x1a144c8806f131e))) (q (q (w 0x184c20d8b9e880b 0x263c4bc898909a6 0xb04342897d00de 0x1acc35683330e76) (w 0x2a7c44587dd080a 0x222442285a71102 0x21fc5328b2f12fa 0x263c4c180bf0de6)) (q (w 0x176c1a4899100de 0x3dd21a4c06f131e 0x1bbc2e68b2b1216 0x30cc5da8a750dbe) (w 0x24c42ed86250c3e 0x26444be806f131e 0x10b623c8984880b 0x14bc298840511e1)))))))) (q (q (q (q (q (q (w 0x2fc4bf83490a42 0x26421a4c98302b2 0xd244c08c9b074e 0xd26037898f1306) (w 0x34c06880931085 0x10b410082fb00fa 0x10b60fd8c4a880b 0x24da218c2b51931)) (q (w 0x134c619847b0aae 0xd24037898f0e8a 0x11ce51d83f08893 0x25fc23984491321) (w 0x83c47881ed017e 0x28ec02544498692 0x326c09985831322 0x83c48884491302))) (q (q (w 0x263c1a481ed0412 0x1fbc4c7404b80de 0x57a224ca3b00de 0x3be40ee808f0f8e) (w 0x13dc0a4818b0b7a 0x52605380a10692 0x5244bf853b1609 0x1204610807d04c6)) (q (w 0x7c40fc8911115e 0xd243808a3b0892 0x526478806f131e 0x326c3a284f111c1) (w 0x62e1a4806f131e 0x694433807b02bd 0x4fc20280b102de 0xa142a48ef91072)))) (q (q (q (w 0x2ed20d2c3490ab2 0x1bc4c784df07c6 0x15642a48ef9050a 0x62c4c881490692) (w 0xb0416187c484c7 0x299452783390afe 0x21fc1b483750fba 0x371c582888b1102)) (q (w 0x244413181270de6 0x152477c8439034a 0xd244bc85210ab2 0x1c04037898f0d0a) (w 0x25fc0c589910292 0x184c3e240bf817e 0xa740fa8ac71a16 0x1fd438088811486))) (q (q (w 0x299451784451116 0x6966e386f310fe 0x244409f8ab104a9 0x28cc457849b034a) (w 0x29945f585bd0902 0x1a141a486f310fe 0x1bc4c7818b1322 0x26440a480bf12fa)) (q (w 0xac449740bf8316 0x28cc3fb84970ad2 0x28bc2b685bd0902 0x23b443f891114ca) (w 0x2b5c2aa89150de6 0x2fc4c0800712fe 0x61c037898f0692 0x12c0c589910292))))) (q (q (q (q (w 0x25fc00389808097 0x1bc4c784f709e2 0x12c0ac406f8692 0x2c8c575404b80de) (w 0x2fe51a873a80df 0x371a025c04b1199 0x1ec03f41499832 0x1fe09f8443068a)) (q (w 0x3afa025c04b02f1 0x1d14598415988ae 0x1bc436d859a82f3 0x2bd430983908317) (w 0x342c5658cf315e2 0x2a7c3ee8dc7038a 0x1c0444587f5053a 0x15fc2c288811486))) (q (q (w 0x1bcc43f8a65145e 0xb046098af0834b 0xcd419c86b3060e 0xa743ee8dc7034a) (w 0x290c380888b0fea 0x28bc2bf85851102 0x696379887f14ca 0x395c2d6829b045d)) (q (w 0x335467b8b2f1a02 0x1fd45328845073e 0x2b2c445887f1112 0xdbc5c241c583ee) (w 0x347a117c0fd0606 0x30a2131c5470aae 0x13a470842858b9a 0x1c2418387ba8537)))) (q (q (q (w 0xb0e3a28b368563 0xc1e0af807d0689 0x1eac3bf8ccd0205 0x13a081c02b046a) (w 0xe9c503404f80aa 0x9245b18a09067e 0x27c40648541054e 0x6dc0b88c8b03a6)) (q (w 0x3d644f1808b158a 0x252c0af8dd1027e 0xa9e10081150382 0xd2602783a71411) (w 0x281c27b89e313e2 0xa9e15384ed09f2 0xda60e0813d1eb1 0x5bc14b8f391035))) (q (q (w 0x80c4a58ad302e2 0x3ba1bac09106d2 0xa5c40d849706a2 0x29c05280a11a1a) (w 0xa5a1a8c94b03c2 0x294686814b06aa 0x2444a580a703ba 0x37fc6ee414b8126)) (q (w 0x101636d8df48723 0x122420286f3140d 0x11265928a630992 0x6cc22488a10721) (w 0x52c0f3856d024e 0x24404581af06a2 0xe4604981a70406 0x11262c585911a19)))))) (q (q (q (w 0x11ce0a281431035 0x11244f8839113c6 0x80c1a8814b03ce 0x6bc04580930122) (w 0x164c686414b834e 0x1c446d43518b2a 0x343422680d10723 0x101424b84990766)) (q (w 0xd444f18349140e 0x2944a5844913e2 0xda61b488da880b 0x294202848583c6) (w 0x52c606834f0726 0x252c0d781a70366 0x52e04580930406 0x1ac061c0c308bd))) (q (q (w 0x7a41f282cd05aa 0x206c0b981450036 0x22c1018c6f0372 0x24c1a880a50296) (w 0x6a423981e2834f 0x24c1018351034e 0x12120d3c0a50116 0x21ec06841af8352)) (q (w 0x22c1b4434f88ee 0xf9603882a68727 0x34202ec05d0185 0xb1c02e806b0896) (w 0xe4c0f482cd05aa 0x6e440d81730036 0x24c10181af18de 0x30e052814b0116)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(3,123703179010133),(4,68727597342765),(5,1121516718168203417),(6,139104664338552),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,1139537711398125655),(20,495449290693672991),(24,1139537164662710374),(25,15302197369),(28,62870636594532526574338181),(37,1474612),(38,10551960966121102983175),(39,1139536058171293783),(41,6936816843473529828925462234234901),(42,139102516093015),(46,589326561720434769307691458695),(47,122607224676495),(50,1139536064413335652),(51,40878629240496202076125575974898368671),(52,1108016365720846513),(54,3456759802112935745219127364654724322785640452),(55,633901773564576426994425036968),(60,5131994374424140835061297017135237),(63,337598493947179032295544188220190682751129),(64,1000371311002005839429715533900),(65,386578382959305066761281567924922548912145),(66,16979255381),(67,1135030266232471759),(68,14906410425567597207584),(74,633901773527669425848832401617),(75,131402243891334),(76,12986944723789791436832),(77,4219246330294658315468693994274948),(78,1139528917520195737),(79,1855516035382657060),(86,74357461319992925412982918),(88,4503229787093308596941964618891398),(90,1878068121400131637),(92,123152215310377),(93,77379554490088964775714969),(94,9187478468785342161058),(95,14094843756666717642820),(96,9335137998564702724284),(97,37887501102217466155544516595922608228),(98,1040433780048076967),(99,8301994186211859808392),(108,68725987049503),(110,623996741502682518805341135008),(111,11363757328498919055401),(113,9445872500154771898583),(114,4990076945549871644891738849583251),(115,6198664521646495924264),(117,1387155418031472669),(118,74357940935338842264133787),(122,8892267489015909285920),(125,9003002018649833971859),(128,596759038729724023150615363765),(129,6287794591437110735281571798155285),(130,1139543212245663940),(132,968373436022988947),(135,175924612145169),(139,77379554463065167250063519),(142,67103463518287554891948182),(145,810733705035423879),(146,954862087519248519),(148,9482761497892474789984),(149,8117414155484079988869),(152,1139537711398584407),(163,1080981566433968201),(164,9076838540032225517607),(165,564565040187613302881910890596),(166,9445746396616157946009),(167,1062976521022120100),(172,15436669071),(173,16644964520),(177,1040457422433755271),(178,1121523316177813670),(179,563003285574066193),(180,77379554476576516424859807),(187,9224371956933029240979),(188,9335137999664482885840),(189,16040583354),(190,16107503768),(191,74357977846845786507894990),(192,9002984002601856114836),(194,8191151593832687255694),(196,563012079855247380),(197,9187469457737460645974),(198,4612109407375734775881),(200,62128917282833),(202,175928101806101),(203,9335137994716412084412),(204,68727060881461),(205,136355549855864),(206,9335178527112722612397),(207,68725986730022),(208,65287897924442826694860933),(210,37783396452451294065999903),(211,37887359125350240593851548965163606116),(213,1135028614817218715),(221,1335449),(222,56631157473327),(225,1022575346901097381969671741463),(226,113945723088179530551541791),(227,116555816689748),(230,138555177050236),(231,117655865270358),(232,136354877866025),(234,72845344589573134576918664),(245,74054454800065657444663443),(247,93694924242949546480672774),(249,29319845718422569682706454),(261,46732801187862),(265,117655865049129),(266,117659019452502),(267,8120606758),(268,116561924366501),(269,1139543211977056432),(270,29058572326),(271,139103590449315),(272,77380587638373577205080233),(273,12081062043),(274,77379554490087315038904480),(276,252559716987521837669197955076),(277,9482761497892609032345),(279,382835108606115869),(281,8782545832500836828512826727710760),(282,10773348923201055662084),(283,623997043955529875444626571442),(291,810742502202318980),(292,1139536064345866327),(293,1026919682631049348),(295,138546787311701),(298,75566165760667020611018909),(300,10847144907794660253702),(301,1445708812538994720),(305,9335065932723589333078),(306,126455515504774),(308,9445872493557030953108),(310,2810232856133837447752066481458037828005109908),(312,138550613057660),(315,26390829465622),(316,1842030525804879918),(322,1085494519158710445),(325,1860043277261791305),(326,9445872508949925068945),(328,14094852772111974023247),(329,2150173131189928875084353894891550),(330,3726512548007385628713),(331,102266259734690),(333,9445746396066402181280),(334,1711543788650840109),(337,1139537157682937943),(338,73753182891143742128267432),(339,4624934147631033090224635966980196),(341,623988277361495025147052269716),(344,229252201406490),(345,9335034403677772824780),(353,76473450434700799750308045),(354,609139345890752032264712487080),(356,515045321926098099812703469702),(360,9076879075184429613254),(361,563003285104361501),(364,71939609662750368669941926),(374,277330607474187983474303238160),(377,436878304268812317),(384,549490835612491793),(387,614083548121356332923924676753),(388,9298127371192272715900),(392,102266662445202),(394,92368641335345),(396,1387141674136010772),(401,92369178107977),(402,1153058409308528856),(403,23689920544),(407,1013430326977274009),(408,138546787442729),(411,11275534437),(419,436896998315393055),(420,1026887242205634647),(421,841831266642862133021270769670),(422,13429734148748914237484),(423,4564054720894298257203219592708231),(424,8412719718539650654308),(428,4888617850065619619588397310550152),(430,74357461319992925412982921),(431,85771571437601),(432,1022421581635739802),(436,1026908136349401188),(442,20828896306740880488709463742997701469405721952356),(445,1711436584387518493),(446,9335025395928627650713),(449,76171514195261264894886104),(450,851279847053607069),(451,77682818994189793674821800),(454,74357756490422700509298821),(455,6936696433977169444957),(456,1026900438828507236),(458,1564830),(459,77380440041904637719511208),(460,12544348973408069525572),(461,1139547611097522392),(466,127001713975383),(467,68727597703255),(468,119998505593084561550655492),(469,8117540287063461625989),(470,216060880781411),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(476,1085469776657268881),(478,5030572420165411300775202015723640),(479,9335174032860555124952),(480,1121528813736173783),(481,68725181382685),(486,125358554316997),(487,116561924366468),(488,125358017388676),(490,3579060206902842753046),(492,633901773896676373164203933905),(495,10201538663),(496,12027736550504854511622),(498,4624934147631033090224635966972004),(501,126458200178887),(502,9003042556543501901988),(503,126457663250566),(504,562996686692286493),(505,3099219652963989602310),(506,67076719607839),(508,8818331890087829471368),(509,1130525566757953671),(510,14942159954324117143556),(511,1153060607593439420),(512,423371353878691860),(513,8389599326),(516,923326993851793540),(518,2211017883516157902312198535028742),(519,932334193106534532),(521,2515281263158786803703400460992540),(522,986377388634980484),(523,4612149935922680864816),(524,1013431426018992285),(527,65287897906426778783719557),(528,136347495833701),(529,1585320401457250321),(534,175930249846813),(536,130302598029444),(539,1121523316177870989),(541,1117018059967111209),(542,227055661408287),(543,47834460495903),(544,53332488675359),(545,69823657410009289765150852),(548,8412728730136951906404),(552,7637744768020833730696),(562,3099179117818564100100),(568,1080949679388434460),(578,564567759200796277872931143780),(584,1787976885251268612),(585,15436284025),(592,981902380739747986),(595,126038965866607537734197269),(603,990910679573102740),(607,9261364524272049627284),(613,9076870067985174610088),(614,3099179116718851170310),(615,1035947775090065607),(616,1153058410315030681),(618,436900847075950624),(619,68010194893611054185111712),(620,14966907031),(621,1121514519011033236),(623,999917878962077846),(625,8523395679932775022742),(626,23690330206),(638,210023567122598),(639,16107503737),(647,210027525554198),(648,4685803661178187157829537433280644),(651,1085494519158989007),(652,495449291633590304),(653,423371353878822932),(661,2535563671855190644012429787316228),(671,2150173130585465956269840052797468),(672,837766848812695697),(673,53330340913183),(691,1135030266232471708),(692,66196547657539709675143308),(697,77380587633869977577865397),(707,163),(716,123160269340830),(717,73752592523266991143714902),(718,130857387475110),(719,7181320242),(723,1585320401323024457),(725,3579091739247529689110),(728,9187469458837173674137),(729,1080956276458463272),(750,16108011641),(754,129757741613220),(756,4949474988141426546028659145416852),(757,126451421085737),(763,990910129817165977),(766,207273444778071),(768,123314344747336099095494722),(770,1026913081601351720),(784,15436906617),(792,1139509671972618327),(797,1950091627557437481),(798,563016480049553468),(799,13909408032113662918716),(800,56498437436918622877469716436381769748),(804,419248647526212502388084480795719975976966),(805,13429734148748914294828),(811,77380587593335930254500013),(816,29319919527919614859722784),(818,1135039063399170220),(819,9002984003701568995476),(827,13503521126143398363182),(832,131957436039342),(833,131407076245678),(835,1697925785841057845),(837,8449622214436684669076),(838,123160269267102),(846,1103503968993730758),(853,122105677222671446645841952),(858,9076798002144061571207),(865,76473745681695617137934504),(870,8486204891529061244949),(890,9335174033409237024981),(891,626470506366910834173971660960),(892,1116979577060253781),(893,563017030140936221),(909,1711436585126035516),(910,623994324093756118122775158932),(911,562996686222671901),(912,1026906484531077148),(913,9187559539626887987366),(915,604186376475573839181181763732),(919,64381867651527906635710611),(923,3383639),(937,8302025743848535490655),(938,1769950938648330244),(940,1787965337157812228),(941,4612100396326377136148),(942,1751958533056086060),(943,1823994134176776196),(944,3318039),(946,76473634987712128990503090),(947,9298167940976408625307),(948,15385147558008749203476),(949,1121526064957112516),(950,210014908899359),(951,3547445),(953,32988905996308),(954,66524010504221),(956,15237560077027937501210),(958,11879260192),(962,9445818463005818429472),(963,767548818697252899169624965124),(964,3514653),(967,214020291254243630300573368649344037237683911177322500),(969,3350811),(970,240186060246653767126660317196),(971,116562259910788),(972,139104663568468),(973,9335178535360133562461),(974,3383583),(975,80273342496881),(976,609134207144267341509550129302),(977,3547423),(980,3252517),(983,1099004218328096973),(985,3350823),(987,9335178538108174434461),(990,1139543212379906212),(991,1783483730447679532),(992,14352044320389790793794),(993,609136323133350497794323972231),(994,33854018585804027250196524),(997,131957436039341),(998,846779399838072838405339791364),(1001,117654522871849),(1003,1139547611433017560),(1004,77380144799411771630887057),(1006,3547447),(1007,14499618272979467206722),(1008,14794766178158820032578),(1009,14942340130748496445506),(1010,218259904036963),(1011,108313439338637),(1012,756685010740740136),(1015,8120664096),(1018,3547457),(1019,5111711973283744732749792606847120),(1020,9445872510600199495868),(1026,16108011561),(1029,3449161),(1030,3514697),(1032,3252585),(1033,14610298737421724516418),(1035,1945622115810689074),(1036,66524480405536),(1037,1026900988382969956),(1040,9445872508951535780027),(1041,563000536660877332),(1042,1711436586065559605),(1044,9335047913926496157736),(1046,4169428083101051199520),(1047,4501501001627026997318),(1049,729663412976517192),(1050,119688268305299409180672066),(1051,1139529467276009619),(1052,8191327264457945718919),(1053,138553901154425),(1054,954843394345042004),(1058,3514721),(1059,1134987379439861884),(1061,131951194325124),(1062,963850593599782998),(1063,1035908187637710950),(1064,83572682702980),(1065,15302066297),(1067,1008886589873487968),(1074,8707894651364685815941),(1076,80273342496840),(1079,3481969),(1082,1860053722890649650),(1083,9445872508950864920789),(1084,67076719509535),(1086,63144577348983256523580516646682796082),(1089,1697925787183579189),(1090,8302007728900203028615),(1091,175925417467933),(1094,1531274456545533971),(1095,138548934582325),(1098,15301812265),(1099,3121273),(1101,3137845),(1102,1117012568181407864),(1108,1139547611433017559),(1109,725163654659670032),(1112,98967322140813),(1118,131951059410985),(1123,1139534415213011092),(1127,175930249486368),(1141,62870599741582824055120008),(1142,712735),(1145,981901280825409620),(1146,68725315641375),(1158,126457864577158),(1161,1099008066954502340),(1162,1013427027301343385),(1169,25994340227052891329839108),(1173,9445746396616225054880),(1177,69823657410009289765077124),(1178,8301967165713808564359),(1180,563016477431971876),(1181,5192913424614001442187910292619424),(1182,69219305180665321144688788),(1184,1121517267924459668),(1186,1121518367436087446),(1187,5111783781967674704429161278636185),(1191,77380439947315850935247001),(1192,9445872495206566863053),(1193,1966243),(1194,9224493560170953719986),(1196,1153060608063275196),(1200,9076838540037863366854),(1208,208915598770235),(1213,7859069664260307075112),(1221,208915598762037),(1226,66498483964537087903039633),(1228,4990042280206309504203040901742740),(1229,9187514495383337353363),(1232,8449626720235536687237),(1236,15301812337),(1237,68008718906352535110664213),(1238,12987016787982040137801),(1239,74959046177398833338679416),(1240,125358553636948),(1242,1116972980930379896),(1251,1387164214124453908),(1260,1711436585126027349),(1268,1720502064537452638),(1275,175928370339857),(1281,12987016787981905879113),(1286,626466879220458553219195666579),(1291,1860096054021251154),(1293,594274089346039146732810502280),(1299,175925887229981),(1300,1035920280855846952),(1301,626473226892776360600414953525),(1302,563017029335293981),(1303,25636610142),(1304,1540282755446382614),(1307,114860497212369227316109380),(1308,25636356179),(1310,108313439240333),(1311,3383607),(1312,210015110307871),(1313,3416445),(1314,37783433305411993916112928),(1316,77380144799411771899838671),(1317,544759509646406076895413289100),(1318,12544222866021097775177),(1320,6198795139783477764136),(1321,76171403532808471092543643),(1322,73752924623188422783451269),(1323,175928370397215),(1324,77380587570808037050065044),(1325,20804182038),(1326,170430141210655),(1327,105015374364819),(1328,136347495751721),(1329,3449175),(1330,3383679),(1331,3137917),(1332,68725785722940),(1333,20771337584984557126104729577002016799),(1334,32988704587808),(1335,32988704538646),(1337,5839167519),(1339,8744711522236567945300),(1340,9335174030110769184956),(1341,73753330465096334757732558),(1342,119305065463880),(1343,609133602681357510002217107588),(1344,9445872513900143747292),(1345,72846082459336082153635976),(1346,56826413324834500674486412),(1347,117661570228358),(1348,7674552683927042113669),(1349,8006643616846426308648),(1350,8449599696438547349637),(1351,53332421550112),(1352,131957436039345),(1353,1139547611097399511),(1354,1153058410315129045),(1355,85772108308513),(1356,67076518019104),(1357,9335137992516583030937),(1358,977365238222078024),(1359,3416405),(1360,9076883578784258318534),(1361,5192923329041194566386265514852509),(1363,549490837424873542),(1364,9445746394416664543327),(1366,1445708813008764960),(1367,2629941),(1369,4612235505416387600413),(1370,102770058275970783923052564),(1371,237502900961340),(1372,131956428505129),(1373,12986944728738130296861),(1374,544758907138954726934582444164),(1375,25636610158),(1376,84120693014568),(1377,15302156409),(1378,66498779238544706290983045),(1380,1121523316177797284),(1382,562997785398599709),(1383,67077591662624),(1384,2629943),(1385,57429843203460139597349006),(1386,702645662562713628),(1388,62870046294220767264604295),(1389,1099005318040944749),(1390,66524010545172),(1391,67101249760377172994998414),(1392,9150598493085333971064),(1393,169328347742228),(1394,6198795141428650868776),(1395,227057540538455),(1396,9150274193224595308596),(1397,9445872508951536042172),(1398,633901773896568258178059108436),(1399,16040042617),(1400,262470492037476332793191841836),(1401,391842306787106845),(1403,9076770979996205637767),(1404,75566055071195379099197599),(1405,436900846270545952),(1406,918838238302544004),(1407,8301958157964865118341),(1408,210014305050718),(1409,9335025395928627650708),(1410,563017031751532604),(1411,6198831172421740118044),(1412,3416373),(1413,1139534415481462938),(1414,9445872508950931939516),(1415,9445872508949925167261),(1416,9445872513900143747260),(1417,562996688168853533),(1418,1026913080930017320),(1419,977365239832690760),(1420,1139534415213011077),(1421,60479448154144),(1422,3514709),(1423,1134990675491397717),(1424,76473782561672966145056988),(1426,3449209),(1427,77380587629366377950445736),(1429,1139537714687090857),(1430,1013428126947205273),(1433,25636356147),(1434,9335052421375286984858),(1436,626466879220458553219195666564),(1437,1878047778421514269),(1438,4503224832614691854913720053637270),(1439,563000534983131174),(1440,563012082606768176),(1441,9335137994716412027049),(1442,113260906135695),(1443,3121461),(1444,1391681012522254396),(1445,27917778976),(1446,270245118056103968),(1447,270245118056071188),(1448,32988905865236),(1450,207266331238431),(1451,138549740404837),(1452,208915598639164),(1453,72845455265533977341075592),(1454,208915598770236),(1455,53329870970909),(1456,9003096602489420095684),(1457,623988277361513036796581281932),(1458,563017030879133756),(1459,176480005660703),(1460,14228693133),(1461,136903425425460),(1462,20737048614),(1463,270245118056120356),(1464,27649343520),(1465,37783433305411991298629661),(1466,9003074081738141663332),(1467,32988905914400),(1468,67101286662874168734933134),(1469,3121473),(1470,68727664812061),(1471,37222724788103240020365959704943403144),(1473,1139547610023633044),(1475,74357940935341589365407891),(1476,169328817643556),(1477,37783433282875301464260644),(1478,73753182891140445808132244),(1479,9445818463005819134127),(1480,68725986730015),(1481,67102393444997844392067102),(1482,169328817643540),(1483,3137847),(1484,140754200223957),(1485,391858252255903766),(1486,86871619936289),(1487,2271904730338006202848682145497134),(1488,5192910949640395834672099385139320),(1489,463924093772152873),(1490,210014909112369),(1491,8389402653),(1492,67076517937190),(1493,1035944468165500969),(1495,76171329727819428086251716),(1496,1139514621721690274),(1497,29058531360),(1499,47833453862943),(1500,1139531116677685405),(1501,604187585475324561788092661965),(1502,1139536614974398628),(1503,563017030878855200),(1504,20804182054),(1505,125354527039561),(1506,1139514621251829917),(1507,60479649480735),(1508,549492487162134560),(1509,8191138083033805144206),(1510,74962293160180313788874872),(1511,95668787273862),(1512,175930249486384),(1514,8523409190731657134287),(1515,9076811514592278274246),(1516,8523368657784918950023),(1517,9076879075184429351078),(1519,25637642334),(1520,563012082740985897),(1522,16644964504),(1523,562997787882020937),(1524,208915598770268),(1527,9076811514592278274183),(1529,76473819441644812828483746),(1530,116555011227689),(1531,33551491928950896100589612),(1533,4949474988139360190908788021829652),(1534,138555176222760),(1535,131956696973353),(1536,210015110225951),(1537,131397948145696),(1538,571997517233665424539738456211),(1539,117658348167263),(1540,74357940935341591244529842),(1541,66499000599473590939918484),(1542,105016045478050),(1543,8117540287059971874949),(1544,77380144799411771631329440),(1546,1531305793096949828),(1547,1860055372158091323),(1549,1153060607123431581),(1551,7932901679850289528979),(1553,27917778992),(1554,15385147558010427047996),(1555,2150145887743282344719585862893574),(1556,1085493419445756077),(1557,963862685744357416),(1559,131956697530480),(1560,15384967400829044949012),(1564,79172421296209),(1565,75566940564456010818404530),(1566,1139536614974136484),(1567,136347495833641),(1568,68727597793372),(1569,8855193846989065691166),(1570,463918595878305799),(1571,77379554463065167451390111),(1572,69218862224589580804358277),(1573,175930249314333),(1574,68727597662268),(1575,68725651144733),(1576,68725651243040),(1577,8855419053362740609158),(1578,77380144799408473029337248),(1579,117655328178217),(1580,131955758006358),(1581,77379554476576516559077533),(1582,14020088513050473963580),(1583,8523395679381877997718),(1584,136355548954665),(1585,76473745654667421699965096),(1586,9002984002601855197205),(1587,75564874335441879278280861),(1588,1031448573777313925),(1590,9076870067985174937806),(1591,66498779238544706425299091),(1592,9150598491986426708088),(1593,125354794885148),(1594,63475173286816934754680979),(1595,495443790988050463),(1596,68725181243421),(1597,4868332964280174423327107244474504),(1598,123153423327328),(1600,62870046267194771252543621),(1602,9076811516241478590614),(1603,9335174030111373131952),(1604,594278926303732231058777817224),(1606,15436029993),(1607,73753182891143742128226472),(1608,1108012517093875847),(1609,1139533859148005463),(1610,968391031027835033),(1611,238718270189051924),(1614,62870636594538024132477063),(1615,9335151509363249086587),(1617,1080961229026295973),(1618,626464157218677831915835392145),(1620,139102583947416),(1621,1139528367697362984),(1622,562997787881807901),(1623,138548934672445),(1624,16107118633),(1625,9261364533069014925476),(1627,9187577559523090243800),(1628,9335083949869669720237),(1629,138553766936697),(1630,116556353404969),(1631,77380587539282836839481501),(1632,9445872506201682968733),(1635,7047444454062500708488),(1636,15384967400829514850324),(1637,968373436358566035),(1638,20804460563),(1639,67405252188283597323616392),(1640,3579091739247865233428),(1641,125358687854678),(1642,210014103674911),(1643,9335169515514951745656),(1644,9150589481488032718968),(1645,210027525054511),(1646,119311306784854),(1647,1153058410180960472),(1648,23690199062),(1649,208924121587772),(1650,1711436585461653564),(1651,1031444175731146949),(1652,72846562295392469364818062),(1653,72844237712862870622011528),(1654,7969961827575153287318),(1656,8707894651365021622478),(1658,86871083065377),(1660,626471413061253001856599474333),(1661,14020966716625668907040),(1662,1139547059529613432),(1665,9003002018100078477460),(1667,51681073348640),(1668,108312969494662),(1669,175930249535520),(1670,1026940575633997924),(1672,15385147560759206117436),(1673,25636487227),(1674,72845418376549429549342860),(1675,2271899778577775274351287710793772),(1676,9445872508951536099516),(1677,436899746758918176),(1679,981902380337037398),(1680,136347495735337),(1681,136354743648297),(1682,25703186464),(1683,512560070679870683213390626860),(1684,1531274456948449348),(1685,9335151509363249086651),(1687,131951865307164),(1688,41376907172466382389112919395623305348),(1689,1031441426817859781),(1690,73752887684684622807072900),(1691,119860593524888),(1692,1139547611097391317),(1694,126454307168284),(1695,4612122918174616682528),(1696,8191345248066774179987),(1698,604183655986736918782690312340),(1699,14942340134597927993410),(1700,1139543212245663908),(1701,15436415097),(1703,16107995177),(1704,1585335794821480477),(1705,6641530511650326749316),(1706,32988905996310),(1707,9076838540037124849798),(1708,8302030245798761267240),(1709,76473561187227784720392404),(1711,8412372896833289904169),(1712,968389929234120836),(1713,66498484090639526938181777),(1714,72845455265533977341075596),(1715,1080981565091790889),(1716,67102393593621030745907342),(1717,626473226745166383067178696836),(1718,1819512527667970077),(1719,130307430326404),(1720,12101960372664677203976),(1721,170431214927919),(1722,7674638256168252850309),(1723,9150566960191495512184),(1724,9076770979995400216723),(1725,1711436586065690677),(1727,4219253766397522424581977686638737),(1728,1585320401457291293),(1729,125358352932996),(1730,6198822165229935296552),(1731,5071211541165059919798140304507026),(1732,9335065929974743072916),(1733,3099179116718851145732),(1734,77380587629366377950486741),(1735,252559716987521837670137520149),(1736,8523413694331284504783),(1737,9076811512392851906713),(1738,114856402354971225879183420),(1739,1085493418036592804),(1740,1153060606586691772),(1741,29319919527919614859411478),(1742,563003286043926557),(1743,596749970605233053198351302801),(1744,609136020532996765652402487430),(1746,1035920281392717864),(1747,126454038667305),(1748,16107372665),(1749,1008898681883779112),(1752,1080956277666422824),(1753,6198813158030546354216),(1754,1585320400987488287),(1755,1099008066954502308),(1756,4612149942521160179785),(1757,1121526065091354820),(1758,1121523316177084485),(1759,9076770979996407218326),(1760,1121527164602982497),(1761,57128128270896396512624776),(1762,29319919527921814218211350),(1763,8389599342),(1764,9076784491345179041942),(1765,1080987062784229417),(1766,34714098371530974360876913147404806476809793323014),(1769,59848063818106017361830023),(1771,8120606742),(1775,72846082459332233862955144),(1776,563006584780136489),(1777,1387141674538803220),(1779,9003002018649834406021),(1780,9187469459386929922181),(1781,41210530526864477580279434190676590712),(1783,1121530463808921815),(1785,1139536614974202029),(1787,657599221734514729),(1788,20871856238),(1789,9003042556543971393685),(1790,138554572243065),(1791,188572754436118),(1792,12544348973408069525524),(1793,68725651185696),(1794,1585320401322975249),(1795,9150301217023463555192),(1796,65894242622850078675615876),(1797,9076770979996205965462),(1802,16107995257),(1803,20805214246),(1805,16644243497),(1806,1441176622521909277),(1807,126455112409128),(1808,8302025742199402438809),(1809,125359358943328),(1810,175928370495517),(1811,175928370438173),(1812,26296571781038489540403204),(1813,76473782561670216627486877),(1814,563003285909987388),(1816,12684566560),(1817,1139534415213011140),(1819,11438233373678686683154),(1820,67103352950413652806238343),(1821,53332152852502),(1822,62125964107796),(1823,1117024664285020233),(1824,262472003526792244406432153644),(1825,29058629680),(1826,14020088513048997437500),(1827,9335178530960543547549),(1829,9335065929974743187604),(1830,16108011688),(1831,68723033767958),(1833,436893147541536799),(1834,562979093835186208),(1836,136903760986196),(1837,9150292209824074612856),(1838,1085498366040055973),(1839,1080994217999245484),(1840,1441220607819030569),(1841,8191327264457945768071),(1842,9335178533710396661973),(1843,1139543212782297220),(1844,1121518367436087431),(1847,549495785696673833),(1849,131951596707881),(1850,210014103674967),(1851,9445872502354264948909),(1852,169330495365149),(1853,210015110307927),(1855,262470492037476332790507159556),(1856,1139532215585317016),(1857,67077121941551),(1860,116010960257179),(1861,549710667369995814319500083332),(1864,103915929854108),(1866,13503521126143398363185),(1867,8744770122914773704864),(1868,77380587593326032837787810),(1869,262470492295739760873408970758),(1870,68725785681942),(1873,1108016365720846471),(1874,74357719596934551949320338),(1876,7674732831760427630725),(1877,563003285574426697),(1879,170431214952489),(1880,210015110439015),(1881,633901773675301922482066571421),(1882,4990044759108739292304481195294855),(1883,9076838540037124849815),(1884,995412629462950021),(1885,14906410421714944262173),(1886,95668787273879),(1888,77380144799408472895103136),(1889,56494056017969720086977076164397555733),(1890,8191250680721137983623),(1892,59847953106111429574983815),(1894,12544240880419607224340),(1895,175925014896672),(1896,125354526957641),(1897,277331515939669825596911108140),(1898,14610298740171107565634),(1899,175929444237353),(1900,1711436585125765173),(1901,959366236633997340),(1902,1720443784716410974),(1904,262474118076930293647676858374),(1905,15385147574503235821645),(1907,8449599696438547423365),(1908,65287861030954679141539975),(1909,9076901588234093125782),(1910,1139532208202645532),(1912,1711436585126035507),(1914,66527768715296),(1915,126454038339625),(1917,1135026966690889852),(1918,1035947774888738918),(1921,981897982156013608),(1922,59243416400319521383055493),(1924,53175367061162516977590561641689399302),(1925,1819512527668027438),(1926,756690507694317608),(1927,1540278906820042759),(1928,810733705034899477),(1929,136901345738792),(1930,53199193144132843315757192),(1932,68727597342756),(1933,59848285192545700758487175),(1935,68010121075103512023670824),(1936,1387164214124494893),(1937,9076811514592278274198),(1938,9335151509363719110844),(1940,210014909112367),(1941,75264524615086170844102863),(1942,69219231389185426411004063),(1944,1720550987703746607),(1945,77380144799410672119685280),(1946,73752555643291296035217556),(1948,37222724788102937235504225288597864583),(1949,9076883578784056729766),(1950,9150598491985956544632),(1951,139104663568484),(1952,9150598490336890331256),(1953,563008231094616093),(1955,175924612161553),(1957,76473450434699699634307231),(1960,53332153114646),(1961,9335178533710396661980),(1962,4949442797771027083831316274978868),(1968,14094420484831191548026),(1969,9335169517714511872120),(1971,810733703223033948),(1972,1013431426018943123),(1973,210014908571687),(1974,9150657026134043983974),(1977,9076883578784056860847),(1984,8782530966338520241272636886368262),(1985,588028202835370778104799794103038349844486),(1988,7768410486155936720075274322067462),(1991,2535563671855448907461402672087084),(1998,62128917299217),(2003,9335137994716412084388),(2011,77380439947316950446899353),(2012,591805162288193768964094181528),(2016,463924093772177449),(2018,8818584112557280452758),(2020,74357756490422700509298822),(2030,1117019159478738985),(2031,1117024657036877865),(2032,1117019159479066697),(2036,14906689644895398117420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2639297 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c163837511b5 0x153460541af814a 0xe440d780d086eb 0x113422481a7014a) (w 0x80c0a583751a1a 0x34d20d7c0c30126 0x281c36d88db09f2 0x6bc40d84990692)) (q (w 0x278c061844913e2 0x30e0458093034e 0x206a0d3c1710909 0x57c0388d350932) (w 0x281c46d86db09f2 0x7820d7c1df0692 0xd444f181af06d2 0x6e42aa89f1034e))) (q (q (w 0x252c061829702e2 0x3434053808b0122 0x24c101814b06ea 0x30c08a88da8187) (w 0x28c41b88e288187 0x15b40c389a30e32 0x22845318a430e02 0x2a7c25584a9005a)) (q (w 0x28242978e7b113e 0x11244f8848b010a 0xd444f180c313a6 0x6cc633414b8126) (w 0x206c3878177061e 0x2940508d0d052e 0x24c048894b014e 0x27c20bbc14b0116)))) (q (q (q (w 0x1644f1834f1ea2 0x49c686881b028a 0x7a40b9816f052e 0x252c0bb81e71ad2) (w 0x22c04980910406 0x1660a580c313a6 0x344225836900d5 0x5ec16682c700ba)) (q (w 0x2f2a02ec94b052e 0x17602e828f06d2 0x17468681730909 0x52c04580930406) (w 0x121202ec09100b2 0x80c02e881b02de 0x147a02ec14b0116 0xd6c1ab80ef0362))) (q (q (w 0x343414b881b093e 0x29c05280a103ae 0x52c02c805d03b6 0x252c04880930116) (w 0x17608388da80b3 0x307c5328e7b13c5 0x27c45ac8a5f1122 0x2f142908f691412)) (q (w 0x1740da81b706c6 0x80c4a580a7014a 0x3432061c16f00b2 0x14340678429089a) (w 0x252c0da81b7181a 0x80c06181e300ba 0x30e1b4816f00b2 0xd8c290856d14d1))))) (q (q (q (q (w 0x2945e28a0903ca 0x252c101816f03c2 0x52c02e81b68297 0x5bc02c820306d2) (w 0x1740da40c38186 0x164101816f0186 0x2c64085884a80bb 0xeaa061c4951c96)) (q (w 0x4ec791414b8aa2 0x69e0a08bd882ef 0x2dcc09986ad03e5 0x246447c85770a6e) (w 0x27bc12789de8267 0x6c63058a04835f 0x2d920d9c52f0955 0x1a5415241d78e02))) (q (q (w 0x77e2bd8cd083b7 0x15d46cd86ad1791 0x7ce2c5825483cb 0x95602a808513b5) (w 0x23e21a4c02b0f99 0x23ca1a7c8fb000e 0x27521a8cd1f000e 0xc821abc9e5000e)) (q (w 0xa861bc8b5d0542 0x23e21b4c27111cd 0x27921c8c52f0a6e 0x324c4f043938546) (w 0x13e02789e2880b 0x10a61f48eb717b1 0x11265e88b7b1af5 0x117e3408287191d)))) (q (q (q (w 0x2cac5f98d5b1501 0x1a603486a688e7 0xf3c2f18245191d 0x2a1c2038baf0cca) (w 0x17ec2fc828704c2 0x7a242c5cd0996 0x18a4469448d970e 0x127e2d08382891f)) (q (w 0x232a255c44f0905 0x2ae44b444af891e 0x1d0c27780e28977 0x132e1e480148993) (w 0x35ea0e6c1cd13f9 0x13942d444d3968e 0x139630d88d289c3 0x258a280c14517b1))) (q (q (w 0x145630e850b8c36 0x394a28fc5611281 0x2f0c469456b83ee 0x15642a480148aef) (w 0x172e3118a7c8aff 0x379a2e9c5431189 0xf8c2ce45d99d72 0xdc469f45db8cf2)) (q (w 0x17c610281e68bbf 0x17ce0428e01049d 0x337a0dac7670369 0x3cea2fac6d70e86) (w 0x1c41d9461984ba 0x370a316c15f0342 0x12d231bcb63014e 0x193636d849509d6)))))) (q (q (q (q (q (w 0xeae00a8eb90755 0x10f621e883f1b69 0xb9417082330205 0x1242081c7dd000a) (w 0x39545378b4f0056 0x198e1b88303000a 0x4b43b7864903ad 0x22941818371026a)) (q (w 0xcf473d804b1d3a 0x19262ba8267000a 0xe74332c2bb0465 0xc7409a83488cdf) (w 0x1dbc5318a5b0636 0x367445288a10fba 0xdc418185751cf6 0x34da34ac33d0096))) (q (q (w 0x21442c980fb0abe 0x14042ed85d90886 0x2df4462824d1186 0x12543808543033e) (w 0xdc434a88d71cb2 0x12c46a86db1192 0x4c466e45d9867a 0x1bc42ec8bfd0736)) (q (w 0x176619e88d504ce 0x147c41b811f0f3d 0xac07989228a3f 0x29bc02882f3169e) (w 0x230c54b869594da 0x150c46285010a3e 0x235c24a8303000a 0x19a45cb8cd48d47)))) (q (q (q (w 0x49c2ce88c5066a 0x2f6457b83e90a02 0x1a8c1b788c30a3e 0x4c446b8e59092a) (w 0x12c18188d50dd6 0x235c3a68b988263 0x238c09885a111aa 0x192419e83410bb2)) (q (w 0x1764471813117fa 0x4c61a0833d04ce 0x22441268a651ec1 0x14063808b59167e) (w 0xe740ca81030635 0x40e18187f50ede 0x28bc3f286471da9 0x229440b8ce50e2e))) (q (q (w 0x1b3c28081031132 0xc0c00285ed0912 0x40e1b881890e02 0x1f7443a84c314b5) (w 0x3d9c44c88910b8e 0x14842aa8b590a02 0x1c0418181030972 0x12c1b8818901e2)) (q (w 0x6042a28d368207 0x235c24a8bd51282 0xdc40c480f10206 0x2a543a188e3039a) (w 0x4c446c84f5196e 0x237c46a804b0db6 0x99c3758341067a 0x4c61a088d68207))))) (q (q (q (q (w 0xf4c762856d154d 0x8ca0cac5ff1e76 0x205c3f6889f1e62 0x122c1818005016a) (w 0x2e22119c70106e2 0x8cc2ea85d109a6 0x28ba119c3710e02 0x20d405a8581113e)) (q (w 0x21544088501075a 0x8cc46d862f0b9a 0xd0446f83710e02 0x1437585ed0de2) (w 0xcf4025830304ce 0x130e09881030916 0x8ca269c34111b1 0x99c2f6848b0b3e))) (q (q (w 0x4c402583030206 0x147e1a088c28467 0x148421f89ab04d9 0xd0446d85cd0a02) (w 0xc0c38984a30dd6 0x3f428f80f106e2 0x140221fc1030096 0x10fc0c4451f8a42)) (q (w 0x4c402583710d0a 0xcf426184d30466 0x7341a08ca88263 0x4c608184a30262) (w 0x7ba119c3711c59 0x2f0418f843f80a2 0xc0c3ee876f14b6 0x3d447618e008987)))) (q (q (q (w 0x38b444f8371153e 0x14bc24580051cf6 0x239c46b818709a7 0x40c25183411952) (w 0xddc71645458262 0x14bc2a288c30b3f 0xd0465488d711ce 0x4c608184a30262)) (q (w 0x22922a2c5a50e7d 0x2ee42e945d18986 0x176c4ac8d3706c6 0x3acc32a825d0c32) (w 0x1b5c37587411546 0x2d322e9c1310b0e 0x2ef40f0822703da 0x214469b814302de))) (q (q (w 0x19fc4628a551772 0x97416582d505ae 0x161c1b18bc50a86 0x17422eac1630b9a) (w 0x89c37f84fd10f2 0x173432d8bbd0e6a 0x23145ce80288bb3 0x11b42ec8d371772)) (q (w 0x130434088d304ba 0xc0c2ea866911c6 0x22942a280888bab 0x2f0451f87dd0fd6) (w 0xf8c3f18165049a 0x370433485d50872 0x174c47184e511b6 0x148c47388c30dae))))))) (q (q (q (q (q (q (w 0x1429785310a5a 0xcf402581310206 0x2dd2044c52111be 0x2d438e8ce50b8e) (w 0x29b43ea81ed1486 0xc0c12682731782 0x238c0c480f10e02 0x29ba139c04b06e2)) (q (w 0x7b42db8e8b024e 0xb2c33f826d14aa 0x17340b187230bf6 0x17d402583030dd6) (w 0x9b62778cdf1bde 0x1f7452d82291781 0x31745a0889905c2 0x1294139826d11b6))) (q (q (w 0x62407880f701fe 0x142f68def11c6 0x161c08184a304ce 0x4c427785f50a42) (w 0x9b6380804b06e2 0x3dc07f82bb0451 0x33241ce8a5b1782 0x229444f87f50fba)) (q (w 0x19a4469873b0776 0x99c00285ed0bf6 0x33943a388e28453 0x7b42b68a430b7e) (w 0x2f045368ba90faa 0x1b6446d8229049a 0x1bac380826d0d76 0x1c7c46183710a42)))) (q (q (q (w 0x4c427785f5039a 0xc0c081808911b2 0xe72044c33d0096 0x1fd453288e3174a) (w 0x1aec44c8891196e 0x13bc380850116b2 0xdc418181310dd6 0x8a6044833d0096)) (q (w 0x22643ee843f14b5 0xdc40cf854316b2 0xcd421f833284db 0xe7c0fb82738606) (w 0x23621ddc7f50fba 0xdc43ad822904da 0x12c08181310982 0x2552114c089067a))) (q (q (w 0x309a21fc70d061e 0x296c18d831f025e 0x143ee876f0986 0x229405f44e58606) (w 0xae433484e5104e 0x10fc06282970bf6 0xedc68480d5093a 0x196c5de8dbb044e)) (q (w 0xcf402584c10dd6 0x173404488df0206 0x239c595813102c6 0x2e4a2dbc5870452) (w 0x88c074856d0af6 0x13243b2873f11b2 0x19a42728d37114a 0xae416a82d70cfe))))) (q (q (q (q (w 0x10fc06282970bf6 0x90442880d5093a 0x130408186eb044e 0x173436b88df0096) (w 0x161c595813102c6 0x4600883ce81d3 0x31414b83f90bf5 0x19a46e088d8818b)) (q (w 0x1ab45e2873b0f6e 0x2cec45284a91186 0x2f043ea87dd153e 0xa3c3868bdb049a) (w 0x444288037018a 0x16dc0748ac9076e 0x1bac2e681631656 0x40c2c381310946))) (q (q (w 0x239c044833d0096 0x13bc2fa40118452 0x49c1268c5e818b 0x15da074ca5b1782) (w 0x229a008c6850022 0x1f6c23c88451c0a 0x93413a8bc1190e 0xcf402585db0cf2)) (q (w 0x4447188d30112 0x8a447380c511b2 0x3a042e940898262 0x58e09880c511b2) (w 0x230c54b8f11192d 0x40c181808902c6 0x31446c833d0096 0x238c098822911ce)))) (q (q (q (w 0x212a008c3410022 0x4419140898282 0x1a42dc893a8207 0x1a619285cd0dd6) (w 0x238a062c0c51951 0x13d465b8131891e 0x58e00888cb0db6 0x1c6a114c011095d)) (q (w 0xb565218c251b7a 0x14a45cf827f1a2d 0x3b8c148873b0e2e 0x1cdc5328a4305aa) (w 0x142f687eb0fda 0xa46380848b0b9e 0x19e47e4835d1939 0x7b445380690902))) (q (q (w 0xe741cf82db05ce 0x232c46f86eb0522 0x37bc46b87470022 0xa462e688e30db2) (w 0x7842c5835b1b0d 0x3b475e806103c6 0xa5c00b81950616 0x814034867b1f92)) (q (w 0x231414883771186 0xd0c380828514e6 0x238c3a38def11ae 0x1bac36c85cd0452) (w 0x58c46a80110b0e 0x172a034c8e711b2 0x1b741a141958de2 0x444658195196e)))))) (q (q (q (q (q (w 0x65603488db11b2 0x6540088e731195 0x312034c06911b6 0x1a646c806902c6) (w 0x3eda062c33f0095 0x3120b1c4fb044a 0x896034819586e2 0x13cc39d86690909)) (q (w 0x1b641928a6509a2 0x2d0476b89f10fd6 0x1a14174874d044a 0x444b480690dd6) (w 0x18ea112c7010e26 0xa5432542918606 0x2e7c42f827f05ba 0x141c21284450fc6))) (q (q (w 0xa5638b8a2f0e76 0xa4444c88a516b2 0x17b419f804b0606 0x25a44fa8069000a) (w 0x65411287010022 0x844f0419580d2 0x12ec1cd84f3067e 0x1a40088195039a)) (q (w 0x154c04a85c4832b 0x89627d85f4812b 0x22945ac8ce30529 0x1438082911132) (w 0x1de214ac3710606 0x11143e28b9f0a12 0xc8e2f6829485ab 0x1a40ca8225039a)))) (q (q (q (w 0x243c3ee8a5c86b7 0x16242c588a512ce 0x11ec2b68f03145e 0x83c4a7892b0b7e) (w 0x140429d852115aa 0x32dc54a86bb12ca 0xdc41ad89730e8e 0x13ec37586f10606)) (q (w 0x1a40ca8225039a 0x224499435b8022 0x1a41ad80c48113 0x19b41288dcc86b7) (w 0x2c24517873b1782 0x229406b8633147e 0x11243f587ed1132 0xba473082911aaa))) (q (q (w 0x6241818701000a 0x83c15543f986e2 0x173419285e30252 0x190c290896b0db2) (w 0x13ec6bd871919ca 0xcfc02583710e02 0x3ca46c742ab839a 0x299452d8bc10636)) (q (w 0x226444887dd0ede 0x62407883f90556 0xcfc025830306e2 0xd6c00285ed0e02) (w 0x1a40ca8225039a 0x54c04a40698022 0xeba04ac4fb1706 0x19346f4810b034e))))) (q (q (q (q (w 0x24ca0cac4951282 0xa92044c0890276 0x89650d80d30cbe 0x62a152c13f19d9) (w 0x125429085371db6 0x5459c418b91ae 0x339c07283ae8557 0x25044d084291b22)) (q (w 0x1bc466e84950c9a 0x173436c80110dd6 0xd6e23c8c8681cb 0x235221fc4971e69) (w 0x40c469444989a6 0x229c10188c4890b 0x230a247c16711da 0x123e380848f16fa))) (q (q (w 0x23141ba8bbb1a6d 0x232c090848f11da 0x230c1c286790db2 0x161c008870116fa) (w 0x11240348dc10cf6 0x12c380806916fa 0x238c24288db052a 0x17b446588d70452)) (q (w 0x2b62224c7130022 0x3f246e04485840e 0x1a400886eb0b9a 0x274c75589c0891f) (w 0x11242428069091e 0x17602e884a8953 0x10fc54480a70755 0xb4c47f811500ba)))) (q (q (q (w 0x12ee50282e908da 0x142619f82950095 0x25ac4e084bb0d0a 0x1c4c03480110bda) (w 0x12a424784f90db6 0x76a247c449090a 0xb2c15482ff067e 0x3f2464880a101a2)) (q (w 0x1bac36c85cd1b82 0x76e10380690022 0x76c02c8ba711fd 0x1662248069091e) (w 0xf3c26886910e99 0x16843758ac90bc6 0x1a46e085cd0db2 0xc6c57387c883b7))) (q (q (w 0x90c025830306e2 0x91a154c22700d2 0x76c15482ff867e 0xbfa154c7130022) (w 0x128411b42ff8022 0x197c121831119e2 0x5c2e682ff0512 0x2b2211bc40b080e)) (q (w 0x3f24154823707da 0x112438980110dd6 0x1a46e085cd0db2 0x17346e0838d046f) (w 0xa2603480110dd6 0xa244b581671171 0x166034801100b2 0x1a4008816712d5)))))))) (q (q (q (q (q (q (q (w 0xa9c03b805c8513 0x148468d405d87ca 0xba4342846100ba 0x274c2978d1a854f) (w 0xba423088ff054e 0x22e4230806905a6 0x444b582e90512 0xb4e5018068854f)) (q (w 0x25ac16982911091 0xcfc02583710022 0x1a1402e85211382 0x1a415381fb11fe) (w 0x274a02ec2891172 0xa9c0fd805d09a6 0x1424224805900d2 0x1c4c00885ed12d6))) (q (q (w 0x10c11b405d8892 0x1b643498dbb0bc6 0x29ec0348dc10b9a 0x1b642e68dc1089e) (w 0x1a42d0805900ba 0xe8c52e8c4280b3 0x2e2202ec7f50fba 0x1fb42f18b09044e)) (q (w 0x30e434783a30c86 0x22f41a34237862a 0x8dc4b989db124a 0x17667a805d10e6) (w 0x122c589844111d1 0x89410683910266 0x12c698837100ba 0x102c6e086690022)))) (q (q (q (w 0x1b642038a7b086e 0xcfc2e680690b42 0x3f240078c910552 0x173422480110dd6) (w 0x112202ec0691b82 0xa544874133867e 0x1a14099804b1722 0x1a400885ed00ba)) (q (w 0x23b448f405d8e26 0x27aa02cc05900ba 0x16462c405d98ae 0x1a1414a42258022) (w 0x12c11287130bda 0x4402c89670266 0xc0c1168e5480b3 0x89638983228267))) (q (q (w 0x314342801112ce 0x444b38d670892 0x454477422d80b2 0x1640088514846f) (w 0xa9e236843c8513 0x22944b787f50cdd 0x1473d819f052a 0x442f683710e26)) (q (w 0xa24116805900d2 0x247a02cc449018a 0x243c279861d0706 0x168400888c5124a) (w 0x8b603480590e26 0xfe4144c64512d5 0x15b43a681d7064a 0x161c03485a10112))))) (q (q (q (q (w 0x13cc1b887130022 0x2b2439041d780b2 0x57c4778041007e 0x7b400880770342) (w 0x164279806903f6 0xdc01a8ac8807f 0x187408888b902be 0x75c01f88ad06be)) (q (w 0x16400884f3027e 0x12bc03481fd03da 0x8a201ac0110096 0x25ca01ac035067e) (w 0x8b401a88e30a12 0xd638980110bda 0x12c01bc7130529 0xfe00889730bda))) (q (q (w 0xc941fc8289177d 0xfc1b8874d0e02 0x442d0833f0096 0x16427980690e26) (w 0xd6008817d006a 0xd40348b910095 0x14bc0c588d4807f 0xfe19f803e8083)) (q (w 0x232c1748b670741 0x1a40fb8011007e 0x1c4c24f403f806a 0xfc47184f300d2) (w 0x4cc062417d80b2 0x238c4b9817d140a 0x4401a81f7007e 0xcfc081403580d2)))) (q (q (q (w 0x147a01fc33f11a6 0x41c60f81b70da2 0x1214067840903b2 0x68423f80931266) (w 0x13cc005813f1e06 0x243c45688ef0bb6 0x67c14a824d1196 0x1c4c2c386eb0bda)) (q (w 0x3894181868500b2 0xe7c0fe81f703da 0xdc4034839d05b6 0x4401a803f0096) (w 0x106c16082d48207 0x3c0c517873b1e42 0x176c0058a651612 0x232c48787eb0fda))) (q (q (w 0xa54081824d12de 0xdc43808543033e 0x17b401f804b0606 0x1a43898011000a) (w 0xfe01a868500b2 0x1a442978cf112c9 0x3704192800b0a02 0x25ac48785db0b9a)) (q (w 0x2e440cf8295049a 0xcfc025830306e2 0x4437585ed09e6 0x1a1402c80690e26) (w 0x1f8a081c03f006a 0x235404085a71a52 0x106c5b08bbb076e 0x228c69b8a9f108a)))))) (q (q (q (q (q (w 0x1cec1858c09113e 0x19ec4698041052e 0x145c0258c290cd2 0xa5436c85cd1b82) (w 0x40c46f88cb11b6 0x1437585ed0e02 0x1a438980110b0e 0xd434280590982)) (q (w 0x9244e94035807e 0x232c2b98130807f 0xd0c2e6803511ce 0x1c347dc40418022) (w 0x37042c380410e16 0x441a18df300d2 0x1062e6803511ce 0x2ef46dd832b1b31))) (q (q (w 0x441a180410cb6 0x1062e6803511ce 0x239c02087410261 0x30ec19487348083) (w 0x166385854b092e 0x44465804111b5 0x110c4de4041806a 0x7b458d8575162e)) (q (w 0x3adc6ab8fc5001e 0x18a44e089170b9a 0x1bac37882e9178e 0x10403480110b0e) (w 0x20622a84590cd2 0x30ac081c4f30549 0x7b410383151636 0x19a402080691f8a)))) (q (q (q (w 0x115437585cd1d6e 0xa2098c01112d6 0x11b4098890f03ee 0x1a4008808112c6) (w 0xab461e40818cd2 0xb6c45e80cd0136 0x15d408189ea819b 0x24947e281ed1636)) (q (w 0x16c00780cd178e 0x17340b28eb71aae 0x2045118973140a 0x19e422e8455089e) (w 0xd400886eb0cd2 0x16e203804100d2 0x20627984f900c9 0x247a01fc085007d))) (q (q (w 0x278c1f182a50ad6 0x2814174846d007e 0x25ac4e080810736 0x4402d8dc11412) (w 0xfe0208069006a 0x25ac040839b17fd 0x4401a8a090082 0x1c9421a894680b7)) (q (w 0x3946738cf1092a 0x17342c380690b42 0x20627983250982 0x196c072c39b08bd) (w 0xcfc04088f313be 0x10401a801109e6 0x37042e686d9007e 0x22d2040c06900b6))))) (q (q (q (q (w 0x24643fa848513ee 0x36ec47688a5084e 0x273c655865b1cea 0x19a40208035035e) (w 0x173405680691b82 0x10dc375803f0022 0x40c19f8d308207 0x204056800f0036)) (q (w 0xfc02080110dd6 0x392040c05b0b9a 0x3962e686d9067e 0x1b646478c630f95) (w 0x196c6dd842f067e 0xd400881af0566 0x37042e6803f0082 0x204251806900b6))) (q (q (w 0x4c632d80e48207 0x1a3439f81c10ba1 0xc2411389330ada 0x2d8434883c90bc6) (w 0x168400881310e9a 0x173436c80350b0e 0x13040348dc10cd2 0xcfc02584f3064a)) (q (w 0xaac77d41318082 0x128c081833f0262 0xfc02d85cd0102 0xfe02080350022) (w 0x125c147831112a9 0xe6c3858b390d02 0x2062e6840b0822 0x24a44fb84851181)))) (q (q (q (w 0x22c445288ed0fea 0x1d340ed8e750d2e 0xcfc04089ef12ee 0x10401a85a1064a) (w 0x1a46e086690816 0x1734056800f002e 0x4401f841100b6 0x15d402e40178dd6)) (q (w 0x19c67a405d9636 0x26c066805d03da 0xb4454884ab00c6 0x2ce46dd8df30c9e) (w 0x13e40d78cab079e 0x2b41ae800f002e 0xd400885a10dd6 0xfc20584110082))) (q (q (w 0x16c6e086690b9a 0x2834188400f80d2 0x1a04392828f032a 0x1bac1cd80e50eca) (w 0xfc20584110b0e 0x1a46e085cd0db2 0x13cc192833f0022 0x5e02d8041001e)) (q (w 0x10c6848511079d 0x1d3434885e31b76 0x126c1928429002e 0x17346e0800f09e6) (w 0xfc205805b0db2 0x168400886eb0082 0x2d5a007c58700d2 0x5e00780350022))))))) (q (q (q (q (q (q (w 0x142a01fc5631495 0x3c2e780111a9e 0x4461780170736 0x5c1cd800f0b9e) (w 0x32ac3e9800e802f 0x5c27984f9035e 0x2fd2020c011006a 0x32ac0078041010a)) (q (w 0x5c27984f9035e 0x4419b8011006a 0x3da41d8400f801e 0xb5c06740118afe) (w 0x382200bca910d02 0x3c344bb4035802a 0x1b4c25987268083 0x176225896080b7))) (q (q (w 0x19e00f801b18a5 0x12a034c66d0a31 0x6c01a4081867a 0x15bc2938dc4806b) (w 0x2b63348d128137 0x3362a7856300cd 0x19a072c365169d 0x2f02033c54b0aba)) (q (w 0xae45ed41039dc2 0x4c62f6824d1dc2 0x296a099c30f0919 0x6220b2c7011bf2) (w 0x299c672417d86e2 0xc720cacedd0317 0xc0c7a18b590326 0x155407d41b786ee)))) (q (q (q (w 0x7663768bd683af 0x2ec2c58bb7121d 0x3edc23a8f028177 0x2a9c4b9856d02c6) (w 0x13ec05d87010332 0xf5c2d08085039a 0x2ee107800f12da 0x25b405d87470b65)) (q (w 0x1d1c72640bb801e 0x1bc405d8ac082c7 0x76e0078e4c8177 0x25cc114c00f1c3d) (w 0x126c2c98af8845b 0x1bb477586fc8513 0xa9667384b4852b 0x38c78142a99ab2))) (q (q (w 0x352c28b80328557 0x2b1463787e8855b 0x7162bd81c48567 0xb4e4b6800f12e9) (w 0x16f416ac43f1e3d 0x155408a8a8b078a 0x22b447788cb122a 0x25a40f681f503e2)) (q (w 0x390217fc9650dca 0x14fc0fc8d0b1dea 0x143a184c4250b02 0x222c43f87dd14ca) (w 0x23bc02083f0861f 0x1bcc4ba43118e26 0xc960f88c508647 0x2d42194c1f11e85))))) (q (q (q (q (w 0x8dc465433786e2 0x486090804a846f 0xcf6389804106e2 0x1d24335800f12d9) (w 0x155c799433f92e6 0x3caa1a3cc551e06 0x11ec161435d8b1a 0x193c67389128587)) (q (w 0xcdc4bb435f8dca 0x1b6c24a818101e2 0x7ec11b433789d6 0x13ac24a8181066e) (w 0x266c3f442378db6 0x68423f8093090a 0x7ec0fe88ef115a 0x4fc279800f03da))) (q (q (w 0x259429788cb18a2 0x2e441b8890f046e 0x3c4c025423792ee 0x8de1168237066f) (w 0x2d2a1c1c3c51629 0xe361b885370ed2 0x157c25b838312c5 0xe3447781150707)) (q (w 0x232c27c800f12da 0xe6e29b85de8723 0x3c41cd838311dd 0x232c27c800f12da) (w 0x18b21c1c9670722 0xeac0c080fb1b0a 0x23bc45681150abe 0x7dc0fd81fd121e)))) (q (q (q (w 0x232c27c838303da 0x25dc49686db066e 0x3ee11b840b080e 0x258a1c1c4a71a21) (w 0xe46007896d1b72 0x3ec4b2823712ce 0x44c02540fb92ee 0x44c21688ee846f)) (q (w 0x209c3fa88230096 0x3c44bb852f0be6 0x23bc0fd838c8737 0xe6c4b28ae5022a) (w 0x243a1c6c0f112ee 0x382c78185931722 0x12544bd86b50282 0xc421cdc96515ca))) (q (q (w 0x12c08988ef03f6 0x13cc1cd852f1046 0x25dc1c689670dda 0x44e46580f101f6) (w 0x13cc4cd862d1331 0x23bc45688cb027e 0x7dc0fd81fd121e 0x1bb4007892d03da)) (q (w 0xe36103841e8623 0x21243fa88cf1581 0x1fa41c688ad1c0a 0x3c0c4cd85951072) (w 0x3c378800b027e 0x44c18889770a5e 0xc46279896301f6 0x14bc18880d9121d)))))) (q (q (q (q (q (w 0xc46465896512ee 0xe6e28685951e05 0x50c3f483cb1629 0x243c1cd89451cd2) (w 0x25b44bb896301b2 0x148426d80fb001e 0x36608983111282 0x16842cc8d851195)) (q (w 0xc36186804a8287 0x25dc2908233066d 0x2b02188c0d912ce 0x13e446543a38de2) (w 0x1c0c2928a448793 0xfb62998d3e87cb 0xf941f686631025 0xdc42b6896f12be))) (q (q (w 0x18b21f2c9670872 0x23bc4568ea90286 0xf940f681fb03fa 0x3c0c22d844d1196) (w 0x12dc25c84970932 0x1b6c18883370792 0x44c07d8977125a 0xe444b2414381b2)) (q (w 0x3644b389770286 0x243c5c883368287 0x30ac1458b708623 0x259c007896d12c6) (w 0xdc419b439181b2 0x18da1c8c9770722 0xacc7818c0f007a 0x3ba425b843f0fd2)))) (q (q (q (w 0x232c18984f91a82 0x7b40fe8337115a 0x259447786db0722 0x3ec290852f0a6e) (w 0x25dc08981430622 0x25dc06c89670466 0x3ee46586f11582 0x44e0f38c0d0191)) (q (w 0x32ca0a1ca9f1499 0x1b945dd42338d72 0x13dc08c814a8567 0xc463a38a948297) (w 0xcde50e805513ad 0x18b451e82b50e69 0xdf448a81bf0d96 0x82427b81151a82))) (q (q (w 0x12a15ac6e10aa6 0xcb4025411b8236 0x436086804a865b 0x12a1bec6dd0095) (w 0x1ba402543918dc6 0xfb6373804a87cb 0x12a19dc33b0095 0xc2c025423d847a)) (q (w 0xdfe1bf804a8617 0x12a1c0c3810095 0x90c025423f847e 0x916122804a8487) (w 0xd121a1c3130685 0xc4c12343458626 0x92e189824a848f 0x12a195c32b0095))))) (q (q (q (q (w 0xe1402543898712 0x88e1898222870b 0x12a1f8cc950095 0x332c02543f99762) (w 0x109e55e804a883f 0x12a214ce210095 0x17dc02541098212 0x10d660d804a885b)) (q (w 0x3a42092c3130249 0xc4c78844378626 0x110618986c2887b 0x18c2010c3130041) (w 0xc4c1c344498626 0x113e432804a870f 0x354a22ace990095 0xc4c5b1445f8626))) (q (q (w 0x123e1898f66891b 0x1fda1cbc313072d 0xc4c091449f8626 0x128665c804a8247) (w 0x1ba197c32f0095 0x404025406f8626 0x9c6138804a8203 0x1fa1b4c3690095)) (q (w 0xc4c183407f8626 0xa16142804a860f 0x12a02cc0590095 0x11fc069404b80b6) (w 0x277400789d480b7 0x129e37c89ec8627 0xa4a027c61f009d 0x1c0439d8a2f088a)))) (q (q (q (w 0x12a60888f048527 0x1bf2255c6171379 0x2792257c6d70dea 0xcb2259c313010a) (w 0xa9225ac30b06fe 0x12ee27484950dca 0x1c64290853b13ba 0x26b2268c40b080e)) (q (w 0x1c0426889fb0a6e 0x339450388a3108a 0x1346517889f1486 0x27ec29081fb03c9) (w 0x140608c8a8c89b7 0x1bca284c6ad0df5 0x399c719450b8d0e 0x93a286c0c11632))) (q (q (w 0x163c03f424f810a 0x241a03fc4f1001e 0x32b4127434f869e 0x2c2454f8ab48a1f) (w 0x31547b185c48a23 0x44408384088a2b 0xc0c1b78a6e820f 0x3c25589e48a3f)) (q (w 0x62e0c58eb08957 0x14965138ad11781 0x27b2136c26d1045 0x14bc13645338682) (w 0x259c25589ec84db 0xdc41c144ab8a66 0x1cba1c1c52f1046 0x84c2554533861a))))))))) (q (q (q (q (q (q (q (q (w 0x15be0e286f28a7f 0x1f122b9c1f11235 0x84c4f645778c2a 0x164e1298b768aff) (w 0xdc4447855513f9 0x169e62588ee8b33 0xd624c84970069 0x31022d9ca431b29)) (q (w 0x94c7b645b78c86 0x2e3c1fc45b9849a 0x23b449345c78e52 0x17463a78cbe8b97) (w 0x1bcc44587f50b4d 0x7ec4bb80fb12ea 0x25d22d3c96911de 0x174e02a82298452))) (q (q (w 0x169e2d081870b4d 0x352a073c24f01cd 0x100c07345d58bda 0xab41598f028807) (w 0x29fa2eccd4b0066 0x16246f384b901c2 0x1b946ac8f2317de 0xcc15685d90dde)) (q (w 0x12544968d4b09fe 0x1adc0bf40e189d2 0x164410280dc82ff 0x2994380876d121e) (w 0x15437886f310fe 0x1554070896701ce 0x2b3416d80f481bb 0x177e0f687ee81eb)))) (q (q (q (w 0x164448781f101e9 0x11d402085df0b7a 0x3844b3805501ce 0x3d627f80dd11de) (w 0x2d622efc0411899 0x14842ef45f38082 0x15407380dd01ea 0xca06ec0e112ce)) (q (w 0x3c0c2ea896d0566 0x45446540f581ba 0x125c0f986b9087e 0x29943b6890f01ea) (w 0x39c38086f310fe 0x100a07ac0e112ce 0x175607089670b06 0x3cc424083091159))) (q (q (w 0x290c53285bd16ba 0x220443f82090fea 0x1bcc58288cb1116 0x243c201856d0afa) (w 0x1c0407a80410baa 0x1684251895f12de 0x3844b380e700aa 0x37627f80dd1ab2)) (q (w 0x37606e84f71195 0x39c06e83a712d1 0x39e237842281c3 0x259a07ac75f1fd1) (w 0xca184c0e10bb2 0x125429084b90dca 0x232c27688ef022a 0x25a41bd80e112ce))))) (q (q (q (q (w 0x100e380882501ba 0x243c71c841f1a11 0x299439e8a410ada 0xc8c1b1887f065a) (w 0x108e363870116b2 0x4ec3f483cb0065 0x3844b383f10282 0x2c1c5aa83228bab)) (q (w 0x3c0c2ea8e0b0846 0xfc43788187087e 0x60406e89691eaa 0x259c24a811b09da) (w 0x17cc20183e501c2 0xf942768f550e26 0x125406e89690806 0x358a06ec0e112ce))) (q (q (w 0xc2427f41818abe 0x225c06e88ca8613 0x1cd41c3805881bb 0x17342a5870b10ee) (w 0xc2432786ef0f7a 0x1b8401984ff1a96 0x232c27680dd12ee 0x25d206ec0e112ce)) (q (w 0x2a4c06e80e183b6 0x76e06e897509d6 0x35144b5833d0315 0x25b42c685890552) (w 0x25dc2758495001e 0x3644b48def12e6 0x3744ba86db03b6 0x155409488ca8317)))) (q (q (q (w 0x25a454a818b017a 0x24b437681db01b2 0x8a2094c0dd12ea 0x824465418b81ba) (w 0x1d1c27a85bf03b7 0x170a114c0dd12ea 0x8a46ac847503b6 0x13d40c589730e8e)) (q (w 0x23ba0edc0dd12ea 0x232c1d1820f15e6 0x25d4094896703da 0x8a60ed890f01ba) (w 0xcf4020847d05a9 0x1b6c63b839f062a 0x300445287f509ea 0x25d44bb812912ce))) (q (q (w 0xbfc30242a981ba 0x1d1c19f89730552 0x8a42de85bf0e86 0x1684007896d0946) (w 0x243c06e897509ea 0x3494600422983b6 0x23bc02082a983e2 0x8a42a9855512ee)) (q (w 0x4a44b381db121e 0x3741e489748083 0x8a636d83be83b7 0x4a407d85d312cd) (w 0x3744ba804112d2 0x3e411880f485ab 0x1fac5a882f314ca 0x38940968135037a)))))) (q (q (q (q (q (w 0xdbc28f830312d6 0x25cc11480c50882 0x30ac0ed88cb05aa 0x259c4af896f03f6) (w 0x3ec007896d0252 0x3744ba804112d2 0x1d04593824881eb 0x3d4477822d0ac2)) (q (w 0x259c020896901f6 0x10606e89750252 0x20a422684590d3d 0x1d04020864f164e) (w 0x3744ba818b12e6 0x3d609489670492 0x2e5418d81b70691 0x95c3b78a4314c6))) (q (q (w 0x2ea4452889f1142 0x128c4b78701145e 0x1042b6812912ce 0x25d41b8800f12da) (w 0xc0c07a897701ba 0x232c06e8975018a 0x1f746668f808083 0x28bc5d488a504ae)) (q (w 0x37606283710606 0x3d634285ed1c99 0x2c9a094c3651bc5 0x3744b3418b8e82) (w 0x3ec38089690782 0x173c4af818b12ee 0xc8a06ec0f512e6 0x76e51788a1164a)))) (q (q (q (w 0xd8c1c483bb0639 0x1cf459986ff0e6a 0x29944228d8111de 0x222c43f88890ede) (w 0x259412789770de6 0x7b454c42298082 0xd8c37f83470463 0x65c59084f101c6)) (q (w 0x193c11489690e8a 0x93c4bb89670dbe 0x232c06e897503b6 0x3d44b9804112ca) (w 0xf0406c896881bb 0x2bc47c7863c81b3 0x8a6007815a81eb 0x115216ac7450b81))) (q (q (w 0x86c0bc806f0596 0x1b7c2e687af0e8a 0x25b400781da80df 0x1bc155417981ba) (w 0x13c40bc89770e8a 0x24b400389670a2e 0x3c4ba804112ca 0x1be46580dd12da)) (q (w 0x12146b28db31949 0x2da402183cf0f5e 0x243c45688ab11de 0x7140738d811226) (w 0x25dc36f864f0f7a 0x21140378969145e 0x1bcc43f888914ca 0x17344af892d12de))))) (q (q (q (q (w 0x2594007897512c6 0x3744b688cb0082 0x5e614c8b8880df 0x25b4007806f02b5) (w 0x14c0d9406f81ba 0x2a7c1c187370732 0x1bcc2d3888110fe 0x93c245800712d2)) (q (w 0x3c4ba89671956 0x25d2029c04112ca 0x25dc06ec00f1b8e 0x4040ad41b38cd2) (w 0xe0c620864303b7 0x25d40d986f31102 0x25944bb852f001e 0x11c6b042998082))) (q (q (w 0x13041e983e109ce 0xc3a155c6ef0bda 0x3c4ba86f30092 0x9c0fd87948093) (w 0x5b43ac88ef004a 0x25944af80d51a82 0x4da012c90f0082 0x122418784ad01ae)) (q (w 0x943f483e909ce 0x1bbc26083f70092 0x22244068881153e 0xedc43f8a651a26) (w 0x1f843c887831026 0x106c3ef88010556 0x110c281813f079e 0x10c2bd890f0b42)))) (q (q (q (w 0x25cc32785e10f7a 0x25bc4af85710c4a 0x258c02089650de6 0x1b7c2e6800f12ea) (w 0x1bc2b685790532 0x168c05f4025925a 0x193c2f083b7004a 0x2a7c532862512e6)) (q (w 0x1bc379888110fe 0x1044b2897512c6 0x173414c86690dbe 0x3f40ed4025801e) (w 0x350447785310962 0x10c68484430a06 0x24b42f085e3076e 0x173475186df0ada))) (q (q (w 0x2a7c037857b121e 0xa6401286f31102 0x3c4ba86ef0b42 0x36c2012c04112ca) (w 0x258c14c80250c9e 0x371a012c00f12ea 0x243a013c585173e 0x1b5428e80270be2)) (q (w 0xae416682cf1c2e 0x14e43ee88ef179e 0x141424d888b0a76 0x25dc78186f31882) (w 0x8a4342864f0ca2 0x15b44af896f0c86 0x3c4ba85ed00de 0x944b4804112ca))))))) (q (q (q (q (q (q (w 0x9342fc83e31d46 0x9e37785cd0bf6 0x1e5c00782c502b5 0x9c2f085e30086) (w 0x9e37785cd0082 0x934013821707d9 0x25d437785cd0bf6 0x19a406e4027801e)) (q (w 0x56a024c977004e 0x299439d86ff1ea6 0x3c4ba86f310fe 0x9c334802512d2) (w 0x2fbc1f740258092 0x9e37684ef03b2 0x362024c0251451 0x1acc32040d98316))) (q (q (w 0x25d206ec0fd01d6 0x1244b980d90c26 0x964b1802512da 0x259c03780071b55) (w 0x1260208965004a 0x13ec10481630b7d 0x25a42c1890f1196 0x1244ba800f01f6)) (q (w 0x15b401289671956 0x312012c04100de 0x25941e089670a1e 0x126477822d0082) (w 0x9e0078411004d 0x2d42024c0491195 0x3c34626406f86de 0x1244ba80250a42)))) (q (q (q (w 0x259c28b815a81b3 0x25940248975000e 0x155c2a38f030082 0x352c01280d912ee) (w 0x3692024c04912ea 0x6944878b2d07c6 0x1044b2895f12de 0x3c1e08e4c81b3)) (q (w 0x25dc4b180d912ea 0x15642a48f030ab6 0x25d206cc049004a 0x1044b280070176) (w 0x2ec06c89668177 0x126465804912c6 0x2ee5e0805114b5 0x3ec4ba83711899))) (q (q (w 0x148402489690e26 0x31344ba40d9804a 0x1c4c4b4852101f6 0x56a0b1c049004a) (w 0x124389896901f6 0x144c08487e882b7 0x15941228c6d1d46 0x56c5b085e70366)) (q (w 0x1040128713010e 0x3641f688cb0092 0x10bc0da40878b9a 0x14a0adc56716d2) (w 0x56c04386ef1856 0x83411b816306c6 0x22244228e05115a 0x3ec4ba80d90de6))))) (q (q (q (q (w 0x159c4b4852112c6 0x10402480250e26 0x3ec4ba8d4b1196 0x14e02489690e26) (w 0x1a144b1862501c1 0x25cc1568974810f 0x153c2b18f03010e 0x93c4b38977004a)) (q (w 0x366020896500a6 0x3643768741072d 0x93c4b3808712e6 0x25dc36f804112ca) (w 0x7ec037408780a6 0x259447780fd01b3 0x1244b480870082 0x23bc0fd8098810f))) (q (q (w 0x25944b1804912d2 0x336c6b640998082 0x36047128d470742 0x25bc477809903f6) (w 0x222c3ee87f512be 0x2224422887f14ca 0x25d402489690de6 0x331a04cc04112ca)) (q (w 0x2b7c5e581a914a2 0xe6c09f80a703d2 0x243c58388ad083e 0x257c4b781c51c0a) (w 0x1bcc44488450a42 0x21c1278967030e 0x2594024896912ea 0x158c78189630082)))) (q (q (q (w 0x25dc01280990a9e 0x2b02012c8cb00a6 0x232c01286f1010e 0x106269824e804b) (w 0x1f5a024cc150659 0x182416940538dda 0x258c012896b0066 0xce2ab8b0c804b)) (q (w 0x21e58582230ec9 0x26644e800f1df9 0x2352070c5891139 0x182425940fb887a) (w 0x13d43a184ae82c7 0x2a6a0c5c55302db 0x249c47281a58412 0x62e0c58e3f11da))) (q (q (w 0x154c0c5816d13d9 0x33f4007816282db 0xcd2032c16d00ca 0x1920b1c30301ae) (w 0x1d14239404f809e 0x184c312839304aa 0x21402a893f0dbe 0x196027862b004a)) (q (w 0x2bf4218870b0e69 0x344064847d1e82 0x62e0f88af282db 0x8413a83eb1ba5) (w 0x1c4050834502da 0x27ec45f8553126a 0x340f681fb03f2 0x249c703810b136a)))))) (q (q (q (q (q (w 0x241c0428ae90316 0x130467e8119022a 0xdbc0788b5082db 0x130467e8115120e) (w 0x5b60b6808515d2 0xe220d4c0211fc1 0x57c15a8075068a 0x249c7038ae1126a)) (q (w 0x1a2c67383b311da 0x12dc4ab804f0a02 0x392c24b84990aa6 0x130467e816d09ee) (w 0x140403c82488367 0x20dc774862d136a 0x15844ab800d0972 0x3c6a03cc4c119fa))) (q (q (w 0x12641d980350896 0x24c6c18e07097a 0xbbc47580c90116 0x294006824900fa) (w 0x33f42b08957194a 0x3e0441841b58982 0x4b47c48a39098e 0x2fcc2b68a2b1c76)) (q (w 0x31ec1f58b3d0c9e 0xc0c1e9844b0126 0x23ac19d8f1b0192 0x27ec4d9826705de) (w 0x255c65280a5050e 0x173c2608cfd0ac2 0x11e0388047036a 0xe2422583751139)))) (q (q (q (w 0xb1c1a2809301a2 0x255c65280a5198e 0x255c6528f390ac2 0x3ce20ecccfd0ac2) (w 0x11c0ec8ec9059a 0x15844ab8ca500e2 0x2a22023c4c119fa 0x5bc2cb89b5089a)) (q (w 0x1c60f081e902e6 0xd1404583891bd5 0x1c42b0815d198e 0x15844ab8ca5014a) (w 0x11c03c84c119fa 0x7dc49381fd117e 0x6cc4fd81fb120e 0x26d2038c16d03da))) (q (q (w 0x112c2298a891a82 0xa2c04f41d9950e 0x180c6a48a11044e 0x120c36386d1059a) (w 0x11340778ad302f6 0x35040b783630ada 0x24c4da849918de 0xcec06483030116)) (q (w 0x1c403e82ef11d6 0x294147804703b2 0x33f42b08957194a 0x7f445f81b50982) (w 0x7ec48381f7124e 0x5b40f681b313f6 0x249c45f807902a2 0x7ec0fb81fd120e))))) (q (q (q (q (w 0x5b40f681b313f6 0x4ac71d8388808f 0x49c2608cfd0ac2 0x81c0d989fb1c0e) (w 0x3aa4675848280e3 0x12f4208840b0fce 0xa3c1438e890306 0x1f9c0a884b680f3)) (q (w 0x81c0f38cc7013f 0x2941438e0700ee 0x204c6ff83a881df 0x26c1ea81e50a6a) (w 0x26cc03c80ef0ada 0x5b450c8cfd001a 0x130409c8127008e 0x27ec70380770046))) (q (q (w 0x1c448382070366 0x6cc09384db014a 0x11e0388907040e 0x1e610381b309b5) (w 0x23c3f380350979 0x193c5c6408f811a 0x26e17d82490796 0x11fc00a80351669)) (q (w 0x34c68a81d300be 0x11e46ba40ef8192 0x26c077808f014e 0x381c046809e811f) (w 0x328c71d823c811b 0xf2c3a783d88137 0x34365809b008a 0x27e4fd84c119fa)))) (q (q (q (w 0x397c39a83530225 0x9242a082f50e1a 0x113404f84bd0796 0x340538c810192) (w 0x81c2608cfd12ae 0x17c59a409f80ee 0x542418c8103a6 0x17e10384bd078e)) (q (w 0x26c069874f04d1 0x130467e83c7008a 0x27c02f803513f6 0x11c03c808f011a) (w 0x1dc0d98071120e 0x5b467e800d040e 0x362608e07024e 0xd626e815109cd))) (q (q (w 0x28fc5328f6b1781 0x4fc00689ec808b 0x11e1ef88e4801b 0x391202fcc650e31) (w 0x5bc60f40718e06 0x2360ad81be80f3 0x23e54f8a43146d 0x26e00a84cb1b2d)) (q (w 0x27e245837114d5 0x175c2958c450fc9 0x35ec5ac80711026 0x290c77180b51712) (w 0x122c1b887011612 0x1c607b80ff0606 0x7fc23580b707ed 0x13143d288131d36)))))))) (q (q (q (q (q (q (w 0x3c3c39e84910afa 0x227c1cf839d14b6 0x1fb43ea88091056 0xdc407f80f700e2) (w 0x27c3808ab30916 0xd32038cbe71d56 0x3b342568d7b053a 0x2c743f6889910ba)) (q (w 0x1f3c584876f0f82 0x2e540c485290a72 0x1c045f380711046 0xd0a038c48b06e2) (w 0x12ac46b409f84ce 0x92064c6f1016f 0x2a0425740818102 0x44e31f86f281df))) (q (q (w 0x2a020adca9b11ad 0x1bcc43f8a6517be 0x5b606489ed0e8a 0x98c47d85910ae5) (w 0x5ee2b6816d0ab6 0x1a9406e867d07f1 0x220416d876f153e 0x11d437988191116)) (q (w 0x250c2ad826311f6 0x27b41b187450c9e 0x1df437b41838192 0x62632780c913da) (w 0x11ec16a856d02d9 0x2a0438581891a3e 0x5b63a289cf0306 0x27b40b68b430429)))) (q (q (q (w 0x5ec16a416d8192 0x22da0bdc16d08f6 0x3d2c1dc891b03ea 0x1c340bd8d1f0dee) (w 0x1d144a18a810e16 0x22020bdc16d0c9e 0xfe437980fd0a22 0x7e448d88b71b3e)) (q (w 0x98c47d847503e2 0x5ec290855b0aae 0x250c0b6815b139e 0x56e1b180c913da) (w 0x27b40ad81ed1c61 0x82446b415b8192 0x23ec08788b682db 0x2da4250410f804a))) (q (q (w 0x29c1dc8297019e 0x2a7c06e810f1b3e 0x222c44087f50ede 0x20844a1816d0de6) (w 0x156c47d86c90aae 0x65c131822108ea 0x3044e787451622 0x3244f6864f02b6)) (q (w 0x246c0f887848183 0x98c47d84750182 0x193c0ad81970ab6 0x30606489ed0e8a) (w 0x100206ec4ab19a6 0x1b3c3e1410f86de 0x5b611f802482b7 0x21a40bdc61f1035))))) (q (q (q (q (w 0x26ec29888f68307 0x4ec0a089b48313 0x65e23c889c8283 0x272a0d9c00f1385) (w 0x3c40241b59fc2 0x130400384a683a7 0x27e430789be83b3 0x1d603a802483b7)) (q (w 0x2c24521805f1729 0x1f743328bc080bf 0x3b3c13c839e83c3 0x1cec22287c483cb) (w 0x856015846483ff 0x85e30786251421 0x2362110cb9d11b1 0x1c45a4223952e))) (q (q (w 0x2362114c8b7117e 0x4340dc422d83fa 0x1d14019410d82de 0x8ce11987348067) (w 0x213a01fc40b007d 0x161c1d7423d8c26 0x926341869e847f 0x255c0078609109d)) (q (w 0x8fc10f8ac284c7 0x206c4348263108e 0x87e423823f043e 0x8fc1da81051095) (w 0x87c419417b82f6 0x98c0bd884684c7 0x5ec304809882f7 0x87c2078409082a)))) (q (q (q (w 0x212c082881b04c6 0x416423823f076a 0x87a0bdc24f066d 0x1b5c5fe401d803a) (w 0x98e3878288843f 0x229a134c5951cc5 0x8340d0422d845a 0x47e08f83aa8343)) (q (w 0x42144c4070565 0x1dc25440118832 0xa6636f8d5a851f 0x222061c4f70185) (w 0xf94025408992a6 0xaae3198ed28097 0x345a0c6c18d049d 0x1c0479842ad8c66))) (q (q (w 0x1661c880588567 0x9215ac72b0b8d 0xbd401242c58682 0xb4e17b8024858f) (w 0x9211cc2390049 0xbc401242d585f6 0xbbe177802485e3 0x9213ac2750049)) (q (w 0x1ec012407d80fa 0x1ce039802480f7 0x9212ec25d0049 0x8ec012425f84be) (w 0x90612080248477 0x9213dc27b0049 0x9f401242f38676 0x9f61338bce804b)))))) (q (w 0xbf2123c267048d 0x99c1a242f584ce 0xfb40b685e684cf 0x179c157824685ef) (w 0x17e2157c6d90ed6 0x4141da86ef15de 0x8f643483b1047a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,67),(3,123703179010133),(4,68727597342765),(5,1121516718168203417),(6,626472619145972275313273405513),(7,2040039),(8,8302030241950000717958),(10,119860593524869),(11,72544367657406966577373324),(13,119860593524871),(14,89619191332988),(15,119860593524883),(16,1139537705760907317),(18,792724804889280552),(19,136904298946775),(20,495449290693672991),(24,1139537164662710374),(25,1139543211977056444),(26,9076798001593970114713),(27,563011532918005801),(28,62870636594532526574338181),(31,626459623230327427493937692812),(32,53332153114652),(34,227057338851375),(35,16644243559),(36,6896623436806820511134950149881908),(37,71637304380335269904613428),(38,10551960966121102983175),(39,1139536065151549513),(41,1139547610023657687),(42,139102516093015),(44,5132058767558347808823805551616052),(45,72845344589573133771571336),(46,1108012517094465743),(47,8458368984751771350350179674325045),(50,9335065928869056536649),(51,1139542661952872654),(52,4169401061504629465120),(54,3456759802112935745219127364654724322785640452),(55,29139205857300),(56,37782842964560689859412021),(57,79723788034088),(58,84121834545192),(60,7932901679850490855571),(61,84121834528808),(62,84122371432488),(63,4685793756446954559085081779183669),(64,16710533160),(65,386578382959305066761281567924922548912145),(66,16979255381),(67,626472017819337763989004935221),(68,72544072572557683256926340),(70,5111721881338158100702951367671948),(71,15385147566806989971524),(74,633901773859764864021004198041),(75,131402243891334),(76,981897982155620454),(77,8892362087703264919685),(78,1139528917520195737),(79,10200981545),(86,25637543995),(88,4503229787093308596941964618891398),(90,1878068121400131637),(91,14362280022),(92,123152215310377),(93,20804182023),(94,9187478468785342161058),(95,14094843756666717642820),(96,9335137994716412035158),(97,76473413541208803838730374),(98,16711360564),(99,8301994186211859808392),(100,16711860310),(102,1139542661952815261),(108,53329870954516),(110,9335137992516650082390),(111,11363757328498919055401),(112,74961702855361106359713912),(113,9445872500154771898583),(114,265741518428700692),(115,1585320401457192977),(116,11438021779274065297461),(117,1387155418031472669),(118,74357940935338842264133787),(119,633901773896698891711559696597),(122,170161290184051369954878238237849739968556),(125,954848893110493205),(128,596759038729724023150615363636),(129,6287809451250094793243592747188230),(130,80273342496892),(131,7563894739682481840262),(132,968358592548855860),(134,66497856775239681491230772),(135,423367504178683924),(137,4612231004565539422268),(139,77379554463065167250063519),(141,117108257234996),(142,67103463518287554891948182),(143,8043753310768690602117),(144,117108525670452),(145,702645114753835061),(146,954848892909838389),(148,169328750534676),(149,8117414155484079988869),(152,40878629220687645862318704592448446470),(153,74357940935334443680751763),(160,9150553418602596302968),(161,15385021453372368724041),(163,1080981566433968201),(164,9076838540032225517607),(165,1013427027905290373),(166,9445746396616157946009),(167,1062976521022120100),(172,15436669071),(173,609136322579948175583037423751),(177,170427859247123),(178,68726859145238),(179,563003285574066193),(180,77379554476576516424859807),(182,125905154768936),(187,74357239927539943622254739),(188,1387141674136117293),(189,68177841971287),(190,68727060471828),(191,9039940546092263465166),(192,64382863906313925882445969),(193,1026900988382969977),(194,8191151593832687255694),(196,954848889419833416),(197,47832312832029),(198,423388948346871881),(200,62128917282833),(202,4612194981816908365884),(203,74962293128650168258928760),(204,68727060881461),(205,136355549855864),(206,9335178527112722612397),(207,68725986730022),(208,7969700589106730508421),(210,9335137992516583022745),(211,8523368657784918974599),(212,626472617706946063338371096629),(213,1135028614817218715),(215,138552828133500),(216,1080989262411522089),(217,16710942792),(218,136354877866097),(219,14020912673431080050717),(221,1335449),(222,56631157473327),(225,1022575346901097381969671741463),(226,13909390025412540121119),(227,116555816689748),(230,138555176222816),(231,117655865270358),(232,136354877866025),(233,16712073257),(234,72845344589573134576918664),(235,9003024536647970824339),(236,1117016413249921109),(237,131956428562528),(239,3579082728196763017236),(240,8782545832500836828512826727735336),(242,15090877862452845158432),(245,74054454800065657444663443),(247,93694924242949546480672774),(249,9224385467181551575197),(255,945823066384058868116385808428),(261,46732801187862),(265,117655865049129),(266,3099219652964123844614),(267,136354877808713),(268,116561924366501),(269,1139543211977056432),(270,29058572326),(271,136905640345640),(272,123155906756641),(273,123155772538913),(274,1040400240915947561),(276,9150598488138068394000),(277,9482761497892609032345),(278,123155504037921),(279,382835108606115869),(280,88518874087484),(281,626471413061293559543624073380),(282,10773348923201055662084),(283,86321931657268),(284,95118829854760),(285,125905692565544),(286,7932829615108083712121),(287,108311694327940),(288,125905155432488),(289,125905692565556),(290,125905155432500),(291,774709854475821097),(292,77380144848955765042036910),(293,1026915284114505781),(295,8322211925),(298,1139542655241158743),(300,10847144907794660253702),(301,1445708812538994720),(302,127005338427432),(303,127004801294376),(305,990912328974688415),(306,126455515504774),(307,16643432489),(308,972895730904850567),(310,563003285507317813),(312,138548733771828),(313,11437368682000677060629),(314,11879637032),(315,26390829465622),(316,1842030525804879918),(317,11074084904),(318,95668719894569),(322,1085494519158644788),(324,8892371100950639321293),(325,1860043277261791305),(326,9445872508949925068945),(327,7231862353554964619397),(328,238048294379561),(329,7748189985644835847037650700091422),(330,9445854484106793640086),(331,102266259734690),(332,9335137995816192155860),(333,9445746396066402181280),(334,1711543788650840109),(336,14020912673427523215380),(337,1139537157682937943),(338,604183958291987807583545737422),(339,508960090045882399),(340,562997786203906077),(341,33853944789819433645621292),(342,277331515718263861816842534956),(343,75264081897717701884157993),(344,229252201406490),(345,1720550987905073199),(346,626470505813431943620986159156),(353,9335137992517187469517),(354,16711360552),(355,97318390079528),(356,515045321926098099812703469702),(360,9076879075184429613254),(361,132503030833192),(362,132503030603816),(364,71939609662750368669941926),(374,277330607474187983474303238160),(375,97318524297256),(376,132503030849576),(377,10268082216),(378,797232803100098601),(379,1031448572635545640),(384,549490835612491793),(387,614083547383455043128749334581),(389,12550823988),(390,12013690932),(392,1121531563320549589),(393,116556286443604),(396,1387141674136010772),(402,563000534982975517),(403,23689920544),(404,563008231094607901),(405,12684927028),(406,9002857882567748780084),(407,1013430326977044532),(408,138546787442729),(421,841831266642862133021270769670),(423,9150598488138068492316),(424,68010121097625910757654649),(427,8486515701484524347494),(428,4888617850065619619588397310550152),(429,76473745654672368629842065),(430,75264524615085071064031439),(431,76473450461726245939486926),(432,1022421581635739802),(436,16912449588),(442,66196547783641049131622548),(445,1711436584387518493),(446,16712114228),(447,103916399468596),(448,139100906020916),(450,851275997957562420),(452,139100905775156),(454,65287861012938631364616325),(455,6936696433977169444957),(457,1139537163924217958),(458,1564830),(466,127001713975383),(467,68727597703255),(470,216060880781411),(474,124804368744580),(476,1085469776657268881),(478,5030572420165411300775202015723640),(480,1121528813736173783),(481,68725181382685),(486,125358554316997),(487,116561924366468),(488,125358017388676),(502,16443547700),(503,126457663250566),(504,968391031027605556),(505,3099219652963989602310),(506,67076719607839),(508,1139514621251829812),(509,1130525566757953671),(510,14942159954324117143556),(511,1153060607593439420),(512,423371353878691860),(514,1139533865389334624),(516,923326993851793540),(518,2211017883516157902312198535028742),(519,932334193106534532),(521,2515281263158786803703400460992540),(522,986377388634980484),(523,4612149935922680864816),(527,968361341596360756),(528,136347495833701),(531,544758907138869153592584994868),(532,8302025742199402209332),(534,990910129816936500),(538,1153060607123234868),(539,103915594154037),(541,1117018059967111209),(542,702645110458195989),(545,69823657410009289765150852),(548,1139494275454263349),(551,8707894651364685422644),(552,7637744768020833730696),(559,5756068781163868618805),(568,1080949679388434460),(582,623988277066311086771828523061),(583,702630267655520309),(585,15436284025),(591,5111711973283449530799767854121013),(597,117658012811350),(602,9002853371271070253108),(603,990910679573102740),(605,69219305198682468769243342),(607,9261364524272049627284),(609,15975267724133226807326),(612,1139547610023682263),(614,3099179116718851170310),(615,1035947775090065607),(616,41210429094990376635755573528198873117),(618,436900847075950624),(619,68010194893611054185111712),(620,14966907031),(623,999917878962077846),(624,495449291633688608),(625,8523395679932775022742),(626,1072088113728581921522286100498),(638,210023567122598),(640,8449599696438547390597),(644,563003286044172317),(645,563016480720437301),(646,9335137992516717682876),(650,42540427928838137373727211241558245496),(651,1085494519158989007),(652,495449291633590304),(653,423371353878822932),(658,270245117250756637),(661,2535563671855190644012429787316228),(665,64381166666242057993084980),(671,117658012532777),(673,53330340913183),(674,1720435537305378849),(692,66196547657539709675143308),(693,53331683049503),(695,544993835538202655),(699,299615343525539733165859766313),(703,136353803845673),(707,163),(713,463903750525100064),(716,9298154425771694202933),(717,73752592523266991143714902),(718,130857387475110),(719,563003285909987357),(725,3579091739247529689110),(728,9187469458837173674137),(729,126038966186406545745215548),(731,130300517490780),(732,9150657026130956328999),(741,136350046027863),(744,5132063720527356960465788486303901),(749,1085494518219399334),(750,16108011641),(754,129757741613220),(756,4949474988141426546028659145416852),(757,126451421085737),(766,207273444778071),(768,123314344747336099095494722),(784,15436906617),(806,1121517267924459716),(811,77380587593335930254500013),(816,29319919527919614859722784),(819,9002984003701568995476),(827,13503521126143398363182),(832,131957436039342),(833,131407076245678),(835,1697925785841057845),(837,8449622214436684669076),(842,1967606677190458988178662742016029),(846,1103503968993730758),(853,122105677222671446645841952),(858,9076798002144061571207),(870,8486204891529061244949),(937,8302025743848535490655),(938,1769950938648330244),(942,1751958533056086060),(944,3318039),(949,1121526064957112516),(951,3547445),(953,32988905996308),(954,66524010504221),(963,767548818697252899169624965124),(964,3514653),(967,214020291254243630300573368649344037237683911177322500),(969,3350811),(972,139104663568468),(973,9335178535360133562461),(974,3383583),(976,609134207144267341509550129302),(977,3547423),(980,3252517),(983,1099004218328096973),(985,3350823),(990,1139543212379906212),(991,1783483730447679532),(994,33854018585804027250196524),(1003,1139547611433017560),(1004,77380144799411771630887057),(1006,3547447),(1009,14942340130748496445506),(1018,3547457),(1020,9445872510600199495868),(1026,16108011561),(1029,3449161),(1037,1026900988382969956),(1040,9445872508951535780027),(1041,563000536660877332),(1046,4169428083101051199520),(1047,4501501001627026997318),(1051,1139529467276009619),(1052,8191327264457945718919),(1053,138553901154425),(1054,954843394345042004),(1058,3514721),(1061,131951194325124),(1062,963850593599782998),(1063,1035908187637710950),(1064,83572682702980),(1065,15302066297),(1067,1008886589873487968),(1076,80273342496840),(1079,3481969),(1086,63144577348983256523580516646682796082),(1089,1697925787183579189),(1090,8302007728900203028615),(1091,175925417467933),(1094,1531274456545533971),(1095,138548934582325),(1098,15301812265),(1101,3137845),(1102,1117012568181407864),(1108,1139547611433017559),(1118,131951059410985),(1123,1139534415213011092),(1127,175930249486368),(1142,712735),(1146,68725315641375),(1158,126457864577158),(1161,1099008066954502340),(1162,1013427027301343385),(1173,9445746396616225054880),(1178,8301967165713808564359),(1180,563016477431971876),(1182,69219305180665321144688788),(1184,1121517267924459668),(1191,77380439947315850935247001),(1192,9445872495206566863053),(1196,1153060608063275196),(1200,9076838540037863366854),(1208,208915598770235),(1221,208915598762037),(1226,66498483964537087903039633),(1228,4990042280206309504203040901742740),(1236,15301812337),(1239,74959046177398833338679416),(1240,125358553636948),(1242,1116972980930379896),(1251,1387164214124453908),(1260,1711436585126027349),(1268,1720502064537452638),(1275,175928370339857),(1291,1860096054021251154),(1302,563017029335293981),(1303,25636610142),(1308,25636356179),(1311,3383607),(1313,3416445),(1316,77380144799411771899838671),(1321,76171403532808471092543643),(1323,175928370397215),(1324,77380587570808037050065044),(1325,20804182038),(1326,170430141210655),(1328,136347495751721),(1330,3383679),(1334,32988704587808),(1339,8744711522236567945300),(1340,9335174030110769184956),(1344,9445872513900143747292),(1345,72846082459336082153635976),(1346,56826413324834500674486412),(1351,53332421550112),(1353,1139547611097399511),(1354,1153058410315129045),(1355,85772108308513),(1356,67076518019104),(1357,9335137992516583030937),(1358,977365238222078024),(1359,3416405),(1360,9076883578784258318534),(1364,9445746394416664543327),(1366,1445708813008764960),(1367,2629941),(1371,237502900961340),(1373,12986944728738130296861),(1375,25636610158),(1383,67077591662624),(1384,2629943),(1389,1099005318040944749),(1390,66524010545172),(1391,67101249760377172994998414),(1392,9150598493085333971064),(1393,169328347742228),(1397,9445872508951536042172),(1398,633901773896568258178059108436),(1400,262470492037476332793191841836),(1405,436900846270545952),(1407,8301958157964865118341),(1408,210014305050718),(1409,9335025395928627650708),(1410,563017031751532604),(1412,3416373),(1413,1139534415481462938),(1415,9445872508949925167261),(1416,9445872513900143747260),(1420,1139534415213011077),(1421,60479448154144),(1423,1134990675491397717),(1424,76473782561672966145056988),(1430,1013428126947205273),(1439,563000534983131174),(1442,113260906135695),(1444,1391681012522254396),(1448,32988905865236),(1452,208915598639164),(1453,72845455265533977341075592),(1454,208915598770236),(1455,53329870970909),(1456,9003096602489420095684),(1460,14228693133),(1461,136903425425460),(1462,20737048614),(1463,270245118056120356),(1468,67101286662874168734933134),(1470,68727664812061),(1471,37222724788103240020365959704943403144),(1473,1139547610023633044),(1476,169328817643556),(1477,37783433282875301464260644),(1480,68725986730015),(1482,169328817643540),(1483,3137847),(1484,140754200223957),(1485,391858252255903766),(1488,5192910949640395834672099385139320),(1489,463924093772152873),(1492,67076517937190),(1493,1035944468165500969),(1497,29058531360),(1499,47833453862943),(1500,1139531116677685405),(1502,1139536614974398628),(1503,563017030878855200),(1504,20804182054),(1506,1139514621251829917),(1507,60479649480735),(1508,549492487162134560),(1509,8191138083033805144206),(1510,74962293160180313788874872),(1512,175930249486384),(1519,25637642334),(1520,563012082740985897),(1522,16644964504),(1524,208915598770268),(1531,33551491928950896100589612),(1533,4949474988139360190908788021829652),(1534,138555176222760),(1537,131397948145696),(1538,571997517233665424539738456211),(1539,117658348167263),(1540,74357940935341591244529842),(1543,8117540287059971874949),(1544,77380144799411771631329440),(1547,1860055372158091323),(1553,27917778992),(1560,15384967400829044949012),(1567,136347495833641),(1570,463918595878305799),(1571,77379554463065167451390111),(1572,69218862224589580804358277),(1575,68725651144733),(1576,68725651243040),(1578,77380144799408473029337248),(1581,77379554476576516559077533),(1584,136355548954665),(1588,1031448573777313925),(1590,9076870067985174937806),(1591,66498779238544706425299091),(1592,9150598491986426708088),(1593,125354794885148),(1594,63475173286816934754680979),(1596,68725181243421),(1598,123153423327328),(1602,9076811516241478590614),(1604,594278926303732231058777817224),(1606,15436029993),(1608,1108012517093875847),(1615,9335151509363249086587),(1618,626464157218677831915835392145),(1623,138548934672445),(1624,16107118633),(1629,138553766936697),(1630,116556353404969),(1632,9445872506201682968733),(1638,20804460563),(1639,67405252188283597323616392),(1640,3579091739247865233428),(1641,125358687854678),(1643,9335169515514951745656),(1644,9150589481488032718968),(1645,210027525054511),(1646,119311306784854),(1648,23690199062),(1651,1031444175731146949),(1652,72846562295392469364818062),(1660,626471413061253001856599474333),(1661,14020966716625668907040),(1662,1139547059529613432),(1665,9003002018100078477460),(1667,51681073348640),(1669,175930249535520),(1672,15385147560759206117436),(1673,25636487227),(1676,9445872508951536099516),(1680,136347495735337),(1681,136354743648297),(1683,512560070679870683213390626860),(1685,9335151509363249086651),(1687,131951865307164),(1689,1031441426817859781),(1692,1139547611097391317),(1694,126454307168284),(1696,8191345248066774179987),(1698,604183655986736918782690312340),(1699,14942340134597927993410),(1700,1139543212245663908),(1704,1585335794821480477),(1706,32988905996310),(1711,8412372896833289904169),(1713,66498484090639526938181777),(1717,626473226745166383067178696836),(1719,130307430326404),(1720,12101960372664677203976),(1721,170431214927919),(1722,7674638256168252850309),(1723,9150566960191495512184),(1724,9076770979995400216723),(1727,4219253766397522424581977686638737),(1732,9335065929974743072916),(1733,3099179116718851145732),(1734,77380587629366377950486741),(1737,9076811512392851906713),(1742,563003286043926557),(1744,609136020532996765652402487430),(1747,126454038667305),(1748,16107372665),(1755,1099008066954502308),(1759,9076770979996407218326),(1763,8389599342),(1764,9076784491345179041942),(1765,1080987062784229417),(1771,8120606742),(1775,72846082459332233862955144),(1776,563006584780136489),(1777,1387141674538803220),(1779,9003002018649834406021),(1780,9187469459386929922181),(1783,1121530463808921815),(1787,657599221734514729),(1789,9003042556543971393685),(1790,138554572243065),(1793,68725651185696),(1795,9150301217023463555192),(1797,9076770979996205965462),(1802,16107995257),(1803,20805214246),(1805,16644243497),(1806,1441176622521909277),(1809,125359358943328),(1810,175928370495517),(1811,175928370438173),(1812,26296571781038489540403204),(1813,76473782561670216627486877),(1819,11438233373678686683154),(1820,67103352950413652806238343),(1821,53332152852502),(1822,62125964107796),(1823,1117024664285020233),(1825,29058629680),(1827,9335178530960543547549),(1829,9335065929974743187604),(1831,68723033767958),(1836,136903760986196),(1837,9150292209824074612856),(1838,1085498366040055973),(1840,1441220607819030569),(1842,9335178533710396661973),(1847,549495785696673833),(1851,9445872502354264948909),(1852,169330495365149),(1853,210015110307927),(1855,262470492037476332790507159556),(1856,1139532215585317016),(1857,67077121941551),(1866,13503521126143398363185),(1867,8744770122914773704864),(1870,68725785681942),(1873,1108016365720846471),(1874,74357719596934551949320338),(1879,170431214952489),(1881,633901773675301922482066571421),(1882,4990044759108739292304481195294855),(1885,14906410421714944262173),(1888,77380144799408472895103136),(1892,59847953106111429574983815),(1894,12544240880419607224340),(1895,175925014896672),(1896,125354526957641),(1900,1711436585125765173),(1904,262474118076930293647676858374),(1907,8449599696438547423365),(1910,1139532208202645532),(1912,1711436585126035507),(1915,126454038339625),(1924,53175367061162516977590561641689399302),(1925,1819512527668027438),(1930,53199193144132843315757192),(1932,68727597342756),(1937,9076811514592278274198),(1938,9335151509363719110844),(1942,69219231389185426411004063),(1949,9076883578784056729766),(1950,9150598491985956544632),(1951,139104663568484),(1952,9150598490336890331256),(1953,563008231094616093),(1955,175924612161553),(1969,9335169517714511872120),(1977,9076883578784056860847),(1984,8782530966338520241272636886368262),(1985,588028202835370778104799794103038349844486),(1998,62128917299217),(2003,9335137994716412084388),(2016,463924093772177449),(2018,8818584112557280452758),(2030,1117019159478738985),(2031,1117024657036877865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2639297 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220a17dc6e50bcd 0xbf649c86f30d5e 0xbf217fc2f71035 0xbec2f082270c86) (w 0x4141da823f0dca 0x187c17f41838306 0x21a46fb83b5047e 0x63443441838306)) (q (w 0x14bc11e884d0aea 0x6ec0c1883d020a 0x215c11e8350820b 0x102420a840f020a) (w 0x26d2082c1830376 0x357a0c1c105058a 0xed411f80c5055e 0x4144da800f109e))) (q (q (w 0x167c02041058306 0x63608288508307 0x22c16a82111505 0x16e16a805a8377) (w 0x84650c800f1415 0x16bc2d685790c01 0xb4c1788296847b 0xa3c01f83cc847f)) (q (w 0x340a0813b0116 0xc11a400d841a 0x1d843ae81370f4e 0xc7c785836506da) (w 0x9cc19a8257063a 0x1dbc3ee83030666 0xfe1b88b948007 0x170a070c58d01c1)))) (q (q (q (w 0x49c72781ed121a 0x15b435a82950d3a 0x1af41be821f145e 0x1d1c376800f1bde) (w 0x13bc1ae413789de 0x34c02b80ce8277 0xee01d824680af 0x87e473805511a9)) (q (w 0x16f2147c0551375 0x4e40c6429592c2 0x2b447304139827a 0x36846df42af9782) (w 0x17341208c6885a7 0xbf61e5866685f7 0x1e8217fc3cb07e1 0x1bbc0d383e902b6))) (q (q (w 0x934113802482b7 0xb4e24a82d28613 0xb12038c071049d 0x2e600789f30172) (w 0xc3e05c8c7d13f5 0x27f4379899f0d0d 0x2e44fd84c1080a 0x18ac179430f861e)) (q (w 0x27ec4df830f062b 0x78478440b98172 0x2ec1ce8ccd1ae6 0x1f743fa83030522) (w 0xb457141e18ede 0xdac6f1402d805e 0x4c00c801c805f 0x6612e8f3a8027))))) (q (q (q (q (w 0x5400d801f0319 0x6e2ab8547002b 0x17846a4821b0431 0x2a041aa86c9047e) (w 0x193c389801315d6 0x1634524401d8dbe 0xb6416780ae803f 0x13c43ec8839165a)) (q (w 0x2be2c683e319d2 0x1a0c32b82f50d49 0x8fe12b834a8433 0x5b415a8d191a91) (w 0x91a009c7130026 0x193c08042b58086 0x11ec32c86a485eb 0xa6c7608014861f))) (q (q (w 0x5214dc4e918aa 0x53a18fc1690b22 0x178a191c23b0ca6 0x8ee36f865d0476) (w 0x1ee03a807b0319 0x23219bc0b913c1 0x3444258836301e2 0x14bc54f83b716d2)) (q (w 0xcee30989bc811b 0x12219ec0a70029 0x17942f183b70da2 0xcfe321804987da) (w 0x44c44083b70b65 0xd8c19f41138de6 0xadc2158482867f 0xade04880d308a2)))) (q (q (q (w 0x25a1a0cb450049 0x2d142fd85ff07d2 0xd0e19b88d8812f 0x23a1a2c47b0029) (w 0x3b22047c643076e 0xfa412f8073028a 0x5161068d6280e7 0xe32185c30b1811)) (q (w 0x14e41554347827e 0x1232155c7190e2e 0xc0c06f434981e2 0xd2e1b88b8a81bf) (w 0x521a6c3710521 0x13b404443518a96 0x16e049805a86a7 0x3b621aac4390029))) (q (q (w 0xbf2140c281055a 0x46408242ad8dca 0xbf610681d4820b 0xdbc4fe809d11f9) (w 0x36c0b5435d86e2 0x34206dc1cb0392 0x5ae10181d5067a 0x520e5c07d05aa)) (q (w 0xb540ea816b08f2 0x18e431a873a82d7 0x12c40168754867b 0x2ec71b82730f06) (w 0xb64468303000a 0x4c21bec23b19f1 0x17746fe89590dde 0x35221c1c6f10e9e)))))) (q (q (q (q (q (w 0x20ec36f864f1e4a 0x15141d043878c42 0x17b47708cdb0582 0xd8c1b28383070e) (w 0x14845ca8227053e 0x2ec01682730986 0xcf413681c51782 0x1fd400285a10982)) (q (w 0x2a7c445876f0fba 0x1bcc43f8a651102 0xa6436f837c805b 0x17344ed89df14ee) (w 0x644cb86870b0e 0x275437789db0b9a 0xdbc5c4429f8de6 0xdec4ef87bd044e))) (q (q (w 0x1dbc521829f11f2 0x2754379888b1102 0x1894309861f13b6 0xb601689bb1362) (w 0x15e42d281e50c01 0x17a401d823283cb 0x1cd40df86c916d2 0x2fdc39f403b8dbe)) (q (w 0x39618280e48467 0x234a034c57900d1 0x119c176429f858a 0x15e428c81bd1636) (w 0x2c3c1aa8af0837b 0x5aa176c36306da 0x1fe417643058406 0x3945a8836305db)))) (q (q (q (w 0xd562c38eb30572 0x150c1cf8ad104e5 0xd8c1b282ec86f7 0xbb62c38eb30572) (w 0xbb6176837b06a9 0xa3400a867d06b5 0x229415d821c851b 0x15e433a873f1636)) (q (w 0x118c424823c843b 0xdb413c8af109ca 0x2ee40b5423d86ca 0x7dc45f892700fa) (w 0x6f21aac1ed03fa 0x1e8c06d41bd97ee 0x8cc58d88a5057a 0x146206dc27f0ce6))) (q (q (w 0x8ce2bc84630ce2 0x3b3213fc35511c9 0x20fc54f8a651472 0x6f42d6862f1082) (w 0x2bc442d8d4708c6 0x3941b682791e16 0xc0c4d98a1916a2 0xdec18b823c81cb)) (q (w 0x26cc50c80e501ee 0xa474a856a81cb 0x6340ba83608053 0x117422b80a30bf2) (w 0x24414b824b0682 0x83409580d301a2 0x11bc45f82d500fa 0x173c377802908c2))))) (q (q (q (q (w 0x15ec06d862f1422 0x1a140c38927072a 0x21ac42c82830572 0x28644d9821d0fc6) (w 0x193c67c40298b0e 0x1bfc5038f3f033a 0xae45e28e830c12 0x3a545d940918b0e)) (q (w 0x28e2d685191092 0x118423781cb117d 0x1ab41398ecc81b7 0x1fb451f8045153e) (w 0x22fc16f83a10fd6 0x15b46a0807b02d6 0x24431780db0146 0xa40e08bb90402))) (q (q (w 0x1f8c3c9885910d6 0xae410e8bc50c02 0x148c26088e501ca 0x1a144d98a190a5a) (w 0xa62c3852104fe 0x272a048c37b16a1 0x9e404840298052 0x286426080690c02)) (q (w 0x272c510846d1366 0x161c2e840698052 0x239403e8c888147 0xf8c16582d7117e) (w 0x17fc2fd81ed03fa 0x28c15c825d00d2 0x38fc10b85cd0dde 0x28842d085211396)))) (q (q (q (w 0x29e450040298052 0x8444e283630c12 0x1b5c25182ed0122 0x1ebc00a40698e82) (w 0x1aa435086c90cfa 0x1426080688147 0x8b45dc828c80d3 0x13cc17880690442)) (q (w 0x168454987411d66 0x238a034c5870dae 0xb1446e40e5858a 0x5d6007860f02d7) (w 0xa403480e5053e 0xa629085230a5a 0x2392034c2bf0f89 0x39601489dd013a))) (q (q (w 0x13043a08e590df9 0x39437680290f32 0x72e16288d4837b 0x71e18981c713b5) (w 0x234a10ec09d11c5 0x27411ec8dd0c1e 0x3c0de81c7043a 0x362014c02901ca)) (q (w 0x130466e40e581e2 0x6f407284b8837b 0x632072c495120e 0x6f624a810b034e) (w 0x14c43cc80e513b9 0x3960148521120e 0xd8c3048a7911fd 0x14c421e890116a2))))))) (q (q (q (q (q (q (w 0x16841118189001e 0x6220e3c2c511aa 0x2404482821d8c1e 0x88e0e3800f0a62) (w 0x88c189821d13b5 0x71e0728029038e 0x48e22f812305a5 0x13ac4a08de9058a)) (q (w 0x3c37681c7092a 0xa6290802901ca 0x80425c86b71331 0x239466e8115027e) (w 0x249c072c4950982 0x1e40c641c79722 0x382c6e4811f0d7e 0x45409f81a70972))) (q (q (w 0x125426088e519ba 0x249c0e380798dde 0x14dc48385211722 0xa4512852f13ba) (w 0x8763728e3e838f 0x15b439e805f113d 0x125405e84eb0db6 0x88e2c3870106e2)) (q (w 0x14bc0e385210396 0xa601481c717fa 0x71e28b82891139 0x10ea03cc07901c9) (w 0x337408a84b90dca 0x125426089cb11ca 0x2372072c9dd120e 0x23fa125c901022a)))) (q (q (q (w 0x3cb213cc8db022a 0x45447442838b2a 0x9e45c88283118a 0x19344a0824b0c16) (w 0x9e62c3800f017a 0x39413c8de10625 0xa4290852f0a6e 0xdbc0fd859281cb)) (q (w 0x2844512809d120e 0x33742cd8de7037a 0x13043cc89dd092a 0x39451280290a42) (w 0x30fc014427991ca 0xb9c5e3428d9442 0x1ebc72e88bf0cd2 0xf3c1238363028a))) (q (q (w 0x193c48980430a86 0x281c79f85cd0f7a 0x3c42518a251a42 0x10c1c58246857b) (w 0x1ef432789130076 0x8043118a071e7e 0x28944e582bd124e 0x148401dc0f10946)) (q (w 0x241c47280e50052 0x2f7a15ec2790a62 0x227c1c5819d03ca 0x10c61882470fda) (w 0x193c4898227076e 0x188c5038f3f0f7a 0x286401485211396 0x241c0728a251366))))) (q (q (q (q (w 0xa3415e82790a62 0x185c01440439422 0xa2021c9cb0086 0x676021800f100a) (w 0x1daa0f2c4f31525 0x2a043648d49056a 0x188c4ff82478c9e 0x14c44808eb3050e)) (q (w 0x1d044e18d390626 0x148450986d7033a 0x10c00780e50052 0x18444ed42798b0e) (w 0xad630b89c8851b 0x277a15ec09f0051 0xaf427985b11526 0x67402180e50a42))) (q (q (w 0x25046f48122857b 0x3c091c49509d6 0x39dc14b42bf8dda 0x2a0421b86c90e1a) (w 0x1d0415f89d314f2 0x48c4ef42cb8b0e 0x48e376800f0596 0xa0c115c22b1731)) (q (w 0x277c50480bd0c9a 0x182c2c3812303ca 0x39401482bd0a42 0x48e0ce82790086) (w 0x2702123c741048d 0x3acc14382470c2e 0x161c29086d70e82 0x62215ec60b0662)))) (q (q (q (w 0x48c25182bd0c2e 0x3940218279033a 0xc44f940298052 0x2e646f789d08063) (w 0x2c6a021c6d70e82 0xa0c174866b0442 0x15b43a189f113f2 0xc405e864d1732)) (q (w 0xc41468587001e 0x3c018860b001e 0x3942d8828c81cb 0x2362072c00f0062) (w 0x48e27586ed0fae 0x1bb409188a913a1 0x148402180e5058a 0x9c1a240438052))) (q (q (w 0x39609d8747129e 0x2352091c5b113a2 0x146a091c1230446 0x65446e418986e2) (w 0x15b41b888db11c6 0x23642c6858919ce 0x73400780bd0c9a 0x6644ed41958b0e)) (q (w 0x48c0ca819d8626 0x16c40ce4195839a 0x10c0e68123032a 0x2362021c0290a42) (w 0x76c37688a903ca 0x92091c00f0062 0x109420941958482 0x48e0148122833b)))))) (q (q (q (q (q (w 0x48a0edc4ef00a5 0x2362091c6ed1152 0x2e5c14942218052 0x94c4cf89f51782) (w 0x3c4f984c10382 0x161414082aa8447 0x37c51782b30e02 0x2c2452187eb114a)) (q (w 0x1f5451f87dd0c16 0x247412982af1782 0x27cc4cf83710446 0x14a411082c5001e) (w 0xa409181cd0a72 0x1c0454c40df8086 0x17140f6856d06e2 0x9c00a847b0b76))) (q (q (w 0x1484110c13b0e8e 0x11f400a422389de 0x2f84471424188ee 0x88c00788dd06e2) (w 0x37c0148123039a 0x22f407887728447 0x135c1f782411c72 0x163c596800b0b7a)) (q (w 0x83c2778371001e 0xc0c737400b81ca 0x2bc4305828084f3 0xa442c282e31132) (w 0x249413c84171d06 0x1c041b88be1142a 0x9442528f8284f3 0xc0c15782910ee6)))) (q (q (q (w 0x9e4507861d05d2 0xdc400787010016 0x39400285390a52 0x73402182230a42) (w 0x2e06f80290246 0x238a021c4ef0441 0x3c46e80430332 0x2d4252803e8087)) (q (w 0x2d6452889f0ede 0x37c00582c50085 0xa42908123039a 0x10e15f88d48017) (w 0xa5c34183b9061d 0x2c8421b82190e1a 0x5432a847b0066 0x1d0c36b800f0276))) (q (q (w 0x73206fc5870992 0x31ca072c8d903b6 0x3c48084710782 0x48e46c80e50a76) (w 0x23fc2e480b5026d 0x1c0400789010782 0x66448240b58a76 0x39429d8901016a)) (q (w 0x148402188d90246 0x10e005800f0052 0x20b44fc8a930455 0x27c4141891d03e2) (w 0x3c4f984f30c16 0xb142b6835d11fa 0x161c4e880bd0c9a 0x19346738094816b))))) (q (q (q (q (w 0x2563a1814d0992 0x2544ed86110625 0x15b4118409581be 0x11ec072c5bb0b8a) (w 0x4ec3a38027002a 0x339c0d8412389e6 0x2f4326858d0b12 0x48c308858713b6)) (q (w 0x339c4ff41378e02 0x193430e858d0b12 0x4dc4ea8a0f017a 0x73444787010246) (w 0x161c05a800f012a 0x2a4c6e54095858a 0x3c4f981cd09e6 0x2d647e853b058a))) (q (q (w 0x223c23d870101c9 0x9c06f8015039a 0x13cc290813b0e8e 0x13cc0294027816a) (w 0x73429d847080a7 0x14e01380b500a6 0x1b34174836f0ee5 0x9c0298a0f1202)) (q (w 0x10c04a82c5001e 0x2e01485210016 0x14343a281ad0535 0x2c4724027918e) (w 0x14e5328abe8087 0x126c79186c103e5 0xfc5578bd0812b 0x3c40d18e2b144a)))) (q (q (q (w 0x5fc71c83fb03c6 0xbac03f890d02b2 0x22fc23d8e971442 0x135c04a8f41002a) (w 0x163c596813f0b7a 0x2562c3820f09e2 0x4542cd86e51a45 0x22fa05ac4950982)) (q (w 0x31c03e80bd8602 0x16342c4811f0282 0x289438084f10ada 0x7d472740df813a) (w 0x32142408127117e 0x1adc05a80df0b7a 0x454512859b06e2 0x13c42608495013a))) (q (q (w 0x2d604a8927041e 0x14542df847b01c1 0xa1c24640df8e8a 0x15c06781550166) (w 0x62202bc09303aa 0x15c16d82f90692 0x1c0405e8a250126 0x15b42c680e108f6)) (q (w 0x28941b88095124e 0x15e278820f01be 0x1fac51f8eaf006d 0x16f424088bf1e8e) (w 0x1a1404a892700ae 0x13c410780df144a 0x16e03e805a80af 0x15b40708701017a)))))))) (q (q (q (q (q (q (q (w 0x2ce1b88927041e 0x2a6402885850819 0x2d445368e4f177e 0x22fc38081f50606) (w 0x15c05985bd0902 0x277406f8a2506e2 0x83c27889b3016a 0x27ec0218095124e)) (q (w 0x2ce00585210052 0x6d205ac00b18c2 0xb2413a80630b3a 0x2d403e80d30196) (w 0x83c7a08093002e 0x2cc51085890b1a 0x27ec290809501c2 0x5e00580430052))) (q (q (w 0x1cf43838a2f0825 0x2c6c3f5866d14ca 0x22fc0fa82eb0742 0x15b4070841b002e) (w 0x249c0c389b31432 0xa44fd8043012a 0x2c0598a210a42 0x28840448216802f)) (q (w 0x342e7823480c7 0x2e243df82270f52 0x1f541728b090562 0x2f1452d8d550572) (w 0x684095812706c6 0x58403180230222 0x28647a089cb1616 0x1d2404e85bd1442)))) (q (q (q (w 0x161c278820f0b7e 0x141c2c2819c801b 0x18e3358b010d1e 0x28440448aff090d) (w 0x49c26f84d700c6 0x28fc532886f14b6 0xbac1d087eb0fe2 0x1c4c00688bf03ea)) (q (w 0x61c4d98a190e92 0x2cc5108095124e 0x5c2de84610b7e 0x13c410780b50a42) (w 0x2c021802913f6 0x38c00f8014801b 0x92200bc7450586 0x27744638b19037a))) (q (q (w 0x37c2da858d0e8a 0x13c400b80e10caa 0x1aa416d822e803f 0x49c10540638caa) (w 0x10dc031801e8167 0x3840f685b50066 0x241c00b80df0e8a 0x15b4087401f89e2)) (q (w 0xce2c7892703e2 0x3c407e88c713b9 0x30c0d381b480c7 0x288427889dd092a) (w 0x49448640b5803e 0x3d0479186ef060e 0x7b40fc85bd117e 0x128c05984df00de))))) (q (q (q (q (w 0x14840318033016a 0x10c278800d120e 0x18e014800b13f6 0x13439f84470a55) (w 0x1fac3ce8a650392 0x221c07980f9031e 0x163c49381f10802 0x286401489fb0ada)) (q (w 0x18c512853d06de 0x136005800d120e 0x7e42de8481117d 0x14840268f4303da) (w 0x27ec02184f11432 0x241c0318a250052 0x382026c00b001a 0x272c1b7856d09a2))) (q (q (w 0x7b47a140bd9442 0x1343a480bd0b7e 0x28642908063144a 0x10c278800d120e) (w 0x2e014800b13f6 0x36540864f0145 0x2352014c2ef1e29 0x1c2c0064043963e)) (q (w 0x116c667404d9502 0x16242c684ba80c7 0x1d412f815a8147 0x2f60888e5b0282) (w 0x52065cb491729 0x1efa069c55f0a9a 0xa5a072c36b06f2 0x161c5e2410f8b0e)))) (q (q (q (w 0x47e2c383848223 0x33e2091c58707f1 0x161c75941258b0e 0x4de2c38ca48257) (w 0x110a09dc58706b1 0x161c602414d8b0e 0x56e2c383b882ab 0x41a0b0c587084d)) (q (w 0x161c03f41078b0e 0x32e38080ca80ff 0x156c01387450039 0x372403382a4804f) (w 0x6320bfc4951c16 0x379c0de418982aa 0x3724033818f9a8a 0x337424a86ef1c16))) (q (q (w 0xab2033c13f0982 0x5fc03341198232 0x277409f879919ba 0x3d0c0488927144a) (w 0x239450c84c116be 0x241c377836f03f6 0x2d2033c19b13f6 0x7c470140b58aa6)) (q (w 0x364c0618927144a 0x13c40058495034e 0x222061c6ef11ca 0x1f41838f410072) (w 0x7e416d88bf0066 0x2d443b98f2303da 0x30c4ee80fd0166 0x1bbc1b788e509e2)))))) (q (q (q (q (q (w 0x30fc48380670336 0x335c0c740339442 0xe62608cdd092a 0x69c0e381190311) (w 0x19e24a84c119ba 0xc0c07980f90f0d 0x95c51f80d90113 0x2d7c7128a6d0fd6)) (q (w 0xc0c1b789b30982 0x2392059c90703f6 0xfa05ac4a3016a 0x95c3ee876f0112) (w 0x2d6459f81f11132 0x2894181836f1e86 0x2c26080b50113 0x30e48389b31432))) (q (q (w 0x82445f8083124d 0x10e42c68c550fb2 0x2c3a2801f1ec6 0xdbc01989b31432) (w 0x22447284f1120e 0x1f3c51f87891ae6 0x277407e8e790f92 0x286400584c10186)) (q (w 0x27ec18189071366 0xe2041ca110166 0x13b403385db1b92 0x27743cc824d027e) (w 0x150c0488a6d124e 0xc0c37788e50982 0x20c1b780330073 0x22648389fb03f6)))) (q (q (q (w 0x7ec50c8f431449 0x226044890713f6 0x364c5128329124d 0x241c50c8495016a) (w 0x22404188e50dde 0x176c7b1801e8167 0xccc5ac824d144a 0x1f243b78a3f1132)) (q (w 0xc0c05989dd1cf2 0xcc472800b0106 0x7e044890706de 0x2272019c679015d) (w 0x8fa041ccd9023a 0x2a7c5e0823304e6 0x16bc42488410fba 0x22613f8bb901b6))) (q (q (w 0x284450c800b0982 0x70427689dd1396 0x2892057c8e5003e 0x130405780b384da) (w 0x2be47284ed13ba 0x2104339814315e1 0xdb41b282330d5a 0xfd454785a909c2)) (q (w 0x2d60fb857b0a86 0x2d44938617015d 0x26cc00584ed13ba 0x28444e588e51432) (w 0x33640b780b0815f 0x157c183807b00ea 0x80409f807902be 0x4545128b91124e))))) (q (q (q (q (w 0x1d600f88e5013a 0x249c13680891449 0x130403a89dd016a 0x239450c89b30016) (w 0x2bc30b89cb003e 0x27ec0cd89cb1422 0x57c1348e5a80f3 0x13c404a813f1e7a)) (q (w 0x226472801f041e 0x2240ac8b7900f5 0x83c09f858f165a 0x2264728079003e) (w 0x32a057c4f11109 0x3cf406f8a2506e2 0x57c0788e5b015e 0x7c10784f10016))) (q (q (w 0x156c06f40af91ca 0x6ec0a080ae8163 0x380c0fa88bf00fa 0x83c0588a250016) (w 0x249c00f88e509e2 0x1e40cd8089015f 0x1e64e58a110c2e 0x249c45f857b1f39)) (q (w 0x180a044c201041a 0x334088868112b2 0x97c03580ab0152 0x1bbc0ab8e5b07d2) (w 0x444542810e80d7 0x8e415b40a98052 0xa40548111058e 0x265444e40a98116)))) (q (q (q (w 0x165401a40b1819a 0x12740b780b107c6 0x22fc03980a9136a 0x28844fd86ef0322) (w 0x64445f40359772 0x2c6472800b00fa 0x1ac49381f703bd 0x1ae27689dd01e2)) (q (w 0x1aac07f80f707f9 0x150c2d78cd119c2 0xd449381f70af6 0x1e450c89b300d6) (w 0x2243a789cb08da 0x239400f84ed13ba 0x27ec51080b10016 0x130427689dd0166))) (q (q (w 0x22fa01ac9fb11ca 0x396c05e819100e6 0xd404480b102be 0x1e400f88e50016) (w 0x16aa01ac9fb1442 0x4fc49381f70af6 0x28842368035024e 0x27ec4e588e50016)) (q (w 0x336c0288ee0806b 0x29941d08a5b0666 0x212441f87f50fba 0xdb41b280db0b5e) (w 0x9fc01c8bb900a3 0x2c260826d144a 0xc0c2f6801f1432 0x13b44ee80791396))))))) (q (q (q (q (q (q (w 0x1ae01a89fb11ca 0x1fd43d1878f14ad 0x212407f80f7025e 0x3344670836d06ca) (w 0x15ec2a18a8f0b52 0x1ce0fb8a191366 0x13b44ee806b124e 0x27ec00f81870016)) (q (w 0x14401c406b91ca 0x249c5128dc904fe 0x1d44ee807304da 0x61c50c800b0982) (w 0xc0c37785ed003e 0x1ac03c88e51396 0x277201ac03513f6 0x2c276803980e6))) (q (q (w 0x4fc493801f030e 0x1d401c405191ca 0x14400f81870016 0x239401a813f124e) (w 0xe6630803593f6 0x12c2028c13f0105 0x130c1db88270076 0x1ef432782271226)) (q (w 0x13045038f3f0532 0xe401a80790016 0x2744ee87130382 0xee4fd88e5003e) (w 0xec4e586230069 0x1a1411280788077 0xe401a803b144a 0x1e4033843a8077)))) (q (q (q (w 0x272c01a803911ca 0x27740c38072806b 0x27ec00f800b006a 0x3cf201ac03b124e) (w 0x87425c403987c6 0x27742aa8115092a 0xd400f84f11396 0x163414a403b91ca)) (q (w 0xef2033c6ef07c6 0x2bfc5de814104f6 0x19c168889d07d2 0x281c79f85cd010e) (w 0x156c10784f10dde 0x108403c88e5003e 0x83c03c807f1442 0x1ae00f88e5006a))) (q (q (w 0x1f747c0812f0669 0xdc41818b591132 0x1fc49389b30016 0x239400f820f00f2) (w 0x208c07b861b006a 0x272c005806b144a 0x288461f803b1442 0x25401c8b2c8077)) (q (w 0x2bc03c801f11ca 0x9f201cc0350076 0x20e467482d9059e 0x3cf433c83e30b1a) (w 0x13c401d803900ae 0x1e400f88e5006a 0x238c007823c803f 0x154400a4035803e))))) (q (q (q (q (w 0x7a01cc58d0146 0x133a01ac035058a 0xee5968c47022e 0x15e1b8834d156d) (w 0xd201dc2090075 0x1ba01ac01f03a6 0x1ae07d88c3152e 0xfa039c00f1b4d)) (q (w 0x1dbc7c08a5b01ae 0x95c02f88990faa 0x67c380830316b2 0x13ac5498bfd06e2) (w 0x1436c85cf092a 0xf0446c800f11ba 0x1aa423c8e8080eb 0x244178800d045a))) (q (q (w 0x29e432783630222 0x1ac4738bb90e82 0x236436c84c104da 0x2d446288d50782) (w 0x234c46c807511aa 0x3c00288df11ba 0x234a006c09f0782 0x1824469406b8c2e)) (q (w 0x1d646d800f11ba 0x15c0e6400d801a 0x7c006803480f3 0xdc509400d8016) (w 0xdc6f08330806f 0x13cc342800f1526 0x2d7c480407f858a 0x79403c40839242)))) (q (q (q (w 0xd400682c500fe 0x12fa005c00b003e 0x2dfc09b400d8d72 0x7ec5568e26803f) (w 0x3b246a0884a806b 0x344644844b089a 0x1f405482ef04ba 0x18a409b80a5040e)) (q (w 0xd44838561022a 0x28444938127117e 0x11b41538e3b1f3a 0x15d447289cb0c1e) (w 0x2c4f68a2519fa 0x39fa03cc5a11442 0x96c23480f90e0e 0x389c01a806f1532))) (q (q (w 0x4b42ba81fb06de 0x39a01ace3b026a 0xfda037c1fd064e 0x1f244038319099a) (w 0x2dba03fc3d70516 0x216c31740898606 0x1fc04482590f66 0xf442e78025044e)) (q (w 0x118424b84bd076e 0x2d6c18282cd0116 0x1f400f82b90052 0x22fc16a813700b6) (w 0x93c3cc857500de 0x4b409380790d0a 0x4542b08e3b026a 0x241c1008a2519fa)))))) (q (q (q (q (q (w 0x26cc50c89cb006a 0x27b42d088ed124e 0x3b8200fc8e50016 0xa2c1d08bc105be) (w 0x212441f87f50fba 0xc1445f81fd01ce 0xd94637837500f6 0x15d400f836306da)) (q (w 0x158471d813500f2 0x8045128cfd022a 0x28644e58035120e 0x27b447689271366) (w 0x7e13388e50016 0xfc18d81350429 0x2294020876f1c76 0x7c1b88e7b1b3a))) (q (q (w 0x2c4f685750606 0x960858104803f 0x1dc4d740298142 0x16e2b081368083) (w 0x1982037c4791afd 0x1de0fd85370a12 0x24ac4a88f41090d 0x2aa203cc5530b8a)) (q (w 0x64c45f848f0482 0x28947a1817d03f2 0x288450c816900f2 0x241c0c589270412) (w 0x27ec27b800b13da 0x1d2203cc8e5003e 0x1c44ee80790352 0x288450c89b31396)))) (q (q (q (w 0x1e600f800b13da 0x5a42e2892b1aed 0x1ec70380c680ff 0x1d2402788371dce) (w 0x13dc107800b00fe 0x27ec03c89150aaa 0x27b42e588e5003e 0x277203cc9cb0016)) (q (w 0x272c03c807f80e2 0x2c4f68a191366 0x22647a892680f3 0x1f46ef8029060d) (w 0xa610484f705aa 0x7740538c710b79 0xb5403e8ddf0052 0x3d0c0fc88bf0902))) (q (q (w 0x286410481a5144a 0x7c4fd84f700f2 0x62c493408b91ca 0x22e00589ed0116) (w 0x2b842b48bcd0b79 0x83c27b814b007a 0xf608a89150aaa 0x1ec0eb849903d5)) (q (w 0x13dc01e8e07018e 0x239408a801f13f6 0x83c54d8a250112 0x2c4f6808b120e) (w 0x1e400f89fb11ca 0x28644d989cb00fe 0x7e133800b13da 0x5aa01ec1f91e85))))) (q (q (q (q (w 0x20140ba4079801e 0xb1203fc01f001e 0x22600f800f100a 0x238a03fc07f11a6) (w 0x7a03fc07f0112 0x2db401f4089853e 0x1f52045c30304a6 0x1b04077409180be)) (q (w 0x5204aca950aa6 0x3b040b4831f1822 0x6cc00f409f89ea 0x2a6102809e8147) (w 0x1584660838b048d 0x1fc327801f0e82 0x2c618889be815f 0x20ba059c00f1755))) (q (q (w 0x2d62c0867107b6 0x7a054c7470151 0xfcc5c4407980f2 0x3b4205ec303063a) (w 0x158409582f1009a 0x1fc16288c30db6 0xdc405e404d803e 0x4d43e4804d11ce)) (q (w 0x38ec01a828b025a 0x1416288df0aea 0x2c05b8079003e 0x7c3a08bfc809b) (w 0x1f2405e40c380fe 0x38ec145812d026a 0xf5c2ba807706e2 0x134061800b016e)))) (q (q (q (w 0x13600f81cb00f2 0x3bda03bc8ed1251 0x1e6026801f001e 0x296425b8c0f1add) (w 0x2bc2b0820102be 0xd409389010496 0x1403f87411c76 0x13e400580b7009a)) (q (w 0x7c0078a0b00f2 0x1fc342800f006e 0x13430b801f009a 0x3c7e089d4806b) (w 0x1d042b083fe80f3 0x45450983631606 0x20c27c8b910a86 0x7c00788dd1242))) (q (q (w 0x1e401a861700fe 0x2c05b804d003e 0x2c2ba80b6806b 0xb1401a88d2809b) (w 0x158447f4079803e 0x2f41b18b1115da 0x1bfc58487eb1c4e 0x2ea409687d5147e)) (q (w 0x2e8c71d833307ba 0x2c05b83030d0a 0x7c3a0807904a6 0x134051860b00fe) (w 0xd44e6803500f2 0x7c0078036809b 0x378401bc07f0d0a 0x26ec03c804d0e26))))))))) (q (q (q (q (q (q (q (q (w 0x39940274035806a 0x7b44618f43039a 0x2edc462809f0152 0x237c54a83d70d82) (w 0x2dc00782c511ba 0x2c1a1807f0e8e 0x1d1c6c6404d803e 0x1d1c04a81cc809f)) (q (w 0xd0c00f84f500fe 0x185c01b40798016 0x13403c87130107 0x1b14058404d806a) (w 0x234c54d81531c96 0xd0c27a807f039a 0x24203cc01f0016 0x2c438083330d8a))) (q (q (w 0x7c27a86db00fe 0xdc400583430606 0x224389803704a6 0xd6026803500f2) (w 0x7c46a80b30589 0x1c201ac0351376 0x7c16288df000a 0xde00580b7006a)) (q (w 0xdc05b80850105 0x234c01bc00b006a 0x1c601b80a2809b 0x3dc07f85390a55) (w 0xc0c0458057188a 0x2d400f804d058a 0xd412787010916 0xdc4e2800b016e)))) (q (q (q (w 0x2ec770400b80e2 0xd61c98a12803f 0xde484805511f5 0x21c3d7805d0029) (w 0x3b32026c6df0b9a 0x36a400540578d5a 0x274401689ce80bb 0xa2400a40718016)) (q (w 0x64069810f04c6 0x1d1414c801c80f3 0x17341918078803b 0x2a03cc6ef0a2e) (w 0x40a03fc0050a16 0x3943d482350002 0x239c0178701008a 0x1f743b787bd172a))) (q (q (w 0x2b74445887f044e 0x237446f805d0de6 0x1ef447340018016 0x187c000402f844e) (w 0x236a000c00b10a6 0x271c19082a1005e 0x222c440876f1486 0x4379836d00ba)) (q (w 0x340a000c00b11ba 0x1e401183631ad6 0x2f42ed84fd1d02 0x2ec12688c31b16) (w 0x23745e081631c4e 0x1dbc3ee87f500ba 0x128c43f8a651116 0x23640e288c50dc2))))) (q (q (q (q (w 0x3c446b88c711be 0x6002800b0002 0xbe1b681790739 0x4016801d11b1) (w 0x235c46e805d0de6 0x239a000c00b10a6 0x1bcc00280010d0e 0x1434340018016)) (q (w 0x4379844911ce 0x600586130016 0xd4202ec51706bd 0x18ac00040798aba) (w 0xc448040018016 0x7c5e040319426 0x9342b689e8803f 0x222c3ee8bc101d2))) (q (q (w 0x26ea041c87f14ca 0x279a042c9bd049e 0x9c4e4408982f6 0x9e4df88f71382) (w 0x234a045c28f1379 0x93c10f40018002 0x2564d4800a8123 0x27e19b80dd13dd)) (q (w 0x142a051c2d51bbd 0x7b460140a9800a 0x15b42e2869f05b6 0x5c23d86550436) (w 0x38c019801b002a 0x13c403f8cbb0e8a 0x2c6698e150002 0x2c310800b1c46)))) (q (q (q (w 0x27ac285809e802f 0xce00080050016 0x940c6868b0265 0xc8c24a810f034e) (w 0x145c27886e505f6 0x9637785cd0032 0xbec1a985890071 0x1cfc23d87528073)) (q (w 0x83c0088669002a 0x49c48485fb1e46 0x2f0452d80eb049a 0x1f743b78a6507d2) (w 0x1bcc445887f0106 0x9400e89df0606 0x1bbc00585cd0a2e 0x17ea008c00109e2))) (q (q (w 0x2ec1268131015a 0x1dbc532802f1782 0x222c43f87f50fba 0x17340088a150de6) (w 0x1cd2008c6ef0016 0x2e241b1835d0532 0x43c113876f0e1a 0x193c11d87bd1116)) (q (w 0x27f437980190dbe 0x1bbc03f801113f2 0x400585cd0066 0x1dd44904011802e) (w 0xc43a280e30076 0x283c278807f1426 0x2c00889f313ca 0x344c00f40118002)))))) (q (q (q (q (q (w 0x28fc53282e10d12 0xdbc3e48e3d0ee6 0x2a00bce7901fa 0x57a00ec011039e) (w 0x13645de810704f6 0x19c168801507d2 0x21c0268eed0b7a 0x83c03f89cd0dbe)) (q (w 0x1bbc2e680171a5e 0x26fc01c89bb138a 0x2c31280010d0a 0x189454e8095003a) (w 0x1774000800b0022 0x4600580110d0a 0x2c02a807f1975 0x2e400389b10022))) (q (q (w 0x5e00580110002 0x166448a8115093d 0x2ec6668f81111e 0x82409c87dd0052) (w 0x1fc37980771116 0x1437883230606 0x4402a85cf0172 0x2c00b82fb0002)) (q (w 0x7403f8dfc803b 0x76008800b00aa 0x1bcc0108687035d 0x1304005801d000a) (w 0x33ec036401d8022 0x2404290870503f2 0x12640eb84b900be 0xc1c03d88bb01aa)))) (q (q (q (w 0xf2c104813902be 0x21f4015892101e2 0x3c640f08a5d007e 0x1f743b78a430606) (w 0x1bcc44588810fea 0xdc400b85cf0dca 0xd450580050de2 0x2c00e835709ee)) (q (w 0x400880b90982 0xc6c10a831c802f 0x22dc08a805a803b 0x86000800b006e) (w 0x96276849509c5 0x944f78021180d 0xe8439f81fd0ada 0x7c15c82bb0582))) (q (q (w 0x2ec19e801d06ca 0x2994713802f0666 0x49c3fa87dd0ede 0x1bcc6eb888b10fe) (w 0x128c2f680170002 0x14285800b0606 0x5c1d2800b0bda 0x1a52010c00b0bda)) (q (w 0x140fd836f16be 0x4d400e40258606 0xe9c005402b8606 0x2c2f680a88063) (w 0x11402b89e28067 0x4a4113801f0f7a 0x2ec03881ef0986 0x2242b7802f0bfa))))) (q (q (q (q (w 0x1401981af010a 0x1dbc3ee87f510fe 0x1bcc4408a9f1116 0x842f680170b42) (w 0x189412a401f8016 0x6bc04281470016 0x2c010801f0066 0x842f68017005a)) (q (w 0x4e40af401f8016 0x15540eb8ee700f6 0x82437284f7022a 0x9940ca40218002) (w 0xb5409c813d014a 0x22cc03e80290146 0x245c01088f7007a 0x18842ee8613138a))) (q (q (w 0x7c378800111ea 0xc419b80170016 0x15400f883b0002 0xcec4f240178016) (w 0x5c017c00b003e 0x6dc1b8802a802f 0xc419b800714b6 0x1dbc3ee80011316)) (q (w 0x1bcc4408a431116 0x184c042402b8016 0x5c015800b006a 0x70c52d4017803e) (w 0x299407a8293119e 0x14a433887f50fba 0x371c445887f0a72 0x143798009160a)))) (q (q (q (w 0x9b43808e830606 0x2cfa004c3710016 0xc0c380834b0612 0x5c017402b86e2) (w 0xbe071803a802f 0xb469e809d1399 0x5c00f80010016 0x1304012800b0c26)) (q (w 0x2740164031802e 0x940188a131202 0x5c260801f0002 0x9c4e6402d8016) (w 0x4430686130c0e 0x2c00b84c1005a 0xba013c00b0eea 0x17744df89170e8a))) (q (q (w 0x184c54e8027139a 0x4005802d0022 0x9e00b84c1003e 0x59455f889b0039) (w 0xc0c1b882570bde 0x9b40cf80250152 0x9c00580170982 0x125408a893c803b)) (q (w 0x9400489ba804b 0x188469e89bf138a 0x443098a9d003e 0x400b84c10016) (w 0x1fac2f780528013 0xdc400488870a4a 0x2600b84c10022 0x229429c85290525))))))) (q (q (q (q (q (q (w 0x26ec03d80030056 0x44002802102de 0x5640f189c50982 0x163c104801f165a) (w 0x448b813f137e 0xa44594003802e 0x34f4516803d1376 0x163c0ac81850006)) (q (w 0x245c596813f0412 0x18842ee89bf138a 0x181c3098e830012 0x1bc4000801d0022) (w 0x2c00b84c1003e 0x99a000c0270e02 0x6000800b0de2 0xe6c48d331c95))) (q (q (w 0x261ba81810029 0x632005c00105e5 0x1bbc0d383e31af2 0x44646800a8023) (w 0xbfc138842d00f2 0x5e00084ed092a 0x2a00ec0010189 0xbfc0088a1114c2)) (q (w 0x13b424a842d00f2 0x9c400b8001003a 0xe2472340178002 0xe24025401f8002) (w 0x22a010c001003e 0x5c13884a3062a 0x3144e540258002 0x19ec75240278002)))) (q (q (q (w 0x494100810d0d82 0x400f85610712 0x1f143fa8ece803f 0x10e41b983671092) (w 0x1e426a84e10b52 0x285a014c1fb0a42 0x19ec3f585b90d5a 0x48c7128d071532)) (q (w 0x40fd857506c6 0xdcc1b38d268057 0x227408785350a4e 0x1c2c3868bc91532) (w 0xa401587350dfe 0xf1400f890703f6 0x173414287bd1226 0x15d40028a11124e))) (q (q (w 0x844476864f0d0a 0x2c1f680271f82 0x2bea00fc01d0002 0x11b421a890703f6) (w 0x272c510874f05d2 0x7c2ba85a10016 0x7e00080c50002 0x12aa013c44f1c0d)) (q (w 0x24d42e5401f803e 0x3428081610042 0x2e0c0018d891c96 0x7c19b84f70aa6) (w 0x9400084ab0236 0xe0008271002e 0x43c006c0010615 0x145c00c82f719ce))))) (q (q (q (q (w 0xfb437785cd050a 0xc47340178002 0x235c00b84928033 0xc00c8da900aa) (w 0x17402c87bc803f 0x86000864f0dde 0x7c00c8cb1191a 0x22c315801e804b)) (q (w 0x7e01280190946 0x2394012c0010101 0xae00f80030053 0x272c00c80211fb9) (w 0x7c630802b003e 0x2a4c40240218056 0x64010800f09d6 0x5b47d340218056))) (q (q (w 0xc472402b8002 0x3f041a1401f803e 0x3c46e88d3009e 0x1cc471402d804a) (w 0xc0648025005a 0xe0108019003e 0x6600083811041 0x5c179849311c9)) (q (w 0x417988d6802f 0x36a40008017003f 0x43a00bc00b11ca 0x230c15c8121096a) (w 0x2d744b883770f8a 0x23740a783230c86 0xa7451786130b02 0x21fc3fa8a4314ca)))) (q (q (q (w 0x1bcc6e3888b1102 0x1c041f6868511a6 0x36a4000800302da 0x5e00b800b11ca) (w 0x6340aa801119cd 0xfc42768495034e 0x742008c00105fe 0x5c29f8011191a)) (q (w 0x8600085328023 0x5cc5ad82fd032d 0x81c56f8bcb030a 0x41228c48805b) (w 0xccc1c78ef0805f 0x56c2dc864302e2 0x3f1403183e70d3e 0x16843a5800908f2))) (q (q (w 0x11846b840098e26 0x2d6c13783b70b3a 0xe742f3867b04c2 0x241b1832b023e) (w 0x272c00183ed005a 0x63405085cd040e 0x46c0108041005e 0x28444838fdf0002)) (q (w 0x202c4228fc11aa2 0x49c3fa87dd1486 0x228c4e58927117e 0x3a74452889f1142) (w 0x15d473d83a702ce 0x3a8a004c00311da 0x37dc21480218d8a 0xfb40eb85551dce)))))) (q (q (q (q (q (w 0x464685cd09ee 0xb6c03788b2805b 0x14846288c4f03f2 0x245c10485910b7a) (w 0xb447b8caf0552 0x18ac6468679050a 0xcbc00a871308ea 0xc27b811b0d16)) (q (w 0x2405c8cb10002 0x10a40108160805b 0x173427b85551dce 0x7e462840218002) (w 0x612017c00306ee 0x29c037869b004e 0x16f4290802f117e 0x249c1048ae10b86))) (q (q (w 0x8448383770552 0x28442e68679050a 0x5400184750c2e 0x13dc08d868b065e) (w 0xb44e580090172 0x155449540218002 0x22fa013c4f7041e 0x170c2908f41005e)) (q (w 0x249c1048ae11256 0x9c48383770552 0x1c4c01680210e92 0x1a2c19780150006) (w 0x2405c84f70236 0x386c00b80110002 0x7fc5174003802e 0x263808ecf1a16)))) (q (q (q (w 0x400180c511a5 0x3c0628ef68023 0x4400180250002 0xfb43cd80488007) (w 0x2a5c1cf40118002 0x1b2400883630712 0x46000864f1a92 0x10c089833f17d1)) (q (w 0x2a7c521801106d2 0x1bcc44588810fea 0xc17988e511aa 0x2f92008c00102da) (w 0x5e008800105e6 0x2408085a50b6d 0x28bc39d829d0cd2 0x17b434280030e02))) (q (q (w 0x1fd41b48c8d0002 0x29944408a431116 0x2600086f310fe 0x19440878f7300a1) (w 0x8dc1f68db7096a 0xa1428b86ef0b9a 0x2345b040218002 0x2afc5e5889f19b2)) (q (w 0x17fc334867b00c2 0x9140c683e91d46 0x28442e686ef0042 0x4fc20f82010c2e) (w 0xfd45be8927120e 0x27744e5852f0e02 0xc1f683690012 0x8600080170b42))))) (q (q (q (q (w 0x3232013cd2b021d 0x432783ed1b6e 0x19ec0918026805b 0x323414c82f5004f) (w 0x24327802d0486 0x26000800307da 0xa6417a8285004d 0x843278a611422)) (q (w 0x5c00183ed0012 0x2b6c5f440098002 0xfb41b4808d0a5e 0x452185a10006) (w 0x5c004857e8043 0x15dc20e80be8013 0xd9c2d785791a8e 0x14c455d8ebb1c3a))) (q (q (w 0x2a5c461839f1d9e 0x2a7c44587f511be 0x211443f8a651102 0x19ec09240279112) (w 0x84740864f05ea 0x185446e8517050a 0x27dc45380270406 0x222c44088c50fea)) (q (w 0x237c46b86f30ade 0x1a1400488e511aa 0x5c002800307da 0x32c400b40098002) (w 0x5c0048c610012 0x18541d282a28013 0xc26083a7035e 0x952008c0090022)))) (q (q (q (w 0xc1d381af0c4e 0x24008800b0982 0x441d380908023 0x14bc0c140118012) (w 0xc00889dd049e 0x23c2f140098012 0x4600083ed0bce 0x5e000800316d5)) (q (w 0x8600080c50011 0x185c00080810011 0x234c004800f11ba 0x1f5470b40098042) (w 0x41f68011065a 0x400183ed1bf6 0xc17988d48043 0x19404240278002))) (q (q (w 0x43c33d82f501ba 0xc1b487450032 0x9a016c001050a 0xc00b89dd197a) (w 0x6c23a8012802f 0x2c46c87450056 0xcb2009c0010012 0x4186401b8002)) (q (w 0xae00083ec804f 0x912017c00106fd 0x419540318002 0xd6000811e8067) (w 0x42201bc0010245 0x471440398002 0xf600081008077 0xa1201fc00106d1)))))))) (q (q (q (q (q (w 0x411b40418002 0x600082f48087 0x11a022c5dd1441 0x2446c802b1bde) (w 0x1c01440478016 0x2c46c804711ae 0x2982014c0170012 0x1ac0148615003a)) (q (w 0xb1402240298052 0xad401488e30bda 0xdc64f40298052 0xa64334867b0e76) (w 0xc015864f0002 0x3415c810e8003 0x25c400a87c5006f 0x111401e86430ca2))) (q (q (w 0x371c517829d0cd2 0x2994000803f0e02 0x220443f87f51486 0x1bbc4fd86f31116) (w 0x3c2e680410a2e 0xac4f989f90686 0x601480090006 0x43a004c02d1919)) (q (w 0xc020803d0cf6 0x284400488dc805b 0x30400c83c1005a 0x93c32780130e8a) (w 0x17340a44009807e 0x5dc00a40138dde 0x35d46488093031a 0x1bbc2788ddf019e)))) (q (q (q (w 0x53200cc481041e 0x6404b858f068e 0x13c416d82e71166 0x52016c0430dde) (w 0x19a4791803d0ca2 0xc13b8acf024e 0x51201fc6ef0a2e 0xbc00a8b61085e)) (q (w 0x22cc00c815b001a 0xac04b891703ea 0x10c37785170b9a 0x534018809a801b) (w 0x13c409f858f1b92 0xfa00cc6ef0a2e 0x1734278802d001a 0xc92006c0190a2e))) (q (q (w 0x3465788f70a76 0x4c3158019122e 0x2c3898701191a 0x5c01480010012) (w 0x34109801e801b 0x3600b8001000e 0x1bbc0c681411d69 0x316c34c85bc8027)) (q (w 0x2bfc6db809b01c2 0x64278802b0062 0xf0428b8f3d041e 0xe424e8a52803f) (w 0x10c00f8013004e 0x249c63c8907041e 0x28442e686ef0032 0x1c4c01583c109e2))))) (q (q (w 0x6fc0198db68027 0x3cf43288b610866 0x74508802b0132 0x63200cc043041e) (w 0x1b140218e0718ea 0x1a5c2de401f8d8e 0x646368ba10b16 0x7450885cd1e7a)) (q (w 0xc40104027841e 0x7a40f381390356 0x93413e8521059a 0x17ec75185bd08ae) (w 0x11d433c85911542 0x17340098713004e 0x83c00e8a110082 0x43))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,15369764976),(1,1876181),(2,67),(3,123703179010133),(4,8892362091546052182101),(5,1253416),(6,1085493414546317424),(7,2040039),(8,126038966321514534566330453),(9,4888627759028055418731248061562965),(10,14631420108),(11,1876052),(12,4888627759028166337904064970293350),(13,1098981675118133396),(14,2039961),(15,614092916521681584404271497336),(16,22473275225495092325825479425678514612546893946921),(18,2039848),(20,15368847463),(21,2007269),(24,15369281669),(26,12685000861),(27,74357940935341591244406831),(29,3210030721795574898692),(30,72846562344937014544752852),(32,132506655170733),(33,10537345173),(52,33854018585804027250221100),(58,16711975064),(91,14362280022),(118,74357940935338842264133787),(135,12483674284),(157,596755108650574818371668418696),(236,1117016413249921109),(249,9224385467181551575197),(276,9150598488138068394000),(318,95668719894569),(334,1711543788650840109),(423,9150598488138068492316),(470,216060880781411),(481,68725181382685),(651,1085494519158989007),(732,9150657026130956328999),(757,126451421085737),(827,13503521126143398363182),(1018,3547457),(1065,15302066297),(1098,15301812265),(1208,208915598770235),(1260,1711436585126027349),(1303,25636610142),(1313,3416445),(1330,3383679),(1360,9076883578784258318534),(1375,25636610158),(1400,262470492037476332793191841836),(1452,208915598639164),(1485,391858252255903766),(1524,208915598770268),(1533,4949474988139360190908788021829652),(1547,1860055372158091323),(1553,27917778992),(1590,9076870067985174937806),(1624,16107118633),(1652,72846562295392469364818062),(1748,16107372665),(1755,1099008066954502308),(1763,8389599342),(1825,29058629680),(1950,9150598491985956544632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2639297 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x6c00883631845 0x9ac1f3801f0062 0x10c2e6802b0b72 0xf9c67440278d8e) (w 0xb62c886790156 0x2fec3ea803b0671 0x7c01180310022 0x16f42908027005a)) (q (w 0x6423a86790b22 0x8436086c503e6 0x1c042e680050056 0x2c0ec820f030e) (w 0x62008c01d1422 0x6636086c503e6 0x8a444c82e71c85 0x190c1b1813b0e2e))) (q (q (w 0x36dc00d815102ba 0x64016801f0062 0x1c04001802b0d8e 0x66021801d1422) (w 0x43c01a80ed0371 0xac79e8c6d0cf6 0x6e02085cd0006 0xb340f481271735)) (q (w 0xf4c22b824d04fa 0x1644550802d0bf6 0x4400c801b0cf2 0x122c107804303b2) (w 0x74508800b0b9a 0xeb460b40118026 0x160433b806910c6 0x22445328a2f157e)))) (q (q (q (w 0xf0c5ac82dd05c6 0x441a7853b06ee 0x122c00185cf0016 0x5c0048013016e) (w 0x34000801d0052 0x14e401b8af0801b 0x2fa44ec8971002a 0x28bc3218651088a)) (q (w 0x290c532803d053a 0x220443f86690fea 0xac3798dc71116 0x1042e680050006) (w 0x235c37785170e02 0x237400788e5000e 0x5c004800d11be 0x2a000c0010052))) (q (q (w 0x3c51088e31962 0x60008029141e 0x2c6d440038c4e 0x2392002c0010d0a) (w 0x1600280250016 0x17ac00040038006 0x3c4e54007800a 0x143148003000e)) (q (w 0x225400540018002 0xe00088530002 0x239450386230015 0xe00189cb0002) (w 0x74001400580ea 0x1000a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h27 h28 h32 h44 h52 h58 h59 h63 h64 h92 h100
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u91 := (R u27 Z1341 27)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2639297 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z804,Z4142,Z804,Z804⟩,(R u37 Z1879 37),(R Z2645 u116 116)⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,(R u21 Z1046 21),Z2057,(R Z2856 u127 127)⟩,⟨⟨(R Z480 u12 12),Z3954,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1235,(R Z2274 u100 100),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z668 u69 69),Z4040,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1533,(R u63 Z2399 63),Z3420⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3708,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4162,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 Z1910 37),(R u52 Z2662 52)⟩,⟨⟨Z331,Z3883,Z331,Z331⟩,(R u21 Z1083 21),Z2112,(R Z2907 u116 116)⟩,⟨⟨Z504,Z3974,Z504,Z504⟩,(R (R Z1314 u28 28) u58 58),Z2329,Z3194⟩,⟨⟨Z700,Z4086,Z700,Z700⟩,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2435,Z3465⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,Z925,(R u37 Z1970 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z389,Z3916,Z389,Z389⟩,(R u21 Z1142 21),Z2170,(R u121 Z2935 121)⟩,⟨⟨Z547,Z3997,Z547,Z547⟩,(R u92 Z1440 92),Z2353,Z3301⟩,⟨⟨Z724,(R Z4106 u100 100),Z724,Z724⟩,Z1732,Z2485,Z3522⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,Z981,Z2011,Z2799⟩,⟨⟨(R u65 Z434 65),(R Z3935 u12 12),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1191 32),Z2219,(R u121 Z2978 121)⟩,⟨⟨Z618,Z4021,Z618,Z618⟩,Z1496,Z2374,Z3326⟩,⟨⟨Z771,Z4124,Z771,Z771⟩,Z1791,(R Z2588 u116 116),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3653,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z810,Z4146,Z810,Z810⟩,(R u101 Z1890 101),(R u52 Z2650 52)⟩,⟨⟨(R Z271 u5 5),Z3863,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1062 85),Z2064,(R u52 Z2866 52)⟩,⟨⟨Z488,Z3959,Z488,Z488⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2291 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z672,Z4044,Z672,Z672⟩,Z1545,Z2409,Z3428⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,Z894,(R u101 Z1933 101),(R u52 Z2666 52)⟩,⟨⟨Z343,Z3896,Z343,Z343⟩,(R u85 Z1105 85),(R (R Z2138 u44 44) u58 58),(R Z2911 u116 116)⟩,⟨⟨(R u27 Z524 27),Z3979,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1319,Z2335,Z3200⟩,⟨⟨Z706,Z4090,Z706,Z706⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2458 u44 44) u64 64),Z3491⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R u1 Z90 1),(R u1 Z90 1)⟩,Z932,Z1983,Z2768⟩,⟨⟨Z400,(R Z3921 u12 12),Z400,Z400⟩,(R u85 Z1158 85),(R (R Z2193 u44 44) u59 59),(R u121 Z2939 121)⟩,⟨⟨Z593,Z4001,Z593,Z593⟩,(R u21 Z1452 21),Z2359,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R Z748 u31 31),(R Z4110 u100 100),(R Z748 u31 31),(R Z748 u31 31)⟩,Z1757,(R u57 Z2490 57),Z3563⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,Z990,Z2022,Z2806⟩,⟨⟨(R u65 Z446 65),Z3940,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1200 32),Z2250,(R u121 Z2982 121)⟩,⟨⟨(R Z642 u5 5),Z4025,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u32 Z1504 32),Z2379,Z3331⟩,⟨⟨Z775,Z4128,Z775,Z775⟩,Z1811,Z2592,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z818,Z4151,Z818,Z818⟩,(R u101 Z1895 101),(R u52 Z2654 52)⟩,⟨⟨Z287,Z3873,Z287,Z287⟩,(R u85 Z1068 85),(R u57 Z2076 57),Z2887⟩,⟨⟨Z496,Z3964,Z496,Z496⟩,(R Z1282 u91 91),(R u101 Z2310 101),(R Z3155 u127 127)⟩,⟨⟨Z683,Z4048,Z683,Z683⟩,(R Z1550 u96 96),Z2417,Z3446⟩⟩,⟨⟨⟨Z61,Z3724,Z61,Z61⟩,Z901,(R u101 Z1937 101),Z2700⟩,⟨⟨(R Z349 u69 69),Z3904,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1110 85),(R (R Z2143 u44 44) u58 58),(R u57 Z2927 57)⟩,⟨⟨Z530,Z3984,Z530,Z530⟩,(R (R (R u27 Z1362 27) u28 28) u31 31),Z2342,Z3207⟩,⟨⟨Z715,Z4096,Z715,Z715⟩,(R u101 (R u65 Z1698 65) 101),Z2465,Z3505⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u27 Z944 27),(R u101 Z1988 101),Z2791⟩,⟨⟨Z404,(R Z3927 u12 12),Z404,Z404⟩,(R u85 Z1168 85),Z2198,(R u121 Z2943 121)⟩,⟨⟨(R u92 Z601 92),Z4009,(R u92 Z601 92),(R u92 Z601 92)⟩,(R u85 Z1478 85),Z2366,Z3317⟩,⟨⟨Z753,Z4115,Z753,Z753⟩,(R Z1761 u100 100),(R u52 Z2542 52),Z3570⟩⟩,⟨⟨⟨Z172,Z3830,Z172,Z172⟩,(R Z1010 u28 28),Z2031,(R u63 Z2823 63)⟩,⟨⟨Z459,Z3944,Z459,Z459⟩,Z1215,Z2256,Z3052⟩,⟨⟨Z647,Z4029,Z647,Z647⟩,(R u32 Z1513 32),(R u63 Z2385 63),Z3341⟩,⟨⟨(R u32 Z780 32),Z4133,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u52 Z1821 52),(R u52 Z2604 52),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4156,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u101 (R Z1904 u69 69) 101),(R u52 Z2658 52)⟩,⟨⟨(R Z296 u69 69),Z3879,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1077 21),(R u121 Z2100 121),Z2899⟩,⟨⟨Z500,Z3970,Z500,Z500⟩,(R Z1309 u28 28),(R u101 Z2317 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z694,Z4082,Z694,Z694⟩,(R u32 Z1620 32),(R Z2431 u127 127),Z3456⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3749,(R u65 Z66 65),(R u65 Z66 65)⟩,Z921,Z1958,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z375,Z3910,Z375,Z375⟩,Z1129,Z2166,(R u121 Z2931 121)⟩,⟨⟨Z539,(R Z3993 u100 100),Z539,Z539⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2346,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z720,Z4100,Z720,Z720⟩,Z1723,Z2472,Z3515⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,Z959,(R u101 Z1998 101),Z2795⟩,⟨⟨(R u1 Z411 1),(R Z3931 u12 12),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1180,Z2214,(R u121 Z2974 121)⟩,⟨⟨(R u92 Z608 92),Z4013,(R u92 Z608 92),(R u92 Z608 92)⟩,(R u85 Z1487 85),Z2370,Z3321⟩,⟨⟨Z765,Z4119,Z765,Z765⟩,Z1774,(R u52 Z2553 52),Z3577⟩⟩,⟨⟨⟨Z179,Z3840,Z179,Z179⟩,(R u92 Z1026 92),Z2047,Z2838⟩,⟨⟨Z476,Z3950,Z476,Z476⟩,Z1224,Z2265,(R u92 Z3091 92)⟩,⟨⟨Z657,Z4036,Z657,Z657⟩,Z1518,(R u63 Z2390 63),Z3403⟩,⟨⟨(R u32 Z791 32),Z4137,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u37 Z1873 37),(R Z2641 u116 116),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z805,Z4143,Z805,Z805⟩,(R u37 Z1882 37),Z2646⟩,⟨⟨Z261,Z3860,Z261,Z261⟩,(R u21 Z1050 21),(R Z2058 u100 100),(R Z2858 u127 127)⟩,⟨⟨(R Z481 u12 12),Z3956,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2275 u100 100),(R u57 Z3111 57)⟩,⟨⟨(R Z669 u69 69),Z4041,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1536,(R u63 Z2401 63),Z3424⟩⟩,⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨(R u85 (R u65 Z873 65) 85),Z4163,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u37 Z1911 37),(R u52 Z2663 52)⟩,⟨⟨Z333,Z3885,Z333,Z333⟩,(R u21 Z1085 21),Z2117,(R Z2908 u116 116)⟩,⟨⟨Z506,Z3976,Z506,Z506⟩,(R u92 Z1315 92),Z2330,Z3197⟩,⟨⟨Z703,Z4087,Z703,Z703⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2437,Z3467⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,Z927,(R u37 Z1971 37),Z2753⟩,⟨⟨Z392,(R Z3918 u12 12),Z392,Z392⟩,(R u21 Z1145 21),Z2183,(R u121 Z2936 121)⟩,⟨⟨Z551,Z3998,Z551,Z551⟩,(R (R u92 (R Z1441 u91 91) 92) u96 96),Z2354,Z3302⟩,⟨⟨Z725,(R Z4107 u100 100),Z725,Z725⟩,Z1735,Z2486,Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z983 u91 91),Z2016,Z2802⟩,⟨⟨(R u65 Z437 65),(R Z3936 u12 12),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1193 32),Z2220,(R u121 Z2979 121)⟩,⟨⟨Z621,(R Z4022 u100 100),Z621,Z621⟩,Z1500,Z2375,Z3327⟩,⟨⟨Z772,Z4125,Z772,Z772⟩,Z1808,(R Z2589 u116 116),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3654,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z812,Z4148,Z812,Z812⟩,(R u101 Z1891 101),(R u52 Z2651 52)⟩,⟨⟨Z284,Z3864,Z284,Z284⟩,(R u85 Z1064 85),(R u57 Z2067 57),Z2869⟩,⟨⟨Z489,Z3961,Z489,Z489⟩,(R u121 Z1268 121),Z2299,(R u121 Z3137 121)⟩,⟨⟨Z675,Z4045,Z675,Z675⟩,Z1546,Z2412,Z3430⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R u1 Z43 1),(R u1 Z43 1)⟩,Z897,(R u101 Z1934 101),(R u52 Z2667 52)⟩,⟨⟨Z344,Z3897,Z344,Z344⟩,(R u85 Z1107 85),(R (R Z2140 u44 44) u58 58),(R u57 Z2923 57)⟩,⟨⟨Z525,Z3981,Z525,Z525⟩,(R u92 Z1325 92),Z2339,Z3204⟩,⟨⟨Z707,Z4091,Z707,Z707⟩,(R u37 (R u1 Z1677 1) 37),(R Z2459 u64 64),Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R u1 Z92 1),(R u1 Z92 1)⟩,Z934,(R u101 Z1985 101),Z2776⟩,⟨⟨Z401,(R Z3922 u12 12),Z401,Z401⟩,(R u85 Z1159 85),(R (R Z2194 u44 44) u59 59),(R u121 Z2940 121)⟩,⟨⟨(R u92 Z594 92),Z4002,(R u92 Z594 92),(R u92 Z594 92)⟩,(R u21 Z1456 21),Z2361,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R Z749 u31 31),(R Z4111 u100 100),(R Z749 u31 31),(R Z749 u31 31)⟩,Z1758,Z2511,Z3564⟩⟩,⟨⟨⟨Z139,Z3824,Z139,Z139⟩,(R u52 Z996 52),Z2024,(R u63 Z2811 63)⟩,⟨⟨(R u65 Z449 65),Z3941,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1202 32),Z2252,(R u121 Z3027 121)⟩,⟨⟨(R Z643 u5 5),Z4026,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1507,Z2381,Z3333⟩,⟨⟨Z776,Z4129,Z776,Z776⟩,(R Z1812 u100 100),(R Z2593 u116 116),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z821,Z4152,Z821,Z821⟩,(R u101 Z1896 101),(R u52 Z2655 52)⟩,⟨⟨Z288,Z3874,Z288,Z288⟩,(R u85 Z1069 85),(R u57 Z2080 57),Z2888⟩,⟨⟨Z497,Z3967,Z497,Z497⟩,Z1288,(R u101 Z2311 101),Z3158⟩,⟨⟨Z684,(R Z4079 u100 100),Z684,Z684⟩,(R (R (R Z1601 u91 91) u96 96) u127 127),Z2421,Z3449⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,Z903,(R u101 Z1938 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z352 u69 69),(R Z3906 u100 100),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1111 85),Z2152,(R u57 Z2928 57)⟩,⟨⟨(R u27 Z531 27),Z3989,(R u27 Z531 27),(R u27 Z531 27)⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2343,Z3208⟩,⟨⟨Z717,Z4097,Z717,Z717⟩,(R u101 (R u65 Z1703 65) 101),Z2466,Z3506⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3776,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u27 Z945 27),(R u101 Z1995 101),Z2792⟩,⟨⟨Z405,(R (R Z3928 u12 12) u100 100),Z405,Z405⟩,(R u85 Z1169 85),Z2201,(R u121 Z2944 121)⟩,⟨⟨(R u92 Z603 92),Z4010,(R u92 Z603 92),(R u92 Z603 92)⟩,(R u85 Z1481 85),Z2367,Z3318⟩,⟨⟨Z761,Z4116,Z761,Z761⟩,Z1765,(R u52 Z2544 52),Z3572⟩⟩,⟨⟨⟨Z173,Z3832,Z173,Z173⟩,(R u92 Z1017 92),Z2032,(R u63 Z2824 63)⟩,⟨⟨Z465,Z3947,Z465,Z465⟩,Z1218,Z2259,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z648,Z4030,Z648,Z648⟩,(R u32 Z1514 32),Z2387,Z3378⟩,⟨⟨Z781,Z4134,Z781,Z781⟩,(R u52 Z1824 52),Z2613,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4157,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1905,(R u52 Z2659 52)⟩,⟨⟨(R Z298 u69 69),Z3880,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1078 21),(R u121 Z2102 121),Z2900⟩,⟨⟨Z501,Z3971,Z501,Z501⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2320 101),(R Z3182 u64 64)⟩,⟨⟨Z697,Z4083,Z697,Z697⟩,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R Z2432 u127 127),Z3458⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,(R u65 Z67 65),(R u65 Z67 65)⟩,Z922,(R u37 Z1959 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z376,Z3911,Z376,Z376⟩,(R u21 Z1130 21),Z2167,(R u121 Z2932 121)⟩,⟨⟨Z542,(R Z3994 u100 100),Z542,Z542⟩,(R u92 Z1434 92),Z2348,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z721,(R Z4103 u100 100),Z721,Z721⟩,Z1726,Z2482,Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,Z968,(R u101 Z1999 101),Z2796⟩,⟨⟨(R u1 Z417 1),(R Z3932 u12 12),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,Z2215,(R u121 Z2975 121)⟩,⟨⟨(R u92 Z610 92),Z4014,(R u92 Z610 92),(R u92 Z610 92)⟩,(R u85 Z1488 85),Z2371,Z3322⟩,⟨⟨Z767,Z4120,Z767,Z767⟩,Z1782,(R u52 Z2557 52),Z3578⟩⟩,⟨⟨⟨Z181,Z3841,Z181,Z181⟩,(R u92 Z1029 92),Z2051,Z2839⟩,⟨⟨Z477,Z3951,Z477,Z477⟩,Z1227,Z2268,(R u92 Z3097 92)⟩,⟨⟨Z660,Z4037,Z660,Z660⟩,Z1519,(R u63 Z2392 63),Z3412⟩,⟨⟨(R u32 Z793 32),Z4138,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u37 Z1874 37),(R Z2642 u116 116),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z807,Z4144,Z807,Z807⟩,(R u37 (R Z1888 u5 5) 37),(R u52 Z2648 52)⟩,⟨⟨Z262,Z3861,Z262,Z262⟩,(R u21 (R Z1059 u5 5) 21),(R Z2059 u100 100),Z2859⟩,⟨⟨(R Z483 u12 12),Z3957,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u57 Z1242 57),Z2276,(R u57 Z3112 57)⟩,⟨⟨(R Z670 u69 69),Z4042,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1543,(R u63 Z2402 63),Z3425⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4165,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u37 Z1913 37),(R u52 Z2664 52)⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,(R u85 Z1103 85),Z2124,Z2909⟩,⟨⟨Z510,Z3977,Z510,Z510⟩,(R u92 Z1316 92),Z2332,Z3198⟩,⟨⟨Z704,Z4088,Z704,Z704⟩,Z1659,Z2439,Z3471⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,Z929,(R u37 Z1972 37),Z2764⟩,⟨⟨Z395,(R Z3919 u12 12),Z395,Z395⟩,(R u85 Z1156 85),Z2188,(R u121 Z2937 121)⟩,⟨⟨Z556,Z3999,Z556,Z556⟩,(R (R u92 (R Z1442 u91 91) 92) u96 96),Z2356,Z3304⟩,⟨⟨Z731,(R Z4108 u100 100),Z731,Z731⟩,Z1755,Z2487,Z3525⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z988 u91 91),Z2017,Z2803⟩,⟨⟨(R u65 Z440 65),(R Z3937 u12 12),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1197 32),Z2221,(R u121 Z2980 121)⟩,⟨⟨Z622,Z4023,Z622,Z622⟩,(R u32 Z1501 32),Z2376,Z3328⟩,⟨⟨Z773,Z4126,Z773,Z773⟩,Z1809,(R Z2590 u116 116),Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3658,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z814,Z4149,Z814,Z814⟩,(R u101 Z1892 101),(R u52 Z2652 52)⟩,⟨⟨Z285,Z3866,Z285,Z285⟩,(R u85 Z1065 85),(R u57 Z2070 57),(R u52 Z2872 52)⟩,⟨⟨Z491,Z3962,Z491,Z491⟩,(R u121 Z1271 121),(R u101 Z2304 101),(R u121 Z3138 121)⟩,⟨⟨Z677,Z4046,Z677,Z677⟩,(R Z1547 u96 96),Z2413,Z3441⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R u1 Z44 1),(R u1 Z44 1)⟩,Z898,(R u101 Z1935 101),(R u52 Z2668 52)⟩,⟨⟨Z346,Z3900,Z346,Z346⟩,(R u85 Z1108 85),(R (R Z2141 u44 44) u58 58),(R u57 Z2924 57)⟩,⟨⟨(R u27 Z528 27),Z3982,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1339,Z2340,Z3205⟩,⟨⟨Z709,Z4092,Z709,Z709⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2460 u44 44) u64 64),Z3500⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3769,(R u1 Z99 1),(R u1 Z99 1)⟩,Z936,(R u101 Z1986 101),Z2777⟩,⟨⟨Z402,(R Z3923 u12 12),Z402,Z402⟩,(R u85 Z1166 85),(R (R Z2195 u44 44) u59 59),(R u121 Z2941 121)⟩,⟨⟨(R u92 Z597 92),Z4004,(R u92 Z597 92),(R u92 Z597 92)⟩,(R Z1470 u31 31),Z2362,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z751,(R Z4112 u100 100),Z751,Z751⟩,(R Z1759 u100 100),(R u121 Z2516 121),Z3566⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,(R u52 Z1002 52),Z2028,(R u63 Z2814 63)⟩,⟨⟨(R u65 Z450 65),Z3942,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1205,Z2253,(R u121 Z3028 121)⟩,⟨⟨(R Z644 u5 5),Z4027,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u32 Z1511 32),Z2382,Z3337⟩,⟨⟨Z777,Z4130,Z777,Z777⟩,(R Z1813 u100 100),Z2594,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z824 u96 96),Z4154,(R Z824 u96 96),(R Z824 u96 96)⟩,(R u101 Z1898 101),(R u52 Z2656 52)⟩,⟨⟨Z290,Z3875,Z290,Z290⟩,(R u85 Z1073 85),(R u121 Z2093 121),Z2889⟩,⟨⟨Z498,Z3968,Z498,Z498⟩,Z1294,(R u101 Z2313 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z690,(R Z4080 u100 100),Z690,Z690⟩,(R (R (R Z1602 u91 91) u96 96) u127 127),Z2426,Z3452⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3742,(R u65 Z64 65),(R u65 Z64 65)⟩,Z906,(R u101 Z1939 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z363,Z3907,Z363,Z363⟩,(R u85 Z1112 85),Z2164,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u27 Z532 27),Z3991,(R u27 Z532 27),(R u27 Z532 27)⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2344,Z3209⟩,⟨⟨Z718,Z4098,Z718,Z718⟩,(R u101 (R u65 Z1704 65) 101),Z2470,Z3508⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u27 Z954 27),(R u101 Z1996 101),Z2793⟩,⟨⟨Z406,(R Z3929 u12 12),Z406,Z406⟩,(R u85 Z1170 85),Z2205,(R u121 Z2945 121)⟩,⟨⟨(R u92 Z605 92),Z4011,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u85 Z1482 85),Z2368,Z3319⟩,⟨⟨Z763,Z4117,Z763,Z763⟩,Z1770,(R u52 Z2545 52),Z3574⟩⟩,⟨⟨⟨Z175,Z3833,Z175,Z175⟩,(R u92 Z1020 92),Z2045,(R u63 Z2826 63)⟩,⟨⟨Z466,Z3948,Z466,Z466⟩,Z1220,Z2261,(R u92 Z3085 92)⟩,⟨⟨Z650,Z4031,Z650,Z650⟩,(R u32 Z1515 32),(R u63 Z2388 63),Z3384⟩,⟨⟨(R u32 Z785 32),Z4135,(R u32 Z785 32),(R u32 Z785 32)⟩,(R u52 Z1828 52),Z2636,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4158,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 Z1906 37),(R u52 Z2660 52)⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,(R u21 Z1080 21),(R u121 Z2106 121),Z2901⟩,⟨⟨Z502,Z3972,Z502,Z502⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2322 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z698,Z4084,Z698,Z698⟩,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R Z2433 u127 127),Z3460⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,Z923,(R u37 Z1961 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z383,Z3914,Z383,Z383⟩,(R u21 Z1132 21),Z2168,(R u121 Z2933 121)⟩,⟨⟨Z543,Z3995,Z543,Z543⟩,(R u92 Z1435 92),Z2349,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z722,(R Z4104 u100 100),Z722,Z722⟩,Z1727,Z2483,Z3519⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,Z969,(R u101 Z2000 101),Z2797⟩,⟨⟨(R u1 Z420 1),(R Z3933 u12 12),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1187 32),Z2217,(R u121 Z2976 121)⟩,⟨⟨(R u92 Z611 92),Z4017,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u85 Z1490 85),Z2372,Z3323⟩,⟨⟨Z768,Z4121,Z768,Z768⟩,Z1785,(R Z2566 u58 58),Z3579⟩⟩,⟨⟨⟨Z184,Z3854,Z184,Z184⟩,(R Z1038 u116 116),Z2052,Z2842⟩,⟨⟨Z478,Z3952,Z478,Z478⟩,(R Z1229 u96 96),(R Z2270 u100 100),(R Z3099 u116 116)⟩,⟨⟨(R Z665 u69 69),(R Z4038 u100 100),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1525,(R u63 Z2394 63),Z3417⟩,⟨⟨(R u32 Z797 32),Z4139,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u37 Z1875 37),(R Z2643 u116 116),Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3652,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z808,Z4145,Z808,Z808⟩,(R u101 Z1889 101),(R u52 Z2649 52)⟩,⟨⟨(R Z270 u5 5),Z3862,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1060 85),(R Z2060 u100 100),Z2863⟩,⟨⟨Z486,Z3958,Z486,Z486⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2278 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z671,Z4043,Z671,Z671⟩,Z1544,Z2404,Z3427⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R u1 Z37 1),(R u1 Z37 1)⟩,Z883,(R u101 Z1932 101),(R u52 Z2665 52)⟩,⟨⟨Z335,(R Z3895 u12 12),Z335,Z335⟩,(R u85 Z1104 85),Z2135,(R Z2910 u116 116)⟩,⟨⟨Z512,Z3978,Z512,Z512⟩,(R u92 Z1317 92),Z2333,Z3199⟩,⟨⟨Z705,Z4089,Z705,Z705⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2456 u44 44) u64 64),Z3488⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,Z930,(R u37 Z1974 37),Z2767⟩,⟨⟨Z397,(R Z3920 u12 12),Z397,Z397⟩,(R u85 Z1157 85),(R (R Z2191 u44 44) u59 59),(R u121 Z2938 121)⟩,⟨⟨(R Z559 u91 91),Z4000,(R Z559 u91 91),(R Z559 u91 91)⟩,(R (R u92 (R Z1445 u91 91) 92) u96 96),Z2358,Z3307⟩,⟨⟨(R Z747 u31 31),(R Z4109 u100 100),(R Z747 u31 31),(R Z747 u31 31)⟩,Z1756,Z2488,Z3545⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3822,(R u65 Z129 65),(R u65 Z129 65)⟩,Z989,Z2020,Z2804⟩,⟨⟨(R u65 Z443 65),(R Z3938 u12 12),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1199 32),Z2222,(R u121 Z2981 121)⟩,⟨⟨(R Z639 u5 5),Z4024,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u32 Z1503 32),Z2378,Z3329⟩,⟨⟨Z774,Z4127,Z774,Z774⟩,Z1810,(R Z2591 u116 116),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z816,Z4150,Z816,Z816⟩,(R u101 Z1894 101),(R u52 Z2653 52)⟩,⟨⟨Z286,Z3868,Z286,Z286⟩,(R u85 Z1066 85),(R u57 Z2074 57),(R Z2883 u64 64)⟩,⟨⟨Z492,Z3963,Z492,Z492⟩,(R u121 Z1280 121),(R u101 Z2307 101),(R u121 Z3150 121)⟩,⟨⟨Z678,Z4047,Z678,Z678⟩,(R Z1548 u96 96),Z2415,Z3445⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,Z900,(R u101 Z1936 101),(R u52 Z2669 52)⟩,⟨⟨(R Z347 u69 69),Z3901,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1109 85),(R Z2142 u58 58),(R u57 Z2925 57)⟩,⟨⟨(R u27 Z529 27),Z3983,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u27 Z1355 27),Z2341,Z3206⟩,⟨⟨Z714,Z4095,Z714,Z714⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2461 u44 44) u64 64),Z3501⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u27 Z941 27),(R u101 Z1987 101),Z2790⟩,⟨⟨Z403,(R Z3926 u12 12),Z403,Z403⟩,(R u85 Z1167 85),(R Z2196 u59 59),(R u121 Z2942 121)⟩,⟨⟨(R u92 Z599 92),Z4008,(R u92 Z599 92),(R u92 Z599 92)⟩,(R u85 Z1475 85),Z2365,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z752,Z4114,Z752,Z752⟩,(R Z1760 u100 100),Z2541,Z3569⟩⟩,⟨⟨⟨Z157,Z3829,Z157,Z157⟩,(R u52 Z1008 52),Z2029,(R u63 Z2815 63)⟩,⟨⟨Z455,Z3943,Z455,Z455⟩,Z1214,Z2255,(R u121 Z3039 121)⟩,⟨⟨Z645,Z4028,Z645,Z645⟩,(R u32 Z1512 32),Z2383,Z3339⟩,⟨⟨Z779,Z4131,Z779,Z779⟩,(R Z1814 u100 100),(R u52 Z2601 52),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4155,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 Z1901 101),(R u52 Z2657 52)⟩,⟨⟨Z291,Z3876,Z291,Z291⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2096 121),Z2893⟩,⟨⟨Z499,(R Z3969 u100 100),Z499,Z499⟩,Z1305,(R u101 Z2316 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z693,Z4081,Z693,Z693⟩,(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z2429 u127 127),Z3454⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R u65 Z65 65),(R u65 Z65 65)⟩,Z920,(R u101 Z1941 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z370,Z3908,Z370,Z370⟩,Z1128,Z2165,(R u121 Z2930 121)⟩,⟨⟨(R Z534 u12 12),Z3992,(R Z534 u12 12),(R Z534 u12 12)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2345,Z3210⟩,⟨⟨Z719,Z4099,Z719,Z719⟩,Z1712,Z2471,Z3512⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u27 Z956 27),(R u101 Z1997 101),Z2794⟩,⟨⟨(R u1 Z408 1),(R Z3930 u12 12),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1171 85),Z2207,(R u121 Z2973 121)⟩,⟨⟨Z606,Z4012,Z606,Z606⟩,(R u85 Z1484 85),Z2369,Z3320⟩,⟨⟨Z764,Z4118,Z764,Z764⟩,Z1773,Z2548,Z3575⟩⟩,⟨⟨⟨Z178,Z3835,Z178,Z178⟩,(R u92 Z1023 92),Z2046,Z2829⟩,⟨⟨Z469,(R Z3949 u100 100),Z469,Z469⟩,Z1221,Z2262,(R u92 Z3088 92)⟩,⟨⟨Z651,Z4032,Z651,Z651⟩,(R u32 Z1516 32),Z2389,Z3399⟩,⟨⟨(R u32 Z787 32),Z4136,(R u32 Z787 32),(R u32 Z787 32)⟩,(R Z1840 u44 44),Z2639,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4159,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 Z1907 37),(R u52 Z2661 52)⟩,⟨⟨(R Z323 u5 5),Z3882,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1081 21),(R u121 Z2109 121),(R Z2906 u116 116)⟩,⟨⟨Z503,Z3973,Z503,Z503⟩,(R (R Z1312 u28 28) u58 58),Z2325,Z3187⟩,⟨⟨Z699,Z4085,Z699,Z699⟩,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R Z2434 u127 127),Z3463⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,Z924,(R u37 Z1962 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z386,Z3915,Z386,Z386⟩,(R u21 Z1133 21),Z2169,(R u121 Z2934 121)⟩,⟨⟨Z545,Z3996,Z545,Z545⟩,(R u92 Z1436 92),Z2351,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z723,(R Z4105 u100 100),Z723,Z723⟩,Z1729,Z2484,Z3521⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R u65 Z125 65),(R u65 Z125 65)⟩,Z972,Z2009,Z2798⟩,⟨⟨Z429,(R Z3934 u12 12),Z429,Z429⟩,(R u32 Z1190 32),Z2218,(R u121 Z2977 121)⟩,⟨⟨Z613,Z4020,Z613,Z613⟩,(R u85 Z1493 85),Z2373,Z3325⟩,⟨⟨Z769,Z4122,Z769,Z769⟩,Z1788,Z2586,Z3589⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3858,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1044 21),Z2053,Z2851⟩,⟨⟨Z479,Z3953,Z479,Z479⟩,(R Z1230 u96 96),(R Z2271 u100 100),Z3105⟩,⟨⟨(R Z666 u69 69),Z4039,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1532,(R u63 Z2398 63),Z3418⟩,⟨⟨(R Z799 u12 12),Z4141,(R Z799 u12 12),(R Z799 u12 12)⟩,(R u37 Z1878 37),(R Z2644 u116 116),Z3639⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
