import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 57349) (lf 1794253) (lf 1720444884832075870) (lf 16644595832)) (node (lf 47830836371463) (lf 2040009) (lf 3522869) (lf 47830836371463)) (node (lf 10920940896786378440740) (lf 9003074085041039229124) (lf 3539301) (lf 10920940896786378440740)) (node (lf 33539064504349) (lf 130857723298000) (lf 15771877406) (lf 33539064504349))) (node (node (lf 4630814725) (lf 5436465223) (lf 3416479) (lf 125358553464916)) (node (lf 10404368998033204142098) (lf 68725987057693) (lf 3342661) (lf 10404368998033204142098)) (node (lf 11068532865973856010252) (lf 9076870068535266394278) (lf 3408249) (lf 11068532865973856010252)) (node (lf 139650460467358) (lf 1859763) (lf 14227767336) (lf 139650460467358))) (node (node (lf 1122313) (lf 14027448521) (lf 3277083) (lf 15033262176)) (node (lf 18144022470673) (lf 53332690001999) (lf 3342667) (lf 18144022470673)) (node (lf 31339638579221) (lf 15638257893) (lf 1597456) (lf 31339638579221)) (node (lf 1630279) (lf 16577781975) (lf 125356405981236) (lf 1630279))) (node (node (lf 1220629) (lf 188022797295638) (lf 3375401) (lf 16643981419)) (node (lf 88255274414894044026257412) (lf 6510321697) (lf 3342685) (lf 88255274414894044026257412)) (node (lf 1396146674501828646) (lf 2056427) (lf 15771861020) (lf 1396146674501828646)) (node (lf 12101532530700077023300) (lf 2072701) (lf 136351656640566) (lf 12101532530700077023300)))) (node (node (node (lf 1106053) (lf 1053962173398220994) (lf 8523817057) (lf 116561655005256)) (node (lf 12282159251) (lf 8255168603) (lf 3506487) (lf 12282159251)) (node (lf 385069) (lf 9003074083391570215076) (lf 3539303) (lf 385069)) (node (lf 68723570810925) (lf 203417839222834) (lf 327715) (lf 68723570810925))) (node (node (lf 13221601413) (lf 5302181903) (lf 3227913) (lf 136353669906516)) (node (lf 33537051025429) (lf 105181121531399715726917660) (lf 3260743) (lf 33537051025429)) (node (lf 1360147563759845390) (lf 9076870067985174806694) (lf 3187075) (lf 1360147563759845390)) (node (lf 1614019) (lf 16712114405) (lf 15435874344) (lf 1614019))) (node (node (lf 9740205138888510980100) (lf 8043744303020015894674) (lf 3178785) (lf 139653010145376)) (node (lf 1297089471455674396) (lf 69825364451415) (lf 3391829) (lf 1297089471455674396)) (node (lf 11363464596172608782372) (lf 15638257865) (lf 16643981328) (lf 11363464596172608782372)) (node (lf 47833655336967) (lf 16712130793) (lf 136351522422836) (lf 47833655336967))) (node (node (lf 29139004465157) (lf 14967038103) (lf 3522857) (lf 17046683755)) (node (lf 1368103) (lf 6913040483) (lf 3342687) (lf 1368103)) (node (lf 1396146124410372118) (lf 16980484325) (lf 10603487262) (lf 1396146124410372118)) (node (lf 13490512069) (lf 8389501021) (lf 14227767363) (lf 13490512069)))) (node (node (node (lf 1597575) (lf 6241755205) (lf 3187075) (lf 126457259802696)) (node (lf 14429642887) (lf 14967070875) (lf 3244349) (lf 14429642887)) (node (lf 10994736881380318609442) (lf 56631493189671) (lf 3285391) (lf 10994736881380318609442)) (node (lf 1532087) (lf 2007251) (lf 15033172003) (lf 1532087))) (node (node (lf 1543577607) (lf 14966972615) (lf 3522833) (lf 125358687682646)) (node (lf 51129505521685) (lf 139103322218653) (lf 3408201) (lf 51129505521685)) (node (lf 3557187603) (lf 57731273498665) (lf 3391869) (lf 3557187603)) (node (lf 46734412161093) (lf 16980549813) (lf 16912449576) (lf 46734412161093))) (node (node (lf 9961593105864873598982) (lf 1531274456545656852) (lf 3227941) (lf 136354743648356)) (node (lf 811043) (lf 69825364418591) (lf 3359063) (lf 811043)) (node (lf 99517749035156) (lf 1117020816129425608) (lf 98966515908636) (lf 99517749035156)) (node (lf 98531217785703672605851654) (lf 8389615707) (lf 109963377180726) (lf 98531217785703672605851654))) (node (node (lf 10182836931262867980292) (lf 1843415) (lf 3522861) (lf 139654889193596)) (node (lf 30239321546759) (lf 59930162520133) (lf 3162467) (lf 30239321546759)) (node (lf 66524279136297) (lf 69826438291535) (lf 10603749406) (lf 66524279136297)) (node (lf 8560226109437932765320) (lf 1139548161054703836) (lf 15033172035) (lf 8560226109437932765320)))) (node (node (node (lf 1409359877) (lf 14832738501) (lf 3260675) (lf 138551887888456)) (node (lf 1220745) (lf 51133398294557) (lf 3178821) (lf 1220745)) (node (lf 7315234853) (lf 13208364209916567142438) (lf 3391859) (lf 7315234853)) (node (lf 2089143) (lf 2023603) (lf 12080021544) (lf 2089143))) (node (node (lf 4765048839) (lf 53331750395977) (lf 3277077) (lf 138552827412566)) (node (lf 120956816359564) (lf 9298167940976811344076) (lf 3195211) (lf 120956816359564)) (node (lf 12282405043) (lf 66527500738633) (lf 3408255) (lf 12282405043)) (node (lf 55531042021381) (lf 16712130791) (lf 109963242962996) (lf 55531042021381))) (node (node (lf 3422724115) (lf 9003002017000365523092) (lf 3211559) (lf 15772467302)) (node (lf 29139809902597) (lf 8265145767599913156766) (lf 3539287) (lf 29139809902597)) (node (lf 1098977826827436180) (lf 1007723) (lf 117658213859356) (lf 1098977826827436180)) (node (lf 127008023044231) (lf 8255135803) (lf 125356540198966) (lf 127008023044231))) (node (node (lf 14295670933) (lf 1745097) (lf 3375413) (lf 14295670933)) (node (lf 88859811120685952352403462) (lf 13134568226422340206628) (lf 3375461) (lf 88859811120685952352403462)) (node (lf 8254873627) (lf 17114718439) (lf 123155906297886) (lf 8254873627)) (node (lf 876623) (lf 1139548161054703836) (lf 15435874371) (lf 876623))))) (node (node (node (node (lf 155653) (lf 1925325) (lf 1148555360443678942) (lf 16912449603)) (node (lf 47832447049751) (lf 1117015867253227720) (lf 3359031) (lf 47832447049751)) (node (lf 89464347826474012186542088) (lf 9003074085041039229092) (lf 3359079) (lf 89464347826474012186542088)) (node (lf 68723570860085) (lf 1007715) (lf 136350046027806) (lf 68723570860085))) (node (node (lf 10000343173) (lf 6376005711) (lf 3547567) (lf 126458065109076)) (node (lf 10404369013426366930962) (lf 68725718556749) (lf 3162439) (lf 10404369013426366930962)) (node (lf 3154436111) (lf 8781695141208057757862) (lf 3473785) (lf 3154436111)) (node (lf 565315) (lf 1728691) (lf 14362001448) (lf 565315))) (node (node (lf 40134925950983) (lf 15101206735) (lf 3522845) (lf 15772418144)) (node (lf 53328528793629) (lf 69825498701911) (lf 3178833) (lf 53328528793629)) (node (lf 33538661834773) (lf 136904835916005) (lf 13422362640) (lf 33538661834773)) (node (lf 47834058006599) (lf 16577781943) (lf 126455917625396) (lf 47834058006599))) (node (node (lf 29139004465171) (lf 188022327394326) (lf 3408169) (lf 16644923512)) (node (lf 125906229436549) (lf 12986944728738600452128) (lf 3211615) (lf 125906229436549)) (node (lf 1396146674501828630) (lf 1941613) (lf 136349911810076) (lf 1396146674501828630)) (node (lf 12101532526851584983048) (lf 8389615709) (lf 138550679928886) (lf 12101532526851584983048)))) (node (node (node (lf 1204357) (lf 1679437) (lf 8389599329) (lf 117661166649416)) (node (lf 12282224791) (lf 8255135771) (lf 3522871) (lf 12282224791)) (node (lf 483373) (lf 9003074085041038983332) (lf 3244397) (lf 483373)) (node (lf 68723570810909) (lf 2023669) (lf 12214255651) (lf 68723570810909))) (node (node (lf 11074183301) (lf 7449862223) (lf 3260685) (lf 138552693194836)) (node (lf 51129237069845) (lf 139103053766869) (lf 3293511) (lf 51129237069845)) (node (lf 1466419) (lf 1908841) (lf 3219847) (lf 1466419)) (node (lf 1630403) (lf 16712114357) (lf 876584) (lf 1630403))) (node (node (lf 24740957921293) (lf 1744981) (lf 3244321) (lf 126459138850916)) (node (lf 303139) (lf 52232909938719) (lf 3473749) (lf 303139)) (node (lf 11363464596172608782356) (lf 16712016101) (lf 16912449552) (lf 11363464596172608782356)) (node (lf 56629748359175) (lf 136905708437736) (lf 138550545711156) (lf 56629748359175))) (node (node (lf 46731190509573) (lf 14430036119) (lf 3244331) (lf 17047576702)) (node (lf 30239724216359) (lf 106993846205060452603936802) (lf 3408225) (lf 30239724216359)) (node (lf 1107986125593821334) (lf 15906676941) (lf 10603528222) (lf 1107986125593821334)) (node (lf 14027399367) (lf 8389500989) (lf 14228676692) (lf 14027399367)))) (node (node (node (lf 1597587) (lf 7315497029) (lf 3195139) (lf 13422649416)) (node (lf 14429905047) (lf 1810525) (lf 3326269) (lf 14429905047)) (node (lf 1925307) (lf 13208364209916567371846) (lf 3342703) (lf 1925307)) (node (lf 1532063) (lf 2007219) (lf 1925155) (lf 1532063))) (node (node (lf 4764803079) (lf 16040714439) (lf 3490067) (lf 126458199326806)) (node (lf 85837127663781805736280076) (lf 139103053717709) (lf 3457353) (lf 85837127663781805736280076)) (node (lf 3959873587) (lf 66527500755017) (lf 3416479) (lf 3959873587)) (node (lf 55531042054213) (lf 16443547829) (lf 17046683688) (lf 55531042054213))) (node (node (lf 82209907356971112272592904) (lf 186923151433748) (lf 3309861) (lf 138553766936676)) (node (lf 1351717) (lf 105785658228184424664121374) (lf 3408215) (lf 1351717)) (node (lf 134152566751396) (lf 893035) (lf 100066027552796) (lf 134152566751396)) (node (lf 98531217821735768159698950) (lf 8389615675) (lf 116560447045686) (lf 98531217821735768159698950))) (node (node (lf 12147925139) (lf 1761481) (lf 3522863) (lf 12147925139)) (node (lf 56628540153895) (lf 55531981545509) (lf 3228003) (lf 56628540153895)) (node (lf 66524279119913) (lf 69826438291503) (lf 109961766567966) (lf 66524279119913)) (node (lf 647245) (lf 139105000128748) (lf 15033983072) (lf 647245)))) (node (node (node (lf 4630585349) (lf 15906480325) (lf 3293443) (lf 139651399532616)) (node (lf 10067542152) (lf 53332555767885) (lf 3227973) (lf 10067542152)) (node (lf 4094009357) (lf 128108608413863) (lf 3506547) (lf 4094009357)) (node (lf 2089119) (lf 2056419) (lf 12214255656) (lf 2089119))) (node (node (lf 13355786375) (lf 53331750363153) (lf 3211543) (lf 139652339056726)) (node (lf 1302559) (lf 1826911) (lf 3244363) (lf 1302559)) (node (lf 12550840499) (lf 66527500738601) (lf 3539327) (lf 12550840499)) (node (lf 97926681079912863791333380) (lf 16712130743) (lf 116560312827956) (lf 97926681079912863791333380))) (node (node (lf 3422740499) (lf 1761367) (lf 3227943) (lf 136354877866086)) (node (lf 55528894308389) (lf 1843297) (lf 3359067) (lf 55528894308389)) (node (lf 134152566636692) (lf 1941739) (lf 123155772080156) (lf 134152566636692)) (node (lf 7896134315035445444742) (lf 114248139091603012690067514) (lf 126456051843126) (lf 7896134315035445444742))) (node (node (lf 1237015) (lf 2040021) (lf 3391797) (lf 1237015)) (node (lf 127005875298439) (lf 13134550210374361710628) (lf 3391845) (lf 127005875298439)) (node (lf 11585104750433446281242) (lf 16040911055) (lf 125354929586206) (lf 11585104750433446281242)) (node (lf 876635) (lf 139104597410012) (lf 1925187) (lf 876635))))) (node (node (node (node (lf 155655) (lf 1925327) (lf 8523849849) (lf 17046683715)) (node (lf 47832446984199) (lf 6376104027) (lf 3408183) (lf 47832446984199)) (node (lf 10920940896786378440712) (lf 8707908163813707907236) (lf 3457383) (lf 10920940896786378440712)) (node (lf 68723570860061) (lf 1007667) (lf 138549069316126) (lf 68723570860061))) (node (node (lf 11074084997) (lf 6375989319) (lf 3383707) (lf 14227955796)) (node (lf 10404369013426501148690) (lf 51132995575837) (lf 3211591) (lf 10404369013426501148690)) (node (lf 7449468967) (lf 9076843046387410583718) (lf 3506553) (lf 7449468967)) (node (lf 581699) (lf 9224480056518695862450) (lf 15033172008) (lf 581699))) (node (node (lf 40134925950981) (lf 1008921229322191048) (lf 3490079) (lf 136354475212896)) (node (lf 53328528793617) (lf 53332690001951) (lf 3342673) (lf 53328528793617)) (node (lf 29140480991253) (lf 128108608659657) (lf 15301640208) (lf 29140480991253)) (node (lf 56630151028807) (lf 2039929) (lf 12080472116) (lf 56630151028807))) (node (node (lf 46731190509587) (lf 1540282755446259734) (lf 3457321) (lf 16912449643)) (node (lf 12080947332) (lf 15101305041) (lf 3277151) (lf 12080947332)) (node (lf 11437233557518980268054) (lf 68726792429613) (lf 138548935098396) (lf 11437233557518980268054)) (node (lf 12101532530700077023240) (lf 8389615677) (lf 139650191573046) (lf 12101532530700077023240)))) (node (node (node (lf 1597573) (lf 5436448837) (lf 211114689265760) (lf 123158724870216)) (node (lf 14429708439) (lf 12765696389844770185242) (lf 3359035) (lf 14429708439)) (node (lf 483375) (lf 1892455) (lf 3342701) (lf 483375)) (node (lf 68723570745373) (lf 2056437) (lf 13422362659) (lf 68723570745373))) (node (node (lf 13221666949) (lf 6375989263) (lf 3211535) (lf 139652204838996)) (node (lf 51131384569883) (lf 139103053766813) (lf 3342663) (lf 51131384569883)) (node (lf 3691421747) (lf 66527500755045) (lf 3309947) (lf 3691421747)) (node (lf 1728707) (lf 16980549861) (lf 1925160) (lf 1728707))) (node (node (lf 9887797121271134789636) (lf 51132995510293) (lf 3326241) (lf 15301697636)) (node (lf 319523) (lf 69825364418639) (lf 3490133) (lf 319523)) (node (lf 11363446580124630417428) (lf 15638241481) (lf 17046683664) (lf 11363446580124630417428)) (node (lf 56630687948871) (lf 2056315) (lf 139650057355316) (lf 56630687948871))) (node (node (lf 46732801187861) (lf 9076798001593970114710) (lf 3309867) (lf 138555109113976)) (node (lf 25841275035655) (lf 15504023779) (lf 3490145) (lf 25841275035655)) (node (lf 31339772813353) (lf 16980484301) (lf 98966650126366) (lf 31339772813353)) (node (lf 15638012103) (lf 8389369917) (lf 14362001475) (lf 15638012103)))) (node (node (node (lf 106662426886276) (lf 5167947789) (lf 3227907) (lf 15772221512)) (node (lf 7896026205551422750854) (lf 53332555817045) (lf 3350935) (lf 7896026205551422750854)) (node (lf 1917114) (lf 13208364209916567371814) (lf 3482023) (lf 1917114)) (node (lf 2089147) (lf 2056439) (lf 16643981347) (lf 2089147))) (node (node (lf 2617434119) (lf 1712209) (lf 3178773) (lf 15772336214)) (node (lf 86321998758028) (lf 139103053717661) (lf 3490121) (lf 86321998758028)) (node (lf 3691405331) (lf 66527500754985) (lf 3359103) (lf 3691405331)) (node (lf 46734143692805) (lf 16443416757) (lf 100067638165556) (lf 46734143692805))) (node (node (lf 10035389081661512728588) (lf 186922681532436) (lf 3326245) (lf 139653278580836)) (node (lf 29140078370853) (lf 140202833862871) (lf 3473751) (lf 29140078370853)) (node (lf 134152566751380) (lf 909419) (lf 109961632350236) (lf 134152566751380)) (node (lf 127007486189767) (lf 8523833435) (lf 117659958689846) (lf 127007486189767))) (node (node (lf 12147990677) (lf 2040023) (lf 3277107) (lf 12147990677)) (node (lf 56627600613383) (lf 59930162274341) (lf 3309923) (lf 56627600613383)) (node (lf 8254890043) (lf 13503516619794991923246) (lf 116558836432926) (lf 8254890043)) (node (lf 745549) (lf 139105000128732) (lf 15301640259) (lf 745549)))) (node (node (node (lf 2483200005) (lf 13758931085) (lf 3326211) (lf 117661971955796)) (node (lf 17044376608787) (lf 68725987057749) (lf 3260741) (lf 17044376608787)) (node (lf 7315365933) (lf 131407143297191) (lf 3252619) (lf 7315365933)) (node (lf 17114292407) (lf 2056403) (lf 548904) (lf 17114292407))) (node (node (lf 13355901063) (lf 12396644407632502292552) (lf 3277079) (lf 125359358771296)) (node (lf 10551960966121102983190) (lf 53332690034775) (lf 3260747) (lf 10551960966121102983190)) (node (lf 12148170899) (lf 57731139051561) (lf 3342721) (lf 12148170899)) (node (lf 7822338331541218279556) (lf 17114783975) (lf 117659824472116) (lf 7822338331541218279556))) (node (node (lf 10109040946669330530323) (lf 52232641372183) (lf 3309863) (lf 138553901154406)) (node (lf 55528088969221) (lf 53332690051153) (lf 3178845) (lf 55528088969221)) (node (lf 1499191) (lf 1958123) (lf 125354795368476) (lf 1499191)) (node (lf 1646665) (lf 17114833147) (lf 12214689846) (lf 1646665))) (node (node (lf 47830836371475) (lf 1843401) (lf 3473717) (lf 47830836371475)) (node (lf 12215181446) (lf 13134568226422339960868) (lf 3457381) (lf 12215181446)) (node (lf 1532059) (lf 16040960209) (lf 126454441230366) (lf 1532059)) (node (lf 12175328519692063703106) (lf 2089087) (lf 1925315) (lf 12175328519692063703106))))) (node (node (node (node (lf 9518817198302440767492) (lf 1925339) (lf 8523849825) (lf 17047249022)) (node (lf 10256632915856606773254) (lf 8255152219) (lf 3473719) (lf 10256632915856606773254)) (node (lf 10920940896786378424328) (lf 9003056068993060733092) (lf 3506535) (lf 10920940896786378424328)) (node (lf 33538661785629) (lf 811059) (lf 139648580960286) (lf 33538661785629))) (node (node (lf 11074117765) (lf 7449731143) (lf 3178761) (lf 15772319828)) (node (lf 120407194837147) (lf 68725718556701) (lf 3227975) (lf 120407194837147)) (node (lf 7449468943) (lf 9076870068535266164902) (lf 3539321) (lf 7449468943)) (node (lf 811075) (lf 16980582645) (lf 15301640232) (lf 811075))) (node (node (lf 40134926016521) (lf 14698602707) (lf 3522847) (lf 138553498501216)) (node (lf 53328528777233) (lf 69825498701855) (lf 3375445) (lf 53328528777233)) (node (lf 33538661720085) (lf 16712016103) (lf 1925136) (lf 33538661720085)) (node (lf 56630687899719) (lf 206716307046456) (lf 15772057652) (lf 56630687899719))) (node (node (lf 46732801122323) (lf 14967038151) (lf 3506473) (lf 16913358972)) (node (lf 15302172804) (lf 123709958095056) (lf 3318163) (lf 15302172804)) (node (lf 1396146674501730326) (lf 13429788191944845393964) (lf 139648446742556) (lf 1396146674501730326)) (node (lf 12101532530700077006856) (lf 68727731888189) (lf 13422362691) (lf 12101532530700077006856)))) (node (node (node (lf 1204359) (lf 6241787981) (lf 3162371) (lf 125357748158536)) (node (lf 12282159239) (lf 14832853147) (lf 3178813) (lf 12282159239)) (node (lf 876603) (lf 61029808365639) (lf 3244399) (lf 876603)) (node (lf 11658900734477227884572) (lf 2007267) (lf 14362001443) (lf 11658900734477227884572))) (node (node (lf 13221798021) (lf 14027448519) (lf 3326223) (lf 123159664394326)) (node (lf 33537319477269) (lf 139103322218709) (lf 3375433) (lf 33537319477269)) (node (lf 3959857203) (lf 57731273498697) (lf 3342715) (lf 3959857203)) (node (lf 1613893) (lf 16980549845) (lf 16643981352) (lf 1613893))) (node (node (lf 13691363460) (lf 186923151433796) (lf 3178789) (lf 15772450916)) (node (lf 417827) (lf 52232641437727) (lf 3539285) (lf 417827)) (node (lf 11363464596172608667668) (lf 16712016073) (lf 10469310492) (lf 11363464596172608667668)) (node (lf 56630687883271) (lf 8523849851) (lf 12214362166) (lf 56630687883271))) (node (node (lf 46732801122309) (lf 1761493) (lf 3326251) (lf 139654620758136)) (node (lf 56628003282983) (lf 1876069) (lf 3514795) (lf 56628003282983)) (node (lf 66524279136309) (lf 1135037413930598604) (lf 100066161770526) (lf 66524279136309)) (node (lf 14027399365) (lf 14020088513050138345532) (lf 14362894422) (lf 14027399365)))) (node (node (node (lf 1089541) (lf 7315628109) (lf 3252619) (lf 136352864600136)) (node (lf 1237141) (lf 68725718605909) (lf 3547567) (lf 1237141)) (node (lf 4094009381) (lf 13208337187768711561254) (lf 3359091) (lf 4094009381)) (node (lf 1499295) (lf 2023651) (lf 17046683683) (lf 1499295))) (node (node (lf 4764917767) (lf 53331750412361) (lf 3227925) (lf 136353804124246)) (node (lf 120956816408724) (lf 139103053652125) (lf 3162443) (lf 120956816408724)) (node (lf 92484965266054652776169490) (lf 57731273269289) (lf 3383707) (lf 92484965266054652776169490)) (node (lf 55531042086981) (lf 17114800375) (lf 12080144436) (lf 55531042086981))) (node (node (lf 1543675923) (lf 1531274456545656852) (lf 3162407) (lf 15435915366)) (node (lf 55528357437477) (lf 123710025097375) (lf 3490135) (lf 55528357437477)) (node (lf 1098977826827436180) (lf 876643) (lf 116558702215196) (lf 1098977826827436180)) (node (lf 127007083520135) (lf 8523833403) (lf 123157516910646) (lf 127007083520135))) (node (node (lf 12147925125) (lf 1843413) (lf 3309875) (lf 12147925125)) (node (lf 88859811084653856798556166) (lf 13134568226422340206660) (lf 3342691) (lf 88859811084653856798556166)) (node (lf 3959840795) (lf 13503584176538449985582) (lf 117658348077086) (lf 3959840795)) (node (lf 745551) (lf 139105000063196) (lf 15302418532) (lf 745551)))) (node (node (node (lf 4630683653) (lf 1695823) (lf 3350935) (lf 123159530176596)) (node (lf 50029859676187) (lf 53332555767837) (lf 3293509) (lf 50029859676187)) (node (lf 7315234829) (lf 9076870068535266394310) (lf 3375481) (lf 7315234829)) (node (lf 17114259615) (lf 2056371) (lf 13422362664) (lf 17114259615))) (node (node (lf 13356032135) (lf 12396576851988690042896) (lf 3244315) (lf 126458870415456)) (node (lf 10551960966121102983182) (lf 53332690034719) (lf 3293515) (lf 10551960966121102983182)) (node (lf 1482805) (lf 66527500509225) (lf 12080021520) (lf 1482805)) (node (lf 8412634141899923931268) (lf 17114783927) (lf 123157382692916) (lf 8412634141899923931268))) (node (node (lf 14161191059) (lf 188022797295686) (lf 3326247) (lf 139653412798566)) (node (lf 88255274378863047984037892) (lf 6510338141) (lf 3277149) (lf 88255274378863047984037892)) (node (lf 30239992635415) (lf 1925347) (lf 10469859356) (lf 30239992635415)) (node (lf 40136939708425) (lf 16980598971) (lf 15772074038) (lf 40136939708425))) (node (node (lf 47832446984211) (lf 2040033) (lf 3506485) (lf 47832446984211)) (node (lf 22542605918217) (lf 130307497435301) (lf 3506533) (lf 22542605918217)) (node (lf 2056379) (lf 1941737) (lf 10604077086) (lf 2056379)) (node (lf 1695949) (lf 69827243663455) (lf 16643981379) (lf 1695949))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97a1edc35907b5 0xb0412f4673838e 0xe4c0ad4675839a 0x65408a415182a2) (w 0x13ee29984fa832b 0xfde1fd838d07ed 0x12bc1fdc53709a1 0x120e29b84828cef)) (q (w 0xc2a298c5330a61 0x582182c305071e 0x11ac06f811101d6 0x10542088417089e) (w 0x58a185c007081e 0x14d233cc083025a 0x20c13145358a6e 0x172c1b485c08cf7))) (q (q (w 0xeac1d8866c8cfb 0x1a061ca83f08cff 0x1822341c1930229 0x1832342c27b0502) (w 0x185a343c28104fe 0x1a26343864504fa 0x131a345c3dd07e9 0x944346c4d10a6e)) (q (w 0xec4345425184be 0x109428b83888d17 0x1834139862e884b 0x1a3e13e860a8a2f) (w 0x11e228bc51704e2 0x14cc26446918906 0x1a560b7814c8d27 0x292276c4ef09d9)))) (q (q (q (w 0x1922052c28b02f2 0x15e2145c61b04fa 0xfca34bc57304fa 0x10ec043469987ba) (w 0x16e414085c88877 0x155413e855a8d37 0x1a5609686948d3b 0x1a7e2d080790b31)) (q (w 0x1a861d583a70b95 0x1a8e2e480790c51 0x12fa352c36907ed 0x4440fe846d09ce) (w 0x1aa61d883f48d4f 0x11be088841f08dd 0x1aae2b2868b0acd 0x452356c38705f5))) (q (q (w 0x14cc23d43df87be 0x1806300801488f7 0xfda1c8c39107e9 0x11fa1b6c2b706da) (w 0x534357c4cd09de 0xa0431b46b184aa 0x9d430546b384e6 0x132a305c6b30c2e)) (q (w 0x954359c4fd0a2a 0x67408a46b585f6 0x133627784cc833b 0x140a35bc36307ed) (w 0x11b408846b98a6e 0x4e41d8815488db 0x23c04480148d77 0x100a044c6070bca))))) (q (q (q (q (w 0x147420a46bd87ba 0x12ea35fc00708d6 0xb0c12f46c18a3a 0x132429984b08d87) (w 0x1b1e09681608d8b 0x93a20ec41f0839 0x55220fc4210992 0x13bc26b44218272)) (q (w 0x402365c4890d93 0x1b412946cd81b6 0xcf417d46cf853e 0x99c20146d181b6) (w 0xe02133c3cb071a 0x1b2c0b2436f86de 0x12d627784b48da7 0x4140f286d588ce))) (q (q (w 0x1b660d9824e8daf 0x1a36dc3ab0795 0x1b0a20ac417082a 0xe0220bc2530d1a) (w 0x6cc2e046dd848a 0x6cc2e846df8b72 0x4e40a946e18bb2 0x11a621184688dc7)) (q (w 0x1202245c4230915 0x1afc08844238846 0x44623581108903 0x12ca235c4bb03f9) (w 0xa6c12744b38a2a 0x104420780068977 0x1a8406d8652881f 0xa7c12944118752)))) (q (q (q (w 0x145423246a18aca 0x1afe369826288cb 0x1b9606d833d0205 0x1b9e2d182c30b65) (w 0xe02374c3b90795 0x14dc27c82fd06c6 0x6cc19e86c309a2 0x16c432986710822)) (q (w 0x100c31586390c32 0xf2c1c683a70752 0x7040ed8231045e 0xc7413a803f0356) (w 0x26a208c3b90636 0xa0420846eb80f6 0x14dc230441184f6 0x1bbe05380b68ddb))) (q (q (w 0x98a378c06104a5 0x1732365c1690d96 0x8bc1b746f3880e 0xa040ed820503fe) (w 0xee41e583a904ea 0xc7418d803f0356 0x19220ffc41107c2 0x8c40ed422f84fe)) (q (w 0x99c1c682810806 0xfc11781ab0796 0x7fc18e831b0772 0x99e23481008463) (w 0xbe218dc53709f1 0x39a18ec14d070e 0x94a1b7c1550056 0xd1c1e54411854e)))))) (q (q (q (q (q (w 0x1b140f346f58772 0x1bde0d982548d8b 0x1be6130868d04a5 0x1bee09d80e702a5) (w 0x5aa1b7c36f02a5 0x1a9a37ec03d007e 0x98a1b8c37106e6 0xdce0e382530d1a)) (q (w 0xc5a132c4d504c9 0x135c1c384ef0a0e 0x1a360c8811489af 0x135e13184d70d95) (w 0x99604182d104c9 0xbda365c34f0c29 0xd8c1f946ff8d66 0x1c0e1a785d08e03))) (q (q (w 0x952282c5150a09 0x140a382c1dd0dbe 0x5b42e645038dda 0xb442c246ed8bca) (w 0x13f2383c6390ce2 0xe7c0aa44fd8a2a 0x954149806107ea 0x1c0417e4515849e)) (q (w 0x56c0aa80d3073e 0x1c061fd851e82b7 0x8e011802502a1 0x1842012c4050cd5) (w 0x452384c33f066a 0x6542f2470b8276 0xda41f9470d880a 0x1c461f986668e1f)))) (q (q (q (w 0x1c4e08a836106b6 0x1c4a38ac6350d19 0x452389c191080a 0x1c4c38bc1910cc6) (w 0x1c4c33581148e27 0xc6c26841918322 0x71c0d9826305f6 0x101430c431b85d2)) (q (w 0x6460cc81908e27 0x1c6633181710bbd 0x4ec0bf870f06dd 0x1c762f1871b822a) (w 0x1c2c0aa471f8e1a 0x1c7e0b8871e8e43 0x18403a84110ac5 0x1c960bf870e8e47))) (q (q (w 0x19b41b78727822a 0x134429b84c70e46 0x160c04182d104c2 0x178413b86290d06) (w 0x1c840ca870b0cde 0x6460c887190e3e 0x1752268c6830b05 0x64431b81710e2a)) (q (w 0x1c6c336419184e2 0x9fc38c871d02e2 0xe3c1d081528e17 0xbb41bc83288e2b) (w 0x1a0c04a471b877a 0x542005c00b0012 0x25c005809581ce 0xde4201400b84e2))))) (q (q (q (q (w 0x196c15d82d10cde 0x1344041837304c2 0x1324153853309a6 0x18403a87230ac6) (w 0xe341d9800b0136 0x1a2431486370716 0xb6c13b82710322 0x2e13f85e10e32)) (q (w 0x1a04bc0230129 0xecc04b4373883a 0x9fc00581910132 0x25e02381e68017) (w 0x1c6400581710e19 0x5c42f1400b84fe 0x2c38583b10cfe 0x2c13f87168017))) (q (q (w 0x960cc80248133 0x26600580990d1a 0x1a321c6c0fb02d5 0x2640c883b10cce) (w 0x199a005c27f0016 0x6463358099880a 0xc5220ec1c709ad 0xba418b44c985d2)) (q (w 0x16e2385c1c709a3 0x171c346470d84fa 0x104238ec00b02e6 0x1c7438b471f80da) (w 0x19de33b81e48e3b 0x1c72223c497088d 0x5c42da471d84fe 0x5b42f047298b92)))) (q (q (q (w 0x1ca6394872b82e6 0x2e005871d04fe 0x6ec0fe86c10935 0x161404185e28937) (w 0xe7c1ad83f28d83 0x194a38ec1550e42 0x39a396c6190366 0x6ac0ed40e7804e)) (q (w 0x6b60d682488357 0x6fa0dec1a90379 0x1d40aa41a98352 0x76e1a98366837f) (w 0x3da07cc0cd01f1 0x33c09b40f7819a 0x6ee0d181ba826f 0x7420e9c1a503a5))) (q (q (w 0xd541bb41d1834a 0xd9e1aa83748493 0x37a175c35705d5 0x32c07040df8196) (w 0xdd6197870a81c3 0x14521b8c35506e1 0xec40ad43778762 0x32e065830a82b7)) (q (w 0x1a185c41b000d 0x106400344138826 0x176219805c800f 0x4a2090c4710241) (w 0x11d409b412988e6 0x4de23b81368833 0x7f20bdc48d02f5 0x12e40fe441b896e))))))) (q (q (q (q (q (q (w 0x11c625e81fc8867 0x7f2239c4bf03f9 0x136c14641fd8982 0x11d627982ea851b) (w 0xbaa23bc4f705d5 0x13c4175448d89ea 0x12de28c838885d7 0xf6a1c4c51b0711)) (q (w 0x14b41ed44b98a5e 0x5ee29b817a87b7 0x12da146c5370519 0x13bc22244b78a66) (w 0x176277805c888b 0x10c2221c4970885 0x125c0904431892e 0x4a624b81288243))) (q (q (w 0x128a22bc52908ad 0x14a420d44978a52 0xbae29482ea8837 0x10ca209c52b0825) (w 0x147421444338a56 0x10de28e84368853 0x116a228c51d08a1 0x1474253445b8a3a)) (q (w 0x11d628e84748947 0x10aa24ec5110939 0x1444254442b8a22 0x1e2888006894f) (w 0x127a238c51108e1 0x139c255449f89ce 0xc2e273830a8953 0x10ba239c4e708e5)))) (q (q (q (w 0x125422a442f892a 0x117e24a845e88ab 0x1132249c4950925 0x17f400a444d892a) (w 0x12ae2fb8014892b 0x5225ec5eb0029 0x17bc00a44bf8c0e 0x136e2f980148983)) (q (w 0x82200ac5410029 0x3410440138026 0x460088208801b 0x1232104c0d108ed) (w 0x344175447781a2 0x346068847485d7 0xc7218dc32f0635 0x36c17e431d81b6))) (q (q (w 0x36c356814888eb 0x1802246c47b09f6 0x198c00680110026 0x13be245816289cf) (w 0x11ca278c16f0cf1 0x186a279c2cf0596 0x96227ac6550366 0xac0a944f7835e)) (q (w 0x45437d813b0057 0x39c05c45118e3a 0x101c337451582a2 0x146e1ef83f48a33) (w 0x120607780f50901 0xdba288c3b10a21 0x132228ec3f5073e 0x4d40b1452981e6))))) (q (q (q (q (w 0x14b614986b68a57 0x14be2f2819b0add 0x14bc0cb81990b0d 0x14ce07983168a5f) (w 0x12fa29bc0f102c9 0x12fe335800d0022 0xbf22a0c1a3049d 0xde435e45eb803e)) (q (w 0x17ce1ab82f88bdf 0x148a20fc1b7083d 0xba41e382f909fa 0x17ae06e85ea8a47) (w 0xbf22fbc3b10dc5 0x19a22fec211042e 0xfc2303c6650d16 0xd4c2f946ad86c6))) (q (q (w 0x1ade00e81028be7 0x3400980110955 0x19c40cd85848957 0xd4c1ab82f68dc7) (w 0x3400884c08df7 0x40a260c6350026 0x2a4146470b81d2 0xadc15684e68e5f)) (q (w 0x100c1cd8320856f 0xc7a398c34706f2 0xde40ff84030736 0x1422398c3470e62) (w 0x4c25f47338916 0x1c2c0b544bf8cd6 0xd84201866a8e17 0x704136473586ba)))) (q (q (q (w 0xc9607e832484db 0xdba015c02b02a9 0x15042f4436f8732 0x6a610d81a88e6f) (w 0x6940d181e10bcd 0x8c611883208e73 0x1cee1db83fd063e 0x93c0d9834b0b4d)) (q (w 0x1cf613084d30d26 0x1c9e1d685ad0e4d 0xfc238ec3b10e39 0x16b434643f186d2) (w 0x16b439385108e7f 0x5bc13f85ae8e83 0x1cfc2cd87410b32 0xe361e1838c8e83))) (q (q (w 0x16c23a1c5ad0329 0x10142d74745880a 0x16c43a185b304fe 0x9c42d147418e82) (w 0x1d1e20485ae8e87 0x16ca3a4c1c308d5 0x6542d9474b880e 0x9823a7c4090e9b)) (q (w 0xccc2d447518106 0x16b43a747538b3e 0x103c24c81ba8e9f 0x1d5e3a785a48eab) (w 0x1d6614085af0e82 0x1b9a3adc6930d9d 0x552373c5ad032a 0x1d3c2d7475d876a)))))) (q (q (q (q (q (w 0x1d7e3a085a504ea 0x1b9a3b0c6830ad5 0x1b9e3a085a50ebe 0x1d2e3a0874b0b49) (w 0x168a37cc0830df1 0x66c2b5475f84ea 0x16841e5873d0106 0x9ec1d583b70b46)) (q (w 0x16943a785af04ea 0x166c3ac859f0e82 0x1d8239ec6e70e7e 0x131c1fd82610106) (w 0x1d3e2d681b3049e 0x16c23a5c73d0e95 0x1d3c2d3874b0e4e 0x9d413d85a30b42))) (q (q (w 0x167c39f859b0dce 0x1d042d287470eb2 0x6a2393c73d0b66 0xfe412c802f05fe) (w 0x5440aa839f0746 0xec409f85a10d3e 0xa7c0df854e8353 0xec41fa81a9073e)) (q (w 0xed439041a98526 0x16c414e85a10d3e 0x16b409f87270352 0x6a63ac87410b4a) (w 0x16942d684070e99 0x4521d1c74105ff 0xda42d3469f8b5a 0x134c349824f0366)))) (q (q (q (w 0x15ac1f9808304c2 0xa4c34f819302fe 0xe8c2d883a70a36 0x9d413d85a30b42) (w 0x6a42cc816f0b5e 0x16b439f859b0dce 0xc820bfc7590b3e 0xf2a0c9c31f03fe)) (q (w 0xd0c1e541a98696 0x1a040d441ff8772 0x1ad21d1c3a906d2 0x1bfc12a46818366) (w 0x1b9e14282528d3f 0x1bfe06680cf02c1 0x15020bec17d0229 0x14cc2ce4541853a))) (q (q (w 0x69419583470bf2 0x15c2390c505034e 0x1b0c04186050336 0x1abc0a5457184c6) (w 0x10240ca86048d5f 0xce417b47278bf6 0x68c1b183690bea 0x15c42f6473d834e)) (q (w 0x9dc13785718be2 0x1cfe28f83fb034a 0xa0c12f82bb05cd 0xfec1e281a50bda) (w 0x1cf41fb47418a3e 0x9c42f885410c06 0xcfc0f082350e82 0x13ec0d181a503ba))))) (q (q (q (q (w 0x1cfc2f48525096a 0x15c22a0c5210d26 0x15042f3827d04e6 0x150628f83fb034a) (w 0x16722b8c23505cd 0x69429945418a82 0xeb41fa473d834e 0x1c9e39385f08e7f)) (q (w 0x52a277c4ef09b1 0x1cf23a0c42508f2 0xeac0aa473d866e 0x6a61d481a88e8f) (w 0x12223a5c27f0bfd 0xee43984445888a 0xe3c1bc873a8e63 0x78416e824e8e77))) (q (q (w 0xfec25a84cd04be 0x1b4419e84f909fe 0x68e0d381a3034a 0xee41a3873b0795) (w 0x1cde14987368e77 0xf1a1c8c39d0721 0x1e438e474d867e 0x2f422281628e9f)) (q (w 0x111609684b6817b 0x1a4c13b87370a81 0x5c419f83c70a42 0x9f42f345418b3a) (w 0xf1a2a0c5cf0a82 0x1c3a39bc1710676 0x1abc12a4759875a 0x179c39e85f88ec3)))) (q (q (q (w 0x10921a7c34f068e 0x15043a543cf879e 0x16dc0d185f48a83 0x15042f883ab0752) (w 0x9d42f682810bce 0x68e1e5827b0bd2 0x1b6425a82dd0e71 0x132c26a85070ce6)) (q (w 0x1c841a785f90bea 0x68c19583470696 0xa042f385410be2 0x9d42f6827b0bd2) (w 0x16720d1c59d0b9e 0x1b0c26a85050e7a 0xedc1dc86050bf2 0x69413a85ed0346))) (q (q (w 0x179c2a085f10b9e 0x150439341a38502 0x2da0d1c1a30bfe 0x17ec34642dd80ea) (w 0x18404d434f8346 0xeb41ee83f08a0f 0xbdc14986ac87e3 0x16de0a284b68a83)) (q (w 0x1aea2e7c3a70795 0xd1c2e745e780f2 0x4e41d981568bdb 0x3400984bc82af) (w 0xc7a25ec6270022 0x3fc0f145f1877a 0x7f22fac375038e 0xc9a10bc217050a)))))))) (q (q (q (q (q (q (q (w 0x3922fcc379077a 0x1bc1b945fb805e 0xe6c1f946ad80ce 0x14dc06f438f871e) (w 0x4441858451010a 0xe413140df88da 0x147c24583fb02ca 0x742228c0850a4e)) (q (w 0x1b2413047218442 0x164c34647278912 0x1cf60d982fa8e73 0xf1c293848b0dfd) (w 0x1ce42c58171067e 0x163413f85950b12 0x164c341458984fa 0xb1439381688b1b))) (q (q (w 0x3342c685690106 0x164439c858b019e 0x9d42c740cd8b12 0x164c0ca40cd819a) (w 0x3342ca84090b2e 0x6f2066c5890b22 0xa7412940cf8436 0x8ce11981aa82d3)) (q (w 0x9622b4c16f078d 0xf743ac4259873a 0x162e1ea84b68b13 0x11da017c02f0379) (w 0x69c0684477834e 0x8260d3820881a3 0x13420d3c1a705d5 0xee40c942eb865a)))) (q (q (q (w 0x13461d687248327 0x148a10bc353042d 0xe2c1b74523865a 0x14761d8851c86df) (w 0xc8e1918397064d 0x14a2193c3b70351 0xa8c20f45298662 0xa5414d81fc883f)) (q (w 0x163e38487528b1b 0x11d22c8c5b704a9 0x13ec36c852d8a5a 0x5cc1e385210d26) (w 0xcc408045938672 0x1b14127459581e6 0x3343aa45978366 0x17d62fa82fa8b6f))) (q (q (w 0x132c35c84b309fa 0x1b1617486d9098e 0xba37fc3fb04c1 0xe8c18083030432) (w 0x1ab42c6421986d2 0xe8e06686d904aa 0x1952189c1c70625 0x12aa384c63d0812)) (q (w 0x67c2c244ab8c9e 0x1ce62f186710e4b 0x16ca3a5c40b0ce1 0x138c16947538676) (w 0x19a43b1c4330eab 0x71c13146058c0a 0xdd439981648ecb 0x7f414b824e8e67))))) (q (q (q (q (w 0x3341b985b70ecf 0x1fc09a81648ed3 0x103c21a80708ed7 0x88c0f2476d819a) (w 0xf1a3b7c1c304be 0x18ea3b8c2610e02 0x161a3b9c2c7058a 0x15de3b985770586)) (q (w 0x6543b9c4090ce1 0x102c3b947758cce 0xd6c20587108eef 0x1de620286488e23) (w 0x523bdc4050c8d 0x151c008800d0026 0x1fc042876c802b 0x1df627d831c8a8f))) (q (q (w 0xdc23bfc4ad03a1 0x3342404371819a 0x103e066840e8903 0x104a003c0cd000d) (w 0x3341b94413819a 0x1056066841486e7 0x11b2185c0cd0615 0x334237446d819a)) (q (w 0x446066811088df 0x1ab2353c0cd0d4d 0x33406f46ad819a 0x9ec1378636819b) (w 0x37c13a861c81bf 0x8ec2a54781878a 0x103c21347838c32 0x1a061748680884f)))) (q (q (q (w 0x1e161db83b90cbd 0x4c006801109b5 0xdcc0fe400d8c86 0x4e0b9874c8023) (w 0x97a3c3c0db0299 0x8223c4c2cd0386 0x1e2e0e381c90d5a 0x1db221dc4130875)) (q (w 0xaf4235478d80ae 0x6c4008478f8582 0x93c03580650f23 0x1e4e0e481c30822) (w 0x1b6a3a6c00b0e99 0x64a3cac3b9068e 0x64e1af835d068e 0x64e0c9827f0c85))) (q (q (w 0x13f40a683870da1 0x95c26784cb0846 0xa4c158856100da 0x36c0d9835b07ee) (w 0x13f607e832884af 0x642368c33b0b59 0x6461c583bd07e6 0xd6c1b083ad07e5)) (q (w 0x3a40e086d68f2f 0xd7c1ae8321063e 0xc0401783028daf 0xbe1af835b0406) (w 0x36c0f386d5020d 0xe041a084ab0366 0x54122823b008e 0xd6c1ae85ad02e6)))))) (q (q (q (q (q (w 0x81c1018205001a 0x91630a81930cc6 0x91436ac33f0b59 0x9160c986630c2a) (w 0xa4c14e83f70ccd 0xebc1f9479986b6 0x323cdc35b06c2 0x814101879d8816)) (q (w 0xc7a3cfc663040e 0x7bc0f583010716 0x193c36a86150702 0xd6c1ae832b0da2) (w 0xc1432741eb86be 0x7a408080d301b6 0xd74190831f01d2 0x11a40c8835f06b6))) (q (q (w 0xd6c1b083c70a4e 0x198c2d6834902e6 0x7a60c9866303d6 0x189c25582570489) (w 0xd841f983af0f2e 0xd6c10382050406 0x16b40b981e90c2a 0x11d20f7c1930cc6)) (q (w 0x118c27d848d07d6 0x6cc00a8047020e 0x81c102820301b6 0x8d436b424582e6) (w 0xbc1c080470716 0x80c1ae8341002a 0x18541ad8207040a 0x7ac12582450c9e)))) (q (q (q (w 0x16b40b981e90c2a 0x7bc33381930cc6 0x7ae1a0832083d3 0x7a431382770f39) (w 0x81410181ef0cce 0x7a60c98663040e 0xed438c80790841 0x199c13b879e83df)) (q (w 0xc7a122c1930f36 0xd7c1ae8321007e 0x3ec37e832884af 0x185207dc35f06ba) (w 0x12ac12a81b30692 0x54c0a883b300c2 0x11a4349810101a6 0x1c641e385270a42))) (q (q (w 0x81410180e90b5a 0x198c19585c7040e 0x101415d873487d7 0x199c15381b304a2) (w 0xecc1d885610956 0x26c1d2806100ea 0xf430a8635035a 0x7040f681d90076)) (q (w 0x95c07d83eb0652 0x80c1ae8361001e 0x198c1af8207040a 0x1cd2007c6270b8e) (w 0x1014321866b05aa 0x199c10281ab0816 0xee33183490762 0x5541d2805f0929))))) (q (q (q (q (w 0xf61af83610056 0xd7c1ae803b09f9 0x3f4190403b82ba 0x171c1af835d0076) (w 0xf40c9815d03d2 0x7a42e38245001e 0x942ef403b8326 0xf41d886670076)) (q (w 0x171c0c98663001e 0x742007c24503d2 0x3a012c46b0946 0x198c1ad83610322) (w 0xb543ce400f8326 0x199c10382050406 0x5c42d6403b8cc6 0xec31a80830ee2))) (q (q (w 0x1cd40cd82bb0b02 0x64c33184050cd6 0x7a42e381390bbe 0xd841c983f30cce) (w 0xe6412b832b06b6 0x9ac27e403b801e 0xd7c1ae80770136 0x125409c83990046)) (q (w 0x171c007813d0076 0x7b40d5403d83d2 0xf407e83210652 0x3c1cc81390076) (w 0x8141ae81e90b8e 0x99c293400f86be 0x185201dc73702e2 0x9ec14086270636)))) (q (q (q (w 0x185413e879c807b 0x81c10282030636 0x1cca02fc03d0cc6 0x185409585df01e6) (w 0x9e40f7802b0842 0x12ac01e85ad076a 0x814101820701c6 0xf603b815101a6)) (q (w 0xae1c583990055 0x34c01e805f0c4d 0x80c10380e30956 0xf603b8151040a) (w 0x24c13484030341 0xac01e84c1011a 0x1c7404d866700f6 0xd741b0802300ee))) (q (q (w 0x81c10282030226 0xd841d883f28047 0x1e74331402b86b6 0x80c13a8271007b) (w 0xac3338207040a 0x198c3a6828280bf 0x193c18085ad0792 0x80c30a81bd0d02)) (q (w 0x189c069835f06b6 0xa0413e803c811b 0x81c1028203011a 0x189c12986930a42) (w 0x23619a85ac807b 0x1854017832f0955 0xcac04686630502 0x1e431382a7007a))))))) (q (q (q (q (q (q (w 0x5540a9856100c2 0x8141018399037e 0x234331402f840e 0x16b201ec32b0796) (w 0x148432183c70016 0x158420886930816 0x18403c80750c4e 0x3cc04184d68127)) (q (w 0x18542d68581038e 0x190c335827d0336 0x10842ef840b080a 0x8c017803d0126) (w 0x17c31a800f0cb2 0xf6331802b0cce 0x19ac39a819b05b1 0x101c071c207040a))) (q (q (w 0xbc01e827f001a 0x8c10382050406 0x196402f802b0cce 0x24c04a402f801e) (w 0xeac2558663065a 0x814101802f0766 0x3c32c8023040e 0x262011c02b0cce)) (q (w 0x3cc363402b8f2e 0x15a4380867a805f 0x66c0cc85810bbe 0x1c441c580e2807b) (w 0x80c1b0800d0812 0x96c02fc207040a 0xe0417283f68127 0xd6c1ae84050cce)))) (q (q (q (w 0x18540e3803d0cd6 0x1b7201ec09304fa 0xd6c102820306ba 0x130413882730127) (w 0x81c1028203007a 0x8c2e3800f0cb2 0xa0413f8092807b 0x198c046803c8127)) (q (w 0xf600786590126 0x17e13e827300bd 0x19ac02f802b06a1 0x122c01785df0332) (w 0xf140b983c70a4e 0xae2d6832b0cb2 0x12ac3cc823b0b2d 0xd2c313800d008e))) (q (q (w 0x198c13d827f0d96 0x80c00a85ad0056 0x171c0078207040a 0x3e01e832b0046) (w 0x560b880f30209 0x1184011c483005d 0x1dfa01ec1010057 0x17ec180405f86e6)) (q (w 0x2c0bf408d8606 0x25612e81668127 0x26608b811d05f1 0xcc407980db0079) (w 0x38e06c8106807b 0x98a07dc4270091 0x19ca089c1cf010a 0xcdc362419187f6))))) (q (q (q (q (w 0x68606d81488327 0xbaa0d5c12f0291 0x7f207ac0f5039e 0x3c420a41ad859a) (w 0xac41fb41cf8222 0x7a61c1831483b3 0x10520f6c04703c9 0x1bc20a41ef810a)) (q (w 0xcc01c81048407 0x1e32103c1d1040b 0xfec3b8825f006e 0x9161a783c70a3e) (w 0x37600c80dd020d 0x93a128c22504c5 0xa1412742578b6e 0x9a625081fd0376))) (q (q (w 0x10920bbc1770519 0x9ae1ac810f0832 0xa3625081bb0ecd 0xaa216ac2870849) (w 0x1af216cc47109be 0x17ba172c379077a 0x7dc15442eb8786 0x9ae1ab826a862b)) (q (w 0x42190c1b7049d 0x3cc294876b06aa 0xe140bb81368653 0x159c0cc855282ef) (w 0x178c0cb858486a3 0xd76112841a86b7 0xb341afc2cf0a5d 0xe0601c810286c3)))) (q (q (q (w 0xe2e2ee81990cd1 0xe4e070810b026d 0x384082810901f1 0xf6c21243a5820e) (w 0x116422983a48757 0x17a1dac4130616 0x1a2c2f24015802a 0x1aec32943c38bc6)) (q (w 0x77c2db43c98bb2 0x49408243db8036 0x15b40cf85cc87d7 0xc2c09b43f38b6a) (w 0x15cc0cf861a826f 0x9f437044038ba2 0x147413e872c8833 0x11c628e8646884f))) (q (q (w 0x1b7a241c2ef084e 0x12ae2df849584fa 0x1452241c2ef0906 0x135e34e84c180ea) (w 0x12aa27ec4c10ab5 0x120c20884ab89ae 0x6cc17782530526 0xf1c290869304aa)) (q (w 0x113c22d83a48907 0x1aea22dc41b08d6 0x57c08244d780ea 0x117c1d24515884a) (w 0x117e0d38209089e 0x116a201c27d0805 0x16c22f8425050e 0xa1c28a445b876a)))))) (q (q (q (q (q (w 0x12a423b45158412 0x7dc14381d1084a 0xd161a285f88953 0x3cc2db80210205) (w 0x42294c3db038e 0x4122a9c1b50386 0x16c14384250622 0xdc10885b70936)) (q (w 0x160638685be8ac3 0x15842cbc021020d 0x71c3b8852708d2 0x147c1fd825f039a) (w 0xc3c2004561878e 0x126c02d8287084a 0x7342b0801b07b6 0xdc1088535038e))) (q (q (w 0xf1c28f83fb04be 0x11541d2430f8ee2 0x6ec24c84a108ae 0x70c22d44558b2e) (w 0x11a428f8455036a 0xdc10883c70a4e 0x1604354835a88ab 0x12640d38425079a)) (q (w 0xf6c0dd805b00fa 0xc3c22a801b03be 0x97c01b82110526 0x1dc41e3851f07f6) (w 0x186413e8646861f 0x10041e686a908ab 0x57c2548025044e 0x14d42db80210206)))) (q (q (q (w 0x1fc29483db0526 0x145222bc211006e 0xf6c0da855306e6 0x84401b807f0a52) (w 0x12a422b85808953 0x97c2938469061e 0x1dc41e3851f07f6 0x19c41ca86a8861f)) (q (w 0xf0c09c819902d6 0x17340cc85b482d7 0x19220b5c16b08af 0x1ce41f9868b0806) (w 0x4140ef83db00fa 0x1ec1a7816b01d2 0x100e01b82110526 0xf6c28ac5970b6d))) (q (q (w 0x100c03f84a90ac3 0x149c234834f061e 0xfec12f80370422 0xc3e3b883c70a3e) (w 0x3c1a8817d05b9 0x12a428a42dd88ae 0xd3c20282dd00fe 0x844149852708d2)) (q (w 0x147c1fd825f006e 0x100e1878771078e 0xf6c03f840505b9 0xd3c18784110806) (w 0x94c12a82110526 0x97c01b85210d26 0x1dc41e3851f07f6 0xf7c354430f8906))))) (q (q (q (q (w 0x157c20886650807 0x10941d9812b037e 0xd641ab85c50c9a 0x94c1498483061e) (w 0xf1c28f85210d26 0x3bc353430f801e 0x135c2f24483839a 0x5d421245158ace)) (q (w 0x77c254845a8b03 0xfec33981b50386 0x197222dc0370422 0x15921a2c619068a) (w 0x15b2254c51d0982 0x16d43a885978336 0x12a625485cd0332 0x12a22d6c4c10d55))) (q (q (w 0xfec14982ef0812 0xa7c14e83c70a3e 0xf0c09c81be8953 0x1fc2b0435186a2) (w 0xd3c2d683b306a2 0x844149852708d2 0x147c1fd825f006e 0xa7c14e8771078e)) (q (w 0x17341f885c086a3 0x10241a885cb0ac3 0x1dc41a784a908b6 0xfec12f852708d2) (w 0xa7414983c70a3e 0x17cc1ed810286a3 0x17740ac815f01a6 0x135c03a812b00b6)))) (q (q (q (w 0x19942af84250762 0xd441ac83570b8a 0xdc187829d053e 0x94c12a825f0422) (w 0x11a434984fb07f6 0x1dc429385210a3e 0x11c2187c34f078e 0xa4c260855b054e)) (q (w 0x1014288864686a3 0x3c17781990c92 0xa9c352864688b7 0xecc0df855b0526) (w 0x134408a44718272 0x66432484050c8e 0x16fc2eb845b0c7a 0x664394445b801e))) (q (q (w 0x144226bc5cd0953 0x6642f14511801e 0x177e28885c78ce2 0x1a321efc00f07bd) (w 0xf7c3ac45ef801e 0x135c2e385df07bf 0x5c422d840b0812 0xc3e1e2830f0016)) (q (w 0x1ac14c82a50021 0x135e00c86b688b7 0x642efc01d020d 0x12602a80488bf7) (w 0x18561ac83570849 0x17e22a1c27d0a85 0xecc21045f98692 0x15942f184c10c4f))))))))) (q (q (q (q (q (q (q (q (w 0x190e2fd82448c6b 0x149c234813f061e 0x9341bb464f878e 0x70c13e86188cb3) (w 0x1964323866508b6 0x97c01b864f054e 0x147c02b869307f6 0xd3c1e387710a42)) (q (w 0xd42327c13f061e 0x2c0b885d708e2 0xd9c20043518c9e 0x7f2238c1f707aa) (w 0x10404d464f8362 0x1c72331c1070cb3 0x4fc187866780c2 0x1b040ab872c8cd7))) (q (q (w 0x10408380d3080a 0x11a403d809b04fa 0x2ec3bd83c70a4e 0xdc349824f0876) (w 0xd3c3b883fb04be 0x19ee1e385210a3e 0x4142a980eb08e1 0x149c23481b1038e)) (q (w 0xdc1b985130a6a 0xf1c28f83fb04be 0x1aae389869d8ee2 0x1aaa35bc4050cc9) (w 0x1ec04d827d0082 0x1adc349824f0ee2 0x19ec3bd83c70a42 0x1a4c127801f0cd6)))) (q (q (q (w 0xf1c3b8852100ae 0x4fc1878061069e 0x1c743bd435186a2 0xc3c03083510016) (w 0x4342384351827e 0x16dc29480cb0aa6 0xdcc06d80d50a26 0x122c096807f0d2a)) (q (w 0x14d4293842308d2 0x147c1fd825f006e 0x94c12a82110ee2 0x11c61e385210d26) (w 0x154c3c583d50849 0x19ae03381b30362 0xed600f81b30769 0xed4127845b0c85))) (q (q (w 0x1042dc81c3038e 0x1ec1a7809b04fa 0x1484349852708d2 0x147c1fd825f006e) (w 0x15c03085c5078e 0x89c1b346438ee2 0xf5c0b0840101e6 0x1a72086c10d0266)) (q (w 0x147c1fd825f03be 0xd3c00f870d078e 0x190c3b880570b8a 0x19ee1a8830f0b7e) (w 0x1e3422d81c30e19 0xfec12f8037069e 0x15c2e283c70a3e 0x19ec12785fb0ee2))))) (q (q (q (q (w 0x11a41a8830f0b7e 0xf1c29086930a4e 0x76e08e81da8cf7 0x1a7606d831d029e) (w 0x1a54238c0d908e1 0x4441f584008d57 0xa1c06a8425025e 0x71c2a981070412)) (q (w 0x11a434e85b707b6 0x14d427d85270846 0x1a4c12982550422 0xdcc28684150a42) (w 0x147c1fd825f006e 0x17721f5c771078e 0xfaa365c00f0d1a 0x1a342ec43eb869e))) (q (q (w 0x1b5635286d1801e 0xfac098814d01b6 0xa4c1f085270846 0x1b2c290869304a6) (w 0x6e436a46d7878e 0x94c14982550dae 0x1b5e1e385210d26 0x4b434a861508e1)) (q (w 0x108c28f834f0dae 0x41a238c3c70a4e 0x11a433146d78082 0x1b861e386dd8a4e) (w 0x1b82296c52d049d 0x9f42aa46e181b6 0x1bf415886d48dfb 0x1c06036866b0dfb)))) (q (q (q (w 0x93c388c2930da9 0x1a4c0a287010e27 0x18436586e10a42 0x147c1fd825f006e) (w 0x1b2e3b8807b078e 0x1bf4380c1df020d 0x1b84036852708d2 0x147c1fd825f00c2)) (q (w 0x1c4c3b8807b078e 0x1a4c03d86e10d96 0x1dc41e380610a42 0x3ea365c34f08e2) (w 0xd3c08d810700aa 0x63c1eb840080ab 0x17c113822900aa 0xd3c20a84910e42))) (q (q (w 0x89e0d985928237 0x36c2ca81490236 0x17a2c9c12d07c2 0x6ec370c1f3005e) (w 0x1bc35684a10cd6 0x4b430a834f00ce 0x4b406a80ca8dfb 0xfd41d685448e27)) (q (w 0x46c2128047079a 0x41c08080f30412 0xa4c08687130292 0x18542c986fd049e) (w 0x1b2c3a8812d0192 0x105425685130896 0x1b403780670d5a 0x11a4245834f08e2)))))) (q (q (q (q (q (w 0x1a4c29384310846 0x97c01b85350a42 0x1dc41e3851f07f6 0xfaa238c67b07c2) (w 0x36c0dc814d0262 0x1a4c12a85270846 0x1a922a2c3c70a42 0x1a4c12985938526)) (q (w 0x18f41e386cb8a42 0x15161f086410a8a 0x3c37ec68d0bad 0x1c4e06d87128e33) (w 0x46c39ac1dd0505 0x1c4c0a4810101e6 0x1d44096810d0192 0x12b4289844b0e32))) (q (q (w 0x1bc03386ad082a 0x11c4320854500da 0x92c1e283e10cf6 0x11a4245834f04b6) (w 0x14d429384310846 0x147c1fd825f006e 0xfaa238c771078e 0x10141ad43eb880a)) (q (w 0x6c083454580fa 0x11a43b3c0d90e9b 0x148434982550a4e 0x15141f5477b878e) (w 0xfae35b87710ef6 0x83c2a2c3d508d5 0x1e2c12781e7084a 0x10430c81c30cd6)))) (q (q (q (w 0x184323809b04fa 0xd3c0378067082a 0x1ec06d8145080a 0x1adc29284b50d26) (w 0xfec12f83eb006e 0x1dc41e385210a3e 0x1ec1f580610cc6 0xf1c3b8852708d2)) (q (w 0x149c21186aa87d7 0x11c2a546ab878e 0x41c08080f30236 0x1c4c0a484050192) (w 0x12b4289844b021a 0x1b403786ad082a 0x1d44096807f0d56 0x11c433d86b707d6))) (q (q (w 0xfec29a825f006e 0x122c23484230862 0xf1c3b885270a3e 0x5cc2df410d869e) (w 0x4361a8810d0016 0x46e33a86730935 0x4321a8c6350b95 0xbb42f8410d8812)) (q (w 0x10321f5c34106f2 0x36c2db8553052e 0x11c61b9853d0422 0x1c041f6869d0b6d) (w 0xdcc2868471029e 0x149c2118469069e 0x94c12a821109f6 0x97c01b85210d26))))) (q (q (q (q (w 0x1dc41e3851f07f6 0x67c2bd43ed82e6 0x17c603e852e88e3 0x9542f8876707d9) (w 0x149c23485210d26 0xe2c0b98771078e 0x12740e181ba87db 0xaa426e84df0836)) (q (w 0x11cc23b449d8422 0x69a26fc1c3038e 0x6ec24d8499039a 0x12741f3842509be) (w 0x11cc1d545f18422 0xc3a1d5c1c309be 0x183a1f6c10d07da 0xa2a31ac63d04fa))) (q (q (w 0x103231ac63507e2 0x14f43c5842507c6 0x73423b467b828a 0xa8c1f1828d084a) (w 0x51433d86ab881a 0xf1c29086930a3e 0x1bc033830b02e6 0x19ee1a786ad0a7a)) (q (w 0x1dee151829708d5 0x10540e1877f881a 0x19c03786ad0a7a 0x1e660cc85d88f2f) (w 0x664074871b0bb5 0xa340e687990202 0x1484349840d0546 0x1bc356853d0382)))) (q (q (q (w 0x11a433d87970516 0xd3c0b983c70a4e 0x73406d8662839b 0x11a403d80610716) (w 0xdc0b983c70a4e 0x18f4158855c839b 0x18341588554851b 0xda41a683048aab)) (q (w 0x10941e8840c860b 0x70c3c581b108d6 0x1964082455d828a 0xfbc1e984810cf7) (w 0x149c234807b081a 0x17c109838b0a62 0x1a4c12785b703e6 0xd3c3b880370a42))) (q (q (w 0xf1c28f83fb04be 0x3540a3855d0e37 0x1bc033841500c2 0xd3c01b86ad0a7a) (w 0xfec12f81cd049e 0x148434987710a3e 0x1e5e1c58173078e 0xe2c38d81830901)) (q (w 0x93c2db81f300be 0x1dc401b85210d26 0x147c1fd825f069e 0x1c6e2068173078e) (w 0x40438d81890241 0x1c042db82150426 0x97c01b852708d2 0xd3c3b8851f07f6))))))) (q (q (q (q (q (q (w 0xf1c2908693049e 0x1843cb840d02e6 0x1bc01b86ad0a7a 0x97c0e6834f00ce) (w 0xf1c3b8851f07f6 0x36c36e412182e6 0xf1c030807b0242 0x4341f681730ee2)) (q (w 0x6ae0c181aa8243 0x2ac22d8229017d 0x9f42e840ab8162 0x2c614581990bae) (w 0x10341f783d10f26 0x7361a783730a7a 0xed60e381df0769 0x45c08c80ab0399))) (q (q (w 0x1c229826b01c2 0x743c6843b0616 0x149c2238057069e 0xdc29085310d26) (w 0xf1c28f83fb04be 0xa4c16e40ab8ee2 0x1c7432185be839b 0x1ec030866285bb)) (q (w 0x1dc41e3852708d2 0xb7422a40ab8156 0xf4c0c283ee85bb 0x116c0e182dc830b) (w 0x1841a7878d054e 0xfec12f803700ae 0x93437d87710a3e 0x2ac1e3852109f6)))) (q (q (q (w 0xfa4074816a85bb 0x6400e85eb0206 0x1dc403d829305ba 0x148427d852708d2) (w 0x175a16ec0ab078e 0x1b6414581990832 0x2ac17782dd049e 0x4341e385210d26)) (q (w 0x1bf2055c12107da 0x2ae00780ab0016 0x2fa090c1f30629 0x111c23481010246) (w 0xd3c24081008247 0x49c06080be85bb 0x120408284c901f6 0x4440fb809f00be))) (q (q (w 0xb52060c34f082a 0x36c108855308ee 0x185434a825304aa 0x79a093c1c7025a) (w 0x44216ac6c701fe 0x16da18ac10101d6 0xfb612982550422 0x95e0f9812104ad)) (q (w 0xa1c20cc1750971 0x18541a7877e8903 0x5c41e3851f025a 0x41a321c1c30a7a) (w 0x93c36c81df0aba 0x108c23481270c86 0x185429086930a4e 0x5c41e3851f025a))))) (q (q (q (q (w 0xdcc29e830b082a 0x36c1f64127869e 0x1854355455d8d2a 0x14f4185851f025a) (w 0x1484349812706e6 0x36c1a78171078e 0x1aae29e840c8c87 0x1b842db46dd86e6)) (q (w 0x122c06d8643049e 0x149c2908693024e 0x1fc0428171078e 0xb7423b4643869e) (w 0xf940c18189084a 0xc2c09686150dba 0x60c18a43e5869e 0x1c841148055081a))) (q (q (w 0x5241f2859500be 0x157403680c90c86 0x12b429e844b024e 0x1fc1a78373082a) (w 0x108c23480850106 0x148434985270862 0xf1c28f812d0c2a 0x36434a412782e2)) (q (w 0x83c16a431580de 0x138412682870552 0x3ac363428780da 0xf641f2c0cd05ab) (w 0xa1c12781b103fa 0xa1e0e1812d01aa 0x5242408701049d 0x93a143c12d050e)))) (q (q (q (w 0xa1c3bd83d10c9e 0x4b430a878b084a 0x138412b42878386 0xc54093425786e6) (w 0x5c41e385270846 0x21408686dc824f 0x2ac0b8877100fe 0xf443c9440d869e)) (q (w 0x4140af8615084a 0x1034153824f03be 0x1a4c293846908ee 0x49c18782450a42) (w 0xd3c03f830b021a 0x97c0e38771010a 0x5c41e3851f07f6 0x1bec22d44818156))) (q (q (w 0x70c24081b30db2 0x1a4c042807f069e 0xc3c122852109f6 0x147c1fd825f024e) (w 0x5c40868771078e 0x9240f444818156 0x38408b810907de 0x84c02f80f30202)) (q (w 0xa9c12785b703e6 0x1a4c2938469081a 0x91435c85210a62 0xfec12f8127061e) (w 0x144c08683c70a3e 0x1fc185845306e6 0x5c43b88085069e 0x191a0f4c4810156)))))) (q (q (q (q (q (w 0x92632485bf0d16 0xf4417a872f07dd 0x17c07983290076 0xfec12f86b902e2) (w 0x3ac0c281108653 0x41c08280d705ea 0x1ec19481f90cb2 0x14c429384690916)) (q (w 0x1fc20a80610a3e 0x107c1a78771010a 0x1a4c12282a7049e 0x10340b883c70a42) (w 0x49c187848103d2 0xf1c28f83fb04be 0x2ac0b88771021a 0xbd630385c483d3))) (q (q (w 0x49c18785fb03d1 0x147c23483fb04be 0x5c41e387710a4e 0x1992055c10d0156) (w 0x49e334864d07e2 0x4c41d585810295 0x1cd20f4c4df0aa6 0x92c1e2825b05b6)) (q (w 0x16dc1ed80e28653 0x109408d847681c7 0x124c0c781750c2a 0x534250849f01aa) (w 0xc09881bb0296 0xd3c12680e307f6 0x1b3c293842308d2 0x97c01b85210d26)))) (q (q (q (w 0x1dc41e3851f07f6 0xa6c14a832902e6 0x40409180f881c7 0x11a409781450146) (w 0x12e40bc80be8147 0xb8422380a3084a 0x116420a843f0876 0x28e1a780570826)) (q (w 0x2fe30785f90c95 0x2fe05f873f0689 0x2fc338873f0ca9 0x10941e686c701d2) (w 0x8a423b80a3025a 0x70424581730cea 0xdc02b830b0526 0x16341a783fb04be))) (q (q (w 0x95403786ad024e 0xd3c149829501c6 0x148434986cf0a4e 0x147c1fd825f006e) (w 0xca40b98771078e 0x152c3ac86d08147 0xc440a28425079a 0x31407d8105020e)) (q (w 0x11a428f834f0876 0xdc0b983c70a4e 0x122c017806f00ae 0xb8c0f9805f0a4e) (w 0xdc03785b7041a 0xca428f83fb04be 0xd3c3b8825300ae 0x13b42908693049e))))) (q (q (q (q (w 0x28c0b983c70a4a 0x2ac205810d0156 0x2fe34585148147 0xf1c29384690bbd) (w 0x28c18782450032 0x1582071c0ab053e 0x38c0b88351017e 0x434149829d053e)) (q (w 0x28c18780610156 0x30c10682e2817f 0xd3c1da843b0b6e 0x38e01b801f00ae) (w 0x3ea07cc3290155 0x83400a82e3018e 0x3e41a785b703e6 0x7c01b824501c6))) (q (q (w 0xfec276824f04be 0x149402b84690d26 0x1dc429385210a3e 0x28c18780ab078e) (w 0x1d641e44015817e 0x179205fc3dd0952 0x2fc071c5cd0d76 0x540b8840b0b8e)) (q (w 0xf14051830f00c2 0x63a00ac0ab021a 0x4c409784150922 0x53c14e81b9023a) (w 0x94c12a831d029a 0x36c3678173069e 0x11d40ed848c8147 0x1ab4286829b049a)))) (q (q (q (w 0x1dc401b80a3069e 0x1a4c28f83fb04be 0x148427d85270846 0x65205fc173078e) (w 0x1a342f240f9801e 0x47607c811b801e 0x48e2fc819b0af9 0x48e091819b0ae5)) (q (w 0xdb425f82ad0ddd 0x48e09185670b0e 0x19c439685f90cb9 0x87c01d80e90246) (w 0x474041859500be 0x70436782ef021a 0x1bc033834f00c2 0x97c3b880370146))) (q (q (w 0x11a4211851f07f6 0x1b6406d84fb0a4e 0x1a4c05580bf049e 0x540b983c70a42) (w 0x912051c0ab0816 0x54055829f01ba 0x149c23480a3061e 0x26405940bf878e)) (q (w 0x10941ec80c10096 0x8fc1748177013e 0xb8c110872103fa 0x1ae421d826b0186) (w 0x131425680070616 0x12e1a7803706e6 0x34c2a681510b2d 0x31c07d81070106)))))))) (q (q (q (q (q (q (q (w 0x12b4030872105c6 0x12c1a7803706e6 0x93c0dc81b7048a 0x97c05f86930db2) (w 0x13ec29284ed07f6 0x11a422384430a42 0x147c18780570a4e 0x2ac00a80a3078e)) (q (w 0x173204cc771021a 0x34c0a8809f8b2e 0x20c04c80f30076 0x11a4030810d0096) (w 0x13ec2938443088e 0x2ac36c852509da 0x93c0dc8245036e 0x542908693017e))) (q (q (w 0xf1c28f83fb04be 0x28c187877100ae 0x6540718670802b 0x1a342f1404b801e) (w 0x184086804a8133 0x540b880a3061e 0x7b200ac0ab0816 0xb9c2a58619046a)) (q (w 0x7240f440a384fa 0x176205fc6190157 0x3761f880c188e2 0x1af4173837d07ed) (w 0x18f42ec828d077e 0x1904158855e81c7 0x6c40e48552821b 0xd40188104823b)))) (q (q (q (w 0x15cc0cf85d08247 0x98c04086ac824f 0x19c0d8811d03fa 0x25a0a7c2cf0596) (w 0xa4c173854b046a 0x67c2c2814f049e 0x199415d827d0c32 0x175c0cf857882ef)) (q (w 0xe02093c12704fa 0x20413181798066 0xb3c16581fd0d5a 0x6cc0db8127032b) (w 0x14b2093c0db069e 0x49c0edc4fb0d26 0x49e27d80db0be6 0x7a62b782eb0af9))) (q (q (w 0x7a40cf82e50bb5 0x6dc3c7841501ea 0x147c35c82bb03b6 0x148427d80db0be6) (w 0x49c1628173078e 0x149c2348521069e 0x5cc1e3851f07f6 0x40a07ac06700de)) (q (w 0x5e413180350062 0x183c2aa86a4824f 0x104385417984fa 0xab4006824103e2) (w 0x10ec13181c107f2 0xe5c1cd83a1024e 0xd34182830101a6 0x183404583ad06d2))))) (q (q (q (q (w 0x175c31e855b0af2 0x82c0d8834f02f2 0x17f4190400d835e 0x2fc051408b83fa) (w 0x1b54332864704fa 0x37432a40a3869e 0x1c942f140bf8d4a 0xb1405f873881bb)) (q (w 0x1b9c14982110146 0x28e15d825304aa 0x18d414685890235 0xe2c1a7852f029e) (w 0x5dc32340bf80da 0x2fc33881798bc6 0xfc407140bf869e 0x2fc127829302f2))) (q (q (w 0x1b408d82bb069e 0x3742c480c0817f 0x28c08d80bf058a 0x1b541ad40a387f6) (w 0xc2205fc2530526 0x1ab409380d3071e 0x4341d6836903fa 0x1b41a786d5051a)) (q (w 0xa4c127800d035e 0x19c037806d0daa 0xb2416680bf0132 0xfec05182c305a2) (w 0x1054285400d801e 0x17f40dc81310d3a 0x36c1298255029a 0x67c16285848133)))) (q (q (q (w 0x3d42f181770c8e 0x36c09380990236 0x149425a800d07f6 0x13ec00a851f08d2) (w 0x149c21185210d26 0x28e1a78173078e 0x28c16482cd0115 0x17cc09380990d5a)) (q (w 0x541a7800d01b6 0x1a4c293842308d2 0x147c1fd852109f6 0x5cc1e38525096a) (w 0x22e3cc8654801b 0xdca04cc04303c9 0x5340dc82170262 0x36c1298255063a))) (q (q (w 0xb3c21d82628147 0x6e40988225017f 0xd3c12a814d0146 0x4bc16e40a381b6) (w 0x98c03f840e8183 0x844154849d09ba 0x1c4c03f805c81bb 0x122c2928181015a)) (q (w 0x114428f8615062a 0x1a4c129812d0296 0x149c21186950a42 0x98a056c173078e) (w 0x126c20a80ab00fe 0x37416082c30f1e 0x9543738211015a 0xfec290869304a6)))))) (q (q (q (q (q (w 0x18542938423062a 0xf1c09684510a3e 0x3cc02f40ab82e6 0x98c071c165015b) (w 0x4b404182cf029e 0xbc23b40f580ce 0x4360968289084a 0x8240a484190849)) (q (w 0x79436380f301fe 0xb4c112822304ae 0x4340bbc4e9025a 0x19c18586ad00da) (w 0xfec096861501ea 0x32c1eb817a82f3 0x32e09680d5028e 0x63c084805100a9))) (q (q (w 0xbc104842502ea 0x834065814900ab 0xb3405081fd0362 0x3d406481790592) (w 0x1b4096861507f6 0x103c24784490d5a 0x104c21680070882 0x2b2084c34f00ce)) (q (w 0x20c1318165050e 0x1b409683fb02ee 0x2b603384150d5a 0x58c12e81e100a9) (w 0x32405080cb0292 0x48410780ad05a2 0x42412782850552 0x1a4c21884690916)))) (q (q (q (w 0x185429284b50a42 0x1ab4270806d0a3e 0x1104207848f0892 0x19c209842d000e) (w 0x108c18a80150156 0xf1c09684510a4e 0x1561a7800d02e6 0x1952050c25d01c5)) (q (w 0x2b63ac857b0336 0x2b4338819b0d81 0x5741048425079a 0x284131802f025a) (w 0x1e3c2c6824f0362 0x15416282c10586 0x2ac03386ad082a 0x1a4c2458015069e))) (q (q (w 0x108c18a83fb0a42 0x114428f86150a4e 0x340b983c7025a 0xd3c35686aa80ab) (w 0x17f414282a88143 0x28416481ac8157 0x1854055824f036e 0x138403680db025a)) (q (w 0xc82050c34f0d5a 0x284160878f0b1a 0x1a5403386ad082a 0x1854228805501b6) (w 0xd3c006812d062a 0x149c211851f002a 0xf1c29084fb0d26 0x10141c5400d82e6))))) (q (q (q (q (w 0x154c05f81fc80ab 0x4c42db837300aa 0xdc418c40a1869e 0x138c03e80ef05a6) (w 0x10cc353837301a2 0x792055c1fd08d6 0x8240dd831901fe 0x12d428f86b90942)) (q (w 0x3fc09440ad8a4a 0x69c0778318817f 0x2fc0f281bb0932 0x8b411580ad08de) (w 0x109413180ab0446 0x3540c183e70be2 0x28430a814d0296 0x1c7c29284b50d72))) (q (q (w 0x1b9c12982a3053a 0x147c1fd869304aa 0xf1c29384230a42 0x412050c34f02e6) (w 0x126c353804301da 0x32e0918262817f 0x15405f80e3844a 0x49c06a834f025e)) (q (w 0x127c23b40ed82e6 0xd40f283190376 0x98c111822b0062 0xf9c2f880bf084a) (w 0x3b430a814b0306 0x1ae4050812701aa 0xa7438f8525096a 0x95437382530546)))) (q (q (q (w 0x148428f83fb0d26 0xf1c29384690846 0x9543b3834f02e6 0x1484349852708d2) (w 0x98a050c173078e 0x6542db843b0e02 0x9341f783530426 0x5140938143070a)) (q (w 0x2fe1a7806700de 0x6543bd843b04a1 0x19c0378127082a 0x154076c2a3069e) (w 0x11a40a280bf049e 0x147c1fd85310a4e 0x5cc1e385210d26 0xde40f540558142))) (q (q (w 0x14ba05fc3bd05da 0x53c3aa41098596 0xd7c037849b0866 0x4861fd8615069e) (w 0x484091c1b10161 0x147c02a84050212 0x5cc00680a1078e 0x426006840b002a)) (q (w 0x894167808704c5 0x1ab400381fd087a 0x21e033806f069e 0x4860e4804303c5) (w 0xfec040820504c5 0x20420282d28103 0x11a41a7843309c6 0xf1c28f86150a4e))))))) (q (q (w 0xd841518285053a 0x93c14282a3010e 0x28402a86150212 0x3428f83fb002a) (w 0x5cc1e385210d26 0x10941b280c080ab 0x98c02f82e90a46 0x10ec36c81f70512)) (q (w 0x19c0ca80ed010e 0x17cc09380a300de 0xd3c02a80db083e 0x149c2118469002a) (w 0xfec29084fb0d26 0x340b983c70a3e 0xab 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(5,15099961385),(6,37481164988541537834410025),(7,235),(8,262470492037476332790507159556),(9,1693419985244168233),(10,4464580491881843695657),(17,15237474506435725795369),(18,2150187984958800258232302042628102),(21,10957829881335109820457),(23,11437445227251558162473),(29,36573843421003665807556644),(30,3800484173536549052457),(36,45199106610914671850789947142744096772),(37,666602022405324852),(42,36573843357969764571324457),(46,15827531609519291531283),(47,252563344724350999821138575364),(68,1143997327339405366),(69,125352782102582),(70,9003074085041039229108),(73,1843257),(74,93695256293359969857101862),(75,99135754491495030840434705),(76,99135754491495030974652423),(79,98964502642718),(82,1270082716897075218),(85,9883658030685567868263594763410570903582221229113163089734281668790894596),(86,37272495592149470874300367221658348349984134701060),(88,69275675590710),(94,232749654376493142173167075350),(95,140203236565158),(101,846840451219166209575762599943),(102,231979223440663917566649083371293077455485437705601028),(103,1067469673342738564),(104,218259904036963),(110,255926110522955363508267945759817825448700082483412996),(111,14295171158),(112,10773348927599370608644),(113,6937316976387704813323665627488263),(115,15302172813),(122,17176050721815927769431623231802526396746888497636405999091716),(123,10847144907794660253702),(124,255),(125,21763099804354644795244548),(134,68629590143429208221227682704239534121),(136,1783483730447679532),(137,1540287703248461831),(141,17046683702),(142,2150158273491421285300415744196626),(144,99135754523020228232028167),(145,4649011898873446703158),(147,846840451219166201878174531591),(148,1950119114945380366),(155,163425616602537183589726994436),(168,12148048020),(171,1031424932129833108),(173,107603732813436196976631876),(180,1531292599292960788),(181,66497045073446297840042036),(190,1917083),(191,466984),(194,14020088505352482938909),(200,1860043277261791305),(201,255046176864326375480163336233),(206,17114677431),(208,93091014622876103306788905),(209,1491011),(211,213861857525859),(212,16712122597),(213,11363757331797856657444),(221,11953940561512800755716),(222,954875284611965060),(223,134152566751389),(230,567504683963678748),(231,17613609726801645310645872814238875652),(232,12027736546106405347334),(233,12027736550504854511622),(236,139104060448925),(247,119989097627488584571437060),(254,15053020595190753755202),(255,136905574113509),(257,119989023840511190087385094),(259,6612798422729536300421297610358825),(260,224307217989731),(268,626472924513729498758143181000),(275,76469022657601429519638569),(279,139654687866976),(280,616568497283720817802066059390),(281,1076477972109123718),(292,8265132206217455468596),(296,1540283305202147350),(300,9261364524271848161428),(306,15643410979491829702687),(307,15975348772982795583524),(308,555397317154975466006884425784626829082628),(310,9076798001593969721415),(325,139646433230920),(347,9335169515514481582200),(362,11437233557519181668393),(364,2515281263158786803703400460992540),(378,990861195576434740),(383,15033409576),(389,1823994134176776196),(393,108202919607636519910301769),(394,93091752605228492617228293),(397,31133566489239492302766102),(401,1071984270166769830),(402,74357498236005667501949062),(403,17114800357),(423,67),(429,138546787041310),(430,117571947095157761389420610),(432,52232641437750),(435,1648378493358686254),(438,16980222109),(439,16577757365),(441,1842008532686258180),(442,13208332683068834390054),(443,1531362973674283076),(452,235303676428338),(453,8456593462),(454,1040432131183132807),(456,16980345043),(457,8194816467083355486296141260275716),(465,462801633332184016474497205829285567700998),(466,27041058897632974585024688894688022616954728660996),(474,1814552550372260038246842998198300219746487515378998198278),(481,8117387147078643187766),(487,1860056473481789490),(493,247610980067397176060280905734),(495,2072805),(498,1900373798425918812705989290977633797357275371446139502596),(501,140203236565190),(502,6896266878941755315403101130768388),(505,810717205783543838),(507,16980476124),(509,3383639),(513,139103926190261),(519,1751936540138848260),(520,1531292598487195668),(521,1769950938648330244),(522,1787965337157812228),(523,38386973855493776128655380),(525,14352044320389790793794),(526,31435871731112846156939286),(527,1878069770868924493),(528,134152700993684),(529,3547445),(530,227057339220018),(531,68917073743758464402497605),(532,3252489),(533,3285261),(535,3350799),(536,3547409),(537,14499618272979467206722),(539,3252501),(541,19949268407121976427069444),(545,3547421),(546,1878068121399910453),(550,3350817),(552,13909236875534600126471),(554,138546787385416),(555,98964502659124),(557,2150165700526935801809428260470790),(559,3300651863796856767695184347217052782416674820),(562,3481897),(564,3547433),(565,14610298737421724516418),(566,1819512527466643500),(569,14942340130748496445506),(570,107598382910851808959569961),(573,3416373),(577,144296839210555928168030771995941166981159),(581,3547447),(586,8412728706489465217076),(587,3187015),(589,2150183033198643116711202311913476),(591,3318085),(593,3252551),(595,3285319),(597,564567152376369917666219425820),(601,3481929),(602,3514697),(603,229256362475570),(604,15053110685878018850874),(605,1531277205324800068),(606,981901280825409620),(607,1144034165945630846),(608,125359090999453),(612,13208364209916567396390),(614,3514709),(616,16980418747),(619,89464347826474012186419205),(621,1008886589873487968),(623,2150183035919168982243682177048642),(627,1117012568181407864),(630,3514721),(631,1544765462205054998),(632,11437526309087281061919),(633,122407650373614628820762655),(634,9371972920119111884869),(635,9003002017000365129797),(637,3416421),(638,8412724224886513074204),(641,2941225),(642,3481959),(643,10067443733),(648,16980410549),(651,6443155528),(652,1144050653183541345),(653,139104597393628),(654,139103523537077),(657,4464598511229094789156),(660,221502997050040155056564727992885249834809685857943558),(661,1396146674501599251),(663,8456159262),(664,3416445),(665,108202698242201285109932073),(666,3383679),(667,93693817303195486557224967),(672,7221164292126739278796507256168516),(673,15100084240),(674,119688342168844044039979074),(675,215421516141055859897210675204),(692,1693419987324559413),(696,123709958094929),(699,1144031963700273247),(704,1860040526267899954),(709,1878070870179274802),(710,123314344747336099095494722),(711,126457259958377),(712,1032544755960121346228140548133),(713,16980418653),(714,89464311135656095477211172),(726,8412706189043836092444),(731,247610980104290664207699984388),(743,139104933036264),(755,139102516601013),(757,107598382910851807147368453),(758,139104933036263),(759,183),(760,309052973786958668513041360132630424808235081111142404),(761,1603340298196131876),(762,487343506729484181095382454188539709521961),(763,139100503318692),(765,10920940896786378301445),(766,13134550210374026240036),(768,1116972980930379896),(770,628911624662493794067850821662),(773,8053768264),(778,27716837426),(787,125906363785364),(812,10067542025),(817,89466045341294595007651876),(819,16980025365),(821,37726427255218218923819748748294928732881879736326),(825,1540287703718486089),(827,12654934852911363571720),(828,11437373169657520234527),(829,89466045341294595007651878),(830,1067452076055625780),(831,134702322122872),(832,31435871794169839217836052),(833,1917087),(834,16710795336),(835,16710893640),(836,8053850184),(839,123709420126280),(840,2548021),(841,3416405),(842,11363739315200122454036),(843,86867861635102),(844,140204713083116),(845,98964100153396),(847,32644834507279763442794516),(848,102767992528886347565015060),(849,1116974629257904180),(850,16980418780),(852,139104999932085),(854,15089819494550180372486),(855,12580949705037439189012),(856,25692182676235614008147988),(857,2924885),(858,31435797993682745161973780),(859,138546988916843),(860,3383655),(863,26296719373020322945351702),(864,9297978755151536250903),(865,1540300898059345990),(866,2109625644956638050465994297081897),(867,1396146674501853222),(868,3514711),(869,1697996163108216852),(870,89464348029144242762096678),(871,1531277205324603421),(872,15301640246),(873,12654718666383810674710),(875,10921089541963367391268),(876,1531279404817883209),(877,136905708339381),(879,8412616116498780954676),(881,138546921832478),(882,732891031327367257607480066056),(883,1531276106215890964),(884,136905574121703),(885,9933226007),(886,9371765743541136334889),(888,186926976696405),(889,1144013269788008500),(890,16712106215),(891,1531279404348022804),(892,28413151353713248679747604),(893,1603340298196131908),(895,227055460081686),(897,1121524412534292534),(898,102767107193235758475804692),(899,9372081014208897974367),(900,1144039664711049316),(902,123707138310196),(903,139105000128741),(904,139094932561974),(905,3456759796463128548495021636956875970997960708),(906,15235195044),(907,16644497528),(908,15033172022),(910,16980025492),(911,1531292598487392285),(913,102767845067537494347546709),(915,170980367065110),(916,1116992775226073129),(917,1116992766971650089),(918,9298185943824139460677),(920,1148554809681100897),(921,2089338279360887753966861708214294),(923,1693419987123232809),(924,1134976383651856414),(925,17114800359),(926,107598235323386772274618404),(928,36875853330331404425642004),(929,15100198952),(930,138546988916776),(931,136901345820820),(932,980480550969046753614878007362),(933,1144052852273913953),(934,89464347885029053880893445),(935,16980287669),(936,1540282755446136863),(937,1143983582705688677),(939,15033376808),(940,16980590821),(941,1878054376632131613),(942,117110136520852),(943,16710811688),(944,25692182694251661986512916),(945,2555846082366163931527589801771038),(946,1540287703248609302),(948,3791296842547965798876687812898302277837701124),(949,11437373169657520111635),(950,19949194611137382822494212),(951,103375259109585343207776264),(952,4464580491881843458070),(953,1144052852139696225),(954,138546787590241),(955,139654889152609),(956,1144037459044016224),(957,119688268305299409180672066),(958,8458527408431780868292013197697044),(960,16710811732),(961,1135017065582436433),(962,136905774579814),(963,93091014604860055328464916),(964,1540300897388191817),(967,119687567288493311217205314),(968,17614096571487847391846150224063021060),(970,16711999669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88c11583730159 0x109413180ab00fe 0x3540c183e70be2 0x1b9c0a5829d0546) (w 0xfec12982550d2a 0x1484349871f0d72 0x18542938423062a 0xf1c09684510a3e)) (q (w 0x3cc18c408182e6 0x4b406a83e4810f 0xf9c0a440a1869e 0x82421283d30142) (w 0x1dec112822b010e 0x147c30a86b90916 0x20403384150d5a 0xc541a7812d08a2))) (q (q (w 0x5cc1e385270846 0xc2c245810c8143 0x149c211831500ce 0x147c09684510102) (w 0xb4a051c173078e 0x332055c4e90816 0x52406a80ff0252 0x108c2458173069e)) (q (w 0x2b6115822d025a 0x2b40c482d508d9 0x21c104842507a6 0x88c11581bb03ca) (w 0x28c05581f3044a 0x1014050824f01ea 0x19c356830b0942 0x122c00a834f0102)))) (q (q (q (w 0x149425a86b907f6 0xc542908693001a 0x147c30a85270846 0x5cc1e3812d08a2) (w 0x3ac366408180aa 0x60c0c4830b08da 0x36c34a814900ce 0xc5430a84510102)) (q (w 0x108c0068055025a 0xf1c293851f08d2 0xe92006c34f02e6 0x156131876503be) (w 0x2060dd837300b6 0x2240cc83c30b69 0x843a6408782d6 0x117424c80810113))) (q (q (w 0x11cc20d81fd08a6 0x149c23483fb069e 0x94c12a82110dce 0x2061e385210d26) (w 0x98c02d80890875 0xd3c0408225059e 0x954293846907f6 0x2061e385210d26)) (q (w 0x262050c4530725 0x11cc0dd82250446 0x409380a1093e 0x1b9c1088081000a) (w 0x1a4c25a825304aa 0x149c290852508d2 0x2061fd834f078e 0x191c2eb85f70b7d))))) (q (q (q (q (w 0x28e16f80148133 0x2ae32383df0c79 0x2b616282c30a5d 0x30600580150156) (w 0x202055c00b0155 0x20600680150182 0x19a2060c6cb0cc9 0xf1c05582c3033a)) (q (w 0x5432685dd0182 0x28c05540c1801e 0x131c28f8253078e 0x172040c0c10102) (w 0x98a02ec09d00fa 0x7240218105006a 0x4071849b006b 0x40c074808680fb))) (q (q (w 0xdcc00b80210036 0x5e1a782d300ba 0x21e2da81970ad9 0x1484349871104a5) (w 0x5c168835b078e 0x10cc0fe82d909c6 0x94c108807d0526 0x148434982550dce)) (q (w 0xfec04086150a4a 0xf1c29384690a3e 0xd841a78015001a 0x94a00bc0ab002a) (w 0x1484349808185be 0x2b400b409d878e 0x1f40084017802a 0x152008c2cb059e)))) (q (q (q (w 0x15602b845308ba 0x44279807d0936 0x28e16582cf003e 0xd3c21d83b504c5) (w 0x18402540ab803e 0x11cc02a80aa8183 0xd3c00f81b100fa 0x15600f834f0936)) (q (w 0x4dc0ab80d3024d 0x43c30a864d00b2 0x3361fd8061069e 0x21a076c06508b5) (w 0x30416880610e3a 0x194c31385e28183 0x5403080c10b96 0x17200bc017001a))) (q (q (w 0x14aa02ec011026a 0x3d61b980c180fe 0x1734166810983fa 0x37402e856d0336) (w 0x1f413e85b9036a 0x122c1a785bf0b8a 0x147c1fd852708d2 0x95410886e70a4a)) (q (w 0xf1c290869304a6 0x14a40e840dd82e2 0x1742528003036a 0xbd403e82d90866) (w 0x20c16882cf04c6 0x147c1fd852708d2 0x84414986e70a4a 0x1484349825304aa)))))) (q (q (q (q (q (w 0xc02001c171078e 0x6c081405d8682 0x6e3b583730042 0x94c149840301b9) (w 0x5c41e385210d26 0x2241b940dd801e 0x1b8c16681fd0182 0xc06e866500fa)) (q (w 0x94c12a86e70422 0x149c234848b069e 0x147c1fd85210d26 0x17a001c171078e) (w 0x79a02fc01f023a 0x19408e40898032 0xac413e85510b72 0xfd206ec5c507ea))) (q (q (w 0xf7406e824f0526 0x16fc2e085cd075a 0x30400840dd869e 0x98c38e80dc8023) (w 0x1a4c28f83fb0106 0xb2c0b883c70a42 0x376001806105a2 0x2ec06e80f90e0d)) (q (w 0xcc08240bb84b6 0x98a086c0f101bb 0x104c04280f101ba 0x125c07981d081bb) (w 0x6ec24c810d0036 0x43e0fa81fb04d2 0x3cc18b838702c1 0x3e438e85cc8253)))) (q (q (q (w 0xbb402e412f80c2 0x170c33e83ad00bb 0x3c08a41318b82 0x4d60078682822b) (w 0x5f209bc00f0a35 0x43402f400f801e 0x4c2086c52708d2 0x4c60d780610e3a)) (q (w 0xf8400b812f0005 0x222097c015001a 0x4cc2124089841e 0xb64044876c8287) (w 0x2261a7812101da 0xf8400b86670005 0x2220a3c015001a 0x171413e85b90182))) (q (q (w 0x122c12781470b7e 0x12d429086930a4e 0xc0b883c70a4a 0xb241f0800d002e) (w 0x53e00a812f059a 0x57c08080d302b1 0x53a080c3b10256 0x3400b80030262)) (q (w 0x1c32098c01507c2 0x16fc2e281fd0362 0x11a41a7801b028e 0x4bc16682c9001a) (w 0x44c293848b002a 0x147c1fd813101e6 0xf8400b8171078e 0x3b438e85c48037))))) (q (q (q (q (w 0x6c12784d70eda 0x4c4079876b0226 0xc030812f059a 0x122c1a7800d002a) (w 0x1484349852708d2 0x5c41e3851f07f6 0x58200dc3e1002e 0x404212412f8266)) (q (w 0xdcc1f0812f0972 0x3ec0834101869e 0x5d407080b3018e 0x109425c80a50216) (w 0xdcc1f0810102be 0x103c22780070882 0x98c0d88215069e 0xdcc02f820903fa))) (q (q (w 0xb14221848b0eda 0x6c15e82c30582 0x7c1268061002a 0x149c234851f07f6) (w 0xf8400b8171078e 0x98a003c34f001a 0xd3c0038085021a 0x5c41e3851f07f6)) (q (w 0xaf416083e1002e 0x19a2003c0150036 0xb0c003805f81f2 0x27c06080150036) (w 0xf1c293848b001a 0xb141f0801702e2 0x1e00a801b0586 0x1ae400a80950251)))) (q (q (q (w 0x149c079848b0a3e 0xf8400b8171078e 0xb7c1274007800e 0xf1c2908693000e) (w 0x6c1f0801702e2 0x14843498081002a 0xf8400b8171078e 0x1602003c0150036)) (q (w 0x7c07a401b8266 0x25607c86708103 0x5416180070816 0x2ce0058718814b) (w 0x109201ac3fb0069 0x126424f81a70142 0x1400f80350376 0x15201ac3fb024e))) (q (q (w 0x38c01a83590512 0x149c234800d002a 0xd61e3851f07f6 0x98c21281df08bd) (w 0x34055805700b2 0x147c1fd852708d2 0x1092050c01f078e 0x6ec02c8499034e)) (q (w 0x15414480a10ed2 0x5c1a7800d002a 0x1484349852708d2 0x7c1e3851f07f6) (w 0x15c21d4055806a 0x3342ee40a1869e 0x28412840ab8b8a 0xfec00a803500aa))))))) (q (q (q (q (q (q (w 0x149c234801f0156 0xd600683c70a3e 0x98a02ac2070195 0x129c02a80a103a2) (w 0x6c420282d309ca 0x5401a81f303ea 0xfec2938469002e 0xd600f83c70a3e)) (q (w 0xd416881230145 0x541a7801f0156 0x147c1fd852708d2 0x3405280b3078e) (w 0x10d4071841a806b 0x1400080710156 0x1d8a000c3fb069e 0x89401284df079e))) (q (q (w 0x2843b6826300b2 0x42fd83fb069e 0x193431385dc8143 0x18405980a10b8a) (w 0x1641f184248143 0x3442fd834f0eda 0xb44167838b0ef6 0xa1415180010142)) (q (w 0x1a4c01a824f054e 0x149c290851f08d2 0x3400b80b3078e 0x60528015069e) (w 0x1f413181c9021d 0x122c1a78015010a 0x1484349852708d2 0x5c41e3851f07f6)))) (q (q (q (w 0x1ec0af867a806b 0x5c41e3852708d2 0xfbc08c81068143 0x414075846d031a) (w 0x4cc050826307b6 0x8240fe8289084a 0x5401a83730616 0x147c1fd85210a62)) (q (w 0x5c41e3852708d2 0x19643b740a1869e 0x38c13185b700f6 0xd3c03280a1044a) (w 0x149c2348061002a 0x149425a851f07f6 0x9340008171078e 0x3043b640a1803e))) (q (q (w 0x151c1318225006a 0xd3c00680150142 0x147c1fd85270916 0x7c0008171078e) (w 0x1adc07c8604806b 0x5401a81f903f6 0x42201ac0a5000e 0x19c416482cd00fa)) (q (w 0xd433285850336 0x122c0038015069e 0x147c1fd852708d2 0x7c0008171078e) (w 0x129c02a8080803f 0xfec16984e509d2 0xd42028454806b 0x7c0f981f50362))))) (q (q (q (q (w 0x294003834f002a 0x149c234848b0a3e 0x7e0008171078e 0x4ac01ac3b302a9) (w 0x147c2e286150c9a 0xd3c060810c8103 0xb2c16785270916 0x98c03080150102)) (q (w 0x147c1fd801f0106 0x340008171078e 0x1d8c15186e2803f 0x152040c285069e) (w 0x128c03280ed0112 0xd3c006846b05b2 0x147c1fd852708d2 0x93c1428525096a))) (q (q (w 0x541e385210d26 0x544013804e80ab 0xa942b285cb0172 0x20420280550416) (w 0x184003800d002a 0x7c1278293014a 0x5c41e385210d26 0x17ec2a340278002)) (q (w 0x11a41a7800d054e 0x1484349824f0a4e 0x9c1128263003e 0xf1c28f83fb002a) (w 0xb34371800102e2 0x9e00a8007004e 0x1c2027c3d30285 0x1dec21b85fb0182)))) (q (q (q (w 0x9c16780bb054e 0x122c052834f001a 0x7c127852708d2 0x5c41e385210d26) (w 0x157a013c0150002 0x4ac1d982a7037e 0x171430a864d0cca 0x1a4c00f824f004e)) (q (w 0x5c41e385210a3e 0x6003800d0002 0x175c20281990c91 0x7e052800b02e2) (w 0x1792013c1990bad 0x22c1d980f90842 0x184006840508ae 0x71c08782d280ab))) (q (q (w 0x138c0528129044a 0x93c00a840501ba 0x11a426b876d054e 0x1ae4089800d069e) (w 0x3cc3b5851f07f6 0x154293848b0002 0x7c1e385210d26 0x3cc04181668103)) (q (w 0x2041e385270916 0x7e00f800100aa 0x9f403d87650c31 0xfec08280410136) (w 0xf1c293851f08d2 0x5c323817101e6 0x18400080a5003e 0x9c3244001800e)))))) (q (q (q (q (q (w 0x73200fc40b000f 0x148434982530822 0x3400f8093078e 0x66c34b401f8002) (w 0x26c02081e50516 0x1d407c8566804f 0x88c131807b004e 0xfec1a78763044a)) (q (w 0x1b9c29284b50a3e 0x94c20582a3002a 0xf1c29086930822 0x9e000801f02e2) (w 0x9c334819b0afd 0x4742948024804f 0x11a41a7801500fa 0xf1c28f83fb0a4e))) (q (q (w 0x98c060805f02e2 0x122c0138083059e 0x95428f83fb0a4e 0x94c15180150dce) (w 0x5c41e385210d26 0x27a013c001003e 0x16e40da8011001a 0x9c2df85c504fa)) (q (w 0xfec12982550546 0x147c24584690d26 0x5c41e385270a42 0xd3c006840b003e) (w 0xa008c001002a 0x4400b8171013a 0x46000800d002a 0x4200fc3b3037d)))) (q (q (q (w 0xc00b4027880a 0x400882c3004e 0x2c2000c00d002a 0xf1c29086930db2) (w 0x101400080070126 0x13f42df40038816 0x460a8853e800f 0x940088571012d)) (q (w 0x1402b8263044a 0x5414282bb069e 0x12d428f83fb0546 0xbdc17480610a4a) (w 0x9341f482fd01a6 0x24c1e3852109f6 0xa4c14e82a7000e 0x3400082ef0006))) (q (q (w 0xc402985428023 0xb3c02680c904c6 0x112c1128223045a 0x10dc090841b0856) (w 0x1c43b684350872 0x17ac17e80d70022 0xa141a7824d07d2 0x149c21882a3002a)) (q (w 0x147c1fd852109f6 0x24c1e38525096a 0xa4c14e82a7000e 0x3400082ef0006) (w 0x9540d984aa8023 0xf1c29086930022 0xa7415380070126 0x3417780030526))))) (q (q (q (q (w 0x3c05a40038002 0xbbc03a815101ce 0xc35b838a800f 0x5c4060400387c2) (w 0x1cdc293848b001f 0x59a008c0010006 0x443b6801781e2 0x94c12781b90a8e)) (q (w 0x122c0b8834f001a 0x1cdc29086930a4e 0x12aa013c0010006 0x34177829d0526) (w 0xc600081b3004e 0x9c27d83e905f9 0xc39b85210062 0xd7421a404d8002))) (q (q (w 0x742a3807104c6 0x440188255009a 0x3400a8027050a 0x148420f8693069e) (w 0xc39b851f07f6 0x3ac01d40118002 0xd94027801d8222 0x105439b851f05e2)) (q (w 0x105400e4027869e 0x6341f7401d869e 0x61417c801d0706 0x11a40b88127004e) (w 0x148429884fb0a4e 0x7639b851f07f6 0x412013c0eb02cd 0x1ec33d40318082)))) (q (q (q (w 0x11a42458171004e 0x44407580610a4e 0xbcc027834f082a 0x1ac00e80d70a3e) (w 0x1a4c127841100ca 0x4415387370a42 0x5a008c0030002 0x5c40088017810a)) (q (w 0xc39b85270916 0x1840a840118002 0x34c003855f0822 0x3400885c50be6) (w 0x1cdc29084fb0d26 0x16fa001c0010006 0x2c05686470a22 0x4177800d002a))) (q (q (w 0x12408340078006 0x35c291811f047a 0x1324077848300a2 0x32425b83ff07ae) (w 0x10bc22684c305d2 0x7f420d80250852 0x12c16882c908d6 0x15c1318225015a)) (q (w 0x94c030806500b2 0x10c434983fb0d72 0x149c290851f08d2 0x340028007078e) (w 0x6e40018015069e 0x1600081b70366 0x115c09380d302a1 0xb0c3c78011882a)))))))) (q (q (q (q (q (q (q (w 0x1c741f9401d869e 0x4423540258e72 0xd3c01282cf0596 0x125438e835a8023) (w 0x105409380d30132 0xb4416482cd08d6 0x6dc002801d0022 0xd3c00680150372)) (q (w 0x11a4001800105de 0x18428f83fb0a4e 0xf1c290869304a6 0x1484349824f000e) (w 0x1052002c007078e 0x14443714007802e 0x11aa00ec2ef013e 0xd3c00e82cf0596))) (q (q (w 0x3c0b88007036e 0x1a4c127834f0372 0x1cdc293848b0a42 0x3400180050002) (w 0x1c235401d802a 0x3c00e82c9059a 0x1a4c12781b9036e 0x1cdc29385210916)) (q (w 0xd3c00a800502e2 0x16b422b40058002 0x1e14982c3053e 0x184032806b0021) (w 0x16b421382a504aa 0x11a434983fb08ae 0xf1c29385210a3e 0x1c14982490126)))) (q (q (q (w 0x41778003000a 0xd6a003c015001a 0x1c16880870a3a 0x41778015001a) (w 0x1e00282930006 0xb0c14f85ad013d 0xc177800d058a 0x400a80050526)) (q (w 0x460768254801f 0x9f430c872d0392 0x1b8c04182cf04c6 0xbbc1a785ad0a3a) (w 0xfec2908693002a 0x400387370a3e 0x14149800f0492 0x14fa00ec00d0006))) (q (q (w 0x8d42dc86df012e 0xaec00e82e704fa 0x149425a82ef002a 0x92400080070e6e) (w 0xc0028293001e 0x5c076401d801a 0x13042b2842704aa 0xc177834f0c8e)) (q (w 0x122c0b880050526 0x1cdc29086930a4e 0x741668001000e 0xbbc28e800f002a) (w 0x5e00282930002 0x1dac16c80ff0bf9 0x79c382808901da 0x8d42dc86df0242))))) (q (q (q (q (w 0x5c2df82e704fa 0xbbc15d834f001a 0x1414282930006 0x1a4c293848b02e2) (w 0x149425a852109f6 0x3c00080070e6e 0x1600a801d059a 0x4003c2ef0a21)) (q (w 0x14332800d0b8a 0x5bc22840018006 0x1a4c36c4003825a 0x3607c85b2800b) (w 0x9f42cf400f8002 0x72413140158b4a 0x4740084017810a 0x1692008c2990386))) (q (q (w 0x76000840904fa 0x4030871d0e89 0x5c07a4025801e 0x15ac0fe81970b36) (w 0x5fc2ce82d10592 0x16c403a871c802f 0x47400882970a9e 0xdc2f7859b00fe)) (q (w 0x6d400b877104be 0x9412a82530422 0xfec00e859f0f12 0x148428f848b0d26) (w 0x5fc2cc83c70a4e 0x5e00780010b3a 0x78a00ec12501ed 0x660da82550032)))) (q (q (q (w 0x62012c1b50f21 0x149425a85210d26 0x9e104858a8033 0x166a01bc24305cd) (w 0x9a01dc0010bde 0x6d40d9802506e6 0xdcc10781fc804f 0x12d4012801903c2)) (q (w 0xc00080150a4a 0xb24204815d0346 0x58c12e80c1059a 0x122c096816f001e) (w 0x5c01d85690a4e 0x93c01280148033 0xb2416680c10032 0x68c001816f0002))) (q (q (w 0x122c290869302ba 0xec00b85690a4e 0x100200cc00f0812 0xb641ea86c7003a) (w 0x141c02081e7041e 0x1bc126841308b2 0x149425a85350002 0x71c3c4807b080a)) (q (w 0x97c29086930022 0x1fc001851f07f6 0x68c0b780190ee2 0x149c245840902ba) (w 0xec00b800f0ad2 0x1e240e3802704aa 0x5740d18003025a 0x97c00785210d26)))))) (q (q (q (q (q (w 0x1fc2b4851f07f6 0x5c0b780190ee2 0x102400080150076 0x19ac00a4011801e) (w 0x97c008824f04a6 0x1a4c1fd84090032 0xc0d185210a3e 0xec0ae812d0ad2)) (q (w 0xe000800f002e 0x600180010b55 0xda001c04103c5 0x1d40a8400f85ae) (w 0x56c35983768023 0xc0c01680ce802b 0x15041274017860e 0x761f482f68033))) (q (q (w 0xc6c26986930b21 0xb617481b30eca 0x12dc12a814505f5 0x1a7a01bc69309f6) (w 0x1cec2f2403b80c2 0xa0430d40498bb6 0xfb401082548097 0x8623d8693029a)) (q (w 0x982026c2950239 0xdcc104404f89de 0x1d843a081b50366 0x1a4c27d801880a3) (w 0x1d9401684d3079a 0x62016c2e90366 0x1a4c27d8037079a 0x12c4001809a8033)))) (q (q (q (w 0x6cc016801900f6 0x62001c1c705d2 0x1d6200cc2e90366 0xa042cf402d872a) (w 0xf60b6803c806f 0xba029c0d90e25 0x1fc0428021090a 0x8601e816d025a)) (q (w 0x41202ac6d304c1 0x18404d80410056 0x5b402a807b0042 0xd3c161803701e6) (w 0x861e28689025a 0xae2d3802d0351 0xac016c16d005d 0x1364269848b0032))) (q (q (w 0xae0e383a70d86 0x8a017c27f0b49 0xa4c09b402382da 0x141a02ac3a704a6) (w 0x118426380550062 0x5b435f807b0046 0x71c015802f01e6 0x1ac2010c12d0042)) (q (w 0x18fa011c0db0366 0xae1d3827f0dea 0x1b0a017c6f50b51 0x11e41ea83fb023a) (w 0xc60a5876100a2 0x1b0c129804d04a9 0x11e423f83fb099a 0x122c00d8052809b))))) (q (q (q (q (w 0x6e0b684cf098e 0x4741c486c904bd 0x9540c7829507ae 0x123c00d86cf04a6) (w 0x3641b9840f0412 0xc4026814d022e 0x8c161807f010a 0x4b4027812d02da)) (q (w 0x79a00dc16d0586 0xf5433581fd0472 0x109425986c30ede 0x4b426384cb07f6) (w 0x3ac1b340238d5a 0x14e41ea81610802 0x93c0138025090a 0x97a012c5130b1a))) (q (q (w 0x940e182370cee 0x4b404d80410046 0x19c030816d0586 0x82404286ad00f6) (w 0x8e1a780850d5a 0xfec25a876f0745 0x118c23084670d26 0x5b404d8041020e)) (q (w 0x8c0d980db00c2 0x13c1a7807b010a 0xb0c017816d0036 0xd3c1d383e10056) (w 0x15ca00dc021025a 0x13c0418281026a 0x1a1c161803702da 0x1afa00dc12d0036)))) (q (q (q (w 0x1a02010c0f10392 0xeec2ed402381b6 0x176a012c3cb0dd2 0x17bc1d38025068e) (w 0x8ec04b40258036 0xa041dd85d0804f 0x17bc1d387030796 0x19cc00c84d28057)) (q (w 0x176200cc3a70056 0xe9c1ca83bb0e1e 0xf2c1a586d08057 0xe9c16180190056) (w 0x1c6200cc0250036 0x6c00c802584fe 0x140423485948033 0x6e17480db05f2))) (q (q (w 0xae14080f90c35 0xc017c1a90ca9 0xac03083470cbe 0x1a62001c3a70796) (w 0xc61d383cb06fe 0x20c2c340038006 0x4b407986bf026a 0x16cc2f286ed038e)) (q (w 0x1361db83bb0f0a 0xe09f802b0006 0xd1c32f8023005d 0xe9c1e5802b0b66) (w 0x161a001c0030062 0x1340014023826a 0xe00c813f0056 0xf1434d81a90a21))))))) (q (q (q (q (q (q (w 0xf141b7869a8033 0xc00c83950eb2 0x560d980148033 0x13ec25985050be9) (w 0x1b0c17484d309aa 0x16642df85c10dbe 0x170a015c1c703ba 0x14442e6802b068e)) (q (w 0x9fc1d383cb0352 0x166436285c28057 0x7741b785c10dbe 0xe9c1fa82930eb2) (w 0x6401583b9072a 0xedc01840038006 0xc92001c0030033 0xe1c35a402b8466))) (q (q (w 0xc6168804e805f 0x141418983470cad 0xd54161826109aa 0x64334404d86ae) (w 0xa04309804d0033 0x13600183a70796 0x11a425b8145020d 0x10042d5853b0a72)) (q (w 0xd64030809b0082 0x1a7a028c35706aa 0x6a432680538366 0xd4c140861300a2) (w 0x1ec00182c306ae 0x6cc01d404d809a 0xd4c0d4864d002a 0xa04309401586ae)))) (q (q (q (w 0x13400ac5c5002a 0x6600180190006 0x6401dc27f0c81 0x185427c40198006) (w 0x6cc02986fb0282 0xa0430981a90c9a 0xc00c835706a6 0x100200ac003002a)) (q (w 0x1bc43a340198a72 0x1aa414986930732 0xeec2ee84450b8a 0x641ca835906ae) (w 0x19a41aa83590586 0xc00a803b076e 0x561bd83228007 0x66001832b0b9d))) (q (q (w 0xa04308833d0b51 0xcc401b403b8772 0x64001803b065e 0xee1d38218806f) (w 0x92c325804d8502 0x1461dc83970656 0xcdc140803b0c1d 0x169a01dc32b072e)) (q (w 0x14401d832b009a 0x641cb80030496 0x20c0184003806e 0xda41a0808c8033) (w 0x160a018c2ed075a 0x5b40968019026a 0x3e433740378006 0xc00080370077))))) (q (q (q (q (w 0x1462f785e0809b 0xc00085af009a 0x13428885c8809b 0x13617780030002) (w 0x62018c13f0061 0xc43284053825a 0xb4437c40318002 0x178409b85830526)) (q (w 0x1c7403085ef026a 0x3e433780310b92 0x196c0268651075a 0x16ba018c0030002) (w 0xc0288003006e 0x144201bc0030076 0xdc2e4804d87be 0x5bc02940038006))) (q (q (w 0x169419d863c806f 0x15e0b9817e80ab 0x4d436880530af5 0x15ac01b859a80b3) (w 0x16419d81350bde 0xc02b811509a2 0x1d4c32a40378062 0xc401b83df01f2)) (q (w 0xcec2cc40378006 0xc41ef85110b82 0x1652018c0370006 0xde06d848708ca) (w 0xcd419683df0b4d 0xe01880030002 0x1952018c3330001 0x75400a405987be)))) (q (q (q (w 0xde41bd84be802b 0x19606a814880bf 0x82035c0430209 0xd2400a4021810a) (w 0x1be0d283da802b 0x6a01bc16d006d 0x36c2ca401b8662 0x1be019806e80e3)) (q (w 0x1c203ec1b30325 0xee42f6407182da 0x1c623280708103 0x21e07983370839) (w 0x2262d983350cbd 0x1df2045c3b1026d 0xac42ab409788f6 0x61c2364099855e))) (q (q (w 0x21429b409d8302 0x27e03084f6810b 0x18e03180690615 0x272034c0a70979) (w 0x1a405b406380c6 0x2642ab800f06da 0x3e312806100c6 0x1214054847b0f0d)) (q (w 0x4fc3948679017a 0x19e2031c083025a 0x1a6041816d0e4e 0x5204cc0830dfd) (w 0x1c2430d86cd01d2 0x12fc2a683df0476 0xa4c15582b305c6 0x159a00ac40905b6)))))) (q (q (q (q (q (w 0x5615a80150186 0x122c2f7802d0bc9 0x15c04483c70a4e 0x3e4204865f0b66) (w 0x96c2bb80148113 0x15c20485b30b0e 0x25c04f8474802b 0xfd41b18709073a)) (q (w 0x13b400a83f70d4a 0x1484292846909f6 0x186c19f80130a4e 0x16cc16d83af04f2) (w 0x3e404480570812 0xb0c0344013826a 0x19bc2d7858300a2 0x4e07c8013026a))) (q (q (w 0x16439b80990a3d 0x179c2f240158b66 0x17342bb8587002a 0x1024009825b01f2) (w 0x17340038058802b 0x5420480130336 0x1c3a785c8800f 0x5fa003c27b0026)) (q (w 0x140c372401382da 0xad41fa401586ea 0x9dc3244059875e 0x13c2034c00701f2) (w 0x22609681490d22 0x15e204bc3af026d 0x17bc09a85d709e2 0x1e1c05780628133)))) (q (q (q (w 0x4b404482d108f6 0x2642eb8579090a 0x36c32285ef026a 0x169431e864500ae) (w 0x25c15a855b0b7e 0xf7c13b8069000e 0x15e0798374800f 0x552031c511000d)) (q (w 0xebc3ac839f00f2 0x1dc2003c00700c6 0x1a031c08305a2 0x3e4316400784f6) (w 0x1c044c40900d3 0x4d42ba40978006 0x71c02b850504ca 0x3e431685a10c46))) (q (q (w 0x26600380030c42 0x26404ec5ef0ba5 0x187c04b86290102 0x25e00180070c12) (w 0x1a540a48085001d 0x17a406d82d5025a 0x14442dd400f8006 0x16840318575001e)) (q (w 0xf1c29384230916 0x18b419c80970126 0x1824310862901f2 0xc04e80070006) (w 0xf7c04b827f000e 0x1c044861e801f 0xa0431440638006 0x1c001800f00c6))))) (q (q (q (q (w 0x1c13e800e800f 0x3e03f81ee800f 0x18e32f83330c35 0x73a042c28f0571) (w 0xb443a8408981d6 0x1b6419e801c8127 0xd4328401d8366 0x4ac1c38723003a)) (q (w 0x2c02980190b92 0xc33684070c8a 0x24c26984fb0d26 0x2e2f085830b5e) (w 0xd603686af0e3d 0x168c31b833b0c61 0x25e203866c8127 0xd0c18f4099800e))) (q (q (w 0x2fa04ec3b905da 0x19201fc3eb007e 0xc2e940658312 0xd0c183409f8baa) (w 0x9fc203861e8143 0x18ac00387808147 0x29e3988670814b 0xc1a054c0070b79)) (q (w 0x2ae1a583a901ca 0x11f2033c0670405 0x1e43ae407180e2 0x19c40c58034815b) (w 0xa7433840358006 0x9ec31640af8006 0x1afa059c66f0163 0x18b205dc0f3038e)))) (q (q (q (w 0x1c3a540bd84de 0x2cc31682770c92 0x282059c0bd0c76 0x682050c3a905da) (w 0x272038c12d00e2 0x27617687850462 0x16f2060c0070b95 0x30606080c784ea)) (q (w 0x16ec14e807d018d 0x1cec2e085c304f6 0x9fc2df80c1064e 0x9fc2df86f30b32) (w 0x16e203ec5c90182 0x1f62e4807d0502 0x1732063c3a903fd 0xdac02e40c981f2))) (q (q (w 0x2a613880a880bb 0xf8406084090b91 0x30405485be8183 0x3060d884ba8153) (w 0x74a054c0a90191 0xce0f081e70066 0x1f420580a90b95 0xa410e81bc8153)) (q (w 0x16cc19f861a8053 0x23e047838c8193 0x27618683430139 0xb5200dc16d0035) (w 0x5b403840cb82da 0x194c19d85b080e3 0x33e2c78000819b 0x101430c833f0b61))))))))) (q (q (q (q (q (q (q (w 0x324000800304fa 0x32607c827d0002 0x9dc138862b0c72 0xbe01786b081a3) (w 0x19b206ac2810c31 0x19b206bc27f0192 0x37606b86470ee6 0xfc05f819901f9)) (q (w 0x16c406683350cba 0xfe336800101ba 0xfc2d8833d01a9 0x2fc0638652817f) (w 0xcdc06a40bf807e 0x16c401f80bf0cba 0xfc05d80d4817f 0x33606a803e818f))) (q (q (w 0x1b24060878f0ce5 0xb424284890d26 0x1994063800f019a 0x35c323812d0c06) (w 0x172c00985b101b2 0x10437580c6801f 0x11940a6810300c2 0x2fc242848708f6)) (q (w 0x4b400985b101e6 0x1b02007c00f0b96 0x3c0b280c1826a 0x4c2d880f302ba) (w 0x29a007c5cb025a 0x35c32382bb0586 0x57406040a7807e 0x1974053812d009e)))) (q (q (q (w 0x172c009800f0b96 0x3c33f86f4801f 0x13e32e803f078a 0x29e03080750d41) (w 0x792060c281007d 0x29c04d80410f06 0x71c0c884af098e 0x191c03d80c10c32)) (q (w 0x3c02780bf01ae 0x16c40438618801f 0xfc140804f001e 0x3c1618094801f) (w 0x178a007c0d70c8e 0x191a007c00f0bde 0x9dc323403f8eea 0x10613d866d0eea))) (q (q (w 0x3c31c8271007d 0x19b201fc0410c56 0x3c31c803f04ea 0x1f201fc0410c56) (w 0x2a42df4041878a 0x16f203ec277009f 0x1f42dd80c904e2 0x10602780410b92)) (q (w 0x145a027c0eb04cd 0x9dc30e407d800a 0x162036c55900da 0x1a3a02cc3af04b2) (w 0x6bc02c861d0366 0xac40ec836308ea 0x13ec3c3806100da 0x1cdc29385210846))))) (q (q (q (q (w 0x168c1ef86310126 0x1754096816f078a 0x13402040598bde 0x18bc31c8059009b) (w 0x3e431d8409080a 0x1c205862a80b3 0xc203800e80db 0x3e4203804a810f)) (q (w 0x182c001800f0d12 0x18aa025c685078a 0x18ea049c639001e 0x324316409581f2) (w 0xa842ab40a78c76 0x1c02c40a9853a 0x306003862e817f 0x1b62063c2750ba9))) (q (q (w 0x33623f84cd053a 0xc3402484070049 0x96c13d809e8093 0x12606380490bc6) (w 0x12204fc4070235 0x36c01740498bde 0x272017c1b3067a 0x6bc27a805d00be)) (q (w 0xc0b4800e80bb 0x2e404280b480bf 0xc0c00b80290436 0x108c0a680d30142) (w 0x9fc3248169099e 0x19541d482ed0686 0x186c01a802f0ace 0xc007824b0502)))) (q (q (q (w 0x5742d986ed0c76 0x1243ca8041025a 0xd60de80aa8053 0x133c032804f0221) (w 0x36c36c80cd0356 0x1d22032c12d067a 0xfec212825f07a2 0xc007815d0346)) (q (w 0x131c02e824e810b 0x82c100878f010a 0xea4356830d0412 0x8403380650caa) (w 0x186c0d18029025a 0x1040ae86ed015e 0xc00785b30f2a 0x17602486690c76))) (q (q (w 0xd0c01580090069 0x1954176809d00ba 0x186c010806700ca 0x92c33481a30772) (w 0x16cc3768003001e 0x1e54020812d02ba 0x18ec05780290092 0x2c413a822f0502)) (q (w 0x8639d84070013 0x14c014c1350af1 0x1cec02080090026 0x1241dc83470db6) (w 0x2613f82750c5e 0xae01380050961 0x24a01ac27b0149 0x9d401a824b0102)))))) (q (q (q (q (q (w 0xd40108008806b 0x863a380408013 0xd60018411001d 0x6a41a583970119) (w 0x1c3af40498752 0x14e13f82ff0b62 0x16ba006c4050019 0x1c3a1405d80a6)) (q (w 0x14c2d7800d0b62 0x102006c05d0eae 0x4f4020405380ea 0x1960a9804080bb) (w 0x10203ac1550081 0x544020407980f2 0x1ce03980408103 0x10203bc0770081))) (q (q (w 0xecc02040858762 0x27609c8040811b 0x102050c13b0081 0x1c7402040a58e2a) (w 0x7e00f80408157 0x102008c0110081 0x22c02040ad815a 0x12609f80488083)) (q (w 0x22e31480090c45 0x18dc337800b0c2d 0x22c00186328017 0x224035830a815f) (w 0x5841c3853280d7 0x149c28f848b0d72 0x3e001800e8113 0x3a044c0f30111)))) (q (q (q (w 0x9fc31b40b18816 0x2e6069873c816b 0xdc31883690091 0x24319804d005a) (w 0x45201bc6370b46 0xdc2ea40498142 0x25420386390bde 0x16401bc0b50c5e)) (q (w 0x256003803680b3 0x2d63bb87790c8d 0x2fa063c06704a5 0x9c404a40cd84e2) (w 0x1ac23640d5819a 0x78a035c15d0346 0x9bc02c40398072 0x366202864481af))) (q (q (w 0x2aa06ec2750c89 0x191407c80b500ee 0x164138805904ea 0x38e19f800c81c3) (w 0x1d2072c405007d 0x3e432440e7810a 0x39c01f840501d3 0x9c426d807300ba)) (q (w 0x9c406e805901c2 0x2241e3405d80b2 0x1ba044c33302e2 0x1bdc12a8103054a) (w 0x19403080d304a6 0x7431e406580ea 0x194042808d007e 0x13ec349852708d2))))) (q (q (q (q (w 0x18f200ec3c70a42 0x156c00f80110172 0x16c0958387003a 0x122c27d816702c2) (w 0x2241e385270a42 0x1834006817101e6 0x7613a864504e6 0x4404d80d30dad)) (q (w 0x198a008c09100a6 0x10401f401f8122 0x18412984110526 0x148434980d3003e) (w 0x149c23480110ab6 0x4613a8645078e 0x2940468341002d 0x5c37b863c802f))) (q (q (w 0x1a4c008808100c2 0x18fc0b883c70a42 0x9cc30680e3003a 0x3430f82750c8a) (w 0x16406b805d0e32 0x102c008c05904e2 0x76026803e802f 0x101c00e4017802e)) (q (w 0x16413a866f003b 0xaa008c0170022 0x4200bc33d0366 0x1014053401181f2) (w 0x18a2015c25b003f 0x4412d802b0016 0xfc07c8021015a 0x124010402b8156)))) (q (q (q (w 0x2cc20380d88043 0xfc01082830496 0x3e4008825b009a 0x106003803e8043) (w 0xa0420380d90c91 0x19ba024c0f90042 0x841408049016a 0x4402083e101f2)) (q (w 0x28413e802a8043 0x842f78135022a 0x96c064800a8043 0x10606a80e48057) (w 0x96c02080f9014d 0x106008802100f2 0x3e4020827f0cdd 0x17bc13e802a8093))) (q (q (w 0x4413f86a3026a 0x1241fe80410042 0x12607c85188083 0x1040ee804b0c8a) (w 0x2026c011001e 0x34008804d066a 0x1a8c036861e809b 0x44025804d00b3)) (q (w 0x774020802100f2 0x1e402c8010809b 0x101c01f40598082 0x10400e861e807f) (w 0x1e4034802100f2 0x2a420b401d8042 0xb44014405b801e 0xd426383fb0ce6))))))) (q (q (q (q (q (q (w 0x14c030805b0ab6 0x10400e802100f2 0xd6008804b038e 0x8a029c04101d1) (w 0xfec33982c501f2 0xd4029805f098e 0x4400e802100c2 0x18c00040238096)) (q (w 0x33c30b40358cde 0x74026830d0022 0x3e401a40538046 0x13400e830d010e) (w 0x191201ac0230022 0x8c02980350062 0x760088041003a 0x3c00e840b0c7d))) (q (q (w 0x2d2011c0110192 0x75c058805507d6 0x8c00880c90006 0xc205860c8007) (w 0x4406480e3001e 0xc20584da8007 0x8403980770192 0xea001c011001e)) (q (w 0xc00880238132 0xc413e86448063 0x3e401540318006 0xc400881350bde) (w 0x1914043803a8063 0xe00880030062 0x2a018c09d011d 0x196c018825b026a)))) (q (q (q (w 0x1cc03b8601003a 0x4400180010042 0x101c322400b81f2 0x19bc005800f04fa) (w 0x44001800101f2 0x402c80208003 0x1e4057803e8003 0x4401083c504b6)) (q (w 0x2400e80410c7e 0x3e432f40038002 0x7400080090006 0x3400980ba8003) (w 0x27a001c083025a 0x161a005c02501f2 0x21c32f80010006 0x3e402581350012))) (q (q (w 0x3e411780038016 0x6400180288013 0x2c09680130012 0xda001c27f0002) (w 0xf14001800984ea 0xc00780088007 0x9ec0494003878a 0x9d404a400984ea)) (q (w 0x1aa004c009078a 0x1140c18469009e 0x54038850900fe 0xcbc09680570e66) (w 0x6c1b280db01e6 0x3e00187808017 0x400680130015 0xf1404586250012))))) (q (q (q (q (w 0x3c02585ef0ba6 0x28c316400b8006 0x240058621064e 0x2d2001c27b0006) (w 0xe4081400981f2 0x2e25884630086 0x3e405a82730181 0x3c071860c801f)) (q (w 0x1c149807c801f 0x46060826f0c3e 0xd8c17e81b30a2d 0x3406d801107ee) (w 0x304003826f0c3e 0xf7c31e852109f6 0x3c2f785d70ad2 0x186a003c0090002))) (q (q (w 0xf7c384822704e6 0x2fc00680bd0002 0x1c20480f9016a 0x1a004c0cd000f) (w 0x7c068400f84ee 0x3e4004800704e2 0x31c2354007801e 0x37c3144009857e)) (q (w 0x9b2008c25b001f 0x78412380138522 0x163410f823709ce 0x2c0b186ad00f6) (w 0x13ec05b848b096a 0xbf4030850109fe 0x182c19e81b3005e 0x19841a7829304b6)))) (q (q (q (w 0x4b414f856301b6 0x1cac00d865b0782 0xfdc2f783630bc2 0x4414f856306da) (w 0x19b400685930ca2 0x3a00ac6450526 0x96c3228015053a 0x13aa007c00304e2)) (q (w 0x30c11d82e30eb6 0x4d42c18549058e 0x443228563001e 0x19b2008c03b0c2e) (w 0x9c400840158092 0xf7c336401184e6 0x14401e84070ca2 0x2200cc00d0cb6))) (q (q (w 0xb8c0d881cb038a 0x12cc276802703ca 0x121424384890d26 0x31411d8047066e) (w 0x9bc3148549005a 0x160c33085ff001e 0x19bc2f785e10336 0x185c32d800d0032)) (q (w 0x2613882730c8a 0xf7c32880170a91 0x25c1378629001e 0x191430b819b0cde) (w 0x15142004017801a 0x143c01983670472 0x2dc1c880128033 0x8dc15b84e703c2)))))) (q (q (q (w 0x12b403d8019043e 0x19c35680cb02c6 0x1214258853900c2 0x6cc002802f0016) (w 0x4b416380db067a 0x1784395866f0ca2 0xdb407c862907be 0x3c12d826f0bde)) (q (w 0xf0418686610bfe 0x160c00a80110012 0x185c322800d002e 0x16001827304e2) (w 0x2600280230c6d 0x2e00482770c89 0x2432281350055 0x1431b800b0c52))) (q (w 0x191413e871701f2 0x400380030012 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h41 h58 h59 h64 h76 h80 h81 h92 h94 h96 h108 h120
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u95 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96) u128 128)
  have u87 := (R u95 (R u88 (R u85 Z1157 85) 88) 95)
  have u24 := (R u88 Z1182 88)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1226 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u31 := (R u95 Z1553 95)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u101 Z1891 101),(R (R Z3237 u31 31) u59 59),Z4098⟩,⟨Z530,(R u108 (R u76 Z2269 76) 108),Z3570,Z530⟩,⟨(R Z1011 u24 24),Z2588,Z3783,(R Z1011 u24 24)⟩,⟨Z1506,(R (R u120 Z2906 120) u128 128),Z3976,Z1506⟩⟩,⟨⟨(R u1 Z45 1),(R u37 Z1959 37),Z3331,Z4116⟩,⟨(R Z640 u5 5),Z2345,Z3641,(R Z640 u5 5)⟩,⟨(R Z1102 u24 24),Z2642,Z3859,(R Z1102 u24 24)⟩,⟨(R u95 (R Z1605 u87 87) 95),(R u121 Z2943 121),(R Z4023 u84 84),(R u95 (R Z1605 u87 87) 95)⟩⟩,⟨⟨Z141,(R u120 Z2043 120),Z3446,Z4135⟩,⟨Z779,Z2387,Z3670,Z779⟩,⟨Z1291,(R u120 Z2674 120),(R Z3905 u72 72),Z1291⟩,⟨Z1765,(R u121 Z3039 121),Z4042,Z1765⟩⟩,⟨⟨Z459,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3508,Z4156⟩,⟨Z908,(R u64 Z2451 64),Z3749,Z908⟩,⟨(R (R Z1363 u31 31) u59 59),(R u101 (R u85 Z2746 85) 101),Z3956,(R (R Z1363 u31 31) u59 59)⟩,⟨(R Z1839 u44 44),Z3158,Z4062,(R Z1839 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u101 (R Z1904 u69 69) 101),(R u64 Z3270 64),Z4103⟩,⟨(R u76 Z541 76),(R u37 Z2290 37),Z3578,(R u76 Z541 76)⟩,⟨(R u21 Z1044 21),Z2592,Z3792,(R u21 Z1044 21)⟩,⟨Z1518,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R Z3981 u84 84),Z1518⟩⟩,⟨⟨(R u65 Z68 65),(R u37 Z1971 37),Z3353,Z4121⟩,⟨Z677,Z2353,Z3647,Z677⟩,⟨(R (R Z1154 u24 24) u31 31),Z2646,Z3866,(R (R Z1154 u24 24) u31 31)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u121 Z2974 121),(R Z4027 u84 84),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R Z163 u12 12),Z2112,Z3469,Z4140⟩,⟨(R (R Z800 u12 12) u32 32),Z2394,Z3708,(R (R Z800 u12 12) u32 32)⟩,⟨(R Z1310 u58 58),(R u120 Z2679 120),(R Z3915 u72 72),(R Z1310 u58 58)⟩,⟨Z1774,(R u108 Z3086 108),Z4047,Z1774⟩⟩,⟨⟨Z476,(R u108 Z2203 108),Z3515,Z4160⟩,⟨Z936,(R u57 Z2490 57),Z3757,Z936⟩,⟨(R (R Z1367 u31 31) u59 59),(R u120 Z2790 120),Z3961,(R (R Z1367 u31 31) u59 59)⟩,⟨(R u108 Z1846 108),(R u64 Z3172 64),Z4081,(R u108 Z1846 108)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 Z1910 37),Z3318,Z4107⟩,⟨(R u76 Z547 76),(R u101 Z2317 101),Z3601,(R u76 Z547 76)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2610,Z3823,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u96 (R u95 Z1580 95) 96),(R u121 Z2933 121),Z3999,(R u96 (R u95 Z1580 95) 96)⟩⟩,⟨⟨(R u1 Z90 1),(R u101 Z1995 101),Z3399,Z4125⟩,⟨Z684,Z2371,Z3653,Z684⟩,⟨(R u57 Z1245 57),Z2651,Z3874,(R u57 Z1245 57)⟩,⟨Z1723,(R u121 Z2979 121),(R Z4032 u84 84),Z1723⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z2139 u41 41) u44 44),Z3491,Z4145⟩,⟨(R u21 (R u1 Z849 1) 21),Z2401,Z3716,(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R Z1335 u92 92) u94 94),(R Z2697 u84 84),Z3944,(R (R Z1335 u92 92) u94 94)⟩,⟨Z1788,(R u57 Z3111 57),Z4053,Z1788⟩⟩,⟨⟨(R Z480 u12 12),(R u108 (R u76 Z2256 76) 108),Z3534,Z4167⟩,⟨Z944,Z2547,Z3765,Z944⟩,⟨Z1403,Z2823,Z3967,Z1403⟩,⟨Z1867,(R Z3205 u128 128),Z4085,Z1867⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 Z1936 101),Z3323,Z4112⟩,⟨(R u108 (R u76 Z606 76) 108),Z2336,Z3632,(R u108 (R u76 Z606 76) 108)⟩,⟨(R u21 Z1083 21),(R Z2619 u59 59),Z3835,(R u21 Z1083 21)⟩,⟨(R u96 (R u95 Z1586 95) 96),(R u121 Z2938 121),(R Z4017 u84 84),(R u96 (R u95 Z1586 95) 96)⟩⟩,⟨⟨(R u1 Z104 1),Z2022,Z3417,Z4131⟩,⟨(R (R Z723 u80 80) u94 94),Z2376,Z3663,(R (R Z723 u80 80) u94 94)⟩,⟨(R u121 Z1265 121),Z2661,Z3882,(R u121 Z1265 121)⟩,⟨Z1732,(R u121 Z3027 121),Z4038,Z1732⟩⟩,⟨⟨(R u1 Z414 1),Z2168,Z3500,Z4149⟩,⟨Z897,Z2430,Z3724,Z897⟩,⟨(R Z1339 u94 94),(R u37 (R u21 Z2720 21) 37),Z3951,(R Z1339 u94 94)⟩,⟨Z1811,(R u57 Z3124 57),Z4057,Z1811⟩⟩,⟨⟨(R u76 Z501 76),(R u108 (R u76 Z2264 76) 108),Z3563,(R u76 Z501 76)⟩,⟨Z962,(R Z2563 u58 58),Z3775,Z962⟩,⟨(R u21 Z1467 21),(R u120 Z2837 120),Z3972,(R u21 Z1467 21)⟩,⟨(R u37 Z1880 37),(R Z3209 u94 94),Z4089,(R u37 Z1880 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u101 Z1892 101),(R Z3258 u128 128),Z4099⟩,⟨Z531,(R u108 Z2270 108),Z3572,Z531⟩,⟨Z1013,Z2589,Z3784,Z1013⟩,⟨Z1507,(R u57 Z2923 57),Z3978,Z1507⟩⟩,⟨⟨(R u65 Z63 65),(R u37 Z1960 37),Z3339,Z4117⟩,⟨(R Z643 u5 5),Z2346,Z3642,(R Z643 u5 5)⟩,⟨(R u21 Z1141 21),Z2643,Z3862,(R u21 Z1141 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u121 Z2944 121),(R Z4024 u84 84),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z151,(R u120 Z2045 120),Z3458,Z4136⟩,⟨Z781,Z2388,Z3689,Z781⟩,⟨Z1294,Z2675,(R Z3906 u72 72),Z1294⟩,⟨Z1770,(R u121 Z3040 121),Z4043,Z1770⟩⟩,⟨⟨Z465,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3509,Z4157⟩,⟨Z929,(R Z2457 u44 44),Z3752,Z929⟩,⟨(R (R Z1364 u31 31) u59 59),Z2753,Z3958,(R (R Z1364 u31 31) u59 59)⟩,⟨(R Z1842 u44 44),(R u64 Z3161 64),Z4063,(R Z1842 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1905,(R u64 Z3276 64),Z4104⟩,⟨(R u76 Z544 76),(R u37 Z2296 37),Z3579,(R u76 Z544 76)⟩,⟨(R u21 Z1046 21),Z2593,Z3813,(R u21 Z1046 21)⟩,⟨Z1519,(R u121 Z2930 121),Z3985,Z1519⟩⟩,⟨⟨(R u65 Z69 65),(R u37 Z1972 37),Z3376,Z4122⟩,⟨Z678,Z2361,Z3649,Z678⟩,⟨Z1235,Z2647,Z3868,Z1235⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u121 Z2976 121),(R Z4028 u84 84),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z261,Z2117,Z3471,Z4141⟩,⟨(R u21 (R u1 Z836 1) 21),Z2395,Z3712,(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1311 u58 58),(R u120 Z2684 120),(R Z3916 u72 72),(R Z1311 u58 58)⟩,⟨Z1775,(R (R Z3100 u92 92) u128 128),Z4048,Z1775⟩⟩,⟨⟨Z477,(R u108 Z2205 108),Z3521,Z4161⟩,⟨Z941,Z2511,Z3759,Z941⟩,⟨(R Z1391 u92 92),(R u120 Z2791 120),(R Z3963 u84 84),(R Z1391 u92 92)⟩,⟨(R u108 Z1849 108),(R u64 Z3173 64),Z4082,(R u108 Z1849 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 Z1911 37),Z3319,Z4108⟩,⟨(R u76 Z548 76),Z2329,Z3604,(R u76 Z548 76)⟩,⟨(R u85 Z1073 85),(R Z2615 u59 59),Z3825,(R u85 Z1073 85)⟩,⟨(R u96 (R u95 Z1582 95) 96),(R u121 Z2934 121),Z4006,(R u96 (R u95 Z1582 95) 96)⟩⟩,⟨⟨(R u1 Z92 1),(R u101 Z1996 101),Z3408,Z4126⟩,⟨Z695,Z2372,Z3656,Z695⟩,⟨(R u57 Z1248 57),Z2655,Z3875,(R u57 Z1248 57)⟩,⟨Z1726,(R u121 Z2981 121),(R Z4033 u84 84),Z1726⟩⟩,⟨⟨Z375,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3495,Z4146⟩,⟨Z883,Z2406,Z3718,Z883⟩,⟨(R (R Z1336 u92 92) u94 94),(R u37 (R u21 Z2710 21) 37),Z3945,(R (R Z1336 u92 92) u94 94)⟩,⟨Z1791,(R u57 Z3112 57),Z4054,Z1791⟩⟩,⟨⟨(R u76 Z488 76),(R u108 (R u76 Z2258 76) 108),Z3543,(R u76 Z488 76)⟩,⟨Z945,Z2551,Z3769,Z945⟩,⟨Z1409,Z2824,Z3969,Z1409⟩,⟨(R u37 Z1873 37),(R (R Z3206 u94 94) u128 128),Z4086,(R u37 Z1873 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z1937 101),Z3325,Z4113⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z2340,Z3635,(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R u21 Z1084 21),Z2630,Z3840,(R u21 Z1084 21)⟩,⟨(R u96 (R u95 Z1589 95) 96),(R u121 Z2939 121),(R Z4018 u84 84),(R u96 (R u95 Z1589 95) 96)⟩⟩,⟨⟨(R u65 Z118 65),Z2029,Z3424,Z4132⟩,⟨Z724,Z2382,Z3665,Z724⟩,⟨(R u121 Z1268 121),Z2662,Z3886,(R u121 Z1268 121)⟩,⟨Z1735,(R u121 Z3029 121),Z4039,Z1735⟩⟩,⟨⟨(R u1 Z420 1),Z2170,Z3501,Z4151⟩,⟨Z898,Z2435,Z3733,Z898⟩,⟨(R (R Z1340 u92 92) u94 94),(R u101 (R u85 Z2736 85) 101),Z3952,(R (R Z1340 u92 92) u94 94)⟩,⟨Z1813,Z3129,Z4058,Z1813⟩⟩,⟨⟨Z512,(R u108 (R u76 Z2265 76) 108),Z3564,Z512⟩,⟨Z982,(R Z2565 u58 58),Z3776,Z982⟩,⟨(R Z1470 u31 31),(R u120 Z2838 120),Z3973,(R Z1470 u31 31)⟩,⟨(R u37 Z1885 37),(R (R Z3210 u94 94) u128 128),Z4092,(R u37 Z1885 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u101 Z1896 101),(R u64 Z3265 64),Z4101⟩,⟨Z532,(R u37 Z2278 37),Z3574,Z532⟩,⟨(R Z1014 u24 24),Z2590,Z3789,(R Z1014 u24 24)⟩,⟨Z1510,(R u57 Z2925 57),Z3979,Z1510⟩⟩,⟨⟨(R u65 Z64 65),(R u37 Z1969 37),Z3341,Z4118⟩,⟨(R Z644 u5 5),Z2347,Z3644,(R Z644 u5 5)⟩,⟨(R u21 Z1142 21),Z2644,Z3863,(R u21 Z1142 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u121 Z2945 121),(R Z4025 u84 84),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z157,(R Z2059 u72 72),Z3465,Z4138⟩,⟨Z786,Z2389,Z3696,Z786⟩,⟨Z1296,Z2676,(R Z3910 u72 72),Z1296⟩,⟨Z1771,Z3052,Z4044,Z1771⟩⟩,⟨⟨Z466,(R (R Z2196 u41 41) u59 59),Z3512,Z4158⟩,⟨(R (R (R Z930 u81 81) u84 84) u86 86),(R u108 Z2472 108),Z3754,(R (R (R Z930 u81 81) u84 84) u86 86)⟩,⟨(R Z1365 u59 59),Z2771,Z3959,(R Z1365 u59 59)⟩,⟨(R Z1843 u44 44),(R u64 Z3162 64),Z4064,(R Z1843 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u37 Z1906 37),(R u64 (R (R Z3288 u32 32) u56 56) 64),Z4105⟩,⟨(R u76 Z545 76),(R Z2299 u41 41),Z3589,(R u76 Z545 76)⟩,⟨(R u21 Z1050 21),Z2594,Z3817,(R u21 Z1050 21)⟩,⟨Z1520,(R u121 Z2931 121),Z3993,Z1520⟩⟩,⟨⟨(R u65 Z70 65),(R u37 Z1973 37),Z3384,Z4123⟩,⟨Z681,Z2365,Z3651,Z681⟩,⟨(R u57 Z1239 57),Z2649,Z3871,(R u57 Z1239 57)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u121 Z2977 121),(R Z4029 u84 84),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R Z272 u5 5),Z2135,Z3475,Z4142⟩,⟨(R u21 (R u1 Z842 1) 21),Z2399,Z3713,(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1312 u58 58),(R u120 Z2685 120),(R Z3917 u72 72),(R Z1312 u58 58)⟩,⟨Z1782,Z3105,Z4049,Z1782⟩⟩,⟨⟨Z478,Z2222,Z3524,Z4165⟩,⟨Z942,(R u121 Z2516 121),Z3762,Z942⟩,⟨Z1396,(R u120 Z2793 120),Z3964,Z1396⟩,⟨(R u108 Z1852 108),(R u64 Z3174 64),Z4083,(R u108 Z1852 108)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u37 Z1912 37),Z3321,Z4109⟩,⟨Z564,Z2330,Z3613,Z564⟩,⟨(R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u86 86) u87 87),(R Z2616 u59 59),Z3830,(R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u86 86) u87 87)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R u121 Z2935 121),Z4011,(R u96 (R u95 Z1583 95) 96)⟩⟩,⟨⟨(R u1 Z102 1),Z2011,Z3412,Z4128⟩,⟨(R (R Z718 u80 80) u94 94),Z2374,Z3658,(R (R Z718 u80 80) u94 94)⟩,⟨(R u57 Z1251 57),Z2656,Z3880,(R u57 Z1251 57)⟩,⟨Z1727,(R u121 Z2982 121),Z4034,Z1727⟩⟩,⟨⟨(R Z377 u24 24),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3496,Z4147⟩,⟨Z894,Z2414,Z3721,Z894⟩,⟨(R (R Z1337 u92 92) u94 94),(R u37 (R u21 Z2716 21) 37),Z3949,(R (R Z1337 u92 92) u94 94)⟩,⟨Z1797,(R u57 Z3117 57),Z4055,Z1797⟩⟩,⟨⟨(R u76 Z497 76),(R u108 (R u76 Z2259 76) 108),Z3559,(R u76 Z497 76)⟩,⟨Z946,Z2560,Z3773,Z946⟩,⟨(R u21 Z1456 21),(R Z2829 u56 56),Z3970,(R u21 Z1456 21)⟩,⟨(R u37 Z1875 37),(R (R Z3207 u94 94) u128 128),Z4087,(R u37 Z1875 37)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 Z1938 101),Z3327,Z4114⟩,⟨Z619,Z2341,Z3637,Z619⟩,⟨(R u21 Z1085 21),Z2639,Z3854,(R u21 Z1085 21)⟩,⟨(R u95 Z1592 95),(R u121 Z2940 121),(R Z4020 u84 84),(R u95 Z1592 95)⟩⟩,⟨⟨(R u65 Z129 65),(R Z2032 u56 56),Z3427,Z4133⟩,⟨(R Z747 u31 31),Z2383,Z3666,(R Z747 u31 31)⟩,⟨(R u121 Z1271 121),Z2663,Z3892,(R u121 Z1271 121)⟩,⟨Z1760,(R u121 Z3036 121),Z4040,Z1760⟩⟩,⟨⟨(R Z429 u41 41),Z2188,Z3505,Z4152⟩,⟨Z899,Z2437,Z3742,Z899⟩,⟨Z1341,(R u101 (R u85 Z2742 85) 101),Z3953,Z1341⟩,⟨Z1818,(R u121 Z3132 121),Z4059,Z1818⟩⟩,⟨⟨Z525,(R u108 (R u76 Z2267 76) 108),Z3568,Z525⟩,⟨(R (R (R Z983 u81 81) u84 84) u87 87),(R Z2567 u58 58),Z3780,(R (R (R Z983 u81 81) u84 84) u87 87)⟩,⟨(R u95 (R u85 Z1487 85) 95),(R u120 Z2888 120),Z3974,(R u95 (R u85 Z1487 85) 95)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3211,Z4094,(R u37 (R Z1888 u5 5) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 Z1901 101),(R u64 Z3267 64),Z4102⟩,⟨(R Z533 u12 12),(R u37 Z2284 37),Z3577,(R Z533 u12 12)⟩,⟨(R Z1015 u24 24),Z2591,Z3791,(R Z1015 u24 24)⟩,⟨Z1517,(R u57 Z2927 57),Z3980,Z1517⟩⟩,⟨⟨(R u65 Z67 65),(R u37 Z1970 37),Z3351,Z4119⟩,⟨Z648,Z2348,Z3645,Z648⟩,⟨(R u21 Z1145 21),Z2645,Z3864,(R u21 Z1145 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u121 Z2973 121),(R Z4026 u84 84),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z160,(R u121 Z2102 121),Z3467,Z4139⟩,⟨Z792,Z2392,Z3707,Z792⟩,⟨Z1305,(R u120 Z2678 120),(R Z3913 u72 72),Z1305⟩,⟨Z1773,(R (R (R Z3076 u44 44) u58 58) u59 59),Z4045,Z1773⟩⟩,⟨⟨Z469,(R u108 Z2201 108),Z3514,Z4159⟩,⟨(R (R (R Z932 u81 81) u84 84) u86 86),(R (R Z2485 u80 80) u128 128),Z3756,(R (R (R Z932 u81 81) u84 84) u86 86)⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2777 u56 56),Z3960,(R (R Z1366 u31 31) u59 59)⟩,⟨(R Z1844 u44 44),Z3168,Z4079,(R Z1844 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u37 Z1907 37),Z3317,Z4106⟩,⟨(R u76 Z546 76),(R u101 Z2311 101),Z3598,(R u76 Z546 76)⟩,⟨(R u21 Z1057 21),Z2606,Z3821,(R u21 Z1057 21)⟩,⟨(R Z1524 u32 32),(R u121 Z2932 121),Z3997,(R Z1524 u32 32)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 Z1985 101),Z3390,Z4124⟩,⟨Z683,Z2367,Z3652,Z683⟩,⟨(R u57 Z1242 57),Z2650,Z3872,(R u57 Z1242 57)⟩,⟨Z1712,(R u121 Z2978 121),(R Z4031 u84 84),Z1712⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3488,Z4143⟩,⟨(R u21 (R u1 Z847 1) 21),Z2400,Z3715,(R u21 (R u1 Z847 1) 21)⟩,⟨(R Z1314 u58 58),(R u120 Z2690 120),(R Z3943 u84 84),(R Z1314 u58 58)⟩,⟨Z1785,(R u57 Z3106 57),Z4051,Z1785⟩⟩,⟨⟨Z479,(R u108 (R u76 Z2253 76) 108),Z3525,Z4166⟩,⟨Z943,Z2541,Z3763,Z943⟩,⟨Z1398,(R Z2804 u86 86),Z3965,Z1398⟩,⟨(R u108 Z1855 108),(R Z3183 u58 58),Z4084,(R u108 Z1855 108)⟩⟩⟩,⟨⟨⟨Z35,(R u37 Z1913 37),Z3322,Z4111⟩,⟨(R u108 (R u76 Z595 76) 108),Z2335,Z3620,(R u108 (R u76 Z595 76) 108)⟩,⟨(R u21 Z1081 21),(R Z2618 u59 59),Z3833,(R u21 Z1081 21)⟩,⟨(R u96 (R u95 Z1585 95) 96),(R u121 Z2936 121),Z4015,(R u96 (R u95 Z1585 95) 96)⟩⟩,⟨⟨(R u1 Z103 1),Z2016,Z3415,Z4130⟩,⟨(R (R Z720 u80 80) u94 94),Z2375,Z3661,(R (R Z720 u80 80) u94 94)⟩,⟨Z1256,Z2657,Z3881,Z1256⟩,⟨Z1729,(R u121 Z3026 121),Z4036,Z1729⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z2143 u44 44) u58 58),Z3498,Z4148⟩,⟨Z896,Z2417,Z3722,Z896⟩,⟨(R Z1338 u92 92),(R u37 (R u21 Z2719 21) 37),Z3950,(R Z1338 u92 92)⟩,⟨Z1801,(R u57 Z3118 57),Z4056,Z1801⟩⟩,⟨⟨(R u76 Z499 76),(R u108 (R u76 Z2262 76) 108),Z3560,(R u76 Z499 76)⟩,⟨Z959,(R Z2562 u58 58),Z3774,Z959⟩,⟨(R u21 Z1464 21),(R Z2830 u56 56),Z3971,(R u21 Z1464 21)⟩,⟨(R u37 Z1879 37),(R (R Z3208 u94 94) u128 128),Z4088,(R u37 Z1879 37)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1958,Z3328,Z4115⟩,⟨Z622,Z2342,Z3639,Z622⟩,⟨(R u21 Z1086 21),Z2641,Z3858,(R u21 Z1086 21)⟩,⟨(R u95 Z1598 95),(R u121 Z2941 121),(R Z4022 u84 84),(R u95 Z1598 95)⟩⟩,⟨⟨(R u65 Z130 65),(R Z2034 u56 56),Z3445,Z4134⟩,⟨(R Z748 u31 31),Z2386,Z3668,(R Z748 u31 31)⟩,⟨Z1288,Z2667,(R Z3901 u72 72),Z1288⟩,⟨Z1761,(R u121 Z3038 121),Z4041,Z1761⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3506,Z4153⟩,⟨Z906,(R u64 Z2438 64),Z3746,Z906⟩,⟨Z1355,(R u101 (R u85 Z2745 85) 101),Z3955,Z1355⟩,⟨Z1822,(R u121 Z3138 121),Z4060,Z1822⟩⟩,⟨⟨Z528,(R u108 (R u76 Z2268 76) 108),Z3569,Z528⟩,⟨Z992,Z2586,Z3782,Z992⟩,⟨(R u95 (R u85 Z1488 85) 95),(R u120 (R u88 Z2898 88) 120),Z3975,(R u95 (R u85 Z1488 85) 95)⟩,⟨(R u101 Z1889 101),Z3225,Z4097,(R u101 Z1889 101)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
