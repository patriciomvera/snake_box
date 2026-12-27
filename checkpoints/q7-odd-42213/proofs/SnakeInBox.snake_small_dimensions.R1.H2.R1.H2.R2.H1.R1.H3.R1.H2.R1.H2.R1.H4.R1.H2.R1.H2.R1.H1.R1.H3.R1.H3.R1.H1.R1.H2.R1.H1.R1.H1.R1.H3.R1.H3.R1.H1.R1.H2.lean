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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92368640737296) (lf 57349) (lf 57349)) (lf 1925293) (lf 1712209) (lf 16712114405)) (node (node (lf 42333143932933) (lf 125355600674856) (lf 42333143932933) (lf 42333143932933)) (lf 12282405043) (lf 14967087323) (lf 3162371)) (node (node (lf 12282159239) (lf 123159530176596) (lf 12282159239) (lf 12282159239)) (lf 1564735) (lf 106993846205060452603936802) (lf 3506473)) (node (lf 811043) (lf 8486430125394151096454) (lf 9150634525732254580904) (lf 3359067))) (node (node (node (lf 4630618117) (lf 10469531676) (lf 4630618117) (lf 4630618117)) (lf 1417357) (lf 15101206729) (lf 16577650871)) (node (node (lf 44533509398537) (lf 12080472116) (lf 44533509398537) (lf 44533509398537)) (lf 1499191) (lf 123709890978005) (lf 3457287)) (node (node (lf 50029859676187) (lf 126458870415456) (lf 50029859676187) (lf 50029859676187)) (lf 17114325167) (lf 9003074083391570215076) (lf 3506485)) (node (lf 125906229502117) (lf 647245) (lf 15906676941) (lf 3228003))) (node (node (node (lf 4764917767) (lf 109961766567966) (lf 4764917767) (lf 4764917767)) (lf 11879702671) (lf 9003002017000365523092) (lf 16980598971)) (node (node (lf 14161207443) (lf 139650191573046) (lf 14161207443) (lf 14161207443)) (lf 1107986125593821334) (lf 53332690001999) (lf 3277077)) (node (node (lf 990878240020267148) (lf 139653412798566) (lf 990878240020267148) (lf 990878240020267148)) (lf 1630403) (lf 8781695141208057757862) (lf 3293509)) (node (lf 100617059377319) (lf 1679437) (lf 140203773452495) (lf 3162479))) (node (node (node (lf 40134926016521) (lf 14362001443) (lf 40134926016521) (lf 40134926016521)) (lf 1450159) (lf 15101239497) (lf 69827243663455)) (node (node (lf 7822230220957683957892) (lf 16644595832) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 2056379) (lf 140202699579599) (lf 3326241)) (node (lf 855771350710796430) (lf 1630279) (lf 136904835916005) (lf 3342667)) (node (lf 89464347826474012186542088) (lf 5436465223) (lf 2023669) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 109960827043856) (lf 1106053) (lf 1106053)) (lf 128655344124076) (lf 12396644407632502292552) (lf 16980549845)) (node (node (lf 1171471) (lf 136350717116456) (lf 1171471) (lf 1171471)) (lf 1482805) (lf 1810525) (lf 3252619)) (node (node (lf 100615985488007) (lf 136353669906516) (lf 100615985488007) (lf 100615985488007)) (lf 69823216672815) (lf 59930162520133) (lf 3244331)) (node (lf 29139809902597) (lf 40136939708425) (lf 876643) (lf 3342685))) (node (node (node (lf 78582687194285503361908741) (lf 123155772080156) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4228259887) (lf 8265082710607389065360) (lf 16712130793)) (node (node (lf 792713258540826760) (lf 139650057355316) (lf 792713258540826760) (lf 792713258540826760)) (lf 30239992635415) (lf 139103053766813) (lf 3227913)) (node (node (lf 10404369013426501148690) (lf 138553498501216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015642808479) (lf 57731273482279) (lf 3473719)) (node (lf 1368103) (lf 876623) (lf 15906480301) (lf 3391845))) (node (node (node (lf 11208302727) (lf 125354929586206) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 1540282755446259734) (lf 8389615725)) (node (node (lf 46732801122323) (lf 14228676692) (lf 46732801122323) (lf 46732801122323)) (lf 66524279136309) (lf 69825364451415) (lf 3162395)) (node (node (lf 52231030448159) (lf 16913358972) (lf 52231030448159) (lf 52231030448159)) (lf 55530505183301) (lf 1908841) (lf 3227975)) (node (lf 127004935774343) (lf 6241755205) (lf 16040960209) (lf 3482023))) (node (node (node (lf 13490004103) (lf 1925155) (lf 13490004103) (lf 13490004103)) (lf 1450157) (lf 2040021) (lf 140203773386943)) (node (node (lf 47832446984211) (lf 17047249022) (lf 47832446984211) (lf 47832446984211)) (lf 16980074677) (lf 8265145767599913156766) (lf 3260709)) (node (lf 8191210140077751713934) (lf 47833655336967) (lf 15638257865) (lf 3375445)) (node (lf 1044931881915957412) (lf 7449731143) (lf 2007219) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 136349106503696) (lf 1597575) (lf 1597575)) (lf 7315234853) (lf 14027448521) (lf 16712130791)) (node (node (lf 87420906365063) (lf 12080144436) (lf 87420906365063) (lf 87420906365063)) (lf 31339638464533) (lf 53332555767885) (lf 3326211)) (node (node (lf 7896026205551422750854) (lf 125358687682646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11732696719070832476190) (lf 13134568226422340206660) (lf 3522863)) (node (lf 55528894275589) (lf 12101532530700077023300) (lf 1925347) (lf 3342687))) (node (node (node (lf 11074183301) (lf 15771861020) (lf 11074183301) (lf 11074183301)) (lf 3154436111) (lf 1744981) (lf 8389615707)) (node (node (lf 1204243) (lf 117659958689846) (lf 1204243) (lf 1204243)) (lf 11437233557518980268054) (lf 139103322218653) (lf 3211535)) (node (node (lf 1286173) (lf 15772450916) (lf 1286173) (lf 1286173)) (lf 9371806279240076607646) (lf 13208364209916567371814) (lf 3211583)) (node (lf 30239321546759) (lf 1679555) (lf 13503516619794991923246) (lf 3359079))) (node (node (node (lf 13355835527) (lf 136350046027806) (lf 13355835527) (lf 13355835527)) (lf 8781505959783715618958) (lf 14967038151) (lf 1711436586065690716)) (node (node (lf 46732801122309) (lf 15033983072) (lf 46732801122309) (lf 46732801122309)) (lf 4228341787) (lf 69825364418591) (lf 3326235)) (node (node (lf 52228882882575) (lf 139654620758136) (lf 52228882882575) (lf 52228882882575)) (lf 55531042086981) (lf 66527500755017) (lf 3408201)) (node (lf 1035923583082487942) (lf 7315496973) (lf 130857723297968) (lf 3252619))) (node (node (node (lf 110512261111941) (lf 98967321215016) (lf 110512261111941) (lf 110512261111941)) (lf 1450129) (lf 1117015867253227720) (lf 1148555359906676926)) (node (node (lf 47832446984199) (lf 125357748158536) (lf 47832446984199) (lf 47832446984199)) (lf 2072757) (lf 6510338129) (lf 3211559)) (node (lf 53328528777233) (lf 98530627489893313900199942) (lf 16712016101) (lf 3490133)) (node (lf 1044931881915941000) (lf 14027448519) (lf 2023603) (lf 3383707)))) (node (node (node (node (lf 1409359877) (lf 10469269532) (lf 1409359877) (lf 1409359877)) (lf 1450157) (lf 14027432137) (lf 17114783959)) (node (node (lf 927837190414786694) (lf 117659824472116) (lf 927837190414786694) (lf 927837190414786694)) (lf 1387137825643986964) (lf 68725718556749) (lf 3482023)) (node (node (lf 10067542152) (lf 136353804124246) (lf 10067542152) (lf 10067542152)) (lf 12819292335) (lf 9003074085041039229124) (lf 3309875)) (node (lf 95119098552453) (lf 12101532530700077006856) (lf 68726792429613) (lf 3514795))) (node (node (node (lf 1543577607) (lf 92369580261406) (lf 1543577607) (lf 1543577607)) (lf 7449468943) (lf 186923151433748) (lf 8255135803)) (node (node (lf 1812127763) (lf 12214689846) (lf 1812127763) (lf 1812127763)) (lf 135801968320663) (lf 9298154428528259072156) (lf 3490067)) (node (node (lf 85837127537679366701088780) (lf 15435915366) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 565315) (lf 128108608413863) (lf 3547567)) (node (lf 56628540137479) (lf 1925327) (lf 16040911023) (lf 3539303))) (node (node (node (lf 1122313) (lf 12080021539) (lf 1122313) (lf 1122313)) (lf 1369121227842879504) (lf 1761493) (lf 8523833439)) (node (node (lf 10537312389) (lf 15436636262) (lf 10537312389) (lf 10537312389)) (lf 11585104751532957909018) (lf 140202833862863) (lf 3522847)) (node (lf 86441664234464075638292494) (lf 125907840344261) (lf 66527500738601) (lf 3195211)) (node (lf 22542605918217) (lf 14027432077) (lf 1007715) (lf 3473785))) (node (node (node (lf 7379454313395251101828) (lf 109962437656616) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3557187603) (lf 6241869851) (lf 8523849825)) (node (node (lf 12282159251) (lf 136352864600136) (lf 12282159251) (lf 12282159251)) (lf 16980025517) (lf 15101321425) (lf 3326247)) (node (lf 1297089471455658000) (lf 118210990497927) (lf 128108474212521) (lf 3424599)) (node (lf 876603) (lf 14966972615) (lf 1859763) (lf 3211649))))) (node (node (node (node (node (lf 155653) (lf 98965710602256) (lf 155653) (lf 155653)) (lf 1532079) (lf 53331750412361) (lf 16712114389)) (node (node (lf 9887797121270329483268) (lf 126455112319016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12148170899) (lf 14832853147) (lf 3187075)) (node (node (lf 14429642887) (lf 125358553464916) (lf 14429642887) (lf 14429642887)) (lf 34638576148511) (lf 15504023779) (lf 3522857)) (node (lf 1351717) (lf 8486466154191170060422) (lf 1925227) (lf 3178845))) (node (node (node (lf 2483200005) (lf 109961632350236) (lf 2483200005) (lf 2483200005)) (lf 1941677) (lf 123709085524113) (lf 2039929)) (node (node (lf 82209907356971112272592904) (lf 15772057652) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 34638441930803) (lf 139103322218715) (lf 3522823)) (node (node (lf 10404368998033204142098) (lf 15033262176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 17114325151) (lf 9003074085041038983332) (lf 3522869)) (node (lf 125906229436549) (lf 745549) (lf 15906676909) (lf 3309923))) (node (node (node (lf 4765048839) (lf 116558836432926) (lf 4765048839) (lf 4765048839)) (lf 16040468655) (lf 1761367) (lf 17114816731)) (node (node (lf 7748434236364146507923) (lf 13422362691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1107989974220062870) (lf 69825498701911) (lf 3211543)) (node (node (lf 1302559) (lf 16643981419) (lf 1302559) (lf 1302559)) (lf 1859779) (lf 9076843046387410583718) (lf 3342661)) (node (lf 127005338443943) (lf 5436448837) (lf 140203773452463) (lf 3211631))) (node (node (node (lf 9740061023700435124228) (lf 15033172003) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686313) (lf 16711950549) (lf 69827243532351)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (lf 1532085) (lf 140202699579551) (lf 3178789)) (node (lf 999886538786652302) (lf 47834058006599) (lf 128108608659657) (lf 3178833)) (node (lf 89464347826477860678582280) (lf 6376005711) (lf 2056437) (lf 3309947)))) (node (node (node (node (lf 1204357) (lf 117657408552976) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 12396576851988690042896) (lf 16980549813)) (node (node (lf 25840603766799) (lf 138549740404776) (lf 25840603766799) (lf 25840603766799)) (lf 31339638579237) (lf 53332555817045) (lf 3260675)) (node (node (lf 118208171532423) (lf 138552693194836) (lf 118208171532423) (lf 118208171532423)) (lf 69823216672799) (lf 59930162520101) (lf 3309867)) (node (lf 55528894308389) (lf 57729796874311) (lf 1007723) (lf 3211615))) (node (node (node (lf 11074084997) (lf 125354795368476) (lf 11074084997) (lf 11074084997)) (lf 3288719375) (lf 14430150867) (lf 136905708437736)) (node (node (lf 936845489248256140) (lf 12214362166) (lf 936845489248256140) (lf 936845489248256140)) (lf 34638307581975) (lf 139103322218709) (lf 3178765)) (node (node (lf 87421711769747) (lf 139653010145376) (lf 87421711769747) (lf 87421711769747)) (lf 140200551833775) (lf 61029808365607) (lf 3506487)) (node (lf 30239724216359) (lf 876635) (lf 9298226494919463764140) (lf 3457381))) (node (node (node (lf 13355786375) (lf 126454441230366) (lf 13355786375) (lf 13355786375)) (lf 12819226767) (lf 188022797295638) (lf 8389615709)) (node (node (lf 29139004465157) (lf 14362001475) (lf 29139004465157) (lf 29139004465157)) (lf 66524279136297) (lf 52232909938719) (lf 3244315)) (node (node (lf 17044242358287) (lf 17046683755) (lf 17044242358287) (lf 17044242358287)) (lf 55531042054213) (lf 66527500755045) (lf 3260743)) (node (lf 127005875364007) (lf 7315497029) (lf 16040960177) (lf 3359091))) (node (node (node (lf 110512261111943) (lf 16643981347) (lf 110512261111943) (lf 110512261111943)) (lf 11879653521) (lf 1843401) (lf 1148555360443678942)) (node (node (lf 30238650327047) (lf 116561655005256) (lf 30238650327047) (lf 30238650327047)) (lf 16980074653) (lf 1843297) (lf 3309861)) (node (lf 18144022470673) (lf 56629748359175) (lf 15638257833) (lf 3391829)) (node (lf 8560081976655523119240) (lf 5302181903) (lf 2056439) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 138548129792016) (lf 1597587) (lf 1597587)) (lf 7315234829) (lf 15101206735) (lf 16712130775)) (node (node (lf 96217938927759) (lf 13087703092) (lf 96217938927759) (lf 96217938927759)) (lf 1387139475112869924) (lf 68725987057749) (lf 3350935)) (node (node (lf 1237141) (lf 126458199326806) (lf 1237141) (lf 1237141)) (lf 12819325111) (lf 13134568226422340206628) (lf 3178801)) (node (lf 88255274378863047984037892) (lf 12101424440460528091144) (lf 2056427) (lf 3375457))) (node (node (node (lf 13221666949) (lf 136349911810076) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 51132995510293) (lf 8389615675)) (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (lf 11437260579666835849238) (lf 139103053717709) (lf 3244303)) (node (node (lf 51129237069845) (lf 136354743648356) (lf 51129237069845) (lf 51129237069845)) (lf 1564849) (lf 13208337187768711561254) (lf 3244351)) (node (lf 56628540153895) (lf 1794253) (lf 13503584176538449985582) (lf 3408231))) (node (node (node (lf 11208417415) (lf 138549069316126) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 14430036119) (lf 16980484317)) (node (node (lf 10182836931262867980292) (lf 15301640259) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8254906427) (lf 105785658228184424664121374) (lf 3440925)) (node (node (lf 52231030431767) (lf 139654889193596) (lf 52231030431767) (lf 52231030431767)) (lf 55531042021381) (lf 66527500754985) (lf 3457353)) (node (lf 1035927981531652230) (lf 14027432133) (lf 130857723101360) (lf 3375481))) (node (node (node (lf 11342585993) (lf 100066832859176) (lf 11342585993) (lf 11342585993)) (lf 1466419) (lf 1794139) (lf 1148553160883421374)) (node (node (lf 10256632915856606773254) (lf 126457259802696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1417373) (lf 6510338081) (lf 3227943)) (node (lf 1297054836638056464) (lf 98531217785703672605851654) (lf 15638241481) (lf 3539285)) (node (lf 385069) (lf 14966989007) (lf 2056419) (lf 3408255)))) (node (node (node (node (lf 2483101701) (lf 92369446043676) (lf 2483101701) (lf 2483101701)) (lf 15906250925) (lf 15101206733) (lf 17114783927)) (node (node (lf 44531361898505) (lf 123157382692916) (lf 44531361898505) (lf 44531361898505)) (lf 1387139475112755220) (lf 51132995575837) (lf 3514795)) (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (lf 12819292319) (lf 9003074085041039229092) (lf 3375413)) (node (lf 125905692598437) (lf 13490512009) (lf 13429720636300764741676) (lf 3539297))) (node (node (node (lf 4764803079) (lf 98966650126366) (lf 4764803079) (lf 4764803079)) (lf 91277957943850287122137102) (lf 186922681532436) (lf 114248139091603012690067514)) (node (node (lf 3422740499) (lf 15772074038) (lf 3422740499) (lf 3422740499)) (lf 855784546461073558) (lf 1826911) (lf 3522835)) (node (node (lf 10478164982626875818004) (lf 15772467302) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 581699) (lf 131407143297191) (lf 3178821)) (node (lf 88858040197222780681601030) (lf 1794243) (lf 17114718415) (lf 3178861))) (node (node (node (lf 40133315338247) (lf 12214255651) (lf 40133315338247) (lf 40133315338247)) (lf 11879702697) (lf 1843415) (lf 8523735135)) (node (node (lf 12147990677) (lf 1925187) (lf 12147990677) (lf 12147990677)) (lf 1564859) (lf 140202833862815) (lf 3178785)) (node (lf 86441664369572614550798358) (lf 125908377247941) (lf 57731139051561) (lf 3244363)) (node (lf 26940786647049) (lf 14832738501) (lf 1007667) (lf 3506553))) (node (node (node (lf 24740957921293) (lf 116559507521576) (lf 24740957921293) (lf 24740957921293)) (lf 3959873587) (lf 8255168603) (lf 8523817057)) (node (node (lf 14429642899) (lf 138551887888456) (lf 14429642899) (lf 14429642899)) (lf 16980025501) (lf 123709958095056) (lf 3375401)) (node (lf 303139) (lf 127008023109831) (lf 16712016073) (lf 3473751)) (node (lf 10994736881380318609442) (lf 16040714439) (lf 1728691) (lf 3342721))))) (node (node (node (node (node (lf 155655) (lf 9664225296) (lf 155655) (lf 155655)) (lf 1925295) (lf 53331750395977) (lf 16712114357)) (node (node (lf 9887797121271134789636) (lf 11275165736) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12550856883) (lf 14967070875) (lf 3195139)) (node (node (lf 14429905047) (lf 126458065109076) (lf 14429905047) (lf 14429905047)) (lf 69823216705591) (lf 1876069) (lf 3162411)) (node (lf 29140078370853) (lf 1646665) (lf 893035) (lf 3244381))) (node (node (node (lf 4630683653) (lf 116558702215196) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 14027399313) (lf 8121032761)) (node (node (lf 82209907429036952849072140) (lf 136351522422836) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 34638441930791) (lf 123709890977949) (lf 3178761)) (node (node (lf 10404369013426501156891) (lf 15772418144) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015911309471) (lf 1892455) (lf 3359031)) (node (lf 810742502202318980) (lf 876621) (lf 16980484301) (lf 3342691))) (node (node (node (lf 79187223900077411688054791) (lf 117658348077086) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12819226791) (lf 52232641372183) (lf 17114816699)) (node (node (lf 1220629) (lf 13423370312) (lf 1220629) (lf 1220629)) (lf 9076653868811560468630) (lf 53332690001951) (lf 3277079)) (node (node (lf 34636831121431) (lf 16644923512) (lf 34636831121431) (lf 34636831121431)) (lf 1613893) (lf 9076870068535266164902) (lf 3162439)) (node (lf 100616656707719) (lf 6241787981) (lf 140203773255855) (lf 3285391))) (node (node (node (lf 9740205138888510980100) (lf 15301640227) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879686313) (lf 1843413) (lf 69826438225983)) (node (node (lf 30238650327059) (lf 16913031292) (lf 30238650327059) (lf 30238650327059)) (lf 1532061) (lf 140202699514015) (lf 3195173)) (node (lf 999903581552459926) (lf 56630151028807) (lf 128108608659625) (lf 3211601)) (node (lf 89464347826477860678565896) (lf 7449747535) (lf 2007267) (lf 3342715)))) (node (node (node (node (lf 1597573) (lf 123154966773776) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 12396644407632502292496) (lf 16443547829)) (node (node (lf 9961593105863934074886) (lf 139649252048936) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 31339638579221) (lf 68725718605909) (lf 3293443)) (node (node (lf 118209782210711) (lf 139652204838996) (lf 118209782210711) (lf 118209782210711)) (lf 69823216607263) (lf 55531981545509) (lf 3326251)) (node (lf 55528088969221) (lf 57729796874309) (lf 1941739) (lf 3277151))) (node (node (node (lf 13221568645) (lf 126454307012636) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 14698602707) (lf 2056315)) (node (node (lf 936845489248256136) (lf 109963377180726) (lf 936845489248256136) (lf 936845489248256136)) (lf 11437260579666835947558) (lf 139103322218701) (lf 3244301)) (node (node (lf 120407194837147) (lf 126459138850916) (lf 120407194837147) (lf 120407194837147)) (lf 140200551833759) (lf 56631493189671) (lf 3522871)) (node (lf 25841275035655) (lf 12175328519692063703106) (lf 1957999) (lf 3506533))) (node (node (node (lf 10134610055) (lf 10604077086) (lf 10134610055) (lf 10134610055)) (lf 16040583343) (lf 188022327394326) (lf 68727732019293)) (node (node (lf 46731190509573) (lf 14362894422) (lf 46731190509573) (lf 46731190509573)) (lf 66524279119913) (lf 69825364418639) (lf 3277083)) (node (node (lf 34636696870935) (lf 17047576702) (lf 34636696870935) (lf 34636696870935)) (lf 46734143692805) (lf 57731273498697) (lf 3342663)) (node (lf 127005875298439) (lf 5167947789) (lf 16040927409) (lf 3391859))) (node (node (node (lf 11342520453) (lf 16912449571) (lf 11342520453) (lf 11342520453)) (lf 1450153) (lf 2040033) (lf 1148555360443678910)) (node (node (lf 47830836371463) (lf 117661166649416) (lf 47830836371463) (lf 47830836371463)) (lf 1482925) (lf 53332690051153) (lf 3326245)) (node (lf 53328528793629) (lf 56630687948871) (lf 136904835915945) (lf 3424597)) (node (lf 1044928033423917192) (lf 7449862223) (lf 2023651) (lf 3441021)))) (node (node (node (node (lf 106662426886276) (lf 139647641436176) (lf 106662426886276) (lf 106662426886276)) (lf 11068532859376786243596) (lf 14027448465) (lf 16712130743)) (node (node (lf 113811198828687) (lf 109963242962996) (lf 113811198828687) (lf 113811198828687)) (lf 1387139475112869908) (lf 53332555767837) (lf 3375365)) (node (node (lf 1237129) (lf 14362173526) (lf 1237129) (lf 1237129)) (lf 12819325087) (lf 13134550210374361710628) (lf 3244337)) (node (lf 88255274414894044026257412) (lf 12101532526851584983048) (lf 1941613) (lf 3408225))) (node (node (node (lf 13221798021) (lf 138548935098396) (lf 13221798021) (lf 13221798021)) (lf 4228243471) (lf 186923151433796) (lf 8523833435)) (node (node (lf 1812111379) (lf 125356540198966) (lf 1812111379) (lf 1812111379)) (lf 11437260579116744491030) (lf 139103053652125) (lf 3326223)) (node (node (lf 51129505521685) (lf 138553766936676) (lf 51129505521685) (lf 51129505521685)) (lf 1556656) (lf 13208364209916567142438) (lf 3326271)) (node (lf 56627600613383) (lf 1925325) (lf 17114718439) (lf 3457383))) (node (node (node (lf 13355901063) (lf 139648580960286) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 122609976533143) (lf 1139548161054703836)) (node (node (lf 10537312403) (lf 15302418532) (lf 10537312403) (lf 10537312403)) (lf 3959840795) (lf 140202833862875) (lf 3522845)) (node (lf 52231030431759) (lf 97926681079912863791333380) (lf 57731273269289) (lf 3490121)) (node (lf 1384489) (lf 14832771277) (lf 130857454665904) (lf 3408249))) (node (node (node (lf 13490069641) (lf 11274838056) (lf 13490069641) (lf 13490069641)) (lf 3691421747) (lf 6376104027) (lf 9408965512754617893054)) (node (node (lf 10256777031044682629126) (lf 13422649416) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 2072749) (lf 6510321697) (lf 3260711)) (node (lf 1297089471455674396) (lf 127007486189767) (lf 15638241449) (lf 3359063)) (node (lf 483373) (lf 16040730831) (lf 2056403) (lf 3506559)))) (node (node (node (node (lf 4630585349) (lf 98966515908636) (lf 4630585349) (lf 4630585349)) (lf 1417381) (lf 123709085556881) (lf 16577781975)) (node (node (lf 26940249612297) (lf 125356405981236) (lf 26940249612297) (lf 26940249612297)) (lf 16443154581) (lf 68725718556701) (lf 3547567)) (node (node (lf 17044376608787) (lf 139652339056726) (lf 17044376608787) (lf 17044376608787)) (lf 17114325175) (lf 8707908163813707907236) (lf 3391797)) (node (lf 125906229469349) (lf 14027399365) (lf 13429788191944845393964) (lf 3162467))) (node (node (node (lf 4764852231) (lf 100066161770526) (lf 4764852231) (lf 4764852231)) (lf 11879702695) (lf 1531274456545656852) (lf 17114833147)) (node (node (lf 3422773267) (lf 136351656640566) (lf 3422773267) (lf 3422773267)) (lf 1107989974220161190) (lf 53332690034775) (lf 3178773)) (node (node (lf 10478164982626875817996) (lf 136354877866086) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 811075) (lf 9076870068535266394310) (lf 3227973)) (node (lf 88859811084653856798556166) (lf 1925339) (lf 17114718383) (lf 3244397))) (node (node (node (lf 40134925950983) (lf 13422362659) (lf 40134925950983) (lf 40134925950983)) (lf 11879702697) (lf 1761481) (lf 8523735103)) (node (node (lf 12147925125) (lf 1925315) (lf 12147925125) (lf 12147925125)) (lf 1532083) (lf 140202699612375) (lf 3211553)) (node (lf 86441664369572614550798350) (lf 125908377182341) (lf 66527500509225) (lf 3260747)) (node (lf 89464347826477860678582308) (lf 15906480325) (lf 811059) (lf 3539321))) (node (node (node (lf 42333143965709) (lf 117659019165736) (lf 42333143965709) (lf 42333143965709)) (lf 3691405331) (lf 8255135771) (lf 8389599329)) (node (node (lf 10671546503) (lf 139651399532616) (lf 10671546503) (lf 10671546503)) (lf 16979959965) (lf 1859683) (lf 3408169)) (node (lf 319523) (lf 127007486173319) (lf 16712016041) (lf 3490135)) (node (lf 1433773) (lf 13893165199) (lf 9224480056518695862450) (lf 85771570872336))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087408144) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925307) (lf 53331750363153) (lf 16980549861)) (node (node (lf 918828892453707908) (lf 15771959336) (lf 918828892453707908) (lf 918828892453707908)) (lf 12282388627) (lf 9224371956933029675162) (lf 3227907)) (node (node (lf 118209782145171) (lf 15772319828) (lf 118209782145171) (lf 118209782145171)) (lf 34638307647519) (lf 57731139264549) (lf 3195179)) (node (lf 55528357437477) (lf 57729259987013) (lf 909419) (lf 3277149))) (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 15101206673) (lf 206716307046456)) (node (node (lf 114910844559497) (lf 138550545711156) (lf 114910844559497) (lf 114910844559497)) (lf 31339772698647) (lf 139103053766869) (lf 3211529)) (node (node (lf 10404369013426366930962) (lf 136354475212896) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 140200551866551) (lf 61029942616163) (lf 3408183)) (node (lf 1026919682631049348) (lf 745551) (lf 16980484269) (lf 3375461))) (node (node (node (lf 10134560903) (lf 123155906297886) (lf 10134560903) (lf 10134560903)) (lf 11745419407) (lf 188022797295686) (lf 2072701)) (node (node (lf 46731190509587) (lf 14227767363) (lf 46731190509587) (lf 46731190509587)) (lf 31339772813353) (lf 69825498701855) (lf 3293463)) (node (node (lf 52229017165847) (lf 16912449643) (lf 52229017165847) (lf 52229017165847)) (lf 46734412161093) (lf 9076870067985174806694) (lf 3211591)) (node (lf 127005875314855) (lf 7315529805) (lf 9372022478413690945710) (lf 3342703))) (node (node (node (lf 11342520455) (lf 15435874339) (lf 11342520455) (lf 11342520455)) (lf 11879686289) (lf 1745097) (lf 14093884496544365527102)) (node (node (lf 47830836371475) (lf 17046683715) (lf 47830836371475) (lf 47830836371475)) (lf 2072763) (lf 9371954918371161194702) (lf 3227941)) (node (lf 999903581552427150) (lf 56630687899719) (lf 16712016103) (lf 3342673)) (node (lf 792726454291169416) (lf 6375989319) (lf 2007251) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 15771762704) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 123709085573321) (lf 17114800375)) (node (node (lf 9961593105864873598982) (lf 100067638165556) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 29140480991253) (lf 51133398294557) (lf 3318163)) (node (node (lf 118209782145159) (lf 123159664394326) (lf 118209782145159) (lf 118209782145159)) (lf 11732696719070832541742) (lf 59930162274341) (lf 3522861)) (node (lf 55528894341157) (lf 57729796874249) (lf 1958123) (lf 3318163))) (node (node (node (lf 11074117765) (lf 10469859356) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 8043744303020015894674) (lf 8523849851)) (node (node (lf 936845489248239752) (lf 116560447045686) (lf 936845489248239752) (lf 936845489248239752)) (lf 11437260579666835947542) (lf 123709890863261) (lf 3260685)) (node (node (lf 981886983818403986) (lf 15301697636) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200551768223) (lf 13208364209916567371846) (lf 3359035)) (node (lf 56628003282983) (lf 1695949) (lf 69826438291535) (lf 3539301))) (node (node (node (lf 11208351879) (lf 15771877406) (lf 11208351879) (lf 11208351879)) (lf 16040452239) (lf 1540282755446259734) (lf 8389501021)) (node (node (lf 46732801187861) (lf 15033172035) (lf 46732801187861) (lf 46732801187861)) (lf 1531963) (lf 52232641437727) (lf 3293467)) (node (node (lf 52231030431771) (lf 138555109113976) (lf 52231030431771) (lf 52231030431771)) (lf 55530236715013) (lf 57731273498665) (lf 3375433)) (node (lf 819750800968704134) (lf 7315628109) (lf 130857723298000) (lf 3539315))) (node (node (node (lf 13490004101) (lf 17046683683) (lf 13490004101) (lf 13490004101)) (lf 11879653521) (lf 2040009) (lf 1148555360443547838)) (node (node (lf 47832447049751) (lf 123158724870216) (lf 47832447049751) (lf 47832447049751)) (lf 1482909) (lf 6510338141) (lf 3162407)) (node (lf 53328528793617) (lf 56630687883271) (lf 128108608430249) (lf 3473749)) (node (lf 1044931881915957384) (lf 6375989263) (lf 2023635) (lf 3359103)))) (node (node (node (node (lf 1089541) (lf 86871887822876) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 123709085556937) (lf 17114783975)) (node (node (lf 927828394321764486) (lf 116560312827956) (lf 927828394321764486) (lf 927828394321764486)) (lf 11363446580124630417428) (lf 68725987057693) (lf 3416479)) (node (node (lf 1220745) (lf 15772336214) (lf 1220745) (lf 1220745)) (lf 17114325179) (lf 13134568226422339960868) (lf 3277107)) (node (lf 99517413531813) (lf 12101532530700077023240) (lf 68726792429645) (lf 3490145))) (node (node (node (lf 1006706695) (lf 139648446742556) (lf 1006706695) (lf 1006706695)) (lf 7449600047) (lf 1531274456545656852) (lf 8523833403)) (node (node (lf 3422724115) (lf 126456051843126) (lf 3422724115) (lf 3422724115)) (lf 135802505322647) (lf 8265136760400524181660) (lf 3522833)) (node (node (lf 10477894764999764770828) (lf 139653278580836) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1597507) (lf 131407277777063) (lf 3350935)) (node (lf 56628540203047) (lf 1695939) (lf 16040911055) (lf 3506535))) (node (node (node (lf 13356032135) (lf 11274616867) (lf 13356032135) (lf 13356032135)) (lf 26941055115281) (lf 9076798001593970114710) (lf 2089087)) (node (node (lf 12147925139) (lf 15435874371) (lf 12147925139) (lf 12147925139)) (lf 8254873627) (lf 140202833862871) (lf 3440927)) (node (lf 86440483642843358226989070) (lf 97926681115943859833552900) (lf 66527500738633) (lf 3162443)) (node (lf 26940786663461) (lf 15906513101) (lf 129757943038128) (lf 3449251))) (node (node (node (lf 13490266249) (lf 13087604776) (lf 13490266249) (lf 13490266249)) (lf 3959857203) (lf 8255152219) (lf 8523849849)) (node (node (lf 10671546515) (lf 15772221512) (lf 10671546515) (lf 10671546515)) (lf 2072733) (lf 12986944728738600452128) (lf 3309863)) (node (lf 1297089471455674384) (lf 127008023060679) (lf 136904835899561) (lf 3408215)) (node (lf 483375) (lf 14027448463) (lf 2056371) (lf 3178881)))) (node (node (node (node (lf 2483134469) (lf 100066027552796) (lf 2483134469) (lf 2483134469)) (lf 15906218149) (lf 14027432081) (lf 16577781943)) (node (node (lf 44532435656713) (lf 126455917625396) (lf 44532435656713) (lf 44532435656713)) (lf 1098977826827436180) (lf 105181121531399715726917660) (lf 3383707)) (node (node (lf 32437673631771) (lf 125359358771296) (lf 32437673631771) (lf 32437673631771)) (lf 12819226783) (lf 9003056068993060733092) (lf 3473717)) (node (lf 125905424130181) (lf 8560226109437932765320) (lf 16980484325) (lf 3195235))) (node (node (node (lf 2617434119) (lf 10603749406) (lf 2617434119) (lf 2617434119)) (lf 12819243183) (lf 1531274456545656852) (lf 16980599003)) (node (node (lf 10109040946669330530323) (lf 138550679928886) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 1107989974220161174) (lf 53332690034719) (lf 3227925)) (node (node (lf 10478164982626875768844) (lf 138553901154406) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1614019) (lf 9076870068535266394278) (lf 3260741)) (node (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 16040714415) (lf 3342701))) (node (node (node (lf 40133315338245) (lf 14227767331) (lf 40133315338245) (lf 40133315338245)) (lf 11879702673) (lf 2040023) (lf 8523604031)) (node (node (lf 14295670933) (lf 16643981379) (lf 14295670933) (lf 14295670933)) (lf 1532059) (lf 140202699612319) (lf 3244321)) (node (lf 86441664369572614550765582) (lf 7822338331541218279556) (lf 15638257893) (lf 3293515)) (node (lf 89464347790445215167578120) (lf 1695823) (lf 203417839222834) (lf 3187075))) (node (node (node (lf 24740957888517) (lf 123156577386536) (lf 24740957888517) (lf 24740957888517)) (lf 92484965266054652776169490) (lf 12765696389844770185242) (lf 211114689265760)) (node (node (lf 12282224791) (lf 117661971955796) (lf 12282224791) (lf 12282224791)) (lf 1135009372759752860) (lf 6913040483) (lf 3457321)) (node (lf 417827) (lf 7896134315035445444742) (lf 15638012073) (lf 3539287)) (node (lf 1532077) (lf 16040714383) (lf 16980582645) (lf 86871082516496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111a31dc58b0c75 0x1304223495586ce 0x3c4003495786da 0x17c4161495981d2) (w 0xa0415f42bb8576 0xc5c19082088587 0x1ea63f587a892b7 0x1d3c4aec7f10ee9)) (q (w 0x14cc2ee82b092bf 0x1a6434d87b50e56 0x6cc224877b0efa 0x1c9234cc3670aaa) (w 0x1fac3f4469b8fe2 0x14742f285228fd3 0xc240d582ac8a3b 0x1b8c384819303f6))) (q (q (w 0x1a0434386830d12 0x93c04c4523800e 0x17c42fc853e92c3 0x17bc2fa866a92c7) (w 0x259e13a82ae92cb 0x18f432a496981de 0x37400a496b8c12 0x1fc43f7496d81ae)) (q (w 0x3dc07e80148fdf 0x25c6077844c92df 0x227237ac7c50de9 0x240a4b9c8a70b3e) (w 0x19524bac90b0b3e 0x182c4a749778bfe 0x17ac32a49798c0a 0xc5418f820892f7)))) (q (q (q (w 0x11a423788ea862b 0x25f62338908863f 0x23ba4bfc31f11f2 0x23e24c0c46f08da) (w 0x260e4c0892708d6 0x261644a8467112d 0x261e3ba87f10ed1 0x1d6221bc447086e)) (q (w 0xc8c0b049898fc2 0x21ec232887e9317 0x263e3f88792931b 0x111c4c8c9870875) (w 0x1a7c3e585de9327 0x23bc23389008f97 0x11ac23288ea932b 0x11744874995932a))) (q (q (w 0x11ac476499791de 0x19ba4cbc99708b6 0x1f243bd49998646 0x1a6c38d499b8f6a) (w 0x267e19682ba933b 0x268630d832d057d 0x13da4d1c7eb0ed5 0x263c3ba49a58f26)) (q (w 0xb2414b498f89ee 0x1e5e3cc8796934f 0x11f623e82d70251 0xafa4d4c1f70251) (w 0x1f5c3b649ab8c42 0x23f4235892a935b 0x6744988208935f 0x152c48f49b1832e))))) (q (q (q (q (w 0x26d636180f29367 0x22924dbc2630411 0xab24dcc89508de 0x11ac41447258e4a) (w 0x9d44d349bb9046 0x183c309891c934f 0x18142ff88a68c27 0x1a3e34786c6937b)) (q (w 0x1b1e2ff86091211 0xeb4385878f0ebd 0x16f410449bf83f6 0xb9c17a858f1383) (w 0x256c19a49c38ba2 0xde61bc8014938b 0x167c4e3c5bd0ba1 0x272e19183349393))) (q (q (w 0x1a4c38649cd9086 0x1fac3ea470d83f6 0x186c15f49cf8e3a 0x274e0e282ba93a3) (w 0x14524eac32302cd 0x1fac38e49d78bba 0x276e470801493b3 0x27763b887990e41)) (q (w 0x24624efc43b052e 0x23b24f0c45d08de 0x27864f088f908be 0x1eac4f1c7c90edd) (w 0x279e28a843b13cb 0x1dc24f4c3270411 0x183c31549eb8f32 0xde61a0837893db)))) (q (q (q (w 0x1ec24f7c26d03e1 0x27ce3d389f18fe2 0xb024fac59f0ba1 0x1c2c0fd49f78c36) (w 0x27e62f486548e17 0x7c24fdc26503e1 0xcd20cbc263032e 0x136c4ea49fd84da)) (q (w 0x27fe10f85d093ab 0x52500c57f03e2 0x7ba501c10101f2 0x2302502c57f04da) (w 0x1bf2503c8e91406 0x139a38ec71d0fd6 0x59c0b083f9090a 0xeb44c487c29413))) (q (q (w 0x282e31e866a9313 0x1c38487d10d0d 0xba417c8208941b 0x283e13a829285d3) (w 0xa7a508c7d10eb5 0x130c2234a138502 0x1dac3f58750942b 0x286613a82ac942f)) (q (w 0x286e17582fd0411 0x1a4250ec18b0a29 0x1f7c3ab46918d26 0x10d2349c3ad0d56) (w 0x82234bc6970ed6 0xb0c14f8325043a 0xa142fe43258502 0x28863cc877c943f)))))) (q (q (q (q (q (w 0x62c0ee4a238e56 0x289e1428208944b 0x28a624a80cf0871 0x28ae0c5855b0a29) (w 0x17441f885a9077d 0x173a516c3410baa 0x19aa10dc5d50436 0x114631585e308a2)) (q (w 0x28be2e7821b0b55 0xac2518c6450411 0x1e643aa4a339446 0x1742380c7010eab) (w 0xbcc18a4a358b2a 0xb941044a37866a 0x10d251dc2631473 0x18143154a3d8696))) (q (q (w 0x1fb64d687ec947f 0x1a263448687000d 0x146234fc69f0e49 0x261c50a47258c02) (w 0x173a520c439135b 0x10042e74a438852 0x17541eb85aa948b 0xd2c44e4a478ba2)) (q (w 0xd2c4564a49912a 0x289c15f4a4b916a 0x1a743814a4d8396 0x1cb2527c1e30e07) (w 0x70c104472d8d3a 0x1a7634e872294a3 0x7ea391ca0d03f5 0x177415647098e12)))) (q (q (q (w 0x294e3ad83ac941b 0x1d4252ac2e30411 0x1f243a94a578f52 0x296e248843494b3) (w 0x1a063418681000d 0x18044de818b1269 0x297624a84388d07 0x257438d4a5f906a)) (q (w 0x1bfe3e486fe94c3 0x19b2531ca330899 0x38c2244a65863a 0x28c62c98a3094cf) (w 0xac2534c63d0cd9 0x1f7c3644a6b84ea 0x21f4261888c8d93 0x29be308862a94db))) (q (q (w 0x29ce4de8a718a72 0x173a520c4951481 0x1fc43d385170b2a 0xd2c2ad8a150eea) (w 0x222c49a89530d06 0x19ac485891b11f6 0x18ac2f185ff0c02 0xd841bf83f907e2)) (q (w 0x14ec22f80570682 0x29d60e386110a72 0x462520c0cf1481 0x11bc53a4a7781c6) (w 0x1fc437d4a7588d2 0x29ee03980ac94f3 0x38c0778a0910a5 0x914163866d14c6))))) (q (q (q (q (w 0x6a40e7888b048e 0x22fc13a805706c2 0x28ec19a4a099236 0x1a1c4ac82b50602) (w 0x3441d6875b0fa2 0x10ec41a848b0922 0x1da43958a29086a 0x1dd43be87f10f32)) (q (w 0xfe43358953142a 0x23ec1bf834b07be 0x6a450481c308de 0x15c1a083610c22) (w 0x21b42f184eb0a76 0x24d44a4894711c6 0x22fc53982750c02 0x180c485891b14ea))) (q (q (w 0x1a1e22f8a710bfe 0x2623adc059072d 0x288c2264959848e 0xbb452a4a09856a) (w 0x28ee1378a7a9447 0x22a2060c0c1085d 0xfc4517442f8cf2 0x11bc1bf83b9075e)) (q (w 0x1844315860108be 0x14ec29c80570682 0x24aa343c6870c8e 0xfe41bf4a2f88da) (w 0x11442f1846f0cd6 0x15c51783410c56 0x1a1c29d85390c22 0x14e638181dc88a3)))) (q (q (q (w 0x144a52ac7f10f4d 0x2822538c2970bba 0x1742539c30b01de 0x199a53ac5d507ae) (w 0x17f253dc52f0bb2 0xef42c888dd0182 0x97c51140c18b26 0x127421c45fd866a)) (q (w 0x47c09089be94fb 0x18442b3862a823f 0x285e50b839894ff 0x28e619a82191471) (w 0x25420efc70303bd 0x261c21c4a8189a2 0x25245114a838896 0xbcc1044a8585e2))) (q (q (w 0x136c3374a8785ca 0x2a2e1a285209513 0x2a3602a80570581 0xe5252bca570729) (w 0x261c2264a8f92be 0x113a548c3670872 0x98419a444f8ef6 0xbb451183151527)) (q (w 0x1e643db8532952b 0x10f23bec77d0bba 0x2a1a54bc0cf093a 0x2a1a54cc3350632) (w 0x282254dca9904c2 0xc523bec44d0efa 0x13442274a0985da 0x1fb4328444f81de))))))) (q (q (q (q (q (q (w 0x23da54ec43d0fdb 0x27942884a9f8af6 0x2a8e2bd88ac9543 0x10ea3dac7c90f69) (w 0xcd2552c3851492 0x29e43d84aa78b9a 0x298653082988f63 0xafc11e810103a1)) (q (w 0xb1c4544a79857a 0x261c21a4aa99182 0x19b429b82bc9557 0x13444294537863a) (w 0x2a5a556c91b12a6 0x38c1604a978ede 0x1f243d54aaf8352 0x2ace11e83349563))) (q (q (w 0x2ad61768a23062a 0xc5412f809304a1 0x2ade1768a23156a 0x1e642ee87210531) (w 0x10d43d587711456 0x2a5c24e80cf0f92 0x1f4a3b8c18b0696 0x2ae622487ab92ba)) (q (w 0x2aee30d831d0579 0x186c55ec6771299 0x251416588bb0586 0xcd411e8a23150a) (w 0x2b065598a22957f 0x2afc029896d11ba 0x15742a988f291bb 0x288c23280c092db)))) (q (q (q (w 0xa0415c81051566 0x74410285fc8573 0x11ac015861f00f2 0x1240ea81190586) (w 0xa0414f82b90232 0x1e445d8ac080f3 0x251456040798596 0x288a03cc8dd00f2)) (q (w 0x237612282b9928a 0x288a55fc053039d 0x288a560c2451176 0x2b0418e8a85157a) (w 0x1e412288dd0596 0x22bc1408aba80f3 0x2376484890d0596 0x246a560c3191445))) (q (q (w 0x242a561c2f10cee 0x2a12562c2f10cee 0x2b2618c8ac78cee 0xae656483190571) (w 0xc6415c894d1445 0x1fc43d385148573 0x24dc3ba84ff0696 0x281c1b381a3089a)) (q (w 0xa8446e88fd1282 0x60c07182811576 0x29543ba48dd92da 0xd9c1a5844d0a2a) (w 0x19dc47d4a5589fe 0x38c5628a551593 0x19dc49a4ac58576 0x2b3633b893e9597))))) (q (q (q (q (w 0x68c501867711c9 0x23745668ac51596 0x23760c182bb12da 0x15540d18a551265) (w 0x260c484893d13b6 0xa7c178818311ba 0x38c080811301f2 0x119427582b90576)) (q (w 0x1e41408abb08d6 0xc640608a228573 0xae430f82bd0582 0x116c23280790502) (w 0x17442af89328183 0x194421a85950696 0x1dd43f887e70ed2 0x134424e862f0896))) (q (q (w 0x25444288833129e 0x230215cc9831212 0xb2c45f87e78cee 0x256c18a824d0572) (w 0xb2c45d42b98412 0xbb44ad48dd928a 0x22fa562c7e71407 0xb2c5628acb85e2)) (q (w 0x2b360258542958b 0xae2567c2f1129d 0xbc417782e30666 0xbb418a885101de) (w 0x11942758ac5117a 0x98451142b991ba 0x59a569c33515a3 0x23745694ad58976)))) (q (q (q (w 0x2b4a15cc0c10572 0x28244284ac5958a 0x2b4c180877d01de 0x22f41b385550366) (w 0xae45628983127a 0x30627580c111ba 0xa0455d8ac31239 0x30448c82cb1162)) (q (w 0x1f9a03cc07908b6 0xb2c56740c192b6 0x151a15cc46d1596 0x1f9e30b85030b6a) (w 0xc542a18aa70a8d 0x442504c2ed156a 0x4460058009152a 0x24f44a885c30cd5))) (q (q (w 0x112c1b384bb09a2 0x1dac3f5877712e2 0x288c419849d086a 0x25bc4288a9585de) (w 0x38c499834b11c2 0x116c48c88bd0222 0x13ac4c184651212 0x23862da866a8223)) (q (w 0x1834088829d0231 0x237403c85e10bc6 0x17e414f411188da 0x90c336429d8bca) (w 0x2a9e4ad896f866a 0x2ad62b984210ba9 0x47a348c691000d 0x5ac09d813f00f6)))))) (q (q (q (q (q (w 0xcd412685d29587 0x3bc54a4ac584c2 0x24cc1a58a0910a2 0x28261b3893d06c2) (w 0x12743a989e30869 0xbbc5048833072a 0x24cc2ad89330696 0x17842f185e50c1a)) (q (w 0x1e44c189091232 0x44402c846508b6 0x11b446e84eb117a 0x1d4e03083988223) (w 0x23044f1ca0315a5 0x237408882cb0cee 0xaf2088c2b908da 0x288c15cc3191566))) (q (q (w 0x1e42f089450502 0x299246ec11108da 0x2af4504c5e30bc2 0xa0415c8a230b1e) (w 0x11b446e80790bc2 0xae454248dd8222 0x237414080790bc2 0xcd203cc46d0222)) (q (w 0x19dc4a441119582 0x2a561b3877c91bb 0x742560c3670a69 0x19b415e85bd0b6a) (w 0xc9c1708ad38c36 0xc9e19589e885c3 0x27a630681a3053d 0x56a56bc5ad0cd9)))) (q (q (q (w 0x1b5c21d84350266 0x1de43f887d70ed2 0x1b5e1a5844b0eea 0xcac33682490579) (w 0xb023bcc61b0c7a 0x2b6614082c3048a 0x19062f586410412 0xa7a56dc4ff0a61)) (q (w 0x91c0b34add843a 0xaea56fc3290576 0xc9c1614ae1847a 0x2b9627f853295c7) (w 0x186c5714ae786ce 0xc7430d82c295c7 0x2bae1b3839495d3 0xcd2576ca310cd9))) (q (q (w 0xc645494aef862a 0x2bc617a82e70412 0x2bce03c82cd1146 0xa141708101057d) (w 0x86418e82610412 0x2bd61218a3085c3 0xb8618e82e10669 0x228c0ea86771152)) (q (w 0xb3403c8af3114e 0x2be6235889495ef 0x2bdc30d86771151 0x1e41668af3114e) (w 0xbd4173820895e7 0x2bee33b88a695ef 0x2bcc4a28af1129d 0x2bfe0678a7c95fb))))) (q (q (q (q (w 0x2c060fe820305fd 0x2c0e225898715fd 0x2bf45818a9b1065 0x38c03c88a5128a) (w 0x2bcc07f885109a2 0x2bdc1218a6895fb 0x2c162fb866c9607 0x75457e82e112a1)) (q (w 0x14f2170caf3128a 0x11944844afd8a06 0xcd2170caf305c2 0x4ea570c31915c2) (w 0x16b43338145029a 0x24f42af85030a7a 0x112c223836106ce 0xa1417f414589a2))) (q (q (w 0xcd415f814d8432 0x1b4c0a288510636 0x1fac3eb87770fe6 0x29f4499876b0eda) (w 0x2424067849d0ee2 0x253c31784651306 0x13ac5438af71066 0x22941708ae1128a)) (q (w 0x5320a2caf300f2 0xcd415f8a8715ee 0x2b840a28951063a 0xb845798079128a) (w 0x5361b3893c828b 0x2bda170c95f072d 0x2bfc4a746d384c2 0x9845438af71066)))) (q (q (q (w 0xcd43ba87f10ed2 0x251407182b7089a 0xade30f893d06ce 0x6a43b6c31b0575) (w 0x196c268853510a2 0x1fac3bb87b3088e 0x20cc4a78aff0ed6 0xd9c4a28a8715ee)) (q (w 0x186c4a882b715c2 0x242430f893d0aaa 0x13ac0a284651306 0x5165798079114a) (w 0x2bcc0a2845b1231 0xade39c86d8828b 0x223a0a2c46d0289 0x22f236cc8a50596))) (q (q (w 0x1b643b5c2cd058e 0x1e40a2846d0db3 0x19bc2de8a3080f3 0x284439e41458ce6) (w 0x26823bac355075a 0x22fa3ebc28101fe 0x4424afc85301de 0x17cc290411195a2)) (q (w 0x17ac3394a118caa 0x3bc45b46718ce2 0xd2c49a46739096 0xffc4b04ad191f6) (w 0x2566027895887ff 0xe022e3c58f0b8d 0xd041bf43818682 0xd7e19f835e86ff)))))))) (q (q (q (q (q (q (q (w 0x16aa1c1c3410705 0x17fc34145ab8b1a 0x25863028a128d07 0x1672509c615147d) (w 0x16142cd459d8b0a 0x6ee0be81ba8b37 0x6f20dfc17d037d 0x5fc13f41bd82fa)) (q (w 0xd5e19c835684ff 0xdc21aac33906a9 0xcec1b943718676 0x16ce2c385b286e7) (w 0x14022d8c5870b61 0x5ec0c945018b12 0x6560bd81948327 0x2842573c54d15cd))) (q (q (w 0x9945004a118c0e 0x293630f8a4c9403 0x14da100c2011459 0x2b6419245378c36) (w 0x30645d80c0864b 0x1a291c17b0a45 0x1a14003468d8d1a 0x1e34580068d0b)) (q (w 0x112014c6950051 0x1a8c022468b8d42 0x1a5635c80be808b 0x7ea05fc6bb017d) (w 0x1c1c0fd46a18e0a 0x856387821483f7 0x9fa11dc7110475 0x1c6413f46a38e2e)))) (q (q (q (w 0xb6639782d884ff 0xeb235cc7570759 0x1d741d646bb8eb2 0x1c1e3af83ac8e0b) (w 0x11fa1d6c7610759 0x1e84280447f8f02 0x1c463d285008e1f 0x140238bc79f0a01)) (q (w 0x1e7428047198f46 0x1cbe3e685de8a03 0x18ea2efc7cf0bbd 0x1f8c31d47578fca) (w 0xb663f882d88c77 0x1cba23fc7f108fd 0x1f24345472f8fd6 0x1a563cc86948d17))) (q (q (w 0x1ada36ac7390da9 0x1ce402246b78e72 0x2fe39c80be808b 0x8ea10ac7390429) (w 0x1f7c377423b8e72 0x1ce63ef87448ddf 0x1a823a2c7df0f81 0x1f7c35c46a18fbe)) (q (w 0x14063ef85008d73 0x1a12372c7e10dc9 0x1f840fd46858fc2 0x1aee3f086ba83f7) (w 0x1aa238bc7e10e2d 0x1f4435f46a98fa2 0x1b9e3e886e68d7f 0x1cf2379c7d10de5))))) (q (q (q (q (w 0x1f443a4473d8fa2 0x1c3e3e8870e8e93 0x1cfa374c7c50dd1 0x1f14357473f8f8a) (w 0x1d2e3e2874a8d5f 0x1c12003c7c5000d 0x1e3c36747058f8a 0x1d063c787408d9f)) (q (w 0x1c1a346c78f0d19 0x1cdc39a47078f1e 0x1ad639b86b48e6b 0x1b42376c7370dd9) (w 0x1cdc37c46d18e6e 0x1b8639b86e08df3 0x521dbc3b70029 0xcdc00a433f867e))) (q (q (w 0xd061a08014866f 0x521a1c3430029 0xeec00a43b18762 0x1cde43b80148777) (w 0x523acc8d50029 0x232400a475d918a 0x1d8647280148ebf 0x523c0c8e90029)) (q (w 0x236400a478f919a 0x1e7646880148f33 0x523cfc8930029 0x4c1df4015900e) (w 0x3600683be8027 0x1c42008c011077d 0x60438c43bf8302 0x14060c085008e23)))) (q (q (q (w 0x1c3a38bc1810e2d 0x293415d470f8302 0x1e861998b028e33 0x29c23d1c54d14a9) (w 0x275c14947a58316 0x156447847c18316 0x9dc39147c58aba 0xa6c14a818904f2)) (q (w 0x27643d487c08f93 0x4400989da8f83 0x276a3e6c945001a 0x150a3e7c10101f2) (w 0xaba3e8c1c70c3e 0x85c0d347df8e5a 0xb244b447e183da 0xc9c4e847e38616))) (q (q (w 0x2b4c08089d08fcb 0x26fa3f5c5e30bd2 0x14542c2820f0796 0xd9c44f47f18a26) (w 0x16d42e84807912a 0x132c38348778ad6 0xd2c47e4893899e 0x155c49b48c5926e)) (q (w 0x155c45648c991fa 0x155c47548cd916a 0x155c44e48d19206 0x155c47d48d5912a) (w 0x3e43cf48d9926a 0x70c51848e58202 0x21dc336853f0b46 0x15d428186170b6a)))))) (q (q (q (q (q (w 0x274610c8af491d3 0x1e844ebc3210669 0xc6419a47a195ee 0x11061a28440945b) (w 0x2a611f824b0151 0x10ea526c67912a1 0x6d43914a559346 0x18f43374723835e)) (q (w 0x99c12f820894e3 0x2e605c812284cf 0x19aa569c1b315b5 0x204256cc5ad0976) (w 0xaba133c94504ce 0xc8c41e4af384fa 0xc7442a4af59182 0x1f3257acaf50636))) (q (q (w 0x14243e54b0389ba 0x60c02c81e4960f 0x2c2e0d985329613 0x1e02586c1b10561) (w 0x2c3e4a6800d0022 0x1672588c3390869 0xf1c589c6b90f76 0x2c4a1e3c585041e)) (q (w 0x1a843894b138b0a 0x9428b471384b2 0x2c5e107859c962b 0x282a58cc32d14e1) (w 0x16242894b1b8b6a 0xc741768144963b 0x2c862ee8532963f 0x2c8e11482270565)))) (q (q (q (w 0x1a5a592c2290559 0x104299469786a2 0x8b41138ada964f 0x144c55887d89653) (w 0x14ba595c4ff0c4e 0xbbc41a4b2d87da 0x2c9a598c2f1165f 0x138c4294b27807e)) (q (w 0xc041564b3392a6 0x2cde1698310966b 0x144259cc5b50ba9 0x63458a4b3b89fe) (w 0xf241e78516962b 0x2c5c38687be967b 0xbc44a34b3f8b0a 0x2d0e1e785109683))) (q (q (w 0x238a5a2c5b50ce1 0xddc29e4b4785e2 0x144a5a4c5b50ad2 0x165432a4b4b89fa) (w 0x2d3e2cc8516969b 0x78258ec5851639 0x443ac4b518046 0x1f6a3acc00d0026)) (q (w 0xb440934b538eaa 0x26625aac15902be 0x2d5e4a988531666 0x2d662c285890a21) (w 0xb123ecc7b50fb1 0x72c29f4b5b8352 0x186c58f4b5d8b72 0x34008878e963f))))) (q (q (q (q (w 0x19ba5afc9170026 0x2d8631e82f9064e 0x782215c42b08ad 0x256c0a24b638352) (w 0x144c2ec865096cb 0x1ea4107820d16cf 0x256c5764b698fd2 0x14ca576c26904c2)) (q (w 0x13fc2a78ad307d2 0x16d453a4b6b8366 0x2db62da8aed0ad2 0x14fa5b7c40109ed) (w 0x159c2da866b0be6 0x19ac2f9853c96e3 0x159c5b885b50d0e 0x1a7e34f86fa96e3))) (q (q (w 0x2c3e4a68013161d 0x288a5b9c10d1341 0x17f655b85fd049a 0x2ade13482610411) (w 0x25325b1cb630581 0x2dd62c785930cd6 0x150c29e8249039d 0x1694259896a96ef)) (q (w 0x16f4197866c96f3 0x2cb61b28b2c96f7 0x2df61a485970a21 0x10d25bfcb11118d) (w 0x7aa5c0c7ad13d6 0xf842974b8383a6 0x1f0c2d943e587ca 0xce41c888c28f87)))) (q (q (q (w 0x70415e4b858676 0x2d2630c8b48970f 0x14f4228c4510a7d 0xdfa5c4c60f0cae) (w 0x115602a83f908aa 0x2e2e00386c501e5 0xcd24ccc60f1331 0x167c32a4b8d84a6)) (q (w 0x2e4630d87a0971f 0x22225c9c88715e1 0x21c45cac2c908da 0x2e4c43982f1172f) (w 0x2a762ec8a9c9727 0x1eb45ccc9eb0879 0x28e25cdca9d0a22 0x256a51cc31d15c2))) (q (q (w 0x174419a8b9d8b46 0x185c2da8aec973f 0x29e45ca88729743 0xc5c511887105ba) (w 0x221c5d08261156e 0x22241648872862f 0x21c418b860f0c36 0xc5e44382611446)) (q (w 0xc845118b9710e5 0x221c18b8335063a 0x2e5633b888a862f 0x223423686771111) (w 0xc5e5c9888b062e 0x2b325c9c45b10f9 0x16842eb4acd8092 0x2e7e2da8b9e972f))))))) (q (q (q (q (q (q (w 0x2e8e0c1869d0531 0x2bda5d2c67d1115 0x2ea65348ba78b7a 0x294a5d5c67b1111) (w 0x2a9c5434bad86c6 0x19e44464aa785e6 0x19f4178888a975f 0x2ece077844a9763)) (q (w 0x2ed643c85511105 0xd9c4aa8ad90a5d 0xa7614e851e95b3 0x2ede340873b06a9) (w 0x222418b8bb110fd 0x187c0e84bb988de 0x268c5144247848e 0x22345c8888a9777))) (q (q (w 0x2ef6443867b0cfa 0x2ee443882c910e6 0xc5c43f846f1112 0x2efe30d8a709773) (w 0x272a5decbbd1111 0x2d9441c8bc184d2 0x221c25d8a6d098a 0x2aac4aa4bc390fa)) (q (w 0x22044418aab8696 0x222c2b885670926 0xc743f58ba90c56 0x1fae5d78615110e) (w 0x2f0c3f58af11115 0x1854234887d10f6 0x21e45de888708be 0x1fae18b887f1772)))) (q (q (q (w 0x22241648bb110e1 0x21cc18b887f08be 0x288c4384bb18fd6 0x22244e582c904c2) (w 0x2f0c262860f1072 0x21fc4438bb110fa 0x2ec63f58873062e 0x6862d181a10a35)) (q (w 0x2234536845f1755 0x29b618b887f1762 0xfcc00580870155 0x1214273812f075e) (w 0xc54049816702c2 0x19e443f400b84be 0x24e178888b062e 0x256c4438ab70669))) (q (q (w 0xbb41718093111a 0x3bc5414093910e 0x206c41c80cf0157 0x58613482f31396) (w 0x206c4aa89871451 0x2adc5d082e51106 0x124c0b0895b066a 0x1e844454161910e)) (q (w 0x586443860f02c2 0x2004203817109ed 0x3bc3ca88390016 0x28a454189a301c6) (w 0xbdc40d8495019e 0x222c17a8af705ce 0x21ec0b0888d0cf2 0x222422f846910fa))))) (q (q (q (q (w 0x221c04988710592 0x2ee443c831710fe 0x2e53687eb10e6 0x21f2049c0cf1505) (w 0x1a1c29f416188be 0x140c28d42e58a7a 0x139e2b8862a890b 0x1122343c4010ba5)) (q (w 0x2c1455d47a186ce 0x7423f5c1cb0b86 0x140c172480180a6 0x18aa536c6110ac2) (w 0x2c4a582c6110ac2 0x266c2974bab8422 0x25ec2734bb18892 0x2a1a4bdc6010b3e))) (q (q (w 0x28dc19186710486 0x2ef61a589e69773 0x113208dc11b0275 0x1d3c1cb4bc392ba) (w 0x2f1e21085d6978b 0x10fa5e4caa10875 0x11d421c4bcb8696 0x5f40bf82ac979b)) (q (w 0x2f4634d87d2979f 0x21d25e9c4931621 0x159c2be88d71616 0x1ed419e833b0a92) (w 0x2f5e4ee829497ab 0x19c25ecc0cf1452 0x239c1908bdb8b7a 0x93c0b34bdd8cf6)))) (q (q (q (w 0x1a7414a424f8ce2 0x2f865eb843a97bf 0x13ea5f1c2f71041 0xcec4b84be5884e) (w 0x17041ba853c97cf 0x2540b343758c2e 0x238630b88e0812b 0x16ec5f4c4d90ce1)) (q (w 0x4c006833697d7 0x2fb60678294866f 0x238a5f7c0c50529 0x2fce4678bf18cfa) (w 0x6925fac67711cd 0x14bc46b4bf7843e 0xc8c33885ad0b6a 0x1574473883f0976))) (q (q (w 0x230c50a8be7088e 0x116423388cf1196 0x257419e833b08ca 0x13ea5fcc7d313e2) (w 0x232c23884470976 0x1f4c4ae86230676 0x12545f188e297f7 0x116c5f1c8cf17a6)) (q (w 0xe442008bfb17fb 0xce419d83850aba 0x2dfc46387db0eaa 0x2fee3ea89a317f2) (w 0x2fec461846b17c5 0x268c5fc88c716fe 0x12ec5dc4be38faa 0x111c4738821107e)))))) (q (q (q (q (q (w 0x232c50a849517ce 0xcec235845d119e 0x2fe63e9895d11b6 0xe4c5fdc40109f5) (w 0x38c25d811900b2 0x232c238844d088e 0x257431183390676 0x230c3ed87550fa6)) (q (w 0x10ec0628bf917fa 0x268c19c88c716fe 0x9b44e54bf98faa 0x2f9c473883f17fb) (w 0x116446788cb142a 0x2f8c43a8bf908ca 0x2f8e3e9895d0676 0x2c2a5f3c5c10a8d))) (q (q (w 0x2d1a5fcc33d0676 0x280c19a4b478cfa 0x3006473826d17ff 0x19c2601c4db0ce1) (w 0x1dfa272c5bb09ca 0x26b446547df8fbe 0xce419d845f086a 0x301634e87ae935b)) (q (w 0x301e3e5871b0529 0x2fe2604c46d119d 0x117c46f4bf98aaa 0x2dee5bd82089817) (w 0x234c606c60109cd 0xcd2607c60f0a9a 0x11b446f4c118602 0x2dc63088b709827)))) (q (q (q (w 0x238c223898717a5 0xcec30185ff118e 0x2e262da8b88982b 0x13b421a4c178bca) (w 0x1d544f584470722 0x156c3d387ad12ba 0xcf419c833b1456 0x306e60b862a9833)) (q (w 0x2dfa60ec6110ace 0x9bc2ea4b7f8912 0x100420385ad100a 0xce419d83910a5e) (w 0x19c0f74805867a 0x9d41648bd8983f 0xbc417b88911042 0x9b460f4bf197e2))) (q (q (w 0x308e2ae86269843 0x2e3a5bfc9a316fd 0xbc44484c258c0e 0x30a613a872e984f) (w 0x13ea615c2750529 0x2dfc5f14c2d89b6 0xb246134b7f8faa 0xcd41268af697c7)) (q (w 0x21d42cf826d0ba2 0x15242ab855d11a6 0x230c46d8be30c4e 0x2f8e2328b7f08d6) (w 0x9b45fa88db173d 0x1544469887511ae 0x2e7e2a485570aba 0xc5c33b8c011121))))) (q (q (q (q (w 0x2e7c31382cb0592 0x236c5bf8be311c6 0x22ac232846b1186 0xb2c2ac8626862f) (w 0xcde008833696ff 0x7a45cfc2450669 0x236c19b4be384ba 0x13543218486866f)) (q (w 0xfcc1fa8670890f 0x18741bb854497eb 0x230c5fc88d686ef 0x1f2a600c57b0ace) (w 0xc5c6094c278c5e 0x224460c88d2862f 0xc5c46786050c02 0x117c465846f1186))) (q (q (w 0x304e3158469118e 0x28f43aa84ed1709 0x1dbc3bd87b712aa 0x2f5460088d711a6) (w 0x304c2a485670ae2 0x11bc4618317119e 0x117c4658469118e 0x303c40244ed9156)) (q (w 0x305c4f88a5911ae 0x2f4c47387690ede 0x17fc60a88e30986 0x13b443a857d0c56) (w 0x11a4463846f1186 0xc5c467845f1196 0x25ec24489ac89db 0x21d4402854d11a6)))) (q (q (q (w 0x1ed45e98bf911c6 0x1ddc3bd89a314b2 0x18a447388d7142a 0x231c276860f0c22) (w 0xcec22f84691196 0x230c18b88cf1156 0x10442ea44ed88de 0x20162df85d08f6f)) (q (w 0x174a2c0c1d50b01 0x9841908b8597ea 0x16ec46d865315ee 0x238c25384b3066e) (w 0x233c33d867d11ce 0xcde27688df062e 0xc5c4678bf11155 0xcdc46384ed11be))) (q (q (w 0x2be13880ae866f 0x13b446f831717e5 0xce42a5851097ab 0x167c4694bf1867a) (w 0x235c2ca87a917e2 0x111c30b896b0eee 0x2f6425d866d118e 0x20845ee83210b7a)) (q (w 0x9d416482f715ee 0x239c5a3863d1122 0x233c46d833b0cf6 0x22ac27688df062e) (w 0x25ba19bcbd5066e 0xbd44ad863d0c32 0x236c33d88e715ee 0x13b446f8317119e))))))))) (q (q (q (q (q (q (q (q (w 0xc5e19b88cb17aa 0x2adc136828514f1 0x186c18e83351742 0x2bc4471867711ce) (w 0x239a19bc31711b6 0x1f5431344ed863a 0x22ae30a8c0c9043 0x2e3a5a3c0c50231)) (q (w 0x19ba5c7c6070c7a 0x268619689a10bee 0x180418b861509cd 0x2812273c33711be) (w 0x267c41f4bd580ee 0x239c26280e30352 0x14442448b4c907f 0x17fc31e8b11169b))) (q (q (w 0x11a44638bd311c6 0x1e9c3b4833d0672 0x2f76147872e97b3 0x17fc32a88910c5a) (w 0x238c2ca818312c2 0x144428a8489018a 0x231c588843b17a6 0xc5c19e833908d2)) (q (w 0x2f644738a150eee 0x258619d87690f4e 0x111c226883f0a65 0x25844ae89f1142a) (w 0x20fe18b833d0676 0x20fc2a6846f1185 0x230e2ff862a907f 0x124c4d68c1b11cd)))) (q (q (q (w 0x11a446388c311c6 0x185441f88d70ace 0x234c18b833711be 0xc7415d44e789ce) (w 0xc5c33d84ec907f 0x238c5d488e689db 0x236c276867d0cf6 0x139c46583170c42)) (q (w 0x302427388cb1816 0x139c19b88de89cf 0x139e255896a866f 0x230a276c1c70581) (w 0x180431548d38ace 0xa04306829e91af 0x67406b829e92c3 0x1ea4410496b8c1a))) (q (q (w 0x135c33549ad859a 0x167c36985d09623 0x34009875e8da7 0x26da5e9c9070022) (w 0x9740f749b784b6 0x187c15e4bd98386 0x2fce30b853c97e3 0x2b9c1b381d90729)) (q (w 0xf3c23a83ac97f3 0x287e30f8a1e9803 0x30262da86170a89 0x302e1828309137d) (w 0x6ea607c0350349 0x6ee29785330466 0x1a42609c5030fa1 0x4260ac0c901a2))))) (q (q (q (q (w 0x822207c40f082e 0x3fc04b441785b6 0x1364ac82bb009a 0x1d608c807508e1) (w 0x9d413c80271715 0x25e21982950536 0x64a5c5c5651825 0x1a3437380f1161a)) (q (w 0xae20c9c70b0e12 0x186c5438aa70bee 0xac4021844c954f 0x1f743e9872d12ba) (w 0xf841b94c1381e2 0x1cac510844a982f 0x306e4b480ef1833 0xd9c573899b0891))) (q (q (w 0x27a606e89e8985f 0x14ca5c3c319170d 0x30c60c0817d06ce 0xd2c619c46910bd) (w 0x6040bd87a90a2a 0x30de1a58514986b 0x218a61cc18102f6 0x21a45784c3b8cfa)) (q (w 0x19c261fc86d187b 0x117c4304c418976 0x16d430b8a689887 0x31062d68c4094d3) (w 0xd7a622c57d0c55 0x19e44374c4787ba 0x6040bf872e9893 0x30c461a87b29897)))) (q (q (q (w 0x159c2b8886710ca 0x21742a4845f10c2 0x1ddc2234c318af6 0x18bc26183671896) (w 0x183c308886f10ce 0x1814178886d0c56 0x218c237885d1862 0x30c622f886108da)) (q (w 0x19ba61ac4930871 0x16d45234c4b8c2e 0x19dc4f1886e989b 0x21ac178886d10d2) (w 0x26242d94c319862 0x313e18e89fc9313 0x314642b867710de 0x14fc629c3fb06fd))) (q (q (w 0x21ac2328c3a98ab 0x1f4261dc85f08d2 0x2e7443b4c5798aa 0x16ec3db4b9d91d2) (w 0x21945d08b9c8f6f 0x15742ab886710ae 0x21ba5cec8690aa2 0x2b9c31788671712)) (q (w 0x28f43b489f10f96 0x1804237886510ba 0x5fc0be862b0bca 0x316661d84930302) (w 0x312662c860f1891 0x3126624846d10c5 0x219c57389f31871 0x15c42b3885d10ca)))))) (q (q (q (q (q (w 0x5f62a4817d0af6 0x218a2bdcc3b1892 0x15ec435867d08d6 0x19dc5ce886e93e7) (w 0x1a741494b9d90ba 0x316631387dd1893 0x21ac16489f3173a 0x21640bd817f0af6)) (q (w 0xb2431349f39862 0x5ec0bf8292973b 0x206262dcc3110b2 0x18bc57f886f154e) (w 0x1c6c39087cb13d6 0x604434817f18b6 0x27cc42d8c3110b2 0xb346284c3b9876))) (q (q (w 0x216c61888591876 0x15ec43549f393e6 0x3094432457b93e6 0x20624f9c62d10da) (w 0x5fc62c4c3b85ee 0x30c442c8c5182f6 0xb2461e885a98b3 0x31766188859187b)) (q (w 0x30c442c8a291875 0x155c235885c98bf 0x33c21c848913e6 0x317c43182f71032) (w 0x31644368c3110b2 0x1f2c2bd886d18ba 0x11c20c0c18102fe 0x21aa4f9c11900ee)))) (q (q (q (w 0x317414941818302 0x5ec0bf81810e36 0x30c442c857b10da 0x317462d418190d6) (w 0x6043b98c598d3a 0x6062bd886d10d6 0x290461d417d82fa 0x11bc431885d06ce)) (q (w 0x1844437886708da 0x21640be862b0c1e 0x21b40c085ff1862 0x606619817d8af6) (w 0x60443589d91041 0x30c442c817b0526 0x2e9c369482182fe 0x1b4e434867b10de))) (q (q (w 0x119443188210a92 0x15ec436817d10be 0x3122410c18110d6 0x30c442c817b02fe) (w 0x219c534886e90d3 0x1f74313854b0cf6 0x218c410886510d2 0x217c2bd886d08ca)) (q (w 0xc040c0886b02fa 0x2764149417d979e 0x5ec0bf817d0e4e 0x30fa0bdcc3110b2) (w 0x5ee0bd885b0af6 0x5ea0bec6350e5d 0x21b40c0886b187a 0x5ee61888590af6))))) (q (q (q (q (w 0x2e220bfc9dd0871 0x5ec62141818ace 0x21ac2ab8c388af7 0xfd42e348218af6) (w 0x1eba1fac5d10bae 0x1b4c432882118b2 0x116c431857b10d6 0x117442e845910be)) (q (w 0xd7a369c17b10c2 0x106c2eb4035806a 0x3144435485b8b4a 0x152461888590af6) (w 0x27ac51448678da6 0xa5c437c72110d3 0x27945e549dd819e 0x33c24a88651042))) (q (q (w 0xbdc42b88190aea 0x217c42e8867059a 0x2164431845908ba 0x21ac0bd88611862) (w 0x218422d86d30af6 0x218a369c86d02f6 0x15ec435867d08b6 0x5ee0bd88610da6)) (q (w 0x1c3a2bdc33d0e21 0xcf41df46d3867a 0x140619e8500877f 0x2b9219ec33d0e2d) (w 0x1844172470f8a96 0x1c46307866e85cb 0x300238bc56b17b1 0x152c59548198b0a)))) (q (q (q (w 0x215e30d8b609043 0x1faa42cc61716d9 0x17b42a247eb8c3e 0x183c60645418a82) (w 0xa0e141896a8a8b 0x216242ec54f15a5 0x126434b4859876a 0x1fae19587ea8d2f)) (q (w 0x217e2a985591259 0x218624584910759 0x2ed2431c4ff1439 0x26b4431486592da) (w 0x2f7421d48678a96 0x178c2f08ad890d7 0x1f52436c7b30eee 0x9d4624496b94aa))) (q (q (w 0x8dc34f81dc935b 0x21740d9854f1652 0x2c9c059868c8d3f 0xa5c28a82b1004a) (w 0x1bec4ec87a90d36 0xa8418b82750dfa 0x6cc2a7818b09fe 0x18c42ef46fb82f6)) (q (w 0x144c3f883cb162e 0x7744d687af0a2a 0x1c2c35087bb0df6 0x153c5b582a1062e) (w 0x9d434f84ff0366 0x5ec42e85870316 0x1bee31c85de8d3f 0xf2c58986330bbd))))))) (q (q (q (q (q (q (w 0x144c107869f0df6 0xc5c4d687af0a2a 0x153c0ee8b6b0542 0x22a2289c4ff0366) (w 0x177e307883705de 0x10d234fc191052d 0x1ebe1a586fb942e 0x18aa4f2c17b176d)) (q (w 0x15f44614a178c2a 0x2b4e5fc8514943b 0x1dbc4f88a591562 0x2b9627f8a3d0ed2) (w 0xd2589c95d0895 0x25ec28c851b07b6 0x15f450b4b2b8b3e 0xa5c602851496c3))) (q (q (w 0x2c6630d8b1896db 0x8b41148a0d0a61 0x13fc1b3852e941b 0x247c33d89369713) (w 0x2ed631e8c4a974f 0x214a3acc9310eb1 0x229c45f89530fae 0x19c0e281ec8faf)) (q (w 0x2f3e33e8952976f 0x1aec5ecc78b09a5 0x2fe61b3844c97bb 0x10b630c842d08ad) (w 0xeb4600c48d0869 0x5ec34889e5180b 0x3a413e82b09863 0x1a0435e80d29867)))) (q (q (q (w 0xf8c1cb4c3982f6 0x65261dc363088e 0x95c2064c3d841a 0x2dfc58987d2987f) (w 0x112c3d586269887 0x312633c891c8f57 0x131448e4c4b9236 0x130c42a4c51898e)) (q (w 0x2932628cc51108a 0xbc44a2894f13c6 0x316e33d895298b3 0x19f462ec94913c6) (w 0x3166178846918b2 0x253a62fc67d18b5 0x19dc4954c61949a 0x249c19a895b18c7))) (q (q (w 0xbc449482ed08d2 0x316449282e3136e 0x319633b892898b3 0x1ffe3ff8171102d) (w 0x1ffc0b6816f0ff9 0x3400980148ffb 0x30e200ac80f0022 0x115a3ffc0e901e2)) (q (w 0x13ea407c61909ae 0x2a22633c41b095e 0x88420b4a898646 0x5940b181410496) (w 0x58e3a683728283 0x5ec26484cd137d 0x47e0bd811e882f 0x1f22561c17b1585))))) (q (q (q (q (w 0x5ec39147c982f6 0x1fc60bd87f08e47 0x1a340c17b0d01 0x5ec342400782f6) (w 0x1a460bd86908d0b 0x1a32344c17b0d11 0x5ec385468d82f6 0x1c360bd870c8e17)) (q (w 0x1a82384c17b0e11 0x5ec0fd46a182f6 0x26fe0bd89be83f7 0x2cfa389c17b0e25) (w 0x5ec6054b3f82f6 0x25e0bd80969817 0x64a60ac17b1829 0x10042eb417b82f6))) (q (q (w 0x11a422c89188327 0x19c0e281ee98d3 0x31b622f88fe98d7 0x572637c6f70379) (w 0x3b42254c71811a 0x188c6348c6c98e7 0x71c2b2853e98db 0x101c40945658a06)) (q (w 0x30541d64c7591f6 0x1a043524c778876 0x18ac30788c08d4b 0x17fc5b04c79942e) (w 0x2ef627f8bbc98f7 0x31f630786111281 0x4c00680110f39 0x10642e74c7f924a)))) (q (q (q (w 0x1a441d64c818b4a 0x100c1b183909907 0xa642858a9c990b 0x1da434e87cb153b) (w 0x2a7221ec43d0ee6 0xb346114a9d8bba 0x10842cf85d69847 0x7bc01581e8990f)) (q (w 0x27e62fb89f88057 0x1442644ca510a81 0x41415f4a5794ae 0x32362fd85ef1917) (w 0x323e2668363088d 0xd9c1b48c15077d 0x26d634289b49923 0x294a649c0b31871))) (q (q (w 0x289a64ac4c1097a 0x289e15d87e50382 0x320a64bc3270ce9 0x3340638c99868e) (w 0xda41b18a7d086a 0x13b630f84ec9937 0x32763088567147d 0x16442c7856705c9)) (q (w 0x32862368924993f 0x71c2a34c9f993e 0x329613688869947 0x1f54653c9a30871) (w 0x163c21085ce9953 0xd428d4cab8b1a 0x16442c683b50a32 0xe6438081e4806b)))))) (q (q (q (q (q (w 0x32b62ae8ca48e03 0xdfa2b2c61f0ac9 0x157c29f4caf8096 0x32ce0c581e49963) (w 0x32d6529874906e5 0x2dfc16585390fb9 0x241c3d188f68a73 0x221a65bc46908de)) (q (w 0x24943138cb980f2 0x268c33e87d504da 0x36c483883114fa 0x213a06fc0c501be) (w 0x257419184bb1766 0x19dc3b4894d16ea 0x6cc50c4cbb94fa 0x163c1388a42997b))) (q (q (w 0x290e2c683b9076a 0xd2652c5531949 0x173c1ce8a4308c6 0x163c30085710e4a) (w 0x1c0201ac5910b1a 0x23dc521806100f2 0xee4138801504a6 0x14641a283b5077a)) (q (w 0x10042c8851b0306 0xe742c7858d0b9e 0x16342c785190b9e 0x2a2a231c8870b22) (w 0x1d540f283990306 0x308c3ee87db0e06 0x1c062c8858d059a 0x290e102867d1509)))) (q (q (q (w 0x101c3808a8b9146 0xed463f894500c2 0x2d7a380c3bd0772 0xaec1ca8367020a) (w 0x6cc29088bb068a 0x7940f181830352 0x1f743ed87030eaa 0xef41dc83b50c4e)) (q (w 0x1e403085910b1a 0x118c2b988f70e02 0x54443833304a6 0xed41de83b904e2) (w 0x118e01a8945194a 0x2af2380cc0f0a35 0x25242c785930cda 0x251423185e10c0e))) (q (q (w 0xd64988333006a 0x2a12231c60f0cd9 0x62c451829f01be 0x81412985390306) (w 0x17c430d88bb0366 0x221c2a7866d0bc2 0x163c1998463128a 0x78a06fc0350b26)) (q (w 0x2532231c2cb0366 0x329606f8abd8cf6 0x2d7c652845b1249 0x32961da83b9077a) (w 0x62c37e89d9141d 0xaf440082be997f 0x330e08282ba9983 0xee41de845f16bd))))) (q (q (q (q (w 0x32966528945076a 0x31fa662c2051509 0xed4662846d0cf2 0x37c4a683bd0772) (w 0x2b1e1028ac6998f 0x331c4a280df129a 0xb0c40082bc998f 0x134422548018502)) (q (w 0xaec07180ff109e 0x1c0c4ae81dd0352 0x94c31387dd0fa6 0x37c4a6854f0666) (w 0xb3401a818b194a 0x37e66388a3110e 0x32de0c580e3196d 0x543dc806103bd))) (q (q (w 0x94c54f827115ce 0x153c1de83b9076a 0x18ac6528887006a 0x17a465b82bb0352) (w 0x37c4a286151982 0x32942928333040a 0x221c66388a30316 0x32fc0ee40df806a)) (q (w 0x37c45d81b3058e 0x94c66388a30316 0x9b444380350a9e 0x37e30b866c806b) (w 0x77e0d483610a81 0x299a0b1c69102c5 0x187c2a382c506c2 0x11b41728c7e8f73)))) (q (q (q (w 0x24941368cb894cf 0x37c313894d0cf6 0x24ec199858f0b26 0x164c4bb4a9f806a) (w 0x32ac49249778b1a 0x32b44a688f70cf6 0x164c54f80df0a92 0xd449d83330b1e)) (q (w 0x25142b38a66953f 0xee41da858f153e 0xd449d8591077a 0x1d640308cb294cf) (w 0x15242b4855f11ee 0x2a7e1de83b9076a 0x1840f181df072d 0x32ac20088f7195a))) (q (q (w 0x33144518a9f0b9e 0x9b400a888700f2 0x19dc33d892504e2 0x37c4a68c9f128a) (w 0xed42c7859304a6 0xccc2c683bd0772 0x1f7438180351276 0x5653387db0eaa)) (q (w 0xd628d8c0f0a31 0x112a0efc0d90231 0x1e4005433381d2 0x123c24d8a5294cf) (w 0x195254fc6891872 0x32962c685930c12 0x16442c7861f1945 0x1c3c22282b28b23)))))))) (q (q (q (q (q (q (q (w 0x164c30c8b109947 0x25dc4a44b118b1e 0xdc4348874c9293 0x218e1a5886286e3) (w 0x1924bbc18903c9 0x3c422646a58d4a 0x124c4a44cab86de 0x3bc34c49498912)) (q (w 0x32ce4ae8954995b 0x11ac48b836711ed 0x15545724cb788b6 0x28943d88ada95cb) (w 0x163c00a85d08f63 0x60c0f84cb98b1a 0x33260c1829a998f 0x27c456c8a151299))) (q (q (w 0x252451e876912ba 0x245c48388f706ce 0x164c22f846908de 0x24ec27f8cb90a92) (w 0x32e43148ca1193e 0x18a42b889308c53 0x62c14946299972 0x2b6602883809293)) (q (w 0x163c2c9861b14c9 0x327e5a9839694cb 0xe6428a8059198d 0x331e13b82929943) (w 0x1452600c34b1801 0x1c3a665c18d06a6 0xeb2666c1b506de 0xc043384ccf899a)))) (q (q (q (w 0x12ae2558ca499a3 0x19b2652c05506fd 0x334e2c785930c32 0x19b45ba832d09d1) (w 0xef41dc858f0b26 0xe425bac94d0c36 0x164449d43498692 0x49616881248b23)) (q (w 0x251266ac31b0669 0xeb2563c629158e 0x123c333869107d2 0x111c2ed80270792) (w 0x1fbc14a829b0872 0x39c34e89a312ba 0x1f543e98a5501da 0x134431387ab0fba))) (q (q (w 0x18a44a288db0b06 0x116c48b4a55819e 0x20c44278a5519af 0xcd417b83010636) (w 0x241c56388a3002a 0x2f7c3ee4a558956 0x9d43148945173a 0x336e3ea8b9c99b3)) (q (w 0xbdc41880cf19b1 0x12ac4838a551176 0x249446e8ac71146 0x1952255c629128a) (w 0x24c421c86070912 0x264c3bb834b1346 0x29562c68593088e 0x16461b08cb70b21))))) (q (q (q (q (w 0x213c06784d114a9 0x5417b8cd51062 0x1194483846b11ee 0x251445188dd0b22) (w 0x228c16488bb0c52 0x299c5638629128a 0x12ae49284ab19ae 0x268c4ae8c9b0899)) (q (w 0x1eac3ea87d30996 0x251446d85830c4e 0x24ea2c1c49d0c52 0x251465d8a910c2e) (w 0x174a2c8c49d0c52 0x542c6858f09f2 0x60c3d189b089f3 0x17c430b829f1276))) (q (q (w 0x31427c866b0bc2 0x241c2c18a670b22 0x164c235846511ee 0x331410382050b1e) (w 0x272c42780ef066a 0xbbc4188a651176 0x100437d4205802a 0x25341028924840f)) (q (w 0x25a442742058956 0x251416483010646 0x1f4c5ce44f98c52 0x22ec19a84f90d36) (w 0x5410288a314ca 0x12ac4a68629128a 0x8145888916840b 0x81649284ab129a)))) (q (q (q (w 0x814255c5491971 0x160e2ec8530840b 0x25122c8c061072d 0x164e1028629157a) (w 0x2dd20efc06d03bd 0x195c102844309d6 0x2a2c10246fb8b26 0x1a22418c629128a)) (q (w 0x13a4338484f81e2 0xef41dc858f1396 0x13e410284eb002a 0x1f7439685930886) (w 0x20c437d88bb173a 0x14c21dec629128a 0x2d6a27cc22f046e 0x1c0c14981dd04e6))) (q (q (w 0x75c14945938d3a 0xb41af46fb9432 0x19ec532894c9063 0x236e1028629128a) (w 0x251433d8cd31299 0x245c18082050c52 0x157c49843bd877a 0x18a4521894491bb)) (q (w 0x62c46e48f7840a 0x1a7465e82931276 0x18a44a282cd0e5a 0x1f745ce48dd84ea) (w 0x236c45d85d111ba 0xef400a858d0b1e 0x18a44a288f71146 0x60c0f34887910e)))))) (q (q (q (q (q (w 0x1a7450c82930352 0x1cc5ce87dd0e5a 0xb2413a857f0852 0x236c45d85d30ba2) (w 0xef447b88a3110e 0x16341dc83b50b1e 0x13ac3148945002a 0x62c4d64015840a)) (q (w 0xed60688688840b 0x78a00ac4ab0029 0xee61b9803b0086 0x1eac22380411925) (w 0xcdc31387d312ba 0x640c681e4877b 0x10a626d8b18831b 0x10d2255c3e70899))) (q (q (w 0x11d421a458d93ca 0x163e3a183ad06aa 0x10d223fc2d508fd 0x1f2a314c3511686) (w 0x221e2c581f90d46 0x2b6c38783e90b65 0x1f1c58b882103ae 0x3012451cb290f7e)) (q (w 0x1f2a45dc74306aa 0x1e1c24f48db88ee 0x185c50548dd8e0a 0x187c58d48f78b6a) (w 0x245e1d3849e920f 0x221a492c4db17c9 0x1e3426948878b12 0xeb460083729263)))) (q (q (q (w 0x2516348893b8e9a 0x320a4a6c3510869 0x6cc42e8c330b0e 0x176c23f827e9363) (w 0x20dc574881e88ff 0x187c18d82c29487 0x108c20783fe94ab 0x59427d8671025a)) (q (w 0xffe00a84db13aa 0x24fc45f8a5510a5 0x79411381be881f 0xf9c35c442383c2) (w 0x299602181e094ab 0x2a2e45c8b1f1295 0x9fa55ec3231769 0x6fa563c19503ea))) (q (q (w 0x30f40ca81e303e6 0x1db44294b118846 0x2e416c4b1b917e 0x18ee31d87ca8173) (w 0x1a3437886eb1621 0x30f40f04b438d0a 0x58c37581b308c6 0x30f40f14b5b8d1a)) (q (w 0x8dc1884b7583c2 0x741c489e4976b 0x32de11981e2980b 0x229c44d84291151) (w 0x9fa214c88f1076 0xbcc0a24cb98d1a 0x33162358a4a9977 0x2b42669c34b135d))))) (q (q (q (q (w 0x24a266bc2f108d6 0x141466b8cd985e2 0x337e2358a4899bb 0x141466e8ce19136) (w 0xffe19183fe99bb 0x20a24ddc2ef1375 0x26ec6704ce385de 0x141466e8a7d19cb)) (q (w 0x1f544d1843b0696 0x1bcc5884cdd8c4e 0x339e35c8a530dc6 0x33a62cf85730bad) (w 0x33ae3e582a916e9 0xefc37186f91621 0x11dc67346f98a02 0x2d0c05d86f90f96))) (q (q (w 0x1bac23b8cea99cf 0x158c6044ceb877e 0x279401381e099db 0x33be60283670366) (w 0x33c61a683631905 0x22fa679caf91135 0x33d61788a8515c2 0x1eac0718cf799e6)) (q (w 0x1f4c4ae844706ce 0xd8c6734cf98c4e 0x38c3e98cf7069a 0xf2431387dd0e06) (w 0xbc42074ce78082 0xe2460280e719e6 0xf240718cf919ce 0x1f4c4ae84470082)))) (q (q (q (w 0x24a2673c7ab0c4e 0xbc467bc8fb08d6 0x1a443468cea99f3 0x33bc602834d19e2) (w 0x33ae1e4804101d2 0x339c6758cf919e5 0x257422387dd0e06 0x339e3d586270fa6)) (q (w 0x2ba467cc2f112a5 0x20fc4474cfb9596 0x10a267eccfb1152 0x214a214c7d705e2) (w 0xbc44a98cff9396 0x339e19b8ce69a03 0x2072521c2ef1485 0x290c454888f1472))) (q (q (w 0x2ffc4d74a39802a 0xffc44a4a43802a 0x226c454881d1076 0x79412983ff9486) (w 0x3a467589e5004e 0xcdc33b8a391766 0x12243ee870301c6 0x257422380410792)) (q (w 0x339c3d586270fa6 0x3a433b8a3897ff 0x339c53e8bff180a 0x10ec1e480e3066e) (w 0x1043ea89a30872 0x189c3e9895d088e 0x2d025ffccdd0f56 0x2284177882f14fa))))))) (q (q (q (q (q (q (w 0x189c3ea89a317fe 0xdb40d789be97ff 0x23ec676893e99bb 0x33ae18e82be99cf) (w 0x229c676c2f71039 0x340e24a84931662 0x1f544d1843917fe 0x127466c4bff8c4e)) (q (w 0x3362682c2ef1052 0x2ba44958d078cee 0x22cc6828a8301c6 0xb2c6818d099136) (w 0x22fa681cbff00f2 0x1b62685c95315d2 0x229c4548d0d9722 0x19f433d80e319f6))) (q (q (w 0x34243118d031506 0x545ff80790596 0x190600a864097ff 0xafc18983190411) (w 0x126c6414cfb802a 0x2d42681c0cd091e 0x8c0f24b518032 0x2940324d098032)) (q (w 0x2104492880880cb 0x162c2c487ca924b 0x249623589249a1f 0x2cc2688c5691811) (w 0x11ac47d4d138cee 0x251c68183631a2b 0x344c24e82f11252 0x2cc4ae84470082)))) (q (q (q (w 0xcdc31387ab0fa6 0x3412689c28917fe 0x199a682cd1300f2 0x344e1d386350b62) (w 0x1c2268bc3470759 0x16408c4d1984aa 0x2b2268ec1e51a37 0x75e0eb842306ce)) (q (w 0x2dd4282867715a1 0x464235805903ae 0x10d43ee870301c6 0x111c02087d51346) (w 0x1eac31387d312ba 0x258456841d798ca 0x7940c1867712be 0x38c08c846b00b2))) (q (q (w 0x319431387dd0e06 0xa244da814303ae 0x1a1437889a3086a 0x111c020868d0dd6) (w 0x1f4c19b87ab12ba 0x344a0ebc6270faa 0x2dd467881ab0556 0x1c0c1a5834706ce)) (q (w 0x1a443e387ef0fba 0x111c020868d0dd6 0x1eac31387d312ba 0x251a564cac91a3f) (w 0x1645644d218cee 0x1eac071811908d6 0x1f5469089a3086a 0xbc40eb8c650c4e))))) (q (q (q (q (w 0x2cc4d18435004a 0xcdc31387ab0faa 0x34141448bff018a 0x75c03c8d0683af) (w 0x2b260c2829a83af 0x344a682c20f03c9 0x148c67881f7060a 0x6143e389e519de)) (q (w 0x3a44d386910316 0x1a74381872d04ea 0x111c02087ef0fba 0xf243d587d312ba) (w 0x1f544d184390876 0x18d43e54d078c4e 0xd2c1a38cf11922 0xd2c5a14d238192))) (q (q (w 0x340c6764d25804a 0xd8c1b38d25086a 0x4642358059112a 0x1f7438180e3066e) (w 0x111c02087d51346 0x228431387d312ba 0x349e3d580b3018a 0x199c0d983e90b61)) (q (w 0xc1413d8637055a 0xe2468f41f783ee 0x189c3e9895d088e 0x228419b802515f2) (w 0x226c69387ab0166 0x2be21f4c1d717fe 0xcdc6498d0306c6 0x1f4c4ae84470082)))) (q (q (q (w 0x1eac05988a10c4e 0x16c40668cec8b63 0x2ffc44d83e9086a 0x189c3ea89a303ae) (w 0x16c60c5829a87d3 0x269c683c1891a0d 0x199c1168cb69a3f 0x1f2c13b8709061a)) (q (w 0x108c1df8477030a 0x2794602836719e2 0x1f7434e87030b62 0x10e421d83c90fde) (w 0x1a4434487d51346 0x111c02086850de2 0x1eac31387d312ba 0x5457888b8996f))) (q (q (w 0xcdc65b89b49a53 0x1f4c4ae84470082 0xa5265bc7ab0c4e 0x32de65b8d2b84f2) (w 0x189c69487dd0d3a 0x34be0c4829a9a5b 0x189c3ee869d1a5a 0x269c6878d069a5b)) (q (w 0x1f4c19b8d2d04ea 0x341e31387dd0d3a 0x108c0f28b171041 0x1c0c1a8811900b2) (w 0x1f043df86270fba 0x191c31387d50316 0x5457888b49a5b 0xbdc23588229a63)))))) (q (q (q (q (q (w 0x34d60678d231a67 0x30944fc85eb19f5 0xbdc17a881f0b3e 0x10d42448d379a62) (w 0x268c1478d351a73 0x34a469680cf0faa 0x32406886850de2 0x111c02080c5182a)) (q (w 0x38c31387d312ba 0xd9c2114d298f56 0x34cc69dc3891a6b 0x1bc406787dd0e06) (w 0x10406480d10d0a 0x189c3e9895d088e 0x34b46948d390f56 0x3143ea89a301c6))) (q (q (w 0x1a143788c15019e 0x2574223804101a2 0x3243d586270fa6 0x1a92694c3371a0e) (w 0x9d44a44d2d814a 0x34e60c282929a67 0x34f613a81850a45 0x7de69981f70526)) (q (w 0x1f1c69482751a1e 0x341c06880c9182a 0x1f7434e872d066e 0x257422380410fde) (w 0xfa43d586270fa6 0x1a740c48cb69a0f 0xa6c49186270fba 0x347c31387dd0d3a)))) (q (q (q (w 0x189c3ee869d066e 0x2bc44594d299246 0x62c69e4d3f802a 0x35061c284709a7b) (w 0x1f1c69f827503ed 0x34a406880c9182a 0xcdc1f48d071246 0x1fbc3ee869d0e5a)) (q (w 0x1f4c4ae84470082 0x2bea1f4c7ab0c4e 0x34ba683c3e903ae 0x32dc31387dd0d3a) (w 0x189c69087dd0d3a 0xf1431a8a52996f 0x324421a83990f96 0x16447d83631a46))) (q (q (w 0x314494811908d6 0xcdc06880c90d12 0x38c0c5828f0cee 0x34843ed87551346) (w 0x25742238cb70082 0x1eac31387d50fa6 0x16469a88fa9a53 0x34d6494811908d6)) (q (w 0x1a143788d290cee 0x32dc06280d10192 0x1f7438180e3066e 0x1eac4ae84470082) (w 0x347a65bc6270fa6 0x347e31387dd0d3a 0x34460a87c703ed 0x32dc13a80e91a3e))))) (q (q (q (w 0x1041f48d071a42 0x1a744ae87ef088e 0x1eac3ee87d30e5a 0x226a0fbc3370c4e) (w 0x75c0fb8079059a 0x3374379842283af 0x229a0fbc1e10e12 0x19ec0eb43e99662)) (q (w 0x16d42818bf283af 0x123433f4cb78abe 0xf240c589e519e2 0xcdc14d86910ff6) (w 0x10e421d87dd0d3a 0x111c02087d51346 0x1eac31387d312ba 0xb346954d07859a))) (q (q (w 0x347c6978d069a3f 0xb3431387dd0d3a 0x186c1398cea9a0f 0x341c45c894b1a1e) (w 0x189c3d580e30fa6 0x186c6754d07859a 0x1cfc1b183549a3f 0x127c3c187870d72)) (w 0x1c1c2bd473f8792 0x18ea3c3c36306ce 0x18ee1b187870e0e 0x341e0eb8d0717fd))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(5,11274756136),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,235),(20,124521868339641412000743429),(21,1044931881915957381),(26,604186074354943536044875022504),(34,130868802688602808906743815),(38,927845989125062799),(50,370271081356612996638038617247378606964740),(58,74961665921338909268279441),(60,15099961385),(73,28413151353713248545513494),(74,8191286718315256602774),(75,51177164312283063796271446449142816774),(84,860283745827127432),(85,28413151353713248679747604),(87,114358941221000),(92,68627115223989084413954713851456094231),(95,15975105562108967944211),(96,7047475985855619735606),(111,1148555359906750654),(136,15704973493),(141,10478448742388950343700),(143,2150128559605231334346751075393563),(146,10404369016175280226331),(160,579423041885830131666939723924),(162,1148553159809417388),(166,9150620954450769551431),(176,136900472651816),(177,252563344724350999821138575364),(189,231979223440663917566649083371293077455485437705601028),(190,1878070870179274802),(191,169880721203220),(192,140204444541154),(198,732891939054749633958316777477),(201,129757942775889),(202,10773348927599370608644),(203,1044934630963486856),(208,9003056068993060610221),(221,7261830578286269596025549368918022),(222,10847144907794660253702),(223,10847144912193109417990),(235,38387859353256358140616745),(239,92919269867653),(251,121772660861626353968176103297706301003549928692948124505290637318),(253,1769972931565568044),(256,8781695134059420057773),(258,15975335262184853119017),(259,63170211412009605826904072),(266,15975366782983526973452),(269,130857454665901),(285,130870278536229392593764366),(291,9113515823514512384134),(295,9408839381174497566870),(307,1116994974048518160),(319,14905230450026009223186),(321,125906229469331),(334,73753035317174659844440212),(347,3547423),(348,135252212596911),(349,104465886920854),(353,1107989974220185750),(364,15237560078127449128986),(368,12654934852911363571720),(370,9187550532977523703905),(372,139103925870766),(394,128655679651999),(395,1491011),(399,16710795336),(402,609140252437304072374379004052),(403,1148546560659218604),(409,1540282755446136851),(411,67),(414,216060880781411),(415,108311694327940),(416,109411205955716),(417,124804368744580),(420,99135754586074471910154310),(426,11953940561512800755716),(427,11953940565911115702276),(431,954875284611965060),(440,212949263467218831024366600196),(441,12027736546106405347334),(442,9408884439714182586569),(443,8781695141207319584934),(444,968384434159108228),(447,963883583378350214),(448,1035941177416278150),(449,1035945575462789254),(470,15053020595190753755202),(472,112709740839044),(474,119989023840511190087385094),(475,113809252466820),(476,54172044679000361373051270024059551785),(477,120406322233476),(478,2454429081982990227037575805313028),(479,224307217989731),(483,37480722203630075017445425),(498,13208337187768711651407),(500,138546787024924),(506,9372008966515296960686),(511,4462565913036563194565478769213468),(519,76169005032684441536217118),(523,2576128491667288936085707345477676),(529,49187399129987718734583325122975825926),(532,4649138005708783386654),(533,9076798001594171441302),(534,9408839397120100843670),(535,1144013269788008500),(539,28413151353713249686683668),(542,2535603288354815964802786294906900),(544,9003002017000365129797),(551,15643410979491829702687),(552,616568497283720817802066059390),(554,122608969900183),(561,732897077100375133605813624840),(574,1270082716897075218),(575,8377635450273033844062937831333906),(578,9003074085041173471396),(579,9408852908469007302810),(597,1540283305202147350),(626,140201625632927),(627,1148557009039925461),(630,1040432131183288470),(636,13208337187768711503919),(640,213861857525859),(649,59488956659663841742907523725196075044),(654,1062977070777794724),(657,231981141728482844655400983932343267865469223761395716),(667,9408965505607322230962),(668,299612925304862034143996067876),(672,1071984270166769830),(674,17114800357),(690,1071983720276615337),(701,222108194734179),(704,9150634525732254580777),(705,13208422760010325221414),(710,56494218289625949471860370900558856196),(711,555397317154975466006884425784626829082628),(712,99135754491495030974652433),(713,589409937122046760968407852416162037309476),(717,1639370194458083372),(718,1639378441399271468),(725,1135037413527748780),(728,11363649243757330898964),(729,1648386740299874350),(739,1144045712428351662),(751,1121532105357426716),(766,128655008456849),(777,136905774579798),(788,107606942200102012205047885),(797,37726416129349107297583975377069234384754646138930),(800,9335183005420965167254),(824,140203706269886),(825,8486322015906839584791),(832,1751936540138848260),(833,1121531005711491109),(834,1769950938648330244),(835,130857722839121),(836,1787965337157812228),(837,128450951049373550557331463),(838,1823994134176776196),(839,3318039),(840,1842008532686258180),(841,9924825742699498405954),(842,15827531609519291531283),(843,1878069770868924493),(844,255044061059611542803102113814),(845,3383607),(846,3547445),(847,93091014604860055328292869),(848,1751958533056086060),(849,14757656497436332810258),(850,21763099804354644795244548),(852,3252489),(855,3285261),(858,3350799),(859,3547409),(860,14352044320389790793794),(861,14499618272979467206722),(863,3252501),(867,139104663568468),(868,3186971),(871,3318043),(872,3350811),(873,218259904036963),(874,3547421),(875,16783410208714565355257269412828520470),(876,1116992775226073129),(880,3350817),(882,3219749),(883,3252517),(884,3285285),(886,3350821),(887,3186983),(889,3252519),(890,3285287),(892,3300651863796856767695184347217052782416674820),(893,6288309566936634112763113356271657),(895,3481897),(896,4949492321115697447288962570092712),(897,3547433),(898,14794766178158820032578),(899,14942340130748496445506),(900,1783483730447679532),(901,1819512527466643500),(902,1842030525603495980),(903,13208413748962578186278),(904,1148555360644874430),(905,3910970979345934680080),(907,127005338443912),(908,8634116662475879710870),(910,2531625),(913,2150190453584585897409895756611588),(914,9187541525778134745284),(918,3547447),(919,229256362475570),(922,3350847),(923,756685010740740136),(924,3187015),(926,3252549),(927,1382790498649770401601173323471359296974061572),(928,3318085),(930,3187055),(932,3252551),(933,3285319),(937,99135754491495030840434705),(938,3514697),(939,15053110685878018850874),(940,1026940575633997924),(941,12101681162682389569606),(942,900800198816596040),(943,954843394345042004),(944,1134987379439861884),(949,1116992766971650089),(950,100616455315606),(952,37782658488106155097006109),(954,2150183033198643116711202311913476),(956,1148557005482770607),(958,257522661221262928768196198422),(960,1143994578694602878),(963,2150183035919168982243682177048642),(967,963850593599782998),(971,3514721),(972,1035908187637710950),(974,1008886589873487968),(975,810728206269186100),(976,12618036868861838041110),(977,31133566489239492302766102),(978,7221300422609028972431230869250068),(980,3416421),(981,4464580491881843458070),(983,31435797966661148203360264),(984,2231322579063421455341686649856038),(986,3481959),(987,1148545462221480112),(988,56829324605287432133439569433671221335),(992,126034354072493372568150057),(993,1765480330611507246),(994,1026930674324283433),(996,51177427936562260286568372912638820358),(997,227057339220018),(998,1117012568181407864),(999,1116993323036344440),(1000,8560329705973257527465),(1003,9297726534876007923742),(1004,3088743),(1007,12654745688531666354198),(1008,574473093641759578005508784260),(1009,93696437038111870624899103),(1010,9408893420521936748694),(1011,1148544913942036646),(1012,3416445),(1013,140203236188335),(1014,1535796200598241372),(1015,3383679),(1016,484579372508127609298420768501293839138852),(1022,711654512695975969),(1023,215421516141055859897210675204),(1024,74357424264358147300638888),(1026,1062977069301235887),(1027,8486403092793753395252),(1031,9408852905719624155286),(1036,15053034108739421585474),(1040,4464598511229094789156),(1048,954875284611965065),(1055,140200014823574),(1063,119989097627488584571437060),(1067,9408979016955356176565),(1068,140203236368585),(1069,1139538264174731440),(1070,13208364209366676987945),(1071,1035953266741813289),(1072,123314344747336099095494722),(1073,881444743842984925567394422825),(1074,1035937876733272169),(1075,4464575992129231691817),(1076,1932097572160577565),(1077,1032544755960121346228140548133),(1078,1030043190745809848436311908425),(1079,1391665616876118045),(1083,1148547662855143593),(1091,15238812103562534223890),(1097,122407650373614628820762655),(1105,4549839325787534156769169264281830113736532009),(1109,16711983287),(1117,555397317540356105267894862921209861390340),(1121,139104933036264),(1122,9371972920119111884869),(1124,9371972920119112179817),(1126,8412616117600708796470),(1128,8412670170691841892436),(1129,139104933036263),(1130,8412616116501197168692),(1131,136905708339429),(1132,9298185943824139755625),(1133,1860040528415645746),(1134,2515281263158786803703400460992540),(1136,140204511650014),(1138,824257697989820468),(1140,9408879935012627415209),(1147,140204712976606),(1155,1148557008704356535),(1163,105181121531399714988720156),(1170,9408852908459140825104),(1176,120897230973367289347948574),(1181,4549814825290597219311190835733957231352758278),(1186,31058303734153268455932658215818346623107611017220),(1188,11363649243757330972713),(1190,1531279404817883213),(1194,1540287703718486089),(1195,1540287703919812687),(1196,113260906021007),(1197,140203437580460),(1198,3383639),(1199,9297978755151536250903),(1200,1031424932129833108),(1201,1071984270166614182),(1202,140203706269907),(1203,11437260579666835972118),(1204,93694961032856553415680031),(1205,207263646646292),(1206,1035937873579024425),(1207,1148555360443285679),(1208,1540278906014588959),(1209,1067452076055625780),(1210,1067469668241670228),(1211,732891937394529156525574914053),(1212,134702322122872),(1213,139104932896988),(1214,136352931709012),(1215,8053751880),(1216,16710893640),(1217,8053850184),(1218,98961684234292),(1219,2810197),(1220,311994441502525245713119985710),(1221,1148505326489878670),(1222,92365419872296),(1223,12654903335411828523040),(1224,188571948974100),(1225,3468379745758919294996),(1226,6443139144),(1227,6443155528),(1228,1148555360644874399),(1229,2941271),(1230,2548021),(1231,1148518521434792086),(1232,9408947485158277374102),(1233,3416405),(1234,15200554017583746646048),(1235,11363739315200122454036),(1236,10404369007379187195922),(1237,968378385771675798),(1238,1950089428668424228),(1239,139646433230920),(1240,267915721859054334295245677776965804546315922719162372),(1241,8412724170455587283040),(1242,19949268407121976427069444),(1243,128655344148649),(1244,98964100153396),(1245,99512245354524),(1246,136905640345652),(1247,262470492037476332793191841836),(1248,1148549312323993772),(1249,1148557009039982768),(1250,140203437457580),(1251,1148547662922252463),(1252,9408979015856314253487),(1253,17114202271),(1254,1148534465023868958),(1255,3088693),(1256,140204578824369),(1257,855784545856962695),(1258,1148541610709139598),(1259,17114202287),(1260,3416373),(1261,1116972980930379896),(1262,29319587324378007657021469),(1263,25692182676235614008147988),(1264,8053768264),(1265,17114677429),(1266,247610980104290664207699984388),(1267,31435797993682745161973780),(1268,125906229543045),(1269,3514709),(1270,140204444647656),(1271,127554691563656),(1272,3383655),(1273,74961665921338910543364244),(1274,1139541563179573424),(1275,1148518522240155798),(1276,139104060407987),(1277,1044930232648499336),(1278,1556649),(1279,1071984266475577509),(1280,1071967223843987592),(1281,140203437580469),(1282,110512261349512),(1283,1143997327339405366),(1284,140204176162999),(1285,1148557009711120606),(1286,7261870192367526539034915118637094),(1287,1387139475247112228),(1288,9335115476717939490980),(1289,136904768413877),(1290,1540300898059345990),(1291,136905574121655),(1292,11437260579666835972134),(1293,139103925813405),(1294,139104933036201),(1295,75566866777478066511241399),(1296,3514711),(1297,15704957102),(1298,732891939054749636707565772838),(1299,77077654932443652016119958),(1300,1531277205324603421),(1301,107598124629397786098835497),(1302,12282364079),(1303,139654687866976),(1304,140204578291884),(1305,12654718666383810674710),(1306,130857454403693),(1307,128654672912541),(1308,675609216962428956),(1309,114360551874702),(1310,1531279404817883209),(1311,136905708339381),(1312,38386973832974677473402909),(1313,815248298033807432),(1314,130857723297873),(1315,76171108339870595208839340),(1316,8412616116498780954676),(1317,8412616117598292582454),(1318,1144050653183541345),(1319,130870057148278909912268808),(1320,8634116660276118233255),(1321,14610298737421724516418),(1322,117571947095157761389420610),(1323,267426484283635815526437519368),(1324,3481929),(1325,1531277205324800068),(1326,1531277205324406804),(1327,102767992528886347565015060),(1328,1544763812601954324),(1329,26296719373020322945351702),(1330,732891937947944985687117332487),(1331,15100870713),(1332,140204712976574),(1333,11437233557519181594646),(1334,1121527164602982497),(1335,136905574121703),(1336,1148557009710989502),(1337,38386604821515515600355359),(1338,130857454641328),(1339,9933226007),(1340,74357424264358147099336872),(1341,7748766872050519959116362566647870),(1342,1531292598487195668),(1343,16712106215),(1344,9372062948129113825311),(1345,3468402264857574031380),(1346,12148129916),(1347,15704899741),(1348,1148555360443572383),(1349,999898631535157302),(1350,1107994922022486151),(1351,12654934849062871531528),(1352,31133234447846165530722324),(1353,1556655),(1354,257522661221276439567078309910),(1355,15643401971192929099805),(1356,128655142813853),(1357,15704973469),(1358,6247291673463565650618358855802900),(1359,17614157418716658088526419101206233092),(1360,12581165904211053658180),(1361,1121524412534292534),(1362,102767107193235758475804692),(1363,140203437514909),(1364,9371765743541136334889),(1365,31133566520768538924982345),(1366,9372081014208897974367),(1367,1107986125592780823),(1368,3481957),(1369,12752117927),(1370,1071982620496699568),(1371,15704998065),(1372,1697908742404227094),(1373,140200014921894),(1374,1148557008704356511),(1375,819750800968704151),(1376,108202919607636519171989542),(1377,386578382959305069783817477890380000296977),(1378,15839396015),(1379,8194816467083355486296141260275716),(1380,11363446580124294914068),(1381,100067705847862),(1382,9076843046387410083975),(1383,136351589564536),(1384,9298185943824139460677),(1385,487343506729484181095382454188539709521961),(1386,855771350442295391),(1387,1148555360443285615),(1388,1035941177416278159),(1389,13208364209916567396390),(1390,1098977826827509908),(1391,999899734335545494),(1392,12282355862),(1393,9408893420522138075286),(1394,255046176864326375480163336233),(1395,13208332683068834390054),(1396,140200014946454),(1397,99135754595085519187116040),(1398,1148553160883519665),(1399,128654673019039),(1400,16980459703),(1401,11437260579666835718163),(1402,105011816611870),(1403,16980459694),(1404,123707138310196),(1405,1135006070667681844),(1406,9076870068535266418886),(1407,1531292598487392285),(1408,138550546129052),(1409,77078171589914098054824056),(1410,136905574113509),(1411,15237560103968791109682),(1412,89466598694077210393182249),(1413,108202698242201285109932073),(1414,93693817303195486557224967),(1415,1144034165945630846),(1416,27041058897632974585024688894688022616954728660996),(1417,227055460081686),(1418,107598382910851807147368453),(1419,1639378441399271473),(1420,1148557008100057247),(1421,9297906693159451541534),(1422,1603340298196131876),(1423,140202632208565),(1424,13208337187766832357414),(1425,11437233557518913232918),(1426,93693817303195487094300710),(1427,13208337187768711176199),(1428,13208337187768912715823),(1429,626472924513729498758143181000),(1430,108202698242201286787850313),(1431,138550612819996),(1432,12147720220),(1433,9298163434072474353694),(1434,11437841544018766741542),(1435,11732696752056516853790),(1436,1148545463832150192),(1437,13134568226422474448964),(1438,13134550210374026240036),(1439,37480722140567033904218156),(1440,12147720299),(1441,27038940068223849971639433251896972408795800059908),(1442,140203236507838),(1443,10067443733),(1444,1148544913740849353),(1445,13135104156977221902372),(1446,7221164292126739278796507256168516),(1447,107599010100150315084259364),(1448,89464347826474012186419205),(1449,3088713),(1450,47525620721578901624694724067850338318),(1451,76171551115762207072157726),(1452,1603340298196131908),(1453,14864918715068613578626907388470250913905259579565629279092740),(1454,9076843046387410460847),(1455,981902380337037398),(1456,136905573720233),(1457,49186425769944242720278811128732352520),(1458,1148553160614985900),(1459,940942028867007175288410570788),(1460,126035128849273411609174061),(1461,13208332683068297371689),(1462,2109620692288900960889202582781972),(1463,12987449133546267705376),(1464,1148554809681100897),(1465,1148536114761842847),(1466,49187358565167906968323662714765377540),(1467,609136625549358428175966994566),(1468,140204712829133),(1469,77078245480483628340576415),(1470,107599010100150317097787465),(1471,1693419987123232809),(1472,196269000269892),(1473,4706088535477877643381044008779910),(1474,9408911464059450671280),(1475,1107986125593895081),(1476,108202919607636520111628361),(1477,1040457421293019305),(1478,1556529),(1479,140204712960220),(1480,140204713001143),(1481,123706333118504),(1482,1134999473597915176),(1483,1044961021591658672),(1484,1932094823381630996),(1485,309517654655852345189688967188),(1486,1693419987324559413),(1487,11812593831),(1488,140203437908145),(1489,1950149351917895700),(1490,1134999473195065384),(1491,1144039664711049316),(1492,1148557009711087806),(1493,37480722203628425615786021),(1494,980480550969046753614878007362),(1495,1144006672718241832),(1496,272378244514564324466885181462),(1497,1540282755446136863),(1498,11732696745459447185438),(1499,1044935730206638215),(1500,1148546562739396765),(1501,1878054376632131613),(1502,31435871794169839217836052),(1503,1148557008100114615),(1504,17114177695),(1505,227054990180374),(1506,15200585535083281694728),(1507,1062977070509400240),(1508,32644834507279763442794516),(1509,12544240884268099248148),(1510,1531276106215890964),(1511,1144052852273913953),(1512,3088695),(1513,981901280825409620),(1514,13490266278),(1515,1535758262816096276),(1516,118479379334138030998536222),(1517,140202632265903),(1518,2555846082366163931527589801771038),(1519,1950089428534181908),(1520,3136252768095167725588),(1521,127555094257828),(1522,123709958094993),(1523,77078097838972647616594086),(1524,1148548761964372158),(1525,140202833731774),(1526,11363577186163293044765),(1527,1387190602604912690),(1528,1040435979809603750),(1529,9408911461862038323398),(1530,140201759989950),(1531,1067452079008948356),(1532,1540287703248609302),(1533,123709958094929),(1534,17114144927),(1535,299612925046751752641841537044),(1536,12544348975607361216585),(1537,1148548761964232863),(1538,247610980067397176060280905734),(1539,4501446937538495660052),(1540,1148545463832068262),(1541,2576128490155799620174094440783916),(1542,16712122597),(1543,887308094182588581),(1544,1441855),(1545,13909236875534600126471),(1546,15089819494550180372486),(1547,12027736547755672788998),(1548,170980367065110),(1549,28412966773666577981546527),(1550,17114800359),(1551,1044931881915957383),(1552,127554691580039),(1553,1693419985244168233),(1554,139105000005852),(1555,1860056473481789490),(1556,1878068121399910453),(1557,1387139475247112212),(1558,1148541614803255455),(1559,31133566520765789206003734),(1560,3791296842547965798876687812898302277837701124),(1561,11437373169657520111635),(1562,1531292599292960788),(1563,107598235323386772274618404),(1564,19949194611137382822494212),(1565,103375259109585343207776264),(1566,10773348927599706152964),(1567,831924723608170158329017245737),(1568,140200484135007),(1569,36573732709031619284246550),(1570,136905708437673),(1571,1067469673342738564),(1572,1144031961485680726),(1573,1144052858179297366),(1574,631425590996300850455075225772),(1575,17114259625),(1576,1144031963700273247),(1577,1076477972109123718),(1578,4990047236500344315685013342699654),(1579,40878466961410820634091620507504132230),(1580,123159597981865),(1581,1144052852139696225),(1582,1135006620222169185),(1583,139654889152609),(1584,1144052860461187169),(1585,1144037459044016224),(1586,1135030259923492960),(1587,123709957972125),(1588,14295171158),(1589,1044935730676441223),(1590,16710811732),(1591,14905428604010761609222),(1592,389327891109150983242244042177918917541894),(1593,1540282755445940231),(1594,9298059812248247607377),(1595,56494339979131811298546385280551002118),(1596,1121530463204130870),(1597,139104932520105),(1598,136905774579814),(1599,1008926177124515936),(1600,1139541563179376841),(1601,262470492037476332790507159556),(1602,99135754568063921825587268),(1603,9335097462319765594288),(1604,589330189420618157237992784041),(1605,1108003718585311410),(1606,118211661512887),(1607,1540300897388191817),(1608,2028486098790218399601680219283477),(1609,19949194611138482535448580),(1610,119687567288493311217205314),(1611,631424986976139924156146180268),(1612,17614096571487847391846150224063021060),(1613,462804790350073675779050220645598882185245),(1614,16711999669),(1615,13909313449923613081608),(1616,484616593549198387544603745687694238883908),(1617,487335859470047153388454588490772243734566),(1618,963883583378350231),(1619,229254349103124),(1620,207264116547604),(1621,1540287703248461831),(1622,255044061059611542803102113823),(1623,963883583378350217),(1624,9076870067985376362662),(1625,1860043277261791305),(1626,2150187984958800258232302042628102),(1627,140203236565190),(1628,163425616602537183589726994436),(1629,1148553159809417373),(1630,93695551328666912121331753),(1631,10957820874135855079465),(1632,74357424264358147099312296),(1633,118210252169382),(1634,8412728707588976844854),(1635,1387141124581662756),(1636,1387199398697934868),(1637,107598235323386772274356229),(1638,108203325431501441642864647),(1639,1010197459362780703868869771330),(1640,140203706269759),(1641,9371513498529281253445),(1642,12282364063),(1643,8412728707041838407749),(1644,123157450031200),(1645,1873563972419379253),(1646,144296839210555928168030771995941166981159),(1647,8412728706489465217076),(1648,8412525998326745178164),(1649,123157449801756),(1650,68912313875741570568192028),(1651,631425590811680251589541281864),(1652,1139536613766406320),(1653,1148553157192073366),(1654,139100300935196),(1655,221502997050040155056564727992885249834809685857943558),(1656,144294679154210597108698960016868626284550),(1657,98962489540660),(1658,99515869659190),(1659,138546787385416),(1660,139650124464252),(1661,1107986125593870486),(1662,6124994641693231202356),(1663,1148556455256752158),(1664,815248298034036766),(1665,2150165700526935801809428260470790),(1666,732893450322704615037775151112),(1667,2454429082587711530891654461726740),(1668,89464347826477860678443013),(1669,9297974247153996890166),(1670,77078356169955269449031721),(1671,27716837426),(1672,1148544912062988454),(1673,945896811412457682159788343342),(1674,138553565610056),(1675,1010191111911886874112713859138),(1676,119687567112827634096349201),(1677,10067542025),(1678,732905843435885322303153971236),(1679,140200014921878),(1680,138546988916843),(1681,37726427255218218923819748748294928732881879736326),(1682,1814552551742417823244232116143320305172311683000984207366),(1683,23112503719153147955314487536271436545818488021013),(1685,1387139475112624147),(1686,3033010249321970167507165673436066461463396356),(1687,11363446580124026306565),(1688,139103522553910),(1689,11363649243757465215017),(1690,1814694740324000099770131363598662614627436295828996915206),(1691,9335043375685138038812),(1692,11363446580124630491177),(1693,3300910478727759944180449990833265700547887110),(1694,28318010464897041616727438137292993056726893772804),(1695,139103254085686),(1696,1117015867253227593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34a648f846b11e1 0x34a66948b8f135d 0x32443e5864b0cfd 0x15ea6a1c28f0ff6) (w 0x192c45d87cb06da 0x186c1624d458932 0x352617b881e9a8f 0x19fa6a5c2490575)) (q (w 0xa3c6a18d459a8a 0x189c3ea89a30fa6 0x344064868d059a 0x350e19b8c150ff6) (w 0x353624c848d14a5 0x1a241b18d4f8cfe 0x3240688c150ff6 0x354e68f88b49aa3))) (q (q (w 0x164e30d831d0b25 0x22da68cc2571a31 0x7742c981a90fce 0x108c3528d531a32) (w 0x19fc24c88bb06da 0x1f544d1827304ee 0x30543fd868906c2 0x32406886850de2)) (q (w 0x1c0c6a18d51135e 0xcdc16686270fba 0x268c3e98d511a8a 0x1a3416686270faa) (w 0x30543fd80d10192 0x2a9c4174593866e 0x1f9e00a88b91296 0x10cc3f387c10b25)))) (q (q (q (w 0x189c3ea80e3019e 0x20aa2c9c041059a 0x20b245dc91f0962 0x167c29085031436) (w 0x208a6a1c0150c0e 0x14726a8c8ef0962 0x19fa6a9c59f0ae6 0xd1c52987cb0c62)) (q (w 0x355614783631922 0x14c41168d1b03c5 0x18cc2ec87090e46 0x1c0c071867f0ca2) (w 0x1a244f887e90fba 0xe840b183cb0fce 0x1f544d1843513ca 0x111c19b87ab0082))) (q (q (w 0x8b631387d312ba 0x1a2406281851aaa 0x30543fd80d10192 0x164c21a83370082) (w 0x1eac3e9895d088e 0xb3431387d51346 0x20aa6abc0cf0fce 0x356600a88b5154e)) (q (w 0xf2c10a82cd0459 0x1bc469d89e5079a 0x1043ee87030d0a 0x1eac3e9895d088e) (w 0x1f544d18435066e 0x8b210ac2cd0c4e 0xcdc34286f11a76 0x1043ea89a3086a))))) (q (q (q (q (w 0x1f4c4ae84470f56 0xb3431387dd0e06 0xc3c0bc8c70845b 0x7d40f98257024e) (w 0x26d415b8215045a 0x1b7c36586b30e66 0x27941d183a10d12 0x1c0c34286f11a76)) (q (w 0x257422380410fba 0x268c21a87ab0fa6 0xcdc16686270faa 0x30543fd80c51aae) (w 0xcdc06480d10082 0x1f4c4ae84470b26 0x33c16686270f56 0x1f743818d1c842b))) (q (q (w 0x31407182150316 0x341c16687ab0c4e 0x1a940f0422d83ae 0x1a243848d19044e) (w 0x2da466386b3866e 0x324068867f045a 0x1fec3ee869d0e06 0x1f9c19b8041182a)) (q (w 0x8541a5818b019e 0x25742238593086a 0x75c68387ab0fa6 0xb3431387d51346) (w 0x8b63528422842b 0x4cc68183eb02b9 0x44445a4133826a 0x22b22c9c015113a)))) (q (q (q (w 0x34764598c7188d6 0x16cc29881a9107e 0x27944d783a102c6 0x19442ec86311936) (w 0x1a443fd87c70cfe 0x34926abc435066e 0x355a692c3670712 0x7cc108830f0266)) (q (w 0x1bac443819503ea 0x1a2434680070e66 0xcdc0118c93136a 0x1f7415b80b301c6) (w 0x27c43ea87e91346 0x1f4c4ae84470082 0x28e2099c7ab0c4e 0x226a187c7ab01c6))) (q (q (w 0x34d451cc2f11a4e 0x33424e86850de2 0x38c0628337061e 0x1043ee87030166) (w 0x189c3e9895d088e 0x33da187c1330f56 0x10d46928a399472 0x1043ea89a3061e)) (q (w 0x111c19b87dd0e06 0x2cc31387d312ba 0x52c09e4d278f56 0x794352816b014a) (w 0x18cc328414b866e 0x355c0f986b29a6b 0xf34693814b1a6a 0x279444383c30796)))))) (q (q (q (q (q (w 0x349464989b5000e 0x4cc1878435004a 0x1c0c05980e3066e 0x268c3ee86b70daa) (w 0x1044f887d50fd2 0x189c3e9895d088e 0xd8c51c41338f56 0xcdc649849d1a06)) (q (w 0x257422380410166 0x10cc5ac87ab0fa6 0x4cc31387d50f52 0x193c0d48cfc8297) (w 0x640118b1503c2 0x1c0c3d580e30296 0x189c3ea87a90fba 0x3314459414b8266))) (q (q (w 0x28f44d78ce115d2 0x4cc282814b086a 0x1eac3ea80e31346 0x85468381d70c4e) (w 0x22cc088889a8267 0x5410a813300f2 0x52e1d089168267 0x856117823102b9)) (q (w 0x774115822902b9 0x85615b8703042a 0x772115cd2d03c5 0x8be19b87230d66) (w 0x572115c3370455 0x1a9411b823902d6 0x58c39181e315b6 0x1a2438483a70242)))) (q (q (q (w 0x15ec46d4231866e 0x10ec0c583c919e2 0x9d468789a70872 0x7641cc423986ce) (w 0xf244f2430f9432 0x1632391c4390876 0x353a2c6c3a10296 0x1f4c13a8d0f066e)) (q (w 0xd8c3fd82cb0c4e 0x28f46aa829291b7 0x1a7411c88db086a 0x343c3ea89a30fba) (w 0xb2c31387d304ea 0x1a443fd868d0d12 0x343c6a24239866e 0x1fec34687d304ea))) (q (q (w 0x1f544d182390d22 0x62c19b82cb0c4e 0x181c329852091b7 0x28e63fd867e922f) (w 0x331619b8c938d22 0x18cc298823702f5 0x32f466286510bb2 0xe841e581630366)) (q (w 0x61446d843513ca 0x27c43f4872d0316 0x8e43e982751a1e 0x189c3ee87d51346) (w 0xcdc07480f10596 0x9d43ee869d0526 0x269a11cc2cb0c4e 0xc3a46dc0d10312))))) (q (q (q (q (w 0x127c3ab83c505a6 0x33c3c4843308ee 0x286411481e2861f 0xeb431c817b0356) (w 0xc3c21a8389068e 0xa4c1b18275030a 0x345c21a430f84ea 0x1f2c1878d4d0c62)) (q (w 0xd8c13a8d0f1922 0x1a443c4858c861f 0x8d611a808e88ef 0x8e22c6c2290e11) (w 0x189c3ee869d11b6 0x75c64942398596 0xb2c3d580e901e2 0x326a649c3370266))) (q (q (w 0xaa468787cb0c62 0x127421a838916ea 0x1f74381857b1926 0x2ffc1de87d51346) (w 0x1a3437581d70472 0x1eac078833701d2 0x1f4c4ae844706ce 0x326e09982cb0c4e)) (q (w 0xd2c51e8b591a05 0x3a419b83631936 0x1f543d489a301e2 0x111c11c8bff077a) (w 0x1eac31387d312ba 0x2d6609982cb03ae 0x7cc32885b30b05 0x1a9468c81dd032a)))) (q (q (q (w 0x58c5ad8d350366 0x27941d083a50796 0x1c0c649849d086a 0x1f543f489a30fba) (w 0x8e45ff83bd13e2 0x189c3e9895d088e 0x1a443e3868903ae 0xcdc074868d0dd6)) (q (w 0x4cc16587ab01e2 0x336444d419596b2 0x58c2d9885c8b07 0x1f2a64dc6910f8e) (w 0x1942662c2ad05a6 0x26c429c86310a1e 0x27c416581630366 0x1c2266cc95d088e))) (q (q (w 0x61c28781ab1a6a 0x338668d81e503c6 0x1cb40718cd90752 0x1f4c3f487dd0e06) (w 0x3c40748689018a 0x10d434b83370f56 0x1f544d183bd093a 0x326a66cc2cb0c4e)) (q (w 0x4f2683c1631652 0x5dc04182591352 0x34d43198b0684b3 0xea412c8d1904f6) (w 0x33645b48d07074e 0x324c24e8697086a 0x1b540778b59032a 0x1f543f489a30fba))))))) (q (q (q (q (q (q (w 0x8e45ff83bd13e2 0x189c3e9895d088e 0x1b7c36586ad03ae 0x3c407486890e2a) (w 0xcdc09982cb0f56 0x9665a088a0832b 0x9ec15682d10279 0x6cc352809d1a32)) (q (w 0xe841e6816316b6 0x1a24165843313ca 0x30b441d42d1866e 0x3bc2c18d011152) (w 0x1f743818d0904a6 0x65401284350912 0x2574223823917fe 0x268c0eb87ab0fa6))) (q (q (w 0x4cc16586270faa 0x18cc61f870c8753 0xeb435d87cb0eca 0xea46a6848d0da6) (w 0xd8c1cc8401078a 0x34243ed8755066e 0x1f544d18025086a 0xaa468781b30356)) (q (w 0x1f74381801903c2 0x8e45ff81950046 0x1eac0eb895d088e 0x4cc16586270fa6) (w 0x33407780e307fe 0x1f743818d0904a6 0x65401284350912 0x2574223823917fe)))) (q (q (q (w 0x268c0eb87ab0fa6 0x4cc16586270faa 0xf1c23c82d88753 0x2e21e3c20f167e) (w 0x300449d89bf0da2 0x10d41b18399078e 0x290c67943c7841e 0x2c5459e85d9078e)) (q (w 0xaa468783a91996 0x94c0d582ab0366 0x342406681e1086a 0x65400c80250046) (w 0x1d54223823917fe 0x1c0c4d187a912ba 0x1f4c3ed80ef01e2 0x189c3d587dd0faa))) (q (q (w 0x75c19b81330596 0x20bc17b89468267 0x8e66958cf0832b 0x188c22184eb1a81) (w 0x30144bb43a98862 0x27dc45c43c793ca 0x6a411381f71296 0xa5c0f0827304ee)) (q (w 0xf1c0c488db1592 0x10cc69589e5180a 0x1a7438180e3066e 0x257422380410fba) (w 0xb343d586270fa6 0x7de248848b0752 0x49c0ee8215037d 0x8563818277051e))))) (q (q (q (q (w 0x1d5c16b82d302b9 0x13d415b82150f96 0x1bc434486cb136a 0x85619b80b30d0a) (w 0xf1e4788d111259 0xf1e1e38c2519cd 0xf1c4a98c25126d 0x1d5c1698a190352)) (q (w 0x85413a87cb0c5a 0xb344ab83eb0af6 0x1a3424483610e5a 0x257422380410166) (w 0x34641164215866e 0x1bc43448277051e 0x572116c3370d0a 0x1d5c16b82d309ea))) (q (q (w 0x15ec4da822d0f96 0x57619b80b30d1a 0x1f2c3ab82d30df5 0x8542bd815d04ea) (w 0x654430895707d6 0x2cc0688c150d1a 0xcdc24581f70876 0x1a7415b87030e5a)) (q (w 0x1f544d18a290fba 0x1f4c4ae84470082 0xea416687ab0c4e 0x65617b882282bb) (w 0x85669881f79aa6 0x110c31180751025 0x85403ac0e309d6 0x5bc35281e50306)))) (q (q (q (w 0x1c0c19b8431136a 0x1f544d18a290fba 0x31402082cd0c4e 0x20aa116c0d10166) (w 0x7de0fb82d785ee 0x3400980110ec1 0x1724208867109be 0x24d42b9851d073e)) (q (w 0x7dc4a9895f11f6 0x1640ee83010306 0xa8423181b3197a 0x1f74381872d045a) (w 0xf041a283611452 0xf0c27b83a102c6 0x111c02080d113ca 0x2cc1d487d312ba))) (q (q (w 0x10d419b87ab0872 0x1f6c3cb87d51346 0x4cc0ae82cd0c4e 0x3522116c01503ae) (w 0xa4c13983c793ee 0x8540c181e10352 0x20dc54c88c0842b 0x5bc3528075042a)) (q (w 0x1c0c0718431136a 0x268c51487dd0d3a 0xcdc16686270faa 0x2dea10ac01504a6) (w 0xbcc28f85e10bc6 0x23ec41a89350ae6 0x60c0fb895312be 0x14c416781e109fa)))))) (q (q (q (q (q (w 0x5cc2d98311013a 0x3bc0d98cbd141a 0x13dc11682150542 0x1b7c1d083c302c6) (w 0x1a244f287c70e66 0x2cc0688c15068a 0x57421c8435018a 0x1f74381872d066e)) (q (w 0x28a43ed879713e2 0x111c02087d51346 0x1eac31387d312ba 0x75c09983a9059a) (w 0x276099867d002a 0x22a444e8b8f114d 0x122404e8b3102bb 0x75c09984950926))) (q (q (w 0x5b41e184f682e7 0xcdc69289b513ca 0x85602080250166 0x4ca116c2f102b9) (w 0x5c435242cf8752 0xe841e18b5b09ee 0x854167833713ca 0x111c0128041077a)) (q (w 0x268c4ae8797086a 0x1f4c3ed80b30e06 0x189c3d587dd0faa 0x5cc04e8bff0266) (w 0x85617b87d682e7 0xb3e17880151a19 0xb3c1d4c2f11151 0x3e40d18760859f)))) (q (q (q (w 0x22fc68589610202 0xb3c1f5c8a7126a 0x3140b982cb0cfa 0x75c311809d17fe) (w 0xb3414d409d8266 0x10cc3e041738316 0x1f543ee869d02e6 0x108a1ffc2cd0c4e)) (q (w 0x230227ac1e51146 0x1b2e00a88371536 0x1b2c4fb83c7117d 0x28940d4829304e6) (w 0x1a940b784f70142 0x38c16689b509ea 0x1bc40c5869d0e06 0x28619b80410d0a))) (q (q (w 0x2821e3c32314d1 0x1e5c4f881d7141e 0xcdc60a8a290fb6 0x1040b980d10192) (w 0x1f4c4ae84470f56 0x28f40c587dd0d3a 0x4cc1ff843506a2 0xb3431387d51346)) (q (w 0x286099867d013a 0x6fc07782ab0171 0x2cfc3dd86c90dde 0x83c1138041162e) (w 0x7842ee85d909fe 0x8c0c68ccb162a 0x124424a83bd0032 0x2ffc04e81330916))))) (q (q (q (q (w 0x1f7438187ab0142 0x257422387d50f52 0x4f205cc6270fa6 0x1f2c31c823100f6) (w 0x13fc451847f0242 0xf8460b83ad0816 0x26d4443816d09ee 0x1d34003868d13e2)) (q (w 0xcdc02086910ece 0x227c1e3883a80f7 0x1d603a813d85e2 0x22a440a85fd10a9) (w 0x10c400a80ef00ea 0x5ce00a89c480eb 0x1d20c6ccf91151 0x31460b84f702e2))) (q (q (w 0xcdc02086910e9a 0xd4c1a883bd00f6 0x2e44d18a3d086a 0x1f6c3cb895d088e) (w 0x1c0c15b86d50faa 0x1f4c5ff80b30fba 0x4cc04e80a10c4e 0x229a03ac7ab03ae)) (q (w 0x894542801515ee 0x1ec03a89571936 0x1b5415b870303ae 0x1f6c3cb89f10fba) (w 0xef41a88133147a 0x268c05c843506a6 0x111c020809d0faa 0xcdc31387d312ba)))) (q (q (q (w 0x2845ff87ab0166 0x229a020c1330cfa 0x1d600a86d91722 0x1d41788111117d) (w 0x75c3118015031a 0x19f402082cb0142 0x10042c840418266 0x11ac27d881311f6)) (q (w 0xda411c407597ca 0x2c64424407b91f6 0x2865c7809d916a 0x16d46a3804f03a1) (w 0x19bc33885f70b7a 0x332450840b98c36 0x16f450d41338b3e 0x22d4415861b1416))) (q (q (w 0x12c441741bf802a 0xda467841d79246 0xb6c4e0420f868e 0x8742f681451416) (w 0x181c2b98d530a32 0x350a113c0150b3e 0x13f42d685bd0a5e 0x60c20085210ba6)) (q (w 0x78c0f0839704a6 0x11144da803f0072 0x8c62cf8607066e 0x8e64208b191159) (w 0xd841078cb71271 0x8e4118844d17f2 0xd1425d8337044e 0x11340768c148463)))))))) (q (q (q (q (q (q (q (w 0x3241a3820f075a 0x59a1dec4cf0996 0x2e607f832d0172 0x13ec40984010ea5) (w 0xef421a848917ca 0x11ac47d80b910a6 0x211a1e3c9470976 0x11ac1f0c8b31632)) (q (w 0xec53242398472 0x3054076844d07ff 0x102e26784cb075a 0xcdc1a583510472) (w 0x2c743e0818b0976 0x212a11cc7a90316 0x22da23fc83d120e 0x333423f8b1911ee))) (q (q (w 0x1f041a88c950d12 0x2c743e989f10976 0x189c3ea87a90316 0xcdc11c84c5059a) (w 0x25743ee87030faa 0x34416686270fa6 0xe40f042398192 0xffe1ff844d007e)) (q (w 0x18fc209800d0349 0x284461284fb05fa 0x23c46a888230b3e 0x2520d2c01508d6) (w 0x4b450d8c7f0652 0x25600a80ff0282 0x10441cf805916c5 0xd8404a84a918fe)))) (q (q (q (w 0x17e41ff89b5089a 0x354c28c81830bda 0x3fc303859f0ae6 0x247c414884711de) (w 0xd1c19b81a51166 0x253204ac3450782 0x34c20a0c3ad167a 0x1ec03a41a58266)) (q (w 0x6944a3892908d6 0x24da03ac345066e 0x214a03dc1330142 0x254c099c8bf0172) (w 0xf2403a84c500f6 0x10ec5e68489068a 0x352203ac4bb0872 0x2bd43658a710c36))) (q (q (w 0x354411386ca80f7 0x1ec1de8d291176 0x33c3f384bb066e 0xf1c494407b868a) (w 0x1ec4a98227917e 0x2e3c0df407b866e 0x1ec21a8489044e 0x33c36584bb066e)) (q (w 0x1224118843480f7 0x4cc25d80a1013a 0x1b2c03d84c5097a 0x1d406780d10192) (w 0x1d64f8895d0976 0x109c209804d02cd 0x214c27d831b01fe 0xd140d288bf1252))))) (q (q (q (q (w 0x13621c843b0912 0x34da03dc2f7102d 0x1ee03d8d4901fe 0x140c17b8b271059) (w 0xffc0c1852109fa 0x1dd41078c15089a 0x75c303859f075a 0x33c19b807b1176)) (q (w 0x2541a280c901a2 0xa2403d8489086a 0x32406880cf018a 0x22fc54d883480f7) (w 0x133402680cf00f6 0x1d426184d10992 0x544f8895d0976 0x2e42628852809b))) (q (q (w 0x8e445f83c71252 0x16c406784bb0d96 0x1f6c3aa804d12ba 0x268c02087d30e06) (w 0x189c3ee869d0faa 0x50203ac337059a 0x305403a84c9099a 0x62c58e83ff0b62)) (q (w 0x1c0c0208337009a 0x1ea44d187dd0d3a 0x1d543e9895d0faa 0x13616686270fb6) (w 0x29c203ac3e11255 0x25630d807b863a 0x2e4445c409d916a 0x28600a894b128e)))) (q (q (q (w 0x254c45f8aa71069 0x356449b4133802a 0x69602c81e28283 0x1a420dfc05d072d) (w 0xa5c1a9881904f2 0x62c21c843b0f4a 0x133c4da844c83af 0xd4c13c83e7044f)) (q (w 0xcdc21d829703ae 0x9dc11741d78316 0x11340748680845f 0xf2424f873f0f06) (w 0x8e607486948463 0x189c3ee869d1855 0x58a194c2cd05fb 0xf1e158839f8366))) (q (q (w 0x3bc26783bd089a 0x16ca1f0c0c904ea 0x6cc65e8535046e 0x1f2c648857b08ff) (w 0xe9c1d1847b0b1e 0x1f1c13a8d0f13e2 0x1f2c169875689eb 0x27c450c8535077e)) (q (w 0x76414942d384ea 0xfb423b839705a6 0x9d426983e707c6 0x33c27a82d38f22) (w 0xf84064868d182a 0x11de4ae82751a1e 0x148c182863705b1 0x14d216cc275030a)))))) (q (q (q (q (q (w 0x16c60d98cbd0cca 0x48e09182d90525 0x25741f084770992 0x1b3406782751a1e) (w 0xb6619b80c9000e 0x1134158830f073d 0x9d44ae82d301de 0x3243448c15019e)) (q (w 0xb4c268812285a7 0xb6421a84750296 0x1f544d187030e5a 0x1f4c68787db0eaa) (w 0x1b3460a8789019e 0x10419480c9000e 0x304c3ee869d11b6 0x134166862704ea))) (q (q (w 0x11141e34123866e 0xb662da80de85a7 0x254c4af893f0646 0x18b4149818303ee) (w 0x9d415083bf0f96 0xd1c169844d08fe 0x32544308435068a 0x1f1c09184c10986)) (q (w 0x33c0648c150d12 0x1cb402083370652 0x27c44ae87d51346 0x343c3ee869d11b6) (w 0x189c13a8c130fa6 0x28e2091c04d059a 0x127a0fbc337182a 0x333a169cb3d08ea)))) (q (q (q (w 0x10d41a881f70992 0x62c13a8d0f05a6 0xcdc60a8789019e 0x3254430894c83ef) (w 0x305434481f70982 0x48c0c589a70192 0x9d446d8d0f1826 0x1f4c0208337009a)) (q (w 0x1ea44d187dd0d3a 0x13616686270faa 0xeb2091c6770fcd 0x1a440918cf1044e) (w 0xa5419b827913ca 0x2f3421c849915fe 0x1f4c4ae89a30876 0x189c3ee869d0faa))) (q (q (w 0x95420641f7859a 0x1d940d6839703c6 0x1aec4df836900ba 0x347c45941ad8eea) (w 0x1cf468c86cb124a 0xfc1cb81e306aa 0x133c22680e30072 0x6b41f383e3099a)) (q (w 0xcdc13982770246 0xa5416683ff030a 0x2bfc3ed875503ee 0x10e424c84930912) (w 0x25744d1843b179a 0x1c0c34e87d50fa6 0x34bc16686270fba 0xb3431387dd0d3a))))) (q (q (q (q (w 0x26d469d844c835b 0x16141e5840b13ca 0x1bc42ed84330ca2 0x34414783ff0d0a) (w 0x12aa0fbc3370192 0x1a242058d4d136a 0xcdc06480d107fe 0x10d409182278932)) (q (w 0x1f74381828f03ee 0x2bfc3e9895d0fd2 0xb3431387d51346 0x11ec3e54123835a) (w 0x26d4226820f1922 0x3444ae8337077a 0x32c20fbcd0f0192 0x9de30b85030b6a))) (q (q (w 0xb4e30d831d0cdd 0xc3e31686cb1a3a 0x19f425d839f8ca2 0x19dc0fb83550796) (w 0x1fa419b8c150e86 0x3443ea89a315fe 0xb3431387d30246 0x19ba0fbc1ad0866)) (q (w 0x14842f085e315ea 0x194427e85950d96 0x12ec265847b0f96 0x1aec1de8bd8878f) (w 0x22da23bc0d10eea 0x2bd4169866f0c2e 0x1cec28087cb0c5a 0xe5c29a8355135e)))) (q (q (q (w 0x133c2268039007e 0x11dc1f383e307da 0x3444f884bb066e 0xe7a23bc95d1a1e) (w 0xf1c23b83470796 0x1d543f484bb0282 0x1f544d18aff0fb6 0xffc33b8183068a)) (q (w 0x7dc3ee870312ba 0x189c3e981230866 0x104166804d035a 0x11320a0c04d0cfa) (w 0xf9c26781f781e6 0x305400383ad0d8a 0xe7e06480d1066e 0xf1e1b4805d0729))) (q (q (w 0x954114817902ad 0x1f2c31989bf024e 0xdbc01e81e30da6 0x3b4226803b0086) (w 0xeb437086d112ba 0x134a01ecd0f066e 0x1aec3c5803d0cee 0xadc38183371a9a)) (q (w 0x189c3e98d0f0fba 0xf624c84750926 0x16d405189251241 0x1b7c338808502ea) (w 0x1f2c3698af50d5a 0x26bc29a84890c96 0x133c2268039007e 0xf8c1f783ed099a))))))) (q (q (q (q (q (q (w 0xe7c1e3803d07ce 0x11d424c8227030a 0x343c0a084350926 0x6b406880c90246) (w 0x1adc38180410976 0x1f4c4f8895d0fba 0x13457f87db0eaa 0xb3431387d51346)) (q (w 0x1f2c2cc822e807b 0x11340b184ff1042 0x26d451e83a708f6 0x3242058227073e) (w 0x2c741ff81d701a2 0xcdc01e818b0d2e 0x1f7434e87030082 0x25743ea87a91346))) (q (q (w 0x13416686270fa6 0x48e0d98534807b 0x6ac50c82290455 0x9d40c2808502f6) (w 0xa4c19b86810d56 0x48c1df87cb0c66 0xfb4267839102ea 0x35341f383e307de)) (q (w 0x1cb424984330932 0x1d544f886b70e06 0x1f544d18aff0fb6 0x1a2460a87d31a1e) (w 0xca406486810db6 0x236c19b82751826 0xb3431387dd0d3a 0x268c39684f4824f)))) (q (q (q (w 0x1a7446d80c90d1a 0xca460a86770fba 0x1f543e982751826 0x134a0a0c2cd0c4e) (w 0x20b20d6c7910cfa 0x543378617150e 0x75c543883683af 0x8ec1128301002a)) (q (w 0x6140ed81d902f6 0xb3425d83370526 0xfbc13a869d0e5a 0x1f2c316863307da) (w 0xd541cb8123077e 0xe841f383e307da 0x10d41f08141035a 0x30543a18677024e))) (q (q (w 0x10419b83290192 0x1d544f8895d0e5a 0x268c0268aff0fb6 0x1f7434e88db0faa) (w 0x9d460987d31a1e 0x252401e82cd0c4e 0x1f7434e803d04ea 0x2c4201ec2cd0c4e)) (q (w 0x1362268bf90712 0x49e1aa86910176 0x2aec0a0cacb111d 0x201a0bdccfd140e) (w 0x6b667a889b08d6 0x40407c82f10ec1 0x14940d6814111ca 0xcdc38386f70846))))) (q (q (q (q (w 0x25740bd84d103ee 0x6a419b86bb0d86 0x9c00e84ef03c2 0x1cec09380170006) (w 0x1ae41d686eb0dee 0x257413983370e0e 0xf245e687dd0e06 0x1f544d184390876)) (q (w 0x1bd421141278c4e 0x26d43628027003a 0x113429780bb01e6 0x49c1f383ed099e) (w 0x27c44ae85dd066e 0x268c21d87dd0e06 0x2b1a079c6270faa 0xf8c0df41278dd6))) (q (q (w 0x1d04383835507ce 0x1400083ff024e 0x10ec5e683c901e6 0x1c0c4d187550872) (w 0x189c3ee87d50fb6 0x102079c95d066e 0x4043ce414189de 0xf40a08582835b)) (q (w 0x2efc40f41bf80f2 0xf3409c41d78d96 0x1a3413f83ad05aa 0x2f409d41db8d22) (w 0x2bd40eb81db017b 0x12f427987d7042a 0x1b542c184c50986 0xcdc0df84390ee6)))) (q (q (q (w 0x1e401e80410976 0x89e16a813a83b7 0x75c11380bd1971 0x13cc3eb821515ea) (w 0x160c26284c309de 0x76c21d87730daa 0xf402084bb066e 0x20409c40bd80f2)) (q (w 0x9fc36787070252 0x85457a81d7044e 0x130c25e84f30fae 0x1dcc2c186d5098a) (w 0x2f400181bf0872 0xf402084bb066e 0x1d4494408180f2 0x12ec26084cd099e))) (q (q (w 0x1e401e858280eb 0x1b3c094813a817b 0x2bd40eb822704fe 0x1dcc27986d5042a) (w 0x12f40a087d70872 0x1405e84c50986 0x3cc03c80750102 0x1d601e80410976)) (q (w 0x134432080ff1099 0x167c4a582f90caa 0x5430584bb10ae 0x1f544d184390912) (w 0x252a040c9471172 0x189c05e84c310ae 0x24bc4a388b90102 0xf402084bb1142)))))) (q (q (q (q (q (w 0x6fc3134081802a 0x1d43b487d30872 0x39c34a40758102 0x1d043754081823a) (w 0xfc1cb8b7506aa 0xf9c1f1844d0072 0xfc22640f38002 0x1bac1b4805d16ea)) (q (w 0x407987070eea 0x22a403d888e8253 0x22fa03dc5f105e2 0x5ec03d88a70502) (w 0x9c00e81e10352 0x134c0408691002e 0xafa00bc4bb066e 0xc6c07f89f90bd6))) (q (q (w 0x25cc41d86070caa 0x1344178889d111e 0x237435d878b002e 0x1d541e48129075a) (w 0xcdc3e9895d1a1e 0x10ec5e684390912 0x1f7438187d51346 0x91a03dc6270fb6)) (q (w 0x59c58d82c3009e 0x22fc429831b01fe 0x134403d88a7009f 0xeb446e878b002e) (w 0xf2409484bb0d76 0x268c21d8bcd0872 0x343c3ed87550faa 0x1c0c3e9895d00ea)))) (q (q (q (w 0x10401e86270fba 0x133c2144017866e 0xf40208017099a 0x13bc21c4017817a) (w 0x189c3ea89a300eb 0x130c3eb82cf00f7 0x1043118017098a 0xdbc1dc4017807a)) (q (w 0xf1c0768c3d089a 0x31c0668d0307fe 0x1aec46e86eb0e8e 0x1d8205ec4330e0e) (w 0x4a464141398202 0x1320a0c4cb099e 0x13605986eb0dee 0x50444981290eea))) (q (q (w 0x5ee26584cf004a 0xcdc4da8d250899 0x75e4f281bf804a 0x3fc4b08b090231) (w 0x223a0edc8c110aa 0xbc410ac8a9012a 0x31425d83eb044f 0x1c1c02681be845f)) (q (w 0xcdc01283470252 0x9419b8775009b 0x25840c183fe8477 0x343c49780b71972) (w 0x2574062833703f2 0x91e2f9851883f3 0x2be212ac0c71a05 0xbc444d88a1009a))))) (q (q (q (q (w 0x29c1fb895884ff 0x13ec15d8167066a 0x20ec18d80ff0232 0x1224178889b111e) (w 0x31425d827f086a 0x1f544d187dd0e06 0x1f6c3aa87d312ba 0x133426484d10c4e)) (q (w 0x2bac49f40a7845e 0xc9447d861f009a 0x3fc08c805908d6 0x22fc49488530c1a) (w 0x29c4a388a7126a 0x8bc26884c9099a 0x1f6c381895d0eaa 0x31431387dd0fa6))) (q (q (w 0x1e42c1404d802a 0x5c01e8041009a 0x223c58c883a802f 0x130c26284bb1152) (w 0x131426187d705e2 0xf40208017009b 0x50413e8080802f 0x16b409140818eaa)) (q (w 0x185c338889f100e 0x29e31e8a890646 0x1e1c0b3c6630f95 0x3a413e844d055e) (w 0x22a426683ad0d22 0x8c4040883b014e 0x4a42358895069a 0x12ec19b889b1142)))) (q (q (q (w 0x25743ee87030e5a 0x1f6c3aa87d313e2 0x10e421d83c9179a 0xb2c31387d51346) (w 0xd346778372845f 0x1aec04087470006 0x113412c812911ba 0x1f7438180ef099e)) (q (w 0x1f6c3aa87d312ba 0x10e421d83c9179a 0xb2c31387d51346 0x8c62af85188103) (w 0x59c12cc0e915e5 0xaa4226416784fa 0xd3400e81e106e6 0x59c3e58691004e))) (q (q (w 0x9fe266895d0af6 0x1a44013801d03c1 0xbc411742c39866 0x27541208a84845f) (w 0xf9c22680e31a02 0x1f4c4ae895317ba 0xb3e4948853128e 0x79412b8177026d)) (q (w 0x105c013801d0042 0x59c31b847d0d22 0x6ac0d9857b04fe 0x1b743a386cd0586) (w 0x1c1c35d8705075a 0x4a416784cd11ba 0x2041178947114e 0x10e421d8bcd0792))))))))) (q (q (q (q (q (q (q (w 0x1b54381872d066e 0x25743ea89a30fba 0x189c3ed87550fa6 0x9dc44f40218596) (w 0x58a040c89d1152 0xe6209bc025041e 0x31c10741638032 0xbdc235881d112a)) (q (w 0x126c67641779142 0x22840bb8435017a 0x18ea0bbc3371136 0x1dd405b82590606) (w 0x132c26784d10282 0x944ae80ef089a 0x11341788176845f 0x25743ed875501de))) (q (q (w 0x1c0c3ea89a30fa6 0x132c16586270fba 0x34520bbc021099e 0x1c0c396822f068e) (w 0x1f4c3ed87550fba 0x8be4a382cb0c4e 0x10d405e849b1661 0x251c4538929045e)) (q (w 0xcdc26784cb02ee 0x1f544d187dd0e06 0x1f6c3aa87d312ba 0x2f601082cb0c4e) (w 0x6c40bbc03b16e9 0x6c40bb844c845f 0x5de372868501e2 0xb0c39c81b306e5)))) (q (q (q (w 0xd54376873b045e 0x95e1d183ab0b1e 0x16b42ee8b350ce1 0x9fe0d981230a66) (w 0x2dd40d482f10101 0xda41c486810dc6 0x5dc3c584d304ae 0x227a16ac95d066e)) (q (w 0x29c430b82f985e2 0x12ec16a82590602 0x24c216ac3a9004a 0x2fe4619800704ae) (w 0x111416a81b306de 0xb56012895d066e 0x12ec16a827f0279 0x20ea09ec3a913e2))) (q (q (w 0xe1423882f1014e 0x3cc22680b313ca 0xea409e83a107ce 0x12ec19b84430862) (w 0x29e01289f112ba 0x181c09ec5030461 0x8c644e889f12e6 0x82216ac01512b5)) (q (w 0x5418a4209802a 0xca600a8718862b 0x28da192c0150649 0x54523439f802a) (w 0xf8600a8a1a8757 0x2a1a1f5c0151445 0x5454c43ed802a 0x44600a811087ef))))) (q (q (q (q (w 0x2bba193c015064d 0x5457b440b802a 0xba600a82e888ef 0x1f9223ec01515c5) (w 0x54006447f802a 0x4600a8010801b 0x2bb2009c0150025 0x545b244f3802a)) (q (w 0x13f600a8a0289eb 0x17f2297c0151751 0x5455b457b802a 0x17f600a89e28b1f) (w 0x2bc231cc0151741 0x545c8463b802a 0x198e00a8a9a8c83 0x2a9a332c0151771))) (q (q (w 0x544db4695802a 0x1ab600a8c4c8d57 0x3222361c015192d 0x5452846cd802a) (w 0x5600a8a268d9f 0x2c8c68c820d0e25 0x8bc1dc827b0dce 0x4dc1078c1307fe)) (q (w 0x1c0c39681770e8e 0x943e9895d0fba 0xd141788230845f 0x10d4244822c8463) (w 0x1c0c3968623014e 0x1f4c3ea89a30fba 0xb2c31387db0eaa 0x191c00b8021017a)))) (q (q (q (w 0x29e0ea8041007a 0x1f2a0b1c3c502c5 0x58c61c422d84f6 0xcdc1e3825511ba) (w 0x58c32f825882c7 0x226c450846b112a 0x1f74396843505e2 0x1f6c3aa87d51346)) (q (w 0x5c01082cb0c4e 0x13342648647007a 0x8c40ea8041014e 0x8c60ea8647007a) (w 0x22841d6834715f1 0xcdc16182f11136 0x1334264803d0e06 0x1f743968041014e))) (q (q (w 0x257411881b31956 0x5c16586270fa6 0x228236dc1d50c8e 0x30e412a86dd85e2) (w 0x32ac36d843516a2 0x133411881b31866 0xf40208021014e 0x1f74381872d066e)) (q (w 0x1f4c4ae87d51346 0x191c00b82cb0c4e 0x9ec66240a783aa 0x22a455e889e8463) (w 0x2cdc3e546db9076 0xf417886da8dcf 0x29c26184c50976 0xab2375c1d50082)))))) (q (q (q (q (q (w 0x14cc2d985dd046e 0x8aa299c1b30246 0x111416882b3046a 0xf3435281710a66) (w 0x1b541d683c3068e 0x130c26084c50d6e 0x30e402080a7097a 0x5dc35882c30f8e)) (q (w 0x32ac34086e316ea 0x30cc3e9895d13e2 0x6cc01e83370e5a 0x189c3ee8703004a) (w 0x75432380170596 0x161c6778122846b 0x30cc6558235074a 0x1cb419b86eb0366))) (q (q (w 0x27c44ae87dd0e06 0x5c16586270fa6 0x34a11ac1d50c8e 0x10d21d2cc3316a2) (w 0x1f544d1823509de 0x191c00b82cb0c4e 0x1d40ea8041014e 0xb2c31387d51346)) (q (w 0x1040538647002e 0x1b9c12c407583aa 0xb0c34881ab016e 0x254a053c735004a) (w 0x19f445382358bfa 0x1042618075007a 0x3e40d6453383aa 0x27a456e8cfb035b)))) (q (q (q (w 0x2484140860d0c3e 0x1e4459891f1136 0x166c69a86a28d63 0x83428087bf0f96) (w 0x78c37186ed0dd2 0x174226803f16ea 0x25741ff800506d2 0x140409387ca80bb)) (q (w 0x1741aa873b0e82 0x25741ff8005004a 0x162c23d823a80bb 0xf402080f300ba) (w 0x1f7438181d5002e 0x1f4c4ae87d50fd2 0x10cc31387db0eaa 0x1f2c1c486f880bb))) (q (q (w 0x6fc05980b7089a 0x1f7438181d5007a 0x9431387d312ba 0x1cec28087ca824f) (w 0x49c6188355016e 0xf4020823b08f6 0x1c0c0ea8017066e 0x25743ea89a30fba)) (q (w 0x189c3ed87550fa6 0x26d2093c05d004a 0x22e20dfc3370166 0x12aa0fcc8a103f2) (w 0x10402e8127037e 0x1c0c01281f912ba 0xf431387d30fba 0xe45ba405d83aa))))) (q (q (q (q (w 0x8ee226803f024f 0xd561ff8c3d0772 0x6fc1c4c3730899 0x1e34372874b06aa) (w 0xd1c33b84d30f16 0x10402e83a10746 0x1c0c0ea8017007a 0x189c3e9895d0fba)) (q (w 0xfac679405d804a 0x83469a86a1044a 0x10c5ba81e30dc6 0xffc076844d0076) (w 0x292021c0c50d62 0x1a2469a86a51a32 0x2cc0a381511686 0xc3c3e540a5866e))) (q (q (w 0x31c05b8747067a 0x294226813706e6 0xd1c1e583cd0086 0x133c265817b0786) (w 0x940fc805d09a2 0x10425d83370866 0x1f7435b8703002e 0x1f4c4ae87d50fd2)) (q (w 0x1ac431387db0eaa 0x75401e80c50a66 0x1ba41f3823a8087 0x7e435e86c10d72) (w 0xcdc002800101a6 0x309c5ee400192ba 0x2dc1f38cb50f0e 0xcdc0df8c39089a)))) (q (q (q (w 0xf9c0fb405d92ba 0x1bc437b86bb0d1e 0xc00c80230846 0x44ae833700ba) (w 0x3fc30f83248007 0x22e442689390c1a 0x1ac400188a1125e 0x2f944014003818a)) (q (w 0x2dc32587ca80bb 0x108a052c3371872 0x1b4c05280190046 0x133c3f38d4d0de6) (w 0x1264000800309a2 0x10c21a849d08ea 0x1f543e987031346 0x5c35886270fba))) (q (q (w 0x7540208337007a 0x95a000c533018a 0x3c4094844d06d2 0x75419b803d0082) (w 0x268c3ee87030e5a 0x1d543e9895d0faa 0xe16586270fb6 0x2dd2021c3231689)) (q (w 0xf407182a91a36 0xb2c31387dd0e06 0x84468240a583aa 0x2dd40d5870b0ca2) (w 0x9ec052844d180a 0xeb4371847b0f96 0x1a44340868d077e 0x1f543f480410006))))))) (q (q (q (q (q (q (w 0x1f7438187d312ba 0xcdc01e82cb0c4e 0x346c61d40a583aa 0x3cc22689e501c6) (w 0xf406380a507ce 0x3140ea8041066e 0x1f4c4ae87dd0e06 0xb2c31387db0eaa)) (q (w 0x29601284330002 0xc440fa859b0ca1 0xefc36987350f7a 0x19dc5ee847b0f96) (w 0x2dc61982590356 0x11341f380031872 0xf402080a50ffe 0x1cb429981d5066e))) (q (q (w 0x25743ea87e90fba 0x416586270fa6 0x1942001c0250866 0xc052c5850b16) (w 0xb2c31387d50fd2 0x2a12001c4330002 0x3b619186710b86 0x294c34886d302cd)) (q (w 0x13242668129075a 0x24fc42980ed12a6 0xf40018947114e 0x75402084bb066e) (w 0x1f74381872d00ea 0x1f6c3aa87d312ba 0x9400082cb0c4e 0x1d2c1aa80a68007)))) (q (q (q (w 0x1e343c886e5067a 0x944ae84d30f16 0x3de07b8760804b 0xd1c012867719ed) (w 0x10400183a10746 0x1d40ea8337007a 0x1c0c39687d30a66 0x416586270fba)) (q (w 0xcd412183ea8007 0xbbc41b40258ce2 0x2920a3c025026f 0x51a052c7d50fd2) (w 0x31c0a3c2590602 0x1cb425d8337045e 0x132c26784d10fba 0x10cc02080bd014a))) (q (q (w 0x257400180ef089a 0x416586270fa6 0x5460ea803d0a66 0x54461981a90101) (w 0x2f422680a5045e 0x3bc26884cf0996 0xf402084330006 0x1cb429981d5066e)) (q (w 0x189c3e9895d0fba 0x254a001c0010596 0x3b649f885301da 0xcdc5ee8499114e) (w 0xd520a8c4750976 0x31c066825502c6 0x294c46e86ed0e92 0x1c0c19b803d075a))))) (q (q (q (q (w 0x1d543e9895d0fba 0x268c21a84750fb6 0x75402086270faa 0x59c24d83e882cf) (w 0xf402081510cee 0x10d4299807503aa 0x189c3ea89a30006 0x2020a8c0010596)) (q (w 0x2d4412981a91486 0xf424e87ff1a12 0x1f743818533066e 0x13343ea89a3086a) (w 0x1d541f180030722 0x5441f3844d0fb6 0x1f4c4ae81d50082 0x59e00082cb0c4e))) (q (q (w 0x13340b382cf114d 0xcdc01e81510742 0x10d423a853300ea 0x189c3ea89a30006) (w 0x75402080010596 0x59e319822c82a3 0x646848c3f0731 0x34c0a3808083eb)) (q (w 0x32d40b3870b03ea 0xe940d481b10356 0x1ae435f86d30ec6 0x127424c8d4d1126) (w 0x134426780bd089a 0xcdc01e815101de 0x1c0c39685330976 0x1d543e9895d0fba)))) (q (q (q (w 0xc21a84750fb6 0xb2c31387d51346 0x2060ea80410002 0x2f624e82ef105d) (w 0x10d404088a1128e 0x189c3ea89a30006 0x75401e80010596 0x6b4574400180ea)) (q (w 0xa044f486771256 0xb2c48f889b1166 0x14cc0ea803d00f2 0x60c2e6829c8007) (w 0x94c0ed81dd0ce2 0xf42c983350c1a 0x1f7438180410976 0x20657a81d50c4e))) (q (q (w 0xf404081b503ad 0x1c0c06281d5066e 0x31c3e9895d0fba 0x127421a8345019a) (w 0x20631387d51346 0xdbc0da81270899 0x202093c6e50d0a 0x1e2c02084d30746)) (q (w 0x257406380cd024e 0x189c3ee87030fa6 0x2060ea803d066e 0x3cc093c1bf0899) (w 0x2079c3a107ce 0x10d407985330102 0x3343ea89a3093a 0x1f4c4ae87db0eaa)))))) (q (q (q (q (q (w 0xc31387dd0e06 0x2060ea8041007a 0x223c41d80b91151 0x10425d803d0102) (w 0x2c7c459408183aa 0xc7415c8cc08173 0x2e463882810c36 0xd1c67980f3935e)) (q (w 0xcdc01e808102f6 0x14940ea80410976 0x1f7438185330002 0x1f6c3aa87d312ba) (w 0x1f544d1849d086a 0x20633b80030c4e 0x4dc012c4fd0049 0xcd42fb8a78826f))) (q (q (w 0x22a430d831d05a6 0x20433b8137111e 0x75402084bb007a 0x9fa040c0010a4a) (w 0x95c26941478976 0x14cc0a383e706ce 0x10433b81770f16 0x2d4461c849d086a)) (q (w 0x75401e83370e06 0x1f4c4ae89f11956 0x1cb400081b31866 0x1f544d180810fba) (w 0x8aa0a3c0030c4e 0xf340a4815505a2 0xacc5fc844d0786 0x1b5402080ef0282)))) (q (q (q (w 0x30e43ed87550d6e 0xf419b870316a2 0x1f4c4ae8cab03aa 0x1f7439681b31866) (w 0x2fe44d741498c4e 0x5240a3811901c6 0x19dc5ba843500b2 0x1a0461c86e3093a)) (q (w 0x6cc6198cab16a2 0x75419b803d0102 0x1cb42998001018a 0x1f544d187dd0e06) (w 0xc31387d312ba 0x228405e80a48103 0xf400186270102 0x2fe447d400383aa))) (q (q (w 0x16408c846b01c6 0x32ac34086e316ea 0x1c0c4ae8c3316a2 0x189c3ee87d30e5a) (w 0x5c49482cb0366 0x31400085330006 0x1d40ea8337007a 0xe53386268003)) (q (w 0x1d644d80b91255 0x75402084bb007a 0x1a5440e40818cfa 0x29f409b888f1152) (w 0x299c31387d51346 0x10425d803d0102 0x26ea040c00103aa 0x29608c8059072e))))) (q (q (q (q (w 0x29406d85fd106d 0xf9c1f1844d01c6 0x1f4c4ae833717ba 0x1045e687db0eaa) (w 0x29f421c867d0932 0xb2c31387d51346 0x2132052c0010102 0x2944a5882f0cca)) (q (w 0x268c53e80410976 0x20416586270faa 0x53c12c40a58002 0x32d205cc27d0472) (w 0x104094820f19de 0x1c0c0ea8337007a 0x1d543e9895d0fba 0x2f616586270fb6))) (q (q (w 0x2e405e80251295 0x29407784cf089a 0x1f7439687db0976 0x2f3421d87d312ba) (w 0x268c21c84990082 0x20416586270faa 0x343cf40a58002 0x244096812b017b)) (q (w 0x200c4ea8165083a 0xc8c226806101c6 0x20ec1ef83e71876 0x10425d833717ba) (w 0x1f6c3aa87d312ba 0x228444d82cb0c4e 0x2460ea803d1152 0xd3404880b90281)))) (q (q (w 0x207427d846b112a 0x1264052889b1142 0x10ec5e68a7d0912 0x268c4ae87550872) (w 0x1f4c3ed872d0e06 0xb2c31387dd0faa 0xcdc01e867d0102 0x40ea80410976)) (w 0xb2c03d80208103 0xf40208081002e 0x19dc03dc00103aa 0x103)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36573843416517661319045141),(1,1693477166224711784),(3,1805979735667294212),(5,11274756136),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,9408695262137929769110),(11,3407751859117066822048974518009897),(16,1382810916256480792869005062131247155337568276),(18,17114579125),(20,124521868339641412000743429),(21,1044931881915957381),(26,604186074354943536044875022504),(30,50779349004302458756177961),(32,4464580491881843695657),(33,140203236507807),(34,130868802688602808906743815),(38,4575229431676464971828),(39,76170517805334264900141086),(46,8302034753244933554192),(50,370271081356612996638038617247378606964740),(58,8265141213414830817332),(60,15099961385),(61,38085627898355999381823529),(64,37783396443452342088146985),(73,28413151353713248545513494),(74,140204712902839),(75,51177164312283063796271446449142816774),(78,9408979013656820613174),(80,69277554925622),(83,20742051528419028900425776648166229736723191862600694564560902),(84,860283745827127432),(85,28413151353713248679747604),(87,114358941221000),(94,65894058146388948185825332),(95,15975105562108967944211),(96,7047475985855619735606),(111,1148555359906750654),(118,76170517805311175156351006),(121,569519520132741567068724854838),(123,9297875168512487489660),(136,1499317),(141,10478448742388950343700),(143,2150128559605231334346751075393563),(145,108202919607636518030991401),(146,10404369016175280226331),(147,846777283590564107408849813508),(153,1134976383651856412),(156,9297983254904349687932),(158,1099008066954502340),(162,1148553159809417388),(165,12839492374438441771036),(166,9150620954450769551431),(174,8117378109642684268596),(176,136900472651816),(177,16471875150771037497606640757885323013125966927111701307498514),(179,1860055372157902903),(185,17114202284),(190,1878070870179274802),(191,169880721203220),(192,140204444541154),(198,139646433460276),(201,129757942775889),(202,139101643276316),(203,1044934630963486856),(208,9003056068993060610221),(210,89465565527763906139070502),(221,7261830578286269596025549368918022),(222,10847144907794660253702),(223,1992383480595245744132),(239,92919269867653),(253,1769972931565568044),(256,8781695134059420057773),(258,15975335262184853119017),(259,63170211412009605826904072),(260,12483674284),(263,2150158273491421285300415744196626),(266,9335052399378812026932),(269,130857454665901),(275,1139532759971577908),(280,124833028297921365044289574),(282,138550612836476),(284,129660504134863273490284563),(291,9261364533069216522436),(295,9408839381174497566870),(298,262471398990104467994314973190),(300,11437373172956122243091),(307,1116994974048518160),(315,140203236565158),(321,125906229469331),(334,73753035317174659844440212),(347,3547423),(349,104465886920854),(353,4560924392418039826201839283701726798888091654),(359,4204033504625218063432583178652364539049820190),(361,140204511576247),(362,17114325164),(363,139103522553884),(364,140204511649982),(368,12654934852911363571720),(370,9187550532977523703905),(372,16980025518),(380,139103656788020),(382,4464580470988975022100),(394,12819202207),(395,1491011),(399,16710795336),(403,140200551833772),(404,1040435979809554582),(409,1540282755446136851),(411,67),(415,108311694327940),(416,109411205955716),(417,124804368744580),(420,99135754586074471910154310),(427,11953940565911115702276),(431,954875284611965060),(440,212949263467218831024366600196),(442,9408884439714182586569),(443,8781695141207319584934),(444,968384434159108228),(447,963883583378350214),(448,1035941177416278150),(449,1035945575462789254),(452,846849518089026347398854787078),(463,11812462749),(468,139654956302388),(469,9298230997419579277484),(470,15053020595190753755202),(472,112709740839044),(474,119989023840511190087385094),(475,113809252466820),(476,54172044679000361373051270024059551785),(477,120406322233476),(478,465523892145832307759323987083322233970709),(479,224307217989731),(483,99135754523020228232028167),(496,16979968157),(498,13208337187768711651407),(501,1482926),(502,1425565),(506,9372008966515296960686),(507,12282364061),(511,846840451219166201878174531591),(517,11812569247),(519,76169005032684441536217118),(523,2576128491667288936085707345477676),(532,4649138005708783386654),(533,9076798001594171441302),(534,9408839397120100843670),(535,1144013269788008500),(539,28413151353713249686683668),(542,2535603288354815964802786294906900),(544,9003002017000365129797),(551,15643410979491829702687),(552,616568497283720817802066059390),(554,122608969900183),(561,732897077100375133605813624840),(571,2072750),(574,1148518522441531542),(575,1148518522240204950),(578,9003074085041173471396),(579,9408852908469007302810),(626,140201625632927),(627,1148557009039925461),(630,1040432131183288470),(633,140204243271857),(634,140204243140780),(636,13208337187768711503919),(638,17114325173),(649,59488956659663841742907523725196075044),(654,1062977070777794724),(657,231981141728482844655400983932343267865469223761395716),(663,140204713099454),(667,9408965505607322230962),(668,299612925304862034143996067876),(672,1071984270166769830),(674,17114800357),(690,1071983720276615337),(701,12148007057),(704,9150634525732254580777),(705,123153624596532),(710,14610298722576975142956),(711,1523889),(712,99135754491495030974652433),(718,1639378441399271468),(725,1135037413527748780),(728,487335859591744087494906015037827869745193),(729,1648386740299874350),(739,1144045712428351662),(751,1121532105357426716),(766,2089141),(777,136905774579798),(788,107606942200102012205047885),(796,17114652849),(797,2072759),(800,17114833079),(817,1499293),(818,140202632011933),(824,140203706269886),(825,8486322015906839584791),(832,1751936540138848260),(833,1121531005711491109),(834,1769950938648330244),(835,130857722839121),(836,1787965337157812228),(837,128450951049373550557331463),(838,1823994134176776196),(840,1842008532686258180),(841,9924825742699498405954),(842,17114259613),(843,1878069770868924493),(844,255044061059611542803102113814),(845,3383607),(846,3547445),(847,93091014604860055328292869),(852,3252489),(853,12483698857),(854,77078319204407881946759340),(855,3285261),(857,27038962371686654977385556949101292786752914767876),(858,3350799),(859,3547409),(860,14352044320389790793794),(861,14499618272979467206722),(863,3252501),(865,77078245480485829779841196),(867,139104663568468),(868,3186971),(869,139646432886812),(870,71939646596761015184359593),(871,1040433780048076967),(872,3350811),(874,3547421),(875,16783410208714565355257269412828520470),(876,1116992775226073129),(877,76472749255711231345852446),(878,16979419188),(880,3350817),(889,3252519),(895,3481897),(896,4949492321115697447288962570092712),(897,3547433),(899,14942340130748496445506),(900,1783483730447679532),(901,1819512527466643500),(903,13208413748962578186278),(904,1148555360644874430),(907,127005338443912),(910,2531625),(913,6896266878941755315403101130768388),(914,9187541525778134745284),(918,3547447),(919,229256362475570),(922,3350847),(923,756685010740740136),(930,3187055),(932,3252551),(937,99135754491495030840434705),(938,3514697),(939,15053110685878018850874),(940,1026940575633997924),(941,12101681162682389569606),(942,900800198816596040),(943,954843394345042004),(944,1134987379439861884),(949,1116992766971650089),(950,100616455315606),(952,37782658488106155097006109),(956,1148557005482770607),(958,257522661221262928768196198422),(960,1143994578694602878),(967,963850593599782998),(971,3514721),(972,1035908187637710950),(974,1008886589873487968),(976,12618036868861838041110),(977,31133566489239492302766102),(980,3416421),(981,4464580491881843458070),(983,31435797966661148203360264),(984,2231322579063421455341686649856038),(986,3481959),(987,1148545462221480112),(988,56829324605287432133439569433671221335),(992,126034354072493372568150057),(993,1765480330611507246),(994,1026930674324283433),(996,51177427936562260286568372912638820358),(997,227057339220018),(998,1117012568181407864),(999,1116993323036344440),(1000,8560329705973257527465),(1003,9297726534876007923742),(1004,3088743),(1007,12654745688531666354198),(1008,574473093641759578005508784260),(1009,93696437038111870624899103),(1012,3416445),(1013,140203236188335),(1014,1535796200598241372),(1015,3383679),(1016,484579372508127609298420768501293839138852),(1022,711654512695975969),(1023,215421516141055859897210675204),(1024,74357424264358147300638888),(1026,1062977069301235887),(1027,8486403092793753395252),(1031,9408852905719624155286),(1040,4464598511229094789156),(1048,954875284611965065),(1055,140200014823574),(1063,119989097627488584571437060),(1068,140203236368585),(1069,1139538264174731440),(1070,13208364209366676987945),(1071,1035953266741813289),(1072,123314344747336099095494722),(1073,881444743842984925567394422825),(1074,1035937876733272169),(1075,4464575992129231691817),(1076,1932097572160577565),(1077,1032544755960121346228140548133),(1078,1030043190745809848436311908425),(1079,1391665616876118045),(1083,1148547662855143593),(1097,122407650373614628820762655),(1109,16711983287),(1121,139104933036264),(1122,9371972920119111884869),(1124,9371972920119112179817),(1126,8412616117600708796470),(1128,8412670170691841892436),(1129,139104933036263),(1130,8412616116501197168692),(1131,136905708339429),(1132,9298185943824139755625),(1133,93091752605228492617228293),(1134,2515281263158786803703400460992540),(1136,140204511650014),(1140,9408879935012627415209),(1163,9335083949871347564708),(1170,9408852908459140825104),(1181,4549814825290597219311190835733957231352758278),(1186,31058303734153268455932658215818346623107611017220),(1188,11363649243757330972713),(1194,1540287703718486089),(1195,1540287703919812687),(1198,3383639),(1199,9297978755151536250903),(1201,1071984270166614182),(1202,140203706269907),(1203,11437260579666835972118),(1204,93694961032856553415680031),(1205,207263646646292),(1206,1035937873579024425),(1207,1148555360443285679),(1208,1540278906014588959),(1209,1067452076055625780),(1210,1067469668241670228),(1212,134702322122872),(1213,139104932896988),(1214,136352931709012),(1215,8053751880),(1216,16710893640),(1217,8053850184),(1218,98961684234292),(1219,2810197),(1220,311994441502525245713119985710),(1221,1148505326489878670),(1222,92365419872296),(1223,12654903335411828523040),(1224,188571948974100),(1225,3468379745758919294996),(1226,6443139144),(1227,6443155528),(1228,1148555360644874399),(1229,2941271),(1230,2548021),(1231,1148518521434792086),(1232,9408947485158277374102),(1233,3416405),(1234,15200554017583746646048),(1235,11363739315200122454036),(1237,968378385771675798),(1238,1950089428668424228),(1239,139646433230920),(1240,267915721859054334295245677776965804546315922719162372),(1241,8412724170455587283040),(1244,98964100153396),(1246,136905640345652),(1247,262470492037476332793191841836),(1249,1148557009039982768),(1251,1148547662922252463),(1252,9408979015856314253487),(1253,17114202271),(1254,1148534465023868958),(1255,3088693),(1256,140204578824369),(1257,855784545856962695),(1259,17114202287),(1260,3416373),(1261,1116972980930379896),(1262,29319587324378007657021469),(1263,25692182676235614008147988),(1264,8053768264),(1266,247610980104290664207699984388),(1267,31435797993682745161973780),(1268,125906229543045),(1269,3514709),(1270,140204444647656),(1271,127554691563656),(1272,3383655),(1273,74961665921338910543364244),(1274,1139541563179573424),(1276,139104060407987),(1277,1044930232648499336),(1278,1556649),(1279,1071984266475577509),(1280,1071967223843987592),(1282,110512261349512),(1284,140204176162999),(1285,1148557009711120606),(1286,7261870192367526539034915118637094),(1287,1387139475247112228),(1289,136904768413877),(1290,1540300898059345990),(1291,136905574121655),(1292,11437260579666835972134),(1294,139104933036201),(1295,75566866777478066511241399),(1296,3514711),(1300,1531277205324603421),(1301,107598124629397786098835497),(1302,12282364079),(1303,139654687866976),(1304,140204578291884),(1305,12654718666383810674710),(1306,130857454403693),(1309,114360551874702),(1310,1531279404817883209),(1311,136905708339381),(1312,38386973832974677473402909),(1314,130857723297873),(1316,8412616116498780954676),(1317,8412616117598292582454),(1318,1144050653183541345),(1319,130870057148278909912268808),(1321,14610298737421724516418),(1322,117571947095157761389420610),(1323,267426484283635815526437519368),(1324,3481929),(1325,1531277205324800068),(1326,1531277205324406804),(1327,102767992528886347565015060),(1328,1544763812601954324),(1329,26296719373020322945351702),(1331,15100870713),(1332,140204712976574),(1333,11437233557519181594646),(1334,1121527164602982497),(1335,136905574121703),(1337,38386604821515515600355359),(1338,130857454641328),(1339,9933226007),(1340,74357424264358147099336872),(1341,7748766872050519959116362566647870),(1342,1531292598487195668),(1343,16712106215),(1344,9372062948129113825311),(1345,3468402264857574031380),(1346,12148129916),(1349,999898631535157302),(1350,1107994922022486151),(1351,12654934849062871531528),(1352,31133234447846165530722324),(1353,1556655),(1354,257522661221276439567078309910),(1355,15643401971192929099805),(1358,6247291673463565650618358855802900),(1359,17614157418716658088526419101206233092),(1360,12581165904211053658180),(1361,1121524412534292534),(1362,102767107193235758475804692),(1364,9371765743541136334889),(1365,31133566520768538924982345),(1366,9372081014208897974367),(1367,1107986125592780823),(1368,3481957),(1369,12752117927),(1370,1071982620496699568),(1372,1697908742404227094),(1375,819750800968704151),(1376,108202919607636519171989542),(1377,386578382959305069783817477890380000296977),(1378,15839396015),(1381,100067705847862),(1382,9076843046387410083975),(1383,136351589564536),(1384,9298185943824139460677),(1385,487343506729484181095382454188539709521961),(1386,855771350442295391),(1387,1148555360443285615),(1388,1035941177416278159),(1389,13208364209916567396390),(1390,1098977826827509908),(1391,999899734335545494),(1392,12282355862),(1394,255046176864326375480163336233),(1395,13208332683068834390054),(1396,140200014946454),(1402,105011816611870),(1405,1135006070667681844),(1406,9076870068535266418886),(1407,1531292598487392285),(1408,138550546129052),(1409,77078171589914098054824056),(1410,136905574113509),(1413,108202698242201285109932073),(1414,93693817303195486557224967),(1415,1144034165945630846),(1417,227055460081686),(1418,107598382910851807147368453),(1424,13208337187766832357414),(1426,93693817303195487094300710),(1427,13208337187768711176199),(1428,13208337187768912715823),(1429,626472924513729498758143181000),(1430,108202698242201286787850313),(1431,138550612819996),(1432,12147720220),(1433,9298163434072474353694),(1436,1148545463832150192),(1437,13134568226422474448964),(1438,13134550210374026240036),(1440,12147720299),(1442,140203236507838),(1443,10067443733),(1444,1148544913740849353),(1445,13135104156977221902372),(1446,7221164292126739278796507256168516),(1447,107599010100150315084259364),(1449,3088713),(1450,47525620721578901624694724067850338318),(1451,76171551115762207072157726),(1454,9076843046387410460847),(1455,981902380337037398),(1456,136905573720233),(1459,940942028867007175288410570788),(1461,13208332683068297371689),(1462,2109620692288900960889202582781972),(1463,12987449133546267705376),(1464,1148554809681100897),(1465,1148536114761842847),(1467,609136625549358428175966994566),(1468,140204712829133),(1470,107599010100150317097787465),(1471,1693419987123232809),(1472,196269000269892),(1473,4706088535477877643381044008779910),(1474,9408911464059450671280),(1475,1107986125593895081),(1476,108202919607636520111628361),(1477,1040457421293019305),(1478,1556529),(1479,140204712960220),(1481,123706333118504),(1482,1134999473597915176),(1483,1044961021591658672),(1484,1932094823381630996),(1485,309517654655852345189688967188),(1486,1693419987324559413),(1487,11812593831),(1489,1950149351917895700),(1490,1134999473195065384),(1491,1144039664711049316),(1493,37480722203628425615786021),(1494,980480550969046753614878007362),(1495,1144006672718241832),(1496,272378244514564324466885181462),(1497,1540282755446136863),(1498,11732696745459447185438),(1499,1044935730206638215),(1501,1878054376632131613),(1502,31435871794169839217836052),(1504,17114177695),(1505,227054990180374),(1506,15200585535083281694728),(1507,1062977070509400240),(1508,32644834507279763442794516),(1509,12544240884268099248148),(1511,1144052852273913953),(1512,3088695),(1513,981901280825409620),(1514,13490266278),(1515,1535758262816096276),(1517,140202632265903),(1518,2555846082366163931527589801771038),(1519,1950089428534181908),(1520,3136252768095167725588),(1521,127555094257828),(1522,123709958094993),(1523,77078097838972647616594086),(1524,1148548761964372158),(1525,140202833731774),(1526,11363577186163293044765),(1527,1387190602604912690),(1528,1040435979809603750),(1529,9408911461862038323398),(1530,140201759989950),(1531,1067452079008948356),(1532,1540287703248609302),(1533,123709958094929),(1534,17114144927),(1536,12544348975607361216585),(1537,1148548761964232863),(1539,4501446937538495660052),(1540,1148545463832068262),(1541,2576128490155799620174094440783916),(1542,16712122597),(1543,887308094182588581),(1544,1441855),(1545,13909236875534600126471),(1546,15089819494550180372486),(1548,170980367065110),(1549,28412966773666577981546527),(1550,17114800359),(1551,1044931881915957383),(1552,127554691580039),(1553,1693419985244168233),(1554,139105000005852),(1556,1878068121399910453),(1557,1387139475247112212),(1559,31133566520765789206003734),(1561,11437373169657520111635),(1562,1531292599292960788),(1563,107598235323386772274618404),(1564,19949194611137382822494212),(1565,103375259109585343207776264),(1568,140200484135007),(1569,36573732709031619284246550),(1570,136905708437673),(1571,1067469673342738564),(1572,1144031961485680726),(1573,1144052858179297366),(1575,17114259625),(1576,1144031963700273247),(1577,1076477972109123718),(1578,4990047236500344315685013342699654),(1579,40878466961410820634091620507504132230),(1580,123159597981865),(1581,1144052852139696225),(1582,1135006620222169185),(1583,139654889152609),(1584,1144052860461187169),(1585,1144037459044016224),(1586,1135030259923492960),(1587,123709957972125),(1588,14295171158),(1589,1044935730676441223),(1590,16710811732),(1591,14905428604010761609222),(1592,123707272527926),(1593,1540282755445940231),(1594,9298059812248247607377),(1595,56494339979131811298546385280551002118),(1596,1121530463204130870),(1597,139104932520105),(1598,136905774579814),(1599,1008926177124515936),(1600,1139541563179376841),(1601,262470492037476332790507159556),(1602,99135754568063921825587268),(1603,9335097462319765594288),(1605,1108003718585311410),(1606,118211661512887),(1607,1540300897388191817),(1608,2028486098790218399601680219283477),(1610,119687567288493311217205314),(1612,17614096571487847391846150224063021060),(1614,16711999669),(1615,13909313449923613081608),(1616,484616593549198387544603745687694238883908),(1617,487335859470047153388454588490772243734566),(1618,963883583378350231),(1619,229254349103124),(1620,207264116547604),(1621,1540287703248461831),(1622,255044061059611542803102113823),(1623,963883583378350217),(1625,1860043277261791305),(1626,2150187984958800258232302042628102),(1627,140203236565190),(1629,1148553159809417373),(1630,93695551328666912121331753),(1631,10957820874135855079465),(1632,74357424264358147099312296),(1633,118210252169382),(1635,1387141124581662756),(1637,107598235323386772274356229),(1638,108203325431501441642864647),(1640,140203706269759),(1641,9371513498529281253445),(1642,12282364063),(1643,8412728707041838407749),(1645,1873563972419379253),(1646,144296839210555928168030771995941166981159),(1647,8412728706489465217076),(1648,2427757313529580100090913738253577335849842097146927906857),(1649,123157449801756),(1650,68912313875741570568192028),(1652,1139536613766406320),(1653,1148553157192073366),(1655,221502997050040155056564727992885249834809685857943558),(1659,138546787385416),(1660,139650124464252),(1661,1107986125593870486),(1663,1148556455256752158),(1671,27716837426),(1673,945896811412457682159788343342),(1674,138553565610056),(1677,10067542025),(1679,140200014921878),(1680,138546988916843),(1681,37726427255218218923819748748294928732881879736326),(1688,139103522553910),(1689,11363649243757465215017),(1692,11363446580124630491177),(1694,28318010464897041616727438137292993056726893772804),(1695,139103254085686),(1700,139100435169308),(1701,1076464776828543126),(1702,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c0408021002d 0xf4020800100f6 0x2384079400183aa 0x143c3288cd30c5a) (w 0xcdc529868907fe 0x1a5c3f487dd0e06 0x337c51e87d312ba 0x189c3ea89a3086a)) (q (w 0x4282807514ce 0x75401e80410976 0xffc4a28126802f 0x1944079850f0a4a) (w 0xcdc00b84cb08f6 0x1f7438180cd018e 0x1f4c4ae86970fd2 0x268c21a8cdf147a))) (q (q (w 0x1d453386270faa 0x4282867d0cee 0x75401e80410976 0x2bd45c681e2802f) (w 0x11340df803f0072 0x257400b83e7099e 0x189c3ee87d30e06 0x19f433b807514ce)) (q (w 0x10425d803d019a 0x17dc56e401783aa 0x19ac18e80c10bc6 0x3cc2da86170ce2) (w 0x268c51e843519be 0x1b2c53386270faa 0x5c33e867700ea 0x10425d803d018a)))) (q (q (q (w 0x5e000850503aa 0x19dc3ea800300e9 0x5c21c867d1346 0x75402084bb007a) (w 0x5e671889a8007 0x33440bc808d02ad 0x1741f582250b7a 0x845fd87528043)) (q (w 0x32d45ee86b50dc2 0x2d422683e71276 0x12ec19b80050166 0xadc24c804108ea) (w 0x1f4c4ae89a30fba 0x19dc36587db0eaa 0x10cc327851109fe 0x299c31387d50f52))) (q (q (w 0x1224249849d002e 0x75401e80010006 0xe405189248043 0x133c0428175089a) (w 0x1b7c1f383e307de 0x1afc1e386b90d5e 0x34c61c86bd0d82 0x2c5428b81870042)) (q (w 0x10cc33b864f0d96 0x12640208475066e 0x1f543d487dd0d6e 0x1f6c3aa87d312ba) (w 0x127400b8a670c4e 0x400184890926 0x3392010c1d5007a 0x268c010843b0696))))) (q (q (q (q (w 0x5c53386270faa 0x14140018493093a 0xe00081d5007a 0xc4508d211515) (w 0x75402084bb007a 0x142432840038c8e 0x132c23d84c9014e 0x30cc0d98cb51276)) (q (w 0x1f4c1658337000a 0x1fa43ee87030e5a 0x10d451e84390d2e 0xc5bf87d51346) (w 0x5e02083e70002 0xacc0c3858d03c5 0x6c41ff803b04f6 0x34c61c86bf1826))) (q (q (w 0xd4c3ff844d002e 0xcdc01e8439086a 0x1c0c39682cb03aa 0x25743ea89a30fba) (w 0x40018b7f0fa6 0x26fc1818bdc802f 0x61c5a740219816 0xf9c65a834b0042)) (q (w 0x96422681ab0366 0xcdc00280e91866 0x1ea43ee872d0596 0x1f4c4ae87d50d2e) (w 0x124c000800316fe 0x339201cc04108ea 0x75401e85050926 0xfe000834b002e)))) (q (q (q (w 0x5c3d4864f0a2d 0xc5bf87d5007e 0x295435e40758002 0x8c3ff80d3089a) (w 0xe401f843b00ea 0xf4020801708ea 0x1a5c4d181d5066e 0x2dfc3e9895d0faa)) (q (w 0x14e200bc0010006 0x59c35987090356 0x1f4c16585090b32 0x1a245bf87dd0e06) (w 0xb2c1ff8b67066e 0x1fa43d487dd0e06 0x2dfc3e9895d0faa 0x294c23d86508047))) (q (q (w 0x10434b87e90a1e 0x33401183370d12 0x28f421a8a7d018e 0x12745bf87d51346) (w 0xe60018001002e 0x176c156822919c1 0x6ac24e82cb0ca2 0xe41f3844d01c6)) (q (w 0x10419b86890e12 0x25743ee87030e5a 0x14340b38187018a 0x334011850f0fa6) (w 0x10d451e8a7d018e 0x1fa400b849d1346 0x40018b7f0faa 0x304c2ed86508073)))))) (q (q (q (q (q (w 0x334011850f0072 0x29f451e8435018e 0x268c1658017093a 0xc5bf87d50fd2) (w 0x127432840178002 0x162c45082ef105e 0x75401e80170b0a 0xc5bf87d50fd2)) (q (w 0x1342c140038002 0x75401e804100f2 0x89c09940178006 0x102403281e48047) (w 0x61c41087f10426 0x2b6c0d78cdd011e 0x5d439786610c6e 0x1ad4370876309fe))) (q (q (w 0xeb435c8cb50d52 0x8c26884c914a6 0x2cc22683e7009a 0x27c421c80c7016e) (w 0x1adc4d187a912ba 0x1f743ea87d30e06 0xf400280170c4e 0x75402084bb066e)) (q (w 0xd441a583530006 0x1fac49f40238002 0xe61788a85117e 0xe401fc215114d) (w 0x294c3448ccd031a 0xcdc21484cf0996 0x103a01cc04d0976 0xbc445f8aad01fe)))) (q (q (q (w 0x1a24666858319be 0x134426484cd14a6 0x8c02680390cae 0x104221835306a2) (w 0x14140ea8337007a 0x1f4c4f880030002 0x268c21a80170c4e 0x5e00b86270faa)) (q (w 0x1407489b10711 0xee4114870a8047 0x113413d82b3030e 0x304c0d883ff199a) (w 0x1d24011868901e2 0x130425e8c950e0e 0x1f74381872d0596 0x2dfc3e989f112ba))) (q (q (w 0x13636d88a68047 0x132c26480659662 0x11340d983e7196a 0x140748c33018e) (w 0x1616584bb066e 0x6cc1188bb51945 0x27c416584ff10ba 0x13417880ec80eb)) (q (w 0x1cb43e984bb00ea 0x294a026cb7f0fba 0x1ccc02684cf0996 0x13203dc351066e) (w 0x840fd84cb0e62 0x61c1f383b90452 0x3334226827b0566 0x3c460981b107fe))))) (q (q (q (q (w 0xb2c03d87490d12 0x8c00289f10e06 0x10d41a8833706a6 0x1f544d18439147a) (w 0x1f7439687d312ba 0xc00b800116fe 0x860ea8041007a 0xacc0c38309082d)) (q (w 0x304c0d883ff04f6 0x294c344802381e2 0x1401084c9099a 0x28f421a835306a2) (w 0x1c0c4d1895d0872 0x1f743ea87d30e5a 0x10400b82cb16fe 0x40ea8337007a))) (q (q (w 0x2cc410a40058006 0x131426184950fae 0x33401c40178976 0x335c24d843b018e) (w 0x268c4f8803f1662 0x299c31387d50fa6 0x1400b84bb0b06 0xf400085050006)) (q (w 0x13a00bc1d50082 0x2b8423b402185e2 0x223c41d80ff0073 0x5c2688021114e) (w 0x75402084bb007a 0x1d403240178006 0x130c24a88610e6a 0xcdc01e84c50982)))) (q (q (q (w 0x10400280030976 0x1f7439687d303aa 0x86000801716fe 0xda401fc2550875) (w 0x113423588fb15a2 0xbc416780ef099e 0x141419b8b310936 0x1f544d1804108ea)) (q (w 0x5c5bf87d312ba 0x1401085830002 0x1360ea803d0006 0x2254524875300b9) (w 0x13427d846b0802 0x1d5428280410976 0x400b8b7f0fb6 0x1424480210b06))) (q (q (w 0x1360ea803d0006 0x335c21d802304a9 0x24a417788350936 0x140018505066e) (w 0x1f74381872d0596 0x1f4c4ae87d51346 0x1334000801716fe 0xbc40108041009a)) (q (w 0x23740ec8b3c8047 0x2a940b182551866 0x225452483c70732 0x226c27d846b0802) (w 0x12ec19b803d0046 0x11d424480030a0a 0x1f7439682cb000a 0x1d543ea87a91346))))))) (q (q (q (q (q (q (w 0x400b8b7f0fb6 0x10402684cd0042 0x4c3b0400183aa 0x4c0088798800b) (w 0xf436e4017801a 0xc000894703aa 0xe2de83ea8003 0x2fa010c26d19a9)) (q (w 0x45d24023823a 0x19f45fe8852807b 0xb24609403d807a 0x199440d404184ea) (w 0x13641c8871019e 0x1f54027c9a31479 0x2bd42358b9d1082 0x272c19a88471076))) (q (q (w 0x12ec000804d04da 0x20ea01ec03d0bfa 0x2bd44fe404d97fa 0x189c005804d173a) (w 0x10e44d187d50002 0xe4201ec5fd007a 0x305202ec3e707c6 0xbb420540658082)) (q (w 0x4446807584da 0x1f545ce86ca80f7 0x11ac47e8a3d1346 0x33544604081819e) (w 0x268c3ea826d173a 0x1ec45480810872 0x254c42a867d1256 0xf6000803d111a)))) (q (q (q (w 0x15fc0cb80030755 0xcd2001c26d00ee 0x96c1f5407b89fa 0x104439407b80f6) (w 0xeb440d8c150d2a 0x268c34b843915fe 0x222c43886270faa 0x21619b80010016)) (q (w 0x23e19a82f305a9 0x28e414809184da 0xc7419a40a5819e 0x2e7413688b3014f) (w 0x29421c89a30faa 0x268c66d40a59136 0x2d64c38bf88167 0x223c44f843501de))) (q (q (w 0x28f205bccdf112a 0x208c40f80b38166 0x88c43b80b7019e 0x9b428283ed05aa) (w 0x9b419a8321063a 0x2e6052846b014a 0x2dc5cd859510ed 0x10f205bc50519be)) (q (w 0x2a7432485150516 0x2e7452580bf9736 0x11ac19a831d016e 0x2ac43ea862704da) (w 0x1dcc3b789a30d3a 0x141405280b90872 0x2cc47d40a5898a 0x24a4067846b0266))))) (q (q (q (q (w 0x191413182fe8167 0xb4c09880b7866a 0x2e7445f8133063a 0x2cc21c89a30faa) (w 0x9404280a5114e 0x131426784cb0976 0x15ac4a04085807a 0x9344ae8bf90756)) (q (w 0x23041f5876901de 0x4441768a3d066a 0x141423588fd04da 0x2fa052c001111a) (w 0x1f542358627118a 0x1dbc4d1869d1562 0x22a404084390ee6 0x2144a9892b014a))) (q (q (w 0xf601e84c50a0a 0x6742ba860d0539 0x2ce0e083ea810b 0x2e600980110179) (w 0x21e2012c4bb0049 0xef405ec87f08d6 0x12ec3328839098a 0x21c4067881b066e)) (q (w 0x10e421a8025017f 0x1f543e989a312ba 0x4005888d0c4e 0x31e1a280848183) (w 0x7a443b806703a5 0x66c2d180cd83e2 0x9b444e857505aa 0x332069c321063a)))) (q (q (q (w 0x3360cd85a30aea 0x9b41f682d51056 0x34c0678321063a 0x304012826d066a) (w 0x168c28e40ed807a 0xfaa079c5750336 0x25a2093c19d17c6 0x4de3ee81298e5a)) (q (w 0xe7c5ce82c910aa 0x22a406788370d96 0x15d419a8301024e 0xf4076893704da) (w 0x34c19a40ed8182 0x22d20a0c07b04da 0xc7419082d5019a 0x5045ce826d066a))) (q (q (w 0x33621c89a30faa 0x175c1a28059040d 0x168c0a0c0f303e2 0x230433182ff0336) (w 0x49c16d88a9173a 0x24ac235833511fa 0x24dc33e857504da 0x268c3ea80cd12a6)) (q (w 0xf406080ed0872 0x186c07f89a0807b 0x186c18e81448183 0xd7c03681f0819b) (w 0x51e17386aa81db 0xb9c16a86ab0669 0xbc405f414985ea 0x268c4ae8439086a)))))) (q (q (q (q (q (w 0x2c31387d50fa6 0x2fe01e81490002 0x33c0a7c2f7106d 0x23020a8c2f11152) (w 0x1aac51641558c76 0x23040abc2e708ee 0xbc44548b9d02c7 0x54421c89a30faa)) (q (w 0xf400080bf111a 0x2fe1978bda807b 0x120b3cb270375 0x6f2002c00d0022) (w 0xda422641758a5a 0x5ee27f851482ef 0x1d6a0c3c32f049d 0x16b4338418d8802))) (q (q (w 0x5de0788176832f 0x1cda0d6c4ef0079 0x244438406f80de 0xf424e881d0002) (w 0x52445341af804a 0x443881af036b 0x268c4364025804a 0x6ee08089d2835f)) (q (w 0x36606a80d90f39 0x20a4000809110fd 0x6fe01e8493093a 0x1a2412c81250471) (w 0x19414b843b004e 0x1f6c164804104ea 0x268c3ee869d0e5a 0x20d2092c6d10faa)))) (q (q (q (w 0x305421d41d78292 0x2f7426983c90f22 0x4943c241db88ea 0x11d40ed814b0f12) (w 0x4963ea89a30082 0x6b443f81491251 0x207a0a5c001037e 0x206a0d6c8730122)) (q (w 0x6b404881bf8d2a 0x2dc16941e58002 0x191c0f280b7863a 0x6fc25d80250512) (w 0x4ca0f2c001035a 0x40d681e5012a 0xec0ed41e58976 0x268c02e83990722))) (q (q (w 0x76e3ed87550faa 0x21ca0fac149117d 0x2da0fbc88b012a 0x40fb81f5012a) (w 0x9409882890976 0x25601e81e5093a 0x1a740ed84330529 0xc1c63740b78fba)) (q (w 0x25a444982b117f2 0x100443c80b701de 0x122400084fb08d6 0x9d402082c909d6) (w 0x1f4c4ae87dd0e5a 0xa8418b8499173a 0x12ec01e8025012a 0x25c0ed40b78296))))) (q (q (q (q (w 0x2e743ee869d0592 0xa8418b8bdd07c6 0x208a04bc49908ea 0x11ac04b81db8122) (w 0x11d45ee83e7089a 0x1f4c4ae804109d6 0xa8418b8499173a 0x52c01e8025012a)) (q (w 0x19414a40b7816e 0xb2423a84cf075a 0x1a74150831704ea 0x79624c8b9d0fba) (w 0x9404a803d016e 0x1bc40ba87ca816f 0x32403286850eae 0xc0c1e4843b01a2))) (q (q (w 0x2374158844d060e 0x49426780ef12d2 0xf423a8001016e 0x104164814b09d6) (w 0x1cb4150831704ea 0x25743ea89a30fba 0x9404a8b9d0fa6 0x9d43ee869d17da)) (q (w 0x9404a8b9d0592 0xf424e86ca804b 0x25c4d74095804a 0x2f744ae83e7089a) (w 0x2e7402081e50fa6 0x126423a82ef1152 0xf424e88370926 0xf601288e7012a)))) (q (q (q (w 0x223204ac14719a9 0xf44a9800102c6 0xf467c4097804a 0x54414a40b7804a) (w 0x1f74092c69d04ea 0x2dc4548b9d0592 0x9401e8953012e 0x1eac0718ae8804b)) (q (w 0x4005887110e6 0x25e03d81b4807b 0x20d205bc67d007a 0x7d20a3c81f0c82) (w 0x51e33e81470cc6 0x1eac541800b019e 0x1bc238414b8002 0x10e406281190092))) (q (q (w 0x1f5415d82871346 0x189c30d831d19d6 0x110c218800b10e6 0x1be00084eb0c46) (w 0x19f40bacc4f03e9 0x561938014836b 0x52c07181b500dd 0x21cc320888a80df)) (q (w 0x125400081470297 0x1be05b806f0926 0x28a405bc2f71035 0x19f444582f110e2) (w 0x2c31387d51346 0xc56841478002 0xd1433e88a7010a 0x3144d184350292)))))))) (q (q (q (q (q (q (q (w 0x112c54182c90eee 0x2ff44af40038f56 0xc042c1490cfa 0x2143d540038542) (w 0xc24980970592 0x51c012806f0542 0x175c12182e88007 0x1be2d284191902)) (q (w 0xf4627807b111d 0x136c0c383ea807b 0x1eac07180ef1072 0x4005887f10e2) (w 0xc01e807b010b 0x337c21a4097804a 0x1ddc06989a30a0a 0x1341368bb3066a))) (q (q (w 0x244453881d093a 0x21404b889b0292 0xf60018025007a 0x136210857f0ba9) (w 0xfa042c139117d 0xfe2478363041e 0x8a04bcaff0145 0x1904494402384f2)) (q (w 0x1ddc45989a3012e 0x38c3d5844b0592 0x27ca04bc00110fe 0x23ba051c82901b2) (w 0x25742bf844706ce 0x443f8aff0ed2 0x34c17a892881a7 0x1b40cc81f10146)))) (q (q (q (w 0xa1c0e3879d1242 0x6ec67582bb04c6 0x10c430d831d002a 0x443f86230886) (w 0x1a745f740a3812e 0x9d45ce87dd13e6 0x25c05188b30592 0x21fc31184430862)) (q (w 0x63c14940978002 0xc01280968147 0x313c0df4003807a 0x33c04bc001035a) (w 0x61c1f640d3807a 0x36641c881b09b6 0x4e664886310e5d 0x353421a8a3d041e))) (q (q (w 0x36423581db06c6 0x38c077895d088e 0x1eac3ea87d30d12 0xb2413a8b9d0082) (w 0xcdc012800101a6 0xf406780d10192 0xa1c27640d38006 0x2c62781ac828f)) (q (w 0x268c3ea8627173a 0xf4067800101a6 0x6b4320813281a7 0x36404881d68267) (w 0xb243d580e301de 0x406780d30266 0x34e001803d004a 0x5418e82630669))))) (q (q (q (q (w 0xb54111887681b3 0x9b41b38335116e 0x2c23580d9115a 0x1f5407184470c4e) (w 0x1da44d18a8312ba 0x404b8aff093a 0x34c001803d004a 0x25e16482fc8007)) (q (w 0xe069803d0006 0x25c00081750295 0xe01e80d30006 0xd8c1078d4d0869) (w 0x16d413285d0807b 0xc4c10440d38ad6 0xc33e8cf881b3 0x4ce00188a91256))) (q (q (w 0x31421a80c7126d 0x215453e849d014a 0xbbc03a89a3106e 0x4446844b0eee) (w 0x1d442a40a592a6 0x29408888c101de 0x94454813305e2 0x2960018001111a)) (q (w 0xb243bb8bbb0d95 0x254a063c7ab0896 0xc495867d0c76 0x25e04b88c08267) (w 0x38c4f980c50266 0x110c218892b018e 0x444680250c46 0x1b2a063c0a50006)))) (q (q (q (w 0x55c4a9413395fe 0x1ddc46089a30266 0x22343d5844b0592 0x15ac3e8414b8002) (w 0x25040bac4ed0bf2 0x4446836106ce 0x1ddc4d18132830f 0x4ce4608187088e)) (q (w 0x353401e80810271 0x9d447380d10d12 0x1f544d180e90082 0x1f4c4ae844706c6) (w 0x38c4d78133173a 0x13ac01280a50296 0x83a01ec003018e 0xf421d8439091a))) (q (q (w 0x1f4c4d1895d088e 0x4cc5ce80e90faa 0x52c07189af11ce 0x31c2758025014a) (w 0xe404b403d8006 0x38c01e895302a2 0xc01280a50296 0x41788b948007)) (q (w 0x9600088710006 0x2ab201ec6770005 0x7c2040c2f100ea 0x67417185790d56) (w 0x195c2218080812f 0x206012803d0006 0xbd417386ab0815 0x20441d8afb014b)))))) (q (q (q (q (q (w 0x206012800309a2 0xa063c31901b1 0x1e8c49a40d98cf6 0x1c5c0c1819d127e) (w 0xa0c3b0413383ce 0x5ac36b893500da 0x4cc03980671026 0xc04122885312be)) (q (w 0x1aac08883350816 0xbb41718a8519ee 0x36401e82f11662 0x226a06cc0250102) (w 0x15d42e841338cf6 0x52e44e89730273 0x28f436b81351549 0x1ddc4d1814b0a0a))) (q (q (w 0xc0412680ef1766 0xcd4447881d08ee 0x9b431d883b05ee 0x225433b88a7014a) (w 0x20406c813308d6 0x6f2012c003004a 0x641ca40818466 0x326206cc34d0876)) (q (w 0x268c06c4133869a 0x3663ed87550faa 0x18a209ac3bf02f9 0x52e3d489a309fe) (w 0x24d20a8c63b10a5 0x25449f417d9a62 0x2540e3876c812b 0x61e31d8928812b)))) (q (q (q (w 0x13ea04ac3670129 0xf40a841ad8826 0x8600184d10042 0x22fa0dac26d073d) (w 0x8441e803d014a 0x11da010c00309a2 0x222c43980ff15be 0x13440108839007a)) (q (w 0x8600180010976 0x2540ddca8f088d 0x2540ca8d14812b 0x11ac07f811900b2) (w 0x344c18089fc812b 0xefc28b859d03e6 0x1efc3e386350e5e 0xd8c1b38c1511ba))) (q (q (w 0xa44067800306d2 0x1ea401287ab051a 0x112c51087f50eee 0x27c04d8158832b) (w 0x1a9c24f806308f2 0xcdc60a86850f12 0x18e06880cf0192 0x1b24370817916a9)) (q (w 0x26e24f87830f12 0x5643b386e102f1 0x26c1d38479081a 0xe44031805b006e) (w 0xcdc0008195072a 0xadc01280cf0192 0x112c3bd8a590efe 0x18b4612893e806f))))) (q (q (q (q (w 0xd841b3872f1716 0x2cf41c88c9102fa 0x122401e8037078a 0x1eac1468291066e) (w 0x29643bb87a9004a 0xde010844b0ef6 0x18e41182f711f5 0x54423580e3006e)) (q (w 0x31401280cf012a 0xde275803d0042 0xe404ac6631069 0x27e1b381ba8137) (w 0x26a0a8c0391a29 0xf401280cf006e 0xe40ba893e806f 0x544071836106ce))) (q (q (w 0x2574225809b81c6 0xdc21d89930ed2 0x61a01bc03d0042 0xc01b81518cf6) (w 0x15ac2a04037807a 0x264c1b08367116e 0x11dc12280cf049a 0xbdc19a88ad103e)) (q (w 0x84012826d08d6 0x56601e8037117e 0x5640bcc67b1165 0x91a01bc003006e) (w 0x30942ba859f0c0e 0x25631d809482b3 0x3cc19a831305fd 0x254098815704da)))) (q (q (q (w 0x4c61a2834b02fa 0xa24098863b1a29 0x4c601b803d004a 0x1dc50281c108ed) (w 0x5645d3834b11de 0xc32b867b1252 0xdc1a28489007a 0x56452541318262)) (q (w 0xdc1a28489070a 0xde01e8131117e 0x31c20bec6f314a5 0x22fa01bc131006e) (w 0xdc0bc418785ee 0x111a01bc1310006 0x1da44ae844b0136 0x25204dc03d0042))) (q (q (w 0xf404d8439019e 0x171a04ac025006e 0x2540a8409b8822 0x1b3204ac03d0006) (w 0xd9c1b088b70ad6 0x1344ae88ad088e 0x11dc21c824d0ed2 0xcd406782f505ce)) (q (w 0x61c459826d103e 0xdc04a88bf0cf6 0x840128003007a 0x19dc31d888a8043) (w 0xc000802110e6 0x4cc34881348043 0x23ea01bc34d0696 0x27cc2358841014a))))))) (q (q (q (q (q (q (w 0xeb201ec0c50862 0x3641c88691078a 0x2563ed87550266 0xf24013850d13c9) (w 0x2f206cc43b052e 0x25406c8131807a 0x10400086230886 0x268c34e82a1062e)) (q (w 0x132433d86770fc6 0x1f5432c872f099a 0xabc22280e304b2 0x9d416480030cbe) (w 0x845ce87dd0e5a 0x4cc0984095804a 0x38c04a84350872 0x133432f8259055e))) (q (q (w 0x431184430992 0xc5c02082750592 0x1f8c3ea89a30542 0x945ce87dd0e5a) (w 0xc33d86770042 0x28640408666812b 0xc1405187088103 0x1cbc04083bf0612)) (q (w 0xe641e288dd0c6a 0x1a143788b4700b2 0x34403284330d12 0x1fbc34e82750002) (w 0x38c33b87db0eaa 0x268c01f8367191e 0x1f4c4ae84470faa 0x2543d580e90082)))) (q (q (q (w 0x19ec15083170592 0xc5ce87dd0e5a 0xdc21d8021004a 0x10413a8c8f06ce) (w 0x1f544d182a1062e 0x1f4c4ae84470006 0x2543d580e9173a 0xfe01080250592)) (q (w 0x9d4221803d0529 0x4311803f017a 0x1f7439687e30d3a 0x2e74001867b0cee) (w 0xb2404a87ab01c6 0x4c201ec021004a 0xf421a84391a46 0x25422387ab01c6))) (q (q (w 0x25743f186770cf6 0x1f543e9872d1346 0x2e7402083170fba 0x8415082c904ea) (w 0x188c2218003004a 0x19dc5a040038002 0x8600188a10006 0x2284000807b1109)) (q (w 0x8600180211296 0x961fb825b07d9 0x9d45ce8d0f0fa5 0x19dc31d8946807b) (w 0x2bfc24e87ec807f 0x24441780a10083 0xfc4a5858b0b0a 0x2214010803d1172))))) (q (q (q (q (w 0x2b9a000c0030002 0x150a001cbf91336 0x28f2010c56d18aa 0x1f3c23e403d835e) (w 0x1965c383ea807f 0x192040c1330875 0x32bc0f740658502 0x2064d18080812b)) (q (w 0xe52050c56d14dd 0x131422540a380b2 0x174a06cc0ef017b 0x2d451e41318b7e) (w 0x167c2ba851a816b 0x5461ed835e826b 0x1d820bcc0e90265 0x32520cac06d00ce))) (q (q (w 0x12f40bc41af8d12 0x25544ab8bf90722 0x2a7a0bcc17706ce 0xe5451e805d0032) (w 0x25743aa89eb088e 0x3a407887a70f5a 0xd9c5de87a30a2a 0x145200cc34b09fe)) (q (w 0x6a40f6405d9702 0xe442d68a448377 0x311a0dec3671712 0xa7c28f851b0066) (w 0x1df2019c5ed0be2 0x102a0dfc36f0372 0x240d341d7843a 0x2fe20edc2170042)))) (q (q (q (w 0x225444f8807151e 0xc0c181ba83cb 0x76c0f740038f46 0x6ee2f285e103da) (w 0x7ba0edcaa10869 0x321443041f38fc2 0x1a444d18a59147a 0x27c00d87770ef6)) (q (w 0x54200cc01912aa 0x17b409a8725033e 0x191c4b9897b181a 0x6e2bb85050bfe) (w 0x10d20a8c5ff13d9 0x4b43e641f5969a 0x28f44c3817683ef 0x7ee52c839683f3))) (q (q (w 0x28843da87f514f5 0x13342d784470ef6 0x13fc01e420786da 0x408888bc807b) (w 0x84623688b2841b 0x836106860516c2 0x15dc0ce8033147d 0x254430d8064842b)) (q (w 0x445e8acf0cf2 0x89c3028b60844f 0x19e42be8c788453 0x89c11486051596) (w 0x16540ed420d841a 0x27c41a584ff037a 0x28f43b78a590ed2 0x24cc2ba8126837b)))))) (q (q (q (q (q (w 0x112c3bb89a3147a 0x254442884d101de 0x11ac47c807b00ea 0x249c1778833093a) (w 0x45678001041a 0x16f412e8ab480eb 0x19e403d895083b7 0x403a8acf0002)) (q (w 0x2b44051800280eb 0x1dec52c8367126a 0x1442113c8fb17f2 0x181410a42298c9e) (w 0x6f424e8828842b 0x24a410a82ef123e 0x2604236846f1242 0x15f430280a10862))) (q (q (w 0x62115c2f100ea 0x2b4400cc0e901e2 0x85447d8227126a 0xa8418b843108de) (w 0x28449f84c3041a 0x8ac33c857d0c0a 0x183c622420d80ea 0x24dc24a81bc845b)) (q (w 0x183c63e85df11fa 0x11bc10a857d147e 0x8ac03a820d0862 0x164001407585e2) (w 0x227444a889f03ca 0x6342ea40039492 0x19e4236889a831b 0x22920f2c001114a)))) (q (q (q (w 0xeaa106c00108da 0x8ae1f682f30b7a 0x227c44e803d1371 0x124c60e8545188a) (w 0x22a4307820d1136 0x1d445288a703ca 0x292400c403d8002 0x227c44888950006)) (q (w 0x83444d84c3113a 0x31ec44785ff0142 0x15f401e81511152 0x11bc03a8001114a) (w 0xe03a8001114a 0x167c2eb839d0e49 0x18ac2f680030036 0x17fc218857d04da))) (q (q (w 0x403a88a5007a 0x1ddc4d1886a8007 0x13fc1a58bf90f46 0x10ec14785148033) (w 0x6e4d187a90e5e 0x258c1fd86ab0129 0x71c2768175050a 0x1d607e80f6807b)) (q (w 0x111a07bc1c70041 0x17b428f415195aa 0x261c4aa41e58bc2 0xd2c4c88954841b) (w 0x29643ad8118845f 0x2fe4548877b018a 0x218421a423186ce 0x257452c81788473))))) (q (q (q (q (w 0x14420bcc7690ede 0xd2c00c80b50c9a 0x2fe43bb87a909fe 0x24cc2ba81408477) (w 0x1f2c34e82990a16 0x10413a87730ed2 0x88c0678aff093a 0x102c0eb8833117a)) (q (w 0x50613681b519aa 0xd841b381751279 0x2a0c4ae80e3088e 0x33c57f849d0ed2) (w 0x32ba0bac6631066 0x1c5c36685d50826 0x199c295893d0ad6 0x1cb439787f5056a))) (q (q (w 0x112c3bf87771442 0x9d407781fd049a 0x13440ba88bd0662 0x2544317814110a2) (w 0xb6c1c280010886 0x50613683350602 0x12740698a911279 0x20cc11180ef019e)) (q (w 0x24416a8851117a 0xcd40a089cb189e 0x20ca069c26d0002 0xfb407781418126) (w 0xcd46278321117a 0x25444e58851098a 0x34c49384930cf2 0xad2069c26d0002)))) (q (q (q (w 0x112c3bf872d1822 0x313c45e827501de 0x25444e58851098a 0x28140d489830cf2) (w 0x9b406988f900ee 0x44a780030002 0x5d620c85d681a7 0x285a07bc61501ed)) (q (w 0x2d1a121c5770c02 0x91e5e48a5700b2 0x71c07b8acd0375 0x15b405085e50c2a) (w 0x2df40be40f78486 0x5f626084bd02ce 0x1a220ddc57711ad 0x1740748c950322))) (q (q (w 0x13fc11d8aab16fa 0x1dbc55881f90696 0x248202ec493147a 0x15f40de41f988da) (w 0x9560128828849f 0x11b412a849d049d 0x93c07b81f8849f 0x42218983070a)) (q (w 0x127421e424f8512 0x95e12683aa84ab 0x96619a82f307da 0x20a212ec0cf1052) (w 0x9b412e825904aa 0xd2c31782558a0a 0x3074495425984ea 0x93c23688b304b2))))))))) (q (q (q (q (q (q (q (q (w 0x44c181f90ada 0x91e1a5824684b3 0x15f40de864d04a9 0x11b44598275048e) (w 0xd2c1b3823b01c6 0x260c12c84ff049e 0x91e06980030002 0x3dc33c8c4f1281)) (q (w 0x3074460424f8886 0x19cc05e4255916e 0x2f64a089cb1096 0x2e6c65085950325) (w 0xfb441b80cf153a 0x2f41728c1d0b72 0x19e463e862b0bca 0x1dcc34e834b04da))) (q (q (w 0x1dbc5588a5912ba 0xe1451e8769049e 0xc2be82890926 0x325205ec24701a6) (w 0x5f4555424f8de6 0x13fc02e83670476 0x1da44f8800303aa 0x124c51e876f1562)) (q (w 0x1761238337017a 0x11bc33c8c4f11f9 0x33c1158822817b 0x210426280ef1506) (w 0x22b433c88fd1396 0x14142be826d017a 0x91c02e846f0926 0x328202ec0d30006)))) (q (q (q (w 0x7f412b40bd8326 0x86308802082fb 0x71c3e8839b03dd 0x8ee236891e8327) (w 0x1dec02c840103f5 0x7ee4b881ef0baa 0x1a7428d81830531 0x2bfc02087730b2a)) (q (w 0x9140fd8846848f 0xcd41f6839f049a 0x7ee13680cf1052 0x211c0c18a6112e1) (w 0x9d41f6839f17c6 0x95c123882884af 0x248413a836703f6 0x260c136846d1166))) (q (q (w 0x17b405082430002 0x7ee2be86010c56 0x15140fd862f145d 0x9441541fb8476) (w 0x1ddc4d18aff048f 0x212449684c512aa 0x11bc66a88f101ee 0x95e14484430486)) (q (w 0x20aa12cc46f11e1 0x3bc54880cf0456 0x24dc49689cb1092 0x8c2115c26d116a) (w 0x3bc2ea81150802 0x91442a824d03de 0x9b41f6839f066a 0x60c03981f08463))))) (q (q (q (q (w 0x1a742038299102a 0x33c514877302f2 0x250413a8231106e 0x8ac300854518f2) (w 0x124c136805d0006 0x24da0bcc0d30afa 0x8ae0508c1d0c02 0x1514118c46f11f9)) (q (w 0x19e4115817904b2 0xc13681fb04ae 0x17619b805d01a6 0x20d20bcc2471169) (w 0x24fc1b38a41004a 0x23ec144844301ee 0x16453b41fb88de 0x8bc04f8227018a))) (q (q (w 0x27e47d834b0a0a 0x199c11185d90179 0x257c19a8301062a 0x2a0c3f78a591562) (w 0x28a424a87690ede 0x16e41f68835019e 0x2842f282e50b5a 0x15f4136809f127e)) (q (w 0x11b449481fb0986 0x27e23788fb0696 0x914126818d03dd 0x20d452c83ed066a) (w 0xd9c4aa8a410ef6 0x24d430080a1127e 0x130c2be826d013e 0x11bc47d846d1252)))) (q (q (q (w 0x27e02e80d30006 0x15f460e81bd127d 0x20d424a846f11f6 0x24d423689290122) (w 0x27c4a9860f0376 0x320a02ec0d300ba 0x10ea04fc36f06da 0x268c14b8723004e)) (q (w 0x1f7c225402793b2 0x34e0fb8164817b 0x21420c6c5dd0531 0x6f605281491502) (w 0x298a0fbc00100ba 0x20ca0fdc1b906de 0x8ae067822785ee 0x8ac21d834b1305))) (q (q (w 0xc22587771346 0x91e00081f700ba 0x95e42880ef1179 0x91c07180a50072) (w 0x89a123c00100ba 0x112c3bb89a31452 0x402e800304b3 0x22f20fbc24703ee)) (q (w 0x214201cc0010072 0x38c01c80ef014a 0xe6000805d03ee 0x33c21d834502b1) (w 0xe449982f71066 0x112c3bb89a30006 0x21440ab88bd01de 0x402e81bd014a)))))) (q (q (q (q (q (w 0x122425881408073 0x55c45e80ef0072 0x249c0de80a510a2 0xe6000805d0006) (w 0xbac1f086ab1009 0x9620a0c5750b3e 0x2aa0fbc85101de 0x29442880ab898a)) (q (w 0xbdc41980cf092a 0xc01c8157117a 0x4ca01cc00100ba 0x285c45b405d8c6a) (w 0x1a441df42478afa 0x2f84603834d0696 0x9e623788ac84bb 0x7d213dcc7b0421))) (q (q (w 0x1ddc31689a30f52 0x13fc1a58bf90032 0x6c31681f48033 0x248200dc9a30f52) (w 0x20da0fac46d0142 0x16b4505427d819e 0x1ecc2238b890976 0x13fc1a5801b0eee)) (q (w 0x9fe1b3860f0bfe 0x183c23681bb123d 0x1d4405181188507 0xd2c00c801b01c6) (w 0x2c3a051c36709fe 0x30940a084a9096a 0x13fc1a5801a8283 0x90c0c3881e8037)))) (q (q (q (w 0x29043bb801b02f2 0x17fc323836712aa 0x17fc05082470986 0x59c202824e830f) (w 0x1ddc3d9839112aa 0x641a5801b0ea2 0xd9c00181d509fe 0x28a425d820c82cf)) (q (w 0x59c49b8179013a 0x19044a0409d8006 0x31e42bb809d116e 0x17fc0508337030e) (w 0x9e204ec00304f6 0x10d204ec09d02ae 0x14ac430872f00ba 0x6e453d8207182a))) (q (q (w 0x130c13a8a730616 0x1dec3da87771346 0xd9c50a8a210fea 0x205c0c182990192) (w 0x17b417b80a5026a 0x1a7400d82d70376 0x290450a877f0eee 0x27413a83370bfe)) (q (w 0x13da02ec3670006 0x50441b413582de 0x25c43bb89a31452 0x17ac30780a510aa) (w 0x24449b41418376 0x3bc052885482cf 0x662ff801904fe 0x212424a80cf0155))))) (q (q (q (q (w 0x640b380a51056 0xc1b3805d0282 0xbdc416405d813a 0x112c3bb89a31452) (w 0x294339884b098a 0x17fc050800300ba 0x18a02ec09d0542 0x112c3bb89a31452)) (q (w 0x29442080ef098a 0x1740a0c64708de 0x20202ec09d0006 0x1dfc3bb848f0046) (w 0x25c454881bf040e 0x33c42380ef0616 0xc2368829014a 0x1744c08367066e))) (q (q (w 0x2840fc82f7013a 0x28ba011c05d0bfe 0x7d44c080190506 0x17fc04e805d0046) (w 0x11bc43c40198006 0x1c6c4f885128047 0x9d40c58cbf052e 0x124421c405d858e)) (q (w 0x2f843908cef13d6 0x2061638275052a 0x285204ec1891a79 0x9c37e87770102) (w 0xb1c13a80e901e2 0x28cc225402780ba 0xbdc237882280bb 0x9c0b3c0cf0103)))) (q (q (q (w 0x8c0d982c700ba 0x5e613a83370986 0x260a0c3c0f103f5 0x5e600c862302f2) (w 0xb1c091865d1979 0x1dec39687b5016e 0xd9c5208a150efe 0x7d6236887e816f)) (q (w 0x25744f885b1088d 0x20a20fdc2c70d36 0x33c106c46d05ee 0xb1c0fd871b052a) (w 0x5e41b380b703ea 0x277a05bc2750032 0x24820bcc18b0696 0x7d62ff846d14fe))) (q (q (w 0x2852123ca7f1105 0x1c6c31a895d041e 0x3c414a8be104ba 0x93e13a82c701d2) (w 0x93c2258bdf0efd 0x93e16384c304ea 0x285461d8d230471 0x1c844ae8a5913d6)) (q (w 0x305413a871b0e3e 0x20b4582882a8473 0x33c2ff82f704bb 0x16411c829284f7) (w 0x31416382750232 0x38c078827b0316 0x2741494239866e 0x1dfc0d8872d0d3a))))))) (q (q (q (q (q (q (w 0x2f4225805d060a 0xb1c12780c90472 0x17fc0fa84c3048e 0x2dc13a83370032) (w 0xa54437825c83eb 0xb1c13a85ff05ee 0x27ac51480808473 0x8e40c582970e42)) (q (w 0x8c0b382c704ea 0x6405b81f51302 0x6c41b48a62816f 0x7d60c58bbc82cf) (w 0x18ac5378615116d 0x8e42b388b68473 0x8e605b863b0bfe 0x22b2123c4070ea5))) (q (q (w 0x2a8c315846f0c2a 0x1dda127c63b0bfe 0x17fc12789550036 0x97630a8d488037) (w 0x97431585711a61 0x17fc261801b04bb 0x8340678239016e 0x290412e401b819e)) (q (w 0x130c1278367045e 0x6c11c80b70bfe 0x7d42b8891e841b 0x11b430a887f0c56) (w 0x6c10689810422 0x2dc00c85ff0472 0x2de17a82d48037 0x24da106c60f0461)))) (q (q (q (w 0x2504051822f981a 0x33c04080c50ace 0x25ba040c5ff0c56 0x28e17a847705aa) (w 0x20604082398c7a 0x33c040860f029d 0x11bc11c88fc8103 0x7d4117414f841a)) (q (w 0x53c44685671282 0x20411c85ff0c56 0x9040a841f58032 0xc5438d833512ba) (w 0x215417a8477052a 0x6cc53180e301de 0x2304554836704ea 0x183c30a8c7d111a))) (q (q (w 0x64040814f03ea 0x26e200dc01b0512 0x6c311808185e2 0x29643da8ad2829f) (w 0x13fc3bb877b0f52 0x226c44e8a49142a 0x5461b3838510e2 0x30340a88567113d)) (q (w 0x18ac23682f11152 0x11b40a841f58bfe 0x25cc380872482a3 0x227c0a885710a0a) (w 0x184417a82f11152 0x17fc32381f50bda 0x6600d8019029e 0x6e31e860f0145))))) (q (q (q (q (w 0x314c5bb40198032 0x53e2ee89e68147 0x5460c5834b02f2 0x2f2099c3390265) (w 0xa6a05ec4d10616 0xbdc41741798d3a 0xd2c5e441f5819e 0x23d40fa8c0d125e)) (q (w 0x642c4858508de 0x248a0fac0190dba 0xaac333420d88da 0x1ecc3f9844b0a62) (w 0x30a436e422f8eee 0x162c2c486151172 0x161c2c584c3045e 0x24e4307894b0b12))) (q (q (w 0x83430a88b90c22 0xb5200cc01903ea 0x152446141f58b4e 0x5b436b420d8032) (w 0x19cc17b830b105a 0x156c44180a51096 0x22dc261846f11e6 0x8be30a861118fa)) (q (w 0x9e2120c2f5034d 0x15342a780230282 0x83430a8019045e 0x188c117854d0102) (w 0x260a040c20d0032 0x188c04081f90a9a 0x20610686110032 0x11bc0a0c5ff1655)))) (q (q (q (w 0x17b42a48431125a 0x290444e422f8c22 0x24dc16b836705e2 0x504237860f11e2) (w 0x1524218822f08de 0x20410685ed0032 0x260c1c28140845f 0x10c4040822f0476)) (q (w 0x17b400c85490c46 0xbd46074019841a 0x167c040c5190a36 0x8362b185030c0e) (w 0x8be17a82d514d1 0x20205ec0ef0179 0x140c303859f0abe 0x89e4ee82268103))) (q (q (w 0x64163818b04ea 0x9d41638226849f 0x89e0c580190002 0x89c12ec63b1179) (w 0x6400080391112 0x9e617888a4844f 0x89e00c8001044e 0x260a13dc4951065)) (q (w 0x8ac0a8427f8002 0x1e417888a504fe 0xe44448227124e 0x2020a8c0190002) (w 0x24cc01c82790512 0x64000893d02a2 0x89e13a80bc82a3 0x7da034c0690231)))))) (q (q (q (q (q (w 0x641278889014a 0x7de00c825d0986 0x29412c815704ad 0x24f40fb8933041a) (w 0x130c00c88f90512 0x7d42e841f79306 0x7d631c85b514d2 0x5442a481f712a2)) (q (w 0x24ca0fbc019127a 0x83644480810ab6 0x33c5f18ba30efd 0x3bc41984770896) (w 0x2940de885105ee 0x18ec45e8275041a 0x7dc00c82890a92 0x9e400c893d02a2))) (q (q (w 0xb2411341bd8032 0x21e404087c483ef 0x21fc2ac891e841b 0x1744210859f0457) (w 0x2a127c5490baa 0x19ec1274257859a 0xb9c23b858f0b72 0x6f41448151041a)) (q (w 0x17442cf81a6841b 0x1b3c2dc81e90056 0x9b417a82e708ee 0x1aac0f7424f8512) (w 0x1524127820c84b3 0x19ec490420d82a2 0x167c173858f178e 0x93e2a4888310be)))) (q (q (q (w 0x212c0fb8157116d 0x834479824f014a 0x24da106c1bd02a2 0x16e42ac85d10b3e) (w 0x163c0fa8477111a 0x14fa127c2e70a92 0x23f430b827f8b86 0x7bc0d380770a06)) (q (w 0x1aac367802b03d2 0x93c17a82e708ee 0x271a127c2890a92 0x167c17384770b1e) (w 0x220a141c54910be 0x93c4a082830292 0x8360de8151041a 0x93e44e855910e1))) (q (q (w 0x167c2c785b90ba1 0xbc412784770507 0x6f40a8854905ce 0x1dc12c424f841a) (w 0xb9c17886cf112a 0x5442a4824f05ea 0x83610682f9041a 0x219444082f10101)) (q (w 0x1b341f88094849f 0x9b423b85b90baa 0x110c17382f50d9e 0xa2e1268334812b) (w 0x11dc146c59f0ba2 0x93c04a892d04da 0x8341c2855d0aae 0x5460de81510a92))))) (q (q (q (q (w 0x6f603b86cf04b1 0x22142ac8283125d 0xbd41738477037a 0x42a4893911ea) (w 0x6f600c81511286 0xe142ae80951109 0x24e40008549037a 0x25600c81511286)) (q (w 0x1ca437f87b50a25 0x9720a8c2750316 0x130c24a8a83004e 0x222406783371306) (w 0x2b82013c9430072 0x21a44c141bd81fe 0xb1c13a82950e42 0x190445e420d819e))) (q (q (w 0x22240138951041a 0x20cc4a180950072 0x6417888a505ee 0x24cc2c7828c804f) (w 0x962106c5490a9e 0x22243558077173e 0x9c2a488f9041a 0x6423b82e7012a)) (q (w 0x96412485d0804f 0x1dc23b859f041b 0x206c031882b0d56 0x18e17b82e70c8e) (w 0x21e44408c8710fd 0x17442cf891e849f 0x1dc12c8249009a 0x7dc0ab88ac8507)))) (q (q (q (w 0x93c05282831082 0x42a4858f0cf6 0x152c2a982e708ee 0x7de04a80270002) (w 0x93e44089c91119 0x17444d3859f1169 0x7c412481c10306 0x1f4561428d84b2)) (q (w 0x202447a8841027e 0xa3403980770ffa 0x1a7436a895d12ae 0x125451487730ed2) (w 0x33c000854b0a92 0x52447e428d844a 0x93c052828d0506 0x152c2a985490b1e))) (q (q (w 0xbdc17384770002 0x152419b81f700c6 0x9c000854b0aa6 0x1aac1064063812a) (w 0x21c44b9807708ee 0xb9c3238063112a 0x152c2a9854905e2 0x9e04a80270002)) (q (w 0x214445e84d11835 0x2a4c1808315018e 0xd9c520892714ce 0x1c7414a406383aa) (w 0x6cc13a806103c6 0x22f436c825304ce 0x254405b8641066a 0x2294067855500c6)))))))) (q (q (q (q (q (w 0x24cc12689f480c7 0x7de2a4854d066a 0x18c44480390d56 0xbdc17884771066) (w 0x9c04a82f505ce 0x200cc0191286 0x25401380190aa2 0x9e18d88508033)) (q (w 0x186c18e87791001 0x108467440638502 0x34008875c812b 0x16e4026420d8026) (w 0x17442dc8476809b 0x99e1648c2a849f 0x185c10486cf04fd 0x16d42db8b0e84ff))) (q (q (w 0x159c2b488f88507 0x92411e85d0851b 0xa3e2af8484847b 0xa4632a85f30069) (w 0x10b20b3c0f102cd 0xa044f4429589ba 0xa7e30f8b5c853b 0x118a154c33913c9)) (q (w 0x186c36142b98aa6 0xb462ad8862859f 0xca107c33b041d 0x15bc0c940338bc2) (w 0x27e19d809e8327 0x5020dfc0f1037d 0xb1c0a841418ae2 0xb5e0db8a0c82a3)))) (q (q (q (w 0x32ea175c54f0f61 0x15ac01e42f98646 0xbf60c58512807b 0xda04ec2c70139) (w 0x15345c440378672 0xc3e1638cbc8613 0xbf2188c34b15c9 0x184446942fd858e)) (q (w 0x30342f681408627 0x27c437f82fc8283 0xf41fd8ca48633 0xba2192c5651716) (w 0xd7c20d85cf0b72 0x140c14785190346 0xcbe2cf860b0abe 0x59219cc7bf0b39))) (q (q (w 0x91413b412d825a 0x8fc24086708677 0x15cc03785d1096e 0x16f417d8c250b3e) (w 0xfa037c63d05d2 0xfe140829d15ba 0xa760d985551529 0xba641180cf1129)) (q (w 0x21e217dc27d1151 0x154c490433d8f8a 0x155c440435190fe 0x250219ec7c5067a) (w 0xafa1a9c88d0aa6 0xd21aac5ed0bf2 0xdb6281828f043a 0xdbe355820104fd))))) (q (q (q (q (w 0xdce49b854b1281 0xe2644e854b113d 0x27ea1ccc9b31241 0x152c479439b80ee) (w 0x154449643a18aae 0x1b321d0c3a111e2 0x80c2dc8717195e 0x4c00683428407)) (q (w 0xa1413f43a38022 0x71c1938bf10bf2 0x62c4ec829a84ff 0xe9e31f8654874b) (w 0xee625184ad17a5 0x7a4015821f034d 0x8fe11f8208877b 0xf160e3861f18ad))) (q (q (w 0xd0e1a183410fa1 0xcfa1e3c22f1181 0xd741ad80110026 0xebc1d984e8867f) (w 0x51e07c814686b7 0x11021aec0f11619 0x18241d287c1018a 0xca60638328874b)) (q (w 0xf2e19a824508ed 0x2db438f86ff0585 0x30cc34280cb0d3e 0x153c27f815106ba) (w 0xb1c0d982750316 0x194c34384f6879b 0x2e1427443db8912 0xf7e33884a70ca6)))) (q (q (w 0x199a1f0c3f906fd 0x2ec451085d90fea 0x2f5447c83670892 0xcd2124c5ad0492) (w 0xb9c18a83e38b1e 0x157c1b643e985ea 0x30644b4436d8b3e 0x97418580ef058e)) (w 0x4dc5ce425d9112 0x1378592 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,6235476935654773530676),(2,1135026966690889852),(3,1805979735667294212),(5,11274756136),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,1148518521837527190),(11,1035947774888738918),(12,16979255381),(13,17114833145),(16,616563963369094323334083297414),(17,136900472537128),(18,12282306717),(19,1116997723230240798),(20,124521868339641412000743429),(21,1044931881915957381),(25,74659729681894429093699748),(26,604186074354943536044875022504),(27,567612091668746426044034163334837342191622),(28,9150346227178059522133),(30,8523359642337515217046),(31,631424382439402580109776027768),(32,4612235516961259692061),(33,140203236507807),(34,130868802688602808906743815),(38,8523409182482702393513),(39,1878056576125411401),(46,28412966746644430125842454),(49,9408979014753715658920),(50,135252212621481),(52,110510986133639),(55,77078356084381381119516853),(58,1134994527406293116),(60,15099961385),(61,17114243241),(64,1139537714687148200),(66,9297839136966555172918),(71,17114202269),(72,17114144925),(73,28413151353713248545513494),(74,1139536614907257008),(75,1031434827734524040),(77,9372022476213258363054),(78,421971238626495623837783361260723659489286),(79,262474421489161483201370275844),(80,136905574113449),(81,40878608940755437874414784485063458950),(82,16979927199),(83,17114259632),(84,860283745827127432),(85,29319845718424220560777236),(87,114358941221000),(89,100617462030503),(90,31133566511758590756855830),(91,17114833087),(92,981897982156111924),(94,4685864838679824318495),(95,140202632143007),(96,140202632208543),(99,12819292332),(102,140202632208556),(105,5030587289350263811487800436637816),(108,1540284404713578527),(111,1148555359906750654),(118,574468258824028433212132106404),(121,125907236135081),(123,75264155630653003640766633),(136,1499317),(141,10478448742388950343700),(143,2150128559605231334346751075393563),(145,108202919607636518030991401),(146,1072132850145304848598319947829),(147,127558718234793),(148,130869429986006400537894943),(150,8191340761509711290518),(152,1062963875161702575),(153,262470492295739760873408970758),(154,106389051217826614903824401),(155,36573843357957120254713887),(156,1071986469055627433),(158,1099008066954502340),(160,1139547610292060360),(162,1148553159809417388),(163,127005875314835),(164,17114833065),(165,15385052988466640101453),(166,9150620954450769551431),(167,31435797935126603016470548),(168,11474338740137988890665),(170,139654956302390),(171,16980041897),(172,1139536614571671721),(174,8117378109642684268596),(176,136900472651816),(177,1144053404915449910),(179,26296830053484765202685959),(185,17114202284),(186,1062977069167222960),(187,1540278906215915527),(188,1950089428534067220),(189,13134550211474074664996),(190,9298203973620308770991),(191,169880721203220),(192,140204444541154),(195,3800421123141765840903),(198,1387163114612752404),(201,8523413686082799534249),(202,1135000024628928636),(203,140202632265839),(208,9003056068993060610221),(210,89465565527763906139070502),(214,123709958095055),(215,2150175607069896720337864199553028),(218,11342700701),(221,136905708314793),(222,12282355871),(223,3837386685926122905607),(235,11812511903),(237,9408870925615087607977),(239,92919269867653),(242,1112516666678870180),(249,70126110063686956488917124),(250,140204712984807),(251,626472619773260635966085587017),(252,136904633532512),(253,8376949634513990102791236048298025),(256,8781695134059420057773),(257,574474001590633507421867573417),(258,15975335262184853119017),(259,4685941425714160590910),(260,12483674284),(262,981897982156275784),(263,262470492369558262365773406226),(264,136901412257846),(266,9187509989583680348329),(269,130857454665901),(275,4685864838679824343071),(276,107599010100150317097918532),(277,8412724196295184293984),(278,140204444647593),(279,17114833127),(280,139654687866952),(282,138550612836476),(284,17114833142),(285,136904499298400),(286,129757942767783),(287,105015844151468),(288,1139536062131249284),(289,136904567087273),(291,99135754568056224505733137),(292,2765617743640864136212593494467246601961717782),(295,1139540463667962032),(298,1121496371229933622),(299,92367097372725),(300,1044937379474096264),(302,5132063698762928603167790274617375),(307,1387175209375014932),(315,140203236565158),(316,139104864895028),(317,9150287688079015387221),(318,9371648620261259255829),(319,9408884439711296618665),(321,1076487319165960318),(325,16040460463),(326,128108607766600),(327,1099008066954502308),(328,5132053815798227560791400915501224),(330,1148538315932745878),(334,31133049917342388060495894),(335,1044962122311065775),(340,30225949719762040749342724),(347,3547423),(348,89464975227449398050234376),(349,104465886920854),(353,4560924392418039826201839283701726798888091654),(359,9408965508355497320620),(360,107598198429891477224464425),(361,140204511576247),(362,17114325164),(363,886458763716739079472035536943),(364,140204511649982),(368,12654934852911363571720),(370,9187550532977523703905),(372,7379508363184359145493),(373,272377942209133270787797884966),(380,1148553159809163421),(381,9371756723147742289941),(382,886454532439467932373360197673),(388,13208364209366677250121),(391,11437445230550093045801),(392,31133566511758590756855849),(393,16980582631),(394,12819202207),(395,1491011),(396,1052373858783932617113202999337),(399,16710795336),(402,8523427204029648134313),(403,140200551833772),(404,127005875339414),(407,76473081517835373067698357),(409,1540282755446136851),(411,67),(412,1837536825003573292),(413,1148544913941979311),(414,1026930677478531177),(415,1031444175731146949),(416,109411205955716),(417,70126220757662196286144644),(420,99135754586074471910154310),(424,8486511172590022500448),(425,9371981909726180876393),(426,124807321936022),(427,11953940565911115702276),(429,1008928926440464542),(430,93694961005834405560000519),(431,954875284611965060),(438,9335151506615073931432),(439,5172603778516096750461322916217001),(440,212949263467218831024366600196),(441,9371981942711529709673),(442,9408884439714182586569),(443,8781695141207319584934),(444,968384434159108228),(447,963883583378350214),(448,1035941177416278150),(449,1035945575462789254),(452,8486529193585601749044),(460,8486529217774857560160),(461,1044945626079764644),(463,11812462749),(464,1035953272043544681),(465,124809201172684),(466,69291141274676464081290942479210029097),(467,1139544861982818523),(468,139654956302388),(469,9298230997419579277484),(470,15053020595190753755202),(472,112709740839044),(474,119989023840511190087385094),(475,113809252466820),(476,9335065932723455115348),(477,120406322233476),(478,71637415128336662732808358),(479,224307217989731),(482,574474002033391393988452622470),(483,1139537711532589110),(485,16979984551),(486,67964752526524235788448089883464245277),(493,871586260996643910191212642336),(495,42374274404601084021590306797397606558),(496,1004420378071195782),(497,1556666),(498,13208337187768711651407),(500,2072735),(501,1482926),(502,1425565),(506,9372008966515296960686),(507,12282364061),(517,11812569247),(533,9076798001594171441302),(535,1144013269788008500),(539,28413151353713249686683668),(551,15643410979491829702687),(552,616568497283720817802066059390),(554,122608969900183),(571,2072750),(575,1148518522240204950),(579,9408852908469007302810),(626,140201625632927),(627,1148557009039925461),(633,140204243271857),(634,140204243140780),(636,13208337187768711503919),(654,1062977070777794724),(657,231981141728482844655400983932343267865469223761395716),(663,140204713099454),(667,9408965505607322230962),(672,1071984270166769830),(674,17114800357),(701,12148007057),(704,9150634525732254580777),(711,1523889),(712,99135754491495030974652433),(725,1135037413527748780),(729,1648386740299874350),(766,2089141),(777,136905774579798),(796,17114652849),(797,2072759),(800,17114833079),(817,1499293),(824,140203706269886),(832,1751936540138848260),(833,1121531005711491109),(834,1769950938648330244),(836,1787965337157812228),(837,128450951049373550557331463),(838,1823994134176776196),(840,1842008532686258180),(841,9924825742699498405954),(842,17114259613),(844,255044061059611542803102113814),(845,3383607),(846,3547445),(853,12483698857),(854,77078319204407881946759340),(858,3350799),(861,14499618272979467206722),(867,139104663568468),(869,139646432886812),(871,1040433780048076967),(874,3547421),(875,16783410208714565355257269412828520470),(876,1116992775226073129),(895,3481897),(897,3547433),(900,1783483730447679532),(901,1819512527466643500),(903,13208413748962578186278),(904,1148555360644874430),(914,9187541525778134745284),(918,3547447),(930,3187055),(937,99135754491495030840434705),(938,3514697),(940,1026940575633997924),(943,954843394345042004),(944,1134987379439861884),(949,1116992766971650089),(952,37782658488106155097006109),(960,1143994578694602878),(967,963850593599782998),(971,3514721),(974,1008886589873487968),(976,12618036868861838041110),(980,3416421),(983,31435797966661148203360264),(986,3481959),(987,1148545462221480112),(988,56829324605287432133439569433671221335),(992,126034354072493372568150057),(993,1765480330611507246),(996,51177427936562260286568372912638820358),(997,227057339220018),(998,1117012568181407864),(1004,3088743),(1009,93696437038111870624899103),(1012,3416445),(1013,140203236188335),(1015,3383679),(1022,711654512695975969),(1026,1062977069301235887),(1031,9408852905719624155286),(1048,954875284611965065),(1055,140200014823574),(1063,119989097627488584571437060),(1068,140203236368585),(1069,1139538264174731440),(1070,13208364209366676987945),(1074,1035937876733272169),(1075,4464575992129231691817),(1079,1391665616876118045),(1083,1148547662855143593),(1109,16711983287),(1122,9371972920119111884869),(1124,9371972920119112179817),(1126,8412616117600708796470),(1128,8412670170691841892436),(1130,8412616116501197168692),(1132,9298185943824139755625),(1133,93091752605228492617228293),(1136,140204511650014),(1140,9408879935012627415209),(1163,9335083949871347564708),(1188,11363649243757330972713),(1194,1540287703718486089),(1195,1540287703919812687),(1198,3383639),(1199,9297978755151536250903),(1201,1071984270166614182),(1202,140203706269907),(1203,11437260579666835972118),(1205,207263646646292),(1206,1035937873579024425),(1207,1148555360443285679),(1210,1067469668241670228),(1212,134702322122872),(1213,139104932896988),(1214,136352931709012),(1215,8053751880),(1216,16710893640),(1217,8053850184),(1218,98961684234292),(1220,311994441502525245713119985710),(1221,1148505326489878670),(1222,92365419872296),(1223,12654903335411828523040),(1226,6443139144),(1227,6443155528),(1228,1148555360644874399),(1230,2548021),(1231,1148518521434792086),(1233,3416405),(1234,15200554017583746646048),(1235,11363739315200122454036),(1237,968378385771675798),(1238,1950089428668424228),(1246,136905640345652),(1249,1148557009039982768),(1253,17114202271),(1254,1148534465023868958),(1255,3088693),(1256,140204578824369),(1259,17114202287),(1260,3416373),(1261,1116972980930379896),(1263,25692182676235614008147988),(1264,8053768264),(1269,3514709),(1271,127554691563656),(1272,3383655),(1273,74961665921338910543364244),(1276,139104060407987),(1278,1556649),(1279,1071984266475577509),(1280,1071967223843987592),(1284,140204176162999),(1287,1387139475247112228),(1289,136904768413877),(1290,1540300898059345990),(1291,136905574121655),(1292,11437260579666835972134),(1294,139104933036201),(1295,75566866777478066511241399),(1296,3514711),(1300,1531277205324603421),(1301,107598124629397786098835497),(1303,139654687866976),(1304,140204578291884),(1306,130857454403693),(1309,114360551874702),(1310,1531279404817883209),(1311,136905708339381),(1318,1144050653183541345),(1319,130870057148278909912268808),(1321,14610298737421724516418),(1324,3481929),(1325,1531277205324800068),(1326,1531277205324406804),(1327,102767992528886347565015060),(1329,26296719373020322945351702),(1331,15100870713),(1332,140204712976574),(1333,11437233557519181594646),(1334,1121527164602982497),(1335,136905574121703),(1337,38386604821515515600355359),(1338,130857454641328),(1339,9933226007),(1340,74357424264358147099336872),(1341,7748766872050519959116362566647870),(1342,1531292598487195668),(1343,16712106215),(1345,3468402264857574031380),(1350,1107994922022486151),(1352,31133234447846165530722324),(1355,15643401971192929099805),(1364,9371765743541136334889),(1365,31133566520768538924982345),(1367,1107986125592780823),(1368,3481957),(1369,12752117927),(1370,1071982620496699568),(1372,1697908742404227094),(1375,819750800968704151),(1376,108202919607636519171989542),(1378,15839396015),(1384,9298185943824139460677),(1387,1148555360443285615),(1388,1035941177416278159),(1392,12282355862),(1395,13208332683068834390054),(1402,105011816611870),(1406,9076870068535266418886),(1407,1531292598487392285),(1408,138550546129052),(1409,77078171589914098054824056),(1410,136905574113509),(1413,108202698242201285109932073),(1415,1144034165945630846),(1417,227055460081686),(1424,13208337187766832357414),(1426,93693817303195487094300710),(1428,13208337187768912715823),(1430,108202698242201286787850313),(1431,138550612819996),(1433,9298163434072474353694),(1436,1148545463832150192),(1437,13134568226422474448964),(1442,140203236507838),(1444,1148544913740849353),(1445,13135104156977221902372),(1449,3088713),(1451,76171551115762207072157726),(1455,981902380337037398),(1456,136905573720233),(1461,13208332683068297371689),(1463,12987449133546267705376),(1464,1148554809681100897),(1465,1148536114761842847),(1467,609136625549358428175966994566),(1468,140204712829133),(1470,107599010100150317097787465),(1471,1693419987123232809),(1473,4706088535477877643381044008779910),(1479,140204712960220),(1481,123706333118504),(1483,1044961021591658672),(1484,1932094823381630996),(1485,309517654655852345189688967188),(1486,1693419987324559413),(1489,1950149351917895700),(1491,1144039664711049316),(1493,37480722203628425615786021),(1494,980480550969046753614878007362),(1495,1144006672718241832),(1496,272378244514564324466885181462),(1497,1540282755446136863),(1499,1044935730206638215),(1501,1878054376632131613),(1504,17114177695),(1505,227054990180374),(1506,15200585535083281694728),(1509,12544240884268099248148),(1511,1144052852273913953),(1512,3088695),(1513,981901280825409620),(1514,13490266278),(1515,1535758262816096276),(1521,127555094257828),(1522,123709958094993),(1523,77078097838972647616594086),(1524,1148548761964372158),(1525,140202833731774),(1526,11363577186163293044765),(1529,9408911461862038323398),(1530,140201759989950),(1531,1067452079008948356),(1536,12544348975607361216585),(1537,1148548761964232863),(1540,1148545463832068262),(1542,16712122597),(1546,15089819494550180372486),(1550,17114800359),(1551,1044931881915957383),(1552,127554691580039),(1553,1693419985244168233),(1554,139105000005852),(1556,1878068121399910453),(1559,31133566520765789206003734),(1561,11437373169657520111635),(1562,1531292599292960788),(1563,107598235323386772274618404),(1568,140200484135007),(1569,36573732709031619284246550),(1572,1144031961485680726),(1573,1144052858179297366),(1575,17114259625),(1576,1144031963700273247),(1580,123159597981865),(1581,1144052852139696225),(1582,1135006620222169185),(1583,139654889152609),(1584,1144052860461187169),(1585,1144037459044016224),(1586,1135030259923492960),(1587,123709957972125),(1588,14295171158),(1589,1044935730676441223),(1590,16710811732),(1593,1540282755445940231),(1594,9298059812248247607377),(1595,56494339979131811298546385280551002118),(1598,136905774579814),(1599,1008926177124515936),(1602,99135754568063921825587268),(1605,1108003718585311410),(1606,118211661512887),(1610,119687567288493311217205314),(1614,16711999669),(1615,13909313449923613081608),(1619,229254349103124),(1620,207264116547604),(1621,1540287703248461831),(1622,255044061059611542803102113823),(1625,1860043277261791305),(1627,140203236565190),(1632,74357424264358147099312296),(1633,118210252169382),(1635,1387141124581662756),(1637,107598235323386772274356229),(1661,1107986125593870486),(1663,1148556455256752158),(1677,10067542025),(1679,140200014921878),(1689,11363649243757465215017),(1692,11363446580124630491177),(1695,139103254085686),(1701,1076464776828543126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5541f7c0ef1625 0x17442cf83bc82ab 0x2e9a1fcc56b0d9e 0x1b6465643fb9292) (w 0xb541f143ff917a 0x102617a83e385ce 0x110c628815510a9 0x95c1a986270fa6)) (q (w 0x3bc55c8b9c82ab 0x15441b38163081b 0x110c628846711fa 0x5564a0815510aa) (w 0xe442d982c30f8d 0x32cc11b84f10982 0x6cc091830f1956 0x18ec47e88c106ce))) (q (q (w 0x27c44ae88e708ce 0x1f6c39687030eaa 0xd4c31387dd0fa6 0x554052888d04ae) (w 0x556204867b1282 0x230407185ef19f5 0x9cc13a844b074a 0x16e40b6894907b6)) (q (w 0x11dc41b858f174e 0xbdc17a82e706da 0x314414484eb0c12 0x19ec44688550886) (w 0x1a744ae879704ae 0x1f743ea87d30fb6 0x119c47e855d1846 0x10240aa867b111a)))) (q (q (q (w 0x11dc2dc83f882c7 0x58c13682f505ce 0xfea0b1c1550512 0x1a7412b828906da) (w 0xf1c61182750fba 0x1824233863b11fa 0x5540b180a5111a 0x55620484eb0cf6)) (q (w 0x644bf863b07fd 0x58e26182891112 0xa211bccb30fa5 0x234065834f00be) (w 0x1ad4348807f031e 0x48408e83ad023e 0xa420283488053 0x24cc2cf81388053))) (q (q (w 0x92453d85af0052 0x2574112894311be 0x1fd43bd87b514b2 0xadc0af815b1442) (w 0x130c1b384490efe 0x9b417b883302da 0x1cb415a81b903ee 0xc2c07784490efe)) (q (w 0x11dc0ab88bd04ea 0x25fc1b3826d0986 0xa642881630032 0x163c2dc83f904b9) (w 0xa2417a82e708ee 0xa4428893d0986 0x10240aa83e912a2 0x189c152815e8053))))) (q (q (q (q (w 0x94415b87d30112 0x11240d4877f12ba 0x26140778367185e 0x223c5c7815d0712) (w 0x14bc2de861b07be 0x163c10484c502da 0x20ec40e889f05aa 0x191c17882f505ce)) (q (w 0x8bc17b84eb0032 0xfbc3e9405f8886 0x19ec014805e80ff 0x17e33d80290752) (w 0x2fa046c34f0d09 0xb9c05c820909be 0xc8c27282f105ea 0x19ec01483a916f2))) (q (q (w 0x7fc198405f80be 0x17c13c40b983fa 0x2a014c4690052 0xac120405f858e) (w 0x18fc19f40bf83d2 0x3092065cc2502b2 0x119449541398c7e 0xf3432088b282ab)) (q (w 0x21fc48f89211052 0x1fec3fc889b119e 0x139c2d383e282b3 0x55411782f702b2) (w 0x2dc5fa8ac482b3 0x129c1738c7f0412 0x2de417a8b8f09ce 0x19fc0ac81550b3e)))) (q (q (q (w 0x1f8a0aac0290c8e 0x9d44238293133a 0x18ec19a88b3062a 0x62c173858f05ea) (w 0xa412b887f123e 0x554014889b124e 0x327c313415988ca 0x23bc406836700c2)) (q (w 0x174c2008411082a 0x129c2598c7f0b7e 0x22cc0718cfa82b7 0xd9c26883ef0892) (w 0x211a0aec95d11de 0x189c3e9815d0816 0x27e414885eb0ae6 0x226c12b859f184a))) (q (q (w 0x2484173858f05ea 0xd440ad836d06a2 0xdb423b858f1242 0x167c43f860905ce) (w 0x56e493889b04ae 0xb9c23b858f0261 0x564232815a8263 0x23820aac02902aa)) (q (w 0x6cc573415989aa 0x556178815482b7 0x22cc0aec30b026d 0x644ca81570aae) (w 0x226c48f80a5108e 0x316449381491256 0x11245578ae682af 0x57e1b3895d13e2)))))) (q (q (q (q (q (w 0x5520b1c32309c9 0x31fa0abc02902ae 0x32e06584a70966 0x6e6136880508ed) (w 0x55c2cf85750196 0x2fa2014c1550052 0x119401440cb8642 0x32e2e280ca8053)) (q (w 0x692014c4690051 0x186c457415584a6 0x1a7469981578472 0x21ec12b8c230fba) (w 0x56c3ec8b7e834b 0x69444b8063115e 0x6443d822f120a 0x131411b40638052))) (q (q (w 0x8bc48280a51086 0x155c5ce80290032 0x243403182f1112e 0x55c01480190cf6) (w 0xa400c867b121a 0x24142b581f480c7 0x7d600d8908834b 0x1ed422783e91085)) (q (w 0x21ec482836702b6 0x240c03181f5121a 0x22ba0adc0290032 0xc4c0ad81f78c76) (w 0x240c48080631212 0x56e00c802911d6 0x210c0d480ef185d 0x130c17880a5017e)))) (q (q (q (w 0x2840fa8905121a 0x2d84457857d04da 0x18c363890902b6 0x6447589031202) (w 0xbc444b40638052 0x1a7443d8d33017f 0x18c53386270fba 0x23ac48189090aae)) (q (w 0x640fb80290032 0x2341c8415b8052 0x16cc59683e50666 0xc245738cab0466) (w 0x1d540d2836709fe 0x1f4c3ed895d13e2 0x1fe43fb8b9d0e8a 0x191c178867f112e))) (q (q (w 0x155c00c8029118e 0x2fa046c4eb0cae 0x210a0aec01902ba 0x234486815d014a) (w 0x7dc2ab80190052 0x18c0ad80190052 0x6448488eb1206 0x18e031846d0052)) (q (w 0x32ca046c26f03dd 0x19c43e9815b8976 0x11dc44b85bd1846 0x2dc117890505e2) (w 0xa4475867b121a 0x504031415d8032 0x240443d815d1212 0x27320aec0190052))))) (q (q (q (q (w 0x15d44e141a581de 0x19ec486897504da 0x24220fac5050c8e 0xa448081f50282) (w 0x5760ae80630032 0xee4065c0cb08ed 0x7ec3e941f5971e 0x2fc1b3855d1846)) (q (w 0x7d4486887b11d6 0xa400c806302ba 0x7ee197808083eb 0x7ec48281f503ed) (w 0xa4484815d00c6 0x104c09841f58032 0x7d42cf897b0772 0xa400c806302ba))) (q (q (w 0xee41d38bd28263 0x9b442d85d70826 0x64303859f0aea 0xa4098815d00c6) (w 0x1f7410280be80c7 0x21ec48182cb16fe 0x24340ab80290032 0x6401489010cf6)) (q (w 0x2fc2378908817f 0x2fe014801900c6 0x1bc01a85ed0a5d 0x25d417a80b70ae6) (w 0x2404323867b121a 0x25fa037c6070a0a 0x18c00c8131870a 0x6403180bf00de)))) (q (q (q (w 0x19ec48681490052 0x6401489011212 0x18a014c06308de 0x11da014c02908d6) (w 0x1be04a806384c2 0x213a04acbd1061d 0xc2449c40bf81d2 0x8cc3e141578b0e)) (q (w 0x55c1848ae70d76 0x25042a888fc82af 0x227c2a8889482bb 0x7de08482c483eb) (w 0x27c45e182ab0a69 0x7de0e681f683f7 0xa7c29e82010411 0x37c2f986430c8a))) (q (q (w 0x89618e85b50c72 0x20a119c5b715f9 0x2a341bf408387a2 0x150c16085b708a6) (w 0x15c0e742418a7e 0x2eca124c53f0a7a 0xb8c2c7425189a2 0x8a212bc2ed0816)) (q (w 0x8a61a58a3d0ab6 0x12741308a350ca1 0xbbc2af883307d6 0x22942ee82291266) (w 0xa7411380bd127a 0x19e4493862f00f2 0x644a780ef0616 0x1ddc3f487a91346))))))) (q (q (q (q (q (q (w 0x30a4452422984a2 0xeac49e819d0a4e 0x88c209820317c6 0xb6c2e885d50662) (w 0x9b401c83350a92 0x199c2d682291112 0x9443bb8a210fea 0x250c428830b09a2)) (q (w 0x18bc32b8443070a 0x253c45e8679124e 0x2f5c57f42298032 0x914559425d819e) (w 0x246400c86c684df 0xa4626a82d284f3 0x244214fc34b1675 0xa9643e89190ab2))) (q (q (w 0xaae5af801917a5 0x253a15acbd11431 0xb0e01482b78cf2 0x2fca18ac4530705) (w 0x19c2197c5c106f6 0x14f21a4ccb707c2 0xd3e30885030ac2 0x9da1a8c31b1355)) (q (w 0x22ba1a9ccb700ae 0x242a1b6c8b10032 0x158428f43838cf2 0xe9660e890c8713) (w 0x82451882dd0a6d 0xc743f583350432 0xe941898382874f 0x24021c1c46d1202)))) (q (q (q (w 0x163a1d2c46d0cf2 0xee619a83a9850a 0xc745808c4f1982 0x185432383a5121a) (w 0xe0e33183830222 0xe0e1c1863b1215 0xf1e485802918d9 0x3da1e6c2690669)) (q (w 0xd0a07bc56d1426 0x71c0f68bb700da 0x15f44f741ed828e 0xf465b889528687) (w 0x1c921edc0291131 0x15c4300851f17ee 0xec05d837087bf 0x13e415c82b3055a))) (q (q (w 0x1cb40d982cb05ae 0xd941c8403b8e06 0x3241da40bb87ca 0xae62a986268567) (w 0x1c7a16bc2c912cd 0xc6613a871b0632 0xc7416985f7057d 0x274419a43718c1e)) (q (w 0xdbc5f943918ce2 0x15ac2f986430c8a 0x1e3a1b7c8e10b6a 0x23fa080c0f90202) (w 0x13ac23289970696 0x642498952876b 0xf96234890c87c7 0xfd2119c37b0465))))) (q (q (q (q (w 0xfd60fe8217043e 0x29aa1fcc3e512a1 0xd9c53143fb8366 0x9ac0eb43ff8366) (w 0x33ec142820883af 0x102622c890c880b 0x2f3a1e9c3d30ba5 0x2434232892b0052)) (q (w 0xfe6204891d07f2 0xe221abc3c306ad 0x7a21c4c6010a06 0x1dc4f743c384da) (w 0x35606a80c2881f 0xc6613a83191291 0xd3a208c5db0081 0xd3e2818c7d08a2))) (q (q (w 0x175a0bac5a902e9 0x82220ac5a10aea 0xa44534417849a 0x108e22f8898883b) (w 0x88c20b441d883a 0x105e16d85d70baa 0x225c2a680030845 0x226c33c841c8853)) (q (w 0x227a216c8a508da 0x8b460e86030852 0x183c0dd889d1142 0x10a6452842d1152) (w 0x225c24983110845 0x307444e889f08d2 0x11b444d841d0a8a 0x11b444d842f10e2)))) (q (q (q (w 0x17941724423883a 0xb9630885670c56 0x108e45284290845 0x2294211846f1129) (w 0x10a6190896e8847 0xeaa17cc4e305f1 0xbce1f682f30b72 0xe7c216c26107d9)) (q (w 0x10f63008b04885f 0x110619086430cd9 0x8ca20cc419172d 0x168409e42338c3a) (w 0x4343108456827b 0x113e22d83da888b 0x114665b835306fd 0x191c20e867b1149))) (q (q (w 0x114c227889a88a7 0xa7c0a58baa889f 0x296a0a5c7a9186e 0x157c1194453868e) (w 0x118e30c82388467 0x229c22788a907b6 0x13d21edc4230cfa 0x41c160444f8c32)) (q (w 0x8fa083c621050e 0xb1211fc2db0432 0x71c4b1854108aa 0x55a160c61f0ad6) (w 0x1cc04641578a4a 0x2403381f2811b 0x29bc51f85e50042 0x15b4237845f0c22)))))) (q (q (q (q (q (w 0x10e41e482a88043 0x157447e41f38876 0x18340d042a9911a 0x7de30f81f68343) (w 0x73430f837d17cd 0xb162b0834e839b 0x28213cc5ff04f1 0x84c041434f8bfe)) (q (w 0x15602a83148107 0xb12080c1050201 0x190c14842138a4a 0xb1608683508523) (w 0xed218ac5730831 0x15f4046435188b6 0x89630d8224811b 0xbf211fc23f082d))) (q (q (w 0x183401f42fd84ea 0xc661638318807f 0xd22101c1fd0405 0x187c120434986a6) (w 0x23ec2a8893e8483 0x24fc2a5893486fb 0xb240f688cc876b 0xfac10488d5043a)) (q (w 0x8fc16d84130406 0x11ac1d0826d066a 0x3ca1e4ca670a92 0x22da20bc19b01da) (w 0x31c20cc8ad0aa2 0x82410181f50592 0xb6c209841b082e 0x15241368335047e)))) (q (q (q (w 0x152409383c914ce 0x110c23583c914ce 0xf0a093c0010862 0x6840ce82e30d9e) (w 0xd0465b41a18a06 0x2c3c0098011001a 0x56632181588683 0x222a1e4c41104b9)) (q (w 0x1d62208c9350ab2 0x106c10683410aae 0x16d40ac821b0826 0x3b210dc6570a92) (w 0x3cc0cd85d70836 0x21941d082650b46 0x1052076c5490436 0x5c079c41b04da))) (q (q (w 0xd0643283a10437 0x16d416083490679 0x1544079820c8583 0x21941d083410693) (w 0xb5426c84d50582 0x11ac0768443019a 0x2066c4310002 0xe8410d846b0692)) (q (w 0x86e235800110ca 0x16d422886390755 0x110c26c84d50436 0x11ac07685490032) (w 0x28c210dc4310002 0x2384338833d0676 0x269a160c5b506de 0x1544106417f82fe))))) (q (q (q (q (w 0xb543384017802e 0x11ac21880ed0436 0x1544416420d8002 0x3b416a433b9046) (w 0xcf6000846b0862 0xcea1a0c48309f5 0x1224252817f019e 0x14642e48341090e)) (q (w 0x6740cf81f506be 0xe8443285490306 0x16ec00b80cd0832 0x17b42f082c1041a) (w 0x3b419e81450bde 0x4235821b0862 0x172c0048b82802f 0x79428d835f005a))) (q (q (w 0x5142f085ed002e 0x21940668549067a 0x3b410d82c10742 0x16f423580010862) (w 0x3cc1d04017841a 0x86c1608865002e 0x11ac000843101da 0x15240e48c20802f)) (q (w 0x1574445402d8002 0xb433b80cd91f6 0xaa4000801908d6 0x5c2358001005a) (w 0x236433b88c8805b 0x11ac00b80190002 0x80c20b820881e7 0x8fc16d84130836)))) (q (q (q (w 0x1574446826d066a 0x110c2a4867711fa 0x11ac00b80010862 0x106c20b41e581e6) (w 0x214c19a840b047e 0x68413688a7044e 0x254c06683c5117e 0xb4079850303ca)) (q (w 0x152400c84310886 0x49c23580170002 0x57433b837c805b 0x642358017005a) (w 0x15f451f40178002 0x3ce06382bc805b 0x222a093cb2503b9 0xd5c1ca41a18052))) (q (q (w 0x137c09641dd872e 0x242c00b891a825b 0xe520f2c46508b6 0x277a099ca590266) (w 0x1aac0f4414f829e 0xbaa0fac19d05c6 0x64c12042038366 0x11bc47d4193838e)) (q (w 0x11b400b894e841b 0x24a462d894e8437 0x99c45f42418436 0x7240ce83b48553) (w 0x35c0ca876103e2 0x152415488a701ba 0x5fc45340dd818a 0x7a43b0818301ae)))))))) (q (q (q (q (q (q (q (w 0x1a7406e8c1f0056 0x20d424a8a5d0ee6 0x152410d8929011e 0x314120894f0002) (w 0x5206bc26d117e 0x2145db8c6b042e 0x52042c2a10ec2 0xc40f882650226)) (q (w 0x3762a48195010a 0x44e07c82871a3d 0x253c00080d701ba 0xe6c1be40d78482) (w 0xed206ec54903da 0x6640cd8085028e 0x7c206ec54901ba 0x654042826d033e))) (q (q (w 0x5413f80f9076a 0x2c0200ac54901ba 0x9b402981d3011e 0xed403b8bd5012e) (w 0xb5200ac01506fa 0x9b443b88e90b46 0x41208015010b 0x28043564097929e)) (q (w 0x236413685b500ee 0x42a48015012e 0x35c4f98241129e 0x5610d84310886) (w 0x21640e784410009 0xdd42da8617044a 0x24fc281835304ee 0x222c20880cd0aa6)))) (q (q (q (w 0x42a48241002a 0x156c1064015929e 0x24d204bc0151116 0x25e00a8097087a) (w 0x25c49f85550419 0x2dda04bc88b002a 0x3361af800906fe 0x30cc0f0801d03e5)) (q (w 0x1c8434d86ff13d6 0x277c14b871b0e3e 0x7613a81870366 0x35e00a83ff0419) (w 0x148a06ec20d0029 0xc3c2a28953060a 0x24d40c28275128e 0x3e647181890316))) (q (q (w 0x28842298c9512a9 0x3e4393872b1346 0x35c07480bf01ba 0x9d40c388e3128e) (w 0x540c4821b1252 0x2fe453805f1116 0x31402c8a7701ad 0x276437f829703c2)) (q (w 0x6cc04b87270e52 0x229c13a805f1116 0x346c0f040d7817e 0x314507871f0dfe) (w 0xd1c0d78cb281bb 0xbf400e40f9869a 0x1c7c4f886ff01f2 0x3744ef82970e36))))) (q (q (q (q (w 0x251c06b82b101c6 0x222c0d9809711c6 0x229c13a805f030e 0x35e05f821b1252) (w 0x3241ff81510039 0x2fc06b80e91866 0x17c04b888b0366 0x254a00ec8a704ea)) (q (w 0x6a426183611812 0x25746198333089a 0x32414b871b0d36 0x9d410d892901d2) (w 0xf4205fc0150ace 0x86c49484bb0986 0x83c10640d7802a 0x27ac21c848b088e))) (q (q (w 0xa5c38d872112ba 0x86c494894713be 0x2fc06b801504ea 0x179453f40bf927e) (w 0x257422383610a86 0x35c00a85670c22 0x3e438d829281f3 0x229c49f81a904ea)) (q (w 0x38c06e80be81f3 0x9d404b80f900ba 0x17c00e893f01ae 0x33205fc88b114e) (w 0xe242db83dd08de 0x24d45368503051e 0x2fc0c186830316 0x7449f86110ace)))) (q (q (q (w 0x24a42188443114e 0xa8444580150436 0x744bc8a7e803b 0x2fe49f80150c46) (w 0x297a066c495165d 0x83206bc0c501b6 0x24a449a80cd0622 0x5444580bf0436)) (q (w 0x11bc00a40cd803a 0xe5c2bd8c7481b7 0x35c06ec11900b2 0xd9c659874f0ed2) (w 0x38c4af80db11f6 0xa8404b821b1252 0x23ea06dc01d017e 0x15144a940dd81ba))) (q (q (w 0x374429830b01f3 0x1d40d1803281bb 0x29cc4298571181a 0xa7415180dd01f2) (w 0x10c447d869906ce 0x5444581b3012e 0x1dec52c80cd003a 0x24a405f80db0896)) (q (w 0x5423780d70436 0x112c3bb89a3003a 0xce10d892901b6 0x7401984c30469) (w 0x63200ec21b1252 0x26f43418a2b019e 0x1dbc53f869d1562 0xc4451e893f0ee6)))))) (q (q (q (q (q (w 0x23ec5688835092a 0x86c494846f0cc6 0x185460689351116 0x7600a801d117e) (w 0xce32184df0cdd 0x1d3c3bb8c850295 0x57c4aa854d0916 0x17a449f84ff1556)) (q (w 0x285c07b893515a2 0x110c47186150486 0x742be821b1252 0x4ca03ac8fb002a) (w 0x2c41b38207037e 0x1640ca893f0ef6 0x214c12c82e504a2 0xfb41cf826f049a))) (q (q (w 0x15f42458495106a 0xb6c180846f11f6 0x251c4fe801504da 0x25e00e821b1252) (w 0x25541998363006d 0x257421a8a1502ee 0x13dc3ca87931346 0x27f411f8401012e)) (q (w 0x11bc47d857d128e 0x24a42618015003a 0xe2c27b40378436 0x268c4ae8795142a) (w 0x285204bc4c30ed2 0x10d41c3838d131e 0xe4a04bc4c3012e 0x96414c80590866)))) (q (q (q (w 0xb6c5f1826f0306 0x125441a89fd07da 0x1dec52c877f0d3a 0x6a4078868a8163) (w 0x10ec0468089182a 0xe3463a8a3b075a 0x2c42008403071e 0x122c2be88e3128e)) (q (w 0x9d401b80970922 0x23ec2618075117e 0x24a400a801d08de 0x1ddc4d1877b0436) (w 0xd8c1c38c768113 0x1ddc4d1808906d2 0x124424588e3128e 0x22fc13a8037012e))) (q (q (w 0x11bc47d84c300ea 0x22610d8929002a 0x7243b0812b01a9 0x10f42f385e90042) (w 0x257c49f81df14fe 0x224225895501c6 0xdc04b8495106a 0x130c03a88bf04ea)) (q (w 0x11bc47d821b1252 0x1b5a01bc015003a 0x20d4429895f098a 0x27f404889cb0602) (w 0x151449a826d189e 0x11bc47d803712a6 0x5400e821b1252 0x742be8014806f))))) (q (q (q (q (w 0x1d40eb81f080eb 0x214c409807304d6 0x7401b816d02e2 0xfb203ac21b1252) (w 0x7413581ef04de 0x25e0da801c8113 0x5bc40980730111 0x24a400e809710a6)) (q (w 0x1d441a80370436 0xde00e80150afa 0x23ec10a854d1269 0xb4308893f08de) (w 0xc00a841d0862 0xe4a3801d006e 0x24a200acc5d1251 0x11a44a78c5d08ca))) (q (q (w 0x246c22d8014803b 0x5600e890b0006 0x246c00a845f129d 0x5600e890b0006) (w 0x108a00ec4991479 0x157c11240378c46 0x8245188a1e80eb 0x115c29d86748113)) (q (w 0x2c62038590812f 0x2ce205fc3db1135 0x2fa066c26d0ad6 0x116c44c40d588ca) (w 0x229406a8897002e 0x74a01bc0bf006e 0x2fe0f481f10092 0x35613285750336)))) (q (q (q (w 0x2b6206bc41b0829 0xf6404340db87fa 0x7f412f80a9015a 0x85414583aa810f) (w 0x11b4237857d18b2 0x19dc48e40ad84da 0xbb405689190bfa 0x2b6178801507d6)) (q (w 0x6ac3968703024d 0x12b40658b5e81bb 0x8bc48940cb8946 0x32c5c7891081e3) (w 0xae43ea87a905a2 0x21f4533803711fe 0x23b40a482f108ca 0xec2d940cb81e2))) (q (q (w 0x332c5b5870f10ba 0x1f543e987a913e2 0x299c0d982b90fba 0x52427f88cb10fa) (w 0x118403788ff1222 0x22c432b80cb070a 0x11da01dc0f10c76 0x244443e88ed03b6)) (q (w 0xec2a585530aa2 0x19fc3fb874501e2 0xee32384eb0cae 0x5ca065c5fd006d) (w 0x16d431c85d30b52 0x27f453340f18836 0x1ea41a8851081ef 0xb5407b86270faa))))))) (q (q (q (q (q (q (w 0x152c27f85950b52 0x81406540f79222 0xdc1a8886681f3 0x1f7407c88b10222) (w 0x244443e8a670572 0x27f207cc0f11226 0x3e413685d30cd2 0x13ec078891301ee)) (q (w 0x13640d640f18836 0x23fc3278a3c81ef 0x1ea41a884651676 0xdc5ce87d51346) (w 0x246c14888b100f6 0x564489854b0076 0x13ec21088ed1222 0x3c407b8b5f09aa))) (q (q (w 0x2dac594898881f3 0x27c40f18b7d10ba 0x1f543e987030f52 0xae40d980610fba) (w 0x23b407c887d14ce 0x202c21084ff0a96 0x2f9427d89131162 0x11cc26a81590522)) (q (w 0x245407880f716be 0xec48d86571196 0x2d4c3a940f19222 0x3de43e8a670572) (w 0xdc5ce80cf12d5 0x209c1a580f700f6 0x129447f89131162 0x155c25081590522)))) (q (q (q (w 0x109c4768b5f1016 0x1004210841307aa 0x3e604884b881ef 0x3e2093c0cf04cd) (w 0x49c41384af094a 0x1f7434e846511fe 0xdc458854b173a 0x33403d8c4f1226)) (q (w 0x13c4cb407b81ee 0xc744588b7f0faa 0x2d7c26c85bb0ce2 0x122427584af094a) (w 0x32a431340f790fa 0x3dc41380cf01f3 0x23fa07bca670912 0xa9407b812b88ca))) (q (q (w 0xec48880f100f6 0x2d7a01dc0cb0c46 0x58c26d812d18ce 0x1c2446d868880f7) (w 0xc0c18380e501d6 0x38c413807b108a 0xc3c15881271a72 0x6cc3ee872d0d3a)) (q (w 0xb2446589150572 0x1ee2fe803704ea 0xd4c5a28ab507c1 0x244c2da8639196e) (w 0x157c124407b80f6 0x3c630b85b50a06 0x3c448980950571 0x75403d83010642))))) (q (q (q (q (w 0x17f401b82c90542 0xc8406a82d480f7 0x1ec43e808513fa 0xea453c407b8542) (w 0x313c30d8075066a 0x4ac03d88b1063a 0xfac01b403b8076 0x1ee15a8b9c80eb)) (q (w 0x12045fa833f11fd 0x19c42e980cf122e 0x16f441385ed0306 0xbdc11c8a0f04ce) (w 0x167c0318b8f08ee 0x1f7434e82051222 0xb2c1788037173a 0x25653489130aa6))) (q (q (w 0x21f404a86411161 0x19f448d8149016e 0x4e201dc03b121e 0x35c0dc8b5f0946) (w 0xb9c2c7859f0aea 0x209c067812a812b 0x244c02688ec816f 0x254488854b0aae)) (q (w 0x136173858f08ee 0x21f4040806f12d9 0x1f54313804d054a 0xbdc05b826713b2) (w 0x22c416482890c46 0xbc401b404d8c76 0x243c48d804d00df 0xec48e867b0cee)))) (q (q (q (w 0x13624a890a8077 0x2102040c4e11605 0x2f04420409588de 0x2de25d84c5028a) (w 0x198c18f811105d1 0x62c00540d588de 0x17a414c825d045a 0x112c0718d1f04e6)) (q (w 0x19e4118831d016e 0x1a744ae8111006e 0x35421c87730ed2 0x198c455882311e2) (w 0xc249846f0c2a 0x188c4c189e10032 0x16b4101400b863e 0x23c479825309e6))) (q (q (w 0x2de60688f1183a 0x8c405e842f1081 0x17c12e8823016e 0x278400c80030046) (w 0x9d4237831f0c46 0x6433c80028047 0xba40558094816f 0x2dc118808f1396)) (q (w 0x11bc01b802304da 0x260c00c80030926 0x8e31189e1063e 0x17f404ac6790461) (w 0x6400189830046 0x8e18f862313c2 0xc011860f0129 0x188c4c189e10032)))))) (q (q (q (q (q (w 0x2c4564023863e 0x242a005c46f0046 0x2472011c91b0006 0x9140e940958036) (w 0x175c04d85d08157 0x2ce05981f48137 0x35648e80171219 0xaea06bc111006d)) (q (w 0x2412023c049008e 0x31a024c913002e 0x71c19a83c3043a 0x23b2063c26d0ad6) (w 0x1194475801708b6 0xe9c11240f788d6 0x124c24b88248223 0x4ae014803a824f))) (q (q (w 0x22c2096c029121d 0x11b4494413388be 0x51600c890e8273 0x131446089991079) (w 0x2a5a0a3c4bb0986 0x19e400a41499562 0x124c51e414b85e2 0x20a20afc72113d6)) (q (w 0x180c48086630ee2 0x2c1898a7f0272 0x5de21e891f1166 0x9b42f285e90325) (w 0x5dc43f817f96c2 0xda0bbc8b30ace 0x159c45981771426 0xa6c5cc872082ef)))) (q (q (q (w 0x61624e818b019e 0x19e40bbc46d02ed 0xeaa0c3c52504aa 0x11a41b6418d93fe) (w 0x4cc0c388bf0886 0x5fe2b3817f0267 0x24dc36587711119 0x10f41c1800b0cf2)) (q (w 0x5fc0998a13006e 0x159c0bb85e50302 0x117c2ff86030046 0x156c0c5814e8267) (w 0x4cc53f414f8696 0x16dc1bd85408267 0x15b43088a3e82ef 0x30c0b8811a82ff))) (q (q (w 0x45c0398781102a 0x60c1a1811500da 0xfb441b82fb0532 0x1dcc34e86d5006e) (w 0x7242f385e9147a 0x8405089370386 0x24ac1f18275087a 0x11bc47e803708da)) (q (w 0x28648e817f0266 0x231409e82830425 0x30d400140c3868a 0x2f5c61a41158032) (w 0x64001846d1256 0x2844468aa9123a 0x327401b82750542 0xd7c1ef41178266))))) (q (q (q (q (w 0x34e406e87088237 0x28f40af8cc70ee6 0x37613a855b0316 0x1f2c22386311759) (w 0xc150831712ba 0x30c21a413d8032 0xecc64a813d0ed2 0x305429283bf0782)) (q (w 0xacc06e89370c02 0xc5c08b827502ce 0xa8455483e311fa 0x2844468c9d006e) (w 0x252c48e80190006 0x2408d40c38266 0x84c06185610146 0xacc06e89370a06))) (q (q (w 0xc5c30888fd02ce 0x6400184311296 0xa84050888d1552 0x4cc64e803704ea) (w 0x11bc48e83e3022e 0x16aa050c45f145e 0x2841f240a38446 0x30e60e86790143)) (q (w 0x11b4480834f1216 0x30c011411788d2 0x46e08b8431069e 0x1f2c3d785070531) (w 0x1dcc3b480590d3a 0x12740678aff03e2 0x10041048829043a 0x70c11f82db05e6)))) (q (q (q (w 0x844fe823b04ea 0x28fc1368c0d006e 0x15b41a7861108da 0x45c005862f0266) (w 0x10c41a780230142 0x117c60e811b022e 0x20a421788468043 0x17c3b88227022f)) (q (w 0x28fc60e80370142 0x21fc09986110ace 0x260c22f890f0042 0x10f448f40218c46) (w 0x2402010c46d0042 0x84050c46d08d2 0x117c0a289008043 0x8409c846908da))) (q (q (w 0x46e2e08be88043 0x53c0b382b301b9 0x124c13a82a1062e 0x4ce23483c681bb) (w 0x4cc21883130045 0x30c010413388be 0x30e02f80dc8043 0x21ea010c0210265)) (q (w 0x10d206ec8790696 0x29f400141338926 0xbbc01b41398032 0x12f45be8156827b) (w 0x2aac4f88ab10982 0x4cc24987690ede 0x13fc2a680dd10fe 0x222c43d888108da))))))))) (q (q (q (q (q (q (q (q (w 0x21f400d8469181a 0xe14010888310ea 0x117c30786570016 0xd41fa851a8037) (w 0x180460685710bda 0x6c5d740358042 0xa40b0401b90fe 0x6e236801b1116)) (q (w 0x222a06ec9d11395 0x6c444867d0472 0x19f40d041338c32 0x6c444813310fa) (w 0x10c44c68133911a 0x21ec00b8b92828b 0x21fc00d8889028a 0x15a41bb41338266))) (q (q (w 0x57e0318334828b 0x4ca0b0c67b0265 0x6c44441338cee 0x222c0148b9282e3) (w 0x6e00d88890266 0x5c400d816110fd 0x4ce17180368037 0x3820b0c2ed006d)) (q (w 0xa0401b40e18512 0x5fe14482fe82e3 0x2c020c0c289034d 0x15ec01b41878512) (w 0x65662c80368327 0xda032c065006d 0xfc01b419d842a 0x67e14483bc807f)))) (q (q (q (w 0xda0d0c257006d 0x5401b402d805a 0x2ce0598036802b 0xda056c0ad006d) (w 0xa2401a40378296 0x24240108904806b 0x254411488f88297 0x9d45f641a39232)) (q (w 0xcd40aa8118834f 0xc0c183870a82ab 0x1c34686c501ea 0x276182809c800f) (w 0x3d629f8a750745 0x2c2a0d5c6190855 0x1cb44f882ad0bba 0x19aa0d6c7dd0fa6))) (q (q (w 0x6be30c864309ba 0x6a42d6819f0ba1 0xd9c2628c2f1762 0x153427f8c6d01de) (w 0xb40dd80a11206 0x2c136857d0c1e 0x31b2016c14b1212 0x2ec2050c9090886)) (q (w 0x19b425d85ad034a 0x210a0cfc60f0e22 0xd9c0cf8323005a 0xe0c45780a111fe) (w 0x240c2f184ff0a9a 0x52c13681bb045a 0x2424005890d0c1e 0xe00c8002805b))))) (q (q (q (q (w 0x48a00cc1b30359 0x644f88301032e 0x19f400140198fa6 0x247c19289208143) (w 0x110c1c280a110fe 0x15442ab855d002e 0x19f445940a18002 0x28600180170142)) (q (w 0x894091c2c312a1 0x250c01c8549127a 0x2bfc0128832832f 0x1ddc49989a30166) (w 0xc24989551556 0x65c4a180390a92 0x157c1128a4c8073 0x1d2059c93d0006))) (q (q (w 0x254441987eb0ee2 0x9c449e82c307ee 0x1dbc52c82471022 0xd2c0018493147a) (w 0x24cc01c88890ab6 0x2542059c4c50166 0xfe01f8037806e 0xfc06786631065)) (q (w 0x1ddc4d18c35018a 0x2cc18889551266 0x131424980391112 0xc3433340398006) (w 0x299c2e887c90b5a 0x157c10582691112 0x104194803d0b2a 0x2a0c639862f01c6)))) (q (q (q (w 0x237c4a1844312a2 0x25743b9869d019e 0x127457f87690fde 0x255449e81110006) (w 0x2bfc3b4895d070a 0x198c4198039124e 0xe4416940398006 0x12ec2688951063a)) (q (w 0x222201cc0d70072 0x1a544198771189e 0x10dc063814c807b 0x12743b880cf1112) (w 0xc1a586631066 0x35c01e895109a2 0x22f400180391266 0x2b8420240398142))) (q (q (w 0xfe0538950807b 0xbd410c894f0cf2 0x188422d8927007a 0xe445e8919020a) (w 0x6c407582b08073 0x16842b98518807b 0x11b448c40a186b2 0x31e5b089188167)) (q (w 0x2a5c0a6cab102f5 0xd0c1a5854d0306 0x246401089130016 0x243c68f8c4882f7) (w 0x9e448d85e90166 0x5ec0128826832f 0x24440cb810100da 0x9e430088ff1236)))))) (q (q (q (q (q (w 0x246403280c70c06 0x1960dd8918804b 0x9b41f6817d13f9 0x4065f180be818f) (w 0x2ac40808183186d 0x209c067843f0ede 0x2b4136857d018e 0x2784249834b0a9a)) (q (w 0x191c059890f18da 0x84489891109fe 0x9601280651232 0x24640128a1d1235) (w 0x4040158180804b 0x15f40a080b90796 0x2b4234815f04da 0x1854010846f014a))) (q (q (w 0xae48c80250c1e 0x184c0598679121d 0xac48d8919004a 0x24442cf8034804b) (w 0x244c037830f02a2 0x2464012887d0042 0xd64d18bca8057 0x2cc48780cb1891)) (q (w 0x2462032c06f1236 0xd2c0a440a598da 0x151448d891105a2 0x84489891d012a) (w 0xc04015409590fa 0x246c31d815f1162 0x2c04a86570cf2 0x2cc4878065014a)))) (q (q (q (w 0x312a012c919004a 0x243c21682f7011e 0x9601288270166 0xa448c402b8076) (w 0x256014802480cb 0x29662f8c631251 0x2b62dd84f30f6d 0x17cc32180a118fd)) (q (w 0x2ce193866c8143 0x269a05cc2b30871 0x2462063cb9d139e 0x4aa080c8f90f42) (w 0x116c04a414188b6 0x5343b741498282 0x5365e5834b0a9a 0x136093804d1069))) (q (q (w 0x22cc45780171161 0x5ee0f8801a82a3 0x24aa0bec6771211 0x1bc00a86770196) (w 0x116c015845f124e 0x67e33e81978056 0x67e0cf806f0029 0x65c015845f006d)) (q (w 0x40c4ed4037833e 0x32c01b40fb81f6 0x1a607e8068806f 0x35207eca4d124d) (w 0x2dc49b40d58cee 0xa744a04103923e 0x67e00b81a2832f 0x540be80cb1219))))) (q (q (q (q (w 0x68a0bec46d00de 0x11b40be80170196 0x11ac23280370886 0x110c0cf417d8342) (w 0x257420389a4833f 0x20a40b5880c8347 0x11c20b5c7fd108e 0x110c5ea8195011a)) (q (w 0x65c0054195806e 0x3bc33e89510042 0x65e460892b10aa 0x84005829d1241) (w 0x211c0778677124e 0x6c0cb86791166 0xc04198826f032a 0x540998271066a))) (q (q (w 0xdc065817d00de 0x19f463141938326 0x5f4065806f002a 0x65e23388ee832b) (w 0x1bc00a819501f9 0x36207ec0cb02fa 0x230440a88550346 0x110c62881270cf2)) (q (w 0x40c0ce801a824f 0xc2c07780b5053a 0x24044238921093a 0x49c49588b31052) (w 0x84005846f08d2 0x64c0d0816b01fa 0x5409e80370196 0x1be06b817d00de)))) (q (q (q (w 0x4e40308a4f0ee5 0x35e65b80a48197 0x1e72033c0670035 0x313c45b40fd8cfa) (w 0x9b44e5884b01b2 0x151449687710036 0x29f43b4895d0042 0x840fc806f019e)) (q (w 0x24b406188b681b3 0x11b449085450cc6 0x36441680910036 0x2c010893900de) (w 0x2bd406e86708187 0x1c4206cc147107a 0x2e8c05f40dd8722 0x6c3b980cf0afa))) (q (q (w 0x23c1888a3d102e 0xc8c2a282691092 0x30c010832105aa 0x9d415084930016) (w 0x12ec06e410380de 0x29f43b4895d12aa 0x1bc00580c3019e 0x55407183fe824f)) (q (w 0x6c02f85550366 0x268c08a80c513fa 0x25543bf87770e06 0x30c08180dd0976) (w 0x31603782750016 0x9d400d805f07fd 0x6ec048882a81bb 0x2aac54880cf01ba))))))) (q (q (q (q (q (q (w 0x1bc06284c501de 0x124c00580c30c1e 0x22d4331882a818b 0x2441b8881e8207) (w 0x2d400d84bb01c6 0x151408183111556 0x13141b880d88207 0x38c4ae89550976)) (q (w 0x33c53e8a910ed2 0x1bc24980c50206 0x31600580c30cae 0xc8c0dd8ae71091) (w 0x69c093805f054e 0x12ec1b8821101de 0x1a744ae89f112aa 0x2a443b9876901c6))) (q (q (w 0x1bc067849d14fa 0x31400580c30c1e 0x3bc04880dc81b3 0x10bc03788471052) (w 0x2c061846d1052 0x20a2048c0c501b2 0x30e23688b30cc6 0x24606280d90122)) (q (w 0x30c04886790d95 0x22cc455891e8187 0x255432d830908da 0x25744f88a2f03f2) (w 0x8400581390ed2 0x30c03780cf0122 0x55c2cb829e818b 0x22ac25e89370a9a)))) (q (q (q (w 0x27c419b800b12aa 0x255c460876f1562 0x24401086791282 0x30c514876912ba) (w 0x4d2061c0c500de 0x23411f88150802 0x9f41f6826f13fa 0x37454887930ae2)) (q (w 0x2aac077895d126e 0x1bc628885512aa 0x8405b89410886 0x2fe0c180be811b) (w 0x1a742be826d0532 0x28a412e877300be 0x10bc41b827d030e 0x124c00580b7011a))) (q (q (w 0xa8404886470042 0x2e03780c304ea 0x29ea046c091145e 0x1ed43fa852b0a52) (w 0x1ddc3bd8a211852 0x944268830b14e6 0x2fa048c36704ea 0x15f41368299030e)) (q (w 0x33c09c87730d3a 0x24442381b51052 0x191c010846d1242 0x1bc06182750542) (w 0x2604046862f0016 0x2c08b40918016 0x17c12e808d017a 0x1bc06182750122))))) (q (q (q (q (w 0x117c012400b88da 0x2e311800b004b 0x188c00580030049 0x117c23480228017) (w 0x188c22f8094804b 0xe940164025804a 0xb6311800b004a 0x1bc01683190035)) (q (w 0xe0c45786230296 0xe94486402d8016 0x9401689030a8a 0x6a005c4690016) (w 0x1bc611802593fa 0x2482016c00b124e 0x191c1b0836701ae 0x248202fc18b123e))) (q (q (w 0x2744958b450032 0x7740ec807b0602 0x12ec07486810e76 0x62c02f8447089a) (w 0x248c15083170312 0x1d543e9895d0aba 0x1f74396835d0fb6 0x17e16482751846)) (q (w 0x114431c83f10ba9 0x2362af8cb70b6a 0xb2461189ad0fb9 0x17e2ae800100be) (w 0x8cc2af8a7518fd 0x308c10287dc8123 0x25601089270592 0x138419785f311c1)))) (q (q (q (w 0x15ac1eb8c7f013b 0x6bc31c8877019a 0x2afc2a340b78b6a 0xc8418e85f308ae) (w 0xdec5a288e112ca 0x2f630b85b509c2 0xde4598095006d 0xdc00d4095863a)) (q (w 0xdc2fb8c8a806f 0x247c22186170cda 0x216447786390122 0x6bc05b80bd18fe) (w 0x216447780950b6a 0x24448f80bd18fe 0x110c05b81af0036 0x1ba01bc6390b6a))) (q (q (w 0x844938557026e 0x243c19188470602 0x24618e88b3006e 0x8ac124818b1695) (w 0x1c9c3d4840f0036 0x165410f806f05ae 0x24447785690ba2 0x18e430b85b50a0a)) (q (w 0x8449382d50602 0xc8c42380ef0642 0xc744598037121e 0x247c04280f08043) (w 0x86190831d0042 0x157c04683750141 0x19b42f985e3006e 0x2162da86170042)))))) (q (q (q (q (q (w 0xebc1f980a30ba5 0x845a2812d0c72 0x21604280370b6a 0x18e404289cb09d1) (w 0x843368643168a 0x8601b85b50c2e 0x1e3a01bc10f0575 0x2163b0802908b2)) (q (w 0x1e02048c57f0035 0x214155867b08c6 0xedc1d887610776 0x2540a4879c812b) (w 0x117c3e640958ec2 0xeec04282ab012a 0x2161db83b10ec2 0x34ca04ac67b0585))) (q (q (w 0x5c407940a1858e 0x2ce30d80b28147 0x812043c24b010d 0x185c04b40b7858e) (w 0x1e19b8006812f 0x6a05ec2c71359 0x66400d40bf84c6 0x31612d801a8187)) (q (w 0x6a066c26d0035 0x15ac00d40d78aea 0x1ce039801a81b3 0x6a03bc0770035) (w 0x1ac00d406d80da 0x3760e0801a80d7 0x6a074c1c30035 0x71c00d40f18392)))) (q (q (q (w 0x40e0cd801a81e7 0x6a038c0710035 0x7a400d410f838a 0x45e0f3801a822b) (w 0x6a093c1ef0035 0x7540e7401b83d6 0x4e60ea81d0826b 0x49a09ec67d0109)) (q (w 0x19f44ed4147819a 0x1e720a5c08508be 0x2ca0a5c14b08b6 0x23a059c5ad1462) (w 0x119407e4155819a 0x52c3c74085810a 0x1d7c09e879d002e 0x2c4ed4085810a))) (q (q (w 0x40c00d4085810a 0x41c04240bf817e 0x4d406c40fd80da 0x16d42f9853d0a8e) (w 0x35c2eb410791c2 0x4f620d85a1019a 0xda0a5c2c900dd 0x3340534037821e)) (q (w 0x5c61a5818482af 0x319207ec0f301f9 0x2c4938443025a 0x3cc06c812682fb) (w 0x5f4010892a81e7 0x24045608196830b 0x64e00589270002 0x27c4016c7d30059))))) (q (q (q (q (w 0x119c47785511582 0x656490800b124e 0x5e63b9862502f1 0x112a0abc1571165) (w 0x64a0cbc44d07ce 0x20fc2fb81a915ae 0x24ac30d831d1a3e 0x1f4c4f8855302fa)) (q (w 0x248403782cd0572 0x64e0058927030a 0x22cc233805f11dd 0x448080e30326) (w 0x614490806f0aa6 0x249c221812d1252 0xd9c5e1405f8016 0x240402f846711de))) (q (q (w 0x154c15c80010fa6 0x1bc0058927059a 0xb202fc1851242 0x38c47783671786) (w 0x24ac18e883f08ce 0x24040c2892102fa 0xb600589270002 0xc040fd8c410891)) (q (w 0x52c0be892b055e 0x25743ee872d04ea 0x2c4938b9d0fa6 0x614490836700de) (w 0x66606689ca8327 0x23bc0c980ef108e 0x240401688b308ce 0x24ac00589270002)))) (q (q (q (w 0xb60d4805f02fa 0x15444778077028d 0x249c0d4802d0a92 0x17c0c289210016) (w 0x2bfc0678178805b 0x23c0bd88290306 0x152423380cd1202 0x2c493812d1252)) (q (w 0x1bc0be892b0886 0x26520a3c05f00ee 0x249c47781470002 0x2c8414941478016) (w 0x1f743e9869d13e2 0x87405941798c4e 0x22cc18e80dd032a 0x5ec0c181790592))) (q (q (w 0x24041b3802d024e 0x24840a385510002 0x5f4495805f030a 0x6005892700de) (w 0x27c43e98b9d02ad 0xb406b891f15ce 0x61449081470aa2 0x1bc0be892b00be)) (q (w 0x64a016c00b124e 0x21408988b301de 0xb4000806700da 0x5f44958199108e) (w 0x24840a3855100be 0x3340058927030a 0xe742eb400180be 0x113c08185a30a3a)))))))) (q (q (q (q (q (q (w 0x33418a8c7f09ba 0xe642a48619015a 0x24842a888ef0aa6 0x4487402d8042) (w 0x29422e812c8003 0x17c016800080bf 0x17e2cf824e805b 0x248448f8021014a)) (q (w 0x15742a88557019a 0x862a4802d11de 0x1a740d384591201 0x4b40a58b9d0fba) (w 0x34fc17b882900de 0x9844eb402d8042 0x33c41480ad87da 0x1a7413384591202))) (q (q (w 0x2ce0378b9d0fba 0x41418e83b91a3d 0xbe2059c0b31166 0x374051412d8c32) (w 0x2051c16100ea 0x8401680a50166 0xb3465482b88003 0x33c24a80f88043)) (q (w 0xea016c2cd0ab2 0xa52014c02908c6 0x2ce22e81050702 0x2e7205bc0b70fb9) (w 0x51e06780f99952 0x16d442c81af0021 0x16841e985208297 0x58618e803682af)))) (q (q (q (w 0x1341be81470029 0x8c0b088bf106a 0x5dc07a41798862 0x16d406c80f1035e) (w 0x8c30c80cd02f2 0xb400a40f58862 0x33c010402d926a 0xb41a9893f00de)) (q (w 0x10c402680f50043 0x14c05f402d906a 0x4426e8295089e 0x540a383b5062a) (w 0x5843db88bf0296 0x84066809100d6 0x13441a802d06f2 0x19f42188023015a))) (q (q (w 0x2400780010052 0x214c26283ee8043 0xb65ce87d31396 0xc740878047024d) (w 0x1164015802d117e 0x33400a85511216 0x19f4485846711f6 0x4bc0288168805b)) (q (w 0xcc08586450356 0x2d5c5998323025a 0xce30c800f10a6 0x602028c4591215) (w 0x43c0238117043a 0x131420688bf063a 0x144015801506ce 0x23ec2a880cd0012))))) (q (q (q (q (w 0x35c67f890b08ce 0x5633e80cd005a 0x302410f804b0035 0x36407886ad0ba2) (w 0x5449f85b506a6 0x310a00ac67d019a 0xc7400dc8bf12be 0x13a40e6801a805b)) (q (w 0x37c5a285f30c86 0x16d401584c5005a 0x11640a18353126a 0x1a74050806e8037) (w 0x7dc45f8b7f0fba 0x214c19180df0bee 0x16d41a989350036 0xf34202401b9216))) (q (q (w 0xc8c30d8109037a 0x11e0ad8018805b 0xb2c0378b9d0fa6 0x23ec1b3802d117e) (w 0x214c019802b08ce 0x154c33e890b0cf6 0x8dc611402d802a 0x116401584c500de)) (q (w 0x24fc485846711f6 0x6c49f802d0036 0xa433e8021002a 0x32cc47d40158002) (w 0xae43e984c508ce 0x4e441f401b859a 0x11a010c0ff037a 0x23ea016c7d306ce)))) (q (q (q (w 0x8445f802d08ce 0x154c15c801b10a6 0x34ca00dc2cd0a4a 0x8634e806f059a) (w 0x1f7401080a7117d 0x23ec0468c23126a 0x6c49f863908ce 0x54015890b00de)) (q (w 0x6e000867d0052 0x16d442c81af0009 0x19f4028801a8043 0x4e200dc0010052) (w 0x17dc214866d0b6a 0xc7466181051a3e 0x2b443e0402b8c32 0x308c2af87d5126a))) (q (q (w 0x1447d8a750aba 0x2d142f984e11692 0x6bc31c82cd01be 0xb621880230b6a) (w 0x1a4428b83cf0671 0x3240d887a9009e 0x53c03d87d501a2 0x236447d818b16fe)) (q (w 0x9dc0a2893515a2 0xb54190820b026a 0x238c2da802d0602 0xac45f806f059a) (w 0x204a016c4310046 0x60c20f81e100c2 0x16840ab88fb0ba6 0x17cc2708005062a)))))) (q (q (q (w 0x6bc33686710bc6 0x20d2019c61909e6 0xcc2de8a2907da 0x1c0c4d189350602) (w 0x1f743ea80b700f6 0x24fc2a982b90366 0xb3401588bf005a 0x6c218802300de)) (q (w 0x5400080290cfa 0xae233837c8037 0xe5c1b384590075 0x22fc5ce87db0eaa) (w 0x1cc0428c750226 0x23ec49f805900da 0x29c0e9402d8cfa 0x364048802d022e))) (w 0x33404781870a92 0x67 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033376864),(1,8322211925),(2,1135026966690889852),(3,2150148362716445149295238034014212),(5,249),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,140202766033017),(11,123703179010133),(12,7647099837095935669056811355791401),(13,140202765918249),(14,12544348975606958497865),(16,77078319199895484750176380),(17,138552828133500),(18,1556520),(19,1116997723230240798),(20,17114833017),(21,9298194958170220077161),(22,2843688055658136283796310680898026561023156264),(25,42374254109808753327772976914069102632),(26,15385039471619370197012),(27,968378385771323432),(28,9150125539249365631007),(29,14362288214),(30,93693817303195486557298695),(31,1116993324714016888),(32,4612235516961259692061),(33,140203236507807),(34,130868802688602808906743815),(36,8486515701484524347494),(38,1135023664799686749),(42,126457260597399),(46,28412966746644430125842454),(47,1139538264577581232),(49,2072753),(50,139104865665144),(51,9195020328),(52,110511590113415),(54,9195003944),(55,52),(56,110510113595432),(57,9731907624),(58,1425460),(59,13490004008),(60,15099961385),(63,1697908742404104223),(64,9408956492909435781240),(65,1207024624592855044),(66,9798992004),(67,7047444451863477420164),(68,631423173033954123608812273836),(70,1148544913942167752),(71,17114202269),(72,15638011944),(73,28413151353713248545513494),(74,136347965464663),(75,5172633488774476053746941877870742),(77,76775497453693314379677870),(78,1148545463832207567),(79,262474421489161483201370275844),(81,135252211564584),(82,139654889996409),(83,17114259632),(84,860283745827127432),(85,1035932929870848134),(87,114358941221000),(88,99135754568056224639950865),(89,77077507489113046001311878),(90,31133566511758590756855830),(92,119998431797099967476572166),(93,886464203882927368394676707396),(94,1950088878778294308),(96,140202632208543),(97,95118829854760),(98,11879702568),(99,4464580470439084851220),(101,141571921717750134243741863853409708441617),(102,1450024),(105,5030587289350263811487800436637816),(106,9371959417022582857849),(107,15638241320),(108,15638257704),(109,126457260597391),(110,100617059360808),(112,7822122130718134927413),(116,127005338427432),(118,77077322990138862961893481),(121,1040432131048800296),(123,15100485704),(124,36573843380487762775285780),(125,1117010915222388856),(126,8523364136588206456872),(128,846825948168123464490605592598),(129,125905692565544),(131,631423777496845909927753269382),(136,17114652855),(137,17114259603),(138,1044931881714614312),(139,792724804889280552),(141,1148544913673674942),(143,2150128559605231334346751075393563),(145,1144050652847808599),(146,1072132850145304848598319947829),(147,1044931881714384936),(148,130869429986006400537894943),(149,16980295801),(150,140202162249885),(152,13489864788),(153,1531956),(155,36573843357957120254713887),(156,1035923583015108649),(158,125909182554152),(160,16980385913),(162,1071983719337238694),(164,2072801),(166,31133566511757490439618580),(167,30528513220555479965835284),(168,7896161326732369723446),(170,17114046504),(172,140203236532443),(174,9371981927318366920809),(175,2072766),(177,17114456223),(179,26296830053484765202685959),(181,1008893188419747873),(184,309515538334565624204746891293),(185,17114202284),(186,1044947826982125741),(189,1044931881580167208),(191,1135009372222750773),(195,138550210428981),(198,9298230997419579277477),(203,188022327468054),(207,628948501659724939818521256021),(211,11363577186163427287069),(215,140203706245335),(242,138553565610105),(256,8781695134059420057773),(260,12483674284),(274,140203303690423),(286,129757942767783),(291,99135754568056224505733137),(302,4612068855185597153309),(317,9150287688079015387221),(318,9371648620261259255829),(326,128108607766600),(328,140202833830071),(345,14647097636781151133702),(347,1135043454063018081),(349,104465886920854),(354,118209782366367),(359,9408965508355497320620),(361,140204511576247),(362,17114325164),(364,140204511649982),(368,12654934852911363571720),(391,11437445230550093045801),(426,124807321936022),(429,1008928926440464542),(441,9371981942711529709673),(446,9298194951023394496617),(448,1035941177416278150),(463,11812462749),(470,15053020595190753755202),(484,4612172453920146628637),(485,16979984551),(500,2072735),(502,1425565),(508,17046683732),(509,93695551301644764466978838),(511,255041944922841821394422276118),(514,1107986125325435030),(516,139652406165588),(535,1302685),(546,8191322758108935544991),(551,140202632470700),(552,9408879935014238273736),(561,17114833111),(571,2072750),(575,1148518522240204950),(634,140204243140780),(654,1062977070777794724),(704,9150634525732254580777),(711,1523889),(796,17114652849),(797,2072759),(817,1499293),(824,140203706269886),(840,1842008532686258180),(841,9924825742699498405954),(846,3547445),(874,3547421),(897,3547433),(949,1116992766971650089),(971,3514721),(987,1148545462221480112),(988,56829324605287432133439569433671221335),(997,227057339220018),(998,1117012568181407864),(1022,711654512695975969),(1031,9408852905719624155286),(1048,954875284611965065),(1068,140203236368585),(1079,1391665616876118045),(1124,9371972920119112179817),(1128,8412670170691841892436),(1136,140204511650014),(1188,11363649243757330972713),(1198,3383639),(1202,140203706269907),(1206,1035937873579024425),(1214,136352931709012),(1215,8053751880),(1221,1148505326489878670),(1231,1148518521434792086),(1233,3416405),(1253,17114202271),(1272,3383655),(1284,140204176162999),(1300,1531277205324603421),(1321,14610298737421724516418),(1324,3481929),(1329,26296719373020322945351702),(1338,130857454641328),(1407,1531292598487392285),(1417,227055460081686),(1436,1148545463832150192),(1442,140203236507838),(1463,12987449133546267705376),(1465,1148536114761842847),(1483,1044961021591658672),(1485,309517654655852345189688967188),(1486,1693419987324559413),(1501,1878054376632131613),(1505,227054990180374),(1506,15200585535083281694728),(1509,12544240884268099248148),(1525,140202833731774),(1536,12544348975607361216585),(1537,1148548761964232863),(1553,1693419985244168233),(1584,1144052860461187169),(1587,123709957972125),(1588,14295171158),(1606,118211661512887),(1619,229254349103124),(1625,1860043277261791305),(1633,118210252169382),(1679,140200014921878),(1692,11363446580124630491177),(1701,1076464776828543126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1dc2da802b0059 0x88c019817b0ba2 0x3340b980cd0cfa 0xb616a80248057) (w 0x6c037802b043a 0xae0008029002a 0x49c00280b303a5 0x1dc3db802102ea)) (q (w 0x31a010c0cd0122 0x2ac45f81170306 0x20d40678335063a 0x23c0c3802106fa) (w 0x2f2c49a4033819a 0x1f5408a89a301ae 0x74c0638b9d0306 0x1b40428113117e))) (q (q (w 0x20d4067837d0066 0x23c0c3802111f6 0x13840834021819a 0x29d40d78201000a) (w 0x842da80d9044a 0x8c0268619005a 0x23c0c3802b1216 0x5400d80cd00de)) (q (w 0x16000867d0052 0x1f540a288c90c4d 0x11dc65385b901d2 0x20dc13e849500be) (w 0x230416480d905ee 0x3f200ac0cd00de 0xfe400a80f300ce 0x57407c4015819a)))) (q (q (q (w 0x167c11e809a8037 0x5ec0c180c706e6 0x6c0488077024e 0x334037827d092a) (w 0x230420482f7106e 0x49200ac0150c76 0x2e743ee806f059a 0x54204806f1182)) (q (w 0x19ec00280a50256 0x18c02f401b8002 0x154c2ac8941126e 0x4ac00a801b0a92) (w 0x433d8005014a 0x18c2af805e8003 0x29431d8000802b 0x4c0424001800a))) (q (q (w 0x2002c00d0022 0x1a4c041400d8282 0x4ec09f8121003e 0x4e22d80008023) (w 0x54400b81371085 0x6e00084eb0076 0xb5419180ed08b6 0x7e00080250602)) (q (w 0x6407784db1085 0x9d4475836707fe 0x1240a880170c4e 0x1e44b680130076) (w 0x1bc00084eb003e 0x6623280008027 0x104c00240138026 0x3640668b3914ea))))) (q (q (q (q (w 0x210a00fc5b502b2 0x5c468862700fe 0x135c01d845102a2 0x2d1408d8c030976) (w 0x7c03c85b509d6 0x203a00bc0010026 0x185c083854700a6 0x23842f985b512ca)) (q (w 0x16a42e9402189ae 0xdec00280238836 0x3b4134801b0042 0xc0416a83230642) (w 0x16d40008159002e 0x4232806f0026 0x1f4c0718bc28027 0x9a46118367080a))) (q (q (w 0xec0248187019a 0x3422d8663066a 0x4c18e861b01ee 0x16842c040178002) (w 0x163c2de8a750ba6 0x186c09980a300ea 0x6c23280168037 0x2fac002841b0c46)) (q (w 0x40098291063a 0x72c4ae87b8802f 0x8c31380890fa6 0x17d42fb803b0c72) (w 0x157425d84d70be6 0x2d1416c8a0900f2 0x1400b85b5003e 0x3dc18e829117d6)))) (q (q (q (w 0x792009c0010026 0x34000845b01aa 0x2006c0190026 0x6006838501ee) (w 0x16d40d7809d0009 0x16d406c800594ea 0x352c167400d819a 0x294a009c1fd0656)) (q (w 0x25a00bc4bf0172 0x4342fb899f0bf6 0x9d469c401996e6 0x5a4007812e8037) (w 0x4b406d80550702 0x186427a81ff088a 0x16ec5a282d30c86 0x4e2010c31d0ce2))) (q (q (w 0x17dc02b80130032 0x4342228b73133e 0x35c5cb4013865a 0x8e18d80368033) (w 0xc6c66180dd08ed 0x4e27180128053 0x110c015cc691211 0x253c17b827b005b)) (q (w 0x124c0154033924e 0x116c22189270066 0x1c40bd402b8016 0x254427180208067) (w 0x24401940218cf2 0x21410480c30042 0x17ec143828501ba 0x8c18d82c50576)))))) (q (q (q (q (q (w 0x5ea010c0cd021a 0x2142011c51d1062 0xa615080390052 0x101c27b8bbb0f29) (w 0x21a019c4c702da 0x46408b84770062 0x33403983cb02be 0x11dc01780a88063)) (q (w 0xf2c0af80fb022e 0xbe06680730062 0x214401780331021 0x249c419802b07d2) (w 0x69a018c927056e 0xc4019c76b10de 0x249c47c8833005a 0x110c6344031917a))) (q (q (w 0x5ec03381d2806f 0x2dbc00c403b822a 0x1c8425d80810f2e 0x60c0818299089e) (w 0x9d401580d70076 0x11200cc0cd117a 0x6dc075836b00b6 0x47c00886910116)) (q (w 0x2ec090811d075a 0x27c452c85970276 0x1da43b78b9b0daa 0x15340c8818f0ee6) (w 0x53427f8bcb0696 0x253c0c380191266 0x272c428816d08c6 0x237c4a1802b019a)))) (q (q (q (w 0x20cc06788bd127a 0x254401b89090066 0x249c47c88330062 0xd43ca4011917a) (w 0x33c00a84f71266 0x5ac2638407005a 0xfa401788511022 0x254449388330056)) (q (w 0x344a882b7001a 0x53c499400d924e 0x20cc01680cf002a 0x18e4002401591f2) (w 0x24cc4a8855f0b6a 0xdc48481710cf2 0x343b58015129e 0x249c47c88330022))) (q (q (w 0xa4010894e800b 0x36150803910a2 0x3431d801318c1 0xe4428831b191a) (w 0xa8447c80371212 0x117422d8927000a 0x1417b82b6800b 0x340478950801b)) (q (w 0x5a008c005019a 0x13dc1a3836b06ca 0x29643cb8247072e 0x1c9c394872b1346) (w 0x5bc20380610aaa 0x6c0c480068027 0x1e6c381869d03c2 0xf40a980e509ee))))) (q (q (q (q (w 0x5bc009830f07f6 0x6cc2aa8061080e 0x9c4047400784ea 0x116448480071022) (w 0x250c46f802b0886 0x1dac45e812d10a2 0x344a880050cc6 0x249c47c893d0022)) (q (w 0x12003c45b08ba 0x18e4047400d85ee 0x14003867912a2 0x116c493800d129e) (w 0x1f404f40058016 0x3663380d2800f 0x460028065129d 0x9d416381b314c5))) (q (q (w 0xe7c06283ec8027 0x140918918802b 0x1404a8918802f 0x3344e580168033) (w 0x2340c6817a8037 0x8606680d90b6a 0x2bc19a822105a9 0x13dc20084071022)) (q (w 0x24f4080895d0f26 0x8647c80cd0042 0x101c27b8b130f25 0x5c01080731022) (w 0x23e4323849702da 0x246400d8851098a 0x5540914021800a 0x1448c80211066)))) (q (q (q (w 0xa64e581228043 0x125c23380931211 0x5c0aa802b9066 0x840148851098a) (w 0x440028919019a 0xa600988bc8043 0x12ec261804312a1 0x2524589871a805b)) (q (w 0xffc49e808d1266 0x23e4002891904ea 0xd9c0608028805f 0x130c0168951127a) (w 0xa600289190976 0xd9c2aa82e10201 0x204449e8061080e 0x25444e582710c72))) (q (q (w 0x246447c8029012a 0x9c40534029800a 0xb40588810805b 0x4c3bd88bd14b2) (w 0x23e41b385550202 0xba009c0051232 0x44445e402f858e 0x2544009893d005e)) (q (w 0xa442884c5012a 0x2f12009c0051232 0xa61b385551966 0x9d4017c25d12f9) (w 0x30441988bd0ed6 0x13144a88851085e 0x1448c84bb0986 0x6cc02e40318026))))))) (q (q (q (q (q (w 0xb1c13a80051232 0x9d4163802e8067 0x22f407f847e805f 0x163c13482dd005e) (w 0x4c21789cb1066 0x1448c809512a2 0x140158918805f 0x22f433180130062)) (q (w 0xae018893d0066 0x13dc18081290f35 0x1ff4321849705b2 0x1dac20084251066) (w 0x1edc04787cd117a 0x18e442c82251672 0xbc428802b051a 0x2464018809512a2))) (q (q (w 0x840098385000a 0x6401f40118022 0x1448c80ef117a 0x4400d8851019a) (w 0x101c03080288027 0x24f40b284bb0033 0x163c31c881105be 0x5c4e5832304e2)) (q (w 0x23e407180ef10a2 0x24f200dc0051232 0xb6440884bb0032 0xc7401685f70cde) (w 0x22f400b8d1f0c36 0x1448c88f90036 0x66009801101c6 0x25fa00dc49312fd)))) (q (q (q (w 0x861c289190006 0x24034846701c1 0xb7c4c58099001e 0x10bc138858f04c2) (w 0x1a004c9cb02c6 0xa6409f84470312 0x1da434e86d512ba 0x11cc51480cf0ee6)) (q (w 0x23c3e688330262 0xd6c2dd893d02de 0x19b416c88110b1e 0x9cc2fb82850cde) (w 0x347c30d831d005a 0x131407380ef117a 0x8400d800910a2 0x4c00c8385002e))) (q (q (w 0x24644a1801101c6 0x249a003c4eb000a 0x5540cf400988ca 0x4f406b8022801f) (w 0x1f2c14c850b1266 0x2bfc3b987690d3a 0x2448480cf0082 0x22f413a89510c5e)) (q (w 0x88c419846b129e 0xcd416d817f043a 0x1c49380cd0292 0x3bc05a89328023) (w 0x242442880d7093a 0x11944e5893d0076 0x5fc10e8011003e 0x1448c8833030e))))) (q (q (q (q (w 0x23e40a4894f117a 0x33419a82db08d6 0x2422008c007124e 0x440048015001e) (w 0x249c002891908d6 0xe4013400f800e 0x249c2328909004a 0x23e400782a1000e)) (q (w 0x3e003892708d6 0x67a004c0070011 0x1e412e8833085e 0x9d40038927001e) (w 0x244848003117a 0x32008c0051232 0x3626d832302c6 0x30040cb801d14a5))) (q (q (w 0xacc05e87730efe 0x234499818b029e 0x250c46f83ff127a 0x9d447c81670006) (w 0x1c4938079117a 0x1448c80091212 0x2142009c011001e 0x4c07180ef001a)) (q (w 0x3c03c825d1066 0x242400188bd04ea 0x249c00289190012 0x23e2004c011000e) (w 0x3600482a10072 0x204428d85490195 0x94c13881a90bc2 0xcd415d82bf0306)))) (q (q (w 0x1a7418d829b06aa 0x9cc2ca877301fe 0xf2457f893310a2 0x33c0b8800d04ba) (w 0x246423289090006 0x249c0078079000a 0x20cc00488f9000e 0x249c23580090cc6)) (w 0x1bc000800b000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h41 h58 h59 h64 h76 h80 h81 h92 h94 h96 h108 h120
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3900,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1064 85),Z2011,(R u121 Z2974 121)⟩,⟨⟨Z265,Z4026,Z265,Z265⟩,(R u121 Z1265 121),(R u101 Z2304 101),Z3317⟩,⟨⟨(R u76 Z546 76),Z4115,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1553,Z2511,Z3514⟩,⟨(R u21 (R u1 Z849 1) 21),Z1814,Z2697,Z3733⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3947,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u94 (R u85 Z1110 85) 94),(R u120 Z2054 120),(R u121 Z3041 121)⟩,⟨⟨Z372,Z4044,Z372,Z372⟩,Z1341,Z2356,Z3345⟩,⟨⟨Z622,Z4134,Z622,Z622⟩,(R u96 Z1588 96),Z2592,Z3569⟩,⟨Z927,(R u37 Z1873 37),(R u120 Z2791 120),Z3769⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3969,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1158 85),Z2168,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z447 65),Z4064,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1391 u92 92),Z2387,Z3417⟩,⟨⟨(R Z719 u80 80),Z4153,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u101 (R u65 Z1698 65) 101),Z2643,Z3639⟩,⟨Z967,Z1905,Z2849,Z3818⟩⟩,⟨⟨⟨Z160,Z3997,Z160,Z160⟩,(R u120 (R u96 Z1217 96) 120),(R u108 Z2260 108),Z3225⟩,⟨⟨Z510,Z4098,Z510,Z510⟩,(R u94 (R u85 Z1482 85) 94),Z2425,Z3475⟩,⟨(R Z771 u80 80),Z1765,Z2675,Z3670⟩,⟨Z1013,(R u37 Z1959 37),(R u121 Z2930 121),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3906,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2032 u56 56),(R u121 Z2978 121)⟩,⟨⟨Z300,Z4031,Z300,Z300⟩,Z1288,Z2329,Z3322⟩,⟨⟨Z555,Z4121,Z555,Z555⟩,Z1571,Z2547,Z3521⟩,⟨Z897,Z1822,(R u37 (R u21 Z2719 21) 37),Z3749⟩⟩,⟨⟨⟨Z61,Z3952,Z61,Z61⟩,(R u21 Z1131 21),Z2059,(R u108 Z3086 108)⟩,⟨⟨(R Z400 u80 80),Z4049,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1355,Z2365,Z3353⟩,⟨⟨(R Z644 u5 5),Z4139,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1596,Z2598,Z3577⟩,⟨Z936,(R u37 Z1880 37),(R u120 Z2795 120),Z3776⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3973,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),(R (R Z2192 u41 41) u44 44),(R u64 Z3160 64)⟩,⟨⟨Z469,Z4082,Z469,Z469⟩,Z1398,Z2394,Z3441⟩,⟨⟨Z734,Z4159,Z734,Z734⟩,Z1724,Z2647,Z3645⟩,⟨Z972,(R u37 Z1910 37),(R u120 Z2888 120),Z3830⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4006,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u120 (R u96 Z1223 96) 120),(R u108 (R u76 Z2265 76) 108),Z3257⟩,⟨⟨Z528,Z4102,Z528,Z528⟩,(R u94 Z1533 94),Z2430,Z3493⟩,⟨Z776,Z1774,(R u120 Z2679 120),Z3707⟩,⟨(R Z1037 u92 92),(R u37 Z1970 37),(R u121 Z2934 121),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3915,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1083 21),(R u120 Z2043 120),(R u121 Z3027 121)⟩,⟨⟨Z331,Z4036,Z331,Z331⟩,Z1302,Z2340,Z3327⟩,⟨⟨Z564,Z4125,Z564,Z564⟩,(R Z1577 u32 32),(R Z2562 u58 58),Z3543⟩,⟨Z903,(R Z1839 u44 44),(R u101 (R u85 Z2745 85) 101),Z3757⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3956,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1141 21),Z2117,(R u57 Z3111 57)⟩,⟨⟨Z406,Z4055,Z406,Z406⟩,(R Z1365 u59 59),Z2371,Z3384⟩,⟨⟨Z671,Z4143,Z671,Z671⟩,Z1605,(R Z2616 u59 59),Z3608⟩,⟨Z944,(R u101 Z1890 101),(R Z2829 u56 56),Z3784⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1180,(R u108 Z2201 108),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z479,Z4086,Z479,Z479⟩,(R u21 Z1461 21),Z2401,Z3449⟩,⟨⟨Z742,Z4166,Z742,Z742⟩,Z1729,Z2655,Z3653⟩,⟨(R Z985 u81 81),(R u37 Z1915 37),(R (R u120 Z2907 120) u128 128),Z3854⟩⟩,⟨⟨⟨Z183,Z4017,Z183,Z183⟩,(R u120 (R u96 Z1228 96) 120),(R u108 Z2270 108),(R Z3261 u128 128)⟩,⟨⟨Z532,Z4106,Z532,Z532⟩,(R u96 (R u94 Z1539 94) 96),(R u64 Z2443 64),Z3500⟩,⟨Z792,Z1787,(R u120 Z2684 120),Z3713⟩,⟨(R Z1041 u92 92),(R u101 Z1985 101),(R u121 Z2938 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3941,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u94 (R u85 Z1104 85) 94),(R u120 Z2049 120),(R u121 Z3037 121)⟩,⟨⟨(R Z349 u69 69),Z4040,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1313 u30 30) u58 58),Z2346,Z3335⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4130,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R u96 Z1584 96),Z2588,Z3560⟩,⟨Z921,(R Z1844 u44 44),Z2771,Z3763⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3963,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1145 21),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u57 Z3124 57)⟩,⟨⟨(R u1 Z417 1),Z4059,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1387,Z2380,Z3408⟩,⟨⟨Z693,Z4148,Z693,Z693⟩,(R u37 (R u1 Z1666 1) 37),Z2630,Z3620⟩,⟨Z956,(R u101 Z1896 101),(R u120 Z2839 120),Z3792⟩⟩,⟨⟨⟨Z141,Z3983,Z141,Z141⟩,(R (R Z1206 u32 32) u56 56),(R u108 (R u76 Z2253 76) 108),(R u64 Z3214 64)⟩,⟨⟨(R u76 Z496 76),Z4090,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1470 u30 30),Z2416,Z3467⟩,⟨Z746,Z1750,Z2662,Z3663⟩,⟨Z992,(R u101 Z1935 101),(R u57 Z2923 57),Z3862⟩⟩,⟨⟨⟨Z190,Z4022,Z190,Z190⟩,(R u57 Z1245 57),(R u37 Z2285 37),(R u64 Z3267 64)⟩,⟨⟨(R u76 Z541 76),Z4111,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u94 Z1544 94),(R u108 Z2466 108),Z3506⟩,⟨(R (R Z803 u12 12) u32 32),Z1800,Z2689,Z3719⟩,⟨(R u21 Z1057 21),(R u101 Z1995 101),(R u121 Z2943 121),Z3888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3901,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),Z2016,(R u121 Z2975 121)⟩,⟨⟨(R Z270 u5 5),Z4027,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1271 121),(R u101 Z2311 101),Z3318⟩,⟨⟨(R u76 Z547 76),Z4116,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1565,(R u121 Z2516 121),Z3515⟩,⟨Z883,Z1815,Z2700,Z3742⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3949,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u94 (R u85 Z1111 85) 94),Z2055,Z3052⟩,⟨⟨Z375,Z4045,Z375,Z375⟩,Z1342,Z2358,Z3349⟩,⟨⟨(R Z640 u5 5),Z4135,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u96 Z1589 96),Z2593,Z3570⟩,⟨Z929,(R u37 Z1875 37),(R u120 Z2792 120),Z3773⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3970,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1159 85),Z2170,(R u121 Z3143 121)⟩,⟨⟨Z455,Z4079,Z455,Z455⟩,(R Z1392 u92 92),Z2388,Z3424⟩,⟨⟨Z724,Z4156,Z724,Z724⟩,(R u101 (R u65 Z1704 65) 101),Z2644,Z3641⟩,⟨Z969,(R u37 Z1906 37),Z2850,Z3820⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3999,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u96 Z1219 96),(R u108 Z2261 108),Z3227⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,(R u96 (R u94 Z1527 94) 96),Z2427,Z3488⟩,⟨(R Z772 u80 80),Z1770,Z2676,Z3689⟩,⟨Z1014,(R u37 Z1960 37),(R u121 Z2931 121),Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3908,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R Z2034 u56 56),(R u121 Z2979 121)⟩,⟨⟨Z308,Z4032,Z308,Z308⟩,Z1290,Z2330,Z3323⟩,⟨⟨Z556,Z4122,Z556,Z556⟩,Z1572,Z2548,Z3524⟩,⟨Z898,Z1824,(R u37 (R u21 Z2720 21) 37),Z3752⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3953,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1132 21),(R u121 Z2093 121),(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R Z403 u80 80),Z4051,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1358,Z2367,Z3372⟩,⟨⟨Z645,Z4140,Z645,Z645⟩,Z1597,Z2607,Z3578⟩,⟨Z941,(R u37 Z1885 37),Z2804,Z3780⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3974,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1169 85),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u64 Z3161 64)⟩,⟨⟨Z476,Z4083,Z476,Z476⟩,Z1403,Z2395,Z3445⟩,⟨⟨Z735,Z4160,Z735,Z735⟩,Z1726,Z2649,Z3647⟩,⟨Z980,(R u37 Z1911 37),(R u120 Z2889 120),Z3833⟩⟩,⟨⟨⟨Z177,Z4011,Z177,Z177⟩,(R u96 Z1225 96),(R u108 (R u76 Z2267 76) 108),(R Z3258 u128 128)⟩,⟨⟨Z529,Z4103,Z529,Z529⟩,(R u94 Z1536 94),Z2435,Z3495⟩,⟨Z779,Z1775,(R u120 Z2680 120),Z3708⟩,⟨Z1038,(R u37 Z1971 37),(R u121 Z2935 121),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3916,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1086 21),(R u120 Z2045 120),(R u121 Z3028 121)⟩,⟨⟨Z334,Z4037,Z334,Z334⟩,(R (R Z1310 u30 30) u58 58),Z2341,Z3328⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4126,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,(R u96 Z1580 96),(R Z2563 u58 58),Z3545⟩,⟨Z906,(R Z1840 u44 44),(R u101 (R u85 Z2746 85) 101),Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3958,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1142 21),Z2135,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z408 1),Z4056,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1366 u59 59),Z2372,Z3385⟩,⟨⟨Z678,Z4145,Z678,Z678⟩,(R u96 (R u94 Z1634 94) 96),(R Z2618 u59 59),Z3609⟩,⟨Z945,(R u101 Z1891 101),(R Z2830 u56 56),Z3786⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3979,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R u108 Z2205 108),(R u94 Z3204 94)⟩,⟨⟨(R Z480 u12 12),Z4087,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u21 Z1462 21),Z2406,Z3454⟩,⟨⟨Z743,Z4167,Z743,Z743⟩,Z1732,Z2656,Z3656⟩,⟨(R Z988 u81 81),(R u101 Z1932 101),(R (R u120 Z2909 120) u128 128),Z3858⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4018,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1235,Z2276,(R Z3262 u128 128)⟩,⟨⟨(R Z533 u12 12),Z4107,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u96 (R u94 Z1540 94) 96),(R u64 Z2445 64),Z3501⟩,⟨(R (R Z798 u12 12) u32 32),Z1788,(R u120 Z2685 120),Z3715⟩,⟨(R u21 Z1044 21),(R u101 Z1986 101),(R u121 Z2939 121),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3943,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1106 85),(R u120 Z2051 120),(R u121 Z3038 121)⟩,⟨⟨Z360,Z4041,Z360,Z360⟩,(R (R Z1314 u30 30) u58 58),Z2347,Z3337⟩,⟨⟨Z618,Z4131,Z618,Z618⟩,(R u96 Z1585 96),Z2589,Z3563⟩,⟨Z922,(R u108 Z1853 108),(R Z2776 u56 56),Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3964,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1154,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3129⟩,⟨⟨(R u1 Z420 1),Z4060,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1388 u92 92),Z2382,Z3410⟩,⟨⟨(R Z694 u30 30),Z4149,(R Z694 u30 30),(R Z694 u30 30)⟩,(R u37 (R u1 Z1672 1) 37),Z2639,Z3632⟩,⟨Z957,(R u101 Z1898 101),(R u120 Z2840 120),Z3810⟩⟩,⟨⟨⟨Z148,Z3985,Z148,Z148⟩,(R u96 Z1213 96),(R u108 (R u76 Z2256 76) 108),(R u64 Z3219 64)⟩,⟨⟨(R u76 Z497 76),Z4092,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u94 (R u85 Z1475 85) 94),Z2418,Z3469⟩,⟨Z747,Z1755,Z2663,Z3665⟩,⟨Z1001,(R u101 Z1936 101),(R u57 Z2925 57),Z3863⟩⟩,⟨⟨⟨Z261,Z4023,Z261,Z261⟩,(R u57 Z1248 57),(R u37 Z2290 37),(R u64 Z3270 64)⟩,⟨⟨(R u76 Z542 76),Z4112,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u94 Z1545 94),(R (R Z2485 u80 80) u128 128),Z3508⟩,⟨(R u21 (R u1 Z836 1) 21),Z1808,(R u120 Z2690 120),Z3721⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),(R u121 Z2944 121),Z3892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3904,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1068 85),Z2022,(R u121 Z2976 121)⟩,⟨⟨(R Z272 u5 5),Z4028,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u121 Z1274 121),(R u101 Z2317 101),Z3319⟩,⟨⟨(R u76 Z548 76),Z4117,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1566,Z2541,Z3517⟩,⟨Z894,Z1818,(R u37 (R u21 Z2710 21) 37),Z3745⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3950,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,(R u120 Z2056 120),(R u64 Z3070 64)⟩,⟨⟨Z377,Z4047,Z377,Z377⟩,Z1346,Z2359,Z3351⟩,⟨⟨(R Z642 u5 5),Z4136,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1591,Z2594,Z3572⟩,⟨(R Z930 u81 81),(R u37 Z1876 37),(R u120 Z2793 120),Z3774⟩⟩,⟨⟨⟨Z113,Z3971,Z113,Z113⟩,(R u85 Z1166 85),Z2188,(R u121 Z3144 121)⟩,⟨⟨Z459,Z4080,Z459,Z459⟩,Z1393,Z2389,Z3427⟩,⟨⟨Z730,Z4157,Z730,Z730⟩,Z1712,Z2645,Z3642⟩,⟨Z970,(R u37 Z1907 37),Z2852,Z3823⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4001,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u120 Z1221 120),(R u108 (R u76 Z2262 76) 108),Z3231⟩,⟨⟨Z524,Z4100,Z524,Z524⟩,(R u96 (R u94 Z1529 94) 96),Z2428,Z3489⟩,⟨(R Z773 u80 80),Z1771,Z2677,Z3690⟩,⟨Z1015,(R u37 Z1961 37),(R u121 Z2932 121),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3909,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),(R Z2035 u56 56),(R u121 Z2981 121)⟩,⟨⟨(R Z323 u5 5),Z4033,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1291,Z2335,Z3325⟩,⟨⟨Z557,Z4123,Z557,Z557⟩,Z1573,Z2551,Z3525⟩,⟨Z899,Z1830,(R u101 (R u85 Z2736 85) 101),Z3754⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3954,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1133 21),(R u121 Z2102 121),Z3105⟩,⟨⟨(R Z404 u80 80),Z4053,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1363 u59 59),Z2369,Z3375⟩,⟨⟨Z648,Z4141,Z648,Z648⟩,Z1598,Z2610,Z3579⟩,⟨Z942,(R u37 (R Z1888 u5 5) 37),Z2806,Z3782⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3975,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1170 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3166⟩,⟨⟨Z477,Z4084,Z477,Z477⟩,Z1409,Z2399,Z3446⟩,⟨⟨Z736,Z4161,Z736,Z736⟩,Z1727,Z2650,Z3651⟩,⟨Z982,(R u37 Z1912 37),(R u120 Z2892 120),Z3835⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4013,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u120 (R u96 Z1226 96) 120),(R u108 (R u76 Z2268 76) 108),(R Z3259 u128 128)⟩,⟨⟨Z530,Z4104,Z530,Z530⟩,(R u96 (R u94 Z1537 94) 96),Z2437,Z3496⟩,⟨Z781,Z1782,Z2682,Z3710⟩,⟨(R Z1039 u92 92),(R u37 Z1972 37),(R u121 Z2936 121),Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3917,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1102 u30 30),(R u120 Z2047 120),(R u121 Z3029 121)⟩,⟨⟨Z346,Z4038,Z346,Z346⟩,(R (R Z1311 u30 30) u58 58),Z2342,Z3329⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4127,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,(R u96 Z1582 96),(R Z2565 u58 58),Z3547⟩,⟨Z908,(R Z1842 u44 44),Z2753,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3959,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1143 21),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z411 1),Z4057,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1367 u59 59),Z2375,Z3390⟩,⟨⟨Z684,Z4146,Z684,Z684⟩,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R Z2619 u59 59),Z3612⟩,⟨Z946,(R u101 Z1892 101),(R u120 Z2837 120),Z3789⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3980,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,Z2214,(R Z3205 u128 128)⟩,⟨⟨(R u76 Z486 76),Z4088,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u21 Z1464 21),Z2411,Z3458⟩,⟨Z744,Z1735,Z2657,Z3658⟩,⟨Z989,(R u101 Z1933 101),(R (R u120 Z2910 120) u128 128),Z3859⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4020,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u57 Z1239 57),(R u37 Z2278 37),Z3263⟩,⟨⟨(R Z534 u12 12),Z4108,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u96 (R u94 Z1541 94) 96),(R u64 Z2451 64),Z3503⟩,⟨(R (R Z800 u12 12) u32 32),Z1797,(R u120 Z2686 120),Z3716⟩,⟨(R u21 Z1046 21),(R u101 Z1987 101),(R u121 Z2940 121),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3944,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u94 (R u85 Z1107 85) 94),Z2052,(R u121 Z3039 121)⟩,⟨⟨Z370,Z4042,Z370,Z370⟩,(R u94 Z1333 94),Z2348,Z3339⟩,⟨⟨Z619,Z4132,Z619,Z619⟩,(R u96 Z1586 96),Z2590,Z3564⟩,⟨Z924,(R u108 Z1855 108),(R Z2777 u56 56),Z3765⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3965,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1156 85),(R (R Z2142 u41 41) u58 58),(R u121 Z3132 121)⟩,⟨⟨(R u1 Z423 1),Z4062,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1389 u92 92),Z2383,Z3412⟩,⟨⟨(R Z695 u30 30),Z4151,(R Z695 u30 30),(R Z695 u30 30)⟩,(R u37 (R u1 Z1678 1) 37),Z2641,Z3635⟩,⟨Z959,(R u101 Z1901 101),(R u120 Z2841 120),Z3813⟩⟩,⟨⟨⟨Z151,Z3993,Z151,Z151⟩,(R u120 Z1215 120),(R u108 (R u76 Z2258 76) 108),(R u64 Z3220 64)⟩,⟨⟨(R u76 Z499 76),Z4094,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u94 (R u85 Z1478 85) 94),Z2420,Z3470⟩,⟨Z748,Z1758,Z2667,Z3666⟩,⟨Z1011,(R u101 Z1937 101),(R u57 Z2927 57),Z3864⟩⟩,⟨⟨⟨Z262,Z4024,Z262,Z262⟩,(R u57 Z1251 57),(R u37 Z2296 37),(R u64 Z3276 64)⟩,⟨⟨(R u76 Z543 76),Z4113,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u94 Z1546 94),Z2488,Z3509⟩,⟨(R u21 (R u1 Z842 1) 21),Z1810,(R u120 Z2691 120),Z3722⟩,⟨(R u85 Z1060 85),(R u101 Z1997 101),(R u121 Z2945 121),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3905,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1073 85),Z2029,(R u121 Z2977 121)⟩,⟨⟨(R Z298 u69 69),Z4029,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1277 121),Z2325,Z3321⟩,⟨⟨Z554,Z4119,Z554,Z554⟩,Z1570,Z2545,Z3519⟩,⟨Z896,Z1821,(R u37 (R u21 Z2716 21) 37),Z3746⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3951,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),(R u120 Z2057 120),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z398,Z4048,Z398,Z398⟩,Z1349,Z2361,Z3352⟩,⟨⟨(R Z643 u5 5),Z4138,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1592,Z2595,Z3574⟩,⟨(R Z934 u81 81),(R u37 Z1879 37),(R u120 Z2794 120),Z3775⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3972,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1167 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3158⟩,⟨⟨Z466,Z4081,Z466,Z466⟩,Z1396,Z2392,Z3428⟩,⟨⟨Z731,Z4158,Z731,Z731⟩,Z1723,Z2646,Z3644⟩,⟨Z971,(R u37 Z1908 37),Z2858,Z3825⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4003,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u96 Z1222 96),(R u108 (R u76 Z2264 76) 108),(R Z3237 u59 59)⟩,⟨⟨Z525,Z4101,Z525,Z525⟩,(R u96 (R u94 Z1530 94) 96),Z2429,Z3491⟩,⟨(R Z775 u80 80),Z1773,(R u120 Z2678 120),Z3696⟩,⟨(R Z1036 u92 92),(R u37 Z1969 37),(R u121 Z2933 121),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1080 21),Z2042,(R u121 Z3026 121)⟩,⟨⟨(R Z326 u5 5),Z4034,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1296,Z2336,Z3326⟩,⟨⟨Z558,Z4124,Z558,Z558⟩,(R Z1575 u32 32),Z2560,Z3534⟩,⟨Z901,Z1837,(R u101 (R u85 Z2742 85) 101),Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3955,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),Z2112,(R u57 Z3106 57)⟩,⟨⟨(R Z405 u80 80),Z4054,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1364 u59 59),Z2370,Z3376⟩,⟨⟨(R Z669 u69 69),Z4142,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1599,(R Z2615 u59 59),Z3589⟩,⟨Z943,(R u101 Z1889 101),Z2823,Z3783⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3976,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1171 85),(R (R Z2196 u41 41) u59 59),(R u64 Z3172 64)⟩,⟨⟨Z478,Z4085,Z478,Z478⟩,Z1447,Z2400,Z3447⟩,⟨⟨Z740,Z4165,Z740,Z740⟩,Z1728,Z2651,Z3652⟩,⟨(R Z983 u81 81),(R u37 Z1913 37),(R (R u120 Z2906 120) u128 128),Z3841⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4015,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u120 Z1227 120),(R u108 (R u76 Z2269 76) 108),(R Z3260 u128 128)⟩,⟨⟨Z531,Z4105,Z531,Z531⟩,(R u96 (R u94 Z1538 94) 96),(R u64 Z2438 64),Z3498⟩,⟨Z786,Z1785,Z2683,Z3712⟩,⟨(R Z1040 u92 92),(R u37 Z1973 37),(R u121 Z2937 121),Z3880⟩⟩⟩,⟨⟨⟨⟨Z35,Z3940,Z35,Z35⟩,(R u85 Z1103 85),Z2048,(R u121 Z3036 121)⟩,⟨⟨(R Z348 u69 69),Z4039,(R Z348 u69 69),(R Z348 u69 69)⟩,(R Z1312 u58 58),Z2345,Z3331⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4128,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R u96 Z1583 96),(R Z2567 u58 58),Z3559⟩,⟨Z920,(R Z1843 u44 44),Z2770,Z3762⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3960,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1144 21),(R (R Z2139 u41 41) u44 44),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z414 1),Z4058,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1386,Z2377,Z3399⟩,⟨⟨(R Z692 u30 30),Z4147,(R Z692 u30 30),(R Z692 u30 30)⟩,Z1659,Z2627,Z3613⟩,⟨Z954,(R u101 Z1894 101),(R u120 Z2838 120),Z3791⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3981,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1194,Z2222,Z3211⟩,⟨⟨(R u76 Z488 76),Z4089,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u21 Z1467 21),Z2414,Z3463⟩,⟨Z745,Z1737,Z2661,Z3661⟩,⟨Z990,(R u101 Z1934 101),(R (R u120 Z2911 120) u128 128),Z3861⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4021,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u57 Z1242 57),(R u37 Z2284 37),(R u64 Z3265 64)⟩,⟨⟨(R u76 Z539 76),Z4109,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u96 (R u94 Z1542 94) 96),(R Z2457 u44 44),Z3505⟩,⟨(R (R Z802 u12 12) u32 32),Z1799,Z2688,Z3718⟩,⟨(R u21 Z1050 21),(R u101 Z1988 101),(R u121 Z2941 121),Z3887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3945,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1109 85),(R u120 Z2053 120),(R u121 Z3040 121)⟩,⟨⟨Z371,Z4043,Z371,Z371⟩,(R Z1338 u92 92),Z2353,Z3341⟩,⟨⟨Z621,Z4133,Z621,Z621⟩,(R u96 Z1587 96),Z2591,Z3568⟩,⟨Z925,Z1867,(R u120 Z2790 120),Z3767⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3967,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1157 85),(R (R Z2143 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨(R Z429 u41 41),Z4063,(R Z429 u41 41),(R Z429 u41 41)⟩,(R Z1390 u92 92),Z2386,Z3415⟩,⟨⟨(R Z697 u30 30),Z4152,(R Z697 u30 30),(R Z697 u30 30)⟩,(R u101 (R u65 Z1692 65) 101),Z2642,Z3637⟩,⟨Z962,(R u101 (R Z1904 u69 69) 101),(R u120 Z2842 120),Z3817⟩⟩,⟨⟨⟨Z154,Z3995,Z154,Z154⟩,(R u96 Z1216 96),(R u108 (R u76 Z2259 76) 108),(R u64 Z3221 64)⟩,⟨⟨(R u76 Z501 76),Z4097,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u94 (R u85 Z1481 85) 94),Z2424,Z3471⟩,⟨Z749,Z1760,(R u120 Z2674 120),Z3668⟩,⟨Z1012,Z1958,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3866⟩⟩,⟨⟨⟨Z264,Z4025,Z264,Z264⟩,Z1256,(R Z2299 u41 41),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩,⟨⟨(R u76 Z544 76),Z4114,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u94 Z1551 94),(R u57 Z2490 57),Z3512⟩,⟨(R u21 (R u1 Z847 1) 21),Z1813,(R u120 Z2692 120),Z3724⟩,⟨(R u85 Z1062 85),(R u101 Z2000 101),(R u121 Z2973 121),Z3897⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
