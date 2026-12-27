import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2355500 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1892579) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 141304224653533) (lf 1351717) (lf 1351717)) (node (lf 103916265447589) (lf 3178861) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027399367) (lf 131954281152576) (lf 14027399367) (lf 14027399367))) (node (node (lf 13356032135) (lf 13429734148749316948012) (lf 13356032135) (lf 13356032135)) (node (lf 10920940892388331913224) (lf 3326211) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1548349) (lf 109960827043856) (lf 1548349) (lf 1548349)) (node (lf 16040714439) (lf 1925246) (lf 16040714439) (lf 16040714439))) (node (node (lf 14161240211) (lf 13577312605488510795824) (lf 14161240211) (lf 14161240211)) (node (lf 7315267629) (lf 3244331) (lf 7315267629) (lf 7315267629)) (node (lf 35738356244511) (lf 14362632278) (lf 35738356244511) (lf 35738356244511)) (lf 14430134471)) (node (node (lf 118208171532435) (lf 1040471) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446957) (lf 3539273) (lf 62126769446957) (lf 62126769446957)) (node (lf 13758931077) (lf 12080627764) (lf 13758931077) (lf 13758931077)) (lf 68725718556701))) (node (node (node (lf 1597573) (lf 15168209060) (lf 1597573) (lf 1597573)) (node (lf 11342749829) (lf 1153060609606779068) (lf 11342749829) (lf 11342749829)) (node (lf 846777897163571348) (lf 3457393) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1794253) (lf 16107724912) (lf 1794253) (lf 1794253))) (node (node (lf 22541666164741) (lf 16980484301) (lf 22541666164741) (lf 22541666164741)) (node (lf 101716168319113) (lf 3482023) (lf 101716168319113) (lf 101716168319113)) (node (lf 68723839311925) (lf 10201579544) (lf 68723839311925) (lf 68723839311925)) (lf 62128917192777)) (node (node (lf 46730922074131) (lf 141303419347153) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 3506485) (lf 15906218149) (lf 15906218149)) (node (lf 35738356146207) (lf 1032227) (lf 35738356146207) (lf 35738356146207)) (lf 16711950551)) (node (node (lf 87421711769747) (lf 17249018041) (lf 87421711769747) (lf 87421711769747)) (node (lf 62126769446929) (lf 3293515) (lf 62126769446929) (lf 62126769446929)) (node (lf 127008023060679) (lf 13422362678) (lf 127008023060679) (lf 127008023060679)) (lf 1826911))) (node (node (node (lf 1597587) (lf 130857387704486) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 141304224751857) (lf 1368103) (lf 1368103)) (node (lf 136902151184565) (lf 3391869) (lf 136902151184565) (lf 136902151184565)) (node (lf 7315497029) (lf 131954818023496) (lf 7315497029) (lf 7315497029))) (node (node (lf 40134926082057) (lf 9298240007368015970476) (lf 40134926082057) (lf 40134926082057)) (node (lf 828759099802173576) (lf 3424537) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 103916399665309) (lf 10470015004) (lf 103916399665309) (lf 103916399665309)) (lf 14698602707)) (node (node (lf 46732801187861) (lf 1153054011731607728) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745419407) (lf 3440961) (lf 11745419407) (lf 11745419407)) (node (lf 175926223028272) (lf 105564391079976) (lf 175926223028272) (lf 175926223028272)) (lf 1008923978503880856)) (node (node (lf 8191210140627843072142) (lf 16846119099) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12550840499) (lf 3490133) (lf 12550840499) (lf 12550840499)) (node (lf 1646665) (lf 15435874358) (lf 1646665) (lf 1646665)) (lf 69825498701903))) (node (node (node (lf 13221601413) (lf 893035) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 3187075) (lf 1384489) (lf 1384489)) (node (lf 864792845361676440) (lf 3383707) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15906480325) (lf 15033417824) (lf 15906480325) (lf 15906480325))) (node (node (lf 7674638247921714299016) (lf 131407143362735) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1532079) (lf 3408169) (lf 1532079) (lf 1532079)) (node (lf 139100905971869) (lf 10604232734) (lf 139100905971869) (lf 139100905971869)) (lf 1531274456545656852)) (node (node (lf 17044108140563) (lf 137454121795762) (lf 17044108140563) (lf 17044108140563)) (node (lf 1450033) (lf 3408201) (lf 1450033) (lf 1450033)) (node (lf 1614019) (lf 105565196386356) (lf 1614019) (lf 1614019)) (lf 53332555817045)) (node (node (lf 1351843) (lf 208915598639164) (lf 1351843) (lf 1351843)) (node (lf 1482805) (lf 3440993) (lf 1482805) (lf 1482805)) (node (lf 12101532526851584983048) (lf 16643981366) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 1843297)))) (node (node (node (node (lf 1106053) (lf 15906414757) (lf 1106053) (lf 1106053)) (node (lf 11611218085) (lf 141304224653501) (lf 11611218085) (lf 11611218085)) (node (lf 101716973625493) (lf 3244397) (lf 101716973625493) (lf 101716973625493)) (node (lf 13490495625) (lf 12885934144) (lf 13490495625) (lf 13490495625))) (node (node (lf 1122313) (lf 16980517101) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 3350935) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738222026805) (lf 131951059927056) (lf 35738222026805) (lf 35738222026805)) (node (lf 1712209) (lf 16107159664) (lf 1712209) (lf 1712209))) (node (node (lf 7748434236364146507923) (lf 13577312605488242360368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686309) (lf 3309867) (lf 11879686309) (lf 11879686309)) (node (lf 35738356211759) (lf 15436374118) (lf 35738356211759) (lf 35738356211759)) (lf 14967038151)) (node (node (lf 153933305790484) (lf 1040439) (lf 153933305790484) (lf 153933305790484)) (node (lf 35737416572945) (lf 3162443) (lf 35737416572945) (lf 35737416572945)) (node (lf 7822338331541218279556) (lf 12885426230) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 105181121517887267174711324))) (node (node (node (lf 1335431) (lf 127008828350631) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 1139548160517701820) (lf 12148121765) (lf 12148121765)) (node (lf 828761849185206420) (lf 3482023) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1925325) (lf 16644595832) (lf 1925325) (lf 1925325))) (node (node (lf 40133852209157) (lf 16980484269) (lf 40133852209157) (lf 40133852209157)) (node (lf 828759099802173604) (lf 3514795) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 68723839311917) (lf 98966515908636) (lf 68723839311917) (lf 68723839311917)) (lf 53331750363153)) (node (node (lf 46731190542357) (lf 141303419347121) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 3522869) (lf 11879702695) (lf 11879702695)) (node (lf 69823350956063) (lf 1335422) (lf 69823350956063) (lf 69823350956063)) (lf 16711868617)) (node (node (lf 102815008792731) (lf 17181909176) (lf 102815008792731) (lf 102815008792731)) (node (lf 106114751783081) (lf 3342667) (lf 106114751783081) (lf 106114751783081)) (node (lf 127008023109831) (lf 14227767350) (lf 127008023109831) (lf 127008023109831)) (lf 69825498701915))) (node (node (node (lf 873787397950718084) (lf 127008761233574) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 141304224751809) (lf 127005338443943) (lf 127005338443943)) (node (lf 136901614280873) (lf 3416479) (lf 136901614280873) (lf 136901614280873)) (node (lf 14027432133) (lf 13422805064) (lf 14027432133) (lf 14027432133))) (node (node (lf 7379382255801213173892) (lf 1957999) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 828759099802157192) (lf 3473689) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 139100906021021) (lf 98966650126366) (lf 139100906021021) (lf 139100906021021)) (lf 14430134419)) (node (node (lf 99516339626131) (lf 1153054011597390000) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 3506497) (lf 16040452263) (lf 16040452263)) (node (lf 175926223011888) (lf 131952670539816) (lf 175926223011888) (lf 175926223011888)) (lf 16846119067)) (node (node (lf 8191210140077751713934) (lf 1135045110511911098) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12148170899) (lf 3277149) (lf 12148170899) (lf 12148170899)) (node (lf 57729796874309) (lf 876598) (lf 57729796874309) (lf 57729796874309)) (lf 53332689936415))) (node (node (node (lf 13221666949) (lf 1941739) (lf 13221666949) (lf 13221666949)) (node (lf 10920688686960707141640) (lf 3227907) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12685107379) (lf 98965710602256) (lf 12685107379) (lf 12685107379)) (node (lf 13758931085) (lf 15436071014) (lf 13758931085) (lf 13758931085))) (node (node (lf 7674638256168252850316) (lf 1080995317913600174) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1925295) (lf 3424553) (lf 1925295) (lf 1925295)) (node (lf 139100905906333) (lf 442403) (lf 139100905906333) (lf 139100905906333)) (lf 186923151433748)) (node (node (lf 30238247673875) (lf 1040505) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737416622121) (lf 3424585) (lf 35737416622121) (lf 35737416622121)) (node (lf 1630403) (lf 109963242962996) (lf 1630403) (lf 1630403)) (lf 53332555767885)) (node (node (lf 1368227) (lf 1711436585126035516) (lf 1368227) (lf 1368227)) (node (lf 169328817643540) (lf 3490145) (lf 169328817643540) (lf 169328817643540)) (node (lf 12101532530700077023240) (lf 16912449590) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 193520556818524)))) (node (node (node (node (lf 1204357) (lf 15839543492) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 1153060609606910172) (lf 99517145063557) (lf 99517145063557)) (node (lf 103915996881045) (lf 3285391) (lf 103915996881045) (lf 103915996881045)) (node (lf 12175328519692063703106) (lf 14362894422) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 22541666164743) (lf 16175177933) (lf 22541666164743) (lf 22541666164743)) (node (lf 101716168335525) (lf 3416479) (lf 101716168335525) (lf 101716168335525)) (node (lf 68723839311931) (lf 9664708624) (lf 68723839311931) (lf 68723839311931)) (node (lf 53331750412361) (lf 16644030584) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 1220629) (lf 141303419363565) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 3391797) (lf 15906250925) (lf 15906250925)) (node (lf 35738356211743) (lf 16107462768) (lf 35738356211743) (lf 35738356211743)) (lf 14430036119)) (node (node (lf 153933305790472) (lf 843831) (lf 153933305790472) (lf 153933305790472)) (node (lf 62126769446953) (lf 3244363) (lf 62126769446953) (lf 62126769446953)) (node (lf 1630279) (lf 548918) (lf 1630279) (lf 1630279)) (lf 139103053766813))) (node (node (node (lf 1597575) (lf 131407143297191) (lf 1597575) (lf 1597575)) (node (lf 12148056197) (lf 1153060608667254972) (lf 12148056197) (lf 12148056197)) (node (lf 846777897163456660) (lf 3539313) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1695939) (lf 1032259) (lf 1695939) (lf 1695939))) (node (node (lf 22541666230281) (lf 15906480301) (lf 22541666230281) (lf 22541666230281)) (node (lf 792726454291169416) (lf 3547567) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 68723839311901) (lf 10469425180) (lf 68723839311901) (lf 68723839311901)) (lf 62128917192721)) (node (node (lf 46730922074117) (lf 1153054011731837104) (lf 46730922074117) (lf 46730922074117)) (node (lf 16040468655) (lf 3375425) (lf 16040468655) (lf 16040468655)) (node (lf 1581121) (lf 98967321215016) (lf 1581121) (lf 1581121)) (lf 16711868569)) (node (node (lf 102815008776339) (lf 16980599003) (lf 102815008776339) (lf 102815008776339)) (node (lf 132503030849705) (lf 3391829) (lf 132503030849705) (lf 132503030849705)) (node (lf 127008023044231) (lf 14362001462) (lf 127008023044231) (lf 127008023044231)) (lf 53332690034719))) (node (node (node (lf 11074084997) (lf 130857387475110) (lf 11074084997) (lf 11074084997)) (node (lf 127004935774343) (lf 141303956250817) (lf 127004935774343) (lf 127004935774343)) (node (lf 136902151184553) (lf 3441021) (lf 136902151184553) (lf 136902151184553)) (node (lf 15906513101) (lf 14228111444) (lf 15906513101) (lf 15906513101))) (node (node (lf 7379454317793297612932) (lf 132507192058063) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10994736881380318609442) (lf 3490073) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 106115557138589) (lf 10603642910) (lf 106115557138589) (lf 106115557138589)) (lf 1744981)) (node (node (lf 99516339626117) (lf 2056419) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040583343) (lf 3522881) (lf 16040583343) (lf 16040583343)) (node (lf 7121298999747529801888) (lf 11275321384) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9224371956933029675162)) (node (node (lf 88521357631633) (lf 2072701) (lf 88521357631633) (lf 88521357631633)) (node (lf 12550824083) (lf 3318163) (lf 12550824083) (lf 12550824083)) (node (lf 44535120437257) (lf 1925174) (lf 44535120437257) (lf 44535120437257)) (lf 69825498701855))) (node (node (node (lf 13221798021) (lf 1958123) (lf 13221798021) (lf 13221798021)) (node (lf 10920940888539839889416) (lf 3252619) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12550824091) (lf 9664118800) (lf 12550824091) (lf 12550824091)) (node (lf 15906480269) (lf 16108052592) (lf 15906480269) (lf 15906480269))) (node (node (lf 14161207443) (lf 1974385) (lf 14161207443) (lf 14161207443)) (node (lf 1053944579064430754) (lf 3506473) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 9298023808194401632412) (lf 1335350) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 186922681532436)) (node (node (lf 17044108140551) (lf 991287) (lf 17044108140551) (lf 17044108140551)) (node (lf 62126769446959) (lf 3457353) (lf 62126769446959) (lf 62126769446959)) (node (lf 1859779) (lf 117659824472116) (lf 1859779) (lf 1859779)) (lf 68725987057749)) (node (node (lf 1466531) (lf 141304224768237) (lf 1466531) (lf 1466531)) (node (lf 169328347742228) (lf 3514795) (lf 169328347742228) (lf 169328347742228)) (node (lf 12101532530700077006856) (lf 1032246) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 193520556818512)))) (node (node (node (node (lf 1335429) (lf 15839543460) (lf 1335429) (lf 1335429)) (node (lf 12148088997) (lf 1153060609606910140) (lf 12148088997) (lf 12148088997)) (node (lf 846777897163571364) (lf 3441009) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1695949) (lf 15436636262) (lf 1695949) (lf 1695949))) (node (node (lf 40133852209159) (lf 16175177901) (lf 40133852209159) (lf 40133852209159)) (node (lf 101716705222823) (lf 3449251) (lf 101716705222823) (lf 101716705222823)) (node (lf 35738221977645) (lf 10200989720) (lf 35738221977645) (lf 35738221977645)) (node (lf 53331750395977) (lf 16912466044) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 15944596496403) (lf 141303419363505) (lf 15944596496403) (lf 15944596496403)) (node (lf 12684992677) (lf 3424565) (lf 12684992677) (lf 12684992677)) (node (lf 69823350956087) (lf 16644333688) (lf 69823350956087) (lf 69823350956087)) (lf 16711868629)) (node (node (lf 153933305774088) (lf 712759) (lf 153933305774088) (lf 153933305774088)) (node (lf 62125695639569) (lf 3260747) (lf 62125695639569) (lf 62125695639569)) (node (lf 127007486189767) (lf 1597494) (lf 127007486189767) (lf 127007486189767)) (lf 139103053652125))) (node (node (node (lf 1335443) (lf 130857387704518) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 1720444884026638398) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115288703145) (lf 3449251) (lf 106115288703145) (lf 106115288703145)) (node (lf 1053962173398220994) (lf 1597566) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 40133852274697) (lf 139104127393965) (lf 40133852274697) (lf 40133852274697)) (node (lf 828755251310133384) (lf 3408153) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 68723570810909) (lf 131951865233436) (lf 68723570810909) (lf 68723570810909)) (lf 8855446076609906966728)) (node (node (lf 46732801155093) (lf 1085498367919390896) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 3408193) (lf 12819226791) (lf 12819226791)) (node (lf 175926223028284) (lf 11274731560) (lf 175926223028284) (lf 175926223028284)) (lf 16711753881)) (node (node (lf 8117414155484147122316) (lf 16980598971) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106114751766697) (lf 3424597) (lf 106114751766697) (lf 106114751766697)) (node (lf 7896134315035445444742) (lf 15033172022) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 69825498701911))) (node (node (node (lf 13221568645) (lf 62129453998121) (lf 13221568645) (lf 13221568645)) (node (lf 783718705347707014) (lf 1157563658807279808) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 136901614182553) (lf 3359103) (lf 136901614182553) (lf 136901614182553)) (node (lf 14832738501) (lf 14362329174) (lf 14832738501) (lf 14832738501))) (node (node (lf 96217938927759) (lf 132507192058031) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433773) (lf 3522841) (lf 1433773) (lf 1433773)) (node (lf 103915996946589) (lf 117658348077086) (lf 103915996946589) (lf 103915996946589)) (lf 186923151433796)) (node (node (lf 1237015) (lf 1859763) (lf 1237015) (lf 1237015)) (node (lf 16040452239) (lf 3547567) (lf 16040452239) (lf 16040452239)) (node (lf 565315) (lf 12080037940) (lf 565315) (lf 565315)) (lf 1810525)) (node (node (lf 106113677893777) (lf 208915598770268) (lf 106113677893777) (lf 106113677893777)) (node (lf 837768498751226002) (lf 3408225) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12101424440460528091144) (lf 16107044918) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 1008928926708973774))) (node (node (node (lf 13355786375) (lf 1941613) (lf 13355786375) (lf 13355786375)) (node (lf 10920940892388331929608) (lf 3293443) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 16845856923) (lf 105562780467216) (lf 16845856923) (lf 16845856923)) (node (lf 1695823) (lf 1032299) (lf 1695823) (lf 1695823))) (node (node (lf 12013756563) (lf 13577312605488510992464) (lf 12013756563) (lf 12013756563)) (node (lf 4094042157) (lf 3522857) (lf 4094042157) (lf 4094042157)) (node (lf 35738356244535) (lf 13423108168) (lf 35738356244535) (lf 35738356244535)) (lf 1531274456545656852)) (node (node (lf 30238247673863) (lf 1040487) (lf 30238247673863) (lf 30238247673863)) (node (lf 35737416605737) (lf 3490121) (lf 35737416605737) (lf 35737416605737)) (node (lf 1613893) (lf 131953475846196) (lf 1613893) (lf 1613893)) (lf 53332555767837)) (node (node (lf 1859747) (lf 141304224768189) (lf 1859747) (lf 1859747)) (node (lf 101716973740197) (lf 3539297) (lf 101716973740197) (lf 101716973740197)) (node (lf 13490512069) (lf 109964048269376) (lf 13490512069) (lf 13490512069)) (lf 193520556802128)))))
set_option maxRecDepth 65536 in
private def p2355500 : Prog := (q (q (q (q (q (q (q (q (w 0xac41d4c30f05f1 0x154042810c8757 0xebe02780fa875b 0x1ba1d8c3130621) (w 0xa121d9c19b032e 0xa4c1c143b58446 0xc3c16343b7874e 0xeee18982ec8773)) (q (w 0xbf417d43bd85ee 0xf0616280fc877f 0xb321e1c30f05dd 0x3bc05e42cd8632) (w 0xc66111828c81df 0x61416182f505d1 0x3cc08443c5816a 0xf2617b81fe878f))) (q (q (w 0xd1e1a3838b0025 0x3f417882fd0591 0xef40ff41bd837a 0xb3616683168717) (w 0x9aa18bc38b037d 0x1ec057438b8226 0x9b40ea43bd80f2 0x936111824c8797)) (q (w 0x2d20f2c1e5031d 0x2e407b42c38586 0x4540888097079b 0xee418a43cf80f6) (w 0x3ee13c80fb0773 0x81a1dcc3b904f1 0x65410243d1843e 0x8c20cac1af0326)))) (q (q (q (w 0x9c412c41af8332 0xca4131832684e3 0xf5618782da87a7 0xf660bd83d785f2) (w 0x87c1edc15f0409 0x824064823087bb 0x32405943df840a 0xaea1f0c231018a)) (q (w 0xa941e443e3861e 0xbb418982d887cb 0xfa6114820687cf 0xfae07a826f04b1) (w 0x5840418013017a 0x5861148205040e 0x2f21f6c07500e1 0x792099c1330276))) (q (q (w 0xa8c150413b83ce 0x79e079804283cb 0x824062824b035d 0x44c04382070166) (w 0xf8408a8296818b 0x10c0228316835f 0x71407a8259023e 0x82404480130382)) (q (w 0x6bc1168199017a 0x8403d81f902b6 0x6be1e88276823f 0x8b615282ed036d) (w 0x9dc150c3e50621 0x1ec04b42a3843e 0xfbe07f811887a3 0x9621e3c053078d))))) (q (q (q (q (w 0x8bc05e43f184da 0xa24136826f031e 0x4ee09d8133051a 0x3f2117c15f0411) (w 0xa9416282090102 0xfd602781ba87e7 0x25a1fbc1a903fd 0xdb21fcc0cb014e)) (q (w 0xff61cb83fb84c6 0xffe130826706f9 0x25a200c26306ed 0xbf416f44038196) (w 0x6a404f817b057a 0xff2202c0e5042e 0x98c1b5440787fe 0xade15682b68813))) (q (q (w 0x71c204c4090729 0x15c032440b880e 0xcae025832a881b 0x103e1ab826306c1) (w 0x9dc0dc83c30629 0x81c104821f02be 0x13c0ee820b0787 0x4a41dc83ae8823)) (q (w 0xe2c208840e875f 0x21dcc26b014a 0xf0a14dc29d0536 0x4a407d429d8102) (w 0xf740df441183ba 0xaac18a82f104ee 0x3f416382c9054e 0x5da0dfc04f053a)))) (q (q (q (w 0x6fa14ec1b907ce 0x102c1e981dd0416 0xbc6131834e837f 0x4c13981d30085) (w 0x3fc081808d04b2 0xd5a081c0bb0172 0x25c08183dd84c6 0xf9e135827500f6)) (q (w 0x104e13b821f040e 0xd8404b8103035d 0x9d403d83110826 0x68c12841af83ba) (w 0x10140ff83a30827 0x44404b83830196 0xc4048807b06c2 0x5dc2098230882b))) (q (q (w 0x81c104815f0332 0xf9c05b80bb0196 0x1ec0b2815b012e 0xc420a82750042) (w 0xa9417b82d903ba 0x7440e081c5035e 0x5c40b281f9036a 0x102c1e983b9037e)) (q (w 0x56c010820d0416 0x6bc1788354835f 0x9ac1e9840b0772 0x5a4130835c835f) (w 0x99c1cb435b86b6 0x5a41f3c37d06bb 0x7d419b44138726 0x1040fd807303de)))))) (q (q (q (q (q (w 0xa9412c82f7007a 0x62418881f704e6 0x23411882770026 0x824128821f01fe) (w 0x59c0bf8181040a 0x9d40fc815b03a2 0xda201ec1dd036a 0xf40b4804184c6)) (q (w 0x2ec06880cf0196 0xd6c04b80b70172 0x6fc0d7826b0826 0x8403d840b0772) (w 0xf61e9820b041a 0x234039c19302c5 0x9dc10f8207049e 0x40c157840c82ff))) (q (q (w 0x63c18881b1054a 0x82410f822504ee 0x2ee05d8275040a 0xc5415382ef036d) (w 0xc405d815f02fe 0x464131834f06d2 0x7740da807b012e 0x7403940bb829a)) (q (w 0x40e103824f00e7 0x63c0bfc1b104e1 0x86c1138225017a 0x1ec20180ba8303) (w 0x7e413a814d052e 0x68c10f824e8177 0xc540d7c1ff04ee 0xbbc15282a705ee)))) (q (q (q (w 0x2ea0dbc1dd05da 0x82c106802102b6 0xf41e9816b02d2 0x2ec08983dc8177) (w 0x2ee1e981dd075e 0xb8c14c83010441 0x6440f581f1030a 0x9dc0fd812b0432)) (q (w 0xaac18882fb04f2 0x54416782d3054a 0x6ba0abc15703ba 0xa94155831105f6) (w 0x6460ee82cf05a6 0x23400983c70659 0x484096820906ae 0x55c06c8191029e))) (q (q (w 0xa5c11e807b04c6 0x57c0fc8275029a 0xd3a096c1dd075e 0x21c0b98175013a) (w 0xbdc0ff835706d2 0x9dc18882a50572 0x814104821f0102 0x7740b4820b0122)) (q (w 0xebc096814702be 0x82c106802102b6 0x13c1ab412d83ba 0x6dc05e81b901e2) (w 0x77412582270302 0x28c081414786ea 0x24c0a38205040e 0x812051c1b500f6))))) (q (q (q (q (w 0xfb419a41038206 0x7ec0d581f5063a 0xa9416c82f702ee 0x40c10f82770622) (w 0x6dc0dc804b065a 0x34406780cb0062 0xda40518097069e 0x8403d816502b6)) (q (w 0x5ac0b4820b041a 0xa5c13181dd036a 0x7140fc8275029a 0xaea051c12d0386) (w 0xafa081c1ff0752 0xf5c0bb412d855a 0x3cc009414783fe 0x5ce04980bc82af))) (q (q (w 0xf41e980bb0145 0x6a410b817a8147 0x5d61fa83568177 0x5d20bdc04f01f9) (w 0xc5415382ef04c6 0x774102821f04ee 0x60615682ca82eb 0xddc0c8c1a9062d)) (q (w 0xd5c1b48295009e 0x5d40af826306c6 0x6a414e417583ba 0x5a41058174835f) (w 0xa9c163817a82eb 0x6de10f8277062a 0x28c01e817507a5 0x66c01c832282eb)))) (q (q (q (w 0xd40d181a90356 0x81c00e81ff02c6 0xc5413b821f040a 0x6fe06580d105f2) (w 0xc413180bb06ed 0xb6c178829502ca 0x6d40ad81bf054e 0x1ec04b829503ba)) (q (w 0x6640b141bf8042 0x3141038209002e 0x2e404b41eb810e 0x3cc0c4825904e6) (w 0x7400981630366 0x1ec0ad8205040e 0x32c01c41ef8042 0x6fc04b831f01a2))) (q (q (w 0x68c0d580170032 0x57c0cc817702c6 0x8403d816502b6 0xb640188099036a) (w 0x87c13b8311054a 0x98c1b1417783ba 0x9cc0c483df052a 0x9d403d80970172)) (q (w 0x4c0d980f304b2 0x62603d8209011a 0xa541bf817706a1 0x66404b80b70462) (w 0x56c10d81eb0312 0xf4c105802100f6 0xf413a8169036a 0x7ba051c1750146))))))) (q (q (q (q (q (q (w 0x7404381630316 0x28c0bbc205040e 0x6d4105815b02ea 0x26a051c27502d2) (w 0x38c0d5809b8206 0x38e01884050646 0x39401681ad0135 0xb607183910642)) (q (w 0x10a04dc15b02ed 0x19c032804500ae 0xe8c112818f03a6 0xe4c1aa80310176) (w 0xc4415282af05b2 0x6cc079825904ee 0x5940ad808d0026 0x87c10d802100f6))) (q (q (w 0xc940d5814681c7 0xe4c1aa80390062 0x34406582310492 0x5c00c8097016e) (w 0x8240af819902c6 0x26c10d81eb01c6 0x8403d816502b6 0x57c1f9409b84ea)) (q (w 0xe8c05d81af05b2 0x13c2088383052a 0xe4c1aa83610062 0x10141af40e383ba) (w 0x47a081c03106b2 0x8240af829d0046 0xe0a08fc165040e 0x6ea0a3c1dd075e)))) (q (q (q (w 0x5d617b82a505da 0xf020a3c14706c1 0x6a408f808107ca 0xe4c1b083a3009e) (w 0x24c0a382950742 0x594051809b01c6 0x5a40da83d30416 0xf40ee827502d6)) (q (w 0x26e16080b4807b 0x2f2051c2e50309 0x55a05ac1370262 0x2160868109010a) (w 0xe8a071c30b0611 0x94208fc3a70522 0x10120a3c07b07f2 0x44c04241578062))) (q (q (w 0x216022804f06c2 0x4c05e81b307d5 0xc5a0bbc0890106 0x474037833103be) (w 0x6c400d801904b2 0x21405e818f02c6 0x9f4115822902be 0x81c10482830502)) (q (w 0x55c1aa809302ee 0x47c1d083930352 0x1ec0b2815b076e 0x5a410580210122) (w 0x2160da83a702d6 0x57c0ef81910745 0x824198804f0446 0x29409d8361040e))))) (q (q (q (q (w 0x9ac03d80930716 0xf3c12c41898742 0x55c13680050706 0x8a41d1818f02c6) (w 0x56c10382090446 0xe84010809102ca 0xb1418982ae8323 0x68e027817b00ce)) (q (w 0x8120d5c11106c2 0xe8c0a3822300e6 0x2040d5838302ae 0x6241aa80310322) (w 0x2141c9826b0382 0x2440b2815b074e 0x6d4105820d0042 0x23a039c16b02d2))) (q (q (w 0x65c1468101018e 0x216102801d02c6 0x2120a3c0a507dd 0x21605281b500f6) (w 0x51c0478005079d 0x63c136825901fe 0x21410d80c90452 0x294010807b02b6)) (q (w 0x5a410581c104d6 0x4b404e408582d6 0xc410b80bb05c2 0x2761bf83510702) (w 0x40e01881a30205 0x64c0cd80350071 0x55c2004035803a 0x594040809d0082)))) (q (q (q (w 0x29401e807305e2 0x5a404282930522 0xbc2096c3d30122 0x2440b2809d02ae) (w 0x10414882930102 0x5a401e8073010a 0x31c084409d87a6 0x25c1e68258828f)) (q (w 0x74102808d04fa 0x40a0c4c07b000a 0x77c01641038102 0x32c0298035065e) (w 0x814084818f01a2 0x9f413f826d012e 0x4c08180f304b2 0xe041a9839d0312))) (q (q (w 0x5940ad809d0722 0x82c010809100f6 0x2040b5816907a6 0x70404282910526) (w 0x58c102402d825a 0x56c0bb818b0436 0x6d4105802100f6 0xb4044809302d2)) (q (w 0x9ac053824c805b 0xf403984010522 0x9aa01ac20d07a6 0x2761498085822a) (w 0xb72053c2910801 0x4b615981038616 0x3da0bbc04f0655 0x47405e403f807e)))))) (q (q (q (q (q (w 0x9f411581d504b2 0x584103818f0502 0x82c049815b0042 0x98c1ba416180f6) (w 0x19a0b0c1610313 0x7040b0412d825a 0x1cc016816b0386 0xc5a0b0c3d3007a)) (q (w 0x98c19681df045e 0x4ea0c5c1a902ee 0xe2c020818b0312 0x56c049803502c2) (w 0x5ac0b4820b00f6 0xb41e9803d00e6 0xd8c0ab834e805b 0x1cc048816504c6))) (q (q (w 0xd601683d3007a 0x5dc199807700e1 0xc6c0fe806703ea 0xacc15e809f01ce) (w 0xa9c15482ab05f2 0x2ec16d82dd05be 0x2441a682170062 0x4b405d40e78352)) (q (w 0x39c02782f10062 0x44404b80d1019e 0xa4c13581c3038a 0x8403d8165006a) (w 0xb41e9803d00e6 0x2ee1158206806b 0xf4c01e804100e5 0x9aa01ac03502d2)))) (q (q (q (w 0x9342004041814e 0x25c065820d04d2 0xd4020802100f6 0xf4c01e8073005a) (w 0xb61dd82ae8043 0x84039826306f5 0xdf2010c3d3007a 0x84203403584c2)) (q (w 0xf613083fa8043 0x106168830f0561 0xdb2039c03506d9 0x84204409784c2) (w 0x840e383fc8043 0x71c1cb402187fe 0x73401040a784ce 0x841f3803d0043))) (q (q (w 0x4bc02880fa8043 0xdf40e4835c807b 0x81a028c0210732 0xf2065c2090332) (w 0x59c0e8403d83c2 0x80410940cf82d6 0x39e0d0823a81a3 0x41a096c223050d)) (q (w 0x794000410784ae 0xde01b8070825f 0xb52038c1470215 0x804107410b85ae) (w 0x3de03e80f68277 0x58a0a3c15b02dd 0x87411d415782b2 0x23e03c808e82b3))))) (q (q (q (q (w 0x39a01fc11d007d 0x86411040e7843a 0x58610d83e0823b 0x612000c29f0001) (w 0xba40c2416385ce 0x5a6175818482cf 0x58a0b7c2fd0569 0xbd40004163860a)) (q (w 0x59e17a81668003 0x4a0bbc18d0025 0x574009415b82b6 0x6161c7801282bb) (w 0x4a0c5c3890025 0xd9c009418d870a 0x4e1c380128323 0x63a008c011031d))) (q (q (w 0x340c740098012 0xfe03e803e801b 0x61203ec07f02b9 0xd140c5415d8696) (w 0x62e1a0818c830b 0x4a0c6c33d0321 0x4f408440138686 0x6a40be407180e2)) (q (w 0x77c0258316827b 0x19c01681b882fb 0x63e0ef804b005b 0x7ea0c8c05b0535) (w 0x18402141a183da 0x14c03480f30366 0x1860ec81a08087 0x166024805900c5)))) (q (q (q (w 0xe84004800d02b9 0x9402e806480d3 0x64602f8190804b 0x9ea0d0c03100c9) (w 0x49413c40bf817e 0xa40268066824b 0x12402381e28053 0x28c0b1829b05e6)) (q (w 0x58e0188066808f 0x54205fc0c1017d 0x37c16140c18292 0x1d401b40db81b6) (w 0x37e1ec81fe806f 0xa3a020c04100cd 0xa2a0d1c151059a 0x8dc10a41ab84de))) (q (q (w 0xa6a0d7c1c5035b 0x9601280590052 0x1a20bcc15f02f1 0x7f2034c3a10022) (w 0xf420dcc0670756 0x6ee109820f01a6 0x52e0fa814b0345 0x8420d1c1f303f9)) (q (w 0x9ea0dfc20f00a2 0x22c10341c18542 0x84108408b844e 0x8041034021841e) (w 0x7461008204838b 0x9aa0e9c15f043e 0x80401041d58522 0x4ac05f815283c3)))))))) (q (q (q (q (q (q (q (w 0x78e1318364817f 0x796043810f0219 0x53a080c101040d 0x8041044145828a) (w 0x7b6072824283d7 0x55c141801b0219 0x71c104820707d2 0x9aa0f7c113010e)) (q (w 0x78c1c641f18222 0x7ce0f481fc83c7 0x3ba0fbc0cd02b1 0x7404740eb81d6) (w 0x31e10280c701df 0xc641428255040e 0x6aa0fdc2910446 0x8b20d5c0bd0266))) (q (q (w 0x98c1a4420b83ba 0x86611181c4841b 0x55a106c20d0675 0x24c0d6421b8332) (w 0x8760af81d0835b 0x3ea110c2950109 0x740ab40fb83ba 0x8b60cc828c844f)) (q (w 0xdf2117c197044d 0x4ac13c423184ba 0x4be106812e8257 0x211dc20d0535) (w 0x8341614001841a 0x26e106809a8487 0x36a124c20d0789 0x83401240db841a)))) (q (q (q (w 0x11e1068046804b 0x8b20c8c20d0321 0x540554197832e 0x1ec0b940158162) (w 0x2540b6821280f7 0x7e00f814682e7 0x8120a3c01b02ad 0xeba077c20701de)) (q (w 0xc4050420d83ba 0x6260c483a08143 0x7fa020c04102a5 0x52404d422d83b6) (w 0x8ac04741418282 0x2f60c480bc811f 0x4ca062c1890189 0x62405a41338312))) (q (q (w 0x5260c483de816b 0x32004c1890011 0x624008400d8312 0x3ae0c480ea8023) (w 0x1ea0d5c1890355 0x50c121407b8312 0x24008818c8313 0x1c005818c8013)) (q (w 0x13c1934011801e 0x49c121424b86ae 0x21c0f542438246 0x22127c15f049b) (w 0x1340974009801a 0x12c194400d8092 0x3b400a40498662 0x13604180ba8097))))) (q (q (q (q (w 0x2f2041c2370421 0x86c10340bb8456 0x8ae085830c8423 0x824103801b0435) (w 0x60e0c180c48037 0x6a0a4c1570291 0x20a00dc1e5020e 0x95413780bd00f6)) (q (w 0x41e040817a8107 0x1020e9c1d3047d 0xde2017c02f01d2 0x4fc0c4404184c6) (w 0x62611c80bc827f 0x23e102808f0411 0x3ae1de80eb0161 0x6e08780870035))) (q (q (w 0x81a087c23500d1 0x89a061c0ef0186 0x9541028207032e 0x4b61118291025a) (w 0xcd205dc26f0175 0x2ec146414b8296 0x23a05dc1330512 0x4ce001808f82ae)) (q (w 0xc9a0cbc139078d 0x1041d24117822e 0x80406381c48083 0x5e60b28178818f) (w 0x402063c223018d 0x75418c81fb04aa 0x5a2080c223076a 0xe6a0e2c1a7034a)))) (q (q (q (w 0x38409f41e584ca 0x59c1218153029e 0x4ee11a813a81c3 0x2c209fc22b0481) (w 0x57200ac0150066 0x2b2019c18d04c6 0x2b60448209002e 0x32a0a7c01702c1)) (q (w 0x7ca065c07f00f2 0x99c0c64161877e 0x7ce0058007001e 0x55a009c25f0025) (w 0x1c0658209038e 0x1e60b8807f00f2 0x1c007825d068d 0x1e4008c0110016))) (q (q (w 0x3c00381f30316 0x72c0c540798016 0x2c003800f07fe 0x1e0088079067e) (w 0x84c10780d302b1 0x56c03e823d0017 0x574009800702ee 0xdf405383a4800f)) (q (w 0x460b5813a801f 0x3e118800f0729 0x302009c201037d 0x6940b3824901b6) (w 0x2fc0ff8061034e 0xec416982ff024a 0x774157816f056e 0x9dc095811c80f3)))))) (q (q (q (q (q (w 0xc0c0ee81a70352 0x5040a8407d8762 0x7fc17f810b017e 0xec409280db00fa) (w 0x1840e2407d83ba 0x4bc03e82f703fe 0xa40d0805d0002 0x77403c802500b2)) (q (w 0x96018818e8003 0xa613581cd0231 0x81c1048199029d 0x8940e840798112) (w 0xac013823a80fb 0x29e100817280ff 0x56205fc1a50345 0x80402640c181aa))) (q (q (w 0x640cd8156809b 0x32e00381848033 0x32a069c1b107e1 0x742029c05300aa) (w 0x86202ac19d0336 0x32e11181d1045e 0x23408480f3000d 0x21c1084007821a)) (q (w 0x7c2046c201049a 0x17c00640d5852a 0x8b202fc06700ca 0x11c03140db834e) (w 0x17c01580270322 0x7640ee80a302d2 0x1fc04d402783b6 0x61c00181488057)))) (q (q (q (w 0x11e100800b0376 0x1c202fc0810379 0x6cc0f3806d0086 0x5e40f5404381e6) (w 0x284048808101a2 0xc41ea83e3013e 0x78411981ed060e 0x1b610b80e50352)) (q (w 0x19c032805d0019 0x1640b480a300fe 0x3603080db017e 0x3ea02cc0c70631) (w 0xa540ac405d809e 0xf2c0b082c880c3 0x2412c803f01fa 0x103c114827d0502))) (q (q (w 0x1c6036834e80cb 0x34a03fc1c700e5 0x2405c809181ee 0xc0dd80cf01ce) (w 0x1cc100808f000a 0x56405b80ee8007 0x80400181870452 0xc06580588007)) (q (w 0x7e4149808503e2 0x1cc0e682010042 0x32c1da405980fe 0x5f2041c04d0106) (w 0x29419681eb02be 0x5ac11c82130176 0xdac1008021067a 0x9ac03981cd064e))))) (q (q (q (q (w 0xf2c0e180d08137 0x6c408d803f00f6 0xa14114800901a6 0xfe02682010512) (w 0xe4090802f0639 0xfa411480a9051a 0x7dc00480d700aa 0x65401f826d02b2)) (q (w 0x80401081f90136 0x73419383630496 0xddc0d4826b06d6 0x16403980290106) (w 0xbe1b4833d00fe 0xbc0eb817507ed 0xcf4014808306ee 0x1cc0e680590496))) (q (q (w 0xa61b4807f06d6 0x75c14083db062d 0x19407a8188805f 0x2240c681b304b2) (w 0x7440f5827d0102 0x6a41b5824b067a 0xc0b9804d06ee 0x840e680290522)) (q (w 0x1fc039820103f2 0x1ac0a5403986d2 0x2bc059807b01b2 0x55c0a3806f002e) (w 0x13411482830406 0x7d419a403f8032 0x8c01d80750372 0x35c0588015032a)))) (q (q (q (w 0x6ac0498239019a 0x640be832d007e 0x5cc017803902be 0xdf400181a9009a) (w 0xa4134829106ee 0x8cc0fc833d0496 0xd8c1b582010042 0x1cc0e6832700b2)) (q (w 0xdda001c36900fe 0x80414881ef00e2 0xda403981cd064e 0x66001805906c6) (w 0xa61b1806d06ed 0xa4017c0cb0201 0xc00c838b069e 0x1cc0e6832700b2))) (q (q (w 0x1ca001c36900fe 0x72403940198396 0x64001803986de 0x81c0af805e8007) (w 0x103c10683628077 0x9ac1c58085022e 0xfe01c800306f6 0x83419381cd012d)) (q (w 0xd8c1038087081e 0xdec1be8295048a 0x80401c80210006 0x82c1e4404d807e) (w 0x70202ac1dd02be 0x4a402a81d1043e 0xda404681a9081e 0xe41bd81dd039e))))))) (q (q (q (q (q (q (w 0xc01f826900f2 0xdac02683770402 0x60c046405586c6 0x92a02cc201049a) (w 0x8c00f829d039a 0x2e4049816501d6 0x6a40ee80610016 0x61c0af837706d2)) (q (w 0x8402c801902ae 0x9a403c837b0072 0xc1b5804d007e 0x834193401f8402) (w 0xe41bd836300aa 0x9a403c8059081e 0xdac01f8201009a 0xa8c0e8403f8006))) (q (q (w 0xda40d4803f003e 0x77402683770032 0xe4001837b06d6 0x4fc0a9401980fe) (w 0xc9c0148368803f 0xd3c01c81cd0396 0x94c0ac40298032 0x55c0c3819300c2)) (q (w 0x30c077801d016e 0xd8c04081b7040a 0x774125820d0786 0x72c0e3832706d6) (w 0x103c01a836d039a 0xe4010800306f6 0x37a00ec0190402 0x11c0d4821702ca)))) (q (q (q (w 0xc0f8829506ee 0xc40e3801d0072 0x73419381cb06d2 0xeca01ac019069e) (w 0x114098803f80d6 0x57c012802d065a 0x3c40bf800900fa 0x8d411b808b017a)) (q (w 0xd8c0008029066a 0xda41b58031006a 0x7340e581c7064e 0xdec1b9833d03c6) (w 0x80401c80210006 0x1cc00e8019069e 0x85c0e9813c8013 0x80401082330352))) (q (q (w 0x77403f836a8033 0xe4001837b0012 0x4e41d680328007 0xa004c113032e) (w 0x4a00ec39704ce 0x860af807d021e 0x74012c1cd0651 0xe640ee802c8053)) (q (w 0x2040f5815f0392 0xa4027803102f6 0x58a019c393003a 0x5bc1c98029009e) (w 0x242014c0330592 0x8a40478069000a 0x2dc05c823901de 0x61c09940058402))))) (q (q (q (q (w 0x80407381590376 0xcc148802e8067 0x740da8013000a 0x3e404c8029074e) (w 0xa60e4801c800b 0x55402880770029 0x61c060800b03ee 0x4c05380790292)) (q (w 0x45400e81b50402 0xe0c00ac1210662 0xca4106805d007a 0xd5400e83a7039a) (w 0xa41cc823d000a 0x13c01d81d0805f 0x80400e81cd0652 0x50c02d802a8067))) (q (q (w 0xadc0a8806300ce 0xc3409181270216 0x6a40f18241003e 0x7c10f8032803f) (w 0xe4c1cf80130466 0x734194804f0006 0xe0c0148399003a 0x141aa802f013a)) (q (w 0x30401b8158803f 0x15c0cf833903d2 0x18c013800d03fa 0xe7c0f1816f077e) (w 0x55a006c1df0662 0x7ac1f48051015a 0x5ec0cf80810016 0x3416982c901c2)))) (q (q (q (w 0x6d40f181db03b2 0x36411e800506aa 0x7c074832501ba 0x80410683a70352) (w 0xe7c1c9804f03c2 0x41c0f5400b8006 0xc5c17f815f0302 0xe4c0d4800b07ee)) (q (w 0x2e00e8025009e 0x2c006c1c90731 0x5402e400b803a 0xe640e68329007a) (w 0xe0c04e83a70392 0xd5400e823d0016 0x47c041400b800a 0x6d41a5820d074e))) (q (q (w 0x2c1d182210706 0x74012800506aa 0x72002c01d001a 0x1b41d1400b839a) (w 0x11401f400d8732 0x403e802d0672 0xe9c034802103ba 0x2f409680f102fe)) (q (w 0x22c0088237016a 0xe7c1a581e3001a 0x8041c98031036a 0x7400583290026) (w 0xa41cc8005081e 0x5b402980068003 0x4d41d18293008e 0xe0c08880d503e2)))))) (q (q (q (q (w 0x740da80990002 0x6a000c005081e 0x103c0da8383026a 0x1e0008355000a) (w 0x7414b80a70011 0xd54002840f0716 0xa4003814d0002 0x2c4011802c8013)) (q (w 0x8540848247008a 0x2540b9816d04ae 0x461d683c702ba 0x57408280430671) (w 0xb3c0b680ab028a 0x6b402580ed035e 0x2d4098820b00f6 0xd2c0088121026e))) (q (q (w 0x1c001814d003a 0x44c0ea800b0652 0x2411e811f03ba 0xd54002840f0716) (w 0x93c01483990002 0x14207800106aa 0x7bc00b80c48003 0x8041c5808d049a)) (q (w 0x91400c83a2800f 0x5fc05e40098026 0x3fc00682370042 0x240f8826b0706) (w 0x7ac064810301c6 0x19c0af821d0566 0x1c1aa8031031e 0x6d41a582010026)))) (q (q (w 0xe4c002840f003a 0xe6400083310092 0x72c00583290052 0xc131800f003a) (w 0xdc412f837c8003 0x1613183a48007 0x1400082630735 0x792002c25d04ca)) (w 0x104000800304c6 0x141be400184b6 0x2 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2355500 : (runProg 5 (evenMask 217) (s2355500,get4 s2355500 0) p2355500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h59 h64 h91 h108 h114 h116 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2355500 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 (R u114 Z2516 114) 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z883,Z3198,Z883,Z883⟩,⟨Z1325,Z3810,Z1325,Z1325⟩,⟨(R u108 Z1849 108),Z4075,(R u108 Z1849 108),(R u108 Z1849 108)⟩⟩,⟨⟨(R u65 Z130 65),(R Z2776 u50 50),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1015 u28 28),Z3327,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1500,Z3906,Z1500,Z1500⟩,⟨(R u101 Z1996 101),(R Z4161 u127 127),(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R u65 Z450 65),(R Z2883 u64 64),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1080 21),Z3521,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1556,Z3998,Z1556,Z1556⟩,(R u108 Z2198 108)⟩,⟨⟨Z551,(R u59 (R u57 Z3011 57) 59),Z551,Z551⟩,⟨Z1197,Z3660,Z1197,Z1197⟩,⟨(R u114 Z1757 114),(R Z4049 u127 127),(R u114 Z1757 114),(R u114 Z1757 114)⟩,Z2348⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R u114 Z2591 114) u116 116) u122 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z925 114),(R Z3207 u122 122),(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R Z1337 u122 122),Z3829,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u101 Z1891 101),Z4096,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z155,(R u114 Z2796 114),Z155,Z155⟩,⟨Z1029,Z3335,Z1029,Z1029⟩,⟨Z1513,(R Z3939 u127 127),Z1513,Z1513⟩,Z2028⟩,⟨⟨Z463,Z2899,Z463,Z463⟩,⟨(R u85 Z1109 85),Z3569,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1561,(R Z4015 u127 127),Z1561,Z1561⟩,(R u108 Z2255 108)⟩,⟨⟨Z645,(R u108 Z3097 108),Z645,Z645⟩,⟨Z1202,Z3668,Z1202,Z1202⟩,⟨Z1799,(R Z4053 u91 91),Z1799,Z1799⟩,Z2382⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2642 u116 116) u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,Z3301,Z936,Z936⟩,⟨Z1433,Z3874,Z1433,Z1433⟩,⟨(R u37 Z1911 37),Z4110,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z161,Z2803,Z161,Z161⟩,⟨(R Z1040 u116 116),Z3434,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1532,(R Z3960 u127 127),Z1532,Z1532⟩,(R u121 Z2102 121)⟩,⟨⟨Z478,(R Z2910 u116 116),Z478,Z478⟩,⟨(R u85 Z1167 85),Z3616,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z4019,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u108 Z2271 108)⟩,⟨⟨Z775,(R u121 Z3150 121),Z775,Z775⟩,⟨(R u121 Z1268 121),Z3713,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1818,(R Z4058 u91 91),Z1818,Z1818⟩,Z2390⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u37 (R u21 Z2710 21) 37),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,Z3318,Z989,Z989⟩,⟨(R Z1441 u91 91),Z3881,(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨(R u101 Z1937 101),(R Z4140 u127 127),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z402,Z2851,Z402,Z402⟩,⟨(R u85 Z1066 85),Z3509,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1545,(R Z3980 u127 127),Z1545,Z1545⟩,(R (R Z2139 u41 41) u44 44)⟩,⟨⟨Z513,(R (R (R u121 Z2945 121) u122 122) u123 123),Z513,Z513⟩,⟨Z1182,Z3653,Z1182,Z1182⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4035,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2330⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1288,Z3760,Z1288,Z1288⟩,⟨(R Z1842 u44 44),(R Z4062 u91 91),(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z2435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u114 Z2586 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u114 Z922 114),Z3199,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1328,Z3813,Z1328,Z1328⟩,⟨(R u108 Z1859 108),(R Z4078 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩⟩,⟨⟨Z141,(R u114 Z2790 114),Z141,Z141⟩,⟨Z1016,Z3328,Z1016,Z1016⟩,⟨Z1501,Z3914,Z1501,Z1501⟩,⟨Z2011,(R Z4164 u127 127),Z2011,Z2011⟩⟩,⟨⟨Z455,(R Z2884 u64 64),Z455,Z455⟩,⟨(R u85 Z1103 85),Z3524,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1558,Z4004,Z1558,Z1558⟩,(R u108 Z2201 108)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u59 (R u57 Z3012 57) 59),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z1199,Z3661,Z1199,Z1199⟩,⟨Z1760,(R Z4050 u91 91),Z1760,Z1760⟩,Z2354⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2636,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z927 114),(R Z3209 u122 122),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R Z1338 u122 122),Z3830,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u101 Z1892 101),Z4098,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z156,(R u114 Z2797 114),Z156,Z156⟩,⟨(R Z1037 u116 116),Z3337,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1515,Z3944,Z1515,Z1515⟩,Z2029⟩,⟨⟨Z472,Z2900,Z472,Z472⟩,⟨(R u85 Z1156 85),Z3570,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1563,(R Z4016 u127 127),Z1563,Z1563⟩,(R u108 Z2257 108)⟩,⟨⟨Z647,(R (R (R Z3100 u116 116) u122 122) u123 123),Z647,Z647⟩,⟨Z1213,Z3670,Z1213,Z1213⟩,⟨Z1808,(R Z4054 u91 91),Z1808,Z1808⟩,Z2385⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2644 u116 116) u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z969,Z3303,Z969,Z969⟩,⟨Z1435,Z3875,Z1435,Z1435⟩,⟨(R u101 Z1932 101),(R Z4113 u127 127),(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z189,Z2806,Z189,Z189⟩,⟨(R Z1041 u116 116),Z3436,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1536,Z3964,Z1536,Z1536⟩,(R u121 Z2106 121)⟩,⟨⟨Z491,(R Z2911 u116 116),Z491,Z491⟩,⟨(R u85 Z1168 85),Z3618,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z4030,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R u101 Z2322 101)⟩,⟨⟨Z776,(R Z3155 u127 127),Z776,Z776⟩,⟨(R u121 Z1271 121),Z3746,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1830,(R Z4059 u91 91),Z1830,Z1830⟩,Z2391⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 (R u85 Z2736 85) 101),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1010 u28 28),Z3321,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R u85 Z1478 85),Z3901,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨(R u101 Z1938 101),(R Z4153 u127 127),(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨Z403,(R Z2856 u127 127),Z403,Z403⟩,⟨(R u85 Z1068 85),Z3510,(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨Z1546,(R Z3985 u91 91),Z1546,Z1546⟩,(R (R (R Z2140 u41 41) u44 44) u58 58)⟩,⟨⟨Z515,(R u59 (R u57 Z3000 57) 59),Z515,Z515⟩,⟨Z1187,Z3654,Z1187,Z1187⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4038,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2340⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z3184 u58 58) u64 64),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z3762,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨(R Z1843 u44 44),(R Z4063 u91 91),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u114 Z2588 114) u116 116) u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,(R Z3205 u122 122),Z923,Z923⟩,⟨Z1331,Z3823,Z1331,Z1331⟩,⟨(R u37 (R Z1888 u5 5) 37),Z4084,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z149,(R u114 Z2791 114),Z149,Z149⟩,⟨Z1017,Z3331,Z1017,Z1017⟩,⟨Z1504,(R Z3917 u127 127),Z1504,Z1504⟩,⟨Z2016,(R Z4166 u127 127),Z2016,Z2016⟩⟩,⟨⟨Z459,Z2887,Z459,Z459⟩,⟨(R u85 Z1106 85),Z3564,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1559,Z4010,Z1559,Z1559⟩,(R u108 Z2205 108)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u59 (R u57 Z3014 57) 59),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1200,Z3665,Z1200,Z1200⟩,⟨Z1765,(R Z4051 u91 91),Z1765,Z1765⟩,Z2365⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z929 114),(R Z3210 u122 122),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R Z1340 u122 122),Z3832,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u101 Z1894 101),(R Z4101 u127 127),(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨Z158,(R u114 Z2798 114),Z158,Z158⟩,⟨(R Z1038 u116 116),Z3339,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1516,(R Z3945 u91 91),Z1516,Z1516⟩,Z2031⟩,⟨⟨Z474,(R Z2907 u116 116),Z474,Z474⟩,⟨(R u85 Z1159 85),Z3614,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1606,Z4017,Z1606,Z1606⟩,(R u108 Z2259 108)⟩,⟨⟨Z656,(R u121 Z3137 121),Z656,Z656⟩,⟨Z1215,Z3708,Z1215,Z1215⟩,⟨Z1811,(R Z4055 u91 91),Z1811,Z1811⟩,Z2386⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z2645 u116 116) u123 123),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z972,Z3308,Z972,Z972⟩,⟨Z1438,Z3876,Z1438,Z1438⟩,⟨(R u101 Z1934 101),(R Z4123 u127 127),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z191,Z2838,Z191,Z191⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3437,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1538,(R Z3965 u91 91),Z1538,Z1538⟩,Z2117⟩,⟨⟨Z502,(R u121 Z2939 121),Z502,Z502⟩,⟨(R u85 Z1170 85),Z3619,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1653,(R Z4033 u127 127),Z1653,Z1653⟩,Z2325⟩,⟨⟨Z805,Z3158,Z805,Z805⟩,⟨(R u121 Z1280 121),Z3756,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1831,(R Z4060 u91 91),Z1831,Z1831⟩,Z2392⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 (R u85 Z2742 85) 101),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1013 u28 28),Z3322,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u85 Z1490 85),(R Z3902 u91 91),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u101 Z1941 101),Z4155,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨(R u65 Z447 65),Z2859,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3514,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1550,(R Z3986 u91 91),Z1550,Z1550⟩,(R (R (R Z2141 u41 41) u44 44) u58 58)⟩,⟨⟨Z517,(R u59 (R u57 Z3003 57) 59),Z517,Z517⟩,⟨Z1191,Z3656,Z1191,Z1191⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4040,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2341⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z3186,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z3763,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R Z1844 u44 44),(R (R Z4064 u91 91) u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R u114 Z2589 114) u116 116) u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z924 114),(R Z3206 u122 122),(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R Z1336 u122 122),Z3828,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u101 Z1889 101),Z4090,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z150,(R u114 Z2792 114),Z150,Z150⟩,⟨Z1020,Z3333,Z1020,Z1020⟩,⟨Z1511,(R Z3924 u91 91),Z1511,Z1511⟩,⟨Z2022,(R Z4167 u127 127),Z2022,Z2022⟩⟩,⟨⟨Z460,Z2894,Z460,Z460⟩,⟨(R u85 Z1107 85),Z3566,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1560,Z4012,Z1560,Z1560⟩,(R u108 Z2252 108)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u59 (R u57 Z3015 57) 59),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z1201,Z3666,Z1201,Z1201⟩,⟨Z1797,(R Z4052 u91 91),Z1797,Z1797⟩,Z2375⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2641 u116 116) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z930,(R (R Z3235 u61 61) u64 64),Z930,Z930⟩,⟨Z1431,Z3861,Z1431,Z1431⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z4102 u127 127),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨Z159,Z2799,Z159,Z159⟩,⟨(R Z1039 u116 116),Z3433,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1519,Z3957,Z1519,Z1519⟩,Z2058⟩,⟨⟨Z475,(R Z2908 u116 116),Z475,Z475⟩,⟨(R u85 Z1166 85),Z3615,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z4018 u91 91),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u108 Z2269 108)⟩,⟨⟨Z722,(R u121 Z3138 121),Z722,Z722⟩,⟨Z1219,Z3710,Z1219,Z1219⟩,⟨Z1813,(R Z4056 u91 91),Z1813,Z1813⟩,Z2388⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2666,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z983 u91 91),(R Z3314 u127 127),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1440,Z3880,Z1440,Z1440⟩,⟨(R u101 Z1936 101),(R Z4132 u127 127),(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z334,Z2839,Z334,Z334⟩,⟨(R u85 Z1060 85),Z3439,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1543,Z3971,Z1543,Z1543⟩,(R (R (R Z2138 u41 41) u44 44) u58 58)⟩,⟨⟨Z512,(R u121 Z2943 121),Z512,Z512⟩,⟨(R u85 Z1171 85),Z3620,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4034 u91 91),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2329⟩,⟨⟨Z817,(R (R (R Z3179 u58 58) u61 61) u64 64),Z817,Z817⟩,⟨(R Z1282 u91 91),Z3759,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z1840 u44 44),(R Z4061 u91 91),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R Z2429 u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2753,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1014 u28 28),Z3325,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u85 Z1493 85),Z3903,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z1958,(R Z4160 u127 127),Z1958,Z1958⟩⟩,⟨⟨(R u65 Z449 65),(R Z2880 u64 64),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u21 Z1078 21),Z3515,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1554,Z3994,Z1554,Z1554⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨Z520,(R u59 (R u57 Z3010 57) 59),Z520,Z520⟩,⟨Z1193,Z3658,Z1193,Z1193⟩,⟨Z1712,Z4046,Z1712,Z1712⟩,Z2342⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z3188,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1316,Z3764,Z1316,Z1316⟩,⟨(R u108 Z1846 108),Z4067,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2355500 ok2355500)
