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
private def s2598598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 57349) (lf 57349)) (lf 10773096719422698307588) (lf 1728707) (lf 15839543460)) (node (node (lf 110512261111943) (lf 10200989720) (lf 110512261111943) (lf 110512261111943)) (lf 12685025453) (lf 7315529805) (lf 13577312605488510795824)) (node (node (lf 46732801122309) (lf 15435874339) (lf 46732801122309) (lf 46732801122309)) (lf 1482805) (lf 8855446076609772716176) (lf 17249050865)) (node (node (lf 120409073885339) (lf 13422362691) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 68725718605909) (lf 3178789))) (node (node (node (lf 4630585349) (lf 3244397) (lf 4630585349) (lf 4630585349)) (lf 56628540153895) (lf 56630151028807) (lf 66527500755017)) (node (node (lf 112709673787525) (lf 10940022812) (lf 112709673787525) (lf 112709673787525)) (lf 7449468967) (lf 8707854109071898083468) (lf 1859763)) (node (node (lf 7822122132367603810436) (lf 109962437656616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846776247694688404) (lf 14832804051) (lf 141303956119745)) (node (node (lf 8117414157133615890572) (lf 16913031292) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9298023808194401697964) (lf 139103322218701) (lf 3211569))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (lf 10920940892388331913224) (lf 40136939708425) (lf 68727060930605)) (node (node (lf 10035389073414974177288) (lf 92369580261406) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 62125695688745) (lf 16040714383) (lf 2056411)) (node (node (lf 118207768879251) (lf 123157382692916) (lf 118207768879251) (lf 118207768879251)) (lf 1116998273120764072) (lf 16711868629) (lf 3482023)) (node (node (lf 8191210140627843104918) (lf 138552693194836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691307167) (lf 53332690001951) (lf 3277119))) (node (node (node (lf 1122313) (lf 98965710602256) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 936859236700815496) (lf 13503516619794991923246)) (node (node (lf 10403111059) (lf 12080021539) (lf 10403111059) (lf 10403111059)) (lf 132503030849681) (lf 114912858284177) (lf 1153060609606779068)) (node (node (lf 12416393367) (lf 1925174) (lf 12416393367) (lf 12416393367)) (lf 1548349) (lf 1117015867118911640) (lf 3277079)) (node (node (lf 123705863938193) (lf 131956831289446) (lf 123705863938193) (lf 123705863938193)) (lf 141300197744817) (lf 8265145767599913156766) (lf 3424585)))) (node (node (node (node (lf 1335429) (lf 3293533) (lf 1335429) (lf 1335429)) (lf 99517145063557) (lf 46734143692805) (lf 1892455)) (node (node (lf 92919001325701) (lf 109961363914776) (lf 92919001325701) (lf 92919001325701)) (lf 11611185293) (lf 5167947789) (lf 132507192107185)) (node (node (lf 99516339626131) (lf 1925283) (lf 99516339626131) (lf 99516339626131)) (lf 169328817643540) (lf 14698602707) (lf 17249018081)) (node (node (lf 33537050976269) (lf 14362001475) (lf 33537050976269) (lf 33537050976269)) (lf 139100906021021) (lf 68725987057741) (lf 3227943))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (lf 96218610196615) (lf 118211393167559) (lf 66528037642281)) (node (node (lf 112710479093893) (lf 105563585773596) (lf 112710479093893) (lf 112710479093893)) (lf 11879702671) (lf 5436465167) (lf 991319)) (node (node (lf 30238247673875) (lf 126455112319016) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973036613654) (lf 14295802005) (lf 3187075)) (node (node (lf 10551816850382935736334) (lf 126457259802696) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 35738356244511) (lf 121510330736797) (lf 3473717))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 101716705222821) (lf 12101532530700077023300) (lf 16175177933)) (node (node (lf 7674566190327676371080) (lf 13087522846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695672361) (lf 62127843434569) (lf 68726792364093)) (node (node (lf 118208171532435) (lf 131953475846196) (lf 118208171532435) (lf 118208171532435)) (lf 4228358203) (lf 15101255833) (lf 3383707)) (node (node (lf 88521357631641) (lf 15772336214) (lf 88521357631641) (lf 88521357631641)) (lf 12819226783) (lf 15101321435) (lf 3440961))) (node (node (node (lf 22541666164741) (lf 116557896908816) (lf 22541666164741) (lf 22541666164741)) (lf 1532079) (lf 1695949) (lf 16175194319)) (node (node (lf 1220629) (lf 12885426211) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 132505178579145) (lf 17248936159)) (node (node (lf 10805780617) (lf 12885450816) (lf 10805780617) (lf 10805780617)) (lf 68723570860085) (lf 6376087579) (lf 3473689)) (node (node (lf 8264866511433774596240) (lf 16108052592) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 141300197695665) (lf 1585320401457348688) (lf 3162443)))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (lf 12148121765) (lf 14295834821) (lf 130857387704518)) (node (node (lf 110512261243017) (lf 126454038577176) (lf 110512261243017) (lf 110512261243017)) (lf 15906218125) (lf 15906513101) (lf 1085498367919390896)) (node (node (lf 99516339658901) (lf 16644333688) (lf 99516339658901) (lf 99516339658901)) (lf 101716973740197) (lf 1744981) (lf 17248821441)) (node (node (lf 86322065875085) (lf 15435874371) (lf 86322065875085) (lf 86322065875085)) (lf 106115557073053) (lf 68725718556701) (lf 3457321))) (node (node (node (lf 11074084997) (lf 3441009) (lf 11074084997) (lf 11074084997)) (lf 783718705347707014) (lf 118210990497927) (lf 893035)) (node (node (lf 87420906365063) (lf 117658213859356) (lf 87420906365063) (lf 87420906365063)) (lf 16040452263) (lf 14027448519) (lf 712759)) (node (node (lf 47830836387863) (lf 138549740404776) (lf 47830836387863) (lf 47830836387863)) (lf 101716973658265) (lf 14967038163) (lf 3260675)) (node (node (lf 105014166282395) (lf 138551887888456) (lf 105014166282395) (lf 105014166282395)) (lf 34638576148511) (lf 8265136760400524181660) (lf 3408183))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (lf 828759099802173604) (lf 12101532530700077006856) (lf 132507057627309)) (node (node (lf 7674638256168252833928) (lf 123155906297886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695639569) (lf 62128917192781) (lf 1711436585126035516)) (node (node (lf 1253401) (lf 548918) (lf 1253401) (lf 1253401)) (lf 12685107355) (lf 15101239497) (lf 3326221)) (node (node (lf 88521357598865) (lf 126458870415456) (lf 88521357598865) (lf 88521357598865)) (lf 1441187619047702576) (lf 15101321375) (lf 3547567))) (node (node (node (lf 40134926016521) (lf 136349106503696) (lf 40134926016521) (lf 40134926016521)) (lf 4094042157) (lf 1695939) (lf 131407143362735)) (node (node (lf 46732801122323) (lf 13422362659) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607913) (lf 132505178579089) (lf 16846282943)) (node (node (lf 1269787) (lf 117660629778496) (lf 1269787) (lf 1269787)) (lf 68723839311925) (lf 14967070931) (lf 3277083)) (node (node (lf 1351843) (lf 16913358972) (lf 1351843) (lf 1351843)) (lf 9445602264933595480224) (lf 15101305041) (lf 3293515)))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 14295801989) (lf 1071983720075411622)) (node (node (lf 9887797121271134814221) (lf 136349643374616) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 4228259887) (lf 13758931085) (lf 2056419)) (node (node (lf 99516339626117) (lf 11274731560) (lf 99516339626117) (lf 99516339626117)) (lf 103915996881045) (lf 186923151433748) (lf 141304224686305)) (node (node (lf 8117288054694580748428) (lf 16107724912) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100905971885) (lf 123709890977949) (lf 3244331))) (node (node (node (lf 11074183301) (lf 3539313) (lf 11074183301) (lf 11074183301)) (lf 10920688686960707141640) (lf 127008023044231) (lf 1925347)) (node (node (lf 96217938911367) (lf 136349911810076) (lf 96217938911367) (lf 96217938911367)) (lf 8781505959783715618958) (lf 14966972615) (lf 17181909176)) (node (node (lf 30238650327059) (lf 13087703092) (lf 30238650327059) (lf 30238650327059)) (lf 136902151184553) (lf 14430036119) (lf 3350935)) (node (node (lf 122608365592731) (lf 14227955796) (lf 122608365592731) (lf 122608365592731)) (lf 11732417495893667069982) (lf 1826911) (lf 3178813))) (node (node (node (lf 11208417415) (lf 83572547584016) (lf 11208417415) (lf 11208417415)) (lf 828759099802157192) (lf 13490512009) (lf 139104127393965)) (node (node (lf 10134659219) (lf 136350046027806) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 62128917192721) (lf 141304224653533)) (node (node (lf 153933305790472) (lf 14362001462) (lf 153933305790472) (lf 153933305790472)) (lf 16845889723) (lf 16711950537) (lf 3391763)) (node (node (lf 123708011454623) (lf 136354475212896) (lf 123708011454623) (lf 123708011454623)) (lf 175926223011888) (lf 14967038159) (lf 3293509))) (node (node (node (lf 84122371432583) (lf 10200834072) (lf 84122371432583) (lf 84122371432583)) (lf 3020201997) (lf 1053962173398220994) (lf 62129722695761)) (node (node (lf 29138736029701) (lf 14362001443) (lf 29138736029701) (lf 29138736029701)) (lf 12550840499) (lf 8855446076609906966728) (lf 140754267390142)) (node (node (lf 102815008792731) (lf 15772155968) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810925) (lf 1810525) (lf 3490077)) (node (lf 1351717) (lf 565315) (lf 9445746397716005126304) (lf 3391829))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10773132750418740527108) (lf 1859779) (lf 15168209060)) (node (node (lf 84122371432581) (lf 105563317338136) (lf 84122371432581) (lf 84122371432581)) (lf 11879686285) (lf 5436448781) (lf 13577312605488242360368)) (node (node (lf 83418980840616371454885892) (lf 15436374118) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 33538661720085) (lf 14430150867) (lf 17249050849)) (node (node (lf 981886983818403986) (lf 13423370312) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472891) (lf 53332555767885) (lf 3227941))) (node (node (node (lf 2483134469) (lf 3309933) (lf 2483134469) (lf 2483134469)) (lf 56627600613383) (lf 43435608825863) (lf 66527500754985)) (node (node (lf 95118293082253) (lf 92369446043676) (lf 95118293082253) (lf 95118293082253)) (lf 4228243471) (lf 1695823) (lf 1728691)) (node (node (lf 7822230218758660702340) (lf 116559507521576) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 846777897163456660) (lf 14295916741) (lf 141303419248833)) (node (node (lf 1302559) (lf 116561655005256) (lf 1302559) (lf 1302559)) (lf 9298023808194401632412) (lf 123709890863261) (lf 3375413))) (node (node (node (lf 1543577607) (lf 3473785) (lf 1543577607) (lf 1543577607)) (lf 101716168335525) (lf 44535120453641) (lf 13429734148749316948012)) (node (node (lf 10035389090457605750792) (lf 98966650126366) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 35737416622097) (lf 8781650092566125265038) (lf 2056379)) (node (node (lf 87421443301511) (lf 126455917625396) (lf 87421443301511) (lf 87421443301511)) (lf 1116994424494424216) (lf 14430150809) (lf 3514795)) (node (node (lf 8191210140627843104910) (lf 123159664394326) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12953575599) (lf 53332689936415) (lf 3350935))) (node (node (node (lf 22541666164743) (lf 9664118800) (lf 22541666164743) (lf 22541666164743)) (lf 1433773) (lf 745549) (lf 16175194343)) (node (node (lf 12013756563) (lf 12080930868) (lf 12013756563) (lf 12013756563)) (lf 106114751766697) (lf 132506252353743) (lf 1139548160517701820)) (node (node (lf 10805780629) (lf 16107044918) (lf 10805780629) (lf 10805780629)) (lf 35738222026805) (lf 1794139) (lf 3375385)) (node (node (lf 123708011454621) (lf 136354877866086) (lf 123708011454621) (lf 123708011454621)) (lf 106115557171361) (lf 1843297) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3211615) (lf 1597573) (lf 1597573)) (lf 12148088997) (lf 11953832472922519257092) (lf 61029808136231)) (node (node (lf 110512261111941) (lf 116558433779736) (lf 110512261111941) (lf 110512261111941)) (lf 15906218149) (lf 7315628109) (lf 141303419347121)) (node (node (lf 117108525670547) (lf 16107044899) (lf 117108525670547) (lf 117108525670547)) (lf 169328347742228) (lf 14430134419) (lf 17249018049)) (node (node (lf 10478164998020038606868) (lf 14362894422) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 106115557138605) (lf 53332555702301) (lf 3309863))) (node (node (node (lf 78582687194285503361908741) (lf 3309935) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005338443943) (lf 127007486189767) (lf 62129453998121)) (node (node (lf 112711552966797) (lf 13087506460) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 6375989319) (lf 991287)) (node (node (lf 47830433718291) (lf 11275165736) (lf 47830433718291) (lf 47830433718291)) (lf 106115288703145) (lf 990909030104334484) (lf 3195139)) (node (node (lf 10551960965571011592206) (lf 13422649416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 35738356211759) (lf 139103053717661) (lf 3506485))) (node (node (node (lf 79187223900077411688054791) (lf 3219847) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 97318121808009) (lf 12101424440460528091144) (lf 16175177901)) (node (node (lf 7674638247921714299016) (lf 109961766567966) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446957) (lf 62128917192783) (lf 208915598770268)) (node (node (lf 118208171532423) (lf 136351522422836) (lf 118208171532423) (lf 118208171532423)) (lf 4228341787) (lf 16711868617) (lf 3178761)) (node (node (lf 88521357631633) (lf 131955757547606) (lf 88521357631633) (lf 88521357631633)) (lf 864796144299262110) (lf 123710025195679) (lf 3473729))) (node (node (node (lf 40133852209157) (lf 117657408552976) (lf 40133852209157) (lf 40133852209157)) (lf 1053944579064430754) (lf 1679555) (lf 16175194287)) (node (node (lf 15944596496403) (lf 12886237248) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607917) (lf 114912724066449) (lf 17248936127)) (node (node (lf 12416458905) (lf 13087801408) (lf 12416458905) (lf 12416458905)) (lf 68723570860061) (lf 14967087323) (lf 3490073)) (node (node (lf 1335331) (lf 16643981419) (lf 1335331) (lf 1335331)) (lf 7121298999747529801888) (lf 193520556818524) (lf 3195211)))) (node (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (lf 11611185285) (lf 13490495621) (lf 130857387704486)) (node (node (lf 7379454313395251101828) (lf 10201423896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707709976289488437388) (lf 14027432077) (lf 9445818464107209818288)) (node (node (lf 117108525703317) (lf 16912449571) (lf 117108525703317) (lf 117108525703317)) (lf 99517816152213) (lf 51132995510293) (lf 141304224751857)) (node (node (lf 103914386186389) (lf 15436636262) (lf 103914386186389) (lf 103914386186389)) (lf 139101174472877) (lf 105181121531399715726917660) (lf 3506473))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (lf 1035923583015338118) (lf 127007083520135) (lf 909419)) (node (node (lf 113809185431687) (lf 123155772080156) (lf 113809185431687) (lf 113809185431687)) (lf 12819226767) (lf 14966989007) (lf 2039929)) (node (node (lf 30238247673863) (lf 12080037940) (lf 30238247673863) (lf 30238247673863)) (lf 136901614280873) (lf 14430134471) (lf 3293443)) (node (node (lf 122606352326811) (lf 117661971955796) (lf 122606352326811) (lf 122606352326811)) (lf 34638307647519) (lf 9298167940976811344028) (lf 3473719))) (node (node (node (lf 13355786375) (lf 3506557) (lf 13355786375) (lf 13355786375)) (lf 792726454291169416) (lf 114912455614661) (lf 16980484301)) (node (node (lf 1543675923) (lf 126454441230366) (lf 1543675923) (lf 1543675923)) (lf 62126769446929) (lf 62128917192777) (lf 1711436585126035516)) (node (node (lf 13745439023113) (lf 1597494) (lf 13745439023113) (lf 13745439023113)) (lf 16845873339) (lf 16711950549) (lf 3457297)) (node (node (lf 106113677910169) (lf 15033262176) (lf 106113677910169) (lf 106113677910169)) (lf 175926223028284) (lf 14967070935) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 138548129792016) (lf 40134926082057) (lf 40134926082057)) (lf 3288702989) (lf 1794255) (lf 16040714415)) (node (node (lf 15944596496389) (lf 13423108168) (lf 15944596496389) (lf 15944596496389)) (lf 132503030800529) (lf 132506252353737) (lf 16040845503)) (node (node (lf 10404369013426366930962) (lf 123158187999296) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738221912093) (lf 14967070875) (lf 3293467)) (node (node (lf 1368227) (lf 136355548954736) (lf 1368227) (lf 1368227)) (lf 9445602264933327044768) (lf 17248821469) (lf 3342667)))) (node (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (lf 30239724216359) (lf 7822338331541218279556) (lf 66528037642343)) (node (node (lf 9887797121271134789636) (lf 138548666662936) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288719375) (lf 15906611405) (lf 2056403)) (node (node (lf 117108525670533) (lf 105564391079976) (lf 117108525670533) (lf 117108525670533)) (lf 846777897163571364) (lf 186922681532436) (lf 141304224686273)) (node (node (lf 8117414157133615939732) (lf 16643981379) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905971869) (lf 139103053766869) (lf 3260715))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929636) (lf 7896134315035445444742) (lf 2056427)) (node (node (lf 113810124955783) (lf 138548935098396) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 16040714439) (lf 2072827)) (node (node (lf 30238650327047) (lf 109963242962996) (lf 30238650327047) (lf 30238650327047)) (lf 136902151184537) (lf 999917328870719638) (lf 3416479)) (node (node (lf 105014031999119) (lf 15772319828) (lf 105014031999119) (lf 105014031999119)) (lf 11732412989545260630046) (lf 53332690034775) (lf 3309885))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 385069) (lf 14027399365) (lf 9298240007368015970476)) (node (node (lf 10403094675) (lf 138549069316126) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 101553310987325458780586000) (lf 141304224653501)) (node (node (lf 153933305774088) (lf 15033172022) (lf 153933305774088) (lf 153933305774088)) (lf 12550824091) (lf 16711950489) (lf 3277077)) (node (node (lf 88521223381137) (lf 138553498501216) (lf 88521223381137) (lf 88521223381137)) (lf 106115691421881) (lf 122609976598687) (lf 3342661))) (node (node (node (lf 92918464454791) (lf 10939990040) (lf 92918464454791) (lf 92918464454791)) (lf 7315234853) (lf 1679437) (lf 13577312605488510992464)) (node (node (lf 46730922074117) (lf 14362632278) (lf 46730922074117) (lf 46730922074117)) (lf 12148170899) (lf 8265082710607389065360) (lf 140753462083774)) (node (node (lf 120407194837147) (lf 131954281152576) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810909) (lf 53332555817045) (lf 3522845)) (node (lf 29140078370853) (lf 581699) (lf 1892579) (lf 3424597))))) (node (node (node (node (node (lf 1106053) (lf 3178845) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 1613893) (lf 129757540286628)) (node (node (lf 92918464454789) (lf 10201096216) (lf 92918464454789) (lf 92918464454789)) (lf 15906250925) (lf 6241755205) (lf 13577312604388730732592)) (node (node (lf 86321931657363) (lf 1925155) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136010772) (lf 14698586323) (lf 17249050817)) (node (node (lf 981886983952621714) (lf 14227767363) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916399665309) (lf 68725987057749) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (lf 88859811084653856798556166) (lf 47833655336967) (lf 57731273269289)) (node (node (lf 112710479126669) (lf 98966515908636) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 6376005711) (lf 137454121795762)) (node (node (lf 1237015) (lf 117659019165736) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 14295916693) (lf 9482761497348356702400)) (node (node (lf 34636696870935) (lf 117661166649416) (lf 34636696870935) (lf 34636696870935)) (lf 1564735) (lf 139103322218653) (lf 3391797))) (node (node (node (lf 4764803079) (lf 3506553) (lf 4764803079) (lf 4764803079)) (lf 92919941079177) (lf 44535120437257) (lf 13429788191944845393964)) (node (node (lf 10035389090457605734408) (lf 10603642910) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 62126769446959) (lf 1712209) (lf 16846119099)) (node (node (lf 118208171548823) (lf 12080472116) (lf 118208171548823) (lf 118208171548823)) (lf 1116998273120665752) (lf 15101255881) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 126458199326806) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12953575583) (lf 12913148743045081579550) (lf 3375425))) (node (node (node (lf 40133852209159) (lf 105562780467216) (lf 40133852209159) (lf 40133852209159)) (lf 1417379) (lf 745551) (lf 132507192058063)) (node (node (lf 14161240211) (lf 442403) (lf 14161240211) (lf 14161240211)) (lf 97318390276241) (lf 123709085573265) (lf 1153060608667254972)) (node (node (lf 101715094446217) (lf 16643981366) (lf 101715094446217) (lf 101715094446217)) (lf 35738222026781) (lf 6376104027) (lf 3408153)) (node (node (lf 106113677861009) (lf 138553901154406) (lf 106113677861009) (lf 106113677861009)) (lf 141300197728433) (lf 53332690051153) (lf 3490121)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (lf 11342749829) (lf 11953868503918561476612) (lf 127008828350631)) (node (node (lf 92919001391241) (lf 117657945423896) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 14027432133) (lf 1153054011731837136)) (node (node (lf 117110136283283) (lf 16107462768) (lf 117110136283283) (lf 117110136283283)) (lf 1387141674136010772) (lf 14698569875) (lf 17248952545)) (node (node (lf 10478164998020038557708) (lf 15033172035) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 106115557138589) (lf 68725987057693) (lf 3408169))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (lf 127004935774343) (lf 113812943986823) (lf 66527500509225)) (node (node (lf 1171471) (lf 109961632350236) (lf 1171471) (lf 1171471)) (lf 12819226791) (lf 7449731143) (lf 843863)) (node (node (lf 17044108140551) (lf 131952670539816) (lf 17044108140551) (lf 17044108140551)) (lf 106115288703129) (lf 1761367) (lf 3227907)) (node (node (lf 10551960982613777399822) (lf 131954818023496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 35738356211743) (lf 139103053652125) (lf 3522869))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (lf 101716168319113) (lf 12101532526851584983048) (lf 139104396091597)) (node (node (lf 7674638256168252850316) (lf 116558836432926) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416572945) (lf 53331750395977) (lf 208915598770236)) (node (node (lf 711652314142883974) (lf 138550545711156) (lf 711652314142883974) (lf 711652314142883974)) (lf 12819341499) (lf 14430052505) (lf 3211529)) (node (node (lf 106113677910173) (lf 136353804124246) (lf 106113677910173) (lf 106113677910173)) (lf 1581121) (lf 15101321431) (lf 3506497))) (node (node (node (lf 22541666230281) (lf 123154966773776) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 1794253) (lf 16040911055)) (node (node (lf 29138736029715) (lf 1335363) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833297) (lf 132506252353741) (lf 17248805055)) (node (node (lf 12416393353) (lf 109964048269376) (lf 12416393353) (lf 12416393353)) (lf 35738221977645) (lf 14832853203) (lf 3522841)) (node (node (lf 303139) (lf 16644923512) (lf 303139) (lf 303139)) (lf 9445602264933595545776) (lf 193520556818512) (lf 3244363)))) (node (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (lf 12148056197) (lf 14295867589) (lf 127008761233574)) (node (node (lf 7379454317793297612932) (lf 15771828248) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1433647) (lf 14832738501) (lf 1153054011731607728)) (node (node (lf 99516071190661) (lf 16912769148) (lf 99516071190661) (lf 99516071190661)) (lf 103916265447589) (lf 186923151433796) (lf 141304224751841)) (node (node (lf 121506572230805) (lf 1597547) (lf 121506572230805) (lf 121506572230805)) (lf 139101174472861) (lf 105181121517887267174711324) (lf 3522857))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (lf 1384489) (lf 127008023109831) (lf 1941739)) (node (node (lf 96217938927759) (lf 126454307012636) (lf 96217938927759) (lf 96217938927759)) (lf 16040583343) (lf 16040730831) (lf 25233924200)) (node (node (lf 47830433718279) (lf 105565196386356) (lf 47830433718279) (lf 47830433718279)) (lf 136901614280857) (lf 14967038151) (lf 3318163)) (node (node (lf 105014166282391) (lf 123159530176596) (lf 105014166282391) (lf 105014166282391)) (lf 11732417495893935570990) (lf 9298167940976811278492) (lf 3506487))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (lf 828755251310133384) (lf 13490512069) (lf 16980484269)) (node (node (lf 1812127763) (lf 10604077086) (lf 1812127763) (lf 1812127763)) (lf 91882494582086001678942224) (lf 53331750363153) (lf 139105067180253)) (node (node (lf 153933305790484) (lf 13422362678) (lf 153933305790484) (lf 153933305790484)) (lf 12819325107) (lf 16711852233) (lf 3490065)) (node (node (lf 106113677910161) (lf 15772418144) (lf 106113677910161) (lf 106113677910161)) (lf 1441187619047702576) (lf 122610245099679) (lf 3227973))) (node (node (node (lf 79790579942186610048679940) (lf 85772107743256) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315267629) (lf 1925327) (lf 8855513644349823500462)) (node (node (lf 29139004497941) (lf 14227767331) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607889) (lf 132505178546321) (lf 140754267521246)) (node (node (lf 10404369013426501148690) (lf 126456722931776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723839311917) (lf 14698569883) (lf 3391773)) (node (node (lf 1466531) (lf 138554572243056) (lf 1466531) (lf 1466531)) (lf 9445602263833815416992) (lf 15101304993) (lf 3178833)))) (node (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (lf 56628003282983) (lf 1630279) (lf 62129454243913)) (node (node (lf 86321394720901) (lf 86871887822876) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 14832738445) (lf 2056371)) (node (node (lf 117110136348821) (lf 11274838056) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163571348) (lf 1531274456545656852) (lf 141304224555201)) (node (node (lf 8117414157133615939724) (lf 16644595832) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905906333) (lf 121510733455517) (lf 3309867))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (lf 10920940888539839889416) (lf 8486430125394151096454) (lf 1941613)) (node (node (lf 927837190414786694) (lf 10603487262) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416622121) (lf 13893165199) (lf 16980599003)) (node (node (lf 84023517546408279781031942) (lf 116560312827956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 136901614182553) (lf 15101255893) (lf 3449251)) (node (node (lf 7010483411371519295630) (lf 131955623329876) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115691405471) (lf 53332690034719) (lf 3162431))) (node (node (node (lf 13356032135) (lf 86871082516496) (lf 13356032135) (lf 13356032135)) (lf 483373) (lf 13490495625) (lf 1957999)) (node (node (lf 12013707411) (lf 11274616867) (lf 12013707411) (lf 12013707411)) (lf 106114751783057) (lf 101553901283135817486237712) (lf 1153060609606910172)) (node (node (lf 10268893333) (lf 15435874358) (lf 10268893333) (lf 10268893333)) (lf 16845856923) (lf 16711753881) (lf 3326229)) (node (node (lf 106113677893785) (lf 15435915366) (lf 106113677893785) (lf 106113677893785)) (lf 106115691421857) (lf 14967038111) (lf 3227975))) (node (node (node (lf 110510650499207) (lf 92369177608216) (lf 110510650499207) (lf 110510650499207)) (lf 7315365933) (lf 5436448837) (lf 13577312605488510992432)) (node (node (lf 46732801155093) (lf 15033172003) (lf 46732801155093) (lf 46732801155093)) (lf 12550824083) (lf 8855378520966094717072) (lf 137454927200446)) (node (node (lf 102814874558611) (lf 136352327729216) (lf 102814874558611) (lf 102814874558611)) (lf 95507501207548606221221916) (lf 68725987057755) (lf 3359007)) (node (lf 29139809902597) (lf 1614019) (lf 15906414757) (lf 3473749))))) (node (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (lf 11611218085) (lf 46734412161093) (lf 15839297700)) (node (node (lf 110510650499205) (lf 13087473688) (lf 110510650499205) (lf 110510650499205)) (lf 12684992677) (lf 7315497029) (lf 141303419363565)) (node (node (lf 99516071190675) (lf 1335403) (lf 99516071190675) (lf 99516071190675)) (lf 169328817643556) (lf 14295916691) (lf 17249018097)) (node (node (lf 1286173) (lf 14228676692) (lf 1286173) (lf 1286173)) (lf 139100906021045) (lf 53332555767837) (lf 3326245))) (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (lf 88859811120685952352403462) (lf 98531217821735768159698950) (lf 66528037642313)) (node (node (lf 95118293049477) (lf 10469425180) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 7449747535) (lf 991335)) (node (node (lf 17044108140563) (lf 123156577386536) (lf 17044108140563) (lf 17044108140563)) (lf 4228309015) (lf 14832804037) (lf 3162371)) (node (node (lf 52231030431767) (lf 123158724870216) (lf 52231030431767) (lf 52231030431767)) (lf 35738356244535) (lf 139103053717709) (lf 3424565))) (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (lf 101716705222823) (lf 57729259970569) (lf 16980517101)) (node (node (lf 6493974569610265067656) (lf 105563719991326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416605737) (lf 53331750412361) (lf 2072701)) (node (node (lf 118207768879239) (lf 15772057652) (lf 118207768879239) (lf 118207768879239)) (lf 1531963) (lf 16711950551) (lf 3358983)) (node (node (lf 8191210140077751713934) (lf 14362173526) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12819325087) (lf 123710025195735) (lf 3408193))) (node (node (node (lf 40134925950983) (lf 109960827043856) (lf 40134925950983) (lf 40134925950983)) (lf 1532077) (lf 12175328519692063703106) (lf 132507192058031)) (node (node (lf 7748434236364146507923) (lf 1335350) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833321) (lf 132505178595473) (lf 17249034479)) (node (node (lf 12416393365) (lf 16912449590) (lf 12416393365) (lf 12416393365)) (lf 68723839311931) (lf 6241869851) (lf 3424537)) (node (node (lf 123708011454609) (lf 16107044971) (lf 123708011454609) (lf 123708011454609)) (lf 141300197728417) (lf 1585320401457348688) (lf 3539273)))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (lf 99517413499013) (lf 13758963909) (lf 131407143297191)) (node (node (lf 110512261177481) (lf 123155503644696) (lf 110512261177481) (lf 110512261177481)) (lf 15906349229) (lf 14832771277) (lf 1153054011731837104)) (node (node (lf 86321931657349) (lf 16643981347) (lf 86321931657349) (lf 86321931657349)) (lf 1387141674136010772) (lf 8043744303020015894674) (lf 17248952513)) (node (node (lf 88521223397525) (lf 15033983072) (lf 88521223397525) (lf 88521223397525)) (lf 139101174472885) (lf 68725718556749) (lf 3424553))) (node (node (node (lf 10000343173) (lf 3408241) (lf 10000343173) (lf 10000343173)) (lf 127005338427527) (lf 127008023060679) (lf 13282196226605860044840)) (node (node (lf 17043571204103) (lf 116558702215196) (lf 17043571204103) (lf 17043571204103)) (lf 11745419407) (lf 7449862223) (lf 843831)) (node (node (lf 30238650343447) (lf 136350717116456) (lf 30238650343447) (lf 30238650343447)) (lf 136902151184565) (lf 1540282755446259734) (lf 3252619)) (node (node (lf 10551960982613777367054) (lf 136352864600136) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 35738356146207) (lf 9298167940976811344076) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (lf 6789194545579406164104) (lf 12101532530700077023240) (lf 139104396091565)) (node (node (lf 7674638256168252850312) (lf 117658348077086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446953) (lf 62127843418185) (lf 208915598639164)) (node (node (lf 963853893275631750) (lf 12885426230) (lf 963853893275631750) (lf 963853893275631750)) (lf 12685107379) (lf 16711868569) (lf 3293453)) (node (node (lf 123705863954589) (lf 138552827412566) (lf 123705863954589) (lf 123705863954589)) (lf 35738356260913) (lf 15101321423) (lf 3522881))) (node (node (node (lf 40133852274697) (lf 131951059927056) (lf 40133852274697) (lf 40133852274697)) (lf 3288703013) (lf 1925325) (lf 16040911023)) (node (node (lf 46730922074131) (lf 1597603) (lf 46730922074131) (lf 46730922074131)) (lf 106114751733905) (lf 123709085556881) (lf 16846282975)) (node (node (lf 6789122479188201341064) (lf 116561118134336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738221977629) (lf 14832853147) (lf 3244315)) (node (node (lf 319523) (lf 16912449643) (lf 319523) (lf 319523)) (lf 9445602264933595545760) (lf 193520556802128) (lf 3260747)))) (node (node (node (node (lf 873787397950718084) (lf 3490145) (lf 873787397950718084) (lf 873787397950718084)) (lf 6641602578041397330052) (lf 13758931077) (lf 130857387475110)) (node (node (lf 9887797121270329483268) (lf 131951596797976) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 15906480325) (lf 1153054011597390000)) (node (node (lf 117110136316053) (lf 98967321215016) (lf 117110136316053) (lf 117110136316053)) (lf 101716973625493) (lf 1531274456545656852) (lf 141304224751809)) (node (node (lf 6936696433977169445004) (lf 16107044931) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103915996946589) (lf 139103322218715) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3506545) (lf 13221601413) (lf 13221601413)) (lf 26940786647049) (lf 118211393151111) (lf 1958123)) (node (node (lf 113810124972175) (lf 131951865233436) (lf 113810124972175) (lf 113810124972175)) (lf 16040452239) (lf 14027448463) (lf 17249018041)) (node (node (lf 47832447000599) (lf 12080144436) (lf 47832447000599) (lf 47832447000599)) (lf 106115288604825) (lf 14967038103) (lf 3326211)) (node (node (lf 105014032031887) (lf 126458065109076) (lf 105014032031887) (lf 105014032031887)) (lf 11732417495893935570974) (lf 9298167940976408625308) (lf 3522871))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (lf 828759099802173576) (lf 14027399367) (lf 15906480301)) (node (node (lf 1234000593027235859) (lf 131951999451166) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 106114751783081) (lf 62127843385361) (lf 139105067180221)) (node (node (lf 1261021641035644936) (lf 14227767350) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12819325083) (lf 16711852185) (lf 3522833)) (node (node (lf 123705863954577) (lf 131956428636256) (lf 123705863954577) (lf 123705863954577)) (lf 175926223028272) (lf 14967070879) (lf 3260741))) (node (node (node (lf 79791760605864921497911300) (lf 86871619387416) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009381) (lf 1794243) (lf 1974385)) (node (node (lf 46731190542357) (lf 14228414548) (lf 46731190542357) (lf 46731190542357)) (lf 8855301943827497320616) (lf 132506252353681) (lf 140754267521214)) (node (node (lf 87421711769747) (lf 12885778496) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311901) (lf 9224371956933029675162) (lf 3440925)) (node (node (lf 1859747) (lf 138555109113976) (lf 1859747) (lf 1859747)) (lf 1597507) (lf 17248821409) (lf 3244369)))) (node (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (lf 30239321546759) (lf 47834058006599) (lf 62129454243881)) (node (node (lf 95117487743109) (lf 10469269532) (lf 95117487743109) (lf 95117487743109)) (lf 3154436111) (lf 15906480269) (lf 1859795)) (node (node (lf 117110136283269) (lf 13087604776) (lf 117110136283269) (lf 117110136283269)) (lf 828761849185206420) (lf 1531274456545656852) (lf 141303956250817)) (node (node (lf 8117414155484147122316) (lf 16912449603) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7084401006900703232156) (lf 139103053766813) (lf 3326251))) (node (node (node (lf 7231862348606289805445) (lf 3424633) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929608) (lf 1646665) (lf 68727060930637)) (node (node (lf 927837191354310790) (lf 10940039198) (lf 927837191354310790) (lf 927837191354310790)) (lf 26941189333009) (lf 16040845519) (lf 16980598971)) (node (node (lf 87421443301523) (lf 117659824472116) (lf 87421443301523) (lf 87421443301523)) (lf 864792845361676440) (lf 14430150857) (lf 3457285)) (node (node (lf 8191075032088930599054) (lf 136353669906516) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12953575611) (lf 53332690001999) (lf 3244351))) (node (node (node (lf 7305658333200028598407) (lf 92368640737296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483375) (lf 14027399305) (lf 62129856897071)) (node (node (lf 14161191059) (lf 11275624488) (lf 14161191059) (lf 14161191059)) (lf 132504104607919) (lf 132505178595529) (lf 1153060609606910140)) (node (node (lf 10268893321) (lf 876598) (lf 10268893321) (lf 10268893321)) (lf 9224227824150620029082) (lf 1008923978503880856) (lf 3211543)) (node (node (lf 106113677893777) (lf 15772467302) (lf 106113677893777) (lf 106113677893777)) (lf 106115691389105) (lf 14966972575) (lf 3408201))) (node (node (node (lf 92919001325703) (lf 98966247473176) (lf 92919001325703) (lf 92919001325703)) (lf 11879686309) (lf 6241787981) (lf 111225344864161882050265136)) (node (node (lf 46732801187861) (lf 15033720928) (lf 46732801187861) (lf 46732801187861)) (lf 837768498751226002) (lf 8855446076609906933904) (lf 17249050873)) (node (node (lf 120407060603027) (lf 138551351017536) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187765) (lf 53332555816989) (lf 3522847)) (node (lf 29140078338053) (lf 1630403) (lf 15839543492) (lf 3490133))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27e64ae861b12c5 0x17ac26885bb08cd 0x16ac45c49fb8bde 0x27f61b0836f0dc6) (w 0x1d9c4ffc8411025 0xc8a501c5eb1403 0x281608c820f072e 0x281e08c82090645)) (q (w 0x28261438289032d 0x282e1df83c304d5 0x1d8c3a488030a5d 0x17042974a0d82b2) (w 0x284607e8308941f 0x1eba509c8571005 0x285e3b18a1590ae 0x204450cc84f1099))) (q (q (w 0x17ac50ec6cb1437 0x126424a819e943f 0x18c03480029443 0x289615b80bc9447) (w 0x1bd2513c13702a9 0x191c36e4a298d36 0x612516c6bd1457 0x28be0cc81a106a2)) (q (w 0x1fc43882cd125d 0x1aec36e4a3180f2 0x41c08a80169467 0x4fc0a18016946b) (w 0x28e650c882e946f 0x8ca507c131141d 0xcf448d4a3b855a 0x1bfc5194a3d92fa)))) (q (q (q (w 0x29064a5894d147f 0x290e4a486471299 0x29164de86471381 0xf061de83c104d5) (w 0x1b823bac84f0ee9 0x25f2523c6bb0e0a 0x29264ec88d903b2 0x1dde3d388410eed)) (q (w 0x1f1a182c305031a 0xcec51e4a4b909e 0x1c2c37f897e949b 0x1fae42587ea949f) (w 0x28f45268337125d 0x293635d86e0947b 0x203a528c38f148d 0xcd44974a5390ae))) (q (q (w 0x18f433f4a558662 0x295e42087a68cff 0x29662ee83c50df1 0x293c4fb870512f9) (w 0x297633186f694b7 0x204452fc84f0ff1 0x253c19b891894c3 0x294c4014a639102)) (q (w 0x2996217861494a7 0x1f34533c819102d 0xf54535c5ed14d3 0x29b652587a487ab) (w 0x1cec537c7a50615 0x220c19c889894e3 0x1fea539ca3d10fa 0x214c3674a759082))))) (q (q (q (q (w 0x29e6427881094ef 0x295448b833d1295 0x29ee35d86de94ab 0x293253ec22d00bd) (w 0x28543e24a7f8e06 0x2a0e102826a9503 0x6fa542c2e304d5 0x18f43714a878392)) (q (w 0x191c3724a898af2 0x1de63a187789517 0x119c3ce880d0fe1 0x19ac1354a8d84c2) (w 0xbec18e4a8f8c6e 0x5a549c10d1523 0xbc41f64a95821a 0x2a662188016952f))) (q (q (w 0x1e7e13087390f3d 0x71254dc8110bdd 0x282c1f64a9d878a 0x1b8254fc38f040a) (w 0xe941eb4aa18736 0x24cc19889189547 0x2a9e42787a4954b 0x2676488899d002d)) (q (w 0x2aa62d6864d0dc9 0x1ffc555c8190f55 0x2abe28d830b155b 0x2ac62a6855d1399) (w 0x2ac44d7854f1349 0x2ad653085ee9567 0x147a55bca6d07b1 0x20643ff4ab9956a)))) (q (q (q (w 0x2af637f86b89577 0x2a6255fc3330d71 0xbc412c4a9987fe 0x7c40f982549583) (w 0x2b1631e86e49587 0x1f2441fc841107d 0x2b2652f883c958f 0x11e2565c6bd0aed)) (q (w 0x1e741304acd8b3e 0x1cd613687350f3b 0x2a82567c22d04ad 0x5fc2bb4ad18b4a) (w 0x81412c417f8a1a 0x174454e4ad385c6 0x232400b4a9d83b2 0x51c0a088bf917e))) (q (q (w 0x28dc46748c9828a 0x232646488fb1316 0xfd256ac2f104ad 0x269256bc1dd072a) (w 0x214256cc4350856 0x1b3c1848adb94ae 0x3d42c6837b15bb 0x2b8656d86ce95bf)) (q (w 0x47c54a4ae3861e 0x2a562c686ce823f 0x272a572ca6d0611 0x2b9e1ec82cf0e0e) (w 0x7e4574c63d0c01 0x2a06540832895d7 0x2bb624684910bfd 0xcd44994aef89f2)))))) (q (q (q (q (q (w 0x2bac3424af19102 0x41400b4af38476 0x1c2c4b74af5821e 0x292e525884c95ef) (w 0x2b6c1834af987a6 0x1e3c42087c895b7 0x2bf624b865a95f7 0x1a92208c4110c05)) (q (w 0x1ac44404aff8d8a 0xb3c3158af29603 0x2c044464af389a6 0x119c3f588269607) (w 0x1e3c4198af2904f 0x1f823a0c73d0e82 0x2c164098af39082 0x1aec37a4b07889e))) (q (q (w 0x2c2e03888589613 0xc3cc883b0e59 0x2c3e20285fe961b 0x1f4c2064b118c7a) (w 0x2c4e23387e90e52 0x17fc301828b0cb5 0xa141458258962b 0x5f40cf4b178cb6)) (q (w 0x2c6e1cc826a9633 0x20c458ec8410f1d 0x2c6e1c38b1a963f 0x1b3a590c63d0d99) (w 0x2c9639d8b23909a 0x17bc593ca1b0d9d 0x2a0e541831e9653 0x2c0a595c4191629)))) (q (q (q (w 0x18f42ff4b2d8a82 0x145458886ca965f 0x2cce39d8a9a9663 0x2c542028ab50a29) (w 0x222c44d8585112a 0x1fe442787de966b 0x225c2698b34966f 0x10ec23486ff0e0e)) (q (w 0x183402e83ff0a5a 0x145259ac43f165a 0x21412c4b3994c2 0x5ec2cf85769677) (w 0x2cfe17c826a967b 0x18025a0c6530bfd 0x1afc3524b438ca6 0x84418d4b4585fa))) (q (q (w 0xe241ce826a968f 0x2b362d68acc9693 0x2bf239bc7390e6d 0x96430182850d16) (w 0x1ce6199820b0c02 0x99c17f86c10d49 0x142420d80070cb6 0x2bf639c8479162a)) (q (w 0xd7407380e91571 0x14cc29c82fd0d4a 0x180c1068b4b802e 0x2bf432b849704d6) (w 0x2d3602e81f307fe 0x81c1068b4b04d5 0xffc3838b4d0c02 0x161444a805d03e6))))) (q (q (q (q (w 0x2d2e21f888b1136 0x14525a7cae90d95 0x1f7c5a8c73b0ff2 0x10745a580610896) (w 0x2d2e445889b0b0a 0x1b2c599cb331099 0x2d2c20285ff0c7a 0x2d2e445889b0b0a)) (q (w 0x2d2c2698707112d 0x223421a860d0456 0x7cc1184b4b965a 0x20525aac05d16a7) (w 0x134c2f788130e82 0x1c2c4414741912e 0x161430682190e82 0x1c1c596888b1136))) (q (q (w 0x2cd437f8b4b10fa 0x2cd659786ca8e83 0x2d2e39487d30815 0x2c0a5abc4670fd2) (w 0x1d063a08889085e 0x5c548c1091521 0x1af43524b59940e 0x161c07f851896b7)) (q (w 0x11e432c826a96bb 0x1b9437086bd0d7e 0x180a566cacd1692 0x2d8628a8b5f880a) (w 0xc242f78a790f49 0x1cf43fd8b6094f3 0x180a5b1c6cf10a2 0x2d8a5b2c55f08aa)))) (q (q (q (w 0x90c539887f06e2 0x183435982350666 0x1ae4596888b0b0a 0x1ac44464b2d8e82) (w 0xab437d853516c7 0x1740f988810462 0x2cb63a0860f165a 0x17ac5b3ca6907a5)) (q (w 0x1bd429a8b0296d3 0x2cb444d4b038d76 0x1d0630787411606 0x24cc581c6b1127d) (w 0x2dae53085ea965b 0x1fec39e88510d95 0x18f45b7c51916db 0xfc25b8c5850bfe))) (q (q (w 0x1ac44a74b7386c2 0x2cd25bbc97116eb 0x17ac408873b109a 0x16e429a855f08aa) (w 0x1614288860d0bc6 0xdc457c86ce966b 0x16144bd894915f3 0x29b653683d296f3)) (q (w 0x3f428c4b7b8612 0x214439e87fb16fb 0x2e0626985ee96ff 0x2dfc49f842f1276) (w 0x2d3c426873b1022 0x194423c4b7f8b0a 0xffc34a868f0962 0x2dfc2968b649707))))))) (q (q (q (q (q (q (w 0x90c1238b8316f2 0x8c413583330672 0x1b0c1d282ad0d72 0x1bd437d863b0d82) (w 0x1740f985e3166a 0x14443a0860d0c1e 0x2d9659385ea966b 0x2de634a82850d19)) (q (w 0xab411883390795 0x12e437a86fb0d86 0x26cc35c85550876 0x2dfe02e81f307fe) (w 0x1bd25c1c5350df5 0x2ba43664b858a6a 0xf4c3e3873b109a 0x24f44b78ae986e2))) (q (q (w 0xccc19c82430a82 0x2e0c1d282ad0462 0x2e1e02e81f30d72 0xccc1218ae9127d) (w 0xab41e2823112e2 0x10ec25c86fb074a 0x26cc5bf86b90aaa 0x1740f983ff170e)) (q (w 0x2e1e358893296ff 0x90c5ba8ae995d2 0xab41e282310666 0x10ec25c86fb074a) (w 0x14b402e81f307fe 0x255a5c4c6b916fe 0x2e362aa8b8b8d62 0x183c3068b7f1712)))) (q (q (q (w 0x12e436085e09713 0x17825c7c6fb0dee 0x1bd435284b90ae2 0xce41e5835906aa) (w 0x1ae45c782ad0462 0x178c5bf852d1712 0x1834307805d03e6 0x1b0c1354359966a)) (q (w 0x178652586cc8ae3 0x1f9259ac55512a9 0x2e263c98b7f9032 0x18ac269823f089e) (w 0x1d143b64b8f859e 0xf025c8c15b0edb 0x7341fa83f30722 0x2e5609281589727))) (q (q (w 0x21425cbc0f71149 0x1b2c28b8b9994ea 0x1804301863d080a 0xdc45708a109737) (w 0x1cbc396800295c3 0x2e7e0fc8b9a973b 0x147a5d0c37115b9 0x21443ff86cb1622)) (q (w 0x1e9c3d5873d0e86 0x147e07e8b9f0616 0x1e9e28b8b370895 0x1d042c2860d0a3d) (w 0x280e501815a8a3f 0x7025d1c63d0d95 0xd843674ba582f2 0x2ea60368158974f))))) (q (q (q (q (w 0x214439e87fb0a29 0x2eb62848afe9757 0x1cf42dc88130bd5 0x2ec624386ca975f) (w 0x145a5d9c2bb07ad 0x27fc3c74bb581d2 0x1d143ca49ff8bde 0x1ede3a287b68f2b)) (q (w 0x2ede2f78b050895 0x281c5dcc2fb002d 0x8ac1354a07863a 0x134c315844e9777) (w 0x6725dfc073177b 0x3f41854bc182f2 0x1d163a287ac9787 0x56a3d6cb0d04c1))) (q (q (w 0x125c20d4b0d81ee 0x1ce430086030066 0x2c142f74bc58416 0x1cc2698bb6978f) (w 0x2f264b6891b12f6 0x13545e5c9ff0471 0x1cc5c7886f059a 0x1b426c8bca979b)) (q (w 0x2f344d68867059e 0x134c0378bb69797 0x2f2c490892d10be 0xabc15280cb1792) (w 0x1b0c385870704d6 0x11bc24684990d4a 0x106c04a850b05f6 0x7e41058211002e)))) (q (q (q (w 0x17fc3008405007a 0x8640f9841d07fe 0x134c496446f80ba 0x217e5e585ef1242) (w 0x217c4b68b8112f5 0x124415782a50196 0x1b0c32d826b093e 0x8640f9870b0e0e)) (q (w 0x213439d88110c6a 0x142c17d86a50d96 0x84410a8017012a 0x7cc20e83ff03f2) (w 0x217e31e86c700ba 0x8c413187070cb5 0x2f1442f8603092e 0x7cc1ff846f0c6a))) (q (q (w 0x29ba237c6c700ba 0x2e3c4a4485f81fa 0x2d7a537c073126a 0x217c28b8b5f83f2) (w 0x56a42fc0fd0ff2 0x3f442f873b0eca 0x217e2c2807314de 0x29be48d8ae1122d)) (q (w 0x24ec5dbcae112d9 0x1c2c3838a6f10be 0x1845a6485f8b0a 0x180430184050f4e) (w 0x1a923d3c511083a 0x142c537c6c305fa 0x834103801704d6 0x25ec26987a7169b)))))) (q (q (q (q (q (w 0x25e402e81f307fe 0x3f45db8ae10e0e 0x14623d3c5850d8e 0x20445dbc73b0ff2) (w 0x2f2e2c285ef1793 0x9ac00b83611631 0x83424d849f0da6 0x180c58a863d0516)) (q (w 0x145258cc6c70bfe 0x229458c8bcd880a 0x21345e580e901ee 0x17bc408873b0ff2) (w 0x251c383894909a6 0x7cc1ff87a71276 0x86442f858500ba 0x217c115870b083a))) (q (q (w 0x183410c841d08de 0x10d421785110e82 0x1122237c3590b0a 0x1e6413047a789a6) (w 0x251e3f6846690bf 0x9aa58cc37f04d5 0x281c5e5c397070a 0x2ee25e7c333140f)) (q (w 0x2ee6191831d0412 0x2a0a5e8ca4b0da5 0xd4e31d869d06a6 0x2054419c8351065) (w 0x2f4e2f786851507 0x2f5637f870713e9 0x15da5c2c6bb1709 0x2f5e36085d702f6)))) (q (q (q (w 0x18025ecc073171d 0x11e41358bdb8cae 0x8c436086c30486 0x2e0c29a82ad0dea) (w 0x1740f983ff0d72 0x106c0198afc97bb 0x2bf63008603092e 0x81c00b8a6f04d5)) (q (w 0x14ce2998afd041a 0x1c1c5ec89310456 0x27c45ee8a4f17aa 0x7cc20e83ff1362) (w 0x1834307805d0432 0x2ae24f8c435085e 0x1bfc4f84a6f8b0e 0x213c3b24bdf8a22))) (q (q (w 0xf420d4be18f4a 0x27c45ef8b8497c7 0x22b24f8c5110c1e 0xc404a4bdf81ee) (w 0x2f9e19c86b897cb 0x20d43f14be98e2e 0x2e5a5f5c7690fc7 0x38c17f4b9781fa)) (q (w 0x2fae5f5815a81c7 0x2fb626984d910cd 0x24625f7c09d0341 0x1b8a5f8c94f17b2) (w 0x1f241eb4bf38caa 0x1cc5f58bbc97eb 0x56c50085ee97d7 0x2fe632a860097ef))))) (q (q (q (q (w 0x27c25fdc4050a35 0x1d92237c74108de 0x2f1411849f194be 0x1ca4393800297fb) (w 0x2d661998b588e53 0x259a5ffc1770381 0x300e4e78c018d62 0x20d43c84c0588de)) (q (w 0x1c9a603c7690f23 0x253a393c0031696 0x2b845a5c6b10e16 0x19e42f74c098b0a) (w 0x1cec3c688110476 0x145448c87f9059e 0x180420281f90416 0x258c2c2863d0bfe))) (q (q (w 0x1adc1158a069817 0x4d40ac80631232 0x1fb4397872d0006 0x3ec07b89fb114e) (w 0x146426580e901de 0x1d9440887fb0bde 0x2134428873b0e7a 0x23944b0895103e6)) (q (w 0x258c60586cb12be 0x183402e83ff1266 0x1c1c10c86b10b0a 0x15c631d85708ff7) (w 0xf644fdcb250f8d 0x14644f88154940f 0x1462606c1251817 0x1fec5a54c0f93e2)))) (q (q (q (w 0x30460f68bc28ff7 0x304e36085d70df9 0x2dc23fdcc090ff5 0x18342f1855f08aa) (w 0x2dc62378c050a22 0x2f3e0f98bcf0461 0x8e43c78baf0df9 0x25c23c7c06d059a)) (q (w 0x32c435878f0e16 0xbec0fc8017006a 0x7cc18e83230d3a 0xa9415682af0432) (w 0x213459786d2806b 0x25c457387c70e76 0x115401a8361071a 0xffc2af845708b2))) (q (q (w 0x17fa01ac05d0bc6 0x2134598478f979a 0x5623fcc5850ff2 0x288c0018b2f8266) (w 0x9843cc872f0e5a 0x1f1c573837506ce 0x25c43fc873b0eca 0x8ac4928035065e)) (q (w 0x22c44ac8bcf052a 0x3a407780fb01ee 0x272428f893f16e2 0x1fec4c488f9138e) (w 0x1834307805d07fe 0xd6423785110e82 0x1d9a01acc050b0a 0x1e663e4851f9082)))))))) (q (q (q (q (q (q (q (w 0x1fee1eb87f982aa 0x8e2511c6ff0069 0x1aec37b423983f2 0x2dc611882ad15cf) (w 0x2ebe02e81f3157e 0x1bdc50883a514d9 0x2b3445886bb06de 0x2ebc19f893f0456)) (q (w 0x7cc1ff81371392 0x157c21586b90c1e 0x144423780351446 0x2ebe3a083cd0bc6) (w 0x2dae2c38b6b16b9 0x2b3419988a71266 0x1bd415685b90462 0x2ebc4b086bb0dee))) (q (q (w 0x183c02e81f307fe 0x288c2af842b0d72 0x178c288846f006a 0x25641d28328975f) (w 0x2c225e6c21915ce 0x2ebc5e6852f0b72 0x183c20e87af1006 0x1ebe23780351446)) (q (w 0x17ac5d7c587114d 0x2c2415685b9159a 0xffc0f9896115ce 0x288c2af842b0c1e) (w 0x178c288846f006a 0x2f363d78749101e 0x2b342f585871161 0x2b9c58482ad0b72)))) (q (q (q (w 0xffc35881f31392 0x14442af880f0856 0x1d245e6860f0bc6 0x11bc01a8a230f5e) (w 0x2b365f48b708f5f 0x2dc60f986b112e2 0x2dc44a781f31599 0x2dc609888c4959b)) (q (w 0xd451187af1599 0xd6307805d08de 0x26cc237c5550875 0x1ac0ad47af87fe) (w 0x258a566c0f91447 0x12e45844bcd8d62 0x14b41ff843b180b 0xd4307805d171a))) (q (q (w 0x10bc2aa89b2971b 0x178c5c2855e9813 0xd45c68c090c1e 0x150460287ae970b) (w 0x2e34307805d170a 0x2f644d247af806a 0x2e164b889cb124a 0x1eba5c6c4d31395)) (q (w 0xcc00b47af8dfe 0x96435182fb0a56 0x2ee41028281063e 0x141c00b4c05823e) (w 0x47c18f86a50412 0x2f3c2da8c05167e 0x10ec234847308ea 0x2ee41a985410aaa))))) (q (q (q (q (w 0x47c306822b0666 0x47e1ff81f300ba 0x24621a9c215002d 0x1bea59fc9250d62) (w 0x10ec25c860f0d6e 0x180a5dcc05d07fe 0xab45dc4bcf8832 0x1ac45c24bb98aaa)) (q (w 0x2ee435c870b0e0e 0x47c3a08219083a 0x2ee62aa85e30f5e 0x301620e870b17e1) (w 0xd64602870712c5 0x8645dc896712aa 0x178c3d7811f0e82 0x5625dcc5410aaa))) (q (q (w 0x30561ec8c058f32 0x178c08f8bb90461 0x47e3d7805d03e6 0x281e1bb858d140d) (w 0xb3c5dcc7071379 0x47c4e08359140e 0x2f12503c7af006a 0x248c4ab86b11812)) (q (w 0x26ec30683ff140e 0xd408f89c106b2 0x2f2c5ac4a078f5e 0x26ca5acc1f30456) (w 0x268c2178bc58d62 0x8645dc841d17b2 0x1ebc01a89c106b2 0x255c5ac89230e82)))) (q (q (q (w 0x1744dd8a07115e 0x2bdc08f803507fe 0x47c3d789c106b2 0x2134365411f806a) (w 0xd45c54a078e76 0x302607c815a96b3 0x268c20e8bd915ed 0xd643a082191772)) (q (w 0x26cc21787af1382 0x14ca5dcc03516b2 0x26ec02e81f307fe 0x2ee4491822b0e0e) (w 0x2d644d9842f086a 0xd430689c106b2 0x14ce2a080358f5e 0x2bae1838aeb0d99))) (q (q (w 0x11ba5acc1770335 0x218a5dcc05d07fe 0xe9416981c50396 0x1d0c3e683d307b2) (w 0x17b42978817024a 0x5dc595801697b3 0xa595c961038e 0x1fb4397872d159a)) (q (w 0x205c2f7858908ce 0x1f3439e87430ece 0x2cac1d283d30f92 0x2544092812b026a) (w 0x259c1b8895f11ca 0x342396c96309a6 0x218c0e580a305ca 0x1d9c0ac806100de)))))) (q (q (q (q (q (w 0xf4c13587c90e7a 0x1cbe4b083a5078e 0x218c03782d31829 0x53c07081c30396) (w 0x16ec396872f1656 0xffc50788c517b2 0x25644b38371083a 0x3320a7c96309a6)) (q (w 0x15c40e5872d8146 0x170437e8863118a 0x17b41d282bb05a6 0x1f1440783d307b2) (w 0xdc40a788030e92 0x258c269895912ce 0x1cec3d28308829f 0x3d42c68a788e5f))) (q (q (w 0x2fc4115814f114e 0x10ac25c895509a6 0x128c25e84b1086a 0x8640f9841d08d2) (w 0x258c306860f00ba 0x53e4b3894f06e2 0x53c39ec5411771 0x1ebc3a0870b0e0e)) (q (w 0x2134575414f806a 0xf4c3e3873b0f4a 0x2e3456c474386e2 0x20442f786b1086a) (w 0x1cee367884d0e76 0x8ac3f887350ae1 0x23e44e38b8508ce 0x16242be86b11312)))) (q (q (q (w 0xeac1d386fd0e76 0x10743838743074a 0x1834307821903e6 0x10d425183710e82) (w 0xd439e84b90856 0x2aac1844735829e 0x1cf60aa876b0e77 0x14cc3a0c6b1139d)) (q (w 0x14ce0a787af0e6a 0x1cd6358854112e1 0x1c2c0a780350a66 0x14bc52985ec829f) (w 0x1d261e386fc8a67 0x2cb23b3c57104d6 0x47e21a811f029e 0x10d408f83591805))) (q (q (w 0x1504237411f8f5e 0x2e4440d414f87fe 0xd408f814e86b3 0x29427c403580ba) (w 0x47e0ed80c7019e 0x3220a7ca690bdd 0x124c27c446f8106 0xd23d2c0cf018e)) (q (w 0x1bfc58447af8a9e 0x1ebc21d84b90f8b 0x1574307805d07fe 0x1ebc60147ed806a) (w 0x2ad45ae47ed8fda 0x1d02407c5871007 0x2b72426c9670a9e 0x2d92529c37b01fe))))) (q (q (q (q (w 0x29b41834a7986e2 0x2aae2ae843a94db 0xd761ae835b0d49 0x1ffa555c4b91555) (w 0x2d7407f873b8e76 0x2dd42e08a788fff 0x29e63f685850e16 0x2b362f784d31565)) (q (w 0xdc4591884f1022 0x1acc53c89cb12e2 0x16143858707006a 0x1fac4054a798fda) (w 0x2b322e2c5c508ce 0x11ba3f5c5850d66 0x20443f5446f813a 0x25c41b88b23109e))) (q (q (w 0xe823f5c5851396 0x664140835186a2 0x17fa1d0c0cd0342 0x106c1d080a30cb6) (w 0x1b1c0f98af508de 0x144438587070602 0x2e3c45143a1887e 0x1d9a405c061011a)) (q (w 0x33c06482a50506 0x1b0c3a442839016 0x1d9e35888628e93 0xd205ec2af0179) (w 0x5dc0df480b8aba 0x12f42378017146e 0x11be1ff84b90962 0x232c44e84d3101d)))) (q (q (q (w 0x28de0e881db11ae 0x235a3ffc3710ffd 0x232a566c8b708de 0xffc0f9846f0742) (w 0x12c4234847500ba 0xa0c45643a1897a 0x1ffc56683a1113a 0x12c425e85af146e)) (q (w 0x11d423484730972 0x7cc10c880b0876 0x183c02e83ff083a 0x29e428886c70bc6) (w 0x1fb430680350e0e 0x20643e683d88507 0xf621d0c5ef102e 0x206453b446f859a))) (q (q (w 0x17bc26c87668fff 0x2f343ff8585102e 0x1fac2c283710506 0xd43f687070e16) (w 0x1fb45ba87ea8507 0x1c1c3858283006a 0xd42ab89568507 0x26ca3b3c2830d62)) (q (w 0xa0c01a87670aae 0x1d9e5c589b28507 0xa0e01a854f0505 0x54457883351605) (w 0x1fae3d78283006a 0xa0e14187af1659 0xc7a3ffc38b1631 0x1a7437e480b842a))))))) (q (q (q (q (q (q (w 0x28d41a9831e902f 0x106c3838b1486a7 0xab440b8353000e 0x11a425c85570c1a) (w 0x1ebc2ae843b08ea 0x1fac141803503e6 0xffc02e860f0d8e 0x10ec23a8bfd0fda)) (q (w 0x1ebc2ab82830aba 0x183402e83ff03e6 0xa0e3f686c7006a 0x8c41a9c33d0d71) (w 0xd402e81f308eb 0x2f8c30047af8506 0x2e0c55586fa8fd7 0x1ebc15687ed87fe))) (q (q (w 0x183c02e80350506 0x1fb41568474806b 0x270a141c05d03e6 0x1ebe4ad84758d62) (w 0x1bec25c843b0ab2 0x7cc11882ad1706 0x24fa3f6c05d07fe 0x256240bc6b10e86)) (q (w 0xe945bb881715d2 0x156421d84b90df6 0x1aec60183ff0f5e 0x2a041eb481780ba) (w 0x12e42ac843a946b 0xce412188170dea 0x183401a87ed157e 0x1ebc02e83ff0c1e)))) (q (q (q (w 0x285c0aa44b9806a 0x4bc07e88178652 0x23444ad8941136a 0x2f7251bc5dd0b9a) (w 0x86451b86f50c76 0x18ee5c183a50a82 0x18ec51bc547111d 0x1fb455f84b9086a)) (q (w 0x1ae401a860f0c1a 0x1802141c60f0506 0x18ee30184b9892e 0x1faa3f6cbab0da5) (w 0x10ec2348b150cb6 0xffc2a785570aba 0x8c413189d500ba 0x1bfc306805d03e6))) (q (q (w 0x1c2401a8707046a 0x1fe41ec47eb8506 0x2f9424f80ca8ff3 0xa0c38487ae94f3) (w 0x29e42ff47af806a 0x135c4368b150c06 0x11342278405098a 0x8fc3c988190fca)) (q (w 0x10bc4d380730c56 0x2754306841d0f5e 0xa943f5888f059e 0x1c2c4b98231055e) (w 0x86438389d70dfe 0x1c2402e81f3046a 0xf62118c0350506 0x1ac44ad47e586ee))))) (q (q (q (q (w 0x294e2c88a528fd7 0x27543838b4d15f9 0x7cc2a087090dfe 0x8ac306805d07fe) (w 0x10bc21a8231124e 0xd414187090f5e 0x14645cc86ce8463 0x1a3a306c5910507)) (q (w 0x2fa3d7c6950922 0x301c0ad42af855e 0x29e6039862b047e 0x18ac540c073047d) (w 0x2b3607b88a69557 0x282a56cc5910a31 0x2ba61f783f505d2 0x1b7c34e827f0635))) (q (q (w 0x2d40674aeb850a 0x2bd62fd861495e3 0x114257ec66f04d5 0x1b44334b19966e) (w 0xe44135486780e6 0x174437c4b238702 0x2d360f183f49657 0xfca420c8411061)) (q (w 0xbac1e04b8385be 0x18625c2c3ef07ea 0x2e4632e8b8d883a 0xc8a28ecaad0a39) (w 0x21043f04b998222 0x135c22887e18d0a 0x13cc34a484180e2 0x2ee60bc835e9757)))) (q (q (q (w 0x2f6601780310645 0x2f7631686231351 0x1b7a5f1c63d0c09 0x2b6445c4be58c8e) (w 0x18525f8c0e90222 0x28e43424bfd80a6 0x2db428a4a398d96 0x305634c86f696db)) (q (w 0x114260bc6a10635 0x135c2284c19880a 0x3076350831e9837 0xa60fc2ab0ded) (w 0x1c422847378e6e 0x308e05880ce9843 0x21ba612c65d0df9 0x1f3a613c2cf059a))) (q (q (w 0xb4444b47cf8fa2 0x2dc2614c2990b2 0x30b62b886f69857 0x30be00680050241) (w 0x15c2618c4d710b1 0xe0c1354c338556 0x3fc56c4c358726 0x30e62fd8610986f)) (q (w 0x30ee43282d112f5 0xf5a3bfc7d10efd 0xddc4534c3d958e 0x19ac2b84c3f92ce) (w 0x22b2620c6fb0df2 0x26b2621c9b106ee 0xfd2622c62d0c52 0x1812623c38b05d6)))))) (q (q (q (q (q (w 0xf1c37c4c498d32 0x2892625c57104d6 0x1541574a258982 0x15602a80bc855f) (w 0x19d205ec1f505fd 0xffc21e42ff8c6e 0x10ee1ff843a887b 0x106a287c4010a1d)) (q (w 0x7cc119441b87fa 0x196e31a865a8467 0x28ea10bc1f1042d 0xd6c071467583e6) (w 0xd6e318864481c7 0x89a321c6310c85 0x7bc112422783de 0x10361fc840c844b))) (q (q (w 0x109a205c3f90815 0x18cc330442787f6 0x8060f682008c8b 0x2b4a101c1ed0405) (w 0xe6457546618656 0x18d631a8b169477 0x2a7a420c2d11081 0x1ccc0014a9f83e2)) (q (w 0x1cae39580028e67 0xaa001c7310005 0x1d1c025402b8e7e 0x35e3ac80d68097) (w 0x982398c79704c1 0x1fa423342618f36 0x1d1e3f784668e7f 0x119a3acc7f108cd)))) (q (q (q (w 0x215c3be44678fe6 0x12e42b804a8efb 0x1d4a06bc84f01ad 0x20d40154753906a) (w 0x1d5640c87548057 0x1dea3b5c8190ed5 0x1f443ab477b8fa2 0x1e5e42487bc8eaf)) (q (w 0x1cfa398c8490e61 0x212c395473f9092 0x1e0e41d87828e57 0x1f523c4c83b0f11) (w 0x20ec3ee479b9076 0x1f4641487d68f7b 0x982001c8290005 0x20a43a342619052))) (q (q (w 0x1d3e406874e8e8f 0x1f623b9c80d0ee5 0x203440447d5901a 0x1cce40687328faf) (w 0x1e1a3acc80d0eb1 0x1f0c3ae47878f86 0x1d463e187508ebb 0x5a238c471002d)) (q (w 0xff400b44018802 0x1f0e4ca801687fb 0x5a1fbc3f7002d 0x100c00b43ff87fe) (w 0x11ae23580168807 0x5a23bc477002d 0x260c00b47d9923e 0x1fa64c380168fbb))))) (q (q (q (q (w 0x5a3f7c96b002d 0x266400b47f19342 0x20264c580168fe7 0x5a406c953002d) (w 0x221c00b48199326 0x20d64c780169053 0x5a41dc939002d 0x5423c40179156)) (q (w 0x21264778478802b 0x11e2005c00b08f1 0x242442440118022 0x38e0fa80e288f3) (w 0xfda3e1c9070f85 0x7dc20143f791da 0x1f6646f87d88807 0x1fa23eec8f30fb9))) (q (q (w 0x23ac3f747e991ee 0x1fc648a87f08fdf 0x20223f9c90d0fe5 0x239c406480991f6) (w 0x20664818818901b 0x20d2414c87b1051 0x238c41d483591fe 0x5e45080169077)) (q (w 0x2a7a420c62b1081 0x544ce48498656 0x212e4f6800b0022 0x180417c864b0745) (w 0x82c60e8323063e 0x1924276868c909f 0x221e14786e090af 0x228610582fb063d)))) (q (q (q (w 0x1a3a455cac707a5 0xad41e548ed8cc6 0x23be35d8b090df2 0x241e46583ad12a9) (w 0x184c325822b0ae1 0x17ec33188ed0dee 0x1bec1408c329213 0xf141f983ef0df2)) (q (w 0x4bc46c491f8bba 0x254e1e183f29273 0x31a4b5cab7060d 0x11424c1c2a70566) (w 0x3dc55c498789a6 0x27c428b498b8b0e 0x161c07b898f82b6 0x26565e384509327))) (q (q (w 0x1eb24ccc5b90a75 0x1be23d6c21d0446 0x86411d49a18d76 0xb741354a9f83f2) (w 0x4a45ce4ab785d2 0x132c268846695a7 0x2c5e079815a95d7 0x2a262f78a890d09)) (q (w 0x2ee25e3c5bd0bd5 0xc9411f4c3385f2 0xb3c1ec4c4d82b2 0x18c4319867c989f) (w 0x7bc0f6823a98a3 0x17542848b3c98a7 0x1db441c4b3d8d7a 0x142c0a480e698ab))))))))) (q (q (q (q (q (q (q (q (w 0x315e084817705f6 0x24444f68ab710e1 0x25844738ab698b3 0x1db46264c5b90c6) (w 0xc3b04c4d8f2a 0x208c1ad4761827a 0x15ec28a4c5d8eb2 0x31862ee89a098bf)) (q (w 0x97e1db825f0771 0x2f1a1dbc3c51189 0x49c0aa43b98af6 0x2f242f54c6381de) (w 0x319e2e9884a98cb 0x31a657389a1097e 0x2a22635c12f1815 0x1f2c3e6883314ce))) (q (q (w 0x1afc3704c6d87ae 0x17741e289a098df 0xc3ad4c718e0a 0x21940e588a88007) (w 0x31ce24d86e08eb7 0x31a635d8a7b18d2 0x31d62ed85d51095 0x1fba63bc0eb0e65)) (q (w 0x31e60058011002a 0x34263dc09d01a1 0x268263ec09d010e 0x1f46114c7f8e0a) (w 0x320631e867a9847 0xf141f84c8394f6 0x2c405180c6990b 0x322626885ee990f)))) (q (q (q (w 0x322e031812d02b1 0x562569c13315a5 0x16142f74c8d80e6 0x1ee63dc837c991f) (w 0x26721b5c36b0d9d 0x2672611cc7d1846 0x1452648c1490296 0x1c1453d4c9387f2)) (q (w 0x325e074815a992b 0x1fd2642c1cd1909 0x2c2226ec4dd0e7e 0x1c044d047f58e02) (w 0x18dc1588b1a9933 0xa5c1944c9b83e6 0x18c43654c9d8532 0x328613886d2993f))) (q (q (w 0x40a651c3670d9d 0x3ec0ad40038006 0x12c3b14ca580d2 0x329e3b688468097) (w 0x236a654c5dd0df1 0x198c34a4cab8bba 0x32be039823c995b 0x201c07780eb0b29)) (q (w 0x3ae4a38747173a 0x32c6380870512f5 0x32c44fa870f12fd 0xa6414d81ae9963) (w 0x329e65386b48537 0x1842659c6630df5 0x32de3318cb5885e 0x231265cc5030a55))))) (q (q (q (q (w 0xd841e94cbb8bba 0x32fe039844e997b 0xff2001c0d30005 0x1cc0ad4cc1807a) (w 0xd9c1d483d29987 0x2cbe0318b2e998b 0x1462663c0250479 0x9d46504cc981de)) (q (w 0x1bf433187249943 0x101465c4ccb8df2 0x333e5bf8844999b 0x612666c0e91999) (w 0x4742954cd1839a 0x7c46604cd38a06 0xf6456386b49983 0x25e64bc8c7899ab))) (q (q (w 0x31e64b182f510c5 0x29ea66bc3af07ad 0x33266cc3990c9e 0x293266dc0b709ce) (w 0x541ff4a4d8e02 0x337e24086ca99bb 0x73462082eb07e1 0x184a670c70f078a)) (q (w 0xb1c3ce4ce38cc6 0x444044ce5857a 0x339e4e480150016 0x2c162f68b0508a1) (w 0xeea611c1cb1845 0x2bec11f4ce98f82 0x1a6437e4afb87ae 0x33b6281853a99d7)))) (q (q (q (w 0x32e2583cb070bdd 0x206c202876d192e 0xf4a582c5ed160a 0x56a64bc51f0f92) (w 0x1db46524cef8f32 0x33ce35f86e299e3 0x33d63878a0b1881 0x33de3b487e308a1)) (q (w 0xbac16f8a0b1859 0x88411e4c2d8e1e 0x33ee63588d899f3 0x185a67ec6bf0dbd) (w 0x32945ce4cff8cce 0x1132645cc8b18c6 0x446604d01880a 0x34162c68b649a07))) (q (q (w 0x198c37a86990c25 0x1a643084d078e0e 0x341c33180350dea 0xf246204d078e0e) (w 0x342e1cb8bcb1a13 0xca22f0c5e107a5 0x4bc50bc159142e 0x343e2ee88cc9a1b)) (q (w 0x3432688c5dd1195 0x29a42f54d0d875a 0x345637f8a7a9a27 0x8fc68bcc0702b1) (w 0x1f3c62683d69a33 0x346e16785ed1036 0x17aa68ec5850bd5 0xb7c1354d1f8b1a)))))) (q (q (q (q (q (w 0x7c418d4d2185d6 0x33645054d2383ea 0x349634e831e99b3 0x349e092841d0a75) (w 0x56c694ca010bd9 0x14ec34f86149a57 0x34be2c289669a5b 0x3376214843119b9)) (q (w 0x27a400a80110fe5 0x19045e883d89a63 0x5ec0cb4bd186ea 0x18441588b529a67) (w 0x147c5fa4d358c2a 0x34de1108a3497eb 0x2c2469cc2b505fd 0x31cc68a4d3b9342))) (q (q (w 0x19342d38a3298e7 0x34fe05a80cc9a7b 0x1a926a0c0b1018d 0x4bc4674d438ada) (w 0xb0e1618cd69a8b 0x208a6a3cc931309 0x1f56321840b0faa 0x332411c67504a5)) (q (w 0x17b2016c0cf005a 0xeb41944d498b86 0x8c43094d4b825e 0xdc436642318c22) (w 0x353e07081849a9b 0x16ce2db846d0b65 0x17b22dbca671089 0x20cc33d4d5189aa)))) (q (q (q (w 0x35563318c2c9aa7 0x2ff26abc63d0c0d 0x192434b4bfd80a2 0x356e2db85ec9ab3) (w 0x17ac4088a5f186d 0x1c145734c378b0a 0x357e3a88aea9abb 0x1a0c6b0ca830bdd)) (q (w 0x311c50583ee9ac7 0x2cce59986d29acb 0x1d226b3c0a301a1 0x8443004d698cba) (w 0x189c4964d6b8c96 0x1b8c2fe852a9adb 0x17f618e869d0d46 0xd630880350c25))) (q (q (w 0x1ae26b7c5fb0c01 0x20c0b74d718e0e 0x17ec2ff4d73821e 0x10146bbc63d1aeb) (w 0x28645a886d31af3 0x35f638986b89af7 0x35fe1ca85ab148d 0x202a6c0c5fb0069)) (q (w 0xe2c5a34d838232 0x75455b83ea968f 0x361e0b8818a9b0b 0x1b4a6c4c70b0df1) (w 0x162431f8b811436 0x328665083d89437 0x159428c4d8b86ea 0x363e2fd86a49b1b))))) (q (q (q (q (w 0x16145c08a611925 0x324e2c28c929b23 0xc8c18e82fb1981 0x36561d683d69b27) (w 0x365e07b85870a2d 0x2d726ccc6b11311 0x19ac37d4d9b8e76 0x1bec15b81c49b3b)) (q (w 0xfec31387a69b3f 0x13dc2fc4da187f2 0x3696355899a9b47 0x369e336842b0c21) (w 0x36a6198820b0645 0x25426d5c6630de9 0x2a45174dad8d56 0x36c6667844c9b5f))) (q (q (w 0x19a46d9c5cf0df5 0x36de07f83089b6b 0x85a6dcc4d51329 0xe543704dbb8516) (w 0xcac1914dbd8e0a 0x333c35a4dbf8416 0x37062e886fa999f 0x370e33485df0df5)) (q (w 0x1b7a6e2c5ab0dc5 0x371e32a86bb0726 0x34526e4c6530dc5 0x1bfc3704dcb8caa) (w 0x373e1b08dcd8d76 0x146c40087451422 0xf626e8c3f901fa 0x1c545684dd38f9e)))) (q (q (q (w 0x29865308d969bab 0x1dde18487770315 0x375e0e8808d02dd 0xf5a6ecc6ff1341) (w 0x78c2fc4ddb859a 0x36662a38d989bbb 0x28426efc7450615 0x52c29d4de186e2)) (q (w 0x379632386009bc7 0x379e5a1841b0c05 0x146a6f4c657042d 0x18026f5c3f901fa) (w 0x1bc0ac4ded862a 0x1bd469c86f89bdf 0x36843138cce9be3 0x36861b78308999f))) (q (q (w 0xfc26f9c4370a75 0x8b430a4df58d12 0xf4a6fbc4330bf6 0x191c67e4df9875a) (w 0x37ee153869299fb 0x180a6fec2910cb5 0x1cec28d4dff8bf6 0x15da700c3f90e77)) (q (w 0x1a0a701c5c90d82 0x381e1698e0589ae 0x2542704c28f0cb5 0x2bcc3e44e0b8d62) (w 0x36b46cc899a9c1b 0xb3c3414d9992a2 0x36044b4865d1b5b 0x1abc49b8991065e))))))) (q (q (q (q (q (q (w 0x2dfc52f88371bd6 0xfec3158bbf0fbe 0x134c2a7888512a2 0x36644c6854b1302) (w 0x15e46e8899e87f7 0x3f47008ab906e2 0x2afc19c893712d2 0x221426983fb123a)) (q (w 0x26142a5854f1302 0x382c4c485410d72 0xfee6cc898d07f2 0x2612442c8330d01) (w 0x36644c685411b22 0x24764c08e0b1312 0x2474705854b1311 0x1b6c01d8322923b))) (q (q (w 0x180c3008b430836 0x25a6199820b0a82 0xfec48e86ff133d 0x247605280d087f7) (w 0xcbc35c498189e2 0x1aec1cd8be49313 0x26443318d80933f 0x25441fd89970d5e)) (q (w 0x1a521fdcd99131a 0x19a434a499189be 0x2efe2e085ea932f 0xfee4a883fb1b49) (w 0x25463018dbb0bfd 0xb3c6e94d918d3e 0x191c38086dc9b33 0x2b1c1ec4da58d76)))) (q (q (q (w 0x82c083831e958f 0x1e263c482269b77 0x32da6e8c5290c05 0xdc41e94dd38bf6) (w 0x2c00a87e89bd7 0x30ca4ddc9bb0022 0x15c45e58c33878e 0x380617682e104d6)) (q (w 0x29f621c80b114f9 0x382e10582f90635 0x95a542c2d71509 0x85a707c22b05b6) (w 0x17fc1438e11807a 0x2a2c36e86990c02 0x30aa709c7130c8e 0x76448f4c2b89c2))) (q (q (w 0x2d2467941d98e22 0x40439b491f84d6 0x1bfc6544cf381e2 0x2d42654c6bb0792) (w 0x189c35a4e158b0a 0x4400a88289c2f 0x9aa70cc8950016 0x1b741478e1b869a)) (q (w 0x2c6984e1d8dc2 0x195c30249e993d2 0x387e13d86d29a63 0x388615b84c105fd) (w 0x2a9c1bc8e1f060d 0x1ac447c4e1f9432 0x389635888e49c47 0x2b6264bcc9702a9))))) (q (q (q (q (w 0x2c1a713c76514be 0x7bc6574e2989a6 0x329c0aa4caf83da 0x38b6036815a9c57) (w 0x2392717c54f121d 0x38ce4878e318d56 0x35ba71ac6ab121d 0x38c47174e378c8e)) (q (w 0x106a711c8e51c46 0x17fc2d08e2f842a 0x2a2c32385530c02 0x18ac480890b0bf6) (w 0xccc46e88f10c4a 0x38c448787030d72 0x38e6718890f0ab2 0x38ee7188559121d))) (q (q (w 0x18ac4808e371215 0xc5471d88f10c4a 0x1ae419988dd1c72 0x38e6718890f0e06) (w 0x154c44f8b0d11e9 0x1e4c3b586bb1baa 0x38e40f681ef047a 0x21e435c833311ba)) (q (w 0x38c448787031c46 0x1cc2ac88f0913f 0x1ae419988dd113e 0x243c3818e2310f2) (w 0x1abc480489f9c62 0x2fe26eac8e5161b 0x19bc6258e238422 0x1cc68688bd0bba)))) (q (q (q (w 0x152c2fd8d8111e2 0x24140f581ef11f2 0xcd443c832f11d2 0x23f455f88dd0d72) (w 0x1ac46ea88e5113e 0x198c573489f91ca 0x239444f8e349bab 0x18f41b086e2913f)) (q (w 0x17bc3428cd50af2 0x29f2718c2d309b2 0x17ec65a4a7d80f6 0x1aac37f890e996b) (w 0x2d3a44fc8e5113e 0x17ec105890f9432 0x23d42c28b811022 0x244c2a5854111e2))) (q (q (w 0x240435888f9113e 0x242c38488fd0d5e 0x1a0a44fc8e50e0e 0x134c5558b1f963e) (w 0x152c32e88f10c56 0x1ac447c81ef1b02 0x1c2447e86af1202 0x2374383890b059e)) (q (w 0x239438588e9113e 0x2d3e2a78878913f 0x239435888f9113e 0xb3c58f8c52913f) (w 0x23c4485862b09a6 0x36042a5865d0cc6 0xccc19788dd11d2 0x1ac447c86af1202)))))) (q (q (q (q (q (w 0x227e44f86b911ca 0x23e444f854711f9 0x35ba44fc8e50d62 0x125c20d4b1f8c7a) (w 0x14ea71ac03318a7 0x266271cc6fd0d36 0x2e6a71dc125083a 0x1c2435c4e3d81d2)) (q (w 0x390638589889c7f 0x375a721c5850a31 0x227c7194dd78662 0x391626a85ee913f) (w 0x18d267fc22b19fd 0x391e3008603092e 0x3926195837f1c15 0x311c3ff8a0b1705))) (q (q (w 0x12ec21d4b839aca 0x26426b2c613188f 0x1c2c35c49918cd2 0x393633182309c97) (w 0x3222727c7191455 0x1c045f24e518b06 0x39562938d749ca7 0x2bc272bc66b1869)) (q (w 0x2ab428c4e5985b2 0x17746838b0c9cb7 0x1e8c50a8d4b117a 0x153c43c8c1111ca) (w 0x23840f7854711fa 0x2c3671288f9113e 0x23d272ec8550d9d 0x23e45868e5f8a82)))) (q (q (q (w 0x1c7c5f34b0d9c4a 0x398e58688e91cc3 0x2c34474871f0d71 0x399e2fd8e4c9ccb) (w 0x23c465786251202 0x237471288f90a96 0x2f0c3d487911cc6 0x23a419d887903da)) (q (w 0x399444f88e1161a 0x227c60888e083db 0x23e40f68e5e9203 0x150447c41ed9c4a) (w 0x161456e4b0d9c4a 0x32a435d8e1c9823 0x23946a588bd18c2 0x23e448281eb03de))) (q (q (w 0x161448986ff1c4a 0x21e44788b810af2 0x151c2a7854b11fa 0x7b44858e2511f2) (w 0x1e8c50a8b0d11ea 0x21e20f5c7ab14ce 0x23f42c2854f16fa 0x1ae438b87211226)) (q (w 0x23d471288f90672 0x2aec44f88e1161a 0x7ae0f588e90f56 0x21e4478862b195d) (w 0x389447c854f0a96 0x1ea43c881ed1216 0x23d20f5c1eb11ba 0x2d3c0f58b0d1202))))) (q (q (q (q (w 0x7ae7198e2511f2 0x16b40f6c03d0835 0x7be37286010bfe 0x21e63d58abb16b9) (w 0x371a44fc49f1bf9 0x1c046ea48bd8e0a 0x2386380899e91bb 0x36ea472c14b14f9)) (q (w 0x166c51648e98662 0x23d635d8c7291e3 0x3172424c7051091 0x1c3c5c148f98c62) (w 0x24063878cd891fb 0x13fa482c2cb17a1 0x23a227fc50108d2 0x1bfc47a450185f6))) (q (q (w 0x23d62c78cde91d3 0x242e497808f10e1 0x244e2bd858308cd 0x3ce0f580f318ed) (w 0x22224cfc0151a05 0x145253ec8671616 0x7ac3934b0b9632 0x2c363818b088e4f)) (q (w 0x1a5a58cc70d1b45 0x2ab41874b4f85da 0x2dde2a58b769707 0x2a8635e859f1541) (w 0x2f461cd87131515 0x2f9434c854b03dd 0x16ac1cd89710c8e 0x253c358871317a2)))) (q (q (q (w 0x2f4624b86e483df 0x2afa39ac735129d 0xc545f24c5d8e26 0x10142ff86070d32) (w 0x25b432380731326 0x151c6be897316ee 0x317448d8b7512e2 0x22a4441873512de)) (q (w 0x7b20f7c71303de 0x2dde3008735892a 0x1c4c0f783350d71 0x3176284853a83df) (w 0x7140e381c90305 0x31de2c0851498e7 0x7ac39b872708ce 0x163c5d885149953))) (q (q (w 0x80a657ca1914be 0xac41274cd984de 0x18dc3ff8a8519bf 0x82460e8bce9a07) (w 0x14aa6d1c32d022e 0x11ac23b83fd0b6a 0x272435689de8b6b 0x16c1278619150a)) (q (w 0x1a8c68185b500b2 0x82c18f8c1d03ea 0xcb408b815f0a02 0xdfc1c785431b46) (w 0xf9c37b405b871a 0x1fc0b78d0307ba 0x1a740fa86a30b6a 0x45c280820b063e)))))))) (q (q (q (q (q (q (q (w 0xdfc1c78da3065a 0x185a02dc05b071a 0x1b9c352437f8cde 0x1aa4355895887bb) (w 0x16d633786fc87cf 0x27264b286b11399 0x16c6df4d0387ce 0x18dc57e405b822e)) (q (w 0x26b26d1c61915fb 0x14626ddc4d909aa 0x173429d46c98d92 0x13b42d185f89b8f) (w 0xa5c15086829bab 0xa861e28b2a852f 0x386a595c3750d9d 0x6640cd82b3051a))) (q (q (w 0x17aa146c1c1150e 0x1eb2159c5ed08fe 0x7ac39447ad83d6 0x1cae0f5872a8e53) (w 0x2e7239bc1eb0e6d 0x7ac3994b9d83d6 0x1e760f5879c8e67 0x217a3cfc1eb0f3d)) (q (w 0x7ac398485f83d6 0x9860f582608e63 0x2a323b0c1eb0ec1 0x7ac6724a8d83d6) (w 0x322e0f58c8a99cb 0xa075c1eb01d5 0x7ac569400383d6 0x7ae0f58cf295a7)))) (q (q (q (w 0x2732679c4c71519 0x22326fec8990a86 0x37f470dc5410aae 0x26cc2a7888a9bfb) (w 0x270438989bc9c4b 0x414087899c9c67 0x1ccc3c582249cbf 0x398e3a38806844b)) (q (w 0x3892732c7330f39 0x2dea712c6b31bfa 0x1ca43a54e6981fa 0x1ccc3c2407780ee) (w 0x1f144b3474b8402 0x39b626986829cd7 0x39be2dd857b18c9 0x5400580111069))) (q (q (w 0x13a434649d593aa 0x1cdc2334e718c9a 0x16b42cf8e189ce7 0xf641d38ce49ceb) (w 0x107c2244e7787a6 0x2c8c5a64e79898e 0x15ac25f8e18969b 0x126c3828d5d1342)) (q (w 0x39ee1c78c9514a2 0x1ad273ec1df07e1 0x22f4505483f907e 0x225643d88951cf6) (w 0x68273dc6470d2d 0x2f420d9c19f0366 0x395c6ae4bd1892a 0x39fe34e86dc9caf))))) (q (q (q (q (w 0x30c644b8c311111 0x3a0607e80f5115d 0x3a0e148828f0341 0x60a5ddc1f31775) (w 0x1d2a0c1c0e50aea 0x3a161838309004a 0x3a1e1318269073d 0x8b4744c4390c29)) (q (w 0x36de1b78db69d17 0x2e32203c4071ce5 0x377c4234b8d8432 0x27b435589609bbf) (w 0x3a36029843a93db 0x3a3e309805d0c21 0x2582748c4391bc5 0x106c30349618d5e))) (q (q (w 0x88409783289d27 0x25864b089de9d2b 0x145a4efc0fd02ad 0x161428a4e97880a) (w 0x3a6e3208a8c9d33 0x306274ec70b0ded 0xec20d4c1980e6 0x180470885fe9d3f)) (q (w 0x30f661e86b49c23 0x3a861b1836d0f3d 0x2bea751c58515c1 0xdd45464ea580e6) (w 0x3aa63c1885e9d4f 0x902755c5810d95 0x1e7c4164ead80e6 0x3abe02e843c905b)))) (q (q (q (w 0x1e3a758c30307b1 0x8c44b0478f94be 0xf6231bc6390c6e 0x7e412046399a26) (w 0x33be67783d892c3 0xc22689c0570879 0x4a40aa4eb386c2 0x39ce0768e729d6b)) (q (w 0x3ade39b87db0819 0x207a65fc41d197d 0x33941ec4eb98e62 0x114424285ee9d77) (w 0x1cac3d04ebd899a 0xb5616a806b00ca 0x2e723d0c07308a1 0x2baa10fc85f043e))) (q (q (w 0x3afe2f585ed0afa 0x3b0609581350e6d 0xf42761c48106b5 0x9d433d4ec58596) (w 0x122c33d4ec78d06 0x3b2e2c185ee9d93 0x1122766c4af0b89 0x1ad2767c4a50956)) (q (w 0x9f434248ab9156 0x3b4e21c86189da3 0x36da76ac5790bdd 0x297c5ae4ed78e8a) (w 0x3b6e0808b9c9db3 0x1a0a31bc63713d9 0x26824f6c4af094a 0x174458c4edd8e06)))))) (q (q (q (q (q (w 0x3b8603682409dbf 0x8fa771c67b13cd 0x6f266cc23d19b2 0xe446204ee582f2) (w 0x80c11d4ce199c2 0x3ba61b386cc9dcf 0x226a775c2cf18a1 0x36f244ac87f112a)) (q (w 0x746634dbd8d76 0x7ec1b6830e998f 0x3bbe13a82409ddb 0x30e2778c0b100bd) (w 0x107c2054ef38cc6 0x2014403873f0fa2 0x253a205c4850b26 0x217a2c9c8a7072a))) (q (q (w 0x251a3e8c2c90582 0xc1a402c58f0b02 0xebc42f480786d2 0xcb41914ef58752) (w 0x3be605581a09def 0x113277dc5fb19c5 0x17fa77ec42500ce 0x19bc5864eff8d32)) (q (w 0x3c0e32a82169e03 0x282a782c2cf0d09 0x18dc1354a0b8c6e 0xf0631b83c084d7) (w 0x2e4a424c6371091 0x18dc39c4b938c6e 0x2d2631b8b488e73 0x2c525e5c6371795)))) (q (q (q (w 0x18dc3ff4b158c6e 0x2c8e31b8b228fff 0x30d25c2c6371709 0x18dc58d4c358c6e) (w 0x312e31b8c4a9637 0x2ba2005c6370015 0x18dc55b4ae98c6e 0x4631b8010956f)) (q (w 0x30b200ac6370029 0x18dc67a4c2d8c6e 0x342e31b8d0a99eb 0x23f2690c6371a41) (w 0x18dc48048fd8c6e 0x355631b8d549203 0x361266ec63719b9 0x18dc70e4d858c6e))) (q (q (w 0x2a1631b8a849c3b 0x247a700c6371c01 0x18dc146491f8c6e 0x267e31b899e851b) (w 0x2eea5a6c6371699 0x18dc72b4bbb8c6e 0x395e13d82028c6f 0x1ffc191832d1101)) (q (w 0x3c26005883a9e0f 0x1ee2785c3ab0f39 0x5440647b98e62 0x4440c4f0d8016) (w 0x216a787c00b002a 0x1d6e3ad81d5039a 0xfcc1fa838b1415 0x1ffc50583ee9e23))))) (q (q (q (q (w 0x3c4678882d705c6 0x3c22789c64b1415 0x282a784c0150022 0x3c561f783f505c6) (w 0x3c5e103864b0c01 0x4c004800f1019 0x212417c8a849e33 0xe3c6918323063a)) (q (w 0x24064808a969093 0x2a5e00580150fb1 0xe3c69187051201 0x3c6e1e48d9c9203) (w 0x29ea78ec3c904d5 0x2a3c37e4f1f8caa 0x2202547c69d05f2 0x3c8e4998f2181fa))) (q (q (w 0x1e72792c09d007d 0xc7a793c36306da 0x367a794c1f503e2 0xf2437d4d9f8792) (w 0x21d407f887e9e57 0xf242da4b97972e 0x3cbe32e86fa9e5b 0x216a798cd9f1895)) (q (w 0x217242dc1c903a2 0x216e42d889d03b6 0x2a640680a91e19 0x31a799c20b1bfd) (w 0x2d40634f3585b2 0x3ce60bc826a9e6f 0x2d240d0819b0146 0x3cf61d78a8c9e77)))) (q (q (q (w 0x3cfe0e781e3118d 0x1bd27a0c8951105 0x167c4bc4f438976 0x1a5c1558b1a9e8b) (w 0x19342748e710dbe 0x8a405c805e8dbf 0x54008801680bf 0xa1c3724f478016)) (q (w 0x30c139809a9e93 0x2b34440409b8182 0xa360bb828c8183 0x1182566cb1b0dc1) (w 0x4644144f4b8922 0x23127a6c8750212 0x4454b4f4f8ba2 0x3c360088f0c952f))) (q (q (w 0x1d2e014836d0e95 0x82c7248a8504b1 0x1fc0a1816e9ea3 0xa3609f828c9ea7) (w 0x3d56114807f049d 0x1cda203c409080d 0x2d5a7abc0ef01f6 0x4c1464b5787f2)) (q (w 0x3d661168254851b 0x8027adc4e30bf1 0x11fc2244f5d84ee 0x35966b286149ebf) (w 0x3d8645c80f71131 0x181c7b1c89f007d 0x22cc07b888e9ecb 0x30962dc8c249ecf))))))) (q (q (q (q (q (q (w 0x27927b4c6ad1031 0x81c5fc4f6b8d5a 0x3dbe33386129edb 0x139627284ef1095) (w 0x30ce13585711865 0x212a7b8cf611815 0x1ec6434f738bae 0x2e661cd8b98990f)) (q (w 0x9aa7bac65504d5 0x14b46814f7797f2 0x382c60b8f769ef3 0x95412c82a51636) (w 0x4fe09f880c9c17 0x1fb27bbc66f0461 0x18042c284050c7a 0x30741b0895b0c06))) (q (q (w 0x4441058da90ab6 0x180424b865a8fdb 0x1ac43f64f7b8c06 0x1c7c32d47ed9ef2) (w 0xa3c24b86b90746 0xc7c301860105f2 0x3df61058da9183a 0x3d647bfc6ad12b9)) (q (w 0x3df408a880d00fe 0x18027acc20b0a02 0x1ac47ac4f7d98a6 0xc8a3f6cf790fda) (w 0x30027acc1111796 0x1f3c41c47ed8fda 0x82c5618e0a9f03 0x1fc2018de69587)))) (q (q (q (w 0x82c2808ac30112 0x2b0a280c7ed0a22 0x14063f685010122 0x1ae439c8e350c01) (w 0x1fb610585fb1e66 0x180c300803b18a5 0x1ab4358895c9587 0x1c5428887ed18a7)) (q (w 0x14b42888abf0abe 0x2afa280c5011ef2 0x81413547ed8dfe 0x379e18e832305f2) (w 0xb946434e0b9796 0x38d62c28c0a990f 0x1ce27c1c70b12e9 0x17ec7998f8588ba))) (q (q (w 0x3a6e31f8e9a9f0f 0x1ac435c8f871efd 0x3de43f68f790a02 0x3dfe5fe8d648a03) (w 0x3e1e2cc85a30029 0x36227c4cf8107ad 0x19746404d89878a 0x2e1a640cd811aea)) (q (w 0x129c33e45018a02 0x2fd40ac44a78d0a 0x3e3616283d69f17 0x340a7c7c6730df9) (w 0x1406280852d0666 0x2c5267bccf702b1 0x3ddc6254f918836 0x34266848c4a9f27))))) (q (q (q (q (w 0x2c32280c501170d 0x103c3034f958cda 0xbe41354f978c92 0x3dce2ef8f729f33) (w 0x3c527cdc56b0b61 0x21261c7884902c6 0x3e761358bbb1edd 0x25927cfc6990d7e)) (q (w 0x1940ab4fa18d62 0x71471086fc9f47 0x83420986069f4b 0x295e52b88309f4f) (w 0x8342098f631f4d 0x3ea63848f789ec7 0x2d9209fc143027d 0x2f840aa4fab8b82))) (q (q (w 0x2d745568db69f5b 0x2d767d487ea955b 0x391a7d4c2a50465 0xcf42fd8089041a) (w 0x23144ae813f0e0e 0x3eac35686b11102 0x3a8c2c283711ef2 0x363a09fc50116ba)) (q (w 0x5ec0bb8e478a1e 0x23140e481c101c6 0x1b9c37588a7177e 0x36045298a670dd2) (w 0x1ac4367895d10a6 0xc0429685110d5a 0x2c042c2850106e2 0x14045ae8ea3027e)))) (q (q (q (w 0x7e45e1413f9ef2 0x4fe09f8c0096bb 0x2a327b1c08b1ec5 0x190a7d5c58f0b02) (w 0x35e433d4eb99d72 0x3ec626c85ee9f5f 0x4fe09f8b4b1ef1 0x3bd25a5c3c71749)) (q (w 0xb4c6774ba5973a 0x13a434b4fb380de 0x3ede35889549f6b 0x36da7dcc1371815) (w 0x156c7bc4fbb954e 0x35dc3664fbd9602 0xc24202874510aa 0x3f41b88c530e76))) (q (q (w 0x30047de8b750a02 0x35de1a988808e77 0x3ef67bc813f0d62 0x14047de8ea30fd5) (w 0x1cee6008b750e76 0xfd278acb231e29 0x3c527dec1dd1646 0xb5c1f94f1583ba)) (q (w 0x94278acf150786 0x1ae27dfc1f103e6 0x3de439d8339027e 0x1cee0ee8f14827f) (w 0xf5a78ac4d90d05 0xb641354fc185a6 0x29ac7e04fc385ca 0x1d2c5e14fc589b2)))))) (q (q (q (q (q (w 0x212a3a5c0fd0612 0x3c2a7e3c5970b42 0xf245734f0b874e 0x396c6db4fc98cde) (w 0x103c77f86dc9f97 0x1bfc09f4eff8ca6 0x15744404fcd9ef2 0x15644aa4fcf92aa)) (q (w 0x3f3c7bc4fd192b6 0x256c2ad88809f9f 0x165c2d08f0c9fa7 0x26843368f011c3a) (w 0x256c735895d0d76 0x16e47eac6c711ce 0x4fc7bc8fcd0d5a 0x3f6609881549faf))) (q (q (w 0x3d3e4ad8f4f1fa9 0x102c3a5856701ad 0x146c2978409084a 0x2a9c52f8a131b6e) (w 0xfec60587650ec6 0x35e07e81311fb2 0x3f5c06b86ad1e9d 0x1b1c28082351fa6)) (q (w 0x35e7e6813f1ef2 0x178c6bb81510abd 0x14b4288843f01ae 0x3f3c06bcfcd1ef2) (w 0x175c2ef8f0c8817 0x159e20e8a0e8a5f 0x15e43a5cb490dc1 0x15e477f4d77914e)))) (q (q (q (w 0x312c2dc852f18ca 0x35dc6054eff91ce 0x231409885c116d6 0x17ec3378f6d1dfe) (w 0x25744aa86bb1b02 0x35c07e8fd111ce 0x140409f8f791f9a 0x17b206bc6ad0816)) (q (w 0x35a09fc67b1506 0x16b47a240d78d62 0x14062ae89548817 0x3082541c0711835) (w 0x22f45054b6b89aa 0x1ae277fc6f91aef 0x1c45de4f458676 0x3f367a28b009e9f))) (q (q (w 0x1aec37b84bf1341 0x3f367e68b749f9f 0x39b2623cc471a69 0x293c7e64fd39066) (w 0x86457a4fcd8d8e 0xfe42034fd5883a 0x3f5e3568928880f 0x1b84474856b1e19)) (q (w 0x366c2c94fd98d76 0x26847e78fd906c2 0x1c5c47388bd1416 0x164e7e686b101fa) (w 0x3c226cdc7171311 0x282c4d08fcf0ad6 0x238c4748a47117a 0x24ca7e6c7171b36))))) (q (q (q (q (w 0x164c3588fcd071e 0x165c7e78f0c8b27 0x291c473895b1416 0x314a7e6c71711d2) (w 0x239c37b8c350cde 0x1ae435d871707b6 0x1c5c35888bd1f9a 0xcbc49945938b26)) (q (w 0x3f6632986dc9f9b 0x312a2c9c59316e9 0x26841e48b1b1e3e 0xfbc1428a0a96eb) (w 0xe540ee8ad714f6 0x3c7e358895e95af 0x3f327edc64f1415 0xa1c10b4fdd8d62))) (q (q (w 0x7be0f789349fbf 0x212a7f0c0b904d5 0x29ec523849b0ad6 0x35747e7866f186a) (w 0x244445e8a0b1342 0x3f8e2c388b8917b 0x164c35488bd13c5 0x3f9636386a914b6)) (q (w 0x3c0e2ff8f030c05 0x198c46e8fdb0d1d 0x296c45e4fdb9aaa 0x7e46ff48bd8d8e) (w 0x104c10a86029fcf 0x3fae02c86149fd3 0x103c4cf84df0d2d 0x18042ff86bd1a42)))) (q (q (q (w 0x267e67e8d2089bf 0x34860f881f71bc9 0x137a7f6cc451241 0x191c5f28cfd0d32) (w 0x30d43378d5c89bf 0x19bc3094fef9aee 0x104c1068dfe9fe3 0x3f963568fe49fe7)) (q (w 0x29ea7fac00d1a69 0x34844864ff78ca6 0x2c00887dc9a43 0x3d745084ff9802a) (w 0xc3a7aec7811786 0x199c61a4be197c2 0x2eec7f84ffb8d1e 0x103c5a04ff184d6))) (q (q (w 0x3f94354897c9683 0x167c37045938b26 0x3ff6327826a9fcb 0x212a578c2e115e1) (w 0x66c0d0817b0156 0x116c13f86969fff 0x17ec6ba8e110c02 0x116e2fd8d7516ee)) (q (w 0x14443238e1318a6 0x1410b4b778e26 0x384413f8600a003 0x2dde5bb8fa0a007) (w 0x29fa78ec3c71e39 0x29f42264a7f8b4a 0x18045e881eca00b 0x1c4c5f286990bfe)))))))))) (q (q (q (q (q (q (w 0xa440cb41ed8c8e 0x401e27080c897a3 0xbda804c2ff15cd 0xaa606880c90552) (w 0x402e55e855d067d 0x22427bac6bf1ee9 0xf34805500d8d5a 0x1b82805cfb70b26)) (q (w 0x16b436e4eb39d66 0x177c7fc500f8ca6 0x18c0ac50118bae 0x40560028c46a027) (w 0x14642bc86bb1d65 0x20e4417874514be 0xd841d283d49d67 0x18f432e8d1515ce))) (q (q (w 0xb3c75986850d06 0x164c5e6862b09a6 0x7ac78f891287ab 0x179c2898efd1cf2) (w 0x20c441b8af314ce 0xfec6c0865d1b5a 0x314c2c984d30c56 0x372a1eac3d5179a)) (q (w 0x2ab462588b7073a 0x243446b8dd90792 0xe762e085b90b26 0x36b2556c7cf07ad) (w 0x376432e83a51f12 0x134c31585b90f8a 0xf541ce8593059e 0x2a5c5a48fe4873b)))) (q (q (q (w 0x3604807866d0cde 0x203c45186bb11be 0xe744968fd709a6 0x1fac2ad833e873b) (w 0xe742c983cd0d72 0x1b847ba86e4873b 0x3f3c80443d59692 0xe7e1a6839e901f)) (q (w 0x3c1246fc6b1114d 0x19643724dcb8c7a 0x3c0a73ccb4904d6 0x1cc6774eb38836) (w 0x19547a48bf899df 0x3c7e1628f269dfb 0x2ddc5c386ff0739 0x2e244c3439da016))) (q (q (w 0xebc3c48ef496ef 0x2942504789875a 0x194c20785ad09d6 0x3d2653583d89713) (w 0x6125f7c10f17dd 0x15d428745738ae6 0x2b941e840e581ca 0x3dd6033823e8aeb)) (q (w 0x31727ebc0791339 0x1c441504c5d8ba6 0x75e0eb8ede8543 0x240276fc6291dd5) (w 0xfe439349018656 0x1c9e1958f5087f3 0x3c42619cbcb1865 0x3ca47054eeb8656))))) (q (q (q (q (w 0x1cee19b873a9c17 0x3f6a541c62b1505 0x348c6f34f118e1e 0x2b5e3828ad69bcf) (w 0x338274dc6311d35 0xcdc4244ce1878a 0x3ca61cd8a909093 0x47419185ab0bf9)) (q (w 0x72c64345fd8736 0x2a3e0fa8a8e990f 0x3382146c1050519 0x1c144244ce18e1e) (w 0xbe46a18f0c9093 0x2c6c13588e90dc2 0x1ac437f86bb11ce 0x388c118866d0cde))) (q (q (w 0x23ba1cec39d0bf6 0x17445ba48ef96ea 0xe761ce8c5296eb 0x350e315862513c1) (w 0xe742c9895f01ad 0x1afc7fe439d8d62 0x164e5a486e10dca 0x56a7a8c33d1101)) (q (w 0x125436e4fdb80de 0xe761ce8fa09fcb 0x19f27d0c6990dc5 0x2fec2ff4ffd84fa) (w 0x1106220823ea013 0x402e2ef866d1855 0x702416c82d0c89 0x1b47c5501782f6)))) (q (q (q (w 0x23be37f88ee9f17 0x3caa5bbcb770481 0x3cae4888c331ee6 0x3dce26c814f1f81) (w 0x16c4153856b0df5 0x28ac32386df0d1e 0x2f9458d866b11c2 0x401a36fc7010d76)) (q (w 0x19b411848e1816e 0x2f7c44450078bf6 0x406607f88a697bf 0x22d280dcf511579) (w 0x21c280ec89101ee 0x1abc4f1501f9ee6 0xb2c162879ea043 0x31146b68feca047))) (q (q (w 0x114c246841a9adb 0x2c6c335868c88a7 0x1c0436f8be509e6 0x258a36fc6470d76) (w 0xe727f6c9190c52 0x31bc135439d8d52 0x7dc6714c6f9636 0xd8c7424ce383e6)) (q (w 0x3eb4185425d84ba 0x15544ab412b8256 0x39542af4e85873a 0x29e272ac6471c26) (w 0x25541678beb1faa 0x178c7428e5512c6 0x154c22d4e858a5a 0x1c4c3238e131caa)))))) (q (q (q (q (w 0x340620e8d0088b7 0x39564ab855312b5 0x24644b2839d1d0a 0x28040aa4e859102) (w 0x170409885ed1f5b 0x16e41db8dd89fab 0x1cc2698fd51a56 0x116c4a7896312aa)) (q (w 0x24644ab8e550aaa 0x116e742839d0a5a 0x2202523cfef148d 0x134c695445b88b6) (w 0x22f44be4e5580e6 0xd6222dc45b1d0a 0x329c0ad435980e6 0x329e039862d117b))) (q (q (w 0x221e35d88871465 0x3392742c66d0df9 0x3c7c1eb502586c6 0x46c0d04f1f87a6) (w 0x2dc0e25027813a 0x116e354845aa053 0x212a674c26119d1 0x9aa815c59b0b4e)) (q (w 0x169c78642a7854e 0x26843368e1d0b36 0x1aec47386c71cd6 0x295e52b867a9cd7) (w 0x39ac29785a71fb1 0x4c446286bb1f92 0x2372297c39d12ae 0x134c2bc89631c3a)))) (q (w 0x1aec2dc85ed0bd6 0x2312735c8e71cd6 0x8ac7e4837f0ace 0x1db4509881b1cd6) (w 0x255429781550ec6 0x1bfc1ce89570aaa 0x14be22d896512b6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555024665588318212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(21,128450877253388956818538501),(22,7674638256168252850309),(26,1121527164602957921),(37,84929621543246900267909127),(42,113260906021007),(45,8265100717857529208985),(47,59848285192545700758487175),(59,178283314408939000453610389508),(77,5517478972235631742642921981149188),(84,65894057934701073666195510),(94,102266662445202),(96,702645110458204181),(107,761166616981053505),(113,12081062043),(114,117661972979867),(117,168797668150216573936684183442075429158916),(121,14942159953224739758086),(143,39881383643390443131807643919503704200),(149,3209972179398599802899),(159,34156213174255431157792848),(167,176478126571600),(191,9224371956933029240979),(193,116010960257179),(217,67405731857672160349945996),(235,1085491220019667089),(236,8302003213204404322463),(245,15089819494550180372486),(246,9335174030109628235964),(247,9335174030108284944436),(256,1315075283132653572),(257,1315079681447600132),(267,810742502202318980),(271,17613609726801645310645872814238875652),(274,252559716987521837668862312452),(275,10847144912193109417990),(280,136905171460322),(281,126455515504774),(284,10921215611965601529864),(302,762591013874160361819242381318),(303,1432179870104207390),(304,1806001728584532012),(309,102266259734690),(321,563000536660934676),(326,67103500276667713489936531),(331,13577312602188096593959),(333,10551960975468025602070),(336,137454054547615),(339,860289795288826018),(340,4868293345967529398097962876371080),(343,113260906135695),(345,193520556818509),(353,1441187618040832017),(362,152458630924802334858062705820768063848457),(383,1080995317645164718),(386,27807507699135889570693132),(424,9298023808193998979227),(425,140754199847065),(428,1589810803387867156),(429,1639378441399271468),(430,124258908332187),(437,1711436584052023325),(447,127006881996966),(462,16979255381),(463,7084410015749225414812),(464,3579082725450198777904),(475,106115690315806),(476,1585320401255964703),(480,869299742987010207),(490,9445872497402972487837),(494,1157556511042060466),(499,1753209),(507,80273342496835),(508,2804229396311381688324),(509,67),(510,887298196832829572),(511,896305396087570564),(512,950348591616016516),(513,124804368744580),(515,262470492295739760873408970758),(517,9335047910077265846336),(518,1459212463857246212),(520,124259109773476),(525,954875284611965060),(531,12027736550504854511622),(541,963883583378350214),(542,1035941177416278150),(544,732891938021799531370334461990),(553,954878033323925636),(557,626467481986069718775355588628),(563,15053020595190753755202),(565,923326993851793540),(567,1441187618913329169),(568,932334193106534532),(570,123159664394295),(571,986377388634980484),(572,119860593524899),(595,13577312604388730724400),(604,124258572869796),(622,2271892346101135253292025345753104),(623,77380587593315588282744994),(626,9150598490336890331256),(639,1080987069898621072),(640,136899465904182),(647,981902380739747986),(654,1391662868097171476),(655,3449113),(663,42041521157967952886534529759450439700),(665,3579091736498750930966),(696,138000387637410),(697,1004404982089474194),(698,2398355985748044677140),(713,77380587593326032367927453),(729,1135030266232471708),(730,1126026915335356591),(731,3088737),(738,262472003637517751443241058334),(752,563009331411796028),(766,1139527816062607517),(774,562996686692261908),(794,76171182140342292813521032),(795,9335137974922853720226),(796,3579091739246523285552),(797,15168282788),(801,1639371844329504812),(802,1648378493358686254),(813,1135039063399170220),(816,869294245496037512),(826,126456656355462),(831,111229919670204060412805168),(868,12544348980005004877844),(879,9335137985368952316066),(915,869294245227544712),(916,1751936540138848260),(917,1769950938648330244),(918,62870636653085369849487502),(919,229252201357332),(920,1751958533056086060),(921,1823994134176776196),(922,995412079304810661),(923,1842008532686258180),(924,77682782190773638266167432),(925,9445602253386978402457),(926,270245116378267668),(927,14352044320389790793794),(928,138552827412535),(929,1017882239625052213),(930,3547445),(931,14794766178158820032578),(932,130856783405215),(933,77380587633858429014261917),(935,3318029),(936,3350797),(937,3481873),(938,3514641),(939,3547409),(940,14942340130748496445506),(941,725166955476254736),(942,3350805),(944,212945636025492529259076435972),(947,14363033684),(949,3514649),(950,3547417),(953,3318043),(954,3416349),(955,3394471154679204233236),(956,3514653),(957,3547421),(958,3383583),(959,3547423),(961,3252517),(963,3350821),(964,262474118335261271873208705030),(967,1878130802152931413),(968,3481897),(970,3547433),(971,3187007),(972,2629913),(973,3252549),(974,1819512527466643500),(975,1842030525603495980),(976,99135754491495030840434713),(978,4868332964281059952614886513688712),(979,99136086640987943144570948),(982,2150190453584585897409895756611588),(983,1153054011731583152),(987,3547447),(988,262462633392378466706752110620),(990,3252551),(993,80273342496875),(994,139104932970718),(999,3547457),(1000,14610330271413866733609),(1002,33853944681730844303654916),(1003,3318109),(1004,756685010740740136),(1006,900800198816596040),(1008,12138466566639385706544),(1009,3481929),(1010,1441220604597764125),(1012,954843394345042004),(1013,15033172055),(1014,139104932503721),(1015,864771401797632064),(1016,1134987379439861884),(1017,1080944183911415920),(1018,139104396099806),(1020,2398346971949840908308),(1021,2398355979149095649300),(1023,869298644079460514),(1025,3579082728199984422941),(1026,119688268305299409180672066),(1027,1387177408666705956),(1028,963850593599782998),(1029,828761849185075333),(1030,80273342496822),(1031,9445872508401847091374),(1035,2287643984011888607252),(1036,1035908187637710950),(1041,69520282076803788751044742),(1043,13540387581146570522690),(1044,684627416702812184),(1046,33551602663459632861003820),(1049,3481969),(1050,1008886589873487968),(1053,810728206269186100),(1055,28253823080),(1056,4169450589554852831249),(1060,9334921795542260662425),(1061,1117012568181407864),(1062,138555176460412),(1063,623994624664841926109983637652),(1067,1153054011731747021),(1069,725163654659670032),(1071,1783483730447679532),(1075,900799093062967305),(1084,1391665616876118045),(1090,15680241429891399680048),(1091,140754468700333),(1098,869278299288141848),(1103,138554573168781),(1104,828761848581095571),(1109,544992733879058492),(1118,544992731194359816),(1119,711649014467035166),(1124,689133764974657566),(1134,139104396042430),(1135,10469695516),(1136,62569327476838052316414088),(1138,8523364128893101547655),(1140,139104932700348),(1142,1153054011597578416),(1143,76473745569078685533118626),(1144,1153060609002791125),(1146,1711436583582441549),(1148,37480722203628425615786028),(1150,8892199939423304171680),(1152,1139543209829376169),(1154,563012082002829357),(1155,900806791725064255),(1156,77380144826415774524842146),(1157,9150490359409638965264),(1159,1878125300434313308),(1161,123314344747336099095494722),(1166,62871706577752443885592712),(1167,76473265944715673285705885),(1180,9150296695275450998807),(1187,14610298737421724516418),(1192,1017921280006226052),(1193,9445602261634255282336),(1200,10921215642752396894216),(1204,636377653938272567027515695273),(1205,292766964685078564),(1212,981897982156210240),(1216,72845344589573134576918664),(1217,7047444454062500708488),(1219,99136086640987943144554504),(1220,140754200043701),(1221,3579051200253008257049),(1223,3394583752915957219336),(1224,1153054009651175600),(1225,3579051193653321211912),(1226,31435650392705809278074888),(1227,1153054009718333616),(1228,968389381894357087),(1230,1116972980930379896),(1231,77380587593311189900599458),(1232,140754468716734),(1245,981901280825409620),(1252,16644751480),(1258,1008926177124515936),(1263,10330559516384411435016),(1268,1080983771162443888),(1270,13577312602189103489072),(1272,2793753),(1276,1080990362527146038),(1277,176480005619772),(1278,5132068674705623946038599567777845),(1279,163283987038288),(1280,2892057),(1281,3579091739243838603272),(1282,828761848849604741),(1283,229256563884124),(1284,6383316631413488566420),(1285,106115691282594),(1286,3468379737509561810952),(1287,12618009843414641926169),(1288,1387155418501259289),(1289,3383639),(1290,3383607),(1291,2287643984011888607240),(1292,3416445),(1293,4612194978516762697788),(1294,194072191795292),(1295,563009333559541852),(1296,7564052382712138514580),(1297,1261048029516038149),(1298,131401304367238),(1299,1261055728110739476),(1300,140753462083795),(1301,1153060609606951132),(1302,1153060609002799323),(1303,544759509646406076895413289100),(1304,74959046136860937992806449),(1305,140754468831452),(1306,2398355982998929981462),(1307,1121514514916573208),(1308,37783101313563760603562032),(1309,9445872477612233072813),(1310,833250051756654632),(1311,139104932954332),(1312,8707854093673298853940),(1313,1067452076055724084),(1314,1067469668241768532),(1315,1139537714083274914),(1316,9150310206077084893214),(1317,3121473),(1318,139104395952316),(1319,141303955292224),(1320,139102986444981),(1321,68725181423645),(1322,833250051756556328),(1323,11400596804790783901776),(1324,1153058957990305951),(1325,141295566651456),(1326,1153058959735447742),(1327,3416405),(1328,13023838211936606199833),(1329,833201119059836952),(1330,1040455773166575782),(1331,3514721),(1332,2892097),(1333,176478126587984),(1334,292768064666509348),(1335,3579051200253008257044),(1336,229251731456020),(1337,833231906056503320),(1338,3449173),(1339,235303877705788),(1340,34154847844943360432480276),(1341,140754468831420),(1342,900803498021822473),(1343,139103321948317),(1344,89464347903039054343880729),(1345,12101573059248096878609),(1346,869296994543542434),(1347,67101249760377172994998414),(1348,61151627840759840220177423281523654704),(1349,1153060609002799292),(1350,262470492037476332793191841836),(1351,8892330547111032938668),(1352,846777897163399315),(1353,959370087072440467),(1354,1711436584387575837),(1355,981897982156013608),(1356,7933005284632488460420),(1357,228704928890960),(1358,1013416029701980302),(1359,10921224683490514436137),(1360,1153060607526084765),(1361,175934678769712),(1362,833250047327371304),(1363,3416373),(1364,9445872508949925167261),(1365,89464679944432381115809817),(1366,238048629997616),(1367,382843355278901268),(1368,110511187230806),(1369,84120693293128),(1370,187473242849360),(1371,869296994543485073),(1372,3579082728199984545812),(1373,3514709),(1374,16980582584),(1375,140754199945385),(1376,8892199939422498881672),(1377,1017930077441392789),(1378,1153060607593250925),(1379,207262304403504),(1380,3088725),(1381,9335052421375286984858),(1382,77380587633858429484122274),(1383,8523224521153614774407),(1384,9445872513899069612189),(1385,14647012062339038109700),(1386,8892199939422498898056),(1387,9334921797191058301081),(1388,1531292598487195668),(1389,209460992057380),(1390,563000534983155732),(1391,563003283292266521),(1392,4612100396326712680473),(1393,4612100382582011887636),(1394,176475643224084),(1395,140754468847806),(1396,77378373745326614956474513),(1397,123314603042287727034376258),(1398,15168315597),(1399,8855455092055700259016),(1400,72845455265533977341075592),(1401,3449161),(1402,15503769766),(1403,1157562007659642944),(1404,563000535318773813),(1405,31434469665959508711882760),(1406,1076487317018214562),(1407,1017933926403367090),(1408,10201260056),(1409,117659824218164),(1410,36558131129543863999969552932295352328),(1411,31435650392705809278091272),(1412,140754468847838),(1413,31435465893739874790965256),(1414,139104194666718),(1415,15839543365),(1416,15167496261),(1417,262470492258846274375257702404),(1418,1135039062660972740),(1419,1261023840260128773),(1420,8892344075504718184593),(1421,1139514621721690274),(1422,3449129),(1423,15503491181),(1424,208923115102268),(1425,869298643609600157),(1426,229256563753020),(1427,194072191664188),(1428,563003285909930044),(1429,1711436584052072493),(1430,14362771508),(1431,1261038134985170951),(1432,14021056844145768497237),(1433,4612172460519632535612),(1434,136903492436022),(1435,2793801),(1436,194069977014340),(1437,6789194545579271790725),(1438,1139531116677685405),(1439,14362673192),(1440,139103389196489),(1441,139103389196452),(1442,1139534964633067667),(1443,869295895300423853),(1444,1139514621251829917),(1445,8191196629828961018006),(1446,633893309312739995191453434013),(1447,9445818463005818855569),(1448,229254349103172),(1449,95668787273862),(1450,109413085282471),(1451,32039854985043498058162180),(1452,66497856775239681491239059),(1453,1139534965237235890),(1454,1387199400644091929),(1455,15167168549),(1456,1531348129126514773),(1457,117657945169944),(1458,563003286044246076),(1459,194068164886588),(1460,3579091739246523301948),(1461,99135754568056224505733137),(1462,563009333223923780),(1463,563009333223923732),(1464,711616573504430103),(1465,9445602264932790042685),(1466,9445872500152221319327),(1467,2292169806059954773563903186337800),(1468,1153054011731607725),(1469,292768064666509332),(1470,1531274456545533977),(1471,3514697),(1472,1585329197751697481),(1473,1535760461839237140),(1474,633898145016036472503902929055),(1475,12080308276),(1476,1139523419156750481),(1477,14227791956),(1478,1071983720074371111),(1479,279803768023161519357078847496),(1480,1040455769877504071),(1481,77378373727307818400473245),(1482,153941761531912),(1483,810733705034899477),(1484,9334881263145278742681),(1485,8338666980381257539604),(1486,1787965337157812228),(1487,8338491321853378076692),(1488,563000535318700052),(1489,208923115102300),(1490,2150098845719631791801134055735300),(1491,208919893876828),(1492,1261030437330010129),(1493,9445818464106471563440),(1494,1017933926738911410),(1495,702614874425565238),(1496,1711436584052170821),(1497,175933739245630),(1498,1531305793096949828),(1499,229254349103124),(1500,75564874335441879278280861),(1501,1040433780048076967),(1502,99136086609449551411879944),(1503,1585320401323089951),(1504,66497856896837421320347788),(1505,1387155418031357977),(1506,117661971939383),(1507,1585320401323122719),(1508,194069977014292),(1509,851279847053607069),(1510,16107044951),(1511,124259109470341),(1512,71635791567149200395419796),(1513,34156139369260889183748144),(1514,141303955292272),(1515,990912328638914717),(1516,846777897163235461),(1517,124258572673188),(1518,1035937873579024425),(1519,7379400274594278998037),(1520,1265544484197007380),(1521,124257968619629),(1522,1153060609606951100),(1523,140754200043689),(1524,139104932602025),(1525,34155733401264832295149588),(1526,900799097895395409),(1527,66497856775238581711151237),(1528,841874186793285181288087486549),(1529,1139548159443697837),(1530,154485746286640),(1531,3579082725447514095624),(1532,139103388934308),(1533,186930197864468),(1534,127008760733831),(1535,67102393472023290916814995),(1536,16912449623),(1537,16913186940),(1538,176473294159880),(1539,2433305),(1540,1261037034399662085),(1541,414377896640167956),(1542,680094126972280852),(1543,154487558414356),(1544,4612122914324513988628),(1545,130856582103199),(1546,140753462124734),(1547,1022420481855627428),(1548,99139185693982980500168729),(1549,99136086640974748669059080),(1550,1022418282630906004),(1551,1153058956312453295),(1552,99135754491495030840434705),(1553,5030552625516973389041000359534712),(1554,137451705065567),(1555,1080943079768596521),(1556,8855121781692070961176),(1557,71939277553794800009076881),(1558,1085498365033455778),(1559,954848893111279751),(1560,8855337958878606925848),(1561,6678505075586893078685),(1562,1139516821281816738),(1563,4612122919273994035229),(1564,15973802182),(1565,8855301925678172479529),(1566,544992733879058480),(1567,1134992872366907446),(1568,9445818455308029493410),(1569,9298059818841827450941),(1570,1080973869852729385),(1571,72241841135667323954593926),(1572,138004548583588),(1573,9445732860525622345887),(1574,1072087508416986776079123554312),(1575,1441214007528095785),(1576,1657386792460812336),(1577,1884247),(1578,3023129),(1579,968373436358566035),(1580,9150454357554480742416),(1581,869296994542600208),(1582,120410953269398),(1583,1531277205727518788),(1584,1153060607257723039),(1585,1261054626988498963),(1586,436900847076155412),(1587,9150589481488167305336),(1588,77380587624848482054406264),(1589,3394583745769534332948),(1590,42041906434598488161255642210712928304),(1591,77380587498728999716487330),(1592,139102650900639),(1593,4503234731298638596562915014361230),(1594,9150589481488032718968),(1595,1531292598890307652),(1596,869292042378199056),(1597,62870636594536924620849285),(1598,62871559003799854209179781),(1599,139103120662718),(1600,911199133069589422702045438032),(1601,911201249501394458749705191504),(1602,9445602263833278406813),(1603,6383334645262242160775),(1604,1585329197751697485),(1605,119996218156275477900419097),(1606,1261048030589820950),(1607,1585335794821406800),(1608,9150553421901131186296),(1609,1531292599292960835),(1610,139104060186812),(1611,2398355985746165415956),(1612,139104395968702),(1613,1139542110049312935),(1614,1396146124343336982),(1615,208915598762076),(1616,114859759342597481028878381),(1617,1711436584052072507),(1618,1261054627659587589),(1619,544975689837912084),(1620,462804790350056340991316879557594156417028),(1621,1135029716073283614),(1622,1153054011261845680),(1623,229256563695693),(1624,141295566585920),(1625,1153054011261960382),(1626,130857387614409),(1627,1085494518957662409),(1628,990910129817288852),(1629,122609975345182),(1630,175934544551998),(1631,99139259480959275338375193),(1632,108312969494662),(1633,1261048030589820948),(1634,1441220604597854239),(1635,10920940888539839766533),(1636,1531274456545304595),(1637,623997346814183088106639982782),(1638,990910129816248341),(1639,544997683828957251),(1640,65893578449967793822720146),(1641,8117535783463230546077),(1642,544992733879042096),(1643,1441187618108071967),(1644,732948758678933967724783665156),(1645,72845418376549429549342860),(1646,65894390187793823386845316),(1647,72240106916522971331068040),(1648,8892330548759025148061),(1649,16175128739),(1650,14905446628855839596585),(1651,981902380337037398),(1652,32038858770779428822024222),(1653,130857119236286),(1654,999917329072046230),(1655,22065294554938933353062420),(1656,1950105370647273477),(1657,17614238560735380151456110419145769004),(1658,1085489568940392610),(1659,31435023117832309941911560),(1660,89464348038150891455676424),(1661,614066016483056349791312355348),(1662,1153060609002537147),(1663,1085494517078286505),(1664,12101960436988187844616),(1665,2031830),(1666,563003286043983901),(1667,1121528813870366817),(1668,9445818455306821451935),(1669,633898146085952130729416843421),(1670,2398324448454548594696),(1671,1004420928631373854),(1672,1004420927825969182),(1673,1035941177416278159),(1674,139104932954300),(1675,163279154626568),(1676,31433842382079911780335624),(1677,18777455051249496808386898365258080264),(1678,1585335794821480533),(1679,1585335794821480477),(1680,16979878000),(1681,103366442524835),(1682,1130504673687797908),(1683,999917328869679127),(1684,154487894032464),(1685,3579091732646768836616),(1686,8523395679381877997718),(1687,1134960438653132854),(1688,1017926228882333860),(1689,66195625320336024197562508),(1690,1040455772025454726),(1691,31132238211059700178690070),(1692,1080995317645164735),(1693,9445872508401847353550),(1694,1153060609002741965),(1695,62870636662092569238446220),(1696,53198639737299335484866695),(1697,1080990361453142057),(1698,7895918079571503816727),(1699,186931204554819),(1700,1585320400517718047),(1701,11437274089914821238809),(1702,1711436585125814325),(1703,981886983952621719),(1704,1585320401457192977),(1705,15680241429891399876688),(1706,1085494516742758562),(1707,13154680941),(1708,1153054009718317232),(1709,207264452165712),(1710,139104194404542),(1711,81304430810679363213336642),(1712,202866405638224),(1713,34156213156237184021954608),(1714,8523413693230765883526),(1715,62870636653085369849487496),(1716,122058341343343),(1717,132506319233197),(1718,1080973873006977129),(1719,15839584420),(1720,16712081592),(1721,55616491367525793297211525),(1722,15839584452),(1723,139101174489250),(1724,15503040581),(1725,15385624957713340080188),(1726,139104932995256),(1727,139102516682909),(1728,136905171460193),(1729,828761849185149061),(1730,477902286077402023408285507729),(1731,10478448742390829391892),(1732,1126036810940031135),(1733,14020966716625669070893),(1734,1531276106215890964),(1735,137454457340082),(1736,950367285595668612),(1737,7268863942938726662278),(1738,1441187618577842207),(1739,12544222866020157857817),(1740,1950120765420961833),(1741,139104932602037),(1742,1153054010657718447),(1743,9445732861074572828822),(1744,1387144422915022868),(1745,69823804902881143901438114),(1746,16980517084),(1747,127008761307337),(1748,846776247090618516),(1749,1153058959735447774),(1750,111225344864159681416273961),(1751,4462669916623847844076646281920645),(1752,13909313446075121041416),(1753,1153052361591742654),(1754,1153054010859184318),(1755,1387155418836803613),(1756,31435650392701960651415560),(1757,1080973868241920017),(1758,139102986444957),(1759,869298094323605652),(1760,1153052361591603359),(1761,1153054009651085471),(1762,9335178530960543547549),(1763,1013428127752831126),(1764,1139548159443837116),(1765,111229919670200760267186217),(1766,139104932823228),(1767,139104932823101),(1768,124259109470357),(1769,132506655056073),(1770,77380144799411770892746909),(1771,54710129053215347442876561),(1772,139104932839614),(1773,1441187619047546897),(1774,77379554490089513994952861),(1775,207261498900500),(1776,11363757346092111798297),(1777,8191322758108935348359),(1778,139104396001444),(1779,6936804533563708219540),(1780,8744680027829260558468),(1781,1441220604597878837),(1782,1062973769558466741),(1783,1261048029516054545),(1784,9445858997602965242062),(1785,8191322758109539254407),(1786,633898146713357608616604434592),(1787,127007083274375),(1788,1441187618913443871),(1789,77380144857966262831538351),(1790,117106042126360),(1791,15503753380),(1792,72844459150362295791755409),(1793,1013430877135978650),(1794,111225344864159680946372625),(1795,111225344864159680946511889),(1796,1135039063399170237),(1797,6789217066326523355284),(1798,2695489),(1799,8892371076208741654664),(1800,1062973768954380456),(1801,9335174030110164943016),(1802,1878069770600489028),(1803,206716307120201),(1804,981897982155882520),(1805,136903492550680),(1806,77380587633858430155210914),(1807,1878069770264682541),(1808,131957436235919),(1809,139103388999853),(1810,136894969708568),(1811,1265580220472336404),(1812,34155991763780352061521928),(1813,544992731194376212),(1814,1261030437329993745),(1815,7822338331541218173093),(1816,61151627840759837748313717404443615249),(1817,9482747966750479745108),(1818,4612122914322164924436),(1819,139104396042404),(1820,8781650096413811916950),(1821,968389374981496855),(1822,8338666993577611722837),(1823,16711950520),(1824,16711688373),(1825,1531292599292960788),(1826,1585320401322975249),(1827,75566387103578757971460242),(1828,106115422920873),(1829,16711688376),(1830,136905372786914),(1831,1139548160853287132),(1832,1585329197751640141),(1833,139105000104124),(1834,34155733495842073737371668),(1835,1315111018065862660),(1836,62870599741582824055120008),(1837,169880721203220),(1838,237502900961340),(1839,9150292209824074612856),(1840,136905372475561),(1841,12876304794493026664514),(1842,262463237744553761983627837444),(1843,16712081639),(1844,3136239260595290284057),(1846,111225344864159682557190192),(1847,436899197473169428),(1848,9445872508952139899081),(1849,17614096554156082120614521895129235460),(1850,9335047910074916995096),(1851,122113314174702019414515753),(1852,633901772789696058665725083805),(1853,1153060609002700976),(1854,77378373754336014173970577),(1855,1153060608667254963),(1856,954848886466486293),(1857,8744747577974843482260),(1858,1126026915335495870),(1859,864795044384989340),(1860,1040455773166289031),(1861,1040455773166313607),(1862,963883583378350217),(1863,130857387704455),(1864,8523395679382683246727),(1865,8707818078075520057476),(1866,93695551328666361425813529),(1867,1531332181376016404),(1868,1531292599292960836),(1869,309519165997544756919495245870),(1870,1126036812013772990),(1871,954875284611965077),(1872,15089914069593136472110),(1873,4612122914324849532953),(1874,257513593465923043311625748505),(1875,20771337592410081520240230993746149422),(1876,1319612968828518444),(1877,1711436585126027349),(1878,89464347903039054343864345),(1879,1035941177416278183),(1880,11806208970290171781141),(1881,626465972009548977187404972164),(1882,1261038133911388179),(1883,25390246427791075900964868),(1884,33853944816841031409844268),(1885,122113314174702019414540329),(1886,106397573658627413568462856),(1887,1010265462141191375150966882370),(1888,15089828501747556081668),(1889,1639378441399312428),(1890,11806425149670295044141),(1891,13577312605488242360365),(1892,111225344864159682288812109),(1893,1585320400853270605),(1894,274854728760860953956114251806),(1895,12101532538946816909380),(1896,111225344837124888237309997),(1897,8781690634858912858247),(1898,193528878342224),(1899,1950105372258115613),(1900,1878054376632131613),(1901,119989023840511190087385094),(1902,139103322226878),(1903,13577348635934729969705),(1904,89464347790445215033270289),(1905,111230030337156604477898832),(1906,57430876234641815261855886),(1907,6004316231097827095129925926305796),(1908,1711436585125814331),(1909,9445602259984517972128),(1910,11363487112520941248532),(1911,89464532510089730620424200),(1912,59847953106111429574983815),(1913,16175128774),(1914,14610298723676822274079),(1915,7121289988698641997972),(1916,66498484090646673965162644),(1917,16175128742),(1918,1153060607996166317),(1919,9445872513898868383906),(1920,1139537714419056815),(1921,9335070422577039343748),(1922,111225344855152482161532969),(1923,477899565477699965141404532760),(1924,981897982156111924),(1925,14905446628856175190060),(1926,119860593524790),(1927,1035947774888738918),(1928,1139543212379611298),(1929,1085497815277756578),(1930,111225344864159682556985361),(1931,132506319167657),(1932,1335350),(1933,1153054010657595551),(1934,105014904504479),(1935,122113314206249757130080309),(1936,684593876228808725),(1937,810731501515096085),(1938,59243416400319521383055493),(1939,14905446628856040955950),(1940,1139511872942481555),(1941,5192910948732926531045456912556152),(1942,1126026915335233695),(1943,140752388079727),(1944,77379443584413201310408854),(1945,127006747828393),(1946,52896740328292604724740232),(1947,53199193144132843315757192),(1948,6420241645857945133211),(1949,5131994375935408803559223275454609),(1950,17614096554156082120668585983861948447),(1951,1013398437381013534),(1952,684615317376630808),(1953,1153058958460182727),(1954,140754200043673),(1955,981897982155915292),(1956,3579091732649453518896),(1957,8744680039376146169992),(1958,6678405983748827086872),(1959,99136086609449551411879953),(1960,1121498023382663192),(1961,55616823422433217687486599),(1962,55617081744409742328144007),(1963,15089819494548301324294),(1964,55617266207344130883035289),(1965,77380144799411771899764896),(1966,117277168079803543099482116),(1967,99135754550044025355288644),(1968,9150287705672744869909),(1969,9298239987572444135557),(1970,76171181955672715442585733),(1971,8264843990133075779605),(1972,1035908187637710935),(1973,138553901154391),(1974,139103388934313),(1975,1085494518957334694),(1976,614065413200864267834006642710),(1977,4169401060404111065105),(1978,89464347903039054343880711),(1979,136904701657263),(1980,2031703),(1981,1135039062660710564),(1982,8338883194402104443012),(1983,8523413693230765883529),(1984,3023169),(1985,1157562008867749952),(1986,636377351706817655673439297705),(1987,1013431426018943123),(1988,202864257908784),(1989,19647332181198187853430801),(1990,1441214007528112175),(1991,1126021966526398639),(1992,76171182090807096301387908),(1993,633900564269799409041410375839),(1994,1139537714419056847),(1995,132504910110884),(1996,815249950523097250),(1997,8265145769249046364316),(1998,72846304045459243500118178),(1999,76473819441644812828483746),(2000,1139540463332327612),(2001,10330505457795518857223),(2002,619042563678369192688057835670),(2003,129755862343813),(2004,126455716831366),(2005,2535563671855448907461402672087084),(2006,194065480204308),(2007,111229698309275175898185797),(2008,1585329197751697425),(2009,34154847921514998585786385),(2010,9445818463005617758384),(2011,13422485576),(2012,3394592769463074103316),(2013,1878047778220187677),(2014,633883637574105654933947916441),(2015,101166882300067),(2016,1441214007528112145),(2017,837766848812695697),(2018,4169401061503622692881),(2019,9335169517714511872120),(2021,3394583751268568899604),(2022,1121502422502916148),(2023,140754468593854),(2024,136895640698934),(2025,128452537793668148296753200),(2026,3579060207449779937300),(2027,74959046177398833338679416),(2029,1261048029516038161),(2030,1121502422503186484),(2031,851279296895164548),(2032,6862963503626974257287),(2033,9150287688079015387221),(2034,9445872513899808006341),(2035,15503753253),(2036,124258304303237),(2037,1040455772025315463),(2038,1080956277666684982),(2039,1139537712271302818),(2040,8523413677835724071074),(2041,127007083274373),(2042,1040455772025454739),(2043,140754468577468),(2044,981897982156275784),(2045,5192923329041194566371423450169506),(2046,111225344864159680141066285),(2047,41210530509533317509903960959219826808),(2048,810742502202318983),(2049,1062973768954421416),(2050,6653125571957956327228293180325929),(2051,16711999695),(2052,1531353630845345812),(2053,8523328117690885988497),(2054,126454038454296),(2055,1153060609606656157),(2056,1004414880512729160),(2057,1261030437330010119),(2058,72241841135667323954593925),(2059,67103463518288104782012566),(2060,702608274738290709),(2061,1139547606264234008),(2062,8486204919017993052181),(2063,614061785242782280780928786494),(2064,136354877866039),(2065,15089945617330784911409),(2066,122105418783588687511167017),(2067,66498779238544706290983045),(2068,67103020796430335752716433),(2069,9335169515514951745656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598598,get4 s2598598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14bc4b2855312ad 0x8345e7452f873a 0xa1c13545678bf6 0xd941b9879c9cd7) (w 0x14be354852e9f93 0x14bc354901b1131 0x2d6222dc6b108b6 0x9bc1ec452f8216)) (q (w 0x1d2a137c36d061e 0x541fe474b8b56 0x106420a84790022 0x2d66032873288f3) (w 0x109603284251419 0x68404e81770fd1 0x134c6ad4a0d8336 0x4d48094d5b9c2e))) (q (q (w 0x4d609a84249fb3 0x2102212ceb10481 0x18ac3d04841880a 0x404e0bf80149d63) (w 0x9aa5b8c13716e1 0x1e54212501b8cb2 0x34a40ac44258f9e 0x40be2ef87c4a05b)) (q (w 0x2eec818c00f1ac9 0x1ae4337833f0e96 0x35fc2aa85fb1b02 0x16ac3708389110e) (w 0x237c3f586bb0dfe 0x116c07a852d0aa6 0x116e1ce8b8b1ef2 0x1d2e70b85b71701)))) (q (q (q (w 0x3cea443c45b170d 0x162c54648df8396 0x134c1678f489e77 0x221e4438b009e93) (w 0x3f3a580c0b10191 0x107477950339aee 0x21c403789aea06b 0xe4c5058636a06f)) (q (w 0x40e628286a48c6f 0x18dc505864f1a29 0x17a650085e8a077 0xf2a81ecbe7122d) (w 0x40ba81fc26304ce 0x2f840ad502f8cd2 0xdbc07a873c97c3 0x149c5168478a083))) (q (q (w 0x191c6c08d750cca 0x7dc7268902945b 0x41162e48daaa087 0xc6a6e1c3c51b85) (w 0x7c40fa838f0656 0x3cbe1d28f2e83eb 0x67a4b0c9610c05 0x1a646f64cd199a2)) (q (w 0x28ac6be8a8b1c26 0x187c4d44ded8c8e 0x24a26a1cd43135a 0x350c49689210c3a) (w 0x411e07481569c27 0x7127cac5cf1f29 0x131c233405780ae 0x3f2473b5049899a))))) (q (q (q (q (w 0x13342c585eea097 0xeac15e83d68b17 0x9aa825d04b209b 0x348c47142e185c2) (w 0xb3c3148cd49a47 0x98613087c0a09f 0xf641e982cb1e15 0x398e73185948f83)) (q (w 0x3b02828c07902dd 0x1a458b505380d2 0x41560348c08962f 0xf6276fcedf13cd) (w 0x181a82bc373058e 0x4166202863d03f2 0x1c461086850482 0x35a41354c2185a2))) (q (q (w 0x3cb431e86550cf6 0x1aac4404d698d76 0x18c43198ee2a0b7 0x3f267e487c09dc7) (w 0x1f022dbc5b70d69 0x22aa793c7591e4e 0x94100505d86de 0x1cda012c309060e)) (q (w 0x418607c905f81da 0x418e4b1862712a9 0x2f5a6d0c0f51b41 0xdbc1e94bd78a0a) (w 0x419e013844ca0cb 0x1cca770c2d11dc1 0x14aa511c0f31446 0xaac129452b882a)))) (q (q (q (w 0x1c4c38d897ca0d3 0x41b62b785aea0d7 0x6840cb848f0be2 0x7842fc506f81a2) (w 0x279c2698ee2a0e3 0x41ce2c28b6e9dc7 0x35344bb507581fa 0x199461c5077928a)) (q (w 0x41e63918ddc9873 0x28b283dc1a702a9 0x3f40aa4a2d8e26 0x41fe35889caa0fb) (w 0x39b210fc21b043d 0x121c32150818c56 0x184c5aa8610a107 0x34ee3818d3a96ab))) (q (q (w 0x255a842cf810d01 0x349c22750878d56 0x21143b68b7f02b2 0x4b439b4d27908e) (w 0x1b92844c467024e 0x193e32783938726 0x422e49e839d127d 0x4236434806f1345)) (q (w 0x56a847c65319cd 0x26ea848c0fd181e 0x10f2849cce7073a 0x26fa84ac4b10022) (w 0x40844b25097a10e 0x426e002814ca133 0x427636086bb0b5d 0x3ec0ad80210a2d)))))) (q (q (q (q (q (w 0x204452f881b0eda 0x2f5e2ce8bd6a13f 0x428633684350c21 0x428e6c58ca310bd) (w 0x279a852c6a712e9 0x173476e4c5198a2 0x429e35d86e29dbb 0x42a6779805d1df5)) (q (w 0x16343f48cd3002d 0x255a855c5790b0a 0x3082856c959073a 0x20941ad4c2189ae) (w 0x1bfc1a9435b8f3e 0x1e7e59181a086a7 0xfba857c37107a1 0x18d2858c1e31646))) (q (q (w 0x1cc48c50b38066 0x5540ad812f12aa 0x17642e98f08a16b 0x3efe1788fbea16f) (w 0x7c413286c71ef5 0x155c20d426583ee 0x180424b80090aba 0x24440fb81f10c06)) (q (w 0x1aac4064f7b90f6 0x3c00480132173 0x7dc0f99030a177 0x3d7e2428f5e83e7) (w 0x394a586c5cd1619 0x16b46e44e538d76 0x12f42608e389b93 0x3c476d4e39838a)))) (q (q (q (w 0x3dee85d8f7a9db7 0x348a21ec4b10879 0x2672691c8e3071e 0x170c2f350318d4e) (w 0x7dc0f8863aa17b 0x3e267c48e6c8c77 0x1bec39286bb0df9 0x4306358880ca17f)) (q (w 0x430e00780090026 0x18ec30185410835 0x10fc0fb81f10012 0x431e355899ca18b) (w 0x431a864c63f0d95 0x3c6400780090026 0x430c40490c52197 0x431600780130012))) (q (q (w 0x348e471832d1a45 0x2062866d0bb1339 0x19dc13250cf8d4e 0xe742a5880884cb) (w 0x24009841111ee 0x23cc0fb81f1001e 0x9948658915218a 0x1b3c41f885083ef)) (q (w 0x104685c899c84cb 0x232441fc5dd0a75 0x160436748c9917e 0x432e1ba8f0aa18b) (w 0x1fc440690d18f82 0x1f3c3e183a51dba 0x1db40ac80650e66 0x3bc07d8e17108e))))) (q (q (q (q (w 0x189c6e381251c56 0x151c4ce85450fba 0x1fa42a488290802 0xfdc0fb83ff0a7a) (w 0x29fc1b387f0a1a7 0xb2c162836110be 0x2e7486983d707a6 0x1f3c3b6815900ca)) (q (w 0x3bc07d88471e8e 0x20a47158e1701ee 0x26743f485490c4e 0x151c29e81250fba) (w 0xfdc3e18dc70a8a 0x11ac23883ff08ee 0x158253fc1f70802 0x434e21f8f478d66))) (q (q (w 0xd5437f8abf0179 0x20cc33d865d0dee 0x1b842bc8b81102a 0x345437f86a50c7a) (w 0x100c0a890d31096 0x134c28886bb0802 0x11ac2388a7f13aa 0x1042869c1f708ee)) (q (w 0x434c41450d58a9e 0x1f641e9836121aa 0x1042869c3d7059e 0x11c48698ff90a96) (w 0x434e0fb847708d6 0x38ac6ad81251331 0x32e429f80e90fba 0x7dc20083ff07fa)))) (q (q (q (w 0x435e29f8ff8a1ab 0x299c86a85791702 0x29fc4ea86b5108a 0x7dc23b846b08e2) (w 0x43642a0884aa1b3 0x434c3f485431052 0x7dc23b846b08e2 0x267431390d6a1a7)) (q (w 0x11ac23884770a82 0x318445f50d783ee 0x203407e835518d6 0x20a441d80bd0af2) (w 0x153c55f86a50dc2 0x1fa485c884b0dfe 0xb3c3ec90d321ae 0x100c1e983d706c2))) (q (q (w 0x11dc23584710802 0x37623ecc6bb03ee 0x15e42dc8f771c3a 0x18745c085ed1032) (w 0x100c2a587dd09a6 0x11ac2388a7f13aa 0x1bfc35d81f708ee 0x37c46b4814ca1a7)) (q (w 0x15e42dc8e7f0a76 0x1f742698b810bda 0x27541ff854f0a96 0x11dc235847114fe) (w 0x1bfc3e588330cee 0x100c0fb84010d4a 0x1f3453390d30d76 0x5323ecc4110fb2))))))) (q (q (q (q (q (q (w 0x100c58a4d698bba 0x7dc1fe867708d6 0x1fa23ecc7d91cff 0x153c2a088291d46) (w 0x5640778b58a1a7 0x24143b68f0b02aa 0x1fa45c0909f1036 0x1f0c2a585410fba)) (q (w 0x11c453f89d507ee 0x20a4092847708d6 0xffc2ee853b028a 0xeb445f81f70802) (w 0xff485590c70fb2 0x11ac2388a7f13aa 0x43525acc1f708ee 0x1f743a586270af2))) (q (q (w 0x3764863474b8a7e 0x22fc2ee8b590fe2 0x20343ec83a5075a 0x203486990c696b3) (w 0x11ac2388a7f13aa 0x2d6441d81f708ee 0x29fc3a589d4a157 0x7dc23b846b08e2)) (q (w 0x42ac3f88dd9133a 0x20623a5c7d9074a 0x2a9c30d8bc31fce 0x41f407e87651c56) (w 0x7dc1fe874b0fd2 0x37644ce8b591076 0x1f641d290ab0fe2 0x1d2e07e8e2a8c37)))) (q (q (q (w 0x5440928d690c35 0x22fc1d6880c8c37 0xffc30d853b0bba 0x186e3ec81f70802) (w 0xffc40683ad1191 0x1f640fb852d0802 0x1f6430d88288fb3 0x1f662c790c88c37)) (q (w 0x20ee07780fb0e65 0x179a464c07313bd 0x392c4bc49df8b0a 0x11ac23b84710c36) (w 0x34d417f4a7f83ee 0x2f413483bf1d3a 0x1a9453f832f0672 0x10041ff84030cee))) (q (q (w 0x11dc238861b12f2 0x39fa197c1f708d6 0xcbe208832f0d76 0x339a208c0a3032d) (w 0x11ac238832f2182 0x40e2197c1f708ee 0x3f439e4a7f8d82 0x35a631589f296b3)) (q (w 0xd3413183c30745 0x3f9e0978ba89cff 0xc1c18481010401 0x2c19750ab86c6) (w 0x1f458050c793d2 0x1b445258c4ea193 0x288e5118fc89497 0x902567c07b159d))))) (q (q (q (q (w 0x16242f74d179a2e 0x40b2869c4cd1f93 0x10d461c502d80e6 0x34425b80c69873) (w 0x435e5938b80a1ab 0x3e2286cc6490bfd 0x11ba86dc2cf0c56 0x42ba86ec4d5029e)) (q (w 0x131c29950af859e 0x1cc67c50df8b7e 0x194023815899f3 0x438e0398d26a1c3) (w 0x2a7f5cfeb1a69 0x65a872c5a90b3a 0x612873c0d901c2 0x3cc825456f8ade))) (q (q (w 0x412e3168eac81e7 0x682146c1c90519 0x10321a8c19906a2 0x175423c50e988fa) (w 0x43b60768732a1d7 0x43be19582f104a1 0x206a878c38f1c11 0x12241fc4ed79dae)) (q (w 0x145c664806300e6 0x2aec58b815b031a 0x122607b876b0ef2 0x2792664c5fb0461) (w 0x1c3465650f38d5e 0x2a346728cd6a1eb 0xee426684c70eb2 0x206c6518d8b0bde)))) (q (q (q (w 0x1dac3b68a190f9a 0x190a66bc5850eca 0x133426986cb1656 0x2cae50c88210b0a) (w 0x362c87bcef507ad 0x2cac2f7881b0f9e 0x161450c8ca319ca 0x17bc1dc90489657)) (q (w 0x1ccc39b8b2b1022 0x318c6528c8d025a 0x2cae2c28cd71916 0x23d42f78bb11671) (w 0x19447da4b398b0a 0x3374214800a99af 0x12cc2478f0899bb 0x1abc49944b38ad6))) (q (q (w 0x168c6d74fb59286 0xadc05f4daf88da 0x24cc2a08b02817f 0x412624a8606856f) (w 0xcfa87cc0731325 0x8d487dc6b90a9e 0x1840028822a1fb 0x101424a89930836)) (q (w 0x3db4303887f0bf6 0xa0487e89170a9e 0x152c49e86ff073e 0x34543598a41030e) (w 0x208e4a682b72116 0x3f3c2e990491e11 0x422c37f88231bb2 0x25343598a41056e)))))) (q (q (q (q (q (w 0x16e426985e89047 0x230c6ec8949216a 0x2f9c31b887f172e 0x208c2a78c711aee) (w 0x24ec49e86ff11c6 0x15e468a908b0a96 0xadc3598a41030e 0x19cc3e245e9929a)) (q (w 0x2d242cf8f090bb2 0x34542f488a5201e 0x1aec47186b31482 0x253415b908b0dfe) (w 0x205430e8d528bd3 0x3c2480385ef1286 0x238c1ea85790b3e 0x34e2339c4d30dfe))) (q (q (w 0x16c4239856d1b1e 0x9ac1aa86731c3a 0x37643e2865d056a 0x290c3298655216e) (w 0x1aec471863d0c8e 0x152c2f1893b0dfe 0x19ce4a682b72116 0xd34411c2b504d5)) (q (w 0x1a5a521cdd90f8a 0x203c35c90fb0492 0x12cc37f8c35073e 0x42dc24a8d750b5a) (w 0x34542f482871486 0x253415b908b11c6 0x12ce33986b31482 0x4bc67c8c071919)))) (q (q (q (w 0x21fc49989171c26 0x3a1c2a78be70c6e 0x16b46ba89430966 0x177485b88c3092a) (w 0x17a40fc82871486 0x1acc3398a411a2a 0x152c49d86ff11c6 0x12ce4a682b72116)) (q (w 0x422c25985471281 0x320215bc94d056e 0x208a223c405088e 0xd3434b8695051e) (w 0x17a61778b3a8967 0x180430184972165 0x16e45b24673841a 0x2536725894a9047))) (q (q (w 0x29065d484d91a51 0x2532521cc150069 0x2cee49f894b1fba 0x3f32603c0e506b9) (w 0x3382640c94d1606 0x1ebc85b4cf98bba 0x238c3318d071aaa 0x34a62a389410e16)) (q (w 0x34a44a1c6af1285 0x35c2694c94b1676 0x34a64a58d291f9a 0x254e0ee89531f79) (w 0x34e64a5854f1675 0x230c430812f1481 0x1b0c2dc85dd156e 0x1c2c47186f70df6))))) (q (q (q (q (w 0x151c4a08d291292 0x3f3469c887f1676 0x252c4a68339122e 0x18ac2c28d629483) (w 0x152c2a0893b127a 0x19744a484d9056e 0x3c262a0893c9aa7 0xadc41b8a671a3a)) (q (w 0x41262a5893a9fbb 0x1be42dc8fdd2102 0x354c4308ab70d86 0xce448b8a410cba) (w 0x252438588e3129a 0x2cec2a389411a52 0x3f9a520c2bb1296 0x21842c28fb11402))) (q (q (w 0x230c499893d122e 0xf142a08a85156e 0x25244718a41077e 0x2cec2a389411a52) (w 0x34e443f894b056e 0x4bc646904890c3 0x252c59d8d3910fe 0x34e626990489483)) (q (w 0x206c69c8c8f1e11 0x34a44a48a410eda 0x2cec2a38941056e 0x250a520c9331296) (w 0xfc47e68b230cde 0x17740e68b930df6 0x238c52088c3078a 0x21844a58b3b0e16)))) (q (q (q (w 0x21864a5870b207a 0x56a1acc3591701 0x24f40398b971c4e 0x21fc2a585411276) (w 0x253419c833b122e 0x2184452894b056e 0x43aa430c94b1902 0xb7c59148a58bb6)) (q (w 0x230e5c981cd170a 0x24ca471c4e91ab1 0x322c4a349178d56 0xb7c61a899e9287) (w 0x39e17e80e6929b 0x11e44cfc6491ae9 0x2cee7d685ee9483 0x2fa5c2c0e30aed))) (q (q (w 0x1945ce40bf8982 0x17ba5c9c06b0983 0x42a421d4c358b6e 0x1c3c6d54c819de6) (w 0x245e48b894a9a53 0x18024a5c71b1299 0x9c5ab494d953e 0x34e63828efe953f)) (q (w 0x34ea6a9c7052065 0x125c7f24d3b8b9a 0x39f617a8e7c9ab3 0x3bfe33485d90fe9) (w 0x3a2a63dc08518f5 0x1c3c34b4f098bf6 0x3f762de8a8c9f9b 0x6fa7f2c5b70bd5)))))))) (q (q (q (q (q (q (q (w 0x2c4643805f1e72 0x103202fc1cb0296 0x13044a3479b8f36 0x113c874844c8983) (w 0x2adc5918bc09e73 0x1b046f84bc185ba 0x412620c8cb8a07b 0x2a32659c70f1965)) (q (w 0xebc75344a98952 0x3a9e66283d707b2 0x34f2845c541122d 0xad45844d3d8e02) (w 0x42ce35d86f91c3a 0x42ca85ac4c71a91 0x3b6440850b78e02 0x43a61ab82a69db3))) (q (q (w 0x3db2875c5350df9 0x126420d50fd8bf6 0xa0415350ff806e 0x13ac86442a7869a) (w 0x2adc1de8ee4a203 0x18b435a4ee58396 0x44160b6803ea207 0x2e96093812d1749)) (q (w 0x441e093812d1739 0x2432286c50d15fd 0x2bfe0f881f71c6e 0x440a3f9c32f0fe5) (w 0x36c6039862d1b62 0x2d6a486c1f71219 0xb3c6774b5b8a12 0x30166028c4e99df)))) (q (q (q (w 0x42698c2111a61 0x1fca53fc66d14fe 0x30ea884c1090232 0x29f411f8c27984e) (w 0x442e2c28b249877 0x22c2886c4790bfd 0x26cc49f89cf14a6 0x24bc6b489aea21f)) (q (w 0x294c45c4d699ada 0x37fa6b6c9bf13ee 0x17ec23c910d1bd2 0x127c24c8d749bd3) (w 0x103c7a58d748933 0x127e2fd8bfd0866 0x1b4c14c84811519 0x362c65183d907a6))) (q (q (w 0xe4e32c83928903 0x191c6ba87351c6d 0x184c1158bca8da7 0x82c5618da9109e) (w 0x3fc239ac3310bf6 0x4142888c6990d86 0xbec19750518286 0x444e1918215063a)) (q (w 0x348288ad0bb1415 0x13dc83841f783ee 0x2c660f08b1889ef 0x17ac2f6857d19e5) (w 0x1c0c85942b38566 0x146a690c5a519e7 0x5e40e14b839706 0x410e821890ca0e3))))) (q (q (q (q (w 0x370a671cce31219 0x3efc4864dc38e1e 0x2fbe0ed8bee9f7f 0x212288bc3391581) (w 0x16b473c41f583ea 0x137e38d84de9093 0xd6a71cc5df1c71 0x1c6d7435b8c62)) (q (w 0x12ce15384b29b5f 0x372273cc90d1e61 0x107c86f4dc98d76 0x2f060ef8bc0883f) (w 0x4aa798c2cd1f15 0x72c506412b81da 0x3e2e64f90a2941b 0x43d2240cc9f0901))) (q (q (w 0x18844ae50a389e6 0x144c592462192aa 0x3a0c1a850df86e2 0x2eec8775119913e) (w 0x17ec6b5820b1c92 0x146464f8a9ea1df 0x18c483b4a9f8a2a 0x446e207899ea0ef)) (q (w 0x1a4430982a516a9 0x1c343609044a23b 0x286452f8a9ea08b 0x15c41528612a23f) (w 0x1c446ee51218d32 0x5ec0bb90c69bbb 0x3ccc1058f7ca247 0x1a2412c4f7d8bf6)))) (q (q (q (w 0x3df439a86010066 0x43bc2fd8f330416 0x1c7c4c446898662 0x43be2b286ce8e6b) (w 0x56c0ac81331ead 0x13362668ecaa24b 0x19439b8f571d69 0x180a765d12500d6)) (q (w 0x17ec53251278826 0x44a608a8ef694cb 0x4472880c0a52201 0x184410a820b08a6) (w 0x114e6ba8d6f0bf6 0xf5a88ec66f1865 0x20ec6728e772196 0x1db43e78fd9144e))) (q (q (w 0x39de35789a8944f 0x217a865c35b0cf5 0x2d246e2512b9726 0x175c0e490169b8b) (w 0x44be3558966a25b 0x1d02898c9f11191 0x35d23a0c9670a8e 0x19bc2b851338936)) (q (w 0x44de3578966a26b 0x44e60bd85990aed 0x82c7248a8504a1 0x192c88a513b8656) (w 0xbc438788ed1212 0x198c78d8b5491db 0x3b0467888009213 0x3c6e21d8d3499e3)))))) (q (q (q (q (q (w 0x44f661982111eb1 0x290a89fc4951ae9 0x1be2521c7070cc6 0x1cda8a0c6c10bae) (w 0x81c1a8514383fa 0x44646ba860121fe 0x7e455751458bf6 0xf3452786b8955f)) (q (w 0x1c3c6564a4f8672 0x14ec37786a4995b 0x451e0068059017a 0x3d2e2078f4b0bfd) (w 0x376a8a4c6a713c9 0x744828514b8f9e 0x45362e18758a0a3 0x2136897884d13ed))) (q (q (w 0x27928a7c5c3128d 0x454610c82211df6 0x3f62501c0731405 0x3d5c76080630096) (w 0x33c471a404b81f6 0xa74151804b0a32 0x1d645468ce507ae 0x12e2dd85bf08ce)) (q (w 0xa8e0aa905302b5 0x16ec2338aeb1f91 0x1a0a678cebf0b7e 0x211453385e7184a) (w 0x43da612c8431066 0x422c49e4ebf9916 0x34046ff4ec18b0a 0x3ab410c81f915ea)))) (q (q (q (w 0x1cc5798b1d047e 0xb8617682e09a03 0x24fe5c38547127d 0x181a5c3cfab0d95) (w 0x43447c64fc98922 0x1945c987331f16 0x28640aa815901de 0x206c40887cf0eda)) (q (w 0x3b0415b4f8b9702 0x65a760c93f1282 0x206a0cdc19b093a 0x16341d0449da296) (w 0x2ff469a43a186ee 0x153c5814e8d9d1a 0x3e368038c809607 0x1a92581cb031265))) (q (q (w 0x20c2072c0e501c6 0x19746d690539a02 0x18ac16784d31b02 0x43466bc86caa117) (w 0x43de52f8a190a2a 0x217c16283ab07ad 0x241484f8f8b15a6 0x2864651881b0f9e)) (q (w 0x24cc7c5cb811022 0x3b0449e8e4d1292 0x24dc4a28b2d0a82 0x250443f893b056e) (w 0x1acc4308935127e 0xade7da8b030bf6 0x3aaa430c64b169d 0x21fe41284670c86))))) (q (q (q (q (w 0xade15b854b1659 0x4432499caa31db9 0x183c37e49358cae 0x1974840460f8a76) (w 0x24ee87f8292926f 0x56c0ac812d1ead 0x318c23389471726 0x24f61dc84cd216a)) (q (w 0x412a49fc4810bdd 0xeac39849418576 0x2516387873a8e63 0x3f024a4c21914c9) (w 0x19648534b03875a 0x5141e28e38965b 0x8ce0288232969f 0x3e8a760c06b08a1))) (q (q (w 0x11cc81e4fa38266 0xade15b891688e7 0x225a25ec4bd1a25 0x23f248bc8b701ee) (w 0x35dc63f4d13865a 0x1bec153869298ff 0x339c2e7866909c6 0x191c5f285970b42)) (q (w 0x2f9635d88fb1c9e 0x3d6a689cd13056d 0x17ec5aa4e4f8b9e 0x1ffc15b4f5b8cc6) (w 0x3ed646e89c48fff 0x15d2724ce49056d 0x339a07fc0ff06de 0xada81ec5970b42)))) (q (q (q (w 0x12145d8438f871e 0x17242e78ce69763 0x454e2fd8d6aa297 0x45561c582e907e1) (w 0x40b28abc6c10df1 0x374419151598b82 0x161c4e04dd1982e 0x2c8c5e08f36a2b7)) (q (w 0x2d9e5b38b809e6f 0x2adc17483c120e1 0x319e2ec8c66a0e3 0x3d12401c5851005) (w 0x3d162ae89ad0e3e 0x278283fc54b20fd 0x41fc4b1515d8d5e 0xadc39a907f935a))) (q (q (w 0x45862e98472a2bf 0x42e08d810b0fe5 0x39aa8b1c2ef04b1 0x117c56a9117055a) (w 0xfcc1fa834d0966 0x1c7c19c82f11f7e 0x117e07e8c10869b 0x31e427a8cad18a5)) (q (w 0x1ac448c8e2d10c6 0x3f472188010eda 0xfc4789869695ab 0x3a72608c2f509ea) (w 0x192c34c8a0b1bea 0x263c20286070c06 0x1c7c608886b00da 0x7e41a6892511f6))))))) (q (q (q (q (q (q (w 0x3f41848bc306c2 0x161456a8e5b0b0a 0x34521a6c0fd069a 0x40ec31b8ae71bea) (w 0x300c1ce88fb0e3e 0x41fc2aa8767069a 0x17746c4434da2be 0xd362a5834c8e3f)) (q (w 0x1d9e4aa8e671ced 0x2d8a1a6c34d20fe 0x22244408ad58a96 0xd367a2834d16c7) (w 0x30462ac854b08e9 0x269c2a38fb71349 0xd347e8834d1822 0x137c1f18d7c869b))) (q (q (w 0x75443143e383ee 0x302c3b68b711c5a 0x1ac42c28e431002 0x15545c58c1181fa) (w 0x303a3f5c5590fd6 0x7544674b8b81fa 0x554716812f10d6 0x270c07e85851716)) (q (w 0x2cfc3f589591366 0x15542ac854b1806 0x39841a6876707c6 0xada1a6cf4516c6) (w 0xd361a683e38e6a 0x152c4e54735979a 0xd344d687350ecf 0x172e2e59138869b)))) (q (q (q (w 0xc2239ac5cd1a71 0x1aac4f947eb86d2 0x121c3ea4b3f869a 0x1f560c7835e890f) (w 0x1d945b1ca5f1c85 0x297c07e8e42979b 0x2cfc4b14c79907a 0x377e07e8dde967f)) (q (w 0x119a6fac6a91389 0x213444d4e5b8b7a 0x39ae10791289cc3 0x39de2c2858d115d) (w 0x14ea74ec6a91385 0x1a2c31a4f1399ba 0x2b0c856845d04b2 0x37fc3008529092e))) (q (q (w 0x255a31ac6b90bf6 0x3a420285291706 0x38fc4ad468b86e2 0x3a44ab8ae30b0a) (w 0x72c0ce4b83856e 0x23142c6834f114e 0x435c43183dd06ba 0x134c01a8ff11faa)) (q (w 0x22044aa895b1f66 0x155c2aa85530a4a 0x2c5444f849b1706 0x35c44b1868b1aea) (w 0x17ec074896706e2 0x253c35c895911ce 0xadc10381f91c96 0x221a292c6350416))))) (q (q (q (q (w 0x82c29290ad0aae 0xeea292c9590c6a 0x3ba45c982990f7e 0x283c0ad8deb07b2) (w 0x284c3b587c710aa 0x1e8c3d58aa70e8a 0xdc420e812b061e 0xce4121894f15ea)) (q (w 0xc5c01c8217056e 0x37fc31e828b03f2 0x25544ac895b1aea 0x15542a085530a52) (w 0x59c44083fb01d2 0x48c0068d648257 0x156456180390486 0xce44a78ea312b6))) (q (q (w 0x255c0b388810bf6 0x10ea1ddc2b70256 0x17fc69a84bb08aa 0x98c145800d16aa) (w 0x17ec01c82170246 0x11547fa81228a53 0x14a46ff8ac30076 0x4ac0b385fb0776)) (q (w 0x2bac48489628777 0x39bc15188c50b72 0x20445df85eb0bde 0x200452f85850eda) (w 0x101421f851b1fa2 0xc5c48c8dff1586 0x3a429683bb157e 0x1adc4af83fb0bf6)))) (q (q (q (w 0x4ac4ab81671102 0x18d6202898e8777 0x85c039828b0bfe 0x3a8c4a783391232) (w 0xc5c01c8585056e 0x151c4aa8ac312b6 0x255c1dd89590a96 0x3a40b388810256)) (q (w 0x105432d40398bf6 0x4ae2fd8dff0c02 0x18f45254167842e 0xeee15b83711c22) (w 0x2824300828f17a1 0x18e42e088c48d17 0x3a41dd868b0392 0x16145298add114e))) (q (q (w 0xdc44ac895701ca 0x258c1678967056e 0x3c32072c919129e 0xc540d043bb926a) (w 0x229c060860c8f47 0x12243e6460d987e 0x447a3dfcc4f0913 0x1f1c2dd85bf0c7e)) (q (w 0xb3c62786391496 0x3bc1fc45bf8b0a 0x14547ec8ca51ca2 0x297c28f8a671c86) (w 0x16143e387c90f9a 0x33c47ab82a287f3 0x24d6592882e9213 0x2462504d0531cd9)))))) (q (q (q (q (q (w 0x2af41998a0fa116 0x221c51689631102 0x284e2ab854112b2 0x221c5098d9b129d) (w 0x284e2ab854112b2 0x3e6a525c0bd16b5 0x26844748f0d0b3e 0x401c6bb8a471fde)) (q (w 0x284c2f1871711ce 0x1b4c5154b8392aa 0x262a5e8d0fd1f3e 0x90c4538dff080a) (w 0x10d4338861507aa 0x255c2fd803511ce 0x1ae4856854f1102 0x2b2c29a8af49317))) (q (q (w 0x14241a780e31776 0x1b743298f0d16b6 0x1aec87e85fb0dc2 0x2f444b184d31316) (w 0x284c5c190ad21f6 0x2e024c5c95511ce 0x262c2bc8d9b9792 0x239c87d8bd112c6)) (q (w 0x42b42a78b831e46 0x262e4aa8a1312ae 0x262a587cb0f1571 0x283c4b1498b8dfe) (w 0x22042fd871312d2 0x255450990ad0a9e 0x283e4c58b83129e 0x39be4a7908b12c5)))) (q (q (q (w 0x39bc6f6c6d31bd9 0x262c5078abf1232 0x42b42a788811706 0x42b24c5c9551426) (w 0x42b2507c5550a96 0x262c4ad85530a8e 0x854708498b941e 0x2c5432d841b0c02)) (q (w 0x98c117843b08d2 0x17ec5aa86130c22 0x78487f87a28877 0x18f443185ff0c02) (w 0x1f9433e8e07114e 0xb3c68087c91062 0x22042fd8989129e 0x24644b1862b0ab6))) (q (q (w 0x399c21d865d1fa2 0x256c2a985590a8e 0x262c4b386b90072 0x18042028aae8f47) (w 0x19bc5914a138bfe 0x294c45381e30342 0x3c8c19f8a13113e 0x239c2fd87a3056e)) (q (w 0x399c21d855b12ae 0x256c2a985590a8e 0x262c4b386b90072 0x306c06888628f47) (w 0x1f8c20282850066 0x1ff458a865b0836 0x284c28c889f0936 0x1cc4ab82b71e46))))) (q (q (q (q (w 0x15e44b1862b1102 0x17fc71786009427 0x19f4453863d0b46 0x34043e488310fca) (w 0x284c4c4894f059e 0x17ec3d185f50be2 0x18ac2ad888112ce 0x19747e8891912c6)) (q (w 0x15642a38e670876 0x1c244c5895b0aa6 0x294c45345f192b6 0x14947be82b7228a) (w 0x1c842fb85f30ce6 0x262c4b385fb0d6e 0x154c4ab85470ab2 0x45122fac5f112b6))) (q (q (w 0x218c2bc88a703c2 0xdc47d98add14a6 0xe415b8f23129e 0x17d435c8abf17ce) (w 0x3f444c5896712c6 0x22042a989570ab2 0x39342f8895b0ab6 0x3a8c4a745f18bf6)) (q (w 0x2f9c7a882b70beb 0x262c4b386b9157e 0x385454d45f78be2 0x2cca3d1c585080a) (w 0xdc43d18d750c7a 0x25547be84d3056e 0x17c44b385850aba 0x262c2fb86b70ce6)))) (q (q (q (w 0x255c73389630bf6 0x3e147be4a13929e 0x17da557c5fb1e66 0x22025aac9570e16) (w 0x253c5098b839d46 0x2abc15b85f112ce 0x17ec73386b70ce6 0x2d544c589570bee)) (q (w 0x284e3858be68bef 0x404a5aad08507b1 0x2b3c40685070a56 0x2d5415d82d310c6) (w 0x2ccc2bc858d114e 0x2e141ee45078ace 0x17fc88685270a46 0xadc1b885070c7a))) (q (q (w 0x253c32e898b12ce 0x401c2a085251426 0x17ec01a86e70dd2 0x1adc6b8896309a6) (w 0x17dc2aa89550be2 0x1804147812a8a0f 0x3ddc283820b1bce 0x17ec35b85251ae2)) (q (w 0x4ae2fb85411316 0x107c09a80f91ce5 0x23145b885c11faa 0x229c43191190396) (w 0x15e42c6857d05a6 0x134c50d8b3316aa 0xdc44af83fb12c6 0x18f44b3894f056e))))))))) (q (q (q (q (q (q (q (q (w 0x2dc429941359c9a 0x134c2bb91410b72 0x29fc4b1835d06aa 0x447338ff12222) (w 0x2bd46b2841d0976 0x105429182070486 0x4d42ff86010a4e 0x4ac35c8abf0072)) (q (w 0x22044aa89591426 0x17dc2ab85550a82 0x19744c5896711ce 0x4ae2fd85f1006a) (w 0x255c84085851269 0xdc419f85570a02 0xd432e83cd059e 0xadc09589190bf6))) (q (q (w 0x262c4b385f112c6 0x15c436083ba826b 0x2f481c441f91ce 0x140b382670776) (w 0x155420f8f1b001a 0x401c733812b1316 0x17ec2f880350cde 0x227c24d819882cf)) (q (w 0x2adc8018f0d02f2 0x23141db83f12282 0x20447168bbf10c6 0xd844008a5f0eda) (w 0x294c22f8e43114e 0x255c2c28f231822 0x253c19d888102ce 0x239c2fd8959026a)))) (q (q (q (w 0x401c15b812b1232 0xe435b85f11cce 0x67a09ac98b12ce 0x1be424d853106ba) (w 0x99c1df86c31c22 0x9ac32b8b0e8777 0xd433784990776 0x2cdc28b441f8bf6)) (q (w 0x107c58a84051d62 0x294c22f88a706c2 0x255c26985851e46 0x150487d888112aa) (w 0xe409a854f0a96 0x246447385fb0d6e 0x399c4b182b70256 0xe64c589670be2))) (q (q (w 0x152c4408e6f12a9 0x4ac48c85f10a9e 0x255c0728b82826b 0x1b9c4a7813502ce) (w 0x399c01c86b90e16 0x17c401a898b12ce 0xe615b812b0bf6 0x5e451040e59c82)) (q (w 0x263c45380e9070a 0x3c344cf840521f2 0x35ac13582f9175a 0x4d446286650cce) (w 0x1cc072894f1656 0x1504440895512ae 0x239c1fd854f0a96 0xd44c5896712be))))) (q (q (q (q (w 0x4ac48c85fb0be2 0x1e3c41740e58072 0x18ac51c90810c7a 0x35c44b182cf09a6) (w 0x178c4aa855f066a 0x17ec2f880350cba 0x259c01c812b1232 0x4d607289571316)) (q (w 0x1043b688111211 0x145469a880114be 0x1061fd840508aa 0x287c69a841d0095) (w 0x2c5431e847b093e 0xfe41b380411aea 0x17ec4b185bf120a 0x256448c895f07f6))) (q (q (w 0x262c4b3895701ca 0x1574440812b087e 0x17ec72685f1026a 0x25547268e6e8083) (w 0x1042ab85551102 0x24642fd85f1129e 0x10601c8e410256 0x17c47208e671cdd)) (q (w 0x220401c812b1232 0xe62aa89550aae 0x134c3158faf130d 0xd62fd80350cba) (w 0x1042c2803912ad 0xe62f8898b12ce 0x52020c3631421 0x437c5a8404b8a1a)))) (q (q (q (w 0x175c35b915681cb 0x27d475189bc8257 0x24c484589b0826b 0xfe625a84f882cf) (w 0xd209ac135112d 0x405a20fc7e31066 0x105c005449f8bae 0x141e3a089da8a03)) (q (w 0x3e42286c5c922ad 0x15b46c745258016 0x8ac1bf452b8d8a 0x409c297832e86ff) (w 0x2dac21287e68a5f 0xe74458453380e2 0xa8c678456d915e 0x10d42ed853a8547))) (q (q (w 0x4c609891588b7f 0x65a2e4c0370f3d 0x152c4d3456f8ade 0x39343318c148be3) (w 0x185c12387ae8bef 0x167c2d689ba8d8b 0x26c444389a48dcf 0x1e3e35880388e83)) (q (w 0x7e43cfc4051bfd 0x24268368196910f 0x292a49ac41b12a1 0x1c4c6f64951800e) (w 0xeac094912a9317 0x1db41eb815502b6 0x20e41b1836d0f9e 0x134c1fd868116aa)))))) (q (q (q (q (q (w 0x1d145ae8dfe8d03 0x26ee55c881b080a 0x3ccc4b480330e71 0x1ce62fd8abf1efa) (w 0x43617d810d0641 0x25a611582d704a1 0xf5a50dc6870c01 0x38246e84a1f99ca)) (q (w 0x17ec3008dff082a 0x6840d8819e9443 0x3282055c5a90156 0x1d943b58a190f9a) (w 0x19cc55741b186ea 0x1e3c4464a398bf6 0x2abe3c78e249497 0x223255cc78f1385))) (q (q (w 0x2ae401c86b10ab6 0xdc40728adc959f 0x221c28a40e58b0a 0x21443a28a75060e) (w 0xb4c4e54b0f90aa 0x206c3e78d7107b2 0x19ca59bc3711c8a 0x2d4636386770bf6)) (q (w 0x44ca5aec33d1ae1 0x17ec7c891450f46 0x1b1c288910f16a2 0xadc1b88add01d2) (w 0x272c269858512e2 0x2cdc4358b5d03b6 0xcf428882b7221e 0x1e8e4b885850d8e)))) (q (q (q (w 0x1b1c19e85111471 0x2acc3d18689157e 0x144435986c70f1e 0x2b3c5098f7b155e) (w 0xd4c60147a38aba 0x1ce21a9ca4b0f46 0xd4c55785110a96 0x14d41bf8b488f47)) (q (w 0x1bfc35d90b30dc2 0x16142c3889b10ea 0x15e47bd8353155e 0x2c3a1bfc353146e) (w 0x1e8c15b837f06e2 0xdfc1b886cf155e 0x37621bfc7a3056e 0x1e8e2e98b5b06aa))) (q (q (w 0x28de329913f147d 0x401c7f887a31c32 0x2abe87e85fb06a6 0x1afe35f82fd1b1d) (w 0x3dec1bf8aaf1135 0x9ac834861286ff 0x153c1bf4aaf9776 0x284c441437f86a6)) (q (w 0xd4e1a9854f06fe 0x292a1bfc1470fe5 0x36ca567c88f0a8e 0x153c55c4b0f8cda) (w 0x102a2adcacf0ab6 0x2ae63e290b30cda 0xaa406886572005 0x10143ca89608553))))) (q (q (q (q (w 0x1c43418b0b1072 0x5ac154886505a2 0x15744b6862b066a 0x155c4b7897b1236) (w 0x18ac1688d6292c3 0x16146c0865d1236 0x155c4b7839d1802 0x25b4269854f12e2)) (q (w 0xd4c4bd855b0aba 0x294c0ed88a8959f 0x2f6a154c2b70552 0xaa417c826b0422) (w 0x1ae41ee8acf10ca 0x11b424c850f12c2 0x3a3400680051f22 0x3c6c577865d0cde))) (q (q (w 0x16142fd8d81200e 0x25bc269839d1802 0x15742ab897112da 0x178c1a9897b0a9e) (w 0xaa67338f7b0ab6 0xaa6154833b1c95 0x7e411b867f0c01 0x1f8c419830b130e)) (q (w 0x145c40087fd0e8a 0x34e211bc62b09a6 0x35d432986d51f36 0x39d45cb8237080a) (w 0x262471282b7200e 0x21f42f187170a82 0x2234441887b06a6 0x19742fd88970f1e)))) (q (q (q (w 0x15e42ad82a91b02 0x1acc6fe85b28677 0x289233fc55b0bc6 0x71462583f105d2) (w 0xba659183c5039a 0x1be4801849b2139 0x30a46b1496187e2 0x1cb45054acf912e)) (q (w 0x2b3c0ef896107be 0x14e421c82e9017e 0x19742fd887d0bc6 0x21ec3378b230af2) (w 0x3e4424a8d9087bf 0x34d47f580050a76 0x17ec3368aef07be 0x126c70843df8bc6))) (q (q (w 0x34d48a38e1904ce 0x14d429885d315ea 0x1c2c33686b907be 0x10fc441867f0a82) (w 0x18ac269878f111a 0x17ec1a9887d112e 0xcec2ad82a91b02 0xcee15488831c82)) (q (w 0x2fc56781df0191 0x25429c853505d2 0x197443d887d1a6a 0x33440d043df8cde) (w 0xf7c00681230776 0x1c2c7c8846d0932 0x178c2fd866d15de 0x16146c0866f1646))))))) (q (q (q (q (q (q (w 0x18ac7208a471136 0x225c269835310fa 0x386c4458883087e 0x21ec3c7888d0676) (w 0x3221ddc55b0552 0x77c04e81a1005e 0x14d417480bf159e 0xeec0028d350a72)) (q (w 0x226c5778b230b0a 0x1c2c523866d0cde 0x21ec2f18e1b1116 0x1e3c446843f1106) (w 0x21f444b862b09a6 0x360432e85fb06a6 0xba619d855b0552 0x291c44d8a531c49))) (q (q (w 0xadc154888310f6 0xaa419d82e910ea 0xaa44418e410f1e 0x2b5444442e99cce) (w 0xaa6154803905d2 0x400a174c42b2015 0x3e641ee433b850a 0x1ae42ab850f0cde)) (q (w 0x3dec1a98217066a 0x11b42ad8d810bf6 0xf7e25c8dfe8777 0x272a215cc470461) (w 0x24941d690db1c9a 0x17ec01c82a906a6 0x1acc5598d810cba 0x12e62ad878f1496)))) (q (q (q (w 0x35d430083bb0835 0x155c35c91530d0e 0x15746238005001a 0x156c6c08353066a) (w 0x44f445843bb8bf6 0xb3c269866f0742 0x12e446783bb1396 0x3dec35983351566)) (q (w 0xaa41a989251496 0xeee2ad878f1b02 0x26948408d991071 0xdc42ad8d810cba) (w 0x272c16783bb056e 0xd4c3c789250552 0x17ec7268a4b0aba 0x12e62a788768777))) (q (q (w 0x1b2a33fc54f0775 0x42044178a19163e 0xaa41678d810cba 0xeec2a5887d1112) (w 0x156c445858506a6 0x10e40a58d2c90f7 0x85411d861b0432 0x179c2dc887b03f2)) (q (w 0x18ac269888b0b0a 0x20dc53388390f2a 0xb3c6c0865d2102 0x152c44482a90ab6) (w 0x37f41a9887d0776 0x186e1dd852d0d66 0x225a43dc54b0775 0xddc6cc488d8a9e))))) (q (q (q (q (w 0x315c6d688751072 0xaa46c0861b0cba 0x18ac2ad84d30776 0x225c43b887b1112) (w 0x186e1a9867f10fa 0x1f2c6c08833126d 0x186c15b8371189e 0x225c167887b1112)) (q (w 0x156c1a9867f10fa 0x436c444461b8552 0x21f46c0854b0cba 0xe41d683bb06a6) (w 0xeec2a7855b0552 0x399c1dd888d0c36 0x3acc6ac8f028777 0x1aec37f8abd066a))) (q (q (w 0x155c2158c03000a 0xeec1a985fb0aba 0x14ac70c455d8a9e 0x2b3413588e905f2) (w 0x19bc19f8e231636 0x401c35d86ff157a 0x157444d85fb1b02 0xf347bd855b06a6)) (q (w 0x368a154c3bb0552 0x16b4517422f845e 0xeee37f90b286a7 0x70e05a83c90385) (w 0x70c6198bcb0821 0x30ca084c10902ee 0x10460e181970146 0x431a2adc1371a89)))) (q (q (q (w 0x3e1c2cc855d8022 0x542ae45998b46 0x10ec80a8f908abb 0x16147c5461b8bf6) (w 0x21ee09781588cff 0xf7a18bc3171585 0x44d46c743df8bf6 0x143c1ef82110622)) (q (w 0x340f9861b08da 0x143e2fd8333188e 0x194c2d083150dc9 0x1af4849487d9686) (w 0x223663786e10ce2 0x22342cb86d51c8d 0x37fc6ba8311062a 0x143c711887d0836))) (q (q (w 0x17ec623800d000a 0x1adc664833303e6 0xadc15481510abe 0x5442af8e671c7e) (w 0x156423a41f38552 0x23420f9c03903e6 0x1e4c3b5887b223a 0x18040fc82111d5a)) (q (w 0x1f9433e88b30c7a 0xb3c68087c91062 0xadc01c89d70c56 0x269c03988ff0bf6) (w 0x197428382a9124e 0x1ce42fd8cc91c9a 0x143e2a3854b056e 0x85420d8495147d)))))) (q (q (q (q (q (w 0x17ec15b8d750c02 0x19f432e8cc88dab 0x340441886d50c7a 0x262c4eb862b059e) (w 0x269c4b989270a1e 0x7cc2a3854b0e72 0x17da0f9c2b70552 0x151c4b8450f874a)) (q (w 0x176458445f792e6 0x150423a46d58cda 0x390401c81f30aa6 0x390415b41f3856e) (w 0x1ce66dd886e88eb 0x21f621f85ef1702 0x1cc646841f0ed1 0x18ac50482a8883f))) (q (q (w 0x22360f98d810cba 0x2a5a33fc3fb0cfd 0x1b541cd8aa111d2 0x248c33f89310dfe) (w 0x2494495892d0a82 0xe415481f3056e 0x258684582a89257 0x1bfc4748aa113d1)) (q (w 0xc8c095852493d3 0x30cc1088ac307be 0x27a44fa8b2b11ae 0x279c4e58541137a) (w 0x401c3378bcb12c2 0xfec49585fb1b02 0x1e3c21f81f3056e 0x4ae30490430552)))) (q (q (q (w 0x1adc74f80051b25 0x174c8ab8b151f22 0x17ec2a082b708da 0x28be6bd87649413) (w 0xd1c09787b902b2 0x844619826b118e 0xb24504852507be 0x25fc44685850582)) (q (w 0x25ec4bb8187087e 0x25bc80385fb00e6 0x19bc5e589710a82 0x1e3c095891b1b02) (w 0x7cc01c84750552 0x28263049043056e 0x282437f840b07a9 0x4ac6c090070cde))) (q (q (w 0x1824821847503e6 0x3602095c1f31486 0x7cc2fd820b1436 0x4ac205c2b7157e) (w 0x4424745855e9413 0x19bc7054a1b823a 0x5442fd8d811436 0x10fc0f985e30552)) (q (w 0x282409582b70666 0x2afc3758d808257 0x282609581f3056e 0x157250dcd8103e5) (w 0x243478e8bd70156 0x148424c819e8157 0xbe41ab8d8f14fe 0x47421580ab0796))))) (q (q (q (q (w 0x282423a843f0a82 0x243415b82b51796 0x4ac378866d0bf6 0x127443e40ab9436) (w 0x5ec0cb81cb10de 0xf7c30085250522 0x2cac46b8f1d0422 0x27a44fa89bd0b0a)) (q (w 0xfec49590db13ce 0x2f2c32e8a09074a 0xc5c336890d056a 0x4ac37586b90bf6) (w 0x157c29682b71436 0x178c15481510156 0x1a2a0cbc43f03e6 0x3c743ad872d036e))) (q (q (w 0x28bc6464357830e 0x231c1a3812f0f72 0xb4443283570796 0x161415d82c10592) (w 0x25bc55c897f111a 0x65c4bb891b12f6 0x1ae457780ab062e 0xadc375866d0de6)) (q (w 0x61c21f81f30bc6 0xe423a82a91412 0x17ec09582b5121a 0x272a055ce671436) (w 0x25c449289611f1a 0x11d421f81f30f1e 0xddc517815a8257 0x22dc4fa89170b0a)))) (q (q (q (w 0x2ac0a88e67137a 0x7cc4b082a900e6 0x15741888bac832f 0x194c8038abd11de) (w 0x10142dc8dff1aea 0x245c2c389931406 0x262c57f89bd116e 0x2ac21f8151032e)) (q (w 0x17ec039854108ea 0xadc154812b12c2 0xbe45d6419783e6 0x199c4cf897904d6) (w 0x84401a897b0cca 0x1da46ff87e31066 0x3dc4c9815b080a 0x65c47588a912de))) (q (q (w 0xadc03985fb1b02 0x7cc15484750156 0x145a0cbc12b0a82 0x297c419815b088e) (w 0x206c40888150eda 0x399c49684d31702 0x228c07b81f30b0e 0x65c49182a90156)) (q (w 0x102c055c12b0a82 0x82c5108a388257 0x65e15b8abf0666 0xadc055812b0fda) (w 0x4ae3b389ac8157 0xb26601854b1361 0x2ac3c78e670255 0x15542a089a48623)))))))) (q (q (q (q (q (q (w 0x1b1c33b8196862f 0x12243f241978622 0x25b41678c4306af 0x248445689a308ea) (w 0x65c15483110d8e 0x2ac3c783171cee 0xddc1ab440b83e6 0x39044b84357859e)) (q (w 0x22c449283570857 0x39dc205854b1366 0x2ac18b8311056e 0x7cc3c781970552) (w 0x271c2a589aa86af 0x1f1c50c8a9e8817 0xfec3ac8f0b07ae 0x18fc4428814888f))) (q (q (w 0x2002244ce5109a2 0x1d642238f0b155a 0x25b416789050912 0xc441fd892108ea) (w 0x65c6c0865d0072 0x2ac3c7840b03e6 0x394475385c4893b 0x39044b882cf0bd6)) (q (w 0x200452f87cf1022 0x7cc18882b707f6 0x152c49280ab0816 0x14863c78197093a) (w 0xb3c4828489088d 0x152c49285210856 0xe418882b7093a 0x7cc0cb8d810cba)))) (q (q (q (w 0x10ae055878f0816 0x111e490854b1249 0x65c2238b2f0071 0xaa43b280ab0f1e) (w 0x3bc07d8ca88913 0x41341be449d9c86 0x1cca1bec7bb0f3a 0x14861fd837d1d6a)) (q (w 0xaa1a3c34715f9 0x1d3c04c852100d2 0x7e42318fb106fa 0x8441a3837d1076) (w 0x19046ba8601080a 0x214c75586cf0c7a 0x122424e87fd1576 0xfec3e387651022))) (q (q (w 0xc4433b890d056e 0x36042fd80390552 0x102c1ab818703e6 0x2ac3c78197088e) (w 0x3aaa015c42b08c6 0x297c50c8c5f1af2 0xae0f9842b0056 0x132c87b8811191d)) (q (w 0xae0f983110056 0xc5c4d1854b1365 0x2642c2802a8133 0xae05581f30f1e) (w 0x9ac47487a31ff1 0x388c803866f1636 0x7cc15b85fb1b02 0xb241888677121a))))) (q (q (q (q (w 0x65e2a580ab0056 0x2ac01586ff0591 0x157417c852a868f 0x401c3378c6f04d6) (w 0x17ec6c08e231682 0xe740cb89a5068e 0x2ac0f982b70592 0xac1888677121a)) (q (w 0xac35880988057 0x1572015c0390156 0x3fbc69c856b11d2 0x182482190fb148e) (w 0xc0433b86bb0dfe 0x31ac46740ab8056 0x23a42ae856b1b12 0xcfc5238fef0af2))) (q (q (w 0x360433680ab157a 0x116c04c80fd0072 0xac15481510602 0x19dc35d86092086) (w 0x15b42cf855c8157 0x39a41b0836f11d2 0xaa46ec90b3074a 0x1bfc30490430056)) (q (w 0x1b842b5855c832f 0x7ce35d86ff11d2 0x15b42c38ed70bd5 0x65c2dc81f31692) (w 0x410c015866f0cda 0x116c4b88d810c12 0xaa40a8802b0602 0xd8473441978cee)))) (q (q (q (w 0xaa42ee81f3120e 0xc4637f86d50056 0x23a4456859f1ff1 0xe94734836106de) (w 0x25b41888dd92166 0x2fa40cb854b0daa 0x26418b86770156 0x544015830108b6)) (q (w 0x1bfc30490430552 0x174c3628ff88157 0x1bfc2a58eff0a6a 0x33fa0cbc6631afa) (w 0x293470e84b308ae 0x40bc46743118d76 0x15e42b58c6b2126 0x65c3a08e710622))) (q (q (w 0x198c5218d07067e 0x2ac1a6812b1afa 0x3f418b86c70072 0x544180845b0132) (w 0x1824821802b0552 0x15644e140ab8dfe 0xc0422d86c70e82 0x4ae15481510056)) (q (w 0x2ac09585470be1 0x4ae4a88eb28157 0x28fc85986532295 0x116c0cbc71511f6) (w 0x5442af802b0602 0xc46055843f0552 0x157c1888f952079 0x544015830108b6)))))) (q (q (q (q (q (w 0xc46055843f0552 0x2bd4121900116a5 0x12ec33886b9062f 0x37fc67386550db2) (w 0x149c2cd85a71aea 0xc442a989c31b02 0x544015830108b6 0x19c418b43478552)) (q (w 0xc5e01583010976 0x17ec00285671e35 0x194c1a78a7e86af 0x9ac51f90b303e6) (w 0x363a1bec5fb1dfa 0x4432205c5050d7a 0x9a405e840b211e 0x90c6b2800d06fa))) (q (q (w 0x3bf418b8357042e 0xc0422d88fb0d72 0x17ec15481510056 0x3604055843f0dfe) (w 0xc442a989c3145a 0x544015830108b6 0x1b8218bc3470552 0x25c405e87170706)) (q (w 0x249478d8961001a 0x544015830108b6 0x2f62fd843f0552 0x2aba0f9c34f03e5) (w 0x2f40f98bbb1efe 0x1af420580e31596 0x2fe4291900719ce 0xd1c18b83df1bfe)))) (q (q (q (w 0x154c4e18a2d1396 0x116c47d85fb0622 0xaa40a8802b0602 0x157205ec0ab087e) (w 0x3fc20f9c59f0b5a 0xc4657f85fb21fa 0x10fc3898bd11bd9 0x2bfc05e85410156)) (q (w 0x28dc095855c862f 0x10fc01583010622 0x17ec05e85410156 0x1e8c2ae40ab862e) (w 0xac1808e110ca6 0x1e8a095c2670bf6 0xc4605e80ab0bf6 0x8341fe850b0d7d))) (q (q (w 0x157432983df1aea 0x2ac0958f090622 0x401c18b8aff017a 0x2f61b18b7a8157) (w 0x4ae2cd85a70ab9 0xbf40254311948e 0x145a18bcf9d0097 0x1d1455d885521a2)) (q (w 0x2e6c0fc830b0f56 0x26cc2fd80fd0b0a 0x270c01582a90aaa 0x2ac164854b0ab2) (w 0xb2601c86b1087e 0xd1e1548adf0055 0x56c28b84450bdd 0xaa43b58abb14ce))))) (q (q (q (w 0xd3e05582c91362 0x24c4439833922c5 0xaa4030807300de 0xd5e05582c91362) (w 0x7e41ab879f1325 0x1eac6db8bc312fe 0xd1c4e08587069e 0xac15480f50156)) (q (w 0xd5e529802a869f 0xd5c4da85471365 0xd3e055834f0a0e 0xd3c2a985411385) (w 0x2ac1a389ce86af 0xd1e1a7854106ae 0x17ec1a7c2fd07b9 0xcec1f843579b02))) (q (q (w 0x17741e28c4b1646 0x293c19dc70b0cde 0x24540158301039a 0x3ac21bec5fb0156) (w 0x1f8c4988bc3110e 0x1d943b48a13154e 0xdf446d812f02aa 0xb244d8803909a6)) (w 0xaa405589c101fa 0xdf66c085410056 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,207993875794555024665588318212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,11364509433485181943848),(21,16711999540),(22,7674638256168252850309),(26,7464738898073741101205731343147016),(28,16711999542),(32,11363577191111498047513),(37,1017926779175133331),(42,113260906021007),(43,67102725648525156399890567),(45,8265100717857529208985),(47,36890438091371539232572340068531896455),(59,178283314408939000453610389508),(76,136894969708616),(77,5517478972235631742642921981149188),(84,65894057934701073666195510),(85,16980582631),(94,292768064599400468),(95,131402243891334),(96,702645110458204181),(107,761166616981053505),(113,12081062043),(114,15385147560759206092853),(115,7748474768760792842387),(117,168797668150216573936684183442075429158916),(121,53171269930242354252782666467992838150),(127,3136239260594820481053),(132,549700087313512147269352317073),(133,1080981019094589574),(134,959370086870974611),(143,39881383643390443131807643919503704200),(149,1139542661952872654),(152,29319661219451688064376857),(154,623994323171112632275012427829),(159,34156213174255431157792848),(167,176478126571600),(179,41875732759204909901896420975652118553),(191,9224371956933029240979),(193,116010960257179),(203,9335174021314072199254),(205,7564011834922329391252),(216,1265580220942393389),(217,67405731857672160349945996),(225,8191142586633432547473),(235,1085491220019667089),(236,8302003213204404322463),(245,15089819494550180372486),(246,9335174030109628235964),(247,9335174030108284944436),(249,1139542661952815261),(250,1139516820744904857),(251,2072739),(256,1315075283132653572),(257,1315079681447600132),(267,810742502202318980),(271,2150098843603716459575852614696964),(274,252559716987521837668862312452),(275,10847144912193109417990),(279,571996609764402332490251124871),(280,136905171460322),(281,126455515504777),(283,307634037273274077485330648229734387097620),(284,10921215611965601529864),(302,762591013874160361819242381318),(303,1432179870104207390),(304,1436706559140151340),(306,563016480854868028),(309,102266259734690),(311,11807303351597028188180),(321,563000536660934676),(326,8191345248066774179987),(331,13577312602188096593959),(333,10551960975468025602070),(336,137454054547615),(337,479164098140114835557433659434000065962004),(339,105016045478050),(340,16711999512),(343,113260906135695),(345,58488567378209363114513462012817031212),(347,1474612),(353,1441187618040832017),(356,16711999689),(362,152458630924802334858062705820768063848457),(368,1085469776657268881),(372,1040445326866243729),(383,1080995317645164718),(386,27807507699135889570693132),(392,76473413568229301621891234),(395,4888632711090112203472100987781267),(407,80273342496881),(413,2776768125545881733524693223777151130610688157),(419,136904700510237),(422,136902150586440),(423,9482702938456559411347),(424,5111711971772587458231506138464396),(425,5131989433544352968066905574359180),(427,77682671429235607025639521),(428,34155733486834874482630676),(429,4575283464424686731308),(430,124258908332187),(437,1711436584052023325),(446,616563962963171354477778051169),(447,8855405513423243591812),(455,139101174472756),(457,9445872497405053116589),(462,16979255381),(463,7084410015749225414812),(464,4612122911576070422557),(475,106115690315806),(476,1585320401255964703),(477,1139547609822363810),(480,869299742987010207),(490,9445872497402972487837),(494,1157556511042060466),(495,15503827108),(497,136905372475444),(499,1753209),(507,80273342496835),(508,8855513638850856059080),(509,67),(510,887298196832829572),(511,896305396087570564),(512,950348591616016516),(513,124804368744580),(515,262470492295739760873408970758),(518,1459212463857246212),(520,36889890424220163607796662250887086225),(525,954875284611965060),(527,616563959199603171691742830614),(530,1072087508490764745174706987016),(531,12027736550504854511622),(541,623994324130699164561283023016),(542,1035942826683719814),(544,732891938021799531370334461990),(553,8892402629997194018997),(559,4612122914324513988633),(563,15053020595190753755202),(565,923326993851793540),(567,1441187618913329169),(568,932334193106534532),(569,1153053461439037659),(570,16711688244),(571,986377388634980484),(572,119861063303365),(576,63144820480369490933441471402446692412),(579,4132561604457372418052),(588,15503827085),(591,8080529676185585819798),(595,13577312604388730724400),(596,2150158271677700482952799449350159),(604,1121514515318685720),(606,126457260597391),(608,17614096554156082378927485722017472516),(614,1585320400853246025),(622,2271892346101135253292025345753104),(623,9335137979321101549730),(626,9150598490336890331256),(635,77380144799411771899355281),(639,1080987069898621072),(640,119860593467525),(643,138555176222816),(646,140752589643966),(647,1153058409979633727),(654,1391662868097171476),(655,3449113),(660,571992983503425297220069687445),(663,4462657532085520261415322724122737),(665,17281931519695260432695030251784413201),(685,963857185367072791),(686,131956026753228),(691,127007888580741),(695,4482878044082744748514611005898892),(696,138000387637410),(697,1004404982089474194),(698,2398355985748044677140),(709,1585320400316342301),(713,77380587593326032367927453),(716,1080987620459790493),(729,1135030266232471708),(730,1126026915335356591),(731,23690420328),(735,8523364151436311257238),(738,262472003637517751443241058334),(740,4462617919515936926111325242949765),(741,9224385467181551575197),(752,563009331411796028),(756,7121271967703062683781),(762,58033051464416524497231897),(763,1121501866774675520),(766,1139527816062607517),(774,76168082704488503928430646),(775,619039843300095640392799936662),(781,623994323872368185235635503272),(784,1035937873579024438),(794,7268431542938203488264),(795,1139543209829441698),(796,3579091739246523285552),(797,1679523),(801,1639371844329504812),(802,1648378493358686254),(807,9445872508950931841197),(813,1135039063399170220),(816,869294245496037512),(825,9298240001317346287749),(826,126456656355462),(831,2535581006945450569919611258986521),(832,1260141845905153539117476244394433140417044500),(836,5111763977042444903178739010257049),(868,12544348980005004877844),(873,9335137995815655211208),(874,1153060608331669711),(879,9335137985368952316066),(883,9335047913376740253780),(911,1126036810470269087),(915,869294245227544712),(916,1751936540138848260),(917,1769950938648330244),(918,62870636653085369849487502),(919,229252201357332),(920,117571946960034927953240108),(921,1823994134176776196),(922,9335178524913363853474),(923,1842008532686258180),(924,8855337954478413062225),(925,9445602253386978402457),(926,270245116378267668),(927,14352044320389790793794),(929,1017882239625052213),(930,3547445),(931,14794766178158820032578),(932,130856783405215),(933,4464580486931759177750),(936,3350797),(937,3481873),(938,3514641),(939,3547409),(940,14942340130748496445506),(942,3350805),(944,212945636025492529259076435972),(949,3514649),(950,3547417),(953,3318043),(954,3416349),(955,3394471154679204233236),(956,3514653),(957,3547421),(958,3383583),(959,3547423),(961,3252517),(963,3350821),(964,262474118335261271873208705030),(967,16711999575),(968,3481897),(970,3547433),(971,3187007),(972,2629913),(973,1787975236655292420),(974,1819512527466643500),(976,99135754491495030840434713),(978,4868332964281059952614886513688712),(979,99136086640987943144570948),(982,2150190453584585897409895756611588),(983,1153054011731583152),(987,3547447),(990,3252551),(991,279802257308586338092723707929),(992,122113314206249757130063927),(993,80273342496875),(994,139104932970718),(999,3547457),(1000,14610330271413866733609),(1002,619027450555939875047811031189),(1003,3318109),(1004,1711436585461522509),(1006,900800198816596040),(1008,12138466566639385706544),(1009,3481929),(1010,1441220604597764125),(1012,954843394345042004),(1013,1387177408666705940),(1015,864771401797632064),(1016,1134987379439861884),(1017,131951194325124),(1018,139104396099806),(1020,2398346971949840908308),(1021,2398355979149095649300),(1023,869298643609600052),(1025,4612122914325856165917),(1026,119688268305299409180672066),(1027,1387177408666705956),(1028,963850593599782998),(1029,828761849185075333),(1030,80273342496822),(1031,9445872508401847091374),(1035,2287643984011888607252),(1036,1035908187637710950),(1041,1004371442890670140),(1043,13540387581146570522690),(1044,684627416702812184),(1046,33551602663459632861003820),(1049,3481969),(1050,1008886589873487968),(1053,14942245541958624911366),(1055,968389381894430870),(1056,7268526131177983385617),(1060,77380587431177754084917405),(1061,1117012568181407864),(1062,16912687228),(1063,623994624664841926109983637652),(1067,1153054011731747021),(1069,725163654659670032),(1071,1783483730447679532),(1072,1153054009718055057),(1075,900799093062967305),(1084,1391665616876118045),(1085,1261038134314082312),(1087,67798335410198960808242130852264820780),(1091,15502712869),(1098,869278299288141848),(1103,138554573168781),(1104,828761848581095571),(1106,1004420928699408543),(1109,544992733879058492),(1118,544992731194359816),(1119,711649014467035166),(1121,77380144655275689210273949),(1124,84627943648308485461057558),(1134,139104396042430),(1135,626464157218677831915835392145),(1136,62569327476838052316414088),(1137,1153054009516957872),(1138,8523364128893101547655),(1142,8892371081156141269113),(1143,76473745569078685533118626),(1144,1153060609002791125),(1146,1711436583582441549),(1148,37480722203628425615786028),(1150,8892199939423304171680),(1152,1139543209829376169),(1154,563012082002829357),(1155,900806791725064255),(1156,41875225674209645930340890209701494924),(1157,9150490359409638965264),(1158,1966243),(1159,1878125300434313308),(1161,123314344747336099095494722),(1166,62871706577752443885592712),(1167,76473265944715673285705885),(1177,11807055741589324832816),(1178,68312131146558088448114820),(1179,111229993457173206344794153),(1180,9150296695275450998807),(1181,584371778990724007074964283556),(1182,7140101458947501073167453675315225),(1183,517287690242321588260938783469957099823164),(1184,89467041343860341947531289),(1185,46525130010744942251767831227258888217),(1186,8892199931175691853977),(1187,14610298737421724516418),(1188,127008023060519),(1189,1139543209829343394),(1190,89469218532590681822986281),(1193,77378373727307818400456857),(1200,75264155175732809044598825),(1204,8523265057948710543524),(1205,292766964685078564),(1212,981897982156210240),(1216,72845344589573134576918664),(1217,7047444454062500708488),(1219,99136086640987943144554504),(1220,140754200043701),(1223,3394583752915957219336),(1224,1153054009651175600),(1226,31435650392705809278074888),(1227,1153054009718333616),(1228,968389381894357087),(1230,1116972980930379896),(1231,132506654974148),(1232,140754468716734),(1245,7160262547707035214754655492055060),(1252,16644751480),(1258,1008926177124515936),(1263,12987070831177568526416),(1270,13577312602189103489072),(1272,2793753),(1276,1080990362527146038),(1277,176480005619772),(1278,5132068674705623946038599567777845),(1279,163283987038288),(1280,2892057),(1281,29319919527911915526496276),(1282,828761848849604741),(1283,229256563884124),(1285,106115691282594),(1286,4462655056205404788154478449705044),(1287,139104932667446),(1288,1387155418501259289),(1289,16711688361),(1290,3383607),(1291,2287643984011888607240),(1292,3416445),(1294,194072191795292),(1295,122113314174702019548758057),(1297,29233155004771096251301176074476658078233057705990),(1298,131401304367238),(1299,589389830844650403275100592957845437489177),(1300,140753462083795),(1301,1153060609606951132),(1304,74959046136860937992806449),(1305,140754468831452),(1306,2398355982998929981462),(1309,9445872477612233072813),(1310,833250051756654632),(1311,139104932954332),(1312,8892371094902989766861),(1314,1067469668241768532),(1315,1139537714083274914),(1316,9150310206077084893214),(1318,139104395952316),(1320,139102986444981),(1321,68725181423645),(1322,833250051756556328),(1323,11400596804790783901776),(1324,1153058957990305951),(1325,141295566651456),(1326,1153058959735447742),(1327,3416405),(1328,13023838211936606199833),(1329,833201119059836952),(1330,127008023060646),(1331,3514721),(1332,2892097),(1333,176478126587984),(1334,292768064666509348),(1335,3579051200253008257044),(1336,229251731456020),(1337,833231906056503320),(1338,3449173),(1339,235303877705788),(1340,34154847844943360432480276),(1341,140754468831420),(1342,900803498021822473),(1344,89464347903039054343880729),(1345,12101573059248096878609),(1346,869296994543542434),(1347,67101249760377172994998414),(1348,61151627840759840220177423281523654704),(1349,1153060609002799292),(1350,262470492037476332793191841836),(1351,8892330547111032938668),(1352,846777897163399315),(1353,959370087072440467),(1354,1711436584387575837),(1356,7933005284632488460420),(1357,228704928890960),(1358,1013416029701980302),(1361,175934678769712),(1362,833250047327371304),(1363,3416373),(1364,9445872508949925167261),(1365,89464679944432381115809817),(1367,571996609321617421027366944904),(1368,110511187230806),(1369,84120693293128),(1370,187473242849360),(1371,869296994543485073),(1373,3514709),(1374,16980582584),(1376,8892199939422498881672),(1377,1017930077441392789),(1378,1153060607593250925),(1379,207262304403504),(1380,3088725),(1381,9335052421375286984858),(1384,9445872513899069612189),(1385,14647012062339038109700),(1387,9334921797191058301081),(1388,1531292598487195668),(1389,209460992057380),(1390,563000534983155732),(1391,563003283292266521),(1392,4612100396326712680473),(1393,4612100382582011887636),(1394,176475643224084),(1395,140754468847806),(1396,77378373745326614956474513),(1397,123314603042287727034376258),(1398,15168315597),(1399,8855455092055700259016),(1400,72845455265533977341075592),(1401,3449161),(1402,15503769766),(1403,1157562007659642944),(1404,563000535318773813),(1405,31434469665959508711882760),(1408,62870046294216368882516103),(1409,11806425149669825044497),(1410,36558131129543863999969552932295352328),(1411,31435650392705809278091272),(1412,140754468847838),(1414,139104194666711),(1415,1153048513301045438),(1416,15167496261),(1417,262470492258846274375257702404),(1419,1261030437598470149),(1420,8892344075504718160017),(1421,1139514621721690274),(1422,3449129),(1424,208923115102268),(1425,869298643609600157),(1426,229256563753020),(1427,194072191664188),(1428,563003285909930044),(1429,20771337609743357579739415999789916185),(1430,1139531665762648237),(1431,1261038134985170951),(1432,14021056844145768497237),(1433,4612172460519632535612),(1434,136903492436022),(1436,1711436584387780685),(1437,3579082725447514112020),(1438,1139531116677685405),(1439,131954348261448),(1440,139103389196489),(1441,139103389196452),(1442,1139534964633067667),(1443,869295895300423853),(1444,1139514621251829917),(1445,8191196629828961018006),(1446,633893309312739995191453434013),(1447,7933032302931583688857),(1449,95668787273862),(1450,34156213174242234870497328),(1451,32039854985043498058162180),(1452,382838957232300054),(1453,1139534965237276850),(1455,15167168549),(1456,1531348129126514773),(1457,1878069770600488980),(1458,563003286044246076),(1459,34155733486834876093546556),(1460,3579091739246523301948),(1462,563009333223923780),(1463,563009333223923732),(1465,9445602264932790042685),(1466,9445872500152221319327),(1467,2292169806059954773563903186337800),(1468,1153054011731607725),(1469,292768064666509332),(1470,1531274456545533977),(1471,3514697),(1472,1585329197751697481),(1473,45943793268270233488375861),(1475,63140865368411048577893565410402746412),(1476,1139523419156750481),(1477,1265562078530674713),(1478,1071983720074371111),(1479,279803768023161519357078847496),(1480,1040455769877504071),(1481,14647043593583743614985),(1482,153941761531912),(1483,810733705034899477),(1484,9334881263145278742681),(1485,8338666980381257539604),(1486,1787965337157812228),(1487,8338491321853378076692),(1488,563000535318700052),(1489,208923115102300),(1490,2150098845719631791801134525636612),(1491,208919893876828),(1492,1261030437330010129),(1493,9445818464106471563440),(1494,1017933926738911410),(1495,702614874425565238),(1496,208915598516293),(1497,175933739245630),(1498,1531305793096949828),(1499,229254349103124),(1500,75564874335441879278280861),(1501,1040433780048076967),(1502,99136086609449551411879944),(1504,544751954487240799467821211788),(1505,1387155418031357977),(1506,117661971939383),(1507,1585320401323122719),(1508,194069977014292),(1509,851279847053607069),(1510,1265580221278101524),(1511,124259109470341),(1513,34156139369260889183748144),(1514,141303955292272),(1515,120410818732189),(1516,846777897163235461),(1517,124258572673188),(1518,1035937873579024425),(1519,7379400274594278998037),(1520,2213847999418284015624),(1521,124257968619629),(1522,9445872508951267557462),(1523,140754200043689),(1525,34155733401264832295149588),(1526,900799097895395409),(1527,8117414155484079988869),(1528,841874186793285181288087486549),(1529,1139548159443697837),(1530,154485746286640),(1531,3579082725447514095624),(1532,139103388934308),(1533,186930197864468),(1534,127008760733831),(1535,67102393472023290916814995),(1536,16912449623),(1537,16913186940),(1538,34154552751081375735660552),(1539,1017931177758515355),(1540,1261037034399662085),(1541,414377896640167956),(1542,680094126972280852),(1543,154487558414356),(1545,130856582103199),(1547,1022420481855627428),(1548,99139185693982980500168729),(1550,1022418282630906004),(1551,1153058956312453295),(1552,911223011752229737491532685329),(1553,5030552625516973389041000359534712),(1554,7647087448024468304248801189298224),(1555,1080969473349263401),(1556,8855121781692070961176),(1557,71939277553794800009076881),(1558,1085498365033455778),(1559,954848893111279751),(1560,8855337958878606925848),(1561,6678505075586893078685),(1562,544992736026787920),(1563,4612122919273994035229),(1564,132506655056079),(1565,6004187514353126643102416340590630),(1566,544992733879058480),(1567,1134992872366907446),(1568,9445818455308029493410),(1570,1080973869852729385),(1571,72241841135667323954593926),(1572,138004548583588),(1573,9445732860525622345887),(1574,1072087508416986776079123554312),(1575,1441214007528095785),(1576,1657456611449176112),(1577,1884247),(1578,3023129),(1579,968373436358566035),(1580,9150454357554480742416),(1581,869296994542600208),(1582,120410953269398),(1583,1531277205727518788),(1584,1153060607257723039),(1585,1261054626988498963),(1586,436900847076155412),(1587,1117015317564457080),(1588,77380587624848482054406264),(1589,3394583745769534332948),(1590,42041906434598488161255642210712928304),(1592,139102650900639),(1593,4503234731298638596562915014361230),(1594,9150589481488032718968),(1595,1531292598890307652),(1596,13909408034862441865241),(1597,62870636635070971340005509),(1598,62871559003799854209179781),(1599,139103120662690),(1600,1085494518152282312),(1601,911201249501394458749705191504),(1602,9445602263833278406813),(1603,6383334645262242160775),(1604,1585329197751697485),(1605,119996218156275477900419097),(1606,1261048030589820950),(1607,1585335794821406800),(1608,9150553421901131186296),(1609,1531292599292960835),(1610,139104060186812),(1611,2398355985746165415956),(1612,139104395968702),(1613,1139542110049312935),(1614,1396146124343336982),(1615,208915598762076),(1617,1711436584052072507),(1618,1261054627659587589),(1619,544975689837912084),(1620,462804790350056340991316879557594156417028),(1621,1135029716073283614),(1622,1085494517749522608),(1623,229256563695693),(1624,141295566585920),(1625,1085494518689046718),(1626,130857387614409),(1627,1085494518957662409),(1628,990910129817288852),(1629,122609975345182),(1630,175934544551998),(1631,99139259480959275338375193),(1632,108312969494662),(1633,1261048030589820948),(1634,1441220604597854239),(1635,10920940888539839766533),(1637,623997346814183088106639982782),(1638,990910129816248341),(1639,544997683828957251),(1641,8117535783463230546077),(1642,544992733879042096),(1643,9445818445962918887597),(1644,732948758678933967724783665156),(1645,72845418376549429549342860),(1646,8043748802220925706402),(1647,72240106916522971331068040),(1648,8892330548759025148061),(1649,1892515),(1651,981902380337037398),(1652,32038858770779428822024222),(1653,130857119236286),(1654,999917329072046230),(1655,34154847921514999659569172),(1657,1139534415682830498),(1658,1085489568940392610),(1659,31435023117832309941911560),(1660,8892299023561633554589),(1661,614066016483056349791312355348),(1662,1153060609002537147),(1665,2031830),(1666,563003286043983901),(1668,9445818455306821451935),(1669,633898146085952130729416843421),(1670,2398324448454548594696),(1671,1004420928631373854),(1672,1004420927825969182),(1673,8892199927327266906164),(1674,139104932954300),(1675,31433842382078812268707848),(1676,31433842382079911780335624),(1677,18777455051249496808386898365258080264),(1678,1585335794821480533),(1679,1585335794821480477),(1680,1139534415682355357),(1681,1139516819536814132),(1682,1130504673687797908),(1683,7647018130941633363885791708913672),(1684,1126032413497737409),(1685,3579091732646768836616),(1686,8523395679381877997718),(1687,1134960438653132854),(1688,1017926228882399405),(1689,66195625320336024197562508),(1690,1040455772025454726),(1691,31132238211059700178690070),(1692,1139548159577956514),(1693,9335133491666540486862),(1694,139104395894989),(1695,62870636662092569238446220),(1696,53198639737299335484866695),(1697,1080990367828746281),(1699,186931204554819),(1700,1585320400517718047),(1701,11437274089914821238809),(1702,1711436585125814325),(1703,981886983952621719),(1704,1585320401457192977),(1705,139102114029730),(1706,1085494516742758562),(1707,13154680941),(1709,544997683829129289),(1710,139104194404542),(1711,81304430810679363213336642),(1712,202866405638224),(1713,34156213156237184021954608),(1715,62870636653085369849487496),(1716,1117024662406365289),(1717,132506319233197),(1718,9298276022415904407605),(1719,15839584420),(1720,16712081592),(1721,55616491367525793297211525),(1722,15839584452),(1723,139101174489250),(1726,139104932995256),(1727,139102516682909),(1728,136905171460193),(1729,828761849185149061),(1730,477902286077402023408285507729),(1731,10478448742390829391892),(1732,1126036810940031135),(1733,14020966716625669070893),(1734,1531276106215890964),(1735,137454457340082),(1737,7268863942938726662278),(1738,1441187618577842207),(1739,12544222866020157857817),(1741,4169401060405453332500),(1742,1153054010657718447),(1743,9445732861074572828822),(1744,1387144422915022873),(1746,16980517084),(1747,127008761307337),(1748,846776247090618516),(1749,1153058959735447774),(1750,111225344864159681416273961),(1751,68009641239055924328562821),(1752,4464440867097980248089),(1754,1153054010859184318),(1755,1387155418836803613),(1756,31435650392701960651415560),(1758,139102986444957),(1759,869298094323605652),(1760,1153052361591603359),(1761,132505044263071),(1762,76473782525628771802038429),(1763,1013428127752831126),(1764,139101979771037),(1765,111229919670200760267186217),(1766,139104932823228),(1767,139104932823101),(1769,132506655056073),(1770,77380144799411770892746909),(1771,54710129053215347442876561),(1772,139104932839614),(1773,1441187619047546897),(1774,8302034753246813757597),(1775,1697903792319922201),(1776,11363757346092111798297),(1777,8191322758108935348359),(1778,139104396001444),(1780,571994192466255513928947007620),(1781,1441220604597878837),(1783,1261048029516054545),(1784,9445858997602965242062),(1785,8191322758109539254407),(1786,126458199482470),(1787,127007083274375),(1788,1441187618913443871),(1789,77380144857966262831538351),(1790,117106042126360),(1791,15503753380),(1792,72844459150362295791755409),(1793,1013430877135978650),(1794,111225344864159680946372625),(1796,1135039063399170237),(1798,2695489),(1799,8892371076208741654664),(1801,1080990367829262441),(1802,1878069770600489028),(1803,206716307120201),(1807,1878069770264682541),(1808,131957436235919),(1810,136894969708568),(1811,1265580220472336404),(1812,34155991763780352061521928),(1813,544992731194376212),(1814,1261030437329993745),(1816,61151627840759837748313717404443615249),(1817,9482747966750479745108),(1818,4612122914322164924436),(1819,139104396042404),(1820,7933032301282316247190),(1821,968389374981496855),(1822,8338666993577611722837),(1823,16711950520),(1825,1531292599292960788),(1826,1585320401322975249),(1828,106115422822452),(1830,136905372786914),(1831,9445818456959310487712),(1832,1585329197751640141),(1833,16980517052),(1834,34155733495842073737371668),(1835,1315111018065862660),(1836,62870599741582824055120008),(1837,1010191112170186327141122588703),(1838,237502900961340),(1839,9150292209824074612856),(1840,16912449560),(1841,2515281262251981731506388558430236),(1842,262463237744553761983627837444),(1843,16712081639),(1844,3136239260595290284057),(1845,7121289988699245977733),(1846,111225344864159682557190192),(1851,954848891298914397),(1852,77380107892385333780930710),(1853,1153060609002700976),(1854,77380144655278989489971345),(1855,1135012122142826652),(1856,954848886466486293),(1857,8744747577974843482260),(1858,1126026915335495870),(1859,864795044384989340),(1860,1040455773166289031),(1863,130857387704455),(1864,8523395679382683246727),(1865,8707818078075520057476),(1866,93695551328666361425813529),(1867,1531332181376016404),(1868,1531292599292960836),(1869,309519165997544756919495245870),(1870,123159664599136),(1871,954875284611965077),(1872,15089914069593136472110),(1873,4612122914324849532953),(1874,257513593465923043311625748505),(1875,53171655395067583412431608611286155295),(1876,1319612968828518444),(1877,1711436585126027349),(1878,89464347903039054343864345),(1879,1035941177416278183),(1882,1261038133911388179),(1883,25390246427791075900964868),(1884,33853944816841031409844268),(1885,122113314174702019414540329),(1886,106397573658627413568462856),(1887,435607954788799593032101026912852355833881),(1888,99135754491495030840303621),(1889,1639378441399312428),(1890,11806425149670295044141),(1891,13577312605488242360365),(1892,111225344864159682288812109),(1893,123622995615123215393153049),(1894,274854728760860953956114251806),(1895,12101532538946816909380),(1896,111225344837124888237309997),(1897,8781690634858912858247),(1898,193528878342224),(1900,1589824000480419869),(1901,14647097636781151133702),(1902,139103322169534),(1903,13577884568688433569833),(1904,89464680084040120937947153),(1905,13577884560991651110985),(1906,477898356109135971996419629198),(1907,6004316231097827095129925926305796),(1908,1711436585125814331),(1909,9445602259984517972128),(1910,11363487112520941248532),(1911,89464532510089730620424200),(1912,59847953106111429574983815),(1913,16175128774),(1914,14610298723676822274079),(1915,7121289988698641997972),(1916,66498484090646673965162644),(1917,16175128742),(1919,139104395911375),(1920,1139537714419056815),(1922,111225344855152482161532969),(1923,477899565477699965141404532760),(1924,127008022798471),(1925,14905446628856175190060),(1926,119860593524790),(1927,1035947774888738918),(1928,1139543212379611298),(1929,549711271832923659125763883158),(1930,111225344864159682556985361),(1931,132506319167657),(1932,1335350),(1934,105014904504479),(1935,122113314206249757130080309),(1936,684593876228808725),(1938,59243416400319521383055493),(1939,435580207154399965940830382033066233602094),(1940,1139511872942481555),(1941,5192910948732926531045456912556152),(1942,1126026915335233695),(1943,140752387432511),(1944,2398355975300804952081),(1945,127006747828393),(1946,52896740328292604724740232),(1947,36557684857128993526488914619855372424),(1948,812186592599899355134134648836),(1949,17614238568165740544017971682778382365),(1950,17614096554156082120668585983861948447),(1951,1013398437381013534),(1952,684615317376630808),(1953,1153058958460182727),(1955,1008922878186553465),(1956,34155733495842075348271145),(1957,1017926229218082952),(1958,6678405983748827086872),(1959,99136086609449551411879953),(1961,55616823422433217687486599),(1962,55617081744409742328144007),(1963,15089819494548301324294),(1964,55617266207344130883035289),(1965,132506654720168),(1966,117277168079803543099482116),(1967,12101532537847171063878),(1968,9150287705672744869909),(1969,9298239987572444135557),(1970,76171181955672715442585733),(1971,8264843990133075779605),(1972,1035908187637710935),(1973,138553901154391),(1974,139103388934313),(1975,1085494518957334694),(1976,614065413200864267834006642710),(1977,4169401060404111065105),(1978,89464347903039054343880711),(1979,136904701657263),(1980,2031703),(1981,1335320),(1984,3023169),(1985,1157562008867749952),(1988,279807698175895001061485166640),(1990,1121528813870301384),(1991,1126021966526398639),(1992,76171182090807096301387908),(1993,633900564269799409041410375839),(1994,139103724904655),(1995,132504910110884),(1997,8265145769249046364316),(2000,1139540463332327612),(2001,10330505474288394600455),(2002,619042563678369192688057835670),(2003,129755862343813),(2004,126455716831366),(2005,2535563671855448907461402672087084),(2006,194065480204308),(2008,1585329197751697425),(2009,34154847921514998585786385),(2010,9335137986467725099094),(2012,3394592769463074103316),(2013,1878047778220187677),(2014,633883637574105654933947916441),(2016,1441214007528112145),(2017,837766848812695697),(2018,4169401061503622692881),(2019,9335169517714511872120),(2020,114912724025508),(2021,3394583751268568899604),(2022,1085497266528592048),(2023,140754468593854),(2025,128452537793668148296753200),(2027,74959046177398833338679416),(2028,1261055727171215367),(2029,1261048029516038161),(2030,17614238573113873849913672600012554271),(2031,851279296895164548),(2032,6862963503626974257287),(2033,9150287688079015387221),(2034,544992736026804316),(2035,10330424401798923231249),(2036,124258304303237),(2038,1080956277666684982),(2039,1139537712271302818),(2040,8523413677835724071074),(2041,127007083274373),(2043,140754468577468),(2045,5192923329041194566371423450169506),(2046,111225344864159680141066285),(2047,41210530509533317509903960959219826808),(2050,6653125571957956327228293180325929),(2051,16711999695),(2052,1531353630845345812),(2054,126454038454296),(2055,1153060609606656157),(2056,1004414880512729160),(2057,75566055071188231870718099),(2060,702608274738290709),(2061,9335119967121145446562),(2062,8486204919017993052181),(2063,614061785242782280780928786494),(2064,136354877866039),(2065,15089945617330784911409),(2066,122105418783588687511167017),(2067,66498779238544706290983045),(2068,67103020796430335752716433),(2069,9335169515514951745656),(2070,29319919473868719998050326),(2072,1116972980930379879),(2073,1153060606720876706),(2074,16175128647),(2075,9150485859658302169097),(2078,9335065932723589333078),(2079,105565935476894),(2080,292763114783580182),(2081,16711442534),(2082,132506655138011),(2083,1261089810957910024),(2084,990910129816895621),(2085,89464975092337560468619289),(2087,544997681681367081),(2088,6789117975588439728263),(2090,1261037035473543173),(2091,1441187617906696221),(2092,7315431461),(2093,10201538584),(2094,4464580475937247109149),(2095,123615100264518088329838596),(2096,15089733919008555704326),(2097,1080973869852729398),(2098,1441187619047645213),(2099,99135754459968181027012613),(2101,1157564208629350464),(2103,41874982203579477561631076364007342216),(2104,4503172830366779974592985813885070),(2105,563009333559468052),(2106,4612172460519162552345),(2107,1711473423597674603),(2108,72846082666534654589804701),(2109,10330604557878645956628),(2110,1261054628464893974),(2112,111225344864155832655675433),(2113,1639371844329447468),(2115,14228070484),(2116,2150158270771006118226982751887364),(2118,7822320286348798533641),(2120,414377898519240712),(2122,8486484173537817460935),(2123,16644735060),(2124,16644882552),(2125,711652314142883973),(2127,1589821251701121029),(2128,127008761372879),(2129,1085494518890438832),(2130,126456723087424),(2131,139104060407996),(2132,16175128711),(2133,762659318920865376213167079464),(2134,139102583947318),(2135,96718677764131257546350633),(2136,633893309312767021187264168093),(2137,1153060607727730850),(2138,1585320400450560031),(2139,1139543211775852706),(2140,80273342496889),(2141,1335417),(2142,12986944727638283509791),(2143,74962256325242260932788414),(2144,80273342496855),(2145,1335383),(2146,1711436583985127484),(2148,62871558931741709610090631),(2149,61147003104704681136526135748672733228),(2150,1116982327584538756),(2151,1035908187637710969),(2153,1585335794821341257),(2154,7637744768020833730696),(2155,4612194978517769330748),(2156,132506319429828),(2158,29319845655362830996938769),(2160,1261048030455603207),(2161,7647018130941633363885791709044761),(2162,995412629462950021),(2163,6936696433976968110220),(2164,860284847150874779),(2165,1126030763156365502),(2166,122406174444903459155132420),(2167,1711436584253612092),(2168,8855504620655411175605),(2169,138553901154359),(2170,1085494518890496176),(2172,29319587400947447055491097),(2174,139103724478633),(2175,116561655931021),(2176,61964864567030738534408327),(2177,206716306792489),(2178,59244191195098563556245637),(2179,14647012049144898576388),(2180,1080963426908545158),(2181,1878069770600489020),(2182,1062973771504853198),(2185,6936804533561963102321),(2186,106115691282553),(2189,132506654974153),(2192,9261337508718981775522),(2193,72543150154257864512987270),(2194,123622995615119366364012552),(2195,124258304163973),(2198,8080529675635695755414),(2199,16912449657),(2200,103064062397431580375326742),(2202,1130534913613070498),(2203,16912449639),(2205,869294245227577506),(2208,140752186753183),(2209,123615100264526885496700934),(2210,2810220604473023650107704571909958480944144532),(2212,138553901154425),(2213,1013432526067826774),(2214,1002763471934474052088797610015),(2215,980480551227337207140613373983),(2216,9298244448833222549543),(2217,132506654777517),(2218,77378373754332165681971345),(2219,140752388317374),(2221,9298113844446847803421),(2222,131956831289399),(2224,1153053461439013079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598598 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac1be8e4d13e9 0xb14340437d8bf6 0xd8c1fd8a8d11f2 0xd5c135438386da) (w 0x3304103850b1896 0x3ddc7848d750c02 0x195c7c843578bf6 0x72c5a58c7b04d6)) (q (w 0x1a0415d82d310e6 0x236c65583570c7a 0x3f448a8125025e 0x401c57781671eee) (w 0x27d415480390056 0x27bc4e08d810cba 0x399c16485fb1362 0x1504055837d12fe))) (q (q (w 0x448c46d43578bc6 0xe0c87f90b5033e 0x15ec5618dff07be 0x39440fc83610af2) (w 0x206c5e18a111702 0x5543b2876d154e 0x59c784900706ae 0xdf44bf8e6713ea)) (q (w 0x3f42fd8d810cba 0x27bc45d85411382 0xaa401c802b1362 0x323a0b3c2c90156) (w 0x26ec64743579f5a 0x25b42c280fd09a6 0xac1548ea30592 0xdf4726897a86fb)))) (q (q (q (w 0xac1548ea30bf6 0x15044b7437d82ce 0xbf47f8438386fa 0x1a1c7c8865707ba) (w 0xd3c13542fd8bf6 0x142c17e8601040e 0x23dc78482c90fd2 0xbf605585fb0cde)) (q (w 0x180435b86870ce5 0x2fc065434f841a 0xb4c2bc8869141a 0x134c5aa82851666) (w 0x26f41fc865b1c12 0x18f44d1865d0bc6 0xfe428785e087f3 0x43fc019863d069e))) (q (q (w 0x2b0c6ff83df0c02 0xac1b880ab041a 0xd3e1648d810bf6 0x30e478b8649062d) (w 0x72c05f43178bf6 0x93443480d10196 0xf7c24882bb05a6 0x3e4444f84d316aa)) (q (w 0x2ac31e8317137a 0x23dc6c0865d0bf6 0x3c243f482c91346 0x14d47c988cc8197) (w 0x90c5368af5075a 0x32c30081f9040e 0x22bc1a782fd0d72 0xe4784854111ee))))) (q (q (q (q (w 0xac1c1837106fa 0x32e6c085fb02ce 0x248c4b08e4d0269 0x17ec06585410132) (w 0x2ac154802b02a2 0x2661a3838306fa 0x32e0ac80ed1725 0x90e2c280fd18d5)) (q (w 0x9367168a011f61 0x17ec01583010675 0x8d46c082fd839a 0xd44de431791ee) (w 0x1da473387e31066 0xc5c466812f191a 0x1cc2a08039115e 0x90c46b40358552))) (q (q (w 0x18f452b830a862f 0x10146ff8d7503f2 0x17ec269862b046e 0xaa407e8d810cba) (w 0xc5a11bc5850056 0x410c72688b705fa 0x182411a8035046e 0xaa40b3802b0072)) (q (w 0xd5a01acd810bf6 0xbf426988c1025e 0xe450988a3125a 0x243401a8d8102ce) (w 0x8de01582a901fa 0x8dc4918af717cd 0x393401a8541079a 0x31ac46540358bf6)))) (q (q (q (w 0x3f42c28a1305fa 0xd44d188f3115a 0x59c04c85411b02 0xb2415480390056) (w 0x151c4d34035868e 0x221c22640998592 0x1da455387e31786 0x59e154802b0eca)) (q (w 0x23442fd82fd0461 0x1eac3b588c9025e 0x22cc49388ff0072 0xac15480991426) (w 0xbf60e68d32846f 0x399c0b3862b13ad 0xbf4468812f1192 0x34d420e843513aa))) (q (q (w 0xf7c87f8935000a 0x7e41b08ac31bfe 0x1cc11b8bc31422 0xc0401c88b3124e) (w 0xaa404c85110592 0x151c50985fb0056 0x151c2a089b48133 0x83456140998132)) (q (w 0x2ac0158301228a 0x2a020b3c5fb0592 0xb3c464862b064a 0x1dac3d48791215e) (w 0x284455387c70f56 0xf74625423786e2 0x2b0c06f80dd040e 0x3c248a281670fe6)))))) (q (q (q (q (q (w 0x72c2ee8237124e 0x21b42bc8df911a2 0x2a9c7d98add0f8e 0x15044da80fd1422) (w 0x393411889d70cde 0x17ec15480390602 0x22cc47f82c9134e 0xac04c897306e2)) (q (w 0xd42a380ab0a0e 0x3f7c0d04035868e 0x12646238529000a 0x186c21d85a307be) (w 0xac18082a902a2 0x22c40f182c90156 0x17ec2a98347006a 0xb247c6872117ce))) (q (q (w 0x8dc4e54099806a 0xac15480391c9a 0xd44e782c9134a 0x81c73c40dd8156) (w 0x48c06c87090ba2 0x233c0b391451586 0x5445708df90af2 0x78455387c70602)) (q (w 0x1eac3b58fdb10d6 0x2ac4e783711422 0x269401580fd0072 0xd1c45882a90592) (w 0x26cc2fd80dd124a 0x3e3401a809912e2 0x2662a980350592 0x18f40fc8adb1a99)))) (q (q (q (w 0x2f5c673910d07be 0x22c43a183ad119e 0x26cc1b885fb068e 0x2644e190071d46) (w 0xac0558035139e 0x2492055c0390552 0x3e3450989cb083e 0x2644e180390ab6)) (q (w 0x25c416489a50552 0x339a01cc0350156 0x45042af80051bd2 0x1c2c50983c5188e) (w 0xc041548151200e 0x36042fd82c90056 0x2ac4b880991386 0x562015c039006a))) (q (q (w 0x438411240359726 0xae3c7802a8073 0x37c204cc4ef0bf1 0xccc15b40ab9e86) (w 0x3761d3873081b3 0xac49486af1231 0x59e1c682b681bf 0x2ee2112c3611651)) (q (w 0x8c61c682f9077a 0x1a4a11bc64b19e9 0xbd448e42a99746 0x5245ff42c983be) (w 0xbf60e683c50bba 0x24ba18bc11b2091 0x40a206fc0df0d56 0x37c48c43258bbe))))) (q (q (q (q (w 0x1ac07c815681bf 0x31c029843c82af 0xcce25e80a30e5a 0x120219dd0e52091) (w 0x16146354347a1de 0xdf62c88c6a869f 0x1bda08ec11d056d 0x34221c1c66b1bf6)) (q (w 0x2e4c604438d8bba 0x44608882b6877b 0x63e0e3818f0389 0xf76268863f1665) (w 0x2d9217dc2fb056d 0xa9c0de43df8afa 0x1c6c32743f98326 0xcb619682b68817))) (q (q (w 0x107e5d884cf08a1 0x4cc094801b0e65 0x1f040aa815b031a 0x10ae3e7876d0ef6) (w 0xb141a581a519d1 0x10ac3f283d302aa 0x62c3b687cf120a 0x6320d2c3770ef6)) (q (w 0x10ae2c88e5d0ef6 0xada1cbc397056d 0x81415b420f841e 0xcd619a82b6840b) (w 0xada18dc31b056d 0x281415b431f863e 0xc7618e82b68877 0xada1c5c38b056d)))) (q (q (q (w 0xc8415b4117822e 0xc8e19182b68643 0xada091c3010245 0x41c15b41198232) (w 0x45608a82b6820f 0xada195c32b056d 0x82415b43318662 0xc4e18982b68413)) (q (w 0xada17cc2f9056d 0xe1c15b4385870a 0x82e10582b6870f 0xada108c211056d) (w 0xc041a14215842a 0xcfe180833e8687 0x85a1a0c3010681 0xc5415b42178602))) (q (q (w 0xc6618c82b6862b 0xada1cdc39b056d 0x198415b43998732 0x11365e582b6888f) (w 0xada071c30101c5 0x28ec15b445797b2 0x118e58d82b688b7 0xada240cbf1056d)) (q (w 0x305c15b44899016 0x127660e82b68933 0xada259cc57056d 0x213c15b44cf9142) (w 0x143e66982b68a0b 0xada290ca51056d 0x326c15b45239a16 0x149e56882b68a4b))))))) (q (q (q (q (q (q (w 0xada294c8fd056d 0x36a415b452b9b7e 0x15666c982b68a6b 0xada2adcd83056d) (w 0x380415b456b9312 0x168e6eb82b68adb 0x3a1a02dc05b056d 0x2a3c15b45d18602)) (q (w 0x178639382b68bbf 0xada2f8c301172d 0x3ccc15b461b9e9a 0x198661982b68c9f) (w 0xada332cf07056d 0x240415b46679dd6 0x7d60fa82b68d03 0xada343cf59056d))) (q (q (w 0x2a4415b468b9732 0x17f62fe82b68d6f 0xada35fcb75056d 0x3ca415b46c591de) (w 0x1c2679582b68de3 0xada385cfe9056d 0xc041cf46df8dbe 0x1c5677b82b6873f)) (q (w 0xada1a8c30106a1 0x2a4c15b4717a1e2 0xc0618090768e37 0xada393cd31056d) (w 0x35ac15b46898d12 0x1cc688482b68e5b 0xada3a0d113056d 0x44ec15b445388a6)))) (q (q (q (w 0x1d6e69282b68e9f 0xada3b3d155056d 0x39ac15b410d821a 0x1e7e8a982b68f1f) (w 0xada084c109056d 0x2d1c15b44118822 0x8c611882b68f47 0x34215bc0210a35)) (q (w 0xac4db451b89e2 0x5ac2fc47b9937e 0x1fb62fd91268f77 0x202e1f58e491509) (w 0x213e11f8b8d089d 0x1572187c1fb061d 0x11ca432c59d0b52 0x2562239c1850ae6))) (q (q (w 0x21a601589c50d5e 0x192434b848d0c0d 0x2f0c2c28b9e90d7 0x3f3c81e486d81fa) (w 0x1c8447d8d77032e 0x1c860948732832f 0x21be36182f90d49 0x21ce17c83850641)) (q (w 0x26ba43ec49d0c05 0x70c22648859986 0x3aa472b41c38822 0x16241ee44118c82) (w 0x19060e78dd487bb 0x1bd2443c1e51a25 0x26da446c6c10ba6 0xe7460048a18d5e))))) (q (q (q (q (w 0x22c6355894e9147 0xe442b7c56f0341 0x7ec77748b384ce 0x14ec0a28d4e916f) (w 0x103c86c435d86ba 0x43c082846a9183 0xb740f283ea9193 0x1c3c16f83ec919f)) (q (w 0x235e43489cc85bf 0x2b8a474c2d31f11 0xdc459448ef83f2 0x3140c486c891e7) (w 0x1d5c52f8a19152a 0x2f4c038881b1022 0x136430f8ab30bde 0xa9c34746c985a2))) (q (q (w 0x101479248f795ce 0xe6c088831c91f7 0x24061f388d691fb 0xfa48ac2fb0639) (w 0xfe10986050522 0xa46453837b12cd 0x1cba237c9fb08dd 0x15fc79d491786f6)) (q (w 0x246635789648aff 0x224248dc6af12e9 0x1a9c4e8491d8d4e 0x248e867899c9243) (w 0x2202492c6a712b9 0x2752493c8910d5e 0x24a634c86c11182 0x24ae32582110c0d)))) (q (q (q (w 0x2562496c6af13a1 0x14fc681492f8d52 0x278a49ac5551263 0x254610c82211df6) (w 0x15724b0c8f90d09 0x1c346da497189c2 0x2626022873692ef 0x83e1cb820f0641)) (q (w 0x336a4c5c2110641 0x35324c9c56d013a 0x9d61b883d904ea 0x33b24d3c14b1be5) (w 0x1d146f049b5824a 0x4640d049bb908e 0x134c4ef49c5813a 0x14240c08aca938f))) (q (q (w 0x3b2c252887e939f 0x19fc64784cd1b16 0x3f480449d78b0a 0x1e40a3816e93bf) (w 0x27a6156861893cf 0x56a0d2c1a51cb9 0x297c5be49fb98aa 0x43fc24a8908940b)) (q (w 0xe9464c45b38b66 0x11f407d8b569213 0xd1a23ec5150a32 0xc821a3c4a506e2) (w 0xe0c5a44a09976a 0x13a43268aa9141b 0x286e074832089d3 0x1d347678d5100e9)))))) (q (q (q (q (q (w 0x3c476d872b128e 0x261c2c18449008a 0x3ee2022c4d318be 0x1d6451859101ee) (w 0x426a3a6c62d1ee9 0xcdc06f4a21800e 0x28be8988518945b 0x1c7401589032065)) (q (w 0x240c48890329207 0x240e355871d0d5e 0x2d6a39ac6bb0e69 0xac7874a3781c6) (w 0x1ac44804a399096 0x173450589a09477 0x3f1c2058a438e3a 0x151c51d89111206))) (q (q (w 0x17c4445440b9476 0x1aac20545f19d02 0x292e29e8a3a8817 0x1c742d083931485) (w 0x34e21c9c40b121a 0xe4c2ae85c70d7a 0xe4e205890d1206 0xe741f381971399)) (q (w 0xe4c5258bc50726 0xe4e329855c832f 0xe7619582090645 0x1aec40785d10dc1) (w 0x5860b0853a8817 0x37c042807b1339 0xaec16780c70b8f 0xcee08d833a8ba3)))) (q (q (q (w 0x67406380b10309 0x85c13f8267030b 0x6840ce80db08da 0x3ba45c3427f814a) (w 0xacc85a8fdc8d7b 0x112400e89888567 0x15c4612401d88a2 0x1b8682d889888a3)) (q (w 0x2eec3a7471d8056 0x4cc394474f9c92 0x111c3a747298252 0x34e456b8f9a888f) (w 0x203e69789568e9f 0x27da481c3371581 0x17ec6f2802b225e 0x1aac6b64989841a))) (q (q (w 0x2438586889487 0x8342fd8de50ace 0x159c0158a428d13 0x1a2410685fb1bca) (w 0xac355897c9487 0x292e10680891206 0x21c240ec1eb1039 0x29d4722851511f6)) (q (w 0x1b3c07288511022 0x1ac446b8cb7135e 0x292c1b886ab0f72 0x18240158a43021e) (w 0x83404485fb0ace 0x218a521c6891312 0x29d4722851511f6 0x1b3c65b885112aa))))) (q (q (q (q (w 0x229c681881101d2 0xdc452980e51742 0xac521894f12ae 0x22448185670bf6) (w 0x1a263448989041a 0xac4fb85850f71 0x456c45d48fb8c12 0x17247b249899cee)) (q (w 0xcdc0ee890312d2 0x43c044820d0012 0x23ec355880e8b93 0xbe455748fb8ace) (w 0xcc2fd8f6d0012 0x2aba521c20d1bfe 0x245218321070e 0x17ec7f98ac31eda))) (q (q (w 0x8346ff80330ace 0x292e5d789569487 0x1aac527cfe30f71 0xac55783891496) (w 0x3db42b380090c12 0x23ec6ff80330bf6 0xac5274389841a 0x1572527c6ab0c12)) (q (w 0x67c0c08c072142 0x2d0c6f28a4f14a3 0xdc2b38ff31586 0x17ec0048f6d155e) (w 0x15e41068dff0066 0x292a527c8fb0712 0x245578a4f14a2 0x2d0c6f28f6d0af2)))) (q (q (q (w 0x159c2fd8ff31586 0x8346ff80370066 0x340a01bc38911f6 0x1b644d043898056) (w 0x174c07183551596 0x42842808b5b0a12 0x2abc30083890bf6 0x8340048dff0066)) (q (w 0x145a1aac5fb1eda 0x25542028e171592 0x2dbc31e8fa70c0e 0x16ca1c4c20d01fa) (w 0x9647b18f6507ca 0x43c39d85c903ba 0xe2438e8a630112 0x2411a8a53114e))) (q (q (w 0x255c01b85e3041a 0x19dc1aa89670ace 0x385c4aa4389929e 0x394074883d1ec6) (w 0xdc33b83891742 0xd544b3856712ae 0x23b42fa871c8713 0x255c1c489630d12)) (q (w 0xdc2b3800912ce 0xe26015896506aa 0x20447b18b81135d 0x146b680e51cbe) (w 0x3a8c44c868913e6 0x159c30487b913ee 0x17d60158355006e 0x2c8c7b185b31ec9)))))))) (q (q (q (q (q (q (q (w 0x22e472f85c903ba 0x17a443884d91006 0x1a2419b89f312d2 0x83400280090112) (w 0xd544fb80370bc6 0x25f42b386090f72 0x3d7219bc02b0bea 0xd5c40d87290e8a)) (q (w 0xd5e07e83fb0bde 0x27dc2fd874510d9 0xcdc38e802b06aa 0x17262b386090f72) (w 0x27dc2e488011c85 0x1c7407e802b06aa 0x159c30487b9066e 0xd562d981a0866f))) (q (q (w 0xcde1c486ab066d 0xe262b3802b212d 0xdc3558b6d12cd 0x35bc31e84051486) (w 0xe2419b864f041a 0x383c22685048b93 0x290c00285590ce6 0x17ec106870b1586)) (q (w 0x193c01984470ace 0x317a282c009066e 0x275c233885114ea 0x3b2c2f584cd098e) (w 0x204452a871d191e 0x25f450387c70eca 0x27ac4fb8965135e 0xdc11a802b0b92)))) (q (q (q (w 0xfec52185fb0e16 0x8346b7863d080a 0xcdc3278033088e 0xde28283890012) (w 0xcde24482152209 0xc560f683151af9 0x1da21c4c20b01bd 0x29e40ad860b1fa6)) (q (w 0xb3c30f807317d6 0x2844202851c888f 0x2d479a44898c0e 0x147638c8be48a0b) (w 0x24fa2acc1d12051 0x20f450c88470f9e 0x37a2b3c84514ce 0x1aac4ad425984b2))) (q (q (w 0x17a62a789d90b93 0x17d608a82150e29 0x24042a485e91201 0x182e08389148bd3) (w 0xe3c290849b1929 0x19ce350831c8c9f 0x10740a0850b1331 0x134c5de832f0bce)) (q (w 0x1c52344ca6716fe 0x3e9236cc11102ce 0xbec18f47199e5a 0x18b44aa471d820e) (w 0x239c44380928e77 0x21b626a8b288127 0xd842a188631cee 0xc422b80830db2))))) (q (q (q (q (w 0x1a2453b4031865a 0x41c4b1874106c2 0x150c4068093101e 0x1b1c19689550062) (w 0x2492018c0df00c2 0xc4028805315ea 0x17a448086ab0a9a 0x24e1c5878e8063)) (q (w 0x2492344c54d1201 0x45c843478f8d56 0x41c08a880c91f7 0x16e463288fa922b) (w 0x44408b8e7701d2 0xaec49b48fb8bd2 0x1e8c50583eb0dfa 0x344c34d86a312c6))) (q (q (w 0x1ff40b1853b1066 0x51c3c78e430872 0xd84480832d001e 0x45c73b80e90506) (w 0x24544aa85e90222 0x45c47d90870d56 0x255a08bc68901be 0x1ce2141c6ab0a86)) (q (w 0x134c4b1473997da 0x1d6c2da47fd92aa 0x24c50582150cca 0x51c29b880d12ba) (w 0xcb40a8816f0282 0x1c406245b59e32 0x229c431818905a2 0x206c5e4875712c6)))) (q (q (q (w 0x7740f285ef1652 0x25542c287fd0b6a 0x1c481a8b06818b 0x314443886309aa) (w 0x3c64353895512ba 0x1aac39d82830b0a 0xc4344811701be 0x9aa018c5e91202)) (q (w 0x193c3a740c59306 0x348c2a185210d76 0x24041968031109a 0xdfa018c5e90bc6) (w 0x1b0c1af816f01c2 0xfac542824b05f2 0x1b641ce82051416 0xcb4088816703ba))) (q (q (w 0x337c37e40e1921a 0x1d6c29b87ff07ca 0x824044839d1416 0x5040a387f30126) (w 0x45e4868667065a 0x1fc04484cf0fe5 0x45e196811702de 0x1e8a0c4c90d1015)) (q (w 0x93c02e853b0d46 0x445437683e1040a 0xc641f28f548497 0x1fc12581890ffe) (w 0x45408387f3028e 0x24341968667022e 0x1aac28c8956822f 0x17bc4088a5f0313)))))) (q (q (q (q (q (w 0x24342f0424b8e72 0x3a4112852a849f 0x93a112c7390496 0x45c0f282250122) (w 0x7d442680e11cee 0x240a070c5e300b6 0xc448080e10416 0x5a468941178bd2)) (q (w 0x45c03f90b90026 0x240401885e901c2 0xd8473b8822822f 0x24c1ce894519ea) (w 0x213408b8009022a 0x16c48080e10d02 0xc62f485e30062 0x16e0a081471339))) (q (q (w 0xd8467a90d713e5 0x22e42c689110716 0xe3c426854f02ce 0x24c2dc8d048127) (w 0x59c42688b91566 0x153c2f48361071e 0x9aa049c0311202 0x8444378a0b05be)) (q (w 0xcb438a86730a62 0x153c4888d1302c6 0x3841088cf481c3 0x244468981630e2a) (w 0x297c24040e18a9e 0x58e5c089f2822f 0x26fc0b181171021 0x278c20e822e822f)))) (q (q (q (w 0x9ac26986c9160e 0x58e55980711222 0x177463385730335 0x7740b780530a76) (w 0x233c43881631172 0x1a8c17c8a0b04d6 0xc7410880df1ad2 0x45c38a86730a56)) (q (w 0x16c4f9854d1222 0x17d4196860b133a 0x150c4df8ab301c2 0x17a401889010a9e) (w 0x35dc63440538126 0xf34029884d14b6 0xc4049854f1222 0x148442640539202))) (q (q (w 0x26fc02985790b0a 0x17a4018854f0a86 0xddc5b440319202 0x76c6ed887080a7) (w 0x14c40d88b90f9e 0x394c42640939a3a 0x24e1d6809281c3 0xb3c2698a6b1b29)) (q (w 0x2604438411793e6 0x36546ed82bb1462 0x14c40d88b90f9e 0x3842c280931a3a) (w 0x25f44b283ad022e 0x177446c8c670b72 0x14c29a80de80a7 0x24e854909880a7))))) (q (q (q (q (w 0xb3c7368f2f07ad 0x14d441980df1ad2 0x17bc40d88150f9e 0x161439289f309a6) (w 0x26fc029897d0d8e 0xe9463640e193b2 0x37c6b481c5059e 0x3b3208bc5a30162)) (q (w 0x3dcc7e2857b0b06 0x1d5441b416391d2 0x2b432e80c31b5a 0x58c1d281c50dfa) (w 0x134c06f8d6900e2 0xcc47a940c385a6 0xfec08b88710186 0x134c0a389eb12fa))) (q (q (w 0x38442686bb13e6 0x150c4df80530126 0x15244ec854d1566 0x30e46c803111ae) (w 0x20cc7098c2101bd 0x10e43ca853515e6 0x14ec40d8813102a 0x21c42c386a30bde)) (q (w 0x5ac0e888b9063a 0x51c46c80c30392 0x14c04989f309a6 0x15345598543137e) (w 0xc446b854913b2 0x35a41678c6c80a7 0x14c1d6853501be 0x134c070884d0d76)))) (q (q (q (w 0x27644b2809313e6 0x15242a685431566 0x14e018897d11ae 0x1982049ce991145) (w 0x30e578856d1ace 0xc2070cc670fe9 0x307c1f641179ef2 0x258a0b4ca0b04d6)) (q (w 0x3ec4431416b8d56 0xac629419b92b6 0xc608b803103cb 0x37a03fc07f01bd) (w 0x153c46b41179426 0x37a0f2c6b303ca 0x12c434a41f584aa 0x3bcc3318c811aaa))) (q (q (w 0x1ebc4ea420b8e1e 0x1a6469442259872 0x892117c5d92142 0x35543878663111a) (w 0x23b47ad422591fe 0xac4ec88ff0786 0x82c6d389288497 0x1bdc34c822511fe)) (q (w 0x89638786630496 0xa4a125c1190641 0x282c1f8424f85d6 0x1e6464642558e1e) (w 0x189c4f1428387b2 0x439c2b743198c3a 0xcb613383970146 0xdfe0d08b190e61))))))) (q (q (q (q (q (q (w 0x369c7f8804b1019 0x17ec87e8df71682 0xdc47389f91fda 0xde4fc8fed20c6) (w 0x1bf4546865d1ff9 0x20cc2f585b90b7a 0x210c26584d114ce 0xe2e35a8c35108a)) (q (w 0x15e435d895f07f6 0x1c044ad803712c6 0x29ec37189650e06 0xe761b086bb1a2a) (w 0xf862e985d90ab9 0x20cc33e865d0dfa 0x1aec32986b51086 0x258c1e78037125e))) (q (q (w 0xde31e83a5075a 0x3a845468aeb1a91 0xdc1ce43e586da 0x256c1d483af079e) (w 0xeb41d2892f1dba 0xe766298958806f 0x12062f181510ac1 0x1e1c85544b1887e)) (q (w 0x15ec2c18913151a 0x31c05183c0899f 0x1e40588ee5038a 0x239c1ca8bef101a) (w 0x429a295c28d03b6 0x260c063826b050a 0x7140c8819302f2 0x1e405889e7150e)))) (q (q (q (w 0x76c1a08d73101a 0x51429588e7051a 0xab421b8ef08327 0x29403c8c731e1a) (w 0x6844068269016a 0xe6c08889c511be 0x239c146854f0326 0x64e0a28b3d03b6)) (q (w 0x2d2446480791305 0x76c0dc819d0332 0x312437141b9814a 0x4441fc827f086f) (w 0x2c4063800511ce 0x76c580848d0922 0xd0213fc079014a 0x6cc4f3839b0a9e))) (q (q (w 0x6f40bc8fc304fe 0x76c03c80b1018e 0x3c340dc80a5028a 0x6f64738b3d0bb6) (w 0x153c1cd85050681 0x76c6b98bef0106 0x5dc406427f828a 0x232446f819904fe)) (q (w 0x2940ed88e7037a 0x6f659e85db1e1a 0x23240bc81650309 0x6cc0ce83eb020a) (w 0x6e40de83951782 0x239c2ed8f0d014a 0x312082cb3d03b6 0x71464381790322))))) (q (q (q (q (w 0x42b40828193150e 0x50c0ed88e70226 0x4252062c0b100f2 0x17c2828e59014a) (w 0x4142a6819311ca 0x237c03c81db167a 0x259202fc8e7018a 0x1e6856892f0aae)) (q (w 0x141446f405f80be 0x2034046810f013a 0x1e4082828d0326 0x17e0ed88e700be) (w 0x3c3203cc46d06a5 0x1b9a062c5ad0b3e 0x42ec1fe41058b56 0xff2087c547133a))) (q (q (w 0x43e08788092186 0x289a089d0ef07bd 0x214c40680df1dd2 0x5960158f688287) (w 0x50a0c2c5411012 0x24c06b88011576 0x152c1a6880911d6 0x6143f4841b087e)) (q (w 0x18ec30087f10c7a 0xcbc3f98f7b1bca 0x10141fb84030f86 0x43c41a83fd1982) (w 0x394a049c3fd219a 0x51441f40d78c6e 0x50e2bc8a4c821f 0x3e0a0c2c0311129)))) (q (q (q (w 0x17348a541918056 0x6ce0fb84de8327 0x35ca0dcc1d3169d 0x72c88041bd83b6) (w 0x9fe3868e4e83ef 0xb22197c4691481 0xf0c16f42c989e2 0xd4e68e88a285bf)) (q (w 0x1b7a1efc0311101 0x18cc41643f9926a 0x11b63188eb887fb 0x1afa26fc02b1995) (w 0x72c29745058e06 0x14be0e690708a57 0x42fa084c0130211 0x18c420845318056))) (q (q (w 0x14d60ea8f368823 0x264a0e1c1cb0385 0x1c0447b45378012 0x168e3158b768adf) (w 0x14ca15bc0fb056d 0xcf406f4533859a 0xb8e17180de867b 0x37a172c2e501bd)) (q (w 0x81406f42e785ce 0xb5e16b80de840b 0x37a177c2ef01bd 0xce406f42f185e2) (w 0xcae19580de8673 0x37a179c2f301bd 0xb6406f42db85b6 0x91e12380de85b3)))))) (q (q (q (q (q (w 0x37a046c08d01bd 0x24406f408f811e 0x22604480de8123 0x37a042c08501bd) (w 0x20406f407b80f6 0x82610480de8103 0x37a114c22901bd 0x8b406f422b8456)) (q (w 0x81e10380de845b 0x37a106c20d01bd 0x92406f408b8116 0x91612280de8493) (w 0x37a198c33101bd 0x94406f40d981b2 0x95e12b80de84a3 0x2d4a06fc25301bd))) (q (q (w 0x8d410b4253846a 0xd1611a8344842f 0x25217bc23505ed 0x8d41a14095846a) (w 0xcfe11a833e8687 0x17fa11ac2350681 0x1fcc04984030c8e 0x7e450d43418fe2)) (q (w 0x176e2be8bc68b6b 0x1fca2f0c5dd19d9 0x17a686783ff1de6 0x1fba2fac3890c05) (w 0xe343f9460b9d46 0x17fc301828b0e0e 0x100c45f85e9133a 0x40c2318c7f30126)))) (q (q (q (w 0x1fcc77988190a82 0x3bcc867463387fe 0x2cac414854f133a 0xfdc3e186330fd2) (w 0x18c41ff83410fe6 0x371c2a4814c87ef 0x10041ff83f7106a 0x248a1fbc6310346)) (q (w 0xfdc3f78ef308ea 0x85a1fbc3ff0fe6 0x18c62ff86030516 0xfde201809307ee) (w 0x182a319c1271725 0x15046b887e90672 0xd043f986a7133a 0xffc77988191052))) (q (q (w 0x100c04985f50fe6 0x11dc2a389d507ee 0x152c3ee846b08e2 0x17a44ce854f133a) (w 0x11ae516895287ef 0x1fbc00b870f05e2 0x1fcc1a0837106f6 0xab61568252802f)) (q (w 0x1aa44048f7b07ed 0xcf46b8434182a2 0xcf61a0899d0fe6 0x1fcc6b886310669) (w 0xd044ce84030126 0x7c43014335867a 0x24e201809307ee 0x198c67183ff0c21))))) (q (q (q (q (w 0x20220f8c4030fe6 0x267219ec0932182 0x24c404416582ca 0x100c309416582ca) (w 0x286487785668683 0x299c2f784a5107a 0x2b1c70b43f7908a 0xffe4fb897f13ea)) (q (w 0x100e173820701bd 0x692238c2f30a35 0x464107447786ee 0x19bc29841198d3a) (w 0x2fd4892420f8792 0x115429d451b8756 0x181c2078c7508ab 0x159e30384131922))) (q (q (w 0x56c010844516ad 0x1f2452f851f1b2e 0x5d41a583d30f8e 0x129424187470ee2) (w 0x3dc2f585ef0ad2 0x10c73241758b0e 0x56c1a5829904e6 0x1f3c3b683d307b2)) (q (w 0x3dc0ba881b213e 0x27ac4be80d50b0e 0x21e450841759336 0x7c00d83048533) (w 0x27ac01589dc8037 0x15443d089ae860b 0x2a344df848508fe 0xd2e4cd89eb1f56)))) (q (q (q (w 0x111617382db04d5 0x212a23fc2cf0b45 0x1124251841d18ba 0x20c476d8af3128e) (w 0x134c23f8f0500ce 0x10dc31e864713e6 0x43fc05180a5042e 0x76c5f781a100b6)) (q (w 0x27ac1fd853310e2 0x3eec45c8a5f18be 0x3a44df85830af2 0x429c2698dca886f) (w 0x2a2a23fc9d913e6 0x3c7438c4483a0d6 0x212c5a5865904d6 0x236459e81450392))) (q (q (w 0x1aec48884a30b86 0x12f41ae45518b72 0x7140e086990d36 0x5142ee849f1f4a) (w 0x2b943e0435d8392 0x8342098f648b47 0x17b414d84a88bd3 0xa6e0d783b90ff6)) (q (w 0x3cf2254c653214d 0x1df42f6829b0996 0x1db440d83b90ec6 0x5447b8429b82aa) (w 0x192420a86068c17 0x18ee16c8d3e8c63 0x1996068804d0199 0x199e37d91350df1))))))))) (q (q (q (q (q (q (q (q (w 0x3b12017c02f0129 0x81c48f468186da 0x39a344c6531686 0xeb45bd40e782fa) (w 0x2744357895a82fb 0xac49646bf8056 0x1b6624786e48d93 0x10ce219822d0c2d)) (q (w 0x185e2fd820d179d 0x82608a82090645 0x7d236fc2cf1a6d 0x592372c2591f52) (w 0x7140bb81791fc2 0xb5c13541658382 0x201c8a184668dcf 0x350231fce9b0c7e))) (q (q (w 0x3b418446f780f6 0x1a342b786d88613 0x198c2e989d50c9a 0x1b5435d88ff1b56) (w 0x3fdc2e989d48d1b 0x23fc7f786d518fe 0x89449046d99d3a 0x118c24783828e2b)) (q (w 0x1aec3268ff70dba 0x1a9c34689d08707 0x42ca346c9db1d3a 0x42922cfc5d30b3e) (w 0x18dc35d85d31b56 0x35d485246dd9ca6 0x191c36e8979092a 0x394c31b8eff1b4a)))) (q (q (q (w 0x10ce33184328dbb 0x144135820504b1 0xe9473e47198452 0x11e42d48cb88e73) (w 0x2a2c0d986d28e77 0x1d1e4a586471ff6 0x3dba3a7c6991bc9 0xe4c51947558456)) (q (w 0x354c63f812b0ba6 0xc4636a83108727 0x2c00880150679 0x42cc2d085970017) (w 0xf601e8216802b 0x85e32582e70d2d 0x19242cbc3890c0d 0x2de489045a188f2))) (q (q (w 0x1dc633190f50eaf 0x19bc135820717b5 0x455c37d86c30aba 0x1df62fd890d0df2) (w 0x195c10984171891 0x2c3c286855c882f 0x1e8e0f18dd48a1b 0x371a3e0c12f11a5)) (q (w 0x1c6412847c39452 0x1ebc271800a8e33 0x198c82282f1195a 0x1a4e32886928fbb) (w 0x4c004800f0679 0x81c3258d6e8013 0x19541038600801f 0x1fa6044833c8027))))) (q (q (q (q (w 0xa2c12c47ef80fe 0xabc063428b850a 0x96412b828921aa 0x220212bc08d05ca) (w 0x1acc4ad89550962 0x25bc3a588828513 0x1d2e20e8f5e8963 0x119a3f8cee31355)) (q (w 0x144c02247fda046 0x3c4289801c808b 0x9c61388ed0900f 0x17a199c3331e39) (w 0x229c43188c5018a 0x38e424f800a9013 0x202e18089ee893f 0x962406c4051c29))) (q (q (w 0x21cc16d87190fd2 0xcc438e81110d0e 0x131c85e47e98712 0x41cc82c85169033) (w 0x403c0c945179bbe 0x64e35d87031a42 0x3b741d2905d114e 0x17e2414c6a912ce)) (q (w 0x34ec58685a5096a 0xed22d2c5cd0e06 0x1a8c190426184c2 0x294059855c876b) (w 0x9aa059c665019e 0x1abc4ab45f985b2 0x20c6326800a905b 0x147460148358b3e)))) (q (q (q (w 0x20de05b800a8a3b 0x21ac00584e3132d 0x172a41fc70d0712 0xfba2e5c6c10a12) (w 0xe540ee82e3222a 0x214e3828a2d08d6 0xaec17182d708a1 0xb8c373445187d6)) (q (w 0x1b9e37c83f10d86 0x3a4a0ecc00903b1 0xdc40748798c96 0x23141698fc119aa) (w 0x76c0e488630336 0x2a443c96312b6 0x1c0477f859f09d2 0x32c436e44e98d76))) (q (q (w 0x132c6a4489592fe 0xf943fe83d8917f 0x1d6478f83af0752 0x211c3e78e51117e) (w 0x211453383b907f6 0x233e1698f149193 0x235e4408ea312cd 0x22f44a382b7220d)) (q (w 0x231c1dc88bf1ca2 0xfec4228a670962 0x3f435a883d14be 0xb0c42f44b19106) (w 0x318c096910700ee 0x2444a4077856e 0xfec03b42c38cee 0x10607e826f0082)))))) (q (q (q (q (q (w 0x6bc0d485bd02e5 0x44b4192800a80ef 0x104c79241a983a2 0x1cc42188de2864b) (w 0x225618d83230d46 0x180420286a11411 0x1aec29348e58c0e 0x239e00483f88a4f)) (q (w 0x52c61783b50a75 0x17437243b58862 0x203c28b405d83ea 0x10c641e8a5f12ce) (w 0x10c46a980c51b79 0x2a062cf211102 0x1aec6a99161201e 0x24a28bc90d0e0a))) (q (q (w 0x24e1778c7d0166 0x354c8b08ff70015 0x4222474c90d0e0a 0x1db483e88bf0772) (w 0x23ae4228a67108e 0x24e04984eb12e1 0x962476c3030a31 0x42c247bc2ef011e)) (q (w 0xfce0f183f305ae 0x96480c829111dd 0x298c407809108d6 0x241e6888112b6) (w 0xa46097907c8123 0xe348a08cd70015 0x11ae3878991078a 0x2c27a85d703d1)))) (q (q (q (w 0x36743d786951756 0x14a43ff8e7f0cd6 0xe3c018870f1322 0x124427c41e982ce) (w 0x28c06890d50526 0x1aec71888088923 0x299c4198db712ce 0x2324850874501ca)) (q (w 0x211c41e88451086 0x22048318e170bf6 0x257c4a7896312b6 0x10e405f44f592aa) (w 0x2fe15786130c2a 0xabe3c786ab09e9 0x340c15781511e8d 0x1aac4aa42af8d66))) (q (q (w 0xabc2a4905a89eb 0x185635590628a53 0x1a561e388490015 0x1ad435589bb1051) (w 0xabc00485290c2a 0x1fb2157c3e71162 0x14245a281f1041a 0x2d04009800b04d6)) (q (w 0x2994115822d0bf6 0x44bc75185c88a53 0x369c2a6905b0a52 0xabc00488b10bf6) (w 0xf9a3ffc3e70f1e 0xabe15787ff0a8a 0x1452369c6d31b49 0x1d1453a830716be))))) (q (q (q (q (w 0x203c367885510a2 0x44bc355837112b6 0x1e3c15786d30bf6 0x2e0c4ad43079162) (w 0xabc6e983068a2b 0x2a183c3e70f1e 0x1a643b890a109da 0x411438685cd1b56)) (q (w 0xabc18383e70fff 0x358a157c0090f1e 0xfb4525865d0576 0x214c6bb8fef1aba) (w 0x259c2698a2d0e0a 0x258c4aa90630512 0xc1e157878f0012 0xc1c4ed87050db1))) (q (q (w 0x43aa183c2af0f1e 0x28b41f582e30ae2 0x28744068d568db3 0x81c12b819b1022) (w 0x28b42c29115078a 0x2c8c36c419b83ba 0x77430986110456 0x2c8c22886b484af)) (q (w 0x17ec0cd82570cde 0x294c51688a703ba 0x2554831828909a6 0xabc3c7800912c6) (w 0x1aac4ad83070b0a 0x174c0f985b08337 0x3fbc63f8a471fee 0x95e38286d50012)))) (q (q (q (w 0x1aac3c782af12ce 0x62433c8ab4860f 0x229c83980c50d6a 0x10fc59f80091e42) (w 0x16142a682af14a6 0x17240cd83070d56 0x2a062c6ab125e 0x198c387888d045e)) (q (w 0x41d4048820a8313 0x3c443d781891806 0x1c3c347863d0012 0x31411282f10cc6) (w 0x24635582af0f1e 0x214360817f0245 0x28c063855d0342 0x218a062c59909de))) (q (q (w 0xe4405f80c51fb6 0x377488a83c505c6 0x17ec85085990efa 0x255435a88470eda) (w 0x229c0f1854520c6 0x220439a896714a6 0x1c443ee80091e42 0x2441f385490b9a)) (q (w 0x246355878f055e 0x3a3a091c6db0645 0x7c4135817f8cde 0x82433982f9040a) (w 0x44447e86f10d16 0x2d820cdc3310736 0x204452f85fb0712 0x134c0cd8a4b0bde))))))) (q (q (q (q (q (q (w 0x24426895b12aa 0xa2404889630f1e 0x17ec6d385288337 0x66c105c009040b) (w 0xc8a0cdc9670f1e 0x180c56184971c12 0x8962fd83890c02 0x180c31e840516d9)) (q (w 0x203c2fd83890c02 0x66c363822f92b6 0x2a0cdc0910f1e 0x3bfc3808383111a) (w 0x9ac17c831e855f 0x1e7c1c487551586 0x259a183c0090bf6 0x66c33182af045e))) (q (q (w 0x66e048878f0012 0x1912117c2f90635 0x22c0f84383904e 0xb9406844518102) (w 0x7c2294c1cb0146 0x16c653287ed045a 0x19ce3aa86991e59 0x66e1f386ab0335)) (q (w 0x369c135804b03e1 0xe2488d87ed0eaa 0x12e21985fb0f3e 0x2b0c24b87170645) (w 0x17ec1c486010c06 0x1ebc0c444338656 0xbc433cc70f0cc6 0x173438180148d17)))) (q (q (q (w 0x66c2fd90a1225e 0x5236ac0090f1e 0x562e687031f2a 0x8b403d814b1de1) (w 0x3cb433046d98872 0x183a38bc43b0eb6 0x18342e583cb1442 0x1b0428480df154a)) (q (w 0x98c13382850516 0x196c20d80330a02 0x180c850894f092e 0x17342fd83890c02) (w 0x2440cd80150a8a 0x1aac36a80090f1e 0x91c183426787ce 0x2477d883f0096))) (q (q (w 0x2443c78267208a 0x151421942478336 0x91c38883e70fba 0x2463c780910336) (w 0x22ac77a87830049 0x1f3c313837104ea 0x20f450c88470e8a 0x24484340259c2e)) (q (w 0x2d416c82b88123 0x66e337822b0792 0x22aa123c4971c11 0x1d32133cc3d204a) (w 0x232435a42238446 0x329447542b98c52 0xf2e1fd88470eda 0x18364b38c791101))))) (q (q (q (q (w 0x299c44d8e510795 0x3c428c43cb908a 0x10040ca90508c4f 0x2dc08781bf0a16) (w 0x202402f81bd086a 0x14c41d28fc110c6 0x5144aa90810cba 0x32ec462854d110e)) (q (w 0x36dc16782b9114e 0x24359894f046a 0x211c3a287cf0f1e 0x210c419884514ce) (w 0x257c04886290d6a 0x17e3c7825712b6 0x15344aa84d31869 0x17c4ad880f0c52))) (q (q (w 0x15344aa405f8122 0x1cd605f811e8dab 0x207c6d68ec30cf9 0x2d24562474d8cba) (w 0x197433786e90cfa 0x19c211844e8eb7 0x1aac02f44238992 0x317421c833c80bf)) (q (w 0x1574360855d2026 0xf2c12b84b08f07 0x1ad43c781a30572 0x257c02f80910c52) (w 0xa2621f82888573 0xf2e092907d1101 0x2d2c258d01b0dc5 0xba40e581f30016)))) (q (q (q (w 0x2d244aa8e3110c6 0x20cc4228a67167a 0x83c35d86b51086 0x23141e588a7079a) (w 0x211c3a28db70eda 0x1d6c65a42e98d6a 0x3444005889d0b5a 0xba42ec85dd0ba6)) (q (w 0x20cc3c780090512 0x1d146db82cf1086 0x17c31486b5108e 0xae402f88d70122) (w 0x2314638894e8513 0xa2615c828912ce 0x1ad44408f210861 0x24414486c70c52))) (q (q (w 0x3bb475f405f80be 0x17c4ad4289859e 0x99a02fc16b0d56 0x2e74399826f1dea) (w 0x4b403487cf0e8a 0x38ac45e8847024e 0x15144aa40698d6a 0x99e2a4805e82d7)) (q (w 0x22047908ca702d5 0x1aac133805f0122 0x5ae2fd8b4080bf 0xf5a02fc05f07cd) (w 0x211c3e7904f006e 0xde16786290d6a 0x118c4aa84d31511 0x231465d820f0a9a)))))) (q (q (q (q (q (w 0xc4004895b006e 0x20cc4228a670d76 0x18a435a82cf1086 0x1e3c355805f0122) (w 0x1d3437e4037909a 0xf5c82b83a501ba 0x21bc13540dd859e 0xc401b88b084cf)) (q (w 0x15e4254403780be 0x129c26d42b98bd6 0x9f43fb8ee12096 0x3afc645827104ee) (w 0xb3c4c6888f11a2 0x210c41987950eda 0x1ad442387cf189e 0xee44a142718c52))) (q (q (w 0x378a13ece51117e 0xe2a174c7f31532 0xf5c1d28349075e 0xe2e35a88470f9e) (w 0x3634005816b17bd 0x351c1c585c50ac6 0x1b8c2bc81f30bd6 0x1974336867d0c7a)) (q (w 0x2a2429884d30996 0x39441eb8361074a 0x1e3c01b852d189e 0x211c3e782cf079a) (w 0x20cc76f883d14be 0x1ad44228a671086 0xe2e35d80910c52 0x1e3c1c582571161)))) (q (q (q (w 0xd8453382b88717 0x18a435a904f108a 0x5ac6ad896c8573 0x16e41f0864f0572) (w 0x1e3c02f80910716 0x7cc7b385188573 0x19f431e86e30af2 0x1aec298865d0cda)) (q (w 0x210c419883d14be 0xe946278361079a 0x211c3e782cf07ae 0x9c21c5c6290d6a) (w 0x274c2ee83e108f6 0x1e3c01b80910716 0x95c4b940378572 0x44bc3c782b9006e))) (q (q (w 0xee41d78e9a806f 0x8ec2da8d8c84e3 0x9c42e28ce9053a 0x1be434e86cb0d56) (w 0xd841d285b9094a 0x313c1eb85eb186a 0xb3c29689051672 0x299c42387950f9e)) (q (w 0x327c52f8c93108a 0x1ad441e8a191946 0x3852138c5850c52 0x15344b642b996ae) (w 0x1c941388c3509a6 0x18a402f86b30062 0xdc2c286c70122 0xe2e0778ca884e3))))) (q (q (q (q (w 0x9c635582711101 0x171463b8b111d55 0x299c64f85eb04fa 0x13443b68a5f1432) (w 0x211c41e88450996 0xfec35a8c350bf6 0x244314852d04e2 0xde3c780370b0a)) (q (w 0x9c600482e90ac1 0x152401bc0370b91 0xd2413b87ac8797 0x412c6528c6307ae) (w 0x27944d883ff1556 0x1db43e786b31cc2 0x18a435a88470f2a 0x3bd213bc2cf079a))) (q (q (w 0x322c62783d706ea 0x9dc48e83ff859e 0x211c3b687cf12be 0x329a218c6290d6a) (w 0xe5c4c544a981d2 0x10c621890a489b7 0x2441e5854507f6 0x3e422dac0370b4a)) (q (w 0x1a743508df108d2 0x7e44a083f088d3 0x59c26d8321222a 0x1bd425d8dc68c9f) (w 0x193c34e86a31be2 0x1c4444089550952 0x211c3ca85cd0b6a 0xf2c2a286290d6a)))) (q (q (q (w 0x1b8e02f80370122 0x1cc82384690c9d 0x1c4444089551442 0x1e5437181250b6a) (w 0x151435a88470eda 0x1734048862900be 0xdc2d281a30796 0x16d61ff888088d3)) (q (w 0x37743c184930341 0x1f0a327c5cd0b32 0x1b8e2e6866d086a 0x37746d789c509f9) (w 0x12a437185990c9e 0x1c440d185cd12aa 0x445433344a982ce 0x1cc823832c8c9f))) (q (q (w 0x193c092895510c6 0x220425481251752 0x259c2da894f0e22 0x1ad442387cf0eda) (w 0x1734048862907f6 0x540d1895f0796 0x2402f803708d2 0x9da196c0370a8a)) (q (w 0x1f3c1fd82cf1266 0x9de31486b5108e 0x22a44b680f7194d 0x24448e827708d3) (w 0x11a213bc3cb006e 0x257c13b891d07fe 0x211c3b687cf07f6 0x24431483cb0d6a)))))))) (q (q (q (q (q (q (w 0x25540608ca684ef 0xcb41e580911102 0x2b0a196c0370a8a 0x11341bf43ff8932) (w 0x71405280b50162 0xd021bfc5cd093e 0x3c74375843b1da6 0xcf21a0c4b306fe)) (q (w 0x4940a590470e2e 0x17cc1a0437f8966 0x166404c800a8683 0x218c1bf83410dc6) (w 0x8640fc85fb1842 0xd141678a812096 0x1db42e686b3129e 0x21145bf88470f2a))) (q (q (w 0x18a435a88431066 0x172c004805f0f1e 0x1cc01b832d118a 0x2661e588810122) (w 0xaec32e8e0518b5 0xa8464286fb0d86 0x2643888167076e 0x173402f88c512aa)) (q (w 0x1ad44218833065a 0x151404880370c52 0x2b644b34099806e 0x2400a88a70182) (w 0x20f452f80990f1e 0xdc31483cb0d6a 0x1d0204cc6ab0122 0xbe45d6432d8e62)))) (q (q (q (w 0x21dc1d685b48683 0x226c1bb8875039e 0x313c1eb83a51dba 0xfec4498883059e) (w 0x1ad4423876d0f9e 0x1c0c293437f8c52 0x14b4218813c88d3 0xf5c4ba443187f6)) (q (w 0x11a42188c4d0442 0x34c023872b0ebe 0x309c53e815902b6 0x1f3c1fd81e11876) (w 0x1db41bf8ca50f2a 0x10c631486b5108e 0x1d8445482cf0445 0x56480e80ef01ee))) (q (q (w 0x1e541fd8073194e 0x1ad4423876d194a 0x1aac13b89550c52 0x2641bf852d0862) (w 0x24402f80370796 0xf5c12d878881df 0x14b44a78227027a 0x3cfa09ec0470c12)) (q (w 0x4f4626812f07ae 0x20ec395878b0ebe 0x5640ad80d3008e 0x30ec6138a7d18a2) (w 0x32943ca87cf03c2 0x30fc62740478eda 0x1ad442387cf129e 0x5402386ab0c52))))) (q (q (q (q (w 0x264004837f01de 0x210c419884707f6 0xdc31483cb0d6a 0xa420840158122) (w 0x9045418685052e 0x30c42c8836b047e 0x61443a8c2910b2 0x229a023ca7d1112)) (q (w 0x11c0ad80f70d56 0x540f181e714fa 0x1e5450c8b7f1066 0x20f442288430eda) (w 0x18a402f86b5108e 0x2641e58091006e 0xc9200ac0370a8a 0x258a01bc215010e))) (q (q (w 0x1a8c1384015802a 0x563558014808f 0x256202fc1670659 0x5635586a9002a) (w 0x129c33e88f50705 0x36b204cc2cf1e0a 0x1cc264844f095a 0x10940318b9c81df)) (q (w 0xf5c0348ef501da 0x211c3b690550f9e 0x18e66a836d0d6a 0x3222034d0d30565) (w 0x544ab40f78b12 0x95c47440158d56 0x84c0418490827b 0x2c8c55b826b066a)))) (q (q (q (w 0x2c405a8b4b05fa 0x74c0a283c5038a 0x54c3c08cd8830b 0x36520a9ccc70e52) (w 0x5ec0e141d3859e 0x42d43ac417b8bae 0x27420f0c3b9099a 0x241a0f3c9db11ba)) (q (w 0xfec0f081a30a9a 0x1e7435a884514ce 0x84e4af83a9075e 0x26c2111cfb51805) (w 0x18b400a8bdd11ba 0x374c3c742278122 0x79c1118213044e 0x228c1d280150d4e))) (q (q (w 0x84e64c801483cf 0x220212dc8e7044d 0x7ec4b541e783ce 0xc96048836d04ef) (w 0x33542f583610285 0x1ad4346884514ce 0x16e412d80150e02 0x79c1928e610426)) (q (w 0x18a0a1c3a5002a 0x2492031c09107f6 0x188c11382231ba6 0x228c4af801500c6) (w 0x394c4b340638122 0x211c3e783d906c2 0x27920f3c0150d6a 0x89c11183f91ba6)))))) (q (q (q (q (q (w 0x50c03181e70c46 0xe9400a80910012 0x32ec64c40639146 0xe9400a895912ce) (w 0x1b72031c0631146 0x24044b380150012 0x5433b8cb11146 0x1614132406380c6)) (q (w 0x374c4aa414386e2 0x50c0f3c62d124a 0xf9c0318091002a 0x176c8a6414392b6) (w 0x1e746498b391a3a 0xdd452f8a1914ce 0x1ad466a883d108a 0x25546e9895c8427))) (q (q (w 0xebc0f382128447 0x257c04880150752 0x28428083368427 0x142c200800b022a) (w 0x2c40878c5d0d46 0x15640e881c5097a 0x51421f8e4510c6 0x299c1d280090daa)) (q (w 0x32ec46286b5108a 0x1b2c31e84528143 0x5444080a10cc6 0x161435a883d1432) (w 0xa743c38ee68143 0x2ce42528ce910fe 0x32946478d1d06ea 0x1e543b6895f19aa)))) (q (q (q (w 0x324c4228a67108e 0x20f450c8ca314be 0x19dc05085850d6a 0x50c1098091002a) (w 0x24400a81e700c6 0x456460800a8143 0x2864ad80a1125d 0x1e3c6aa8ba707e1)) (q (w 0x20f43068a1903ba 0x1b1c1d280090d6a 0x1c3c52988a70b0a 0x2440f38015129e) (w 0x442c41e4143802a 0x2ce42ed914e83a3 0x84e6498c8b1a3a 0x299c10983df129d))) (q (q (w 0x21143b68a5f1432 0x24435a8847107a 0x2440a181e712be 0x32cc4924143802a) (w 0x544a78cbb03cf 0x18c05083a50286 0x1c544b9406387ce 0x5405080630287)) (q (w 0x385484186d080c7 0x121a050c5851432 0x2d8c70a86d1004e 0x18a013c5851432) (w 0x163c23640638d56 0x4522113c6cf0d9a 0x3b742e686fb0cc6 0x18c1d280150e1a))))) (q (q (q (q (w 0x18c35480150a3a 0x13dc202900484b7 0x222443a87270842 0xfec64586bd1122) (w 0xddc2bc85450a92 0x11b411386cb1a9a 0x19dc1d483af1dea 0x2864423876d08f6)) (q (w 0x1ad44228b7f107a 0x2c640eb889c844f 0x15e42a287bb14fa 0x1e1c41286430d96) (w 0x7e400f831b0406 0x33a414e823b047e 0xd841b8837706ce 0x1e5450c8227158e))) (q (q (w 0x19dc35a8847107a 0x310412d895f0122 0x198c34e86990012 0x2c276847b0df6) (w 0x1c342e686f90d82 0x5403183a512ee 0x29743ab90a2803f 0x75e279870d0cc6)) (q (w 0x7e354801f12b1 0x322c44187a310e9 0x15241fd879704be 0x1644321881f1042) (w 0x11ec33b86cf0d9a 0x312487f824e8407 0x194434c894f1182 0x98414e823b03f2)))) (q (w 0x257c10183610692 0x25dc37c86c10016 0x242e68c4112ce 0x24041d28edd0e1a) (w 0x1db400f86a9002a 0x20f450c88470f2a 0x1aac04880630d6a 0x3f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,207993875794555024665588318212),(4,163),(5,14631420108),(7,132506654711848),(8,119860593524871),(9,139103388934184),(10,16107864185),(11,401138819528116293078366986280),(13,27807507699132040675926021),(14,8296317647994327530687072294838290),(15,64077533020062278689882156),(18,2535600816102031307675343092252703),(19,1032479775828377674836450181164),(21,2040039),(22,7674638256168252850309),(23,7379382258549992243241),(24,12953264180),(26,119996218102232281298157586),(27,7416298264146329247796),(28,46525048839010822730986271454626201604),(30,887303695665373225),(31,8338811121961370976389),(32,254447438494006092497924071500942832430278325102108681),(34,17678402926233532644006181446561602998717124881268591154077700),(35,337599989369253964814856638595687641137284),(37,8892371085553717116968),(41,614075084644440797446239076404),(42,113260906021007),(43,67102725648525156399890567),(45,9150553418602596302968),(46,8486398591398317195304),(47,72542670448838854461759540),(49,8265096174669039919152),(52,58488567378209362339718681320772435999),(58,391859900516638745),(59,47525620728998080338900395145918824462),(60,626459623230327427493937692812),(61,79723788034088),(63,84121834545192),(64,110510113611816),(66,79723788017704),(68,84121834528808),(69,110510113595432),(70,84122371432488),(71,110510650499112),(72,14228070440),(73,326707298068201838899852577550918910804008),(74,7379382251952721133609),(76,284383374490709483017567952372610797999171545051021353),(77,5517478972235631742642921981149188),(80,1032552009625782555438439956524),(84,65894057934701073666195510),(85,9445858997602965242055),(89,4868318109604165922084120947654791),(94,292768064599400468),(95,8523413693780924285071),(96,702645110458204181),(97,4888575746503794659020376374313012),(98,12053414744068695699519919120473991442837369105547750741024808),(101,983009018693486863787871092757),(107,139104395731106),(108,136901613223976),(110,4103772719502171329529722789099473278616281117),(111,792724804889280552),(112,76473708761184221747839096),(113,12013756469),(114,15385147560759206092853),(115,7748474770410060284051),(117,168797668150216573936684183442075429158916),(119,7464738856965577608178035170025497),(121,53171269930242354252782666467992838150),(123,1585335795895246925),(127,3136239260594820481053),(130,1139532215585316948),(131,84122639949876),(132,67101286662874168533590068),(133,1080981019094589574),(134,959370085729984564),(135,968389381894430873),(136,86321931657268),(137,1711436584387829820),(138,1085491769641648329),(139,16711688232),(140,1130498624762978356),(142,117108525670452),(143,39881383643390443131807643919503704200),(145,77682819030195499271618612),(149,1139542661952872654),(152,29319661219451688064376857),(154,623994323171112632275012427829),(158,76473413536705204144578748),(159,34156213174255431157792848),(161,1085490663619559488),(167,176478126571600),(169,49183545378065376905500901325257498645),(171,10330505473188882989061),(176,8191322758108935561369),(177,1260136400722486237292116237292924389730533393),(178,36889930966756450204000665196936855672),(179,106115556941876),(180,633900865099130606520534139042),(181,139103724740809),(186,2765553761415980091263602915839263039631319053),(189,66194666085139491557875764),(190,2398346975800010727444),(191,127008761045127),(193,116010960257179),(194,326708295131210209250256630981153709564049),(196,1085494518219374785),(199,67102393467518591308046478),(200,141303955112000),(201,1139534411655782486),(203,139103321989175),(205,1040427731861512232),(210,20771479608895619210494630798643372052),(212,61662227279252760223203473),(216,1265580220942393389),(217,1139543210366345404),(220,968387732291444889),(222,6789108968389319204997),(225,549694344805174999790249975860),(232,1697925785505669180),(233,11806425149669825126431),(235,8892371098750475026594),(236,1013428126611865759),(240,1002837821204430749560088313887),(242,2039961),(243,8892330548760903884854),(244,596747854579283421565749051444),(245,15089819494550180372486),(246,9335174030109628235964),(247,9335174030108284944436),(248,127003392000132),(249,1139542661952815261),(250,828753601908244520),(251,7564070381167729320071),(256,1315075283132653572),(258,9335092951021945897000),(259,11611185192),(260,6936804518167793008680),(261,1139537713747796008),(262,11074052136),(263,72544072581568179503227039),(264,11611185204),(265,517287690648353550209147937499632948731929),(266,11074052148),(267,1153054009718054952),(271,2150098843603716459575852614696964),(273,1085485714541969462),(274,623994323872359171437967605800),(276,96218475716648),(277,127005338427432),(278,127004801294376),(279,846779546632224820),(280,9224241334397867106356),(281,126455515504777),(282,1116998273119723561),(283,1085497817223930018),(284,10921215611965601529864),(289,37782510914143669815861273),(290,91820295004200),(291,1135039063399112893),(292,101716705189928),(293,6936777502618954014772),(294,34155733486817281222803473),(295,72846488364282292471103628),(296,828759099600830504),(297,95668719894569),(298,72844901921767358175920288),(299,76473413568235349539979457),(300,828759099466383400),(302,762591013874160361819242381318),(307,8338874172907520802868),(309,102266259734690),(311,11807303351597028188180),(312,337599989369253964814856778207276089622660),(314,14020966716623857033261),(315,2398346974700163670057),(318,58491711169031809867253138237641973785),(319,1085491220020060320),(321,22065294554938933353062422),(324,29233467442513660527074921914053893508524859924500),(325,1067454278367510568),(326,8191345248066774179987),(328,10330559517485802184729),(331,13577312602188096593959),(332,3579051189256885346329),(333,84566322259478138890712066092735627650650727017267220),(336,137454054547615),(337,479164098140114835557433659434000065962004),(339,105016045478050),(340,940911810001746959790855135324),(342,105014568730665),(343,9335137999663542845492),(345,479138343962291097193928092543165833510943),(347,1531270604227944453),(348,69288544843961804434336991581724803076),(353,8892299023009327292480),(356,8892253987565024190600),(362,152458630924802334858062705820768063848457),(363,106114751782952),(364,97318524297256),(365,132503030849576),(367,1085473625686343855),(368,1085469776657268881),(369,106114751766568),(370,97318390079528),(371,132503030833192),(372,4868328015241354952699267886760068),(375,106114751537192),(376,132504104607784),(377,132503030603816),(379,8855301943827497320489),(380,12550823988),(381,12013690932),(382,968380033428332691),(383,1080995317645164718),(384,1711473419906539573),(386,8053940326),(387,72846303982416546102673448),(388,1387141674135920659),(391,11363464594522804396052),(392,633901773527682931149954883746),(393,98417364869172),(394,76473745654658074508828724),(395,990910129816969349),(396,1117019159009239113),(397,846777896962129972),(398,846777896961998900),(399,828760198978109492),(400,846774597487591476),(401,846777896022474804),(405,106115287646248),(406,72542485981398117366243380),(407,1085494518420775117),(408,101715093651496),(409,38219361853494930017520775443258777745),(412,136902151184424),(413,968391031698727045),(414,9798992004),(415,864792843481686057),(416,1017933926738911284),(417,1116994422614433833),(418,1116998273120534569),(419,7708107968795214563182757821292597),(421,245461394751185137425371283493017683808966182825173017),(422,136902150586440),(423,37782510914143668339417108),(424,5111711971772292256281481385705525),(425,1585320401457307733),(426,41875225651923098187490784342059417740),(427,20771155055677524580056668564432822276),(428,34155733486834874482630676),(429,4575283464424686731308),(430,594280740024611149213982761113),(446,37782068057164716215312404),(450,103916399468596),(451,139100906020916),(452,11073388584),(453,3791296842547661545400867877335815178665639940),(454,9445818451458530754719),(455,139101174472756),(457,77380587588819686578987170),(459,103915459944500),(460,139100905906228),(461,139100905775156),(462,15436791862),(463,7084410015748688412725),(464,4612122911576070422557),(474,302206469128548619865072564063342731255860),(475,106115690315806),(476,1585320401255964703),(477,1139547609822363810),(478,983009018693486863787871059973),(480,869299742987010207),(490,9445872497402972487837),(494,563012082338471996),(495,106106496385048),(496,131956362371276),(497,136905372475444),(498,32154296157679423470220414865566514355998795612191),(499,1753209),(505,633893309312767021186458820648),(507,933444572132135927281867038780),(509,67),(510,4095636594410358423596),(511,64080447983982726102556724),(512,950348591616016516),(513,1085462629093277736),(515,262470492295739760873408970758),(517,5192923328738741700998736051929141),(518,1459212463857246212),(523,138002468020357),(525,954875284611965060),(527,940933566386292390880713711624),(529,99136086640978047539683335),(530,1072087508490764745174706987016),(531,12027736550504854511622),(533,4612068857383009550348),(537,72544072527512889412976680),(539,11512965616792089505030212423438937672189423569071324986279695859981778965),(541,828757449729155124),(542,1035942826683719814),(544,732891938021799531370334461990),(546,1085469776657268776),(547,279805582297348167637781389332),(550,851275997957562420),(552,1040442024640192552),(553,8892402629997194018868),(554,8191322758109136986262),(555,846777894210412596),(557,9445872477611964604468),(559,4612122914324513988633),(561,1139514621251829812),(563,15053020595190753755202),(564,139103321694260),(565,72845713637062742669279391),(566,4132561606655657492524),(567,4612100385331260760081),(568,72845344517507293060857896),(569,77380107928421827247038610),(570,16711688244),(571,2535581006945266016906080780754964),(572,119861063303365),(574,6896281736338511092680586571612185),(575,4103681523495894850068501014635214284526198825),(576,1117009269242994713),(577,9335137989766125912128),(580,584357267895887438068339384340),(588,1022420481855488052),(590,1022418281489924148),(591,64987289931640292439728278),(600,626473225859619067144766341282),(601,968361341596360756),(604,1121514515318685720),(606,126457260597391),(608,17614096554156082378927485722017472516),(614,1585320400853246025),(615,3434459056416066365163636816389599289254707240),(621,801735851965055028),(622,2271892346101135253292025345753104),(623,76171551048213166906933438),(626,9150598490336890331256),(628,9335137987018219602077),(634,13422764104),(635,77380144799411771899355281),(639,1080987069898621072),(640,119860593467525),(642,1139534411655798836),(643,138555176222816),(646,9445813956658553520318),(647,8117535783463230349364),(650,67705454271614328515248181),(651,9335133491665869217949),(653,8295715997649886066136493190225928),(655,3449113),(656,139102986444852),(657,633898146085952120283855036468),(658,1139542110049198132),(660,62870525909568882736169000),(661,544757999522153730336105742449),(663,549703714644382320567417708686),(664,72544330867511510353576126),(665,2109610781212800345787967090106385),(666,4462608014786254088084278891085960),(667,596749666750392611810372001844),(680,344406966260224210857573063779643749556303),(685,828760198508224564),(686,131956026753228),(691,614089594041951697600054026360),(693,140754200043572),(694,72844311508854062303027252),(695,9335137999664952352930),(696,138000387637410),(697,1004404982089474194),(698,2398355985748044677140),(703,2150175606465101724096830399414301),(709,1585320400316342301),(713,77380587593326032367927453),(715,129755525840936),(716,1080987620459790493),(719,9445872496855968137373),(720,72845824371577529225871400),(721,1000289707807993885983922102292),(722,76473413563732299667996829),(728,8523364146485623144488),(729,5111721884058794651221616871342228),(731,23690420328),(735,8523364151436311257238),(738,262472003637517751443241058334),(739,9150242665829321605160),(740,15033376864),(741,1013430327111311517),(744,41209313416391296599083807866649845809),(749,1585335794821455903),(751,8892330547110898663476),(752,968391031161872534),(756,76171181978181916681084968),(760,954848893110493205),(762,124257967702056),(763,1121501866774675520),(764,6862986027122870591528),(766,1139527816062410804),(773,74959156740740544735682582),(774,113950556342292424709029941),(775,619039843300095640392799936662),(778,131954818097257),(779,127007888285736),(781,5608481308422950846488),(784,1035937873579024438),(787,1531274456545533971),(792,132505447014564),(793,119988581118641326698717193),(794,7268431542938203488264),(795,1139543209829441698),(796,3579091739246523285552),(797,62870599701049876713406504),(799,28135300469020532069232304747031250388287192449030),(800,77380144799411770892738717),(802,1648378493358686254),(813,1135039063399170220),(816,6420241645857945133108),(818,7674638256168252833927),(825,8892371097099462500392),(826,126456656355462),(828,1085494518219284656),(831,2535581006945450569919611258986521),(832,11806425149670294986797),(835,55617007907890002828402740),(836,626465972304701371671525957672),(837,1085494518219284520),(841,77380144857950869467300013),(842,5192923322088764118788450855149725),(859,846777895552704564),(863,16711942240),(866,76473745569078685532962868),(868,136904230830135),(873,1139543212379766984),(876,8523364123394603802664),(879,34155954726160522683949078),(880,16644243480),(882,8486331026406911295528),(883,633892402618402312413601071144),(888,1139511871331786804),(891,53198639737299335484858408),(900,5192910948732926490505913306120244),(901,124258303909940),(906,1085490668451602528),(908,460569311695856328558663598120),(909,959370087072161844),(910,828752501658509364),(911,1126036810470269087),(912,122406174453910658544091140),(915,1017926228882333748),(918,132506319167540),(919,229252201357332),(920,1080950232232017972),(921,1823994134176776196),(922,21925100603686456501666625015616352018984261001352),(923,1842008532686258180),(924,77380144655277887897870399),(925,65894390228328969214861460),(926,270245116378267668),(927,14352044320389790793794),(928,6936804515419081547828),(929,1017882239625052213),(930,3547445),(931,77380587593332082232271010),(932,130856783405215),(933,12101960385860158988361),(935,139105067212964),(936,3350797),(937,3481873),(938,1085494518957334568),(940,14942340130748496445506),(942,3350805),(944,212945636025492529259076435972),(947,77378373754327766762922036),(949,3514649),(950,3547417),(952,77380513806355788266602658),(953,3318043),(954,3416349),(955,3394471154679204233236),(956,3514653),(957,3547421),(958,77380107932945221305221160),(959,3547423),(967,1884281),(968,3481897),(970,3547433),(972,2629913),(973,1787975236655292420),(974,1819512527466643500),(975,132506654711860),(976,99135754491495030840434713),(978,4868332964281059952614886513688712),(979,99136086640987943144570948),(983,1153054011731583152),(987,3547447),(988,116556286443604),(990,3252551),(991,279802257308586338092723707929),(992,8486213898726302490647),(994,139104932970718),(999,3547457),(1000,14610330271413866733609),(1002,619027450555939875047811031189),(1003,3318109),(1004,1711436585461522509),(1006,9445818460258180800552),(1008,12138466566639385706544),(1009,3481929),(1010,1441220604597764125),(1012,8892060312989568761896),(1013,1387177408666705940),(1015,84122438541352),(1016,13577884612119143186529),(1017,131951194325124),(1018,139104396099806),(1020,2398346971949840908308),(1021,2398355979149095649300),(1022,2292174755704676234238833057022001),(1023,1085494518890553506),(1025,4612122914325856165917),(1026,119688268305299409180672066),(1027,67963434172373460583078148600001634325),(1029,1711506409751666741),(1030,1878109354898235477),(1031,1135023660840230966),(1035,2287643984011888607252),(1036,12986944727638216351775),(1038,13318932063474063417350),(1041,1004371442890670140),(1046,14227923028),(1048,1139543212782469326),(1049,3481969),(1050,633901773564603440894668193949),(1051,981896879624298639),(1053,14942245541958624911366),(1056,7268526131177983385617),(1061,1117012568181407864),(1063,446499651663900788226638423720145010892808),(1067,1153054011731747021),(1069,725163654659670032),(1071,1783483730447679532),(1072,1153054009718055057),(1074,1080985420899664029),(1075,900799093062967305),(1076,16711860310),(1077,1153054009516753060),(1078,4612122918173677158417),(1079,124258908332084),(1081,842263300809064500),(1084,72845602970112947383468164),(1085,1261038134314082312),(1086,882806693041438772),(1087,67798335410198960808242130852264820780),(1090,84633957858870501090467860),(1094,140753462059223),(1098,39881343100854459209902005637700886580),(1103,138554573168781),(1104,126458064961591),(1105,8322211925),(1106,1004420928699408543),(1109,544992733879058492),(1112,12885893184),(1113,477897147109524877472645136524),(1115,89464532510094128935411720),(1118,544992731194359816),(1119,1585329197751590943),(1121,77380144655275689210273949),(1127,111225344864159682557124625),(1134,139104396042430),(1135,626464157218677831915835392145),(1136,62569327476838052316414088),(1137,1153054009516957872),(1138,102767402377213166832230452),(1142,12544200348021551439909),(1144,1153060609002791125),(1145,4612122918174146961461),(1146,1711436583582441549),(1147,7416460413525399052328),(1148,37480722203628425615786028),(1152,1753174),(1154,563012082002829357),(1155,900806791725064255),(1156,139104395968575),(1157,9150490359409638965264),(1159,1878125300434313308),(1161,123314344747336099095494722),(1163,1878069767647240212),(1164,16643981415),(1165,126456722620471),(1167,76473265944715673285705885),(1171,15436283928),(1173,132504305901620),(1175,14362288182),(1176,16644743369),(1178,1745097),(1179,111229993457173206344794153),(1180,9150296695275450998807),(1181,584371778990724007074964283556),(1182,7140101458947501073167453675315225),(1187,14610298737421724516418),(1188,127008023060519),(1190,89469218532590681822986281),(1192,9150670494044522881063),(1193,77378373727307818400456857),(1200,500916249433725888358710319855722331242540),(1211,132506252337342),(1216,72845344589573134576918664),(1219,99136086640987943144554504),(1220,1135023664799686749),(1223,3394583752915957219336),(1226,31435650392705809278074888),(1230,1116972980930379896),(1231,132506654974148),(1235,8191322758109539328135),(1242,999917329072046103),(1251,106390084321065885277790281),(1252,16644751480),(1255,76472749435906351315771549),(1263,12544848943885073162265),(1268,8781690634857772212399),(1270,13577312602189103489072),(1272,2793753),(1277,202861573210120),(1278,5132068674705623946038599567777845),(1279,163283987038288),(1280,2892057),(1281,29319919527911915526496276),(1282,1878051627853062169),(1285,106115691282594),(1286,5192923331761462150471320662720669),(1287,139104932667446),(1288,1387155418501259289),(1290,3383607),(1291,2287643984011888607240),(1292,3416445),(1293,846774597486805013),(1295,122113314174702019548758057),(1297,29233155004771096251301176074476658078233057705990),(1298,131401304367238),(1300,140753462083795),(1301,1153060609606951132),(1303,227806659595640129534912806932),(1306,2398355982998929981462),(1307,9335070435223771766837),(1308,981897982155620454),(1309,1753143),(1310,833250051756654632),(1311,139104932954332),(1314,1067469668241768532),(1316,9150310206077084893214),(1317,954848889419833398),(1321,68725181423645),(1324,1153058957990305951),(1325,141295566651456),(1327,3416405),(1328,13023838211936606199833),(1330,127008023060646),(1331,3514721),(1332,2892097),(1334,292768064666509348),(1335,3579051200253008257044),(1336,229251731456020),(1337,833231906056503320),(1340,34154847844943360432480276),(1344,89464347903039054343880729),(1348,61151627840759840220177423281523654704),(1350,262470492037476332793191841836),(1356,7933005284632488460420),(1357,228704928890960),(1358,1013416029701980302),(1361,175934678769712),(1363,3416373),(1364,9445872508949925167261),(1368,110511187230806),(1371,869296994543485073),(1373,3514709),(1374,16980582584),(1377,1017930077441392789),(1381,9335052421375286984858),(1385,14647012062339038109700),(1390,563000534983155732),(1391,563003283292266521),(1392,4612100396326712680473),(1393,4612100382582011887636),(1395,140754468847806),(1396,77378373745326614956474513),(1397,123314603042287727034376258),(1398,15168315597),(1399,8855455092055700259016),(1401,3449161),(1402,15503769766),(1403,1157562007659642944),(1404,563000535318773813),(1405,31434469665959508711882760),(1408,62870046294216368882516103),(1409,11806425149669825044497),(1410,36558131129543863999969552932295352328),(1412,140754468847838),(1417,262470492258846274375257702404),(1419,1261030437598470149),(1422,3449129),(1424,208923115102268),(1425,869298643609600157),(1426,229256563753020),(1427,194072191664188),(1428,563003285909930044),(1429,20771337609743357579739415999789916185),(1430,1139531665762648237),(1431,1261038134985170951),(1432,14021056844145768497237),(1434,136903492436022),(1437,3579082725447514112020),(1438,1139531116677685405),(1441,139103389196452),(1444,1139514621251829917),(1445,8191196629828961018006),(1446,633893309312739995191453434013),(1450,34156213174242234870497328),(1452,382838957232300054),(1457,1878069770600488980),(1459,34155733486834876093546556),(1460,3579091739246523301948),(1465,9445602264932790042685),(1469,292768064666509332),(1471,3514697),(1472,1585329197751697481),(1476,1139523419156750481),(1477,1265562078530674713),(1479,279803768023161519357078847496),(1480,1040455769877504071),(1481,14647043593583743614985),(1482,153941761531912),(1485,8338666980381257539604),(1486,1787965337157812228),(1488,563000535318700052),(1489,208923115102300),(1490,2150098845719631791801134525636612),(1497,175933739245630),(1499,229254349103124),(1502,99136086609449551411879944),(1510,1265580221278101524),(1513,34156139369260889183748144),(1514,141303955292272),(1515,120410818732189),(1518,1035937873579024425),(1520,2213847999418284015624),(1521,124257968619629),(1525,34155733401264832295149588),(1527,8117414155484079988869),(1529,1139548159443697837),(1531,3579082725447514095624),(1532,139103388934308),(1533,186930197864468),(1534,127008760733831),(1535,67102393472023290916814995),(1538,34154552751081375735660552),(1540,1261037034399662085),(1541,414377896640167956),(1542,680094126972280852),(1543,154487558414356),(1545,130856582103199),(1548,99139185693982980500168729),(1553,5030552625516973389041000359534712),(1557,71939277553794800009076881),(1558,1085498365033455778),(1559,954848893111279751),(1563,4612122919273994035229),(1564,132506655056079),(1566,544992733879058480),(1567,1134992872366907446),(1568,9445818455308029493410),(1570,1080973869852729385),(1574,1072087508416986776079123554312),(1575,1441214007528095785),(1577,1884247),(1580,9150454357554480742416),(1582,120410953269398),(1584,1153060607257723039),(1587,1117015317564457080),(1589,3394583745769534332948),(1592,139102650900639),(1593,4503234731298638596562915014361230),(1594,9150589481488032718968),(1598,62871559003799854209179781),(1599,139103120662690),(1601,911201249501394458749705191504),(1602,9445602263833278406813),(1606,1261048030589820950),(1607,1585335794821406800),(1608,9150553421901131186296),(1611,2398355985746165415956),(1612,139104395968702),(1614,1396146124343336982),(1617,1711436584052072507),(1619,544975689837912084),(1621,1135029716073283614),(1623,229256563695693),(1626,130857387614409),(1627,1085494518957662409),(1628,990910129817288852),(1630,175934544551998),(1631,99139259480959275338375193),(1634,1441220604597854239),(1638,990910129816248341),(1639,544997683828957251),(1642,544992733879042096),(1645,72845418376549429549342860),(1646,8043748802220925706402),(1648,8892330548759025148061),(1652,32038858770779428822024222),(1653,130857119236286),(1654,999917329072046230),(1655,34154847921514999659569172),(1657,1139534415682830498),(1658,1085489568940392610),(1659,31435023117832309941911560),(1660,8892299023561633554589),(1661,614066016483056349791312355348),(1662,1153060609002537147),(1665,2031830),(1670,2398324448454548594696),(1671,1004420928631373854),(1672,1004420927825969182),(1675,31433842382078812268707848),(1676,31433842382079911780335624),(1677,18777455051249496808386898365258080264),(1678,1585335794821480533),(1679,1585335794821480477),(1683,7647018130941633363885791708913672),(1685,3579091732646768836616),(1686,8523395679381877997718),(1694,139104395894989),(1697,1080990367828746281),(1701,11437274089914821238809),(1706,1085494516742758562),(1709,544997683829129289),(1711,81304430810679363213336642),(1712,202866405638224),(1713,34156213156237184021954608),(1719,15839584420),(1720,16712081592),(1723,139101174489250),(1726,139104932995256),(1727,139102516682909),(1730,477902286077402023408285507729),(1731,10478448742390829391892),(1732,1126036810940031135),(1733,14020966716625669070893),(1734,1531276106215890964),(1735,137454457340082),(1738,1441187618577842207),(1739,12544222866020157857817),(1741,4169401060405453332500),(1742,1153054010657718447),(1743,9445732861074572828822),(1744,1387144422915022873),(1746,16980517084),(1749,1153058959735447774),(1752,4464440867097980248089),(1755,1387155418836803613),(1756,31435650392701960651415560),(1758,139102986444957),(1760,1153052361591603359),(1761,132505044263071),(1762,76473782525628771802038429),(1764,139101979771037),(1766,139104932823228),(1767,139104932823101),(1769,132506655056073),(1772,139104932839614),(1773,1441187619047546897),(1774,8302034753246813757597),(1776,11363757346092111798297),(1778,139104396001444),(1781,1441220604597878837),(1783,1261048029516054545),(1786,126458199482470),(1790,117106042126360),(1793,1013430877135978650),(1796,1135039063399170237),(1798,2695489),(1802,1878069770600489028),(1807,1878069770264682541),(1808,131957436235919),(1810,136894969708568),(1811,1265580220472336404),(1812,34155991763780352061521928),(1813,544992731194376212),(1816,61151627840759837748313717404443615249),(1817,9482747966750479745108),(1818,4612122914322164924436),(1819,139104396042404),(1820,7933032301282316247190),(1821,968389374981496855),(1822,8338666993577611722837),(1823,16711950520),(1825,1531292599292960788),(1826,1585320401322975249),(1832,1585329197751640141),(1833,16980517052),(1834,34155733495842073737371668),(1837,1010191112170186327141122588703),(1838,237502900961340),(1839,9150292209824074612856),(1840,16912449560),(1841,2515281262251981731506388558430236),(1844,3136239260595290284057),(1851,954848891298914397),(1852,77380107892385333780930710),(1853,1153060609002700976),(1856,954848886466486293),(1857,8744747577974843482260),(1858,1126026915335495870),(1860,1040455773166289031),(1864,8523395679382683246727),(1866,93695551328666361425813529),(1867,1531332181376016404),(1871,954875284611965077),(1872,15089914069593136472110),(1873,4612122914324849532953),(1874,257513593465923043311625748505),(1875,53171655395067583412431608611286155295),(1878,89464347903039054343864345),(1879,1035941177416278183),(1882,1261038133911388179),(1883,25390246427791075900964868),(1885,122113314174702019414540329),(1886,106397573658627413568462856),(1887,435607954788799593032101026912852355833881),(1888,99135754491495030840303621),(1891,13577312605488242360365),(1892,111225344864159682288812109),(1893,123622995615123215393153049),(1898,193528878342224),(1900,1589824000480419869),(1901,14647097636781151133702),(1902,139103322169534),(1905,13577884560991651110985),(1910,11363487112520941248532),(1913,16175128774),(1916,66498484090646673965162644),(1917,16175128742),(1919,139104395911375),(1920,1139537714419056815),(1925,14905446628856175190060),(1929,549711271832923659125763883158),(1934,105014904504479),(1935,122113314206249757130080309),(1936,684593876228808725),(1939,435580207154399965940830382033066233602094),(1942,1126026915335233695),(1944,2398355975300804952081),(1948,812186592599899355134134648836),(1952,684615317376630808),(1956,34155733495842075348271145),(1957,1017926229218082952),(1959,99136086609449551411879953),(1963,15089819494548301324294),(1968,9150287705672744869909),(1970,76171181955672715442585733),(1973,138553901154391),(1977,4169401060404111065105),(1980,2031703),(1984,3023169),(1991,1126021966526398639),(1992,76171182090807096301387908),(1994,139103724904655),(1995,132504910110884),(1997,8265145769249046364316),(2000,1139540463332327612),(2001,10330505474288394600455),(2002,619042563678369192688057835670),(2008,1585329197751697425),(2009,34154847921514998585786385),(2014,633883637574105654933947916441),(2016,1441214007528112145),(2018,4169401061503622692881),(2020,114912724025508),(2021,3394583751268568899604),(2022,1085497266528592048),(2023,140754468593854),(2027,74959046177398833338679416),(2028,1261055727171215367),(2029,1261048029516038161),(2034,544992736026804316),(2035,10330424401798923231249),(2047,41210530509533317509903960959219826808),(2054,126454038454296),(2055,1153060609606656157),(2056,1004414880512729160),(2057,75566055071188231870718099),(2063,614061785242782280780928786494),(2064,136354877866039),(2067,66498779238544706290983045),(2069,9335169515514951745656),(2070,29319919473868719998050326),(2075,9150485859658302169097),(2079,105565935476894),(2080,292763114783580182),(2082,132506655138011),(2083,1261089810957910024),(2084,990910129816895621),(2087,544997681681367081),(2088,6789117975588439728263),(2090,1261037035473543173),(2093,10201538584),(2095,123615100264518088329838596),(2096,15089733919008555704326),(2097,1080973869852729398),(2098,1441187619047645213),(2099,99135754459968181027012613),(2101,1157564208629350464),(2103,41874982203579477561631076364007342216),(2108,72846082666534654589804701),(2109,10330604557878645956628),(2110,1261054628464893974),(2112,111225344864155832655675433),(2118,7822320286348798533641),(2120,414377898519240712),(2123,16644735060),(2124,16644882552),(2127,1589821251701121029),(2128,127008761372879),(2130,126456723087424),(2131,139104060407996),(2132,16175128711),(2134,139102583947318),(2135,96718677764131257546350633),(2137,1153060607727730850),(2138,1585320400450560031),(2139,1139543211775852706),(2146,1711436583985127484),(2148,62871558931741709610090631),(2149,61147003104704681136526135748672733228),(2153,1585335794821341257),(2154,7637744768020833730696),(2155,4612194978517769330748),(2158,29319845655362830996938769),(2161,7647018130941633363885791709044761),(2164,860284847150874779),(2165,1126030763156365502),(2166,122406174444903459155132420),(2169,138553901154359),(2172,29319587400947447055491097),(2175,116561655931021),(2177,206716306792489),(2179,14647012049144898576388),(2182,1062973771504853198),(2186,106115691282553),(2199,16912449657),(2203,16912449639),(2216,9298244448833222549543),(2219,140752388317374),(2222,131956831289399),(2224,1153053461439013079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598598 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f7434c86c10229 0x242e687ff0df2 0x544bb870d0122 0x37d40eb89a4822b) (w 0x24311862d022a 0x310208ac0150122 0x9b4480870d0b9a 0x18c3548115003e)) (q (w 0x7e00a8009074a 0x35c1614063987a 0x35e00a800912ce 0x1b2c77d863d1299) (w 0x211c41e87951432 0x161400a80910d6a 0x1a9c4ba866319d6 0x18c06b801512e6))) (q (q (w 0x4540f38014822b 0x75e031894e822b 0x1c542c285b91fc9 0x18c06b811503ae) (w 0x52031c6ab002a 0x1f3c1e883611ca6 0x259c00f86b5108e 0x23b411d40d781ae)) (q (w 0x429477d81d10432 0x211c3ca8585002a 0x24435a883d14be 0x192c051824e822b) (w 0x79e033840683af 0x170c2de8449109e 0x32dc2f3841d12aa 0x28a434c84c502c2)))) (q (q (q (w 0x1e3c3318dab0552 0x229c175860d1f7a 0x1c3c67a83c3076e 0x2dfc5338627022a) (w 0x21143ca8a5f1432 0x294c35a8847107a 0x257c00a80910012 0xf7a08ac5850d8e)) (q (w 0x299c4a783b70426 0x21143b68a5f1432 0x45435a8847107a 0x1a4a08ac95f0122) (w 0x13144a79115185a 0x16e400a80090bce 0x176400586f30dda 0x161408a85b70ba6))) (q (q (w 0x5406b8c3d0286 0xab200fc063003e 0x7a031cefb2152 0x7e35489010d56) (w 0x240400487ff0f1d 0x7e00f86a9002a 0x18b431182230029 0x24bc048801f01af)) (q (w 0x35e06b8090803f 0x7a08ac6490311 0x7745b9401f8d56 0x253c387860d03a2) (w 0x7c15d8015114e 0xda436741438d8e 0x6263808e7a82c3 0x32bc651846d0d95))))) (q (q (q (q (w 0x118a0e8c5851432 0x80e72982af0cd6 0xfec399883b1d69 0x374c36989668427) (w 0x1aac497878f002a 0x1ad40e8883c8447 0x2a0e8c2bd058e 0x50a113c6c1133e)) (q (w 0x74452986b500c6 0x19dc048801f0446 0x253a0a1c0150f1e 0x198c0a18453022a) (w 0x88c0e889010f1e 0x5433b8091003e 0x7e2e486ab0d52 0x2c36085d309bd))) (q (q (w 0x30e403184530c92 0x35c00f40918cc6 0x1ffa00fc6ab125e 0x5448080d78012) (w 0x7e3c7801f0d52 0x255a08ac3a90565 0x2a00fc6ab003e 0x198c386904510ae)) (q (w 0x1c3c03186fa8287 0x197476441d18cc6 0xe9483d86fd01d6 0x16e42b286bb0d8e) (w 0x14ec3a5894681d7 0x33b2111c125220e 0x93e20e8443172a 0x1fca12dc06f05a9)))) (q (q (q (w 0x55212fc07b010a 0x3ac1118f1f21da 0x1594693806500d6 0x333c6ad8b8109a6) (w 0x1db43e7801f0a06 0x210c4198b7f108e 0x1ad44228a67117e 0x9862cd800a81d7)) (q (w 0x99669e8eff216e 0x2140cc81770679 0x26042d480a500f6 0x16341fb407b85e6) (w 0x211453383771a3e 0x3abc02c853a84db 0xc127906680b3 0x14440ac88bd1a4e))) (q (q (w 0x211c3b6801f0a06 0x4352001c84516fe 0x417c715429d813a 0x3dc2ed822308ce) (w 0x22fc22780211702 0x256c46284d30f4e 0x2dfc00f850312be 0xfec35a884514ce)) (q (w 0xaa60ef87a48043 0xab64ad8adf114d 0x56407b80ed0981 0x299c71585db117e) (w 0x211c3b68157108a 0x2a429a42af8d6a 0x52c5eb852b04be 0x218c15788c50292)))))) (q (q (q (q (q (w 0x1db44af895b1bde 0x4941fd86b5108e 0x2a6004801f10ca 0xa76177825f0539) (w 0x2e04693806b0445 0x7c28182af0bb6 0x1ad44228a6716fe 0xa74431422389a6)) (q (w 0x38e43f981251bde 0xedc4d381cd05fa 0x256c1568223118a 0x1db400f850312be) (w 0x128c1fd86b5108e 0x2314075894e8447 0x52c27a86ab01d7 0x14fc28184390a76))) (q (q (w 0x2d24295429d803e 0x3ac7188f2d10c6 0x299c00f86bb129e 0x1ad44218833108a) (w 0x36844a740eb8012 0x211c3a286ab114e 0xa7407542af8d6a 0x16ac355896312aa)) (q (w 0x210c41987f1055e 0x14fc2a1905b0d6a 0x3ae2e4878f003e 0x97214ec543003d) (w 0xb140328ce90612 0xdc466a82751a4e 0x253c26980251bd6 0x140c4b1895512ce)))) (q (q (q (w 0x211c3a287cf07f6 0x202c00f853f20b6 0xa7435a883d1432 0x962e486ab01d6) (w 0x3ae2ae86532219 0x4ac6c780e31596 0x92071c5fb0d76 0x9600f853f0c2a)) (q (w 0x4ae00487050621 0x840cd8b230a55 0x113c037806510c6 0x219429d841d0872) (w 0x134c11182ad0152 0x258c4aa888112ce 0x94095853f0a06 0x21145bf801f0f1e))) (q (q (w 0x1aac004829d0d6a 0x7c29f86150b92 0x1a2010c01f0a7a 0xb94063402584ea) (w 0x7c427f8085013e 0x6ec78e81490986 0x14ec33689a7036a 0x3a22037c009086a)) (q (w 0x363c17d81f1045a 0x428430184790d82 0x8430b83890bf6 0x8600f85030f1e) (w 0x9204fc0a508e1 0xebc3e78a1914ce 0x211c41e88450752 0x23141b886b51156))))) (q (q (q (q (w 0xfec4af8955129e 0x2a6132912e804b 0x4ae004801f0042 0x137c3608479044d) (w 0x17ec61c8743074a 0x1e3c010868b04ca 0x22c40958009003e 0x4ae3c780210d16)) (q (w 0x19cc3a4800f04d5 0x1e7c1158266801f 0x4ac0048efb0bf6 0x7c01085030f1e) (w 0x438a010c01f0a7a 0x2554440812b89a6 0x1aac0a4c50312c6 0x14fc622829d0d6a))) (q (q (w 0x6d62e48021003e 0x2a6004801f0152 0x36c20ddc29d20b5 0x434c08984c71626) (w 0xdc482a90e3049e 0x18b400f85030a22 0x20f450c88470eda 0x84881884514ce)) (q (w 0x20f450c83011162 0x13d41fd80212206 0x840e8878e8227 0x6d405481bb0226) (w 0x2a62e4801f126a 0xb3c5448361209d 0x150c44b8f4109a6 0x7c0548e610d76)))) (q (q (q (w 0x20cc4228a670c5a 0x44e01091031086 0x329c59780f30005 0x211c3b687cf0c5a) (w 0x3ce01080732206 0x524079812b12f5 0x140c771811302a2 0x18b41fd80a9003e)) (q (w 0x8488188431066 0x25fc07989668227 0x44c1328e6113de 0x241fd80a9003e) (w 0x1f3c41980dc81e7 0x17f44238843115a 0x26b42a183450d6a 0x25b435d8265188a))) (q (q (w 0x3cc4d589551362 0x2a4010801f0d66 0x31fc89740f38012 0x7c29f800901e6) (w 0x140c095896281e7 0x44e01086b5003e 0xc6d88b171d6d 0x3af4597824f0252)) (q (w 0x140c28890e3191a 0x211c3b68073003e 0x1ad44228a6716fe 0x1aac089412b8042) (w 0x44e0108c450376 0x2c2fd872704cd 0x38e425e80b508f2 0x24281853b038a))))))) (q (q (q (q (q (q (w 0x44e08984f48293 0x6d60e585370675 0x3ce4081875d0fb5 0xc069824f0002) (w 0x9b465390e3191a 0x7c2818511129e 0x211c3b6807307f6 0x18b435a884516fe)) (q (w 0x18b41fd812b0042 0x1e7c3c740038042 0x6ec001800919ea 0xe08980f30152) (w 0x52c29d83330291 0x72c0da833d1d22 0x2f5c25985030ada 0xc27a40218012))) (q (q (w 0x3dc45f8ea68007 0xa054c5db059e 0x14f42e4801f0a7e 0x356c4b14003803e) (w 0x256c4b38d3d01a7 0x2c2e685b9003e 0x1aac00185d90ba6 0x3de23c8cb881e7)) (q (w 0x418c012410381d2 0x10fc07986ab12b6 0x44e00185cd0bba 0x256c012832f0c41) (w 0x173400f81130d56 0x17642e9800b0bba 0x96079843f0006 0x17342dc80d312b5)))) (q (q (q (w 0x1e3a069c6ab0006 0x9601280d30d16 0x174c00585a101a5 0x7c01280030bb2) (w 0x3a42bc80f6804b 0x16e400f8ca70bd6 0x299c00185d30bb2 0x18b40dd86b5108a)) (q (w 0x150c44740d3804a 0xc2e680d3003e 0x44e097895a81e7 0x562095c73b0015) (w 0x1cc2ee88d10226 0x3cc35a88470eda 0x173406980250c5a 0x7a001c4f50006))) (q (q (w 0x5ca001c0030a7e 0x2b40d781ad01aa 0x260441b80ce804b 0x139c00540d38396) (w 0x3ce179898101a6 0x113a089cfa11bc9 0xa6a0a4c44903ce 0x217c2e18d2b0c66)) (q (w 0x160c2bd82c50ffa 0x299c49e417389a6 0x6b63e487cd0a3e 0x6b41eb868102e5) (w 0xf820b9c0fd017a 0xeec37f86bb201e 0x242bc8965035f 0x233a0dac58512ce))))) (q (q (q (q (w 0x41f20ddcfc11f02 0x1db43a28a5f0082 0x34ac40d88110f9e 0x56a020c0fd0bda) (w 0x441c52f851f056e 0x3c7c3fd87c70f92 0x2f43ac89470ffa 0x7fc18641d181fa)) (q (w 0x1fe43e39107154e 0x1ff45468ea107b2 0x3f42658aeb128e 0x7c66e78b7a83cf) (w 0x1d14109826f1e15 0x1ac0ffc7cf0eda 0x17b4695881b00ca 0x16e41dd422381fa))) (q (q (w 0x7c42698223044f 0x3182111c00901fa 0xeb411188d50dfe 0x7c607e81f1074a) (w 0x1f3c3b682131e3d 0x206c032806b0447 0x3f426985ed1a56 0x5440f88560849f)) (q (w 0x6d428885e30af2 0x177425c41f1887e 0xf4a12ec0090776 0x99e40d87cf1b9e) (w 0x15e413382270bd9 0x972113c00909a6 0x89e2bc8227075a 0x1bdc05a8e5f11bd)))) (q (q (q (w 0x97600482bb0ba2 0x1bdc1ae82e521d1 0x2fbc0ce80170db2 0x242ee828d06c2) (w 0xa3412e8575002f 0x3c740b242678bba 0x9b6004809d0146 0x297c5798a670089)) (q (w 0x4043e387c90f9a 0x5c13383d1008b 0x514146826d04ba 0x2364438885b0bba) (w 0x61c2bc852d02c6 0x6d4113889913d6 0x5e0f883fb087e 0x1dcc08f877f0049))) (q (q (w 0x128c2e1808d1036 0x1ff443883e50f3a 0x178c15d82d3058a 0x961b689eb030e) (w 0x299c34288bf11f1 0x36543e587cd1066 0x2f45bd836d004a 0x9208fc4d3087e)) (q (w 0xf5c1e9802586c6 0x1b1c00b811f008a 0x22644f585830af6 0xfec21f81b5044e) (w 0x2d24258401783e2 0xd747968b4b093e 0x23642ee81c9028a 0x1aec00b83a5075a)))))) (q (q (q (q (q (w 0x6d40f882271132 0x5e004843f0af2 0x27cc022c02b22b9 0x5c0b1c963023f) (w 0x25942a58954802f 0x7c66e78e68836b 0x152c0048d110775 0x3420f8c1f1075a)) (q (w 0x13ac05287cf1766 0x242c438881b0396 0x17e2113cfc50bda 0x14a40ce80d102f2) (w 0x21c40e584eb014a 0x89c25781bb1216 0x2425184cb1096 0x2b4c52f82b682f3))) (q (q (w 0x3c7c3fd851b0f8e 0x1d644a387fd151a 0x2f42c1857b1226 0x2f6734836d01fa) (w 0x1020bccb3d02f1 0x132c0bc88d90b86 0x15e47348361017a 0x2b4a020c9af13d6)) (q (w 0x297c0ad907d056e 0x1a0c41c882f0eda 0x3f41b683cf10be 0x432a05ec3a70756) (w 0x28443d488331d8e 0x2f61d383ab017a 0x2bac3ac8ea10b45 0x1bf432e80bd0996)))) (q (q (q (w 0xeac1d688d90bba 0x27ac35d8041074a 0x1b1c2bc80fd03e2 0x6d41fd85830af6) (w 0x152c2a788888083 0x26bc2a68898817b 0x58c00b8041017a 0x3bfc41a8a3e802f)) (q (w 0x9ba020c0090e26 0x3ca05ec7cf0e8a 0x5a0b1c0610396 0x21c200bc5791b4a) (w 0x58e7ed815b02c6 0x2d520bcc5791b49 0x2a9c26782cb04f6 0x20ac3e38a6d0c8a))) (q (q (w 0x244c3ac8f271d42 0x127a0cec5830af6 0x2364329805b1e3a 0xd8401290a717de) (w 0x76c3e783d307ae 0x3f142f688711036 0x27cc4d784d31336 0x3cb448f40258012)) (q (w 0x16e42e1855111b2 0x9600486bb004a 0x2cf479686891095 0x5cc2dc88d90377) (w 0x6740128899049e 0x27ac2c1857b0af2 0x4c269861d1336 0xc642fd90a10d76))))) (q (q (q (q (w 0x5c0bc89f3135e 0x17740dd40258012 0x242fd90a10d76 0xeb4012896482e7) (w 0x15e40b988d912ca 0x27cc00b89af0632 0x273c2ae402582f2 0x1a241358c672142)) (q (w 0x5ce00485fb0026 0xc640b982950049 0x27cc00b8579135e 0x8144f1401782f2) (w 0x259400480170d5e 0x96576800a802f 0x15e40b9c009035d 0x15e400b8041033b))) (q (q (w 0x42dc69e8c66802f 0x5c4df81af8012 0x135458241bb8af2 0x7c64d78871206e) (w 0x3c7a102c32f1095 0x89e1d688bf14d2 0x83c2ae86531b89 0x89c46c85dd17ae)) (q (w 0x27ac2f183cd2042 0x128c4df86bb13e6 0x16544b280090fae 0x27ac0c386c71cc6) (w 0x89e00b81bb1336 0x38e2fd90a101c5 0x319c28186af13c6 0x26fc113847b12ca)))) (q (q (q (w 0x4fa113c1bb002e 0x27f416283fd0c7a 0xf4c1eb868106c6 0x17b440d87cf0d76) (w 0x3a4408588de827f 0x2428185dd0336 0x93e1d689648337 0x182409f819b11b2)) (q (w 0x150c44c81f12132 0x26fc29f89af09a6 0x4284075413f93e6 0x159409f83190bf6) (w 0x26bc11384650ac6 0x5c4df85790a7e 0x10200bc1bb13e6 0xf82020c0170af2))) (q (q (w 0x2451f83bb0ca6 0x5c020857901d7 0x1063238690802f 0x2f48328ba502a9) (w 0x206c03587cf0eda 0x17742f68d2b11b2 0x3d44cd89eb0b72 0x3d41b7817c827f)) (q (w 0x4fc07190988377 0x22e44f989af09a6 0x6bc29f852d1bfa 0x26ba071c9bf0a06) (w 0x7c618c813f9262 0x15e445c858701c5 0x174c41840e3802e 0x2477f8a3f0776)))))))) (q (q (q (q (q (q (q (w 0xe7a12ec579044f 0x1bfc1f0840b0cb2 0xac51f83bb1b9a 0x15e412e82678012) (w 0x5e0718017079a 0x37f2071c22704cd 0x99e4df825d8a5a 0x441a065c0cb192d)) (q (w 0x251c0658127077a 0x1f3428f8a67216a 0x32e1b88deb0f92 0x9be4cd89eb049e) (w 0x17740074275935e 0x4264331827511b2 0x15f42c482670a7e 0x5c4fb8585137e))) (q (q (w 0x40c695400f8012 0x26bc137825c8207 0x19b407b425d937e 0x1bc07b426f8df6) (w 0x178c748810b04de 0x40842ee8bd70a06 0x26fc12e88d912ca 0x22e400787251262)) (q (w 0x16342c4857d137e 0xf342bc89f70b0a 0x203a007c0170bc6 0x16143dc806f8d5e) (w 0x97600b800f0a82 0x3f45ac87210b45 0x181a137cb590266 0xb9c32582071276)))) (q (q (q (w 0xac03789e484eb 0x5c007825d0a82 0xa5c076863e801f 0x56c34289ed0092) (w 0x147c4198bbd1502 0x1f2c5538af3163a 0x313c7a487c70f92 0x18ac16784d3180a)) (q (w 0x2e9200bc07306e2 0x170c3b6902d20aa 0x454546881b098e 0x12606583a9075e) (w 0xdc402482c704ed 0x812024c99b13d6 0x259481081159872 0x27cc02488d917ae))) (q (q (w 0x26bc4f5899b002e 0x22e4498852d1bfa 0xcfc6b84049937e 0x4d412ec3cd040b) (w 0x26e44c289a3002e 0x15040a886c70b0a 0x16242be80490afa 0x152c00785850b1a)) (q (w 0x16342c4857d0092 0x124712800f0b0a 0x16142c685890afa 0x206a00bc00f0a5a) (w 0x39542f68049884a 0x18ac16784d300e6 0x6bc29f89f3135e 0x5c4fb85b9026b))))) (q (q (q (q (w 0x1e8213bc00f0af2 0x398c242848b0fc2 0x16f42e1862b059e 0x42dc09a89f30bca) (w 0x266c4f5800f0af2 0x26bc288801713ee 0x9ee00482770a7e 0x32e431e884110e1)) (q (w 0x83c0858dc511be 0xf3485b86bb13e6 0x3a4429f89af0bc6 0x9ec46c80090a06) (w 0x3c2bc89e304ee 0x42e45c801713ee 0x109465c87e71831 0x1794167844701d2))) (q (q (w 0x15e485b813513e6 0x1894039801713ee 0x26bc13b8009001e 0x27ca085c9310216) (w 0x1dac71b87cd189e 0x1cc5f0815b03f2 0x14fc07a836f135e 0x111c0d789f2826b)) (q (w 0x4d44f18931135e 0x3c2bc810b01ea 0x277a085c01713ee 0x11fa09ac5fb0c8e) (w 0x27cc3158c4f06c2 0x297c41987cd026a 0x22143b287690ed6 0x4d607e85e3135e)))) (q (q (q (w 0x2c2848a371595 0x1ba42fd816b2142 0x32d453282b107aa 0x278c09a85871172) (w 0x5c4fb810b137e 0x42e0048579001e 0x42a09ac00909d1 0x37f44df410b9232)) (q (w 0x99e085826682d7 0xd8418184371021 0x18ac2888f490bda 0x99c28989af09a6) (w 0x27dc007810b1132 0x17741074277802e 0x41440de833c84f7 0x2940cc823502ee))) (q (q (w 0x27a214ac14503b6 0xa3463984350ce2 0x2d414a8c751096 0x2cf40a288df04d2) (w 0x1092134c0090bf6 0x201c0f587e700ce 0x236413b85c31226 0x144c299887104d2)) (q (w 0x27ac1e6857901d2 0x226400b89f71336 0xb3c2c388b90216 0x134c007862b04ce) (w 0x11fa0f5c9f3135e 0x17b41b088151066 0x134c31585e31e92 0x3bb44b0426993e6)))))) (q (q (q (q (q (w 0x1f1c3e58aa71066 0xebc7504277859e 0x244c13b8c4f07ae 0x27ac2bc82690b86) (w 0xb3c2c1857b1336 0x27dc4f984d30c56 0x2d245f9826a84ef 0x2435d820f1696)) (q (w 0xf342bc85b9041f 0x161c45c89f70bc6 0x23640e4814504d2 0x15e44d781eb04ee) (w 0x226400b89f7001e 0x99c2c388b90216 0x278c08588990a9a 0x5c0bc89f68217))) (q (q (w 0x22d2085c9190216 0x15043dc858702e6 0xac00b89e50af2 0xf42ff41798216) (w 0x191c51586991bca 0x161c45a859304c6 0x5e438985410f72 0x5c007857913ca)) (q (w 0xf6004810b0056 0x15044e0817301c5 0x42c00b83cd0af2 0x674288806e82e7) (w 0xebc1d481e682f3 0x26220cec4cb03a2 0x5cc288817901c6 0xf408583cd0af2)))) (q (q (q (w 0x2f5419f86b8807b 0xf42a78677079a 0x3e00780170216 0x9ac78e80b5031d) (w 0x240e58b4b06a2 0x151c00786be802f 0x38e29e89be807b 0x42e007803d13b2)) (q (w 0x9fc38686410015 0x14b40c94173839e 0x2620c9c00902f3 0x18ac077834b116e) (w 0x27ac2a289af00e6 0x1e442c086091336 0x21543d488330fc6 0x42bc1d583a70e8a))) (q (q (w 0x27dc6f08aa70f8e 0x42644b289f30326 0x42c2bc85cb02e6 0x3c4ec85cd1132) (w 0x3c0434a4099807a 0x169476e87031f2a 0x240e785cb0b9a 0x140459084a081df)) (q (w 0x181a0e8c00b1922 0x5c103865717f6 0x1d1455d885503a2 0x2c0528de10f56) (w 0x21c42fd84e52142 0x3f41e690991f66 0x27cc2a289af06e2 0x172c0b980ef13ee))))) (q (q (q (q (w 0x15e404c88990b9a 0x3c01e89d90216 0x3c0bc89d8802f 0x259204cc009007a) (w 0x2644fb837102fa 0x42c07e801711b2 0x27a00bc03d1132 0x152400b4099811a)) (q (w 0x5e007803d13b2 0x38a04fc00919e5 0x27c4fb80e38b22 0x3c4ec85790b9a) (w 0x3e01e80171172 0x32200bc2bb01fd 0x249a01ec4bd087a 0x16144db409f8056))) (q (q (w 0x299c13e40c993ca 0x3fe1bc830e81df 0x42e2bc822701d5 0xac2a0806f0191) (w 0x1032037c6bf0216 0x6bc1c940298052 0x3c4be857914b6 0x32600486c700de)) (q (w 0x42e2c38dbd1171 0x27642bc80c9137e 0x326037800f12fa 0x140c74886170679) (w 0xe042b9819882e7 0x1c0ef9027013a 0xc5c45c411b8236 0x27dc2c289bf0b1a)))) (q (q (q (w 0x15e403789d90192 0xcf402b8cec82f3 0xf1417e81cd1922 0x3e418540578bba) (w 0x26a014c40d0052 0x18742138001015e 0x1f8c01489870896 0x1d943b48aa70ea6)) (q (w 0x10fc43890371bde 0x2a9c0144001825e 0x55c035876519ee 0x1d941008a708137) (w 0x418439e815506f2 0x26c2068cf700ca 0x443436090128137 0x33412f889f014a))) (q (q (w 0x428405f8aef0552 0xbbc04d81f10bf6 0x14b4097800103be 0x27cc45c89f71336) (w 0x10fc3a889d911b2 0x1e143e987bd137e 0x1d64233873f128e 0x266c4f585b90b86)) (q (w 0x27644f984d311b2 0x2b40b881aa8003 0x212c15486c10aee 0x119c20a84a318ce) (w 0x3a417790611972 0x554438806100ca 0x1db43bf8def02b2 0x27ac00085ed1036))))))) (q (q (q (q (q (q (w 0x26fc28188b91336 0x134c21f88d9025e 0x15e409f89d913e6 0x22644b2857d0b12) (w 0x163445c817900ae 0x3244fb8585137e 0x1bc007897d13b2 0x12d405184fa8003)) (q (w 0x85c34782930c62 0xbc41c8864b040e 0x9ac3ea825480cb 0x19ac37786a11646) (w 0x19243d780f7221a 0x282c63385d30bb2 0x1c3c29f806519ea 0x163445c800905e2))) (q (q (w 0x3244fb8585137e 0x25f4000857913b2 0x15a000c06f001e 0x1f4c0144065862e) (w 0x170c3b2873f154e 0x4bc8168c8d19ee 0x19446c896500e6 0x266c4f5862b09a6)) (q (w 0x26fc09f89f3137e 0x1624007897d0af2 0x16142c688b90afa 0x18c4f1402993ee) (w 0x25941a186af07da 0x33d417583910e1e 0x1cc08140658012 0x16144df853f135e)))) (q (q (q (w 0x13404a409b8af2 0x46c16480a5019a 0x135443881df05ea 0x174c2ec809b098a) (w 0x33e403285b918ce 0x14fc4d7800f12fa 0x22e444c80010052 0x27dc2c289bf0b1a)) (q (w 0x1bc2bc89d90192 0x65c4b240018012 0x1362048ec08053 0xa44fb80e31171) (w 0x196000800f12fa 0x31427e848d1f91 0xb8c1c88207017e 0x42843be8a0b078a))) (q (q (w 0x15142e690210bf6 0x244b2871103c6 0x17340328ddd0a7a 0x4007897d0af2) (w 0x135c4fd868280df 0x213a04ac07305a2 0x1da404dc7910fc6 0x135c04a865d02b6)) (q (w 0x256315807305a2 0x2d32052c34303b1 0x604337834318b2 0x13942848e03111a) (w 0x17346ee871110e2 0x42642fd80950012 0x26bc29e89bf01fa 0x27cc03780650a8a))))) (q (q (q (q (w 0x3c4be88990af2 0x1f7484c406f8002 0x3c4be80010e46 0xd0c46140ad80de) (w 0x441c68c40af8012 0x2014546821d057e 0x1fac026844f0842 0x1da455387e301fe)) (q (w 0x2bc46c88850eca 0x41e427b84c510e2 0x1cc4cd89eb0af2 0x163c2c0889901fa) (w 0x1c8c032853d137e 0x2b4312802913ee 0x25f40378545135e 0x278c2e68001001e))) (q (q (w 0x403780d70002 0xfba000c0010a8e 0x1aec1718169077e 0xe5451e8a5b12a6) (w 0x244be81dd13ee 0x26fc52d8392809b 0x27dc007897d00cb 0x42c4fb406f8012)) (q (w 0x1bc2bc800f12fa 0x161c0b5406f93b2 0x14b424183951172 0x1bc4be81510af2) (w 0x2764007800113ee 0x3c2c2816a801f 0x40a8852d13b2 0x3c2a48000801f)))) (q (q (q (w 0x192000c00103ca 0x3e00486c7079a 0x3c032cc7119f5 0x22644b280f50002) (w 0x435c4d7400f9172 0xdec00089bf0a7e 0x15a46af406f93e6 0x9e4011818b012e)) (q (w 0x2b8c3bd84d109b2 0x3974401842b186e 0x3c4fb837b00de 0x27cc4cd89eb0002) (w 0x226445c80f513b2 0x3f40008064801f 0x22640078d7f137e 0x427c1ab402392ca))) (q (q (w 0x5ca032c4d31702 0x1da037c5dd05fa 0x217c1d98329053e 0x5640b08b930ede) (w 0x1db43bf8a191c3e 0x206c40880ed0f6e 0x4bc2698b811676 0x1dc29f89ae80ef)) (q (w 0x27ac000806f11b2 0x22640c389f31336 0x34b4049805480df 0x10bc62e8e39038a) (w 0x73417e83c50bba 0x3f417e8451181a 0x3f403289af19f6 0x27cc000806f137e)))))) (q (q (q (q (q (w 0x27dc00790211132 0x3e4b289d90046 0x278a011c3610365 0x259400786af0d16) (w 0x16a42ce800a801f 0x40dc26a8bf680cb 0x288a037c9af10e2 0x4cc09487cf0eda)) (q (w 0x2d9c59d881b0756 0x302203bc4d31702 0x2edc13787650036 0x26fa00dc0f506de) (w 0x1dc4d7801b0a7e 0x27ac000836f01ea 0x6e4f988991336 0x1ac3998f0b1e3d))) (q (q (w 0x2f40ad8fa30252 0x1db43e784d31676 0x37ba03bcb811036 0x1db44388f73064e) (w 0x27cc4d78b811036 0x66c84c409392fa 0xb1401c40978b56 0xe66ca8d4b0d5e)) (q (w 0xe446c80970125 0x1edc3b680f901da 0x26fc5c0881b0f9e 0x27cc4d7807701fa) (w 0x27ac4cd89d912fa 0xdc486b40398002 0x44d7803913ee 0xe64ec897d13e6)))) (q (q (q (w 0x206c84f813303fd 0x3dcc26c8fb11676 0x18ec135409381fa 0x9b45a584c50a52) (w 0x6484f8c910bde 0x6600481cb0bba 0x302c40081330445 0x17bc26585c51b1a)) (q (w 0x25e07e8e510bd6 0x3c7c83e81330425 0x25c40d87cf0eda 0x217c5698c0a812f) (w 0x9bc1d383ab06da 0x14b40d18019012e 0x24c43880fd1336 0x33ec00089eb13e6))) (q (q (w 0x26fc07e80931216 0x6c45c80391262 0x27cc44c89eb0002 0x664ec800f12fa) (w 0x39442f783b90339 0x6600c89648037 0x17741328add13ed 0xdbc00081bb11b2)) (q (w 0x226445c80f512fa 0x40ac0d740398012 0x5d40c640939dfe 0x4bc3d587790316) (w 0xe44df860b1b6e 0x3d44be836f0002 0x1dda01cc8991172 0x99204bc76101aa))))) (q (q (q (q (w 0x206c4fb85eb0b72 0x43b2876d122e 0x14b404b40ad8012 0x396a04bc99b0002) (w 0x2be2f5858b1032 0x1f3c05e8ba507a5 0x49c39b80af1036 0x56c021806b012e)) (q (w 0x27ac00080ad02aa 0x25f407a836f1336 0x39a42dc890880d7 0xdbc76c80010bd6) (w 0x1ac4df8ea313ee 0x3c4be88b90072 0x26bc00c89d91132 0x1ae2d581ae8073))) (q (q (w 0x1d9446c8bd702c5 0x25e1b8872f02fa 0x206c2f583470bdd 0x1dac3b68a190f9a) (w 0x9b466d40af8eca 0x1ec042800b1922 0xbcc5eb81cb01a6 0xeb42de80ca80f7)) (q (w 0x16e4262807b11b2 0x17ac2f790d310e2 0x266c4f580011c8a 0x3a4593806b13ee) (w 0x1ac4fb8371012e 0x1ee4ec897d0002 0x193455484f11419 0x3bfc35d859f1096)))) (q (q (q (w 0x3a8c03789f70e02 0x403d89bf01fa 0x244d789d912fa 0x251c0d3803480f7) (w 0x434c40c85db0196 0x259201ac0af0bd6 0x3c00c803900f6 0x3f2c4df40399132)) (q (w 0x25f4000893500f7 0x4d44fb408581ea 0x25f429f89bf1d46 0x6401c80851172) (w 0x3e00789d91132 0x24c400cc359135d 0x226400088b901ea 0xe64f9800f13b2))) (q (q (w 0x1cc00c8ccd1329 0x16ac4d7862b09a6 0x3c4ec88990002 0x107c3cd87d0812f) (w 0x1e5450c8af31d5a 0x204440983690606 0x265459480f91036 0x1cc4f580191702)) (q (w 0x27dc4d7862b09a6 0x27cc0078001012e 0x22644ec80390a22 0x1d9413e40399262) (w 0x25e07e8bb71db2 0x2f63b2881104f9 0x27dc638809711b1 0x266c4f5800114a6))))))))) (q (q (q (q (q (q (q (q (w 0x25e4df89d913e6 0x299205fc3950279 0x1d240588e2104a6 0xfac6c282dd0a5e) (w 0x17741e281df0686 0x281405e40c58012 0xd842b080c511b2 0x22e405f89f708be)) (q (w 0x3f41268871012e 0x44be8039137e 0x276444c899b13d6 0x12204bc9f3001e) (w 0x640398b810c56 0x1efa00cc2cf135e 0xad417b404986de 0x23840e280cf0146))) (q (q (w 0x337405b84e10986 0x240e5884b18ea 0x4940308b89167a 0xf34607907d02b6) (w 0x3f412688710032 0x44f980491172 0x26fc75189f7001e 0x276404b88990072)) (q (w 0x1db43a282888033 0x236400d881b0f9e 0xe44df80fd0032 0x27ac00089f3012e) (w 0x3c4ec88991336 0x1cc056815a8033 0x276400c800f135e 0x22e4498889901ea)))) (q (q (q (w 0xe60008adc8037 0x1c3c1c8834307e9 0xbd40ef85b919ea 0x44d7806f1406) (w 0x6400789d91132 0x25f449880090036 0x2bc03589f68093 0x44d7807302b6)) (q (w 0x226402489311336 0x6c00c800f13b2 0x2467c897c8093 0x16ac1ca848280df) (w 0x87c1d98a16812f 0x387c40d816100d2 0x32343b2876d1432 0x1cc07680f9025e))) (q (q (w 0x236404b89f712ca 0x27ac00089af00de 0x2764498897d1336 0xb8466d812a80d3) (w 0x2f5c2ee826d1696 0x437409288710396 0x27dc0578371191a 0x26bc4cd800100d6)) (q (w 0x331475d40978012 0x4b43e78733015b 0xdc401a8c8d1036 0x236403589f7015e) (w 0x27ac00089af012e 0x3b4034853f1336 0x6c02480e901f2 0x6400789d91132))))) (q (q (q (q (w 0x3f460788848037 0xd40118298806b 0x294c4fb897d0002 0x26fc007889913b2) (w 0x212011c0190036 0x401a8023079a 0x226400d89bf001e 0x22e403780188047)) (q (w 0xa444b240498046 0x402488d91716 0x12644c801b137e 0x27dc00081350069) (w 0x8c45c80491d46 0x226400c801b137e 0x8da007c00f13b2 0x24471869718ce))) (q (q (w 0x226407a80388033 0x3c01489f706f6 0x14f4007401b9172 0x1b9c1e28cfa8047) (w 0x1c444b28add06c2 0x8c4df80fd0b9a 0xa44fb88990002 0x3c4be801b03c6)) (q (w 0x4bc517401b8012 0x236444c80fd12ca 0x26bc0078001014a 0x25f400d8023137e) (w 0xa604585e88037 0x9aa01ac0091415 0x241e040398012 0x1a600485708093)))) (q (q (q (w 0x1132035c0091691 0x24591406f8012 0x25e0048462810b 0x2ba2052c0091881) (w 0x2455b40af8012 0x2fe0048400816f 0x148a062c00919e9 0x246aa40c98012)) (q (w 0x3360048cdc8197 0x3382067c0090ad9 0x2433040d38012 0x35e004868681ab) (w 0x1b12071c0090a09 0x246bb40ed8012 0x3e6004863681ef 0x3c7207fc00911bd))) (q (q (w 0x2485941038012 0x46e00482a68217 0xe32093c0091e25 0x240e1412b8012) (w 0x4d6004856e825b 0x30a09fc0091531 0x240b240c38012 0x58e00487e882af)) (q (w 0x33e20b2c0090725 0x241f941698012 0x5c600481e882d7 0x11120b9c00908d5) (w 0x2438c41758012 0x5f6004877082f3 0x12a0c0c0090e8d 0x24174404b8012)))))) (q (q (q (q (q (w 0x6160048184830f 0x80a0bdc00902f5 0x151400740098012 0x63652989be8317) (w 0x6200dc18b0035 0x14f403d418b85d6 0x226407a800f0002 0x3a03dc01b1172)) (q (w 0x26fa007c07b0326 0x3c4fb802315c2 0x3e44c801b0002 0x14b400781511bf9) (w 0x22e4011c18d0037 0x8c4fb407b93ee 0x17bc76c89be8047 0x544000852d1bfa))) (q (q (w 0x26bc26988b9001e 0x3a07ac9d913e6 0x3d607a818d8a9a 0x3d607a8549001d) (w 0x4520c0c5110301 0x60407a89bf11e2 0x8c4be80f520d6 0x1eba011c8b92132)) (q (w 0x26fc07083a5002e 0x1c04049866311ba 0x8c45c909901ea 0x6f44ce401780f6) (w 0x1f1c0564023a0a2 0x2e7203dc371164a 0x2bd2049c13b0272 0x181a056c439045a)))) (q (q (q (w 0x8ac12280391d06 0x21477c803881eb 0x17ec07a86130cde 0x184c337803881eb) (w 0x126c3038245040e 0x20342fd8f9101ea 0x39c4388e451022 0x1fbc044808d0a16)) (q (w 0x40568e5f02de 0x7740a88a732132 0x1b1c2a189bf12fa 0x3c00b89af009a) (w 0x2141aa40e793b2 0x18447b2866f21fe 0x16c29c85fb041a 0x1b1c073815d02be))) (q (q (w 0x25f40ee8543009a 0x13684c8017001e 0xe40f98b2d0021 0x17745a580bb00d6) (w 0x4621c8c5d04f6 0x407a056c0ad1cbd 0x400b800f03b6 0x3c0e488d9049e)) (q (w 0x12dc0f940bb802e 0x3fc29482e5018e 0x31e5a5803904da 0x127c71c85ad1ffd) (w 0x21c404680c681cf 0xe407383a51ee6 0x9ec2ee8b4b00d6 0x426400b800f0002))))) (q (q (q (q (w 0x31e1e689f313b2 0x21c42fd90a10e69 0xeb46ca8f730576 0x17bc40d87cf12ca) (w 0x426405680c711b2 0x13405d800f002e 0x26bc4ec89f309a6 0x2c0c4b240e78002)) (q (w 0x1f3c073808d10e2 0x31c46c85ef1036 0x426400b8001015a 0x13405d800f09a6) (w 0x2b64d789d913e6 0x405688f313ed 0x1344d789f309a6 0x1e427c40ad93b2))) (q (q (w 0xaec4fb80d121aa 0x76c04e8d951bd6 0x3dcc40d88710f9e 0x259472f83ad0bde) (w 0x51c02d88d90fde 0x13405681450282 0x3c00089f309a6 0x1364ec89af002e)) (q (w 0x16e84c868b12f9 0x207203cc37110d9 0x1124225862f0086 0x20343d887df0652) (w 0x181c20e8219080a 0xa3c14384c51df6 0x3cc837852918ba 0x9b40d483a5011a)))) (q (q (q (w 0x3a403c88710132 0x5d401c89f71742 0x17745a586730fea 0x266c00081c90cc6) (w 0x16c33b8609002e 0x1344b289af13b2 0x3c2a189bf2132 0x2aa408d87ae8087)) (q (w 0x198c46e870101c2 0x3943e38dea80f3 0x23641d6807913ee 0x5c2a189bf0086) (w 0x1344b289d900b6 0x27da021d099001e 0x23641d6807915f2 0x259402d8043028a))) (q (q (w 0x5c0078001009a 0x1f645464043a132 0x4202026ca1902c2 0x2dfc41c8f4f1722) (w 0x16e16887930f2a 0x58410f80f11c85 0x213a03cca5f1432 0x134c3ef882f126e)) (q (w 0x7ec0fe80790c56 0xb4402d823f0482 0x614438805500e2 0x27dc0e289650bf6) (w 0x31c42ee81b9078a 0x27ac4cd8001028a 0x27cc31589d92132 0x26fc00b897d03ba))))))) (q (q (q (q (q (q (w 0x26bc021800f0a86 0x16e12b909880ab 0x52416084410039 0x20642de8a8d08ce) (w 0x1e443f18a67138e 0x18ac26987b30f6a 0xc0c4ff823a803b 0xca404986cf0fa2)) (q (w 0x404078821f003a 0x387c0b087d9176e 0x7631584d31432 0x400e84d31535) (w 0x27644d789eb1336 0x764fb8043137e 0x108c4e385bd0099 0x8f43c98b7f14ce))) (q (q (w 0x87c03386cf0606 0x146408080f11db6 0x297c50c8e1f10be 0xec41d98a9b0c56) (w 0x27ac4cd8001003a 0x26bc4ec84d30086 0x259402d89f7137e 0x27cc2a1805511b2)) (q (w 0x6fa00ec00f12fa 0x144008816f032a 0x19b421a861904a6 0x1774107827b03e6) (w 0x42642fd83cd046a 0x3c0a280170392 0x205432e809a8023 0x134c0388e451ac6)))) (q (q (q (w 0x42ba026c2cf0c56 0x10741d2844f1c1a 0x142c0bb810f0382 0x5bc01185dd00c2) (w 0xf3431584d3046a 0x3c0a280170392 0x444fb8ba101d2 0x27cc2fd804d10e2)) (q (w 0x46000909913b2 0x14c41ad847b18cd 0xea41d7837106da 0x1f3c1eb8c4f074a) (w 0x358c5e9881b0cba 0x400888d90bde 0xf3431584d32132 0x744f982cf13b2))) (q (q (w 0x5a008c043135e 0x426200ec01102d2 0x3c2a180110da6 0x17740318bfe809b) (w 0x72484c82350046 0x21c40078145002e 0xdc45d090dd01d2 0x744be804d13ee)) (q (w 0x10c4ec89af0002 0x32c33c40178022 0x444be9099003b 0x39440881e08047) (w 0x266c36989f700f6 0x6c4df89af13d6 0x10c4ec90990002 0x8c00b88d90022))))) (q (q (q (q (w 0x3e0c6800f0a92 0xce44b7807712ad 0x1ae4008c9b9130a 0x2ba00bc6ff137a) (w 0xdc44b78af703be 0x245c39788af06c2 0x2e045fb8811211a 0x5c4e0801109a6)) (q (w 0x3c0008d9b137a 0x5e02289628023 0x4600785410022 0x145a00dc10302ad) (w 0xd8464140238056 0xe9458483d30cba 0x1f3c4198fcf0bb2 0x3ac40d8815020a))) (q (q (w 0x1bfc011896f1702 0x134c01589b70c3a 0x23cc4b74023937a 0x270426980fd022e) (w 0x3a0407e89bd0046 0x3c2a080010022 0x4404f800e8023 0x26a435781b48023)) (q (w 0x46008800f0056 0x44011c5470d7d 0x20b44db4011801e 0x249c01580732122) (w 0x2b9a021c5410056 0x206c32e87cf1546 0xbfa022c5ef1ac6 0xf146cf86fb1c72)))) (q (q (q (w 0x1abc4aa404d8bba 0x2da02ac02b1352 0x16e52c8c850d86 0x4008804300a9) (w 0x153c0074011801e 0x152c00740118022 0x3a8c45040118022 0x142c05f4043a1e6)) (q (w 0x181c55d8e9680ab 0x4ac50882070f56 0x7b432388c706c2 0x25bc07e894f18d6) (w 0x1c1c08b888312fe 0x8cc12c40678a82 0xd84244407184a2 0x3f413a864b040e))) (q (q (w 0x90c463812b00ef 0x45c441894f12de 0x19e383854100ce 0x14b403381170bed) (w 0x19e008800f0002 0x7b203cc541001d 0x947e6407b81f2 0xbac32586990d82)) (q (w 0x1c1c0958dc30e3e 0x279412188d2804b 0x56a046c95d136e 0x1abc4ab8f21179a) (w 0x1ec012808d226e 0x19dc1a680730056 0x440338079013e 0x8140078023001e)))))) (q (q (q (q (q (w 0x96008800f00ce 0x19e4ab851512cd 0x1dc820812b0f81 0x1de4ae89b7116a) (w 0x100c34f80590ce9 0x4ac2ee8c610026 0x40fc1cf40599dfe 0x624124860680f3)) (q (w 0x32647cd848f092a 0x56c030805900f2 0x1dc4168bb70eca 0x4d4335806b0be2) (w 0xac11381ed0c8e 0x15042f18707079a 0x10c03340599ae2 0x15042f1802b00b2))) (q (q (w 0x3c008802504ba 0x27c00780230002 0x153c007854b001e 0x3e4e48001801e) (w 0x4637d866f0109 0x2362011c04902ad 0x962dc85c101a6 0xd2021c0831fad)) (q (w 0x21ac43c404985c6 0x6841ed801080b3 0x1c446ee84fd0926 0xb8c32d40118b32) (w 0x21a2030c2590c02 0x3c015800118a6 0x3e270800a8003 0x3daa033c6ad10d1)))) (q (q (q (w 0x20419e406b8056 0x1d3c51540778116 0x42c334826080f3 0xe203dcd3d0f8a) (w 0xc1f34083816a 0x3702000c001010b 0xcf2046c711078a 0xc4ac40939d22)) (q (w 0x26e00189c28133 0x272a04ec5a704c1 0x13ac00740038006 0xcf403e80b2801f) (w 0x3c05b809f98fa 0x3e007809e815b 0x138c2e7817d1b55 0x340a04fc70d0286))) (q (q (w 0xd02057c5430aae 0x11e401c80b38002 0x1e7c61c87550bea 0xcf205bc0010bf6) (w 0x3824030871b17fa 0x35bc30b85f5092e 0x419583890bf6 0x43436b8d8e80c3)) (q (w 0xe205dc00105f6 0x229404940bf85ae 0x272063c5030832 0x32e29080f71f9e) (w 0x346042854113ed 0x34e04285412131 0x2ec01c817f1339 0x35bc30b886f17f2))))) (q (q (q (q (w 0x140c04280d30bf6 0x42a0838901a2 0x34e29e89d88177 0x38629680851bf9) (w 0x396000800901a1 0x39e00083450bf9 0x346c5c78e3b1a31 0x18ac16780730442)) (q (w 0x278c4b280f189a6 0x3ce49889af0a06 0x7e421c89b51a2d 0x3d600083230e82) (w 0xdcc255821b0afd 0x2fac53c8bf706ca 0x1cc68d82cf19de 0x24e207bc62b09a6))) (q (q (w 0x25c07cc28304f6 0x3dc07480f506c2 0x25941a28d1b0b72 0x134c07388b901e6) (w 0x3944f982cf0c56 0x27ac06880af0bc6 0x26bc039897d1336 0x38405d80851262)) (q (w 0x150404280d30002 0x38600080088177 0x2140708a5b02c9 0x2ee05d83cd01a2) (w 0x1ac43440d19a06 0x19a035c0d10176 0x12fc04e40e18176 0x394c6d2807b026a)))) (q (q (q (w 0x403203dc6ff0c8e 0x2ec434802b015e 0xe1c67e40af81a2 0x36455e40e58002) (w 0x28fa079c00101cf 0x3f3c808809d0ca6 0x1b7c1d289071bb2 0x32c4b6409d8dfe)) (q (w 0x15544d686ff013a 0x4079807b026e 0x2742aa89a8813b 0x34204ec02b166a) (w 0x36435c40cb81c2 0xf1c07640e18002 0x234c2dc8dd91b12 0x4dc0708131205a))) (q (q (w 0x1bfc35d84d312ba 0x27406589d113c2 0x1ac2a980af00f6 0x2ec068802b10d2) (w 0x1264300406b8002 0x35bc123860280f7 0x41c4806b0d8e 0x1aac3588dfc813b)) (q (w 0x1aac05b9020815f 0x408205bc6ab13e6 0x40fc8ab40bb8d56 0x11e41f0865b018e) (w 0x2742fa8497021a 0x1b1c2fd8d6f2142 0x2ec000838900d6 0x19dc36383cd0e4a)))))))) (q (q (q (q (w 0x408204ec0b700d6 0x19dc04e897d00c2 0x1aac03586c7016e 0x1ac435589cd0a7a) (w 0x1f9c65f853a80c3 0x34647528c4d024a 0x8443884d5059a 0x189468688d90bba)) (q (w 0x1844d780730442 0x14f44ec89310a06 0x8600086ab015e 0x198c03186c121d5) (w 0x278c031c1151de6 0x8635580610042 0x278a011cc910045 0x844be86af003a))) (q (q (w 0x1ba00ec6ab1172 0x278c07a836101f2 0x346c1a285b901e2 0x1cc0a883cd059e) (w 0x18ac057811d0a06 0x744f984d300c2 0x14f44ec8931135e 0x8600086ab1172)) (q (w 0x101440d8ed50a1d 0x4bc0ac8cf70eda 0x1a74742409d8002 0x854824832100ca) (w 0x23641e280570bba 0x59c35789e3013a 0x18ac269802112fa 0x14f44ec801d13e6)))) (q (q (q (w 0x26bc03988b9023a 0x2bc03086ab1262 0x178446c401d8002 0x1db40ac887b024a) (w 0x2e04714881b083a 0x278c03189f30c56 0x1cc035858d0d5e 0x2bc0308931135e)) (q (w 0x34c35589cd003a 0x7635886ab139a 0x744b286a90132 0x744348541003b) (w 0x15e70486008043 0x101434b84c51329 0x4325892b05da 0xac629802080c3))) (q (q (w 0xcc4370401d803a 0x131453740218002 0x41c020888b0c36 0x5e4128833d0a4a) (w 0xe1c074803b05b6 0x126424e8405012e 0x743238de50b2e 0x14ea01dc0010712)) (q (w 0xd84561869f1046 0x5d417c831b063e 0x1fc0a3825900ba 0x15341c483071cee) (w 0x106000801d02c6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,131949516423254),(4,139104395911220),(5,14631420108),(7,594277112730535368378725580945),(8,2676403882119750310599045544942631266307702928),(9,139103388934184),(10,16107864185),(11,16712073328),(12,5192910949640026845739185543184504),(13,549697367156626533359262138488),(14,213),(15,1736825),(16,136351857311768),(17,41210571096636956640762683940955783288),(18,614091104387330741328333758551),(19,1032479775828377674836450181164),(20,9298239987571034726440),(21,2040039),(22,7674638256168252850309),(23,7379382258549992243241),(24,12953264180),(26,12953575596),(27,7416298264146329247796),(28,12483674284),(29,9335137969968809050136),(30,569512871704780454913102643334),(31,8338811121961370976389),(32,596752085487448522913045291048),(33,9150274191577006022776),(34,5192923290350697794729947817320496),(35,337599989369253964814856638595687641137284),(36,106115691323432),(37,1085494517278605352),(38,633897844149762232438723174550),(41,614075084644440797446239076404),(42,118211661054084),(43,9298240001318688628900),(44,633898145717066786103086055556),(45,77379185424586055135502481),(47,72542670448838854461759540),(48,5192893597925154904364779018199048),(51,16711860327),(52,16845750444),(55,103915527053364),(56,8486331033006531444776),(58,391859900516638745),(59,110510717607976),(60,1153060609002799268),(61,1062952878501822516),(63,84121834545192),(64,110510113611816),(65,837764099362398351),(66,121),(68,84121834528808),(69,110510113595432),(70,130856984780959),(71,110510650499112),(72,5111763977042887692607546422886441),(73,69823657405502941157277828),(74,571996606627946859524589256721),(75,139100905914420),(76,8120877110),(77,123153423269974),(79,16175128801),(80,1032552009625782555438439956524),(82,1153054010657718444),(84,58492522495128632829198984850239201311),(85,9445858997602965242055),(86,4868318107489173044152266401136785),(89,124259512541371),(93,16644882487),(94,8437762201608086663284411481710617),(95,869296994543566888),(96,702645110458204181),(97,596749968981847515467665702964),(98,132506050896044),(100,77380144785882826981744692),(102,981902929958609095),(103,8892127868083760144436),(106,783720903834050612),(107,6789185535630768283700),(108,136901613223976),(110,4103772719502171329529722789099473278616281117),(111,792724804889280552),(112,17181909032),(113,139103321710644),(114,140754468872379),(115,139104931446824),(117,1139547611030323415),(118,9335174019662925479988),(119,71285530628461625143952281192840290329),(129,12819202207),(132,67101286662874168533590068),(133,140754468716764),(135,968389381894430873),(136,86321931657268),(137,9335137998564366975140),(140,1130498624762978356),(143,131949449314359),(145,77682819030195499271618612),(147,67103426737417438858125462),(149,1153054010187808927),(150,67101249760377172659413044),(158,76473413536705204144578748),(159,968384434159108228),(167,176478126571600),(169,49183545378065376905500901325257498645),(171,4503165401215313196312055503683704),(179,106115556941876),(180,1085485720649588893),(181,77379554359468630515884072),(184,72845197092197683296600116),(185,8892299027961760579743),(189,8080390062947131596852),(193,116010960257179),(195,594278322173016961999220916356),(197,5192910949640026845739185543159928),(199,67102393467518591308046478),(200,141303955112000),(203,139103321989175),(210,20771479608895619210494630798643372052),(214,794789545334485120562950823961),(216,1265580220942393389),(217,1139543210366345404),(233,11806425149669825126431),(235,72844901921765708371566737),(242,2039961),(246,9335174030109628235964),(247,9335174030108284944436),(250,828753601908244520),(251,7564070381167729320071),(260,6936804518167793008680),(261,1139537713747796008),(264,11611185204),(265,122414069795498687861932036),(266,11074052148),(274,623994323872359171437967605800),(276,96218475716648),(277,127005338427432),(279,846779546632224820),(280,9224241334397867106356),(284,10921215611965601529864),(293,6936777502618954014772),(294,34155733486817281222803473),(296,828759099600830504),(297,95668719894569),(300,828759099466383400),(301,18610672720312785016853357644136726537),(310,549693740342265190276438007928),(312,337599989369253964814856778207276089622660),(325,1067454278367510568),(336,137454054547615),(337,479164098140114835557433659434000065962004),(348,69288544843961804434336991581724803076),(364,97318524297256),(367,1085473625686343855),(376,132504104607784),(380,12550823988),(381,12013690932),(383,1080995317645164718),(386,8053940326),(387,72846303982416546102673448),(393,98417364869172),(394,76473745654658074508828724),(397,846777896962129972),(398,846777896961998900),(399,828760198978109492),(400,846774597487591476),(401,846777896022474804),(405,106115287646248),(406,72542485981398117366243380),(414,9798992004),(418,1116998273120534569),(423,37782510914143668339417108),(425,1585320401457307733),(446,37782068057164716215312404),(450,103916399468596),(451,139100906020916),(452,11073388584),(453,3791296842547661545400867877335815178665639940),(455,139101174472756),(459,103915459944500),(460,139100905906228),(461,139100905775156),(462,15436791862),(464,4612122911576070422557),(474,302206469128548619865072564063342731255860),(476,1585320401255964703),(494,563012082338471996),(497,136905372475444),(499,1753209),(509,67),(511,64080447983982726102556724),(523,138002468020357),(525,954875284611965060),(533,4612068857383009550348),(537,72544072527512889412976680),(541,828757449729155124),(542,1035942826683719814),(554,8191322758109136986262),(555,846777894210412596),(557,9445872477611964604468),(564,139103321694260),(567,4612100385331260760081),(569,77380107928421827247038610),(570,16711688244),(571,2535581006945266016906080780754964),(574,6896281736338511092680586571612185),(576,1117009269242994713),(577,9335137989766125912128),(588,1022420481855488052),(590,1022418281489924148),(591,64987289931640292439728278),(601,968361341596360756),(614,1585320400853246025),(621,801735851965055028),(622,2271892346101135253292025345753104),(643,138555176222816),(646,9445813956658553520318),(685,828760198508224564),(686,131956026753228),(691,614089594041951697600054026360),(693,140754200043572),(716,1080987620459790493),(728,8523364146485623144488),(729,5111721884058794651221616871342228),(735,8523364151436311257238),(738,262472003637517751443241058334),(739,9150242665829321605160),(741,1013430327111311517),(751,8892330547110898663476),(762,124257967702056),(775,619039843300095640392799936662),(794,7268431542938203488264),(796,3579091739246523285552),(800,77380144799411770892738717),(813,1135039063399170220),(818,7674638256168252833927),(826,126456656355462),(831,2535581006945450569919611258986521),(859,846777895552704564),(868,136904230830135),(880,16644243480),(882,8486331026406911295528),(888,1139511871331786804),(900,5192910948732926490505913306120244),(901,124258303909940),(910,828752501658509364),(915,1017926228882333748),(918,132506319167540),(920,1080950232232017972),(924,77380144655277887897870399),(928,6936804515419081547828),(938,1085494518957334568),(947,77378373754327766762922036),(949,3514649),(950,3547417),(954,3416349),(968,3481897),(972,2629913),(975,132506654711860),(987,3547447),(988,116556286443604),(999,3547457),(1010,1441220604597764125),(1020,2398346971949840908308),(1021,2398355979149095649300),(1031,1135023660840230966),(1035,2287643984011888607252),(1049,3481969),(1072,1153054009718055057),(1075,900799093062967305),(1076,16711860310),(1077,1153054009516753060),(1081,842263300809064500),(1085,1261038134314082312),(1086,882806693041438772),(1087,67798335410198960808242130852264820780),(1090,84633957858870501090467860),(1098,39881343100854459209902005637700886580),(1103,138554573168781),(1105,8322211925),(1113,477897147109524877472645136524),(1138,102767402377213166832230452),(1146,1711436583582441549),(1147,7416460413525399052328),(1152,1753174),(1154,563012082002829357),(1157,9150490359409638965264),(1159,1878125300434313308),(1165,126456722620471),(1171,15436283928),(1173,132504305901620),(1175,14362288182),(1182,7140101458947501073167453675315225),(1188,127008023060519),(1192,9150670494044522881063),(1223,3394583752915957219336),(1252,16644751480),(1272,2793753),(1280,2892057),(1287,139104932667446),(1290,3383607),(1291,2287643984011888607240),(1292,3416445),(1293,846774597486805013),(1295,122113314174702019548758057),(1298,131401304367238),(1306,2398355982998929981462),(1308,981897982155620454),(1309,1753143),(1314,1067469668241768532),(1316,9150310206077084893214),(1317,954848889419833398),(1327,3416405),(1328,13023838211936606199833),(1330,127008023060646),(1331,3514721),(1348,61151627840759840220177423281523654704),(1350,262470492037476332793191841836),(1358,1013416029701980302),(1368,110511187230806),(1377,1017930077441392789),(1405,31434469665959508711882760),(1408,62870046294216368882516103),(1429,20771337609743357579739415999789916185),(1431,1261038134985170951),(1432,14021056844145768497237),(1437,3579082725447514112020),(1438,1139531116677685405),(1441,139103389196452),(1457,1878069770600488980),(1460,3579091739246523301948),(1472,1585329197751697481),(1485,8338666980381257539604),(1489,208923115102300),(1514,141303955292272),(1521,124257968619629),(1543,154487558414356),(1545,130856582103199),(1553,5030552625516973389041000359534712),(1557,71939277553794800009076881),(1559,954848893111279751),(1564,132506655056079),(1567,1134992872366907446),(1575,1441214007528095785),(1587,1117015317564457080),(1589,3394583745769534332948),(1592,139102650900639),(1594,9150589481488032718968),(1606,1261048030589820950),(1607,1585335794821406800),(1608,9150553421901131186296),(1614,1396146124343336982),(1617,1711436584052072507),(1621,1135029716073283614),(1630,175934544551998),(1634,1441220604597854239),(1652,32038858770779428822024222),(1653,130857119236286),(1665,2031830),(1670,2398324448454548594696),(1671,1004420928631373854),(1678,1585335794821480533),(1697,1080990367828746281),(1701,11437274089914821238809),(1712,202866405638224),(1713,34156213156237184021954608),(1719,15839584420),(1720,16712081592),(1726,139104932995256),(1731,10478448742390829391892),(1733,14020966716625669070893),(1734,1531276106215890964),(1738,1441187618577842207),(1739,12544222866020157857817),(1742,1153054010657718447),(1743,9445732861074572828822),(1756,31435650392701960651415560),(1764,139101979771037),(1769,132506655056073),(1773,1441187619047546897),(1774,8302034753246813757597),(1802,1878069770600489028),(1808,131957436235919),(1811,1265580220472336404),(1817,9482747966750479745108),(1818,4612122914322164924436),(1822,8338666993577611722837),(1823,16711950520),(1826,1585320401322975249),(1832,1585329197751640141),(1840,16912449560),(1852,77380107892385333780930710),(1864,8523395679382683246727),(1866,93695551328666361425813529),(1871,954875284611965077),(1874,257513593465923043311625748505),(1887,435607954788799593032101026912852355833881),(1893,123622995615123215393153049),(1925,14905446628856175190060),(1942,1126026915335233695),(1944,2398355975300804952081),(1957,1017926229218082952),(1963,15089819494548301324294),(1968,9150287705672744869909),(1977,4169401060404111065105),(1980,2031703),(1991,1126021966526398639),(1992,76171182090807096301387908),(1995,132504910110884),(1997,8265145769249046364316),(2002,619042563678369192688057835670),(2008,1585329197751697425),(2028,1261055727171215367),(2035,10330424401798923231249),(2047,41210530509533317509903960959219826808),(2064,136354877866039),(2079,105565935476894),(2083,1261089810957910024),(2123,16644735060),(2124,16644882552),(2127,1589821251701121029),(2128,127008761372879),(2134,139102583947318),(2146,1711436583985127484),(2148,62871558931741709610090631),(2153,1585335794821341257),(2172,29319587400947447055491097),(2175,116561655931021),(2216,9298244448833222549543),(2224,1153053461439013079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2598598 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x17619e80890dc9 0x1c742a683070082 0x1b840008389003a 0x2404010803b1cc2) (w 0x25c11780388077 0x9640fa845b0452 0x25a020c00100fe 0x22410481f50456)) (q (w 0x1c74020833d00ba 0x89481040418002 0x176000801d002a 0x35bc56181230081) (w 0x259402e90990bf6 0xe2400e854d002a 0x4480803b0042 0x24481040218dc2))) (q (q (w 0x7400f800912ca 0x41e680210bc6 0x1066e990208077 0xee01d83e71399) (w 0x1760428ab11131 0x12ec01f85b31ffd 0x1bd4087833d02da 0x1a7435086a300a6)) (q (w 0x84426d839701ae 0x12cc0e48e791b3e 0x273400e85dd028a 0x365201fc0010222) (w 0x22e401f88d9029e 0x398439285850742 0x26fc44c83cd0bc6 0x27cc4d784d3003a)))) (q (q (q (w 0x16fc021803c807f 0x29c3518871021e 0xe9408183211bb6 0xcf4005849f042a) (w 0x12cc0e480531b92 0x514088839b167a 0x37201ec001139a 0xf445c85871ac2)) (q (w 0x27ac6ca88d90bba 0x26fc31582cf139a 0x1b1c4d784d3003a 0xe6c45c403d8d76) (w 0x42f78a890b0e 0x1f2c3e6883314ce 0x134c01f86bb007a 0xb3c02e89af0c56))) (q (q (w 0x26fc4b2889913e6 0x74010803b010a 0x2264018897c8043 0x860008021010a) (w 0x964140828b00f5 0x4312018c0010712 0x3de4010403b9432 0x1adc22b833c8043)) (q (w 0x2fa01ec00102ce 0x20417c82590062 0xe240b3805f0636 0x44a01fc0010656) (w 0x16144fb86470736 0xe2400e89bf0af2 0x2e8c47240438002 0x14e0008a5f1432))))) (q (q (q (q (w 0x17619184991c79 0x27cc4d7804b2041 0x72c061405f8002 0x327454640638002) (w 0x1d8c0d88cc5142a 0x24f40d683b907ae 0x323c252812f075a 0x171a032d0d30bd6)) (q (w 0x236403181cb0212 0x17c722887100ca 0x323c2f584c50b72 0x10c4f5801d137e) (w 0x14a02fc00113e6 0xe24013805386c2 0x9e000801d137e 0x3b2c41280530141))) (q (q (w 0x1db450c8d8b004e 0x17c40d88110f9e 0x26fc4f980430712 0x2b0a013c001003a) (w 0x126412c803d0102 0x59c178832b0646 0xf60008389003a 0x228c4fb80091399)) (q (w 0xf44be80270087 0x44f9801d137e 0x26fc2c28042804f 0x17201ec001003a) (w 0x63c18e40538002 0x32442ef805d8172 0x85406a8103067a 0x744df80530422)))) (q (q (q (w 0x435b88d90b72 0x14c1b0846e80a7 0x25440368d0d1392 0xf341a2803d0bd6) (w 0x84042896502a2 0x137450c88f480a7 0x323c6a583b90f62 0x72c0848c2280bf)) (q (w 0x21c402f88d9019e 0x13142dc84a500a6 0xf44a88c8f0bd6 0x9c00e89bf13d6) (w 0x10fc4b283fb0042 0x14e000808513e6 0x328c6c58f0b143d 0x1db450c8b2f0426))) (q (q (w 0x206c408909f0f9e 0x13c136866480cb 0x6dc2ef404f8396 0x4b4016855b0876) (w 0x424027802f067a 0x21c406780630396 0x26bc5958e4511b2 0x17ac02984c50b72)) (q (w 0x744df8065191e 0xf341a2803d13d6 0x27cc1fd802702a2 0x4010808512ca) (w 0x27cc00e89bf0086 0x27da016c001010a 0x26fc2bc85850906 0x62c062402f803a)))))) (q (q (q (q (q (w 0x16e401284c5139a 0x744df85eb191e 0x8440eb40258e1e 0x26bc26a80c510e2) (w 0x17ac64780250b72 0x59c017801d137e 0x44fb89f312fa 0x3a5439c8870804b)) (q (w 0x374c46c89e31fce 0x4387816702d2 0x26bc0978c8c805f 0x340c0b4802f11b2) (w 0x9440d87b70eda 0x841fd8965004e 0x2144f9802d12fa 0x740d98560804b))) (q (q (w 0x8e2013c00102ce 0x319c3b48f970f22 0x21c4062806d1fce 0x254415d82f505d6) (w 0x25f40138024805f 0x840a885e3005a 0x2732012c08513e6 0x744df80750082)) (q (w 0x7402189be804f 0x221412d402d8002 0x56c1d582730252 0x1d941e987e502aa) (w 0xddc5b1842b0f8e 0x26fc01389af005a 0xb7a013c9f3003a 0xbc4195807102e2)))) (q (q (q (w 0xf600083890096 0xbc59d84c50031 0x5ca00cc70f025e 0x6446c812b05d6) (w 0x1d44e640198e1e 0x161c01e8019005f 0x5447b0802712fa 0x844b280251172)) (q (w 0x2144df89f307f6 0x319c4e64019803a 0x1c433a86ad1b3a 0x944028830713c6) (w 0xbc4195886b04b2 0x400e870f0712 0x1067138884807b 0x27cc0168019007a))) (q (q (w 0x26fc7b0802712fa 0x9445c8151003a 0x2141fd802112ca 0x1a7c12582708033) (w 0x4259801d0d42 0xe3c36889f6804b 0x181c24c863d06c2 0x28646cb84050bea)) (q (w 0x21c47d8881114be 0xcac45c88f70b0e 0x19dc00e89bf007e 0x37a013c0010712) (w 0xaec16982191216 0x4bc1d687fb102e 0x3547c7800a807b 0x435d8b3d0206))))) (q (q (q (q (w 0x27341059020807f 0x26fc2c288a313ee 0x4c01f4043803a 0xe6c2ee80251686) (w 0x26fc45189f7139a 0xfe0008389003a 0x1a6434f80ab0a75 0x16c40aa81251736)) (q (w 0x19dc2ee84b3181e 0x38d2025c0010712 0x1c9402589cd026e 0xf446c803f0d8e) (w 0x744df81510bc6 0x9c4be83890cee 0x37a025c0010086 0xcf401c82d90452))) (q (q (w 0x1c2c009807710e2 0xeb435082fb1ee6 0xfc1cd88d90642 0x21cc33b85e313ee) (w 0x67a009c0010712 0x227c8b084730b5e 0x180c30085b1081e 0x7419086a105f6)) (q (w 0xfe000838910e6 0x1f1c2e185bd0571 0xd841e98b6907ba 0x1ac41d689cd007e) (w 0x19dc4f585e311b2 0x744df86c7087e 0x3d2c02b8320807f 0x1dc09f86a30d3e)))) (q (q (q (w 0x742ee84b304e2 0x340c00080290712 0x4c3638725007e 0x10c02580e901f6) (w 0x744df81510bc6 0x64013897d0cee 0x4e042802112ca 0x1a8435184550c05)) (q (w 0x1a92014c0010712 0xfe000870b00aa 0xac4155845901bd 0x3340818c1305fe) (w 0x14ec32a86530852 0xa401f869f0ace 0x27dc10586bb0712 0x26fc45189cd0bba))) (q (q (w 0x1182014c001003a 0x22c20984c50a72 0xfe0928c911676 0x60c08180b9038d) (w 0x61c1cc8097070e 0xa40068005076a 0x27dc4e685dd007e 0x5447b083891146)) (q (w 0x744df88b90b0e 0xf446c84770002 0x4c45c8f610b0e 0xfec1c4802712fa) (w 0x744df802102a2 0x19dc042896513d6 0x2b2009c0010032 0x1a6401282310baa))))))) (q (q (q (q (q (q (w 0x40e584b302ce 0x103c63a8270804b 0x400e86030e16 0x28d44a489e2804f) (w 0x273409783ad0d5e 0x17406a4029859e 0x61c10886a30206 0x23642ee814b112a)) (q (w 0x1bc419680050052 0xe6c09e897d068a 0x178c45189f7139a 0x19dc4b2801d137e) (w 0x840a880130032 0xa201ec001010a 0x1dac07740298d62 0x297c2c28b30807f))) (q (q (w 0x26fc4f580bd1432 0x1abc4f185fb003a 0x4c00c896507f6 0x10e042803d0042) (w 0x28c06a82ab0e11 0x308c0e581f72192 0xcb435b84c510e2 0xd143928c8f1f62)) (q (w 0x27ac2f183cd00ca 0x4c00c867712ca 0x1614363802102a2 0x236400e89bf007a) (w 0x12e00080850086 0xfa40078509004d 0x12cc02d8025112a 0x340c00081cd0bba)))) (q (q (q (w 0x19dc2f1824d10e2 0x840a880130032 0x744df803d0b0a 0x12c4be804311b2) (w 0x178c0134025810a 0xbec681867702a2 0x3a419086a10d46 0x23640108019004a)) (q (w 0x9600080850086 0x340c0e685dd0045 0x25f40128211042a 0x21402188d90096) (w 0xec2e240238002 0x18e43e386b10996 0x1946278c8f1ca2 0xd840b3897d059e))) (q (q (w 0xf42c280430046 0x27ac00e89bf07f6 0x84009801912ca 0x2732011c001010a) (w 0x228c4fb838f027a 0x178c014834f12fa 0x433b801d137e 0x1a8c17d8026804b)) (q (w 0x19dc2f184990636 0x744df88a3139a 0x3402340278002 0x19dc00e8741063a) (w 0x20c0e3400d8002 0xc4c09080db06be 0x8540818c91001a 0x1aec2f180270422))))) (q (q (q (q (w 0x228c4e685dd13ee 0x36000801d137e 0x4940e387751b0d 0x1fe408180b50f8e) (w 0xd841cc8097189e 0xd1416785dd001a 0x2364126887112fa 0x3d8445c8587004a)) (q (w 0x6400981510046 0x27344fb802112ca 0x21400e89bf1146 0x27dc4e68c710002) (w 0x3d8401288d91146 0x54400e89bf0046 0x844b280190026 0x161c23b400d810a))) (q (q (w 0x49c22a8726804f 0x304c675869b00d2 0x94c5328e211f4a 0x4940e280b50162) (w 0x303c2ee83c502aa 0x9c4be81d50cee 0x9446c89eb001a 0x93443883fb12ca)) (q (w 0x8c45c85871ec2 0x544009801d137e 0x404280190042 0x8401188b9005e) (w 0x2144b2801d137e 0x3600e80210902 0x34015892703ca 0x1ee42a580668027)))) (q (q (q (w 0x21a200cc6b3003a 0x3400c88a30a96 0x12547cd80ec8033 0xe3c1cd80790c0e) (w 0x27040f680e5062a 0x742f18a451c66 0xe1411740218002 0xffc19140238002)) (q (w 0x9e5ea80e0804b 0x228c43480091361 0xaec14940298002 0x22ec1d280c91d4a) (w 0x43fc34c90f90df2 0x192c495872d080a 0x236c655812b0422 0x27948a886251a1a))) (q (q (w 0xa40398bd50012 0x228c434801d0056 0x2600080270042 0xf8c00481ef12fd) (w 0x1cc31a40098002 0x36430385790182 0x1c4c18a80790736 0x259c0f68d7d0c8e)) (q (w 0x64004895712aa 0x340098151003a 0x3cc402f40098002 0x323c252812f075a) (w 0x662c280651a3a 0x32010c54b1475 0xac010839d0a96 0x3646b84027801a)))))) (q (q (q (q (q (w 0x10f2017c0010053 0x16434b853b000a 0x3a9450b82bb024a 0x1a6434f86f9074a) (w 0x4ac108864b0e5a 0x34344668d0f0e0e 0x189403982211366 0x1ee44d1802f0d62)) (q (w 0x400e86b30056 0xa0450d898e8077 0x1a5c20286a110ce 0x192c495872d10c2) (w 0x1314465812b0422 0x1c1c64789a50032 0x26a403286ad0442 0xbc2c2802b1356))) (q (q (w 0x363200cc0010076 0xc1201ec15b13e2 0x1cc5958d0d0442 0x1e3450c887e8087) (w 0x4cc0a982c71eae 0x2941d28a1715f6 0x21742e28861007a 0x133426284c70b72)) (q (w 0x18946478d1d1c8a 0x235446980650442 0xf600080730b0a 0xe943e38cbd0641) (w 0x263c37c8e1501d2 0x1cb420286990d42 0x4ac2ee82111256 0x157c2968043007a)))) (q (q (q (w 0xbc00c80730e0e 0xac2f1803b0b0a 0x400e81510d66 0xbe00083e28033) (w 0xac1fd80191235 0x4c013802f0012 0xa40064019801a 0x36e443140298002)) (q (w 0x4ac4958061080a 0x2cac46287070abe 0x253c01480730c4a 0x257c4ae8955101e) (w 0x9c017801912ae 0xfec00e80090d8e 0x544006802b0bc6 0x32004c0010026))) (q (q (w 0x92004c009002e 0x11200bc001003a 0x6637f80eb0af2 0x20422e873110f9) (w 0xe8a012c0010712 0xbe4300845d0516 0xc7c191849d10fa 0x1272013c0010712)) (q (w 0x20444878b6301d2 0x5a014c4d30bde 0x5e000838901b2 0xe2017c001006d) (w 0x96401881f5054a 0x41c48023004a 0x9645188688047 0xc603e80870679))))) (q (q (q (q (w 0x10b461582ab01a9 0x7dc580800b0146 0x40e581090062 0x1cc4017833c8017) (w 0x72c084800f0016 0x364011400b8002 0x84006400f8002 0x19fc07389e48043)) (q (w 0x26dc35983051352 0x8e000802b003a 0x8c6a182cf0031 0x134c33f89e5004a) (w 0x1abc18289b71352 0x1acc015801d0042 0x240098677001a 0x3ec404788628043))) (q (q (w 0x2d8c61788110dca 0x203c00780c1004e 0x3642a590ad004a 0xf340a886770712) (w 0x844ab802b0012 0x40068013003a 0x845078966801f 0x328c6744023801a)) (q (w 0x1db450c83d71d7e 0x206c408865f0f9e 0x187c1678c8f1ac6 0x3afa013c585120a) (w 0xfc3e680a91402 0xbe2c28905059e 0x2004074876d0545 0x16ec005847d02f6)))) (q (q (q (w 0x10fc33b83530b72 0x426584c50b0a 0x3f641c585188017 0x204484f876d14be) (w 0x152c4ac800b1036 0x13442658585087e 0x257401384d910c6 0xbc462800d0056)) (q (w 0x255c4af800f0046 0xfec0048013003a 0x30fc0d2400b8042 0x161400588a70182) (w 0x5441fd80230d8e 0x844ab895f0012 0x2982005c013003a 0x292c3038b81080a))) (q (q (w 0x241cd86db114e 0x844aa89570026 0x2c1c486b9002e 0x400680d9003a) (w 0x259c4078028801f 0x341c480d9001e 0x255400e89570012 0x3e00080210016)) (q (w 0x19dc4b380190049 0x1874269801d12ae 0xac4ae800b12aa 0x2400782cf001a) (w 0x134c00780270042 0x257c4ae800b12aa 0xfec00e802112ae 0x4c004800d0056)))))))) (q (q (q (q (q (q (w 0x6442b589748013 0x3435780010056 0x11d44a7400b8012 0x400680090016) (w 0x2e00083968013 0x10ea006c0010635 0x4190400f8002 0x5e00083228027)) (q (w 0x84200cc00105f5 0x410a40218002 0x96000806e8047 0x12ca013c0010931) (w 0x406440298002 0xc6000855a805f 0x38a01bc00101a9 0x43b3403b8002))) (q (q (w 0xfe000879e807b 0x1cc2021c00102cd 0x406c40458002 0x12e0008388808f) (w 0x462027c0010655 0x421940518002 0x6000846880a7 0x2744015801f13b1)) (q (w 0x1563578009003a 0x15e02a85491475 0x1abc02b809f1121 0x7c4f9405780aa) (w 0x1abc02b89e10056 0x2cc51c4057803a 0x1d546b780390c92 0x278c2fd803f1872)))) (q (q (q (w 0x74357801f0096 0xb201cc0550a8e 0x1812016c547010a 0x192c007841b004e) (w 0x4ac01786410042 0x9e2e6870d003a 0x102017cd0d11b1 0xbc01388b91ec2)) (q (w 0x25442a289af00e6 0xd140168085137e 0x54400e85470072 0x28ec02b83cd00aa) (w 0x31401f9020804f 0x151c042897d0b9a 0x9e51d802700aa 0x3402286a31d21))) (q (q (w 0xc08f400d802e 0xe51d80270a5a 0x259401585470739 0x74001895b003e) (w 0x141c4fb40038012 0xb604d89d8804f 0xbe0428545135d 0x273201cc009005a)) (q (w 0x1ac400e8039003e 0xb42a48898803f 0xe604289cd0012 0x40fc0a6860f01bd) (w 0x172c28486c1050a 0x196c00380050066 0x428424b8f910aba 0x40842fd86010c06))))) (q (q (q (q (w 0x12c0018677079a 0x5444e685cd087e 0x400e801f0072 0x60048085005a) (w 0x78c0b5804907e9 0x25f4388804f0086 0x214004802d0002 0x23642bc8c6a8003)) (q (w 0x16381803b0216 0x14013859108ed 0x27ac001800907f6 0x7484b8f611172) (w 0x14c810400582a2 0xe4000800512fa 0xb404289cd0b9a 0x7400186770012))) (q (q (w 0x6358801f087e 0x11c71f80090d92 0x1ac401c40018002 0x84011801a800f) (w 0x5600a89d88037 0x240018677005e 0x1e6443d401f803a 0x28c008402d83a6)) (q (w 0x1bd401a866d1166 0x5c34e80190df2 0x10c0f187110026 0x19ec74f8be28023) (w 0x16646ee84c509de 0x86430c865d0cda 0x21c450a88330652 0x25421c87630ed2)))) (q (q (q (w 0x440748045208e 0x1734315843f0cee 0x2364016897d025e 0x4e2fd801d00e6) (w 0x1bec37c866f00d1 0xf44384017806a 0x4c07483a5012a 0x17ec00b80210022)) (q (w 0x173421f81e32042 0x2364016897d0e22 0x4003801f00e6 0xc33b8015010a) (w 0x9a008c01d0012 0x65c45c8f6106fa 0x425c016897d0022 0xc33b801502a2))) (q (q (w 0x7c039801d0012 0x1c04288d90002 0x55c34e80308023 0x9400583c91e5a) (w 0x2c00d800c8017 0x1a7479680368017 0x2c6488031001e 0x1a6c02880928017)) (q (w 0xd1438882a1002e 0x73c01480bb0016 0x173400381510002 0xc33b8015010a) (w 0x6008801d0012 0x1345cd80231921 0x28946488a9c8017 0x1434748803d082e)))))) (q (q (w 0x1a6434d800b002e 0x1c4404683c50542 0x142c8897d1492 0x425c00088b91ec2) (w 0x68c2e6800702a2 0x54008803b004e 0x21400e80030cee 0x152000ca3b0012)) (q (w 0x651d80010a8e 0x256c04c854712c9 0xe29680090002 0x24bc4b2802b0739) (w 0x10006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2598598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z906 u50 50),(R u101 (R u65 Z1703 65) 101),(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨Z177,(R Z3924 u91 91),Z177,Z177⟩,(R u85 Z1104 85),(R u37 Z1908 37),(R Z2883 u64 64)⟩,⟨⟨Z479,Z4003,Z479,Z479⟩,Z1288,Z2063,(R u127 Z3292 127)⟩,⟨⟨Z654,Z4079,Z654,Z654⟩,Z1529,Z2335,Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R u1 Z39 1),(R u1 Z39 1)⟩,Z945,Z1771,Z2655⟩,⟨⟨Z286,Z3942,Z286,Z286⟩,(R u21 Z1142 21),Z1957,(R u121 Z2943 121)⟩,⟨⟨Z507,Z4022,Z507,Z507⟩,(R Z1339 u122 122),(R u108 Z2144 108),Z3309⟩,⟨⟨Z723,Z4100,Z723,Z723⟩,Z1548,Z2369,Z3546⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,(R Z1015 u28 28),Z1822,Z2768⟩,⟨⟨(R Z375 u16 16),Z3963,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1189,(R u101 Z2000 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z542,Z4041,Z542,Z542⟩,(R Z1442 u91 91),(R u108 Z2252 108),Z3335⟩,⟨⟨Z773,Z4122,Z773,Z773⟩,Z1587,Z2389,Z3610⟩⟩,⟨⟨⟨Z141,Z3901,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R Z1867 u116 116),(R Z2832 u63 63)⟩,⟨⟨(R u65 Z443 65),Z3983,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1218,Z2044,(R Z3207 u122 122)⟩,⟨⟨(R u108 Z601 108),(R Z4060 u91 91),(R u108 Z601 108),(R u108 Z601 108)⟩,Z1500,(R u108 Z2275 108),Z3427⟩,⟨⟨Z818,Z4150,Z818,Z818⟩,Z1641,Z2430,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3747,(R u65 Z22 65),(R u65 Z22 65)⟩,Z923,Z1727,Z2594⟩,⟨⟨Z181,Z3928,Z181,Z181⟩,(R u85 Z1108 85),(R u37 Z1912 37),Z2889⟩,⟨⟨Z491,Z4008,Z491,Z491⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u121 Z2102 121),(R u127 Z3296 127)⟩,⟨⟨Z688,Z4083,Z688,Z688⟩,Z1536,Z2343,Z3501⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,Z968,Z1796,Z2665⟩,⟨⟨Z291,Z3946,Z291,Z291⟩,(R u85 Z1158 85),(R u37 Z1962 37),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z515,Z4027,Z515,Z515⟩,(R (R Z1362 u25 25) u28 28),(R u108 Z2158 108),Z3318⟩,⟨⟨(R Z745 u16 16),Z4107,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1556,Z2373,Z3568⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1026,(R Z1839 u44 44),(R u114 Z2791 114)⟩,⟨⟨Z401,Z3968,Z401,Z401⟩,Z1195,Z2017,Z3178⟩,⟨⟨Z551,Z4046,Z551,Z551⟩,(R u21 Z1449 21),(R u108 Z2256 108),Z3341⟩,⟨⟨Z804,Z4128,Z804,Z804⟩,(R u127 Z1599 127),(R u127 Z2411 127),Z3616⟩⟩,⟨⟨⟨Z155,Z3907,Z155,Z155⟩,(R u85 Z1066 85),(R u101 Z1889 101),(R u127 Z2840 127)⟩,⟨⟨Z459,Z3987,Z459,Z459⟩,Z1222,Z2049,(R u127 Z3245 127)⟩,⟨⟨(R u108 Z609 108),Z4065,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1507,(R u37 Z2291 37),Z3436⟩,⟨⟨Z825,Z4155,Z825,Z825⟩,Z1650,(R (R Z2457 u16 16) u44 44),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u114 Z927 114),(R u114 Z1752 114),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z187,Z3933,Z187,Z187⟩,(R u85 Z1112 85),(R u101 Z1934 101),(R Z2908 u116 116)⟩,⟨⟨Z497,Z4012,Z497,Z497⟩,Z1316,Z2117,(R u127 Z3300 127)⟩,⟨⟨Z702,Z4089,Z702,Z702⟩,Z1540,Z2348,Z3512⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z983 u91 91),Z1800,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z331,Z3951,Z331,Z331⟩,(R u85 Z1168 85),(R u101 Z1985 101),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z519,Z4032,Z519,Z519⟩,Z1434,(R u108 Z2197 108),Z3323⟩,⟨⟨Z753,Z4112,Z753,Z753⟩,Z1565,Z2377,Z3574⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1037 u116 116),(R Z1844 u44 44),Z2795⟩,⟨⟨Z405,Z3972,Z405,Z405⟩,Z1201,Z2025,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z565,(R Z4051 u91 91),Z565,Z565⟩,(R u85 Z1481 85),(R u108 Z2260 108),Z3380⟩,⟨⟨Z808,Z4134,Z808,Z808⟩,(R (R Z1628 u28 28) u64 64),(R u127 Z2418 127),Z3620⟩⟩,⟨⟨⟨Z160,Z3915,Z160,Z160⟩,(R u21 Z1078 21),(R u101 Z1894 101),Z2851⟩,⟨⟨Z469,Z3993,Z469,Z469⟩,Z1226,Z2053,(R u127 Z3252 127)⟩,⟨⟨Z618,Z4069,Z618,Z618⟩,Z1513,(R u101 Z2313 101),Z3446⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4159,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1656,(R u108 Z2472 108),Z3668⟩⟩⟩,⟨⟨⟨⟨Z35,Z3763,Z35,Z35⟩,Z936,(R u114 Z1758 114),(R Z2646 u123 123)⟩,⟨⟨(R Z271 u5 5),Z3937,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1131 21),(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨⟨Z502,(R Z4018 u91 91),Z502,Z502⟩,Z1331,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3304⟩,⟨⟨Z719,Z4096,Z719,Z719⟩,Z1544,Z2359,Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3832,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1010 u28 28),Z1811,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z343,Z3958,Z343,Z343⟩,Z1180,(R u101 Z1995 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z524,Z4037,Z524,Z524⟩,Z1438,(R u108 Z2205 108),Z3328⟩,⟨⟨Z766,Z4118,Z766,Z766⟩,(R Z1578 u63 63),Z2382,Z3598⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3895,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1041 u116 116),(R u108 Z1853 108),Z2799⟩,⟨⟨(R u65 Z434 65),Z3978,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,Z2031,Z3198⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z4055 u91 91),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u85 Z1488 85),(R u108 Z2266 108),Z3403⟩,⟨⟨Z813,Z4138,Z813,Z813⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u127 Z2425 127),Z3639⟩⟩,⟨⟨⟨Z172,Z3920,Z172,Z172⟩,(R u21 Z1082 21),(R u101 (R Z1904 u69 69) 101),Z2871⟩,⟨⟨Z473,Z3997,Z473,Z473⟩,(R u121 Z1268 121),Z2058,(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z647,Z4074,Z647,Z647⟩,Z1518,Z2329,Z3456⟩,⟨Z883,(R u37 (R u1 Z1666 1) 37),Z2485,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z908 u50 50),(R u101 (R u65 Z1704 65) 101),(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨Z178,Z3925,Z178,Z178⟩,(R u85 Z1105 85),(R u37 Z1909 37),(R Z2884 u64 64)⟩,⟨⟨Z484,Z4004,Z484,Z484⟩,Z1305,(R u121 Z2093 121),(R u127 Z3293 127)⟩,⟨⟨(R Z669 u69 69),Z4080,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1530,Z2340,Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3816,(R u1 Z41 1),(R u1 Z41 1)⟩,Z946,Z1772,Z2656⟩,⟨⟨Z287,Z3943,Z287,Z287⟩,(R u21 Z1143 21),Z1958,(R u121 Z2944 121)⟩,⟨⟨Z509,Z4023,Z509,Z509⟩,(R Z1340 u122 122),(R u108 Z2145 108),Z3310⟩,⟨⟨Z724,Z4103,Z724,Z724⟩,Z1550,Z2370,Z3563⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3862,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1017,Z1825,(R Z2776 u50 50)⟩,⟨⟨(R Z378 u16 16),Z3964,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1190,Z2009,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z543,Z4043,Z543,Z543⟩,(R Z1444 u91 91),(R u108 Z2253 108),Z3337⟩,⟨⟨Z774,Z4124,Z774,Z774⟩,(R u127 Z1588 127),Z2391,Z3613⟩⟩,⟨⟨⟨Z149,(R Z3902 u91 91),Z149,Z149⟩,(R u85 Z1060 85),(R u37 Z1875 37),(R u127 Z2837 127)⟩,⟨⟨(R u65 Z449 65),Z3984,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1219,Z2045,(R Z3209 u122 122)⟩,⟨⟨(R u108 Z604 108),(R Z4061 u91 91),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1501,Z2276,Z3432⟩,⟨⟨Z819,Z4151,Z819,Z819⟩,Z1644,Z2435,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3752,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u114 Z924 114),(R Z1735 u50 50),Z2613⟩,⟨⟨Z183,Z3929,Z183,Z183⟩,(R u85 Z1109 85),(R u37 Z1913 37),Z2900⟩,⟨⟨Z492,Z4009,Z492,Z492⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u121 Z2106 121),(R u127 Z3297 127)⟩,⟨⟨(R Z694 u16 16),Z4084,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1537,Z2344,Z3505⟩⟩,⟨⟨⟨Z61,Z3824,Z61,Z61⟩,Z969,Z1797,Z2666⟩,⟨⟨Z293,Z3948,Z293,Z293⟩,(R u85 Z1159 85),(R u37 Z1969 37),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z516,Z4028,Z516,Z516⟩,Z1431,(R Z2168 u122 122),Z3319⟩,⟨⟨(R Z746 u16 16),Z4108,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1558,Z2374,Z3569⟩⟩,⟨⟨⟨Z113,Z3868,Z113,Z113⟩,Z1027,(R Z1840 u44 44),(R u114 Z2792 114)⟩,⟨⟨Z402,Z3969,Z402,Z402⟩,Z1197,Z2019,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z556,Z4047,Z556,Z556⟩,(R u21 Z1461 21),(R u108 Z2257 108),Z3351⟩,⟨⟨Z805,Z4129,Z805,Z805⟩,(R Z1600 u91 91),Z2412,Z3617⟩⟩,⟨⟨⟨Z156,Z3908,Z156,Z156⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1890 101),(R u127 Z2841 127)⟩,⟨⟨Z460,Z3988,Z460,Z460⟩,Z1223,Z2050,(R u127 Z3246 127)⟩,⟨⟨(R u108 Z610 108),Z4066,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1510,(R u101 Z2304 101),Z3437⟩,⟨⟨Z830,Z4156,Z830,Z830⟩,Z1653,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u114 Z928 114),(R u114 Z1754 114),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z190,Z3934,Z190,Z190⟩,Z1128,(R u101 Z1935 101),Z2909⟩,⟨⟨Z498,Z4013,Z498,Z498⟩,Z1322,Z2135,Z3301⟩,⟨⟨Z703,Z4090,Z703,Z703⟩,Z1541,Z2353,Z3514⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z988 u91 91),Z1801,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z333,Z3952,Z333,Z333⟩,(R u85 Z1169 85),(R u101 Z1986 101),Z3052⟩,⟨⟨Z520,(R Z4034 u91 91),Z520,Z520⟩,Z1435,(R u108 Z2198 108),Z3325⟩,⟨⟨Z754,Z4114,Z754,Z754⟩,Z1570,Z2378,Z3577⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1038 u116 116),Z1845,(R u114 Z2796 114)⟩,⟨⟨(R u1 Z408 1),Z3974,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1202,Z2028,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z567,(R Z4052 u91 91),Z567,Z567⟩,(R u85 Z1482 85),(R u108 Z2261 108),Z3395⟩,⟨⟨Z809,Z4135,Z809,Z809⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u127 Z2420 127),Z3632⟩⟩,⟨⟨⟨Z161,Z3916,Z161,Z161⟩,(R u21 Z1079 21),(R u101 Z1895 101),(R u127 Z2852 127)⟩,⟨⟨Z470,Z3994,Z470,Z470⟩,Z1227,Z2054,(R u127 Z3257 127)⟩,⟨⟨(R Z643 u5 5),Z4070,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1514,(R u101 Z2317 101),Z3447⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4162,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1657,(R u108 Z2473 108),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,Z941,Z1760,Z2652⟩,⟨⟨(R Z272 u5 5),Z3938,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1132 21),(R u101 Z1939 101),(R u121 Z2940 121)⟩,⟨⟨Z503,Z4019,Z503,Z503⟩,(R Z1336 u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3305⟩,⟨⟨Z720,Z4097,Z720,Z720⟩,Z1545,Z2361,Z3522⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1011 u28 28),Z1813,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z344,Z3959,Z344,Z344⟩,Z1182,(R u101 Z1996 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z529,Z4038,Z529,Z529⟩,Z1439,(R Z2222 u123 123),Z3331⟩,⟨⟨Z767,Z4119,Z767,Z767⟩,(R Z1579 u63 63),Z2383,Z3603⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1044 21),(R u108 Z1855 108),Z2803⟩,⟨⟨(R u65 Z437 65),Z3979,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1215,Z2033,Z3199⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4056 u91 91),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u85 Z1490 85),(R u108 Z2268 108),Z3417⟩,⟨⟨Z814,Z4139,Z814,Z814⟩,Z1633,Z2426,Z3641⟩⟩,⟨⟨⟨Z173,Z3921,Z173,Z173⟩,(R u21 Z1083 21),Z1905,(R Z2880 u64 64)⟩,⟨⟨Z474,Z3998,Z474,Z474⟩,(R u121 Z1271 121),Z2059,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z648,Z4075,Z648,Z648⟩,Z1519,Z2330,Z3458⟩,⟨Z894,(R u37 (R u1 Z1672 1) 37),(R u121 (R u114 Z2516 114) 121),Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3742,(R u65 Z19 65),(R u65 Z19 65)⟩,Z920,Z1712,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z179,Z3926,Z179,Z179⟩,(R u85 Z1106 85),(R u37 Z1910 37),(R Z2885 u64 64)⟩,⟨⟨Z486,Z4006,Z486,Z486⟩,(R (R Z1309 u25 25) u28 28),(R u121 Z2096 121),(R u127 Z3294 127)⟩,⟨⟨(R Z670 u69 69),Z4081,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1532,Z2341,Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,Z959,Z1774,Z2657⟩,⟨⟨Z288,Z3944,Z288,Z288⟩,(R u85 Z1156 85),(R u37 Z1960 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z512,Z4024,Z512,Z512⟩,Z1358,(R u108 Z2147 108),Z3316⟩,⟨⟨Z736,Z4104,Z736,Z736⟩,Z1553,Z2371,Z3564⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1018,Z1831,(R Z2778 u50 50)⟩,⟨⟨(R Z379 u16 16),(R Z3965 u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1191,Z2011,(R u121 Z3150 121)⟩,⟨⟨Z545,Z4044,Z545,Z545⟩,(R Z1445 u91 91),(R u108 Z2254 108),Z3339⟩,⟨⟨Z775,Z4126,Z775,Z775⟩,(R u127 Z1589 127),(R Z2408 u63 63),Z3614⟩⟩,⟨⟨⟨Z150,Z3903,Z150,Z150⟩,(R u85 Z1061 85),(R u37 Z1879 37),Z2838⟩,⟨⟨(R u65 Z450 65),(R Z3985 u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1220,Z2046,(R Z3210 u122 122)⟩,⟨⟨Z605,(R Z4062 u91 91),Z605,Z605⟩,Z1503,(R u37 Z2278 37),Z3433⟩,⟨⟨Z820,Z4152,Z820,Z820⟩,Z1647,Z2437,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u114 Z925 114),(R Z1737 u50 50),Z2636⟩,⟨⟨Z184,Z3930,Z184,Z184⟩,(R u85 Z1110 85),(R u101 Z1932 101),(R Z2906 u116 116)⟩,⟨⟨Z495,Z4010,Z495,Z495⟩,(R (R Z1313 u25 25) u58 58),(R u121 Z2109 121),(R u127 Z3298 127)⟩,⟨⟨(R Z697 u16 16),Z4085,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1538,Z2345,Z3509⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,Z972,Z1798,Z2667⟩,⟨⟨Z300,Z3949,Z300,Z300⟩,(R u85 Z1166 85),(R u37 Z1970 37),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z517,Z4030,Z517,Z517⟩,Z1432,Z2170,Z3321⟩,⟨⟨(R Z748 u16 16),Z4110,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1559,Z2375,Z3570⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1029,(R Z1842 u44 44),Z2793⟩,⟨⟨Z403,Z3970,Z403,Z403⟩,Z1199,Z2022,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z559 u91 91),Z4048,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u85 Z1475 85),(R u108 Z2258 108),Z3352⟩,⟨⟨Z806,Z4130,Z806,Z806⟩,Z1606,(R u127 Z2414 127),Z3618⟩⟩,⟨⟨⟨Z158,Z3909,Z158,Z158⟩,Z1076,(R u101 Z1891 101),(R u127 Z2849 127)⟩,⟨⟨Z462,Z3991,Z462,Z462⟩,Z1224,Z2051,(R u127 Z3247 127)⟩,⟨⟨(R u108 Z611 108),Z4067,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1511,(R u101 Z2307 101),Z3439⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4157,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1654,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u114 Z929 114),(R u114 Z1755 114),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z191,Z3935,Z191,Z191⟩,Z1129,(R u101 Z1936 101),(R Z2910 u116 116)⟩,⟨⟨Z499,Z4014,Z499,Z499⟩,Z1325,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3302⟩,⟨⟨Z704,Z4093,Z704,Z704⟩,Z1542,Z2354,Z3515⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,Z989,Z1808,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z334,Z3954,Z334,Z334⟩,(R u85 Z1170 85),(R u101 Z1987 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z521,Z4035,Z521,Z521⟩,Z1436,(R u108 Z2201 108),Z3326⟩,⟨⟨Z756,Z4115,Z756,Z756⟩,(R Z1575 u63 63),Z2379,Z3578⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1039 u116 116),(R u108 Z1846 108),(R u114 Z2797 114)⟩,⟨⟨(R u1 Z417 1),Z3975,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1205,Z2029,Z3192⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z4053 u91 91),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u85 Z1484 85),(R u108 Z2263 108),Z3397⟩,⟨⟨Z811,Z4136,Z811,Z811⟩,(R (R Z1630 u16 16) u64 64),Z2421,Z3635⟩⟩,⟨⟨⟨Z162,Z3918,Z162,Z162⟩,(R u21 Z1080 21),(R u101 Z1896 101),Z2855⟩,⟨⟨Z471,Z3995,Z471,Z471⟩,Z1228,Z2056,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨(R Z644 u5 5),Z4072,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1515,(R u101 Z2320 101),Z3452⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4163,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1658,(R u108 Z2474 108),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,Z943,Z1765,Z2653⟩,⟨⟨Z284,Z3940,Z284,Z284⟩,(R u21 Z1140 21),(R u101 Z1940 101),(R u121 Z2941 121)⟩,⟨⟨Z504,Z4020,Z504,Z504⟩,(R Z1337 u122 122),(R (R Z2142 u41 41) u58 58),Z3306⟩,⟨⟨Z721,Z4098,Z721,Z721⟩,Z1546,Z2362,Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1013 u28 28),Z1814,Z2753⟩,⟨⟨(R Z349 u69 69),Z3961,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1187,(R u101 Z1997 101),(R u121 Z3137 121)⟩,⟨⟨Z538,Z4039,Z538,Z538⟩,Z1440,(R u108 Z2250 108),Z3333⟩,⟨⟨Z771,Z4120,Z771,Z771⟩,Z1582,Z2386,Z3606⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3897,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1046 21),(R u108 Z1859 108),Z2806⟩,⟨⟨(R u65 Z440 65),Z3981,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1216,Z2034,(R Z3205 u122 122)⟩,⟨⟨(R u108 Z595 108),(R Z4058 u91 91),(R u108 Z595 108),(R u108 Z595 108)⟩,(R u85 Z1493 85),(R u108 Z2269 108),Z3420⟩,⟨⟨Z815,Z4148,Z815,Z815⟩,Z1635,(R u127 Z2427 127),Z3645⟩⟩,⟨⟨⟨Z174,Z3922,Z174,Z174⟩,(R u21 Z1085 21),(R u37 Z1906 37),(R Z2881 u64 64)⟩,⟨⟨Z475,Z3999,Z475,Z475⟩,(R u121 Z1280 121),Z2060,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z650,Z4076,Z650,Z650⟩,Z1521,Z2332,Z3460⟩,⟨Z897,(R u101 (R u65 Z1692 65) 101),(R u114 Z2586 114),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u114 Z922 114),Z1723,(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨Z180,Z3927,Z180,Z180⟩,(R u85 Z1107 85),(R u37 Z1911 37),Z2887⟩,⟨⟨Z488,Z4007,Z488,Z488⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u121 Z2100 121),(R u127 Z3295 127)⟩,⟨⟨Z671,Z4082,Z671,Z671⟩,Z1533,Z2342,Z3496⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,Z962,Z1791,Z2664⟩,⟨⟨Z290,(R Z3945 u91 91),Z290,Z290⟩,(R u85 Z1157 85),(R u37 Z1961 37),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z513,Z4025,Z513,Z513⟩,(R u59 Z1360 59),(R u108 Z2154 108),Z3317⟩,⟨⟨Z743,Z4105,Z743,Z743⟩,Z1554,Z2372,Z3566⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1020,Z1834,(R u114 Z2790 114)⟩,⟨⟨Z400,Z3966,Z400,Z400⟩,Z1193,Z2016,Z3158⟩,⟨⟨Z547,Z4045,Z547,Z547⟩,Z1447,(R u108 Z2255 108),Z3340⟩,⟨⟨Z776,Z4127,Z776,Z776⟩,(R u127 Z1595 127),Z2409,Z3615⟩⟩,⟨⟨⟨Z151,Z3906,Z151,Z151⟩,(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),Z2839⟩,⟨⟨Z455,(R Z3986 u91 91),Z455,Z455⟩,Z1221,Z2047,(R u127 Z3239 127)⟩,⟨⟨(R u108 Z607 108),(R Z4063 u91 91),(R u108 Z607 108),(R u108 Z607 108)⟩,Z1504,(R u37 Z2285 37),Z3434⟩,⟨⟨Z823,Z4154,Z823,Z823⟩,Z1648,(R (R Z2456 u44 44) u64 64),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,Z926,(R u114 Z1750 114),Z2639⟩,⟨⟨Z186,Z3931,Z186,Z186⟩,(R u85 Z1111 85),(R u101 Z1933 101),(R Z2907 u116 116)⟩,⟨⟨Z496,Z4011,Z496,Z496⟩,(R (R Z1314 u28 28) u58 58),Z2112,(R u127 Z3299 127)⟩,⟨⟨Z698,Z4086,Z698,Z698⟩,Z1539,Z2346,Z3510⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R u65 Z63 65),(R u65 Z63 65)⟩,Z981,Z1799,(R Z2669 u50 50)⟩,⟨⟨Z305,Z3950,Z305,Z305⟩,(R u85 Z1167 85),(R u37 Z1972 37),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z518,Z4031,Z518,Z518⟩,Z1433,(R (R Z2192 u41 41) u44 44),Z3322⟩,⟨⟨(R Z749 u16 16),Z4111,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1561,Z2376,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1036,(R Z1843 u44 44),Z2794⟩,⟨⟨Z404,Z3971,Z404,Z404⟩,Z1200,Z2023,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z562 u91 91),(R Z4050 u91 91),(R Z562 u91 91),(R Z562 u91 91)⟩,(R u85 Z1478 85),(R u108 Z2259 108),Z3378⟩,⟨⟨Z807,Z4131,Z807,Z807⟩,Z1608,(R u127 Z2416 127),Z3619⟩⟩,⟨⟨⟨Z159,Z3914,Z159,Z159⟩,(R u21 Z1077 21),(R u101 Z1892 101),(R u127 Z2850 127)⟩,⟨⟨Z463,Z3992,Z463,Z463⟩,Z1225,Z2052,(R u127 Z3251 127)⟩,⟨⟨Z612,Z4068,Z612,Z612⟩,Z1512,(R u101 Z2311 101),Z3445⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4158,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1655,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3762,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z930,(R u114 Z1757 114),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R Z270 u5 5),Z3936,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1130 21),(R u101 Z1937 101),(R Z2911 u116 116)⟩,⟨⟨Z501,Z4017,Z501,Z501⟩,Z1328,(R (R Z2139 u41 41) u44 44),Z3303⟩,⟨⟨Z718,Z4095,Z718,Z718⟩,Z1543,Z2358,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3831,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1001,Z1809,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z335,Z3957,Z335,Z335⟩,(R u85 Z1171 85),(R u101 Z1988 101),(R u108 Z3097 108)⟩,⟨⟨Z522,Z4036,Z522,Z522⟩,Z1437,(R u108 Z2203 108),Z3327⟩,⟨⟨Z764,Z4117,Z764,Z764⟩,(R Z1576 u63 63),Z2381,Z3579⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1040 u116 116),(R u108 Z1849 108),(R u114 Z2798 114)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3977,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1213,Z2030,Z3193⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4054 u91 91),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1487 85),(R u108 Z2265 108),Z3399⟩,⟨⟨Z812,Z4137,Z812,Z812⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u127 Z2424 127),Z3637⟩⟩,⟨⟨⟨Z164,Z3919,Z164,Z164⟩,(R u21 Z1081 21),(R u101 Z1898 101),Z2859⟩,⟨⟨Z472,Z3996,Z472,Z472⟩,Z1230,Z2057,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z645,Z4073,Z645,Z645⟩,Z1516,Z2325,Z3454⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4165,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1659,(R u108 Z2480 108),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,Z944,Z1770,Z2654⟩,⟨⟨Z285,Z3941,Z285,Z285⟩,(R u21 Z1141 21),(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨⟨Z505,Z4021,Z505,Z505⟩,(R Z1338 u122 122),(R (R Z2143 u44 44) u58 58),Z3308⟩,⟨⟨Z722,Z4099,Z722,Z722⟩,Z1547,Z2365,Z3525⟩⟩,⟨⟨⟨Z87,Z3860,Z87,Z87⟩,(R Z1014 u28 28),Z1818,Z2767⟩,⟨⟨(R Z352 u69 69),Z3962,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1188,(R u101 Z1998 101),(R u121 Z3138 121)⟩,⟨⟨Z539,Z4040,Z539,Z539⟩,(R Z1441 u91 91),(R u108 Z2251 108),Z3334⟩,⟨⟨Z772,Z4121,Z772,Z772⟩,(R u127 Z1583 127),Z2387,Z3609⟩⟩,⟨⟨⟨Z139,Z3900,Z139,Z139⟩,(R u21 Z1050 21),(R u108 Z1862 108),Z2813⟩,⟨⟨(R u65 Z441 65),Z3982,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1217,Z2043,(R Z3206 u122 122)⟩,⟨⟨(R u108 Z600 108),(R Z4059 u91 91),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1496,(R u108 Z2271 108),Z3424⟩,⟨⟨Z817,Z4149,Z817,Z817⟩,Z1637,(R u127 Z2428 127),Z3653⟩⟩,⟨⟨⟨Z175,Z3923,Z175,Z175⟩,(R u85 Z1103 85),(R u37 Z1907 37),Z2882⟩,⟨⟨Z478,Z4000,Z478,Z478⟩,(R Z1282 u91 91),Z2062,(R u127 Z3291 127)⟩,⟨⟨Z651,Z4077,Z651,Z651⟩,Z1527,Z2333,Z3467⟩,⟨Z900,(R u101 (R u65 Z1698 65) 101),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3713⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
