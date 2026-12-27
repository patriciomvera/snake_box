import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2716672 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326257) (lf 57349) (lf 57349)) (lf 62126769446929) (lf 4058707078566841466894) (lf 1908841)) (node (node (lf 26940249612297) (lf 1753174) (lf 26940249612297) (lf 26940249612297)) (lf 4094124083) (lf 46734747664404) (lf 69826438291503)) (node (node (lf 33537319477269) (lf 125358553464916) (lf 33537319477269) (lf 33537319477269)) (lf 140200686117051) (lf 53332555816989) (lf 9224480056518695862450)) (node (lf 15503581351) (lf 127008023109831) (lf 53332690051105) (lf 141304358756543))) (node (node (node (lf 10000375941) (lf 3244363) (lf 10000375941) (lf 10000375941)) (lf 132504104607889) (lf 53331750395977) (lf 136905372803303)) (node (node (lf 12013707411) (lf 126454307012636) (lf 12013707411) (lf 12013707411)) (lf 68723570860085) (lf 51682885648406) (lf 1080995317645164718)) (node (node (lf 6375612443) (lf 136354475212896) (lf 6375612443) (lf 6375612443)) (lf 12953559201) (lf 105181121517887267174711324) (lf 17114783959)) (node (lf 1044931881714614408) (lf 119310502125765) (lf 9445746397716005126304) (lf 141304358904001))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (lf 33538661834789) (lf 132505178595473) (lf 1941613)) (node (node (lf 10182981046450943836164) (lf 105565330604086) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 103916399665309) (lf 123709622509781) (lf 132507057856721)) (node (node (lf 4362346513) (lf 139654620758136) (lf 4362346513) (lf 4362346513)) (lf 117111747322053) (lf 139103053652125) (lf 16980599003)) (node (lf 15906250925) (lf 181425459019852) (lf 486445941139456036) (lf 3187075))) (node (node (node (lf 13490004101) (lf 3187075) (lf 13490004101) (lf 13490004101)) (lf 34088551759894) (lf 5704933395) (lf 132507057627309)) (node (node (lf 5838921751) (lf 126456722931776) (lf 5838921751) (lf 5838921751)) (lf 35738356244535) (lf 6376104027) (lf 67076786634802)) (node (lf 1315106069726666756) (lf 56630687899719) (lf 8523604059) (lf 139104127525053)) (node (lf 4058562945784431820814) (lf 14027432077) (lf 56631493189671) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3326269) (lf 1204357) (lf 1204357)) (lf 11879702673) (lf 14027448463) (lf 66528037642343)) (node (node (lf 7674638256168252850312) (lf 1966192) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685107379) (lf 119311307530389) (lf 140203907735783)) (node (node (lf 51131384569877) (lf 138552693194836) (lf 51131384569877) (lf 51131384569877)) (lf 140200551833775) (lf 53332555767885) (lf 16712114357)) (node (lf 127005338427527) (lf 1035945575462789254) (lf 436900847076114464) (lf 9445881521099734106302))) (node (node (node (lf 13221798021) (lf 3178833) (lf 13221798021) (lf 13221798021)) (lf 3557187603) (lf 62128917192777) (lf 16712016103)) (node (node (lf 12013756563) (lf 139648446742556) (lf 12013756563) (lf 12013756563)) (lf 68723839311925) (lf 122610110881991) (lf 62129856946257)) (node (node (lf 6375858209) (lf 131956697071716) (lf 6375858209) (lf 6375858209)) (lf 46734412161093) (lf 139103053766869) (lf 16577650871)) (node (lf 1433773) (lf 114912455614601) (lf 6913040483) (lf 141304224751809))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (lf 32988906012692) (lf 132506252353741) (lf 68727060930637)) (node (node (lf 99516339626117) (lf 123157516910646) (lf 99516339626117) (lf 99516339626117)) (lf 106115557073053) (lf 136904298930391) (lf 9445818464107210014928)) (node (lf 53330676293661) (lf 125907571875973) (lf 1826911) (lf 16846119099)) (node (lf 15906349229) (lf 14631420108) (lf 130307766132933) (lf 3293443))) (node (node (node (lf 95118293082253) (lf 1179664) (lf 95118293082253) (lf 95118293082253)) (lf 12282290327) (lf 14430150867) (lf 139104127393965)) (node (node (lf 100065692762246) (lf 139650862661696) (lf 100065692762246) (lf 100065692762246)) (lf 4362592311) (lf 6376087635) (lf 2007251)) (node (lf 12148056197) (lf 47834057990151) (lf 8523604047) (lf 9445872513899808129212)) (node (lf 12819226791) (lf 15906611405) (lf 468430992672604198) (lf 3227943)))) (node (node (node (node (lf 1409359877) (lf 3293509) (lf 1409359877) (lf 1409359877)) (lf 12953460909) (lf 16040845519) (lf 62129454227529)) (node (node (lf 1812111379) (lf 98966515908636) (lf 1812111379) (lf 1812111379)) (lf 12819325083) (lf 9003002018649834406036) (lf 140203907735727)) (node (node (lf 103914654638229) (lf 126458199326806) (lf 103914654638229) (lf 103914654638229)) (lf 35738356260897) (lf 53332555702301) (lf 16443547861)) (node (lf 1368229) (lf 57729259987013) (lf 53332488618016) (lf 9408965512754617893054))) (node (node (node (lf 2617319431) (lf 3162451) (lf 2617319431) (lf 2617319431)) (lf 12282405043) (lf 101553310987325458780586000) (lf 16175145189)) (node (node (lf 29139004465171) (lf 116560312827956) (lf 29139004465171) (lf 29139004465171)) (lf 33538661785629) (lf 122609976533143) (lf 62129722499121)) (node (node (lf 6375858199) (lf 131956831289446) (lf 6375858199) (lf 6375858199)) (lf 46734143692805) (lf 139103322218709) (lf 2056315)) (node (lf 1417261) (lf 7969930299079227113608) (lf 1876069) (lf 141303956250849))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 9002857884217955877012) (lf 123709085524113) (lf 13429734148748914294828)) (node (node (lf 810733704834072708) (lf 136351656640566) (lf 810733704834072708) (lf 810733704834072708)) (lf 139100905971885) (lf 136903762026697) (lf 9445818464106941382832)) (node (lf 123708011454621) (lf 125908377182341) (lf 53332690001999) (lf 68727731888189)) (node (lf 3288719399) (lf 7315529805) (lf 8707908163813707907236) (lf 3211529))) (node (node (node (lf 918828891648401540) (lf 123154966773776) (lf 918828891648401540) (lf 918828891648401540)) (lf 1581239) (lf 14430134419) (lf 1135037413527748780)) (node (node (lf 6107144219) (lf 125357748158536) (lf 6107144219) (lf 6107144219)) (lf 8523358271) (lf 16846135515) (lf 2023635)) (node (lf 125906229436549) (lf 12027736546106405347334) (lf 140202833862871) (lf 69826438225983)) (node (lf 16040583343) (lf 5436465223) (lf 127008828350631) (lf 3195179)))) (node (node (node (node (lf 4630683653) (lf 3293511) (lf 4630683653) (lf 4630683653)) (lf 132503030833297) (lf 53331750412361) (lf 132506789404901)) (node (node (lf 5570224147) (lf 116558702215196) (lf 5570224147) (lf 5570224147)) (lf 35738222026805) (lf 1761367) (lf 131407143362735)) (node (node (lf 8117414155484147122316) (lf 139652339056726) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738289143840) (lf 68725718556701) (lf 16712130791)) (node (lf 1351817) (lf 468414498119122952) (lf 141302345441489) (lf 141304359002305))) (node (node (node (lf 4764917767) (lf 3277149) (lf 4764917767) (lf 4764917767)) (lf 12282388627) (lf 132505178595529) (lf 136905372803273)) (node (node (lf 46731190509573) (lf 126455917625396) (lf 46731190509573) (lf 46731190509573)) (lf 95509714830349899919622172) (lf 9076798002144061571222) (lf 508966138500743216)) (node (node (lf 1318945) (lf 136355548954736) (lf 1318945) (lf 1318945)) (lf 55531042021381) (lf 139103322218653) (lf 8523833435)) (node (lf 4094009381) (lf 8560262142083443753096) (lf 59930430971973) (lf 9482770506746634698944))) (node (node (node (lf 9731907719) (lf 3285391) (lf 9731907719) (lf 9731907719)) (lf 34638307581975) (lf 8855378520966094717072) (lf 132507057823949)) (node (node (lf 5838659603) (lf 116561118134336) (lf 5838659603) (lf 5838659603)) (lf 9298023808194401697964) (lf 1117012018962530504) (lf 1007667)) (node (lf 29140078338053) (lf 1630279) (lf 6510338127) (lf 68727664771132)) (node (lf 3154436111) (lf 3984911095072614285324) (lf 1892455) (lf 3293461))) (node (node (node (lf 113811198713999) (lf 1490998) (lf 113811198713999) (lf 113811198713999)) (lf 2040001) (lf 51132995624981) (lf 62129856897071)) (node (node (lf 102265051635858) (lf 138551887888456) (lf 102265051635858) (lf 102265051635858)) (lf 4228309039) (lf 9224371956933029675162) (lf 2056371)) (node (lf 56628540137479) (lf 113812943986823) (lf 1008928926708973774) (lf 69826371108926)) (node (lf 35737416622097) (lf 7449731143) (lf 8781695141208057757862) (lf 3326251))))) (node (node (node (node (node (lf 155655) (lf 3227955) (lf 155655) (lf 155655)) (lf 11215908654132681342992) (lf 14027448519) (lf 62129454243941)) (node (node (lf 6493974569610265067656) (lf 1835104) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8254890043) (lf 414377900465750036) (lf 13503521126143398363182)) (node (node (lf 51129505521685) (lf 126458065109076) (lf 51129505521685) (lf 51129505521685)) (lf 140200686117047) (lf 68725718605909) (lf 16980582645)) (node (lf 15503646887) (lf 127008023044231) (lf 53332689952801) (lf 140204578824383))) (node (node (node (lf 13221601413) (lf 3260747) (lf 13221601413) (lf 13221601413)) (lf 1466419) (lf 62127843418185) (lf 132506789404873)) (node (node (lf 14161191059) (lf 131951865233436) (lf 14161191059) (lf 14161191059)) (lf 68723570860061) (lf 47834259308566) (lf 1144046262788145326)) (node (node (lf 2214780943) (lf 138553498501216) (lf 2214780943) (lf 2214780943)) (lf 17248559265) (lf 123709890978005) (lf 17114783927)) (node (lf 385069) (lf 110514274869385) (lf 9445746397715736690848) (lf 141304358772929))) (node (node (node (lf 13355786375) (lf 3228003) (lf 13355786375) (lf 13355786375)) (lf 29140480991253) (lf 123709085556937) (lf 68727060930661)) (node (node (lf 99516339626131) (lf 109963377180726) (lf 99516339626131) (lf 99516339626131)) (lf 139100906021045) (lf 119311441764553) (lf 141303419347153)) (node (node (lf 6509830161) (lf 139654889193596) (lf 6509830161) (lf 6509830161)) (lf 125907840344261) (lf 8265136760400524181660) (lf 16980598971)) (node (lf 12684992677) (lf 1695949) (lf 468429893160960036) (lf 3195139))) (node (node (node (lf 13490069641) (lf 3219847) (lf 13490069641) (lf 13490069641)) (lf 12282388647) (lf 6107619411) (lf 139104127590605)) (node (node (lf 47832446984199) (lf 131954281152576) (lf 47832446984199) (lf 47832446984199)) (lf 4362592315) (lf 6241869907) (lf 2023669)) (node (lf 12148121765) (lf 47833655336967) (lf 69825364418639) (lf 9445872513900345131228)) (node (lf 11879702695) (lf 14832738501) (lf 61029808136231) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (lf 16174686383) (lf 14966972615) (lf 62129454243913)) (node (node (lf 7674638256168252833928) (lf 2031736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685107355) (lf 121510330671253) (lf 132507192058063)) (node (node (lf 88521223397525) (lf 139652204838996) (lf 88521223397525) (lf 88521223397525)) (lf 864796144299327662) (lf 68725987057749) (lf 16980549861)) (node (lf 127005875298439) (lf 1035945575865442438) (lf 53332622934048) (lf 9445881521099733975230))) (node (node (node (lf 7231862348606289805445) (lf 3211601) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3959873587) (lf 53331750363153) (lf 15638257865)) (node (node (lf 14161240211) (lf 100067638165556) (lf 14161240211) (lf 14161240211)) (lf 35738221912093) (lf 122610110881943) (lf 62129856946225)) (node (node (lf 4228079639) (lf 136354743648356) (lf 4228079639) (lf 4228079639)) (lf 55530505183301) (lf 121510733455517) (lf 2039929)) (node (lf 1532077) (lf 119311039013061) (lf 194620404039779) (lf 141304224686305))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (lf 29140413874196) (lf 123709085556881) (lf 68727060930605)) (node (node (lf 117108525670533) (lf 125356540198966) (lf 117108525670533) (lf 117108525670533)) (lf 139101174472877) (lf 136903762043081) (lf 9445818464107210014896)) (node (lf 53330676293649) (lf 125908377247941) (lf 53332690034775) (lf 1144052860663316666)) (node (lf 15906218125) (lf 1679437) (lf 130307497435301) (lf 3326211))) (node (node (node (lf 112710479126669) (lf 85771570872336) (lf 112710479126669) (lf 112710479126669)) (lf 16577388711) (lf 14698586323) (lf 1135039063399366828)) (node (node (lf 117657878806662) (lf 116561655005256) (lf 117657878806662) (lf 117657878806662)) (lf 69823350956087) (lf 8255168603) (lf 2007219)) (node (lf 15369412773) (lf 56630151012359) (lf 123710025195735) (lf 9335178535360133824700)) (node (lf 11745419407) (lf 15906480269) (lf 495453140528185382) (lf 3309863)))) (node (node (node (node (lf 2483101701) (lf 3342661) (lf 2483101701) (lf 2483101701)) (lf 11879686289) (lf 16040714383) (lf 66527500738633)) (node (node (lf 3422724115) (lf 100066027552796) (lf 3422724115) (lf 3422724115)) (lf 12550824091) (lf 9002984002601856041108) (lf 132507191861423)) (node (node (lf 8117288054694580748428) (lf 131955757547606) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738356162593) (lf 68725987057693) (lf 16443547829)) (node (lf 1450151) (lf 57729796874311) (lf 123710025212065) (lf 141304359002361))) (node (node (node (lf 4764803079) (lf 3227987) (lf 4764803079) (lf 4764803079)) (lf 12550840499) (lf 101553901283135817486237712) (lf 136904835899593)) (node (node (lf 46731190509587) (lf 117659824472116) (lf 46731190509587) (lf 46731190509587)) (lf 68723570810925) (lf 135804653068439) (lf 508967238281003088)) (node (node (lf 423355958903881742) (lf 136354877866086) (lf 423355958903881742) (lf 423355958903881742)) (lf 55530236715013) (lf 123709890928797) (lf 8523849851)) (node (lf 3288703013) (lf 8560226109437932765320) (lf 59930162520133) (lf 141303956250817))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (lf 1499191) (lf 132505178546321) (lf 13429788193594314162220)) (node (node (lf 954862087049461892) (lf 138550679928886) (lf 954862087049461892) (lf 954862087049461892)) (lf 139100905971869) (lf 136904298930377) (lf 9445818463007429755056)) (node (lf 105563922071696) (lf 954875284611965060) (lf 69825498701911) (lf 68726792364093)) (node (lf 4228259887) (lf 6241755205) (lf 9003056068993060733092) (lf 3326217))) (node (node (node (lf 918828892453707908) (lf 126453501706256) (lf 918828892453707908) (lf 918828892453707908)) (lf 2039991) (lf 14698569875) (lf 1957999)) (node (node (lf 102814874558611) (lf 126457259802696) (lf 102814874558611) (lf 102814874558611)) (lf 4228341815) (lf 14832853147) (lf 2023603)) (node (lf 1026919682631049348) (lf 12027736550504854511622) (lf 140202833862863) (lf 69827176546398)) (node (lf 16040452239) (lf 6376005711) (lf 131407143297191) (lf 3244331)))) (node (node (node (node (lf 4630814725) (lf 3342663) (lf 4630814725) (lf 4630814725)) (lf 12953460881) (lf 62127843434569) (lf 136904835916005)) (node (node (lf 3025491222364862709779) (lf 117658213859356) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35738222026781) (lf 52232641470487) (lf 140203773255855)) (node (node (lf 8117414157133615890572) (lf 125359358771296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738289045536) (lf 68725718491165) (lf 16712130775)) (node (lf 1908901) (lf 468418346611163144) (lf 9445746397716005191888) (lf 141304358969585))) (node (node (node (lf 4765048839) (lf 3293533) (lf 4765048839) (lf 4765048839)) (lf 12550824083) (lf 114912858284177) (lf 16712081641)) (node (node (lf 46732801187861) (lf 131953475846196) (lf 46732801187861) (lf 46732801187861)) (lf 95509714816837451367415836) (lf 9076770979996205891734) (lf 132507192107217)) (node (node (lf 2214830097) (lf 138554572243056) (lf 2214830097) (lf 2214830097)) (lf 11953868503918762827780) (lf 139103053717709) (lf 8523833403)) (node (lf 7315234853) (lf 647245) (lf 57731139018789) (lf 9482770504547611443392))) (node (node (node (lf 13490004103) (lf 3309935) (lf 13490004103) (lf 13490004103)) (lf 34088551858214) (lf 1728595) (lf 132507057823917)) (node (node (lf 47832446984211) (lf 117660629778496) (lf 47832446984211) (lf 47832446984211)) (lf 9298023808194401697948) (lf 1117015867454570696) (lf 811091)) (node (lf 55528894341157) (lf 47834058006599) (lf 8523620447) (lf 68726725247036)) (node (lf 7449468967) (lf 14027432133) (lf 61029942616135) (lf 3326229))) (node (node (node (lf 95667176464518) (lf 1572928) (lf 95667176464518) (lf 95667176464518)) (lf 136352328237236) (lf 51132995510293) (lf 69826572574799)) (node (node (lf 119859250946194) (lf 139651399532616) (lf 119859250946194) (lf 119859250946194)) (lf 69823216672815) (lf 1810525) (lf 1859795)) (node (lf 1324087980348203014) (lf 127008023060679) (lf 1144037465621479630) (lf 141304358985919)) (node (lf 62126769446959) (lf 5302181903) (lf 9076843046387410583718) (lf 3178801))))) (node (node (node (node (node (lf 141838207991812) (lf 3178813) (lf 141838207991812) (lf 141838207991812)) (lf 11216124826914795126800) (lf 14966989007) (lf 66527500755045)) (node (node (lf 7674638247921714299016) (lf 1867876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4501284810151336230938) (lf 50583239688212) (lf 13503584177088541343790)) (node (node (lf 33537319477261) (lf 131955623329876) (lf 33537319477261) (lf 33537319477261)) (lf 140200686117039) (lf 51133398294557) (lf 16712114405)) (node (lf 15503515783) (lf 963883583378350214) (lf 53332555735073) (lf 140203773386943))) (node (node (node (lf 11074183301) (lf 3293515) (lf 11074183301) (lf 11074183301)) (lf 3691421747) (lf 62128917192781) (lf 16175145191)) (node (node (lf 10403111059) (lf 136349911810076) (lf 10403111059) (lf 10403111059)) (lf 35738221977645) (lf 51682885550102) (lf 1144045712428351662)) (node (node (lf 4228128791) (lf 139653010145376) (lf 4228128791) (lf 4228128791)) (lf 9445602264933595480224) (lf 139103322218715) (lf 16577781975)) (node (lf 483375) (lf 119311039013063) (lf 9445746396616225063072) (lf 141304224751857))) (node (node (node (lf 10134610055) (lf 3309923) (lf 10134610055) (lf 10134610055)) (lf 33538661720085) (lf 132505178579145) (lf 62129722662989)) (node (node (lf 117108525670547) (lf 116560447045686) (lf 117108525670547) (lf 117108525670547)) (lf 139100906021021) (lf 136903762043093) (lf 132507057660081)) (node (lf 6510092321) (lf 125908377215173) (lf 9298167940976811278492) (lf 17114816731)) (node (lf 11611185293) (lf 1794253) (lf 486444291670442020) (lf 3227907))) (node (node (node (lf 86321394720901) (lf 3309947) (lf 86321394720901) (lf 86321394720901)) (lf 12819292327) (lf 5839151123) (lf 139104127590573)) (node (node (lf 118209782145171) (lf 136352327729216) (lf 118209782145171) (lf 118209782145171)) (lf 69823350956091) (lf 8255152219) (lf 2056437)) (node (lf 11611185285) (lf 56629748359175) (lf 6376054863) (lf 9445872513900345131196)) (node (lf 12819243183) (lf 15906480325) (lf 495453140528414790) (lf 3326245)))) (node (node (node (node (lf 9798992004) (lf 3178821) (lf 9798992004) (lf 9798992004)) (lf 132504104607919) (lf 16040714439) (lf 66527500755017)) (node (node (lf 1204243) (lf 2064508) (lf 1204243) (lf 1204243)) (lf 16845873339) (lf 9003002018649834406084) (lf 132507192058031)) (node (node (lf 103914654638235) (lf 123159664394326) (lf 103914654638235) (lf 103914654638235)) (lf 1144019871287689390) (lf 53332555767837) (lf 16980549845)) (node (lf 1035927981531652230) (lf 1646665) (lf 436900847076114464) (lf 9445881521099197104318))) (node (node (node (lf 1105927) (lf 3293521) (lf 1105927) (lf 1105927)) (lf 3691405331) (lf 62127843385361) (lf 136905372803301)) (node (node (lf 7748434236364146507923) (lf 105565196386356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723839311917) (lf 119311441649815) (lf 62129856716849)) (node (node (lf 6375563287) (lf 138553766936676) (lf 6375563287) (lf 6375563287)) (lf 42336097181701) (lf 139103053766813) (lf 17249018073)) (node (lf 1532079) (lf 119310502109321) (lf 15504023779) (lf 141304224686273))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (lf 32988905898004) (lf 132505178579089) (lf 68726792429645)) (node (node (lf 117110136348821) (lf 126456051843126) (lf 117110136348821) (lf 117110136348821)) (lf 139101174472861) (lf 123709622493385) (lf 8892402629997261095088)) (node (lf 106113677893777) (lf 117111747289221) (lf 69825498701915) (lf 2072701)) (node (lf 8707709976289488437388) (lf 5436448837) (lf 9003074085041039229124) (lf 3350935))) (node (node (node (lf 112710479093893) (lf 109960827043856) (lf 112710479093893) (lf 112710479093893)) (lf 9076653868811560468630) (lf 14295916691) (lf 1080994217999302828)) (node (node (lf 963870385950048390) (lf 117661166649416) (lf 963870385950048390) (lf 963870385950048390)) (lf 4362592303) (lf 4501428942933745877018) (lf 2056439)) (node (lf 15369281669) (lf 56630687883271) (lf 140202833862875) (lf 9445872510601273245884)) (node (lf 16040452263) (lf 8707854109071898083468) (lf 128108608413863) (lf 3326247)))) (node (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (lf 16174686381) (lf 8781650092566125265038) (lf 66528037642313)) (node (node (lf 5570207763) (lf 105563585773596) (lf 5570207763) (lf 5570207763)) (lf 16845856923) (lf 9003002017000365523092) (lf 140203773452495)) (node (node (lf 8117414157133615939732) (lf 136353804124246) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221944865) (lf 68725718556749) (lf 16443416757)) (node (lf 1368201) (lf 57729796874309) (lf 141302345490649) (lf 141304359002353))) (node (node (node (lf 4764852231) (lf 3277139) (lf 4764852231) (lf 4764852231)) (lf 12148170899) (lf 101553901350691461298487312) (lf 16712016101)) (node (node (lf 46732801122323) (lf 123157382692916) (lf 46732801122323) (lf 46732801122323)) (lf 68723570810909) (lf 9076798002144061571270) (lf 508967238281003056)) (node (node (lf 423372451980984342) (lf 138553901154406) (lf 423372451980984342) (lf 423372451980984342)) (lf 55531042086981) (lf 139103322218701) (lf 8389615707)) (node (lf 4094042157) (lf 8560262138234951729288) (lf 59930162520101) (lf 141303419248833))) (node (node (node (lf 40133315338247) (lf 3211631) (lf 40133315338247) (lf 40133315338247)) (lf 34638307680295) (lf 132506252353681) (lf 13429788191944442740780)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (lf 139100905906333) (lf 1008925627905638600) (lf 1007715)) (node (lf 123158188531868) (lf 1026932878649892996) (lf 6510338135) (lf 68727664902236)) (node (lf 7449485359) (lf 7315497029) (lf 9003074083391570215076) (lf 3178773))) (node (node (node (lf 96216999387271) (lf 1277980) (lf 96216999387271) (lf 96216999387271)) (lf 1581237) (lf 981902380739747986) (lf 69826572574823)) (node (node (lf 120407060603027) (lf 131954818023496) (lf 120407060603027) (lf 120407060603027)) (lf 69823216705591) (lf 16846151899) (lf 2056419)) (node (lf 1368103) (lf 118211393167559) (lf 140202699612375) (lf 69827176546366)) (node (lf 8781505959783715618958) (lf 7449747535) (lf 9076870068535266394310) (lf 3260715)))) (node (node (node (node (lf 10000343173) (lf 3162443) (lf 10000343173) (lf 10000343173)) (lf 16174817457) (lf 62128917192783) (lf 128108608659657)) (node (node (lf 10134659219) (lf 123155772080156) (lf 10134659219) (lf 10134659219)) (lf 68723839311931) (lf 52232641372183) (lf 1144046262788341966)) (node (node (lf 2214813719) (lf 126458870415456) (lf 2214813719) (lf 2214813719)) (lf 35738154827808) (lf 105180088500219139439820828) (lf 16712130743)) (node (lf 1450121) (lf 468418346611146760) (lf 8302034753247350751392) (lf 141304358969569))) (node (node (node (lf 9597689991) (lf 3342685) (lf 9597689991) (lf 9597689991)) (lf 837769598330101906) (lf 132506252353743) (lf 16175145161)) (node (node (lf 46732801122309) (lf 138550545711156) (lf 46732801122309) (lf 46732801122309)) (lf 106115557187741) (lf 9076798002144061472918) (lf 132507192107185)) (node (node (lf 4362346525) (lf 139654083887216) (lf 4362346525) (lf 4362346525)) (lf 11953940561512800755716) (lf 121510330736797) (lf 13946306041455445753914)) (node (lf 7315365933) (lf 745549) (lf 59930162274341) (lf 9482761497348356702400))) (node (node (node (lf 9731907717) (lf 3342703) (lf 9731907717) (lf 9731907717)) (lf 34088551858198) (lf 5839167571) (lf 139104396091597)) (node (node (lf 3691175943) (lf 123158187999296) (lf 3691175943) (lf 3691175943)) (lf 9298023808193998979228) (lf 1117015867454554312) (lf 811059)) (node (lf 55528894275589) (lf 56630151028807) (lf 69825364451415) (lf 141304224653533)) (node (lf 4228243471) (lf 14832771277) (lf 57731273252903) (lf 3178789))) (node (node (node (lf 113261375774854) (lf 1638472) (lf 113261375774854) (lf 113261375774854)) (lf 1531963) (lf 50583239802948) (lf 69826572574767)) (node (node (lf 1286173) (lf 117661971955796) (lf 1286173) (lf 1286173)) (lf 8523341879) (lf 53332555817045) (lf 1859763)) (node (lf 1324114368627269638) (lf 118210990497927) (lf 1843297) (lf 141304358887647)) (node (lf 35737416605713) (lf 7449862223) (lf 9076870068535266164902) (lf 3211569))))) (node (node (node (node (node (lf 1106053) (lf 3277117) (lf 1106053) (lf 1106053)) (lf 12953460911) (lf 16040730831) (lf 57731273498697)) (node (node (lf 7674638256168252850316) (lf 1884262) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819341499) (lf 121510599237843) (lf 13503584176538181550126)) (node (node (lf 51131384602653) (lf 136353669906516) (lf 51131384602653) (lf 51131384602653)) (lf 140200551866551) (lf 68725718605853) (lf 16712114389)) (node (lf 127005875364007) (lf 1035941177416278150) (lf 53332622934096) (lf 9445881521099734106334))) (node (node (node (lf 13221666949) (lf 3342667) (lf 13221666949) (lf 13221666949)) (lf 3959857203) (lf 53331750395921) (lf 136904835915977)) (node (node (lf 12013723795) (lf 138548935098396) (lf 12013723795) (lf 12013723795)) (lf 35738221977629) (lf 423386199232135190) (lf 1974385)) (node (node (lf 6375612439) (lf 126459138850916) (lf 6375612439) (lf 6375612439)) (lf 1613893) (lf 123709890977949) (lf 16577781943)) (node (lf 163831125229612) (lf 128107132035271) (lf 1859683) (lf 141304224751841))) (node (node (node (lf 11208351879) (lf 3342691) (lf 11208351879) (lf 11208351879)) (lf 32988906012708) (lf 114912724066449) (lf 62129722662957)) (node (node (lf 117110136283283) (lf 117659958689846) (lf 117110136283283) (lf 117110136283283)) (lf 139101174472885) (lf 123709622509769) (lf 141303419314353)) (node (lf 35736342732817) (lf 117111478853765) (lf 9298154428528259072156) (lf 17114816699)) (node (lf 15906218149) (lf 1794255) (lf 486445941139210276) (lf 3252619))) (node (node (node (lf 95117487743109) (lf 3342715) (lf 95117487743109) (lf 95117487743109)) (lf 12819292311) (lf 12470404365078758055954) (lf 130307497500845)) (node (node (lf 118209782145159) (lf 138551351017536) (lf 118209782145159) (lf 118209782145159)) (lf 35738356211759) (lf 6241869851) (lf 2007267)) (node (lf 15369347237) (lf 56630687948871) (lf 8523604055) (lf 9445872513900345000124)) (node (lf 16040468655) (lf 13758931085) (lf 495453140528414758) (lf 3211559)))) (node (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (lf 132503030849681) (lf 13893165199) (lf 66528037642341)) (node (node (lf 1543675923) (lf 2080894) (lf 1543675923) (lf 1543675923)) (lf 12819325107) (lf 8117540287063797563540) (lf 140203907735759)) (node (node (lf 86322065875085) (lf 125358687682646) (lf 86322065875085) (lf 86322065875085)) (lf 1581121) (lf 68725987057741) (lf 16980549813)) (node (lf 11879637157) (lf 44535120453701) (lf 53332622835744) (lf 9445881518900173848766))) (node (node (node (lf 1543577607) (lf 3342673) (lf 1543577607) (lf 1543577607)) (lf 11289668611578937106450) (lf 62128917192721) (lf 132506789388489)) (node (node (lf 1220629) (lf 109963242962996) (lf 1220629) (lf 1220629)) (lf 68723839311901) (lf 118211661586583) (lf 62129722695729)) (node (node (lf 6375858203) (lf 139653278580836) (lf 6375858203) (lf 6375858203)) (lf 55531042054213) (lf 123709890928845) (lf 9445854497302812360920)) (node (lf 12483674284) (lf 8560262142083443769540) (lf 15436906723) (lf 141304224555201))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (lf 12148056213) (lf 132506252353737) (lf 68726792429613)) (node (node (lf 117110136283269) (lf 131953610063926) (lf 117110136283269) (lf 117110136283269)) (lf 103915996946589) (lf 136904298930389) (lf 9445818464107209818288)) (node (lf 123705863938193) (lf 125907840311429) (lf 6510338139) (lf 68727732019293)) (node (lf 1433647) (lf 6241787981) (lf 9003074085041039229092) (lf 3178761))) (node (node (node (lf 112711552966797) (lf 117657408552976) (lf 112711552966797) (lf 112711552966797)) (lf 1499317) (lf 14698602707) (lf 1135039063399170220)) (node (node (lf 1269787) (lf 123158724870216) (lf 1269787) (lf 1269787)) (lf 69823350956079) (lf 14967087323) (lf 2023651)) (node (lf 125906229502117) (lf 12027664488512367419398) (lf 123710025162959) (lf 2089087)) (node (lf 12819226767) (lf 1695823) (lf 131407143526599) (lf 3162411)))) (node (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (lf 132504104607917) (lf 1712209) (lf 13282160193960349040712)) (node (node (lf 1812127763) (lf 109961632350236) (lf 1812127763) (lf 1812127763)) (lf 1548349) (lf 9003002018649834291348) (lf 140203773452463)) (node (node (lf 8117414157133615939724) (lf 138552827412566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738289143856) (lf 51132995575837) (lf 17114800375)) (node (lf 1450149) (lf 468418346611163204) (lf 123709890961617) (lf 141304359002337))) (node (node (node (lf 2617434119) (lf 3178845) (lf 2617434119) (lf 2617434119)) (lf 12550856883) (lf 123709085573321) (lf 15638241481)) (node (node (lf 29139004465157) (lf 125356405981236) (lf 29139004465157) (lf 29139004465157)) (lf 68723570745373) (lf 8191327264458147414166) (lf 508967238012370992)) (node (node (lf 423372451980984334) (lf 139653412798566) (lf 423372451980984334) (lf 423372451980984334)) (lf 46734412128261) (lf 123709890863261) (lf 8389615675)) (node (lf 7315267629) (lf 8560262142083443769480) (lf 55531981545509) (lf 9482770506747171700928))) (node (node (node (lf 1188959098322862084) (lf 3244399) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 34638307680279) (lf 8855446076609906966728) (lf 139104396091621)) (node (node (lf 3691175955) (lf 109964048269376) (lf 3691175955) (lf 3691175955)) (lf 7084401006900703232156) (lf 1117015867454570708) (lf 1007699)) (node (lf 1351717) (lf 1026937276964839556) (lf 69825498701903) (lf 68727664902204)) (node (lf 4228243495) (lf 7315628109) (lf 9003074085041038983332) (lf 3227925))) (node (node (node (lf 113809185431687) (lf 1474612) (lf 113809185431687) (lf 113809185431687)) (lf 2039989) (lf 1744981) (lf 62129856897103)) (node (node (lf 120409073885339) (lf 136352864600136) (lf 120409073885339) (lf 120409073885339)) (lf 8523341883) (lf 14967070875) (lf 2056403)) (node (lf 56628540203047) (lf 127007486189767) (lf 140202699579599) (lf 69827176415294)) (node (lf 1450033) (lf 6375989319) (lf 9076870068535266394278) (lf 3309867)))) (node (node (node (node (lf 13221568645) (lf 3195211) (lf 13221568645) (lf 13221568645)) (lf 16174686353) (lf 53331750412305) (lf 15638257893)) (node (node (lf 10403094675) (lf 125354795368476) (lf 10403094675) (lf 10403094675)) (lf 33539064504349) (lf 51682885648454) (lf 1144046262788341934)) (node (node (lf 4228128795) (lf 131956428636256) (lf 4228128795) (lf 4228128795)) (lf 12953575585) (lf 105181121531399715726917660) (lf 17114783975)) (node (lf 1908873) (lf 114912455614661) (lf 9445746397716005191840) (lf 141304358904033))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (lf 1482805) (lf 123709085573265) (lf 16712016073)) (node (node (lf 10182836931262867980292) (lf 139650057355316) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 139101174472891) (lf 9076798001593970114710) (lf 132507192074449)) (node (node (lf 6509830173) (lf 138555109113976) (lf 6509830173) (lf 6509830173)) (lf 11953940565911115702276) (lf 139103053717661) (lf 17114833147)) (node (lf 12685025453) (lf 745551) (lf 486445941139456068) (lf 3162371))) (node (node (node (lf 110510650499205) (lf 3252619) (lf 110510650499205) (lf 110510650499205)) (lf 30239925518358) (lf 6107603027) (lf 139104396091565)) (node (node (lf 5838659591) (lf 125357211287616) (lf 5838659591) (lf 5838659591)) (lf 1564735) (lf 1794139) (lf 679987)) (node (lf 1315079681447600132) (lf 43435608825863) (lf 6376087639) (lf 141304224522429)) (node (lf 7449600047) (lf 15906513101) (lf 61029808365607) (lf 3195173))) (node (node (node (lf 1187857) (lf 1736788) (lf 1187857) (lf 1187857)) (lf 4228358203) (lf 50583239802900) (lf 69826438291535)) (node (node (lf 51131384569883) (lf 123159530176596) (lf 51131384569883) (lf 51131384569883)) (lf 8523341871) (lf 68725987057755) (lf 1728691)) (node (lf 12282355879) (lf 127007083520135) (lf 53332690051153) (lf 141304358887615)) (node (lf 62126769446957) (lf 7449731087) (lf 9076870067985174806694) (lf 3244337))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x4f44a2c2e90631 0x25261b0849e928f 0x252e1b38551093d 0x25364668609119d) (w 0xbf44a7c7330eed 0x254e22e84a092a3 0x25563aa86d708f9 0x255e1808305035d)) (q (w 0x1da24acc6d70eed 0x12d23b4c76d0dca 0x97a3b6c7210aee 0x25424adc5e90dba) (w 0xf8c08c495d8ab6 0x7b4136495f87ce 0xb540d783090f12 0x175a4b0c769058a))) (q (q (w 0x5822e8c5d10dce 0x1efc3e085d78fba 0x1bf42fb4963800a 0x19d43ba49658de6) (w 0x1cc03b808492cf 0x1bdc3c349698792 0x9c1aa496b8de2 0x1d8c24684910cae)) (q (w 0x25b6235870d0e82 0x42e085809f01f1 0x44c08d828b01f5 0x25c636c825c92df) (w 0x1b7c25049738eee 0x25de062800c92eb 0x25e62468491004e 0x15cc4bdc56d0791)))) (q (q (q (w 0x125c374848e92fb 0x1d8c37b8490891f 0x89412e44978e1a 0x1d8a4c0c0e112ff) (w 0x261638689838e7e 0x12e24c3c45d08fd 0x1ccc3ac49898e42 0x26360cc82509317)) (q (w 0x117407085670941 0x12dc37884bc931f 0x12f62b78375096f 0x264606783470925) (w 0x264e0f482650319 0x260e38187931305 0x22ec45e8657116d 0x265e3768762932b))) (q (q (w 0x21fa4ccc5a90bc9 0x266e445887d09a2 0x222c43e84d31105 0x1cfc3cc8766933b) (w 0x237c32b8984933f 0x236447388e911c6 0x268e431881e9343 0x267a4d2c73f0ecd)) (q (w 0x127a4d3c2c70e1e 0x1c0c39749a988ba 0x26b6383872e9357 0x127a4d7c7930e5d) (w 0x1b6c2e149b18db6 0x26d631b88849367 0x21e44dbc27110f5 0x1c940c185fa9373))))) (q (q (q (q (w 0xdec2fd49bb86f6 0x22044dd887c937b 0x21f43158879110e 0xdec25d49bb910e) (w 0x270613c888a937f 0x1ccc3b949c390f6 0x271e36b8772938b 0x9d443d49c9893e)) (q (w 0x27361a0848c9397 0x1dd24e7c45d0901 0x1cfc3b249d18e66 0x2756175877693a7) (w 0x1e5c4d249d78e66 0x276e302891a93b3 0x92a4eec211035d 0x76412d49df844a))) (q (q (w 0xd0424741dd83ba 0x278e16f831a93c3 0x241a4f2c6570ed1 0x22c24f3c7030e1a) (w 0x2092458c70f0e1a 0x69c1e087f7107e 0x27ae050800c93d3 0xfee1fd83ff1391)) (q (w 0x1d9a1ffc37d0019 0x1fe24e4c70f058e 0x12ea3fcc1a70f9a 0x11a424849ed8dd2) (w 0x27c636e85c293df 0x27ce169870f0ecd 0x1de24fac743035d 0x1c3424849f78cea)))) (q (q (q (w 0x14f41e449f98a7e 0xf6c1db49fb8a56 0x19743b449fd876a 0x123a500c54113ff) (w 0x280e1a0853d018a 0x2224502c60f1109 0x60c39385fc940f 0x282e18381ae9413)) (q (w 0x1dda506c6410ed1 0x1d0427c4a0f8e72 0x284e29a859a9423 0x69a50ac6df0901) (w 0xddc1e447f78fee 0xee41db83e3142f 0x14e44f94a198c56 0x287620686a49437))) (q (q (w 0xf2250fc3e50d91 0x102c510c4ef07c6 0x1d8a511c5a30b4a 0x13e24b0c9610dd6) (w 0x1b4a512c47301ea 0x28a632f8a27842a 0x922515c9590941 0xad43ac4a2d854e)) (q (w 0x27ec4bc4a2f8a26 0x28ce11282489463 0x190c3ad4a35856a 0x28e62898758946f) (w 0x123a51dc4f10e01 0x3429e83410196 0x28c4235846d0792 0x28fe29e89e0947b)))))) (q (q (q (q (q (w 0x28862498a210921 0x2212520c2eb04b5 0x1d6c32086430b9e 0x1e6c44688890a26) (w 0x894520888f0f26 0x21d443c8877054e 0x28c40c182770322 0x1c1c4e1846902ea)) (q (w 0xaa44c54a438e56 0x8040a5831c948b 0x29261a285d2948f 0x22223a4c7490e01) (w 0x111c2228869148e 0x270c0ca83410772 0x21dc268872b056a 0x21ec520888e948f))) (q (q (w 0x2234525c7a90f26 0x21dc0ba8225148e 0x29363c8888e948f 0x9cc43c4a4f8aa6) (w 0x13443978a4714a3 0x1b7c1244a478e0e 0x1d04517888c94a7 0xb7c12d4a558e62)) (q (w 0x262c52bc88f0f22 0x13ec294888d056a 0x21dc2688a210922 0x11ac38387010446) (w 0x13bc5208a4c9443 0xd1c43d828f091a 0x2840068279047a 0x88c13188791442)))) (q (q (q (w 0xf242358a550e02 0x21d413b8877148e 0x1c641bb84d1147a 0x17cc2f6804f02ea) (w 0x27aa510c7070be2 0x15142468491004e 0x88c13188791496 0x1c1c0ba857d0e02)) (q (w 0xb7c527426381fa 0x21e4112825b093e 0xd64131845b04e6 0x1c1c397804f02ea) (w 0x21ec3d4888c84c7 0x163a51ec2a7056a 0x5242a98a478852 0x1e9443d888f1112))) (q (q (w 0x1cbc43e87a90f26 0x28e44464a4b8e0e 0x102c13187311496 0x13c24c8385078e) (w 0x98e383872f147a 0x98c44083811485 0x28842f885f3009e 0x17b438c87070e5e)) (q (w 0x290c1c2426390ee 0x17c402782630786 0x17b438c872f1442 0xaa43ac42638e0e) (w 0x1cc439589c31473 0x13ec29f8877111a 0x1c1c02786f712f2 0x21524bcc26310ea))))) (q (q (q (q (w 0x1a0c4d1c3c11346 0xe142348a30947b 0xc9c1cb4a31809e 0x8945208a569487) (w 0x102c4e1818310f2 0x98c43a89791462 0x17cc0ba872b10ee 0x98e38c87071442)) (q (w 0x29044bcc6d913a9 0x9dc1314a318aa6 0x292e178831a84c7 0x28c45284a4d828a) (w 0x96a527c1751463 0x295e43b8a55844a 0xb7c132887904ee 0x1c64527888f0f1e))) (q (q (w 0x1cfc3c34a4f82ea 0x1cb452789c294b3 0x217c3e24a4f8e56 0x297600287f314b7) (w 0x17342e981c70cdd 0xb0c16881ae94bf 0x1452d882094c3 0x60c43c4a5b8782)) (q (w 0x2996112824694c7 0x1702533c85f1041 0x102c5274a698daa 0x98c2628881070a) (w 0x98e2f9804f1442 0x11f2510c553093d 0x22142858a4f865e 0x11743818705111a)))) (q (q (q (w 0x29b622e8a2094d7 0x297c537c32708f9 0x29c643f888d0a16 0x1e6c5388a4f1109) (w 0x22342858a6d111e 0xd6443f8a6b08ba 0x21ec518888e94d7 0xf0c53587a90f26)) (q (w 0x13c0ba8499070a 0xe3413185f10bda 0x5142ad858e9463 0x1e4c44787a910f6) (w 0x1ea63d288890852 0x173a535c6630b99 0xbac52a4a6d8cc6 0x8ec3a1870094e3))) (q (q (w 0x29d636e825a94e7 0x29de16282d5035d 0x1f2a0f5c1eb00f9 0x1d1438047cb8f9a) (w 0x9e40d587b9047a 0x291444747cd8cde 0x1ece3d9879b10f6 0x11bc1a980090f99)) (q (w 0x1f3613b83c914be 0xf9453cc1910ba5 0x173a3e6c57d0f9a 0x21dc3d987cd0322) (w 0x21fc446850b04ee 0x29ee13b88768f9b 0x221430888890f66 0x2234285838d0f9a))))))) (q (q (q (q (q (q (w 0x184444447cd90fe 0x1c1443b88850f66 0x29e444247b38e12 0x1f3253ec327065e) (w 0x21fc446850b0f66 0xd6453e83968f67 0x1b6c2df47cd90fe 0xe5a53fc47d14fb)) (q (w 0x1f343828885065e 0x1ece43f83590f66 0x1ccc3e6c6410ea9 0x1e6c10f888f0d9a) (w 0x10a4215888910d2 0x1c640c187b3082e 0xe042f885f30bda 0x21fc446850b1102))) (q (q (w 0x8dc38047b384c6 0x28c43d487b29503 0x15541ac89a88f53 0x1ea443e837b1102) (w 0x1dda3d4c26310fe 0x1ccc3aa47b38e62 0x2a0e3a087009463 0x1434542c0bb08fd)) (q (w 0x8940ba8a40950f 0x29ec39589c31513 0x21e2531ca63111e 0x1e2416f826504b6) (w 0x1d62132c1750dca 0x2a2e25487870e62 0x2a364428a371111 0xe841d285d30da2)))) (q (q (q (w 0x21dc1548a8b09aa 0x9dc0c881931386 0x142c2f8857d0e56 0x17cc131887f14c6) (w 0x1ea42f687190e5e 0x21e4112826489ab 0x135438488770306 0x17cc3d48a630e32)) (q (w 0x15244d4888084cb 0x1cfc39787870952 0x223226ac3590e06 0x1ea453184d504ca) (w 0x17b438c826310fe 0xcbc24242638be6 0x1356382872e84cb 0x233a2f8c2970649))) (q (q (w 0x9223d4c8cb0c86 0x1642531c2250552 0x19841e44a8b8852 0x2a3e36886cb0806) (w 0x2a4636881c10d91 0x97a549c6e50e5d 0x13143974a95844a 0xaa418c4a978e0e)) (q (w 0x1b2454886709533 0x2a763a381ae9537 0x1d5a54fc2a90639 0x10bc2c74aa18c96) (w 0x2a9620b85909547 0x1f163e387c50009 0xc923e3c7050b99 0x19c2553c1e903c6))))) (q (q (q (q (w 0x2aa636586d107be 0x2552555c6430ea9 0x173c2e98641064e 0x2abe14b8758955b) (w 0x230a3a4c46f0e91 0x1d52558c8cb065e 0x2bc2424ab387aa 0x2ade0c081ae956b)) (q (w 0x2ae619c833111e1 0x92252eca5d034d 0x8ec3804abb8db2 0x2afe2148396957b) (w 0x1e423f9c7f3034d 0x1b5c3aa4ac185be 0x1b643aa4ac388fe 0x2b1e36a85be958b))) (q (q (w 0x6ba410c8210781 0x1d62564c2cf0582 0x2b3623e8acb8dae 0xe5a567c5490f21) (w 0xc2a568c32f0c22 0x10a45684ad38356 0x2b5e33385ce95ab 0x8f256cca150495)) (q (w 0xc9c24240a98152 0x2b6e03e8084847b 0x1dda56ec6650b9d 0x142423e4adf8db2) (w 0x1f043df800495c3 0x1f06286847e8f7f 0x1292571c50d0b15 0x1ccc5554ae581aa)))) (q (q (q (w 0x2b3e3988ace95cf 0x1e22574c2e904c1 0xb7c1304aeb8e7e 0x2bbe22e84a295db) (w 0xe12578c50d1125 0x72416b4af389a2 0x2bc27d849095eb 0x230c52388ce95ef)) (q (w 0x2bee1a885d295f3 0x21a57ec5490b1d 0x1b643ac4aff80d2 0xd442474b018492) (w 0x11b411c87009607 0x2c1e0c188c0960b 0x1c1c3978a9715e5 0x2c26157875a95e7))) (q (q (w 0x22404183e108ad 0x2c2e3d286d088af 0x922586c45d150d 0x2c4615a8b0f8176) (w 0x12e2589c2e914a9 0xacc3ab4b1588d2 0xa2c16c4b178c96 0x2c6615a889485b3)) (q (w 0xb7258dc6d7093d 0x21e216dc2db0356 0x102c3c782df14ae 0x1cbc44184d3070a) (w 0xb7602781750dca 0x21fa52bc7031119 0x80454f49a99352 0x21dc4d4891310de)))))) (q (q (q (q (q (w 0x4e4042887b14ae 0x28641dc85a507ce 0x6ac554897d0886 0xc2c03e87030e0a) (w 0xd64269856d0e5e 0xe1457985490f12 0x65416e87870816 0x64c13b818104f2)) (q (w 0x17cc38c85ed04c6 0xb761318883009e 0x1e1a4d4c2a90ead 0x220c2b884c91526) (w 0x17cc2f6871905ba 0xb76447818304c6 0x220a2f6c4690925 0xb74447879d04c6))) (q (q (w 0x286609c831885bb 0x159c549c2f10eed 0x2c7e28c8758963b 0x14644c34b21856a) (w 0x1b2a592c0bb1647 0x732593c6d107be 0x1b6c2f24b298592 0x1dca596c4a31657)) (q (w 0x146423f4b2f8cea 0x6a40d5830c9663 0x2400380ea861b 0x2cd634b81ae9667) (w 0x12d259bc56f0969 0x12ea59cc46f0ad6 0x1ca40728b3b88e2 0xaf416481ae967b)))) (q (q (q (w 0x2cfe2d485e6857b 0x27a25a0c40d0d45 0x17a25a1c67f0d02 0x16b42fb4b458db6) (w 0x2d262b38950968f 0x1792253c6df094d 0x110c2d24b4b8daa 0x168a5a7c535169b)) (q (w 0x167a5a8c43d0ade 0x1d5a5a9c56b0a4e 0xd642ff4b558c86 0x2d6632185c696af) (w 0x12925a2cb450945 0x130458a4b5b86c2 0x2d7633985f4962b 0x240a5afc6570ec9))) (q (q (w 0x17ea5b0c9050cea 0x1c7c2fd4b638086 0x18bc22786d096cb 0x1f2e3e5800496cf) (w 0x12da5b4c56b096d 0xc245054b6b8ae2 0x2db628c875a9417 0x26225b7c37f076d)) (q (w 0x19d435a4b718ae2 0x2dd62d485e896e7 0x1ccc58e4b7786c2 0x2dee54e878896f3) (w 0x2df62278623076d 0x2dfe02080470105 0x12425c0c42d10d1 0xafc0d74b838a62))))) (q (q (q (q (w 0xd645ae42bf8596 0x2e1605d8b3096bb 0x173a5c3c5ad0be9 0xdfc5be4b898382) (w 0x234c157889296fb 0x1e2c3488a9c9717 0xb7c3c54b8d8f1e 0x2e3e36c873104ba)) (q (w 0x299e1e08a67101d 0x1bd42ea4b91867a 0x1bb43c74b938ec6 0x2cc449d478d8f1a) (w 0x11c0f5478f9146 0x7ae26384bc808f 0x2a225ec71b152d 0x1c2c53640a98526))) (q (q (w 0x29263888a488527 0x2bea536c70b15b9 0x181c5bb4a978e22 0x2ba60708ae895bb) (w 0xfea57dc70b1725 0x1cfc4b043fb8ac6 0x1f263e4800492c3 0x69a002c7c30009)) (q (w 0x1fc40d347c38fde 0x69e3fa81a68fdf 0xf02117c803045d 0x207c1e047f1903a) (w 0x200e41183c08feb 0xf0240ec8250781 0x20cc23343c1904e 0x208e41a8466903f)))) (q (q (q (w 0x16aa233c83108cd 0x211c2d548259086 0x20c642085aa904f 0x1cf22d5c8450b55) (w 0x219439e483390ce 0x1f0e43087c28e7b 0x119a3f8c8610fe1 0x218c3ef446790c2)) (q (w 0x1643180048fbf 0x1fd23f7c8630fdd 0x218c41847f590c6 0x1f5e42f87d69063) (w 0x1fa23f0c85f0fc1 0x217c40747e990be 0x205e42f8816901f 0x207a117c85f045d))) (q (q (w 0x217c412481f90be 0x69e42c81a6904b 0x1f62401c8591005 0x20fc40847d9907e) (w 0x206641f88189023 0x20ea416c83f1059 0x20fc3e44835907e 0x207641f881c8f93)) (q (w 0x1fb23f2c80b0fc9 0x202c3e947ed9016 0x1f6e40587da8fa7 0x2002404c80b1011) (w 0xf144b648019016 0x20ee39189609017 0x260241fc00712d1 0x15cc1e4484185d2)))))))) (q (q (q (q (q (q (q (w 0x21161a3800c9087 0x14c4248848f08da 0xaa445348478e1a 0x89c52e4859854e) (w 0xd141dc485f8452 0xc72430c44f0c5e 0x38412e4863854e 0x1c9c2fd486585d2)) (q (w 0xb5a4b0c18310cf 0x1d8c3698743042a 0x18c438586570ed2 0x196422486c892d3) (w 0x2dde0e4876692db 0xf9437b8b938cda 0x1c34248848f172b 0x26025cbc531092e))) (q (q (w 0xbc418c4b9985fa 0x113c31e83b69737 0x2e7e1538b9a973b 0x2e8631286890d95) (w 0x29643c581f10615 0xd8c3e24ba38e7e 0x2e9625084a508ca 0x2e9e17882e911a9)) (q (w 0x233a5d4c2010635 0x24ba5d5c8cb0c1e 0x23c25d6c8fb0c26 0x230a5d7c60f0c2a) (w 0x23aa5d8c8cb0c26 0x24c25d9c9010c26 0x22425dac6050c1e 0x1d8a5dbc2a9055e)))) (q (q (q (w 0x10f42cd4b939726 0x23e25ddc5731773 0x251a5dec92d0c26 0x60454e4bbf855e) (w 0x2e843c485f70cb6 0x18c42d6871f0d12 0x1a240c185f69783 0x2f0e39186310b5a)) (q (w 0xcea5e2c3270929 0x1b543aa4bc7901a 0x117c52d4bc98b82 0x10a41ce4bcb88c2) (w 0x2f3e50a8248979b 0x1da43b381c113e9 0x2f4639f878a93eb 0xf025e9c54d141d))) (q (q (w 0x1aca5eac41d084a 0x1bdc25d4bd78c8a 0x2f6e2a7858a97b3 0x2f7640e88510ca9) (w 0x9725efc3d50909 0x13f423e4be1845a 0x2f962a6858a97c7 0x1c845e84be789fa)) (q (w 0x2fae27e8bda97d3 0xf225f6c3e90cd9 0x1b7c12e4bef8aea 0x2fce3a1876697e3) (w 0xaec403c1a7100d 0x2f962808be48577 0x1de2039c3e700e5 0x1d9a5fac2fd0ab6))))) (q (q (q (q (w 0xdd43b64bf787d2 0x2fee29d89cc97f3 0x2ff62d486750bc9 0x96a5ffc0650115) (w 0x17c0454c018db2 0x1e645e8405f80ca 0x300e27d847e80cb 0x1dda602c4250b21)) (q (w 0x19d43594c0785ee 0x302e07d81169813 0x2d52606c6430b7d 0x142c5e44c0f8e66) (w 0x8ac3704bc98c86 0x304e39b87589823 0x1c843c842a38546 0x264638a8990982b))) (q (q (w 0x305e0e981d50ee9 0x30660e981d50ef1 0x194a60dc79913a5 0xf4460ec7f1109a) (w 0x300460b4c1f836e 0x20a2600c1d303a2 0x308621988298fe2 0x308e392837b0969)) (q (w 0x6419d87cb1025 0x11a426184b8984b 0x30a63ca8a58984f 0x30ae0e981d104c1) (w 0x29fa616c1b50eb5 0x304a617c64d066a 0xe42f44c31853a 0x7540e88b3e9867)))) (q (q (q (w 0x30de2d485c0986b 0x11fc24283351795 0x30ee1fe85e49873 0xdc6194c3d87ee) (w 0x30fe34486d09867 0x171a620c5a90b7d 0x119a621c3d307ae 0x119e23c84e3012a)) (q (w 0x311612886f90ecd 0x311e172873b0eed 0x31263ca879911c5 0x312447487ad1279) (w 0x239c3d089429893 0x16fa624cc491276 0x1c3c6224c4b87ae 0x31361bd85f4988b))) (q (q (w 0x30ca627c6890c46 0x11a424a4c518b52 0x315614b831898a7 0x155c2c783f50ee5) (w 0x193c0da875698af 0x316e172831898b3 0x31763a785b50dc1 0x3262fcac70ead)) (q (w 0x1d4c2e34c618052 0xa74171831898c7 0x193c5348c5898cb 0x30b60db8c2c98b3) (w 0x1e2c3c886890f79 0x11a426189be98cf 0x33e067800c98d3 0x12da635c0d5096d)))))) (q (q (q (q (q (w 0xf4453f4c6d8a92 0xd646364c6f879a 0x31c642b868298db 0x1dd2639c2ed0635) (w 0xf8c2a24c758e76 0x1a3c52c4c778926 0xb4432f89d298f3 0x1e544d24c7b8e1e)) (q (w 0xf341e8895498fb 0x2074428865098ff 0x320e42e86829903 0x17da642c6410da5) (w 0x316a643c6230d12 0x61c2fb4c5b853a 0x1bd43c84c898d1a 0xdf407384ba9917))) (q (q (w 0x282c3c54c8d8e52 0x31ee39f879518f6 0x11f2647cc4713d1 0x1d0c3b54c9188be) (w 0x25e64bc825c9927 0x32563d089571719 0x85c106895716f5 0x1a245934b7b8f42)) (q (w 0x1e843448b7b0c46 0x130c2348c22992f 0x17d40f681ae9847 0x197c37a87430bf6) (w 0xeda64cc7690ece 0xf8c1aa4c9b86f6 0x1d9264ec4910926 0x1a342fe4c9f8e86)))) (q (q (q (w 0x328e19383989943 0x1bd42fb4ca58926 0x18843cd86890f0e 0x1e1c37a85f4994f) (w 0x1884653868904c6 0xabc3ac4ca78f36 0x155c2a6881c9953 0x2f8e22f8be29957)) (q (w 0x32b623484c50921 0x1ae2657c79b0979 0x13ec2c54cb18c86 0x32d620687909967) (w 0x164265bc50b0b15 0x144c2c54427884e 0x85c10681ae9973 0x32f61ac84be9977))) (q (q (w 0x32fe25f86fb0bf5 0x29fa660c50b11a5 0xf22661c50b0c86 0xf342df4cc586ea) (w 0x33262348990998f 0xc72665c7350ea9 0xd5c1da4ccd855a 0x31c0674ccf93fa)) (q (w 0x25e61758978819f 0x33461db801f075d 0x124a669c357075d 0x7c43504cd5818e) (w 0x33665f48a5919af 0x259a66dc03f0761 0x39c25b4cdd8e66 0x11c40064cdf86fa))))) (q (q (q (q (w 0x338e3478a9a99c3 0x2612672c06b0235 0x1de2673c65d0a76 0x1cba674c55b05e2) (w 0x163a675c7170f36 0x33b620c839707ee 0xc6a639c1f918e5 0x30d418d4cef9856)) (q (w 0x30ee1ae8c3a99e3 0x33ce195864d0b7d 0x30ea67ac3e506a9 0xd741cb4cf78b52) (w 0x30f661e858e99f3 0x214267dc03b06dd 0x33f6328833d1022 0x33fe23f81bd0032))) (q (q (w 0x3406326833512a9 0x682681c7350eb1 0x6340d04d0580a6 0xb9c0bb825a9a0f) (w 0x342e0bc825e9a13 0x34361fa83f10bc9 0xd641cb4c3d987a 0x344642a86849a1f)) (q (w 0x344e31286890d99 0x1d6a68ac5590b1d 0x15d425a4d178c82 0x346e0dd815e9a33) (w 0x17da627c721189d 0x1c5c3b785f505ba 0x3476206838685bb 0x14bc68fc5230791)))) (q (q (q (w 0xe12691c48d1a43 0x3496026840b0962 0x161a693c0a501f5 0x5245714d298852) (w 0x34b636b89489a57 0x168a697c2eb0631 0x19d44e24d31886e 0x34d6205838a9a67)) (q (w 0x1d8a69bc72315d5 0x152424f4d398f56 0x34f632b87629a77 0x2dea69fc64318bd) (w 0xe625bdc71f0d12 0x1045b14d41865e 0x350e32c86d296c7 0x28da6a2c2a91a7d))) (q (q (w 0x19042df4a378552 0x35263cc8aea9a8f 0x352e25c840b070d 0x353633b835d0bc9) (w 0xbc46a7c55b13ed 0x354e2aa89529aa3 0xcf26aac0e112a5 0x22a6abc7bf101a)) (q (w 0x156c5234d5980d2 0x161a6aec13f1ab7 0x5bc2e74d5f8aaa 0x98c2fb4d618cb6) (w 0x15542c742638bea 0x173a6b2c1451ac7 0x16b43e34d678b5a 0x11a425d4d698c36))))))) (q (q (q (q (q (q (w 0xb3429f899e9ad7 0x186c2d682629adb 0x19ec3b94d6f8e32 0x35ce0dd8c1c9ae3) (w 0xd6c1fdc3fb0801 0x1f844104d758cf6 0x11a42464d7782be 0x35ee38b8bd09af3)) (q (w 0x170a6becaa50765 0xd142464d7f865e 0x13044f74d81899a 0x360e298876893df) (w 0x35aa6c2c44f0da5 0x180c2e04d8781ce 0x30b418e4d898b52 0xc8c2ce4d8b855a))) (q (q (w 0xc8e2b784370b36 0x131c6c6c44f0b45 0x1384274847e9b1f 0x19cc16f89d09b23) (w 0x36562d687009b27 0x1ccc3704d978e0a 0x123401384909b33 0x34aa6cec7071b37)) (q (w 0x1a443c64d9f8aa6 0x2a8e0a18aa29b43 0x15546d1c13f0b15 0x113c263859a9b4b) (w 0x32c1a3848e9b4f 0x36ae22a85a09b53 0x17d26d6c2e912fd 0x1c7c34a8daf86ee)))) (q (q (q (w 0x1c7c34487869b63 0x1b6036896e9b67 0x36d62b784370b39 0x36626dbc7251899) (w 0x15cc3c64d99844a 0x28b26ddc68f1b73 0x36fe1128dbd8176 0x1da26e0c7250975)) (q (w 0x1c944df4dc3859a 0x37161668766937f 0x124a6e3c5cb0929 0x14fc3b54dc9868a) (w 0x33446694dcb8e1a 0x113c263865d19a7 0xb2c3b24dcd9b0a 0x373e332870b0e7e))) (q (q (w 0x286a6e8c7e102c1 0xd142e84a1b8e7e 0x37563868b829ba7 0x375e25c840b0975) (w 0x376638d84c50971 0x35ea6edc63919d5 0x1c643974d7b8f26 0x12441f184929bbb)) (q (w 0x31de63b84909bbf 0x2a626f0c2a9048d 0x162a6f1c2e9028a 0x19cc2f24de5828a) (w 0xa54148878a9bcf 0x1c64310872e852b 0x37ae30d8ddc9bd3 0x12e26f6c1510b41))))) (q (q (q (q (w 0x19b26f7c4b5009a 0x51418d4df187ca 0x13146f74df385d2 0x259a6fac71b08d2) (w 0x132c3974df785d6 0x13243d8872e9bf3 0x195c2e74dfb8e36 0x37fe1a985d29bfb)) (q (w 0xd526fbc7331bed 0x1e2a700c6570cba 0x1c5c66bc78719ae 0x381610f86d09c07) (w 0x2fea6e4c7111b91 0x11a42618bfb8e1a 0x382621c83b89c0f 0x2d9269ec70b1a79))) (q (q (w 0x2d961bf85ad030a 0x382e37686f71bdd 0x1b4a706c4430b39 0xd142474e0f843a) (w 0x384e2b8859a9c23 0xc7270ac46d0921 0x195c64f4e17828e 0x38660f286ce993f)) (q (w 0x372270dc1cb0cdd 0x16b42e94e1d88da 0x28462b58a109c3f 0xc5a5afc70b16bd) (w 0x1c346b64e2185d6 0x15b43a284f89adb 0x1014203878c9c47 0x123437b87629c4b)))) (q (q (q (w 0x389e38683db07be 0x17f2714c2fd04b9 0x2a82715c72506f6 0xbac12e4aa1855a) (w 0x1ada717c2251c5b 0x19ba718c201085a 0x11bc6f74e338392 0x2c863998b209c6b)) (q (w 0x1de271bc4fb0b21 0x38e617584b50a92 0x22a71dc0d504b9 0xb4c5af4e3d80d6) (w 0x10e43684e3f8e7e 0x1b4c20386ca9c83 0x39161a283ae9c87 0x391e1ba84390c5e))) (q (q (w 0x1b2a724c1570ba1 0x52418c4e4b8d26 0x393e34786d09c9b 0x1b3a728c3870969) (w 0x51418c4e539c4a 0x35e61a28d789cab 0x173272bc46f0971 0x113c1dc4e598df6)) (q (w 0x1dac32086b89cb7 0x397e3d589e49cbb 0x1d8a730c72904d9 0x1c2c39f86570f2a) (w 0x1a160ed86849cc7 0x3996298870d0919 0x399e29887971309 0x32e22bdc3c50af5)))))) (q (q (q (q (q (w 0x4f45cf4e69827e 0x39b627d876a9cd7 0xd5a63cc57318f1 0x39be1d78cd107ca) (w 0x1e7c1e1843d19c5 0x39c64ba825e99c7 0x12dc25c838319c1 0x1ac0894ce18e4a)) (q (w 0x23c52e4e738a6e 0x96c684825f05c2 0x81e10389dc9ceb 0x29dc346820b0d95) (w 0x1c7c2fa4e778ed2 0x17e439283849cf3 0x13841e04e7b8bee 0x1c946344e7d87ae))) (q (q (w 0x2a063938a8098d3 0x39fe344871f0bf9 0x3a0617a82fb13d1 0x5ea4d6c4cf1359) (w 0x3a0e2f285e903b6 0xe5a742c5ad12c1 0x1924211875507a6 0x35363058d4c9d0f)) (q (w 0x3a2616687ad0ed1 0x324e0d78a771925 0x3a2e05a80bd0f95 0x21a746c50b1599) (w 0x11bc5084e8f8396 0x110c1e44a118a4a 0x18544984e91886e 0x282c69b4e938c1a)))) (q (q (q (w 0x3a564ba825c9a6f 0x1d8c0e48287035d 0x1f2c73e4e978ece 0x1d641248757002e) (w 0x217c1244e99848e 0x35e63888d7890bf 0x3466390846f1a31 0x1d62517c733145d)) (q (w 0x50c2c74e9b8566 0x84c0d04e9d8856 0x3a120b2c05d02ca 0x14bc4e64e858c3e) (w 0x37466e887f2939b 0x1a8274fc1bb0eb5 0x91a750c1f30826 0x128a74fc2b31d3e))) (q (q (w 0x3a8e071825f0076 0x28aa752c3f106e1 0x1cf2753c2eb0aa6 0xbc45154ea9903a) (w 0x4f418c4eab8ace 0x3322757c2af1d5b 0x15242504cc98986 0x61e0c38b469d63)) (q (w 0x11f242bc81710ad 0x271c2504b479cda 0x11a42618dc8938f 0x1a2438f8aea9cdb) (w 0x190414b876a9d67 0x164435c831d09f6 0x3ad6100842f0296 0x3ade38085ef097d))))) (q (q (q (q (w 0xe5a626c5ad1899 0x15243c64eb987aa 0xf941a94ebb8ce6 0x1ccc2a98b2e9d7b) (w 0x1ccc2a987729d7f 0x3b0e28589869d83 0x3282762c6510ead 0x100c73d4ca18302)) (q (w 0x1a245544e7b8bf2 0x10341c24ec78f42 0xd1424a4ec98bee 0x3b244b04ecb8e22) (w 0x39063478e409d93 0xb72766c3df0b99 0x134c3974ecf8d12 0x3b4e14b8a0c9da3))) (q (q (w 0x3b561f581cb0cd9 0x1d9a76bc5091809 0x2bc1264ed98a72 0x1bdc24a4edb852e) (w 0x3b7e29f87669dbb 0x1692770c691057d 0x1ce43704ee3880a 0x3b9e1e785209dcb)) (q (w 0x3ba622784cd0b49 0x315c1f886d71441 0x61e393818698af 0xd4a767c6211d9d) (w 0x197c3b44eeb8052 0x197422486d29ddb 0x1c342608b829ddf 0xb345004b8388d2)))) (q (q (q (w 0x3bce27d8d9a9de3 0x32b270dc3eb1c35 0x11a46ec4cad8e0e 0x373e3cc8dce9bb3) (w 0x35e2759c7951d65 0x1eb47784d798986 0x218626688609de3 0x2dd25ddc79f1775)) (q (w 0x181459f4b758c0a 0x31463028c509deb 0x98a653c71f194d 0x1c446c042638e32) (w 0x389e1ee8e269b03 0x327a6dac4c71b69 0x1c646cb4c9f8e16 0x361e3948d869b2f))) (q (q (w 0x39ca71fc7951c7d 0x130c7234e73829e 0x32863128ca09c8f 0x211a405c5291015) (w 0x180c5fe4847899a 0x30de3028c3697fb 0x340260fc6b1183d 0x5046394d018a2a)) (q (w 0xc8e263832298e7 0x31ea4d0cc491341 0x1c7c64b4c7b8e46 0x33663908cd8992f) (w 0x3162606c60f1819 0x7fc6664c598366 0x35d62b18d74999b 0x319a75bc7251d6d))))))))) (q (q (q (q (q (q (q (q (w 0x1eac6e64c678e3e 0x39de3128e769b9b 0x17e62fc86ef0bf9 0x31ba2fec515185d) (w 0x145463f4c2f879e 0x31fe20d8d7498df 0x35d61da8027199d 0xf0259dc09d1675)) (q (w 0x371a77bc4fd0a12 0x1d9c3b48c450dee 0x371e06682d30a7e 0xeac36886930791) (w 0x19b41aa819b032e 0x12540d7802907ca 0x1d0c3a081c70922 0x27cc62287690dee))) (q (q (w 0x1c3429f80cd05a6 0x66e76a811a8053 0x209c3704c458ed2 0xd8406d82570f96) (w 0x127c250894f06c6 0x11f422e832f0662 0x574125425788ba 0x3bee3cb8a589df3)) (q (w 0x27ca6d5c79f1b55 0x214277ec7410a5a 0xf943b4482d905a 0x3c061f18eea9dff) (w 0x167c2d0844f09b1 0x9fc140825a9e07 0x74c53a85e69e0b 0xd842f24a7583aa)))) (q (q (q (w 0x2f12784c5a91e0f 0x2f1624f839708b6 0xb4632f82d10ed1 0x3c2e22784cd0b35) (w 0x11fa786c7991b85 0xd842514f0f8db6 0x3c4e32285be9e23 0x124278ac6db0656)) (q (w 0x33c24a8f178742 0x1c8423784be9e33 0x36c116825e9e37 0x1454559847c9e3b) (w 0x1efc3ea80be9e3f 0x3c8e1aa84949e43 0x3c962ad85551231 0x2ebc494861311e9))) (q (q (w 0x3c9e34b85f8975f 0x28aa794c6431b11 0x3cae070856705fa 0x21aa534ca6916a9) (w 0x17fa435c13f0286 0x194a59ac71f166a 0x1b6c2e185bf0376 0x3b8e771859e8ca7)) (q (w 0x3c82796c79314b1 0x2f2a797c0db01c6 0x192423f84850662 0x14dc2d04f318ea6) (w 0x76c35b4f338892 0x1b5c6b84f3583a2 0x3cde2608e649ae3 0x1acc35b81b717b9))))) (q (q (q (q (w 0x208e274882297bb 0x12da79cc2ad0eb1 0x27a279dc03f0086 0x170c2e083d50c8e) (w 0x1c941bd8b389e7b 0x1ce42ae87729e7f 0x3d0e4b887749e83 0x27a27a2c81b06e1)) (q (w 0xf227a3c55d0ac6 0x12527a4c44b087e 0x162a7a5c6e70df6 0x26aa7a6c58f079e) (w 0x27a24d5c71b0f4a 0x13144404f4f8832 0x1fac0be4f519116 0x18144664f538f92))) (q (q (w 0x200c41c4f559196 0x31327accee71eaf 0xbc472a4c4d8c3a 0x3d760fe89e89eb7) (w 0x3d4443f4f5f9842 0x187c2fb4f618e56 0xf027b1c5ad0306 0x1f243f14f659d16)) (q (w 0x1fcc3f4817a9ecf 0x3cb638b8f2c82f7 0x1ada7b4c5630ef1 0x13947544f6b8852) (w 0x35fa61cc6e11872 0x11143644ea98b52 0x14b41e44f6d8cba 0x52465c4f6f8a82)))) (q (q (q (w 0x3dce2148b909ee3 0x21d27bac14d0649 0xc3c4e54f779ada 0xc0c4c088789ef3) (w 0xbec52a4f7b85be 0x39425c4f7d82ee 0x3bfa7bfc4710e52 0x3b846a44eff87c6)) (q (w 0x190c2ea88849dc3 0x175637e86eb0c82 0x2e064448b8110f9 0x3e060e581c90235) (w 0x14727c1cab70bf1 0x258a7c2c7f1106e 0x258e1238249002e 0x100c1c3868908b1))) (q (q (w 0x7240e083249f0f 0x27440ed8a549f13 0x14542818e8113d2 0x1aca7c5c2b30542) (w 0x3e3633d877307e6 0x3e3e2b1835b093d 0xd841b18e8b104d 0x6a40d682d69f23)) (q (w 0x3e560ad82469f27 0x3e5e0c283830bf5 0x23c7904f998e4a 0x15442a588209f37) (w 0x3e7e0ea86829f3b 0x3e8628c80bb1601 0x296a7d1ca0b0f21 0x142c6f24fa58652)))))) (q (q (q (q (q (w 0x123c00e83b09f4f 0x5d42fb4fa9868e 0x3eb63938f629f57 0x277a7d7c0430709) (w 0x18642fb4fb1815e 0x3ed630f85ce9f67 0x3ede410881706e1 0x95e399855304ad)) (q (w 0x1dd44a785611685 0x8f611e85d09f73 0x27a27ddc64b13d1 0xd841cb4fbd89c2) (w 0x3f0638f87889f7f 0x2b927a2c7cb1e89 0x1282572c26d06b2 0x1c7c6a44fc381b6))) (q (q (w 0x3f1e09e8a4a9f8b 0x3f26013809f0019 0x3cda7e5cadf04b5 0x11a46cd4f3788d2) (w 0x291a7e6c5310e1a 0x13ec23e4fcf828a 0x3f4e0cb85ce9fa3 0x3f560dc81bd0b81)) (q (w 0x1fe27ebc2a9062d 0x39427ecc299054a 0x38c5a24fdb9bde 0x1f843f94b4586da) (w 0x140c3aa4fdd82be 0x1fe442e4fdf8e6a 0x3f8e2668b9c9fc3 0x1d5a7f2c67913d1)))) (q (q (q (w 0xbac3bc4fe78e66 0x3fae22d847e9fd3 0x9327f6c4ff1685 0x1b6c7834fef82ae) (w 0x154c2c34ff19292 0x27a27fac4291fe7 0xe1a7fbc6470c8a 0xcbc2404ff98092)) (q (w 0x170c68d85be9ff7 0x3ff611382469a37 0x3ffe2ab867f0ee5 0x3242800cc510f91) (w 0x401619790038a06 0xd84231855d093d 0x40263e1884ca00f 0x1642414c8290869))) (q (q (w 0x402e210832b1896 0x1fe2806c2e518e9 0x11442ce500f83b6 0x1cd42708754a023) (w 0x1cdc1508756a027 0x405e2de8246a02b 0x1f1280cc1b513d1 0xcbc606501b8022)) (q (w 0x7fc18b501d8b52 0x1aca810c2ad203f 0x409635b9023836e 0xe5a813c327139d) (w 0x14242c850298656 0x40b601d87caa057 0x1ae2817c7ef0fcd 0xf3c3595031879e))))) (q (q (q (q (w 0xe5a819c6490eaa 0x5f281ac3f307ee 0x40cc4f4502fa05e 0xbbc17287f6a06f) (w 0x40ee5a58966a073 0x25e62b380e112f1 0x370a78fc45d1e3d 0x2c0a81ec7af0a72)) (q (w 0x1b542f34b038196 0x41061fa89e8a07f 0x1554070897510c9 0x109e2878426a087) (w 0x1fca822c0e30f89 0x5e45a2504785c2 0x75c0ef85e6968b 0x328e0298ca2a093))) (q (q (w 0x412e639841f13d1 0x26ca826c1bd0d71 0x1b7c54349b3865e 0x5d452a504f9b7a) (w 0x5cc0d0505185be 0x415605e87c4a0a7 0x415e1fe83f30d6d 0x50443484511ab1)) (q (w 0xc5a6acc1391106 0x2c7a82cc31b0202 0x1e5c5e84b1f855e 0x417681c8f68a0b7) (w 0x3b663d582d31db1 0x312e19a8c4b08f9 0x158c24f83f91389 0x200c41c851ea0bf)))) (q (q (q (w 0x20e61df851e9007 0x340a830cea5093d 0x13f441050638a06 0x127c7a6858b07e2) (w 0x1d5a832c45d0b1e 0x3c0c62250678c9e 0x41a60a887af0a72 0x41ae3b587310ee5)) (q (w 0x3b1642687371d89 0xc92836c7370ead 0xbac3ba506f83ee 0x41ce10086b8a0e3) (w 0x41a2403c8070571 0x10dc1e45069859a 0x167c331874109b2 0xb3438587670b42))) (q (q (w 0x5443d78539207a 0xa940ad824ca0eb 0x419e1569066a0ef 0x21d444687971435) (w 0x286e43b8883111e 0x41e6311844f075d 0x41ee32b862f0da5 0x296a836c29d20d9)) (q (w 0x21da83ec33106b6 0x62c2fd4f799ef2 0x42063118e7ea0ff 0x420e1f883f90d65) (w 0x301a842c1db0fe5 0x1ce41e04c078e76 0x421e3bc877707f2 0x1de439c83f91005))))))) (q (q (q (q (q (q (w 0x3e4477250898eee 0x1174197832920fa 0x19f43bc4ee5816a 0xfc4092858e9f23) (w 0x9fc3bb508ba10e 0x422c77b508d8e76 0x16b473c508b8a12 0x16aa847c6190d12)) (q (w 0x1c8c1365091903a 0x42561eb8654a127 0x425e28a85031041 0x426632b862f0ba1) (w 0x1fca7fec2a11ff9 0x20e284dc2e305da 0x76409b48398776 0x474142413783ae))) (q (q (w 0xf4c6ab41d9824a 0x20ca84ec47f0902 0x267a141c4e50506 0x427e44682bf0e16) (w 0x22ea850c3d50eb5 0x22fc45b88bd1cc6 0x1e5c3ca891ea147 0xa5c7f78afaa14b)) (q (w 0x41f257dc65713ca 0x3a2a83ec32906c6 0x41f41e084a301be 0x157c05a845d0652) (w 0x1eb446e50a78aca 0x41d444250a98f56 0x1f14427507590ea 0xf341ea86b8909f)))) (q (q (q (w 0x2f482b90a71722 0xf5c81850ab8abe 0x40c682b84e11006 0x42b6391830300c9) (w 0x2492857c0df0945 0x1e5c46e50b18f5e 0x42c447450b38f32 0x41d444150b1a166)) (q (w 0x42ce06d809aa0eb 0x174a85ac0db0945 0x1a247e050b78e16 0x42ee5a185eaa173) (w 0x1c7c2d686891f65 0x2f48538b909f67 0x3a2c2b283c0a14f 0x220c7818888a17b))) (q (q (w 0x2e441b190ae9e07 0x1bd42e650af8002 0x1c7c34b8efaa17f 0x430e30c85cca183) (w 0xe725f0c0db17c1 0x40c18c50c58022 0x16b486150c78212 0x304639b8c10a187)) (q (w 0x1f6c788808f017d 0x432600c83c11722 0x3c0a865c2e70fed 0x3c0e44788890f3e) (w 0xeba866c2f313d1 0x149c1e450cf8c56 0x22247818f330d1e 0x3d9423f50d19106))))) (q (q (q (q (w 0x26e41128ea30bfa 0x157c22e888d10ee 0x3a8a869c9cb0aca 0x435e74590d5844a) (w 0x3dce2c88ed71ee5 0x73c39b83d51f75 0xa5c15e87590eb6 0x436e32d8956a1b3)) (q (w 0x874318878d0d96 0x5443d1888921a2 0x3dec19250d19106 0x157c85590d903ee) (w 0x544868847d0aca 0x21dc3d180bb10ea 0x11dc44688851106 0x15542a4872b0932))) (q (q (w 0x434c13a845d111e 0x59c32d85cea157 0x42ac4c350d18c62 0x59c32d85d0a157) (w 0xbc1cd50d38c62 0x42ae855887aa1b3 0x2ec441906910e9 0x126423b80af1ef2)) (q (w 0x261c2d885490e56 0x3de2834d0ab0aaa 0x11fc23b90750176 0x1cac22e84990aaa) (w 0x21ec83490ab0a92 0x1bcc1198ba2a0d3 0x3bec35d8c44a0eb 0x1d9c3b486e30e16)))) (q (q (q (w 0x435a622c5a10e7e 0x30cc74150ab88ba 0x1cf4327875a9d07 0x17843fb90c90dc2) (w 0xb9c170831102fa 0xc1168be11e3a 0x20743eb87e9017e 0x642a585511f3a)) (q (w 0x16f40b0473d8292 0x435e154875aa193 0x91a86ec8ab11a6 0x28e443b50df8db2) (w 0x2efc4464a39911a 0x21e41748be1017e 0x2fa870c3c10fb6 0xba45df87db17c2))) (q (q (w 0xb9c13047db8782 0x3c843ea803b0f86 0x1fe441340bf817e 0x1b8417385b30bc2) (w 0x2fc0498be11e3a 0x3ce41578f2f0946 0x1f6c275901320c6 0x2f8481684a2817f)) (q (w 0xf0417480e115d2 0x3c7c36c886489d7 0x41a42b290e08b67 0x261c22e847d0032) (w 0x2fa3edc23f0abe 0x1bf42e940bf8aca 0x1c4c31b829704a2 0x232c461875b02d6)))))) (q (q (q (q (q (w 0xcd419483d50b66 0x261c05790690fb6 0x1f6e22e847d064e 0x223270fc61f1c3d) (w 0x187c46647db8fb6 0xfdc1fe85d10bca 0x55c2de90a71196 0x418c36c86d5048e)) (q (w 0x437415486410eb2 0x11f4193847f1156 0x3ce622e90690fb6 0x3a7c12385bd12c5) (w 0x435411290d70552 0x117423e847f016a 0x11f400c8f39017e 0x41a4618845d08fe))) (q (q (w 0xf542d990dc817f 0x41a43ed847d017e 0x6cc18b40bf88ba 0x5f22d9c24712c6) (w 0xa943fb45e18bc2 0x2fc44647db8532 0xaa480b40bf84de 0x28e443b86d921ae)) (q (w 0x2fc834847d1e73 0x187c443501788ba 0xff40ab85e50ba2 0x429c320824707ee) (w 0x1b6436a90d70552 0x261c51c8877110a 0x1174834847d064e 0x21da80bd017017e)))) (q (q (q (w 0x11f480b83d521ae 0x157c05f906908ba 0x405e86f8758817f 0x2fc446502d8b7a) (w 0x429e29a83c8817f 0x2f4434b86951d2e 0x13aa86ec71f1df6 0xcd400c85650abe)) (q (w 0x1174834847f08fa 0xec5768bd0a1c3 0x2bb64438f450e3e 0x43763cb873f21b9) (w 0x1ae2870d0e110f1 0x88c1ea825d0626 0xb4c25182510e7a 0x5242c188751e5e))) (q (q (w 0x2fc387823f1ee6 0x2bc870888502d6 0x21e423e847f0032 0x41a42a5855108ba) (w 0x18c432b85d08e7b 0x1acc2f18ae89ee7 0x41f41e683d515da 0x11fc00c854909d6)) (q (w 0x1e5c834845d08fa 0x127444780bf1106 0xdb47888d5689d7 0xef426f90dd110e) (w 0x2fc2a4849d09d6 0x11f423f8019111e 0xf22275c88308ba 0x3842514aed8cc6))))) (q (q (q (q (w 0x286c059870f09d6 0xc9c7b988890e7a 0x4384442816b08fa 0x11fc11f80bf0e9a) (w 0x1952275c45d10f2 0x1acc0ff80e3109e 0xfcc1fe90570946 0x2cc27583bb07ee)) (q (w 0x3dcc444873d1436 0x11fc23e8019064e 0x117443c888502d6 0x8fc05f874d20d2) (w 0x170a1ddc26f21c2 0x2ec43b44eb8b52 0x260443b473d90ea 0xeec43c884f85d2))) (q (q (w 0x29dc7764d57a0d2 0x220c44485391416 0x2f44184847f0e7a 0x3bb6391845d214a) (w 0x4e40a78ba910d1 0xc2453b8c45214b 0x14e43cb8bd105be 0x261c057873d1106)) (q (w 0x3612776c7231dda 0x155477650e18c7a 0xeec05f90690a92 0x27a205fc88f1aae) (w 0xc640fc81fd053a 0x21ec43482e90636 0xeee09c8151029e 0x76c18b87530d69)))) (q (q (q (w 0x408411589e91856 0x272c174886515d2 0x38444183bb1e06 0x1cac24c847710f2) (w 0x14542b284fb0a92 0x223443a80bf09c2 0xeec28c888c8777 0x155450d43bb817e)) (q (w 0x4f462a4c2b8e9a 0x21ec6abc9d905d2 0x269c43c8c2b1106 0x2fc27d83bb0e1e) (w 0x5ac70f43bb8aaa 0x1f8484b4c2b8e26 0x438e0a08868a0d3 0xeee43b826f0775))) (q (q (w 0x31163cb8a771889 0x28cc17c82b32199 0x43961e090ab1302 0x439e1058215035d) (w 0x30e2874c5551105 0x1f1411482490532 0x30e624083390b52 0x89c0d982ed13d1)) (q (w 0x36f4126831d0632 0x43ae09e82a70176 0xc7443482ed1eb9 0x4e40a78c650632) (w 0xdb474288869ebb 0x37c44284a306b2 0x117423d90bd1a8a 0x42f628a887909c2)))))))) (q (q (q (q (q (q (q (w 0x6c5aa90af0f89 0x92412686d90452 0x3d7478190bd0902 0x11dc28a90970552) (w 0x1524395845d0932 0x15f405f84e109f6 0x43a44dc88750aca 0x2ea44444f038776)) (q (w 0x4e40a7865f10d2 0x2bc53b8c450ed2 0x120416f83091416 0x22341e9879717a2) (w 0x26e43918f031006 0x11742b2887510f2 0x2fc27084fb0a92 0x21ea622d0e90afa))) (q (q (w 0x3c0e43c888d215a 0x146428b856521d6 0x2fc2708549188a 0x15948724c458776) (w 0x311405f851509c2 0x17843704f5d8776 0x42ac00288330fce 0xf4c24080bd016a)) (q (w 0x97c25182f905e6 0x159407089811006 0x15f405f84e11eba 0x89422e90d521d2) (w 0x5822f0c3bb188a 0x20cc3ee86e10b6e 0xac485987cb0f7e 0x120400d829f01fe)))) (q (q (q (w 0x2ec28c89df0492 0x311486a82250bc2 0x2fc270845d0776 0x3de443d40bf911e) (w 0xeee137887881ff 0x30e44da45e190ee 0xe3c43e8fb7075e 0x3bdc74589cf064e)) (q (w 0x163c832841707e2 0x11dc395849909ae 0x117424f83590afa 0x37940a2850909fa) (w 0x254c22e849f0072 0x2fc2f089b91f4e 0xf02419c0bf1aaa 0xd41b4813301e2))) (q (q (w 0x4ce2068786806b 0x2f4457584110af1 0x30e632f883a936b 0x1f2c2db82830dc1) (w 0x1b4c0f38a608507 0x19742228f6d0eca 0x1a443674c458e1e 0xf741618a6121ce)) (q (w 0x1cfc32e87630eca 0x3be41414f5d8e1e 0xa0e240824b0492 0x3aca61cc7951871) (w 0x13b2828d08120a2 0x35542f050658e6a 0x7dc4f150ad817e 0x113c31e86d0a15f))))) (q (q (q (q (w 0x42f64198882a167 0x4272872d09b0631 0x6c83e87570b7a 0x93424086d90452) (w 0x43a6831845d0492 0x1fda7cac2a51f29 0x26e2875c9630532 0x258a876c0bf1aaa)) (q (w 0x11f479c8a390db2 0x28e6154874d047e 0xd6c43e80631ab1 0x7dc4348a39212e) (w 0x426c18c83170282 0x11745c288750362 0xaa487480bd0f8a 0x41f41ea833c9473))) (q (q (w 0x117423e8f3921ae 0xaa4831874d047e 0x258437e90929ab3 0x21f444381830c56) (w 0x356484b835b06ce 0x1f144098a391416 0x21e404780bd1d16 0xd6406a82a921d2)) (q (w 0x804218435b8072 0x1ad452790830d66 0x34dc44488850ce6 0xf2c334865d0cc6) (w 0x3bb42b9856d0792 0x10c6320879708ba 0x3e0484d90a51111 0x1e5c41d81b11872)))) (q (q (q (w 0xa143fb48138a72 0x7ec12282432136 0x139c35a85c703fe 0x147c444888509ca) (w 0xf241e5865d0cc6 0x2f4433985730ada 0x11ec4098a0b1a6e 0x1e5c41d86410862)) (q (w 0x20bc41e87230a72 0x1cf444687c90f8a 0x2ec05e8e8b10f2 0x42f411f80af011e) (w 0x127c1ad803901aa 0x43b405f895308ba 0x221a218c833215a 0x19cc0ba81830bce))) (q (q (w 0x1c8c5058d3704da 0xc5a409c6dd0446 0x9043fb909b03f6 0xce42e087c90f8a) (w 0x30e43328889110a 0x1b7411388130362 0x2762417c83b0c82 0xa0c14b88850e16)) (q (w 0x223423f84fb0492 0x6c3e290e48507 0x21d4153813d049a 0xa0c409882f0362) (w 0x21e4446879701b2 0xd6c01c80d5217a 0x20cc05f8953093e 0x10c4240847f09f6)))))) (q (q (q (q (q (w 0x355485690ed08ba 0x7f484d40bf817e 0x1f6c0a0831d0632 0x85436541fd98e6) (w 0x223a141c6250d12 0x143445440bf817e 0x10c60fd831a86b7 0x75c0be481385ce)) (q (w 0x20ce78e8be1105f 0x22dc4ca86310d95 0xcc47d2483b9176 0x26563f6817c916f) (w 0x1a0c24084232189 0x206442e833706e2 0x1fac3f687f5000a 0x178c0ed817d0fce))) (q (q (w 0x1de47e5873907f2 0xe417589d501b6 0x2fc4a9845d093e 0x28e60d9831c866f) (w 0x221261cc567017d 0x3bb64438d599d0a 0xe6279cc67d0ee9 0x3e961b184a3005e)) (q (w 0xeea83ec5a91895 0xcde07f8c39066e 0x17c04581c502e5 0xcdc43b405f8342) (w 0xcde0dd8246838b 0x274284dc6ab062d 0x3e7c18b50a5a072 0x114402f4f9f8eea)))) (q (q (q (w 0x10f42d0405f80c6 0xc5a85ec7ab215b 0x6c86450c5982e 0xaa43ab824d0376) (w 0x439633e86b4a193 0x2d405e87c5212d 0x26e2874c48108fa 0x11ec84b87e12192)) (q (w 0x27141fc90e90e66 0x432622e849f0072 0x423405a80bd14b9 0x43244c5847f1d36) (w 0x127c4e2803903be 0x1174399894f12a6 0x3a6e61c81c5017e 0xdc4152868121d5))) (q (q (w 0xf3c625839d0b66 0x1b543bc908700ae 0x2c7417881fd0db2 0x205441b887b1072) (w 0x1f143e582710fa2 0xe400287bf0f92 0x127c05a80bb017a 0x2fc22e89530902)) (q (w 0x15f474d8c39038a 0xe43e5908a9073 0x120424f80b5017a 0x71405f845d12a6) (w 0x20e443c508b9872 0x42fa41cd08b1106 0x34f431886570e16 0xf4c1789088a117))))) (q (q (q (q (w 0x71405f8e6b0afa 0x26dc61c845d093e 0x2212844c8391d36 0x432644688892116) (w 0x5d40c18ef5110d 0x40e45a187789deb 0x43a41528f5aa1d3 0xd9c1e98803103a)) (q (w 0xd641b08eeca1d3 0x3bb6197845d093e 0x3edc875c3f11ac9 0x39ac44184fd21d2) (w 0x127c01c83d3188e 0x3bb44db895308ba 0x3a6c84481c51072 0x20e643c80bf1872))) (q (q (w 0x421c36c812b09d9 0xca47c78ee5116e 0xe474580b508fa 0x4ae22e847f093e) (w 0x18c44286370765 0x421c434833508a2 0xc9c4db82f103fa 0x37944dc41fd86b2)) (q (w 0x4ac43e81fd1106 0xe474587c50f92 0x2d405e847d093e 0x30e405f8953130e) (w 0x21e422e81c51072 0x7f61e783968257 0x4ac0e28b99017d 0x4ae5a085f6817f)))) (q (q (q (w 0xaa0e2c3091d2d 0x20e62e883cf9c36 0x26924c3c3d31005 0x59c53649a58f26) (w 0x30e634685f694db 0x37926a9c0e11aa5 0x1a4c3674e9b8aaa 0x3b9653087610416)) (q (w 0x34f2776c3d1072d 0x19d45a550878f56 0x195c31885cea113 0x43b633281aea1d3) (w 0x35d6315837f1ae9 0x95a877cac71555 0x1a5c16e42578a16 0x3af42e750f18c52))) (q (q (w 0x43d601d8f44a1e7 0x3af287bc1b30d69 0x3af62e985cf004e 0x179a87cd07d0781) (w 0x43f633c90fb82ee 0xf227ddc6491f75 0x440629390ff8a6e 0x2f72881c6d51e79)) (q (w 0x76c3ba4bdd8ce6 0x441e79a8f52a20b 0x1ad2884c98f11a1 0x222a885c6b907ea) (w 0x11f2886c0bf04ee 0x1e74397510f88ba 0x7c453b51118e2e 0x44560b68352a227))))))) (q (q (q (q (q (q (w 0x3b92886d10d10ed 0x1c7c77d4ee5887a 0xd0c2e851178d2a 0x1a4455451198cb2) (w 0x20ea554c2bd0592 0xb1453b90e70d22 0x429a41dc6a70e9a 0xbbc862511b8a4a)) (q (w 0xcbc5638b54a18b 0x2aec4d4511d8c86 0x439288fc2a91577 0xda424f50e583f6) (w 0x439442f8f4713d2 0x127a1b4c249044e 0x100c1c5512186b2 0x17e2891c3b50772))) (q (q (w 0x1a541c251258ce6 0x5b41a485d0a24f 0x2e240d051298c6e 0xf3c8944b8982ce) (w 0x2f3a1e7c16d0692 0x1bbc2e9512b8036 0xfdc87a512d8dc6 0x1174251895304be)) (q (w 0xe6401885e8a1eb 0x105c0fb86b6a25f 0x145428189e8a263 0x44d600d8480a267) (w 0x270a804d0090ca1 0x2fc4455137817e 0x41868308586a273 0x1b4a89dc4490b49)))) (q (q (q (w 0x9cc89c513d888a 0x21ec0708e2ea27f 0x36362698d8ca283 0x44328a1c84110f1) (w 0x44fc4e188791082 0x146443a510d817e 0x45160ad89e8a27f 0x296a8a3c7e91f39)) (q (w 0x297252dc36d06ce 0xd64892514982f2 0x157439c8b2ea24b 0x92c89a909ca297) (w 0x44d60a58ba8a13b 0xf025b2c63716c9 0xa940b0514d8846 0x6ba8a7c2490496))) (q (q (w 0x1f42104c2130412 0x261c23f51518fbe 0x20d482e51538902 0x147e4c3851f0cf6) (w 0x276241ac2e12195 0x43a24c3c53914ee 0x417638590870dea 0x3eb2865c2f113ed)) (q (w 0xa5c08d51558d2a 0x29dc8738e4aa2af 0x439c7215159858a 0x18c432b9159193e) (w 0x456622483c89c87 0x25a43a0915b887a 0x6e44034969a10e 0x457e17589f6a2bb))))) (q (q (q (q (w 0x45860ab83271c3d 0x32666508a771931 0xd5a8b1c4231005 0x6640ce90e91dde) (w 0x113c5ce8cd1075e 0x459e53b8766a2cb 0x45a644189870e79 0x437486085251d2d)) (q (w 0x21f286ec73f17a2 0x55c2e9516b8c7e 0x45be39589c2a2db 0x255a8b8c6dd0bc9) (w 0x45d63c591739b9e 0x1cfc3c4841117a1 0x3b463198ed0a2ef 0x255a8bcc68b0bf1))) (q (q (w 0x1d043b3517b8cbe 0x3acc32f8a0aa2fb 0x460634586d0a2ff 0x440a8c1c68b0d91) (w 0x1de43bb867d0cf6 0x45ec3655103980e 0x45ee5bd86891d66 0x46161a481710ba5)) (q (w 0x21e28c3c98f1371 0x2bb44e95189931e 0x1a5c84f82bf09de 0x255c5e88fc522ee) (w 0x183c442870b1b9e 0x223c38f917b1112 0x18043a68887230e 0x206a6e7c9c3226e)))) (q (q (q (w 0x117423f90611d16 0xf2421c86d2a0c3 0x17343a08cbb0686 0x37f63858dfca26f) (w 0x3fbe1938fef0ba5 0x2d7c64f86f5226d 0x3f1289bc6570e16 0x1a5c2fb518b8d2e)) (q (w 0x1e648c3888ea31b 0x5b470f4dcf9b9e 0x3c946aa51878692 0x44dc442518f8932) (w 0x18048c8c87d1112 0x1eb44445193817e 0x2fc30486052326 0x21d28c9cdcf1386))) (q (q (w 0x26e48cac225161e 0x21dc8c982cd052e 0x2fa8c9d193058e 0x373c8c989c30c1a) (w 0x4ae09585fa9b9f 0x462a8c9c3770bf1 0x462e15f82cb12ae 0x41ea89bc62f226d)) (q (w 0x16ec4e7507b889e 0x42ca2ddc0bf13be 0x182449351978d1a 0x13ec57d51999252) (w 0x1b2c34682be95f7 0x327e64f8cbaa337 0x32ee4e7916113bd 0xa0a8b0c37722f1)))))) (q (q (q (q (q (w 0x2adc8c642838cbe 0x29aa8bcc71f035e 0x10e48c04a6b8686 0x373e6e7887aa31b) (w 0x1d9a6bac05b1ae9 0x197c0d7519d8a5a 0x1d0c6448769233f 0x13e28d0c7670dea)) (q (w 0x468e37486e501ee 0x34da6d7c68b1b5d 0x469653b82d50d22 0x44928d3c6930d91) (w 0xb945a151a982ea 0x6ba8d5c7770ee6 0x46b637a87431912 0x1f1c2e78eff1dd5))) (q (q (w 0x1e943818b5f0dea 0x1b228d7c62d0cae 0x2e8c34883c9080a 0x29dc16285410a5a) (w 0x46c632b88d51126 0x34da6b3c6191acd 0x1a8457551b38d2e 0x46de3e487daa36b)) (q (w 0x1d8a876c74321d9 0x27a28dcc6630a82 0xf7c5c951bb844e 0x1d9c8768768a37b) (w 0x45dc8da50ed94ee 0x46fe14382d6a36b 0x1d8a8e0d17712f5 0x19a43b451bda37a)))) (q (q (q (w 0x1f6a8e1ca77035e 0x14e487651c583f6 0x61e34b8186a38f 0xfb27f2c6771fc9) (w 0xd0c2a0844700d6 0x8c03951c98cc6 0x3cfe2638f3e80e7 0x313278dc5751e35)) (q (w 0x13047e64c4d8e4a 0x446631791189f9b 0x37aa8b0c62322c1 0x1e5c63c4deb8e0a) (w 0x3c563088f1498f3 0x3bba6e3c7131b8d 0x1c3c76c4eef8f56 0x3b463828ed09db3))) (q (q (w 0x3632874c70b21d1 0x1c4c8c24d8d8f62 0x41ee3d5907aa30b 0x36ba644c7271911) (w 0x1c2c8dc4daf8c46 0x2dce3048b72a373 0x32fa7d1c7231f45 0x1e547ae4cbf8e4a)) (q (w 0xf3e03083ce9ebb 0x46928bdc7a122f5 0x1c2c87651a58f2a 0x471e38591c6a1db) (w 0x41d278cc7151e31 0x41ec6e650758462 0x29d60bb8a749b9b 0x31d2419c0031065))))) (q (q (q (q (w 0x1e5441d4c7585ea 0x472e38f90dc9077 0x17a772c7ab1dc9 0x1e84554405f829e) (w 0x32663128c989553 0xa28b2c7ab22c9 0x181c78440299b8e 0x3c2615a8fa09b8f)) (q (w 0x472a41dc2d31075 0xb345544fa18f2e 0x459631e91649553 0x13ec28689f310e9) (w 0x472e7b3815e93e7 0x4736528884f1b9d 0x1d9c3b48743233d 0x1b428e7ca77233f))) (q (q (w 0x47328e8c4390d26 0x159c86551cd84ee 0x47368e6888aa3a7 0x475637686f904d9) (w 0x13ec19390bf0ed5 0x475e0de86b4a17f 0x274a42bc8570d05 0x3f843434bf797ee)) (q (w 0x2d765ae87789fc3 0x1e328ecc14910e9 0x1b2c2a181e509de 0x34f432b862f188a) (w 0x2d7c53086911c7e 0xb72622c7950e7e 0xb762d6861b0d2a 0x3e4c8da82870615)))) (q (q (q (w 0x47767fb85bea3b7 0x26ba8efc7a51bd1 0x1fe24d7c7030e2e 0x45e28f0c1ff03f6) (w 0x42fc23f51e3835a 0x2fc300845d139e 0x43ac51050bfa39a 0x13f47db50eb88ba)) (q (w 0x128401c90610a12 0x2884875906188ba 0x1de2875c45d0aa6 0x154c5108fcb2352) (w 0x195c3858b46a3cb 0x298434886c8968f 0x1e546228b5f089e 0x273a622c6570e7e))) (q (q (w 0x180405d82a71fde 0x448473c4fef817e 0x5d457451e78a92 0x180457783590bf6) (w 0x47928f4c0e1017e 0x418445c51eb85d6 0x47b605f83f90bb6 0xbc42b38b5d093d)) (q (w 0x47be1bf800c96bb 0x359424f83f120c1 0x24bc45f8f250c26 0x3c9605f845d0932) (w 0x1e5475982831415 0x3c9679289248507 0x2a3e8738a8f22f1 0x1e5434491e71b65)))))))))) (q (q (q (q (q (q (w 0x373c22e8f250e7e 0x47342ec80bf0c02 0x641f78f44a0c3 0x11f42bc808f0722) (w 0x3a5c27d84ef08fe 0x127c1ac80391942 0x3acc6d985490942 0x1bd43738f250f2a)) (q (w 0x117424c90610dde 0x47342ec8dcf017e 0x1b9c88d8e969e4b 0x127c1ac8e791942) (w 0x36cc38f8c790a92 0x223c39f8eb30d12 0x180422e8f250f56 0x2472650d1cd017e))) (q (q (w 0x181444349db93b6 0x22148e680bf1e4b 0x1de2650cca11e8b 0x1bf4339826d05be) (w 0xd6406a85fb0bf2 0x154c3938a210942 0x17128f3c91b20c3 0x1b5419a847d1cfa)) (q (w 0x3da43ba82450782 0x76c7108f410ef2 0x2f47458f531802 0x29c42dd90d517c2) (w 0x117487588c905d6 0x16ee05f86130bb2 0x171645591eb1169 0x16ec48d91eb1195)))) (q (q (q (w 0x2fc300845d0b8a 0x176487588828b77 0x21dc8f380bf0c26 0x180422e85bb0306) (w 0x47346e78ca1017e 0x14e41ac8c988b77 0x2d7443a849f0dce 0x180422e8e6b0ace)) (q (w 0x47346e787ab017e 0x16ec65088770e4e 0x16ee7a28ca12312 0x43ac42590ab1191) (w 0x212e2ec80bf0c2e 0x2d1c5868a771151 0x2f0c64491ad124a 0xc9c536845d0e4e))) (q (q (w 0x1c2c32b85ad0b9a 0x2f0e8e680bf0c02 0x13ec731918f11a9 0x2e82650c45d08fa) (w 0x359c3ca8fb3031e 0x24927a2c6570e16 0xc9c45f8bc31942 0x1c2c32b85ad0b9a)) (q (w 0x3d148e680bf0c02 0x1c9c5ae4bc38b76 0x28841c98d649943 0x3d144c788c89e8b) (w 0x11744e78ca11096 0x2f0c43b80bf0c02 0xc9c35385b11b9e 0x1c2c32b85ad0b9a))))) (q (q (q (q (w 0x473405f86010b76 0x195c29c8e769097 0x113c8c14bc38f56 0x149429a83530792) (w 0x212c3d58bc312d2 0x16b46b385cd02da 0xc3c05f860108ee 0x195c38591cd1b9e)) (q (w 0x42ac77b484b8b76 0x398c49b88d51296 0x11744e7847d09f6 0x46da4b4c84b0b76) (w 0x91c05a8bc3817a 0x8944ef90d51a12 0x328622e893711aa 0x274c14b8a652361))) (q (q (w 0x1bbc65087951cc6 0xc9c7b985cd02ae 0x2fc3008b0d12d2 0x16ec32b870b061e) (w 0x25a68e68dcf1096 0x223c73184fb1d35 0x2272586cdcf0b76 0x274c8d284fb150a)) (q (w 0x2c3449287951cc6 0x16ec32b870b08ba 0x2c3642088c8950b 0x25a66e78a8512d2) (w 0xc740fb8aa50da5 0xa5c4488149150b 0x1e544e9883b09f6 0x25a445f90a3116a)))) (q (q (q (w 0x2fc3008dcf0e9a 0x195c38585b1239a 0x47b241dc6a70b76 0xbc46b287790726) (w 0x2fc22e85531442 0x3dca1c9d1cd1b9e 0xa5c193824d02ae 0x1c2c22e90bf0902)) (q (w 0x176c24f48918cae 0xbc42b38779116b 0x2fc22e8393123a 0x20ec42591cd1b9e) (w 0x43b4105907a8727 0x1eac43a887d0a72 0x224405d88870c1a 0x212c2dd91cd017e))) (q (q (w 0x3a6a1c9c8770726 0xe4c6e7888313e6 0x16ee447873f0f2a 0xe4a41dcf251109) (w 0x47ac43c484b84de 0x220c05f860108ba 0x212c8e68dcf0b76 0x212c4c78f549123)) (q (w 0x473405f85bb1122 0x220c6cf88749123 0xc9c5a382d30b76 0x5ac8748f730dea) (w 0xe4c6e7845d1122 0x29845f981ae8b77 0x181447948918e1e 0x183449349698c26)))))) (q (q (q (q (w 0x465a4b4c96911e2 0x2a9644889f38416 0x184c44889f310f9 0x11fc27d82d1110a) (w 0x1eac1c980bf08ba 0x25f24f9d1cd0b76 0x223c39f8db31eba 0x7dc82c4b478f56)) (q (w 0x14e41e48875231a 0x2a943d585250a6a 0x184c43e844f1452 0x2d1c43c888505d6) (w 0xe4c05f860113e6 0x212c6e785bb0f56 0x18c0a9484ba39a 0x2fc425883a93e7))) (q (q (w 0x3b941e4484ba39a 0x149429a86f516be 0x212c0b5905d21d2 0xe4e1c985bb0f56) (w 0x1d9a2ddcbb52331 0x281a425c6f50dce 0x28a68e680bf0726 0x221c552c6091111)) (q (w 0xd642aa849e968f 0x221c514845d1d0a 0x2fc44488830c12 0x22e25dac393239a) (w 0x2af25f9c8bb0c12 0x2d941e4800d08e6 0x1c7c6d89179157b 0x461c53588d50e7e)))) (q (q (q (w 0x233c30a88c321d6 0x176438583931b9e 0x180451485ad14da 0x2ed482191cd017e) (w 0x36c455e4ca19b9e 0x1c7c8bc918714d6 0x185445f88af0e7e 0x1c2c22e88bb0b8a)) (q (w 0x29b46e78393176a 0x2fc3008a290b5a 0x328458645c5a39a 0x17166e78bb50b8a) (w 0x22ee5f988411299 0x373c05f8bb50b8a 0x223a2e2c393239a 0x2fc3008fa116ba))) (w 0x1c9c2d685c50e16 0xd646e7849f0a92 0x473422e8a291d0a 0x129b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,216055242866692),(20,1153060607123431581),(26,8275455877314207985952715637440519),(35,13825794191),(47,4706083596714595426946339707265169),(50,9408979023552426025150),(54,544759511306622050728527675525),(57,108313439338637),(84,100067639189659),(95,66527433515093),(103,117110136283270),(127,524340),(133,102265387180181),(149,628947897750361596845895303334),(153,77380661420849020725223623),(155,423364206113587226),(178,1044930232447017093),(189,2140065532221906542598),(195,9408884439714383716527),(205,594282856124500891624589729940),(211,220455974060076),(226,633902378470293668717298966711),(236,4501275802401721557015),(238,30239925592079),(245,1013428127551529110),(254,3837341644433029382212),(259,12953534641),(260,12483698833),(279,14646976032994075500562),(286,71335183677927803335647252),(299,38388006895679902000422967),(305,9187550532977523703905),(306,454914145604149268),(321,1148557009375518903),(329,9335097462319832735908),(330,9445881518899099820187),(337,68725651234845),(349,37478951172067865758367772),(350,106115557081245),(351,139101174472878),(360,9445872508950931742893),(364,9298023808193998979227),(365,1135012671898681500),(366,1148554809681158351),(390,139650863194285),(401,8302025743298712903873),(411,490925348289396781),(429,9371648620262064889941),(436,95043005525500093996008701391363893595367391283544068),(457,139104394862677),(477,1482806),(480,224306412503116),(487,9298240002967754408069),(509,38387453479846891496267846),(511,968384434159108228),(531,563003284902903825),(536,508942496181903392),(555,4868332964281059952614886513688712),(563,1751951388109856789),(583,990910679573102740),(587,77380587570808037050065044),(595,423386198426673174),(603,999917878962077846),(606,1153058409375523029),(618,9445854497302007029976),(629,468430992873914404),(655,1416266118937980137033334557343271397569691676),(701,1144037465621381325),(725,222108194734179),(729,247607655189311302961954177030),(733,1080990369707925609),(738,1139533863107354709),(744,1062977070777794724),(746,7231929911395786563693),(747,1747451633954234372),(752,442420),(758,9002984003701568995476),(760,9445602264932790042685),(764,1071984270166769830),(766,563007134804648013),(809,901257829432703996034072281156),(834,13503584177088541343783),(926,98966516178965),(932,74357940935341591244529842),(948,1153060608667254972),(950,9408812373322977894598),(966,1153061708313116862),(967,76171181775500138817142804),(980,8855464076159572877366),(985,137997232881726),(991,213856219611140),(992,436895898602283028),(993,213858904293420),(994,218254266122244),(995,9187541525778134745284),(996,222652312633348),(997,224851335888900),(998,130300517498972),(1001,3350793),(1003,3252501),(1004,3318037),(1005,1819489987679658030),(1007,3219749),(1008,3252517),(1010,3350821),(1012,3252519),(1014,3350823),(1015,216057927548972),(1016,213861052039244),(1017,217707194990636),(1018,216060075294796),(1019,222105241501740),(1020,224854020571180),(1024,3350833),(1025,37480242601799905253621788),(1027,37479061866046405432672284),(1028,3350845),(1029,77380587593325485431103688),(1031,3252549),(1032,3318085),(1033,508942495712141344),(1035,3252551),(1036,3318087),(1038,222657145061452),(1039,14647120165776485146642),(1040,217709342736460),(1041,14757823148216879308818),(1042,218259904036963),(1043,224307217989731),(1044,33853465129440271045066768),(1046,2990417),(1047,1324114369768120326),(1048,216060880781411),(1049,1324114371378864147),(1050,1819489987813892140),(1052,5111761501465224958596606862622853),(1053,126459139006569),(1055,4422080338314117699579800034803847),(1056,47833118335029),(1057,1148541615004664012),(1058,959377234770149510),(1059,9335065928324669931654),(1061,1153060608063275196),(1063,98961885503543),(1067,12064675088394053337134),(1068,1134992872366907445),(1071,18135842856281024290144260),(1072,8892362091552025682056),(1073,292763116058705949),(1074,47833118335026),(1075,8560329705973257527462),(1077,85771571437601),(1096,9445872497403442348204),(1112,139104663273524),(1114,4095650118955552137298),(1115,27203967239142594794635270),(1117,594280738807035930419829334081),(1186,35738154885152),(1187,35738154885149),(1188,463922444504809545),(1189,463924093772251215),(1190,9335092933428349952085),(1191,69827377741886),(1192,69827377741879),(1193,51682885672982),(1194,563009333223923780),(1195,140200686117036),(1196,69825297276990),(1197,3837386676579804168214),(1198,69827377766455),(1199,7564052382712138514580),(1200,1044962122311188663),(1201,30225359338372845508116486),(1202,1071984270166614182),(1203,572024230469492798),(1204,1035953272043544681),(1205,1153061708313116883),(1206,77380144857964065217847501),(1207,66498963579883003948712076),(1208,67624126308374),(1209,572008833883758614),(1210,51682885394454),(1211,959353042293014660),(1212,69824827367479),(1213,1148541615004565708),(1214,140202833862860),(1215,34088551882774),(1216,47832917008437),(1217,1148557009912430812),(1218,9445881522748330311893),(1219,9408979022453115568285),(1220,9408839395470833500310),(1221,69827377725500),(1222,9002857884217955745929),(1223,69824827531319),(1224,7969952822025367494789),(1225,126456656355462),(1226,1842028325774876678),(1227,9445872512251077689564),(1228,495453140528439366),(1229,119305065365576),(1230,119305065463880),(1231,9408979022452780179644),(1232,544751650374046837663964233792),(1233,201766424133708),(1234,9408979025203170083004),(1235,1148557007965921461),(1236,563017030878896181),(1237,9335174030110970544343),(1238,9445854497302006997205),(1239,1148557009912398040),(1240,54432134520902),(1241,3837377677628765970468),(1242,633902378470275643323539177662),(1243,1499200),(1244,524342),(1245,1017869596650700854),(1246,74357498236005668642955430),(1247,8523368657784919367830),(1248,1581176),(1249,983104),(1250,69827377872990),(1251,572017632124526614),(1252,9445872513898734166197),(1253,1482816),(1254,73752777004220180550230217),(1255,47834460618772),(1256,69827377872958),(1257,9445881522748867313852),(1258,572024229194113079),(1259,572025878461554743),(1260,9408979022453115945148),(1261,8486529217774857560160),(1262,106115355779246),(1263,30240126828564),(1264,8117540287063462060180),(1265,105007722922016),(1266,9445872508951536042172),(1267,139104663568468),(1268,3320765255823988736044),(1269,98416291004548),(1270,9076901584935490994326),(1271,9003024538847128756372),(1272,468429891147554852),(1273,905329089023541385),(1274,77380587606836832189685934),(1275,572019281996005438),(1276,9335025395928627650708),(1277,121510330744989),(1278,8560262140434176327816),(1279,9445872508950931939516),(1280,9445872508949925167261),(1281,7969952819276588228755),(1282,125352446664809),(1283,131956697145449),(1284,1071984270166769847),(1285,140200551833772),(1286,1153060607593250925),(1287,69825297342526),(1288,1139534415481462938),(1289,77380587521269540660576461),(1290,46733808001044),(1291,1040451374381867207),(1292,88515048620092),(1293,567521729212481564),(1294,1144045712428294318),(1295,77380144857964063808397509),(1296,572010484829143110),(1297,77379554463061318557016224),(1298,9224371956933029240979),(1299,9445818463007429755053),(1300,139103522447445),(1301,572008835561537558),(1302,292763116192899092),(1303,572025878662783005),(1304,69827377856604),(1305,32989040254996),(1306,562980193548083220),(1307,4612194980716792520757),(1308,292766964148117536),(1309,74357940935342691024781490),(1310,33854018585810625662386222),(1311,7969952819276588228756),(1312,571992890495352870),(1313,887266306565939270),(1314,572025878327337013),(1315,508960090515644448),(1316,8560320698775009566884),(1317,69823350833184),(1318,69825498456112),(1319,454914145604223049),(1320,2039862),(1321,45633759518740),(1322,34088551882790),(1323,16712114300),(1324,9445881522749001547998),(1325,31133160660864922755940356),(1326,2140029502323630850052),(1327,623995533130310267332200071364),(1328,139100905971886),(1329,562985691240636436),(1330,32989040255012),(1331,178676679950412),(1332,37783101313563761207377956),(1333,76473561146694288360972489),(1334,1139538264443338925),(1335,108308070047826),(1336,571992890495377446),(1337,76473634987712128386293907),(1338,468430989786751023),(1339,139100905914525),(1340,9003056068993060733095),(1341,2039860),(1342,486445941139333188),(1343,3984965149814021595204),(1344,75566866777478066511241399),(1345,76473634987712128990462130),(1346,5192893616968946265236065999093792),(1347,436895898602479645),(1348,752170961121763381),(1349,508960090381426720),(1350,1080989263283847228),(1351,42540468476325277691030001389921689786),(1352,9445818464106941382829),(1353,69827176415297),(1354,30240126844950),(1355,8560320698775009263749),(1356,562985691710398496),(1357,633901471333153050184327495884),(1358,140204578291884),(1359,562985691106377760),(1360,563017031214440493),(1361,62128917299217),(1362,131949516365927),(1363,9445602263833211363488),(1364,631422266376491898638158921885),(1365,563017031214735452),(1366,604184865318429912086008791125),(1367,103912238432348),(1368,8412616117598292582454),(1369,563017029805252677),(1370,81919790981188),(1371,127006076666023),(1372,1026930671908069381),(1373,4612172442925298786324),(1375,4169432588350818664516),(1376,9408965512754617892927),(1377,563009333223923732),(1378,68726725247027),(1379,554002134774620228),(1380,103915996954781),(1381,68725651431484),(1382,563000536661000252),(1383,9408947493954839863391),(1384,4169419070955336572998),(1385,864796144030826669),(1386,4169419077552741883974),(1387,73753035317191154129543332),(1388,382843355278901268),(1389,515045322516465967765447049350),(1390,463926292795432998),(1391,69825297104947),(1392,436895898602676292),(1393,436900846605959197),(1394,609126650398519927660924878935),(1395,572025879736918108),(1396,47833118335014),(1397,9445881522749001547966),(1398,1139541013222342862),(1399,47834460635158),(1400,6715317457704702353462),(1401,633900564823228747904940826758),(1402,8744621485983115149468),(1403,9002984002601855197205),(1404,72542928694215699107069984),(1405,633901773564567401644704571412),(1406,122602056712224),(1407,62870636653085369849487502),(1408,563000534983155732),(1409,8449599696438547423365),(1410,75566940623001156706558099),(1411,1040437078246555702),(1412,563009333223759901),(1413,76473745654672370307825840),(1414,8264961052936457691189),(1415,382838957232504861),(1416,562996686222671901),(1417,35737819324454),(1418,9076811516241478590614),(1419,563017031214342189),(1420,7084252354570109820981),(1421,67626274054214),(1422,69827176357953),(1423,563017029335392285),(1424,572025877857476637),(1425,562997787881611284),(1426,562997787881807901),(1427,9445818464106941358256),(1428,71333744593204226374738060),(1429,495453140528291910),(1430,4058752127208035762198),(1431,572024230469492830),(1432,562996688168656916),(1433,14362534021),(1434,77077544414117043620905126),(1435,74357239914028594649227462),(1436,9076811514592278274246),(1437,9076770979995400183955),(1438,972895730301067411),(1439,495453140528439334),(1440,1144046262788087982),(1441,38387490413869084560539692),(1442,468430991934283783),(1443,131956831363177),(1444,69827377684535),(1445,554003234286264390),(1446,77379554481080115515695264),(1447,77380587521266241387438240),(1448,77380144799408473029337248),(1449,77379554476576516559077533),(1450,563017031214735420),(1451,9076870067985174544455),(1452,4612194982366663966756),(1453,463922444504735766),(1455,9445872513900143747260),(1456,8855473099851636269140),(1457,9076843046387410083975),(1458,1148544913942061191),(1459,77380144857962415681773744),(1460,8302021240249378193558),(1461,9408852906269715513494),(1462,563009332753956893),(1463,70126220906302428157116551),(1464,9408852906269715611798),(1465,4686017992406793510960),(1466,544992186539229222),(1467,77380587633871627382128813),(1468,69827377684545),(1469,1148550411634352305),(1470,72846304040972138493051015),(1471,6494006103054195196039),(1472,131954818285649),(1473,1139534415213011092),(1474,562996688168853533),(1475,9076870068535266418886),(1476,73753035317191151982002312),(1477,9297978754048064987190),(1478,77380661402831873436532908),(1479,77380661402821421431185430),(1480,30226466255621554296102916),(1481,633901773896676373164203933900),(1482,5192923329948036532075826305982661),(1483,633901773527669425848832401556),(1484,69824827285557),(1485,69823350931488),(1486,8892344072204908544136),(1487,571992890360987677),(1488,9445881516151260635312),(1489,633902378470275642222282490038),(1490,14647138180724011745284),(1491,139650191073343),(1492,508942496181780497),(1493,8855464076159304409142),(1494,9371972920119112179817),(1495,1080989268317249641),(1496,8412616117600708796470),(1497,8412670170691841892436),(1499,810733703222796349),(1500,77380144799411771899838671),(1501,9408924968811891458255),(1502,9298185943824139755625),(1503,68723839262749),(1504,77380661380308378211303600),(1505,210469453973824877519932899334),(1506,40545916528959928319303275651009159238),(1507,14315051745353585434628),(1508,37783101295547713162223652),(1509,3136320334185749331972),(1510,4169432588350818648072),(1511,382843355748802580),(1512,9445881522749001416894),(1513,69825498669118),(1514,1837530776884428881),(1515,4169459613798752714829),(1516,9261373529272213880982),(1517,53332488708128),(1518,4847802938558483782921619941998668),(1519,490942942623146004),(1520,47832917008403),(1521,53332421550148),(1522,572010485097168925),(1523,572010485097603104),(1524,9445881522747390746814),(1525,53332421550112),(1526,1080994217999442092),(1527,1148540514956067020),(1528,45633893752854),(1530,69826371133495),(1531,77380661434362020106969276),(1532,9408812373322977894601),(1533,9335025395928628043977),(1534,572019281996062790),(1535,62870636594536924620849285),(1536,69822679752751),(1537,121501739794452),(1538,508960090381459488),(1539,8523595835),(1540,4685981960860727042128),(1541,544759510679549847462585974924),(1542,4612231016111485501508),(1543,572025879736918076),(1544,563003834994483255),(1545,68725651243067),(1546,9408965508355497582782),(1547,69827176046639),(1548,69825296998447),(1549,9408979022453853921468),(1550,37480832969667857997201452),(1551,4575283472122811891761),(1552,33853243727977340482420752),(1553,1040453574143418569),(1554,25390246441303524251942918),(1555,9076798001594171465878),(1556,9408979023553701462238),(1557,127008962543797),(1558,68725651152941),(1559,468429892288651341),(1560,68725651284027),(1561,468430992672219143),(1562,468430992873758767),(1563,544994935452770340),(1564,74357830281905344559308966),(1565,3837386691975651647561),(1566,3837386691975785865248),(1567,77380661380308928101482672),(1568,486445941273698372),(1569,468429892825489444),(1570,631425893486010170043717460149),(1571,69825297129531),(1572,1157494381789184064),(1573,3837377684775725842509),(1574,1071983720276877513),(1575,9408924972110828986569),(1576,544992186538844167),(1577,9003002018100078477460),(1578,103908211408928),(1579,4685909891720273322016),(1580,563007134804353069),(1581,572025876515348512),(1582,37782953708079925550268453),(1583,4612172464368527114300),(1584,108312969494662),(1585,37782769240639187515318308),(1586,68723839295520),(1587,5172638446277990141194655717916862),(1588,1040449725718405270),(1589,999917878962077719),(1590,972895727079120967),(1591,68725181653069),(1592,14610325770565971460142),(1593,4362461201),(1594,69826370822199),(1595,5111771402567281864138860839272596),(1596,9408979023553701355727),(1597,9408979020803646873781),(1598,9408979022454189686972),(1599,572019280922140745),(1600,33853944789827131569438764),(1601,15053047628335000698926),(1602,9445818460806795624557),(1603,77078097884011393944461478),(1604,8892375605650314944687),(1605,9408947493957323702462),(1606,7969961829224622252167),(1607,314465183056012789434441646124),(1608,50583642480708),(1609,76473561164703735578198173),(1610,9408947495606255362220),(1611,9408924972109419585729),(1612,5192923330552647033851778346565789),(1613,70126220906306276918108296),(1614,604183655912936430039030988932),(1615,77380587593330981445533873),(1617,887284450118410310),(1618,4949442797771027061301771655233544),(1619,9408961006405741690977),(1620,563017029805154333),(1621,1824027674583752780),(1622,1121517267924459668),(1623,9408961006405808742613),(1624,4612194982366664065072),(1625,121502545199136),(1626,77078245480477032680317118),(1627,563003286044188704),(1628,563003286043754525),(1629,604184563086348964645103378452),(1630,9076798001593969721415),(1631,70126220933327874010955926),(1632,9297978721614351212598),(1633,37783101295547713162223684),(1634,981902929958609095),(1635,3984965149814424215629),(1636,968391031363379333),(1637,68726725247067),(1638,563012080190726176),(1639,574473094970082794893887996036),(1640,8560262142083443769477),(1641,574473094970082798742581878982),(1642,73752444949314404689027219),(1643,633902378359595187678180262094),(1644,633902378470248625024578281678),(1645,65289669010057028514799751),(1646,572025879736934462),(1647,8191327264457543311495),(1648,8523395679932774531204),(1649,77078319244940828349309135),(1650,66498484090639526938181777),(1651,9445881522748665798861),(1652,69826371133505),(1653,9408961008055680303320),(1654,3837359659931050475552),(1655,2398355982998862823446),(1656,31435871794158843363450912),(1657,4612154448320548937801),(1658,1067478469435760772),(1659,3837386693624919089225),(1660,3837386682078973206596),(1661,12027664488512367419431),(1662,277331515718200808123054522372),(1663,18611402971251436539972530031500501053),(1664,68726255427661),(1665,68725651497020),(1666,1044931881714614281),(1667,574473698178451860763951825030),(1668,463906499438460975),(1669,463901001544548359),(1670,468430992672694351),(1671,896273505820680260),(1672,14462814868921438027822),(1673,9408924974859943542960),(1674,53331683303456),(1675,130300517253180),(1676,1148538315999994054),(1677,88255422209552704338296836),(1678,1076486768202145926),(1679,1013431426489106636),(1680,123709890928846),(1681,73752777004220180550238404),(1682,122608969900183),(1683,119859250946199),(1684,508960090515800137),(1685,436900846606229533),(1686,553999385324347465),(1687,571992890830938144),(1688,77379554490087314904653984),(1689,572025879736934494),(1690,1035950524204638342),(1691,9445881522748464226476),(1692,76473782561672966145056988),(1693,122601385640006),(1694,9445872513900143747292),(1695,4612194982366663966780),(1696,3837377677628094857224),(1697,77380144830940816776732848),(1698,37783101295547711215902773),(1699,1067410293070250052),(1700,9408979023553499766974),(1701,4990042280206309504225034221305990),(1702,508963389319012425),(1703,572019281996030014),(1704,572019281996030017),(1705,53332153114679),(1706,51682885673015),(1707,631425893596659104330914652189),(1708,127006882062436),(1709,572019281593180192),(1710,572019281593180189),(1711,53332488675408),(1712,73753367372096930460377261),(1713,53332153073696),(1714,53332153073729),(1715,9003096605238333579428),(1716,1121526065091354820),(1717,9076770979996407218326),(1718,1148557007496159389),(1719,1121527164602982497),(1720,572019281391935567),(1721,37480832969667857997201445),(1722,69823878770936527629492359),(1723,27203708975706817056514052),(1724,1031445275377049801),(1725,1148557009912316094),(1726,574464934056645516158470684704),(1727,3837377684775725768740),(1728,8449622216635707965641),(1729,9445872506202488479932),(1730,77380144848956865694474416),(1731,7969961830873688367239),(1732,508966138433806372),(1733,563000535318634528),(1734,9187564039927510933664),(1735,77380144799411771564171424),(1736,52232909922324),(1737,131404458352765),(1738,75566940623003906559590578),(1739,9224493560170953719986),(1740,4686035998557220560949),(1741,9003002018649834406021),(1742,9187469459386929922181),(1744,9445881516150320775343),(1745,53332622934045),(1746,53332488675357),(1747,77380144799411771899830473),(1748,8117540287063193264261),(1749,77077913344508114605703313),(1750,35737819324438),(1751,9076883578784056991945),(1752,9408884439714182586569),(1753,9445881521099398504670),(1754,8302025743298712903840),(1755,8781695141208057897161),(1756,9445881514501254799550),(1757,9445881516150522241214),(1758,382841706011574301),(1759,382841706145816605),(1760,8523368657784919343254),(1761,9445872506202152771741),(1762,77380587633871626241056925),(1763,495452590638293065),(1764,8449581680390569533588),(1765,9335178530960543547549),(1766,5132046386948807711423298992128176),(1767,139094060081216),(1768,3689610048812018343940),(1769,8707908163812835532964),(1770,9335065929974743187604),(1771,9076770979996205965462),(1772,1121518367436087446),(1773,9408961008055680172233),(1774,9445854496202495418584),(1775,9002984002601856114836),(1776,562985691106394148),(1777,563003284097785909),(1778,53332622934081),(1779,1076417492459208774),(1780,9445854496203099398360),(1781,1153058409308528856),(1782,77379554490089513994952861),(1783,9076798002144061571207),(1784,1080994217999245484),(1785,53330676473904),(1786,1121518367436087431),(1787,4686036006804967137335),(1788,77380440041904638860648649),(1789,9187577559523157352663),(1790,9335137996365948010660),(1791,4949482416688578056024804088381572),(1792,9335137999112780685444),(1793,633902378359608698477062373582),(1794,9445818464106941382801),(1795,1139528917520589001),(1796,72846340893922941463986312),(1797,1130525566757953671),(1798,68010268698602297154412704),(1799,9445818463007429755073),(1800,8449599696438547783828),(1801,77380661308244735987212496),(1802,9003002018649833898131),(1803,292766964349378577),(1804,77380144857966262831538351),(1805,138554573168781),(1806,8449581680389965119635),(1807,1099005318040944804),(1808,571992890830938160),(1809,9408852908469007302810),(1810,1153061706366836926),(1811,9445872495206566863053),(1812,69822679760918),(1813,8781695141207319584934),(1814,571992890495352854),(1815,571992890495377430),(1816,4169459613796873543697),(1817,1135039063399170237),(1818,9076798003793396162695),(1819,121502545084448),(1820,4990007617582793537149608980389943),(1821,83017289097266),(1822,62871706577752443885592712),(1823,9408979020804116619421),(1824,77380661380308926490812592),(1825,9445872508951535935645),(1826,70126147119328882568274118),(1827,8892362086054467592393),(1828,1062977070777794597),(1829,77380144848956864486310063),(1830,436884902144081949),(1831,77380661380308926557970608),(1832,4990042282019735149658621567631494),(1833,633902378027517763353822347440),(1834,53330676531260),(1835,9076798003793396162710),(1836,9003074085041039106244),(1837,72846340934460285912645768),(1838,5132068673496107718019775329861680),(1839,9335137994716412084412),(1840,7932955736241568268438),(1841,1148557009375502556),(1842,9335065929974743187652),(1843,1148557009039925461),(1844,68725987065885),(1845,69823350874141),(1846,1031442526463664276),(1847,586853704731496090487578239174),(1848,423386197419933718),(1849,8301958157414907936913),(1850,2089249138005804045390101610545156),(1851,77380587593334832286630045),(1852,9408911461862038323398),(1853,589329584920792349826102902918),(1854,1837528577726980174),(1855,9408924972660920205478),(1856,38386715538020300621275180),(1857,88859885128367218314625047),(1858,127008962560183),(1859,37783433377475084505653318),(1860,9335137998564367016093),(1861,1842018980395655174),(1862,563003285440069692),(1863,71636529450430094686429326),(1864,123709689569481),(1865,1080990362527146057),(1866,423386197889835030),(1867,77380587633871626241040558),(1868,2535603286540910613948541442342918),(1869,53332488675393),(1870,53332622778385),(1871,563000534513369133),(1872,131957436235919),(1873,391858251249369095),(1874,12027736547755672788998),(1875,4685909891719199383574),(1876,3837386693624247951396),(1877,69824827367446),(1878,35738289143837),(1879,68723839320093),(1880,122601385639958),(1881,1148557009375518910),(1882,626473226744648405331644784657),(1883,5071206587893929989214439466221718),(1884,4021858626415561875526),(1885,1153061705090981983),(1886,604184865318429938479321612437),(1887,4686036006804967399511),(1888,572025879535558743),(1889,563003285574426644),(1890,960679253549839124742575448108),(1891,5172638443557316751253578446143660),(1892,4990047236500344315685012268957830),(1893,8449599694789079015572),(1894,73753035317191154398240964),(1895,1148554810352263394),(1896,9445854497301805670601),(1897,1153060607592603709),(1898,131957302001805),(1899,508960089911697440),(1900,9335178533710127866013),(1901,103913848479780),(1902,9261364524271848161428),(1903,77380587633871625771253917),(1904,77078356160951919358492861),(1905,9445746396616225054880),(1907,105181121517887267174752284),(1908,77380144799410671918325920),(1909,954875284611965093),(1910,4021858624766025973828),(1911,9335137996365679403184),(1912,1139543210634780829),(1913,9002984002601855524957),(1914,824250549150793829),(1915,1837521980522930254),(1916,454892702778163205),(1917,9408979023553500029150),(1918,1153060607526084765),(1919,1153060606586691772),(1920,995412079304810661),(1921,1148539959092183094),(1922,33539064520742),(1923,4058752127208774099017),(1924,68725181423645),(1925,77380144799411771899814089),(1926,9408979018054733668509),(1927,54432000286740),(1928,463918595878494230),(1929,4169432590551519699012),(1930,508962288800735305),(1931,604181237950603220591673122964),(1932,66498779337646440900370566),(1933,1148538315932745878),(1934,47832447107091),(1935,563017029469773901),(1936,1918587496001439842308),(1937,4949472510447701054496573549084804),(1939,9408884439712303276198),(1940,563012082741321764),(1941,8523538487),(1942,1148557009912447198),(1943,26296165952668867930267652),(1944,2535581007851702181247616450461702),(1945,77380144799411770892746909),(1946,508963937866604583),(1947,1139534415213011140),(1948,572024230469156911),(1949,999917878961578119),(1950,2292169807269803029477903456124964),(1951,1040455223679312073),(1952,69826371084375),(1953,572017629976780822),(1955,38386900045993434027507756),(1956,123709689569425),(1957,1022438075987951764),(1958,53332622811168),(1959,240187571441019956135555612716),(1960,119311306784854),(1961,3763342978061292322820),(1962,8486529194685113376822),(1963,191870819483724),(1964,307037240588872628475169177628),(1965,69825498456124),(1967,18611017558423014092934938014148599854),(1968,136903760986196),(1969,1108016365720871095),(1970,27203967239144242988359686),(1971,161079661477892),(1973,4169459613798484222000),(1974,77380587593335931865243849),(1975,139103053660317),(1976,563003286044024861),(1978,77378373754336014173970577),(1979,1148557007496159260),(1980,1581108),(1981,1148524020670062645),(1982,572013781216305199),(1983,999917878961954963),(1984,8744747577974843482260),(1985,8781695141206178611372),(1986,29017651170518961356374044),(1987,631421661064923781390836826246),(1988,9445800424966601416864),(1989,314474552341826793549437788213),(1990,4686022496006420889679),(1991,572004986935435337),(1992,572019281391763503),(1993,864795044384989340),(1994,454899300049502253),(1995,9076843046387410722951),(1996,1044962122311327879),(1997,1918587497101152796676),(1998,1783478785128718412),(1999,7423676388582859890083266424193084),(2000,9408979022453518639326),(2001,9408965508355497320620),(2002,3837314625584044212231),(2003,563003286044188737),(2004,66498890031625530464845957),(2005,9076870068535266394151),(2006,130857387729079),(2007,963883583378350217),(2008,81917307691044),(2009,1148550411634647206),(2010,9003074084491283415204),(2011,30830929165428868883472390),(2012,314474553411819013518439956524),(2013,37783101318059662709833774),(2014,28715419661567709145317420),(2015,3837386685927331012676),(2016,9445881521099197178046),(2017,423386199232012307),(2018,9408979019154983493822),(2019,69823350833181),(2020,108312298430598),(2021,572008833883758630),(2022,1139534415213011077),(2023,508960090515644481),(2024,121501739794500),(2025,9003074085041039229105),(2026,468429893160902701),(2027,562985691710398512),(2028,1842007985816510510),(2029,609136020754362200886062203080),(2030,2140056525022651785220),(2031,68726725238869),(2032,38085258954455229361668140),(2033,8892344070555641102472),(2034,34156250045217882449068076),(2035,69827377856572),(2036,572017632124346423),(2037,116004651442196),(2038,2576175538225075449395465706487852),(2039,4949474988137773599761320382996509),(2040,4058752127208505663561),(2041,572010485164728400),(2042,4685981954812607651913),(2043,34156176249234388490338350),(2044,1035941177416278159),(2045,454910297112125460),(2046,68723436593188),(2047,572024229798355023),(2048,122408203811973330150506500),(2049,68725584339012),(2050,563005484866117705),(2051,572013783632502857),(2052,33853944789819433645621292),(2053,31435797993689342836023328),(2054,69826370871355),(2055,1842033274382549031),(2056,68010268698602296885641361),(2057,68726725271643),(2058,68726724976693),(2059,563000534983155748),(2060,27203708975711765798461486),(2061,1787940598146211846),(2062,37783396483986388941447241),(2063,508942496182009901),(2064,563012080190865453),(2065,4169459613797343174701),(2066,508967238012370989),(2067,108307734503444),(2068,3837377674879584247878),(2069,436895898468458528),(2070,37782953708079374922121269),(2071,3763397025106856566790),(2072,307043285734533586578026397724),(2073,4612235519711716900941),(2074,468426593351049284),(2075,20771662167918654193777185493940027436),(2076,1819524072808636460),(2077,38387564232378275183771710),(2078,1139540463197888669),(2079,554003234286264358),(2080,33551012273072582468943916),(2081,53332152950839),(2082,14647106637931078631428),(2083,14610114074992051601452),(2084,468430992672546863),(2085,240187571441019951737509085201),(2086,4169432579004164341805),(2087,436895897461628957),(2088,631425893486005651049986580533),(2089,574473093641755076055148855428),(2090,14647097629632178044934),(2091,508963938873499696),(2093,9408979023552627589310),(2094,9335137994716412084388),(2095,572025877991931983),(2096,574474000446755190729370951762),(2097,68725584339004),(2098,4612109407376003186714),(2099,563017030409134125),(2100,1319623416538112078),(2101,626471413061253009550160543838),(2102,68726725025851),(2103,9445602264933595349041),(2104,572024230267854903),(2105,4169450606598088564753),(2106,77380661434346623454322867),(2107,454899300049461268),(2108,72846304040972138493558980),(2109,9335137994716411928752),(2110,3837386693624248025165),(2111,74357498236005667501957255),(2112,9408924972109151125670),(2113,508966138500735047),(2114,1783486479226732583),(2115,9335178533710396661980),(2116,4686026999605779816518),(2117,9445872508951536042180),(2118,69825297096763),(2119,1148550411634647238),(2120,3763586205431351590988),(2121,9408695262138332397718),(2122,13429788191944442880044),(2123,1783494178157273166),(2124,9335137994714801275044),(2125,4169464120144743088188),(2126,2028451434957481429006239620284422),(2127,9408870922865771659388),(2128,563000536124137532),(2130,14905541237436853002284),(2131,1139534415615705294),(2132,1157564208629153856),(2134,77380144799411771899764896),(2135,105015239254048),(2136,1157564200911634496),(2137,9445818464106471563440),(2138,391858252256043027),(2139,9335097462319832662180),(2140,9445881521099398504638),(2141,2576123542325094114260507378941990),(2142,76473450434700800018735264),(2144,9408979015306290380975),(2145,9003096605238333579460),(2146,572024227247915055),(2147,418870503634346005),(2148,9445723865417773875300),(2149,572019281996005441),(2150,27203708975712865108738092),(2151,8523368653936024666308),(2152,1099010815599329453),(2153,132506520682669),(2154,391858251249393671),(2155,563009333223759925),(2156,3837283095438648598535),(2157,9408924975409565016255),(2158,633902378470275654319527960798),(2159,67623992074276),(2160,9445818463006959935664),(2161,9664208929),(2162,4685981960860726730799),(2163,16174760113),(2167,37783101313563761207640132),(2168,1148554809681133743),(2169,4949482416688578056022604863799428),(2170,2069021206831636285093404989341700),(2171,4169459615997977010213),(2172,1010190507928664476906487955534),(2173,4058752127208773836847),(2174,4169432591651031146543),(2175,1013431426824650909),(2176,123709890871453),(2177,314470925970268385675600969764),(2178,572024227046481959),(2179,279805884713302022934367354884),(2180,9150404785519161172053),(2181,508966138500735024),(2182,6980034645),(2183,50583374045252),(2184,9408961008055076266200),(2185,1139542110183596189),(2186,8449563661043586605221),(2187,9408979015306290381007),(2188,1085493418036633764),(2189,139103322218702),(2190,37783101295547712356819004),(2191,563009331411722260),(2192,109407715909714),(2193,574473699433001609407595872390),(2194,1044962118283944007),(2195,77077839584549018143350918),(2196,129757741654149),(2197,3136216737647807332357),(2198,1112516666678870180),(2199,31435871780652443064893447),(2200,941349636483694696),(2201,37782363340203724858834988),(2202,508960088569397265),(2203,77380587593330981982445756),(2204,136346421878869),(2205,77380144799410672119685280),(2206,77380144848956864352297136),(2207,85770296336469),(2208,864760953282420789),(2209,100061397131317),(2210,250091091644622525645818544165),(2211,1328615222764298316),(2212,255033179546521786635035754500),(2213,572019281995980887),(2214,15053052120388346691657),(2215,88255274473445787856699396),(2216,2400521),(2217,307038147283241843596432998420),(2218,1148544913942110391),(2219,8117288054694178029629),(2220,1085491219885859022),(2221,132506252427473),(2222,37479061866046405432614940),(2223,4685981958111276572727),(2224,1085494517682479270),(2225,2515298594319336799028898450448412),(2226,5132053817309163456364207484248262),(2227,77380587633871626240901277),(2228,631425893596456417060996161557),(2229,16712015944),(2230,9003056068993060732965),(2231,2039872),(2232,495453140528185395),(2233,1148557008569901247),(2234,633902378470293669817414828225),(2235,9445881522749001294014),(2236,9408884439714182414508),(2237,9408979020804318355649),(2238,9445872510600199495868),(2239,9408979020804653899959),(2240,77380144830941916288377008),(2242,8560320698774204096645),(2243,1099005318040985733),(2244,100064081666133),(2245,1148557008704118973),(2246,77380144830941916221218992),(2248,633901773232363874334576246856),(2249,8781695141206782714022),(2250,702608275140960309),(2253,5192923329041194570895914067009712),(2254,77380587633871626173907101),(2255,77380587606848379209351342),(2256,42540427923887284501318277863484915895),(2257,9039904516195933970589),(2258,9408979020801432281245),(2259,77380144848956864553672879),(2260,1044962114592628775),(2261,314473646016437503046470606892),(2262,626473529050466816413817823404),(2263,76473745654667421163258044),(2265,77380661434351570652618924),(2266,633902378470275652120437309614),(2268,9445872513899338244253),(2269,27203708975707367282163756),(2270,633901773896676373164203933905),(2271,7084410015749225414812),(2272,633902378470275643873630453950),(2273,77380587498742194661343389),(2274,14905478154053432549425),(2275,9445872502354197463197),(2276,9335083938325132976273),(2277,1918659562391570792452),(2278,139096274690133),(2279,77380587606848379209236637),(2280,77380144830928721678827695),(2281,572019281995948097),(2282,1130507972356915350),(2283,4169459613796068098093),(2284,85768417058849),(2285,348491518001465399547180975160783424356508),(2286,2292169807269803029477904127311918),(2287,9335174031760842088664),(2288,1842034374364053553),(2289,9408884439714182324396),(2290,574473998380409084108373213239),(2292,609136323132963144791298154551),(2293,574473998380409084108373237815),(2295,1040442028197036164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716672,get4 s2716672 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716672 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221a55ec3931111 0x2af655e8b5d8c12 0x25368e680bf129a 0xe481c881906e1) (w 0x15744a9849f15be 0x276446a851f077e 0x9341258297054a 0xf4c70f861502ae)) (q (w 0x11fc19388cf09f6 0x11743a689cf1976 0x17142be8393017e 0x1c2c4a68fef0bb2) (w 0x47346e78a290b5a 0x2ed68c4888e8a3f 0x478c8b44bf3929a 0x15f4385851f17e6))) (q (q (w 0x28a42d68a6d0b8a 0x147e8e680bf0c02 0x22fc2e2c71f23d1 0x16b428f88ab131e) (w 0x47346e7894d1452 0x22ae06a8e2e8a3f 0xe4c05f851f1175 0x147e8e68dcf129a)) (q (w 0x28a428f90271855 0x25361dd851e9177 0x253444191eb111d 0x2fc6e7860108ba) (w 0x16b44a685c5239a 0x17168e68dcf1452 0x47342e28b47017d 0x263c1dd43938726)))) (q (q (q (w 0x4244a345c58a3e 0x15f411f874d1436 0x117423e83bb0b8a 0x30ac19383931b9e) (w 0x2af4514851f1176 0x23ca1c9d1cd017e 0x1cba28fc8f50c12 0x57442f45c589a2)) (q (w 0x127a45dd077049a 0x206440e8ea509c6 0x25363d389ac89c7 0x28a6062846d13f1) (w 0x370a55ec30322ed 0x462c4cf4bf38a7e 0x32ee34686d09943 0xd4454b8025091d))) (q (q (w 0x1cfc5bb89849b3f 0x315c2c749858e1a 0x315e111826c96ef 0x282c2a48cb31309) (w 0x32ce39f8eb31b66 0xf226e1cedf10e9 0x2af46e7c5290a76 0x1eac3ca8924957b)) (q (w 0xc648e2831a9d4b 0x2922772d0391dbf 0x6ba792c5ad0c3a 0x1c9c76441e583ca) (w 0x108c3594ec98306 0x25846cd91ee9e8b 0x3d7637e86ff0472 0x40e2682c1f71a09))))) (q (q (q (q (w 0x7040d04f6983fe 0x5b454b4f73838e 0x25945724fef8b5a 0x1dcc16f86730bf2) (w 0x154c83086d712b2 0x1bd474b4ae58e4e 0x261c4c291b2a0b3 0x22ea830c5310f2e)) (q (w 0xaac3fb50a38fb6 0x3da418e50ab8536 0x108c1ec4f698632 0x3d121ecc6450656) (w 0x3d167a083c10c8a 0x42fe14f82b10fed 0x57477c833313e1 0x217c33e8f4493e3))) (q (q (w 0x934114815b0f96 0x3c54410485f8492 0x31fc2508ba508c6 0xf6c1aa4f458aa6) (w 0x2fec37b8d38a1d3 0x68c3ed50eb8cba 0x21d20d1cee51ed2 0x223c8308ee5827a)) (q (w 0x327b4c70d10f2 0x18ac7f78d8108da 0xedc1a391eea1db 0x11440318a290772) (w 0x50409e886910ea 0x45a643e84cd0c56 0xe4c43f8eab1ed1 0x3a141bf90ec9ed3)))) (q (q (q (w 0x22ec01a84a6a1db 0x7fc0fd87f90492 0xf2c3318885063a 0x21d416b83c904fa) (w 0x15242b9856d052e 0x276483089851112 0xa0c3cb8fa11cce 0x21e47b48eab111e)) (q (w 0x14c443d88770e1a 0xda201ac39310fe 0x127c19585bd0aba 0x217c36f80391f4a) (w 0x27c463f8249049a 0x1f221b4d0770c2a 0x3eb43ed888513e2 0x2b7c339867d0492))) (q (q (w 0x36409281270ef2 0x45a4444861501be 0x2212253c39310fe 0x1de44f886731f5a) (w 0x36417885670f92 0x222430a81a301be 0x21d206cc879094e 0xc6c15381f700be)) (q (w 0xb7c5d488690632 0x13348768f5d04da 0x129c06c887d0c56 0x21e40c187271112) (w 0x21fc29888770e1a 0x2c7202fc0d50726 0x468414b82490db2 0x1c9c02f87ab0c4a)))))) (q (q (q (q (q (w 0x14c443b870d10f2 0x9b202fc39310fe 0xb5c06cca0b046e 0x1e5c4ec9061130a) (w 0xd406a805f111e 0x21e40c187270a62 0x21ec1c9887f0e1a 0x221477c8f44806b)) (q (w 0x187c4ba888910fa 0x2b942a986250c56 0xc5472e405f8306 0x89c12444a7852e) (w 0x220c2148d6490bf 0x27c6582800c9177 0x1c9c2d68fef16ca 0x20dc7734b658c56))) (q (q (w 0x118c12487f1054e 0x25d42c58f4d083a 0x5142aa8d650942 0x17c44782831112) (w 0x220c1c988790e9a 0xc443d984a680bf 0x10a4523836909f6 0x222443e88851fea)) (q (w 0x1804312862b0c3e 0x1c340c18ae50aa6 0x2222188c39310fe 0xda644782831176) (w 0x138c85182ed0861 0x35942c58f4d083a 0x2d9444280df0aaa 0x22241b4887d028a)))) (q (q (q (w 0xc44447873f0506 0x21ec01a888300be 0x21fc38688790bb2 0x21e413888770726) (w 0x17e528888a806b 0x11441dc4035806a 0xc46129827a8507 0xd21b4d1a9138d)) (q (w 0x28e412643118622 0x189c2e24431854a 0x2e6443b44a78e32 0x1ece5a783c889c7) (w 0x14c465084e3111d 0xd41c9887f0e1a 0x138c01a48bb8622 0x32848bb8dce89c7))) (q (q (w 0x223c38f8a399ef6 0xe4c43f870d09c6 0x78272ec8770622 0x774600867d1e6a) (w 0xae440287c305f6 0x10a47fa8a47020e 0x20162a9908d0c2a 0x3b9e2a9895923c9)) (q (w 0x38c12f803b0949 0x1f243f488329e8b 0x3b9c17d87f70fe6 0x221477c8f450c56) (w 0x4234402887d1e4a 0x1e64444888f0aa6 0x28cc0dc8e5d0f5a 0x22ec44189df02ae))))) (q (q (q (q (w 0x1d344458311061e 0x8941c9887f0bb2 0x370a188c03510ee 0x20163868297054e) (w 0x22ee386853f22cd 0x89443d88050491 0x21fc3c9873f10ee 0xd4271888f0726)) (q (w 0xd618882790622 0x1a2c1e490e71ddd 0x1bd43a187410bee 0x3842188c6250dda) (w 0x2e5424b44e3899a 0x14fc38689f9091e 0x2e561a583c8892f 0x1894572c18315c9))) (q (q (w 0x38461938f4a9b87 0x271c5d283f918e1 0x9c44624ba5894a 0x2036406833e98e3) (w 0x271c25081df12b1 0x60418849c7974a 0x1eb416691cf0ece 0x1c57943118a62)) (q (w 0x2c2c7a5840306aa 0x82c61c865d0cae 0x133c6f58b9695e7 0x6045794b0b8f4e) (w 0x188438c8e771932 0x473c34691df09a2 0x2bce38187a50a7e 0x1c0c26791df1615)))) (q (q (q (w 0x2e9616f89809617 0x14fc26684e3092d 0x26148d988ba892f 0xf2264cc73f0a7e) (w 0x46945004e5d944a 0x372c7b9866c9cef 0xe841a08f2714ee 0x1c3424a89f91d96)) (q (w 0xeb4315853f0e7e 0x14fc386849513f2 0x1dfc59990928743 0x25842fb837f001a) (w 0xe8437f86fb08da 0x326438f81830c56 0xeb65d28eb28743 0x25861e183c50af1))) (q (q (w 0x1e4c6b786971175 0x118c25049f98e7e 0x1bc437d8b629667 0x211c311849116fa) (w 0x30264cc87d099a 0x3d763df8ee78faa 0x3d7400b91031ab1 0x23c06f849f06b2)) (q (w 0xbc475586d70e72 0x21e42b38b1d1cd6 0x26e46acc8771732 0x21dc01a86151732) (w 0x21ea7b4c8890726 0x2e5c50387af1ab2 0x3da443e84cd09c6 0x14c401a80af1112))))))) (q (q (q (q (q (q (w 0x91a5cbc39310fe 0x20146accf5d002e 0x2b7c398808f01be 0x39ac1788b1d1d56) (w 0x159c43b839310fe 0xc46386831081bf 0x2e5c3d580df136d 0x271a402c035111e)) (q (w 0x1764402887901c2 0x223c5cb86a70ace 0x21dc01a8875016e 0x37c43d83111932) (w 0x220c2988b970f56 0x21fc3868035015e 0x37e445888f0726 0x2f3404780111eb9))) (q (q (w 0xd8c22d83270942 0x40c5e28491091e 0x291c26d8ff509f6 0x12641c686150852) (w 0x15f4445887f015e 0x18ac57243118aa6 0x37c444831110fa 0xd443f870d111e)) (q (w 0x11947e143118726 0x271e5cc8878900b 0xc4643b888f0622 0x37c1888dc3138d) (w 0x2b9206fc877111e 0x21fc58588830c52 0x37c44780af0726 0x9e48a04311806a)))) (q (q (q (w 0x21dc1888879111e 0x60c84940df81be 0x128443c80d51416 0x125437f845b109e) (w 0x15b443d83c907ca 0x32844c285490ae6 0x399c29887971f42 0x21fc3868035015e)) (q (w 0x21ea188c0df0726 0x220c21482711aca 0x12641d0484f8622 0xf54408833a8743) (w 0x89c2e185c10fee 0x6840ab82470dba 0xc640fb81d303fe 0x2dc1538149063a))) (q (q (w 0x21a403183a110ea 0x2214503887b1d6a 0x18ac5b282710306 0xe4c43f870d015e) (w 0xe8643e88890e7e 0x1c343cc8abd1941 0x213c1d049c78e3e 0x220c43b80351112)) (q (w 0xe8644580df0622 0xe843ca81451965 0xe4c43f89c710f6 0x450c188888301be) (w 0x1e6451c431190ee 0x1c7c1c9887f0e1a 0xe84188887a8743 0x2e8a188c0df10ee))))) (q (q (q (q (w 0x27e40d68b9312c2 0x1cfc386853f1176 0x163a427c7930e3e 0xc3c42788750292) (w 0x10a42aa82730932 0x2bc58588831112 0x1e4c253887d006a 0x21fc386831101be)) (q (w 0xe8443d44a78726 0xe8606f8877094e 0x13ec3b38f931d2d 0x21d443d81490b16) (w 0x18847598af322f6 0x1e4c39f870d0742 0x2bc58588830aaa 0x21fc06f8311006a))) (q (q (w 0x8dc57a40358726 0x475413687670ec6 0xc4609e831a81bf 0xe861ed84070791) (w 0x3992253c7f91905 0x1c2c6b3462186aa 0x18bc72c8dc8909f 0x25863868657068a)) (q (w 0x12324e3c0b71df1 0x1c3429489f988d6 0x2af617c902e9473 0xe3c43e4af39e8a) (w 0x18f42df84a50b12 0x255c3478e250da2 0x190432f83c90b52 0x13ec294883b110a)))) (q (q (q (w 0x1c344cf8b5f1836 0x8744438ce70e7e 0x1d8472983c88b13 0x28cc05784910a52) (w 0x255c3488ee10de2 0x162414b82cb057e 0x384673870d043a 0x35b443a8555027e)) (q (w 0x1c8c43c458990f6 0xb2c4ab8ee115eb 0x255c57a89b49617 0x267c60d85290cbe) (w 0x15f438684991616 0x19041938c4095eb 0x1d8472985789617 0x2bd22bcc78d0a52))) (q (q (w 0xeb42c4c87b0b12 0x2d9607084a4875b 0x12540578a3315e9 0x15e436886f10756) (w 0xafc4ab86911dc2 0xa5c2be870d0932 0x136c10e863d0596 0xeae2be84991112)) (q (w 0x18f42bcce410791 0x126444484db043a 0x267c29d85290afa 0x40a21d5c70d0756) (w 0x272c456499f8842 0x2bd6021883e915b 0x2e5e16589571dc1 0x1c025e2c6df1291)))))) (q (q (q (q (q (w 0x26142d782d70512 0x26d4294846b1cc6 0xa2639f870d1d66 0xb5e32f81bf0d9d) (w 0x1a443b388bb0511 0x1c344da8aeb0a52 0x101416b42898e7e 0x22ee0d48ad285af)) (q (w 0x2d7a4dac6df1441 0x56c52e4ad38dea 0x1c3429f8dc49907 0x422c3a08b949933) (w 0x14a41e44cb39a7a 0x3b8c40591589b87 0x14c41908ee90b4a 0x389637b848c9b8b))) (q (q (w 0x10f485e84110d9d 0x34dc16b8a589ca7 0x36ca16bc68f0e46 0x1cc0424e598ada) (w 0x3aae15f919e80e7 0x6ba770cdcf1965 0x1d0c53690e71c96 0x3d1631886570dea)) (q (w 0x392e10e8e4b057d 0x21f27b4c3051b71 0x21e27b9c8871b8e 0x21ea7d2c2711e56) (w 0x25ea7e1c22510ca 0x3f0c43b4ff599ce 0xf242b68bd0a053 0x339c4c287231416)))) (q (q (q (w 0x40a4298888f10f2 0x240638f2297a3 0xf242358e2301f2 0x6b4014870d19ce) (w 0x223c29882d11122 0x42cc348888e9e47 0xb44448820b1e46 0x2e9443c4f238a62)) (q (w 0x1a3c16b85730f1a 0x2e9643b888f13b2 0xe22830c5310e1a 0x54c0f7841515ea) (w 0xf0c2b9878d217a 0x2244349843d078e 0x1b44312888f05a2 0x1264448820b0d26))) (q (q (w 0x418401482d1087a 0x29dc0a94af58a62 0x42cc105821f13ea 0x2bd47748f0b0822) (w 0x18824fac5310e1a 0x1886298870d1b36 0x2cb257acf451965 0x1a6c7b44ebb9d76)) (q (w 0x371c3398d488d37 0x2c424a8c250de2 0xe4c5198b45015e 0xc3c4dc4c258e1a) (w 0x16a461285be9a93 0x32844ab88871a92 0x22147bc8875140e 0xa5c3208d6d130a))))) (q (q (q (q (w 0x2e4c1f283cb13b2 0x399c386873f0a62 0x19cc0708b2c984b 0x221c30a83610f1a) (w 0x3e84781887d060a 0xc3c3a6909f1112 0x147e749851e9adb 0x11ac2b68d811ad9)) (q (w 0x1c347338c2515da 0x427c6124aed8a62 0x1a6e298874d0d36 0x13346b6c4370b35) (w 0x3c0e04e80d09d27 0x13345a78111092d 0x1334221859a892f 0x197437b86209ed3))) (q (q (w 0x1c346e28d830ece 0xc842d24dc58a62 0x41863b391bd1f43 0x12347138fa11dfd) (w 0x371483086f70c42 0x3992310c5310e1a 0x1bb44a64dc58dee 0x1d9c2e48dc4929b)) (q (w 0x3716298870d1b06 0x2532713d1b90791 0x14c438687671b8a 0x15cc88b494d899e) (w 0x219436f8f109b8b 0xb444484e6581c2 0x224617a87f685a3 0x162c7d0c13f10e9)))) (q (q (q (w 0x14462888590a0c3 0x384515508b8842 0x215c1b84a2b85fa 0x28842f181db07f2) (w 0x25643bc8adf04b6 0x154c75382eb01c6 0x2886311918c90af 0xeae353872b0755)) (q (w 0x2072107c20f035d 0x34b45974ea79e82 0x1c347128766a13f 0xc640ff88349c4b) (w 0x109428850a3863a 0x14867ab85208a23 0x3d5e33b83671331 0x1a0e3b981df0d05))) (q (q (w 0x3eda876c6d712b2 0x3ede24f84a10072 0xd8436d8e830949 0x14042c54e839292) (w 0xeac2c451178a96 0x1eb418789370b13 0x1eb41878588a283 0x459e17f87788b13)) (q (w 0x28ca8b4c0171eb9 0x3ffc4104d599ab2 0x3a0c36b84630fd2 0x30647af4e839292) (w 0x301c1788a4d17a6 0x428c40990aa949b 0x1eb47075183903a 0x462605b8a329c1f)))))))) (q (q (q (q (q (q (q (w 0x40ba822c0db2089 0x25fc12f82e705c2 0x1fd40ed8d10a31b 0x2a12688cdc715ba) (w 0x2a165af84fb052e 0x195c39f8e630f2a 0xe5c00a833ea31f 0x203c7ce433f8736)) (q (w 0x42d28cbc33f1f3b 0x15c3e8800508ca 0x2d141cb839b002a 0x2c451950b586c2) (w 0x467e37a85fea333 0x1f6e40e87db2145 0x2222851c5112305 0x1dbc3a68c49075a))) (q (q (w 0x22241d5887a875b 0x1dbc3a68c49075a 0x296c15891888757 0x221c28083f113d2) (w 0x20142c782f905e6 0x15544c08b6520c2 0x8fc01a851101fa 0x118c29043ab8756)) (q (w 0x162c7a684a107e2 0x15540708b650b1e 0x14067bb887a875b 0xe4c3a683ab0759) (w 0xeb609f85008757 0xeae82180ff0756 0x28aa280c2251ab1 0x296e4478a2b8aa6)))) (q (q (q (w 0x20643f543ab8756 0x3dde1d589b89ab3 0x26148d291bf0511 0x1c8c386879518fa) (w 0xc6417187f68513 0xa9c40e81ff03f6 0x418620e911710c6 0x445e31b83450765)) (q (w 0x1aa418e82411b11 0x6c40bd42418d5a 0x179c8498a0b026e 0x88c11382411dea) (w 0x445c44285a90dc2 0x127c06a803906b2 0x118c27384e50942 0x21f403190611eb2))) (q (q (w 0x3ad4523841d10d2 0x1d3439f82891112 0x15f438683930932 0x221c18783ab10f2) (w 0x105c7a6823f006a 0x3ddc2c584fb0b1e 0x3d34526858e8073 0x19d4753413796ee)) (q (w 0x2ddc74181370346 0x221c7a68039111e 0x3ddc1d5823f006a 0x4de13788768073) (w 0x15541d588790072 0x292201ccf77028a 0x11146e142418c6e 0xd147078e4b2192))))) (q (q (q (q (w 0x20ec43e91910cae 0x18242ec874d0f5a 0xe430686010c0a 0xa2601c8aa510f6) (w 0x23ea1d5c035110d 0xa241d544e78c2a 0x195c5428e628513 0x463c41d4a4d8e7e)) (q (w 0x176414480390c02 0x230a542c039154a 0x1732552c8cf0c2a 0xeaa5bbc3df07b6) (w 0x215c4474a85950a 0xe4304860d10f2 0x272c1d58a850512 0x21f2144c8792086))) (q (q (w 0x2a1644488578c2a 0x181446f4e839e4a 0x20ec01c4ea791c2 0x235c2c48a5a9deb) (w 0x162601c860d115e 0x22e44708a2b2281 0x2fcc229886a9457 0x162443d87ad1c1e)) (q (w 0x195c01c86011456 0x21e414489cb1dea 0x237c30988d68b13 0x16244e580349457) (w 0x227a144c289028a 0x2d1c01c45898c26 0x139e273893c94b7 0x2fce44b86151145)))) (q (q (q (w 0xd4503816b1d05 0xa2601c8289168e 0x383e470860d11ad 0x373a741c26f0069) (w 0x1e5473189d305ae 0x23ea16bc6570e1a 0x22ba7acc9370c1a 0x21f245cc8b90c1a)) (q (w 0xe4830c8870c1a 0x1bbc0c8826ca193 0x39ac43b51418dfa 0x3b6c3b55189911e) (w 0x3b6e37a870d1e96 0x21dc76d853f10e9 0x17340ab82d72312 0x1c3486483452132))) (q (q (w 0x3ddc14480390c02 0xa241378ef50cae 0xe6144826f006a 0x296a04fc09f01a1) (w 0x183c46f40398072 0x3a0c01c4a5b91c6 0x159c69640398512 0x1c348754289963a)) (q (w 0xeba696c4cd0a62 0x3cf2741c3b90086 0xdb40eb817b02b6 0x2cfc7a089f7180e) (w 0x19d42b38b9917fa 0xe4441436d8b52 0x3dec4bd878c967f 0x1c345d2888f19ce)))))) (q (q (q (q (q (w 0x21e479588770a62 0x371c339827504e2 0x21ec01c90a910fa 0x3e944474ba5910a) (w 0x18f478591d11fea 0x21ec755821d174a 0x14c401c870d2152 0x3d5c1b64ba5967e)) (q (w 0x30944478889110a 0x16ec43d8f790f5e 0x3c421b6cb3f174a 0x12747a14ba597e2) (w 0x2fc61538eac893b 0x1fcc3e490451a15 0x27da612c2e1106a 0x127633a8bfd093a))) (q (q (w 0x2f463d589f517a1 0x27d63d589f51e45 0xc3c420887712f2 0x6cc00d91ca9d5b) (w 0xa5c6c48c41062e 0x1c3473389d90c82 0x12744474edb8a62 0x21041748be11db6)) (q (w 0x2d144428ead1112 0x2f4224ec36d167e 0x2c2c1d749f593ea 0x18f42278d3906b2) (w 0x21f4398849f099a 0x159c1448b1d12b2 0x2214298870d05e2 0x2cfc1b6830f13ea)))) (q (q (q (w 0x3e4c24b8f728513 0x2e4c8da826f0ce6 0x27644c28d371416 0x223c39f87970e46) (w 0xc3c386888510f2 0x127459f853106da 0x474c44444978512 0xdb41448497093b)) (q (w 0x11141e442899076 0x53c808436d8872 0x32cc72589a0892f 0x16c43a685311cbe) (w 0x268635386570c62 0x24947708e4b1835 0x18c438689a111ba 0x2c324d0cea50cae))) (q (q (w 0xe4c4d0892505ae 0x14c457a908685af 0xb5e75282d7124b 0x223c43d869b15d9) (w 0xe485882d7167e 0x47043c542d785d2 0x1e5c33188790e46 0x223c34dc73f1cce)) (q (w 0x2cfc14482df05ae 0x1a6c505887885af 0x223c73386651302 0xb5e1448b3f05ae) (w 0x1a6e59682590bd5 0x19d43ba86d51e0d 0x276685489249343 0x27d64dc82fd05ad))))) (q (q (q (q (w 0x27d4444856713ed 0xa2401c8b3f13b2 0x1eac49249d985ae 0x276459f849d124b) (w 0x220a16bc2d70512 0x90224ecb47124a 0x286a4eccd810df6 0x1c343a6888f1aae)) (q (w 0x26824fac5310072 0xeec44489f505d6 0x9d443d89d910fa 0x14c4492887702d6) (w 0xe424e82d7167e 0x6641dc40398512 0xe601c88868513 0xe1216bc9471199))) (q (q (w 0x12762fa85f7009e 0x1daa01cc0350071 0x272c01c49a187ca 0x8fc4fa83ba9397) (w 0x27d64e58039167e 0x27d2576c2971431 0xe24e5c9cb12f2 0x68201cc9cb0776)) (q (w 0x23c7ae424f849e 0x272e0f381a08777 0x2adc0d78b6312ca 0x1bcc11a8233001a) (w 0x283e507910293eb 0x2c2e39d82f50eed 0x5743f78299048d 0x3e540be8f530fce)))) (q (q (q (w 0x29545f0825d01c6 0x131c25a47e7844a 0x18ac2fd4b0d8ae2 0x99c3c54b1d86f6) (w 0x4442596c7290ae2 0x142c3ac4b3f8992 0x11a426084b497a3 0x2e1e3458b869967)) (q (w 0x12d269bc7b51bd9 0x116c25f4d578dd2 0x294e529847e9c97 0x1632733c6270be9) (w 0x19044d44ea58ab2 0x425c2838f5c9d5b 0x194276dc7c51042 0xfcc4d84ee187aa))) (q (q (w 0x52c2c749b19a1a 0x3c8e3cb8cd89deb 0x294145810d01f1 0x71c085802a9e7b) (w 0xea400681ab0396 0x12d46f7866d073e 0x1d9c3b486e30e16 0x11620e3c0a51e7a)) (q (w 0x202e1e283c71016 0x202c2278d812379 0x202e23585250e82 0x181e19786071881) (w 0x2202405c70d1015 0x93443b4f738726 0x46f42e9829702ae 0x1bbc1cf83a70ece))))))) (q (q (q (q (q (q (w 0x12e425b873d0dc6 0x167c0a981c71392 0xe7e2cd8451089e 0x1d9c0e386e30971) (w 0x11bc508839f021a 0x167c3a083c51ee6 0x71e292859b089e 0x3e425b800b070d)) (q (w 0xe1a1cfc28b1e7a 0x1b8c7ed43a79bde 0x2f3a1cfc39f0ece 0x6ba4e4c0bb054e) (w 0x37bc07483871912 0x197c3608e57096a 0x212c3b387690dc6 0x11bc50880f7021a))) (q (q (w 0x28942cd859f078e 0x3dcc086c5250e82 0x11540e3859f02a6 0x3a2644c5250b36) (w 0x395c6f780a504e2 0x11bc508839f0e4a 0x71c1c983c71102 0x167c64481510e82)) (q (w 0x9a42fb4c898a4a 0x212c3b486c10d76 0x37bc0528f3d01d2 0x28441cf87251cae) (w 0x166c3a083c708de 0x9a6292859f02a2 0x6ac7bbc70b0cd9 0x3cf407c87670ed2)))) (q (q (q (w 0xe7c3928e57014a 0x53c7b9846f1422 0xf1c0e38c8908b2 0x167c2cd8741078a) (w 0x9a40a941c78a4a 0x6ac385866d08aa 0x3cf407c87670ed2 0xe7c3928e57014a)) (q (w 0x167c3a083c5078e 0x284423785250b36 0x53c086845884d3 0x167c1e283c704d2) (w 0x21fa086c5250b36 0xe446d42699016 0xb0c085439f91b2 0x11ac6ea88b309f2))) (q (q (w 0x21fc29287410072 0x167c3a088b10ece 0xb0e0e3810d0a4a 0x37546cd809f09f1) (w 0x8fc43f870d08d6 0x1d04134814f0586 0x71c292859f0b36 0x13e4145810a813f)) (q (w 0x14943a0846b1baa 0x1b0431a91bc8217 0xb0e3b1859b0e5e 0xbf42b380e10269) (w 0x13e448588c501de 0xb0c37887170e3a 0x1d9c08588fd120e 0x1d04086809f13ce))))) (q (q (q (q (w 0x71c292859f0272 0x27c2288268813f 0x27e0e385250b36 0x9b2077c03910fd) (w 0xb2c3b4410b809e 0x47344f3410d8cbe 0x1ebc3104135922a 0x9a61ba84b4838f)) (q (w 0x3102161c56f1ad9 0x131c13442cb865e 0x334400642698ade 0xdd466f8f7f08b3) (w 0x18862b784c7086e 0x1c76263856f1a61 0x3bea405c6fb0969 0x100c1e448b18e42))) (q (q (w 0x265e37189969167 0x355a644c56b013d 0xbf44bf4d318dc6 0x2c363908b0c9aaf) (w 0x29526b6c0d51c51 0x3a44df4e2985fa 0x1cf45194f3d898e 0x14e4298887f10ee)) (q (w 0xb1c14b827110f2 0xedc1ab85c90eca 0x34c47058f3b0762 0xf24161856f0a62) (w 0x3224662800d1d22 0x3bfa7d2c7af098e 0x110c01f83b10642 0xdf426387af169e)))) (q (q (q (w 0x2f663768bd8969f 0x2f644cb89ed0ec5 0x27b602d83b0932f 0x1ebc29a899707ca) (w 0x2d3c1be8443098e 0x3a24cbcfa5001a 0x2f664cb8b4f800e 0x3e962ab867b0ef1)) (q (w 0x39e27dfc60b1f7d 0x327edc6950702 0x258a073c0e701ca 0x127a7fac64b0c86) (w 0x3d1a808c9c5224a 0x1fca822c2ad053a 0x1a8a854cd8b1862 0x15c482d50b18f0a))) (q (q (w 0x1cfc3dd505b8e42 0x682864c7690ed6 0x5b42e990eb803e 0x423c0278fb2a207) (w 0x2e54297848ca223 0x377a892c7110792 0x30828c4c6eb0dfe 0x27ba610c1f903f6)) (q (w 0x12d24f7c715019a 0x23128c7c6f30dfe 0x236a8c8c8c70726 0xe7e1cf91a1817e) (w 0x19563fc88530ca9 0x427a5ebc42517ad 0xa9c7ad509f8aa6 0x186e30d85d2a353)))))) (q (q (q (q (q (w 0x1aca8d8c2a91eb5 0x27407551b39fca 0x1adc216887081d7 0x46de0fb82131ed6) (w 0x55c36c8ead0ba1 0x3ab6154824d0492 0x23fe1c9803911fd 0x2fba8dec6db1ff5)) (q (w 0x1ec46f451c18aee 0x15c44b58b0ca38b 0x213e32b884ea397 0xcfa0fec3d303f9) (w 0x3e128e6c6430d62 0x15c445851d387ae 0x3d0e1758f429163 0x478e24784fb0eb5))) (q (q (w 0x478a8f2c1470409 0x33e28f1c3270b7a 0x1e545af4cf99a1a 0x14dc7064d0d8e7e) (w 0x1ffe3ff82049c1b 0x41528f3c0d512fd 0xd942f55055816a 0x118423f51e982f2)) (q (w 0x47b61c38cb2a3d7 0x4a62c381290b21 0x2d328f7c403070d 0xbf466e4b4d8a5e) (w 0x47ce565847ea3e3 0x80a8fac5590b0d 0x2552101c39b0102 0x12fa8fbc3290c92)))) (q (q (q (w 0x33ec2f251f981d2 0x13fc6654cfb8bce 0x47ee2b88b149997 0x47f62b585230b3d) (w 0x47b61e3856b23d9 0x2cc628c8acb1661 0x2c728ffc47b0eb5 0x14cc4f74b1d8e4a)) (q (w 0x48062a4895093df 0x1b6c27d8a0d0b7d 0x28367fd8297090a 0x190470d91570ead) (w 0x132c31f89aea2af 0x48163c984bca407 0x1a8a8fbc51523ed 0x481e2fd85f503da))) (q (q (w 0x1232904c4c10919 0x142c2c3520b8e2a 0xacc0ad90dea41b 0xad43ad520f962e) (w 0x4436301910ca423 0x317a909c4d10919 0xcbc7fd85c7048a 0x485e0c185fea42b)) (q (w 0x4866214854b0b0d 0x37ba90dc56f1bdd 0x2a3c73c521d8ad6 0x189437a87450e8e) (w 0x2a3e3cf8db30d12 0x27a73cc6d70945 0x3b3452f521f8f2e 0x1d5a910c3af1d9b))))) (q (q (q (q (w 0x488e3fc8fbb056e 0x1b9c37a83e31341 0x16a48248cf09343 0x189c1bb8cd299e3) (w 0x20cc8a38804a44b 0x26ce4d9847c9067 0x451e210850f0b21 0x20a5c3c381170d)) (q (w 0x1732204c08b0812 0x3782316c62d0cb2 0x1b645aa5227844a 0x48ae52388faa453) (w 0x12ec277840b1729 0x3386392846919c2 0x1c942fa84110969 0x1c941c08b36a45b))) (q (q (w 0x335638a8cd4966f 0xc7289dc52f2275 0x25fa917c1bd036e 0x16b4433523185be) (w 0x33562368cd490cf 0x1d6a73dce7b0da1 0x46a15bc2b70c96 0x385a16cc11305b2)) (q (w 0x44548614e17855e 0x458a88ac70b109e 0xc9c57d51638836 0x395a57dc48108fe) (w 0x1ec42cd52338ad6 0x16b430d5235887a 0xdec83c461b8e0a 0x48de2958490a0f3)))) (q (q (q (w 0x1c5423680c70921 0x132c31c89aaa473 0x6d40d9824ca477 0x27ae01289eaa47b) (w 0x30fa91fc2af1a5d 0x2cb45b852418f3e 0x2cb659f86e50dd2 0x490e2858c6f0b21)) (q (w 0x1b4a922c6612279 0x1512923c6590c62 0x3912924c3c3078e 0x101c9124e458c66) (w 0x399e73392070786 0x1b61e2853700d9 0x1f2903c3d31f09 0x1c1c4fc41f383e6))) (q (q (w 0x48960f881ae93f3 0x342925c6030595 0x3c0c64e524d800e 0x2ede5db8946a49f) (w 0x3b3e6f486e71d9d 0x1b941ba837b19ad 0x1e742b88b3f1a62 0x4892928c71b098e)) (q (w 0xa1c36986d10392 0x2dcc0d98d88a44b 0xe0c6c34d898c8e 0x180e3018c40a4a7) (w 0xaf419252558c86 0x496633989c4a4af 0x350a92dc1930bed 0xafc64f4d43888a))))))))) (q (q (q (q (q (q (q (q (w 0x15c4547420d841a 0x2b611d80ac993f 0x1c0292ec3410791 0x27405084b909ea) (w 0x338405387008143 0x284248849309e2 0x16b4392871108d2 0x13d63928b86814f)) (q (w 0x2e545c3c6592185 0x497e3398bf499c3 0xe1a053c009014d 0x253a930cd191c6a) (w 0x104c0f9526385e2 0x104e0b6824083e7 0x444684791110709 0x2742932c7a11b65))) (q (q (w 0x50c2c8526785fa 0x100c4b5876ca4d3 0x16a4606526b880e 0x40ee33a903aa4db) (w 0x832619cc331a15 0x645c8420d8f5a 0x49be3398cfa9a17 0x45ce390917322ed)) (q (w 0x45d26d1c55b1b45 0x11fa8bac7990e42 0x2b8a685c47d1a16 0x1e648b95177827e) (w 0x49ce8c3800ca4e3 0x17ea93ac3590bc9 0xdec2d6861d03da 0x1a7634e86a30e4a)))) (q (q (q (w 0x3c8a351c03b02f5 0xf0c2bd4f238ae2 0x30a63908c288af7 0x3816229863d1c09) (w 0x1dda93bceef1989 0x8847ba4ac7958e 0x1a3c2bb8c289eeb 0x2b861948ae09853)) (q (w 0x1dda27ac61909e9 0xba472a46838d06 0xe740198372a4f3 0x10642c3527b872e) (w 0x1745ff45578aae 0x16b430f8f9897ff 0x49f63908c949f33 0x445a6e0c3831b81))) (q (q (w 0x125293fc05b06f2 0x1c441a2846d018a 0x4a0e2a789e8a503 0x327eecfd51fb9) (w 0x37666fa8dd9013a 0x1b326f2c55b1bc9 0x6e42e346cd8c62 0x4a160ba8b749beb)) (q (w 0x4932943c7b52275 0x3f2427c524d8016 0x15bc1e44fc9891a 0x6d418d52898ad6) (w 0x4a363a28cd6a517 0x4a3e388835118a5 0x339a909c7072425 0x7c452c4ce78f2a))))) (q (q (q (q (w 0x3a5e39f878b1d2e 0x13146ce8dd91959 0x106468a529188d2 0x1c343ca8e96a527) (w 0x4a5e0f7807ca52b 0x3e1a94cc29103c9 0x1dfc2cd859f029e 0x1844718529b8f0a)) (q (w 0x16b430f8a6ca53b 0x8c1f38352a53f 0x190c53e8ffa87cf 0x1d1c8734a7d865e) (w 0x3fd2950c6d10f0e 0x1d643ad86d51866 0x8943048a330162 0xfc44d852a3856a))) (q (q (w 0xa1c0df81e49363 0x2dac23880e883cb 0x4a963908571096a 0x321e37386e3190d) (w 0x25942fc8d2504d9 0x349639386250306 0x32d61c2840b1969 0x4a9e17682e30f85)) (q (w 0x4aa6393837f20fd 0x942239c4731475 0x1c4c0b785cf0392 0x4aae1ac8e849477) (w 0x326b0c7131ac1 0x5c60068171152e 0x2a5e393838320fd 0x32541c46f1505)))) (q (q (q (w 0x21fa061c0c30192 0x2c64473507f9ee6 0x9b258cc24710b2 0x21c2956c7010f06) (w 0x155473452af8282 0x4ac65ca85cc9cd3 0x61c0b380d9035d 0x366393861f1c3e)) (q (w 0x1364959c711172a 0x62c1c1837f009a 0x23e45888896a56b 0x2c9448952b791d6) (w 0x2c96482893b1146 0x3474282732569 0x1e442ca8788a56b 0x4ac638892b0a573))) (q (q (w 0x4aee48383931229 0x8dc2e7816722f1 0x1c9c06c92ad07ca 0x3667d6861f0b5a) (w 0x2c948dbc615236d 0x1e3a592c877256e 0x21f23c7c9050e7a 0x2c9436f878f236e)) (q (w 0xf6c1f1895f0b36 0x68444585d1037e 0x1dfc07d866702ce 0x9b450583070f0a) (w 0x34c06c86eb0e16 0x9cc33992b308ea 0x10c026861f1f5a 0x9bc393838306fe)))))) (q (q (q (q (q (w 0x4ad400683c90316 0x1234295924c81b3 0x1d2a07dc46b0926 0x29fa0c5cb41035a) (w 0x140c83241bf865e 0x60c808447588be 0x127c4e285db110e 0x176e05f845d0c02)) (q (w 0x1aac1fe84e11479 0xc5c3bb877503aa 0x262c39989a907ae 0x11141dc474b8552) (w 0x74c1e889e88eff 0x30c418e83190eb6 0x356441747859b16 0x3c04427437186e2))) (q (q (w 0x268a3c7c6572186 0x262c3ab8f9f07ae 0x1ccc3ac84e10e66 0x20be4e8894f07fa) (w 0x257e37a874722f1 0x1a165ba86851331 0x365253fc14f1b55 0x1c848fd4b258e22)) (q (w 0x163c27f8f4e9683 0x3a5a6accf4d0b16 0x365629c870b0f2e 0x1cc436a8de70f21) (w 0x2d5e2d38b569e03 0x1f24518832d1dd9 0x1a045a187f703fa 0xc5c0db8756865b)))) (q (q (q (w 0x177c12d41b7855a 0xcb424d822b1822 0x253c5f08ba50aba 0xcb224dcb4506c2) (w 0x1dc4402894908c6 0xd845a2849b05ea 0x19441998396865b 0xcce40e8c7f07ea)) (q (w 0x7f451883d11d71 0xfd486c87c48937 0x118c23289e90666 0x214c4e284a5093e) (w 0x1fdc3fc87f31e8e 0x253c0ef89c48667 0x4d638181348bbf 0x3fba3b8c70323bd))) (q (q (w 0x7c48584ba58c3e 0x31fe3cd8ece9823 0x29aa75cc56d243d 0x1c1c2e24a6b8e16) (w 0x3b3e37390588b8b 0x2532776c52f1ed1 0x13344e6494d8f4e 0xb0e26382c2939b)) (q (w 0x18b27a7c46f2439 0x18bc6a1462d8e0a 0x39162688e449a87 0x49aa7b4c4c720f1) (w 0x15048e14f9f8aee 0x41663d691369fdf 0x3502755c7ad1d55 0x240364d418c26))))) (q (q (q (q (w 0x41961c0922c80db 0xdc283cc1e52449 0x1bb48d643718076 0x31163178c44a163) (w 0x4452729c7ab1ca5 0xcbc4d950d98cae 0x33be1738cee9367 0xb6a88ac727242d)) (q (w 0x30847af42dba3b6 0x1abe35791cc9843 0x2782733c7191ccd 0x183449a4f5f818a) (w 0x1814496513791f2 0x113c92051ad926a 0x230c30688cca36f 0x2f840978804a387))) (q (q (w 0x3a8c84e80db0136 0x21dc4dc85b1044a 0x2bc05f845d140e 0x26e1c6830f04ea) (w 0x1742097c3931119 0x28cc0ab875122ae 0x21dc43c815113be 0x4bc5918a0710ea)) (q (w 0x120423f832709f6 0x26c05f86010726 0x43d204dc45d04ea 0x2d405e822501c2) (w 0x2fc444860910ee 0x9d41c6809b10f2 0x409c756409b84e2 0x392213ac0bf0c02)))) (q (q (q (w 0x11ec86b90170c82 0xb623a8c2a9064e 0x21ea591ce1b1f02 0x49c18c427584ea) (w 0x35413682df1c37 0x34251849f0472 0x60c39392a906b2 0xaa48a185ad1d0a)) (q (w 0x9d405783cf10f6 0x4bc05f860108ba 0x2fc5a383930136 0x2fa13ac0bf140e) (w 0x88c43244a3940e 0x273c33780af1476 0x173c193834310f2 0x1c4c0b58c2b04de))) (q (q (w 0x21ec5a388770b5a 0x26c1c980bf0c02 0x496a04dc4a304ea 0x223c34492410e3e) (w 0x94414b8fe684eb 0x9d444689cf015e 0x359c19389f50c82 0x5ac6158d61230a)) (q (w 0x2fc30083930e26 0x9d62d6809b089e 0x223443c8d9910ed 0x1fd2251c45d0726) (w 0x3c7c26f89f58ac6 0xddc39983c90bb6 0xe4c2518e85111a 0x1a9c30b88491062))))))) (q (q (q (q (q (q (w 0xe3413a85d90b62 0x28ee04d9119017e 0x223c5478db112f5 0x26c2d691191476) (w 0x27d24bdc0bf0c02 0x1ccc25185db1e3e 0x27d61c9888d111e 0x27d4251855d0bb5)) (q (w 0x128e1c9888d111e 0x128c920818f1f65 0x20c4227860112f6 0x26c35386171092) (w 0x17642d8838d017e 0x315c370427584ea 0x274457782df01aa 0x4242251c45d0e66))) (q (q (w 0x3d0439984a31e3e 0x185e22e849f0ac6 0x3242418c343170d 0x140c8318fdf19fe) (w 0x39621dec45d077a 0x2232424c79f0e8a 0x149c69b497b9692 0x21d45c28f7893eb)) (q (w 0x28ee2b6844f13ea 0x38457485dd15dd 0x28ec43d8887017e 0x117404d8275176a) (w 0x28ee43c8393111a 0x2ba632d82151b09 0x1d142b6878b1416 0x2e1e300879f0e46)))) (q (q (q (w 0x176a5dacb7910f5 0x2e1c446888f0ace 0x2fc1c9809b1476 0x2d0c8228ec48bb7) (w 0x207485286810fe2 0x22d645a89c49477 0x350a5c3ca0b1719 0x21ea62bd119032e)) (q (w 0x87443c8877244e 0x33fe88c816b02ae 0x26c6ccc79f111d 0x15e62bc888e9cb3) (w 0x26c05f86011a86 0xc6a762ce590bb6 0x15cc3c682df0282 0xf2443d88690d1e))) (q (q (w 0x87410f8cff111e 0x176c04d8ec503ee 0x42ca67fce59025e 0x1ed410e856724b2) (w 0xbac0db8a3a9cb3 0x221c72c887b13ae 0xef478f905f10f2 0xe3422e8cff0e66)) (q (w 0x9d42d8809b0d4e 0x1c8c5c34a3b825e 0x2ba63008ae9170f 0x223c5748c571085) (w 0x2fc51d85db0136 0x22d22edc09b1b32 0x117405f88438ace 0x9d4443812f0bb6))))) (q (q (q (q (w 0xef42dc8c9084eb 0xef605f85031fbe 0x176e05f82751075 0x21ec0a089e31f81) (w 0x7dc5bd886912be 0x1e7c9208e051522 0x3eda4afc44f0d12 0xef42ec89e38ace)) (q (w 0x1a9c13a88851a02 0x176c4af888f20be 0x11741c9888d0136 0x26e05f8601071a) (w 0x490213aca1f1535 0x78c2fb45db96f6 0x78e38f86f5153a 0x1a24424915b1521))) (q (q (w 0x1e2a4afc79f0c02 0x6840c6899304d6 0xf2400f87450ada 0x10f42248353000e) (w 0x196c86981670da6 0x6a44af8969042a 0x22e2135c79f0c02 0x50418e82a904de)) (q (w 0x87410f88e110e6 0xf24224924703ee 0x3492439c969126a 0x9bc457495f8d12) (w 0x21b40a0831d0552 0x7dc10e821f11ae 0x23e41e48449248e 0x257c4b488730c1a)))) (q (q (q (w 0x2e1c50585730ada 0x26c135879f0726 0x470a137c477017e 0x21b604d80bf1aaa) (w 0x21b48888d551761 0x26c24c85490ae6 0x37fa436c26f017e 0x1b243688659031e)) (q (w 0x11241a98a78831f 0x1e1c37186ef031e 0x7a40c68a9d000e 0x6363cf878d08ee) (w 0x8941c985271631 0x22346f0887a831f 0x55c0b588b9044a 0x1d143c3912d10e7))) (q (q (w 0x10f422483c906a6 0x470c4b486010726 0x1e344ab826f151e 0x26c135886d0f3e) (w 0x22be0038477017e 0x1bbc1a988730ba5 0x1b2495086590dc6 0x18041c98007115e)) (q (w 0x9bc54791c312d2 0x21b43cf878d12ae 0x11dc05f809b04d6 0x7bc10f807a90e7) (w 0x1ee21e84150da2 0x7be11283931631 0x340f7818f1cb9 0x55c0b5816d1172)))))) (q (q (q (q (q (w 0x26c1e491c312d2 0x3f4471141ef817e 0xc9c1a991032532 0x1b8c37781ef0ba6) (w 0x1ec1e487450f0e 0x634439838912da 0x12643c6896b12ae 0x25a43cf860108ba)) (q (w 0x11dc135886d151e 0x1ee05f809b04de 0x63644b860d1141 0x6344208b8511cd) (w 0xe2622e8393017e 0x3af42e983e70231 0x149c8d18e230df6 0x388a439c2870522))) (q (q (w 0x2bc75e86fb1806 0xe2445c871304a2 0x25a4300845d10e6 0x1a3c1e4826f2386) (w 0xa444ab886d151e 0x1a440d7828f050e 0x26c23b826b00f6 0x34c08c4873817e)) (q (w 0xe240c78a7f00e2 0x5b40f788b90016 0xa1c439815702d6 0x470c4b489570522) (w 0x1a4454e81af04de 0x2a3c03d868f0792 0x26c23b826b10da 0x13642cd4071817e)))) (q (q (q (w 0x126439584f3031f 0x6320f7c09b08ee 0x388c29389df0176 0xd4c2e686bb03de) (w 0x55c0b5816d1172 0x9bc8e189690c02 0x2a3c03d868f0792 0x2e3437886ef0dc6)) (q (w 0x21b423b826b00e2 0x7be3cf80bf0136 0x7c35e80071a0d 0x7bc89685cf06a6) (w 0x1c45c686e30dde 0x25a4137879f0c02 0x11dc135886d151e 0x1ec348809b017e))) (q (q (w 0x1264395818e80e3 0x21b4038879f0892 0x277a03dc09b08ee 0x55c0b588b90176) (w 0x14dc1f1818d0ba2 0x470c038865900f6 0x9bc4368a8f12d2 0x1c604d80bf0c02)) (q (w 0x1ee47c86151275 0x26c42b80711111 0x1e8c6f64071817e 0x3b245a48aa4831f) (w 0x2ebc2d686010932 0x2fc1c9807b0a3e 0x30ac0b590f283df 0x4042137c5ad0e26))))) (q (q (q (q (w 0x13660c283898ace 0x147c03d84e703de 0x2fc300845d0726 0xd6433984a283df) (w 0x128e7428fad0e4e 0xf0445b8e8b139d 0x417c2ae84a31186 0x180422e90111e3e)) (q (w 0x8a436e86d9017e 0x6140168393111a 0x19cc30b888c8453 0x3a147d6872706b2) (w 0x128e2d885d90726 0x3e3c808855d1039 0x1ccc78f86e10b56 0x8a425188c311a6))) (q (q (w 0x180422e8393111e 0x6142d885d9017e 0x223c04d8071131e 0xe2445e422980e2) (w 0x6141378229117e 0x180422e839308ee 0x1c04d8071017e 0x2ef426c8bac8453)) (q (w 0x180422e83930452 0x8a6038809b017e 0x7bc35383bd13c5 0x417c3998f1f0bb2) (w 0x2fc5de8071175a 0x9be22e809b0726 0x2fc13786131109 0xe26038888e84df)))) (q (q (q (w 0x12645a48ec910f1 0xe2405f85ad0c02 0xe2604d826f0452 0x234c038898f1285) (w 0x16b404d84991d92 0x8a405f860104de 0x221a114c3930712 0x8a405f826f8c1a)) (q (w 0xe2442188f28713 0x1c41148f59226e 0x2fc1c9845d0136 0x3f9c0dd8a6480e3) (w 0x147451842298566 0xf043998fbb2446 0x2eba1c4c7f1106e 0xd0c1e444a3843a))) (q (q (w 0x13667b484f51e7e 0x13ce39a84e10eb1 0x24022aec43d0791 0x108481545678726) (w 0x6b43508fa28b57 0x1c446d46178356 0x129a350c8e511b2 0x2d0c0ef86a907ea)) (q (w 0x1af64a789c50b0e 0xa06140827f04b9 0x1c942d6861d1379 0x210e14e9132906f) (w 0x215e39085711bdd 0x3852436c7ab1b05 0x5ac6b34873818a 0x177487a48af8e26)))))))) (q (q (q (q (q (q (q (w 0xe4c01c89029173 0x16945a98f48917b 0x23e61788316917f 0x382c25a8443070d) (w 0x1bdc37683c30b36 0x404081898a9203 0xfd41f989c48207 0xaa40a0831892bf)) (q (w 0x26f653b8dca931f 0x17ae0eb81df0bd5 0x104433881a90d49 0x39140ce8a9b21c2) (w 0x113c2678de91fc6 0x26b43788707139a 0x132459649cf8c76 0xe9c69849e38f3a))) (q (q (w 0x9cc1bd80ec874f 0x34c013801d076a 0x37ea013c09d1aea 0xf8c66940d38c76) (w 0x14cc6d440ed875e 0x28ee7068cc4943f 0x29e623585231b01 0x17741b88ae11065)) (q (w 0x36c78e8be115de 0x2f021b8c0bf08ba 0x8743d08ba121b6 0x20ce6848c248bbb) (w 0x173c1f3816705b1 0x16b43828b231ad2 0x17e402481f4951f 0x30fa0c4c6190312)))) (q (q (q (w 0x14ac7654a9b8f42 0x117c23088b6954b 0x25ca574c48508fe 0xde41db497385fa) (w 0x2c663028c4086f3 0x12147fd83d71795 0x14544144b2d865e 0x1b6c52748298a06)) (q (w 0x19c25a9ccf30a2a 0x3f9a1f5c1cb07d6 0x177a5c2c64f1faa 0x403c42e45df8aa6) (w 0x2ef621792689763 0x3c2a5e0c3871671 0x80470b4c038f3e 0x2f1e3f88bc6984b))) (q (q (w 0x28c2615d083093d 0xd342474c3f89f6 0x315e0ce90e0869b 0x396a107c219041d) (w 0x8661f183e918ae 0x1d521d3c6e9074d 0x1841dc4c57a266 0x240744c918692)) (q (w 0x341e20c858e99ff 0x214c1e086511fbd 0x355680689e89a4b 0x1bdc22d8d3b0f21) (w 0x6bc54e8a809a77 0x12fc2f987909acf 0x35d639f87bc8be7 0x1d526c1c3e70399))))) (q (q (q (q (w 0x19440e881d5207e 0x27a41768cf10636 0x20744288c651b16 0x1b3632d86cc9b33) (w 0xabc3c2c7850b21 0xf443aa4de98a26 0x445a6f6c50f0b0e 0x3cba6ffc45300c6)) (q (w 0x1f0a702caef0292 0x6419e4e0d85ce 0x5246f44d919b22 0x3fec1ac8e4a9bd3) (w 0x189454d4e1595a2 0x202c6db4e17843a 0x391622492469017 0x2ea617481411751))) (q (q (w 0x28ea725c3c72519 0x2cc52e4a3b898e 0x103e2078ff88167 0x1dcc15883f51d01) (w 0x117c1e68a3312b2 0x2ec54384850dae 0x226a1e6c50d0b0e 0x41021fac90d22ee)) (q (w 0x301c7a6858f036a 0x2e6c6748c1917a6 0x1dce17881450636 0x41ea52ec3df1165) (w 0x7943674a87841a 0x15cc347843d0f1a 0x2d7c29285350792 0x396639f90870cae)))) (q (q (q (w 0x28d2762c5732159 0x3b7464c4f698176 0x188c2ed4c998e1a 0xb1c43b45db889e) (w 0x2ace1e98ab2858f 0x3b767a7921b0791 0x35827c0c019178d 0x47f26b0c5ad0c32)) (q (w 0x1d143c54f8f8982 0xbd41424fa38e3e 0x24227dbc73b0456 0x131c4054fc18a1a) (w 0x284a405c72506f6 0xb9c8234a138f56 0x1f843ec80c117c2 0x1f6600b81610fc6))) (q (q (w 0x32022b3c0390acd 0x9b23f1c9e903f6 0x3e64006823901ca 0x37040064fd18e4e) (w 0x403e8448b2e9ff3 0x1cba808c5751c95 0x25da813c7050c66 0x10c72d502b8196)) (q (w 0x288e2278a231a6a 0x3a027d8c1571f61 0x1ccc114894f1bda 0x411673e8b18a083) (w 0x1a040bb8a7503c1 0x782823c2fb03ba 0x1a040bb81e19802 0xffa82fc2fb03ba)))))) (q (q (q (q (q (w 0x41ee3a28575144a 0x167a609c2a11825 0x4572843c1510a66 0x97c12e828103ae) (w 0x16f41ea8cfca113 0x11f474f90170eb6 0x2f4458086d7017a 0x1e421eac2250a16)) (q (w 0x16f467e5091a33e 0x277c56184850036 0x97c0eb91488b7b 0x27a267ec22512fe) (w 0x395a82fd05f1ffe 0x278284ec7210aea 0x16b491049e18a5e 0x42b61f98590a14b))) (q (q (w 0x19c286dc571170d 0xdec66850f387d2 0x15bc20a50f58c46 0xad47f3441586ea) (w 0x445e10b9244a207 0x26e43f809b1101 0x16928a1ca31111d 0x39228a4c5a309de)) (q (w 0x1c444c4e49864e 0x48cc66251579136 0x1ca426380e5167a 0x470e2b58da6a33f) (w 0x11d24f0c4cd13c1 0x162c6f686bd023e 0x1ccc2ad894f211a 0x11d62858a31037a)))) (q (q (q (w 0x93235ec71118a5 0x42361598fe70376 0xf44219882d0ca1 0xbdc17f89e887a3) (w 0x142c28988988867 0x473627d8eca905b 0x50c192822110d1 0x7400651db8272)) (q (w 0x22f645e8910a3bf 0x24328fdc0391101 0x159c48748ff91fe 0x3fb62878fec8acf) (w 0x223a8fec7331351 0x61c6b35217a362 0xd3e1a783c8a437 0x21ea90ec56d1f45))) (q (q (w 0x3c9a90fc1f7153e 0xab43fc4f278302 0x22641c9889aa447 0x3fe60738ff8a44b) (w 0x399a916c53f1959 0x189e31384cb06f6 0x29a2733c1391ac5 0x9cc4644a698c86)) (q (w 0x1c0c6fd907ea48f 0x452487f85a4a4b3 0x443e285910ea1ff 0x496e2fc8193164d) (w 0x17e2934c9fb1b35 0x26fa935c68b0702 0x3b0c446528d81ce 0x1e9c6ee52998726))))) (q (q (q (q (w 0x60461c4ddd8e06 0x4ab60e48670a543 0x4ace11a80c704a1 0x43ba599c54b1665) (w 0x131424650ef8c86 0xd3295ac70708d2 0x1f621a6c3c913f6 0x7fc18981fb0fce)) (q (w 0x38c1b184a48627 0x17e41d083b686c7 0x7443f343a1876a 0x28a4065800c8fb3) (w 0x38ec6e047e7a45a 0x3d6c15388750fce 0x11a4902888f05d6 0x21fc01a88811ec2))) (q (q (w 0x1f9e5288877044a 0x37064468de314a1 0x9dc43b86290fce 0x91a3f3c72b1386) (w 0xc6418b90c70626 0x28cc2ec898b044a 0xc4e43b82a905d6 0x32b468fcddf1a3d)) (q (w 0xc4c4408469166e 0x223c1548a33015e 0x1e9c3ce8889111a 0x220c26791c5135a) (w 0x21fc43b87070fce 0x1c6439589c304ee 0x1f22189c62914a2 0x3e5441a80e3002e)))) (q (q (q (w 0x97c78e82470492 0x40a2071c22514aa 0x9e44408a5104ee 0x17bc3968e388fcf) (w 0x17be37d8a510e32 0x18a42f78d0f0bf1 0x223c175909b0302 0x1dac3c9829714ee)) (q (w 0x13ec52886f50ec6 0x17be32084290e06 0x29dc0c08d0f0bf5 0x1dac39890708e5b) (w 0x10a419784fb0e5a 0x17bc13186730c22 0x1c643208983111e 0x18443818a510c52))) (q (q (w 0x22342868875065e 0x1f9c18984fb0a16 0x98c2d385be8bdf 0x184421486b30ce6) (w 0x12a47938a7684c7 0x1cfc4d78e970ece 0x1c0c31487190f26 0xcbc2f782628e5b)) (q (w 0x38e2131c3130c52 0x2c747c186fb0ce6 0x29dc16282d50302 0x13dc1e442c586f6) (w 0x9c20283df0232 0x26fc25a8e6f1daa 0x189c37a86fb0ed6 0x21f41bd84cb058a))))))) (q (q (q (q (q (w 0x294438c86a704c6 0x1c0c13b84770c52 0x143443a872d111e 0x13ec189850b111a) (w 0x3d6a013c5b10fce 0x473c950884b052e 0x1c0c31487190f4a 0x98e3f3872d111e)) (q (w 0x9c442925f1add 0x1cb444782631112 0x142c286888d10ea 0x13ec52887e70626) (w 0xb165448876804f 0xc3c41b8a19151d 0x34c52882eb1bba 0x221216ac6290992))) (q (q (w 0x2bc16282d516aa 0x11dc06988891466 0xaa43f384fb0626 0xb16528873310ee) (w 0x2a242fb867320e1 0x1c6439982c50dce 0x37744468b1110ea 0x220c31487e70992)) (q (w 0x21dc1128313004e 0x462162ca5104ee 0x3cc04e83e1050e 0x4944878929b0616) (w 0x1e2c6f7898901d2 0x1ba469887870b36 0x15c463f86e50dce 0xb14447879d167e)))) (q (q (q (w 0x37744468b1110ea 0x1c6401388830992 0x1f9c189862904a6 0x9dc43b8225061e) (w 0x2a32013c4fb14a2 0x9c3ce8c7f1bd6 0x132413b88770552 0x262c44742c58fce)) (q (w 0x9dc43b82a9058a 0x395444142c5804e 0x9dc43b82a9058a 0x3742162ca5105d2) (w 0x35ea16ac66f0362 0x1c0c2ba8a83051e 0x260c1f18d68851f 0x45e414783c90cc6))) (q (q (w 0x1f9c314871905ba 0x365a147d29f0b5a 0x2f0a11dc7430476 0x38bc123824b01ba) (w 0x8ec0d781cf044a 0x318416ec08d08e2 0x198c1498d6902ae 0x9dc43b862914a2)) (q (w 0x1f9c7cc85ad0626 0x2234147888f253e 0xb7400643e1858a 0x21dc189815702da) (w 0x223c94f87e71f32 0x20da16eca51051e 0x11c41a9823b156e 0x17da11dd29f0012))))) (q (q (w 0xf8e55b81af1396 0xf8c0d68a890255 0x186c11d800d003e 0xa3c44783e105ba) (w 0x1c642d68f99253e 0xc4c3f384770c52 0x2234528827710ee 0x13246ee423b858a)) (q (w 0xb768ec8590851f 0x3dbc2bb86951e59 0x21f421482dd0e5a 0xa3c44180272406) (w 0x18a43f382c5111a 0x3540ba8cbe85bb 0x161c2a48e2f14e2 0xf862148ad506b2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,216055242866692),(19,136904700567617),(20,1153060607123431581),(26,139103724535895),(28,139102516093015),(35,13825794191),(47,983094),(50,9408979023552426025150),(54,8301958159064376705157),(56,123703179010133),(57,515042602433362833698198765704),(61,9298239987019668201577),(77,1013427578131259513),(79,9445872500154973249752),(80,4990076945549871644891738849583251),(83,69823915677937673894011027),(84,100067639189659),(86,7748474768760792842387),(89,210467337800197687965095346180),(95,66527433515093),(97,99516339626118),(103,117110136283270),(105,1121530463808921815),(108,42374010715946587046437488984683856004),(111,2854839792045954074922703708873050319756689558),(113,30528586971505176942649382),(115,118209782145156),(117,117657878831238),(118,574473095154568256077478568134),(119,139096341798996),(125,73752555643291295095881863),(127,524340),(129,572025874367619093),(133,74356280566225577106915463),(134,9445872508950931841197),(148,53332488618047),(149,628947897750361596845895303334),(151,8322211925),(153,77380661420849020725223623),(154,139104664338552),(155,1499188),(178,1044930232447017093),(184,70126147164364877029589126),(189,2140065532221906542598),(195,9408884439714383716527),(196,596759038545247553771170816135),(197,76776087835077566113988807),(198,8486403079601895841820),(199,77077323035185856701276317),(205,594282856124500891624589729940),(209,14905541230836763238432),(211,220455974060076),(219,563017027993190445),(223,3984965149814021595209),(226,633902378470293668717298966711),(227,76472970819351584565690561),(236,4501275802401721557015),(238,30239925592079),(240,38387453335714109019439118),(241,77078282337941882249027756),(242,12819341489),(245,1013428127551529110),(247,9372026963314304802901),(249,16040190086),(254,468425493705203782),(257,50512773408518054708769997407696289825),(259,12953534641),(260,12483698833),(262,1139543212245393585),(263,132503634845841),(268,633898146455049163784050024649),(276,572025875844210733),(279,14646976032994075500562),(285,1121528264114610241),(286,71335183677927803335647252),(288,1031448573777617060),(295,8560104498501950546056),(299,38388006895679902000422967),(305,626472924403044525763824721985),(306,454914145604149268),(308,9076811512392852299977),(309,631422266118165427859403776105),(311,126451958227017),(314,633901471333153050184327495877),(320,33539064520726),(321,70125999545369695016329352),(324,8560262142083443753125),(327,9335174025163101184215),(329,9335097462319832735908),(330,9445881518899099820187),(337,68725651234845),(347,563012082002665501),(349,37478951172067865758367772),(350,106115557081245),(351,139101174472878),(353,9445746396616157946057),(354,136904700829761),(355,139101174472756),(357,3984965150914137202761),(360,9445872508950931742894),(362,5111761502975459463507362663669764),(363,8486321985118030757917),(364,5111711971772587458231506138464396),(365,42540468488705282472830974429813440668),(366,1148554809680207937),(390,139650863194285),(392,35738289045533),(393,16711999572),(401,8302025743298712903873),(406,2576175538225112369901912153579564),(409,172884213794311043373052668386732539232300),(411,490925348289396781),(415,802216581217963559589350285382),(422,65894427121817113412665477),(423,1031444175261311109),(429,9371648620262064889941),(433,423386198628032519),(436,574473998380395573308752715798),(438,132505782591689),(440,36573585103552734248230931),(444,70125667467950870095790215),(452,21104030014089462360109902238228889646),(457,16979255381),(463,9335016377178527694912),(464,574474001738252496559116959880),(467,609140554521360683072675758280),(469,139100301344855),(470,9408979005402094501921),(477,3099179117818564100100),(478,37783396479476191304785992),(480,224306412503116),(486,38386973864499873858363421),(487,9298240002967754408069),(488,277331515718223329419927584784),(490,309518863323345474196097916981),(492,4169419074803425943564),(496,21194349770032461939528819988251219131161500901429),(499,116561655931021),(501,138554371768461),(506,8265105201110352314453),(509,38387453479846891496267846),(511,968384434159108228),(516,7637744768020833730696),(519,126457260597391),(521,1031448573777617029),(522,71939388270291888180371598),(531,563003284902903825),(536,292763115857379348),(537,4685878361574743728172),(555,4868332964281059952614886513688712),(556,70125667467947571359662214),(563,1751951388109856789),(569,74357940935342691024519315),(570,572025878663045181),(583,990910679573102740),(587,68010268698602296885616785),(589,4686036001855420047430),(590,609138438975003871660595593416),(593,8412616123651780976745),(595,33854018585804027250196524),(603,999917878962077846),(606,1153058409375523029),(618,9445854497302007029976),(620,8892371100951109099721),(625,8449622216635707891860),(627,9372026963314640625769),(629,468430992873914404),(633,68725852823612),(634,1085494519158989007),(640,25389656068923176257732614),(648,508960089374457885),(655,1080990367828877417),(656,37480131907821365579317276),(683,572010485164662857),(686,1085491219885859020),(691,1139536064412590180),(700,633898146455017629239802724478),(701,139653010940109),(708,8412417925680925843484),(725,436895898267099168),(729,247607655189311302961954177030),(733,1080990369707925609),(734,20771459291821579207615637477575196692),(738,9445854497302006898889),(744,1062977070777794724),(746,7231929911395786563693),(747,1747451633954234372),(749,9408924972110761763009),(750,1148550411634647233),(751,572025878663061551),(752,442420),(757,468430990793498671),(758,9002984003701568995476),(760,9445602264932790042685),(761,42374213577181429352227435052864430230),(764,1071984270166769830),(766,563007134804648013),(769,508966138433806404),(771,486445391383535689),(779,631424986754742959876469121207),(784,8560302678328783478967),(787,5152348606011161006644280170283209),(790,9187564042126802657476),(809,901257829432703996034072281156),(810,37480722248663321169739820),(833,110621398517234025747955790),(834,7423673912400549873440004898406470),(845,33249297426088228964261943),(846,76775645059170552631640265),(848,9150598488138068787264),(849,2619698896935045136423),(855,6571810230749138735093132105924657),(862,8449599695888791928980),(870,8892402626147359522989),(910,9445746393866841956512),(926,98966516178965),(932,74357940935341591244529842),(933,4686036000755103023157),(936,574473393843658247406673633301),(948,1153060608667254972),(950,9408812373322977894598),(952,1139547611097522392),(953,69825498693697),(959,72846340893921841952358536),(962,309514329667076999896604573728),(966,1153061708313116862),(967,626471413245770012429454573768),(980,8855464076159572877366),(985,633901772974222062692798636192),(991,213856219611140),(992,436895898602283028),(993,213858904293420),(994,218254266122244),(995,9187541525778134745284),(996,222652312633348),(997,224851335888900),(998,130300517498972),(1001,3350793),(1003,3252501),(1004,2069055869756940962659333069742119),(1005,2292135137996567806704209902288928),(1007,3219749),(1008,3252517),(1009,2211030262009598127979195036737580),(1010,3350821),(1011,2040022),(1012,3252519),(1014,3350823),(1015,216057927548972),(1016,213861052039244),(1017,217707194990636),(1018,216060075294796),(1019,222105241501740),(1020,224854020571180),(1023,14610325736477352624144),(1024,3350833),(1025,37480242601799905253621788),(1026,51682885427219),(1027,37479061866046405432672284),(1028,3350845),(1029,71939646596775861007605961),(1030,14315123807345938309124),(1031,3252549),(1032,3318085),(1033,508942495712141344),(1035,3252551),(1036,3318087),(1038,222657145061452),(1039,14647120165776485146642),(1040,217709342736460),(1041,14757823148216879308818),(1042,218259904036963),(1043,224307217989731),(1044,309518863286488021993932832784),(1046,954848891298914397),(1047,38388006963242141405921340),(1048,9003096602489420095689),(1049,2089303610390326816050881071562756),(1050,1819489987813892140),(1051,1040457422434017446),(1052,5111761501465224958596606862622853),(1053,126459139006569),(1055,4422080338314117699579800034803847),(1056,47833118335029),(1057,309513120482948917892873568300),(1058,959377234770149510),(1059,9335065928324669931654),(1060,1148550411634614491),(1061,1153060608063275196),(1063,1139543212379906212),(1067,9408852906269715611783),(1068,1134992872366907445),(1071,32989308690452),(1072,8892362091552025682056),(1073,292763116058705949),(1074,47833118335026),(1075,8560329707622524969126),(1077,85771571437601),(1078,9335137998564702724284),(1081,9003002018649833971859),(1096,14905541203348301398060),(1109,680113367083835445),(1110,12885426228),(1111,1085497268072390837),(1112,1148557009174143191),(1113,119860794851527),(1114,38388006931717495716503634),(1115,27203967239142594794635270),(1116,142933051185431416751246910027424254279684),(1117,105565935550637),(1118,1139537163924217958),(1119,633893310309008311799382253713),(1148,69823350931504),(1151,1139533865389334624),(1152,5192918373956085552022920585994445),(1170,1139543212245655765),(1186,35738154885152),(1187,35738154885149),(1188,463922444504809545),(1189,463924093772251215),(1190,9335174023513430991036),(1191,69827377741886),(1192,69827377741879),(1193,51682885672982),(1194,563009333223923780),(1195,140200686117036),(1196,69825297276990),(1197,3837386676579804168214),(1198,69827377766455),(1199,69827377635407),(1200,76473450452711899523522708),(1201,30225359338372845508116486),(1202,1071984270166614182),(1203,572024230469492798),(1204,1035953272043544681),(1205,1153061708313116883),(1206,77380144857964065217847501),(1207,66498963579883003948712076),(1208,67624126308374),(1209,69825297047574),(1210,51682885394454),(1211,959353042293014660),(1212,69824827367479),(1213,138546988638263),(1214,140202833862860),(1215,34088551882774),(1216,47832917008437),(1217,1148557009912430812),(1218,9445881522747256512685),(1219,9408979022453115568285),(1220,9408839395470833500310),(1221,69827377725500),(1222,9002857884217955745929),(1223,562985691710398481),(1224,7969952822025367494789),(1225,126456656355462),(1226,1842028325774876678),(1227,76472860093842898354847876),(1228,495453140528439366),(1229,119305065365576),(1230,119305065463880),(1231,3837377684225433083974),(1232,1139535514053419196),(1233,201766424133708),(1234,9408979025203170083004),(1235,1148557007965921461),(1236,563017030878896181),(1237,9335174030110970544343),(1238,9445854497302006997205),(1239,1148557009912398040),(1240,468430991934496847),(1241,3837377681477190885412),(1242,572010484829044787),(1243,1499200),(1244,524342),(1245,1017869596650700854),(1246,9335178530960543432861),(1247,8523368657784919367830),(1248,1581176),(1249,983104),(1250,69827377872990),(1251,454892702778236933),(1252,382843356084346909),(1254,9003024534998502449353),(1255,42540448221153679781656253800086315206),(1256,69827377872958),(1257,9445881522748867313852),(1258,572024229194113079),(1259,572025878461554743),(1260,8449622216635707891876),(1261,8486529217774857560160),(1262,106115355779246),(1263,30240126828564),(1264,1013427027905683604),(1265,9408961001457536655543),(1266,9445872508951536042172),(1267,139104663568468),(1268,3320765255823988736044),(1269,98417364869254),(1270,7969930299079227113607),(1271,1013428127954018461),(1272,619044377583625475740123840644),(1273,905329089023541385),(1274,72846082666534104833990813),(1275,572019281996005438),(1276,9187469461036398715076),(1277,121510330744989),(1278,8560262140434176327816),(1279,9445872508950931939516),(1280,9445872508949925167261),(1281,7969952819276588228755),(1282,125352446664809),(1283,131956697145449),(1284,1071984270166769847),(1285,140200551833772),(1286,5192923287630503966078948222672916),(1287,38387564205355027548061732),(1288,1139534415481462938),(1289,76473450434700799750308045),(1290,46733808001044),(1291,1040451374381867207),(1293,567521729212481564),(1294,1144045712428294318),(1295,8302007727800288780421),(1296,9445818460256972906672),(1297,348489191426502555652731212554983773364384),(1298,9224371956933029240979),(1299,9445818463007429755053),(1300,1139529467276009619),(1301,8412616123098266935360),(1302,292763116192899092),(1303,572025878662783005),(1304,69827377856604),(1305,32989040254996),(1306,562980193548083220),(1307,4612194980716792520757),(1308,1139531116745236676),(1309,557140121105158536195325821085),(1310,33854018585810625662386222),(1311,7969952819276588228756),(1312,571992890495352870),(1313,887266306565939270),(1314,572025878327337013),(1315,508960090515644448),(1316,8560320698775009566884),(1317,69823350833184),(1318,5192928284428313638700532328046624),(1319,454914145604223049),(1320,2039862),(1321,414377898989232148),(1322,34088551882790),(1323,16712114300),(1324,9445881522749001547998),(1325,8855464081656862548032),(1326,130306759336135),(1327,623995533130310267332200071364),(1328,139100905971886),(1329,562985691240636436),(1330,32989040255012),(1331,178676679950412),(1332,4612194982366663901220),(1333,9335097462319832735945),(1334,1139538264443338925),(1335,108308070047826),(1336,571992890495377446),(1337,76473634987712128386293907),(1338,468430989786751023),(1339,139100905914525),(1340,1031448024424554697),(1341,2039860),(1342,37783101295547712356818964),(1343,77077913344508114605678737),(1344,75566866777478066511241399),(1345,76473634987712128990503090),(1346,131954818097257),(1347,9335137994716411928769),(1348,752170961121763381),(1349,508960090381426720),(1352,9445818464106941382829),(1353,69827176415297),(1354,30240126844950),(1355,8560329705974398378119),(1356,562985691710398496),(1357,77077913376038258994585776),(1358,140204578291884),(1359,562985691106377760),(1360,563017031214440493),(1361,62128917299217),(1362,69219083806223987876536468),(1363,9445602263833211363488),(1364,631422266376491898638158921885),(1365,563017031214735452),(1366,604184865318429912086008791125),(1367,103912238432348),(1368,8412616117598292582454),(1369,68727664648261),(1370,81919790981188),(1372,1026930671908069381),(1373,4612172442925298786324),(1374,30829932951165349268873222),(1375,4169432588350818664516),(1376,9408965512754617892927),(1377,563009333223923732),(1378,68726725247027),(1379,38387379737914290452594750),(1380,103915996954781),(1381,68725651431484),(1382,563000536661000252),(1383,9408947493954839863391),(1384,4169419070955336572998),(1385,9445872508951536099516),(1387,73753035317191154129543332),(1388,382843355278901268),(1389,515045322516465967765447049350),(1390,463926292795432998),(1391,69825297104947),(1392,436895898602676297),(1393,436900846605959197),(1394,8560329682328992096343),(1395,572025879736918108),(1396,3394583758416736583686),(1397,9445881522749001547966),(1398,103914653884478),(1399,47834460635158),(1400,6715317457704702353462),(1401,2069038538596317162344790932946983),(1402,77380587638373577205186773),(1403,9002984002601855197205),(1404,72542928694215699107069984),(1405,633901773564567340621071032340),(1406,122602056712224),(1407,62870636653085369849487502),(1408,563000534983155732),(1409,8449599696438547423365),(1410,75566940623001156706558099),(1411,1040437078246555702),(1412,563009333223759901),(1413,69825297080375),(1414,9408852905719624179910),(1415,382838957232504861),(1416,562996686222671901),(1417,35737819324454),(1418,9076811516241478590614),(1419,563017031214342189),(1420,544994935452770372),(1421,67626274054214),(1422,1040455773166575782),(1423,563017029335392285),(1424,572025877857476637),(1425,5111761502976050173715964948095124),(1426,75566940564456010818404530),(1427,9445818464106941358256),(1428,71333744593204226374738060),(1429,495453140528291910),(1430,269901457077455982749745725444),(1431,572024230469492830),(1432,562996686692261908),(1433,53332421566486),(1434,77077544414117043620905126),(1435,8523409190731657134287),(1436,9076811514592278274246),(1437,9076770979995400183955),(1438,972895730301067411),(1440,1148541614467752086),(1441,38387490413869084560539692),(1442,468430991934283783),(1443,131956831363177),(1444,69827377684535),(1445,554003234286264390),(1446,77379554463064067738771616),(1447,100065692762245),(1448,77380144799408473029337248),(1449,4612154448319676522569),(1450,563017031214735420),(1451,9076870067981147463751),(1452,4612194982366663966756),(1453,463922444504735766),(1454,126451958292585),(1455,9445872513900143747260),(1456,8855473099851636269140),(1457,9076843046387410083975),(1458,51682885550135),(1459,77380144857962415681773744),(1460,8302021240249378193558),(1461,9408852906269715513494),(1462,563009332753956893),(1463,70126220906302428157116551),(1464,9408852906269715611798),(1465,4686017992406793510960),(1466,544992186539229222),(1467,9003056068993060839629),(1468,69827377684545),(1469,1148550411634352305),(1470,72846304040972138493051015),(1471,6494006103054195196039),(1472,131954818285649),(1473,1139534415213011092),(1474,4686036001857030864941),(1475,9445881516150320717996),(1476,73753035317191151982002312),(1477,9297978754048064987190),(1478,77380661402831873436532908),(1479,77380661402821421431185430),(1480,30226466255621554296102916),(1481,633901773896676373164203933900),(1482,1031444175731146949),(1483,9408979023553701093565),(1484,69824827285557),(1485,69823350931488),(1486,8892344072204908544136),(1487,571992890360987677),(1488,9445881516151260635312),(1489,633902378470275642222282490038),(1490,127008962683013),(1491,139650191073343),(1492,62126769496081),(1493,8855464076159304409142),(1494,9371972920119112179817),(1495,1080989268317249641),(1496,1652882090032988199),(1497,8412670170691841892436),(1498,105561640116311),(1499,6641530496801147641885),(1500,77380144799411771899838671),(1501,9408924968811891458255),(1502,62128917282833),(1503,68723839262749),(1504,4990042282926540199340384112410758),(1506,463922444504735795),(1507,27203930345656096844718084),(1508,37783101295547713162223652),(1509,3136320334185749331972),(1510,4169432588350818648072),(1511,382843355748802580),(1512,563017030140862524),(1513,69825498669118),(1514,1837530776884428881),(1515,4169459613798752854093),(1516,626465669888761023325329875090),(1517,53332488708128),(1518,4847802938558483782921619941998668),(1519,490942942623146004),(1520,47832917008403),(1521,53332421550148),(1522,572010485097168925),(1523,572010485097603104),(1524,9445881522747390746814),(1525,53332421550112),(1526,1080994217999442092),(1527,1148540514956067020),(1528,35738289086493),(1529,8855337961076086874140),(1530,69826371133495),(1531,77380661434362020106969276),(1532,9408812373322977894601),(1533,9335025395928628043977),(1534,572019281996062790),(1535,7674638256169058181253),(1536,69822679752751),(1537,77077913344508114606137545),(1538,508960090381459488),(1539,8523595835),(1540,4685981960860727042128),(1541,544759510679549847462585974924),(1542,4612231016111485501508),(1543,572025879736918076),(1544,1080995317175402687),(1545,68725651234869),(1546,9408965508355497582782),(1547,69827176046639),(1548,69825296998447),(1549,9408979022453853921468),(1550,37480832969667857997201452),(1551,4575283472122811891761),(1552,2271852729299684337516471925555249),(1553,1040453574143418569),(1554,563012080190595089),(1555,9076798001594171465878),(1556,1148557009375387855),(1557,34156139369259239580778575),(1558,68725651152941),(1559,468429892288651341),(1560,68725651284027),(1561,3837386691972967055367),(1562,468430992873758767),(1563,544994935452770340),(1564,74357830281905344559308966),(1565,3837386691975651647561),(1566,3837386691975785865248),(1567,121504558719084),(1568,486445941273698372),(1569,468429892825489444),(1570,77078356138427325427032245),(1571,69825297129531),(1572,1157494381789184064),(1573,3837377684775725842509),(1574,1071983720276877513),(1575,9408924972110828986569),(1576,544992186538844167),(1577,9003002018100078477460),(1578,103908211408928),(1579,309521886043722883689045409836),(1580,563007134804353069),(1581,572025876515348512),(1582,37782953708079925550268453),(1583,4612172464368527114300),(1585,37782769240639187515318308),(1586,68723839295520),(1587,5172638446277990141194655717916862),(1588,1040449725718405270),(1589,999917878962077719),(1590,972895727079120967),(1591,68725181653069),(1592,116561185243190),(1593,4362461201),(1594,69826370822199),(1595,5111771402567281864138860839272596),(1596,9408979023553701355727),(1597,9408979020803646873781),(1598,9408979022454189686972),(1600,33853944789827131569438764),(1601,250081419315593285390900969476),(1602,9445818460806795624557),(1603,9408942992007232037030),(1604,9445872500154771898583),(1605,9408947493957323702462),(1606,7969961829224622252167),(1607,314465183056012789434441646124),(1608,8560320693277115883653),(1609,76473561164703735578198173),(1610,9408947495606255362220),(1611,9408924972109419585729),(1612,633901772789732092961577214100),(1613,70126220906306276918108296),(1614,604183655912936430039030988932),(1615,1148550411634614487),(1616,9408979022453518598337),(1617,887284450118410310),(1618,4949442797771027061301771655233544),(1619,9408961006405741690977),(1620,563017029805154333),(1621,1824027674583752780),(1622,1121517267924459668),(1623,9408961006405808742613),(1624,4612194982366664065072),(1625,9076811516241478590662),(1626,631424986976031819071848169606),(1627,563003286044188704),(1628,563003286043754525),(1629,77380144830941916288123055),(1630,9076798001593969721415),(1632,9297978721614351212598),(1633,37783101295547713162223684),(1634,981902929958609095),(1635,3984965149814424215629),(1636,968391031363379333),(1637,68726725288027),(1638,563012080190726176),(1639,574473094970082794893887996036),(1640,8560262142083443769477),(1641,574473094970082798742581878982),(1642,972894630655205523),(1643,633902378359595187678180262094),(1644,633902378470248625024578281678),(1645,65289669010057028514799751),(1646,572025879736934462),(1647,8191327264457543311495),(1648,604187585475324561788092661965),(1649,77078319244940828349309135),(1650,66498484090639526938181777),(1651,1148557009375371469),(1652,69826371133505),(1653,9408961008055680303320),(1654,3837359659931050475552),(1655,292764215503224854),(1656,3837386693622905561120),(1657,4612154448320548937801),(1658,1067478469435760772),(1659,3837386693624919089225),(1660,3837386691974577856580),(1661,807170154911494033511581073480),(1662,255033179546553311831286497284),(1663,100065692663941),(1664,68726255427661),(1665,68725651497020),(1666,1044926384021315593),(1667,436900846203641888),(1668,463906499438460975),(1669,247615816471723975772100722760),(1670,1148557009375502524),(1671,896273505820680260),(1672,2555860939762476901350322098241609),(1673,9408924974859943542960),(1674,53331683303456),(1675,130300517253180),(1676,1148538315999994054),(1677,88255422209552704338296836),(1678,1076486768202145926),(1679,604182749403052672253066592404),(1680,123709890928846),(1681,73752777004220180550238404),(1682,1010196855121254340687550840876),(1683,119859250946199),(1684,508960090515800137),(1685,436900846606229533),(1686,9335137992516583399625),(1687,571992890830938144),(1688,1103503968993730758),(1689,572025879736934494),(1690,1035950524204638342),(1691,72846082666534654589804701),(1692,76473782561672966145056988),(1693,77078097870489597529219142),(1694,9445872513900143747292),(1695,4612194982366663966780),(1696,4464566976134219612168),(1697,9445818459157327061168),(1698,37783101295547711215902773),(1699,1067410293070250052),(1700,1581110),(1701,4990042280206309504225034221305990),(1702,508963389319012425),(1703,572019281996030014),(1704,572019281996030017),(1705,53332153114679),(1706,314470018759291247951140470828),(1707,69822679785494),(1708,309514329740787404001386004512),(1709,572019281593180192),(1710,572019281593180189),(1711,53332488675408),(1712,1085494519158710445),(1713,53332153073696),(1714,53332153073729),(1715,631423173033954123608812273836),(1717,9076770979996407218326),(1718,83021651173426),(1720,572019281391935567),(1721,37480832969667857997201445),(1722,77682892880257378365997248),(1723,27203708975706817056514052),(1724,1031445275377049801),(1726,574464934056645516158470684704),(1727,3837377684775725768740),(1728,8449622216635707965641),(1729,584371778990724007074964283556),(1730,77380144848956865694474416),(1731,7969961830873688367239),(1732,4686017992406457950253),(1733,563000535318634528),(1734,9187564039927510933664),(1735,77380144799411771564171424),(1736,802215372107708032169250717765),(1737,131404458352765),(1738,77078356160945324436471965),(1740,20771459321537580907029917704366071840),(1741,9003002018649834406021),(1742,9187469459386929922181),(1743,70126147164368727669645445),(1744,9445881516150320775343),(1745,69825498677277),(1746,53332488675357),(1747,77380144799411771899830473),(1748,8117540287063193264261),(1749,77077913344508114605703313),(1750,35737819324438),(1751,9076883578784056991945),(1752,9408884439714182586569),(1753,9445881521099398504670),(1754,8302025743298712903840),(1755,8781695141208057897161),(1756,9445881514501254799550),(1757,9445881516150522241214),(1758,382841706011574301),(1759,382841706145816605),(1760,1135044001805115445),(1761,1139532216055480524),(1762,1148557008704381135),(1763,495452590638293065),(1764,8449581680390569533588),(1765,9335178530960543547549),(1766,5132046386948807711423298992128176),(1767,139103053717710),(1768,3689610048812018343940),(1769,8707908163812835532964),(1770,9335065929974743187604),(1771,9076770979996205965462),(1772,9187478466036428349572),(1773,9408961008055680172233),(1775,9002984002601856114836),(1776,562985691106394148),(1777,563003284097785909),(1778,69825498677313),(1779,1076417492459208774),(1780,4612122917074501115933),(1782,563017030140936269),(1783,9076798002144061571207),(1784,1080994217999245484),(1785,53330676473904),(1786,3984965149812410785837),(1787,4686036006804967137335),(1788,77380440041904638860648649),(1789,9187577559523157352663),(1790,9335137996365948010660),(1791,8892362084954150584465),(1792,9335137999112780685444),(1793,633902378359608698477062373582),(1794,16118654228998587932967902911433711620),(1795,1139528917520589001),(1796,72846340893922941463986312),(1797,1130525566757953671),(1798,14351859657960319279148),(1799,8486403099393105141824),(1800,1022438075987558469),(1801,77380661308244735987212496),(1802,40878264097677729542994321149417562132),(1803,1148550411634475201),(1804,77380144857966262831538351),(1805,427877702889340951),(1806,8449581680389965119635),(1807,1099005318040944804),(1808,571992890830938160),(1809,9408852908469007302810),(1810,77380587498748243787415740),(1811,77380587633863379769737373),(1812,69822679785510),(1813,8781695141207319584934),(1814,571992890495352854),(1815,571992890495377430),(1816,4169459613796873543697),(1817,1135039063399170237),(1818,9076798003793396162695),(1819,121502545084448),(1822,62871706577752443885592712),(1823,9408979020804116619421),(1824,77380661380308926490812592),(1825,9445872508951535935645),(1826,9445818459158669271216),(1827,8892362086054467592393),(1828,1062977070776754213),(1829,77380661402831324217852123),(1830,436884902144081949),(1831,77380661380308926557970608),(1832,4990042282019735149658621567631494),(1833,626470506366910834173971660960),(1834,53330676531260),(1835,9076798003793396162710),(1836,9445881522748665929953),(1837,72846340934460285912645768),(1838,75566055071188231870718099),(1839,9335137994716412084412),(1840,7932955736241568268438),(1841,1148557009375502556),(1842,463918595274448951),(1843,88517196308560),(1844,68725987008541),(1845,69823350874141),(1846,1031442526463664276),(1847,586853704731496090487578239174),(1848,423386197419933718),(1849,8301958157414907936913),(1850,2089249138005804045390101610545156),(1851,77380661434357069687218333),(1852,67625804152854),(1853,42540184515161372906286342093220921478),(1854,1837528577726980174),(1855,9408924972660920205478),(1856,38386715538020300621275180),(1857,8560262142083443753095),(1858,127008962560183),(1859,37783433377475084505653318),(1860,9335137998564367016093),(1861,1842018980395655174),(1862,563003285440069692),(1863,71636529450430094686429326),(1864,123709689569481),(1865,77379554490089514330611913),(1866,423386197889835030),(1867,77380661434359821083853020),(1868,2535603286540910613948541442342918),(1869,53332488675393),(1870,53332622778385),(1871,563000534513369133),(1872,131957436235919),(1873,391858251249369095),(1874,436899746759172128),(1875,8486529200182671515712),(1876,3837386693624247951396),(1877,9335151512112028197038),(1878,70126147029208501911461908),(1879,68723839320093),(1880,122601385639958),(1881,1148557009375518910),(1882,626473226744648405331644784657),(1883,5071206587893929989214439466221718),(1884,1148557008301678808),(1885,5192928265382676990855906528378902),(1886,604184865318429938479321612437),(1887,4686036006804967399511),(1888,572025879535558743),(1889,563003285574426644),(1890,77380661380305079072579744),(1891,5172638443557316751253578446143660),(1892,70126220951341722898980998),(1893,8449599694789079015572),(1894,623995533130310267332200112324),(1895,9445872501254350430382),(1896,9445854497301805670601),(1897,1153060607592603709),(1898,131957302001805),(1899,508960089911697440),(1900,9335178533710127866013),(1901,309513120224685469469543284740),(1902,74357239914028594649202823),(1903,14905478154053499658272),(1904,13429734148748914237484),(1905,9445746396616225054880),(1906,10469515297),(1907,14315051718961883398148),(1908,77380144799410671918325920),(1909,954875284611965093),(1910,9445746397715535339721),(1911,9335137996365679403184),(1912,1139543210634780829),(1913,9002984002601855524957),(1914,436900846270685201),(1915,1837521980522930254),(1916,454892702778163205),(1917,9408979023553500029150),(1918,1153060607526084765),(1919,1153060606586691772),(1920,631423777164660360175984369734),(1921,810733704968315012),(1922,33539064520742),(1923,4058752127208774099017),(1924,68725181423645),(1925,77380144799411771899814089),(1926,9408979018054733668509),(1927,54432000286740),(1928,463918595878494230),(1929,4169432590551519699012),(1930,508962288800735305),(1931,604181237950603220591673122964),(1932,66498779337646440900370566),(1933,1148538315932745878),(1935,563017029469773901),(1936,1918587496001439842308),(1937,77078356133924276428005582),(1938,1040457422299799716),(1940,563012082741321764),(1941,8523538487),(1943,26296165952668867930267652),(1944,2535581007851702181247616450461702),(1945,77380144799411770892746909),(1946,508963937866604583),(1947,1139534415213011140),(1948,572024230469156911),(1949,999917878961578119),(1950,571996308160244828024461213830),(1951,1040455223679312073),(1952,69826371084375),(1953,572017630178107414),(1954,9445872514449899561167),(1955,38386900045993434027507756),(1956,123709689569425),(1957,1022438075987951764),(1958,53332622811168),(1959,9076811514592278274183),(1960,119311306784854),(1961,3763342978061292322820),(1962,8486529194685113376822),(1963,4169432591651232735311),(1964,9371981927318366920809),(1965,69825498456124),(1966,3099179116718851145732),(1967,66498890031623881197068435),(1968,136903760986196),(1969,1108016365720871095),(1970,27203967239144242988359686),(1971,161079661477892),(1972,562996686356914205),(1973,4169459613798484222000),(1974,77380587593335931865243849),(1975,139103053660317),(1976,563003286044024861),(1977,16980295765),(1978,77380144655278989489971345),(1979,9335156015163040694444),(1980,1581108),(1981,1148524020670062645),(1982,572013781216305199),(1983,999917878961954963),(1984,27203930345656096844718101),(1986,29017651170518961356374044),(1987,631421661064923781390836826246),(1988,9445800424966601416864),(1989,314474552341826793549437788213),(1990,4686022496006420889679),(1991,9445746396066402181280),(1992,572019281391763503),(1993,864795044384989340),(1994,454899300049502253),(1995,9076843046387410722951),(1996,127008962699399),(1997,1918587497101152796676),(1998,1463723211585413196),(1999,9445881502405955821775),(2000,10469777441),(2001,9445881510652762874046),(2002,572019281593229374),(2003,563003286044188737),(2004,66498890031625530464845957),(2005,9076870068535266394151),(2006,130857387729079),(2007,963883583378350217),(2008,90719708962869),(2009,1148550411634647206),(2010,9003074084491283415204),(2011,571990141984759834),(2012,314474553411819013518439956524),(2013,37783101318059662709833774),(2014,28715419661567709145317420),(2015,4169428079254102941764),(2016,9298113844446847803421),(2017,105558955188277),(2018,9408979019154983493822),(2019,69823350833181),(2020,41543324325933788479261859339272626310),(2021,572008833883758630),(2022,1139534415213011077),(2023,508960090515644481),(2024,69823915659908979585499268),(2025,9003074085041039229105),(2026,468429893160902701),(2027,562985691710398512),(2028,1842007985816510510),(2029,9408884439714182652111),(2030,2109620692288642715478819879559172),(2031,68726725238869),(2032,38085258954455229361668140),(2033,8892344070555641102472),(2034,34156250045217882449068076),(2035,69827377856572),(2036,572017632124346423),(2037,116004651442196),(2038,314474553005990655443782287404),(2039,9445872489157440684189),(2040,4058752127208505663561),(2041,572010485164728400),(2042,309519165997409635185704714246),(2043,34156176249234388490338350),(2044,69823436044574058253271172),(2045,454910297112125460),(2046,68723436593188),(2047,572024229798355023),(2048,122408203811973330150506500),(2049,68725584339012),(2050,563005484866117705),(2051,572013783632502857),(2052,33853944789819433645621292),(2053,31435797993689342836023328),(2054,69826370871355),(2055,4685981958661636603974),(2056,77380661402831324217827543),(2057,68726725271643),(2058,68726724976693),(2059,563000534983155748),(2060,27203708975711765798461486),(2061,1787940598146211846),(2062,37783396483986388941447241),(2063,508942496182009901),(2064,563012080190865453),(2065,4169459613797343174701),(2066,508967238012370989),(2067,9445854497301805596873),(2069,117108525670534),(2070,37782953708079374922121269),(2071,3763397025106856566790),(2072,307043285734533586578026397724),(2073,4612235519711716900941),(2074,468426593351049284),(2075,20771662167918654193777185493940027436),(2076,1819524072808636460),(2077,4685981958661636407358),(2078,1139540463197888669),(2079,554003234286264358),(2080,314474552489441285133971152949),(2081,53332152950839),(2082,1010195645863397841829796364356),(2083,4685941425712012869679),(2084,468430992672546863),(2085,240187571441019951737509085201),(2086,4169432579004164341805),(2087,436895897461628957),(2088,631425893486005651049986580533),(2089,574473093641755076055148855428),(2090,1787975784867209222),(2091,508963938873499696),(2092,9335137994714801250492),(2093,1148557008301646014),(2094,9335137994716412084388),(2095,21103969142102152850809888762241630252),(2096,126457259958377),(2097,68725584339004),(2098,70126220951342823417462991),(2099,563017030409134125),(2100,1319623416538112078),(2101,626471413061253009550160543838),(2102,68726725025851),(2103,9445602264933595349041),(2104,572024230267854903),(2105,4169450606598088564753),(2106,77380661434346623454322867),(2107,454899300049461268),(2108,9445818460806795747517),(2109,631415919036265033522105000068),(2110,3837386693624248025165),(2111,16980295892),(2112,9408924972109151125670),(2113,508966138500735047),(2114,1783486479226732583),(2115,77379554490087315307241629),(2116,307028474806638644704122732566),(2117,436891499951816733),(2118,572025875709927444),(2119,1148550411634647238),(2120,631423777755140872551546732710),(2121,9408695262138332397718),(2122,13429788191944442880044),(2123,1783494178157273166),(2124,9335137994714801275044),(2126,1148538315999994006),(2127,4685981958111478079561),(2128,563000536124137532),(2129,279803768650386846661162041373),(2130,41875631369449486082000751101084221636),(2131,1139534415615705294),(2132,14610384306913283522592),(2133,1819489987679600669),(2134,436901396831920160),(2135,105015239254048),(2136,76473819441645366543835308),(2137,9445818464106471563440),(2138,31435871731116695655735312),(2139,9335097462319832662180),(2140,9445881521099398504638),(2141,2576123542325094114260507378941990),(2142,76473450434700800018735264),(2143,1819487788119474205),(2144,9408979015306290380975),(2145,9003096605238333579460),(2146,572024227247915055),(2147,418870503634346005),(2148,5132063721736688662495436910100668),(2149,572019281996005441),(2150,27203708975712865108738092),(2151,8523368653936024666308),(2152,1099010815599329453),(2153,132506520682669),(2154,391858251249393671),(2155,563009333223759925),(2156,76473450461726245536760008),(2157,77380661380305078736838828),(2158,633902378470275654319527960798),(2159,67623992074276),(2160,9445818463006959935664),(2161,9664208929),(2162,4685981960860726730799),(2163,16174760113),(2164,1026935627428962436),(2165,8560176556095988596869),(2166,110621398472192531379150926),(2167,4612194982366664163396),(2169,1135037413527888044),(2170,72846304000439192561197189),(2171,4169459615997977010213),(2172,1010190507928664476906487955534),(2173,4058752127208773836847),(2174,4169432591651031146543),(2175,77379554463061319026475165),(2176,123709890871453),(2177,572025879400980509),(2178,572024227046481959),(2179,279805884713302022934367354884),(2180,9150404785519161172053),(2181,508966138500735024),(2182,508963389520404565),(2183,563003285574426692),(2184,77077913371533560258347208),(2185,1139542110183596189),(2186,1071983720075411639),(2187,77380144830927622167339181),(2188,1085493418036633764),(2189,139103322218702),(2190,37783101295547712356819004),(2191,563009331411722260),(2192,109407715909714),(2193,574473699433001609407595872390),(2194,69219305189674169868632270),(2195,77077839584549018143350918),(2196,129757741654149),(2197,3136216737647807332357),(2198,1112516666678870180),(2199,31435871780652443064893447),(2200,941349636483694696),(2201,37782363340203724858834988),(2202,508960088569397265),(2203,9298194951023394496617),(2204,136346421878869),(2205,77380144799408472895103136),(2206,77380144848956864352297136),(2207,85770296336469),(2208,1022421581300015254),(2209,139646366220380),(2210,250091091644622525645818544165),(2211,563003284903239712),(2212,9445746396066469249184),(2213,572019281995980887),(2214,15053052120388346691657),(2215,88255274473445787856699396),(2216,2400521),(2217,307038147283241843596432998420),(2218,1148544913942110391),(2219,8301998720048258031644),(2220,1085491219885859022),(2221,132506252427473),(2222,37479061866046405432614940),(2223,4685981958111276572727),(2224,1085494517682479270),(2225,307043285439372167850207289372),(2226,5132053817309163456364207484248262),(2227,69826371108911),(2228,3099219652963989602310),(2229,16712015944),(2230,9003056068993060732965),(2231,2039872),(2232,495453140528185395),(2233,77380661434350473288736961),(2234,77078356178959722744570049),(2235,53332622876701),(2237,9408979020804318355649),(2238,9445872510600199495868),(2239,9408979020804653899959),(2240,77380144830941916288377008),(2241,279801652587471656091822325789),(2242,8560320698774204096645),(2243,1099005318040985733),(2244,972894631259168916),(2245,1148557008704118973),(2246,252559415088166880182555295750),(2247,999917878962077875),(2248,1139528367697477686),(2249,8781695141206782714022),(2250,702608275140960309),(2251,17281992426353354334483322461829537862),(2252,270246217769000979),(2253,5192923329041194570895914067009712),(2254,77380587633871626173907101),(2255,8302003219252859297939),(2256,7896071221203576725568),(2257,9039904516195933970589),(2258,9408979020801432281245),(2259,77380144848956864553672879),(2260,572010483352510493),(2261,314473646016437503046470606892),(2262,9298194966416557285481),(2263,76473745654667421163258044),(2264,572025878662881333),(2265,2292179711696996144672912345350188),(2266,633902378470275652120437309614),(2267,77077913376038260135502000),(2268,9445872513899338244253),(2269,27203708975707367282163756),(2270,454917993894846484),(2271,7084410015749225414812),(2272,140202699579596),(2273,77380144799410672321093833),(2275,9445872502354197463197),(2276,9335083938325132976273),(2277,77380661366794279854874822),(2278,8449568167941815566429),(2279,77380587606848379209236637),(2280,77380144830928721678827695),(2281,32946770778245046251143196),(2282,1130507972356915350),(2283,4169459613796068098093),(2284,85768417058849),(2285,77380144655278989489479713),(2286,2292169807269803029477904127311918),(2287,81923415285894),(2288,1842034374364053553),(2289,534854477731978009061391564837),(2290,752701396206757848011262664733),(2291,83017289097269),(2292,4058752127207096115207),(2293,50583239294995),(2294,609136020865056176127402901638),(2295,1035942826683719814),(2296,572025879736934455),(2297,563000536660934676),(2298,53332488618063),(2299,563012081533165641),(2300,609133602644441523650286469254),(2301,139102583955577),(2302,572025879401078837),(2303,4612172453921019101205),(2304,122604070346807),(2305,1148557009912258761),(2307,29017651170518961356316700),(2308,73752777022235678772707524),(2309,8117540287063797563573),(2310,563003286044188752),(2311,563012082606710829),(2312,563009333223661597),(2313,9187469457737461080260),(2314,309517654655852341341196984373),(2315,1143983031338934325),(2316,4169401060405856100425),(2317,5172618633796568188539819372503212),(2318,9445881510652964200638),(2319,864788443623235616),(2320,41875631369449486008200264007363903684),(2321,15089999637986056552494),(2322,1139528367697264668),(2323,562985691240636452),(2324,563012082606768179),(2325,76774168810674118380470304),(2327,59927746158624),(2328,105007051874326),(2329,9076811514592278274198),(2330,75264524615086170844102863),(2331,73752555643291296035217556),(2332,990910679572979859),(2333,1139547611097391305),(2334,29140346839060),(2335,4686035980413466574877),(2336,77077913376038260135559344),(2337,563003285440143392),(2338,77380144830927622167199917),(2339,136904230830134),(2340,1135030266232430748),(2341,4169450606049742200905),(2342,98966516703367),(2343,40546078795684046724134862921820987524),(2344,77078208559972786263220425),(2345,8523368657785120546951),(2346,563012082741321796),(2347,77378373754329416970010781),(2348,9335174030110970618068),(2349,77380144857964065351901382),(2350,981901830581199045),(2351,131400163139639),(2352,5172623584951930333818784113606856),(2353,69827377741889),(2354,9408965510005369061569),(2355,69827377872951),(2356,73752444949314405359919237),(2357,8892375605649576943782),(2358,4612231016111619743812),(2359,807209142769176605302465347656),(2360,9408979014206107541697),(2361,9003051565391755231366),(2362,896276805966422114),(2363,5132046386948807724935747141689520),(2364,53330676514871),(2365,807168341448901064183173947460),(2366,9408924967162288283820),(2367,8449568166842707026055),(2368,8449599694788474675347),(2369,29319956358351318570876972),(2370,752167665137393734),(2371,72846082639509208333557920),(2372,123710025162956),(2373,292768064733552672),(2374,69823436044574059461533828),(2375,8449599695888791535749),(2376,1121518367771648213),(2377,53331616145440),(2378,77078356160951921304895701),(2379,113262516625542),(2380,53332153114644),(2382,4169459612147606102033),(2384,9076883579334148505775),(2385,309521583996816493258520043549),(2386,77077323008161509486805126),(2387,213859374194732),(2388,8560329705973458854023),(2389,127008962437191),(2390,1135037413527748797),(2391,1008885487811174433),(2392,71335183677961896652873934),(2393,9002970478057132163219),(2394,1121517267924459716),(2396,77078245480485829981446334),(2397,1139547059529613432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716672 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ec1f1c009169d 0x132c03186fb199e 0xf8443e837b0c4e 0x223c175913510d2) (w 0x1a9c11d888505ba 0xc4c23b82530e32 0x9c528827710ee 0xb14446828f1106)) (q (w 0x49aa013c6290fce 0x9dc43b8a511512 0x18a43f380271112 0x220c7b782628477) (w 0x98e31487e7051e 0x98c43a873d1459 0x21dc18982250476 0xb144468a5104ee))) (q (q (w 0xf2211dc0271112 0x30a4254857524b6 0x8ec4478689194e 0x9c44487a50ee2) (w 0xb14446828f1106 0x4852013c7e70c52 0x190c8778a7d08f2 0x9c4e1423b8c22)) (q (w 0x1a546dc40278e56 0xa3e1128b0e84c7 0x29a2162c46b246d 0xb763218c5f23c6) (w 0x2a62189cb6316dd 0x1e4c74b43e185d2 0x13de7488cd0880b 0x12e01f804b0741)))) (q (q (q (w 0x226a1d0c95d11cd 0x22fa2f7c8db055e 0xe4c46d461b829e 0x15dc52c462791b2) (w 0x131447646298d2a 0x132c47e471989a2 0x290238cc71911d6 0xa64817472da05e)) (q (w 0x1f9e6e78ca08ee3 0x34ba45fc2a1205d 0x1fc440649cb8552 0xacc19b8756901b) (w 0x18c10f9052866f 0x264c0a988bb0012 0x369c3c5910101d2 0x34c46c7837d16e2))) (q (q (w 0x264e37486e50ae2 0x264c50cc8411101 0x4964675902719c6 0x21e44ce887d1386) (w 0x15f4013872b04e6 0x1c5c13b8877135a 0x22124c9c2790f3a 0x22044438889221a)) (q (w 0x9c4c98ed124a2 0x21fc43e879d0e2e 0x45ac3ce8717135a 0x34c409983a69327) (w 0xe9e2b881338dca 0x23344678d3311a9 0x1524446802704e6 0x37dc443499d9326))))) (q (q (q (q (w 0x2382534c027135b 0x9e40138a691a66 0x223c4ce8549111a 0x275c49e4a699326) (w 0x9e44ce8a6911c6 0x267644685491326 0x29a662f91ff0491 0x235a544c993111d)) (q (w 0x9cc13c88c31fd2 0x23cc47a88fb0cea 0x23ce2a48993004e 0x2464488915f118d) (w 0x23d62a488db1226 0x14c46c08bfb1725 0x1c6c47a839310fe 0x9cc39786ed0de2))) (q (q (w 0x23cc31f827909a6 0x9c4ce87030f4e 0x27cc7f148f39326 0x3ba4088924d1a6a) (w 0x23d629884910ece 0x34f472d865d06ad 0x164c003805b1a72 0x45942058a230716)) (q (w 0x1bb437786f111ea 0x9c38189ab0e5e 0x1ec426982770c76 0x172c90f81a08b27) (w 0x9dc43b8593111a 0x2e74027863b1cb6 0x23cc13c84d300b6 0x172c7e986d28b97)))) (q (q (q (w 0x1cbc377844f06ae 0x16c72d80070f62 0x172e479863b09a6 0x9d436981e71439) (w 0x2e742e5834307ca 0x18ec013805b1cb6 0x164c22784d30f62 0x172e4c988f304f2)) (q (w 0x22342a489c51511 0x19cc47982790b26 0x34d45ce819d2166 0x1ec46fd80270b96) (w 0x172e26988f30c76 0x334c5ce819d16cd 0x113c1e1840b0822 0x452410c83c88823))) (q (q (w 0x113c2e581390b4a 0x18ec3d884d30822 0x3314511441191e6 0x16948a4821901da) (w 0x19c46c24219889e 0xc622e5c1e70352 0x223413982a9174e 0x21dc4c982790b26)) (q (w 0x1c1410c813904ee 0x18ec3d884d30822 0x9e443d802711e6 0x9d40ce8e5a8433) (w 0x1a920cec44f0da2 0x16c430819d0b96 0x1bc469a840b139a 0x1c1c2e284bd139e)))))) (q (q (q (q (q (w 0x9c26985930432 0x9e43d8863b1326 0x29420cec87d11e6 0x9c44382199bee) (w 0x3bb474983c884eb 0x22343d38531013e 0x21f4269819d04ea 0x1cbc38d907e813f)) (q (w 0x2232205c7030f4e 0x134c04f840b04ea 0x1cac4e1887d0c7e 0x9d6522888c813f) (w 0x48fc43a440b8816 0x102c2988533111a 0x29442cd887709f6 0x363422782770272))) (q (q (w 0x27c43d88890f62 0x18fc2698279033a 0x27e4c9888f10fa 0x29a20cec53310e5) (w 0x1cba13bc6432452 0xee2205c7030f4e 0x10461a28a791d22 0xde61e48e9106f1)) (q (w 0x233446587a90c05 0xa2488c44d3919e 0x9da144c4450686 0xb8470645938552) (w 0x1c1638d8b388b97 0x12423d4c7211c95 0x1d04294870d1f92 0x1da47bb876691e7)))) (q (q (q (w 0x23ee5ca848c91eb 0x9a24c9c2fd13ed 0x392a4cec71b08d2 0x273e01387170ada) (w 0x1b945fc857119ad 0x192419f49f38dd2 0x19344104a1d8c86 0x2dc75187c512c6)) (q (w 0x1d6c36b87350162 0xad474f87591466 0xfc458d4a23844a 0x291615a8a230eb2) (w 0x1e1c36787310f99 0x10061ae84008f9b 0x8860a682211c79 0x29a629e84c31ebd))) (q (q (w 0x1644094812712fd 0x10a4546c5871513 0x1d542dc8d0a951f 0x97a55bc45d1e3e) (w 0x6455b86d91172 0x443c94c837115de 0x124a1b8c50b017e 0x262a45cc6e50dee)) (q (w 0x4a3223ac50b08ea 0xbf44dc4ab7a1ea 0x2bbe3118e2a95ab 0x40cc2b182fb0711) (w 0x3d044e289d118ea 0x43dc2e043898e66 0x10c8f74b0f8c8e 0x103c0348aff0106))))) (q (q (q (q (w 0x1dce2ad87728107 0x105c2c19121075d 0x2c6e31191b68b07 0x21da4f7c9ef10ed) (w 0x15bc91a40cd819a 0x2d3e2248a12967f 0x2d9e3488e190f11 0x2c025b7c5131601)) (q (w 0x15d49304ba78552 0x8d443b4bc3878e 0x10c48dd8248846b 0x2fee18c831d03a6) (w 0x3382630c4ff0b15 0x305c35b4c7f8e22 0x4e48374ca78cfa 0x4363d6810c997f))) (q (q (w 0x437a5b9c1bb16e5 0x48bc18e89a90366 0x2745b84ccf854a 0xb3c43b4cd18146) (w 0x58e0b18876859f 0x342128c25110ed 0x32443b40d1847e 0x31e06388768193)) (q (w 0x21da384c70910ed 0x1c5443b470f8e1e 0x1c4e38988768e2b 0x21da0b4c16910ed) (w 0x8c443b498d931a 0x8ce11988768463 0x21da160c2c110ed 0x5bc43b416b82d6)))) (q (q (q (w 0x9ee11f827a82df 0x21da0b9c23f02e5 0x2b2443b42d385a6 0x2a611f80a89593) (w 0x21da530ca6110ed 0x264443b4c7b98f6 0x269e4d388769323 0x21da067c0cf10ed)) (q (w 0x332443b4cd39c7e 0x338678c88769993 0x21da685cefd10ed 0x8fc7c940298052) (w 0x35a676c88769a5f 0x1cf26b7d07510ed 0x461443b473d847e 0xb6e11f82da9af7))) (q (q (w 0x37a622cc4510ed 0x8fc8df40df847e 0xd611f80349b0b 0x21da1d5c23f0755) (w 0x8fc78142d185a2 0x365e91c88769b1b 0x21da16cc23f05b1 0x335443b4db9a416)) (q (w 0x377611f924e99ab 0x3ea0b8c17110ed 0x30c43b40fb847e 0x37ae11f924c8187) (w 0x2eda591c23f1645 0x22bc43b423f847e 0x2ede9598876915f 0x21da6b0cd6110ed))))))) (q (q (q (q (q (q (w 0x285477c424f849e 0x25477348778672 0x9c481446788ce 0x44244a04a15920e) (w 0x312c8a24e0d922a 0x1b544ac860f141e 0x1de433e867b0eee 0x16a433a8cfa941f)) (q (w 0x15a42b084329897 0xbcc17c87f68867 0x44ac1264cfb8f92 0xf6c2e84e19817a) (w 0x28ca715c6590da6 0x305c80c4e39852e 0x3e3435a901304fe 0x40cc4e289d11fce))) (q (q (w 0x35d43c649c58e66 0x28226bac71f0f22 0xf22504c3810d2a 0x144c5114e3b964e) (w 0x154452285869447 0x34fa511c5131446 0x29164428889140e 0x18ac2fa80f5142d)) (q (w 0x221c37186e7022a 0x19cc33a887302a2 0x271443a829709f6 0x27848818fe71462) (w 0x133470e88850c86 0x22240058847111a 0x223c2668e1d140e 0x3d48fe887a81eb)))) (q (q (q (w 0x223444288890c86 0x133470e800b108e 0x30fc6cb40f5911e 0x2214444864301ea) (w 0x223444784cd1c3a 0x222a07ac00b108e 0xe3407a8115813e 0x4561c6811481eb)) (q (w 0x1b9e50a83931221 0x45cc4e982db14c1 0xde41d883570b92 0x15c495280071e76) (w 0x103421b83c31912 0x131c4f989871e46 0x22c40f887970e42 0x8cc38042dba0b6))) (q (q (w 0x131c64d45c98e8e 0x8cc1608250908f 0x3a4479f87a88583 0x261e2b885a31b1e) (w 0x1304234871111f5 0x5c437d8dc891f7 0xebc1dc8043019e 0xa749114a1599aa)) (q (w 0x30fe0ad8f28942f 0x29fe2b6852714fd 0x326e23484c317f1 0x138c2368deb23bd) (w 0x2382208cd810822 0x15c460144e39396 0x225401089769a7f 0x2c04320850707da))))) (q (q (q (q (w 0x25da283c0af1fce 0x6a456d4d819b52 0x185c33581530412 0x23a42b88d3f0b3a) (w 0xdec1f686412206 0x35e47d4801d0042 0x36e4221872904d2 0x239c1a089cd0dca)) (q (w 0x27846c088951c0e 0x8262638469191a 0x9b428381752175 0x440c16f82f70c9e) (w 0x23a44708605129e 0x33442a4835906f6 0x347bf8b3b013a 0x360444a82b50412))) (q (q (w 0x35e446f88e511ce 0x110c1e58c8d0e52 0x36e490989e11c0e 0x273437584c70682) (w 0x2ce4748420988d2 0x498a283c4c71f52 0x4a1413648e58a92 0x24dc09e831905be)) (q (w 0x223259dc8a9125e 0x21644458b3b11ca 0xd041048a692426 0x15c41ac837b1c0e) (w 0x2cf4072919f0472 0x11a42638d971efe 0x39613887291af2 0x54c0d481c115b5)))) (q (q (q (w 0x15c469f859d0cd6 0xfb409e8b9f1286 0x360400e8021114e 0x9a46468d79001a) (w 0x381c22180e50e52 0x131c1a08db913c2 0x19ae138820908d2 0x841f686411575)) (q (w 0x36e415480af001a 0x82433584690682 0x39422189e104e2 0x8262638469191a) (w 0x21436386170f6d 0x166c2ce83b902a6 0x54c3db859e8cd7 0x19ac22784510c2e))) (q (q (w 0x8407c81ad00fa 0x123c2b584f9003a 0xd1c7e683c90dca 0x32346ce8a1f1b36) (w 0x11a43948269098e 0x3410480e504e2 0x3942638469191a 0x8479f83c88043)) (q (w 0x11a439482690412 0x1ed409c84e28043 0x34fc785859d126e 0x23342b584c7089e) (w 0xcea072c0211e7e 0x351486b815d07a6 0x1ea20d6c6431bc2 0x238417e89370f46)))))) (q (q (q (q (q (w 0x75c3fb8811035a 0x25fc12f920f202a 0x3942dd89310c86 0x23cc06a8225126a) (w 0x3b7459c8e5719c2 0x11a423b84c7071a 0x4a444998d79124e 0x8479f88cd0ad6)) (q (w 0x16fc2b48ff681cb 0x1b741158adf1e72 0x16ec498825d0db2 0x3545ce82fd124e) (w 0x3f2479d837d096e 0x12342488937064e 0x39437186ed0e42 0x15ac46692911266))) (q (q (w 0x11a426384df1e7e 0x24d2072c0211af2 0x3d0c4e888e1132e 0x11420a82fd0ce6) (w 0x1b8c248809d001a 0x24dc06a8fa9119a 0x10dc59b826906ea 0x11a42638c9b03d6)) (q (w 0x480458a41ad8042 0x844668d5701aa 0xd046dc8e07126a 0x11a44e686e3098e) (w 0x28cc15788e08413 0x27cc6c087a31142 0x82449b88571a7e 0x24d46dc80af0dc6)))) (q (q (q (w 0x381c1a089e1139a 0x844668469098e 0x6b407283c88413 0x320d6c20901cb) (w 0x141c04e83b1007e 0x1b8c0d68c6906f6 0x110c1a089e1139a 0x39623484c701ca)) (q (w 0xdf40d6ccdb1ad5 0xcee04e80e88413 0x1b8c10489e10042 0x110c1a08469139a) (w 0x28d44544437898e 0x138e80788d51286 0x141e49f8d331281 0x176428385bb09c5))) (q (q (w 0x233c4a8893a89c7 0x15241ac84e3127a 0x10dc5a08b150976 0x3940108d791b02) (w 0x2bc6dc92131c0e 0x2734371820913c2 0x131c221834108d2 0x223c4a8888c886f)) (q (w 0x34fc703802110f2 0xcec58a4437886e 0x82421b854909c7 0xd044f089cd0dc6) (w 0x8423484c70886 0x7ac7e483c88413 0x1b8c3768d9b1b1a 0x10de1048469098e))))) (q (q (q (q (w 0x131c1be8f3b1739 0x33242a4800d0c2f 0x312a335c4c71b2e 0x2c6432287f5102a) (w 0x1ea62b485610d8f 0x1ea43dbd26d1285 0x24bc8f8892c9023 0x12644cb88891022)) (q (w 0x20462ec85bb071a 0x237c49486751e85 0x1b1c44448e5925e 0x239444785690ac2) (w 0x3541c684991022 0x131c006837d096e 0x1b1e2ec85bb0a92 0x235446587a9119d))) (q (q (w 0x215c44585bb0d8e 0xc9c335800d2522 0x12646648db91b2e 0x35e423484c7071a) (w 0x152407285d90042 0x37ac21b84e28cd7 0x138e01085490cd6 0x3a49198cc50975)) (q (w 0xf22335c4c71dba 0xdf426381eb16d2 0x20464c987b68d8f 0x204449789511259) (w 0x204426988d29023 0xc9c28388890bb2 0xa2c6f8876b1112 0x54a07cc0f90356)))) (q (q (q (w 0x6a40f3883f0646 0x3a446da84150d3e 0x185c07c84f90792 0x1b1c259803f008a) (w 0x1c846cd848d001a 0x19ac37186ed0e36 0x846bc8469098e 0x138c10480e50bb2)) (q (w 0x15ac21b8e5681cb 0x365c04e81eb0792 0x39410484c70016 0x21e46ab888e81cb) (w 0x1b1c0f3c0d501f3 0x3944f787210412 0x131c6d4800d0042 0x31433580e5018a))) (q (q (w 0x824010846901ca 0x3b74422848e81cb 0x11a407284910dc6 0x13e2145c4c70412) (w 0xf242b58e57014a 0x1b8c37282690516 0x131c10480e50922 0x1ccc7dc40e588d2)) (q (w 0x222a145c22b0413 0x14bc29183c9133a 0x874870432381ca 0x262c44644378f6a) (w 0x22a44a388e88967 0xa5c95684370966 0x3e48c78b9d131a 0x326c2b780d51a62)))))))) (q (q (q (q (q (q (q (w 0x131c27d8533198a 0xf240f5809d1cda 0x14c4297919f0a46 0x55c27544b381ca) (w 0x1ccc5578327176e 0x23544658f5511a6 0x13ec07c83230966 0x2cdc64d919f0a62)) (q (w 0x34c42498e6d01aa 0x2742638cc50ade 0x14bc29183c903d6 0x2cdc443846901ca) (w 0x14bc29183c9098e 0x24c207cc46901ca 0x24d449b892715ce 0xbf43d489f68647))) (q (q (w 0x1edc49e44b39276 0x495446944d3925e 0x3d2271c8cb119e 0x326c0f5809d01f2) (w 0x39429785230792 0xd1431b9220813b 0x250449f8ae71256 0x3d66988c9b1272)) (q (w 0x3e61d88f3b23bd 0x141e23483451b92 0x24b207cc48b01f1 0x190c444448ba4ce) (w 0x134c24584b31632 0x126407a85bb09c6 0xc9c2838c9b071a 0xc8c2348d310926)))) (q (q (q (w 0x3402284150ce6 0x141c07c8493068e 0x9a469886ef0e52 0x326c0f5856f166e) (w 0xf247488cc5133a 0x14c427d8469098e 0x274072852f0a46 0x3a401f8b9c81eb)) (q (w 0xdd40f580f5013a 0x11a41348729098e 0x394291852f0792 0x149429a8cc4813b) (w 0x39c41b484a481cb 0x3e679588fc81eb 0x2cdc0f5847117b1 0x1c4c7da41eb898e))) (q (q (w 0x379c4b543238b5a 0x15c45b58b7106b2 0x27421b4c79f098e 0x15d43c343759d02) (w 0x19aa20ac7210e8a 0x122e37986ff046a 0x21b47e68e011e6d 0x48cc5ca4493813a)) (q (w 0x11a42608f371bae 0x134e34e8c4c8967 0x138e5618bdf0b79 0x118412d8c3319f5) (w 0x455c45245078dbe 0x105c03e8afe8b7b 0x12ec2ca84be8c2f 0x47408f825c8977))))) (q (q (q (q (w 0x47e10e8e44823b 0x16561978c631365 0xd0c32c862f0b99 0x1a7e38189a48cd7) (w 0xc6471782810575 0x435c46d46c785d6 0x13ec3ae891704f2 0x1bec3978641091a)) (q (w 0x1c64524912d0ba2 0xd143198707071a 0xf74459463391fa 0x448c1dc83b501f6) (w 0x23f41a280270332 0x29743e346f38c66 0x66437d83b9076a 0x18cc37989f92426))) (q (q (w 0x66653d88fd068a 0x18dc319c16b0ba1 0x18bc1b683b88de7 0x175e2e585d686db) (w 0x1c6605e8e5514ca 0x79657581e50d95 0x2e9c15487511d19 0x1b6c28347518a16)) (q (w 0x76c0ef8a548a0f 0x1cdc3218dd083bf 0x1d763ac8e9f0eb6 0x15123d4c2791229) (w 0xad45b747b787ba 0x24fc51789408f8f 0x2452408c921114a 0x66638884770332)))) (q (q (q (w 0x114c441886b0b21 0xd141d78417089e 0x224a41fc4fb0c5e 0x1c9c4ef88d30f8e) (w 0x372405789eb164a 0x55c2a2846b09e2 0x49241c58f251062 0x20fc38884990072)) (q (w 0x2bc3e344f18afa 0x381c51c83c89063 0x2234472ce47068a 0x220473688751062) (w 0x14c447f44f189e2 0x23a627888829063 0x21d405782b51601 0x1840068e1d111a))) (q (q (w 0x13ec41888e910c2 0x274441483189e2 0x2042278c4f11062 0x1aec36184bd082a) (w 0x941b683b90ba2 0x39b43178345003a 0x2624408401d813a 0x39b400e8d8d1bb2)) (q (w 0xa2200ec469013a 0x7427785450c5e 0x76278809d11ca 0x27a144c4f11115) (w 0x1e94364409f871a 0x103404f92490cae 0x9c891838b0752 0xd1441f801d0512)))))) (q (q (q (q (q (w 0x21842a2401d8c5e 0x258437d805b0cd6 0x746f580fb1b92 0x34200ec3450e22) (w 0x123c37d846d1b3e 0xd14388801d091a 0x38241e4401d8c5e 0x34335809f80b6)) (q (w 0x2c0c43986fb08d6 0x18bc1a28711091a 0x10e493f40fb803a 0xa2623683c9001a) (w 0x27c14489771b91 0x7407d853d0a56 0xdb21d4c3450c5e 0x3ec29583a900c2))) (q (q (w 0x3200ec345003a 0x3ee1a2801d19aa 0x27e04f84451d05 0xdb66bd86fb1321) (w 0xdb41a2809f01f5 0x93a04fc62f003a 0x10c02786f30d8a 0x33541b6800d1d06)) (q (w 0x7404f846b1b92 0xed2027c3450c5e 0x34027809f80b6 0x18bc00e8cd506da) (w 0x334552401d868a 0x13e1e4886b08d6 0x17e207dcd631101 0x3c9486186bb0322)))) (q (q (q (w 0xe9431783450e22 0x9c446d424f803a 0x2bc4ef89b886db 0x28c44d484fb1d96) (w 0x1904399816b02ae 0x3d2c057908c8753 0x3fcc760852b1fda 0x3ff4440888710ea)) (q (w 0xea42e683c9145e 0x105c261862f0e22 0x93c1a28439088a 0xea60b58157003a) (w 0x29920a5c14b01f5 0x399c3d089570be2 0x21a40a5887b1372 0x2bc8e6414b9102))) (q (q (w 0xaa475683b5a02e 0x105c0cb814a897b 0x130c1a290d308a6 0x223c0b58157003a) (w 0xd1425e414b8752 0xed61da824c8753 0x152413d804f0b1d 0x1e243c38a0b12ae)) (q (w 0x13c07d44bd89a2 0x484443a404f8986 0x417a07dc4fb0a56 0x21e4399908d044a) (w 0x26dc2878887111e 0x3b2c05791431d5a 0x12f4027901501f6 0x190435d86c309be))))) (q (q (q (q (w 0x29242e886f50792 0x105c317814b225a 0x434c21c844508a6 0x13e00e824f068a) (w 0x130c02791fb1119 0x11ac1e4404f803a 0x3ec027888281f7 0x7426684450872)) (q (w 0x14ac0628eca809f 0x93e15483b48297 0xed600e84cd1105 0xecc020803f04d9) (w 0x136026810a8083 0x2202085c2350e01 0xeca21cc01d0986 0x3cac21c44bd86fe))) (q (q (w 0x13c63778c8a89a3 0x15160ab922702d5 0x1e842f8d04310f5 0x1bbc21c83b50f12) (w 0x17c235dc68f0dea 0xd1486985f192ae 0x1aee35d83b50872 0x32361c4fb1e95)) (q (w 0x32c1d986c580b6 0x52c2528f4b06b2 0x223473488750a56 0xe4027862f068a) (w 0xed421c85550df6 0x446435d83c901c2 0x1e848ed414b8872 0x410c2aa887b0b16)))) (q (q (q (w 0x3d2c27d8247052e 0x5ac11289df015e 0xed42f8814b02ae 0x223c21c834521a6) (w 0x11ac144414b89a2 0x3b2c29585788513 0x21d4057821d0f42 0x151451189df10f6)) (q (w 0x223c0b58289111a 0x2924335841302ae 0x134421c80390296 0x52e1da862f0e22) (w 0xaa40ab8d170ba1 0x13ec3178345049e 0x220401c888d090e 0x52c4dc801d0986))) (q (q (w 0x93e0a58879026e 0x13c20a5c14b10f1 0x434a209cd350d1e 0x1340204487868a) (w 0x7d402483b28083 0x1a44105817f00b6 0xd140208237035e 0x282c391804f0c5e)) (q (w 0x9b2024c14b090e 0x282c391819113d6 0x124075814b090e 0xe2a0bfc01d0986) (w 0x6541d941f58826 0x292437e826d03ea 0xd1402480eb02fe 0x13c00e84c30c5e))))))) (q (q (q (q (q (q (w 0x52c2438a0b0e46 0x1242d6921a8093 0x52c3178711090e 0x21d2024c01d0912) (w 0x656446817f9972 0xd640fac9b50495 0x21ac0ca44139102 0x22042a984131bfe)) (q (w 0x7426180af018a 0x124447865702ae 0x29241a285cd076a 0x9400687110c5e) (w 0xdb2012c62f1492 0xd640fa89170752 0x195c012805b0766 0x29242e68157111e))) (q (q (w 0x13c31783450e22 0x1224057814b076a 0x9600e84c30092 0x25d416f80d52281) (w 0x1b6421c85530eee 0x94057814b0496 0xed4024888f02ae 0x3416f8040832b)) (q (w 0x1f1c43a80c50eee 0x1ccc37e86ef015e 0x940a5804f0c5e 0xd140ca9099111a) (w 0x7426188810aa6 0x96024888f076a 0x32c024c7c710e9 0x2bc1da888d004a)))) (q (q (q (w 0x961a281952132 0x2924335816d0511 0x1c440128f4b1d96 0x4dc127862f068a) (w 0xe344cd40258296 0x7600e802508ee 0x13e3af91a714c1 0x39b466480c70019)) (q (w 0x1d643548b4a818f 0x2cac24f414b8eb6 0x6562a8867706ce 0x71639f87810389) (w 0x1f2a0fac79f1b75 0x10ac77a424f8066 0x107c20e82048513 0x4a9c0e987fb13d2))) (q (q (w 0xc647a68c6118ca 0x5146b28ccf153e 0x301a1b6c5550552 0x14f467243a98ab6) (w 0x37a41f98f70876b 0x144c3ac87350b22 0x107e0fb80848827 0x68a21cce910b35)) (q (w 0x1c5c20241a3903a 0x91c0dd86b4880b 0xc5a243c2a503fe 0x12260ff86b5037a) (w 0x127e4f491331a05 0x1682252c2ef1f21 0x10a490644d18f56 0x17c60d98a648a8b))))) (q (q (q (q (w 0xe1a335c41b0d65 0x1c6c26487051e9e 0x329c79a903e8d53 0x4a2c18c46bb8cea) (w 0x36f436f8afa8ddf 0x240445946f38176 0x1c1637b84b50b36 0x11841ce83652035)) (q (w 0x121423e8c6f0936 0x18345188ee10ca2 0x40241fe900c8e2f 0x15a41e0475f9902) (w 0x74481f47818ac2 0x408c82b47c7982e 0x5146cc481187e6 0x9c1e386a89063))) (q (q (w 0x20fe34089d08d53 0x218652a803712fd 0x2e9c1128e9f0e31 0x7ec82b48738552) (w 0x214c20c86510b0e 0x1f743f287c30fe2 0x2b8486b860102c2 0x1cd439b8751202e)) (q (w 0xaa42d88bd10dae 0x3a7a328cba7017a 0xaa45e886510db2 0x153c2ac88308ca3) (w 0x239682a8ae89167 0x942474c2eb1c99 0x40b47464901956a 0x248628582a921ae)))) (q (q (q (w 0x942494c2251ad9 0x10a48b1492b815e 0x40d41448056925b 0x415400288210fa2) (w 0xc5435b4005816a 0x2cb45e783f919da 0x143088429072e 0x16322861117c6)) (q (w 0x22c482d91130ed1 0x1218ac5390f2e 0x184421483970066 0x1f4605e8876800b) (w 0x1cc436a8d470ed5 0x21de0de8df48ed7 0x1204154845f1839 0x2b2c60e492f979e))) (q (q (w 0x3072499c45f08f2 0x11f462e86e109ca 0x24bc12282431266 0xdcc6a044e58376) (w 0x346c000801306e7 0xf043fa87e5102a 0x1f9636d8d7f08be 0xfc61ce83f11a81)) (q (w 0x20563d582d30ed1 0x1d3c12184790dc1 0x15441b842438b6a 0x4bc94c8f2f12a6) (w 0x16bc3a490a686e3 0x35bc3448ba31d2e 0x31e44588c7b0e1e 0x10e22dac5710e42)))))) (q (q (q (q (q (w 0x131c2b887971d72 0x1d3e81a8d708873 0xf22497c53513fd 0x22c416d85350d2a) (w 0x21fa499c09d0872 0xf2249bcf7323f6 0x24cc2278c291426 0x1ebc26385711912)) (q (w 0x24cc49b81149267 0x270208ac253111e 0x24ce440907f0072 0x131c644871d0f65) (w 0x9740728c6a8f67 0x1dd42a486d90b36 0xbf433a84c713ee 0x322408a88891d22))) (q (q (w 0x3963d78933098e 0x10dc10e92771cdd 0x131c644809d0c7a 0x394543844f0f5e) (w 0xa3c16340e59266 0x433a08ac769052e 0x110c29a811507ca 0x221c1bd81eb0792)) (q (w 0x1ecc0a8887501ca 0x274263887f1912 0x3963d782531266 0x250208acd8d096d) (w 0xc844a641eb9e56 0x1ebc26781c71dc6 0x100c08a41c78a62 0x1304843859b0922)))) (q (q (q (w 0x22042b78fcd08d2 0x1c340e3888b0072 0x45607287af0a62 0x1904596903d0e79) (w 0x180c3e88861038f 0x222444282df065e 0x30a48b98be9110e 0x21f41f787af1b8a)) (q (w 0x41fc2b7887f01ca 0x30cc0e34437822a 0x8942d487d10596 0x141428b89e8838f) (w 0x1f740b0800115d2 0x277c14f82b10f86 0x110e43a873d051e 0x190444484171811))) (q (q (w 0x54481e8e430b42 0x71c44284430a72 0xfbc11287af208e 0x10dc447907f0ade) (w 0x39443e811510fe 0x96c17f8442838f 0x17ec34c8175238e 0x22142d6861f0bea)) (q (w 0xa3a221c3ef044a 0xcbc43a873d141a 0x16fc05791bc851f 0xb3485e86410336) (w 0xa3c29c8151207a 0xe0422185b1065e 0x223c0e388870e4a 0x39443e87af086e))))) (q (q (q (q (w 0x45483f856f10fe 0x221c27a8888838f 0x184c3068615110a 0x39443e907f038e) (w 0x3bba08ac9c1022a 0x44941e48baf0946 0x71e23484c11912 0x436221bc0e510f9)) (q (w 0x221c4428889023e 0x184c30680e50f5e 0x244a08fc4370c2a 0x71c01c8567124a) (w 0x1ebc3098615023e 0x10dc300811501ca 0x368208fc2791116 0x1ebc4ab8ce712fa))) (q (q (w 0x9e495d8eab03d6 0x45488d810d026a 0x1c0c06941358f52 0x4d609a888b038f) (w 0x28cc0f5c73d10fd 0x19747788769052e 0x221a21bc7af0a6a 0xb2c3718aa71872)) (q (w 0x212c3b386c1035e 0xb3469b80f70c82 0x22141478151207a 0x28443a0810d1a7a) (w 0x21f41e485250ad6 0x47c08a80e50f5e 0x3de21b887f1ee6 0x13047c792870791)))) (q (q (q (w 0x220424983210f5e 0x45409a80f70072 0xf2471c8efe81ef 0x13046ea8c89015e) (w 0x4543d78f3708d2 0x9e444580391102 0xa5c1669194826b 0x66c0578ffa8597)) (q (w 0xa3c2df86db02a2 0x198c0cdc885065e 0x1ebc29a87690c82 0x21fc165887d01ee) (w 0xc8608f80e5026a 0x23d432086650335 0xf2429287410ed2 0x21f443f82cb0642))) (q (q (w 0x4d407b81150f5e 0x3967bc811f01ca 0x121408ac32f1109 0x220401c888a823f) (w 0x286409aca7b20fe 0xec6a0419b9386 0x218481740318062 0xc047918c8597)) (q (w 0x11947884003844a 0x220212cc83304b2 0x159c309839f10ca 0x39409a82250336) (w 0x66e11285b2826b 0x1cfc8da8d2f0ecd 0xe7e17989808643 0x10de3b28bed0ecd))))))))) (q (q (q (q (q (q (q (q (w 0x110e17d910514a9 0x40cc80682ef1e8d 0x2a8433a8cdd1a66 0x158c1fd44a38e66) (w 0x259a1fdc95f0cfe 0x434228bc675207e 0x2ada292c5ad0e22 0x21f437d844f098e)) (q (w 0x176412986131376 0x188c40545359102 0x21f4197927a8acf 0x20ac63984350ace) (w 0x20843fa8a3d102e 0x15a42b086730c9a 0x253c4e88a310a92 0x220c03888810a6a))) (q (q (w 0xb7c2ec88890ee6 0x11fa21ac27110f6 0x13a4370822f0126 0xaa414e87f31686) (w 0x262c340864d0c9e 0x16a44a789d11462 0x94c16f8435110e 0x24e399827110f6)) (q (w 0x316c18b81410409 0xf0489987fd142e 0x19fc3408b850fea 0x221c41d85a913a2) (w 0x14542d8887b05be 0x20a493d422f8a06 0x21f440b8c73065e 0xff42b39097147a)))) (q (q (q (w 0x253c4e885490ce6 0x220411785d90a6a 0x1454281888300e2 0x21ec16f80930a16) (w 0x4da049c88904e2 0x10d62ec822f8e96 0x3dfc66f8c910019 0x13a631784c7089e)) (q (w 0x1c5a29ad06d18ad 0x1d4c50b87f310a6 0x14546404567853a 0x14d42b3898b09e6) (w 0x19fc34084e910fa 0x6dc3bb87750a92 0x221c39980711102 0x10d64448885086a))) (q (q (w 0x24c21a84751105 0x24e138887b05be 0x1d6421ac2a9026d 0x13a6399827110f6) (w 0x20ec306802510f9 0x10d443d40258bb2 0x20048f28f848acf 0xc5c1eb8e7d0b02)) (q (w 0x13842b383191fce 0x1a040db867f09d2 0x21ec16f894f13a2 0x24e049873304e2) (w 0x13a6442861310f9 0x21ec16f8093045d 0x19d4117409384e2 0x21ec16f809313a2))))) (q (q (q (q (w 0x20f428e409384e2 0x1cd41e9822f8ff2 0x26a486b906d03f6 0x291418c81451fae) (w 0x282c0d881370552 0x22143218eaf0d4e 0x9c443d8093111e 0x164c09b451d85be)) (q (w 0x1474138887b110a 0x3c2457f88748a3b 0xd64029839b082e 0x59c7cc81a103e6) (w 0x60c30f8fad1d0a 0x21a47eb81f71376 0x220418c81390282 0x16b42ec8253017e))) (q (q (w 0x2c522b3c1370552 0x2e944418c1101ce 0xc640a28fad22aa 0x24c447872305be) (w 0x21ec09b82a90d4e 0x2bdc3ac45f584e2 0x159c2fa887e8c07 0x21ec049888f1416)) (q (w 0x17d628e82df04e2 0x9048aa8faf1711 0x60c30f8e8502ce 0x159c43f87110bea) (w 0x21ec16f851d0b5a 0x24c4478a0b04e2 0x68465185d28a3b 0x16430b839a8acf)))) (q (q (q (w 0x166424645f580a6 0xf2407d83271c96 0x105c2258fbf12fa 0x1a435385f50116) (w 0x3ee44383610a66 0xe640628e111609 0xf4029800d0ef6 0x2bfc0458bff0b42)) (q (w 0xd8407d843f0ae6 0x1a429989d910fa 0x4e443481671106 0x21d40fb820106da) (w 0xaa45f88fd70632 0x282c184872305be 0x14744438093111e 0x21fc388827110f6))) (q (q (w 0x481a062c137017e 0x26a486b836d0e6a 0x49547ab8eaf026e 0x2fc06288850c86) (w 0x21ec28e888705be 0x51411740c584e2 0xc640fd873507a6 0xaa47eb89a921ae)) (q (w 0x41b407e8477026e 0x3ee43d88850c86 0x179c2f281fb0d45 0x3f7c19a8fe50d6a) (w 0x495483680fb10fe 0x94c44285a90c86 0x131c24b40fb90f6 0x440443e8571045f)))))) (q (q (q (q (q (w 0x2f541f7841b1106 0x7ec43487f913d2 0x3f9435a86b30402 0x145486b813686db) (w 0xf4e8368fdf06da 0xcc436e8161048d 0xa5c167887d1a9a 0x1f842e881cd0c6e)) (q (w 0x21a43f9816700d2 0x7dc10081fb0fc6 0x190419385b10d6e 0x4da198c1b11fca) (w 0xb7c138887b1fae 0x30c423d885e887f 0xefc24f45f5853a 0xb3c2fa82970662))) (q (q (w 0x21a40b38069039a 0x7dc10081fb0d62 0xf4c3208649087e 0x3ec062888110f6) (w 0x282c0d8851d110e 0xb7c1388093111e 0x415401d85e4859f 0x2c043f986d5207e)) (q (w 0xcc61548c310eb2 0x5841b59171048d 0xdae3f080bd20aa 0xe5c1b2835d1db5) (w 0x2f3c05a822f10fa 0x15c419884fb1c32 0x1aac0a288691106 0x3f5c18c820103f6)))) (q (q (q (w 0xcc6324887f0552 0x24021e9c1b1026e 0x1c4c0b78ac90ea6 0x1ac47eb83170462) (w 0x314440887b07a6 0x6c428e888701f6 0x24c44783091416 0x21fc16782df04e2)) (q (w 0x5bc495848287a7 0x1b5c14b82310e26 0x14543aa875b21ae 0xf4c8368fdf06da) (w 0x220443d887f059e 0x147444380fb018a 0x24c4478a0b0362 0x320b7c2df04e2))) (q (q (w 0x1db40ce92691b0e 0x14cc01084c10106 0x4e40a288691106 0x3f5c18c81f70402) (w 0x11a438881370552 0x6c416f80fb02de 0x221c049888f1416 0x2204138887b0a3a)) (q (w 0x3abc43a4021818a 0x21ec16f8021018b 0x1d44441402184e2 0x2c74792887f0136) (w 0x16b40c1816710fa 0x281c09b8b470c2a 0x21ec35380210c02 0x24c4478a0b04e2))))) (q (q (q (q (w 0x3ee27d87cc8043 0x1f40f98ec50ae6 0x1a457f808b007a 0x220c43484550f3e) (w 0x4e40a2814103ee 0x3abc43a8319062e 0x3564949928280fb 0xb7c21a807c82df)) (q (w 0xc24391827110f6 0x2224049888f1416 0x4412740938042 0x3c82100c39d072e) (w 0xe741cb80110066 0x93e28688748463 0xb3e446850b1abd 0x160c19e8f9d196d))) (q (q (w 0x443c7618327017a 0x117444182cf18de 0x1c4443f809b09ae 0xe3430f85b10e26) (w 0x9c445888d1102 0x19cc5c086b2859f 0x21f430a85f702ca 0xc26013888b1112)) (q (w 0x97c16f80d50be5 0xc240ba8a55067b 0x190433383c90aea 0x16b430f8fdb0e3e) (w 0x15d42f94309844a 0x1ba41a782df01aa 0x174452a8a950dca 0x1c940ba83230b9e)))) (q (q (q (w 0xd3e2d6861f1fb6 0x11bc3a2830910f1 0x187c7ed86670792 0x185405f88810b5a) (w 0x2e9443f888910fa 0x96a184c0271116 0x1c4c3808223067a 0x15d43a2846f0612)) (q (w 0x3f6c1a786670792 0x60c43c817502ce 0x2204392861f0b5a 0x222443e8615017e) (w 0x9c4458ba510fe 0x3ce429a80fe8613 0x14547c68f8b1d02 0x3f7c7f38a311112))) (q (q (w 0x1ccc0d886410cb6 0x21ec1088b28867b 0x3da453883e710ea 0x59c19e83230ba2) (w 0x187c2d68a6d111a 0x21e40ba8ba510fe 0x9ec6b042118306 0x60c01383090bba)) (q (w 0x21d415e827a8613 0x196c7b483e7039a 0x22246b090d321ce 0xc2444782110c2a) (w 0x6a4013888b10fa 0x29b444681670356 0x2e9443f861f0b5a 0x2b0a108c18310f2))))))) (q (q (q (q (q (q (w 0x2bc44183098a16 0x19040e5802b1e7a 0x44a403086e9059e 0x60c10891870692) (w 0x16b4536888d02ce 0x21fc00380090c3e 0x20dc167402b974a 0x223a108d1870397)) (q (w 0x185412b88891f66 0x1c489c88791106 0x187c2d688811d92 0x95e013888b10fa) (w 0x6ac86990e721d5 0x341435b432382ce 0x2e0430a833d8736 0xd641918889069f))) (q (q (w 0x1c942fb85fb0ce6 0x594108887d04ae 0x1c5d2887f0056 0x22340b380271116) (w 0xae30f85ad14da 0x72c444834f10f9 0x17dc2fd867306b2 0x70410985cf0dc6)) (q (w 0x187c2d68a6d02ce 0x29ba0b2c0271116 0x11744418e1f0a16 0x21fc440809b059e) (w 0x29b44468241106e 0x187c013888b0b5a 0xe2444741cb82ce 0x17e443c871f0ce6)))) (q (q (q (w 0xd645e68e850bf6 0x1c4470f8567064e 0x684029913910fe 0x29b4446887d0c2a) (w 0x9c44581cb0b5a 0x59c30f81651112 0x21d48808e5c8423 0x220c78486670ae2)) (q (w 0xc9c214887f0ba2 0xcf437287130e22 0xd6420685670732 0x17ec095800d0ce6) (w 0x22043928f990bee 0x72c43e86150422 0x22240b281a100a6 0x59c0d480271116))) (q (q (w 0x187c2d68a6d111a 0x3f4413d40538056 0x73443a82df057a 0xe141f38f0913a2) (w 0x21fc339868b0746 0x6842fb85fb16c6 0x196c44786e30e22 0x358486890d321ce)) (q (w 0x6a401380531f66 0x29b444681670356 0x14e015861f0b5a 0x274415e82eb10f5) (w 0x2c44339888f10ea 0x7341ed86cd1a26 0x22340d483e706a6 0x196c869802b14da))))) (q (q (q (q (w 0x187c0d590e702ce 0x60c43c8d61044a 0x4344388887f00a6 0x2574447402b8b5a) (w 0x1364627888302cb 0xac167888d0b5a 0x14c0c1887914da 0xae2d690d10c3e)) (q (w 0x386453285d710f5 0x14e0d882970592 0x223a0e5c5711105 0xeac4bd42119692) (w 0x95e175874a8483 0x424a167c25304f5 0x431c7cd4323895e 0x2904240847d006e))) (q (q (w 0x3d0c83886d90dae 0x8a4448433d85d6 0x3304462434f85f6 0x20b47e088a6870b) (w 0xe6680a87f68713 0x23121d1c8e91215 0x449c2fd43d395e2 0x15ac8d144358bee)) (q (w 0x120e1bd8b0c887f 0x23b224fc0af1d59 0x2bd469e44af826a 0x39413888c689af) (w 0x10b6216907289b3 0x23b228ec13d1135 0x339c09a897d1806 0x315229ac5311cc6)))) (q (q (q (w 0x159e26c88db05d6 0xf2458c8daf1179 0x19043768741064e 0x21b442587671c4a) (w 0x133469681390ace 0x243c09a88ed1dd2 0x24643d5870d0a62 0x14c426b88c70a6a)) (q (w 0x1cc454941358f56 0x1eac72c89191a7a 0x147226bc4d911b6 0x236c26b851d8a72) (w 0x298229ac54909b2 0x7dc36786f30d26 0x446c44d843d063a 0x195c26c88db0a72))) (q (q (w 0x292a2b3c2970f56 0x136446d8e5303ee 0x1eac72c89190cae 0x13442a484d68b07) (w 0x1d042c183c90892 0x1eac47e85671a7a 0x14d426844d7924a 0x21ba268c4d70892)) (q (w 0xf24729820f0282 0x34f43a0874309a2 0x195c26c88db0f56 0x236c26b851d09ae) (w 0x2e6c46d420f89b2 0x1eac72c891909b2 0x83e1078139052e 0x397c5af8f452235)))))) (q (q (q (q (q (w 0x306a107c7ab041e 0x1c3c16389a707d2 0x13462c48896858f 0x2ca26bd10f025d) (w 0x241a059c2b70546 0x4ec43842b79c1a 0x2fa09dc86b113a 0x158c866451d8c12)) (q (w 0x158e3018a328a6b 0x159e15a85130eb5 0x44445bd84030da1 0x18643d0908f0d12) (w 0x3f6c37a92648807 0x18941ef83c90aee 0x10545bd8ba11c2e 0x39c21efc6890f42))) (q (q (w 0xf74364458381c2 0x11e623c8c5c8b13 0x2952064c0c904a1 0x42bc59345dd8fb2) (w 0x1b747ea46038f12 0x185e8ae88070496 0x3312311c68d15dd 0xdf42348e0711e6)) (q (w 0x85e10b81cc8cc7 0x41c4253c3fd094d 0x243a333c6d915be 0x18543098913041e) (w 0xbfe17f8f38841f 0x13be27783e90791 0xeea345c6491811 0x25fc43083bb802e)))) (q (q (q (w 0x1b362668a1e8d83 0x220a0cec4cd0339 0x47644414701828a 0x1d9e0a292ae8e2f) (w 0x2fda3b6c7ab125d 0xe48c8477b8e7e 0xba443c47a9918e 0x27a45ea8d148f5f)) (q (w 0x1ece0a282a51fb2 0x31823e6c79f1c25 0x18ec4d547d989e6 0x121414b892a8fc7) (w 0x32623fac50b1d1a 0x91424048018a7e 0x20d42e386530632 0x33b440e8c1d10a2))) (q (q (w 0x3e541978be30b56 0x11494b4653844a 0x20ae38a8bb69017 0x1b9a416c79d139d) (w 0x1c8480846e7917a 0x20f63cf8ec49067 0x31fa1a6c0cb0699 0x13345a648518786)) (q (w 0x18a638f862890a7 0x882435c7211785 0x131c4c34221889a 0x1016381840490db) (w 0x380a40ac5391029 0x32dc0974871804e 0x23ce00e8c449123 0x1e3a47ac09d23d9))))) (q (q (q (q (w 0x1cfc8ba478f8e16 0x626346818891fb 0x373248cc79f21b5 0x9c6334925813a) (w 0x28605180a0925f 0x4ba051c613037d 0x3f411f41bf877a 0xef6308911c847f)) (q (w 0xe9a099c6e30265 0x2f477c43a78e42 0x7560ea87c68c23 0x10d2371c0271ae9) (w 0x181434244358e3e 0x17ce38f85f28d0b 0x34ea3e3c50b1051 0x1ccc86246f18de2))) (q (q (w 0x7963ca81e49053 0xfc2027c761009d 0x1e5c2da43f18c26 0xd9e1b383fa8b6b) (w 0xcb21fdc6490d5d 0x1334208432d8c1a 0x1abe37687048823 0x3562382c00b1815)) (q (w 0x494179813105f2 0x24ce27f8bda8ec3 0x24de389816b0ba5 0x24da49dc1df21f5) (w 0x914132493d8c62 0xcbc28589b31d1a 0x8ac0ed8666929b 0x1e12333c25d04c2)))) (q (q (q (w 0x1e162c883f309e6 0x419c33349538b16 0x199e39982eb20e2 0x87c0c186250341) (w 0x25860b381a092bf 0x15a48a9496b842a 0x1b5c39c877912eb 0x84c02e808a92f7)) (q (w 0x1c54128498780ce 0x1d04166919c9313 0x264620e8ea4931b 0x20e60b683491071) (w 0x47ba4c9c7951ced 0x272c09c85a31b1e 0x275c2a48def1a62 0x37ec374870914ae))) (q (q (w 0x1ec438d80270c76 0x132459f49978992 0x19641a585d09337 0x23b43058912933b) (w 0x123437d81990c5a 0x245401384cf1222 0x1c441a586010a5e 0x133e23492088333)) (q (w 0x3a0c489861511d9 0x367c5bb800d0cb2 0x123437d846d0b9a 0x11b630087110696) (w 0x185448891111225 0x11b426688ed0c1a 0x1c4426783c30332 0x19aa0ccc52f0696)))))))) (q (q (q (q (q (q (w 0xf4043446d8cee 0x88c4c4403d8116 0x1c442d68fb4891b 0x18b61508e98899f) (w 0x26e2335c4630dc1 0x223248acb9916f2 0x7bc48a80ef81de 0x5c0b041ef8ede)) (q (w 0xa841138ffd0492 0x12da3efc7df0fde 0x3542a486d524ea 0xbf44bf89f70eea) (w 0xa9480f49158cea 0x269605e8f529313 0x1a74203831308b1 0x1c94626861d0b5a))) (q (q (w 0x25dc247431386f6 0x116623484c3191a 0x36a230ec7112149 0x14ac83d469d93f6) (w 0x14ae64d869d1a32 0x1b12056c0f30159 0x1c041f040f380c2 0x14f41a5848e8d8b)) (q (w 0xdfc0c285f892ef 0x28cc05782dc86ff 0x26ae6a58d6a934f 0x26d627d8d791235) (w 0x1d9a4ddcd9b1b19 0x18bc3bf4767843e 0x31b481d43438686 0x11a44d5462f93ee)))) (q (q (q (w 0x26ae23688208eff 0x2f8468485dd0b65 0xb9c1128861062e 0x6c00c89de8b67) (w 0x217e150885e8bbb 0x386a12ac25504b1 0x96678889490262 0x20fa4e0c3d72011)) (q (w 0x56c2e0483f85de 0x74477464f8c9e 0x276c304860d123e 0x1c845cb49cb923a) (w 0x29841ee8b66939b 0x1cfc32e877b0ec6 0x468c74b47638e1e 0x1c842ba852d1746))) (q (q (w 0xf243488414939f 0x30a4390876314c2 0x8f6318823c93b3 0x23646c280bb0386) (w 0x195c2ba852917d2 0x398c7b7889509f6 0x34344ec89cd1852 0x8f40cb86d28387)) (q (w 0xf7446c80bb0c62 0x195c0e183c919ce 0x398c7b7889509f6 0x34344ec89cd1852) (w 0x19740f28768832f 0x1a2431284150792 0x3c6a0e1cc290e42 0x35ca11ed09d074a))))) (q (q (q (q (w 0x16a430384eb19f2 0x18948738e3a874b 0xf767598689060e 0x36143b486250b11) (w 0x15040e145898cba 0x30a41ee88bb0b12 0x1d8c34484151d66 0x24ec3f941c38e42)) (q (w 0x294c8f5829f0f8a 0x8944ef861102b6 0xdfa1eec0bb0b52 0x1b421bfc63d0d12) (w 0x44da2a0c68f1f3e 0x1e3a2c4d1ad003a 0x195c8cd89e520b2 0x4a82106c20d0c32))) (q (q (w 0x18f489e46118c4a 0x1c3431487e693b3 0x2ba46b7892a8fcf 0x36fc8f4816b14c2) (w 0x1c2c74b84fb061e 0x22ec14384369257 0x456c1f649eb8616 0x3baa1f6c3270792)) (q (w 0x439c2e68dfd1dde 0x279469e828d0dea 0xa36318870b0cae 0x1b2a4f9c56f1771) (w 0x184410585a71a8e 0x31c24fcc6250d1a 0x37f24ffc8d901ca 0x5ac0278a0d95a6)))) (q (q (q (w 0x196c513404f8c62 0x18c43194a138c62 0x15c442b8e508c67 0x1a3c8e54a1f8e42) (w 0x14dc29383c9198a 0x28be2b88a279b4e 0x28e65ca86590c65 0x2dd44cc8bb10d09)) (q (w 0x295e30c896c947b 0x1a249208a9103c5 0x2976009839c83c7 0xc943a3869713b9) (w 0x2b5a4eec78b0f1a 0xf2434b81af02ce 0x3e8c3c686e50e8e 0x287a534c5ad0f16))) (q (q (w 0x1304659878d081a 0x1242537c57108d2 0xf22543c0cf1a3e 0x3cca549c263243a) (w 0x25ac4424aa582a2 0x19cc1ac80431332 0x105478d8f870d7e 0x10e2b88a7f13ea)) (q (w 0x1afe44286410c0d 0x7d43c587450791 0x495a4b5c7210ae2 0x2c9c2ae49f582a2) (w 0x2124312821d1536 0x3448c4455d8d12 0x3d3c5e04a7f8472 0x2abe89d83c8954f)))))) (q (q (q (q (q (w 0x2aba55acb510791 0x2abe2608b511f1e 0x1a340c081891cf5 0x8744fa85ad0c4a) (w 0x167c2918e908313 0x214c4be84cd0b46 0x445c18f896a8a47 0xc7e31e857124fa)) (q (w 0x20742a48ac11dbd 0x16ac5f59293148e 0x84c0e6459f828a 0x2f72346c16700d2) (w 0x16ac2cf929317d6 0x51443e88890852 0x181c0028bcc8b3f 0x21f44448887065e))) (q (q (w 0x1d342cf40058a3e 0x122cfc5b10e7e 0x167c002c8850fa2 0x167e43d851f10fe) (w 0x453a328c50b0ca1 0x35341b587e10dba 0xdae7f289e90fe6 0x231a429d1a111b1)) (q (w 0x167a55bc8c5017e 0x1944002459f8e46 0x5ba002c88d10fa 0x19466678c6505da) (w 0x167c43d800510fd 0xf02002c8791106 0x1409b459fa3c2 0xa64519400590f2)))) (q (q (q (w 0x20442d4847b0caa 0x30f4676867708da 0x291c2c884e10fb6 0x89468485ab0852) (w 0x14842f181fc8fb7 0x3f6473e854f0d66 0x4a4c5238591054e 0x3424589814524f2)) (q (w 0x802408c429044a 0x2f3255dc0b508f6 0x2b063e588b70026 0x277c84480dd01ae) (w 0x143477b8abb1466 0x8942c88beb2526 0x19dc1e04ac38852 0x13f42848abb204a))) (q (q (w 0x494179812919fa 0x28cc05a8e190852 0x100633b84009593 0x49c74585871dee) (w 0x2b244bf88610246 0x4132564c4291466 0xbe44034ad3836a 0x2b0477b4ad785e6)) (q (w 0x2aec56c4ac189fa 0x100477b88b71582 0x49c06b858709fa 0x2b5c4bf88610246) (w 0x2b0c09f8ac915a6 0x142c43941238852 0x2a242a244019242 0x24c22a2c50b0852))))) (q (w 0x16ac2c884291166 0x21ce28581451f4e 0x1c0444487db110d 0x21fc43e84010a3e) (w 0x1f6e441800510f6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,30830006724629745713192979),(2,5172608729671532664697785133506614),(14,132506520821961),(16,860288142531305585),(18,1085484616305680487),(19,2040039),(20,1153060607123234868),(21,132506655170733),(24,4464566976134219358215),(26,139103723774005),(28,139102516093015),(30,7674638256168252833927),(32,4990047229548098434626918186107015),(33,1569466269516817657898588492675708708740803123299683729511),(35,13825794191),(36,702630267856527380),(37,574474001738252496559116836999),(38,9076694405056833142919),(39,633901773564567415396318699572),(41,467993626684300122464683745333),(47,983094),(50,9408979023552426025150),(54,8301958159064376705157),(56,123703179010133),(57,515042602433362833698198765704),(61,9298239987019668201577),(62,5172623588274705243112317521477692),(65,569512871704852527901645709457),(73,105015642398841),(77,1013427578131259513),(78,123709488275657),(79,8560262138234951729287),(80,609140252142318316026823090323),(81,4464598510128979419209),(83,69823915677937673894011027),(84,100067571884085),(86,7748474770410060284051),(89,2535581002713767303746062441824260),(95,66527433515093),(97,86321663098932),(98,85770296107070),(99,8449577176790337634356),(100,73751411773994998611091508),(102,117108525670452),(103,117107988676660),(104,702643465285042229),(105,1121530463808921815),(108,42374010715946587046437488984683856004),(111,2854839792045954074922703708873042622504157237),(113,30528586971505176942649382),(114,139103321989175),(115,118209782145156),(117,117657878831238),(118,574473095154568256077478568134),(119,68177841807444),(121,13490077833),(122,70126220505419381507285014),(123,9335137992515239993397),(124,963886877013344311),(125,42540468488705584999568908849211900029),(127,524340),(129,572025874367619093),(133,75566940623001156504936500),(134,1139543211641413805),(138,125350030417989),(142,30239925477403),(143,1026871298280202260),(145,20605326104474070259032285758456520757),(148,53332488618047),(149,628947897750361596845895303334),(151,8322211925),(153,633902378175055679450502586568),(154,626470505961032921106491580502),(155,1499188),(157,123155772473377),(165,309519165813135870675143671868),(177,11611185204),(178,139646366130231),(180,11074052148),(181,15369281588),(183,309514329076704617347842146336),(184,70126147164364874680680500),(185,1026915284114505781),(189,2140065532221906542598),(191,702630267856863264),(195,9408884439714383716527),(196,5192893615457678886773471795724445),(197,76776087835077566113988807),(198,8486403079601895841820),(199,77077323035185856701276317),(202,4169432591650964299855),(203,77380661434357071298093120),(204,77077470622645396767055958),(205,247607655189311304061667131398),(206,9003024534997898076307),(209,314470925453655958923021557792),(211,220455974060076),(214,4990007617582904262690735348285575),(219,563017027993190445),(223,4464616519029595217992),(225,633902378470253129173491622080),(226,77078356151934826311049399),(227,1139547611097473239),(229,140202699579488),(234,572014334193311791),(236,4501275802401721557015),(238,30239925592079),(239,61026586763311),(240,38387453335714109019439118),(241,633902378396466153429483135184),(242,631425893670518148126872502461),(243,139650191777845),(245,116558701961237),(247,8855337945133168123957),(249,16040190086),(250,1148550411231813822),(254,468425493705203782),(256,123616502338691271628070930),(257,50512773408518054708769997407696289825),(259,12953534641),(260,38388006922695450907066412),(262,77380587593332083373277377),(263,76472860089295312356294729),(264,139646366048311),(267,72846488364282292471103628),(268,9187050574587093639233),(272,8892253987565024190600),(276,572025875844210733),(279,68010268698601747129802897),(280,257515709381282297887949234194),(281,12550823988),(282,12013690932),(285,37783101282028116576337973),(286,9408825884121792848022),(287,562985691240636445),(288,572013233607991349),(289,309517956776590751757267935253),(295,85768417288277),(296,9002857882567748780084),(298,2089303612808252278287980057387012),(299,4686036000755102965813),(300,3800421137436625084476),(305,9445881510652964102334),(306,454914145604149268),(308,9076811512392852299977),(309,631422266118165427859403776105),(311,126451958227017),(314,1134976931260276789),(315,37783101295547712356712501),(317,136352328237109),(320,33539064520726),(321,70125999545369695016329352),(324,436900845800923153),(325,314474552710721133830486777900),(326,633901773564567417596147302600),(327,5192923303346650373597761194352693),(329,9335097462319832735908),(330,9445881518899099820187),(337,68725651234845),(347,9372062999814012846200),(349,37478951172067865758367772),(350,106115557081245),(351,139101174472878),(352,9002853371271070253108),(353,9445746396616157946057),(354,9002997515050206601364),(355,1148557006959288372),(357,252558508504491642501588156455),(359,136352327196725),(360,9445872508950931685428),(361,139100905775156),(362,5111761502975459463507362663669764),(363,8486321985118030757917),(364,5111711971772292256281481385705525),(365,5172640919135090053105432797978806),(366,534854477731978015660810477628),(383,69827176570927),(388,563009333559468052),(390,139650863194285),(392,35738289045533),(393,628946084029577262529404018834),(394,9408979018055069393053),(399,633902378027459205013391810721),(400,2854842515468004562997050579441383273061908533),(401,631414407583770546413858341030),(406,2576175541247685173355517024067628),(408,1563306353150091494611259166384998490488216243548631506988),(409,172884213794311043373052668386732539232300),(411,563017027187785773),(413,100065692786822),(414,314470018574778765169786257412),(415,802216581217963559589350285382),(417,8892362086603686486152),(422,8043753310768690602117),(423,14905541237433698803765),(429,9371648620262064889941),(433,423386198628032519),(435,572025879065714767),(436,5172611204040121869979632093945954),(437,692765815920098309989952113812160472644123709499574157316),(438,2843637681736598054615053583806941683260014636),(440,20106541052833911133917054280361279492),(441,54168495252367660237337110322134188038),(442,314474552969038610054706028588),(444,574472188349523076264823423111),(447,1148550411634417799),(450,9298113876332685008950),(452,1135023664799686749),(457,16979255381),(460,14905532220887924064300),(463,47832715681845),(464,9298023774103567597623),(465,628937616604459443401521553437),(466,20605305822064466754958338996893720644),(467,633902378175055681099770028232),(468,8523620411),(469,139095066730549),(470,9408979005402094501921),(474,64382863906313925882445969),(477,3099219652964123844614),(478,4612194980716322824252),(480,224306412503116),(486,38386973864499873858363421),(487,9298240002967754408069),(488,277331515718223329419927584784),(489,7822239228153448603702),(490,309518863323345474196097916981),(492,4169419074803425943564),(494,2109625644956638041442301025427462),(495,1148550411634532545),(496,562985691240636448),(497,12215050373),(499,116561655931021),(501,138554371768461),(502,596758433860936300570598277189),(504,36573732668494825799581704),(506,8265105201110352314453),(509,802222928558244474498472001585),(511,968384434159108228),(512,4612122914324849549365),(513,77077913371533560258298049),(514,1148557009912316124),(516,7637744768020833730696),(517,9335174032859749687512),(519,126457260597391),(520,574473397533615127272243822645),(521,4612122903329397538845),(522,1153061708313092311),(527,7674498634683864121393),(531,563003284902903825),(534,4169450606597618802705),(536,292763115857379348),(537,572009384579162156),(538,631419546256495281921452195974),(539,633901773896676373164203671724),(540,9408979012007419896009),(543,74055008477141535223668893),(545,572024226576769071),(555,4868332964281059952614886513688712),(556,544758604907589913963547304068),(563,28110698524368806665691140),(566,4169450606599632183369),(569,74357940935342691024519315),(570,69827377766485),(572,309517956776590751757066608661),(577,9408879932815282159817),(579,34156213156219589218418733),(580,4169459613796336648237),(581,68010010372119423301869620),(582,7859159742300100657203),(583,990910679573102740),(585,9335137992516717682876),(587,68010268698602296885616785),(589,4686036001855420047430),(590,609138438975003871660595593416),(591,70126147029221700077625397),(593,38388006967746843095261249),(594,572019281391788079),(595,33854018585813373099032620),(599,76472970819350484180713527),(601,76473634920157584555679894),(603,999917878962077846),(605,77682560721752317327098006),(606,70126220870269782511911047),(615,1062976521022120100),(616,8412616103307057635356),(617,76775645023141755612676297),(618,9445854497302007029976),(619,53332153114692),(620,1139534415145738326),(625,2535578526833688850093398754164756),(626,152464613160789033019430487050509177233445),(627,9372026963314640625769),(628,125357748330601),(629,468430992873914404),(631,130307094978766),(632,1148548762098712766),(633,68725852823612),(634,1085494519158989007),(635,70125999554385140944257157),(640,25389656068923176257732614),(643,257522661147534495419484913668),(648,508960089374457885),(651,4685981958661636341798),(654,544997684231725141),(655,1080990367828877417),(656,37480131907821365579317276),(657,9445881507353623863456),(658,1085494519158972589),(661,77077101647232625978974365),(666,2576101255475267383199723627593772),(672,633902378027490730761478856880),(674,37783101264013718066749493),(683,572010485164662857),(686,9445881516150925041857),(689,4949442797771026957728874957824053),(691,563009333559205917),(700,633898146455017629239802724478),(701,139653010940109),(705,51682885427238),(708,76171219002310186616430697),(713,37783101295547712356753461),(714,37782769240634789804351524),(719,34155475169369098644045873),(725,436895898267099168),(729,3210026235790281318447),(730,631425893485992153446385975348),(733,1080990369707925609),(734,9150598488138068492316),(738,9445854497302006898889),(740,77078097897519442973646900),(741,1751935993403334700),(744,1062977070777794724),(746,7231929911395786563693),(747,30225543850852327656562692),(749,9408924972110761763009),(750,37936842579973),(751,572025878663061551),(752,442420),(757,468430990793498671),(758,9002984003701568995476),(759,7896071240446439505981),(760,270246217769164845),(761,5172633488774476053746941877870742),(762,4612068862333228113973),(764,1071984270166769830),(766,563007134804648013),(769,42540468498610616581878997418280230944),(771,486445391383535689),(776,1108018014988288175),(779,20605143555348208803257764455995637780),(781,77379554481080116186423441),(782,41875550220003728541452542517137948868),(784,8560302678328783478967),(785,8892371093252916764838),(787,1139528367697559616),(788,9445881522747994726607),(790,2535603286540910609444941814972422),(791,534855082268683806469490794558),(793,1085497267937902644),(807,4612154448320548741165),(808,309514329076704621197273767968),(809,168798665294347158687351230436843442315296),(810,37480722248663321169739820),(817,76472749417889753648931015),(819,314474553042879642188718202902),(821,549493036716580914),(833,110621398517234025747955790),(834,906210194384832747672766627910),(837,38388006967746843095203917),(838,8707894630471280337041),(845,33249297426088228964261943),(846,7969952819826344042629),(847,1148557009912299708),(848,9150598488138068787264),(849,2619698896935045136423),(852,1121520016971981000),(855,5192918373956085552022920720220375),(861,4685981958661636489263),(862,8449599695888791928980),(863,1067478462925283401),(864,25389729855899471700000789),(865,1022434226556010589),(866,1008875040370253877),(867,2576173048440578835925082298351638),(870,1013427027636887685),(881,631421964366411451708906930366),(883,1139537163924963430),(887,35738289020960),(888,9408911450314413629510),(889,633901773564567340619930181661),(896,15032918049),(898,544759510679549847462585925767),(900,16712114228),(903,16980549684),(905,16443547700),(906,16443416628),(907,123155771826209),(908,2028481146424860419954725532041237),(910,9445746393866841956512),(918,2576118579078961000193125115068422),(926,85767611654165),(932,74357940935341591244529842),(933,4686036000755103023157),(935,38387564205345130936868932),(936,70126146709437536547643445),(942,2535581002712844998079120905904132),(943,21103766332862303684425424588553699372),(944,37782510860104872468250647),(945,77380661434359820882386996),(947,1085490667377401889),(948,1153060608667254972),(949,626471412470813048267707555908),(950,1139543211977056444),(952,252559415309527806868046798854),(953,8523620417),(957,9445881522748867059900),(959,609136020532996767301737037958),(960,224308895670348),(962,37782510959200007860224032),(966,1153061708313116862),(967,76473450461726246140805320),(980,1139528365683712054),(983,12214345791),(985,2292152472783895260875244884631598),(987,9298167940976811319452),(991,213856219611140),(992,436895898602283028),(993,213858904293420),(994,218254266122244),(995,37783064352511172675223568),(996,222652312633348),(997,224851335888900),(998,77077913344507014826090704),(1000,55531041890309),(1001,3350793),(1003,3252501),(1004,563003285842657312),(1005,5172608729671532664697785133506613),(1007,14499703846868267417644),(1008,3252517),(1009,1139547611097399511),(1010,1349336658925447493042737410831333123315761204),(1011,77380661434351572800413889),(1012,3252519),(1014,3350823),(1015,216057927548972),(1016,213861052039244),(1017,217707194990636),(1018,604168542421333484611220045876),(1019,222105241501740),(1020,224854020571180),(1023,14610325736477352624144),(1024,77380587467212049937047700),(1025,37480242601799905253621788),(1026,51682885427219),(1027,37479061866046405432672284),(1028,3350845),(1029,113262516691087),(1030,30226466282644251840389124),(1031,3252549),(1032,20605326104474070259027782158896259125),(1033,508942495712141344),(1034,9335137998564702265396),(1035,3252551),(1036,3318087),(1038,222657145061452),(1039,14647120165776485146642),(1040,217709342736460),(1041,14757823148216879308818),(1042,218259904036963),(1043,224307217989731),(1044,572025876515356719),(1045,959370085729984564),(1046,1148554810285105371),(1047,38388006963242141405921340),(1048,20771459321537581091506372237920403521),(1049,9445881515601102069975),(1050,1819489987813892140),(1051,1040457422434017446),(1052,623994323909329221326392590469),(1053,126459139006569),(1054,9408924968811891384480),(1055,572025879065534511),(1056,47833118335029),(1057,309513120482948917892873568300),(1058,959377234770149510),(1059,70126220946838673564442760),(1060,1148550411634614491),(1061,1153060608063275196),(1063,1139543212379906212),(1064,8892371100950639321293),(1065,7896161332229927927872),(1067,9408852906269715611783),(1068,1134992872366907445),(1071,68723436593172),(1072,34088551882759),(1073,292763116058705949),(1074,47833118335026),(1075,8560329707622524969126),(1077,9408875425917187055816),(1078,9445881507353758081184),(1080,77380661420850671200747726),(1081,594280736703764819249778466881),(1083,468429891147636781),(1096,436900846740611104),(1109,680113367083835445),(1110,12885426228),(1111,1085497268072390708),(1112,1148557009174143191),(1113,2535578530461130504335923356467265),(1114,38388006931717495716503634),(1115,27203967239142594794635270),(1116,1130522268021588116),(1117,105565935550637),(1118,1139537163924217958),(1119,309515839680486734833272545286),(1138,119989282180510362326441990),(1140,4685909879624235933725),(1145,9408979020804116783156),(1146,74357424422003927749927046),(1148,69823350931504),(1149,69219305198682468769243342),(1150,9408979014206577369281),(1151,1139533865389334624),(1152,604171565252566992884712636468),(1162,534855081420070523736198406197),(1164,9408924968811555643564),(1168,4612140935321771057205),(1170,626470506219336878835113705648),(1172,83021651173429),(1173,12857067688863154645678550184019268242962650935806937514041373),(1174,37480869791098411579678748),(1175,631425591586592153365460287678),(1177,68725987041312),(1179,1044961022799544372),(1181,3837386691972967079983),(1182,1085493419445878836),(1186,35738154885152),(1187,35738154885149),(1188,463922444504809545),(1189,463924093772251215),(1190,37782769240641387679522869),(1191,69827377741886),(1192,69827377741879),(1193,4612122918173140287520),(1194,563009333223923780),(1195,140200686117036),(1196,69825297276990),(1197,3837386676579804168214),(1198,69827377766455),(1199,8892371075658247446664),(1200,8560320671284534231176),(1201,30225359338372845508116486),(1202,1071984270166614182),(1203,572024230469492798),(1204,1035953272043544681),(1205,77380661380305078737010878),(1206,77380144857964065217847501),(1207,66498963579883003948712076),(1208,67624126308374),(1209,69825297047574),(1210,2576173057811229875645282114568212),(1211,8449581680390233628820),(1212,69824827367479),(1213,2576173065972032587387836752429076),(1214,140202833862860),(1215,34088551882774),(1216,47832917008437),(1217,1148557009912430812),(1218,9445881522747256512685),(1219,936843840987472005),(1220,508942496181952557),(1221,69827377725500),(1222,9445872510600132173981),(1223,562985691710398481),(1224,508960090381475872),(1225,9408979020802506023069),(1226,1842028325774876678),(1227,75264524615082316311044151),(1228,495453140528439366),(1229,9187564039927376830671),(1230,8892375604549931081892),(1231,3837377684225433083974),(1232,1139535514053419196),(1233,201766424133708),(1234,252565459643446445787341537286),(1235,4381527874628597679117423983648821),(1236,563017030878896181),(1237,980482667253390441907690766409),(1238,8486074299786130366519),(1239,1148557009912398040),(1240,468430991934496847),(1241,3837377681477190885412),(1242,67707778957748157150920797),(1243,1499200),(1244,524342),(1245,4949452702198146668771154420998197),(1246,9335178530960543432861),(1247,8523368657784919367830),(1248,33853944789828779494457388),(1249,983104),(1250,4686036006805437251688),(1251,454892702778236933),(1252,382843356084346909),(1253,8486511197329034125408),(1254,9408979020803177193661),(1255,633902378470154041184052756637),(1256,69827377872958),(1257,9445881522748867313852),(1258,572024229194113079),(1259,572025878461554743),(1260,9445818463005617758384),(1261,8486529217774857560160),(1262,5192928282312324474437675840405664),(1263,30240126828564),(1264,1013427027905683604),(1265,9408961001457536655543),(1266,9445872508951536042172),(1267,139104663568468),(1268,3320765255823988736044),(1269,42540427933790804778689796074326376622),(1270,7969930299079227113607),(1271,1013428127953821748),(1272,619044377583625475740123840644),(1273,77380144799410672119767247),(1274,77379554359468629979152541),(1275,572019281996005438),(1276,633899657944392071698770075716),(1277,121510330744989),(1278,8560262140434176327816),(1279,1139534415010627648),(1280,9445872508949925167261),(1281,7969952819276588228755),(1282,125352446664809),(1283,131956697145449),(1284,9408884439713444389047),(1285,140200551833772),(1286,77380587593332633128894628),(1287,21103948884452559058303702770483937333),(1288,1139534415481462938),(1289,1153054011127627949),(1290,574473397201542205999301558324),(1291,1842040971433844782),(1292,117652106698805),(1293,567521729212481564),(1294,6571810230749138825169523169632326),(1295,631418941572179510276503748808),(1296,9445818460256972906672),(1297,4612122915423690072093),(1298,9224371956933029240979),(1299,633902378027459208862622097565),(1300,1139529467276009619),(1301,8412616123098266935360),(1302,292763116192899092),(1303,77380661380305078736986269),(1304,69827377856604),(1305,32989040254996),(1306,562980193548083220),(1307,4612194980716792520757),(1308,72846230222468997331918900),(1309,557140121105158536195325821085),(1310,20937795382504471522075606384950853676),(1311,7969952819276588228756),(1312,571992890495352870),(1313,887266306565939270),(1314,8855464044823222714428),(1315,508960090515644448),(1316,8560320698775009566884),(1317,69823350833184),(1318,5192928284428313638700532328046624),(1319,454914145604223049),(1320,2039862),(1321,414377898989232148),(1322,34088551882790),(1323,77380144857963515462033613),(1324,9445881522749001547998),(1325,8855464081656862548032),(1326,3837283095438514495493),(1327,623995533130310267332200071364),(1328,139100905914420),(1329,562985691240636436),(1330,32989040255012),(1331,178676679950412),(1332,5192928282312361408478013262774462),(1333,9335097462319832735945),(1334,1139538264443338925),(1335,5192928282312287594472423474921662),(1336,571992890495377446),(1337,76473634987712128386293907),(1338,468430989786751023),(1339,139100905914525),(1340,1031448024424554697),(1341,2039860),(1342,37783101295547712356818964),(1343,534854479835168085129460482101),(1344,75566866777478066511241399),(1345,76473634987712128990503090),(1346,131954818097257),(1347,604182749218571719067552497716),(1349,508960090381426720),(1350,436899746758975541),(1351,4169401060404647878709),(1352,9445818464106941382829),(1353,9445881510652964077758),(1354,30240126844950),(1355,8560329705974398378119),(1356,562985691710398496),(1357,77077913376038258994585776),(1358,140204578291884),(1359,562985691106377760),(1360,563017031214440493),(1361,62128917299217),(1362,77380144799411770893017245),(1363,609136020865056176677292982472),(1364,631422266376491898638158921885),(1365,563017031214735452),(1366,604184865318429912086008791125),(1367,9445818456958974992544),(1368,8412616117598292582454),(1369,68727664648261),(1370,633898146196763218805878522016),(1371,7896161326732369788982),(1372,1026930671908069381),(1373,1012666387638228292889693560853),(1374,30829932951165349268873222),(1375,4169432588350818664516),(1378,68726725247027),(1379,38387379737914290452594750),(1381,68725651431484),(1382,563000536661000252),(1383,9408947493954839863391),(1384,4169419070955336572998),(1385,508963937866719277),(1386,8523350079),(1390,463926292795432998),(1392,436895898602676297),(1393,436900846605959197),(1394,8560329682328992096343),(1395,572025879736918108),(1396,3394583758416736583686),(1398,103914653884478),(1399,8892402627247341117606),(1401,2069038538596317162344790932946983),(1404,72542928694215699107069984),(1406,122602056712224),(1408,563000534983155732),(1411,1040437078246555702),(1412,563009333223759901),(1413,69825297080375),(1415,4169459613798752862253),(1417,35737819324454),(1419,563017031214342189),(1420,544994935452770372),(1421,9408924972110761762992),(1423,563017029335392285),(1424,572025877857476637),(1425,5111761502976050173704969630416949),(1426,75566940564456010818404530),(1427,9445818464106941358256),(1431,572024230469492830),(1432,562996686692261908),(1433,53332421566486),(1434,77077544414117043620905126),(1435,8523409190731657134287),(1438,972895730301067411),(1440,1148541614467752086),(1441,38387490413869084560539692),(1442,468430991934283783),(1443,131956831363177),(1444,69827377684535),(1447,9335137992517187469517),(1449,4612154448319676522569),(1450,563017031214735420),(1451,9076870067981147463751),(1452,4612194982366663966756),(1453,463922444504735766),(1454,126451958292585),(1456,8855473099851636269140),(1458,51682885550135),(1461,9408852906269715513494),(1462,563009332753956893),(1464,9408852906269715611798),(1465,38387859393793699971702821),(1467,9003056068993060839629),(1468,69827377684545),(1470,72846304040972138493051015),(1471,6494006103054195196039),(1473,1139534415213011092),(1474,4686036001857030864941),(1475,9445881516150320717996),(1477,9297978754048064987190),(1478,77380661402831873436532908),(1479,77380661402821421431185430),(1480,30226466255621554296102916),(1481,633901773896676373164203933900),(1482,1031444175731146949),(1485,69823350931488),(1490,127008962683013),(1492,62126769496081),(1493,8855464076159304409142),(1494,9371972920119112179817),(1495,1080989268317249641),(1497,8412670170691841892436),(1498,105561640116311),(1501,9408924968811891458255),(1502,62128917282833),(1503,68723839262749),(1506,463922444504735795),(1507,27203930345656096844718084),(1508,37783101295547713162223652),(1509,3136320334185749331972),(1510,4169432588350818648072),(1511,382843355748802580),(1513,69825498669118),(1514,1837530776884428881),(1515,4169459613798752854093),(1520,47832917008403),(1521,53332421550148),(1522,572010485097168925),(1523,572010485097603104),(1525,53332421550112),(1527,1148540514956067020),(1529,8855337961076086874140),(1530,69826371133495),(1532,9408812373322977894601),(1533,222852783929048800919285923860),(1534,572019281996062790),(1536,69822679752751),(1537,77077913344508114606137545),(1538,508960090381459488),(1539,8523595835),(1542,4612231016111485501508),(1543,572025879736918076),(1545,68725651234869),(1546,9408965508355497582782),(1547,69827176046639),(1548,69825296998447),(1551,4575283472122811891761),(1552,2271852729299684337516471925555249),(1553,1040453574143418569),(1554,563012080190595089),(1555,9076798001594171465878),(1556,1148557009375387855),(1557,34156139369259239580778575),(1558,68725651152941),(1559,468429892288651341),(1560,68725651284027),(1561,3837386691972967055367),(1562,468430992873758767),(1563,544994935452770340),(1565,3837386691975651647561),(1567,4612194981816908029997),(1568,486445941273698372),(1569,468429892825489444),(1571,69825297129531),(1572,1157494381789184064),(1576,544992186538844167),(1577,9003002018100078477460),(1580,563007134804353069),(1581,572025876515348512),(1583,4612172464368527114300),(1586,68723839295520),(1588,1040449725718405270),(1591,68725181653069),(1593,4362461201),(1594,69826370822199),(1595,5111771402567281864138860839272596),(1596,9408979023553701355727),(1598,9408979022454189686972),(1600,33853944789827131569438764),(1601,250081419315593285390900969476),(1602,9445818460806795624557),(1603,9408942992007232037030),(1604,9445872500154771898583),(1607,314465183056012789434441646124),(1609,76473561164703735578198173),(1610,9408947495606255362220),(1611,9408924972109419585729),(1613,1148536116775346377),(1614,604183655912936430039030988932),(1615,1148550411634614487),(1616,9408979022453518598337),(1618,4949442797771027061301771655233544),(1620,563017029805154333),(1621,1824027674583752780),(1622,1121517267924459668),(1623,9408961006405808742613),(1624,4612194982366664065072),(1625,9076811516241478590662),(1626,631424986976031819071848169606),(1628,563003286043754525),(1629,77380144830941916288123055),(1630,9076798001593969721415),(1631,9445602264933594439713),(1633,37783101295547713162223684),(1634,981902929958609095),(1635,3984965149814424215629),(1636,968391031362986036),(1637,68726725288027),(1638,563012080190726176),(1639,562985691106353184),(1641,9408979020804116422708),(1642,972894630654926900),(1643,633902378359595187678180262094),(1644,633902378470248625024578281678),(1646,572025879736934462),(1647,8191327264457543311495),(1648,66498779337646440899985460),(1649,77078319244940828349309135),(1651,1148557009375371469),(1652,69826371133505),(1653,9408961008055680303320),(1655,292764215503224854),(1656,3837386693622905561120),(1657,4612154448320548937801),(1658,1067478469435760772),(1659,3837386693624919089225),(1660,3837386691974577856580),(1662,255033179546553311831286497284),(1663,100065692663941),(1664,68726255427661),(1667,436900846203641888),(1668,463906499438460975),(1669,1153060607525888052),(1670,1148557009375502524),(1671,896273505820680260),(1672,2555860939762476901350322098241609),(1673,9408924974859943542960),(1674,53331683303456),(1677,88255422209552704338296836),(1678,1076486768202145926),(1680,123709890928846),(1681,73752777004220180550238404),(1682,1010196855121254340687550840876),(1683,119859250946199),(1684,508960090515800137),(1685,436900846606229533),(1689,572025879736934494),(1692,76473782561672966145056988),(1694,9445872513900143747292),(1697,9445818459157327061168),(1698,37783101295547711215902773),(1700,1581110),(1702,508963389319012425),(1703,572019281996030014),(1704,572019281996030017),(1705,53332153114679),(1706,314470018759291247951140470828),(1708,309514329740787404001386004512),(1709,572019281593180192),(1710,572019281593180189),(1711,53332488675408),(1712,1085494519158644788),(1714,53332153073729),(1715,631423173033954123608812273836),(1716,9335178533710127669300),(1719,77380661434346623454306356),(1723,27203708975706817056514052),(1724,1031445275377049801),(1726,574464934056645516158470684704),(1727,3837377684775725768740),(1729,584371778990724007074964283556),(1730,7084410015748688412725),(1732,4686017992406457950253),(1733,563000535318634528),(1734,702644564997996597),(1736,802215372107708032169250717765),(1737,131404458352765),(1738,77078356160945324436471965),(1741,9003002018649834406021),(1742,9187469459386929922181),(1745,69825498677277),(1746,53332488675357),(1747,77380144799411771899830473),(1748,8117540287063193264261),(1749,77077913344508114605703313),(1750,35737819324438),(1752,9408884439714182586569),(1753,9445881521099398504670),(1755,8781695141208057897161),(1756,8117540287063797563444),(1759,382841706145816605),(1760,1135044001805115445),(1761,1139532216055480524),(1762,1148557008704381135),(1763,495452590638293065),(1764,8449581680390569533588),(1765,9335178530960543547549),(1767,139103053717710),(1769,8707908163812835532964),(1771,9076770979996205965462),(1773,9408961008055680172233),(1774,40546078795684046724134849727345754165),(1775,9002984002601856114836),(1776,562985691106394148),(1777,563003284097785909),(1778,69825498677313),(1781,85771907293237),(1782,563017030140936269),(1783,9076798002144061571207),(1785,53330676473904),(1787,4686036006804967137335),(1788,77380440041904638860648649),(1789,9187577559523157352663),(1790,9335137996365948010660),(1794,16118654228998587932967902911433711620),(1795,1139528917520589001),(1797,1130525566757953671),(1799,8486403099393105141824),(1802,40878264097677729542994321149417562132),(1804,46733271146501),(1805,427877702889340951),(1806,8449581680389965119635),(1808,571992890830938160),(1809,9408852908469007302810),(1811,77380587633863379769737373),(1812,69822679785510),(1813,77380144830940816575168676),(1814,571992890495352854),(1815,571992890495377430),(1816,4169459613796873543697),(1817,1135039063399170237),(1818,9076798003793396162695),(1819,121502545084448),(1824,77380661380308926490812592),(1828,1062977070776754213),(1830,436884902144081949),(1831,77380661380308926557970608),(1834,53330676531260),(1835,9076798003793396162710),(1837,72846340934460285912645768),(1838,75566055071188231870718099),(1840,7932955736241568268438),(1841,1148557009375502556),(1842,463918595274448951),(1843,88517196308560),(1845,69823350874141),(1849,8301958157414907936913),(1850,2089249138005804045390101610545156),(1852,67625804152854),(1855,9408924972660920205478),(1857,8560262142083443753095),(1858,127008962560183),(1859,37783433377475084505653318),(1860,9335137998564367016093),(1861,1842018980395655174),(1862,563003285440069692),(1863,71636529450430094686429326),(1864,123709689569481),(1866,423386197889835030),(1867,77380661434359821083853020),(1869,53332488675393),(1870,53332622778385),(1871,563000534513369133),(1872,131957436235919),(1875,8486529200182671515712),(1876,3837386693624247951396),(1877,9335151512112028197038),(1878,70126147029208501911461908),(1880,122601385639958),(1881,1148557009375518910),(1882,626473226744648405331644784657),(1883,5071206587893929989214439466221718),(1885,5192928265382676990855906528378902),(1886,604184865318429938479321612437),(1887,4686036006804967399511),(1891,5172638443557316751253578446143660),(1894,623995533130310267332200112324),(1895,9445872501254350430382),(1897,1153060607592603709),(1898,131957302001805),(1899,508960089911697440),(1901,309513120224685469469543284740),(1903,14905478154053499658272),(1906,10469515297),(1911,9335137996365679403184),(1912,1139543210634780829),(1913,9002984002601855524957),(1915,1837521980522930254),(1917,9408979023553500029150),(1920,631423777164660360175984369734),(1922,33539064520742),(1923,4058752127208774099017),(1924,68725181423645),(1926,9408979018054733668509),(1927,54432000286740),(1928,463918595878494230),(1929,4169432590551519699012),(1930,508962288800735305),(1931,604181237950603220591673122964),(1937,77078356133924276428005582),(1941,8523538487),(1943,26296165952668867930267652),(1944,2535581007851702181247616450461702),(1945,77380144799411770892746909),(1946,508963937866604583),(1947,1139534415213011140),(1948,572024230469156911),(1951,1040455223679312073),(1953,572017630178107414),(1955,38386900045993434027507756),(1956,123709689569425),(1957,1022438075987951764),(1959,9076811514592278274183),(1960,119311306784854),(1961,3763342978061292322820),(1962,8486529194685113376822),(1964,9371981927318366920809),(1965,69825498456124),(1966,3099179116718851145732),(1968,136903760986196),(1969,1108016365720871095),(1970,27203967239144242988359686),(1971,161079661477892),(1972,562996686356914205),(1973,4169459613798484222000),(1974,77380587593335931865243849),(1975,139103053660317),(1978,77380144655278989489971345),(1980,1581108),(1981,1148524020670062645),(1982,572013781216305199),(1983,999917878961954963),(1984,27203930345656096844718101),(1986,29017651170518961356374044),(1988,9445800424966601416864),(1990,4686022496006420889679),(1994,454899300049502253),(1995,9076843046387410722951),(1999,9445881502405955821775),(2000,10469777441),(2002,572019281593229374),(2003,563003286044188737),(2005,9076870068535266394151),(2006,130857387729079),(2007,963883583378350217),(2008,90719708962869),(2009,1148550411634647206),(2011,571990141984759834),(2013,37783101318059662709833774),(2014,28715419661567709145317420),(2015,4169428079254102941764),(2017,105558955188277),(2018,9408979019154983493822),(2019,69823350833181),(2021,572008833883758630),(2022,1139534415213011077),(2023,508960090515644481),(2026,468429893160902701),(2027,562985691710398512),(2028,1842007985816510510),(2029,9408884439714182652111),(2030,2109620692288642715478819879559172),(2031,68726725238869),(2032,38085258954455229361668140),(2035,69827377856572),(2036,572017632124346423),(2037,116004651442196),(2039,9445872489157440684189),(2040,4058752127208505663561),(2042,309519165997409635185704714246),(2043,34156176249234388490338350),(2044,69823436044574058253271172),(2045,454910297112125460),(2047,572024229798355023),(2048,122408203811973330150506500),(2049,68725584339012),(2050,563005484866117705),(2051,572013783632502857),(2053,31435797993689342836023328),(2054,69826370871355),(2058,68726724976693),(2059,563000534983155748),(2062,37783396483986388941447241),(2064,563012080190865453),(2066,508967238012370989),(2069,117108525670534),(2071,3763397025106856566790),(2072,307043285734533586578026397724),(2073,4612235519711716900941),(2074,468426593351049284),(2075,20771662167918654193777185493940027436),(2076,1819524072808636460),(2077,4685981958661636407358),(2080,314474552489441285133971152949),(2081,53332152950839),(2082,1010195645863397841829796364356),(2083,4685941425712012869679),(2084,468430992672546863),(2085,240187571441019951737509085201),(2087,436895897461628957),(2088,631425893486005651049986580533),(2090,1787975784867209222),(2092,9335137994714801250492),(2093,1148557008301646014),(2094,9335137994716412084388),(2096,126457259958377),(2097,68725584339004),(2098,70126220951342823417462991),(2099,563017030409134125),(2100,1319623416538112078),(2101,626471413061253009550160543838),(2102,68726725025851),(2104,572024230267854903),(2107,454899300049461268),(2108,9445818460806795747517),(2110,3837386693624248025165),(2111,16980295892),(2112,9408924972109151125670),(2113,508966138500735047),(2114,1783486479226732583),(2117,436891499951816733),(2118,572025875709927444),(2120,631423777755140872551546732710),(2121,9408695262138332397718),(2122,13429788191944442880044),(2126,1148538315999994006),(2127,4685981958111478079561),(2128,563000536124137532),(2129,279803768650386846661162041373),(2132,14610384306913283522592),(2133,1819489987679600669),(2134,436901396831920160),(2136,76473819441645366543835308),(2138,31435871731116695655735312),(2139,9335097462319832662180),(2140,9445881521099398504638),(2143,1819487788119474205),(2144,9408979015306290380975),(2147,418870503634346005),(2148,5132063721736688662495436910100668),(2149,572019281996005441),(2154,391858251249393671),(2155,563009333223759925),(2158,633902378470275654319527960798),(2161,9664208929),(2162,4685981960860726730799),(2163,16174760113),(2164,1026935627428962436),(2166,110621398472192531379150926),(2169,1135037413527888044),(2172,1010190507928664476906487955534),(2174,4169432591651031146543),(2175,77379554463061319026475165),(2176,123709890871453),(2177,572025879400980509),(2179,279805884713302022934367354884),(2181,508966138500735024),(2186,1071983720075411639),(2187,77380144830927622167339181),(2188,1085493418036633764),(2189,139103322218702),(2191,563009331411722260),(2199,31435871780652443064893447),(2200,941349636483694696),(2201,37782363340203724858834988),(2203,9298194951023394496617),(2207,85770296336469),(2211,563003284903239712),(2213,572019281995980887),(2214,15053052120388346691657),(2215,88255274473445787856699396),(2216,2400521),(2217,307038147283241843596432998420),(2220,1085491219885859022),(2222,37479061866046405432614940),(2224,1085494517682479270),(2227,69826371108911),(2228,3099219652963989602310),(2230,9003056068993060732965),(2231,2039872),(2235,53332622876701),(2237,9408979020804318355649),(2238,9445872510600199495868),(2239,9408979020804653899959),(2240,77380144830941916288377008),(2241,279801652587471656091822325789),(2245,1148557008704118973),(2249,8781695141206782714022),(2251,17281992426353354334483322461829537862),(2252,270246217769000979),(2258,9408979020801432281245),(2260,572010483352510493),(2261,314473646016437503046470606892),(2263,76473745654667421163258044),(2264,572025878662881333),(2265,2292179711696996144672912345350188),(2268,9445872513899338244253),(2272,140202699579596),(2273,77380144799410672321093833),(2276,9335083938325132976273),(2279,77380587606848379209236637),(2280,77380144830928721678827695),(2281,32946770778245046251143196),(2282,1130507972356915350),(2283,4169459613796068098093),(2284,85768417058849),(2286,2292169807269803029477904127311918),(2289,534854477731978009061391564837),(2291,83017289097269),(2292,4058752127207096115207),(2293,50583239294995),(2295,1035942826683719814),(2297,563000536660934676),(2298,53332488618063),(2299,563012081533165641),(2300,609133602644441523650286469254),(2305,1148557009912258761),(2311,563012082606710829),(2315,1143983031338934325),(2316,4169401060405856100425),(2322,1139528367697264668),(2323,562985691240636452),(2325,76774168810674118380470304),(2328,105007051874326),(2330,75264524615086170844102863),(2333,1139547611097391305),(2334,29140346839060),(2337,563003285440143392),(2338,77380144830927622167199917),(2339,136904230830134),(2341,4169450606049742200905),(2344,77078208559972786263220425),(2345,8523368657785120546951),(2346,563012082741321796),(2350,981901830581199045),(2351,131400163139639),(2354,9408965510005369061569),(2355,69827377872951),(2357,8892375605649576943782),(2359,807209142769176605302465347656),(2360,9408979014206107541697),(2361,9003051565391755231366),(2364,53330676514871),(2365,807168341448901064183173947460),(2366,9408924967162288283820),(2368,8449599694788474675347),(2372,123710025162956),(2375,8449599695888791535749),(2376,1121518367771648213),(2377,53331616145440),(2378,77078356160951921304895701),(2380,53332153114644),(2382,4169459612147606102033),(2385,309521583996816493258520043549),(2387,213859374194732),(2388,8560329705973458854023),(2389,127008962437191),(2392,71335183677961896652873934),(2394,1121517267924459716),(2396,77078245480485829981446334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2716672 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c25b88b71a1d 0x3c14140817901aa 0x4a4c44381ff0576 0x15244098df324f2) (w 0x16442868a4709c2 0x1f6c39584dd0852 0x2fc440851f000a 0x21cc44487010a3e)) (q (w 0x2662002c87d0a3e 0xf5c32a89e907ee 0x1e4433986b3204a 0x152416f82e105ce) (w 0x1443f41ff89c2 0x347425a400590f6 0x1e2c3c686f71c16 0x1444143f78e42))) (q (q (w 0x2ac45f183a4800b 0x224c7b78e631196 0xe963a686a7119a 0x12de154850b12a5) (w 0x19563ca86311499 0x18ce32083270c65 0x30a41d2899310e9 0x264c44b43a58796)) (q (w 0x21ac1e483a51186 0xe9605f88811852 0x1a9c32a86531109 0xe9443e81450e9a) (w 0x1cac26e8005209e 0x194e3b183c8874b 0x1e543908c2910d6 0x141d288810cab)))) (q (q (q (w 0xe9605f872b09ba 0xe9438084b71119 0x3f7c31988848def 0x221c41890052006) (w 0xfcc921850b0d4e 0x21f428585910b16 0x1f6e00b8d768c67 0x1bdc44687010c65)) (q (w 0xf42002c005074a 0x88c56287f5072a 0xc6c0fc81d104b6 0xfcc69287f905ce) (w 0x162c9218d8b0b22 0x120fcc50b1862 0x33dc4f44005a0c2 0x1f6417085d71ab2))) (q (q (w 0xaa454c8ccf228e 0x489c00b82251a12 0x21fa173c60d14c6 0x10648fa4005800a) (w 0x16002887a874b 0x175c1e8d00119f9 0x333c18c82e1106a 0x66a2ebd2270552)) (q (w 0x66e58982e902f2 0x25f2002c0051105 0x1cfc3cb8d952372 0x1bde390888d0c67) (w 0x1bdc44686bf0629 0xa9c43a46f7800a 0xb7c3eccee50632 0x1437b888d20b6))))) (q (q (q (q (w 0x140388881110e 0x1b74824836a8def 0x217c88f82490c96 0x3b6a3fac2a920c6) (w 0x3c043ad846d06ca 0xdaa325cb170c96 0x3fd2418c2a905c6 0x17ac1b686dd06ca)) (q (w 0x192c41881a52092 0xaa483187f5016a 0xcc20d2d1f70e42 0xdac83685f50d62) (w 0x6947eb898903f6 0x222443c91f70042 0x69615490631c32 0x6942d8832f1489))) (q (q (w 0x40740cd41a58552 0x69453180b51112 0x7ec7eb41a58552 0x47dc0dd87f506d6) (w 0x217c88f8a7d049a 0x418c784873d1146 0x15c40d243318552 0x22041548e190662)) (q (w 0x1403886f7110e 0x1d4c78741a58a3e 0x21ea198cd4d08da 0x1d920d2c87d034a) (w 0x7dc43484371d1e 0x38c4530892b0272 0x101c43c8319062e 0xb7c3398ea103e2)))) (q (q (q (w 0x22c4387813707de 0x1e5c39f8f2320b6 0x15f43b7888d1436 0x222428f87210ae2) (w 0x21e449586be86d7 0xfbc33981f10eca 0x416c458870f026e 0x286c3cb873f1e46)) (q (w 0x15c42be876f111a 0x147c1b582970e42 0x140388881110e 0x43c01e436b834a) (w 0x20cc2378e230b32 0x1ac03b83c8821f 0x1de7a4803d0112 0x1dc1e3810f154d))) (q (q (w 0x21a409c81f700b2 0xba45d48319062e 0x43e06188890e42 0x2240348075035d) (w 0x20cc5538599007a 0x1c8402c8077078e 0xe1c72e91f880ef 0xf1c1e2874508de)) (q (w 0x12ec2d043c78e42 0x112c00680a50156 0xf241c3806d1ce6 0x8ac0ec825c80db) (w 0x1b41f791330e6e 0x7dc53a8077078e 0xc6418b88690272 0x147c1748ba92042)))))) (q (q (q (q (q (w 0x221c44487210ae2 0x47ca036c4fb10f2 0x1de057810f09f6 0x30c42cf86d51a99) (w 0xba403683170eb2 0x21e444491f7110e 0x5ac03b82c120c6 0x221409b88790e26)) (q (w 0x1b64448887203a 0x1b546848c330165 0x2c7c03bc0b90db2 0x1b443a85191662) (w 0x2224443813710f2 0x3f7c1b6406d8a3e 0xcc40168f308157 0x3532016c0af0186))) (q (q (w 0x400c23e881d0db6 0x175468483270fee 0x1d4c01682510446 0xabc14e88750156) (w 0x21e40368297055a 0x5ac38991f7026e 0x2224443901d110a 0xdac0d280050a3e)) (q (w 0x3fc00280711102 0xb643f887d034a 0x118c4d48d4d1f75 0x96417186d70db6) (w 0x3c1a036c3610bd6 0x1b6c7eb89a90d56 0x1b612c806d0dae 0x197c16f83150fb1)))) (q (q (q (w 0x2ce48c888d20b6 0x273c05cc65d0791 0x21d463c83150187 0x2cc43c8dbf111a) (w 0x1c84002802d0f3e 0x2cc83f888c8167 0x197c88d87688167 0x2842087c79f1852)) (q (w 0x1a441e481af0522 0x22c4614876d021e 0x90c5e7410fa0b6 0x1d644d4888509d6) (w 0x1bc3988a1307da 0xf1422486610a6e 0x21d40fa896b0f16 0x15c4154879f0126))) (q (q (w 0x221c48c8f090e42 0x69600280b3005a 0x6cc82a898f0ffd 0x25ac16f831710c2) (w 0x34242eb81391e66 0x299405a888710ea 0x69443c82251466 0xb43cf86a71c32)) (q (w 0x3c2400285710552 0x220443e826f0166 0xa32059c00500e2 0x1e7c2da8c292236) (w 0x2cc0168005111a 0x198403781cc834b 0x1e2c0b187450792 0x15c43cf81f5171a))))) (q (q (q (q (w 0xa5418541cd8e42 0x149c20a8e230d22 0x1c842b8879f08de 0xf2421e8e4e83b3) (w 0x1e7c318816b1c56 0x96605985e08487 0x1154338868f0d9d 0x3ccc43482430792)) (q (w 0x4e40a081f703b2 0x251c18c831710ea 0x15c43cf8b8d05be 0x1f2137c2530e42) (w 0x9bc39081a905d2 0x438c18d407d8e9a 0x47a14ac1f7043e 0x165467c87530fb6))) (q (q (w 0x340480285a90c0e 0x90a08fc885065e 0xba414a81cd03b2 0x21d408f81cd84a6) (w 0x1f414b82ad055e 0x2cc002802d110e 0x20f2016c1a504b2 0xf2421e868f01f6)) (q (w 0x4184016887c80fb 0x1600280711102 0x21fa016d11b1d2d 0x2ef2002c87b000a) (w 0x5e44ad40b38a16 0x26aa07dc36501ba 0x28cc05a90551fea 0x141a08fc22520c6)))) (q (q (q (w 0xa843fb8ae102ee 0x3a2c4b187c91a4a 0x3a7c57480b5017a 0x247c285894d074a) (w 0x352400241a5844a 0x220c091888883b3 0x147c43e830f1ef2 0x48e00281d9110e)) (q (w 0x220c07d85450349 0x7644438f7910fa 0x48e002851f0246 0xf244428ef1051d) (w 0xc3c4468c29032e 0x22320cbc60d0f42 0x221c43581970caa 0x34920cbc87d1a92))) (q (q (w 0x150474583c90796 0xe9407d863115d2 0x89474f86a7110a 0x221c306894d0a16) (w 0x35243d0886b043a 0x48c39584dd032e 0x21f40028f79000a 0x39444641239106)) (q (w 0xc943a38206832f 0x44cc24241a58f16 0x1f1482a85dd0662 0x295406b81770fe6) (w 0xa840d282df12fe 0x3ec08f82970566 0x54444491f7110e 0x3de47b487a310ea))))))) (q (q (q (q (q (q (w 0x15c43908d49032e 0x21f400281230a3e 0x43e4e6810e823f 0x3540ba804300f9) (w 0x27d416f897f14aa 0x3da443a8151154a 0x1e8c3908887111a 0x15c493e81a9043a)) (q (w 0x49f413581d9021e 0x14091811f0ae2 0x10c7bc80048087 0x10e3398c14800b) (w 0x2f34009801113bd 0x217c3f940118bba 0x35c0bb87c51eba 0x255c4bf8a550362))) (q (q (w 0x1d4c8d9407d85be 0x21fa087c4ff0a1e 0x418405f4005800a 0x1643f80051102) (w 0x47e1128e9f09c5 0xc72091c41d1a29 0xbb417187b30b3e 0x3b5c091881d1dbe)) (q (w 0x1c0444481a597d6 0x2e1a0d4c88310f6 0xf243b485750cbe 0x46943ca8c291ede) (w 0x12dc43c888d1326 0x21ec827870110ea 0xb3a0ecc1a91106 0x7660ec82078e56)))) (q (q (q (w 0x9a427d873d1fd5 0x1c8479184390a72 0x20e41a4849e84b3 0x2214006863700c2) (w 0x22342c98cdf1efe 0x131c2b8888910f2 0x2d40cd426b84b2 0x22342c982a914c6)) (q (w 0x9ac12c88871112 0x966614911a8337 0x1884784910110e9 0x96431e8879111a) (w 0x9ae2b8879f1b4e 0x229a147c13907c1 0xa566df828f145e 0x369c2d1825904d6))) (q (q (w 0x15c40cd844f0f3e 0x284c48c419b898e 0x1e7c22788791076 0x369c2d18259052a) (w 0x66c5a3844f0f3e 0x140ec84c70ae2 0x6920cdc87f10f6 0xf4438c41a5828a)) (q (w 0x395417080b5106a 0x24340d2891283b3 0x1d4409741a5817e 0x24d212cc91f1226) (w 0x182448e86e70ea2 0x69430085bb04b2 0x96605f8880834b 0x1d4444691a51a19))))) (q (q (q (q (w 0x9ae487889b118e 0x4bc448850b0f09 0x29940d981d8852b 0xc7414a826b1466) (w 0x7660a2904f1c32 0x4bc4468d0d121d 0x762135c2970552 0x766302826b0c7a)) (q (w 0x24d44908751124d 0x96444181d90dce 0x66c00281a50c7a 0x7660388880834b) (w 0x357a0d2c19b034a 0x252c00c8b9118de 0xe340df84d72532 0x1814446850b08ba))) (q (q (w 0x189c46d88dd0c12 0x69447086a110a6 0x66e0cd80050e56 0x21fa0d2c6650d19) (w 0x1ebc18c419b8336 0x7b48e08c1484d7 0x47240d281af03d2 0x1cfc31b816b0342)) (q (w 0x66c2f041a580c6 0x15d46b78a8283d3 0x23cc3b185af0792 0x1c843878c290f2a) (w 0x179435585be83db 0x1f2c1b785a90672 0x69406b80dd110a 0x21d440b827d0502)))) (q (q (q (w 0x460c1e0882113d2 0x6d40fd8ed7052e 0x2fac091886903ee 0xe346f9814504d6) (w 0x1cfc75a8253017e 0x7a40cd80050e1e 0x6964438883111a 0x203c4f48d912005)) (q (w 0x33342c890a907e6 0x30c44098ed70b16 0x9ae1c687010a16 0x303400d90fd1fb9) (w 0x190c3ad88870b52 0x142c618826b1792 0x66c00281a51106 0x7b444441a583d2))) (q (q (w 0x22cc2c541e9911a 0x221c380850b2486 0x140d2888303d2 0xcd478941a58336) (w 0x66c0d280fe83d3 0x4dc16d41a584b2 0x149c51d426b800a 0x18c24b814f076e)) (q (w 0x21a2167c4c708a2 0xb8631b82cf1752 0x2c7c15780771661 0x1cc402140778a32) (w 0x40848338b0f05be 0x190c2d4906d0156 0x21d417088851a02 0x15c42f0888700ee)))))) (q (q (q (q (q (w 0x2efc44f4043911a 0x9ac021800480ef 0x10e0cd81a50d4e 0x173c19386fd1201) (w 0x2ae32087130ba2 0x10e021819b01fd 0x66c00281ed04d5 0xabc0e6887484d7)) (q (w 0x2234509826f052e 0x2e3c65441cd8f3e 0xda488080d510ea 0x7344428ce30b52) (w 0x113c31e888d0e42 0x15c43cf8da709f6 0x9ac2f08889110e 0x73643d80050336))) (q (q (w 0x9be2b8879f144d 0x10e0d280430399 0x1cac2de85ef16d9 0x2fc0218880834b) (w 0x10a0e6cb5d0087 0x1c040fc42e1968e 0x1c4c09b830b90f2 0x221c41d860502d6)) (q (w 0x22340e680431106 0x66c00282e103da 0x9420e6c19b01fe 0x41e47a7909d0676) (w 0x44645c6848b0a8e 0x1c840b587131426 0x369c137844f098e 0x4dc41d85710f3e)))) (q (q (q (w 0x10c300819b168e 0x7360e6826b000a 0x334c0f6c605121d 0x220a135c393117a) (w 0x16c40b587130616 0x641b8430b8d4e 0x660df84d72532 0x3d5400c81ed1221)) (q (w 0xe3418581bf93b6 0x223409b80fd0d4e 0x10c0cd800504d6 0x7b2135c2e1039a) (w 0x7b61c988bd11e6 0x1c5c44181f910f1 0x1a9c2d8816b0e26 0x5244a941f9911a))) (q (q (w 0x276c0df8389055e 0x2234353838d03f2 0xb8413581ed026e 0x734021819b000a) (w 0x4dc00c88c0837f 0x22520f6c38d01fa 0x182428581ed1b4a 0x189c46d88dd11ce)) (q (w 0x66c00281bf11c2 0x73404d81cd0086 0x23f2021c87f000a 0x4fc4698ae30a92) (w 0x66e44988c91e12 0x2ce44680b310d1 0x20cc71341bf80c6 0x7363cc873f24e2))))) (q (q (q (q (w 0x1d1454e80790791 0x1ac4ab8c1500f3 0x2240458ea100d2 0x5342c88549082e) (w 0x2cc285858b0436 0x30520f6c889111a 0x22c750806b17de 0x15dc60a41f98112)) (q (w 0x255c0448ea103f2 0x22c034806b00f2 0x86c54684170112 0x223428580798166) (w 0x22240e681ed0272 0x7340df804310f2 0x220c00280431112 0x20cc3bd83c88113))) (q (q (w 0x22e3cc92710e16 0x1b6c0b08c331ecd 0x121423f91eb0bba 0xa5c0dc808b0712) (w 0x66c1128a3313be 0x16c402188890c12 0x66e44380890e7a 0x3c2414b808b1245)) (q (w 0x66c464889d1466 0x22602180890e7a 0x208452c881724dd 0x2a8c0918beb0a92) (w 0x18c204408b8286 0xc140348fef0792 0x53419289570602 0x66e16687990436)))) (q (q (q (w 0x21a42d481e90115 0x1e64419819b110a 0x1c8424c838d1112 0x53403c408b8b76) (w 0x2234059850b00c6 0x91418440799112 0x221413b86431792 0x22c03c40b3911a)) (q (w 0xf7203cc883110e 0x221428685a91866 0x16ec045c22510ea 0x21e403c8883110e) (w 0x96400280430112 0x3c2443a4079968e 0x21b40a88089911a 0x1e8c038888105b6))) (q (q (w 0x1e6021800500f2 0x1e603c82710085 0x3de2055c2970155 0x1e643f804300f2) (w 0x208414f91990f89 0x15d464a419b93d2 0x7366a48042837f 0x284c16f91e70479)) (q (w 0x15d43a2927d0f16 0x8747208d430792 0x7a639087a10c7a 0x3dbc1e4810d037d) (w 0x1702086c7211de2 0x2a341228417190a 0x223428583d5023e 0x221404585a9021a)))))))) (q (q (q (q (q (q (q (w 0x220c44381e91076 0x3904353838d039a 0x1e84002863d043a 0x220a045c04300f2) (w 0x22c4408d491aa6 0xc7c436408b8086 0x1e84002808b03b2 0x3de443f804300f2)) (q (w 0x106c1b940058086 0x206c3e78f3500ae 0x35c3e587bf1ea6 0xba45d4803112fe) (w 0x7ca018c7d11626 0x11c2fb85fb0706 0x218437787708087 0xba46f9927903a2))) (q (q (w 0x214a023cb13028a 0x1e646b88e30c2a 0x282c6b386ff0645 0x61c2d6870b14da) (w 0x22e0c1861f10ce 0x6c4029886112c5 0x17441f382d90236 0x2bc05a81571646)) (q (w 0xa3c53192270552 0x21d43199101111a 0x1c7c43c82251b7e 0x1430f85b10352) (w 0x142d6861f1fb6 0x21e4018888480a7 0x2ebc03885d910fa 0x317c23c8acc8063)))) (q (q (q (w 0x14c0188888821b 0xc643d81a9000a 0xc601881d90351 0x12e40068599130d) (w 0x1bac37f82391ace 0x15c40c1871f04da 0x16b430f8a97030e 0x167489881a080a7)) (q (w 0x39c256816d00ba 0x38c4434814f00a6 0x185443a8a692202 0x21f44448f090126) (w 0x219c0458571111a 0x187c2fb86731412 0x1438f85ad0306 0x1aca029c1a90062))) (q (q (w 0x190426f80a3125a 0x21d47f783150792 0x43044e483070ce6 0x1e5c82d88b11b8a) (w 0x15c4442888d065e 0xaa413b88848147 0x2ebc43e88890146 0x6a4018800500a6)) (q (w 0x6a4038888110f6 0x11bc53992728063 0x1c2c53683c9035e 0x6142d6862b14d6) (w 0x9ea029c8370302 0x12c00640a38e56 0x120c5b584f708e2 0x12e2638f3f06f6))))) (q (q (q (q (w 0x14018862b1102 0x398a018c1a900e2 0x2c4c469411b8f1e 0x2c4c3a888c8823f) (w 0x60c0ba8625023e 0x14018811b1f66 0x2c9c3b38602823f 0x30a43ca84150792)) (q (w 0x1c7c446814f8e7e 0x6a600286250d12 0x232455883851599 0x184c08641bf8e9a) (w 0x1004477891b065e 0xaa4112922714c6 0x13c42588e60821b 0x24c73f85f712ca))) (q (q (w 0xaa408681bf0306 0x1a2438f811f0352 0x43600280310c4a 0x1e548bf81e513a5) (w 0x96a08fc6890e3e 0x142c74f8a950ec2 0x5d458388e7044a 0x140188fb30236)) (q (w 0x10541e441a991ae 0x312461481c3037f 0x1a24353876f11ce 0x6a446f8613129a) (w 0xc408688d711ba 0x53c469410d800a 0x5d4312871f1626 0x1a240868aef0306)))) (q (q (q (w 0x220a0a7c0050062 0x53c154887907aa 0x2bbc0c1838d0d4e 0x14018810d0d12) (w 0x3b3c24e410d90f6 0x1b44365844109de 0x27e4144886f043e 0x1524487832f0c26)) (q (w 0x1e547598a590236 0x4bc446890d11da 0x1431286890e3e 0x53e31287508237) (w 0x21f44428613017d 0x46c002814f1102 0x6a608680311106 0x18940c18c87023d))) (q (q (w 0x31f414b8e54823f 0x489464383c90a5a 0x41446df817506ee 0xb7c08f88c714aa) (w 0x24343ca8eb31eda 0x1894344812f111a 0x2484442411f800a 0x6a408f8883029e)) (q (w 0x21ec0868031000a 0x78c7ed9158821b 0x1e7c2b88db30dea 0x4340ec811f9092) (w 0xc600280310c4a 0x10a4883410d9a92 0x25fc06b814f8022 0x6a616f8a5510c2)))))) (q (q (q (q (q (w 0x1dec2ba8f6f0a85 0x462c38588fd1942 0x291a0e1c7990c52 0x19cc2a48f6b197e) (w 0x185438f8fc500ca 0x17648c581a90f32 0x223430a8031000a 0x19643e8889021a)) (q (w 0x19408685451111 0xcbc11d406590fa 0x19603288828353 0x1401881c31119) (w 0xc940a688688387 0x96c21781f705be 0x19cc0ba86b30d6a 0x212c3208db70bf6))) (q (q (w 0xdec38f8f6f1e1a 0x1e6431482251112 0x27a417c8860839b 0xa7c4c88beb1796) (w 0x271c3e085110372 0x28cc442850d027e 0x73439e887513be 0x281c11288892316)) (q (w 0x18ac08681c3111a 0x70e00280650062 0x96c09281310b15 0x142c41b817504be) (w 0x281c0594125844a 0x70c3a6810d024a 0x220c00280651112 0x2ce097888080cb)))) (q (q (q (w 0x4344418d531101 0x1524932406580ca 0x142c3aa85870e62 0x45ec20b8641111a) (w 0x18944418a9b0d96 0x19410e87a10d12 0x12a032c031000a 0x6a4442404b8c56)) (q (w 0x187c092c88910fa 0x157408680e5111a 0x1940ec804b0f46 0x258a098c0050062) (w 0x105c06b8f35117e 0x2954430897f0362 0x440416f8957031e 0x6a42d68fdb14d2))) (q (q (w 0x2224044887d024a 0x15c4072888d044a 0x176438f87a30aba 0x1940ec804b021a) (w 0x2a1409880050062 0x1e8c0ec855d0096 0xc6002803100ca 0x36c402940658bc2)) (q (w 0x14e315871f0b5a 0x1ad40218417083d 0x43243208ed50d66 0x36dc6d886731ede) (w 0x1c3c315871f0e56 0x10e029806305a6 0x16b40b587131559 0x1e543b181be821b))))) (q (q (q (q (w 0x454402b41259852 0xfe4323929d02be 0x4c568908306be 0x4e19783f10836) (w 0x420c0fd89a30d0d 0x432432086b90d66 0x4c639584fb0a12 0x26cc78a80130fc9)) (q (w 0x49e20c7c32f149e 0x2f8c0c78131052e 0x1c3c214832f15a2 0x12642ec813190fa) (w 0x1dbc300861f110a 0x223444180ff1112 0x38d467f8e568353 0xa4c1e483530aea))) (q (q (w 0x16b40b585d31fb6 0x4c20dfc70f0e3e 0x222424c85d90ede 0x220c07f8baf110a) (w 0x13740d48253037e 0x1401880650e56 0x6140d04131911a 0x19b40e080e902c6)) (q (w 0x43242ba823d144a 0x10ec2238f6f0792 0xb4c387873f0c56 0x55c06441a980c6) (w 0xc9c4d085c306ae 0x1bf42d381a90766 0x94c39580630086 0x1c3c1bd862b00ca)))) (q (q (q (w 0xb4c002813100a6 0x3ad444288690062 0x14029870f0e7e 0x35f2021c0310262) (w 0x21d4434850d00c6 0x42b48c140c9864e 0x21d476b850d1a56 0x10c8ec80c917c6)) (q (w 0x1cfc75a837b0c56 0x19409880050e1e 0x4c40298a050062 0xc407f8889000a) (w 0x432021c88d1106 0x7ec88540538c3e 0x57c3ee87f10f86 0x6c7ef875b1faa))) (q (q (w 0x2f2466186430b6e 0x30c44428a070bfa 0x14c444801b8a16 0x21ec2858031000a) (w 0x2232021c8830086 0x32638f8689024a 0x37cc2ac8c210b21 0x8c2086cfa717d6)) (q (w 0x11843f282af0832 0x2d4c52782651d1a 0x21f44428613065e 0x14c24c85d90a16) (w 0x1c0408641258a16 0xe344428d010a16 0x1a9c0298c31024a 0xc407f80c90a16))))))) (q (q (q (q (q (q (w 0x220c002804300ca 0x243a059c0b30087 0x2fc48988ed031e 0x176403c8053175e) (w 0x2eac55b40798a16 0x2ccc1b840c980a6 0xabc14a410d9e5e 0x244c00cc0190292)) (q (w 0xe3428580530036 0x214c0298a5a8037 0x1e409b80c90036 0xc400280b30a16) (w 0x15e200dc8830086 0xc6c1fa81f71a16 0x36cc16f8549028a 0x1e54759811b0ec6))) (q (q (w 0x4bc44688db0e7e 0x10c018871f0ede 0x1e6002801b0c4a 0x4dc463850b1d35) (w 0x2ce03c80430062 0xe541c88e050b21 0x16e458440c9817e 0x2ae406488f1021a)) (q (w 0x142c05f84d72532 0x14e28580531102 0x14c1c680191101 0x1a9c02180310166) (w 0x22b403c80050036 0xc47bc88830062 0x15c43cb802c8033 0x1e5c38790dc8037)))) (q (q (q (w 0x2234016c5710e3e 0x10e00280310032 0x97c16f80d50be5 0x1be437f817504b6) (w 0x7c12881a10446 0x19bc0e081c906a6 0x173c2e98ebd07ca 0x16b430f816b0e26)) (q (w 0x41a40af401f800a 0x25541568013002e 0xef43218a7d16b2 0x12c5d78885065e) (w 0x12c43e887b1112 0xb40218065003e 0xc400285710096 0x76400c40138032))) (q (q (w 0x31e432940138026 0x64c121401f8f3e 0x692016c8491f66 0x1a843018139022e) (w 0x1b2432080710e56 0xa44143879f0892 0x439c87990b907d6 0x2c9c54881e30d92)) (q (w 0xb467183c90892 0x1e7c08f801f111a 0x4c34486251092 0x6401880050e3e) (w 0x2d5a002c0311ef2 0x2f5c0fe900b0ce6 0x1564287859e8027 0x164418e82e309c2))))) (q (q (q (q (w 0x5142148e55148e 0x1b042e587d48033 0xe00180170182 0xbe41b188051ea5) (w 0x7e4c085550b06 0x40ba016c27111b1 0x38c80a86d721aa 0xaa4321920f16aa)) (q (w 0x10e30f8a688063 0x31948a382ad02dd 0x12e0a292791026 0x38ca002c00510fd) (w 0x3924242405387ca 0x4f443140658496 0x2ce2e481ae80f3 0x161c094812704c1))) (q (q (w 0x8ac7dd8ac48193 0x15640938f3504ba 0x161c06481290a9e 0x38e11987488193) (w 0x3012086d14702dd 0x23c12f411b8a1e 0x181c43e411f845a 0x4a6171816e824b)) (q (w 0x1e7c4248a570791 0x35491841318d12 0x11a439083f70972 0x2044444418f800a) (w 0x11dc3a68193808e 0x21f4441851f000a 0x3c120d2c87910f6 0x148415d81fd0bc6)))) (q (q (q (w 0x190423686b32146 0xc6c14b81fb2192 0x13840ff83190dde 0x1cac523859109f6) (w 0x1c3439f874d08ee 0x1c040d4c429000a 0x6943908889110e 0x147c39587bd10f2)) (q (w 0x10a443e41bf90fa 0x70e380858f1112 0x6fe43d81bf1105 0x69401491d90351) (w 0x147c0df8721000a 0x69643c88871112 0x21e40d2804b1119 0x29d485541a59112))) (q (q (w 0x220c0d2887c8353 0x198c25a41a590f6 0x11a43908e072382 0x298c06741bf8986) (w 0x37bc66b88b9015e 0x167a0e4c4690e42 0x107427f8df318ca 0x7242a4858f0b16)) (q (w 0x144448879111a 0x72641983c90796 0x1edc1ff89ed0019 0x33246dc8cd513f6) (w 0xf241a084c308d2 0x220c38081c8839b 0x20cc1e483410986 0x326c39581bf0f7a)))))) (q (q (q (q (q (w 0x6960d2887b000a 0x14840738cbd03f9 0x11a423b80fd0196 0x14441538bfa8197) (w 0x222405780cb10ea 0x22143e990448197 0x39c007928f00ae 0xe5c1ac8365097e)) (q (w 0x32c6298327179a 0x13ec52384e108d2 0x48c44484290b22 0x21f4443874d0e42) (w 0x1438688891d6a 0x1c0428f81370e7e 0x32e2a481c280af 0x64156829d021d))) (q (q (w 0x1c0444684290b22 0x15c444888710fa 0x220c06581a50a3e 0x223202bc1a5136e) (w 0x1a7405788830092 0x309c66b80e71172 0xf241a084c30e42 0x1cac0df87bd1066)) (q (w 0x1162024c0051936 0x162c43a84fb1b52 0x220c44687011972 0x1242a484c310f6) (w 0x20cc0e683c90682 0x15c64d81bf0f7a 0x126002872b034a 0x339c6148dc32529)))) (q (q (q (w 0x36b446940578e42 0x1bbc53a810c8197 0x6961748df318ca 0x22320e1c2af0825) (w 0x1c040028057034a 0x21e443e888720c2 0x8fc44e41a58092 0x21ec0d288828393)) (q (w 0x33c462c816e834b 0x158a0f2cc65228e 0xb7c60a86e50e62 0x11a4154887912fe) (w 0x10345a080d50982 0x32c00287211966 0x103477d8b4101aa 0x32e39080051966))) (q (q (w 0x3c043728ef30eb1 0x223401082a9182a 0x32c07388871112 0xd642608b4108d2) (w 0x14659840d1df6 0x287c28f887b0e42 0x32e00284c108d2 0x230c5c5814b072d)) (q (w 0x52a0f4c8cf119a 0x344158889052e 0x13ec2f6816b06a2 0x215c06787150922) (w 0x28f20a5c4690982 0x495458c84eb0376 0x52c1cb887c8377 0x27bc3b781bb00ee))))) (q (q (q (q (w 0x13ec61885ed064e 0x215c06787150922 0x1de00284690982 0x147c03b8bbf1141) (w 0x13042348a1f07de 0x147c0f4800513de 0x124427d888d13de 0x33c38a85ed064e)) (q (w 0x14260846910ae 0x3bec065813710f6 0x287c659840d06b2 0x11a439080490982) (w 0x1e6466c4077800a 0x13ec54740cb911a 0x2e4c43e88891106 0x1cfc938870d0f32))) (q (q (w 0x21e444683c3000a 0x43a065c0770196 0x22120a5ca3310be 0x119c35e86e10b52) (w 0xc9c58b814b015e 0x1c8424c8abf1e02 0x44112800508ee 0x6ee28984fb0852)) (q (w 0x178c17990250ff1 0x35454a897f02ee 0xd641ae84bf0782 0x13fc289807d0376) (w 0x1c8407d8a8d0a1e 0x44002846908ee 0x222444188870852 0x147c03b887910fa)))) (q (q (q (w 0x63c43c407d8196 0x1403e84c10f46 0x9c403b407d80ee 0x1de03b8f7900fa) (w 0xfe022803f08ad 0x1403b81bf1119 0x3a450183c8808b 0x1464d84c30a56)) (q (w 0x21d428992a280fb 0x1f44448879110e 0x11a42618def008a 0x1dc0028721184e) (w 0x4a8c4d389b4808b 0x2324491889d056a 0x1f402289cb123a 0x130c6f78c27037e))) (q (q (w 0x27444484690e42 0x122022c077000a 0x1dc022809d04e2 0x16bc0854045800a) (w 0x73406383ff0e8a 0x12d402287151992 0x130c64d81bf1bde 0x11a43908077013a)) (q (w 0x5240e14045800a 0x1f63cc87e680ef 0x2c9495880a909f1 0x190c442861f0b5a) (w 0x6c481740cb8c82 0xb7c4ab8a5510c2 0x1acc33981df0f22 0x13ec54640e9a02a))))))))) (q (q (q (q (q (q (q (q (w 0x11a439080e90196 0x308c43e84290bb2 0x3ec42e940cb800a 0x3a630f8b950d7a) (w 0x420c3fe8203148d 0x77c7f087ef07fa 0x190c65890150d66 0xfa4074410b8852)) (q (w 0x42c442861f2562 0x1cc43a28b170792 0x1dbc06586e50dea 0x1f4446830f0bb2) (w 0x140228c2310fa 0x5d4848407d9112 0x3544bf8a9505be 0x1c8434a8381097e))) (q (q (w 0x21e403e800508d2 0x1f644180450146 0x1d1427c80a91649 0x1c44234872101d2) (w 0x1f2065c5ad000a 0x140228c23150a 0x1c84386801a80fb 0x32c4d388848037)) (q (w 0x222443d8d210552 0x130459b801b111a 0x1403e804508d2 0xf6c2cd40cb90f2) (w 0x2a4c372852f1a46 0xb7c06587a30f16 0x2cdc390887912fe 0x35402284690982)))) (q (q (q (w 0x32e002807d1682 0x2e941e480a70019 0x2cdc0658baf0332 0x126403e84c110ae) (w 0x140228c2308d2 0x1384009852080fb 0x5140918a470b22 0x60c23b872101fa)) (q (w 0x223404588850852 0x114611887d1112 0x32009c00500fa 0x12fc84983830472) (w 0x22e0c1872101ce 0x1740aa81f308ad 0x7dc371808b000e 0xa9c726831d05be))) (q (q (w 0x21a4009871710ea 0x223439f870d1d6a 0x114611888908d2 0x1403e887b1106) (w 0x22241548018800f 0x12fa009c88310f6 0x1a541c086e304ce 0x1c8443e8013000e)) (q (w 0x1f40228c2308d2 0x333c0864007800a 0x1f413880068027 0x66057911e800f) (w 0x190c5228327091e 0x2234053c8850552 0x145d288891a42 0x39c138887b0036))))) (q (q (q (q (w 0x1c2608b371682 0x14234804500fa 0x1e0c11c8eb6800f 0x22c54b85f7001a) (w 0x2e9438885ad01ce 0x60c0038601175e 0x308c234872100fa 0x2652003c005008a)) (q (w 0xa04782885d006e 0x19043598fe10d0e 0xa5c56981fb2192 0x1c0493c8df32526) (w 0x220c214887b0e56 0x21f443c801b9112 0x308c2ec876f1b9e 0x140038715008a))) (q (q (w 0x21f4025887880fb 0x140228c231106 0x222443d807d111a 0x1c0471b801a8097) (w 0x220c444842910f6 0x17fc37a87870f7a 0xb7c06a826102ea 0x1a541c086e3097e)) (q (w 0x1cac43e88790096 0x176423487210ede 0x1c38a80451846 0x6e0038f79000a) (w 0x130442b8b37150d 0x32025c71508d2 0x1d1459282351f2e 0x16b47ed85d3172a)))) (q (q (q (w 0x18045d78ba502d6 0x1c5409b804b0036 0x1c840228c23000e 0xf22003c00508d2) (w 0x280c662401b87de 0x130c34e852b07fe 0x21644a340459936 0x12e46988e7114e)) (q (w 0x1f644a8de31125 0xb7c3ac8f0105ad 0x144c15a81450632 0x3a7c1518cfc8117) (w 0x89451980b70162 0x144c04588c111c2 0x237203ec07d056a 0x12c03e88c90392))) (q (q (w 0x12d406a8359008a 0x1c840d284c3184e 0x14003805708d2 0xcfc20b8a128097) (w 0x216c4078685110a 0x4a4c499881d1042 0x1423b876f228e 0x20c434407d8d4e)) (q (w 0x221c03e81390286 0x20e3d0821d06b2 0x1bc10b8fb10231 0xf24693853d0cc2) (w 0x1e2c3c687450d1e 0x12fc06a897f05be 0x223443c887d0106 0x1402b84690592)))))) (q (q (q (q (q (w 0x1c8464a81ab0f42 0x4fc03e406f800e 0xbcc0b7407d90ea 0xf241e58875027e) (w 0x1e2c3c687450d1e 0x25fc54a82df03ae 0x1f41ac84bf01aa 0x223443c887d110e)) (q (w 0x1402b846900de 0x1c8464a81b10f42 0x25fc43c406f800e 0x33143a2878b05be) (w 0x309c92284b501aa 0x220c037863d0986 0x12c10e87a1192a 0x1400384690e42))) (q (q (w 0x234c02388e68097 0xb8c176801280df 0x4e15481451caa 0x21ea03ec8c31182) (w 0x15c037807d008e 0x308c00383df0bb2 0x11e0258883000a 0x489c03b800314c5)) (q (w 0x11cc63b400390f6 0x33c0228ce1046a 0x37bc25a85af07fe 0x1c84261801d1992) (w 0x12e38a805708d2 0x140038047034a 0x2a72037c0471ef2 0x1a2449784f10c22)))) (q (q (q (w 0x2b42568c9c8107 0x64473f8383001a 0x8cc1608b2502d2 0x285c0e78a9d035e) (w 0x1c8404182df0632 0x189438a805708d2 0x20e0668c2307be 0x96a045c0470bc1)) (q (w 0x20c0e88163091a 0xa5c06683c102de 0x4a4c49991470dde 0x37cc93c8c6510ea) (w 0x21f45df814505d2 0x308c00383df10f6 0x15c446808b000a 0x14003804700de))) (q (q (w 0x378c7aa40479106 0x16240d2801d1d4e 0x11c4e5800700ae 0x48c43c5406f800a) (w 0x3d5406a8cc50e8a 0x746139117096a 0x1e8464a90610986 0x1804234872100de)) (q (w 0x1be0238007000a 0x1c037804b20c1 0x2232025c005008e 0x1be002800700ae) (w 0x489c54f81b30005 0xf7c051408390f2 0x2ca045c04b000e 0x3ecc2d68d610302))))) (q (q (q (q (w 0x14234871509d2 0x12c611808b0e42 0x11e0028007008e 0xc640e991470251) (w 0x21f466782a9063a 0x11c4db806f0e02 0x144c43a404b9106 0x223444184170b22)) (q (w 0x1841dc84530276 0x3dfc0068045068e 0x18f42618def096a 0x15c23487210096) (w 0x4dc0238005000e 0xf8c6ee4047808e 0x1d1c87385410c62 0x1a3c5dd87870a66))) (q (q (w 0x2742348a1f0266 0x1e7c39084c11682 0x19c02e80848097 0x439c50981531bba) (w 0x12c1838a0b0606 0x29bc0998aaf1682 0x215c8f7840f0f3e 0x2eec29987211966)) (q (w 0x2742348c9f143e 0x8c042404b8982 0x90c2a0819f06aa 0x33c87385ed02a6) (w 0x14cc0258f790e8e 0xf0c3478bbb0f0e 0x23d4099840f23de 0x32cc5578c9f143e)))) (q (q (q (w 0x1e7c04e84c110ae 0x11a43908007008e 0x1dc43a4007800a 0x64c1d6402390f6) (w 0x339c4448a85148e 0x11dc4418879111a 0xf242b88549000a 0xe3400385770aea)) (q (w 0x21ec7e78888808f 0x1df44c2404b9106 0x1bf411b9115166a 0x71425484ab1cc2) (w 0x15dc2ba83c90a76 0x29fc73040578e1a 0x366c929902b01ce 0x1240c180570922))) (q (q (w 0x339c29d8271038a 0x15c400284690e1a 0x1c2bb85750792 0x15e5ca86bc8093) (w 0x11e02380491119 0x152467382c70095 0x15dc2ba83c90ae2 0x11c4468005000e)) (q (w 0x12603e88c8808f 0x220c38082e70105 0x11c024847710f6 0x140038571071a) (w 0x221202ecd490093 0x1d1c0858887164a 0x1c14159810f0152 0xaf4519885f022e))))))) (q (q (q (q (q (q (w 0x1444b78075015e 0x1dbc005805916fe 0x13ec214830f000a 0x1f5c3f940518436) (w 0x28cc0e780c1202a 0xaf40468643241e 0xed44b78885052e 0x1ac002847700ae)) (q (w 0x1c2bb85750792 0xe0c443405790ea 0xfc159810f00a2 0x2bc8158a3310be) (w 0x86c035801100ae 0x4fc27d886910ea 0x291c06481390286 0x220c4448a850852))) (q (q (w 0x14234872100ba 0x15d41e485710a92 0x11c1c680070aee 0x67c368403f8092) (w 0x53401e808703e6 0x21a4226806b0442 0xf63d0821d1d3a 0xf47d0854902fd)) (q (w 0x15242bb85750792 0x12401f8047000e 0xfe0e58006807b 0x194472a403d807a) (w 0x2a5c83040498552 0x1c0402440518c02 0x418442884e88093 0x15c4024887a80af)))) (q (q (q (w 0x15dc2ba83c90796 0x9c401f8047000e 0x1524025403d807a 0xc7201fc0070ae2) (w 0x221c0f28cf1142e 0x314c10f83e51a26 0x14f443483c1082e 0x4a4c499858f019a)) (q (w 0x51403b88751d3a 0x152443d8057110a 0x1c54023838d0796 0xf2401e803f1472) (w 0x1400385770aea 0x3de400385711106 0x381c43e403d807a 0x2f54102403f911a))) (q (q (w 0xbb495387f90ff6 0x333c825831d0632 0x21ec49982a918ca 0x1524002858f007e) (w 0x15dc2ba83c90796 0x21e2023c03d000e 0xdec30e40499466 0x12025cb47140e)) (q (w 0x15dc2ba83c9007e 0x163201fc03d000e 0x18ac20b88870296 0x28cc4fe83b10566) (w 0x2bc815887900b6 0xd3451f804508b2 0x130c44485490a7a 0xf401f887d0682))))) (q (q (q (q (w 0x1c2bb85750792 0x37244424057800a 0x26e451989a7015e 0x11a402b8875056a) (w 0x21f42618889061e 0x1401e8047007e 0x15c300804a80af 0x1443e84c30682)) (q (w 0x1c2bb85750792 0x12e01f874d007a 0x2bc13882b50091 0x43cc022848f10ea) (w 0x445c00e89d9075e 0x18f42618341088a 0x12c3d0821d10fa 0x14023803f0e9a))) (q (q (w 0x1c2bb85750792 0x1141d8403f807a 0x21a443a8063088e 0x50c09f84c30682) (w 0x1401f83c910fa 0xf400385770aea 0xffc3db81ac807f 0x33546dc80cd019e)) (q (w 0x332470383411bbe 0xfc38a887d0986 0x15c400284690e42 0x1c2bb85750792) (w 0x1c2b88883007a 0xf66558a46800f 0x222201fc35b1215 0x21f4003888f1ab6)))) (q (q (q (w 0x11e003888e808b 0x306418d40498ab6 0x12e40e8c8f2072 0x1b743418365225d) (w 0x11ec0d982470db2 0xa94218831d1d16 0x216c1e0858b0096 0x2f9c2c78419103a)) (q (w 0x4574519404b8b56 0xcbc563405793be 0x3dd4320888505be 0x1eb41668e8913ca) (w 0x12c43d8869111a 0x10ac20c84fb0f8e 0x1a9c024858f0b16 0x453a022c047008a))) (q (q (w 0x21fa025c7c5011e 0x1dcc4854045808a 0x11443e405d800e 0x1245718874808b) (w 0x46a444c4045808a 0x116022887e8093 0x186022857d0e01 0x28cc4ef81b90571)) (q (w 0x1de2033c8091576 0x15a035c2fb03be 0x3f2c43080d7134a 0xbf44b981df0cfe) (w 0x3d92037cb0b17ea 0xbf402b8bd310c2 0x1bc77b407588ea 0x142c4dc8b0b00ce)))))) (q (q (q (q (q (w 0x19e07e85850b02 0x2c2c035842100e9 0x155c4dc855b0b0e 0x114023806100ce) (w 0x40ba030c87d01fa 0x25c0a740679312 0x1cec14c8fb712ce 0x38b4538803705d6)) (q (w 0x16dc93d406f844a 0x1b841258819104e 0x26404787eb0fda 0x31d433a814f02fa) (w 0x1d679a82250e76 0x26e2030c06110fd 0xf3203ec045028a 0x18402388750ab6))) (q (q (w 0x4fc44c407d80fa 0x116022806100fa 0x26e4030c773008d 0x29b43088c9280fb) (w 0x20e3c7870b0cae 0x1c2c32b8a6d1925 0x16b40418942810b 0x139c5d684010e4a)) (q (w 0x11430080071eb2 0x212041c77300fa 0x184427a83a11ede 0x18542d6872511c6) (w 0x180446b8a2b1c1e 0x11403e8083008e 0x19cc7d58fca8107 0x2162ad8bf505fa)))) (q (q (q (w 0x2ebc39280878b5a 0x832045c6010a3e 0x2574274888d0f5a 0x11c041808b20c2) (w 0x42da041c07d008a 0x277c03d832702ae 0x143405d8f09090a 0x147c5d78bf30b5a)) (q (w 0x195c89b407b8c02 0x143405d8f0900ca 0x1963008969031a 0x21c268850d1b45) (w 0x89403d80650c02 0x1ec0328725008e 0x11403e82250106 0xb602e802c80cb))) (q (q (w 0x16b401680851189 0x2ecc30689030e4a 0x1804032890b11d6 0x27a2016c007008a) (w 0x222a022cb4322ce 0x492c465405d84e6 0x233432091c12372 0x260c20287930e7e)) (q (w 0x234446a88cf004e 0x234a032c4fb00ba 0x142c032893f04e6 0xc5c33e8fd880cb) (w 0x3e9477b859f0ef2 0x1ee2c0850909fa 0xc6414c81fb0f65 0x142427e81450636))))) (q (q (q (q (w 0x196032807d85d2 0x20e0138d4f1199 0x142427e8fa50345 0x1604585807a8117) (w 0x20c468407b8116 0x19403dc2f100f6 0x2352032c88900ba 0x20e46888c32406)) (q (w 0x18fc26589af111d 0x17403e80828117 0x222402e807b00ca 0x30a4061898280cb) (w 0x6c4f4407b8f4a 0x45f414b82a51402 0x473c0e782970532 0x223c38187a51eb6))) (q (q (w 0x222c187827300f6 0x13ec27e850900ca 0x1a4c5bb83c88037 0x19636986cb0dea) (w 0x1c8494a8ce72381 0x18ec7b0872e80f7 0x6c4f384990f4a 0x23aa03ec88b0e36)) (q (w 0x37e2041c905148e 0x15240a280830c7e 0x1c6c48584050f26 0x9cc5fa88c48107) (w 0x9c4f3808316c2 0x13ec00d888b00fa 0xf944c1857a8037 0x470491540838afa)))) (q (q (q (w 0x4a442a492b50106 0x21e2041c1450116 0x221c33a82731fd2 0x22240418549004e) (w 0x222c03e801b2522 0x182c43e401b89f6 0x46a44a0407d910e 0x2bf203dc8a500f6)) (q (w 0x12647a840838292 0x363404184b88117 0x10a40458d9b0922 0x250439081bf11ee) (w 0x1ec49c8469114a 0x241c4f388a52352 0x6c27d88a50a1a 0x10142ba80b880f7))) (q (q (w 0xe8c041cc291306 0xf4c1278899054e 0x3612045c4fb04e6 0x1e4c8e083210cd2) (w 0x9c4c184050d3e 0xfa046c7030e36 0xc3c045808d0092 0x6c03d824f09f6)) (q (w 0xf242d780a0807f 0x375c7038d790093 0x36346f580d10efe 0x32b46ce808b88d2) (w 0x1c0c01f8469098a 0x6c03d80270e36 0x9cc57c401b89f6 0x1c0453192910a92)))))))) (q (q (q (w 0xfe65680af0afa 0x17141a091c10f71 0x4ad401f871b0c7e 0xc3c2be84fb2522) (w 0x9cc462403f911a 0x142c0a282a9128a 0x223400d888b007e 0x298c46a403f8036)) (q (w 0x32b465780af04e6 0x25141c2407b8c76 0x1ec0a282a904e6 0x222c01f801b09f6) (w 0x360c2e8403fa362 0x1ee10a865b02ce 0x6e00d803f1119 0x1aa201fc5710809))) (q (q (w 0x4564046c7b12386 0x3e7c3578870812f 0x1e7441685710b36 0x2860e388828133) (w 0x28e17588ab0c5d 0x21f2054c01b1105 0x19d44428869253a 0x2b401f888e815b)) (w 0x186c31a863f1112 0x2a426487a70816 0x6c27d88870142 0x1fc71b004e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,475406757781021669106756526124),(2,17114497145),(3,17114521721),(8,34155991763769905492959237),(9,563003284634738741),(12,671105071203229749),(13,7932640436982947258421),(14,132506520821961),(15,30831187460376647055089668),(16,860288142531305585),(17,105563586273377),(18,1085484616305680487),(19,2040039),(20,1153060607123234868),(21,132506655170733),(22,7933054824775393484853),(24,2535581005736672333260372297818158),(26,139103723774005),(28,139102516093015),(30,122408425217936015472795680),(31,626472923443480512578626002997),(32,4990047229548098434626918186107015),(33,633902378211953675046242336958),(34,314467903286734919235539517484),(35,14429438073),(36,40878710347850788912330297575289823379),(37,8052839599858199626201181043343364),(38,9076694405056833142919),(39,633901773564567415396318699572),(40,68312241808998783326822505),(41,1135039063399112893),(43,307028474695958181911736844308),(46,1499256),(47,983094),(48,118205620953153),(50,42540387354115410162003756060763357359),(51,2292164844627985201722901422989318),(53,572008833413980207),(54,2535581006341209030048380441034805),(55,2576145825548290946912597196595253),(56,123703179010133),(57,515042602433362833698198765704),(58,95043005480889075027917684167204754384991363801473030),(59,68725986828317),(60,35737685065757),(61,72846340952472485331697837),(62,126457259892841),(65,9408979025202968756439),(66,74357498236005662736523319),(67,74357498236007312003964983),(68,138548934778933),(69,2821379146009293401259997542753168915466059829),(70,9187564039927376863447),(73,105015642398841),(75,75264524615085070996873422),(76,631424684523288057869382648023),(77,1013427578131259513),(78,123709488275657),(79,8560262138234951729287),(81,4381532826993217730446938014670901),(83,39881464807696015906673374594479956021),(84,8265109684918703104053),(85,574473395282612384192801513524),(95,66527433515093),(98,85770296107070),(99,8449577176790337634356),(100,309519165813108849077312217121),(102,117108525670452),(103,117107988676660),(104,702643465285042229),(105,1121530463808921815),(108,42374010715946587046437488984683856004),(111,2854839792045954074922703708873042622504157237),(113,74357940935341591244529716),(114,139103321989175),(115,118209782145156),(117,117657878831238),(118,574473095154568256077478568134),(119,68177841807444),(121,13490077833),(122,70126220505419381507285014),(123,9335137992515239993397),(124,963886877013344311),(125,468430990994759687),(127,524340),(129,572025874367619093),(138,125350030417989),(141,563012082338471968),(142,30239925477403),(143,30239120072723),(146,900779306015039573),(149,628947897750361596845895303334),(151,8322211925),(152,9408924972111030395086),(154,626470505961032921106491580502),(155,1499188),(178,139646366130231),(181,15369281588),(184,70126147164364874680680500),(185,1026915284114505781),(189,2140065532221906542598),(195,9408884439714383716527),(196,5192893615457678886773471795724445),(197,76776087835077566113988807),(202,4169432591650964299855),(203,123708011151415),(205,14955397168712899057420461836846809092),(206,9003024534997898076307),(211,220455974060076),(212,1000286987614219289175777484829),(219,563017027993190445),(234,572014334193311791),(236,123709420413013),(238,30239925592079),(239,61026586763311),(240,38387453335714109019439118),(241,633902378396466153429483135184),(243,139650191777845),(245,116558701961237),(247,8855337945133168123957),(250,1148550411231813822),(254,468425493705203782),(256,123616502338691271628070930),(259,105561236889653),(260,38388006922695450907066412),(262,77380587593332083373277377),(263,76472860089295312356294729),(264,139646366048311),(268,9187050574587093639233),(276,572025875844210733),(279,68010268698601747129802897),(288,572013233607991349),(296,9002857882567748780084),(298,2089303612808252278287980057387012),(299,4686036000755102965813),(305,9445881510652964102334),(306,454914145604149268),(308,9076811512392852299977),(311,9408924968811555791005),(314,1134976931260276789),(320,33539064520726),(321,70125999545369695016329352),(325,314474552710721133830486777900),(326,633901773564567417596147302600),(329,9335097462319832735908),(347,9372062999814012846200),(350,106115557081245),(351,139101174472878),(353,9445746396616157946057),(354,9002997515050206601364),(357,252558508504491642501588156455),(359,70125999572398989697589393),(360,9445872508950931685428),(361,139100905775156),(362,5111761502975459463507362663669764),(366,534854477731978015660810477628),(383,69827176570927),(390,139650863194285),(392,35738289045533),(393,628946084029577262529404018834),(406,2576175541247685173355517024067628),(409,172884213794311043373052668386732539232300),(411,563017027187785773),(414,314470018574778765169786257412),(417,8892362086603686486152),(423,14905541237433698803765),(433,423386198628032519),(435,572025879065714767),(442,314474552969038610054706028588),(444,574472188349523076264823423111),(447,1148550411634417799),(460,14905532220887924064300),(463,47832715681845),(467,633902378175055681099770028232),(468,8523620411),(469,139095066730549),(477,3099219652964123844614),(487,9298240002967754408069),(492,4169419074803425943564),(509,802222928558244474498472001585),(513,77077913371533560258298049),(517,9335174032859749687512),(520,574473397533615127272243822645),(531,563003284902903825),(534,4169450606597618802705),(537,572009384579162156),(538,631419546256495281921452195974),(543,74055008477141535223668893),(545,572024226576769071),(570,69827377766485),(579,34156213156219589218418733),(580,4169459613796336648237),(583,990910679573102740),(585,9335137992516717682876),(589,4686036001855420047430),(593,38388006967746843095261249),(594,572019281391788079),(595,33854018585813373099032620),(599,76472970819350484180713527),(601,76473634920157584555679894),(606,70126220870269782511911047),(615,1062976521022120100),(617,76775645023141755612676297),(618,9445854497302007029976),(620,1139534415145738326),(626,152464613160789033019430487050509177233445),(628,125357748330601),(629,468430992873914404),(633,68725852823612),(634,1085494519158989007),(640,25389656068923176257732614),(651,4685981958661636341798),(654,544997684231725141),(655,1080990367828877417),(657,9445881507353623863456),(658,1085494519158972589),(666,2576101255475267383199723627593772),(686,9445881516150925041857),(689,4949442797771026957728874957824053),(691,563009333559205917),(700,633898146455017629239802724478),(705,51682885427238),(719,34155475169369098644045873),(729,3210026235790281318447),(744,1062977070777794724),(749,9408924972110761763009),(751,572025878663061551),(752,442420),(757,468430990793498671),(760,270246217769164845),(764,1071984270166769830),(771,486445391383535689),(776,1108018014988288175),(779,20605143555348208803257764455995637780),(785,8892371093252916764838),(790,2535603286540910609444941814972422),(791,534855082268683806469490794558),(807,4612154448320548741165),(819,314474553042879642188718202902),(821,549493036716580914),(837,38388006967746843095203917),(845,33249297426088228964261943),(849,2619698896935045136423),(861,4685981958661636489263),(865,1022434226556010589),(866,1008875040370253877),(867,2576173048440578835925082298351638),(870,1013427027636887685),(887,35738289020960),(888,9408911450314413629510),(889,633901773564567340619930181661),(896,15032918049),(900,16712114228),(903,16980549684),(905,16443547700),(906,16443416628),(907,123155771826209),(910,9445746393866841956512),(918,2576118579078961000193125115068422),(926,85767611654165),(933,4686036000755103023157),(935,38387564205345130936868932),(942,2535581002712844998079120905904132),(943,21103766332862303684425424588553699372),(948,1153060608667254972),(949,626471412470813048267707555908),(950,1139543211977056444),(953,8523620417),(959,609136020532996767301737037958),(960,224308895670348),(966,1153061708313116862),(967,76473450461726246140805320),(980,1139528365683712054),(993,213858904293420),(994,218254266122244),(996,222652312633348),(997,224851335888900),(998,77077913344507014826090704),(1000,55531041890309),(1007,14499703846868267417644),(1008,3252517),(1009,1139547611097399511),(1012,3252519),(1015,216057927548972),(1017,217707194990636),(1019,222105241501740),(1020,224854020571180),(1023,14610325736477352624144),(1024,77380587467212049937047700),(1025,37480242601799905253621788),(1027,37479061866046405432672284),(1029,113262516691087),(1030,30226466282644251840389124),(1031,3252549),(1033,508942495712141344),(1034,9335137998564702265396),(1038,222657145061452),(1039,14647120165776485146642),(1040,217709342736460),(1041,14757823148216879308818),(1042,218259904036963),(1044,572025876515356719),(1045,959370085729984564),(1047,38388006963242141405921340),(1053,126459139006569),(1055,572025879065534511),(1056,47833118335029),(1057,309513120482948917892873568300),(1058,959377234770149510),(1059,70126220946838673564442760),(1060,1148550411634614491),(1061,1153060608063275196),(1063,1139543212379906212),(1071,68723436593172),(1072,34088551882759),(1074,47833118335026),(1078,9445881507353758081184),(1083,468429891147636781),(1111,1085497268072390708),(1112,1148557009174143191),(1114,38388006931717495716503634),(1117,105565935550637),(1138,119989282180510362326441990),(1140,4685909879624235933725),(1148,69823350931504),(1149,69219305198682468769243342),(1151,1139533865389334624),(1162,534855081420070523736198406197),(1170,626470506219336878835113705648),(1172,83021651173429),(1175,631425591586592153365460287678),(1177,68725987041312),(1179,1044961022799544372),(1181,3837386691972967079983),(1182,1085493419445878836),(1187,35738154885149),(1188,463922444504809545),(1191,69827377741886),(1192,69827377741879),(1195,140200686117036),(1196,69825297276990),(1198,69827377766455),(1199,8892371075658247446664),(1200,8560320671284534231176),(1201,30225359338372845508116486),(1202,1071984270166614182),(1203,572024230469492798),(1206,77380144857964065217847501),(1208,67624126308374),(1210,2576173057811229875645282114568212),(1211,8449581680390233628820),(1212,69824827367479),(1213,2576173065972032587387836752429076),(1215,34088551882774),(1216,47832917008437),(1220,508942496181952557),(1221,69827377725500),(1222,9445872510600132173981),(1223,562985691710398481),(1227,75264524615082316311044151),(1229,9187564039927376830671),(1230,8892375604549931081892),(1231,3837377684225433083974),(1235,4381527874628597679117423983648821),(1236,563017030878896181),(1238,8486074299786130366519),(1239,1148557009912398040),(1240,468430991934496847),(1241,3837377681477190885412),(1243,1499200),(1244,524342),(1245,4949452702198146668771154420998197),(1246,9335178530960543432861),(1247,8523368657784919367830),(1248,33853944789828779494457388),(1249,983104),(1250,4686036006805437251688),(1251,454892702778236933),(1252,382843356084346909),(1256,69827377872958),(1258,572024229194113079),(1259,572025878461554743),(1262,5192928282312324474437675840405664),(1263,30240126828564),(1264,1013427027905683604),(1265,9408961001457536655543),(1268,3320765255823988736044),(1269,42540427933790804778689796074326376622),(1271,1013428127953821748),(1272,619044377583625475740123840644),(1273,77380144799410672119767247),(1274,77379554359468629979152541),(1275,572019281996005438),(1276,633899657944392071698770075716),(1277,121510330744989),(1279,1139534415010627648),(1280,9445872508949925167261),(1281,7969952819276588228755),(1283,131956697145449),(1286,77380587593332633128894628),(1287,21103948884452559058303702770483937333),(1289,1153054011127627949),(1290,574473397201542205999301558324),(1292,117652106698805),(1294,6571810230749138825169523169632326),(1296,9445818460256972906672),(1297,4612122915423690072093),(1300,1139529467276009619),(1302,292763116192899092),(1304,69827377856604),(1305,32989040254996),(1306,562980193548083220),(1307,4612194980716792520757),(1311,7969952819276588228756),(1312,571992890495352870),(1313,887266306565939270),(1314,8855464044823222714428),(1315,508960090515644448),(1316,8560320698775009566884),(1317,69823350833184),(1320,2039862),(1321,414377898989232148),(1322,34088551882790),(1326,3837283095438514495493),(1327,623995533130310267332200071364),(1328,139100905914420),(1329,562985691240636436),(1330,32989040255012),(1331,178676679950412),(1334,1139538264443338925),(1336,571992890495377446),(1338,468430989786751023),(1339,139100905914525),(1340,1031448024424554697),(1341,2039860),(1344,75566866777478066511241399),(1345,76473634987712128990503090),(1346,131954818097257),(1349,508960090381426720),(1353,9445881510652964077758),(1354,30240126844950),(1356,562985691710398496),(1357,77077913376038258994585776),(1360,563017031214440493),(1364,631422266376491898638158921885),(1365,563017031214735452),(1367,9445818456958974992544),(1369,68727664648261),(1370,633898146196763218805878522016),(1374,30829932951165349268873222),(1375,4169432588350818664516),(1381,68725651431484),(1383,9408947493954839863391),(1385,508963937866719277),(1386,8523350079),(1390,463926292795432998),(1394,8560329682328992096343),(1395,572025879736918108),(1398,103914653884478),(1401,2069038538596317162344790932946983),(1408,563000534983155732),(1413,69825297080375),(1419,563017031214342189),(1421,9408924972110761762992),(1424,572025877857476637),(1431,572024230469492830),(1433,53332421566486),(1438,972895730301067411),(1441,38387490413869084560539692),(1442,468430991934283783),(1443,131956831363177),(1444,69827377684535),(1447,9335137992517187469517),(1450,563017031214735420),(1453,463922444504735766),(1458,51682885550135),(1464,9408852906269715611798),(1465,38387859393793699971702821),(1468,69827377684545),(1470,72846304040972138493051015),(1473,1139534415213011092),(1474,4686036001857030864941),(1475,9445881516150320717996),(1482,1031444175731146949),(1485,69823350931488),(1490,127008962683013),(1492,62126769496081),(1498,105561640116311),(1501,9408924968811891458255),(1503,68723839262749),(1506,463922444504735795),(1507,27203930345656096844718084),(1510,4169432588350818648072),(1511,382843355748802580),(1513,69825498669118),(1514,1837530776884428881),(1520,47832917008403),(1522,572010485097168925),(1530,69826371133495),(1532,9408812373322977894601),(1534,572019281996062790),(1536,69822679752751),(1537,77077913344508114606137545),(1539,8523595835),(1542,4612231016111485501508),(1543,572025879736918076),(1545,68725651234869),(1547,69827176046639),(1551,4575283472122811891761),(1552,2271852729299684337516471925555249),(1554,563012080190595089),(1556,1148557009375387855),(1557,34156139369259239580778575),(1558,68725651152941),(1559,468429892288651341),(1562,468430992873758767),(1563,544994935452770340),(1565,3837386691975651647561),(1567,4612194981816908029997),(1568,486445941273698372),(1569,468429892825489444),(1571,69825297129531),(1576,544992186538844167),(1580,563007134804353069),(1581,572025876515348512),(1586,68723839295520),(1588,1040449725718405270),(1593,4362461201),(1594,69826370822199),(1600,33853944789827131569438764),(1601,250081419315593285390900969476),(1603,9408942992007232037030),(1604,9445872500154771898583),(1607,314465183056012789434441646124),(1611,9408924972109419585729),(1618,4949442797771027061301771655233544),(1621,1824027674583752780),(1622,1121517267924459668),(1623,9408961006405808742613),(1626,631424986976031819071848169606),(1629,77380144830941916288123055),(1634,981902929958609095),(1635,3984965149814424215629),(1637,68726725288027),(1639,562985691106353184),(1646,572025879736934462),(1649,77078319244940828349309135),(1652,69826371133505),(1653,9408961008055680303320),(1655,292764215503224854),(1656,3837386693622905561120),(1657,4612154448320548937801),(1658,1067478469435760772),(1660,3837386691974577856580),(1662,255033179546553311831286497284),(1667,436900846203641888),(1668,463906499438460975),(1669,1153060607525888052),(1672,2555860939762476901350322098241609),(1677,88255422209552704338296836),(1680,123709890928846),(1682,1010196855121254340687550840876),(1684,508960090515800137),(1689,572025879736934494),(1692,76473782561672966145056988),(1694,9445872513900143747292),(1698,37783101295547711215902773),(1700,1581110),(1702,508963389319012425),(1704,572019281996030017),(1706,314470018759291247951140470828),(1710,572019281593180189),(1712,1085494519158644788),(1714,53332153073729),(1715,631423173033954123608812273836),(1716,9335178533710127669300),(1724,1031445275377049801),(1727,3837377684775725768740),(1730,7084410015748688412725),(1732,4686017992406457950253),(1734,702644564997996597),(1737,131404458352765),(1742,9187469459386929922181),(1749,77077913344508114605703313),(1752,9408884439714182586569),(1753,9445881521099398504670),(1760,1135044001805115445),(1761,1139532216055480524),(1763,495452590638293065),(1765,9335178530960543547549),(1767,139103053717710),(1769,8707908163812835532964),(1771,9076770979996205965462),(1773,9408961008055680172233),(1774,40546078795684046724134849727345754165),(1776,562985691106394148),(1777,563003284097785909),(1778,69825498677313),(1781,85771907293237),(1782,563017030140936269),(1783,9076798002144061571207),(1787,4686036006804967137335),(1789,9187577559523157352663),(1790,9335137996365948010660),(1802,40878264097677729542994321149417562132),(1805,427877702889340951),(1806,8449581680389965119635),(1808,571992890830938160),(1812,69822679785510),(1814,571992890495352854),(1815,571992890495377430),(1816,4169459613796873543697),(1837,72846340934460285912645768),(1842,463918595274448951),(1843,88517196308560),(1845,69823350874141),(1850,2089249138005804045390101610545156),(1852,67625804152854),(1855,9408924972660920205478),(1857,8560262142083443753095),(1858,127008962560183),(1859,37783433377475084505653318),(1864,123709689569481),(1866,423386197889835030),(1869,53332488675393),(1871,563000534513369133),(1876,3837386693624247951396),(1877,9335151512112028197038),(1878,70126147029208501911461908),(1880,122601385639958),(1885,5192928265382676990855906528378902),(1886,604184865318429938479321612437),(1887,4686036006804967399511),(1891,5172638443557316751253578446143660),(1894,623995533130310267332200112324),(1897,1153060607592603709),(1901,309513120224685469469543284740),(1906,10469515297),(1911,9335137996365679403184),(1912,1139543210634780829),(1922,33539064520742),(1923,4058752127208774099017),(1928,463918595878494230),(1930,508962288800735305),(1931,604181237950603220591673122964),(1941,8523538487),(1946,508963937866604583),(1947,1139534415213011140),(1948,572024230469156911),(1951,1040455223679312073),(1953,572017630178107414),(1955,38386900045993434027507756),(1957,1022438075987951764),(1961,3763342978061292322820),(1965,69825498456124),(1966,3099179116718851145732),(1969,1108016365720871095),(1973,4169459613798484222000),(1975,139103053660317),(1978,77380144655278989489971345),(1980,1581108),(1981,1148524020670062645),(1982,572013781216305199),(1984,27203930345656096844718101),(1986,29017651170518961356374044),(1988,9445800424966601416864),(1990,4686022496006420889679),(1994,454899300049502253),(2002,572019281593229374),(2006,130857387729079),(2007,963883583378350217),(2011,571990141984759834),(2014,28715419661567709145317420),(2015,4169428079254102941764),(2017,105558955188277),(2019,69823350833181),(2021,572008833883758630),(2022,1139534415213011077),(2031,68726725238869),(2035,69827377856572),(2040,4058752127208505663561),(2043,34156176249234388490338350),(2044,69823436044574058253271172),(2045,454910297112125460),(2047,572024229798355023),(2051,572013783632502857),(2054,69826370871355),(2058,68726724976693),(2059,563000534983155748),(2066,508967238012370989),(2069,117108525670534),(2071,3763397025106856566790),(2072,307043285734533586578026397724),(2073,4612235519711716900941),(2074,468426593351049284),(2075,20771662167918654193777185493940027436),(2076,1819524072808636460),(2077,4685981958661636407358),(2080,314474552489441285133971152949),(2081,53332152950839),(2083,4685941425712012869679),(2090,1787975784867209222),(2092,9335137994714801250492),(2093,1148557008301646014),(2094,9335137994716412084388),(2096,126457259958377),(2097,68725584339004),(2098,70126220951342823417462991),(2099,563017030409134125),(2101,626471413061253009550160543838),(2102,68726725025851),(2104,572024230267854903),(2107,454899300049461268),(2110,3837386693624248025165),(2112,9408924972109151125670),(2114,1783486479226732583),(2117,436891499951816733),(2118,572025875709927444),(2122,13429788191944442880044),(2127,4685981958111478079561),(2128,563000536124137532),(2136,76473819441645366543835308),(2138,31435871731116695655735312),(2140,9445881521099398504638),(2143,1819487788119474205),(2147,418870503634346005),(2149,572019281996005441),(2155,563009333223759925),(2162,4685981960860726730799),(2163,16174760113),(2164,1026935627428962436),(2166,110621398472192531379150926),(2172,1010190507928664476906487955534),(2174,4169432591651031146543),(2175,77379554463061319026475165),(2177,572025879400980509),(2189,139103322218702),(2191,563009331411722260),(2201,37782363340203724858834988),(2207,85770296336469),(2213,572019281995980887),(2214,15053052120388346691657),(2217,307038147283241843596432998420),(2224,1085494517682479270),(2228,3099219652963989602310),(2230,9003056068993060732965),(2231,2039872),(2235,53332622876701),(2240,77380144830941916288377008),(2241,279801652587471656091822325789),(2249,8781695141206782714022),(2251,17281992426353354334483322461829537862),(2260,572010483352510493),(2261,314473646016437503046470606892),(2263,76473745654667421163258044),(2279,77380587606848379209236637),(2280,77380144830928721678827695),(2281,32946770778245046251143196),(2282,1130507972356915350),(2283,4169459613796068098093),(2286,2292169807269803029477904127311918),(2289,534854477731978009061391564837),(2292,4058752127207096115207),(2311,563012082606710829),(2315,1143983031338934325),(2316,4169401060405856100425),(2323,562985691240636452),(2330,75264524615086170844102863),(2333,1139547611097391305),(2334,29140346839060),(2339,136904230830134),(2344,77078208559972786263220425),(2346,563012082741321796),(2350,981901830581199045),(2351,131400163139639),(2355,69827377872951),(2357,8892375605649576943782),(2365,807168341448901064183173947460),(2368,8449599694788474675347),(2372,123710025162956),(2385,309521583996816493258520043549),(2388,8560329705973458854023),(2389,127008962437191),(2392,71335183677961896652873934),(2394,1121517267924459716),(2396,77078245480485829981446334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2716672 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e444782a91735 0xf2422487cd0b4a 0x13244cd87b1011a 0x28610c8888811b) (w 0x2b60468027110e 0x26626480270131 0x223a059c27311a9 0x2a404680ad0132)) (q (w 0xfe27d803f111a 0x375c6bc83410091 0x37ac6c680d10efe 0x13146568d9d0e0e) (w 0x1c6c0138469256a 0x28cc923404990fe 0x23639e889d054e 0x2642cd9235012d))) (q (q (w 0x25e264879d0ae2 0x222404cc0a310f1 0x9cc300888f110e 0x9c446840b0fc6) (w 0x23404b84c90e36 0x265c44940a989f6 0x25c28c88a904e6 0x228445480a109f6)) (q (w 0x23404b80a90a32 0x9c00d84fb0092 0x444557401b807e 0xfe5c184930f56) (w 0x361200dc01b1115 0x27cc1e44049861a 0x2363d58b4f1912 0x45ba04bc9bb0921)))) (q (q (q (w 0x195c032401b8036 0x222a032c7411a7a 0x15bc47d401b8036 0x44fc43f40a18ad6) (w 0x77479a81e08153 0x6c54540ad85f6 0x30692f85f88173 0x30e15082b30fe5)) (q (w 0x130429880a10119 0xfc3d5828c811b 0x331449240cb8a72 0x131c3d58c891dde) (w 0x37406b87c481a3 0x3a612289b281bb 0x21ea05cc0b91111 0x222c05c8279028a))) (q (q (w 0x132444140b990fa 0x135207ec88b0172 0x28dc43d410b8c6a 0x262086c88504f2) (w 0x21ec447807d00ba 0x3f413c8027110e 0x7c44f5405d9116 0x220c39f905b1162)) (q (w 0x1743c9810b04e6 0x1c6c38182791112 0x1f605c80fd1116 0x43202ec05d1111) (w 0x1c6c441879d0216 0x1f4446805d1112 0x2e407e888b0036 0x222c013888680bb))))) (q (q (q (q (w 0x1f46a8888e80fb 0x1f6441888b22de 0x223a04cc0630505 0x102c13a40b9935a) (w 0x2e4059863f01fb 0x45bc03e840b111a 0x132c38d80270036 0x222402e888b0c7e)) (q (w 0x223492886c480fb 0x270c265863f135e 0x2944445805d00fa 0x2f54345405d9116) (w 0x33aa03ec54d1956 0x132407e40b3874e 0x18ec4478de51106 0x174445801b0e36))) (q (q (w 0x18ec65740b99386 0x9c26480b281fb 0x7ac52940b38f36 0x20c8d78f6f052e) (w 0x42e07e887f1852 0x21e40858de31119 0x7ac132410b84e6 0x21fc61480831ede)) (q (w 0x21f408588851b82 0x18ec059408381fa 0x270c05c80831106 0x6e02e888b0036) (w 0x18c10f80730131 0x1e2c0a9880b1176 0x15c443689e316e2 0x9e438d826f089e)))) (q (q (q (w 0x2fe437286390f36 0x1ce2658ddb0dd2 0x21ec4468de300bd 0x9e405c80731106) (w 0x174445801b2476 0x1e3434b82bc8037 0x1c7c3d1815113ba 0x17e32084ce80bb)) (q (w 0x1ce3da8cbb13e9 0x259402686f51969 0x1d5a026ce7f0bee 0x20e399898b23a6) (w 0x17dc37d8f171e95 0x1a240c19081190e 0x299a059c63d0e46 0x1ae435b8a1d0cee))) (q (q (w 0x3f63d185228173 0x3372085c6952325 0x37f2086c6750d36 0x34f2087cd3d0dea) (w 0x15fc8cb406580ca 0x6e00d8a188223 0x196c20b8a430ba1 0x45e1b08a1302ce)) (q (w 0x222c4e1801b14a1 0x152c2a88d108037 0x21f400e88848233 0x169c8b682468247) (w 0x3a0c1c541298dba 0x187c0434133875e 0x220c44788850e4a 0xe3439584db110e)))))) (q (q (q (q (q (w 0x373c24840878036 0x187c2d6871120ca 0x11a44438885111a 0x92405780871102) (w 0x17c7f34087844a 0x17e443888f110a 0x21e5328157010e 0x11dc043805f01dd)) (q (w 0x17e00d8a6502ae 0x47c0488fb7205d 0x1dac01984431eba 0x12541938bcd157e) (w 0x357443a82cd0a7e 0x2234440870d08d2 0x17c0ad8c0f01de 0x2224441888f10f6))) (q (q (w 0x92400b80af150a 0x6c112838d14ca 0x4042c8403388ee 0x1c94042405f8212) (w 0x187c23b80ef1102 0x221c442895d0b5a 0x21600d8883111e 0x32aa01ed08b0079)) (q (w 0x41c0828d2907b2 0x77c056403d807a 0xf485f4087844a 0x13fc7c6881c807b) (w 0x2b9c32187f70a1e 0x1d2048c7330542 0xa047828fa510c2 0x244077880704fe)))) (q (q (q (w 0x2b4c0428087007a 0x2224441888f0852 0xe3423b8033150a 0xb444040338036) (w 0x2a14441887f017e 0xce1c6801b0066 0x29c4043886100cd 0x223c21482eb00de)) (q (w 0xcc54288891106 0x3daa019c01b071a 0x6c30681df14ea 0x1be0da91d680cf) (w 0x14fc166870d20d5 0x191443a888d1956 0x9240b080b1181e 0x1d6320822514ca))) (q (q (w 0x584048803d0c2d 0x1f8400882250496 0x1f4699403d8fe6 0xf402f880680fb) (w 0x1acc008887b00ea 0x40943f987e10fee 0x12a01ecc750852 0x38b45e98fa51fee)) (q (w 0x1f1403e803d05d6 0x1fcc3fb87f90fc2 0x1acc8f48c75005a 0x19d40338881204a) (w 0x223c84f84290022 0xcc30688891106 0x26e400d838d044a 0xce44788830ee6))))) (q (q (q (q (w 0x206a01ec02d0035 0x2d6a02fd27b0402 0x291a033c3611d76 0x1c44088890aaa) (w 0x1d6441801b0066 0x22244dc8011003d 0xcc00388811106 0x1c0400d838d150a)) (q (w 0x13fc90c401180ea 0xfec62c8398803f 0x2e4406880f186a 0xe6c00a8821103a) (w 0xdc85a817a802b 0x19e461680810bd2 0x1acc35c86d51cf2 0x192408d8e871826))) (q (q (w 0x3efc1cd80150a1e 0x7c008819506c2 0x220c440842901de 0x1c23b8a851112) (w 0xe3400d8033000a 0x5626c88da8023 0x301c17b81210509 0x7e39982a1044e)) (q (w 0x6c91e8b730499 0xde4ff89088067 0x1d62f286a30bcd 0xca00ac015122d) (w 0x2582019c67500de 0x3642358d670426 0x61c34a8faf0016 0x187c7b18e85086a)))) (q (q (q (w 0x1c7c2d68711174a 0x28a47fc406f8306 0x1f626084691f9a 0x2d0c4f485eb13a1) (w 0xd9c803849b211a 0x6c42f83610c1a 0x2160cb8d488103 0xbf452a886102f9)) (q (w 0x28cc22180c30fd2 0x352400880850e66 0x2a541b18abc810f 0x17407085491302) (w 0xa8415988751ef6 0x220443c8a33056a 0x21c447800704e2 0x4404288870036))) (q (q (w 0x11a43888562810f 0x21d40f582b50982 0x6c003888f0e66 0x35c316902e8123) (w 0x97452a88610ad2 0x89422182fd12a2 0x223c3998d49162e 0x222400d8881000e)) (q (w 0x7bc056c011010a 0x128205cc01b071a 0x12542a4845b01c2 0x1c7c388834b0086) (w 0x10e549852f04c6 0x1e2c06cc0e11d61 0x4063d187310dae 0x170402e86db01b1))))))) (q (q (q (q (q (q (w 0x1d5c15a824510ea 0x10c44286430202 0x9c43d188791ef6 0x21fc05c888f0e3e) (w 0x21c05780ad00e2 0xe345428011010a 0x10e44388890036 0x176409812700d5)) (q (w 0xa647db811d0631 0x2624430805d205e 0x89452082eb1c5a 0x4ac34c83c880bb) (w 0x3d8c3858a830526 0x60c39285ad0c3e 0x1f4735887480d7 0x1f600d8007111e))) (q (q (w 0x934111815700d5 0x1ae00d80070492 0x21e36b873912e9 0xa9c178897b0ee9) (w 0x15f47b1867300d6 0x6c003888f0e4a 0x21ec446807d10fe 0x1ae00888870086)) (q (w 0x2724242874f1005 0x3fec1978f1508be 0x2a142be806b110a 0x1c4478889071a) (w 0x223403e887f0036 0x44443804310f6 0x108c194839680d7 0x1de439c856913d2)))) (q (q (q (w 0x403417889890eea 0x4ac3398359039e 0x16b430f8f631d0a 0x1c94444838d150a) (w 0x60c00d8007111e 0x10c43d807d10fe 0x3552056c011110e 0x15a402f84230d5a)) (q (w 0x283a05cc1fb0ac2 0x6c60387770e72 0x40c407440d985e2 0x262406c80b9062e) (w 0x2b4442832f05e2 0x21fc03580b50176 0x223402e887900fa 0xe3454280110afa))) (q (q (w 0x2224021887b110e 0x6c4408007111e 0x1ae178874a80bb 0x2204003888f00ba) (w 0x17600d804310f6 0x221432492ab0665 0x20a41728aa110f2 0x1ccc12b8c0f1fce)) (q (w 0x221c1c68a850e96 0x2234154801b1112 0x10c43d805d0756 0xf9483682d480fb) (w 0x1c4426785d30c82 0xc444285ad0c3e 0x489c2d98157002e 0xaa4443888914c6))))) (q (q (q (q (w 0x2212018c3ab111a 0x19043218157099e 0x2b6154911f049a 0x1bc3398e3110d1) (w 0x1c7c444838d1ec6 0x1ad420d859e80df 0x19cc95c40b98d66 0x41b439887350172)) (q (w 0x190c5aa82dd0656 0x2bc0378885148a 0xc443c8093015a 0xaa403e888f0e3e) (w 0xeac038888d10fe 0x10c43d805d0932 0xe345428011110e 0x454a018c8890036))) (q (q (w 0x21fc0258e6b017a 0x1b5c39c87e10ad2 0x121c3f989f70982 0x38b405191e920e2) (w 0x15f41128d0905d6 0x44042887b201a 0x223c33a838d150a 0x222400d8881000e)) (q (w 0x39c25940438062 0x1d2025c7291f9a 0x19d436c86dd05fe 0x432c043896680bb) (w 0xcc02e8a2d05e2 0x21443d900d0afa 0x1c4478675150a 0x1aea019c8890036)))) (q (q (q (w 0xec35187cb229a 0x145c81d85610ad2 0x2f417890cb1312 0x12c43f8033016a) (w 0x2234442804310f2 0x44042887b201a 0x2204003888f0cea 0x22241c68a850062)) (q (w 0x41f443f40338036 0x130436b8739103a 0x342405190710fee 0x362433a900d044a) (w 0xee00d8007111e 0x3b9423e89bd10fd 0x40c439886d70c82 0x1294678838f00f2))) (q (q (w 0x1aec0ea82ff21ca 0x353401d8075039e 0xcc6c485a917fa 0x214446887b201a) (w 0xe3454280110afa 0x2204003888f0cea 0xce01888890036 0x33748198b170865)) (q (w 0x2a140198d330e66 0x1c4478675071a 0xc4444801b1102 0x43425189b88067) (w 0x3bc1b0838d150a 0x6c01888890a3a 0x384033403b8066 0x443d180439ef6)))))) (q (q (q (q (q (w 0x3f0c00d838d150a 0xec44780330062 0x26e4154806c8023 0x3bc1c68a850022) (w 0x6c01888890a3a 0x12406f40118066 0x14c47e6870d1bba 0x1eac025803f0926)) (q (w 0x11a42608011071a 0x1b4c3a190e68063 0x23467a90e91a72 0x1eac79b85311f9a) (w 0x18041c6820f0e1a 0x1eac3c7828c8067 0x208c1df90ec8077 0x364c0394049903e))) (q (q (w 0x253a025c7b50da2 0x304a02ec9d1094e 0x1a92036d01523a6 0x1b4c2038dcf00ca) (w 0x1c3431886570d96 0x1be3188a0c80cb 0x301c279856900d9 0x544557406d8542)) (q (w 0x1ea446940738f6a 0x32ac683881c80eb 0x4fc03cd08b17ca 0xf2202bc0570fee) (w 0x14ec294817524d6 0x73c17d8eab04b6 0xea402b407d8e1a 0x894312888d00fa)))) (q (q (q (w 0x9c4003888f10f2 0x257400d801110f6 0x21e400d8007111e 0x221c440887b04e2) (w 0x1cc51a887480af 0x21e402b8883010a 0x44440887b04e2 0xc9416f805c80af)) (q (w 0x1ccc044844302a2 0x21407b87b510be 0x15c43f802d1106 0xa5c10e86a7071a) (w 0x1c44788791466 0x44440887b04e2 0x40bc71440578036 0x30c3f081610002))) (q (q (w 0x223442f87330886 0x277c0ab884f1466 0x1c44788870022 0x17643c801b1102) (w 0x21e51981b913bd 0x2260ab884f1119 0x9c443c808700ad 0xc3c103405790f6)) (q (w 0x52403c40a38036 0x2e63b9888e80f3 0x16fa030c0610035 0xcbc36d8bcf1da6) (w 0x21fc01d88851ff6 0xe343d5911b0062 0x49ac00d80070e4a 0xc600886250306))))) (q (q (q (q (w 0xc4030c0611105 0x1ac4474031861e 0x223205dc01b000e 0x28c43c80bb0062) (w 0x11c45404031910e 0x5b485881af001a 0x2234427870b14da 0x189402e80510176)) (q (w 0x13a42d686110c26 0x6c1c680570062 0x221c44087250022 0x423404488848063) (w 0xa940089077049a 0x223c44380570062 0xc600d8881000e 0x184495885291d55))) (q (q (w 0x189427a85ad0cae 0x96a028c70d0e4a 0xea411282fd0596 0x214441803d00fa) (w 0x894312838d111a 0x9c4003888f10f2 0x15e00d8011110e 0x6c003888f12ba)) (q (w 0x220443d827110f2 0x13cc430819a80bb 0x262c8f183d7206a 0x22144a882fd14ca) (w 0x24415a80b72206 0x220c03984c110ea 0x110c01880af00ba 0x1c44780570e66)))) (q (q (q (w 0x21ec13888790036 0x45202ec0111102 0x15416f839d0312 0x443da838d10c2) (w 0x1f241a78a5480ab 0x115443480551ea6 0x2d405e804b082e 0x21fc01681eb1106)) (q (w 0x15c399844300ba 0x8740188625071a 0x9c4003888f10f2 0x44443888110f6) (w 0x144106404b8036 0x25402440518f5a 0x1fcc0d388250dc2 0x11dc29281af04fa))) (q (q (w 0x9f425340498d4e 0xb7c0d789d1129e 0xaf43da818900f6 0x12401681eb1106) (w 0xe3422187df10aa 0x89401886250d4e 0x16b4308827110f2 0x14444687330e4a)) (q (w 0x1c4478011110e 0x13a4309801b1102 0x21ec1c6801b0096 0x21d419388008093) (w 0x56c53282b110ee 0x1444418885007a 0x8a444680850f5a 0x21e4003888f071a)))))))) (q (q (q (q (q (q (q (w 0x12e00d801104e2 0x13a402882291119 0x9c443c80490096 0x221c008838d10f6) (w 0x6c4408007111e 0x220a024c031015e 0x223c5c1804b8ee6 0xc40578881000e)) (q (w 0x2752028c01b0092 0x1561758e2f1c36 0x60c935843f0791 0x1b54122805510f2) (w 0x197c2df85c7035e 0x473c3b687690c82 0x221419789f914ee 0x220c01d87ab0a72))) (q (q (w 0x14443f802d03d6 0x1c940088625071a 0x1c4478031110e 0xc600d80491102) (w 0x223c018806b1119 0x6c0248881000e 0xa942f88e208063 0xb401d888280ab)) (q (w 0x2204443801100a2 0x6c1c6803109d2 0xb944e089a880a3 0xaa44c5874b05de) (w 0x1a9c028888d0e66 0x12401880110c26 0x6c4408007111e 0x2234019803a80a3)))) (q (q (q (w 0xbc47ad874b1106 0xc42748051054a 0x2204003888f0092 0x221c008838d0036) (w 0xce4dc82410063 0x105c7c48e671105 0x3dec3658ec70aba 0x1a2420187a11536)) (q (w 0x21ec10e83ab0c4a 0xe3400888870932 0xcc447403b8062 0x2de444640338076) (w 0xee01880330756 0xce01888410065 0x18940c180930099 0x21e2024c6890e3e))) (q (q (w 0xec44780490066 0xc424c83ab111a 0x441c6801b110e 0x4403288848063) (w 0x112019c0310bb2 0x2f4c33f85e3133e 0xbf45fa855b14aa 0x1eb410e80330752)) (q (w 0x220c01e8011111a 0x214018860d071a 0x2204003888f10f6 0x592019c9b90036) (w 0xee00d8881000e 0x218433f913311c9 0xc9443f82df13a2 0x21d414b807302a2))))) (q (q (q (q (w 0x217c51a8a330fe6 0x6c003888f1efa 0x1f22022c0110f6a 0x21d405b80b101f6) (w 0x4400d860d00e6 0x126c33f8d248093 0x33f41b291e918a2 0x21fc05a80bd20aa)) (q (w 0x1fdc3f987f90092 0x223c7be80110d4e 0x12600d860d000e 0xa847db812d04b9) (w 0x11402482f51616 0x1c447803b1106 0x4443d821d1102 0x6c01882250066))) (q (q (w 0xee05180339372 0x14c47e684c10115 0xfe3868b83007e 0xc42ec801100c2) (w 0x452022c729111a 0x12600889c90de6 0x311c14281210631 0x23943e487f32072)) (q (w 0x1b5c04a839706ca 0xf5c5e781cf0dbe 0xa5c53b907d185e 0x190467c876909ca) (w 0x181c3e8832f1afe 0x32c29c88850b52 0x220c3d5804910ea 0x21e4022887f005a)))) (q (q (q (w 0x1a9c1c6888d0076 0x2204003888f0022 0x6c018860d0066 0x27a42c08c5a8077) (w 0x1ccc7ff84ff191e 0x39ac0368208808b 0x262c1eb847705e2 0x223c39989a90552)) (q (w 0x1392026c01b000e 0x16a41978d7f1876 0x21fc83191ab0ebe 0x26a41eb8045009a) (w 0x20fc39982a91316 0x4435380330076 0x1c44780310c1a 0x370a019c01b1102))) (q (q (w 0x43c36582bf0d26 0x18c432b806f133a 0x8740ab815b110a 0x221201dc0110f5a) (w 0x29940de8065186e 0x1c01885d90022 0x26e4019801b1102 0x1eb4441803d0076)) (q (w 0x22041c6888d010a 0x4443d821d0066 0xf611489b88077 0x2204003888f0076) (w 0x12a01dc0330036 0x1ca42ec8011007e 0xc4019805510f2 0x6c003888f0076)))))) (q (q (q (q (q (w 0x56c754403f9102 0x12443a80cb110a 0x21fc01688830f56 0x2204008838d007e) (w 0xc4306803b0066 0xbc40db402d8036 0xec016888d0e66 0x2204003888f0066)) (q (w 0xcb41ba402d8036 0x401c1b0849b06ce 0x3bc4dc801b0c1a 0xc4306802d017e) (w 0x10c01640338036 0x1e8400d80310c1a 0xcc44789b90022 0x3bc01e803390f6))) (q (q (w 0x6c018860d017e 0xff44a4403b805a 0x1b5436b8edb1e0e 0x3a7c19b815903fa) (w 0x2d140438a6501b6 0x6c3068361044a 0x19c4dc803d8566 0xec44787a112ae)) (q (w 0x4443d80330362 0xc430680bf01de 0x1ffa019c02d0036 0xc5c28087c5028e) (w 0x39d412a8be11532 0x34245319227002e 0x183405f8225168a 0x20a01dc2a90036)))) (q (q (q (w 0x20740229039218e 0x401c4c5883f0102 0x2fc1b083670936 0xfe154801b0c1a) (w 0x3c4456581fd0221 0x183405f836116b6 0x4445e240438036 0xd8458082490093)) (q (w 0x12e00d860d017e 0xeec4b18049202d 0x6c30680bf06c2 0x126021804b011e) (w 0x124378802f1949 0x25dc16283c90d1e 0x18341b0804b015e 0xbe02187110036))) (q (q (w 0x108428790a1072d 0x21fc01788848087 0x223c01d88790126 0x8c00886a7007e) (w 0x15f426d8077061e 0x10c24c838d0e56 0x2fc07780330552 0xc4306802d06c2)) (q (w 0x45a4124402f8036 0x1b7c2328c511bc2 0xbc08c894916b6 0xaa41b080770086) (w 0x2fc0778033007e 0xc4016801b0c1a 0x25b2017c0110d4e 0x15b47f883c90ce6))))) (q (q (q (q (w 0x18c408b8b870a92 0x47543c440438f3e 0x371c56e867302ea 0x19c06a8043110a) (w 0xbc441879f03ea 0x24c01f888f0e46 0x44353803b10f2 0x183401680bf01de)) (q (w 0xbe019801b0062 0x183405f801301dd 0x6c019802d0062 0x20408180828027) (w 0x183405f8367200e 0xcda01dc2a90036 0xd84112803d1cf2 0x221436b9066807b))) (q (q (w 0x7d42a480431292 0xf443c8093170e 0x220c01d888f0f3e 0xbc0d88ccf0026) (w 0xb405f80ef0066 0x4400d80310c1a 0x4e00a890c8023 0x563228cc70d65)) (q (w 0xb65d292810019 0x18ac0318451108d 0x16b4954802c805f 0xc46d889fa8063) (w 0x2ca018c62b0b5a 0x45841bf89fb2056 0xe401b40338306 0x4e47f801300e2)))) (q (q (q (w 0x374a01bc0051215 0x163a01dc1570c6e 0x310201ec5511362 0x2cba01fcab30c9a) (w 0x33748198b170866 0x1ccc00d86750c12 0x1260a880fc8087 0x1bfc0068ecd0081)) (q (w 0xd1424a92811e96 0x15b492e40418e22 0x338c690404b8266 0x13631e801d1806) (w 0x20ba028c0a91315 0x6c003888f05e2 0x140c00f8b4280ab 0x262c5cd89d10a2a))) (q (q (w 0x1542d486050c9e 0x21f4178809d10fe 0x6c003888f0022 0xb3c1a19288803f) (w 0x156263863d00c6 0x221402a898f10d1 0x222402882f1003e 0x223c008887d013a)) (q (w 0x43fa00fc01b000e 0x1563da81510e3a 0x223c028801f10f6 0x131c04e801b000e) (w 0x4443e8889089e 0x21ec02a8874803f 0x113c00f82a9056a 0x2224008887d098e))))))) (q (q (q (q (q (q (w 0x6c0039216803f 0x21e2028c01f1106 0x1c447827112ba 0x21ec00f88830036) (w 0x21ea00fc88100a2 0x6c003888f11f2 0x27cc3b683c880a3 0x1eac644853914ee)) (q (w 0x21d4153805080ab 0x21ec0fb820b00aa 0x18f404284c701a2 0x146446801110fa) (w 0x6c0038f5b111d 0x222400f80511106 0x373c04b40559102 0x130c3868c691442))) (q (q (w 0x15e234801110fa 0x5e453283a91905 0x3f2c05b80b102ee 0x48c02b88871466) (w 0x4443a917710fe 0x1c44782fd0ab6 0x47441e4405d8036 0x1c3429f898d1d56)) (q (w 0x4212032cef10f5a 0xea45fa905502b6 0x3f2c4308a3314ca 0x4164442806510fe) (w 0x156c17e805d059a 0x87413887ad10f2 0x1c447805510f6 0x4443e863d0036)))) (q (q (q (w 0x7c0288883111a 0x1fca02ac8811112 0x5dc4bf89c701ba 0x21fc02b88871f96) (w 0x8942ad82fd22ee 0x1eb482c8879110a 0xac443d821d04e2 0x21f443a829f054e)) (q (w 0x6c003888f0022 0x7c0288883111a 0x15414b88811112 0x176028806080af) (w 0x1f2c302867f21f1 0x2f4c06b81db1ea6 0x25fc3e88bf512b2 0x21fc17e8fcb10c2))) (q (q (w 0x41640328879110a 0x17443d821d04e2 0x15414b80570ab6 0x7c44680511106) (w 0x4443e88890c7a 0x6c4408007111e 0x1c590888e803f 0x27443f88750036)) (q (w 0x146008887d1102 0x1440428e6b10f5 0x21d400d8007111e 0x46a44db40519102) (w 0x1c44780511106 0x15644088750036 0x79a02bc92910f1 0x245202ec01b000e))))) (q (q (q (q (w 0x1746348887168e 0x21fc261805510f2 0x1a9c008887d22ee 0x220c2ad8875003e) (w 0x2204003888f00a2 0x15c4df40518036 0x211c0798471167a 0x18ac79f837b1d22)) (q (w 0x131c00d8007111e 0x156440801110fa 0x1a8c1178c7310d1 0x432c81d85170a92) (w 0x21ec178900d1312 0x245444680850a72 0x221c5a386750086 0x4443e84c700aa))) (q (q (w 0x6c4408007111e 0x10e028801f0d4e 0x17e43398ce91371 0x10c44188790306) (w 0x18ac00d8007111e 0x4443e888106f6 0x3f2c0ba80c080a3 0x18ac1bd805105fa)) (q (w 0x220c2ad801110fa 0x2204003888f0086 0xbc456a40518036 0x156c028888713ee) (w 0x1c44780431106 0x7e00f801b1102 0x3cc72d8b7d1089 0x257a021c4cd0c7a)))) (q (q (q (w 0x21a4034806302e6 0x4e40a08ee50226 0xc6469080eb014a 0x458413682f10552) (w 0x60c049823910f6 0x2d2443c82710e4e 0x7402180090016 0x4443e88830136)) (q (w 0xd4446801b0932 0x38407a4009803e 0x242a98ae510f2 0x7c008887d0c7a) (w 0x87c50181528013 0x10c67183c90a46 0x1e7c2ed8b1b099a 0x2e00e863d1092))) (q (q (w 0x223413880330045 0xd4002800b1106 0x7c00d801110fa 0x21ec7ca80028067) (w 0x1d142bc4003844a 0x8747bd8c972172 0xcc43c80030f42 0x11dc091800b1106)) (q (w 0x2234004888f000a 0x7c00d85d9006a 0xe008887d0c7a 0x1c407782711769) (w 0x2d2443c40098036 0x220c03880ef0012 0x338c02540098036 0x74004888f009a)))))) (q (q (q (q (q (w 0x26c22784cd0072 0x7c24c801b1106 0xc008887d0c7a 0xaa4022898a8013) (w 0x2e142ef8ded136e 0x9407785a90e66 0x221c00884770246 0x7c2a9801b0006)) (q (w 0x117445a40338012 0x19aa01ac12f017e 0x16a443c9041044a 0x48c019873306ce) (w 0x154c01a887f01de 0x2400188870022 0x3082019c01b003e 0x24cc18e8c650a1e))) (q (q (w 0x51474d8d65007a 0x1a9c008887b0552 0xc44380250012 0x223c002847701de) (w 0xd600f801b0066 0xf44f4404384e2 0x4e41cf8933084e 0x2aa47ba832510d2)) (q (w 0xd43d0821d1ef6 0x21e4511893b10ea 0x3bc2d4864f0086 0x11dc091801d004a) (w 0x24019888f000a 0x21f431e8003110e 0xe00d801f0022 0x1c44954818b13e1)))) (q (q (q (w 0x3eb47428ba514f2 0x26393862b0b5a 0x190c7f382a91371 0xe43b78009110a) (w 0x3bc12984990136 0x222400d801f00e2 0x26008887d0006 0x42c69080310821)) (q (w 0x6c04d81830c56 0x4443e801f0932 0x42c43d8d21014e 0x60c004888f04e2) (w 0x133400188890c56 0x4443e84990136 0x7c00d807101de 0x190c00c82dc8013))) (q (q (w 0x387407940198552 0x3ab474880af0772 0x64442834514f2 0x26c26680031112) (w 0x3bc008887d0932 0x7600d801f00e2 0xc0048b47136e 0x644db40258036)) (q (w 0x2d1c0128637110a 0x133400188890012 0x4443e84990136 0x7c00d807101de) (w 0x3a0c01684108013 0x1c4452f8e910a5e 0x13342d6834514f2 0x7c24c809b0072))))) (q (q (q (q (w 0x4443e862b0036 0x54407e8210804b 0x7415a887b10ea 0x944428a07134e) (w 0x133400188890c56 0x4443e84990136 0x7c00d807101de 0x14d2012c00910f2)) (q (w 0x452c11490472066 0x337439986751a66 0x894441807101de 0x104444240318036) (w 0xad495189a709f6 0x21ec07e815110ea 0x126404d84cd003a 0x1c4077801110fa))) (q (q (w 0x6c5a38031111e 0x2443c8025110e 0x7c00188891106 0x21ec0248874803b) (w 0x22144d38019056a 0xc4447801d0c6e 0x21e40128887168e 0x1c426680ef0012)) (q (w 0x4443e88830136 0x222400d801f0932 0x16c25e40098006 0xfa42b38875005a) (w 0x173452f8ecd0c82 0xc2d683450e22 0x21f4315874d0012 0x152461540198022)))) (q (q (q (w 0x1b5c287892f1f02 0x26a486b8d450e62 0x223c138887b015a 0x1d342be802115ca) (w 0x11dc008887d0c56 0x22243218ccb140e 0x221400d801f0006 0x260200ec0090032)) (q (w 0x8942aa858315e6 0x483c80a801d10f2 0x222400c88850c86 0x176400f80090006) (w 0x21fc23a888e8033 0x6c0048019000a 0x161c3398ace8033 0x143c21280151566))) (q (q (w 0x1704665815d178e 0x442d4864324aa 0x56391801b0042 0x435c80b86410075) (w 0x2bc1e7804109f6 0x21ec01182a91d5a 0x18dc39180210e9a 0x223c00a8885068a)) (q (w 0x245a381951d7e 0x64443851d10fe 0xc444801b003e 0x56138801110fa) (w 0x46c28784250191 0x43f480a8ccb13d2 0x6542d48c3f0c86 0x1b0c3ae401d9112))))))))) (q (q (q (q (q (q (q (w 0x55c00b90fd1492 0x28cc5328129015e 0x21f41a28637044a 0x7444287110022) (w 0x245a3801510f2 0x64443851d10fe 0xc444801b003e 0x178c36b90368023)) (q (w 0x2d9459984a102ee 0xa8407085550b06 0x5443c80110566 0x644438b47032a) (w 0x7c00480031112 0x4bc07740038036 0x6c00f80030013 0xc4c23882688007))) (q (q (w 0x46263872509a6 0x10f42b981e31b65 0x372a00ac79f0262 0x38a00bc00305a6) (w 0x2e540d780198006 0x358427a8611127a 0xc38987250b5a 0x760018f788037)) (q (w 0x130c31b837d013d 0x7e0018345018e 0x1e447481a90635 0x21d407f82eb0e2e) (w 0x418444386f5002e 0x18c400d8dfd1106 0x223c0b5808d0cae 0x220400f887d000e)))) (q (q (q (w 0x18ba00bc0030072 0x19d41758f4301aa 0x1c5c84591828037 0x3e945e9802910ea) (w 0x222439588830f76 0x1c447887b05d6 0x8600180391102 0x6c6f78725110d)) (q (w 0x14c426080cf0142 0x11a443d80211706 0xe44408007111e 0x2a147bc80031112) (w 0x220400f887d002e 0x1784001888d0072 0xc09b40178006 0x860018a7a803f))) (q (q (w 0x5e00b80239116 0x96001816b20b9 0x5c44189ef0189 0xbac3b980031102) (w 0x3cac0018f7910f6 0x13347488a148053 0xc1a2863714f2 0x133c02985d2805b)) (q (w 0x5c3a687130c3e 0x220a018c00302d6 0x223c00388812086 0xc07f888b0052) (w 0xb6016887c8067 0x18c400a8e65110d 0xd60038881005a 0x223c0038e651101))))) (q (q (q (q (w 0x61402c81a0800f 0x10b40e0817110d2 0x19041f2866f1056 0x187c2678031126e) (w 0x2a1400388870b5a 0x5ac3a680351112 0x5c447802d071a 0xa401980ff0006)) (q (w 0x21e2003c0031116 0x840038017803e 0xa60558a30800f 0x1c44580050171) (w 0xc014898a805b 0xc600180fe8053 0x21fa016c021005a 0x10f40274033800e))) (q (q (w 0x220c3d580252236 0x942012c003005a 0xc06640358006 0xf6001815e8077) (w 0x1c3a020c0030e11 0xc38a40438006 0x1260018712808b 0x2982025c00305a5)) (q (w 0xc685404d8006 0x1460018d68809f 0x27ba029c00305a1 0xc68d40558006) (w 0x16600188ae80af 0x5aa02dc003126d 0xc40a405d8006 0xe001833c80c3)))) (q (q (q (w 0x18e44680251111 0x41b2012c0251119 0x145428191331902 0x1a0433f81b70052) (w 0x223c39985b113a2 0x1741758007000a 0x37ec4458005111e 0x18c401688830092)) (q (w 0xc40198063000e 0x220403880228053 0xcc01688830052 0x73c0d740299112) (w 0xb444140198032 0xa7415684a6805b 0x18e417894f13a2 0xf2428a801913d1))) (q (q (w 0xff45188fdf20da 0x6dc4eb86410cb2 0x12417589d100b2 0x13d4399802b0b5a) (w 0x223c44080310e4a 0x1864445801500e2 0xcc0128887004e 0x21e4444802d0052)) (q (w 0x221c5a3801a802b 0x543538031098e 0x425423e4019805a 0x108c194884d0d66) (w 0xd740bb89e90f86 0x40ec28b86d70e72 0x31d4175848912ce 0x16c443e887b0cea)))))) (q (q (q (q (q (w 0x6428f802d01ca 0xcc00a86a7111a 0x88c01a4019910e 0x5d40c08a41009a) (w 0x3c00186730bee 0xa4c193835310f6 0x4430f805b1d7a 0x12400c85ad0e4a)) (q (w 0x1dbc00a86a7000e 0xb444680e500ba 0x499c001c0230066 0x3e00a88870cea) (w 0x3e340d8867d1085 0x18544e28a311fce 0xc432083e50cde 0x173c43f887d1116))) (q (q (w 0x16b4008861f00b6 0xc3a68733001e 0x5435380070092 0xb4010805d0ede) (w 0x117c07884ec8007 0x3e39c85610a0a 0xb40ec800701f1 0x1dbc15b40118006)) (q (w 0x8400880070006 0x4601b89068007 0xc0038005111d 0xc42001c0211116) (w 0xc43c400785d2 0x1dcc43d4003803e 0x1e044ea40159106 0x5600e80148033)))) (q (q (q (w 0x1d200ec1810c45 0x244454025803e 0xa60018884804f 0x2aba015c04101a5) (w 0x1eac09a849315da 0x181401f402d9112 0xd602a88808067 0x5401a82eb0189)) (q (w 0x94c175802d111a 0x221a016c017002a 0xf2430882c3024a 0x14c42586ed0c82) (w 0x144030804f1402 0xd63d585390096 0xde3d58c891569 0x13ac02b8c1f14b9))) (q (q (w 0xfe2d48c4119f2 0x14c88d85972301 0x221c392862513f2 0x131c43e832f007e) (w 0x81403f8153006e 0x1fcc3f787e10ffa 0xa5c155829b0eda 0x1c4a381f71802)) (q (w 0x21d43d5830f001e 0xa44468889006a 0x1e016887f002a 0xdec00e80ed00a5) (w 0x20ec3d584c7089e 0x1c300888909d2 0xc446802d002a 0x27a2003c0171102))))) (q (q (q (q (w 0xff42b080630066 0x292c4e8894f182e 0x1ccc8338c5b05e2 0xcc145400f8052) (w 0x3c093866704ba 0x275c175873320ce 0x5c003800f8052 0x2224015888a800f)) (q (w 0x1e00a80071102 0x146c43f805510e9 0x543268a310a2a 0x1e0038030802f) (w 0xc400f800f10f1 0x1d2003c0070012 0x222a004c49916f2 0x4c4464007800e))) (q (q (w 0x1a007c4990afa 0xbc44340078042 0x183c5d4801b10d2 0x22144458879098e) (w 0xc00380151102 0x35c02f8e148027 0x1bbc36386ad01aa 0xcbc30782f11496)) (q (w 0x221c39280070cf6 0x1b7411591dc8037 0x158400d81271c5a 0x27544b3867b0a92) (w 0xcbc3b58f3920e2 0x154025853910fe 0x21e443a887d0c1e 0x5444088851116)))) (q (q (q (w 0xbc44468043000e 0x12ba00dc0030026 0xf2c00c401d8006 0x3cdc19383550ed6) (w 0x10c00a85311f9a 0x42424040198006 0x1e044ac402b88fa 0x21fc197802b1e2a)) (q (w 0xa6c0fd87f90032 0x2e6c7e382970556 0x2214445887d0c1e 0xbc40038015003a) (w 0x6c43c8003027a 0x3ef2009c88d0026 0x19f433d829d055a 0x27147f38017129e))) (q (q (w 0x222c321860f1462 0x21e41758881110a 0x7c00180070026 0xf2009c0310042) (w 0x4a00bc7c30fba 0x4c00a800f12f2 0x3e0098499004a 0x5c36e80010e59)) (q (w 0x3d1c5598c430b7e 0x253c14e82ad0cfa 0x183c5188fe713a2 0x37dc39980130c86) (w 0xa4175800f000e 0xc400f80130012 0x234479580128003 0x600f80010042))))))) (q (q (q (q (w 0x401180471101 0x2222004c027000f 0x223c1938bbb181a 0x2784162848f0792) (w 0x410c44184cd0a66 0xec02280090b52 0xa430280bf0022 0x399443e8001000e)) (q (w 0xba4062400f800e 0x8c43c8009001e 0x44474009803e 0x3cc1bc800c8003) (w 0x6741628a3f0d9a 0x221c43a862b0076 0x410c44184cd008a 0x21a2006c0050012))) (q (q (w 0x291461283270132 0x220c266800b1112 0x24443862b00ee 0xe4446800d055e) (w 0x1c43c8003000a 0x36ac44440098002 0x31cc555813910d2 0x33cc4f48f8519de)) (q (w 0x15242b2855f20ce 0x3a544b886dd0456 0x11dc07082e910ca 0x14cc4428039111a) (w 0x220c001800510ea 0x1c274887d2086 0x21e400180090002 0x1c01c888d177e)))) (w 0x222c43c8001000a 0x188021003e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h28 h44 h58 h59 h64 h76 h79 h92 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u84 := (R (R (R Z3922 u12 12) u20 20) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2716672 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3551,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1202,(R Z1983 u167 167),Z2647⟩,⟨⟨Z370,(R (R Z3930 u12 12) u76 76),Z370,Z370⟩,(R u21 Z1452 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2824⟩,⟨⟨Z683,Z4116,Z683,Z683⟩,Z1583,Z2333,(R u121 Z2945 121)⟩,⟨(R u84 Z969 84),Z1808,Z2439,Z3247⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1228,Z2022,Z2678⟩,⟨⟨(R u65 Z440 65),Z3954,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1507,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z2855 u117 117)⟩,⟨⟨(R u15 Z728 15),Z4138,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u92 Z1644 92),Z2354,(R u121 Z3037 121)⟩,⟨(R u84 Z1038 84),Z1846,Z2485,Z3299⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1293,Z2047,Z2753⟩,⟨⟨(R Z481 u12 12),Z4050,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1532,Z2250,Z2897⟩,⟨⟨(R u15 Z785 15),Z4166,(R u15 Z785 15),(R u15 Z785 15)⟩,Z1749,Z2375,(R u121 Z3137 121)⟩,⟨(R u85 Z1106 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2563 u58 58) u178 178),Z3318⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3866,(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z2074 57),Z2795⟩,⟨⟨(R u15 Z531 15),Z4072,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1554,(R u37 Z2278 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z906 u17 17) u20 20),Z1773,(R u15 Z2398 15),Z3204⟩,⟨(R Z1154 u151 151),(R u101 Z1935 101),Z2610,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3604,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z1214 84),(R u101 Z1988 101),Z2652⟩,⟨⟨Z404,(R (R Z3936 u12 12) u76 76),Z404,Z404⟩,(R u85 Z1478 85),Z2147,Z2837⟩,⟨⟨Z690,Z4122,Z690,Z690⟩,Z1597,Z2340,(R u121 Z2976 121)⟩,⟨Z981,(R Z1815 u97 97),(R (R Z2457 u44 44) u176 176),Z3259⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1245 57),Z2028,(R u84 Z2682 84)⟩,⟨⟨(R u65 Z449 65),Z3960,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1513,Z2201,Z2862⟩,⟨⟨(R u15 Z734 15),Z4144,(R u15 Z734 15),(R u15 Z734 15)⟩,Z1723,Z2361,(R u121 Z3041 121)⟩,⟨(R u85 Z1060 85),Z1851,(R u57 Z2490 57),Z3303⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2051,Z2767⟩,⟨⟨Z502,Z4056,Z502,Z502⟩,Z1540,Z2255,Z2906⟩,⟨Z793,Z1754,Z2382,(R u121 Z3150 121)⟩,⟨(R u85 Z1111 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2579,Z3325⟩⟩,⟨⟨⟨Z287,(R (R Z3895 u12 12) u76 76),Z287,Z287⟩,(R u92 Z1375 92),(R u121 Z2093 121),Z2799⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4078,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,(R u15 Z1559 15),(R u37 Z2287 37),(R u121 Z2933 121)⟩,⟨(R u84 Z923 84),Z1783,(R u15 Z2402 15),Z3208⟩,⟨(R u85 Z1166 85),(R u101 Z1939 101),(R (R Z2618 u59 59) u179 179),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3639,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1219 84),(R u101 Z1998 101),Z2659⟩,⟨⟨(R u1 Z411 1),Z3944,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1487 85),Z2166,Z2841⟩,⟨⟨Z709,Z4126,Z709,Z709⟩,Z1609,Z2344,(R u121 Z2980 121)⟩,⟨(R u92 (R u84 Z1017 84) 92),Z1821,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3263⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3697,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u121 Z1265 121),Z2033,(R u84 Z2686 84)⟩,⟨⟨Z465,Z4039,Z465,Z465⟩,Z1517,Z2214,Z2875⟩,⟨⟨(R u15 Z743 15),Z4150,(R u15 Z743 15),(R u15 Z743 15)⟩,Z1727,Z2367,Z3105⟩,⟨Z1076,Z1866,Z2541,Z3307⟩⟩,⟨⟨⟨Z139,Z3816,Z139,Z139⟩,Z1339,Z2055,(R Z2776 u53 53)⟩,⟨⟨(R Z506 u76 76),Z4062,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1544,Z2263,Z2910⟩,⟨Z819,Z1758,Z2387,Z3168⟩,⟨(R u21 Z1130 21),(R u37 Z1908 37),Z2590,Z3352⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3909,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 (R u84 Z1425 84) 92),(R u121 Z2106 121),(R Z2804 u117 117)⟩,⟨⟨(R u15 Z622 15),Z4106,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u15 Z1563 15),(R u101 Z2310 101),(R u121 Z2937 121)⟩,⟨Z929,(R Z1788 u33 33),Z2414,Z3231⟩,⟨(R u85 Z1170 85),(R u37 Z1959 37),Z2636,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3649,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1224,Z2016,Z2674⟩,⟨⟨(R u1 Z421 1),Z3950,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1501,Z2170,Z2851⟩,⟨⟨Z722,Z4132,Z722,Z722⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2348,(R u121 Z3027 121)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R (R Z1842 u44 44) u164 164),Z2478,Z3294⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3746,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1277 121),Z2043,Z2690⟩,⟨⟨Z477,Z4043,Z477,Z477⟩,Z1524,Z2219,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z777,Z4162,Z777,Z777⟩,Z1732,Z2371,(R u57 Z3117 57)⟩,⟨(R u21 Z1081 21),Z1870,Z2553,Z3314⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3823,(R u84 Z173 84),(R u84 Z173 84)⟩,Z1358,Z2060,Z2791⟩,⟨⟨(R u15 Z525 15),Z4068,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1548,(R Z2273 u76 76),(R u57 Z2925 57)⟩,⟨Z900,Z1765,(R u15 Z2391 15),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u21 Z1141 21),(R Z1931 u166 166),Z2594,Z3418⟩⟩,⟨⟨⟨Z336,(R (R Z3924 u12 12) u76 76),Z336,Z336⟩,(R u92 (R u84 Z1438 84) 92),Z2124,Z2813⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4112,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u15 Z1570 15),Z2325,(R u121 Z2941 121)⟩,⟨Z956,Z1798,(R Z2430 u79 79),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z1190,(R u37 Z1970 37),Z2643,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3557,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1203 u20 20),(R u101 Z1985 101),Z2648⟩,⟨⟨Z400,(R (R Z3931 u12 12) u76 76),Z400,Z400⟩,(R u21 Z1456 21),(R (R Z2142 u58 58) u170 170),(R Z2829 u53 53)⟩,⟨⟨Z684,Z4117,Z684,Z684⟩,Z1586,Z2335,(R u121 Z2973 121)⟩,⟨(R u84 Z971 84),Z1811,Z2444,Z3252⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1235,Z2023,Z2679⟩,⟨⟨(R u65 Z441 65),Z3957,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1510,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z2856 u117 117)⟩,⟨⟨(R u15 Z729 15),Z4139,(R u15 Z729 15),(R u15 Z729 15)⟩,(R u92 Z1651 92),Z2356,(R u121 Z3038 121)⟩,⟨(R u21 Z1044 21),Z1848,Z2486,Z3300⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1296,Z2048,Z2764⟩,⟨⟨Z491,Z4053,Z491,Z491⟩,Z1533,Z2251,Z2899⟩,⟨⟨(R u15 Z786 15),Z4167,(R u15 Z786 15),(R u15 Z786 15)⟩,Z1750,Z2377,(R u121 Z3138 121)⟩,⟨(R u85 Z1107 85),(R u101 Z1889 101),(R (R Z2565 u58 58) u178 178),Z3319⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3868,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u92 Z1369 92),(R u57 Z2076 57),Z2796⟩,⟨⟨Z532,Z4075,Z532,Z532⟩,(R u15 Z1556 15),(R u37 Z2281 37),(R u121 Z2930 121)⟩,⟨(R u84 Z920 84),Z1774,Z2399,Z3205⟩,⟨(R u85 Z1156 85),(R u101 Z1936 101),Z2613,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1215 84),(R u101 Z1995 101),Z2653⟩,⟨⟨Z405,(R (R Z3937 u12 12) u76 76),Z405,Z405⟩,(R u85 Z1481 85),Z2161,Z2838⟩,⟨⟨Z698,Z4123,Z698,Z698⟩,(R Z1600 u79 79),Z2341,(R u121 Z2977 121)⟩,⟨Z982,(R Z1817 u97 97),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3260⟩⟩,⟨⟨⟨Z87,Z3690,Z87,Z87⟩,(R u57 Z1248 57),Z2029,(R u84 Z2683 84)⟩,⟨⟨(R u65 Z450 65),Z4034,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1514,Z2203,Z2863⟩,⟨⟨(R u15 Z736 15),Z4145,(R u15 Z736 15),(R u15 Z736 15)⟩,Z1724,Z2362,Z3052⟩,⟨(R u85 Z1062 85),Z1855,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3304⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2052,Z2768⟩,⟨⟨Z503,Z4057,Z503,Z503⟩,Z1541,Z2257,Z2907⟩,⟨Z797,Z1755,Z2383,(R Z3155 u117 117)⟩,⟨(R u85 Z1112 85),Z1905,Z2586,Z3327⟩⟩,⟨⟨⟨Z288,Z3896,Z288,Z288⟩,(R u92 Z1376 92),(R u121 Z2096 121),(R Z2801 u117 117)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4103,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1560,(R u37 Z2290 37),(R u121 Z2934 121)⟩,⟨(R u84 Z924 84),Z1784,Z2409,Z3209⟩,⟨(R u85 Z1167 85),(R u101 Z1941 101),(R (R Z2619 u59 59) u179 179),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3641,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1220 84),(R u101 Z2000 101),Z2661⟩,⟨⟨(R u1 Z414 1),Z3945,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1490 85),Z2167,Z2842⟩,⟨⟨Z719,Z4129,Z719,Z719⟩,Z1614,Z2345,(R u121 Z2981 121)⟩,⟨(R u92 (R u84 Z1020 84) 92),Z1824,Z2465,Z3291⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3701,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1268 121),Z2034,Z2687⟩,⟨⟨Z466,Z4040,Z466,Z466⟩,Z1518,Z2215,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R (R u15 Z746 15) u143 143),Z4151,(R (R u15 Z746 15) u143 143),(R (R u15 Z746 15) u143 143)⟩,Z1728,Z2368,(R u57 Z3106 57)⟩,⟨(R u21 Z1077 21),Z1867,Z2547,Z3308⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,Z1341,Z2056,(R Z2777 u53 53)⟩,⟨⟨(R Z509 u76 76),Z4063,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1545,Z2266,Z2911⟩,⟨(R (R Z824 u76 76) u79 79),(R Z1760 u97 97),Z2388,Z3178⟩,⟨(R u21 Z1131 21),(R u37 Z1910 37),Z2591,Z3359⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3911,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 (R u84 Z1429 84) 92),(R u121 Z2109 121),Z2806⟩,⟨⟨Z650,Z4107,Z650,Z650⟩,(R u15 Z1565 15),(R u101 Z2311 101),(R u121 Z2938 121)⟩,⟨(R Z934 u81 81),(R Z1791 u33 33),Z2416,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u85 Z1171 85),(R u37 Z1960 37),Z2639,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3651,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1225 84),Z2017,Z2675⟩,⟨⟨(R Z429 u137 137),Z3951,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1503,Z2183,Z2852⟩,⟨⟨Z723,Z4133,Z723,Z723⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2349,(R u121 Z3028 121)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (R Z1843 u44 44) u164 164),Z2482,Z3295⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3747,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1280 121),Z2044,(R u84 Z2691 84)⟩,⟨⟨Z478,Z4046,Z478,Z478⟩,Z1525,Z2220,Z2888⟩,⟨⟨(R u15 Z779 15),Z4163,(R u15 Z779 15),(R u15 Z779 15)⟩,(R Z1734 u33 33),Z2372,(R u57 Z3118 57)⟩,⟨(R u21 Z1083 21),(R u37 Z1873 37),Z2557,Z3315⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3824,(R u84 Z177 84),(R u84 Z177 84)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2064,Z2792⟩,⟨⟨Z528,Z4069,Z528,Z528⟩,Z1549,(R Z2274 u76 76),(R u57 Z2926 57)⟩,⟨Z901,Z1770,(R u15 Z2392 15),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u21 Z1142 21),(R u101 Z1932 101),Z2600,Z3420⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u79 79),(R (R Z3925 u12 12) u76 76),(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u92 (R Z1443 u76 76) 92),Z2135,Z2814⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4113,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1571,Z2329,(R u121 Z2942 121)⟩,⟨(R (R Z957 u17 17) u20 20),Z1799,(R Z2432 u79 79),Z3241⟩,⟨Z1191,(R u37 Z1971 37),Z2644,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3598,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1205 u20 20),(R u101 Z1986 101),Z2649⟩,⟨⟨Z402,(R (R Z3932 u12 12) u76 76),Z402,Z402⟩,(R Z1470 u157 157),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2830 u53 53)⟩,⟨⟨Z685,Z4120,Z685,Z685⟩,Z1588,Z2336,(R u121 Z2974 121)⟩,⟨(R u84 Z972 84),(R Z1813 u97 97),Z2450,Z3257⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1239 57),Z2025,(R u84 Z2680 84)⟩,⟨⟨(R u65 Z443 65),Z3958,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1511,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z2858 u117 117)⟩,⟨⟨(R u15 Z730 15),Z4140,(R u15 Z730 15),(R u15 Z730 15)⟩,Z1656,Z2358,(R u121 Z3039 121)⟩,⟨(R u21 Z1050 21),Z1849,Z2487,Z3301⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1305,Z2049,Z2765⟩,⟨⟨Z492,Z4054,Z492,Z492⟩,Z1536,Z2252,Z2901⟩,⟨(R u15 Z787 15),Z1752,Z2379,(R u121 Z3143 121)⟩,⟨(R u85 Z1108 85),(R u101 Z1891 101),(R (R Z2566 u58 58) u178 178),Z3321⟩⟩,⟨⟨⟨Z284,Z3871,Z284,Z284⟩,(R u92 Z1372 92),(R u57 Z2080 57),Z2797⟩,⟨⟨Z554,Z4076,Z554,Z554⟩,Z1557,(R u37 Z2284 37),(R u121 Z2931 121)⟩,⟨(R u84 Z921 84),Z1775,(R u15 Z2400 15),Z3206⟩,⟨(R u85 Z1157 85),(R u101 Z1937 101),(R (R Z2615 u59 59) u179 179),Z3496⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3632,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1217,(R u101 Z1996 101),Z2655⟩,⟨⟨Z406,(R (R Z3938 u12 12) u76 76),Z406,Z406⟩,(R u85 Z1482 85),Z2164,Z2839⟩,⟨⟨Z700,Z4124,Z700,Z700⟩,(R Z1603 u79 79),Z2342,(R u121 Z2978 121)⟩,⟨(R Z988 u81 81),Z1818,(R (R Z2459 u64 64) u176 176),Z3261⟩⟩,⟨⟨⟨Z88,Z3694,Z88,Z88⟩,(R u57 Z1251 57),Z2030,Z2684⟩,⟨⟨Z455,Z4035,Z455,Z455⟩,Z1515,Z2205,Z2869⟩,⟨⟨(R u15 Z737 15),Z4146,(R u15 Z737 15),(R u15 Z737 15)⟩,Z1725,Z2365,(R u92 Z3097 92)⟩,⟨(R u85 Z1066 85),Z1859,(R u121 Z2516 121),Z3305⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2053,Z2770⟩,⟨⟨Z504,Z4058,Z504,Z504⟩,Z1542,Z2260,Z2908⟩,⟨Z817,Z1756,Z2385,Z3158⟩,⟨Z1128,(R u37 Z1906 37),Z2588,Z3328⟩⟩,⟨⟨⟨Z291,Z3906,Z291,Z291⟩,Z1393,(R u121 Z2100 121),(R Z2802 u117 117)⟩,⟨⟨(R Z562 u76 76),Z4104,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u15 Z1561 15),(R Z2299 u173 173),(R u121 Z2935 121)⟩,⟨(R u84 Z925 84),Z1785,Z2411,Z3210⟩,⟨(R u85 Z1168 85),Z1957,Z2630,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1221 84),Z2009,Z2664⟩,⟨⟨(R u1 Z415 1),Z3946,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1493 85),Z2168,Z2849⟩,⟨⟨Z720,Z4130,Z720,Z720⟩,Z1620,Z2346,(R u121 Z2982 121)⟩,⟨(R u92 (R u84 Z1023 84) 92),Z1830,Z2467,Z3292⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3703,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u121 Z1271 121),Z2035,(R u84 Z2688 84)⟩,⟨⟨Z469,Z4041,Z469,Z469⟩,Z1519,Z2217,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R (R u15 Z747 15) u143 143),Z4152,(R (R u15 Z747 15) u143 143),(R (R u15 Z747 15) u143 143)⟩,Z1729,Z2369,(R u57 Z3111 57)⟩,⟨(R u21 Z1078 21),Z1868,Z2548,Z3310⟩⟩,⟨⟨⟨Z148,Z3820,Z148,Z148⟩,Z1352,Z2057,(R Z2778 u53 53)⟩,⟨⟨Z512,Z4064,Z512,Z512⟩,Z1546,(R Z2271 u76 76),(R u57 Z2923 57)⟩,⟨(R (R Z826 u76 76) u79 79),(R Z1761 u97 97),(R u15 Z2389 15),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u21 Z1133 21),(R u37 Z1911 37),Z2592,Z3412⟩⟩,⟨⟨⟨Z332,(R (R Z3918 u12 12) u76 76),Z332,Z332⟩,(R u92 (R u84 Z1431 84) 92),(R Z2112 u97 97),Z2811⟩,⟨⟨Z651,Z4110,Z651,Z651⟩,Z1566,(R u101 Z2316 101),(R u121 Z2939 121)⟩,⟨Z936,Z1796,Z2420,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z1180,(R u37 Z1961 37),Z2641,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3661,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1226 84),Z2019,Z2676⟩,⟨⟨(R u65 Z434 65),Z3952,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1504,Z2188,(R Z2853 u117 117)⟩,⟨⟨(R u15 Z725 15),Z4134,(R u15 Z725 15),(R u15 Z725 15)⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2351,(R u121 Z3029 121)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R (R Z1844 u44 44) u164 164),Z2483,Z3296⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3749,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1282 u81 81),Z2045,(R u84 Z2692 84)⟩,⟨⟨Z479,Z4048,Z479,Z479⟩,Z1529,Z2221,Z2889⟩,⟨⟨(R u15 Z780 15),Z4164,(R u15 Z780 15),(R u15 Z780 15)⟩,(R Z1735 u33 33),Z2373,(R Z3129 u53 53)⟩,⟨(R u21 Z1085 21),(R u37 Z1875 37),Z2560,Z3316⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3825,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2067 57),Z2793⟩,⟨⟨(R u15 Z529 15),Z4070,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1552,(R Z2275 u76 76),(R u57 Z2927 57)⟩,⟨Z903,Z1771,Z2394,Z3198⟩,⟨(R u21 Z1143 21),(R u101 Z1933 101),Z2604,Z3488⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),(R (R Z3928 u12 12) u76 76),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1447,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2815⟩,⟨⟨Z671,Z4114,Z671,Z671⟩,(R u15 Z1572 15),Z2330,(R u121 Z2943 121)⟩,⟨(R (R Z959 u17 17) u20 20),Z1800,Z2435,Z3245⟩,⟨Z1196,(R u37 Z1972 37),Z2645,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3602,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z1213 84),(R u101 Z1987 101),Z2650⟩,⟨⟨Z403,(R (R Z3933 u12 12) u76 76),Z403,Z403⟩,(R u85 Z1475 85),Z2144,(R Z2832 u53 53)⟩,⟨⟨Z687,Z4121,Z687,Z687⟩,Z1592,Z2339,(R u121 Z2975 121)⟩,⟨Z980,(R Z1814 u97 97),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3258⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1242 57),Z2026,Z2681⟩,⟨⟨(R u65 Z446 65),Z3959,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1512,(R (R Z2196 u59 59) u171 171),Z2859⟩,⟨⟨(R u15 Z731 15),Z4141,(R u15 Z731 15),(R u15 Z731 15)⟩,Z1712,Z2359,(R u121 Z3040 121)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1850,Z2488,Z3302⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2050,Z2766⟩,⟨⟨Z495,Z4055,Z495,Z495⟩,Z1539,Z2254,Z2903⟩,⟨Z791,Z1753,Z2380,(R u121 Z3144 121)⟩,⟨(R u85 Z1109 85),(R u101 Z1895 101),(R (R Z2567 u58 58) u178 178),Z3322⟩⟩,⟨⟨⟨Z285,Z3872,Z285,Z285⟩,(R u92 Z1373 92),(R Z2086 u33 33),Z2798⟩,⟨⟨Z558,Z4077,Z558,Z558⟩,Z1558,(R u37 Z2285 37),(R u121 Z2932 121)⟩,⟨(R u84 Z922 84),Z1782,(R u15 Z2401 15),Z3207⟩,⟨(R u85 Z1159 85),(R u101 Z1938 101),(R (R Z2616 u59 59) u179 179),Z3500⟩⟩⟩,⟨⟨⟨⟨Z35,Z3635,Z35,Z35⟩,Z1218,(R u101 Z1997 101),Z2658⟩,⟨⟨(R u1 Z408 1),(R (R Z3939 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1484 85),Z2165,Z2840⟩,⟨⟨Z702,Z4125,Z702,Z702⟩,Z1606,Z2343,(R u121 Z2979 121)⟩,⟨(R u84 Z1016 84),Z1819,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3262⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3696,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1256 u17 17),Z2031,Z2685⟩,⟨⟨Z459,Z4038,Z459,Z459⟩,Z1516,Z2211,Z2872⟩,⟨⟨(R u15 Z740 15),Z4147,(R u15 Z740 15),(R u15 Z740 15)⟩,Z1726,Z2366,Z3099⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1865,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3306⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1328 92),Z2054,Z2771⟩,⟨⟨Z505,Z4061,Z505,Z505⟩,Z1543,Z2261,Z2909⟩,⟨Z818,Z1757,(R u15 Z2386 15),Z3166⟩,⟨Z1129,(R u37 Z1907 37),Z2589,Z3351⟩⟩,⟨⟨⟨Z293,Z3908,Z293,Z293⟩,(R u92 (R u84 Z1422 84) 92),(R u121 Z2102 121),(R Z2803 u117 117)⟩,⟨⟨Z618,Z4105,Z618,Z618⟩,Z1562,(R u101 Z2304 101),(R u121 Z2936 121)⟩,⟨Z927,(R Z1787 u33 33),Z2413,Z3211⟩,⟨(R u85 Z1169 85),Z1958,Z2632,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1223,Z2011,(R Z2670 u20 20)⟩,⟨⟨(R u1 Z417 1),Z3949,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1500,Z2169,Z2850⟩,⟨⟨Z721,Z4131,Z721,Z721⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2347,(R u121 Z3026 121)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R (R Z1839 u44 44) u164 164),Z2472,Z3293⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3742,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1274 121),Z2042,(R u84 Z2689 84)⟩,⟨⟨Z476,Z4042,Z476,Z476⟩,Z1520,Z2218,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R (R u15 Z748 15) u143 143),Z4153,(R (R u15 Z748 15) u143 143),(R (R u15 Z748 15) u143 143)⟩,Z1730,Z2370,(R u57 Z3112 57)⟩,⟨(R u21 Z1080 21),Z1869,Z2551,Z3312⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3821,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1353,Z2058,Z2790⟩,⟨⟨(R u15 Z524 15),Z4067,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1547,(R Z2272 u76 76),(R u57 Z2924 57)⟩,⟨Z883,(R Z1763 u97 97),Z2390,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u21 Z1140 21),(R u37 Z1913 37),Z2593,Z3415⟩⟩,⟨⟨⟨Z333,(R (R Z3923 u12 12) u76 76),Z333,Z333⟩,(R u92 (R u84 Z1435 84) 92),Z2117,Z2812⟩,⟨⟨Z654,Z4111,Z654,Z654⟩,(R u15 Z1569 15),(R u101 Z2317 101),(R u121 Z2940 121)⟩,⟨Z954,Z1797,Z2425,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z1182,(R u37 Z1969 37),Z2642,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3663,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1227 84),Z2020,(R u84 Z2677 84)⟩,⟨⟨(R u65 Z437 65),Z3953,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1506,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z2854 u117 117)⟩,⟨⟨(R u15 Z727 15),Z4137,(R u15 Z727 15),(R u15 Z727 15)⟩,(R u92 Z1638 92),Z2353,(R u121 Z3036 121)⟩,⟨(R u92 (R u84 Z1035 84) 92),Z1845,Z2484,Z3298⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1288,Z2046,(R u84 Z2693 84)⟩,⟨⟨(R Z480 u12 12),Z4049,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1530,Z2222,Z2891⟩,⟨⟨(R u15 Z781 15),Z4165,(R u15 Z781 15),(R u15 Z781 15)⟩,(R Z1737 u33 33),Z2374,(R u121 Z3132 121)⟩,⟨(R u85 Z1104 85),(R u37 Z1879 37),(R (R Z2562 u58 58) u178 178),Z3317⟩⟩,⟨⟨⟨Z180,Z3854,Z180,Z180⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 Z2070 57),Z2794⟩,⟨⟨(R u15 Z530 15),Z4071,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1553,Z2276,(R u57 Z2928 57)⟩,⟨(R (R Z904 u17 17) u20 20),Z1772,(R u15 Z2395 15),Z3200⟩,⟨(R u21 Z1144 21),(R u101 Z1934 101),Z2607,Z3489⟩⟩,⟨⟨⟨Z353,(R (R Z3929 u12 12) u76 76),Z353,Z353⟩,(R u21 Z1449 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2823⟩,⟨⟨Z681,Z4115,Z681,Z681⟩,(R u15 Z1573 15),Z2332,(R u121 Z2944 121)⟩,⟨(R u84 Z967 84),Z1801,Z2437,Z3246⟩,⟨Z1197,(R u37 Z1974 37),Z2646,Z3547⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
