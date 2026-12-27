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
private def s2506472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 57349) (lf 57349)) (lf 15906250925) (lf 5302181903) (lf 132506789388457)) (node (node (lf 95117487743109) (lf 14228455508) (lf 95117487743109) (lf 95117487743109)) (lf 30239925518358) (lf 121510330671253) (lf 1974385)) (node (node (lf 14429642899) (lf 139651399532616) (lf 14429642899) (lf 14429642899)) (lf 140200686117051) (lf 123709890978005) (lf 8389615675)) (node (lf 123705863938193) (lf 118211393151111) (lf 9445746397716005191840) (lf 3211529))) (node (node (node (lf 2483200005) (lf 11275567132) (lf 2483200005) (lf 2483200005)) (lf 4058562945784431820814) (lf 62128917192783) (lf 68727060930661)) (node (node (lf 6493974569610265067656) (lf 125356405981236) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1116998272919437480) (lf 9076798002144061571270) (lf 9445818464106941382832)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (lf 680003) (lf 9298167940976811344076) (lf 68726725247036)) (node (lf 55528894341157) (lf 128107132035271) (lf 468429893160960036) (lf 3227943))) (node (node (node (lf 4764803079) (lf 1572894) (lf 4764803079) (lf 4764803079)) (lf 132504104607919) (lf 114912724066449) (lf 139104127590605)) (node (node (lf 1220629) (lf 138550679928886) (lf 1220629) (lf 1220629)) (lf 33538661785629) (lf 16711885013) (lf 2023635)) (node (node (lf 51131384602653) (lf 17047576702) (lf 51131384602653) (lf 51131384602653)) (lf 125907840344261) (lf 69825364451359) (lf 69826371108926)) (node (lf 127005338443943) (lf 1679555) (lf 495453140528414758) (lf 3178821))) (node (node (node (lf 1188959098322862084) (lf 1573027) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12550824083) (lf 6107619411) (lf 110620845065368920025317422)) (node (node (lf 12147990677) (lf 13423370312) (lf 12147990677) (lf 12147990677)) (lf 139100905971869) (lf 53332555816989) (lf 16443547829)) (node (lf 52229017165847) (lf 43435608825863) (lf 1008928926708973774) (lf 141304224686273)) (node (lf 1532077) (lf 14027432133) (lf 66527500755017) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 14027448519) (lf 9150666052579048063144)) (node (node (lf 112711552966797) (lf 15436415078) (lf 112711552966797) (lf 112711552966797)) (lf 105015642742935) (lf 9002984002601856041108) (lf 508967238281003056)) (node (node (lf 118209782145159) (lf 139652204838996) (lf 118209782145159) (lf 118209782145159)) (lf 140200551833775) (lf 121510733455517) (lf 17114833147)) (node (lf 15101075617) (lf 8486430125394151096454) (lf 1859683) (lf 3277079))) (node (node (node (lf 10000343173) (lf 109961632350236) (lf 10000343173) (lf 10000343173)) (lf 12819226791) (lf 62128917192777) (lf 68727060930605)) (node (node (lf 7674638256168252850312) (lf 138550545711156) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819341499) (lf 9076798002144061472918) (lf 1007667)) (node (node (lf 120407060603027) (lf 15301697636) (lf 120407060603027) (lf 120407060603027)) (lf 1728707) (lf 1826911) (lf 9445872513900345131196)) (node (lf 10773348923200854310916) (lf 8560262142083443769540) (lf 9003074085041039229124) (lf 3195179))) (node (node (node (lf 10134560903) (lf 14362001438) (lf 10134560903) (lf 10134560903)) (lf 132504104607917) (lf 132506252353737) (lf 8855504637150434525356)) (node (node (lf 29139004465157) (lf 13423345736) (lf 29139004465157) (lf 29139004465157)) (lf 11658900734477227884572) (lf 6376104027) (lf 2056371)) (node (node (lf 103914654638229) (lf 138555109113976) (lf 103914654638229) (lf 103914654638229)) (lf 125907571875973) (lf 69825364353055) (lf 9445881521099197104318)) (node (lf 127005338427527) (lf 1925327) (lf 9076870068535266394310) (lf 3211591))) (node (node (node (lf 13490004103) (lf 15033720928) (lf 13490004103) (lf 13490004103)) (lf 33538661720085) (lf 14295916691) (lf 132507192058063)) (node (node (lf 99516339626117) (lf 15302418532) (lf 99516339626117) (lf 99516339626117)) (lf 9298023808194401697948) (lf 53332555767885) (lf 17114783975)) (node (lf 3468267126628559306774) (lf 56630687948871) (lf 53332690051153) (lf 9482770504547611443392)) (node (lf 1053944579064430754) (lf 15906480325) (lf 66528037642313) (lf 3342687)))) (node (node (node (node (lf 1335431) (lf 9663922192) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 14966972615) (lf 893035)) (node (node (lf 43433863667727) (lf 16644374648) (lf 43433863667727) (lf 43433863667727)) (lf 1581239) (lf 52232641372183) (lf 132507192107185)) (node (node (lf 1237129) (lf 131955757547606) (lf 1237129) (lf 1237129)) (lf 12953575613) (lf 123709890928797) (lf 17114816699)) (node (lf 319523) (lf 44535120453701) (lf 1876069) (lf 3244321))) (node (node (node (lf 11074117765) (lf 131951865233436) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 101553901283135817486237712) (lf 110016824881924623630434348)) (node (node (lf 3025491222364862709779) (lf 109963377180726) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819325083) (lf 14564384981) (lf 67076786634802)) (node (node (lf 119859250954395) (lf 138553766936676) (lf 119859250954395) (lf 119859250954395)) (lf 55530505183301) (lf 53332690001999) (lf 9445872510601273245884)) (node (lf 125905424130181) (lf 8560262142083443769480) (lf 9003074085041038983332) (lf 3326251))) (node (node (node (lf 11208351879) (lf 16107044894) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 8855446076609906966728) (lf 69826572574823)) (node (node (lf 10182836931262867980292) (lf 15302393956) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 139100906021045) (lf 16846135515) (lf 9224480056518695862450)) (node (lf 8117414157133615939732) (lf 125908377182341) (lf 105785658223678075989245982) (lf 141304359002337)) (node (lf 97318121824421) (lf 5436448837) (lf 9076870068535266164902) (lf 3162443))) (node (node (node (lf 11342520453) (lf 16107462768) (lf 11342520453) (lf 11342520453)) (lf 32988905898004) (lf 1744981) (lf 132507191861423)) (node (node (lf 30238650327059) (lf 116561655005256) (lf 30238650327059) (lf 30238650327059)) (lf 69823216705591) (lf 53332555702301) (lf 16577781943)) (node (lf 53328528793617) (lf 98531217821735768159698950) (lf 436900847076114464) (lf 3195139)) (node (lf 7315267629) (lf 15906480269) (lf 128108608659657) (lf 3309923)))) (node (node (node (node (lf 873787397950718084) (lf 117657408552976) (lf 873787397950718084) (lf 873787397950718084)) (lf 3154436111) (lf 8781650092566125265038) (lf 1941739)) (node (node (lf 95667176464518) (lf 12886376500) (lf 95667176464518) (lf 95667176464518)) (lf 1482921) (lf 51682885550102) (lf 9445818464107210014928)) (node (node (lf 1777813) (lf 125359358771296) (lf 1777813) (lf 1777813)) (lf 17248559281) (lf 139103053717709) (lf 68726792364093)) (node (lf 1466531) (lf 468414498119122952) (lf 57731139018789) (lf 3227941))) (node (node (node (lf 13221798021) (lf 1335326) (lf 13221798021) (lf 13221798021)) (lf 1369121227842879504) (lf 132506252353743) (lf 132507057823917)) (node (node (lf 10403111059) (lf 125356540198966) (lf 10403111059) (lf 10403111059)) (lf 1548349) (lf 123709622493385) (lf 2007251)) (node (node (lf 51129237069845) (lf 139653412798566) (lf 51129237069845) (lf 51129237069845)) (lf 55531042021381) (lf 53332689936415) (lf 69827243532351)) (node (lf 56628540203047) (lf 745551) (lf 57731273252903) (lf 3244351))) (node (node (node (lf 13356032135) (lf 1376419) (lf 13356032135) (lf 13356032135)) (lf 3959873587) (lf 1728595) (lf 69826572574767)) (node (node (lf 99516339626131) (lf 16107700336) (lf 99516339626131) (lf 99516339626131)) (lf 139101174472877) (lf 9224371956933029675162) (lf 16980549861)) (node (lf 18144022454295) (lf 8412670172895966150788) (lf 140202833862871) (lf 141304358772929)) (node (lf 8560081976655523119240) (lf 7315497029) (lf 66527500755045) (lf 3293515))) (node (node (node (lf 13490069641) (lf 1573032) (lf 13490069641) (lf 13490069641)) (lf 34638307680279) (lf 50583239802948) (lf 140203773255855)) (node (node (lf 47832447049751) (lf 126457259802696) (lf 47832447049751) (lf 47832447049751)) (lf 69823216672799) (lf 68725718556701) (lf 9445854497302812360920)) (node (lf 10805813393) (lf 127008023060679) (lf 123710025212113) (lf 3293443)) (node (lf 4094009357) (lf 6376005711) (lf 132506789404841) (lf 3178861))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (lf 12684992677) (lf 7449862223) (lf 136904835899593)) (node (node (lf 95118293082253) (lf 14362673238) (lf 95118293082253) (lf 95118293082253)) (lf 34088551759894) (lf 9003002018649834406084) (lf 62129856946281)) (node (node (lf 14429642887) (lf 125358553464916) (lf 14429642887) (lf 14429642887)) (lf 140200686117047) (lf 139103322218715) (lf 8523833435)) (node (lf 123708011454621) (lf 127007486173319) (lf 9445746397716005126304) (lf 3244303))) (node (node (node (lf 4630683653) (lf 98966515908636) (lf 4630683653) (lf 4630683653)) (lf 11879702695) (lf 53331750395977) (lf 62129722662989)) (node (node (lf 7674566190327676371080) (lf 126455917625396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228358203) (lf 8191327264458147414166) (lf 9445818463007429755056)) (node (node (lf 10404224882845128286226) (lf 138553498501216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 811075) (lf 8265136760400524181660) (lf 139105067180221)) (node (lf 55528357404677) (lf 114912455614601) (lf 486445941139210276) (lf 3309863))) (node (node (node (lf 2617434119) (lf 548894) (lf 2617434119) (lf 2617434119)) (lf 97318390276241) (lf 132506252353741) (lf 139104127590573)) (node (node (lf 29139004465171) (lf 139650191573046) (lf 29139004465171) (lf 29139004465171)) (lf 68723570810925) (lf 136904298930377) (lf 2023603)) (node (node (lf 3394471143134332092428) (lf 136355548954736) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 112713432342661) (lf 69825364418639) (lf 9445881521099734106334)) (node (lf 127005875314855) (lf 1794253) (lf 468430992672604198) (lf 3227973))) (node (node (node (lf 1188989884648439812) (lf 1597603) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 6863008549520194945170) (lf 5839151123) (lf 110621361578709332567638062)) (node (node (lf 14295474325) (lf 14228676692) (lf 14295474325) (lf 14295474325)) (lf 139100905906333) (lf 68725718605909) (lf 16443416757)) (node (lf 52231030448159) (lf 56630687899719) (lf 1144037465621479630) (lf 141304224555201)) (node (lf 1925293) (lf 14832771277) (lf 66528037642341) (lf 3342685)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 15906218125) (lf 14966989007) (lf 9150634525732254580904)) (node (node (lf 918828891648401540) (lf 1376363) (lf 918828891648401540) (lf 918828891648401540)) (lf 9076653868811560468630) (lf 9003002017000365523092) (lf 508967238012370992)) (node (node (lf 963870385950048390) (lf 123159664394326) (lf 963870385950048390) (lf 963870385950048390)) (lf 864796144299327662) (lf 139103053766813) (lf 16980599003)) (node (lf 123708011454609) (lf 8486466154191170060422) (lf 6913040483) (lf 3277083))) (node (node (node (lf 11074084997) (lf 117658213859356) (lf 11074084997) (lf 11074084997)) (lf 11745419407) (lf 53331750363153) (lf 68726792429645)) (node (node (lf 7674638256168252833928) (lf 139650057355316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685107355) (lf 9076798001593970114710) (lf 811091)) (node (node (lf 120409073885339) (lf 15772450916) (lf 120409073885339) (lf 120409073885339)) (lf 1859779) (lf 53332690034775) (lf 9445872513900345000124)) (node (lf 95119098552453) (lf 7969930299079227113608) (lf 9003074085041039229092) (lf 3244331))) (node (node (node (lf 11208302727) (lf 15033171998) (lf 11208302727) (lf 11208302727)) (lf 132504104607913) (lf 123709085524113) (lf 9298240007368015970476)) (node (node (lf 46731190509573) (lf 14228652116) (lf 46731190509573) (lf 46731190509573)) (lf 106115557187741) (lf 8255168603) (lf 1859795)) (node (node (lf 121506572181645) (lf 139654620758136) (lf 121506572181645) (lf 121506572181645)) (lf 125908377247941) (lf 105785658228184424664186958) (lf 9445881518900173848766)) (node (lf 127005875298439) (lf 1794243) (lf 9076870068535266394278) (lf 3227975))) (node (node (node (lf 9731907717) (lf 15302156388) (lf 9731907717) (lf 9731907717)) (lf 32988906012708) (lf 14698602707) (lf 132507192058031)) (node (node (lf 117108525670533) (lf 15436636262) (lf 117108525670533) (lf 117108525670533)) (lf 9298023808193998979228) (lf 68725987057749) (lf 17114783959)) (node (lf 3468267126628559306766) (lf 56630687883271) (lf 53332690051105) (lf 9482761497348356702400)) (node (lf 1417261) (lf 13758931085) (lf 13282160193960349040712) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 11275468816) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 16040714439) (lf 909419)) (node (node (lf 9961593105864873598982) (lf 16912810108) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1499305) (lf 51682885648454) (lf 132507192074449)) (node (node (lf 1777815) (lf 136353804124246) (lf 1777815) (lf 1777815)) (lf 17248559295) (lf 139103322218701) (lf 16846119099)) (node (lf 811043) (lf 57729259987013) (lf 59930162520101) (lf 3293473))) (node (node (node (lf 13221601413) (lf 136349911810076) (lf 13221601413) (lf 13221601413)) (lf 16040452239) (lf 123709085573321) (lf 110016824868412175078228012)) (node (node (lf 10134659219) (lf 116560447045686) (lf 10134659219) (lf 10134659219)) (lf 12550824091) (lf 123709622509769) (lf 2023669)) (node (node (lf 119859250946194) (lf 139653278580836) (lf 119859250946194) (lf 119859250946194)) (lf 55531042054213) (lf 69825498701911) (lf 2089087)) (node (lf 125906229502117) (lf 8560262142083443753096) (lf 1892455) (lf 3326257))) (node (node (node (lf 13355835527) (lf 16912449566) (lf 13355835527) (lf 13355835527)) (lf 3691421747) (lf 8265082710607389065360) (lf 62129856897103)) (node (node (lf 10182981046450943836164) (lf 15436611686) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 139100906021021) (lf 14832853147) (lf 16980582645)) (node (lf 8117414157133615939724) (lf 7822338331541218279556) (lf 123710025195735) (lf 141304359002305)) (node (lf 11342766245) (lf 6241787981) (lf 9076870067985174806694) (lf 3195211))) (node (node (node (lf 13490004101) (lf 17046986878) (lf 13490004101) (lf 13490004101)) (lf 12685058213) (lf 51132995625029) (lf 140203773452495)) (node (node (lf 47832446984211) (lf 117661166649416) (lf 47832446984211) (lf 47832446984211)) (lf 69823216705567) (lf 68725987057693) (lf 16577650871)) (node (lf 53328528777233) (lf 118211393167559) (lf 53332622934048) (lf 3227907)) (node (lf 4094009381) (lf 8707854109071898083468) (lf 128108608659625) (lf 3342691)))) (node (node (node (node (lf 1089541) (lf 126453501706256) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 1712209) (lf 1958123)) (node (node (lf 113261375774854) (lf 13087703092) (lf 113261375774854) (lf 113261375774854)) (lf 1581225) (lf 122610110881991) (lf 9445818464107210014896)) (node (node (lf 1777825) (lf 126458870415456) (lf 1777825) (lf 1777825)) (lf 9445602264933595480224) (lf 121510330736797) (lf 68727664902236)) (node (lf 1859747) (lf 468418346611163144) (lf 59930162274341) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 1376286) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318524493969) (lf 123709085573265) (lf 139104396091597)) (node (node (lf 12013723795) (lf 126456051843126) (lf 12013723795) (lf 12013723795)) (lf 33539064504349) (lf 136904298930389) (lf 2007219)) (node (node (lf 51131384569883) (lf 16107044971) (lf 51131384569883) (lf 51131384569883)) (lf 97926090784102505085681668) (lf 69825498701855) (lf 69827176546398)) (node (lf 56628540137479) (lf 876635) (lf 61029808365607) (lf 3277119))) (node (node (node (lf 7305658333200028598407) (lf 12080930868) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3691405331) (lf 5839167571) (lf 69826438291535)) (node (node (lf 117108525670547) (lf 16644571256) (lf 117108525670547) (lf 117108525670547)) (lf 139101174472861) (lf 1810525) (lf 16980549845)) (node (lf 34636831121435) (lf 1630279) (lf 140202833862863) (lf 141304224751857)) (node (lf 10994736881380318609442) (lf 5167947789) (lf 57731273498697) (lf 3342667))) (node (node (node (lf 13490266249) (lf 1376323) (lf 13490266249) (lf 13490266249)) (lf 34638307581975) (lf 50583239802900) (lf 9372026984762366017742)) (node (node (lf 47832446984199) (lf 13422649416) (lf 47832446984199) (lf 47832446984199)) (lf 69823216607263) (lf 68725718491165) (lf 2056315)) (node (lf 12953329821) (lf 118210990497927) (lf 123709890961617) (lf 3326211)) (node (lf 7315365933) (lf 7449747535) (lf 136904835915977) (lf 3244397))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342703) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185293) (lf 7449731087) (lf 128108474212521)) (node (node (lf 112710479126669) (lf 15033761888) (lf 112710479126669) (lf 112710479126669)) (lf 12819292327) (lf 8117540287063797563540) (lf 62129856946257)) (node (node (lf 14429905047) (lf 126458065109076) (lf 14429905047) (lf 14429905047)) (lf 140200686117039) (lf 123709890977949) (lf 8523833403)) (node (lf 12953329809) (lf 127008023044231) (lf 9445746397715736690848) (lf 3178773))) (node (node (node (lf 4630814725) (lf 100066027552796) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 62127843418185) (lf 62129722662957)) (node (node (lf 7674638247921714299016) (lf 12080472116) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094124083) (lf 9076798002144061571222) (lf 1007715)) (node (node (lf 10404369013426501156891) (lf 139653010145376) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1614019) (lf 9298167940976811278492) (lf 139104127525053)) (node (lf 55528894275589) (lf 114912455598217) (lf 130307766132933) (lf 3326247))) (node (node (node (lf 4764917767) (lf 13422362654) (lf 4764917767) (lf 4764917767)) (lf 132503030833321) (lf 123709085556881) (lf 130307497500845)) (node (node (lf 46731190509587) (lf 1572931) (lf 46731190509587) (lf 46731190509587)) (lf 68723570810909) (lf 15101272265) (lf 2056419)) (node (node (lf 88521223397525) (lf 138554572243056) (lf 88521223397525) (lf 88521223397525)) (lf 125908377215173) (lf 52232641437727) (lf 9445881521099734106302)) (node (lf 127004935774343) (lf 1695939) (lf 495453140528185382) (lf 3293509))) (node (node (node (lf 110510650499207) (lf 13423108168) (lf 110510650499207) (lf 110510650499207)) (lf 1482805) (lf 14430150867) (lf 110621361574202983892762670)) (node (node (lf 14295408773) (lf 15033983072) (lf 14295408773) (lf 14295408773)) (lf 7084401006900703232156) (lf 51133398294557) (lf 16712130791)) (node (lf 52231030431767) (lf 47833655336967) (lf 1144036915530088654) (lf 141303419248833)) (node (lf 1532079) (lf 15906513101) (lf 62129454227529) (lf 3211615)))) (node (node (node (node (lf 1597573) (lf 3342715) (lf 1597573) (lf 1597573)) (lf 8707709976289488437388) (lf 16040730831) (lf 9150666052579047833768)) (node (node (lf 918828892453707908) (lf 1925288) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953510069) (lf 9003002018649834291348) (lf 508966138500743216)) (node (node (lf 1237141) (lf 125358687682646) (lf 1237141) (lf 1237141)) (lf 1144019871287689398) (lf 123709890928845) (lf 16980598971)) (node (lf 1008911880453062800) (lf 8486466157489704943750) (lf 106993846205060452603936802) (lf 3293467))) (node (node (node (lf 13221568645) (lf 125354795368476) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 62127843385361) (lf 68726792429613)) (node (node (lf 1543675923) (lf 12886392886) (lf 1543675923) (lf 1543675923)) (lf 16845873339) (lf 123709622509781) (lf 811059)) (node (node (lf 102265051635858) (lf 131956697071716) (lf 102265051635858) (lf 102265051635858)) (lf 1613893) (lf 69825498701915) (lf 9445872513899808129212)) (node (lf 125905692598437) (lf 8560226109437932765320) (lf 8707908163813707907236) (lf 3260715))) (node (node (node (lf 13355786375) (lf 15301640222) (lf 13355786375) (lf 13355786375)) (lf 132503030800529) (lf 132505178546321) (lf 9298226494919463764140)) (node (node (lf 46732801187861) (lf 14362869846) (lf 46732801187861) (lf 46732801187861)) (lf 139101174472891) (lf 4501428942933745877018) (lf 1859763)) (node (node (lf 6936696433977169445004) (lf 139654889193596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 117111747289221) (lf 105784551419033653416149022) (lf 9408965512754617893054)) (node (lf 6715398561535624495238) (lf 1053962173398220994) (lf 8781695141208057757862) (lf 3293511))) (node (node (node (lf 92918464454789) (lf 15436374118) (lf 92918464454789) (lf 92918464454789)) (lf 32988906012692) (lf 14430134419) (lf 140203907735759)) (node (node (lf 117110136283269) (lf 16107044931) (lf 117110136283269) (lf 117110136283269)) (lf 1564735) (lf 53332555767837) (lf 17114783927)) (node (lf 1318945) (lf 98530627489893313900199942) (lf 53332555735073) (lf 3162371)) (node (lf 3288703013) (lf 15906611405) (lf 132506789404901) (lf 3195235)))) (node (node (node (node (lf 1335443) (lf 100065222246416) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 16040845519) (lf 876643)) (node (node (lf 96216999387271) (lf 17047027838) (lf 96216999387271) (lf 96216999387271)) (lf 12953493673) (lf 51682885648406) (lf 141303419363537)) (node (node (lf 1319061) (lf 138552827412566) (lf 1319061) (lf 1319061)) (lf 12953559217) (lf 123709890863261) (lf 2072701)) (node (lf 1351843) (lf 468418346611163204) (lf 55531981545509) (lf 3178789))) (node (node (node (lf 11074183301) (lf 138548935098396) (lf 11074183301) (lf 11074183301)) (lf 1450033) (lf 132505178595529) (lf 139104396091621)) (node (node (lf 10403094675) (lf 117659958689846) (lf 10403094675) (lf 10403094675)) (lf 16845856923) (lf 15101272279) (lf 2056437)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (lf 46734143692805) (lf 53332690001951) (lf 69827243663455)) (node (lf 6641602578041397330052) (lf 647245) (lf 61029942616135) (lf 3277117))) (node (node (node (lf 11208417415) (lf 17046683678) (lf 11208417415) (lf 11208417415)) (lf 3959857203) (lf 8855378520966094717072) (lf 62129856897071)) (node (node (lf 10537312403) (lf 1572971) (lf 10537312403) (lf 10537312403)) (lf 139101174472885) (lf 14967070931) (lf 16712114405)) (node (lf 8117414155484147122316) (lf 8412634141899923931268) (lf 140202833862875) (lf 141304358904033)) (node (lf 11879653541) (lf 7315529805) (lf 1908841) (lf 3244363))) (node (node (node (lf 110512261111941) (lf 12080971828) (lf 110512261111941) (lf 110512261111941)) (lf 9002857884217955877012) (lf 51132995624981) (lf 140203773452463)) (node (node (lf 30238650327047) (lf 123158724870216) (lf 30238650327047) (lf 30238650327047)) (lf 34638307647519) (lf 68725718556749) (lf 2039929)) (node (lf 1297054836638056464) (lf 127007486189767) (lf 53332622835744) (lf 3252619)) (node (lf 3020201997) (lf 1695823) (lf 136905372803303) (lf 3228009)))) (node (node (node (node (lf 1409359877) (lf 138548129792016) (lf 1409359877) (lf 1409359877)) (lf 4228243471) (lf 53331750412361) (lf 2056427)) (node (node (lf 2951695233922430500872) (lf 109963242962996) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 2040001) (lf 122610110881943) (lf 8892402629997261095088)) (node (node (lf 1777801) (lf 15772418144) (lf 1777801) (lf 1777801)) (lf 565315) (lf 139103053717661) (lf 68727664902204)) (node (lf 1351717) (lf 468418346611146760) (lf 486445941139456068) (lf 3326245))) (node (node (node (lf 1105927) (lf 12080021534) (lf 1105927) (lf 1105927)) (lf 132503030849705) (lf 123709085556937) (lf 139104396091565)) (node (node (lf 12013756563) (lf 12214689846) (lf 12013756563) (lf 12013756563)) (lf 68723570860085) (lf 15101272277) (lf 2056439)) (node (node (lf 33537319477269) (lf 16912449643) (lf 33537319477269) (lf 33537319477269)) (lf 97926681079912863791333380) (lf 69825364451415) (lf 69827176546366)) (node (lf 10846928735012479320070) (lf 12175328519692063703106) (lf 56631493189671) (lf 3309887))) (node (node (node (lf 1122313) (lf 12215148598) (lf 1122313) (lf 1122313)) (lf 12550856883) (lf 6107603027) (lf 69826438291503)) (node (node (lf 117110136283283) (lf 16913006716) (lf 117110136283283) (lf 117110136283283)) (lf 103915996946589) (lf 53332555817045) (lf 16980549813)) (node (lf 18144022421519) (lf 47834058006599) (lf 140202699612375) (lf 141304224751841)) (node (lf 1433773) (lf 7315628109) (lf 66528037642343) (lf 3178833))) (node (node (node (lf 1155085) (lf 1597608) (lf 1155085) (lf 1155085)) (lf 34088551858214) (lf 46734747664404) (lf 8855513644349823500462)) (node (node (lf 10256632915856606773254) (lf 131954818023496) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 11732412989545260630046) (lf 105181121531399715726917660) (lf 8523849851)) (node (lf 15100813469) (lf 127007083520135) (lf 9445746397716005191888) (lf 3350935)) (node (lf 12685025453) (lf 6375989319) (lf 128108608430249) (lf 3309933))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 4058707078566841466894) (lf 132506789159081)) (node (node (lf 112710479093893) (lf 15302197348) (lf 112710479093893) (lf 112710479093893)) (lf 16577388711) (lf 9003002018649834406036) (lf 508967238281003088)) (node (node (lf 118209782145171) (lf 15772319828) (lf 118209782145171) (lf 118209782145171)) (lf 140200551866551) (lf 139103053766869) (lf 114248139091603012690067514)) (node (lf 15100813457) (lf 7896134315035445444742) (lf 9445746396616225063072) (lf 3227925))) (node (node (node (lf 9463472261) (lf 12886179868) (lf 9463472261) (lf 9463472261)) (lf 11879702671) (lf 62128917192781) (lf 68727060930637)) (node (node (lf 7674638256168252850316) (lf 131953475846196) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228341787) (lf 9076770979996205891734) (lf 1007699)) (node (node (lf 10404369013426366930962) (lf 126459138850916) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1630403) (lf 9298154428528259072156) (lf 9445872513900345131228)) (node (lf 10773132750418740527108) (lf 128107668906121) (lf 130307497435301) (lf 3162411))) (node (node (node (lf 4765048839) (lf 14227767326) (lf 4765048839) (lf 4765048839)) (lf 106114751766673) (lf 132505178579089) (lf 139104127393965)) (node (node (lf 46732801122323) (lf 1597632) (lf 46732801122323) (lf 46732801122323)) (lf 68723570745373) (lf 1794139) (lf 2056403)) (node (node (lf 103914654638235) (lf 139654083887216) (lf 103914654638235) (lf 103914654638235)) (lf 117111478853765) (lf 69825364418591) (lf 9445881521099733975230)) (node (lf 127005875364007) (lf 1794255) (lf 131407277777095) (lf 3342661))) (node (node (node (lf 11342520455) (lf 14228414548) (lf 11342520455) (lf 11342520455)) (lf 33538661834773) (lf 14698586323) (lf 140203907735783)) (node (node (lf 14295670933) (lf 15301640259) (lf 14295670933) (lf 14295670933)) (lf 9298023808194401697964) (lf 68725718605853) (lf 16712130775)) (node (lf 3468132018089646800910) (lf 56629748359175) (lf 1843297) (lf 9482770506747171700928)) (node (lf 1532067) (lf 14832738501) (lf 66527500738633) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 85771570872336) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 14027448463) (lf 9150666052578913616040)) (node (node (lf 1171471) (lf 16107503728) (lf 1171471) (lf 1171471)) (lf 1499317) (lf 1761367) (lf 132507192107217)) (node (node (lf 1319063) (lf 126458199326806) (lf 1319063) (lf 1319063)) (lf 1144019871287656622) (lf 139103322218709) (lf 17114816731)) (node (lf 303139) (lf 1646665) (lf 15504023779) (lf 3326235))) (node (node (node (lf 10000375941) (lf 126454307012636) (lf 10000375941) (lf 10000375941)) (lf 12819226767) (lf 62128917192721) (lf 110016382146554406048989228)) (node (node (lf 3422740499) (lf 13087719478) (lf 3422740499) (lf 3422740499)) (lf 12819325107) (lf 119311441764553) (lf 679987)) (node (node (lf 119857237680274) (lf 136354743648356) (lf 119857237680274) (lf 119857237680274)) (lf 46734412161093) (lf 53332690034719) (lf 9335178535360133824700)) (node (lf 125906229469349) (lf 8560262138234951729288) (lf 9003056068993060733092) (lf 3309867))) (node (node (node (lf 10134610055) (lf 15435874334) (lf 10134610055) (lf 10134610055)) (lf 132504104607889) (lf 132506252353681) (lf 1957999)) (node (node (lf 46732801122309) (lf 15033958496) (lf 46732801122309) (lf 46732801122309)) (lf 103916399665309) (lf 14967087323) (lf 1728691)) (node (lf 8117288054694580748428) (lf 125907840311429) (lf 105785658228184424664121374) (lf 141304359002353)) (node (lf 8486322024707295297670) (lf 1679437) (lf 9076843046387410583718) (lf 3342663))) (node (node (node (lf 110510650499205) (lf 1925283) (lf 110510650499205) (lf 110510650499205)) (lf 29140413874196) (lf 14698569875) (lf 140203907735727)) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (lf 34638576148511) (lf 68725987057741) (lf 16577781975)) (node (lf 53328528793629) (lf 98531217785703672605851654) (lf 53332622934096) (lf 3187075)) (node (lf 4094042157) (lf 14832738445) (lf 136904835916005) (lf 3228003)))) (node (node (node (node (lf 1597587) (lf 12886081552) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 16040714383) (lf 1007723)) (node (node (lf 113811198713999) (lf 100067638165556) (lf 113811198713999) (lf 113811198713999)) (lf 1581237) (lf 47834259308566) (lf 132507057856721)) (node (node (lf 1220745) (lf 139652339056726) (lf 1220745) (lf 1220745)) (lf 17248559293) (lf 139103322218653) (lf 68727732019261)) (node (lf 1368227) (lf 360328107062231048) (lf 59930430971973) (lf 3195173))) (node (node (node (lf 13221666949) (lf 139648446742556) (lf 13221666949) (lf 13221666949)) (lf 62125695688721) (lf 114912858284177) (lf 132507057823949)) (node (node (lf 12013707411) (lf 123157516910646) (lf 12013707411) (lf 12013707411)) (lf 9224227824150620029082) (lf 14564384969) (lf 2007267)) (node (node (lf 18143888236565) (lf 138553901154406) (lf 18143888236565) (lf 18143888236565)) (lf 55531042086981) (lf 69825498701903) (lf 69827243663423)) (node (lf 1368103) (lf 745549) (lf 61029942616103) (lf 3326269))) (node (node (node (lf 13355901063) (lf 1376291) (lf 13355901063) (lf 13355901063)) (lf 3557187603) (lf 8855446076609906966672) (lf 69826572574799)) (node (node (lf 14295408787) (lf 1925312) (lf 14295408787) (lf 14295408787)) (lf 106115557073053) (lf 16846151899) (lf 16712114389)) (node (lf 8117414157133615890572) (lf 8412670170696942895236) (lf 123710025162959) (lf 141304358904001)) (node (lf 15637815465) (lf 6241755205) (lf 62129454243941) (lf 3260747))) (node (node (node (lf 11342585993) (lf 12215189558) (lf 11342585993) (lf 11342585993)) (lf 1499191) (lf 51132995510293) (lf 131407143362735)) (node (node (lf 47830836371463) (lf 125357748158536) (lf 47830836371463) (lf 47830836371463)) (lf 69823216672815) (lf 51132995575837) (lf 17249018089)) (node (lf 1297089471455674396) (lf 113812943986823) (lf 53332488618016) (lf 3260675)) (node (lf 7315234853) (lf 5436465223) (lf 132506789404873) (lf 3342697)))) (node (node (node (node (lf 2483101701) (lf 10469228572) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 62127843434569) (lf 1941613)) (node (node (lf 2951695242168969052172) (lf 123157382692916) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 2039977) (lf 122609976533143) (lf 9445818464107209818288)) (node (node (lf 972865490509791368) (lf 131956428636256) (lf 972865490509791368) (lf 972865490509791368)) (lf 581699) (lf 139103053652125) (lf 68727664771132)) (node (lf 29140078338053) (lf 114912455614661) (lf 486445941139456036) (lf 3211559))) (node (node (node (lf 2617319431) (lf 12214255646) (lf 2617319431) (lf 2617319431)) (lf 106114751783057) (lf 132505178579145) (lf 132507057627309)) (node (node (lf 7748434236364146507923) (lf 131953610063926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570860061) (lf 14564368585) (lf 2023651)) (node (node (lf 51129505521685) (lf 17046683755) (lf 51129505521685) (lf 51129505521685)) (lf 117111747322053) (lf 52232909938719) (lf 69827176415294)) (node (lf 10847144907794593103878) (lf 1695949) (lf 495453140528414790) (lf 3350935))) (node (node (node (lf 40133315338245) (lf 1572899) (lf 40133315338245) (lf 40133315338245)) (lf 12282388627) (lf 5704933395) (lf 69826438094895)) (node (node (lf 10537312389) (lf 17047224446) (lf 10537312389) (lf 10537312389)) (lf 139100905971885) (lf 68725987057755) (lf 16443547861)) (node (lf 34636831121431) (lf 56630151028807) (lf 140202699579599) (lf 141304224686305)) (node (lf 1417379) (lf 6241755149) (lf 62129454243913) (lf 3244381))) (node (node (node (lf 86321394720901) (lf 13423149128) (lf 86321394720901) (lf 86321394720901)) (lf 34088551858198) (lf 50583239688212) (lf 9372026984762365821102)) (node (node (lf 10256777031044682629126) (lf 138551887888456) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11732696719070832476190) (lf 105181121517887267174711324) (lf 8389615707)) (node (lf 106113677893777) (lf 127008023109831) (lf 8302034753247350751392) (lf 3178761)) (node (lf 11879686285) (lf 7449731143) (lf 132506789388489) (lf 3342701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x124a383c6170e0d 0x14c4249494f86c6 0x1bf439f495186d2 0x12524aac2f912a7) (w 0x1a9c23c495788b6 0xc140f449598e36 0x1a9c39f43018602 0x25763ac858692b7)) (q (w 0x1cb24afc3eb0115 0x1282396c7310d6a 0x2552398c6eb0abe 0x8b414549618a76) (w 0xb8c0f483090e8a 0x16c24b1c72d05a6 0x6a22d6c5ad0d6e 0x143b6876f0f2a))) (q (q (w 0x1b0c36685ca8b63 0x259e328873c92cb 0x25a636086c70e85 0x121c31a803706a9) (w 0x1b6c38587270906 0x2d4096496b88ce 0xaac0994145828a 0x9fa099c14f02ae)) (q (w 0x25be39f896d8d52 0x12124b8c6af0929 0x121a242c48d0d72 0x123636d87270d8e) (w 0x3e44b9c25304fd 0x1b6c384872692eb 0x25e622d847a92ef 0x1c7a4bdc6eb0949)))) (q (q (q (w 0x151c24a497d8dfa 0x12a24bfc45b01f2 0xdcc251c4a30d82 0xd1c24444a98aae) (w 0x8a414281ce9303 0x236c14f8878850b 0x261635e87269307 0x261e14c829710f1)) (q (w 0x1caa4c4c58b0b7d 0x121a4c5c7090ea6 0xa744c1498d81ce 0x234431a8976931f) (w 0x232c46e88df11b2 0x264e40587d29323 0x260c4c7829b1121 0x26560c4884a9307))) (q (q (w 0x265e44084bd1109 0x262a4ccc7090e55 0x124a4cdc2d50dba 0x1b5c37c499d88b6) (w 0x267e3ac85808daf 0x242a4d0c5dd0d15 0x23ca4d1c8f5096e 0x268e4d184b5098a)) (q (w 0x168202dc37b00b5 0x12fc46549a58d56 0x18142d449a79192 0x21e414988ac9353) (w 0xa4414d88769357 0x173a4d7c9ab135b 0xde425349b186f2 0x26d637e873a9367))))) (q (q (q (q (w 0x26de24986a70e75 0x11f24dcc33f0905 0x131446749bb88b6 0x1bf439e49bd9192) (w 0x27063848728937f 0x128a4c6c6e31319 0x12fc45949c386f6 0x15644e149c59162)) (q (w 0x26663a88998938f 0x2726420817b103d 0x209c4e5c29b1041 0x273e14d883a939b) (w 0x94c13749d19082 0x87410c827c93a7 0x275619f84848433 0x21d24ebc4490b0d))) (q (q (w 0x1cb24ecc88101ce 0x1b2439449db8c6a 0xa6c43a49dd8d76 0x27864c389df9132) (w 0xef43d787e70fb1 0x10144db49e383b6 0xdec00c44018802 0x26de36d872a880b)) (q (w 0x279636e82d50e55 0x1ec60ed877d0f61 0x16824f3c465090d 0x1b7439549e98d5a) (w 0xa6c44149eb85c2 0x27be38681e893db 0x225a4f8c6510e81 0x21da4f9c8750526)))) (q (q (q (w 0x27ce4f98299051e 0x27d641082931049 0x27de1d783e10761 0x27e644582931179) (w 0x147c4fdc63b0e59 0x146c06d848493fb 0xc1c0f440db867e 0x227c0c4889893ff)) (q (w 0x101619384049403 0x280e48581891199 0x28160be817b119d 0x270a503c17d1095) (w 0x5f408f49c38aa6 0x282e381873e9413 0x11f2506c70b09b1 0x1ebc0ed4a0f8d5e))) (q (q (w 0x221414f89208f5f 0x133c1f383cc9423 0x284e2c285870822 0x258c50ac6bb0e4d) (w 0x11bc09484d892c7 0x28664ad8494942f 0x286e27982c50e3d 0xb1450ec25304d9)) (q (w 0x28863108720943f 0x47a511c51b13a9 0xd142d74a2580f2 0x28a638986d0944f) (w 0x15d2515c6af04d9 0x264c4004a2d8852 0x9f2517c661077a 0x1c243a14a3184a6)))))) (q (q (q (q (q (w 0x28d640387729467 0x16a42d782070c95 0xb4416f81e8946f 0x1451a87d485a3) (w 0x94c1354a35877a 0x28ee40387d49473 0x124a51ec6a50b3d 0xccc23c4a3f8a66)) (q (w 0x290e22d8a3e9483 0x16a2522c32d08f1 0x19042d54a478c82 0x292e356827c9493) (w 0xb8e16982e303d1 0x1dea526c22b0135 0x74c2d7477b8efa 0x1df6355859c83a7))) (q (q (w 0x187c38d4a4f88f2 0x1c4c12e86d094a3 0x1bf438d425d88d6 0x294e38586d08e27) (w 0x13b452ac0cd08f5 0x234419988c894af 0x296e199847e94b3 0xf3252ec4290aed)) (q (w 0x1a8434d84090c7e 0x80434c4a5f864e 0x94c1404a618d42 0x1a64530864c94c7) (w 0x299e38881e894cb 0x12534c42f0ae9 0x11ea3b9c7750ee6 0x221a3bac26f0d5e)))) (q (q (q (w 0x188438d4a6b94b6 0x29be1ec871a94db 0x2102538c1c103d1 0x10a41ca496192c2) (w 0x29d652c847e94e7 0x1c6a3d5c7ab03b5 0x1c6a53bc47b0d4e 0x1a942ce4a798d52)) (q (w 0x1f563ea83bc94f7 0xb3e16e82cf03d1 0xb7623c86a70e3d 0x16aa53ec1e10615) (w 0x13b423f46458c8a 0x2a06507826e94ff 0x20ea52eca5d10fd 0x2f41314a838a76))) (q (q (w 0x98e196847e817b 0x16aa542c07f02ad 0x1aa439f4a878c86 0x2a2e27484789513) (w 0x1db63b7876d0009 0x29b23b7c4ed0ae5 0x18745334a8d8dfa 0x299e0e188788c3b)) (q (w 0x125a547c7090e89 0x136c2434a9188b6 0xd442d74a938182 0x2a5e3578496952b) (w 0x2a6607785290949 0x1c7a54dc083014d 0x9b254ec26d0d52 0x3042454a9f858a))))) (q (q (q (q (w 0x220c29988949543 0x299e53388ac9547 0x284054808508a1 0x1474243445182f2) (w 0x2a9e07c8840954b 0x9b2554c45b14ad 0x2ab61628aab819a 0x1292557ca5908f1)) (q (w 0xb0c38e4ab188ca 0x3e442a4ab38c52 0xef44c987e4956b 0xb9a2a8c5511327) (w 0xb144134ab78556 0x263e37a898e9573 0xbaa55dc6a70925 0x16aa174c2e903c2))) (q (q (w 0x1222175c5af07d2 0x1bd45084abd88ca 0x2afe27c871e9423 0x1a6a560c4f912f1) (w 0x16fa561c6a107ca 0x1cea562c4970d56 0x13e423d4ac78ca2 0xebc22486089593)) (q (w 0x1282565c4b30756 0x154c2504acd8aae 0x11b42534acf88d6 0x7a2568c6f3020e) (w 0x11f2165c2cb05ae 0x162c2e04ad394b2 0x2afe37e8abe95ab 0x278a56bc4130cfd)))) (q (q (q (w 0x170a56cc65b0cba 0x163c2e54adb8d56 0x2b7e2a3895495bb 0x16fa570c18b0b05) (w 0x10f42c34ae38d4a 0x11e2573c51315cb 0x155c2c24ae98722 0x14542c34aeb8872)) (q (w 0x14142c04aed8886 0x188438e4aef8aa6 0x25342a3885295e3 0x2b6c24b4af3922a) (w 0x2bd61b1849895b7 0x73257bc4ad1561 0xa26114828900aa 0x173a57cc6350e51))) (q (q (w 0x39c2444afb809a 0x2bfe37485ce95fb 0x2bf2580c42d0739 0x161a581c6e308ca) (w 0x1dec0024b0587ca 0x2c1e37485ca8ef7 0x128a584c5530945 0xc244ff4b0b8ab2)) (q (w 0x27fe1be83b08613 0x170a586c55912f5 0x18743a24b0f8b16 0x11242fb83b09623) (w 0x2c5628784869627 0x2c5e16c82cd03d1 0x2b2258cc5471079 0x163c2e44ac9819a))))))) (q (q (q (q (q (q (w 0x2c761be8b129637 0x1d2c3a3866f0c39 0xef451d87c2963f 0x230251dc33d0f87) (w 0x1d2a590c85301f2 0x257a3a4c7490d7a 0x144526474b8066 0xa260cb828880a3)) (q (w 0xe3233dc61b0cf5 0x186c33e438d864e 0xe2619383888cfb 0xd621c3c327070d) (w 0xc941a94359864a 0xd56192835486a7 0x12a21abc32506ad 0x65c0e644a98966))) (q (q (w 0x73e0cb81ce839b 0x19fa1c5c3270715 0x1864324467f8c36 0x192e30c864a8c93) (w 0x6d2326c6190c99 0x65c14241b5832a 0x2f615980bc850b 0x2b5a159c4b11605)) (q (w 0x1844319461b8c36 0x18c630886308c67 0x6f2317c6110c5d 0x6440df41bd8322) (w 0x6fe18e833c8323 0xdc219ec31f06d9 0xc7c1b7436d863e 0x69e0c781a686df)))) (q (q (q (w 0xcea1b8c6130cc5 0x184c332433b863a 0x198630986608cc7 0x6a22c6c6150b19) (w 0x12cc4e341a9831e 0x257e36c8a488ccb 0x2a1a4e3c6df144d 0x1b7c54a4a278db2)) (q (w 0x29363718afc9493 0x297a509c3251425 0xf2c4b541e383c6 0x10062a1840092d7) (w 0x258a52fc61315b1 0x63c2d849638e12 0x16c63bc8004831f 0x123b8c7710009))) (q (q (w 0x1e9c0ed40058eee 0x1de63d481da8eef 0xef20edc7ad03b5 0x1f4c1de47a78fa2) (w 0x1eb63eb83bc8f53 0xef23e8c7d90779 0x1fbc2c643bd8fb6 0x1f5e3f9858c8fa7)) (q (w 0x16323ecc7ed0b19 0x1fac2c647db8fe2 0x1c1e40687068b1b 0x1e9a3bbc8090eed) (w 0x20242c647a79012 0x1e5e40587968b1b 0x1de23b8c80b0ee1 0x202c3d447799016))))) (q (q (q (q (w 0x1f6640587d88f53 0x1e623c3c8070f0d 0x201c3d04799900e 0x1f2e40387ca8f43) (w 0x1f4a3f5c8070fe9 0x200c00247d3900e 0x76e40181da800b 0x1e323d6c8030f59)) (q (w 0x1f9c3c9478d8fce 0x1f163f387c48f27 0x16c23e6c7e70f99 0x1f9c3e845b18fce) (w 0x1e763df879c8fa3 0x1e923c7c7bf0f1d 0x1efc3db47a58f7e 0x1ece3df87b28f6f))) (q (q (w 0x621e2c3c50031 0xc9400c43298652 0xc9e1938018864b 0x62195c32b0031) (w 0xf2c00c43c18782 0x1efe43e80188797 0x623f3c8e90031 0x238c00c47ed91c2)) (q (w 0x1fc646380188fdf 0x623f9c8ef0031 0x23ac00c47f5915e 0x201e47280189007) (w 0xf3200cc89b0031 0x218c1e64017802e 0x3600683cc9013 0x2022009c0130799)))) (q (q (q (w 0x66405e43cd90de 0x6660cd832a817b 0x1f6a195c1930fad 0x64c2c647d78326) (w 0x1f660c987d88b1b 0x1efa0c9c1930fa5 0x21ac3f347bf90b2 0x1f6e43287ec8fa7)) (q (w 0x1fc23f3c8670fdd 0x21cc3f947ed90c2 0x1fc642e87f48fdf 0x201a3f9c86d1005) (w 0x216c00c47f590d2 0x200e1e1896a8033 0xca2403c6ed12c5 0x19b4404c013001a))) (q (q (w 0x9aa405c46912d2 0x156c404480d93d2 0x119c30c863b1016 0x143c243848d08d2) (w 0x1a458e46198db6 0x11241a483b29013 0x1bc42e7480b8bfe 0x914172485b8386)) (q (w 0x1cb439386a30e1a 0x217630086d90c6a 0x218e31b84430d31 0x21962aa855b0025) (w 0x1924435c2090e55 0x12141f486c710df 0x143c24686db090e 0x226e17c897490fb)))))) (q (q (q (q (q (w 0x22be06b80e50f7d 0x231e22486070761 0x23862fc86670d35 0x28cc3a382310615) (w 0xd943b948e38e12 0x239624a849908c6 0x23a62a2853f0fa1 0x23ae49985e3128d)) (q (w 0x23be48085e71265 0x258e42685e71089 0x25ae2f185e911ed 0x27a645c85e71161) (w 0x240e48185e711e1 0x2a1e2ec85e31269 0x15f2437c86f0e4d 0x2b5e2ad8a958872))) (q (q (w 0x1c2424183e910dd 0x2b6628786db12ee 0x228644e85e71141 0x2bf649885e711fd) (w 0x28d2581c32d0915 0xe7251ac45f08ba 0x283c1364b1d8852 0x1cac10089ee9647)) (q (w 0x1c243a342018e5a 0x91c11f81e893df 0x2c9e2968a0a964b 0x2ca621084270779) (w 0x15ca595c6230d0d 0x1ff43194b2d8a5e 0xf6423f4b2f8fa2 0x2cce12d827e9663)))) (q (q (q (w 0x15ca59ac4dd08f1 0x2ce626e8b378a5a 0x2cb259dc6eb13dd 0xfb43244b2d89ba) (w 0x1abe357827e967b 0x2cda59fc70d0e55 0xfac0464b3789c2 0xbe429d87409683)) (q (w 0x2d161bb83aa9687 0x1cc25a3c3ed0e55 0x14644dc4b4986e6 0x2d3632885be9697) (w 0x5c3f64b4f8b16 0x9f25a8c00d0026 0x3bc2524b538d52 0x3400987ee96ab))) (q (q (w 0x1bc05547ef9282 0x1d4c4f74b5780fe 0x2d6e26d847a96b3 0x1bc00684370155) (w 0x109c2bb406f80fe 0x2d7e179873e96bb 0x16725b0c4030d0d 0x1c7449e4b638c42)) (q (w 0x1eea49ec6110c2e 0x1eee15182ff03b6 0x2d961f5803306a9 0x121a5b3c6170e35) (w 0x9643584b69895e 0x2db6380871e96d7 0x1bac3a64b6f857e 0x84c10a873c96e3))))) (q (q (q (q (w 0xc8418e847896e7 0x84c10a874096eb 0x2de63a989c096ef 0x18443d387f90c61) (w 0x8445a98b7296f7 0x1e9c3ee4b538426 0xde425044318862 0x1dec3e347dd8dde)) (q (w 0x2df618e80230676 0x2dfe23284af0949 0x167a5c0c74f1465 0x18445b34b838c2a) (w 0x18ac19b8a4e96cf 0x170e02285c2970b 0x28d25c3c58b0b3d 0x2dd423d847f066e))) (q (q (w 0x2e2620185be96eb 0x10c2e14b8b87fa 0xcee1e8833a8b87 0x16725c6c6670d41) (w 0x10743ea4b8f8b16 0x1b7416a89c09723 0xf5c1ee85a29727 0x2da62328b68972b)) (q (w 0x2e5e13a86c90e55 0x2e6630b86130e75 0x2e6e3a7875311b1 0x2e6c46f8761128d) (w 0x23743ab894c9737 0x16725cecb9b128a 0x1b745cb4b9f87ba 0x2e861bc85c8972f)))) (q (q (q (w 0x2e0a5d1c6670bee 0x164c3584b838c22 0x2e9e53d871c974b 0x1f4a5d4c0390649) (w 0x1f4e00680170026 0x1d1c3a686670ed5 0x119425789b29757 0x1bac33385d0975b)) (q (w 0x2ec62948952975f 0x2d425d4c1951751 0xf545274b5191ae 0x18542ce4bb387a2) (w 0xf9c2924bb58c22 0x19b45194bb78912 0x2eee31e89c09773 0x25625dec017064d))) (q (q (w 0x18ba5dfc3d107aa 0x7ec5e0c7d10ffa 0x2f1640286609787 0x199c25586cb0b91) (w 0x1d325e3c5f706f2 0x17241448bc98d8a 0x1bbc3338baf178e 0x4242534baf86f2)) (q (w 0xeaa5e3c6f306f6 0x11942554bcb867e 0x2f3e22e8478979b 0x2c7a5e8c70d0e5d) (w 0x2c425e9c7570602 0x1d5c12482410602 0x2ebe2fb8bae9623 0x2f5625784650fb9)))))))) (q (q (q (q (q (q (q (w 0x1ca25ebc3790761 0x4c5d44bd98e1a 0x2f76006835497b7 0x2f7e29b852d0fa9) (w 0x1fba59ac45d1669 0x15ca3f7c941002e 0x9040f4494189e6 0xdec5de4be18492)) (q (w 0xf442ce4bbd86e6 0x2f961a183b297c7 0x2f9e4fb8359075d 0x173c2e4822d0399) (w 0x2fae20583b097d3 0x2fb61d8802d0751 0x19f25f7c3590751 0x2cec5198bf18462))) (q (q (w 0x2fd602483aa97e7 0xca25fbc6fd12cd 0xd641d54bf988da 0x2ff63368a6497f7) (w 0x2ffe31d851912ed 0x2e22600c79d034d 0xfa41aa4b8986be 0x30161af83949807)) (q (w 0xcf25c5cb8b0ae9 0x1f143fe4c07808e 0x8c3e2c62f037e 0x25623fec47b03f6) (w 0x1c7a604c62b066e 0x73c0ec4c0b8dfe 0x303e0dd8280981b 0x30461fd83f70b7d)))) (q (q (q (w 0xd6c1ca4b8b9716 0x305629c85749827 0x2e8a60bc55d0941 0x104c1c44ba38dd6) (w 0x104424f83869833 0x14d441d4c1b80ae 0x307e03c887e983b 0x3f6002878901f9)) (q (w 0x29c05480270119 0x29e353894e804f 0x26d2610c4330b09 0x7941874c238ca2) (w 0x52c046430d861a 0x2a40ff802f07de 0x10441c6402f8146 0x7fe3768a8e8297))) (q (q (w 0x1212187c5290925 0x18d43934c258a1e 0x1ba43338b10984f 0x12e0258afa9623) (w 0x208257dc6370d45 0x187c2ce4c29819a 0x30b608284a49857 0x30be44385e3111d)) (q (w 0xca2618c753151d 0x10441c44c3380d2 0x30de4a98892986b 0x255a61cc53512ad) (w 0x17844444c3b81f2 0x1f040df4c3d90fe 0x177444747c18eda 0x2082620c889187f))))) (q (q (q (q (w 0x14d42b74c4385b6 0x311e2f4888e988b 0x312606a80df0f7d 0x16aa625c5350ae9) (w 0x11942534c4d8b1e 0x3b406e87be989f 0x3b60bf881281bb 0x314616d851d1315)) (q (w 0x2dea629c6570e75 0x1e643ea4c5583ee 0x3166232848298af 0x316e25c83450905) (w 0x313a62ec50f0e59 0x11242c24c5f8212 0x318e2c786d098c3 0x31962418037090d))) (q (q (w 0xc7c24b80f91085 0x94c35848438642 0x31a60b88a6898cf 0x15ca635c29b10f5) (w 0x12f44c64c6d82de 0x1124259857c98df 0x3ac1a3848498e3 0x31d6227858298e7)) (q (w 0x19cc63bc3750b91 0x199c3a14c798dd2 0x21c0994c7b8dd2 0x155c219857e98fb) (w 0x32062ad874898ff 0x129a641c3490755 0x81c0da4c858dde 0x322616d872c990f)))) (q (q (q (w 0x122a4d9c6ef1365 0xd1424445a78b4e 0x2fbe5f68bee9917 0x1b6438482d90e51) (w 0x1e640d44c8d8c86 0x323e36d8b148f33 0x324625384110ac5 0x1222649c6e50df1)) (q (w 0x121a64ac48707ce 0xdfc3984bb7976e 0x326632785be992f 0xad615a82b10e8d) (w 0x17d637285f50df1 0x1212649c5ef1925 0x15c2524c9b8a1a 0xfa43244c9d8942))) (q (q (w 0xe061c084a2993f 0x16ba650c6350b55 0x1542534ca386a6 0x18d431d8354994b) (w 0x1d0c5f88746994f 0x322e36f8c8a97e3 0x12bc5a5c6db1695 0x38c5524ca988ca)) (q (w 0x11942588aa58db6 0x32b61be83ae9957 0x2bfa613c6d9184d 0x2bfe1be858f038a) (w 0x32be35e86c71939 0x1602582cb050e59 0x15fa658c7630312 0xd041d54cb3887a)))))) (q (q (q (q (q (w 0x31ac4624cb5887a 0x32de12586a298d7 0x270e25489c30025 0x2f6265cc5590af9) (w 0x89434f4bd98c6a 0xe0608183809977 0x270a405c0731015 0x1a4081837b196a)) (q (w 0x32d6105864a9387 0x16ba65ec4691915 0x154c5064cbf8b1e 0x2be636c8af89983) (w 0x1362628c6db18a1 0x1d22661c5550e1e 0x1c9a662c40b081a 0xf841f284830d8e))) (q (q (w 0xbe413f4cc78db6 0x332e03983aa9993 0x333637783790ba1 0x26ca667c46b1939) (w 0x2140554cd188da 0x10d43504cd3888e 0x335e0ce85ac99ab 0xeaa338c6710d35)) (q (w 0x40c25180690816 0x336e1c484a099b3 0x279a66eccc50d3d 0x31624f3c0e70962) (w 0x11ac2524c59868a 0x338636585a899bf 0x1b2c2d78c870b51 0x11241d94c878d72)))) (q (q (q (w 0x32f606b8cbc99c7 0x1c9a672c75f13b5 0x1b6438486350e9e 0x33a610d837099cf) (w 0x120a675c07b0765 0x25da676c50f0db6 0x1cb2677c50f0ea2 0xf0c2b14cf18552)) (q (w 0x33d60b7894099e7 0x2ee2558c6f31561 0xc7c5a64bb98ab6 0x8140da4b4d8646) (w 0x2fb41f48358840b 0x10e45fe4cf78752 0xa025fec755077e 0x5c3f34cf992e2))) (q (q (w 0x1f9e4838013001a 0x128c252838517f1 0x8f434d49078dde 0x2fe639682e30cd6) (w 0xe1a67dc6e90b91 0x33f62e585cd0dde 0x33fe1ee84c90779 0x17425d6c6ef1759)) (q (w 0x278a680c6670dd2 0x1b5a681c2f105ee 0xe40da46d78976 0x341e17088269a0b) (w 0xe52684c58f10b5 0x189c212871b07ae 0xb6c3b0872c9a17 0x7a41718bd09a1b))))) (q (q (q (q (w 0x31c067877a97a3 0xb7627582dc9a1f 0x3306281846b1981 0x3446219843d0025) (w 0x344e2f085e91269 0x9fa0ffc30903fd 0xaa40f44d1592e2 0x345e39587270412)) (q (w 0x1c74010877b19fd 0x3466135871f04da 0x305a62cc6df18b1 0x286a60bc6eb08d6) (w 0xb0c38f4d1b8dfa 0x10ac0b885749a3b 0x95c01280fc9a3f 0x11dc136827104a6))) (q (q (w 0x41425a84a281fb 0x34262f98d089a43 0x1eaa4dcc50d1371 0x7dc39047998f32) (w 0x125a691c2c304d6 0x349607d8281008e 0x1982693c3f706dd 0x15646904d299002)) (q (w 0x71e0e38adc9a43 0x279a218c3d10861 0x322a56ec6dd0a1e 0x2a3a695c465095e) (w 0x1cba696c6670dd2 0x163c5d04d2f8572 0x34c61ec83949743 0x1cea699c3e906a5)))) (q (q (q (w 0x25e269ac6fd0a66 0x102467e4d3789d6 0x11743584d398b9a 0x217c14d88569a77) (w 0x172c209838690af 0x19b466a485b90b6 0x130e26186f890bf 0x275a37cc4db1489)) (q (w 0x82c32449d7898a 0x13a45ae4cd587e2 0x34f6060827096bb 0x2c5a69fc6c70915) (w 0x1ec08f4d418cde 0x351620585869a87 0x13fa6a3c7030d61 0x12e42c344ff87a6))) (q (q (w 0x1bc40e34d498892 0x352e1ad83ae838f 0xd4a668c10119a1 0x110c3514d4d8072) (w 0x12dc4d94d4f8c76 0x2c162898b049aa3 0x354e0c3844f0b09 0x119436d84ad1629)) (q (w 0x355616d89fc962b 0x55c24286df16c9 0xc8c3eb4d57890e 0x64e19181928faf) (w 0x1632195c3230655 0xc8c3ec458d8646 0x32d61f88cb48fb3 0x34b2646c7531919))))))) (q (q (q (q (q (q (w 0x12bc62c4d2d8e9e 0x32f625f8cbc98b3 0x33424f3c6e313cd 0x1d846aa4cd1896e) (w 0x202626288089aab 0x2c3a56bc75515ad 0x176456a4b0f8bb2 0x316e36f8c5a9ab3)) (q (w 0x31fa663c3e3198d 0x1b645ec4c7f8966 0x317e3798c5e97b3 0x33fa405c4c51015) (w 0x141c4014cff8c22 0x2d3e2eb8b4e9007 0x30225c3c5d9170d 0x12dc4e14c0989ea))) (q (q (w 0xf261e48bfc9387 0x18624c8cb9d1321 0x1d4456c46198eaa 0x2cbe3088b2e95b3) (w 0x2d8a5f9c6eb17e5 0x1ba45d54b638bc6 0x2fe62fc8bf89757 0x17362e686bf0ba1)) (q (w 0x2eca2e8c4f51709 0x13d45df4b8587a6 0x137427483bc9767 0x2e5c36385a6977f) (w 0x2f6a2d3c72b0e5a 0x33540ab4b97802e 0xcac3584bdb8e5a 0xd8c07982790ef6)))) (q (q (q (w 0x124c24a895306ca 0xccc19a885718d6 0x9e622d847908b6 0x1f025fec1a504dd) (w 0x1d4451947c190ae 0x31d63aa8c7499ab 0x209a6adc5351081 0x142c4f54d5d8a2e)) (q (w 0xf9c6a649eb8e16 0x84c52585c09abf 0xd8c2df4213842a 0x2c0a525c58b042b) (w 0x2c0e249839508b2 0x1cb23e9c92b0fa5 0x15f216fc63d05be 0x153a495c4490972))) (q (q (w 0x125a6b0c7a90fca 0x188c2ce4d6386c6 0x12aa198c6ab0662 0xa026b2c6eb08d6) (w 0x11e212dc0f304b6 0x342537c4f514de 0x34642b876d0f0a 0x245a6b3c1730aed)) (q (w 0x21526b4c53b0a6a 0x21266b488490a66 0x25ac49685e711f9 0x151c17c8a189ad3) (w 0x28f45784d6b81f2 0x20440b9881e947b 0x5bc0b8880e9adb 0x7dc318480f9ada))))) (q (q (q (q (w 0x35b635585a10b3a 0x1a2a6a2cd450b01 0x314a108c2110436 0x12b46764c538d4e) (w 0x1a2c0f88b2e9adf 0x10c07f4b2f8d0e 0x128a6b8c27f04fa 0x128a6b9c05500b2)) (q (w 0x278a6bac049009a 0x16842cf83d90c4a 0xde45674d7790ae 0x1945fd4d798dde) (w 0x14f439d4065800e 0x25b439e4bfb8e06 0x35f63e7836e9af7 0x326bfc5e70729))) (q (q (w 0x1c9a21dc4450876 0x15ca6c0c86f0c86 0x297a6c1c57507a6 0x215c3b64a5f90ae) (w 0x1642b80048edb 0x28d23b8c8570ee1 0x215c3bd4a3590ae 0x1dce42b87728ef7)) (q (w 0x1eba2d8c8570b61 0x215c3d847af90ae 0x1eae42b87aa8f63 0x1de23bbc8570eed) (w 0x215c0ed477990ae 0x239642b88e483b7 0x278a5bac85716e9 0x215c5be49e390ae)))) (q (q (q (w 0x1eee42b87ba96fb 0x3f2681c8571a05 0x215c68c40fd90ae 0x343e42b8d0e9a33) (w 0x278a3ccc8570f31 0x3bc24a4857883a 0x361e3d181909b0b 0xa4c4604d898b62)) (q (w 0x13fc3d687e09b17 0x2e862f88ba089ff 0x6a26c6c5b10f5d 0x17cc2e54d8f8f2a) (w 0xef26c8c58f0386 0x1e840de4d939a1e 0x10a434541bd8f56 0x3400987f49b2b))) (q (q (w 0xef23fac91d002e 0xbdc518491d8ef6 0x41c2524d978372 0x30c26ccc46d0de6) (w 0x1b2450a4d419a82 0x2a3c3598726942b 0x12d42c34d9b8e12 0x8240ab4d9d8312)) (q (w 0x65c5384d9f8416 0x47a6d0c5cd14e3 0x16a6d1c1031aea 0x16e0818d731aea) (w 0x63a558c1051561 0x63e135826d0042 0x1ac59280810141 0x1cec1fc86869ae7)))))) (q (q (q (q (q (w 0x9a42d14da58cae 0x369e19985e708fa 0x36a62a1835d0925 0xd8c1b28d0f0655) (w 0x7740f282e49b57 0x36be0d0826a9b5b 0x1f52512c4b71449 0x2a726d8c5310a56)) (q (w 0x24726d9c4f9019a 0x12fc2424db5865e 0x36e61a380e51b6f 0x36426ddc1b70b95) (w 0x3044e94dbd8de2 0x37062f685ca9b7f 0x370e2e580590b91 0x37163ea87cb06dd))) (q (q (w 0x9e26e3c21b0321 0x129213cc6fd0a66 0x98c2d64dc9896e 0x373631489e29b97) (w 0x22326e7c2bd0f5d 0x1ba43a2488d8536 0x35f63bd8d7c9ba3 0x34162d58d050b51)) (q (w 0x12526e9c0c11439 0x1ba46184dd581e6 0x376606b83269baf 0x2d601b80b5064d) (w 0x9f26edc5110b05 0x11946b74ddd9512 0x1b6c2328c649adf 0x136c23c4ddf8a1e)))) (q (q (q (w 0x223644688d69bc3 0x69a46bc26908fd 0x7ec2cf4de38042 0x1e41d84de583e6) (w 0x37a664e8cda9bcf 0x379a6f5c77b0f9d 0x1d5434c4de7896e 0xdac07d8ada9bdb)) (q (w 0x1bfc271871a95b7 0x329602c8ca49bdf 0x278a6f8c7b11009 0x1bf438e4df38caa) (w 0x37de26f8a5e9beb 0x278a6fcc5330add 0x11f26fdc6250c46 0x9541354dfd8666))) (q (q (w 0x14dc32d873a9bff 0x380e3bb87f89c03 0x1ec25b4c6db16d1 0x132438d4e058436) (w 0xaf438e4e078dfe 0x7bc4f14e098e02 0x162c1998b629c17 0x1a2c0f886869c1b)) (q (w 0x38461ee86869c1f 0x492709c4e90aed 0x1de43cf42a7854e 0x1c6c1e986869c2b) (w 0xff41ca4e178c4e 0x38540c84e1987f2 0x387622d8a6e9c37 0x374a4b3c70512cd))))) (q (q (q (q (w 0x145c6444e1f8572 0x25b438f4e218ec6 0x38960f6826a9c47 0x194456386a50b81) (w 0x2b6e0dd8ada9c4f 0x35c66b880050f11 0x2692714c1fb0d19 0x12dc6a149a58666)) (q (w 0x38b606787729c57 0x38be20183f90d15 0x1dea6f5cdeb1a4d 0x1d444f74e3181f6) (w 0x2ecc313868c9c67 0xcdc5cf84789c6b 0x38de1ff89b4973f 0x13f271cc5430926))) (q (q (w 0x13f23d6c7ad0fc2 0x349c24944fd8772 0x302e2718c0a8fc3 0x2d42683c2d51a0d) (w 0x21da71dc5050a2a 0x3074442428d851a 0x1cbc37d873a9c7b 0x3906343893a9c7f)) (q (w 0x1ed616481db0f69 0x309a721c75f13ad 0xd7448e4e458e12 0x72c2e74e47866a) (w 0x139427b891c8397 0x18543584e498196 0x17dc6804e4b8c2e 0xfdc1ff86869a03)))) (q (q (q (w 0x2d7e3828b5e9c9b 0x1cfc1ff87030779 0x36ac6a34e4f8e82 0x116c199832f1c8e) (w 0x17fc1d44e51818e 0x1cfa729c4c50892 0x33ea72ac7050546 0x395e2f686670b1e)) (q (w 0xd8c72cc7d10fad 0x1f5c3584e5b86ba 0x209416d88ac9cbb 0x7fc18188609cbf) (w 0x7fe44686ed151e 0x223418188610611 0x13d427187d49cc3 0x35766ae88ce9cc7))) (q (q (w 0x13f26ffc2bd1bfd 0x87404944fd876a 0x234472288d88127 0xd94723421d91ba) (w 0x3dc6874e45865e 0xcbc72283bd092e 0x3182723c0c708b6 0x14fc7234c61898a)) (q (w 0x1d844674e478a8a 0xc41024e658ebe 0x1bb41818b588063 0x399e3b18924840b) (w 0x39a63a98751119d 0x399e7348e6711bd 0x2c2697cd2f04d9 0x1b642d74e6b81e6))))))))) (q (q (q (q (q (q (q (q (w 0x23245028c609cdb 0x3702737c827119e 0x3706374858f0cce 0x1cd639a86511cb9) (w 0x392272ec6c50b51 0x17b42d440c5818a 0x2cce0798b329c93 0x6d2738c29711bd)) (q (w 0x39c445541b58c86 0x39262c78e489ce3 0x7a2180c88d0601 0x223440341e9911a) (w 0x284e4468a12900f 0xb3a171c88d05c5 0x223451b42cf911a 0xb2e44682ca946f))) (q (q (w 0xc22532c88d14c9 0x223458b4309911a 0xb4644682d0962f 0x802006c88d0019) (w 0x22345924201911a 0x4e4468012964b 0x219200bc88d002d 0x22340374865911a)) (q (w 0x2f4e4468bd280df 0x2f825eec88d17b9 0x22345884be1911a 0x2ef64468bbc9623) (w 0x345a4e1c88d1385 0x22345fc4d17911a 0x34464468d1097f3 0x10ea5e8c88d17a1)))) (q (q (q (w 0x22345cb443b911a 0x36864468da0972f 0x29c26b9c88d1ae5 0x22346a04a71911a) (w 0x2dae3808b6a911b 0x1fc200cc00d0031 0xbbc6b04d418522 0x2362739cd0313c6)) (q (w 0x31423e4e6f9cde 0x3400b87f0818b 0x5c00987f28fe3 0x34946c947f3801a) (w 0x39de1298d249ceb 0x39d612985d11ce9 0xa6c4f089af1126 0x14ac2988c6b08b6))) (q (q (w 0xfe45b04e7992f2 0x18847038b619ac2 0x21fc630888e9cf7 0x17443ac8a411cf6) (w 0x116c14d8893110a 0x39e44ca8c6b0a52 0x39dc68749959082 0x39f614d88949cf3)) (q (w 0x21da4cac99510a9 0xef468782911cee 0x224c43a85d108f6 0x261c14d8c6b08b6) (w 0x17464ca853f0a8a 0x39fe03d860719c5 0x31ac22d8e75135d 0x23744c3889912f2))))) (q (q (q (q (w 0x26542a2853f0ba2 0xb2e33782ca8ba3 0x6600b80130031 0x18040d686390b55) (w 0x2214630887e932b 0x1d5c41d85351c8e 0x20840bd8c6b0a52 0x6e42e24e75819a)) (q (w 0x1c5c1c886b10fae 0x38d434586890f82 0x1d2418d864f046a 0x20ea71ac2b90b62) (w 0x1ebc71a82ed12ea 0x348c2d8818f057a 0xa4443b82531cee 0x223c60e88850eb2))) (q (q (w 0x31c410817b1cea 0x8c4c38875019a 0x2254449847b08f2 0x31ac2e8852908b6) (w 0x8de11b81749c6b 0x18040d686390b59 0x38d614d8e349ceb 0x5400580111a81)) (q (w 0x3a066b188d29a83 0x8de3c882370f55 0x3347378e471081 0x14a422d847913c2) (w 0x233c46c8755118a 0x391e71a88df1ab6 0x1f5c0dc86550b89 0x1c5c5b04dab9b56)))) (q (q (q (w 0x132e6d586b10996 0x1c5e1da83b70a9d 0x94c38b84cb0f81 0x1fa406380230b62) (w 0x132e22d8e771a1e 0x1eac26582f512e9 0x348c3b9818f057a 0x31c4d782531cee)) (q (w 0x11e401189871132 0x231422d8d5b1c8e 0x25e471a85d111ba 0x174614d8c1c8997) (w 0x1c5e00680170f7d 0x161428184331a22 0x21fc2628cb115ce 0x116c44281891482))) (q (q (w 0x132c3a985d10536 0x145c4c549798a52 0x21d4066882105b6 0x221436c847b052e) (w 0x174414d845b110e 0x174673e84cb12f2 0x1a3c5ed49799ab6 0x1cb435986d919aa)) (q (w 0x2d862c187090e56 0x238c07c86e91d01 0x26f41698841115a 0x3574502858116c2) (w 0x11ec06080cd104e 0x399c46789e10526 0x174443c88df12f2 0x132e294845b0996)))))) (q (q (q (q (q (w 0x9aa2e8c45b1cf1 0x17cc65f49798d52 0x2d8614c8892937b 0x64265fc4c51a85) (w 0x25e438f4d438b7a 0x131403d88c69b57 0x38d66c58892918f 0x391e30086350b59)) (q (w 0x39fa73cc365092d 0x162c2d04e7d898a 0x20c04286489cff 0x125a740c1570e5e) (w 0x44e07781131a96 0x207a6a5c0fb1cf1 0xa4c41d4a07940e 0x3a1614988849d07))) (q (q (w 0x26f2743c27713e5 0x2a42744c6e1035e 0x3e441e4e8b81de 0xbd41618e729d1b) (w 0xef42e88975143a 0x8f412281e89d1f 0x2ccc1538e6a9d23 0x9bc23e80250ee6)) (q (w 0x116c73b82530ba2 0x3a0c41f42a78f1e 0x13a43ea82a71d07 0x13246358531177e) (w 0x132c4f0853509da 0x1fa4687847c9d27 0x13246b0854f07ae 0x1f8c15387de8a9f)))) (q (q (q (w 0x39dc264854f09fa 0xa6c46744fd88b6 0x3a4c3f1c8850fbf 0x3a4e14888788fd3) (w 0x62474ac17d104d 0x3a661498e929d2f 0xe741ca80410a9d 0x3dc73c454f9c32)) (q (w 0x21dc102887881ef 0xbd46c34e799126 0x25d447482811ac6 0x131443f883b01f2) (w 0x136c43c87590b02 0x13d4129845b1cee 0x27844d78c6b1d2e 0x23a63f485290996))) (q (q (w 0x23640128e7b0f81 0xa6c3aa89d308fa 0x131465f85810182 0x31ac2b38529071e) (w 0x1db41618d8e9b0f 0xccc19a80fd13a6 0x35841fc854f08ee 0x211427a84c918d6)) (q (w 0x125c07780f31b0e 0x132426d8d6107fa 0x13d422d8e770ace 0x27844d78c6b1d2e) (w 0x153e47487e90996 0x31ac26485451d1d 0x7b404e48e989ea 0x23a42a741f583ea))))) (q (q (q (q (w 0x26bc3f485670996 0x350c358454f93c2 0x1dc4383879f11d3 0x11f406780c70ba2) (w 0x125c17a82ef07ae 0x3e44ba87ad0502 0x13242a784fd0a8a 0x39dc3f485670996)) (q (w 0x26bc635825308b6 0x16540d444fd93c2 0x1db438387950d62 0x4ec1608e6b0ef6) (w 0x9b423e80250576 0x13f406684f913a6 0x26bc73b825318d6 0x132c264845b13c2))) (q (q (w 0x132e14988c28277 0x225427ec29b11bd 0xeb209dc13b0a9f 0xe44464807b0c0e) (w 0xe4620d832d06b6 0x15822cac4130e85 0x1c1e4f78a8f082a 0x205a3f4c50b16a1)) (q (w 0x5b40bc8575085e 0x255c07c883a9a87 0x358614d813b135e 0x4ec4d78aa712ad) (w 0xa3c43a413b9ac2 0x1bfc2664aa790ee 0x361e74689f29ac3 0x3126c7c32d1cf9)))) (q (q (q (w 0x139422d835d1c8a 0x1c5e0098716818b 0x1fc614980130fe1 0x642735c5471075) (w 0x96c5998e7b842e 0x1ce417b88e89667 0x1ac2474c27f0502 0x741cc4e5b9cb6)) (q (w 0x36d2746c33508fa 0x1e940c84db5866a 0xb3e16782749d1f 0x396a74dc6590e79) (w 0xc7c22d86fd09c6 0x3a761958d469cb7 0x1bc4684861b1b21 0x36466b5883c8c37))) (q (q (w 0x237274fc1f704d5 0x396a750c7650ebe 0xccc18e8e4504ae 0x396e32c86889c8b) (w 0x31c06787731cc5 0x3972751c47d08f2 0x309c30086350db2 0x232473e88d89cbb)) (q (w 0x3a9e3d087d49d4b 0x3912754c17d197d 0x1bf470e8ea309c6 0x21da722c45b1b52) (w 0x369c6d74ea39d26 0x1de467f86b10656 0x1e9410b873905e2 0x23a4140827f0f3e))))))) (q (q (q (q (q (q (w 0x94c22d849106c6 0xe526d3c54318d6 0x36d41de8daf87a6 0x125c74680f30ef6) (w 0x31ac22d8e771b4e 0x150c29e89e1135e 0x16f41b74da78276 0x1e8c39c87cd0d62)) (q (w 0x1244474828104fe 0x32fc422436f8a86 0x3040668a070923 0x24723d1c5670e73) (w 0x11f413783d7004a 0x125c07780f30f46 0x14f42a18da706de 0x31ac22d8e7704a6))) (q (q (w 0x26bc4f0813b1136 0x18940d085a286df 0x1ac433087ab0656 0x1c0c5fd82f705e2) (w 0x31ac12987ad1c9e 0x371c3a047a3900a 0x7bc71247cd9462 0xbc404987ab013e)) (q (w 0xe7403087cd05ee 0x5dc3d183d307be 0x1e0c3c8877f0f3e 0x17443b9876d0ee2) (w 0x226c129847d019e 0x4ec72283631b52 0x116c73b899d018a 0x31ac4f0895701e6)))) (q (q (q (w 0x1dec74e4093935e 0x24c19a83331b6a 0x94c09d8da906c6 0x2674635845b1cee) (w 0x26bc4f0895701e6 0x159c39c847c8127 0x1eac17b8e4e813f 0x940f9877b0ee6)) (q (w 0x3f413781779caa 0x24c04f847707ae 0x26744ab80ef01e6 0x116c73b825306de) (w 0x278409d889b18d6 0x1f7a04fc567135e 0x3f604f813b0a66 0x13a426e82a70fa9))) (q (q (w 0x36a40628093177e 0x226c635845b1cee 0x255c079899d0276 0x5da049c9af13c2) (w 0x11f4137826d07ae 0x272062cc6b04a6 0x9aa0bbc1f903de 0x1eac0ba817703ea)) (q (w 0x100417b82f10aea 0x13a45df8e4f07ee 0x1e444ce8c6b04a6 0x1dfc03187df02ef) (w 0x33c2e887730eda 0x3cc04980c5019a 0x27c07e899d12ae 0x226c635845b1cee))))) (q (q (q (q (w 0x24e4d789e10276 0x3a9204fc7350d0d 0xf6404f87df0536 0x36d41de833707a2) (w 0x94c299853d0a86 0x174423c832d0276 0x31ac73b80cf0b62 0x116c049847b018e)) (q (w 0x1f7a04fc9e1135e 0x3160608a070922 0x6fc1de858b1a8d 0x15bc1fb83d11a4e) (w 0x255c72880ef018a 0x1f1c3e7809f133a 0x11ec06680cf0ba2 0x39dc129809308f2))) (q (q (w 0x4ec44d8c6b08b6 0x226c41d89af13c2 0x24e4d789e10276 0x31204fcbe10635) (w 0xa6445240c5819a 0x27e207ec0931116 0x185c22d86b104a6 0x24e07e80930c2a)) (q (w 0x16b407eccb50075 0x6fe0d68a268277 0x30e20fac66b0b95 0x17458041f981f2) (w 0xdbe7478bbe854f 0x2b8a1e9c75f184d 0x18042d543df8ca2 0x29ec53644018c6a)))) (q (q (q (w 0x9e627582788923 0x1cd62d583e90c95 0x213a39ccd330b55 0x15942be478395be) (w 0x1c9c1df83c307ca 0x2dcc72d47a390de 0x1f360238d7c8f8f 0x34ca474c1ed0d11)) (q (w 0xde2d785ab006e 0x170248ec4eb08f5 0x195632a89f98372 0x5a513c6271b99) (w 0x35da536c5050a2a 0xb6c44c4a7b8d4a 0x86c39e4ae39046 0x30e622d84789603))) (q (q (w 0x3352609c41b1825 0x16b2699c6730dd2 0x148a6a3c6370682 0x25fc4294da7899e) (w 0x373632785cc9b8f 0xe1a712c363169d 0xd242d64e458ce6 0xd2407e86050362)) (q (w 0x9459140fd8362 0x1acc35f85ae9c9f 0xa041fe87cc9ca3 0x1f3622d849712ae) (w 0x36c44ce8d270add 0x349e56f8840933b 0x278a72dc2350d15 0x1eea746c4f509c6)))))) (q (q (q (q (q (w 0x260a3ddc281042e 0x284c73e4e8f8126 0x15ba509c449118e 0x110c2c347e18fc2) (w 0x3a9644d88409d3b 0x3632755c1a113c5 0xd6c6e64ead8376 0x3abe3818ac69b9b)) (q (w 0x7a257fc60515fd 0x2efa11dc2430476 0x3a4433842439a1e 0x1ed2758c2d305c6) (w 0xcb44de4eb383e6 0x10943d64eb5833a 0x3ade06688368f5b 0x21c23f4c51f0fd1))) (q (q (w 0x210275cc1950802 0x32341804ebb8a8e 0x262a75fc7471d7b 0x10544f74ec185b6) (w 0x1252761c7090e8a 0x68470a4ec581f2 0x17ec2614e158322 0x17ee28187168987)) (q (w 0xc026dac31d1b69 0x25fc4204ec78c7a 0x34b476389c09d93 0x196432b8a7a9d97) (w 0x29ee5af87410e7e 0x1b642d481b50b5d 0x34b4763869a836b 0x173a763cb110cce)))) (q (q (q (w 0x25fc4e84ecd80aa 0x2e5c21a86a29d9f 0x16a43858be10682 0x3b3c4d74b978b56) (w 0x328636c8ca09d9f 0x2be45ec86c5172d 0x22225cbc6350db2 0x3b1c44a4ed18536)) (q (w 0x6d2763c5d510b2 0x4c00b800d064a 0x3af44f78ec3099e 0x262c4e083ed10b2) (w 0x1b642c788950dd2 0x3b4e2ea8ec7185e 0x2c5c6ebc6751bad 0x30bc44a88591d7a))) (q (q (w 0x2462763ced31d8e 0x1c1a48cc91f0bc6 0x3af44c589ef099e 0x172a4f7c6d90dd2) (w 0xa6c7634ed38cea 0x3a3c7678ed104ca 0x21d2747c9e11306 0x3b3c44a4ec7852e)) (q (w 0x1146f54ecf8ea6 0x255c2b780ad0196 0x14cc22d847b147e 0x3b3c74740cb89da) (w 0xd240d889bc9bd7 0x21544248c3a937b 0xa6c6f54855891e 0x3a3e14d888e9bd7))))) (q (q (q (q (w 0x21644478b97110d 0x24c2ea829b10fe 0x3b3c3b08e8e9d9f 0x260c04985dd0bb2) (w 0x2aac4e64ecf9bd6 0xb6c15c89af04a6 0x24a767c9e11d9e 0x37ac76789830bc2)) (q (w 0xb641808dd69bd7 0x17fc5cb4dd7962e 0x3400987da972f 0x176444447db802e) (w 0x274c2cc89ba9d9f 0x319c45245998126 0x24b42ee8926914b 0x1a6c3358b16925b))) (q (q (w 0x2f665ec8be09dab 0x1e043f0806302ed 0x1dc43b987cf0a66 0x33c06385d1018a) (w 0x5de22d8e7712fe 0x1f864dd8eb513a5 0x3ad64d78deb1d91 0xf841f38bf910b9)) (q (w 0x10042d481b106a6 0x234c31a86d90b1e 0x179c2f088d911a2 0x1754430838f0bd2) (w 0x25d44d7485d90f2 0x226469682ed1082 0x2fe66f58eb511be 0x3ac64308eb10fd1)))) (q (q (q (w 0x136c7588a55104d 0x234410e863515f2 0x116c5fc88d30bb2 0x21e444c85d50e2a) (w 0x24c75a88df0e12 0x1a046f5898f11b6 0x7a45388ed2843b 0xd045234bf98dd2)) (q (w 0x1b442378b51148f 0x31e45fc8eb184c2 0x163c4de87ed037e 0x234c36c8aff0dd2) (w 0x23642f185dd11a2 0x3ad446f8709043a 0x11c443c885d1192 0x236c04985d510c2))) (q (q (w 0x8764c3898f1bd6 0x7a453886770b95 0x1af4385870d16a2 0x3bc3e6485d90c2) (w 0x33c06381770f9b 0x179c12985990196 0x23144d780930bb2 0x236c43c889911aa)) (q (w 0x178c46c8b9d1cca 0x263c46d80930e2a 0x3682065cdeb043a 0x19ac11e869d073e) (w 0x1cbc41382e305a6 0x217461c84db09da 0x6fc2d4832d0682 0x24c2ea88610b1e)))))))) (q (q (q (q (q (q (q (w 0x399436c898f11b6 0x21e410e88d10c6a 0x15ba0bbcdeb1192 0x38fc26d84790722) (w 0x24c22d8a3f0b6a 0x14cc4c78deb11b6 0x8743408b9d1cca 0x234431a86d90e2a)) (q (w 0x32c0bb88d310f2 0x2efc52242d39bd6 0x25440ce85d11c8e 0x116c129826b143a) (w 0x234c46888d5118a 0x21e416982b902ee 0x87444c80cb1cca 0x1a720bbc9af1bd6))) (q (q (w 0xf845e8866b047a 0x16a40d8835307ce 0x209c2c781bf0802 0xe3c2f08aa911a6) (w 0x399431a887902ee 0x24c2ea886108e2 0x226410e898f11b6 0x37ac06588d10db2)) (q (w 0x31c3e680c482ef 0x25fc12987e1019e 0x97c745828a818b 0xd6c1be82310fda) (w 0x34246de861b0de2 0x159c06288ad14ce 0x26f446287330ed2 0x232443c85dd11a6)))) (q (q (q (w 0x236c04988d90bd2 0x2fe475887ec818b 0x1c243748aff18f2 0x26f40df80c511be) (w 0x21e446488d30b1e 0x5dc46c85e90bba 0x226406588d10db2 0x236c04985d510c2)) (q (w 0x261c10e898f1bd6 0x32e31e81e8818b 0x1ae435a812b09b1 0x8763348c7682ef) (w 0x17ea12fc63b0fdd 0x17b462642d395ce 0x100633e8a8e8723 0x21ba261c6e50985))) (q (q (w 0x3b0c200459987ca 0x17ee15482e48803 0x37ca2ccc5990e4d 0x37c542461b8ca6) (w 0x1f860198b408f9b 0x359242ec4b31af1 0x1bbc5d049bd8aba 0x29c62588ab0947f)) (q (w 0x2722542c4ad1bbd 0x17fc6a349c9826a 0x1b5636a8c929553 0xcc2558c7511771) (w 0x1d7c6a743318bca 0x16e25b805a9683 0x8725d0c19b1d71 0xc8451a421d8bee))))) (q (q (q (q (w 0x34663580d0946b 0x35f23e0c31d0f81 0x1d407e4bb9863e 0x284e2628a1281fb) (w 0x35ca63bc53b18d1 0xc7451d4c938016 0x351e18f8dc49477 0x37ea513c611144d)) (q (w 0x184c30d4d4f8c22 0x84e0dc82128c37 0x2812001c0031665 0x4440894b339a86) (w 0x44e5c18d768223 0x292a5d0c6d91741 0x6146494a4b8bb6 0x350e1628db29927))) (q (q (w 0x130a599c17b1665 0x20ea261c6d30eba 0x10242e44d6592fe 0x1cb438680ca9ae7) (w 0x140c3d140cb8e56 0xa7443c4d778e16 0x10f4219800c9af3 0x27065a389c09afb)) (q (w 0x37025a3c5551a21 0x3344124da18452 0x3adc4554825912e 0x228c066882e9b67) (w 0x17d63ad85f49b8b 0x221a3adcecf110d 0x21fa6efc87f0bce 0xf841a94c47988e)))) (q (q (q (w 0xdf41934deb873e 0x3a440f18bf89be7 0x3bc1ad8a9097f3 0x37040e888e09bf7) (w 0x18d436c83910e9e 0x391e2da849291c3 0x1b741688b3f03d1 0x179c2ec88f8967f)) (q (w 0x23dc2f089269d17 0x199c58348f79d16 0x21ce0cb819b10e6 0x4c00b800d0331) (w 0x24b6543892c8333 0x1ade36286b70e55 0x23f2543cdfb075d 0x177447c4b0780f6))) (q (q (w 0x1d7436b4e8b91fa 0x6d401a8c248daf 0x17c41a289c70972 0x146438b41b58b1e) (w 0x14746444eb18a0e 0x3ad66eb898a9913 0x292475bc0350909 0x8fc1004eb986a2)) (q (w 0x21ac4bb42018636 0xa2a11fc6db0e12 0x1d3c492486b84a2 0x3ac0ab4ec98ebe) (w 0x17c44e340eb80fe 0x7b434649c78b1e 0x8940f44ecf83ee 0x70c378885a844b)))))) (q (q (q (q (q (w 0x163c0d88a4890b7 0x118438184cc9da7 0xb043d744cd8a7a 0xcc43ea4ed78576) (w 0xcc624a88e508c2 0x20ea472c25504d9 0x11c24c4ed99ad6 0x2cba76dc0fb0502)) (q (w 0x5c1924b2f9c22 0xd441a583cd0026 0x5c194848a9c23 0xf34009800d17ba) (w 0x34fe1aa8d3e97bb 0xc7e18f83210925 0x1d7425d86d510f9 0x12ee36984bb0bea))) (q (q (w 0x3ac74080851a7d 0x3ae28e86db02ae 0x5a369c2ed12e9 0x1b4c69646d5942e) (w 0xefc1e185608da7 0x3a0615582e49a7f 0x34a76ec4610929 0x1e16635876d0f0a)) (q (w 0x375276fc02104d5 0x2cdc5c8446388c6 0x237a5c8cd830aea 0x37562948cb11d76) (w 0x1cfc54486fb1a5d 0x1fb414d87be9513 0x26bc75288de9a5f 0x2540504ea58536)))) (q (q (q (w 0x2c5c18a87e108aa 0x1cac6c08ced036a 0x4c38584671aee 0x1d8c2c38d45198e) (w 0x34bc0088ea50542 0x1b6c2478117022a 0x39406b84bd0a1e 0x384204ace9901c6)) (q (w 0x1fb43b1887d1a8a 0x3094287811f005a 0x12f4647846708d2 0x237c6b58840822f) (w 0xa820dac189115a 0x183c2d2848d0ec6 0x45c03380690096 0x1b04612850f023e))) (q (q (w 0x6d425e8c8f0d96 0x225a04ace99012a 0x3a6404a88ab1b22 0xf842068012812b) (w 0x11646ea8494822f 0x12f4287810d191e 0x212a04ac09501de 0x249418ac8b71136)) (q (w 0x25674c8095113e 0xf34194832519d9 0x110c009800d002e 0x275c2c38d451006) (w 0x16963af84bd0a1e 0x2542d28e990369 0x225e3d88bc4836b 0x2f1606180c90b61))))) (q (q (q (q (w 0x249418ace850629 0x28042d24d91836a 0x25604a8d91113e 0x331c363835519d9) (w 0x4542f785870f46 0x143c3ae84c301ca 0x17d437284bb0dae 0x25450886db0982)) (q (w 0x2f1476b4095891e 0xe4636c83908977 0x1306071851d17b5 0xd142ff8ce11915) (w 0x2ff2261c6db0c6a 0x141c43745ef8192 0x8141818d3f0e0e 0x81638486db0dda))) (q (q (w 0x1b6c28384670905 0x1b5e6eb8eca8beb 0x3b6c372c2f51c35 0x221c5f189e28ebb) (w 0xda42de84611116 0x126424a81b90ae2 0x136c3ad861f19f2 0xaec4c58af916f2)) (q (w 0x31ac38482b90582 0x68426188869403 0xd8c44587af10fe 0x12640dc82ef0b62) (w 0x31ac67c897515b6 0x130c3ad4a1181f2 0x30c0648a11187a 0x280450e826b0182)))) (q (q (q (w 0x14d40b780f90536 0x3b444e782530db6 0x21624e5cc511396 0x13c462a49cf8536) (w 0x23442b8859d0b42 0x5bc19683450836 0x181c41383af0762 0x11844648aa500f6)) (q (w 0xda41b185bd08b2 0x33e424c849506b6 0x14d463586810e2a 0x387c26144f181f2) (w 0x178446888c915f2 0x13c443c44c38bb2 0x272c46988410986 0x33742b044c38e12))) (q (q (w 0x13c63a485070e4a 0x130c4d584c31359 0x158620883868987 0x66c43985d30bee) (w 0x21022dec011032e 0x31ec2de86d70da6 0x1ccc37486670e12 0x1b4e26186db091e)) (q (w 0x59a392c0f90931 0x5bc07c85710272 0x3b6c2318785143a 0x20ec4d78253143a) (w 0x300c050801b011e 0x47408c848b0fc2 0x106c6628453030a 0x14a4673860b0d42))))))) (q (q (q (q (q (q (w 0x1d242788d9b0d82 0xc045f0866f111a 0xae416c82cd162e 0x31442b380c5091e) (w 0x47636d8bff097e 0x18f4180811b0635 0xd8c43f411b96f2 0x23e209cc0f90932)) (q (w 0x21120b3c81b0856 0x2712229c8110856 0x114c09c88150856 0x1d24294857102ce) (w 0x46c1278691101e 0x2de426d863d0602 0x314148811d1316 0x46e25f8c510db6))) (q (q (w 0x20e46a085350271 0x12fc447811b10da 0x16f463d411b8536 0x1c2439986d70cce) (w 0x25d445f411d8dd2 0x27bc383820505da 0x214475a8dd70a0e 0x46c374811d10e2)) (q (w 0x46e2b386db091e 0xbb41b18d2d11a5 0x22620b3c9750e4a 0xc044464205930e) (w 0x77453e445385b2 0x225444d883a89e3 0x1b5e3628af88b7b 0x309c72e870b1c21)))) (q (q (q (w 0x21bc1f484848e0f 0x1f8638486db12ee 0x31ea40ac1890b49 0x2c5c065481b8aaa) (w 0x21b621a83b08197 0x1c1c28385190fe9 0x3a4433881e890e3 0x18d4362870d037e)) (q (w 0x19c458b41bf8c02 0xc1464046718496 0x266412f8c5c90e7 0x2f7212fc50f0db6) (w 0x200c36d848d0c76 0x200c12f82b91ba6 0x376212fc50f097a 0x237c246c61910ca))) (q (q (w 0x231c73e8db9067e 0x97c287892b0972 0x119c1558cc284bf 0x266411f801905ca) (w 0x22ac2d2817d17fe 0x6612f850f0db6 0x15f212fcbff0fe1 0x1fbc30cc5650886)) (q (w 0x143c25e880304be 0xcfc24684ca84bf 0x24ac4638e7d1b72 0x123c00c84bd04be) (w 0x18645a840198a1e 0x123c28784bd1006 0x454243425f8e66 0x24ac25c856508ce))))) (q (q (q (q (w 0x1b6c247825f1a92 0x237a12fc7330a1e 0x123628784bd15ae 0x21042b2c89b135d) (w 0x1c1a246c48d1132 0x12fc5a541bf837e 0x12f40c4895c8c33 0x1b6c38485990fe3)) (q (w 0x39c3f0488d8a1e 0x33b2495c50f097a 0x3400b89c58652 0x15544328e11079a) (w 0x190428784bd1962 0x2a9474049cb99de 0x26642338cc318de 0x27be25e86db0a1e))) (q (q (w 0xf3400983250905 0x1b1c07280d7198e 0x1e8c43e85871aee 0x143c36d84bd0312) (w 0x12f40c48d448f47 0x21ce33c887290fb 0x26644398859162d 0x17ea439c6db0a1e)) (q (w 0x1034662896918de 0x12f46a2857d02fa 0xe0c2e94a018ab6 0x16621c1c6770392) (w 0x143c36d87f11396 0x193c61846778e12 0x122c5be86c11496 0x287456d80c10186)))) (q (q (q (w 0x162c2ce86db018a 0x28466898e8a8fe3 0x161a525c50f10f9 0x166425e87e1022a) (w 0x29f628786db0e12 0x1e8a5a5c4330af9 0x204a5bec50f10fa 0xf341944bc5814a)) (q (w 0x17ec6d6840097b7 0x1b6c4cc823f0292 0x156c69941498a1e 0xb7e16f8b3e8803) (w 0x1eba509c1891425 0x46c2614bdd85e2 0x47434086f5110a 0x21e44f0848f0db6))) (q (q (w 0x108c20e83bc823b 0x4dc09f84cd0ade 0x843bd87731722 0x118c4218a1d04d6) (w 0x3a8a09bc2531db6 0x210e08e85bd8b7a 0x2a9c08e8ed91129 0x11a4619411d9086)) (q (w 0x12fc6dc8487023e 0xbe407c8a189087 0x2e1c5c58eaa9433 0x5bc41d4b918b16) (w 0x46a5f1c57317c3 0x1f0a08dc6810dea 0x15cc2ba833b09c2 0x69473c8529145a)))))) (q (q (q (q (q (w 0x2e1c3f88b8b0b3a 0x3ad441088890b16 0x225443a82db0602 0x2164445888f10f2) (w 0x31438a887b110e 0x187c61782b90db6 0x82432483e9079e 0x1f0e5f088208677)) (q (w 0xcec3f8c87905b6 0x21d42b2883a8677 0x7241c3433b8676 0x186430785cb0b92) (w 0x1c5c5638b171112 0x123c42c888f10f2 0x2254299873b0c9e 0x1b1436386fb0e16))) (q (q (w 0xcec4bb87270d7a 0x21e20e4c6f50db6 0x72608e81c905aa 0x2c9404b8185004d) (w 0x29a42ba88130836 0x172219dc859077e 0x9c20484370c1e 0x5cc4098b25012e)) (q (w 0x2224410833b02da 0x2b1c64482d9162e 0xefc42c888f10f2 0x14cc39d864f0a66) (w 0x1b1435e86f5112a 0x1c8c384870d0df6 0x72436d83bf10de 0x14a45f141c9823a)))) (q (q (q (w 0xc1433c87490677 0x2c9404b80268acb 0x5b40b9841b1026 0x159455185730ade) (w 0x208416682d9162e 0x123c42c88791d62 0x9e28c851d09b6 0x30742b940978392)) (q (w 0x262c41084db17c2 0xb3636d81c998a2 0x2082100c1850401 0x29a40b681730982) (w 0x216436d82011026 0x1bec39f82ed111e 0x2a8c44a86db0e56 0x15ca100c48f059a))) (q (q (w 0x80426d851d0f86 0x123c43c82cd1546 0x22fc6b588508403 0x47404b8200859b) (w 0x1b045508a1c812f 0x1b6c0ff8a8f10ee 0x7b469e848a83ff 0x1a2438b823908ce)) (q (w 0x1ecc0ff864f0cf2 0x10bc43f8b29068a 0x15cc2ba8a2d09c2 0x3af4445887b0db6) (w 0x187c107887910b2 0x63a0ffc9770c82 0x193c13580c311d2 0x1d241298a1d15b6))))) (q (q (q (q (w 0x187c0ff85291cf2 0x222461f802712ee 0x3af46eb882110ea 0x2c5c16d82d905aa) (w 0x21644478879112a 0xae42c8871510f6 0x7fe6838ae2804f 0x1fc404b811d004d)) (q (w 0x25e2318784804f 0x1b6c43c81c91129 0x11646c24027804e 0x29e0538ac68393) (w 0xa32100c4bf0905 0x21d441d85331432 0x8061a282008473 0xa4443b8a191075))) (q (q (w 0x9e43c80270a66 0x169a146c4bf1915 0xe0c38b448b8db6 0x2cfc35e870b01ba) (w 0x216436d872b0916 0x9c44240dd8b1e 0x21e43a985bc804f 0x225411c8567004e)) (q (w 0x159c01388790ea6 0x121c0e48842804f 0x118c71841c9897e 0x25c476d4239863e) (w 0x118c18f877b0472 0x194c1b489888473 0xe0e5cc893e863f 0x122e39d821f0cc1)))) (q (q (q (w 0x124c24a80451a8d 0x13060718484808b 0x159643c8761111d 0x1c5a0e4c0e30391) (w 0x36da220c441086e 0x46c26145a7868a 0x9a08dc7611272 0x4fc50e44c38536)) (q (w 0x10a42b7813f8282 0x59c46f4141945a 0x237c4d386d282cf 0x1a045cd45bd818a) (w 0x130c0b388408c1f 0x59c261820482cf 0x59c26185bc82cf 0x59e261860f040a))) (q (q (w 0x2864102c4c31081 0x2864420416782ce 0x59e0b389ae8c1f 0x211441c81c9103d) (w 0x198651688d88393 0x226233cc1670986 0x351c6a7898d1722 0xbd4177845908c2)) (q (w 0x345424a8499008e 0x360c63580f919f2 0x108446a857309b6 0x269c46c88410aea) (w 0x59c26180c511a2 0xcc233cc9af0cf2 0x3e450e82531dbe 0xae40ff835d135e)))))))))) (q (q (q (q (q (q (w 0x147407180eb1606 0x236441388170852 0x5bc0b888d511a2 0x59c2618c6b0db6) (w 0x21041c7867902da 0x5bc42040eb8986 0x125422c8aa482cf 0x31407c89a7104e)) (q (w 0x130c0b3884103ff 0x3ae4d780eb0cf2 0x1c5450c84c31321 0x15cc26d8a2d018a) (w 0x19e63b08cb68663 0x32454482f71dad 0x19e44c88899026e 0xe0c3e883bd0472))) (q (q (w 0x180431a829919ce 0x164463580c50e2a 0x107420d8a2d1b06 0x15cc27084db0aea) (w 0x9c51686db10a2 0x8e607585910662 0x1d045fd82c11a05 0x1a745ce864f026e)) (q (w 0x106c211841d0d46 0x2264126813f0ade 0xa6426188d5102e 0x1c5434086010c6a) (w 0x5cc0758c6b004e 0x50442841378472 0x5bc14b883d02de 0x5bc42081370472)))) (q (q (q (w 0x14744c841378472 0x1c5450c84c3104e 0x4dc1028681018a 0x236209bc0eb0b22) (w 0x2cbc2b741418536 0x201433181410852 0xd8c1ae81910f4a 0x9fc023821708c2)) (q (w 0x33e424a89710932 0x31ac38a8a1901f2 0x3ac09b82050b22 0xa644114137804e) (w 0x4de09b89ae82e7 0x23244d3834519d5 0x8e630086350cf2 0x804198c29b1191))) (q (q (w 0x1b6c07c849508b2 0x198e30283b289c3 0x2c1c47e8345097e 0x136c27088448cf3) (w 0x9c09b80eb0ae6 0x12fc03d866289c3 0x106c2708663868a 0x138601380eb0aea)) (q (w 0x2112369c13f1079 0x1b4c2b7841b0cc6 0x13840b78167052e 0x138609b80eb004e) (w 0x8e601380c50471 0x13fc2308ec51089 0x23ec11c86790842 0x15cc6c1841b0cc6))))) (q (q (q (q (w 0x9c06287150aea 0xa6c0ff423998d6 0x20a420d866283ff 0x72426d851d0ade) (w 0x138411c816d03fe 0x4dc07580270db6 0x14d410240eb935e 0x184c72040eb81d6)) (q (w 0x1b142e941378c22 0x7fe3658a468393 0x32f41a28df3075d 0x81676984bf00f6) (w 0x234211cc5e91201 0x1d3c47085bd0bce 0x118639980eb004e 0x17a446882051191))) (q (q (w 0x138643085d50bc6 0x118446f85330c1d 0x22fc2f488b088c3 0xf941f085a889ff) (w 0x16f62f488448a3b 0x8164e381950409 0x183e2998a19109d 0x1262270c4e111b1)) (q (w 0x23422dcccf90b72 0xa6c33cc8d30bb2 0x2322369c0eb004e 0x130e07585e10986) (w 0x228c469860f0235 0x17d421a8b508237 0x12fc331829b0c32 0xd142d486cb068a)))) (q (q (q (w 0x175436d811b0986 0x9c369863501d6 0xa6c456411b930e 0x232208dc0270236) (w 0x2262261c8d10bce 0x46c013829b08c2 0x20b208dc9af130e 0x7fc30c44618bce)) (q (w 0xebc204838d0026 0x12fc03d86630bea 0x28440ffc3450db6 0x9c247860f925a) (w 0x186608d80eb0baa 0x1864013829b09c1 0x251a075c0eb0236 0x16f4428411b8472))) (q (q (w 0x20a42f488308473 0x16f62ea860e89c3 0x9e0758293004d 0x3ae46985e11191) (w 0x2402307c00d0651 0x227230cc9390bc2 0x234a369c8a30bc2 0x2342386c8d90bba)) (q (w 0x21e2391c8d90bc6 0x399408e87a5902a 0x9c442411d804e 0x130625f84c08f67) (w 0x221c4468e251129 0x29a3e1c88f0ec6 0x272c2c088950a52 0x143c0c4887d097a)))))) (q (q (q (q (w 0x21e43e18763111e 0x1ecc08e888910fe 0xcb422c8cec8f67 0x106c2948395129e) (w 0x62425e85870b02 0x272a3e1c3630a1e 0x27bc5a847f190e6 0x266411f86411402)) (q (w 0x208e28786db19de 0x17d2416c1870afd 0x19dc38b87a3068a 0x1d8c0c4887d15ce) (w 0x161a2fac4b90a1e 0x24ac2cc86c10292 0x1c243a88ad90fc2 0x21e20a4c50f0db6))) (q (q (w 0x221408e848f0bea 0xea208ec7b3004e 0x208a026c3b3009a 0x68408945f58fe2) (w 0x2d7c1b58217037a 0x2d3c56a8bfb13e2 0x162c32885471136 0x47401387de8227)) (q (w 0x123412f801886d7 0xa6443080271cca 0xdac08e8019902a 0x21f433b8b7c84bf) (w 0x2102246c50f0ec6 0x236446a831f0226 0x123c24688df11a2 0x12f4246814913c2)))) (q (q (q (w 0x24b41b58c6b091e 0x1abc6b1411384be 0x97e14c889e8293 0xc7e21a843f0019) (w 0x26421b5cb4d11d9 0x143c67287070ce2 0x18d430085910e2a 0x2de2357c6811742)) (q (w 0x233c49288710ce2 0x18d430086db0d5e 0x3143408ba11d92 0x143c0df83d28ce3) (w 0x1f8a0dfc6811742 0x292c33b46af804e 0x13f4383c8230cef 0x9c73386710d5e))) (w 0x9fb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1324114371378864147),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,626470506071762925143777550423),(19,1139527811834060887),(23,66800826099900788803485832),(24,98967322140813),(27,604184865318429938479321612437),(34,2150187986168168849249794175631432),(37,9076843046387410083975),(38,8560262142083443753095),(40,13825794191),(45,999917328266281095),(50,4624924243810295344893577338691719),(55,539803519761609985081052635269),(73,66527433515093),(74,76776124638478873618284631),(75,232759024621528827622867386372),(79,633898145016045481903791554720),(83,4685981958111276752969),(90,7342691439533838475398),(94,100067639189659),(98,16979255381),(101,633901773675301922483341738146),(104,1918587496001439842308),(109,7969952819276588228755),(110,348491185248211346031284063623825962926248),(117,1035937878343884905),(118,869287097865052176),(123,391858252457172999),(126,76171182104311845520310405),(136,8560194581488607092818),(137,76473044619837022843756631),(139,1076480171736342663),(141,9372026963314640625769),(142,9335088446320591970391),(153,66498963579883003948712076),(155,131948576833616),(156,60452489550662669649240095),(157,5111761501465224958596606862622853),(159,418865005472260125),(160,16107511920),(162,102265387180181),(164,3800421132488084480022),(165,1035950524204638342),(179,105559626096669),(185,92919201955868),(187,9039904516195933970589),(199,247607957346947703477347958790),(200,1324114368627269638),(201,218259904036963),(204,124809201172684),(211,1315079681447600132),(212,1315106069726666756),(218,5152358511949326915397789655236695),(222,32038674285319895036256262),(223,77380587593330983593222313),(227,8781695141208258961583),(228,9261373541367915528358),(229,74357498236005667501957255),(230,819750800968704134),(231,1035927981531652230),(233,73753035317191153525530791),(237,1806001728584532012),(241,633898146676441616215547707565),(244,102266259734690),(250,74357830281905344559308966),(252,436896998315450399),(255,626467786062473783474191409321),(256,9003042553245503996105),(258,8560329707623531749545),(264,508963937866604583),(265,468430989786751023),(266,4058752127208774099017),(268,30239925592079),(270,9076883578784056991945),(274,860289795288826018),(283,8032114009533614246626035360841756),(284,1080973869852729374),(285,837766848812695697),(287,9445881522747256512685),(289,2150175606465360032561456377667590),(301,47832447107091),(302,74357940935341591244529847),(303,123156644495412),(305,108308070047764),(316,38388006895679902000422967),(322,126456656355462),(324,105014636109975),(326,1031441426750709908),(339,5054916840133814157329),(345,118211795779765),(346,9445881518899099820187),(357,77077913407542564389929117),(358,1080963974650789975),(359,604169449632427742867517317268),(360,1139514621721690274),(361,5192923324204937818043848685060256),(366,563003285440069692),(367,77380587593326032837787810),(369,1139514621251829917),(372,1135012671898681500),(373,9003056068993060806820),(384,1148524020670759074),(388,1148522920622260386),(390,139650863194294),(391,122601385640006),(394,1008876141962518581),(399,1085487370991116421),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,224307217989731),(408,13423157320),(413,1004395082390667293),(414,12027664488512367419398),(425,954875284611965060),(426,1026932878649892996),(427,1026937276696404100),(428,1026937276964839556),(437,1080933736537448515),(438,12027736550504854511622),(439,17614339990118186069326309215617474566),(440,13503584177088541343790),(448,999917878962151559),(449,17046528094),(451,963883583378350214),(452,1035941177416278150),(453,1035945575462789254),(454,1035945575865442438),(456,9335137998565105508516),(478,15053020595190753755202),(480,923326993851793540),(482,932334193106534532),(484,77078319244940828349309135),(485,986377388634980484),(486,119860593524899),(489,9335178533710396661980),(495,4686026999605779816518),(512,1148557008704381135),(514,7933005284632488460420),(536,2271892346101135253289826121170960),(541,1013429776952729733),(544,981899631222128785),(552,4868332964281059952613237246247048),(553,77078356160951919358484642),(560,8412417925680925843484),(561,51682885427219),(578,990910679573102740),(581,906210496653181138927253831743),(582,76473413554725100346581185),(584,37783101313563761207640132),(593,999917878962077846),(596,1013428127551529110),(605,262463237855265752723526688774),(608,990909029500354717),(609,1026930679089143913),(613,139649319157814),(614,572007736318550042),(624,8855337961076086874140),(632,105565935550637),(638,76473007658770692093976663),(639,8855337975369738035254),(654,9003056068993060839629),(679,2080894),(680,2555846082063747991168796903096350),(688,1004420378071195782),(690,141304224088176),(710,213861857525859),(714,77380661420849020725223623),(716,633901773896676373164203933905),(722,1139543211977121952),(723,1031445275242733716),(726,1062977070777794724),(728,1823994134176776196),(732,3874280177923510427670),(734,626470203914045458185421004905),(737,468430992672219143),(742,1071984270166769830),(744,123615875171906914477318165),(759,454892702778236933),(762,77380661434350473959874728),(765,7084410015749225414812),(775,65894242622850079749456006),(780,9371981927318366920809),(781,279808000370424893023302664236),(782,1148555905367113890),(791,13429734148748914294828),(792,13429788193594314162220),(793,13429788191944442740780),(802,73753035317191154129543332),(804,1080994217999302828),(805,1135039063399170220),(806,1135037413527748780),(810,4169432591651031146543),(816,8855301899841662689312),(817,1031441426616492201),(818,9408852905719019782279),(827,77380661434356521273827521),(828,1035953271506673769),(829,1144046262788341966),(830,1080995317645164718),(831,1144046262788145326),(855,1139533865322225751),(859,1153060608063275196),(873,8486403092796035375156),(874,75566055071188231870718099),(875,9445872508951536099516),(882,2150187976797813011479619245957126),(892,121509256011858),(899,77380661434356521542361301),(902,1080990367292006505),(905,69827377856604),(907,119860593524904),(913,1080989267780378729),(914,423386198426705951),(918,1153060608667254972),(920,9408812373322977894598),(922,5111771407403501709985382514655396),(924,4949482416688578056022604863799428),(932,1153061708313116862),(933,108313439240333),(941,1035953269896061033),(942,144296673138186089538664762078392423342111),(950,1751936540138848260),(951,436900846605959197),(952,1769950938648330244),(953,1787965337157812228),(954,414377898519330836),(955,1751958533056086060),(956,1769972931565568044),(957,1842008532686258180),(958,486445941139333188),(961,8486074299785392349239),(962,3099179116718851145732),(963,3252501),(966,3318043),(967,3350811),(969,3318049),(971,3219749),(972,32040223829836485148057604),(974,3350821),(976,3252519),(978,1139543211977121960),(979,14352044320389790793794),(980,14499618272979467206722),(981,1783483730447679532),(982,168798831488399070400004514319924462108700),(983,1819512527466643500),(984,1842030525603495980),(986,37480611392548597035008028),(987,3350845),(989,2555846072391271383468504592400406),(991,92368775725188),(992,30225949719762040749342724),(993,5192923324204642566499796232364105),(994,277331515718200808123054522372),(995,4686022496006420889647),(997,3252551),(998,8117414157133615865989),(1000,14942340130748496445506),(1001,1026940575633997924),(1002,14610298737421724516418),(1003,222108194734179),(1004,216060880781411),(1005,981897982156275784),(1006,8523395679932775022793),(1009,1835104),(1011,981901280825409620),(1012,1139532215585603741),(1013,3252585),(1014,105562915258500),(1015,1144034165945630846),(1017,1035947774888738918),(1018,1008926177124515936),(1022,18611402971251436539972530031500501053),(1025,77380587593325485431103688),(1027,5192928284428129117191315299475606),(1028,1085494518890438791),(1029,1085493419378811013),(1030,3837377668281373466660),(1031,85771571437601),(1037,77380661420846272550281435),(1042,6715425576530815139861),(1046,8302034753247350751377),(1060,139652338819167),(1066,9371513496329654018103),(1067,17614238560735380151456110419145769004),(1069,574474002033391393988452622470),(1070,1040455223679312073),(1071,77380661380308926490812592),(1073,77380144857964065217847501),(1074,1148541615004549255),(1077,9076653868810755031091),(1078,72846340893922941464002696),(1086,9445746396616023728321),(1099,277332120402588641210264829996),(1101,572004985123282975),(1104,8412616116501197168692),(1106,6641377364520427208759),(1111,117109263868038),(1123,1085491218744918185),(1131,3394583752918373408805),(1137,633902378470275642222282490038),(1138,32989308690452),(1141,9372026978707803414633),(1143,9371972920119112179817),(1147,1035953272043544681),(1153,8412670170691841892436),(1155,69823657410009289765077124),(1164,8855464099249048592480),(1166,563003285440184340),(1174,1080990369707925609),(1182,16912310332),(1184,563003286043754525),(1191,463922444504809545),(1192,463924093772251215),(1193,69827377741886),(1194,572025878461472799),(1195,51682885672982),(1196,563009333223923780),(1197,69825297276990),(1198,77077323026176458423279776),(1199,9335097462319832735908),(1200,864760955832901687),(1201,1026930674324283422),(1202,1071984270166614182),(1203,572019281995743291),(1204,1153061708313116883),(1205,1026930674324349033),(1206,67624126308374),(1207,572008833883758614),(1208,51682885394454),(1209,34088551882774),(1210,391847256133115935),(1211,9445881522748330311893),(1212,67623992074276),(1213,9408839395470833500310),(1214,69827377725500),(1215,572004987136565279),(1216,73752444949314405024301189),(1217,120),(1218,9445872512251077689564),(1219,181),(1220,495453140528439366),(1222,990910679573217461),(1223,249),(1225,12950091770787864870978),(1226,9003096601389706879145),(1227,119308286689364),(1228,9408979022453115945148),(1229,1148557007965921461),(1230,4415991295129868275898312370162379153788649478),(1231,77077323035185857238147232),(1232,4464621033075656753200),(1233,119303454769224),(1234,3837377677628765970468),(1235,119309897203784),(1236,73753182891143743537709225),(1237,1572918),(1238,1581110),(1239,54),(1240,74357498236005668642955430),(1241,8523368657784919367830),(1242,69827377872990),(1243,9445872513898734330044),(1244,73752777004220180550230217),(1245,47834460618772),(1246,1148538315932745878),(1247,69827377872958),(1248,77380661434362020106969276),(1249,1031448024156020871),(1250,5132006768031404493342332089843844),(1251,1040457422299799716),(1252,10805813278),(1254,1277980),(1255,1581219),(1256,30),(1257,30240126828564),(1258,8117540287063462060180),(1259,9445818456959310438560),(1260,92368976642100),(1261,9445872508951536042172),(1262,1153060608666992819),(1263,1474612),(1264,52),(1265,262470492037476332793191841836),(1266,9445872513898734166197),(1267,120960709206197),(1268,8412616117600708796470),(1269,1153060607526084765),(1270,14362878038),(1271,77078356066364233898000556),(1272,572019281996005438),(1273,442420),(1274,10469425180),(1275,8560262140434176327816),(1276,4058752127208773836847),(1277,9445872508950931939516),(1278,9445872508949925167261),(1279,70126220906302428157116551),(1280,5192928275965058052566551132348588),(1281,117658549485654),(1282,10805813344),(1283,88517128732700),(1284,8302007697010540576904),(1285,69825297342526),(1286,9335052421375286984858),(1287,46733808001044),(1288,1080990367828877417),(1289,9445818456958035304617),(1290,1153060608667254963),(1291,9224371956933029240979),(1293,563017030140600349),(1294,32989040254996),(1295,562980193548083220),(1296,563012082607030332),(1297,7969952819276588228756),(1298,7933005263191206428817),(1299,309519165997544756919495245870),(1300,74357940935341590908985522),(1301,45633759518740),(1302,508960090515644448),(1303,2271904730338006202848682145497134),(1304,34088551882790),(1305,9445881522749001547998),(1306,32039670540121858879045636),(1307,623995533130310267332200071364),(1308,32989040255012),(1309,262473514794756239832910438404),(1310,37783101313563761207377956),(1311,1071983720276877513),(1312,454914145604223049),(1313,572010484829167686),(1314,108308070047826),(1315,76473561146694288360972489),(1316,8560320698775009263749),(1318,972894631594852533),(1319,3984965149814021595204),(1320,130300517498972),(1321,76473634987712128990462130),(1322,414377900465627165),(1323,436895898602479645),(1324,1026930679088848965),(1325,454914145604149268),(1326,7379454296350136172576),(1327,314470321470415540720478142508),(1328,9445818464106941382829),(1329,30240126844950),(1330,633901471333153050184327495884),(1331,127006479278134),(1333,8412471952932193509396),(1334,1013431426018943123),(1335,563017029335531597),(1336,122060220833975),(1337,4169432588350818664516),(1338,8412616123096320614420),(1339,563009333223923732),(1340,68726725247027),(1341,172882219891470141420192829401150930583583),(1342,77380661434356521475252437),(1343,436895897662758932),(1344,382843355278901268),(1345,92367500353631),(1346,1139534415213011077),(1347,574469467639149543709087555669),(1349,436895898602676292),(1350,572025879736918108),(1351,9445881522749001547966),(1352,47834460635158),(1353,9002984002601855197205),(1354,77380144799411771899838671),(1355,47833453846550),(1356,9076770979996205047831),(1357,62870636653085369849487502),(1358,563000534983155732),(1359,562979093835128852),(1363,11274731572),(1364,1085493418036633764),(1365,382838957232504861),(1366,562996686222671901),(1367,8412616123096320614482),(1368,9408979023553701355727),(1369,563017031214342189),(1370,1143983580423577623),(1371,9298023808193998979227),(1372,864776898751209525),(1373,67626274054214),(1374,9002984003701568995476),(1375,572025877857533981),(1376,562997787881611284),(1377,9445818464106941358256),(1378,4058752127208035762198),(1379,572024230469492830),(1380,562996688168853533),(1381,41210733388109899868707539066578862216),(1382,74357239914028594649227462),(1383,9076811514592278274246),(1384,972895730301067411),(1385,8412616123095850827796),(1387,9408924968811891458255),(1389,468430991934283783),(1390,1139534415213011125),(1391,572025877991710751),(1392,77379554490089513994952849),(1394,77379554481080115515695264),(1395,77380587521266241387438240),(1396,3394583760616297144391),(1397,77380144799408473029337248),(1398,77380144799408472357863581),(1399,77379554476576516559077533),(1400,563017031214735420),(1401,1144052858179518559),(1402,463922444504735766),(1403,9076811516241478590614),(1404,9445872513900143747260),(1405,77380144830940816776732848),(1406,9298185943824139755625),(1407,9408879935013365555335),(1408,572024227046481959),(1410,77380587521266241387331744),(1412,8302021240249378193558),(1413,9408852906269715513494),(1414,9408852906269715611798),(1415,544992186539229222),(1416,9408924972108614082722),(1417,72846304040972138493558920),(1418,1139534415213011092),(1419,1139516821281816738),(1420,810717758291107892),(1421,9076870068535266418886),(1422,4169432588350818648072),(1423,633902378211998707192077582498),(1424,1135007169977704471),(1425,382843355748802580),(1426,869296994543485073),(1427,69825498669118),(1429,4169459613798752714829),(1430,436899197338517535),(1432,490942942623146004),(1433,88521223053406),(1434,53332421550148),(1435,572010485097168925),(1436,572010485097603104),(1437,9445881522747390746814),(1438,1080994217999442092),(1440,9335137996365679403184),(1441,572017632325591071),(1442,65289669037080275546341511),(1443,9408852910117603582087),(1444,9408812373322977894601),(1445,77379554490089514531938505),(1447,572019281996062790),(1448,119860593524928),(1449,69822679752751),(1450,9076798002144061571095),(1451,62871559003799854209179781),(1452,9408979023552426025150),(1453,121501739794452),(1454,508960089911697440),(1455,69825297080351),(1456,16912916604),(1457,4612231016111485501508),(1458,125357748953229),(1459,8389484636),(1460,9335043411426850447508),(1461,563003834994483255),(1462,68725651243067),(1463,68725651234845),(1464,9408965508355497582782),(1465,69827176046639),(1466,262473817100029646078455365636),(1467,69825296998447),(1469,307042983687519092713074475052),(1471,9076798001594171465878),(1472,9408979023553701462238),(1473,58830852235300),(1474,468429892288651341),(1476,3837386691975651647561),(1478,77380661380308928101482672),(1479,486445941273698372),(1481,9445881522748330090677),(1482,468429892825489444),(1483,633901773564567404400195633314),(1484,8523702366),(1486,141295700902000),(1487,3837377684775725842509),(1489,9408924972110828986569),(1490,4501496501875354517541),(1491,4612172464368527114300),(1492,108312969494662),(1493,5172638446277990141194655717916862),(1494,1040449725718405270),(1495,77077913371529712034717864),(1496,122604070346814),(1497,68725181653069),(1498,58830852235332),(1499,5111771402567281864138860839272596),(1500,30830486416546749686530052),(1501,77380661434358721370620077),(1502,65894390187793823386845316),(1503,123314344747336099095494722),(1504,2271899778577775274351287710793772),(1505,2271899778577775274351287710793789),(1506,62870636630557474967060496),(1507,7969961829224622252167),(1508,9408947493957323702462),(1509,65289853509026811628535944),(1510,9076798001594171441302),(1511,50583642480708),(1512,626471413061253001856599474333),(1513,77078097884006443927306402),(1514,1040453574143418569),(1515,70126220906306276918108296),(1516,633901773564567400001813487778),(1517,65894242622850078675615876),(1518,122106193731488467680346156),(1519,119688342092277903713206338),(1521,756658070021177373),(1522,70125667467949770584162437),(1523,574473094970082794893887996036),(1524,609136625549358428175966994566),(1525,70125925758396699048984712),(1526,8560262142083443769477),(1527,574473094970082798742581878982),(1528,633902378359595187678180262094),(1529,633902378470248625024578281678),(1530,65289669010057028514799751),(1531,572025879736934462),(1532,2854842513474000280329566383196065650500247714),(1533,69826371084375),(1534,454892702778163205),(1535,9445881522748665798861),(1536,1842000837849948164),(1537,1067478469435760772),(1538,3837386682078973206596),(1539,12027664488512367419431),(1540,68726255427661),(1541,68725584339004),(1542,4706088535477877643381044008779910),(1543,463901001544548359),(1544,468430992672694351),(1545,941361730507317316),(1546,436893149621911583),(1547,1148538315999994054),(1548,1076486768202145926),(1549,122608969900183),(1551,92368708640840),(1552,77379554490087314904653984),(1553,572025879736934494),(1554,9335065929974743072916),(1555,9445872513900143747292),(1556,756690505009897493),(1557,1067410293070250052),(1558,9076798002144061571255),(1559,1080989266169765993),(1560,9408979023553499766974),(1561,7785431311700773118084),(1562,1035950523265114246),(1563,1134999473597694014),(1564,50583374045252),(1565,423386199433338911),(1566,1035937876733272169),(1568,1080990365681393769),(1569,1139516821281767452),(1570,436899747228942367),(1571,1080973873006977129),(1572,92369514045574),(1573,436896997979717663),(1574,9003074085041173471396),(1575,9076770979996407218326),(1576,1148557007496159389),(1577,572019281391935567),(1578,307042983687519092713074475045),(1579,10810269458237556883522),(1580,1031445275377049801),(1581,8449622216635707965641),(1582,9445872506202488479932),(1583,7969961830873688367239),(1584,9445818456959444656288),(1585,75566940623003906559590578),(1586,9003002018649834406021),(1587,549493036112338997),(1588,508960090515300369),(1589,67),(1590,436900847075713053),(1592,77380144799411771899830473),(1593,8117540287063193264261),(1594,77077913344508114605703313),(1595,572019281592836113),(1596,9408884439714182586569),(1597,9445881521099398504670),(1598,544759511306622050728527675525),(1599,8302025743298712903840),(1601,69218973103236599478550661),(1602,8523368657784919343254),(1603,70126147096801536703266948),(1605,8449581680390569533588),(1606,1148557008569901229),(1607,9335065929974743187604),(1608,5152341173534926822957440892027030),(1609,7121280977100065587333),(1610,9002984002601856114836),(1611,9408879927867479834831),(1612,1076417492459208774),(1613,8302007727800557535380),(1614,9076798002144061571207),(1615,1080994217999245484),(1616,9335137996365948010660),(1617,4949482416688578056024804088381572),(1618,9076770979996205637767),(1619,9335137999112780685444),(1620,1139528917520589001),(1621,139102651064477),(1622,70126220906298579530875015),(1623,1130525566757953671),(1624,9335065933273747882177),(1625,68010268698602297154412704),(1626,138554573168781),(1628,77380661308244735987212496),(1629,77380144857966262831538351),(1630,125908377215123),(1631,8301940149613870891156),(1632,1139534415481462938),(1633,9408852908469007302810),(1634,1153061706366836926),(1635,9445872495206566863053),(1636,571987392601514006),(1637,7969930299079227113605),(1638,8781695141207319584934),(1639,9076798003793396162695),(1640,127008023060627),(1641,72845344589573134576918664),(1642,9408979023553500029150),(1643,1062977070777794597),(1644,65289927291497307614773383),(1645,4990042282019735149658621567631494),(1647,9076798003793396162710),(1649,72846340934460285912645768),(1651,1148557009375502556),(1652,13503584177088541343783),(1655,1148557009039925461),(1656,9445872506202152755387),(1657,1144037465621381325),(1658,563003286043746333),(1659,586853704731496090487578239174),(1660,423386197419933718),(1661,9408911461862038323398),(1662,589329584920792348176835461254),(1663,15053034108739421585474),(1664,9408924972109151125670),(1665,2576128490155799620174094440783916),(1666,604186074354943536044875022504),(1668,1040457421293019305),(1669,37783433377475084505653318),(1670,9335137998564367016093),(1671,15089819494550180372486),(1672,1013429776953188487),(1675,633901773896676362166604251298),(1676,170161456337575601869779096912309474443270),(1677,572025878662783005),(1678,563017029805056045),(1679,436900845800644625),(1680,1148541614467629239),(1681,563000534513369133),(1682,391858251249369095),(1683,864760955832819767),(1684,14462751817976295047214),(1685,1031442526463664276),(1686,1148557009375518910),(1687,9798992004),(1688,4021858626415561875526),(1690,572025879535558743),(1691,563003285574426644),(1692,589329584920792349826102902918),(1693,549493036716564530),(1697,68725181423645),(1698,9445746396616225054880),(1701,391858252457369607),(1702,954875284611965093),(1703,279807395833728110513388732462),(1704,1040449725517078678),(1705,9445818456959444779153),(1706,1139543210634780829),(1707,4462664967283387205360403575185556),(1708,544996034964398118),(1709,105559626604631),(1710,1139532214645293084),(1711,995412079304810661),(1712,4612109407376003186714),(1714,756674562225774647),(1715,436899746758762513),(1716,1080989268317249641),(1717,69824827285535),(1718,901257829432703996034072281156),(1719,1139534415213011140),(1720,1744450652739608897727085804568580),(1721,74357719601440902302277839),(1722,999917878961578119),(1724,2039976),(1725,572017629976780822),(1726,1013429776953188485),(1727,4464566973385440542788),(1728,633901773896676373163666931885),(1729,53332622811168),(1731,98961885397015),(1732,30830043577577798159613956),(1733,138549807513654),(1734,262463237744553761983627837444),(1735,1085491218744680517),(1737,2150158272886700134584118252052486),(1738,4169459613798484222000),(1739,572013781216305199),(1740,999917878961954963),(1742,9445746396616157954241),(1743,8744747577974843482260),(1744,9408924972111030116527),(1745,8191327264454791561351),(1746,4686022496006420889679),(1747,8265145769249046364316),(1748,572004986935435337),(1749,563000534983155748),(1751,3837341644433029382212),(1752,119687567288493311217205314),(1753,9371756723147742289941),(1754,262470492295739760873408970758),(1756,120960574890117),(1757,9076870068535266394151),(1758,1071983720276615337),(1759,81917307691044),(1760,1148550411634647206),(1761,9076870068535266394247),(1762,8486313007608073199637),(1763,9297731038477850157111),(1764,9076798001593970139286),(1765,71335183677927803335647252),(1766,1044962118283944007),(1767,122106119944511073196294188),(1768,9445881521099197178046),(1770,76776124611461126560669783),(1773,77379554490085665703985309),(1774,572008833883758630),(1775,1026930677478531177),(1776,121501739794500),(1777,1315079681447600149),(1778,468429893160902701),(1779,8560257638483816398993),(1780,609136020754362200886062203080),(1781,954878033323925636),(1782,77077913403062607148753104),(1783,68726725238869),(1784,1652879341253935148),(1786,69827377856572),(1787,21104030009139818081447655068085469228),(1788,572010485164728400),(1789,109411541114965),(1790,454910297112125460),(1791,68723436593188),(1792,572024229798355023),(1793,1643872141999194156),(1794,15089936610131060293671),(1795,68726725271643),(1796,68726724976693),(1797,2150158270771006118243477641109550),(1798,37783396483986388941447241),(1799,508967238012370989),(1800,1031444175731146949),(1801,436895898468458528),(1802,2150187988282608288812496662601734),(1803,4612235519711716900941),(1804,468426593351049284),(1805,32040297616812779986280454),(1806,563017029469773901),(1807,103913848496181),(1808,1139540463197888669),(1809,4612100383681993433110),(1811,4685981958661636603942),(1812,4169432579004164341805),(1813,7933005268139679858836),(1814,119989023840511190087385094),(1815,508963938873499696),(1817,9408979023552627589310),(1818,16912449590),(1819,572025878461669447),(1820,572025877991931983),(1821,1013431426019229853),(1822,123156577378391),(1823,626471413061253009550160543838),(1825,9335137992517053128864),(1826,77077839584549018143350918),(1827,4095650118955552137298),(1828,9003096605238333579460),(1829,7181320242),(1830,508966138500735047),(1831,3136216737647807332357),(1832,1112516666678870180),(1833,8892362091551220351172),(1834,69825297096763),(1835,1148550411634647238),(1836,262474119626695511910847709250),(1837,797199263834374224),(1839,1139514621787815964),(1840,140200551833772),(1841,119688268305299409180672066),(1842,141304224686176),(1843,141304223744096),(1844,141304359002208),(1845,92367500337239),(1846,9335097462319832662180),(1847,77379443674457701771444252),(1848,17046683700),(1849,144295676237479092629783422816950273032236),(1850,1085493417432424617),(1851,391858251249393671),(1853,1324114369768120326),(1854,1085491218744901801),(1855,468430992873914404),(1857,442398),(1859,1499188),(1860,1040457421158785193),(1862,2535563671855448907461402672087084),(1863,16107708528),(1864,1085469776657326242),(1865,1499304),(1866,123707944345628),(1867,15100813340),(1868,183),(1869,572024230469156911),(1870,77380144799410672119685280),(1871,490925348289396781),(1872,141303419248764),(1873,1376310),(1875,10884056434532395089986),(1876,8301940149613669564564),(1877,17614319690372888063741565640496234533),(1878,17614360195764928077432756408097587204),(1879,572019281996005467),(1880,1139532216055480488),(1881,37480611392548597034950684),(1883,8117540287062857785477),(1884,70126147164368727669645445),(1886,9408979014204631015586),(1887,5192928284428645743144262272819362),(1888,9408979022452780179613),(1889,9445881522749001294014),(1891,12953387060),(1894,74357498236005667501695111),(1895,508963937866588197),(1898,42540427911505465924779328036943560866),(1899,14905446626656480772125),(1900,92367500271671),(1901,423386197420032007),(1902,51683154124822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506472,get4 s2506472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3092338c60503fd 0x12f450089ef1c22 0x143c36d89990ea2 0x27123d1ccef0c86) (w 0x3940098e11079a 0x1e8c50089ef01ae 0x1b6c4cc8751097a 0x33bc32186410a1e)) (q (w 0x47427e81128f47 0x2b1413d85c489fb 0x13f401383148f67 0x1f7e73281be862b) (w 0xd8c16686510f65 0x1f7c2478671108a 0x9dc013811d0226 0xb3618a84fd05f2))) (q (q (w 0x26ba3d9c7630f85 0x1ecc47e42cd859a 0x85442247b391b2 0x27c439e85470d4a) (w 0x123c33887b30ca2 0x9c08e81130fbe 0xb3627e8315059a 0x23d20dfc75f037d)) (q (w 0x16f42f081bf03fe 0xb3412f43158baa 0x9c08e8113062a 0x1c1c738425f891e) (w 0x13f60df80271cce 0x5041988dd5014d 0xc5416684fd0e66 0x12f40df850f004e)))) (q (q (q (w 0x474089867104be 0xa6c46940a7891e 0x29f2053c0a7023a 0x1641c341138ea2) (w 0x21e208ec5c90b96 0x1abc24787a5091a 0x6408981b48283 0x1abc05380270dea)) (q (w 0x79416f40198282 0xa6400c411383ce 0x2b43c240198282 0x25473485f4815b) (w 0x50600c80a7004e 0x1cb4320864301b9 0x143c43c876305aa 0x29c00c86af0282))) (q (q (w 0x9c3d1809481bb 0x19da0a0c019014e 0x9c04a81410ea6 0x6406e81bf014e) (w 0x6606e82990d5e 0x29ea013cd791121 0xbc439f40959416 0x4146a840a78e0a)) (q (w 0x156425984a081bb 0x24ec21481368283 0x6d6275871e826f 0x6fe23284ad0941) (w 0x2c6a12fc3331769 0x1ae425042cd8cd2 0xc565f6832485bf 0x1e12198ca2b08f5))))) (q (q (q (q (w 0x1dcc3ea8e6309ce 0x1640e6448d98d6 0x28da27ec5cb0b92 0x2fca2dec6b30d7e) (w 0x51c09645f58ea2 0xea0a3c0b90556 0x7841058207028a 0x19241cf83a3064e)) (q (w 0x1acc36c84a1193a 0x2e40a3872b0e5a 0xf1c4018454828b 0x316c2cc42078786) (w 0x140c38582070892 0x176c5c7420788ce 0x1b6c10345db8666 0x5140f3812c840f))) (q (q (w 0x9cc17241458172 0x16646c082ab0b5e 0x1afc1cf83a10e56 0x51425284a30d66) (w 0x1c2c1e1846b1982 0x16040be857d0892 0x159c6588a030a06 0x51606285030b02)) (q (w 0x4b4251800f0711 0xe220f3c2ab028e 0x1acc6f44273993a 0xe520f3c1e70e56) (w 0x2282155c8c914b2 0x6dc15589e914c6 0x44c34b868f1a72 0xd6c09686b70e5a)))) (q (q (q (w 0x3bc05c8147020a 0x1bbc66f84a1193a 0x106c2358cc103ce 0x11541e9817d1962) (w 0xf1c2be8581030e 0x5141e185030e16 0x3142818cb1119a 0x244c14f88828227)) (q (w 0xaae0878cde828f 0x11ac66081e70dde 0x44c0be8145028e 0x160438583c7018a) (w 0x81c46541138a06 0x15f42c08cb1030e 0x1cb2089c1130a06 0x64440414585b2))) (q (q (w 0x81e1b984a083cf 0x2e3a16cc5571695 0x104c34f42e58666 0xe860628882873f) (w 0x81e2ab84b3040d 0x30822ccc2fb1d35 0x2202324c4b30aae 0x1b2c2e943a18742)) (q (w 0x12822e9c6ef0942 0x1bac66a46718d96 0x1a5e08187be8cef 0x1abe20480130711) (w 0x1ade28185130e2d 0x222432882f91af5 0x21dc44a888f1076 0x3bc14886b715d6)))))) (q (q (q (q (q (w 0x1d8c2c286af0946 0x12d428985030312 0x1ae45dd867c8e0f 0xc041828311081a) (w 0x1bac59d86770942 0x161435787070ec6 0x144c25a81890ec6 0x155c35b43058a06)) (q (w 0xbe41414305860a 0x21dc53188ab107a 0x103407785d3036e 0xdfc20085850946) (w 0x1d8c18286b70aae 0xc1625a81890522 0xae416d8c291439 0xc4458287168623))) (q (q (w 0x16042a987631a8a 0x22043b18189096a 0xc4643a829110ee 0x11c41884305860a) (w 0x16142ab87168623 0x144c3b184b50312 0x174c38344018a06 0xf34204840d0cee)) (q (w 0x12d42bc8305032e 0xc44281851308e2 0xc12188c3110802 0xc16188850f10ce) (w 0x5c1e683251add 0x111421d87e70026 0x169466384548803 0x35142a984011102)))) (q (q (q (w 0xc441828d9d0b02 0xa5c25a81890ec6 0xc463598984860b 0xb7a200c5530225) (w 0xbe44b942df8d66 0xc1614d83048877 0x33220a0c6eb0281 0xa6c38b457981de)) (q (w 0x192425a840115ce 0xc163b18189060a 0x128c25384d50ac5 0x14dc32b874089ab) (w 0x19cc1bf8cfa8ac7 0x18a4310818e8b4b 0x395c2b087488d6f 0x373424945618eaa))) (q (q (w 0x68c2cf4707936a 0x232433088ce8347 0x1bac2ac8e328cc3 0x1cbc38487688f0b) (w 0xb40ec47698e5a 0x37023d1c1b10b5e 0x32523d2ce5700b2 0xef235dc6bb0d9e)) (q (w 0x1b3c25047b389be 0x31445946c38d86 0x24c46646cf916a 0x1ec43ff86328f87) (w 0x1f7e2138b2a8c67 0x12dc1d48ca50629 0xc561bc86ef19a2 0xe423f0c7cb0f55))))) (q (q (q (q (w 0x12d42c243918c6a 0xf5e1eb8dae8fcf 0x19da2a6c9930a99 0x136c39046778ab2) (w 0x30d425347f1890a 0x1194379810514e2 0x166c3f848158962 0x304460247f1865a)) (q (w 0x1c243a78af89047 0x20e628a8cb29063 0x94c06380cf1ae1 0x214671582a09087) (w 0x38b2433c0ef12e5 0x543f6486f818e 0x1dca005c0110016 0xd9c2e2401186ce))) (q (q (w 0x117c23d40158376 0x15da438c0c70fdb 0xe220b1c56f02c6 0x143457248738812) (w 0x227e29c856e911b 0x1f9a451c9cf0015 0xbaa3f3c7590ab2 0x25620cac19b032a)) (q (w 0x16fa0cdc32f0c4e 0x11f2175c5c1180e 0x144424245c188b2 0x23862ac8af68c4f) (w 0x23a62a985010b01 0xf3628685010799 0x19fa0cdc4f50335 0x23b62e785c9045a)))) (q (q (q (w 0x15ba47ac4ad0905 0x6844bc48fd89d6 0x2e9a489cab30586 0xccc6fe85a304d2) (w 0xb1c3e389e29257 0xafe27d84e7057e 0xd761ae8ea70321 0x3272273c4bd0c4d)) (q (w 0x154c64e44fb8aae 0x24ee0c4899e8c4f 0x1c3c3888bf919f5 0x31ec33385f90d8a) (w 0x1a9c24b493f8eaa 0x44e3a8811292b3 0x2bc24bcc0e50911 0x1bf43898da5057e))) (q (q (w 0x269423c42bf8c42 0xb361bf82cc930b 0x2824c5c0391d6d 0x5fe0bf80ab081e) (w 0x129c26784111c21 0x10463778465120e 0x264620984150945 0x324c9cecd17d1)) (q (w 0x2b324ccc51b0a12 0x324cfc6ef06fe 0x262e4c5850d0a02 0x25ca4d2c50d1d39) (w 0x18a439049c585da 0x2adc0ab42c7858e 0x1eec13f414f829e 0x1eb620f87ac8f77))))))) (q (q (q (q (q (q (w 0x25e24e5c55319bd 0x38c2734979868e 0x273e3aa8b8c89cf 0x27be2758bb30aed) (w 0x280631b86010d45 0x1492501c101094d 0x32505c3bf078e 0x326a50ccbbd06e6)) (q (w 0x145463e4a2b8696 0x37c08f4a4b8786 0x8ce119809a94d3 0x3aba53dc23103d1) (w 0x1f243e587a917be 0x1a841048a7a8f97 0x317a104c2a90d46 0x175c5c74a7b870a))) (q (q (w 0x1f2c17545d78c42 0x2a2632789b494fb 0x26d22b8cc110ae1 0x2bea550c9bf02ca) (w 0x2c5c5ec4aa3887e 0x135c36842418482 0x2ce05980b7094a 0x134420880bb0da1)) (q (w 0x119405984870912 0x2ce2c786ef0dbe 0x392205bc6ef0599 0xb3670880bb8c6e) (w 0xe22059c0090165 0x8ca208cc17199e 0x17a44534233882e 0x1b7c1aa44d7913a)))) (q (q (q (w 0x121424383e1074a 0x119425884a086ab 0x1b463798c2c874b 0x1e941c3489d896e) (w 0x12dc25043879cae 0x2a963ab8c7a914f 0x15da55bc2f9137d 0x25a43984acd82e2)) (q (w 0x2d8a56ac40d0812 0x197c7014ad98b16 0x353a32fcb7b0c62 0x7dc32f85630cb2) (w 0x303a2b1c59d0b42 0x1d8412045c38b86 0x197e0118a3a8483 0x2b8e3758ebd1d85))) (q (q (w 0x3afa572c53b18d9 0x16fa573c7530dd6 0x8b42e74af186b6 0x1bbc1bc858f0be2) (w 0x17d2116c67b0cfe 0x1cc61945f58ab2 0x2bde1df8cf28cf7 0x11f257cc6eb1701)) (q (w 0x157c57c4afb9ada 0xcbc5454af98cda 0x2de2f680b69517 0xe52245c48b0e7d) (w 0x14dc20e873b07fe 0xe74020836c87ff 0x10742b7436d872a 0x2d1c49d4b038a6e))))) (q (q (q (q (w 0x1bac5e94b0592ba 0x2c1c2298bba960f 0x321258bc7610dd6 0x38c5044b1b870a) (w 0x2ca60f985a29413 0x26d410f8e5505f9 0x1f443de86fd0e7e 0x120c05a84d885fb)) (q (w 0x1ef63878bf0816b 0x28ca595c74f17fd 0x1c243a38d170462 0x2cfe20e8c14965f) (w 0x2d1e36d874f165d 0x292a5a5c2b10449 0x2d360be800901be 0xfae01983eb06a5))) (q (q (w 0xccc310877d1bf9 0x1d0c3888e908efb 0x170c35b4b638d42 0x30c38f87210d4a) (w 0xb1412985dd143a 0xaa40fe82248d6f 0x173460d828a83fb 0x1bc42fc81c312ca)) (q (w 0x395410f8df08387 0x14f45fd89530916 0x11bc51442258dfa 0x1bc41c281ca8517) (w 0x11be2358a528397 0x220a4b2c5190e5d 0x3a46974a298032 0x2ae446e40d981b2)))) (q (q (q (w 0x33d2529c26b01d3 0x38442d44b798a6a 0x224c556882096fb 0x311c4484aad9102) (w 0x220c04988809703 0x2df636f8b7c970f 0x293a5c5c03107e5 0x138c6b04b918666)) (q (w 0x3941e24b9b88ba 0x143438b4ba181ae 0x10fc1d94bb58a02 0x5125dec33f1777) (w 0x357c1c841458c8e 0x21e2323c6351c92 0x218446788d9127e 0x2f86451830097b3))) (q (q (w 0x2fce5878ce91311 0x318a0c0c18118e9 0x1bac4704bf98dbe 0x15d426f885691c3) (w 0xa0226fcd830ae6 0x1d3242bc27f1cf6 0x2ffe37d86a51932 0xf5c38983d51a61)) (q (w 0x254c10f89b4980b 0x2e14d800a980f 0x324a089c5550225 0x5e43e641e183c2) (w 0x291e36c8a468f9b 0x802509c7651425 0x181410242018dbe 0x26e625c89b8840b)))))) (q (q (q (q (q (w 0xb623f3c1890fcd 0x11ac31342d98966 0x2a8e2ff8aa28c4f 0x2b52501c46d1405) (w 0x12f45044ad58abe 0x259636d89649413 0x32a5cbc761172d 0x184431940cb8ec2)) (q (w 0x292e0048a4a8c67 0x225a104c1fd0411 0x8140ff46138c26 0x65e0cb831483ff) (w 0x1582102c3331309 0x178c15f43158f4a 0x15866358842857f 0x25217ecb9905f9))) (q (q (w 0x89c04d40959706 0xec2051c0ab0146 0x24da113c07b098a 0x24c23d2c8ff0bc2) (w 0x22ea421c9370bb2 0x15fa44bc8b10bc2 0x37ec08f83a3061e 0xdf469780d514da)) (q (w 0x624262835b06ea 0x116c56488211882 0x24c43a80c51126 0x2b7c41d43a38536) (w 0x1ba44c2c8951177 0x163c2ea800f17d2 0x224c43b8c41185e 0x26125c1c093018a)))) (q (q (q (w 0xec46888505160a 0xe8c5c18d2f00d2 0x20840c484c50baa 0x116c14888771592) (w 0x24c43a80c51126 0x2a1c08f43a38536 0xe8c03980df0692 0x21d44498ac91042)) (q (w 0x116c062829b185e 0x62426280930baa 0x229445e43a3852e 0x55a43ac6170c2a) (w 0xc6018814f0406 0x229665a8d9f029d 0x21e20a7c74b029d 0x19f43a6474b8746))) (q (q (w 0x1b546978aff09e2 0x19f60ee86b30d6a 0x31324c2c70d0125 0x1c8c07e81ad0cfa) (w 0x16040a78767130a 0x136c219844b114a 0x14a423c822713ee 0x2a444ab832d06b6)) (q (w 0x32fc14980ef0222 0xe8c04985d508b6 0x1ec26286f5018a 0x1c3207ec74b0532) (w 0x34bc19683af06fa 0x30406a80df1376 0xe8c04985d501fa 0x3f63a5807b098a))))) (q (q (q (q (w 0x11e465f832d0221 0x116c56084f90182 0x4463a580930baa 0x5cc08882991151) (w 0x44607e874b018a 0x44446e8d43104d 0x3f607e80c50746 0xd6c24b82991b0d)) (q (w 0x13e423c832d075e 0x24c2ea845b1a86 0x23743a5807b098a 0x3141d180fd1d2a) (w 0x4462e889ba81fb 0x124c2a18e631641 0xcb4548887508f2 0x3144638e7d06b6))) (q (q (w 0x31ac0a7c0fd08b6 0x1a042f587eb0526 0xe3c14c85b30b22 0x24fa0b9c0fd0126) (w 0x44446142278aaa 0xcb400b82271156 0x20241498d2f06ea 0x5cc4638e7d1016)) (q (w 0x1a042f587f71552 0xa642d9859101fa 0x24c1c7800b18d6 0xa4c0a788de8223) (w 0x53e63580fd1426 0x53c4e781d11b81 0x1fac22485d50222 0x24c07e86810bd6)))) (q (q (q (w 0xa642d98591071e 0x3bc43586b08223 0x1bf44df8a9105da 0xc8c72c414f88b6) (w 0x1bf40a78e1d0c2a 0x116c249854317f6 0x18dc5c58aa882e7 0x3140888892844f)) (q (w 0x1d940c48c608647 0x11ec5b3865e8747 0x159c503444b88f2 0x125c262857e892f) (w 0x150e2948547092f 0x11205dc3410175 0x13e42a146158706 0xe3c225861509b6))) (q (q (w 0x1ccc2d980fd0892 0x116c71c86fd1c3a 0x37bc0fd82248897 0x38e422583bb1816) (w 0x3f4340845b0646 0x2f3a112c5b30b22 0x138c6058def0ffa 0x395a191c45b076e)) (q (w 0x5c009800d064e 0x31e444a43b78fde 0x3f404985d5076e 0x89445181110b1e) (w 0x172c11184fc8777 0x2b2441b444b8d3a 0x112c333894d1156 0x1acc37082270a2a)))))))) (q (q (q (q (q (q (q (w 0xeec1a086370176 0x24c2ea845b018a 0x4442c780fd0892 0x36cc23d40bb844a) (w 0xeec3338dec8777 0x18dc11384db0a2a 0x1bc410e83b70682 0x175422d80bb051e)) (q (w 0x163c07e84490126 0x2ee11288a30222 0x8763aa870f1035 0x44411280bb112a) (w 0x284c46f40bb81fa 0x2c82088c89501fa 0x47c23c8a0709f2 0x2a4402b89bb0182))) (q (q (w 0xd6c1c6832d1ad6 0x131403d88c71cfa 0x116c062848f0ace 0x2ec1e38ed901fa) (w 0x21dc50988ac844b 0x214a112c0fd044a 0x442113c97f018a 0x2b2444c4111844a)) (q (w 0x1a0473788790532 0x8942aa83a2844b 0x1d541c7845b0ace 0x896088855501fa) (w 0x131473e86f90af9 0x224c147c44908b6 0x3f43aa80c5044a 0x38d2088c1110aaa)))) (q (q (q (w 0xa4c088422584ee 0x125a088c1111d26 0x391c4da438d89f2 0xc261848b1e8777) (w 0x214a112c0c50449 0x31411288c11ad6 0x52c1a08864844b 0x123c4638e7d051e)) (q (w 0x224c112894d0eaa 0x52e05d80fd018a 0x394a112c6ed0611 0x124c23c835b065a) (w 0xe8c4eb852909b6 0xa3e22d87650312 0x11e438b84db15ad 0x394c44a832d0682))) (q (q (w 0x124c1dd835b118e 0x52c08880fd08b6 0x20da088c093098a 0x125c3aa817d0a8e) (w 0x136c27c857d0afe 0x13140a580fd0892 0x39f443c414b8a52 0x4440a58479065a)) (q (w 0x44607e845b051e 0x30475482991b89 0xcb454889bb01de 0x3f44638e7d06b6) (w 0x44444481110176 0x165c5e740bb8176 0x24c2718def0646 0x125c07c89f48223))))) (q (q (q (q (w 0x14a406084db1d52 0x124c4dd847901de 0x39f41ad832d1522 0x3f4224845b118e) (w 0x52e04980bb0eb6 0x52c27c8d8f08f1 0x314049875b1086 0x52e05d80fd08b6)) (q (w 0x209457980f90719 0x3aa4149893f0532 0x3bc29480c109b6 0x2a4424989bb08f2) (w 0x231c73e835b065a 0x112422d80c5091e 0x2e005814b01fa 0x38e470e8e6b0c29))) (q (q (w 0xe3c22d81110dfa 0x52c2d980fd0d02 0xc3c2be428f8e66 0x1a6467b83ed06b6) (w 0x2254333875514ca 0x2c2628893051e 0x175422d80c508e2 0x2ec07e84490126)) (q (w 0x88c2e5400b8296 0x2ee37486c50c3a 0x1f6c1db85e70fa5 0x87453084390886) (w 0x1d5439985d50cce 0xa1c3a340fd83be 0x15540ec81cf050a 0x1c006802d0e1e)))) (q (q (q (w 0x1a8c21c844306a6 0x91431c8e75035a 0x77407e8c3d11ee 0x234a07ec7550baa) (w 0x1fcc2218a010496 0x377a0a5cc3d11ee 0x70e33381c3062a 0x110c500824b1191)) (q (w 0x23dc0a585e10fb6 0x156c2aa81c3187a 0x228c24782251cc2 0x24c00580fd0eaa) (w 0x3e42dc414b88e2 0x2c04985e1108a 0x70c61d884e8387 0x70e0058093112e))) (q (q (w 0xe1c4b18c3b13d1 0x123c294855b0386 0x70e0a580930016 0x1d246ef8da10c39) (w 0x228c333893f18f6 0x10e420c41df8eaa 0x18dc0e88ca2850b 0x74a0e8c6990d42)) (q (w 0x1afc0e8844306a6 0x187400387430d66 0x1d242388229039e 0x141452941d18eaa) (w 0x55a0e9c253018a 0x4b44e980c102fa 0x74c66182b105ce 0x39440ce81af0da6)))))) (q (q (q (q (q (w 0xd4c045870f0e86 0x10e4221844f0026 0x23dc61e85d5018a 0x25a40a581df112e) (w 0x70c3aa874917c2 0x11c4049800b01fa 0x330a096c007001e 0x5f40a6428783a6)) (q (w 0x11c429389d30182 0x160c0be8a52829b 0x1b4c1298287029a 0x22c2d7819d035e) (w 0x2d2c35986bf06a6 0x2d8c1048637049a 0x1c09686990d42 0x23dc61e85d5018a))) (q (q (w 0x25a40a581df112e 0x70c3aa874917c2 0x24c00580fd1146 0x17843ed412d88e2) (w 0x93404c414d8fe6 0x10e420c86a1045e 0x94c0628a528413 0x8bc0e986d4845f)) (q (w 0x6bc0d886d30796 0x225c47b8c3d033a 0x8be049800b029a 0x1e8c5a58de11985) (w 0x8bc2d7832d06a6 0x1c3c3a186b30d7e 0xe2c4318209029a 0x25a45f081d1025a)))) (q (q (q (w 0x175422d848f0e92 0x23dc61e87551146 0x11c407e81c303be 0x4b6049800b0296) (w 0x74641485e1105d 0x24c0e88ac911b9 0x552104c45b018a 0x1b2c01b85af07d6)) (q (w 0xac428281771986 0x2d6c66141558552 0x9d406080370d96 0x55410486d30dc2) (w 0x53447b85d508b6 0x2f840e181df0cda 0x7a415782a90562 0x11c407e812d0cde))) (q (q (w 0xde049800b1146 0x604045817d02a5 0x6c4369820903a6 0xaa401b819d035e) (w 0x23dc61e8be10562 0x19bc0f4814b112e 0x4b4336814d1146 0x11c407e81c303be)) (q (w 0x82201bc0930016 0x134c09585830312 0x3340e8408b8016 0x22c661850513a6) (w 0x1b4c1a985a90d1e 0x17540ce81af0362 0x52c44b88f7187a 0x19b40a6866f03d2))))) (q (q (q (q (w 0x1afc35981df025a 0x3f401b8b1f0d82 0x2c45181c308e2 0x3032045c7550126) (w 0xd4c0168691000e 0x1afc0458e510b56 0x175401b8b1f0d66 0x30f40a587551146)) (q (w 0x3f40e181df11ee 0x19bc005809308e2 0x824369402d825a 0x92c2c1829902fa) (w 0x23dc3aa84431402 0x70c0ef8c3d005a 0x2c049847101fa 0x22e06689d2806f))) (q (q (w 0x16b40ce81af0da6 0xdc28a83e703a2 0x23dc44b802d0c6e 0x52c0e181df187a) (w 0x24c2ea847101fa 0x17a44a2402d8016 0x2914744403791fe 0x1bd45c08d4309ae)) (q (w 0x3f627c8a111ad2 0x2a44095c0f90471 0x2e0414984ff06b6 0x24c005802d0dea) (w 0x52e0068d2e825b 0x1b840d780d9059d 0x2e04128825309ae 0xa0206ccd690dea)))) (q (q (q (w 0x7140e080d90256 0x13fc09685cf036e 0xdc07e84e10526 0x35a4508858f0dd2) (w 0x314451802d1702 0x24c2ea845b0dea 0x48c266402d8016 0x1e343e88e630247)) (q (w 0x1ac417887d70326 0x96c06c8e4b04fa 0x228c22d81b70382 0x138437e85b30b22) (w 0x216c27f8adf18d6 0x175437a8b81091e 0xdc5088d690b1e 0x1ac2095c093018a))) (q (q (w 0x1cd2096ce4b1cb2 0x7743708e89035e 0x4b412980d909ae 0x13fc09587070a7a) (w 0x1754247885b18d6 0x163c2c88b811146 0x138450885b31ad2 0x1bf470e86f501fa)) (q (w 0x24c06280371c72 0x6bc39c40d988b6 0x3f62c786e11d12 0x71438385470471) (w 0x284401b811b01b2 0x116c37a80c51702 0x53a06cc0930baa 0x36f4378835b0c9e))))))) (q (q (q (q (q (q (w 0x343c4dd411b9a12 0x21d445883bd1b6a 0x387471c853d0236 0x24c2ea845b0e0e) (w 0x31ac12b86ad0d52 0x71401e80c51b16 0x24c2ea800701fa 0x5cc6c5411b88e2)) (q (w 0x36f4378835b0c9e 0x16442d980c51a12 0x53629e87d08257 0x1ac43eb8da90e0e) (w 0x230445e86fd1c3a 0x46c0958c6b1162 0x175422d80c50996 0x7142c885b30126))) (q (q (w 0x1c1c71c814c8237 0x387443a86b10fae 0x24c2ea845b0dfa 0x16441138c6b0b66) (w 0x175400380fd038a 0x9dc12984710126 0x4ae005802d0236 0x674125806703b1)) (q (w 0x24c2ea89d311be 0x1e7c55a8856829b 0x53406780c70ee2 0x46c1298c6b0256) (w 0x16cc005802d01b2 0x1c1a08dc1c5007a 0x46c45588a91632 0x31423881c501fa)))) (q (q (q (w 0xb404985d508b6 0x359407ec0070016 0x21fc4458db48237 0xc74271812d04ae) (w 0xf42d989bb08f6 0x38e437e8e1d0b22 0x2a9c22d80c51126 0x99c49e83bc8257)) (q (w 0xcac24586b10a7a 0x4ac6358d0f100a 0x387471c811b154e 0x364340845b0dfa) (w 0x164401e85b3005a 0x31400580fd1126 0x3f601680fd112a 0x1c1c08dc54712c5))) (q (q (w 0x377c57e88ef038a 0x175422d80c501fa 0x3f6016800b0126 0x1a04088811b0c29) (w 0x1bf470e85b301b2 0x2bf401688ef1c72 0x116c00580c50126 0x1c4c68e862e8237)) (q (w 0x31c687848d0ffe 0x2342095c6fd019e 0x22842f38ddf052a 0x1a0409580930016) (w 0x38e437e8e1d01b2 0x31457e802d11de 0x239c494845b0016 0x536049811b0bce))))) (q (q (q (q (w 0x2a4409680af1b69 0x26ec23d839309c6 0x24c2f38e1d08b6 0x24a4473814d015f) (w 0x116c71c811b0bce 0x23bc0628afd0dfa 0x2c01685b30126 0x352c14989e8829b)) (q (w 0x24c6ef811b029a 0x20fa08dc00b08b6 0x24c2ea848f10b6 0x46c2c780fd0016) (w 0x116c6a580f71076 0x5362a3884481ef 0x1bf471c8e1d0c2a 0x3dc0a7c9010646))) (q (q (w 0xb406c868108b6 0x46c2c885b30016 0x222c42d88bc81ef 0x26ec18e80ae82a7) (w 0x2be22d8e390dfa 0x20f20aac02d0a9d 0xa6443a80af0256 0x387422d8e3918d6)) (q (w 0x1a0456f82770dfa 0x2b7c41d85910b66 0x2bc09589f282e7 0x1754247817302a6) (w 0x163c2c885b30d02 0x116c71c809318d6 0x46c07b86fd1c3a 0x2c01680d901fa)))) (q (q (q (w 0x1a0422d814f02aa 0x16cc005802d01b2 0x2532057c11b0b22 0x216c460802d1b8e) (w 0x163c005848f1126 0x3f404985d50236 0x1e92057c0c5015e 0x2bc30c80c50f06)) (q (w 0x2c01680930bc2 0x225c14888d281b3 0x24c2f0800b01b2 0x5341dd40d9815e) (w 0x18643d280d911f2 0x116c005802d015e 0x28e2005c093018a 0xb61618df503ee))) (q (q (w 0x2332057c4231c25 0x36646d88cb0016 0x87c34283fb0c25 0x254c4da856f14be) (w 0xa94151827e81ef 0x163c2f889b081fb 0x156464e411b8dde 0x1d7c62e412b8dd6)) (q (w 0x128421e8388829b 0x1af41df857d195e 0xff471b414f8d8e 0xfec1fc89b482a7) (w 0x4a408080be82ab 0x5ce50c837b064e 0x60621781711895 0x17120e1c1e71125)))))) (q (q (q (q (q (w 0x16120e9c217043e 0xb7a0efc58107c6 0x1cc53441e784e6 0xea41f38bee8413) (w 0x119c2808c5a844f 0x224c14d88dc845f 0x28e425d89d28473 0x95e3ab8b8c84a3)) (q (w 0x11ec22e845f1b69 0xbe44b7425b88fe 0x4042368b0c84cf 0x17645c74273896a) (w 0x37f41ee8a34850f 0x1932147c33308fe 0x301a105c20b07e2 0x381440242958a66))) (q (q (w 0xa962178acc8533 0x1212157ca9704fd 0x1ae40f342cf869a 0xb9e1f285ac83cf) (w 0x1ffc1de862f1bdd 0x1a1c20f87a685e3 0xf5438d43099bde 0x27a187c4ef0ade)) (q (w 0x7451a409f8ec2 0xc561ca83990846 0x340a18ec3c70f79 0x256c39d82c107f6) (w 0x1a9c22e83d1143a 0x15bc0668a5708fe 0x33450f432389da 0xd4e2aa893a869b)))) (q (q (q (w 0x9fc2e180f10b61 0x1e543cd877704b2 0x16740f68025034e 0x277a1c5c58b0b3e) (w 0x13ec00942d585aa 0x12b4474438d8c4e 0x1ba438787468727 0x47c03b82a08747)) (q (w 0x256c6298d02876f 0xf461ef8ac68797 0x2a141eac0d71a5d 0xb3a1eec465191e) (w 0x40c58d42cf8a1a 0x14cc71c804487bf 0xfc62ae831c808b 0x20ea0e7c229039d))) (q (q (w 0x84c11043fb85f2 0xbdc10c865d0372 0x124e5a98220889f 0xbdc10c865d0372) (w 0x157450b8404892f 0xaf45b644bb8e1e 0x160217fc2ff09de 0x3aca265c1830a22)) (q (w 0xa0413f80fd042e 0x166c1ec87c481fb 0x11e46918dab0e42 0x6d454e86a7019e) (w 0x1d32266c25309d6 0xf43e041c98392 0x117c1ec80250b36 0x247453b847f1a5e))))) (q (q (q (q (w 0x30406a80df13a6 0x166c3e243d989d6 0x274c53b847f004a 0xa0410b8eac89af) (w 0x34ba140c25312e6 0x13ee104811f00d2 0x13f6375855d19bd 0x24a29ec50d13a9)) (q (w 0x41c69745439882 0xfb432641098212 0xdcc2ab84188a8f 0x165e1628df48b07) (w 0x16e6441800b1101 0x184e48b800b1211 0x286230ac32d19ad 0x12cc0838ad11396))) (q (q (w 0x12e429e41078de6 0x3dc0ad8b9a8a7b 0x254c72a8573061e 0x1c4c0fd86fd0a76) (w 0x38244f140f789d6 0xbcc17d89e28c33 0x189e50c84aa8c3b 0x37da014c0290789)) (q (w 0x264c58d462f89de 0xa2c00b464d870a 0x192e3258d048517 0x28f21a7c34f0019) (w 0x1b146e8465f8c42 0x13ac61c467d8cce 0x31469b82388d1f 0x14ae2958edc8d23)))) (q (q (q (w 0x1262248c6210921 0x34a34ec0fb06ca 0x45c1d840d38006 0x1862358c3af0b9a) (w 0x10c2b046199566 0x1586129827f04fa 0x12443be84751255 0x34ba369c5e50c42)) (q (w 0x398c12d46d58206 0x319c19581931a1e 0x94c555432b98d6 0x1b5636a89068ddb) (w 0x1b5636a8101120d 0x197a378c4eb1519 0x197e3108ba70fe2 0x20ea37cc04b13fd))) (q (q (w 0x147c09947079686 0x21fc19988808e6b 0x1d2e6be8bec8e73 0x10f42198d110c1d) (w 0xdf402583ae8c1f 0x1df60068bda8097 0x15602480550d61 0x52a358c96111b9)) (q (w 0x29b4282814b8026 0x5c0a547838a2a 0x1e6e22c899e8297 0x26423d1c9930945) (w 0x1e8a3dec37f1326 0x31446646718ce2 0x157c51947a39196 0x4c3be47c58ce6))))))))) (q (q (q (q (q (q (q (q (w 0x142c28f814a8efb 0x141c28c814a8fa7 0x986130828a8faf 0x2322145c43d0295) (w 0x15540a547db94b6 0x161c2c084450fd7 0x3a7c38e418b8316 0x16540f344458586)) (q (w 0x149a2cac6b505be 0xefc2be858502fa 0x14ec420471d878e 0x1fc63738ace8fdf) (w 0x10f43f9c5530e2d 0x192425985870b02 0x1b6c05a84868ffb 0x21da05ac70b0a0e))) (q (q (w 0x3ac44db47ff8e0e 0x202e2ae87169013 0x81a40dce110905 0x1e0a373c6e708ca) (w 0x310c396482595aa 0x1c1a41bc4db09da 0x104c51947078ca2 0x1cc6375855f0e62)) (q (w 0x114c2ae8e11193d 0x25dc597823f0906 0x11943988eb11012 0x6436d88830dd6) (w 0x224442c87530e12 0x13cc19d423f853a 0x27144ef433b9126 0x202635a86e30e8e)))) (q (q (q (w 0x13443a382ed1c45 0xb144578bb7090e 0x202464e81350ace 0x1bac23284a501de) (w 0x8fc4f0889309e6 0xd4451088869013 0x222445786d5157a 0x261c4ef82c50d6e)) (q (w 0xa74448885910f6 0x327411f889309e6 0x1d5c44786eb08ca 0xb1451046b79012) (w 0x1b8c36f89df110e 0x20243ab888f0d6e 0x8fc44984f30676 0x18ac3ea433b912a))) (q (q (w 0x3246928773031e 0x1c8435386ff0186 0xb14691871f143a 0xfdc55d46b784a6) (w 0x1bfe16286b70e3e 0x220c404cb791075 0x225411f88930676 0x20f640488928677)) (q (w 0x350c763483f818a 0xde439c8a4e9087 0x305c1f88887185e 0x369c2918ae7162e) (w 0x266c36e861f07da 0x22042b388591726 0x1d4c375829d1122 0x2d544b945238e12))))) (q (q (q (q (w 0x2d6452b82ed08b2 0x5bc375876f0a52 0x224c41d852313be 0x13b441f88831086) (w 0x4d444a833b1102 0x14a42768be28677 0x220c1d0883c8a47 0x12dc52e483d88e2)) (q (w 0x3234535483f89da 0x277c1298aad019a 0x13b42388135052e 0x5bc41f888f160e) (w 0x148c41e88591076 0x148c25b887e8a47 0x20240e14523907a 0x148c14e88911106))) (q (q (w 0xcec29188810962 0xe2c344433b912a 0x28cc2c5864f0caa 0x310444782ed110e) (w 0x3b0c571855f1112 0x147c38b87c515f2 0x2e4c4cd89eb0c3e 0x2164445887b04ca)) (q (w 0x1bac14e88910ea6 0xe2e62883a11076 0x204c0bc82471535 0x28cc1528417081a) (w 0x3b0c2af888f0602 0x147c285871715f2 0x1bac3a9885909b6 0x148e62883a11076)))) (q (q (q (w 0x10a40778dc910fd 0x193c176868712e6 0x1bac3a98a3316b2 0x10bc076831a9013) (w 0x193c3448687046a 0x1c5c0a28be11862 0x178c404855f0aba 0xe2c4ef83a10dd6)) (q (w 0x1ae414e889118a2 0xb6c3a9872d0c3e 0x148c76086d9110e 0x18ec4058bd281db) (w 0x3b44478af90c7a 0x1d4c42c85230e5a 0x31441d086eb05b6 0x13ac2158acc81db))) (q (q (w 0x20c440887f1026 0x4640ab84b1096e 0x25cc077817b094a 0x1c3c3a382ed1d8e) (w 0x1d5c076889308d6 0x208416b86eb1076 0x55a041c859160e 0x6740bd89e11b7e)) (q (w 0x18fc16b8089041a 0x223c42c8b070492 0x5fc02780988233 0xe9c20c869f0416) (w 0x286431384350bfe 0x774375885f1692 0x19b44b48b070492 0x18e430541458eae)))))) (q (q (q (q (q (w 0x10241bf81e30d3e 0x78e4b989e082ff 0x5140bf84ab01de 0x19b44b4874905da) (w 0x3b404181190e2e 0x20843758757053a 0x223c42c8b070492 0x14842588ad48107)) (q (w 0x4662b383e30e2e 0x1d0c34f86fb14a1 0x5fe1af8406828b 0xbc40488539083a) (w 0x37fc4378d0f0f56 0x16440d989df13a6 0x834440860b033a 0x22428d80150d46))) (q (q (w 0x222461e83cf0c7e 0x193c33686670e2e 0x21ec43f8119028a 0x1bac44888931116) (w 0x24626d81eb111e 0x15bc0b1816103c5 0x2dac3f041b38aee 0x6cc1fb8a3505d6)) (q (w 0x262419c81bb0372 0x6742c58e7f1ab2 0x83444088870eb6 0x18fc044851b1546) (w 0x193c3368717079e 0x224407688931116 0xb5c0f58757053a 0x22241c784db0492)))) (q (q (q (w 0x224c08c81448113 0x2ebc04484db0dd6 0x123c14e80ed0122 0x92416b883b0eae) (w 0x2264478859160e 0x12dc4f0886709f9 0xd6c18a84788123 0x10742558db504b6)) (q (w 0x540d980ef01e2 0x278443f8c3d12e6 0xbb4444864f0122 0x22043a38aa50e86) (w 0x131c235850909a2 0x20ec04184db0112 0xa7444888211116 0x5644787570dd6))) (q (q (w 0x21fc20e8d9304b5 0x93c04280ab00f2 0x56420d88131736 0x13ac2b9856f02e2) (w 0x5ec1e7888b10f6 0x377c1cc408381ea 0xcb4708805d10fe 0x121408f8a2306b6)) (q (w 0x146c25880e3189e 0xa7444880831102 0x20e077817b0e2e 0x1d12044c0e31445) (w 0x288c35a8d570596 0x12c423280e3192a 0x5ec3ab86eb0a36 0x2ac20e8c1e8123))))) (q (q (q (q (w 0x2e6c3e8824f010a 0x56c20d87af1026 0x15cc2b78d2302e2 0xbd4048888109d6) (w 0x20c4b982ed05de 0x5ec14b89df04a6 0x224c42c888b10f6 0x1c5c1e786eb01da)) (q (w 0x14a42af855d1076 0x56410888f002a 0x15dc0b1816112e5 0x10a4048c56f0107) (w 0x2140b9411990fe 0x368c25080a316ae 0x110403c83d91692 0x2c9408c838f096e))) (q (q (w 0x216427582a51026 0x5ec37580ed1126 0x277c388870f0d8e 0x4620a2c6c9052e) (w 0x32542438a1909b6 0x220425880e3074a 0x1c3c14b89df028a 0x1bac42c86b50d8e)) (q (w 0x2d244cc8db8828b 0x277a0b9c4650962 0x121452684db0232 0x311c2148395065a) (w 0x4043df817310fe 0xe946d1897b06b6 0x1bac258846501c6 0x8cc05041738d02)))) (q (q (q (w 0x1d1c3a683190367 0x25cc3df82ed00fe 0x368c51280ef0202 0xe3c25b807907b2) (w 0x204c0a286eb0232 0x5cc44084eb054a 0x224c14e889102f6 0x13ea08cc9e101da)) (q (w 0x277c007810307b2 0x12dc14b80790146 0x10a4409887f010a 0x13ac2b782a50836) (w 0x197c443414582f6 0x355c62386df0572 0x38c28d8a23192a 0x51444084b108ca))) (q (q (w 0x14a42af855d0e2e 0x1a040bd883b0232 0x20840768893002a 0xa7444888950676) (w 0x21fc09c835c802b 0x278a08cc88b10f6 0x188432f8de51c9a 0x12fc6458887185e)) (q (w 0x1a04445887b01c6 0xda422289e28273 0x340414b888913be 0xc3c08c8139111e) (w 0xd6c0db82ef05ea 0x9fc35384590d56 0x1254295849919f2 0x3e444089711db6))))))) (q (q (q (q (q (q (w 0x222c43d81f90a6a 0xa7444880ed1126 0x208400a88831076 0x21da00ac8950676) (w 0x1b1c24440ed8522 0x544d641198d6a 0x2c25a8882802b 0x16146ed88810273)) (q (w 0x22140c188950eb2 0x51614e8891002a 0x220c4ae800b132d 0x5142ad85590f06) (w 0x544428183112a 0x22020a2c29d1122 0x220c1f0800b09ce 0x15542ad85590e2e))) (q (q (w 0x224400a8885112a 0x84470d4173853a 0x265c26541e386ca 0x221444a875908e2) (w 0x7ae0a28173002a 0x224400a81391109 0x20942c04139853a 0x220400588830272)) (q (w 0x22440a2817303d6 0x60c44a8759053a 0x221209cc015110a 0x51644a80150fce) (w 0x16142c3855b1769 0x2c44084bd02e7 0xa7444881451106 0x225400a88850eb2)))) (q (q (q (w 0x7ae6a189e0828b 0x2b5438b85031126 0x20843ac857b07c6 0x2c44181450272) (w 0xa744488015110a 0x12d42c0420b912a 0x2c44185590416 0x22143ac829d1122)) (q (w 0x265a105c895002a 0x926105820d802a 0x10f4219822f0e2d 0x93e4488b81185e) (w 0x10cc38b8bb506a5 0x544428895087a 0x2b545da85808597 0x287c4d742d78ab2))) (q (q (w 0xf8424280c113b2 0x20845da818b08aa 0x8fc44987590272 0x544428681112a) (w 0x82c44082490596 0x78c141418b828a 0x21dc07c82af0292 0xc0c5b782c71076)) (q (w 0x21f466284db05da 0x21fc16b88830316 0x8fc449824f0596 0x106c10588810492) (w 0x1d6414e888b028a 0x1a0444a8015110a 0x22140c481391042 0x11c41064139802a))))) (q (q (q (q (w 0x1c5c2aa8580828b 0x26940b98439176a 0x1d640a281890293 0x223c44a8015110a) (w 0x21cc60b41458272 0x110c38b821d199e 0x12d40c487e715d6 0x2c44185590dd6)) (q (w 0xa7444881451102 0x225400a88850eb2 0x16e20a2c139111e 0x62426287e70292) (w 0x22543ac829d1122 0x4e444781450892 0x220a00ac015110a 0xa4443b80151db2))) (q (q (w 0xb4c2948c368273 0x20ec17c85850b0e 0x4e43b284490966 0x6241488877002a) (w 0x5140c48aea828b 0x4e609c84b30eca 0x3de27580f712f9 0x15bc23c81710861)) (q (w 0x68c44341458ae6 0x277a0a4c77b0c3e 0x21dc3958b691c3e 0xa4436d888313ca) (w 0x224c0e186fb0aca 0x224434089530e7e 0x5ce4408015053a 0x136c0b982f91359)))) (q (q (q (w 0x5409c88850a76 0x3bc21d89ae82e7 0xa5c03c89df023e 0x5c4410881301c6) (w 0x5cc2b9816d02de 0x221429d8881097e 0x1a5a03cc0150272 0x28ba0b9cbad19a2)) (q (w 0x1bf408882951c3a 0x224c55081530b6a 0xe8404989571486 0x14ec445887b1106) (w 0x5414e889108e2 0x5545cd89e28317 0xc3c0fd82fb02b6 0x254c38f85730ade))) (q (q (w 0x2d7c27586fd0e26 0x333444441558a76 0x6dc32785d50b6e 0x78e2fb8ccc8347) (w 0x20dc613814914bd 0x51426d84e9177e 0x68c0f188890cb6 0x25b40db804301e2)) (q (w 0x377432786fb0d4a 0x2d0c39f8b2712b6 0x1594148887705f2 0x2d7c0c581551126) (w 0x222c43d853b00f2 0x4e44428681071e 0xbf203cc83b002a 0x26b20a2c9531a06)))))) (q (q (q (q (q (w 0x5429d801512aa 0x22220c5c83b0293 0x68e447801517ee 0x344438b80491795) (w 0x68c42e899f175a 0x541bd883b05f2 0x62c44284b900f2 0x126232829110ee)) (q (w 0x5443df81290e2d 0xae44108db918fe 0x1c4c6fa859709b6 0x34ac4ef88870c42) (w 0x62445782970a7a 0x1e444780150092 0x52024c18b110a 0x4a614888771176))) (q (q (w 0x1c5a024c0491106 0x143c3b182d90802 0x70c4418ca9095e 0x224c238829d1122) (w 0x22bc5b4418b8092 0x11c444981c31106 0x82e14e88910092 0x27c432c8e1513b1)) (q (w 0xbe45a18ddd012a 0x82c01e8bc710ee 0x21ec41d853b16be 0x221425784651116) (w 0x221c4498b690316 0x1240e1888318b2 0x5403c888f08e2 0x2faa105c29d1122)))) (q (q (q (w 0x5cc03483810c12 0x220c03c8373095e 0xa7444880490386 0x27c4444420d88e2) (w 0xd1c29d82f902e6 0x22bc43b84891076 0x5403c888f0522 0x220c25784650db6)) (q (w 0x11c414e88910386 0x124449818b110a 0x62e1b98cd882e7 0x5cc003820d068a) (w 0x12bc449820b1d62 0x224402481c31106 0x264a0b9c471053a 0x271c2c780350212))) (q (q (w 0x34ac5d683790dde 0x5cc2ea8c2f1882 0x11c402481c31106 0xd603c829d1122) (w 0xde42ea84b70ce1 0x28fc11684150dde 0xa744488c2f1882 0x12600a873300f2)) (q (w 0x424313846d0f7d 0x12dc5f6410990b2 0x1240e581098212 0x105420683bf078e) (w 0x1bbc51f858f045a 0x17546178c4106f2 0x224400a80790e66 0x10340844049853a))))) (q (q (q (q (w 0x72c1df83c7082a 0x1e439988ed0b92 0x4261bc86f3002a 0x37608486cb01b9) (w 0x15bc26e8d0301d9 0x1cfc39d86570d0a 0x188c00a888b10f6 0x1cdc2b141098c4a)) (q (w 0x26ba0b9c7050e06 0x166c0b9874107f6 0x188c445887b04d6 0x542f181090d52) (w 0x1a2a0b9c29d1122 0x5cc3da865916ee 0x295c38286251116 0x542f181090d4e))) (q (q (w 0x20ea0b9c29d1122 0x353c3a081cb85f6 0x1c140b984210d0a 0x5443d81090e06) (w 0x5ce18288848213 0x224c23883a10212 0x3b609f80ec8213 0x28b42b78cab1042)) (q (w 0x21fc18288850852 0x22040e180351106 0x224c14e88910212 0x2a0c00a41098c42) (w 0x279c07689de827f 0x4fc516856f09b6 0x208401a887f0852 0x2dc6ef40ed9956)))) (q (q (q (w 0x2f0c389420b987a 0x1bf42758c05036a 0x122a106c5370a5a 0x10742b487a91002) (w 0x19344578486845b 0x267c2c786df176a 0x175461e8ddf0dde 0x30da124c4b108ca)) (q (w 0x12944578529191e 0x94c13f80ef1636 0x20ec4c682f913be 0x1194377899f176a) (w 0x62443c424f8962 0x68c3b28aea852f 0x21e400a818905f2 0x1194647883b1126))) (q (q (w 0x255444a41a38962 0x20ec16f85290ab2 0x68c1c48bb5090e 0x11944578c8f1126) (w 0x2ec40f342af8962 0x225424382f90d66 0xabc0d1812b176a 0x68e41d8465096a)) (q (w 0x38c1298a9f1041 0x11c40d180c113b2 0x19bc65d87448347 0xabe2798a9c83cf) (w 0x1042070c0e113bd 0xb32163c3c70aba 0x39416742cb8dbe 0x1d6456a42cd897a)))))))) (q (q (q (q (q (q (w 0x39c4ef42cf8fce 0x9d613a89de81cf 0x277a169c6dd13bd 0x1b844ef42d78dc6) (w 0x6be0d789de85b3 0xba2150c2650541 0xb844ef42e984ca 0x2f613280bc85c3)) (q (w 0x277a17eca4d13bd 0xb444ef42b38566 0xc0e56e89de85a3 0x277a18ac265190d) (w 0x9942fd431993ce 0xcee13288508637 0x2292018c2650061 0x2d844ef435384ca))) (q (q (w 0xd9613283b686bb 0x2ff2132c2650c95 0xb1a19cc339141e 0xb14135438b896a) (w 0x16a42d682d9033a 0x4e65098138874f 0x178c04a8b9f1d55 0x195c39f86a512b6)) (q (w 0xbaa04ac7410cb2 0x1862175c58b0ca2 0x18846d28def0f8e 0x150430e43b78dfa) (w 0x30241db43c78a92 0x393c13843e18bc6 0x369430c4271819e 0x15321fbc6fd1bde)))) (q (q (q (w 0x52a203ce8d05e6 0x382a208c5090a36 0x1a2470382a316e6 0x26d44df8df51b4a) (w 0x66220ac6fd1c2e 0x1ada0ccc5cb1586 0x1bfc2b7441989e6 0x1c7c30b84190a62)) (q (w 0x10661628c6b09e6 0x9d2145c4330515 0x12cc5eb42758572 0x119436f881a8843) (w 0x1bac5e64431895a 0x174c144874c8917 0x128c63c86730bfa 0x1bbc25086cb0d8e))) (q (q (w 0x12bc5a4428986f2 0xc1449b449988ca 0x2fd462744c591a6 0x228c1e044cb86f6) (w 0x1acc2658db901ae 0x10f419f853d1372 0xbaa21ec4650966 0x184431187a90f92)) (q (w 0xbae2a48541050e 0x4a265cad91299 0xdec25984a91612 0x12cc1c68d2e89f7) (w 0x35c6dc843d08ca 0xc9408184fa8a37 0x228c28d86b30906 0x11942598db901ae))))) (q (q (q (q (w 0x228c192451b887a 0x1acc1c68485068e 0x10f4232851b090e 0x2e426c438d8966) (w 0xe3400b855319be 0x121c35986b5040e 0x1194259843d0a36 0x249c5468934871b)) (q (w 0x27c221ec9371272 0x214c4a282f905d6 0x24cc265894685d7 0x22fc2eb88c08997) (w 0x404254451b9172 0xe342868501002e 0xeac6ba8ba0802f 0x2a3449783451916))) (q (q (w 0x11944a1894b1292 0xa2290c4991146 0x322c014c3ab1aea 0xa2291c465068a) (w 0x2adc42640298902 0x3a3c46c44819262 0xbac14386210a63 0x24b428d84cb0902)) (q (w 0x12641c7848f0a42 0xcb4451852318d6 0x10f423282df0912 0x34bc02785830c9e) (w 0x148c0148489068e 0x267c10382df0de6 0x1b9c24c84a90aae 0x228c0a5828b1432)))) (q (q (q (w 0x143c26d84650966 0x5c1c6850d0a02 0xa44c083c4809f 0x228c1b982df08ca) (w 0xe3425985570702 0xa60278449002e 0xc941d486071769 0x4c1e6800d064e)) (q (w 0x5c02784490052 0x12cc1c685010a1a 0x140c2898a18802f 0x13e3de88ec8053) (w 0x1bac387855d0e85 0x2a146538d6e850f 0x8e20a6c017029a 0xbdc74140c5818a))) (q (q (w 0x1f942a542eb85f6 0x2cc426b43258f52 0x21b45a8434794ee 0x9fa1c6c8611432) (w 0x24ea0acc15902b6 0x56e2ac87e707c6 0xa9646782a51081 0x1a425b8103023d)) (q (w 0x37c06a83c0878b 0x2a3c0fe869a8783 0x86c10f8a30879b 0x1c0431087988437) (w 0x87e38f8d230e42 0xa3221ec9ed1199 0x28a4448428d81c6 0x3a6401a82a08903)))))) (q (q (q (q (q (w 0x12fc1a283b30c06 0x32f44f088a30cf6 0xf8c29244898cc6 0x135e30188908997) (w 0x1d32287c4090019 0x212442087430626 0x223c44181810ade 0x206462288108303)) (q (w 0x10dc20588850302 0xf8c3be8435081a 0x119436386c109b6 0x228c244860f0836) (w 0xaba0c0ccbd08ce 0xc4e41082af858a 0x13040608893110a 0x183c1a281810b4e))) (q (q (w 0x32f423388a30912 0xf94204877c8303 0x1b7c30289a9075e 0x119c36584bf068a) (w 0x122465e88a30cf6 0xc54523850e8817 0x120218ac6cb075e 0x60418a860308ca)) (q (w 0x122433d84bf068a 0x102c65e84671146 0x28a4505418193c2 0x245218ac3e308ae) (w 0x102e485882b055e 0x207441a842f1acd 0x1f5c4428313128a 0x136c18a83ab06ee)))) (q (q (q (w 0x34445a2814a862b 0x8041a2822f0a1a 0x25e465e8d2f00d2 0x8be36f84bf0302) (w 0x207a1bbc4371689 0x15cc29a8853055e 0x14c017446782da 0xc4c429402f8756)) (q (w 0xbc20d856f0a6a 0x1f5c205888508ce 0x30425f831506ee 0x32b2017c06909b6) (w 0x133c26543138be2 0x62c25183ab0fae 0x1a425f810306f6 0x232017c02f0317))) (q (q (w 0x8ec0ec80a1035a 0xc7408a830d056e 0x1b3414d876b05d2 0x28dc26784d309a2) (w 0x16402984570b7a 0xebc50583e30996 0x181414981ff0cc6 0xbf445186f5005e)) (q (w 0x62c03483131916 0x25e465e8d2f045e 0xa3410086df097e 0x236a017c3450302) (w 0x14e017829b053e 0x248441982af1291 0x10243eb80c11af2 0x12fc1178c8b05fa))))) (w 0x14c0178345051a 0x2cc1810402 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1324114371378864147),(2,1805979735667294212),(5,123703179010133),(6,119860593524869),(8,119989687954832939647385604),(9,119860593524871),(10,12953387134),(11,123709488275657),(12,139102516093015),(19,1376376),(20,76472860120872193237770402),(22,572025875844210733),(23,1080989818946134137),(24,5111711971772144704848539717632053),(26,117111478821032),(27,9298239987019668201577),(34,21104029996760115457125443911306281032),(36,968384433756635241),(37,609136625549358438072846942343),(38,8560262142083443753095),(39,2832529517944127286339835150985999407698591912),(40,13825794191),(41,1080989818946134185),(42,574474001738252496559116836999),(44,8855468596807268376775),(45,999917328266281095),(50,4624924243810295344893577338691719),(55,539803519761609985081052635269),(60,132504641609896),(65,29319956421403912176050207),(68,972894631259349149),(69,382836208453320733),(72,3579082725449527631903),(73,66527433515093),(74,11602018595223797183906276791573839100802652086303),(75,232759024621528827622867386372),(79,626470504780333200254396809376),(81,62871743399174749788635270),(83,69825297080375),(86,3099179117818564100100),(87,436895898267099168),(89,571997517233665424539738456211),(90,5131999341297973902823682334802054),(91,1085494519158989007),(93,631425288912419899384035377314),(94,100067571884085),(98,8322211925),(101,76473561187221734990135458),(104,1918587496001439842308),(105,5963711797206095146526712759754756),(108,1117016417009041600),(109,7969952819276588228755),(110,70126220901794979702562984),(112,10537312308),(115,14295408692),(116,1135012669683114037),(117,1035937878343884905),(118,76472491149949825184571489),(123,4686035998007666163743),(126,307041168527744598310457147414),(131,68010010372119423368839315),(132,477895634218035709086056300597),(136,37783396479476191304785992),(137,1148557008301678808),(139,1076480171736342663),(140,1130522268021588116),(141,1040457422434017446),(142,609138438975003871660595593416),(145,5719953972808401096545890828779538),(148,106114147393623),(149,9408852906269715611783),(150,2474706541639984282934696663859250),(153,66498963579883003948712076),(155,1080922741421121609),(156,132506252288193),(157,5111761501465224958596606862622853),(159,106114147164255),(160,9408852905719624179910),(162,172884213733439056668080114705259582291998),(163,14362280022),(164,869287095448641567),(165,14631420108),(166,9335137992516717682876),(167,5192918373956085552022920585994445),(169,69827377619015),(170,38388006936217796204838943),(172,247725469510918171),(173,9408852906269715570881),(177,436899746759041055),(179,105559626096669),(185,1139528916178108512),(187,9039904516195933970589),(191,33249260492063837212188686),(192,125908377297097),(199,247607957346947703477347958790),(200,1324114368627269638),(201,218259904036963),(202,1099005867796832419),(203,70126220901799928511668391),(204,42540285934638844825996181465808109734),(205,563012081533165641),(209,569520428081687577722849566775),(211,1315079681447600132),(212,1315106069726666756),(215,125905424130100),(217,72239811696543703319511174),(218,563017030140862524),(222,32038674285319895036256262),(223,9076811516241478590662),(225,756672915240050772),(227,8781695141208258961583),(228,631423777755140872551546732710),(229,92367500075055),(230,819750800968704134),(231,1035932929870848134),(232,8486403079601895841820),(233,468430990793498671),(237,1806001728584532012),(239,9445746397715736666272),(240,869289845570257029),(241,8892402627247341117606),(243,633902378359595188228338614447),(244,102266259734690),(245,8389304349),(250,74357830281905344559308966),(252,436896998315450399),(254,105016045478050),(256,1031445275242807497),(258,3837377681477190885412),(259,9076811512392852299977),(260,7969898751339095310469),(261,72845713664088188186992745),(262,1416267479901497172647813991280825999079030850),(264,508963937866604583),(265,468430989786751023),(266,4058752127208774099017),(268,30239925592079),(269,61026586763311),(270,1148550411634614491),(271,20771479608895618989079653222183116804),(274,77380661380303427321823394),(275,574473095154568256077478568134),(278,1416263396513094116433585431682831959747797058),(281,16040190086),(283,8032114009533614246626035360841756),(284,2064508),(287,9408979007059147628712),(288,9335137994714264248482),(289,2150175606465360032561456377667590),(292,557138005300439205415322853481),(295,69823768085969033285853239),(296,262463237633904823839481896966),(299,77077913376038258994585776),(301,32039928803546089866297350),(302,74357940935341591244529847),(303,481942341511979081),(304,74357940935334443680751763),(305,108308070047764),(306,41875631369449486008200257408347734069),(307,572008833413799958),(312,46733271146501),(313,140202833797267),(314,9002812838873819226164),(316,38388006895679902000422967),(320,17614360195764928077464281604348329988),(322,72846562295392469364818062),(323,1153061708313092311),(324,77077544396112542662516937),(325,123709689569481),(326,1031441426750709917),(327,2211045120614873819911350741155844),(330,572025878663061551),(331,15100870817),(332,13540410107939457957927),(336,1116998272919339061),(338,1008911877231312913),(339,5054916840133814157329),(341,9076798003793396162721),(345,118211795779636),(346,9445881518899099820187),(351,314474553374970577862586286109),(355,77078097834465200302645448),(357,72846304058987637320040653),(358,123709353992325),(359,9408852906269715587265),(360,1139514621251829812),(361,16980549684),(362,139101174472756),(363,16443416628),(364,16443547700),(366,563003285440069692),(367,1103503968993730758),(368,139100905775156),(369,1139514621251829917),(370,3984965150914137202761),(371,8560320689428623818916),(373,8523341871),(376,67793163363561775000773786327532978220),(383,6450118252633641988763771331788830),(384,1148524020670759074),(385,1139534415213010996),(386,139103322169537),(388,529500134408599053125714860475375153651778),(391,563017030140936269),(392,1153060609405583580),(396,120960709206068),(397,7084410015748688412725),(398,77380661402831324217852123),(399,1085487370991116421),(401,2576128492272010140842450311618589),(402,2555846082366163931531987982581826),(403,896305396087570564),(404,950348591616016516),(405,1393962650317561361859560861567850310311256070),(408,414377898989232148),(412,454910295165534213),(413,5030569956678113783759648618348597),(414,12027664488512367419398),(419,2535578526833688850093398754164756),(422,562996686356914205),(423,1031444175261311109),(425,5111761502976050173704969630416949),(426,544758907139085357161963921540),(427,1026937276696404100),(428,1026937276964839556),(430,16912449588),(434,5030572429837740226421119087943733),(437,1080933736537448515),(438,807168341448901064183173947460),(439,17614339990118186069326309215617474566),(440,13503584177088541343790),(448,999917878962151559),(449,17046528094),(451,77077913371533560258347208),(452,1035941177416278150),(453,77078097834468499038855368),(454,4888635184552708119442056862498952),(456,1139543212379906212),(457,9445746396066402181280),(463,77380144848943670346965168),(464,139102583947432),(465,9445881510652762874046),(466,1108007568553976006),(467,584377824689863845279808503837),(475,21104030014092485191244337916989161525),(477,38388006931717495716503634),(478,15053020595190753755202),(480,923326994590113926),(482,968384431541878919),(483,314468810017930061362114166815),(484,77078319244940828349309135),(485,21103786607842453527155179008228253740),(486,42540468506038256817591281268511187106),(488,4685981958661636603974),(489,9335178533710396661980),(490,117107988676740),(491,468425493705203782),(492,388758209434512965580402122805),(494,9335065929974877429894),(495,1040450275608510599),(496,2576175541247758973850308131176501),(501,116561655931021),(504,77380661402831324217827543),(507,172884213875450591051404348008831652372526),(509,92367500075063),(511,38387896246746154290192452),(512,9445872500154771898583),(514,7933005284632488460420),(515,778601280548179630242320159669288109678021920236249661484),(520,121510330744989),(522,314474553079809162984198832194),(524,4612122915423690072093),(528,70126220946838673564442760),(536,69219305198682468769243342),(541,571987392802840598),(542,1753174),(544,981899631222128785),(546,563017027187785773),(549,40878649520431437027892218338399928488),(551,4685941425712012869679),(552,4868332964281059952613237246247048),(553,77078356160951919358484642),(560,8412417925680925843484),(561,51682885427219),(567,76473634987712128990503090),(578,990910679573102740),(581,9408839394920943370390),(582,2535563671855190644012429787316228),(584,4612194982366664163396),(585,38387453335714109019439118),(587,572013781216280623),(588,1148536116775346377),(593,999917878962077846),(596,1013428127551529110),(605,5172559208745083154613084496306308),(609,1026930679089143913),(610,1035951623782760550),(613,9298167940976811319452),(614,309518863323345474196097916981),(618,628947897159993720095716720790),(619,1049464620748963960),(623,20771337609746077662833545067477958688),(624,8855337961076086874140),(627,123709353918621),(632,105565935550637),(637,8302003219252859027591),(638,1148538315999994006),(639,8855337975369738035254),(654,9003056068993060839629),(661,53332421566486),(664,1966192),(673,8855473075661977608277),(675,1135037413527888044),(678,2150173131189928875084353894891550),(679,2080894),(680,2555846082063747991168796903096350),(688,25995041347460474903707669),(690,141304224088176),(696,257522661627212913174414745632),(700,680113366412705823),(710,213861857525859),(714,5192928282312841019316481390469320),(716,572024230469034015),(722,9408884439714182652111),(726,1062977070777794724),(728,1823994134176776196),(736,116004181540884),(737,3837386691972967055367),(742,1071984270166769830),(744,123615875171906914477318165),(745,71939609662750368669941926),(747,563012082741321796),(749,486445391383535689),(759,454892702778236933),(762,77078356133924276428005582),(777,9371959417022582866041),(778,1062977070776754213),(781,279808000370424893023302664236),(791,2576175538225075449395465035399212),(792,13429788193594314162220),(793,37480722248663321169739820),(802,73753035317191154129543332),(803,626471413245770012429454573768),(804,9445746393866841956512),(810,4169432591651031146543),(815,534854477731978015660810477628),(816,8855446071661164216352),(818,9408852905719019782279),(827,1148557009174143191),(828,1035953271506673769),(829,950370033166598281),(830,9445881516150925058238),(831,1144046262788145326),(839,563003285574426692),(840,53332153114644),(846,423386198628032519),(855,8486484173537817460935),(856,1135012667737251895),(861,972894631259168916),(865,999917878962077875),(871,1139528367697477686),(872,999917878962176183),(873,37783101282028116576337973),(874,8523395679932774629508),(875,9445872508951536099516),(882,2150187976797813011479619245957126),(886,382838957366747165),(888,4686036006804833181781),(892,609136625549358438073316745351),(899,6198678028048405372983),(902,1080990367292006505),(905,69827377856604),(907,119860593524904),(910,633901470742785173434417152207),(913,1080989267780378729),(914,423386198426705951),(918,1153060608667254972),(920,77380661434343326463181007),(922,626463553899457148871869874316),(924,954873083440439365),(932,1153061708313116862),(933,70125999554385140944257157),(941,1035953269896061033),(942,144296673138186089538664762078392423342111),(948,5132063721736688662495436910100668),(950,1751936540138848260),(951,436900846605959197),(952,1769950938648330244),(953,1787965337157812228),(954,414377898519330836),(955,1751958533056086060),(956,1769972931565568044),(957,1842008532686258180),(961,123709890871453),(962,1148557008301646014),(963,3252501),(966,3318043),(967,3350811),(969,3318049),(971,3219749),(972,32040223829836485148057604),(973,8523409190731657109587),(974,3350821),(976,3252519),(977,139102583947456),(978,9298194951023394496617),(979,14352044320389790793794),(980,14499618272979467206722),(981,1783483730447679532),(982,20605326109423714648438051064108302364),(983,1819512527466643500),(984,1842030525603495980),(985,1010196854899879905402200621122),(986,37480611392548597035008028),(987,3350845),(989,311992928684886119410523422742),(991,92368775725188),(992,30225949719762040749342724),(993,963875881494577237),(994,77380661434359820211380431),(997,6632662411320140293001569326694466),(998,990895282651799685),(1001,139103053660317),(1002,14610298737421724516418),(1003,139103053717710),(1004,216060880781411),(1005,7379562376143787696148),(1006,8523395679932775022793),(1007,4169459613798752854093),(1009,1835104),(1011,1148541614467711169),(1012,1139532215585603741),(1013,1148541615004565708),(1014,50583239294995),(1015,105561639886943),(1016,9187491979034535583942),(1017,8302039254097527931048),(1018,1008926177124515936),(1022,77379554481079565491175584),(1023,819747499681890401),(1025,77380587593325485431103688),(1027,5192928284428129117191315299475606),(1030,3837377668281373466660),(1031,85771571437601),(1034,8486470664937690030214),(1041,3837386691974577856580),(1046,8302034753247350751377),(1048,1148557009375502524),(1051,633901773379937815928129691733),(1052,68010268680581851062206621),(1066,9371513496329654018103),(1070,1040455223679312073),(1073,77380144857964065217847501),(1078,72846340893922941464002696),(1079,14647097636781151133702),(1080,50583239565331),(1094,77379554463064067738771616),(1101,572004985123282975),(1102,999917328870744247),(1103,436899746759172127),(1105,163),(1107,9076798001593970139334),(1111,117109263868038),(1131,3394583752918373408805),(1136,1148541614467752086),(1137,633902378470275642222282490038),(1138,32989308690452),(1141,9372026978707803414633),(1146,73752777022235678772707524),(1147,1035953272043544681),(1150,563003286044188752),(1153,8412670170691841892436),(1161,563012082606710829),(1164,8855464099249048592480),(1173,309517654655852341341196984373),(1182,16912310332),(1183,77077913371531361771659426),(1184,563003286043754525),(1191,463922444504809545),(1192,463924093772251215),(1193,69827377741886),(1194,572025878461472799),(1196,67625804152854),(1199,9335097462319832735908),(1200,864760955832901687),(1201,1026930674324283422),(1202,9335178530960543686844),(1203,572019281995743291),(1205,1026930674324349033),(1209,34088551882774),(1210,391847256133115935),(1212,9002984002601856082053),(1213,9408839395470833500310),(1214,69827377725500),(1217,120),(1220,495453140528439366),(1221,8302007727800624390277),(1223,249),(1226,9003096601389706879145),(1228,995412629462950021),(1230,4415991295129868275898312370162379153788649478),(1231,8523409190731657134287),(1232,4464621033075656753200),(1233,119303454769224),(1234,77380144799408472895103136),(1235,119309897203784),(1237,1572918),(1239,54),(1241,8523368657784919367830),(1246,1148538315932745878),(1247,69827377872958),(1248,77380661434362020106969276),(1249,1031448024156020871),(1250,105007051874326),(1252,10805813278),(1253,9076811514592278274198),(1254,1277980),(1255,77077913376038260135559344),(1256,30),(1257,30240126828564),(1261,9445872508951536042172),(1262,1153060608666992819),(1264,52),(1265,262470492037476332793191841836),(1271,563003285440143392),(1272,572019281996005438),(1275,8560262140434176327816),(1276,4058752127208773836847),(1277,9445872508950931939516),(1278,9445872508949925167261),(1281,1108004270018969747),(1282,10805813344),(1284,1013427024684040328),(1286,9335052421375286984858),(1288,1080990367828877417),(1290,1153060608667254963),(1292,8043748802220925706402),(1293,563017030140600349),(1294,32989040254996),(1295,562980193548083220),(1298,7933005263191206428817),(1299,309519165997544756919495245870),(1301,8449622214436684669076),(1302,508960090515644448),(1303,2271904730338006202848682145497134),(1304,34088551882790),(1307,623995533130310267332200071364),(1308,32989040255012),(1309,262473514794756239832910438404),(1311,1071983720276877513),(1312,454914145604223049),(1313,572010484829167686),(1316,8560320698775009263749),(1317,8301958159064376705157),(1319,3984965149814021595204),(1322,414377900465627165),(1323,436895898602479645),(1324,1026930679088848965),(1325,454914145604149268),(1327,314470321470415540720478142508),(1328,9445818464106941382829),(1329,30240126844950),(1331,127006479278134),(1335,563017029335531597),(1336,122060220833975),(1337,4169432588350818664516),(1338,8412616123096320614420),(1340,68726725247027),(1341,8523368657785120546951),(1342,11601929388159614719231963237096852502782574919746),(1343,436895897662758932),(1344,382843355278901268),(1345,92367500353631),(1348,131400163369054),(1349,436895898602676297),(1350,572025879736918108),(1351,9445881522749001547966),(1352,47834460635158),(1353,9002984002601855197205),(1354,77380144799411771899838671),(1356,9076770979996205047831),(1362,9408965510005369061569),(1367,8412616123096320614482),(1368,9408979023553701355727),(1369,563017031214342189),(1372,864776898751209525),(1374,9002984003701568995476),(1375,572025877857533981),(1377,9445818464106941358256),(1378,4058752127208035762198),(1379,572024230469492830),(1381,41210733388109899868707539066578862216),(1383,9076811514592278274246),(1384,972895730301067411),(1385,8412616123095850827796),(1386,9445881502405955821775),(1387,9408924968811891458255),(1389,468430991934283783),(1391,572025877991710751),(1392,77379554490089513994952849),(1394,572010485164269597),(1396,3394583760616297144391),(1397,77380144799408473029337248),(1398,77380144799408472357863581),(1399,77379554476576516559077533),(1400,896276805966422114),(1402,463922444504735766),(1403,139653010940109),(1404,1148557009375387855),(1405,7383104138712711135512219638857748),(1408,572024227046481959),(1409,572010485164662857),(1411,77077913330993465621053602),(1413,9408852906269715513494),(1414,9408852906269715611798),(1415,544992186539229222),(1416,9408924972108614082722),(1417,72846304040972138493558920),(1418,1139534415213011092),(1422,4169432588350818648072),(1425,382843355748802580),(1427,69825498669118),(1428,3984965149812410785837),(1429,1148557009375371469),(1430,436899197338517535),(1431,633902378470275654318923940002),(1433,88521223053406),(1434,53332421550148),(1435,572010485097168925),(1436,572010485097603104),(1437,9445881522747390746814),(1438,1080994217999442092),(1439,436892599463444511),(1440,9335137996365679403184),(1441,572017632325591071),(1443,631425893670518139329705582754),(1446,123708816728197),(1447,572019281996062790),(1448,119860593524928),(1454,508960089911697440),(1455,69825297080351),(1458,125357748953229),(1463,68725651234845),(1464,9408965508355497582782),(1466,262473817100029646078455365636),(1469,307042983687519092713074475052),(1470,71335183677961896652873934),(1471,9076798001594171465878),(1472,1117024662406365289),(1474,468429892288651341),(1475,963886879765110888),(1476,3837386691975651647561),(1479,486445941273698372),(1480,3984965149814021595209),(1482,468429892825489444),(1483,76473450452703651844030626),(1484,8523702366),(1485,563001636575420442),(1486,141295700902000),(1488,959380530956247174),(1489,9408924972110828986569),(1490,4501496501875354517541),(1492,108312969494662),(1493,5172638446277990141194655717916862),(1497,68725181653069),(1498,1013431426489106600),(1500,30830486416546749686530052),(1501,72846340893921841952358536),(1502,72846340893926240267346056),(1503,123314344747336099095494722),(1504,2271899778577775274351287710793772),(1506,62870636630557474967060496),(1508,9408947493957323702462),(1512,626471413061253001856599474333),(1514,1040453574143418569),(1516,9408879931164470411360),(1518,122106193731488467680346156),(1519,119688342092277903713206338),(1522,70125667467949770584162437),(1523,574473094970082794893887996036),(1524,609136625549358428175966994566),(1526,8560262142083443769477),(1527,574473094970082798742581878982),(1528,633902378359595187678180262094),(1529,7423673912400549873440004898406470),(1531,572025879736934462),(1532,75566940564456010818404530),(1534,454892702778163205),(1535,631423777164660360175984369734),(1536,1842000837849948164),(1537,1067478469435760772),(1538,4686036001855420047430),(1545,941361730507317316),(1547,1148538315999994054),(1548,1076486768202145926),(1553,572025879736934494),(1555,9445872513900143747292),(1557,1067410293070250052),(1559,1080989266169765993),(1566,1035937876733272169),(1571,1080973873006977129),(1572,92369514045574),(1575,9076770979996407218326),(1578,307042983687519092713074475045),(1579,10810269458237556883522),(1586,9003002018649834406021),(1587,549493036112338997),(1588,508960090515300369),(1589,67),(1592,77380144799411771899830473),(1593,8117540287063193264261),(1595,572019281592836113),(1597,9445881521099398504670),(1599,8302025743298712903840),(1601,69218973103236599478550661),(1608,5152341173534926822957440892027030),(1610,9002984002601856114836),(1611,9408879927867479834831),(1614,9076798002144061571207),(1616,9335137996365948010660),(1620,1139528917520589001),(1621,139102651064477),(1623,1130525566757953671),(1628,77380661308244735987212496),(1630,125908377215123),(1632,1139534415481462938),(1633,9408852908469007302810),(1637,7969930299079227113605),(1640,127008023060627),(1641,72845344589573134576918664),(1642,9408979023553500029150),(1645,4990042282019735149658621567631494),(1647,9076798003793396162710),(1649,72846340934460285912645768),(1651,1148557009375502556),(1656,9445872506202152755387),(1658,563003286043746333),(1660,423386197419933718),(1662,589329584920792348176835461254),(1663,15053034108739421585474),(1669,37783433377475084505653318),(1670,9335137998564367016093),(1671,15089819494550180372486),(1676,170161456337575601869779096912309474443270),(1677,572025878662783005),(1679,436900845800644625),(1680,1148541614467629239),(1681,563000534513369133),(1683,864760955832819767),(1684,14462751817976295047214),(1686,1148557009375518910),(1687,9798992004),(1690,572025879535558743),(1693,549493036716564530),(1697,68725181423645),(1702,954875284611965093),(1705,9445818456959444779153),(1706,1139543210634780829),(1709,105559626604631),(1710,1139532214645293084),(1716,1080989268317249641),(1717,69824827285535),(1721,74357719601440902302277839),(1724,2039976),(1727,4464566973385440542788),(1729,53332622811168),(1732,30830043577577798159613956),(1734,262463237744553761983627837444),(1737,2150158272886700134584118252052486),(1738,4169459613798484222000),(1739,572013781216305199),(1740,999917878961954963),(1742,9445746396616157954241),(1745,8191327264454791561351),(1746,4686022496006420889679),(1752,119687567288493311217205314),(1754,262470492295739760873408970758),(1757,9076870068535266394151),(1760,1148550411634647206),(1761,9076870068535266394247),(1765,71335183677927803335647252),(1767,122106119944511073196294188),(1774,572008833883758630),(1775,1026930677478531177),(1777,1315079681447600149),(1779,8560257638483816398993),(1781,954878033323925636),(1783,68726725238869),(1788,572010485164728400),(1790,454910297112125460),(1791,68723436593188),(1792,572024229798355023),(1796,68726724976693),(1798,37783396483986388941447241),(1799,508967238012370989),(1803,4612235519711716900941),(1804,468426593351049284),(1805,32040297616812779986280454),(1806,563017029469773901),(1808,1139540463197888669),(1811,4685981958661636603942),(1812,4169432579004164341805),(1815,508963938873499696),(1821,1013431426019229853),(1822,123156577378391),(1823,626471413061253009550160543838),(1825,9335137992517053128864),(1826,77077839584549018143350918),(1830,508966138500735047),(1835,1148550411634647238),(1837,797199263834374224),(1839,1139514621787815964),(1841,119688268305299409180672066),(1842,141304224686176),(1846,9335097462319832662180),(1849,144295676237479092629783422816950273032236),(1851,391858251249393671),(1855,468430992873914404),(1859,1499188),(1862,2535563671855448907461402672087084),(1865,1499304),(1867,15100813340),(1868,183),(1869,572024230469156911),(1872,141303419248764),(1873,1376310),(1881,37480611392548597034950684),(1884,70126147164368727669645445),(1891,12953387060),(1895,508963937866588197),(1898,42540427911505465924779328036943560866),(1899,14905446626656480772125),(1901,423386197420032007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a402c84d7075d 0x25e465e8d2f005e 0xd140c086df097e 0x135c1d9405980a6) (w 0x1a4017805300b2 0x25e41a28cbd1a5e 0xbe0c084bf0dbe 0xecc1d48069064d)) (q (w 0x166407857680a7 0x136c146829b119e 0x14c22684490836 0x228c65e86df12f2) (w 0xbc2ff81810402 0x2212046c345097e 0x136c146808d00b2 0x113422482010836))) (q (q (w 0x1b7c4bc85ff00a6 0x60401788a3197a 0x2f22017c345097e 0x3140e140538d7e) (w 0x164094887880b3 0x2bac4d28716811b 0xb2c38b40a1895a 0x4a661e8ddf0416)) (q (w 0x2820c0c01510f1 0x29c40c487650aa6 0x2864aa887710f2 0x68a0c5c30510f1) (w 0x14a43688877049e 0x6040c588930142 0x12b441d8465002e 0xc0c18282a08143)))) (q (q (q (w 0x5c37a81a31126 0xa8418c41a384ee 0x267c1278bb5002a 0x12b423286f50346) (w 0xd542c341a384ee 0xa4408f8767176a 0x222453d88af07ba 0x52c1ad82cd07a2)) (q (w 0x155c2a98c4f112a 0x1bcc08285290ab2 0x1bd40d1887714e2 0x28444784ad08ca) (w 0x4144e540a1852e 0x311c12481290dde 0x12b400b80a1187a 0x28404688828143))) (q (q (w 0xd601a8878811b 0x1dea050c03d1c35 0x52443c41298082 0x221402c81499076) (w 0x14ec5af4059811a 0x5260a488848347 0x32ac44141c3811a 0x7fe0e1889300b2)) (q (w 0x8060818c911939 0x1af41888c271805 0x120c63288af0402 0x8fc36d8465090e) (w 0x223c25885651006 0x234442887901da 0x70c44980591106 0x3b6572883a80b3))))) (q (q (q (q (w 0x21e400a805909b6 0x23444281ff1042 0x15f201ac027006a 0x1f2c19e40598516) (w 0x1a1c7268429084e 0x2082046c5dd0ca2 0x1cbc16a82db14ae 0xc14442808d0c3e)) (q (w 0xf4437d86a7008e 0x22442ee8e27158e 0x220443d888b053a 0x1b6443c8883006a) (w 0x220461180c51126 0x110c3f94047806a 0x12d46ce858115d6 0x2e1c046c7650312))) (q (q (w 0x223c03c85b3187a 0xa744488035008e 0x2b9441041c390f2 0x18d42b28d0d106e) (w 0x21ec44581551126 0xd44408879111e 0x70c0ffc8851076 0x9a023c181008e)) (q (w 0x70e01a88810016 0x80637e83051125 0x8743aa88630e2d 0x220c05b85ed0cce) (w 0x224401a88810016 0x23443c422f931e 0x22040058883011b 0x7fc4c78891006a)))) (q (q (q (w 0x23f20ffc1810d02 0x255441d423b8852 0x8fe43c8015135e 0x38fc37d86570259) (w 0x7b451c412d8e5e 0x195c10d89e303de 0x4b430f86870d1a 0x15bc41084dd05b6)) (q (w 0x22142148a8b14ae 0x222c00a8305014e 0xd44408b8710f6 0x4b6129898f1122) (w 0xf2c4e981f31645 0x15bc274847308ea 0x4b4442845d0852 0x222c43c8015060a))) (q (q (w 0x2e045c3859110f6 0x220443f81ff111e 0x11c4c78891006a 0x4b611f88930db2) (w 0x4b40f6cec710f1 0xfec6ee412d9d46 0x46c06e81b710ee 0x5401a85f10742)) (q (w 0x545448a3e83ff 0x1cea11fc1ff1126 0x221427587130d06 0x8fc4418b870016) (w 0x223c0ff88930dfa 0x263c4488079002a 0x41a0ffc0351102 0xea43df8be90682)))))) (q (q (q (q (q (w 0x12cc145874b0df2 0x17c42c7885910ba 0x2fa2083c3790dde 0x3e377800f15a2) (w 0xc7c01582e708ad 0x2fb41d78441081a 0x45c37c402b8692 0x3c01587bf0096)) (q (w 0x28fc37785f10b1e 0x3e25b810706f2 0x222409681ff10f1 0x11ac453402b808e) (w 0x3c1bc86ef0a52 0x4fc43c400f8056 0x2a0c01540478056 0xbe451889e08097))) (q (q (w 0x6dc43b883b0302 0x105432c83f6820f 0x97438b4117980a 0x2164321864103d2) (w 0x1a1a096c6ef0b1e 0x45c1928403083e 0x4b44498def0336 0x2e040838e87038e)) (q (w 0xac43d888b111e 0x263c007887f091e 0x172c02380351102 0x163c2e4837f06b6) (w 0x7a2083c61f0dde 0x1bbc2c781c704ba 0xbe451789be822f 0x734107883b0a92)))) (q (q (q (w 0x131c27a811710ee 0x224c44a87170e26 0x18d411786390c6e 0x222c30f81070d02) (w 0x16cc015887b10b2 0x11c44280351102 0x172c2e4837f1b86 0x2f12083c6ef0b1e)) (q (w 0xe541cc842d00ba 0x88c115888f1702 0x263c43f81cd0896 0x17241ad85cb1b86) (w 0x17425a8d9880bb 0xfac01c8ba91bd6 0x41c2d485ab065a 0xd4007802b0a52))) (q (q (w 0x370c2e48047110a 0x1b4201cc6ef0b1e 0xac294805d896a 0xe435c8047110a) (w 0x22541fd8a30820f 0x21dc0e682290e9a 0xe435a82d9020e 0x14a46e185cb036e)) (q (w 0xe6377858f0056 0x193c4df83fb10ed 0x1b64083c8930072 0x2214015852900ba) (w 0xa8208bc6b9008e 0xb6408b801500ba 0x263c01585290d72 0x16aa08bc047110a))))) (q (q (q (q (w 0x1b5406f83530062 0x5433384b502fa 0xac2948859112a 0xe402388850b1e) (w 0x350c4108715022e 0x992018c0351102 0x147434a867f03ba 0x5f42bf8581081a)) (q (w 0x20840188733096a 0xac29487151a86 0x221401a88810b1e 0xc608b8039008e) (w 0x2214018818b1125 0x62c4424031808e 0x3a1c0834039808e 0xc60c080390062))) (q (q (w 0x1ea201cc5491075 0x6443cf87d91a76 0x11e13e827f0086 0x100c023825303d9) (w 0x66c37e89bf1d36 0xac2c8887b1116 0xc42f6888f0b66 0xd4440800f10fe)) (q (w 0x11e74988770302 0x14dc108836f04b5 0x28c429d85610852 0x25cc518804302e6) (w 0x222c023889303da 0x16cc247802b10f6 0xc42ea85ed111e 0xd4440800f10fe)))) (q (q (q (w 0x21e474988770302 0x3a4c43b818107f6 0xc63e4836c801f 0x2b82023c4b51059) (w 0x204a083c8790ec6 0x268420d842d008e 0x42023c65103e2 0xe741ca801d08be)) (q (w 0xcbc212847f08f2 0x1eac3d8863319fe 0x21ec4458a27008e 0xd444085df0a52) (w 0x10b408388128023 0x105434388930836 0x14a443d888b0022 0x4644286510bbe))) (q (q (w 0x2a0c00885411075 0x222444885910056 0x21bc0584011801e 0xe9c13d82d9024a) (w 0x6f43b985a90f16 0x187c0ed87ab0c66 0x1a1c0f8803f0e7a 0x1ab435286ab0b12)) (q (w 0x17141cd832d066a 0x15245c4841f1c5e 0xed41dc83fd1c32 0x21ec445860d0022) (w 0xac2c880351102 0x19442ef8681071e 0x466bc800f1112 0x20ea01fc9671111))))))) (q (q (q (q (q (q (w 0x21e201fc03f05e6 0x2224328873d0402 0x20ec17d8a83110a 0xac007803f0022) (w 0x224c37d83d28023 0x223c0e589bf0e7a 0x3c444865d0022 0xfc0258884807f)) (q (w 0xcbc2118394807f 0x15f40a786ae808f 0x1c2c25a86c70942 0x22143af83d30622) (w 0xac29486350096 0x3c008888f071e 0x44046888e8097 0x16c46e780d0811b))) (q (q (w 0xe7422f813d003a 0xcbc2118a6f015e 0xd9c0fd825b1782 0x13ac0da820d0e26) (w 0x1bf42f0852d0a6e 0x344046888481a3 0x224401f804b1126 0x21ec44580111af2)) (q (w 0xac2c880351102 0x15fa008c00f1112 0x2214294844902fa 0x220427c882109d6) (w 0xe4015403f806a 0x15342cc84068073 0x10545fb86290072 0x12cc01f888f0ca2)))) (q (q (q (w 0x13ac27a84c9110a 0x123c015887b1116 0xd4440801110fe 0xe637e800f1112) (w 0xfe2a085490779 0xa8c0e587b11076 0x222c3288e1717ee 0x1bf438f81fb10f6)) (q (w 0x1e443c404b8e26 0x12c068c88f011b 0x4443f802b0072 0x31c201cc00f1112) (w 0xbe443b404b8ebe 0x21e410082910e7a 0x2214025888f0ca2 0xe4449883b0a76))) (q (q (w 0x3c444802b0a52 0x21e2007c01110fe 0x4443f800f0092 0x2c71e400f8302) (w 0x220400788830056 0x2082007c027006a 0x4601a888103d6 0x2c015c3051105)) (q (w 0x224c43c80351102 0xe66bc88910022 0x6a422e832f18ad 0x1e6c1954049804a) (w 0x21bc3d58d971112 0x164443d888b04b6 0xd4440800f09b6 0x25ca025c6fd07ea))))) (q (q (q (q (w 0xfec021ca310086 0x21dc4f082bd0096 0x1c4c0fd84b50522 0x1bf4005871f1106) (w 0x21e414e80151122 0x145428288930e2e 0xd444080390a2e 0xe643f800f09b6)) (q (w 0x1ccc0c0404b8292 0x45e541856e820f 0xe444284db0852 0x3c083889510fe) (w 0x4b6437825a824b 0x221409ec4db022d 0x3c08388950072 0x1594120869e827f))) (q (q (w 0x193c09f841b10f2 0x494447863510b2 0x16fa09fc04b1126 0x1cec35286a715d2) (w 0x4f401a88811506 0x136c448820b027e 0x222443f8039110a 0x1c5c092888f016e)) (q (w 0x224c007850b0a3e 0x220402580c51106 0x35e40838895006a 0x11fc58180488097) (w 0x1dd419881f314ae 0x222c0258821019a 0x3c26d859110f6 0x220443f8039110a)))) (q (q (q (w 0x27840838895006a 0x194414887fe8073 0x21e400a8079111e 0x37402740498072) (w 0x163c2f88a3f06f2 0x54399803900f2 0x12c02488888097 0x12601c84b710f2)) (q (w 0x1bcc444870710ed 0x1e444780490dde 0x21e401c8883002a 0x14cc0ff85428093) (w 0x1e400a88910092 0xd44408879053a 0x70c44240498072 0x141438b404b8092))) (q (q (w 0x124442800f0a2a 0x1efc1a48cca809f 0x37621984a90202 0x144c28180290e2e) (w 0x270c259800f10b2 0x12c4418049110a 0x4444941258072 0x286406e4011824a)) (q (w 0x4428a8505009e 0x12c44184b31386 0x3c01c8049110a 0x9d44be400f90b2) (w 0x1e43aa82a1112a 0xcb45d48491111e 0x1efc03983ab0dee 0x4143618c490baa)))))) (q (q (q (q (q (w 0x192416f82270202 0x10cc25485570702 0x141444987171432 0x216426d85170a2a) (w 0x12dc0078887006a 0xc5c43c401182fa 0xce3fe803302ae 0xe642e87f11595)) (q (w 0x221c43c8b4f0029 0xcc01c835b001e 0x15fc4448449111e 0x292c38b855310ba) (w 0x3c08087bf00e6 0x5f40088c7f096e 0x2d3c06840339892 0x2224007888706b6))) (q (q (w 0x27c4721888e8073 0x21dc17c89531126 0x128c568883b0a52 0x9cc44488950072) (w 0xcc10487bf19a2 0xce008817d096e 0xedc449876310f1 0x17541e7808d111e)) (q (w 0x2f9c27d80e1112a 0x40c03483c50cca 0x1ff4019800706f6 0x21ec445817d0022) (w 0x3c44380351102 0x10dc0324011896e 0x1b540818af709aa 0x204c16d87cd1a5e)))) (q (q (q (w 0x12dc42c8c7710f2 0x223c66883790dde 0xd40088885001e 0x224a019c83b0e66) (w 0x223c44380330de2 0x22040088885001e 0xce0468181006a 0x393443c810913c1)) (q (w 0x2d3c3ef8a7d0a6e 0x222c046888f0ca2 0x162c1c7848f10f6 0xcc3ad8889110e) (w 0x22440088885001e 0x27f40f382e28067 0x60201cc43f0c76 0x21e2019cd790066))) (q (q (w 0x94c2bc404982f6 0x19462489af144a 0x31dc2b788130836 0x147c1b9883b0a76) (w 0x278454688930fa6 0xd44478879002a 0x221425b800f110e 0x12401984db0022)) (q (w 0x30bc0134011811a 0x1ea40184033801e 0x12621487ac8063 0x2c745df81290729) (w 0x224c18288850852 0x8476386d3018e 0x1a943558da51bfa 0x222c2ce8b910b46))))) (q (q (q (q (w 0xd4440873910f6 0x3c443887f0bca 0xa3a025c01110f2 0x42429b8bdf10de) (w 0x21ec4458593003e 0x221c31180351102 0xffc3ea404f801e 0x2a042d0886f0d4a)) (q (w 0x188c43d888b009e 0xe5458e8041166a 0x221c2f287390852 0xd4440887f001e) (w 0x224c71088851d8e 0x21e4025861f0c42 0x12e00788870022 0x602027c0cf0671))) (q (q (w 0x9a4600404b8096 0x2cd423f83bd0042 0x377c315862d040a 0x2244389897d1606) (w 0x222c4498d7909d6 0x3c443873910f6 0x19601a888110fe 0x1e541ce80410ed9)) (q (w 0x2dec0d38b85008e 0x7ec034c02108be 0x293c58182051482 0x378c2d140d1966a) (w 0x13a45df8b7b0f3a 0x1a94615872e81bb 0x7ec59441098df6 0x3743fc8afa824b)))) (q (q (q (w 0x13a408483ff0f4e 0xae459a871509b6 0x11fa06ec2d3024a 0x34638a80dd01a2) (w 0xffa06ec8d70409 0x168c2d08b7b0d4a 0xffc5bd859c827b 0x9a423e86a70d56)) (q (w 0x34406e84e9027a 0x34659a8715024a 0x1f24352822d06d9 0x2dec3d482e50b3a) (w 0x21bc3fd40dd89d2 0xe542ce83610c62 0x3741ff841d0d4a 0x2e1408b412589d2))) (q (q (w 0x4945278b0316f6 0x222c591880d0342 0x221c59a848f10f6 0x45e01a8881001e) (w 0x2c0c23f80691481 0xffa034cb35149e 0x1a426d80dd0212 0x3761698b350e2a)) (q (w 0xc61ff822d0061 0x16745c886a509d2 0x372084cb3505ca 0x1a9401840dd83ee) (w 0x168473f8205172a 0x45c170810901ba 0x222c6ef8b3501a2 0x221c39c848f10f6)))))))) (q (q (q (q (q (q (q (w 0x220443f804b001e 0x22540328715006a 0x460138011020e 0xc60078ddf004d) (w 0x2bbc5758aed0e2d 0x60c025888f0eca 0x21e425a8011110a 0x30ba008c011110a)) (q (w 0x22445c38ddf011a 0xd400780111af2 0x22440188b868023 0xd443c829d00f2) (w 0x2e1c013404b891e 0xd4247804b0066 0x7ac449802b004f 0xd444080111042))) (q (q (w 0x334034402b90f2 0x1c541028a5b03ee 0x1ce401880650212 0x21e403c801510fe) (w 0x222c015888509da 0x221c01a888110f6 0x9c0088821001e 0x44c02c402b8d02)) (q (w 0xc625985590ea2 0xc1444284ed01d9 0x9c44180351102 0x3c44382bf1126) (w 0x21e400a888b10f6 0xac4478d791122 0x27ea007c0111042 0xa6c00740118a26)))) (q (q (q (w 0x330405e846e802b 0x23ec12f8928804f 0xce2068d728057 0x25d201ac0431b11) (w 0x2cf4395404b85de 0x2c0451840598e52 0x9e4062406585ee 0x1e60d6800e80d3)) (q (w 0x163c36f8995001d 0x346300800e811b 0x3a06eca930e3d 0x4a2076c559127e) (w 0x761ce8395003a 0x41e17b802d17b9 0x173a084c6ed104d 0x22d2089c5cb1c8a))) (q (q (w 0x45e45b88b30016 0x496467855917b1 0x4a62bf832d1825 0x3a09ec3790281) (w 0x17e4007407780ee 0x506303800e827f 0xc720a4c31f0755 0x53e3758b070746)) (q (w 0x3a033c067001d 0xf941d54173838a 0x6bc007417b87d2 0x4be2ae812e8303) (w 0x1d320c1c4611051 0x704007418b9832 0x69e34780c48323 0x784055840f0135))))) (q (q (q (q (w 0x1ac0c281dd048e 0x14542218d9c80d7 0x37606e8a1c8157 0x1a7a0c2ccd11a5d) (w 0x1b1455241ad87c6 0x33e20d7c55f0b4a 0xf8c34c41b581f2 0x32a405a8a18837b)) (q (w 0xb3a05ac37b08ca 0xbac74d41c1896a 0x2b601080ac8387 0x2702008c75f0021) (w 0x6436741c58e12 0x157c0a541c7916a 0xf0c39a41cb8aba 0x76e3aa8cb8839b))) (q (q (w 0x176a0ecc1d9001d 0x228c5cb41dd851e 0x7ae37583f083c3 0x1f120f6c4b91119) (w 0x1bac16341f18dd2 0x7ee2af828883ef 0x3120adc4b502b5 0x1b6432341ff9c3a)) (q (w 0x82625e83dc8403 0x1b52105c6eb0715 0x1c035420d9146 0x83e4c78baa80d7) (w 0x2f02088c1110189 0x1acc2ca42238c22 0x8a60678bfc844f 0x53a089c6e90225)))) (q (q (q (w 0x17645f9414f8602 0x8be3a783cc845b 0xf2a070c3d901c1 0x914007423f8642) (w 0x6ae0d5800e848b 0x3a123c24b001d 0x17f400742498be6 0x936126800e8497)) (q (w 0x3a11ec23d001d 0x1ec00741d783ae 0x1c6038800e80f7 0x3a036c06d001d) (w 0x1d400741b18362 0x3e0ea800e80eb 0x137a0a2cb990289 0x57c177816505ea))) (q (q (w 0x12dc03d83ae82cb 0x232401788ca83ab 0x86c4fc424f91a2 0xb741348a5a84b7) (w 0x97619984eb040a 0x77212fc4490841 0x8f40f441dd86be 0x1ec08f4245848a)) (q (w 0x1ec0a083b084cb 0x9d623288f484d3 0x13448885e911e5 0x3ae428e83290c6e) (w 0x120c36584690b52 0x175436f81950696 0x243c1c38910809b 0x12e447985e10bd2)))))) (q (q (q (q (q (w 0x9d41df8147009a 0x136286834b0dbe 0x9b40a3c0210351 0x1de415e82551bfe) (w 0x79404d41958f2e 0x1a9457884a28137 0x27c439e80ef0a52 0x79632882f912e6)) (q (w 0x22da12ac0cf1b11 0x9d607781050876 0x12ea13cc99918e5 0x126413c8c170a12) (w 0xdf40b985cc84f7 0x2874060865e8513 0x163c0d88a48851b 0x9d4425428f8492))) (q (q (w 0xd042ff8bba84eb 0x1fd450c886c8527 0xd44159429790d2 0x1ae040806a8537) (w 0x96012802313a5 0x167a040c2bd11c9 0xeb214ec62d0342 0xe7a14fc3b30936)) (q (w 0x1bac22942a18812 0xb441f181e68547 0x1c2431d81c50e4e 0x5dc59742af85a6) (w 0x1bac2ae850b11c6 0x2d44337828682ef 0x2be437582af05a2 0x3446e542bf8546)))) (q (q (q (w 0xc6c0668203058f 0x15742838b3b1196 0x1fa441384db0c6a 0xafc1518af919ce) (w 0x3c35142039062 0x232c06680d1058e 0x80c5a88b2b07c6 0x1fa441384db0c6a)) (q (w 0xafc1518af919ce 0x141c1ac400f9062 0x26f2101c3e716a2 0x25ea15fc3890202) (w 0x157415f84b70202 0xeca163c5b308da 0xb2e501838900f6 0x1bac16584b714e9))) (q (q (w 0x232c41380cd0b66 0xb2c0a087da8597 0xabc1f188cb019a 0x1bac1638b511656) (w 0x136c451800f11a2 0xb1e57c87e9104e 0xa1c5a8863b0379 0xb1c4698667027e)) (q (w 0x228c0078af90406 0x8bc39642039a5e 0x4fc1438b510c76 0xb1e57c86eb0cce) (w 0x33469782630595 0x98e465882709da 0x13b4131843f14e9 0x19bc1718827019a))))) (q (q (q (q (w 0x18ec4698af9045e 0x2cac46586eb055e 0x13b40b78142845f 0xfcc413807d019a) (w 0x18ec337869305c6 0x1f615c8b2b1196 0xef20a1c0cd14fd 0x3d459a8d0f1046)) (q (w 0x2fc09081691646 0x209c40383c11cbe 0x111c40b81710286 0x2a3c17681fd0d3e) (w 0x2104255852900fa 0xe241ab8a590202 0xae411781411192 0xabc465872d142a))) (q (q (w 0x1bac1e78b2b0c76 0x2314697846d15f2 0x234c2c585d911aa 0xc2a03ec8d1058e) (w 0x19bc15f82b5113a 0x15741438b3b09b2 0x80c163807d16a2 0x11b457c86eb0e12)) (q (w 0x1f6451800f1a5e 0x2cd40d0882316f5 0xccc2c58205149e 0x1f600a807c8287) (w 0x5a607789c51675 0x341a180730291 0x5a42ae849f093a 0x43c04f407395f2)))) (q (q (q (w 0x35544ee812f056e 0x18ec59d87090546 0x208c12181dc813f 0x162c4c481bb0286) (w 0x234c46588c914b2 0x2cac04f88d511a2 0x1574327800d079e 0x298c1768b3b151e)) (q (w 0x228c03988f704fe 0x6c0048af90dd6 0x26077825318d6 0xd0c0a08075053d) (w 0x6ac0ec409f863e 0x19e41238075160e 0x232203ac5d511ee 0x234446988cb0286))) (q (q (w 0x71459782a309b6 0x12ac00686b9079e 0x228c1c4848b137a 0x2f92097caf90dd6) (w 0x50466f800d063e 0x1d4038812f096e 0x1bac4518b3b039e 0x3203acc6b15f2)) (q (w 0x27e57c855d013e 0x176c73f882318a9 0x9140cc412f8b16 0x9dc183813f14ce) (w 0x6f20a1cd2d0cce 0x18ec18d872d027e 0x52428f82c68293 0x34b457c814309e2))))))) (q (q (q (q (q (q (w 0x1bac1578667050e 0x2c440d6872c8287 0x4c31d81430546 0x52657c8667050e) (w 0x6945ba85390ae1 0x5a60b7858b0eea 0x10fc3188a59171d 0xb8c00981e7079e)) (q (w 0x21bc41387fb02ee 0x28e450e86ed0342 0x1cb415c89ab04ee 0x231401e86eb0e12) (w 0x23440a488d30cf2 0x13620ccc8a315f2 0x2cec11288e30562 0x18ec009846b0aba))) (q (q (w 0x1c2445181990c7a 0x2102009caf90dd6 0x1fa441380cd02d2 0x235401e801309b6) (w 0x23440a488d30cf2 0x4e4518af9001e 0xf60a086670511 0x5263368ad50d41)) (q (w 0x3b544ed81e10401 0x5a612085ed0c6a 0x66609f819103e9 0xc2c27882a900b1) (w 0x19ec6418d2e80b3 0x52a02dc46d00b6 0x35320d0c5130a06 0x9142d48ca11682)))) (q (q (q (w 0x276c61382ad0d8a 0x34436c86351146 0x6ae2ab8a94834b 0x8f42c48c2b0d35) (w 0x6b609f866b0332 0xe042e9822b0131 0xdfc14284b51aa6 0x5446540998aae)) (q (w 0x238c1f28cf0837b 0x174200857d001a 0x1e1425a8305041a 0x7c40d08b2f0d72) (w 0x362ac88a30dd6 0x1e003806d0365 0x704690805b00b1 0x1cc456a82310e12))) (q (q (w 0xb7c33b81a1082e 0xc401484b30ab2 0x2d42018c7851146 0x1b5c65040598886) (w 0x76c56b805880b7 0x1c7202cc4b50416 0x6042d6405d8872 0x4ac66d406d81a2)) (q (w 0x149a0c0c6eb0ab2 0x101467183430556 0x15640a0826900f6 0x9cc22484b30dd6) (w 0xa6411641b382fa 0x218a0e2cb0f1312 0x298405d41cf8bda 0x53a05dc667139e))))) (q (q (q (q (w 0x8340a5845500d6 0x70425a87e702b6 0x1912035c5591146 0x52c33a81e900f2) (w 0xe8c3a486b50e22 0x53e2c788a30e8e 0x6fc3a484130301 0x56e2ac8465095a)) (q (w 0x95c56184390295 0x199c10e813f048e 0xe4c4d2814a8383 0x52a0edc4ad15d6) (w 0x6245758aef0156 0x1604280828a8157 0x1faa0eec4b90b0a 0x7760f681dd0ab6))) (q (q (w 0x13b439782e3104d 0x1e42d541e189b6 0x34ba03cc6d90c86 0x23ea033c06700e2) (w 0x1f0c4654071826e 0x31c23b801c826f 0x36d400f8b1c803b 0x3d407881e78ef6)) (q (w 0x7450e89d301fa 0x2cb459f84ed177e 0x10a41298c6b0aee 0x383c32983bc81fb) (w 0xa0426e84e9003a 0x31ac0af82ef02c6 0x287406382710852 0x5fe329817e82bf)))) (q (q (q (w 0x584687856f177e 0x57c4b9804302ba 0x57e2148c6b143a 0x1ed20f6c1ef1c51) (w 0x2efa0f7c2ef05ea 0x2a020f3c4dd03ce 0x2efc6da81e7003a 0x3c42b784dd02fe)) (q (w 0x25cc021815d02c2 0x5bc0af81ed03de 0x21042148c6b01fa 0x232c46988c911b2) (w 0x28444d580710e2a 0x8ec041884082bb 0x232446c84eb0852 0x57446e88cb02bf))) (q (q (w 0x1241ce415d9356 0x11fc23e801f08ba 0x31ac067802513a6 0x27840ae88ce803f) (w 0x32bc60c84a08093 0x1bac3a387490d8e 0x22b4004807c82bb 0x26f4082810313c2)) (q (w 0xf3c0238b5106b6 0x29644688b35025e 0x1c543a78af9001e 0x218446280490d02) (w 0x232c46985e1026e 0x1a942e140099192 0x1f54111812d0e36 0x11e1298d230bc2)))))) (q (q (q (q (q (w 0x26bc0238b2d1081 0x1a040578577083a 0x97427588d5118a 0x107444f41058bc2) (w 0x4be2978b9a825b 0x4bc0238bb30121 0x94c4208159025a 0x1a0412e8105135e)) (q (w 0x178446a88c50092 0x237427588c911a6 0x233c4f088cb0012 0x357422c8a548013) (w 0x89c597873109b6 0x1bac25a87510bea 0x1bd406c88dd0ab2 0x11e45180090ace))) (q (q (w 0x6ec1fa848d043d 0x298c4b9814b042e 0x47c69780ef169a 0x287406080c71b46) (w 0x19c25a82711472 0xc243ca404984a6 0x1c6401281a90c36 0x11ec23e89d309c6)) (q (w 0x2c3408f84590182 0x19c70684b518d6 0xaf4161819b04e6 0x21bc0d489d2820b) (w 0x6c3bb87ab0f2a 0x25cc69782170376 0x414077810314c6 0x3a5c02482c3057a)))) (q (q (q (w 0x3a64456834d104e 0x9cc1058e0d0336 0x36446988d90ab2 0x1bd4635804711aa) (w 0x27844648a110012 0x2ac40d040479196 0x77c0a54049965e 0x12d4105805d02fa)) (q (w 0x122081c5590eaa 0x12637585590eaa 0xd3422c806d155d 0x209c0c083e707da) (w 0x2374081805d0a4e 0x89c26d88ad0092 0x12d410580591d32 0x156443080470eaa))) (q (q (w 0x232c00486f501b2 0x20c11d4009802a 0x52a023c4eb0852 0x1d3c57c81770072) (w 0x5ec3b440398e12 0x278c3278e0e8093 0x1f4c024405996e2 0x129c2af86b90296)) (q (w 0x13f420282b90946 0x43406a80df143a 0x1bac45186f50182 0x396c0034049896e) (w 0x28c5b8841b0c9e 0x379a003c373093e 0x52c037843703ae 0x1fc0e68007182e))))) (q (q (q (q (w 0xf1438484b700f6 0x12446e40078202 0x162024c38f01c2 0x137427485290a72) (w 0x205c152842f18d2 0x31ac0048709000e 0x1e42088d911aa 0x1eac140886f0fd9)) (q (w 0x1c46e84eb1a46 0xbd417781bb0036 0x25cc5318d2f05da 0xcec1e280ef0202) (w 0x1bd446a88410092 0x26ac129827718d6 0x39fa003c00900f6 0x6c44e988d108ee))) (q (q (w 0x21c1a1803b033a 0xdec50c846d1a5e 0x14a415284a3094a 0x13f446c8b33102e) (w 0x1c0878179022a 0x26ac25b86eb1146 0x1e469800900f6 0x9432a85c31b19)) (q (w 0x11fc35582c10576 0x13b452b86ed0fda 0x234c46c8827019a 0x31ac003825311aa) (w 0xe2003c8cf1356 0x348c1a340398dd6 0xfe46c9404984a6 0x15dc2b98b2d01ea)))) (q (q (q (w 0x9940b689c913de 0x31c067828101de 0x348c15e80490182 0x237446984eb099a) (w 0x228c1c7803911aa 0x94c13b8c6b096e 0x27c03a40398d02 0x4c007807d00e6)) (q (w 0x209c6a188dd173a 0x228c00487330072 0x1c34089ab04ee 0x3bc1404007919e) (w 0xaf427e80c7019e 0x13341c68d230092 0x19e446e829309d6 0x1ec1c788d511a6))) (q (q (w 0x17541298c6b096e 0x3c33c40138d02 0x1c3445180130e9e 0x233c00489ab000e) (w 0x3e3a88030800f 0x161413480290365 0x4e224875518e2 0x6c140845f0161)) (q (w 0x330c07784050242 0x52c23589cb159e 0x12cc37588a318fe 0x1164103401b84a6) (w 0x6c26d8e3b08f6 0x1bac50e80810586 0x12cc41c88d5118a 0x39345ff401b8ab2))))))))) (q (q (q (q (q (q (q (q (w 0x2acc3148d231cc6 0xbbc0dd828110de 0x3bc4b98a6305da 0x30406380cf0676) (w 0x22b442082530036 0x350c4138e971d32 0x1c3446c800f11ba 0x23142ac86eb0dea)) (q (w 0x4c13988d311aa 0x1c25985591146 0x15ba003c8cb0012 0x8c51d8bb31ab6) (w 0x4440d3869112a2 0x13ac22d88d5071e 0x233c2ee85d90472 0x36409b87a3119a))) (q (q (w 0x1c00486f511a6 0x1e00a89e11196 0xccc70c8b350aa1 0x26422884d145a) (w 0x2d7400480fd1191 0x3c405840098056 0x1e043b880c708be 0x5640b8804100c2)) (q (w 0x7c2148d7f163a 0x232452c88d11082 0x236401582530012 0x3342768a748013) (w 0x3c0af8008801f 0x92424787330013 0x31ac45688cf0baa 0x173c1c28232801f)))) (q (q (q (w 0x1142009c0510b96 0x5c4413881700ee 0x210402380fd02de 0x78200dc0711192) (w 0x172c38486d90322 0x1a3432788dd0c3e 0x10a46ca80470122 0x6c11a88c91082)) (q (w 0x163c2d286e90026 0x1c451800f115a 0x17a4464400f91b2 0x22007c00f11b2) (w 0x31ac399800f1ad2 0x2646788ad091e 0x232446c85e9026d 0x16ba004ce990012))) (q (q (w 0x2c3427e86b9069e 0x363a8800c801f 0x1e0c2e781290275 0x209c74b81b701be) (w 0x23740778d4314c6 0x3403381b1001e 0x1ba413984b5041a 0x169446c85e90ab2)) (q (w 0x3e456858f0492 0x2344369800d11b9 0x232446c800f14b2 0x1bd406c8009000e) (w 0x612004ce990012 0xde412581d50692 0x52a006c11b02e6 0x12dc60b81fb13ee))))) (q (q (q (q (w 0x3e1bc824b00f6 0x272009c0070012 0x18c10c8175046e 0x1ebc5ae842707b6) (w 0x1f043c8877f057a 0x21bc3b6818f0b62 0x9434881f9018e 0x106473b84791a46)) (q (w 0xe3c74c88ad04a6 0x13ac22d88d5118a 0x1e8c46685e311ba 0x4c46c88cf026e) (w 0x15419440138012 0x4f4585874b08da 0x364259885d06f2 0x1bd4004824b0026))) (q (q (w 0x339a004c0071146 0x59442040138402 0x13ac6918a6304fa 0x6dc53388dd04a6) (w 0x1c0048dc10026 0x4e46488d5118a 0x2be40a1828716a1 0x1a0439988dd173a)) (q (w 0x23442f3825d0cce 0x228c46488cf0026 0xc7a009c0070012 0x12dc0cb8185182e) (w 0x199c0f1803d027e 0x4c5d186cb06f2 0xbc2009c0070012 0xcbc0798d230ef6)))) (q (q (q (w 0x39dc23c8a91066a 0xd6c53383f504a6 0x234472b8dc1070e 0x231434088c90bce) (w 0x6e466845b11aa 0x1fdc2f583371339 0x1242e8886f0f9e 0xe3c4d58e7708f2)) (q (w 0x237422d84eb0036 0x233c09b87a3119a 0x16cc00988c511aa 0x4e0048681000e) (w 0x169400dc4430295 0x156463d86c50176 0x4c06c821d0eaa 0x228c37a8009027e))) (q (q (w 0x52a004c015000e 0x199c3ab8287035e 0x704007806a8027 0x244f040238eb2) (w 0x4fc56180128013 0x4e12387570cce 0x3622004c0091195 0x6d417a869d08c6)) (q (w 0x1dca014c9750a6a 0x22001c7a10006 0xa444654009802a 0x9bc30a847e8057) (w 0x58c0b082828063 0x289c53c40398ade 0x584108827f04b2 0xe40b1852f0a72)))))) (q (q (q (q (q (w 0x267c0a540398ade 0x52a01ec6c70e1e 0x199c3aa821d039e 0xe9464e818a8083) (w 0x11e25884650dd6 0xfa450e82b912c9 0x146464a84830182 0x3bc4e240498db6)) (q (w 0x72c252804700a3 0x12c423286eb0092 0x22b44f087090012 0x129202ac6f50ed6) (w 0x1194375815d00a2 0x40409940518012 0x1660718085023e 0x205c41380770822))) (q (q (w 0x232468f816d02de 0x157c4208661119e 0x7dc02885290396 0x22b402a80090962) (w 0x2d41d2405193c2 0x228c3758ca90396 0x39408c40558962 0x32745f881011a5e)) (q (w 0x12c423286eb16fe 0x12640f5814b067e 0x26c052405d8012 0xcec0eb8131031a) (w 0x10141bd849f017e 0x132c01d83ab0766 0x67435d848507de 0x1bd450e8a390182)))) (q (q (q (w 0xcfc159807b08ca 0x22407484b10112 0xcfc15988ad00ba 0x1543b581eb0296) (w 0x1bd425880510932 0xee74c88a30012 0x52a028ca710011 0x2cac57c8b470a0e)) (q (w 0x71446840558dd6 0x2ffc08c844506a2 0x2e8417682ef008e 0xe24697897307ea) (w 0xd6c12980ef0202 0x278442084a5193a 0x23742f084b1074a 0x235446988ad1192))) (q (q (w 0x1a0423286eb0e66 0x2401d88a300aa 0xd442eb88d0808f 0xbb45b88119065a) (w 0x2e8469788ad12e6 0x234c46e881504e6 0x2384077812b11b2 0x11940c0841319aa)) (q (w 0x1bac00481bf095a 0xa6c468405d9146 0x236424882731a5e 0x121c55e84db065a) (w 0x17416b835d01ce 0x4ac0df841319aa 0x1bac01d84ad0302 0x54508800908ca))))) (q (q (q (q (w 0x5c00a803a80bb 0x319202ec00900ba 0x12c41068c970fae 0x2402e86db08ca) (w 0xcb408c820e80c3 0x22b44b98a7305da 0x233c46488d90012 0x12941ad80e501de)) (q (w 0x1bac25883a5041a 0x2402e8bd508ca 0x19045be406180c2 0x2fe405e8a0d0296) (w 0x18e2c787090fae 0x25cc07784b112f5 0x53c176800908ca 0x163c2d280630ed6))) (q (q (w 0x1842ea84ff1ad2 0x2f5423286eb0dea 0x18600a800900ba 0x298c17681b70391) (w 0xdfc25580ef12e6 0x2423286eb0ce6 0x1ae258820c80c7 0x15fc20d868b0249)) (q (w 0x171c0ec8235021e 0xbb40db874d0c9e 0x1404456897314c6 0xb344c5803d0296) (w 0x8c139820d00ce 0x267c37581bf0ace 0x3bc02e8465095a 0x8e004806111c2)))) (q (q (q (w 0xa3c0a580b31a5d 0x267c0118d69009a 0x123c03084ad0256 0x2402e8bd508ca) (w 0x27840048a711146 0x101406d8a188047 0x1264257827904f6 0x2dbc140403d9146)) (q (w 0x287406480c31a46 0x22b446a88d304a6 0x31ac41382c509e6 0x3bc01e88dd119e) (w 0x11c2578b7f0942 0x8c02a84650dd6 0xf600a88a30012 0xbb40db805319f9))) (q (q (w 0x1294077827f14c6 0x119437584b107be 0x18c129800917aa 0x4c09f8667115a) (w 0x1444f0803d0046 0x151c00a84f08027 0x9140a482a101a2 0x19b456b87430e22)) (q (w 0x154232818102b6 0x1bac0df84ad002e 0x3b201ec8a30eaa 0x29c401e40479146) (w 0x240118013008e 0x8e25880088027 0x237400487090091 0x52c0048465115a))))))) (q (q (q (q (q (q (w 0xf6009855f0aba 0xf2023c0e51a5d 0x8e74c8023002a 0x15740a585190631) (w 0xd7400480130abe 0x1dc02c40238046 0x5bc26d8817104e 0x28b401c816d02e2)) (q (w 0x233c46c85e90852 0x14a400484b11082 0x31ac2af855d0296 0x4c2ac8023115a) (w 0xf60bc8cd28073 0x1dc01e8cf5104d 0x233c68f8817049a 0x8c01c85291082))) (q (q (w 0x15642ae855f0296 0x8e74c80150026 0x1b6c64a8c6507a9 0x3c25883df11fe) (w 0x12bc044400f88ca 0x250441380399192 0xec2b984db001e 0x52c2ac85290012)) (q (w 0x8c009855f0aba 0x50403d8bbc801f 0xec01188c88077 0x157c2ae814b0962) (w 0x5400780090026 0xf60b38826801f 0x2400780150072 0x4c2af855d0296)))) (q (q (q (w 0x15643f1400f8046 0x237a007c00f0026 0x23640078a2d0fde 0x544644013802a) (w 0x153a009c0130047 0x543f74039801e 0x13600a88d48093 0x2872028c0490071)) (q (w 0x49a029c9d31d66 0xbe4133816b01e2 0x934054808f135e 0x4d440b807702f2) (w 0x2ce400a88410346 0xef43c785750836 0xe0c2ba842b083a 0x3c59c80af00a2))) (q (q (w 0x6f401c8c6b0026 0x1dbc4e640138046 0x4e0de801300a2 0x28744e981f30591) (w 0x1d0200ec7b7003a 0x14a028c2f70436 0x377402180f104aa 0xbe4133821b0cb6)) (q (w 0x3fa02ac0a71686 0x36240028a630f12 0x11dc1ca835f06c2 0x14402980c7019e) (w 0x29c00e8bbf00aa 0x15ac2758383135e 0x4d4007848f0ada 0x16009803918d6))))) (q (q (q (q (w 0x14c59380431b25 0x108c4e880f705f2 0x1242b780a700a2 0xe45818c6b026a) (w 0x8c002804d135e 0x5401e4005837a 0x2f42002c013000a 0x1fa436c863500f2)) (q (w 0x66405b86b11146 0x17a42c786ef11b2 0x175446484c301d6 0x4e00289af0072) (w 0xbe43278dbb1bb9 0x4a00ec53b1686 0x6747364013802a 0x11fc4e98037065a))) (q (q (w 0x163c27680cd1a86 0x17545088d6909c2 0xc431a87a4806f 0x74427680cd1a86) (w 0x209a018c5d511ee 0x804065819d0116 0x214c45186d90722 0x1262c78199003a)) (q (w 0x60c2768ae512c5 0xdc01885d50092 0x346c4e6404984a6 0xc437780390092) (w 0x26bc1298013006e 0x744234013800a 0x1bbc2c7802b1166 0x23c448185e1120a)))) (q (q (q (w 0x142ea80131212 0x13ac46e4005801e 0x10c2009c8cb119e 0x76a00ec5530aae) (w 0x1d94055402b8eca 0x8442494031896a 0x1eaa01bc2f70432 0x7a201cc2bd0586)) (q (w 0x228c17140499146 0x16645180ca80ab 0x5a202ec8a30175 0x19a404c40619146) (w 0x10d41b9826880c7 0x3c43b94067896e 0x14340a5406d81ea 0x11a00ec557003a))) (q (q (w 0x1d640ee404781ae 0x94c10d803680df 0x195c29b873a806f 0x1474019814a80e3) (w 0x1b642c78249004e 0x24e4007890e8067 0x1d7c10081a480e7 0x237c00788cc80eb)) (q (w 0x242c007892480ef 0x1f6176867c80f3 0x230202dc0d100b5 0x7cc4e9407f838e) (w 0x141c02c4081943a 0x163c31a819916fa 0x1b6c377813f016e 0x253a02cc76100c2)))))) (q (q (q (q (q (w 0x1a9c24682150806 0x11140cf83d70d4a 0x20451c80f31a46 0x17841b1825315b6) (w 0x1112030c2c31306 0xd8c129806112b2 0x28e40a38a1c80c3 0xd601a8a308107)) (q (w 0x1082042cba504d5 0x22642e80878516 0x2422045c5b71461 0x13bc3d9408f8012) (w 0x2661f089828123 0x2acc1b583c7158d 0x19442ee8bf71c2e 0x26e37e89830d02))) (q (q (w 0x1540d580110295 0x1563af84010a2e 0x314049845b0775 0x6d43ae89748127) (w 0x9d44d9409d8a6a 0x27dc03c829708d6 0x175421e837904be 0x260c1c789a300f6)) (q (w 0x5c3a58be680f3 0x244448f837910ba 0xe3c03d89a300f2 0x5426140178baa) (w 0x234a00bc0171306 0x23dc49a80798272 0x5e4c180171236 0x31ea04fc00d0879)))) (q (q (q (w 0x28ac130405d80ba 0x1241ef80471a5e 0x1b7c147808d08ca 0x163c0cc80b7096a) (w 0x5445640498dde 0x6542a48d28811b 0x19417c8955137e 0x1bf446a802d1082)) (q (w 0x23400a8077002a 0x72046c9830b22 0x76147806b0aa6 0x1ae74c808d002d) (w 0x12400a807511b9 0x251418288d88093 0x16446740498092 0x1ac024891f1246))) (q (q (w 0x5e00b809f087a 0xae46981890055 0x350c0e8803111a5 0x1e44c1802b120a) (w 0x246c4878935098a 0x1ec0444017802e 0x17544b58919121a 0xae4c185e30d02)) (q (w 0xac21e800d0045 0x8e4c180170bd2 0x1a0401180150e19 0x97a00bc983002e) (w 0x25ca011c13f00f6 0x210417c89551532 0x1c64042402b896a 0x11944658a411256))))) (q (q (q (q (w 0x2324129802b08b2 0x1bf400a88d1115a 0x1260118e990dde 0x16646083051159) (w 0x6240238b1511b9 0x12d423281db07be 0xae4084406b9d42 0x52c0d6801100aa)) (q (w 0xc1420088d114b2 0x16403581bd0472 0x1bbc25a8ea100c6 0x1da008c0231d32) (w 0x440248023802a 0x21a008c0171306 0x14c2024c07b0496 0x2412008c43d0022))) (q (q (w 0x20bc0ed82c5157e 0xc40c48765126e 0x1cc49a88d3060a 0x1f8c21e89830022) (w 0xc642e80488023 0xac04c84651195 0x5463588d111aa 0x822024c6ef135e)) (q (w 0x15625a846507be 0x70c01a8e191ce5 0x1394353845f047e 0x11fc0408ad309ee) (w 0x94c63585ef019a 0x18e52c88c911a2 0x14401b8425007d 0x25cc07880350ef6)))) (q (q (q (w 0x7c42082f90086 0x237402a81bd00c6 0x1640188c6b1192 0x12402680151d32) (w 0x46008843d002e 0x4400bc01511a5 0x463f189830046 0x7e21c855b00b9)) (q (w 0x64c3ca80390105 0xac22c8c670b1a 0x1bf4032802d11aa 0xc64d786ef002a) (w 0x52c19685c1133d 0x274c0ce895f0b5e 0xde36c858f096a 0xbe429480510069))) (q (q (w 0x3a5c6ae88410afe 0xdc06380cf019a 0x237436c8033004e 0x1bbc12484b518d6) (w 0x6f474c89af0b1e 0x10f400e85910062 0x8c00b80150022 0x211a008c7e31306)) (q (w 0x226c4e8401d95be 0x52a013c011135e 0xec46f8375043a 0x12f403d81391626) (w 0x47403e89748063 0x1ba433383c91082 0xc42a787550382 0x23c00c848f027e)))))))) (q (q (q (q (q (w 0x1ba018c9830016 0x35a439180338312 0x42a01ac98311d6 0x2e453182f50142) (w 0x21040a880ef12ea 0x3a5c28880e31412 0x382415c82c51572 0x2374310828d1226)) (q (w 0x6424788d111aa 0x4413b87e3097a 0x14c4019807b1306 0x2d940ab40338fc6) (w 0x3a5c28884e701c6 0xa3415c82c51572 0x5425e88d111ba 0xd42a780330a62))) (q (q (w 0x23c00c89af0062 0x443f1800b004e 0x349c46e40279306 0x6474c8015115a) (w 0x102018c0111306 0x9242a78755003e 0x5cc02b85ce803f 0x8476787988067)) (q (w 0x28e450e82ef05ea 0xb1421685e912ea 0x235446e88c911b2 0x62474b8841102e) (w 0x209a01ac983030e 0xde06080e3143e 0xd9408f82a7102d 0xee4c185e90dea)))) (q (q (q (w 0xcc53181b70225 0x28dc196803b01de 0x236437480371456 0x92446f88dd1192) (w 0x3a6425e86df0b1e 0xd400a802f003e 0xbc018801f135e 0x443f1848f0032)) (q (w 0x6f401385911306 0x260c00887e30016 0x2b41364017802e 0x8c4c1401f84d6) (w 0x8c00c82388047 0x1e8406940279306 0x3ec00f40318f0e 0x3b6c04b401f84a6))) (q (q (w 0x94c136826b0042 0x14d417f8db08067 0x25cc53182170066 0x8401887b9003e) (w 0x31ac135826d127a 0x7e00b841904a6 0x5c63580291081 0x862d980231192)) (q (w 0x3e44ba86e514c5 0x235401080011082 0x6400f82bd0586 0x16cc23880231306) (w 0x94c04e4001804e 0x540004021802e 0x272407782648003 0x209c01b80210f76))))) (q (q (w 0x106425f825311aa 0x7c15e82c3002e 0x5423889830032 0x8c00c80010472) (w 0x64d785b31306 0x37e41cb81530121 0x137c0ba842b00be 0x1e4c3d88d6b18d6)) (w 0xb45cc82950f5e 0x7e0128533014e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127007888228405),(1,119989651124392437494104068),(2,7933054824775393484853),(3,140203169316985),(4,17114497145),(5,123703179010133),(6,127008962699465),(7,17114521721),(8,56081536172085),(9,1135030265628328029),(10,193),(11,6845890613),(12,139102516093015),(13,1085491219885859022),(14,7821991513130841833527),(15,2576175533993244676826621567795205),(21,4990029900503500646972960406954037),(22,572025875844210733),(23,15369674953),(25,28412966872747968806952988),(27,7859177748450729451573),(28,14610384314609596538926),(30,105563586043937),(33,34088551882759),(34,21104029996760115457125443911306281032),(35,14295408774),(37,391845606865674271),(39,55531041890309),(41,307041168417064135518071259156),(45,9445872508951535780004),(48,309517050155985988885525471277),(51,132505581248713),(52,4685909891720541708343),(54,14647012062339440762884),(56,572024230469443663),(59,105561572974678),(61,1646729),(63,963870384137904182),(69,4095650118953404391477),(73,4686017986908295716949),(74,11602018595223797183906276791573839100802652086303),(77,38388006967747942606610463),(83,69825297080375),(104,16175145189),(110,4949442797771026957728874957824053),(117,1035937878343884905),(131,122106193817080500637327413),(136,4464616519029595217992),(139,7896161326732369723446),(145,5719953972808401096545890828779538),(162,21104029967045927035778136684175392798),(165,14631420108),(166,9335137992516717682876),(170,38388006936217796204838943),(209,69825498406943),(233,468430990793498671),(234,1044953324540444868),(238,9445881507353623863456),(242,4381532826993217730446937343565855),(255,67076048461901),(265,468430989786751023),(268,30239925592079),(269,61026586763311),(276,454910295165779973),(284,2064508),(293,15638257865),(295,105559827841096),(296,262463237633904823839481896966),(301,3837386691972967079983),(306,972888031169265812),(307,572008833413799958),(320,17614360195764928077464281604348329988),(329,8892362086603686486152),(330,572025878663061551),(334,4612154448320548741165),(391,563017030140936269),(399,1085487370991116421),(401,2576128492272010140842450311618589),(413,5030569956678113783759648618348597),(422,562996686356914205),(440,13503584177088541343790),(454,4888635184552708119442056862498952),(478,15053020595190753755202),(495,1040450275608510599),(512,9445872500154771898583),(524,4612122915423690072093),(542,1753174),(551,4685941425712012869679),(561,51682885427219),(587,572013781216280623),(627,123709353918621),(661,53332421566486),(728,1823994134176776196),(747,563012082741321796),(759,454892702778236933),(777,9371959417022582866041),(791,2576175538225075449395465035399212),(828,1035953271506673769),(840,53332153114644),(886,382838957366747165),(902,1080990367292006505),(905,69827377856604),(914,423386198426705951),(953,1787965337157812228),(966,3318043),(977,139102583947456),(984,1842030525603495980),(1002,14610298737421724516418),(1006,8523395679932775022793),(1009,1835104),(1066,9371513496329654018103),(1079,14647097636781151133702),(1080,50583239565331),(1101,572004985123282975),(1194,572025878461472799),(1196,67625804152854),(1200,864760955832901687),(1210,391847256133115935),(1217,120),(1235,119309897203784),(1237,1572918),(1239,54),(1241,8523368657784919367830),(1247,69827377872958),(1252,10805813278),(1257,30240126828564),(1264,52),(1275,8560262140434176327816),(1282,10805813344),(1293,563017030140600349),(1294,32989040254996),(1295,562980193548083220),(1304,34088551882790),(1313,572010484829167686),(1327,314470321470415540720478142508),(1372,864776898751209525),(1378,4058752127208035762198),(1391,572025877991710751),(1394,572010485164269597),(1397,77380144799408473029337248),(1402,463922444504735766),(1418,1139534415213011092),(1427,69825498669118),(1434,53332421550148),(1435,572010485097168925),(1441,572017632325591071),(1484,8523702366),(1500,30830486416546749686530052),(1523,574473094970082794893887996036),(1527,574473094970082798742581878982),(1587,549493036112338997),(1589,67),(1621,139102651064477),(1660,423386197419933718),(1669,37783433377475084505653318),(1671,15089819494550180372486),(1676,170161456337575601869779096912309474443270),(1683,864760955832819767),(1690,572025879535558743),(1710,1139532214645293084),(1717,69824827285535),(1729,53332622811168),(1739,572013781216305199),(1792,572024229798355023),(1805,32040297616812779986280454),(1821,1013431426019229853),(1842,141304224686176),(1849,144295676237479092629783422816950273032236),(1851,391858251249393671),(1862,2535563671855448907461402672087084),(1867,15100813340),(1868,183),(1872,141303419248764),(1899,14905446626656480772125),(1901,423386197420032007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506472 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x7c4d382651191 0x27240018cf901de 0x209c01980391c36 0xdc20c8295005a) (w 0x642388c6b11ba 0x2e641298edb1ad6 0x260c00b8533014e 0x26bc2d98001002a)) (q (w 0x16cc4b080168007 0x210200fc0150002 0x11c24384db15ca 0x12c4232882707be) (w 0x237446686db1956 0xc00085b3002e 0x64d78015003e 0x237c46580691191))) (q (q (w 0x5c46689830012 0x8e2001c0010b66 0x2446f401f8f46 0x112010c9830013) (w 0x233422d811103fe 0x235401086fd1196 0x33c5dc40239306 0x290c34888711cee)) (q (w 0x232c00988cd08b6 0x8c01086fd00e2 0xe3c00f85670e2a 0x42d980170006) (w 0x260c00080088007 0x14a413388408013 0x11ac4d987dd01de 0x2f9c4fb8bef063e)))) (q (q (q (w 0xde400684b700f6 0x400180050496 0x244c185b3002e 0x14ec0d180948027) (w 0x234459a884105f2 0x31ac46588d511b2 0xcb400480131306 0x34125837903aa)) (q (w 0x16cc00b8003000a 0x26ac00a89830002 0xe4698001802a 0x14d407c8af51191) (w 0x882004c0031082 0x864109821b03a6 0xdc2006c2530372 0x256473988051a16))) (q (q (w 0x151429f87b1158a 0x210402580f912ea 0x3446a806118d6 0x1c94420400d86c6) (w 0x3ac4648363001a 0x237400b80011306 0x2600489830032 0x22006c5350e49)) (q (w 0x2600a88cd002a 0xda41de86a7061d 0x343d884950a56 0x2104025853501f2) (w 0x93c2c5825b053a 0xe3c2388c6b0cf2 0x44c188d5005e 0x175c46c400d8006))))) (q (q (q (q (w 0x7742738755065a 0x11c41278e97104e 0x30c1404013871e 0x3e40098a1f0bde) (w 0x162c14e88410096 0x235446f8679049e 0x94c4c1847118d6 0x4001802f071e)) (q (w 0x2374004800d0fc6 0x233400a89830032 0x48a004c9af002a 0x380431781450f1a) (w 0x118c01980a7020e 0x31ac0018adf005a 0x14cc37e873f1a6a 0x22b469380088007))) (q (q (w 0x226c429400d802a 0x64004800d00fe 0x2621e8e991306 0x184c46188550fc5) (w 0x400480071212 0xc45940079306 0x235418788d30126 0x2400085331436)) (q (w 0xe00386fd1306 0x1f8c08b800b0039 0x260c00380090006 0x3a6400a8009003e) (w 0x123c03b4003887a 0x2584003c9830006 0x67c3b94009915a 0x297c07882510faa)))) (q (q (q (w 0x2cdc6c180430cb6 0x14ec5a181a304ce 0x209c420803d05f2 0x125c00488dd1956) (w 0x234c46a88ad04a6 0x1c000800318d6 0x3742888ab88013 0x1bf401b86b3090e)) (q (w 0x2e23284b10056 0x53446c81e51081 0x2c540608a1d0572 0x22b4467800b11ba) (w 0x123c00480110962 0x360a003c0070006 0x343c19d83bd02da 0x196c02980ef0182))) (q (q (w 0x9fc0218b270646 0xbe429d8b430346 0x23540028c6b0dea 0x94c22780071196) (w 0x3c45688d311be 0x21044c180010006 0x260aa8840800b 0x232c46a88df000a)) (q (w 0x260c001800f18d6 0x6c2c34005800e 0x100474b8d5d15d6 0x2342005c8cf096a) (w 0x67402d85b1009e 0x1bb412882b91dae 0x23640788ea10016 0xbe40f2827f0086)))))) (q (q (q (q (w 0x12d446e88d518d6 0x44129844f119e 0x22b44208003091e 0x1dc00280071196) (w 0x2e4c18003091e 0x23440ce80d10b55 0x274c35986bf0c3e 0x21bc01587130452)) (q (w 0xe422c8e8d00da 0x16ec68c8c67057a 0x26fc2a488d901e2 0x26c13f8a310086) (w 0x235463582f912aa 0x365c001802d04a6 0x22b446788410dfa 0x1400880071196))) (q (q (w 0x1dc001800b091e 0x164c18003091e 0x210417c808b1685 0x1002003c00111a6) (w 0x52c00388cf1cca 0x12dc03d80670526 0x237433c80eb0e1a 0x260c0018001115a)) (q (w 0x31ac0044007800a 0x38ec2bf400991aa 0x233c50284490aa6 0xd341c688270012) (w 0x1ec033824f0526 0x1c342ec85e1096e 0x234c456867901d6 0xc0008983000e)))) (w 0x123c03b80050baa 0x3a6400a89830006 0x13c2 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h28 h32 h44 h58 h59 h64 h76 h79 h92 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1106 85),(R u37 Z1971 37),Z2686⟩,⟨⟨Z285,(R Z4023 u20 20),Z285,Z285⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2161,Z2859⟩,⟨⟨(R u76 Z542 76),Z4113,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1583,Z2356,(R u57 Z3112 57)⟩,⟨Z818,Z1809,Z2484,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3943 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1154 u151 151),Z2019,Z2764⟩,⟨⟨Z400,Z4042,Z400,Z400⟩,(R u92 Z1442 92),Z2217,Z2910⟩,⟨⟨Z618,Z4138,Z618,Z618⟩,(R u37 (R u1 Z1677 1) 37),Z2376,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z901,Z1850,(R (R Z2565 u58 58) u178 178),Z3501⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3966 u32 32) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1217,Z2050,Z2796⟩,⟨⟨Z459,Z4063,Z459,Z459⟩,Z1517,(R u76 Z2265 76),(R u121 Z2937 121)⟩,⟨⟨Z687,Z4161,Z687,Z687⟩,Z1750,Z2398,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z969,(R u101 Z1890 101),(R (R Z2616 u59 59) u179 179),Z3632⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z3988 u32 32),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u121 Z1280 121),(R u57 Z2076 57),Z2829⟩,⟨⟨(R u76 Z497 76),Z4080,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1545,Z2333,(R u121 Z2981 121)⟩,⟨Z731,Z1772,(R Z2430 u79 79),Z3305⟩,⟨(R u85 Z1062 85),(R u101 Z1932 101),Z2655,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1111 85),(R u101 Z1985 101),Z2695⟩,⟨⟨Z293,(R Z4027 u20 20),Z293,Z293⟩,Z1384,Z2167,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z558,Z4123,Z558,Z558⟩,Z1597,Z2362,(R u121 Z3132 121)⟩,⟨(R u76 Z822 76),Z1814,Z2488,Z3427⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3949,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1166 85),Z2028,Z2768⟩,⟨⟨Z404,Z4048,Z404,Z404⟩,(R u85 Z1475 85),Z2221,(R u57 Z2925 57)⟩,⟨⟨Z651,Z4142,Z651,Z651⟩,(R u101 (R u65 Z1703 65) 101),Z2382,Z3206⟩,⟨(R Z906 u20 20),Z1865,Z2588,Z3519⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3971 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1223,Z2054,Z2802⟩,⟨⟨Z476,(R Z4067 u32 32),Z476,Z476⟩,(R Z1524 u32 32),(R u37 Z2278 37),(R u121 Z2941 121)⟩,⟨⟨Z709,Z4165,Z709,Z709⟩,Z1754,Z2402,Z3261⟩,⟨Z981,(R u101 Z1896 101),Z2641,Z3644⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4000,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1305,(R u121 Z2100 121),Z2838⟩,⟨⟨Z502,Z4088,Z502,Z502⟩,Z1549,Z2340,(R u121 Z3036 121)⟩,⟨(R Z747 u143 143),Z1782,Z2437,Z3315⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1937 101),Z2664,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3897 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z320,(R Z4031 u20 20),Z320,Z320⟩,(R u92 (R u76 Z1426 76) 92),Z2188,Z2889⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4129,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R u92 Z1633 92),Z2368,(R u121 Z3144 121)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1819,Z2541,Z3471⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3957,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1170 85),Z2034,Z2777⟩,⟨⟨(R Z429 u137 137),Z4053,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u85 Z1487 85),(R u76 Z2253 76),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4146,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1724,Z2387,Z3210⟩,⟨Z925,Z1869,Z2593,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3977 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,Z2058,Z2811⟩,⟨⟨(R Z480 u12 12),(R Z4071 u32 32),(R Z480 u12 12),(R Z480 u12 12)⟩,Z1533,(R u101 Z2310 101),(R u121 Z2945 121)⟩,⟨Z720,Z1758,Z2408,Z3293⟩,⟨Z1016,(R u37 Z1906 37),Z2645,Z3661⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4010,(R u76 Z181 76),(R u76 Z181 76)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2117,Z2842⟩,⟨⟨Z524,Z4103,Z524,Z524⟩,Z1566,Z2344,(R u121 Z3040 121)⟩,⟨Z786,Z1791,(R (R Z2457 u44 44) u176 176),Z3319⟩,⟨(R u21 Z1080 21),(R u101 Z1941 101),Z2676,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1141 21),Z2009,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R Z4035 u32 32),(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u92 (R u76 Z1434 76) 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2906⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4133,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,(R u92 Z1650 92),Z2372,Z3178⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1842 u44 44) u164 164),Z2557,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3962 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1203 u20 20) u32 32),Z2045,Z2792⟩,⟨⟨(R u65 Z443 65),Z4057,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1500,Z2260,(R u121 Z2933 121)⟩,⟨⟨Z678,Z4153,Z678,Z678⟩,Z1732,Z2391,Z3227⟩,⟨Z954,(R u37 Z1879 37),Z2604,Z3609⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3982 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1248 57),Z2064,Z2815⟩,⟨⟨Z491,(R Z4075 u32 32),Z491,Z491⟩,Z1541,Z2325,(R u121 Z2977 121)⟩,⟨Z725,Z1763,Z2414,Z3300⟩,⟨Z1038,(R u37 Z1911 37),Z2649,Z3668⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4019 u20 20) u32 32),(R u76 Z185 76),(R u76 Z185 76)⟩,Z1353,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2852⟩,⟨⟨Z531,Z4107,Z531,Z531⟩,Z1572,Z2348,Z3099⟩,⟨(R u76 Z814 76),Z1799,Z2463,Z3325⟩,⟨(R u21 Z1084 21),(R u37 Z1960 37),Z2680,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1107 85),(R u37 Z1972 37),Z2687⟩,⟨⟨Z287,(R Z4024 u20 20),Z287,Z287⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2164,Z2860⟩,⟨⟨(R u76 Z547 76),Z4116,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1586,Z2358,(R u57 Z3117 57)⟩,⟨Z819,Z1810,Z2485,Z3385⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3944,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1156 85),Z2022,Z2765⟩,⟨⟨Z401,Z4043,Z401,Z401⟩,(R u21 Z1449 21),Z2218,Z2911⟩,⟨⟨(R Z639 u5 5),Z4139,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u37 (R u1 Z1678 1) 37),Z2377,Z3193⟩,⟨Z902,Z1851,(R (R Z2567 u58 58) u178 178),Z3505⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3967 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1220,Z2051,Z2797⟩,⟨⟨Z465,Z4064,Z465,Z465⟩,Z1518,Z2266,(R u121 Z2938 121)⟩,⟨⟨(R Z697 u142 142),Z4162,(R Z697 u142 142),(R Z697 u142 142)⟩,Z1751,Z2399,Z3258⟩,⟨Z971,(R u101 Z1891 101),(R (R Z2618 u59 59) u179 179),Z3635⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3992,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1282,(R u57 Z2080 57),Z2830⟩,⟨⟨(R u76 Z498 76),Z4082,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1546,Z2335,(R u121 Z2982 121)⟩,⟨Z734,Z1773,(R Z2432 u79 79),Z3306⟩,⟨(R u85 Z1064 85),(R u101 Z1933 101),Z2658,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1112 85),(R u101 Z1986 101),Z2697⟩,⟨⟨(R Z296 u69 69),(R Z4028 u20 20),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1393,Z2168,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z564 u79 79),Z4124,(R Z564 u79 79),(R Z564 u79 79)⟩,(R Z1600 u79 79),Z2365,(R u121 Z3137 121)⟩,⟨Z823,Z1815,(R u57 Z2490 57),Z3446⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3951,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1167 85),Z2029,Z2770⟩,⟨⟨Z405,Z4049,Z405,Z405⟩,(R u85 Z1481 85),Z2222,(R u57 Z2926 57)⟩,⟨⟨Z654,Z4143,Z654,Z654⟩,(R u101 (R u65 Z1704 65) 101),Z2383,Z3207⟩,⟨Z921,Z1866,Z2589,Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3972 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1226,Z2055,Z2803⟩,⟨⟨Z477,(R Z4068 u32 32),Z477,Z477⟩,Z1529,(R u37 Z2290 37),(R u121 Z2942 121)⟩,⟨⟨Z715,Z4166,Z715,Z715⟩,Z1755,Z2403,Z3262⟩,⟨Z982,(R u101 Z1898 101),Z2642,Z3645⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4002,(R u76 Z178 76),(R u76 Z178 76)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2102 121),Z2839⟩,⟨⟨Z503,Z4090,Z503,Z503⟩,Z1552,Z2341,(R u121 Z3037 121)⟩,⟨(R Z748 u143 143),Z1785,Z2439,Z3316⟩,⟨Z1076,(R u101 Z1938 101),(R Z2670 u20 20),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3900 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z326 u5 5),(R Z4032 u20 20),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u92 (R u76 Z1428 76) 92),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2891⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4130,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,(R u92 Z1639 92),Z2369,(R u121 Z3150 121)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1821,Z2548,Z3473⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3958,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1171 85),Z2042,Z2778⟩,⟨⟨(R u65 Z434 65),Z4054,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1490 85),Z2254,(R u121 Z2930 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4147,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1726,Z2388,Z3211⟩,⟨Z927,Z1870,Z2594,Z3551⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3979 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1239 57),Z2059,Z2812⟩,⟨⟨(R Z481 u12 12),(R Z4072 u32 32),(R Z481 u12 12),(R Z481 u12 12)⟩,Z1536,(R u101 Z2311 101),(R u121 Z2973 121)⟩,⟨Z721,Z1760,Z2409,Z3294⟩,⟨(R u92 Z1017 92),(R u37 Z1907 37),Z2646,Z3663⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4016,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u92 Z1325 92),Z2122,Z2849⟩,⟨⟨Z528,Z4104,Z528,Z528⟩,Z1569,Z2345,(R u121 Z3041 121)⟩,⟨Z792,Z1796,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3321⟩,⟨(R u21 Z1081 21),Z1957,Z2677,Z3774⟩⟩⟩,⟨⟨⟨⟨Z35,Z3911,Z35,Z35⟩,(R u21 Z1142 21),Z2011,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4037,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u92 (R u76 Z1437 76) 92),Z2201,Z2907⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4134,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,Z1656,Z2373,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1843 u44 44) u164 164),Z2560,Z3495⟩⟩,⟨⟨⟨Z87,(R (R Z3963 u20 20) u79 79),Z87,Z87⟩,Z1214,Z2046,Z2793⟩,⟨⟨(R u65 Z446 65),Z4058,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1506,Z2261,(R u121 Z2934 121)⟩,⟨⟨Z681,Z4154,Z681,Z681⟩,Z1734,Z2392,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z956,(R u37 Z1885 37),Z2607,Z3610⟩⟩,⟨⟨⟨Z139,Z3984,Z139,Z139⟩,(R u57 Z1251 57),(R u57 Z2067 57),Z2823⟩,⟨⟨Z492,(R Z4076 u32 32),Z492,Z492⟩,Z1542,Z2329,(R u121 Z2978 121)⟩,⟨Z727,Z1765,Z2416,Z3301⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1912 37),Z2650,Z3670⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4020 u20 20),(R u76 Z187 76),(R u76 Z187 76)⟩,Z1358,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2853⟩,⟨⟨Z532,Z4108,Z532,Z532⟩,Z1573,Z2349,Z3105⟩,⟨(R u76 Z815 76),Z1800,Z2472,Z3327⟩,⟨(R u21 Z1085 21),(R u37 Z1961 37),Z2681,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3825,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1108 85),(R u37 Z1974 37),Z2689⟩,⟨⟨Z288,(R Z4025 u20 20),Z288,Z288⟩,(R u92 Z1372 92),Z2165,Z2862⟩,⟨⟨(R u76 Z548 76),Z4117,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1588,Z2359,(R u57 Z3118 57)⟩,⟨(R u76 Z820 76),Z1811,Z2486,Z3412⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3945,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1157 85),Z2023,Z2766⟩,⟨⟨Z402,Z4044,Z402,Z402⟩,(R u21 Z1452 21),Z2219,(R u57 Z2923 57)⟩,⟨⟨(R Z642 u5 5),Z4140,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u101 (R u65 Z1692 65) 101),Z2379,Z3204⟩,⟨Z903,Z1857,Z2579,Z3506⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3969 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1221,Z2052,Z2798⟩,⟨⟨Z466,(R Z4065 u32 32),Z466,Z466⟩,Z1519,(R u76 Z2267 76),(R u121 Z2939 121)⟩,⟨⟨Z698,Z4163,Z698,Z698⟩,Z1752,Z2400,Z3259⟩,⟨Z972,(R u101 Z1894 101),(R (R Z2619 u59 59) u179 179),Z3639⟩⟩,⟨⟨⟨Z174,Z3994,Z174,Z174⟩,Z1288,(R u121 Z2093 121),Z2832⟩,⟨⟨(R u76 Z500 76),Z4086,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1547,Z2336,(R u121 Z3027 121)⟩,⟨Z743,Z1774,(R Z2434 u79 79),Z3310⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),Z2659,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3872,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1128,(R u101 Z1987 101),Z2698⟩,⟨⟨(R Z298 u69 69),(R Z4029 u20 20),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1421 92),Z2169,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4125,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R Z1602 u79 79),Z2366,(R u121 Z3138 121)⟩,⟨(R Z827 u79 79),Z1817,Z2511,Z3447⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3953,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1168 85),Z2030,Z2771⟩,⟨⟨(R u1 Z408 1),(R Z4050 u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1482 85),Z2250,(R u57 Z2927 57)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4144,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1712,Z2385,Z3208⟩,⟨Z922,Z1867,Z2590,Z3522⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3973 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1227,Z2056,Z2804⟩,⟨⟨Z478,(R Z4069 u32 32),Z478,Z478⟩,Z1530,(R Z2299 u173 173),(R u121 Z2943 121)⟩,⟨⟨Z718,Z4167,Z718,Z718⟩,Z1756,Z2404,Z3263⟩,⟨Z983,(R u101 (R Z1904 u69 69) 101),Z2643,Z3649⟩⟩,⟨⟨⟨Z179,Z4004,Z179,Z179⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2106 121),Z2840⟩,⟨⟨Z505,Z4095,Z505,Z505⟩,Z1553,Z2342,(R u121 Z3038 121)⟩,⟨Z777,Z1787,Z2450,Z3317⟩,⟨(R u21 Z1077 21),(R u101 Z1939 101),Z2674,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3902,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z332,(R Z4033 u20 20),Z332,Z332⟩,(R u92 Z1431 92),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2893⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4131,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R u92 Z1643 92),Z2370,Z3158⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1839 u44 44) u164 164),Z2551,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3959,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1182,Z2043,Z2790⟩,⟨⟨(R u65 Z437 65),Z4055,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1493 85),(R u76 Z2256 76),(R u121 Z2931 121)⟩,⟨⟨Z671,Z4150,Z671,Z671⟩,Z1727,Z2389,Z3225⟩,⟨Z930,(R u37 Z1873 37),Z2600,Z3602⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3980 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1242 57),Z2060,Z2813⟩,⟨⟨(R u76 Z486 76),(R Z4073 u32 32),(R u76 Z486 76),(R u76 Z486 76)⟩,Z1539,(R u101 Z2313 101),(R u121 Z2974 121)⟩,⟨Z722,Z1761,Z2411,Z3298⟩,⟨(R u92 Z1026 92),(R u37 Z1908 37),Z2647,Z3665⟩⟩,⟨⟨⟨Z183,(R Z4017 u20 20),Z183,Z183⟩,Z1339,Z2124,Z2850⟩,⟨⟨Z529,Z4105,Z529,Z529⟩,Z1570,Z2346,Z3052⟩,⟨(R (R Z798 u12 12) u32 32),Z1797,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3322⟩,⟨(R u21 Z1082 21),Z1958,Z2678,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3916,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1143 21),Z2016,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z376 u136 136),Z4038,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u92 (R u76 Z1439 76) 92),Z2203,Z2908⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4136,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,(R u37 (R u1 Z1666 1) 37),Z2374,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z883,(R (R Z1844 u44 44) u164 164),(R (R Z2562 u58 58) u178 178),Z3496⟩⟩,⟨⟨⟨Z88,(R Z3964 u79 79),Z88,Z88⟩,Z1215,Z2048,Z2794⟩,⟨⟨(R u65 Z449 65),Z4059,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1507,(R u76 Z2262 76),(R u121 Z2935 121)⟩,⟨⟨Z683,Z4158,Z683,Z683⟩,Z1735,Z2394,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z957 u20 20),(R u37 (R Z1888 u5 5) 37),Z2610,Z3611⟩⟩,⟨⟨⟨Z141,Z3986,Z141,Z141⟩,(R u121 Z1274 121),(R u57 Z2070 57),Z2824⟩,⟨⟨Z495,(R Z4077 u32 32),Z495,Z495⟩,Z1543,Z2330,(R u121 Z2979 121)⟩,⟨Z729,Z1770,Z2420,Z3302⟩,⟨(R u85 Z1060 85),(R u37 Z1913 37),Z2652,Z3689⟩⟩,⟨⟨⟨Z247,(R Z4021 u20 20),Z247,Z247⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2855⟩,⟨⟨(R Z533 u12 12),Z4110,(R Z533 u12 12),(R Z533 u12 12)⟩,(R Z1574 u32 32),Z2353,(R u57 Z3106 57)⟩,⟨(R u76 Z816 76),Z1801,Z2482,Z3328⟩,⟨(R u85 Z1104 85),(R u37 Z1969 37),Z2683,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),(R Z1983 u167 167),Z2692⟩,⟨⟨Z291,(R Z4026 u20 20),Z291,Z291⟩,(R u92 Z1376 92),Z2166,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z554,Z4119,Z554,Z554⟩,Z1592,Z2361,Z3129⟩,⟨(R u76 Z821 76),Z1813,Z2487,Z3415⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3946 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1158 85),Z2025,Z2767⟩,⟨⟨Z403,Z4046,Z403,Z403⟩,(R u21 Z1461 21),Z2220,(R u57 Z2924 57)⟩,⟨⟨(R Z643 u5 5),Z4141,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u101 (R u65 Z1698 65) 101),Z2380,Z3205⟩,⟨(R Z904 u20 20),Z1864,Z2586,Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3970 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1222,Z2053,Z2799⟩,⟨⟨Z469,(R Z4066 u32 32),Z469,Z469⟩,Z1520,Z2276,(R u121 Z2940 121)⟩,⟨⟨Z700,Z4164,Z700,Z700⟩,Z1753,Z2401,Z3260⟩,⟨Z980,(R u101 Z1895 101),Z2626,Z3641⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3996,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1294,(R u121 Z2096 121),Z2837⟩,⟨⟨(R u76 Z501 76),Z4087,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1548,Z2339,(R u121 Z3028 121)⟩,⟨(R Z746 u143 143),Z1775,Z2435,Z3312⟩,⟨(R u85 Z1069 85),(R u101 Z1936 101),Z2661,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3896,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,(R u101 Z1988 101),Z2699⟩,⟨⟨Z300,(R Z4030 u20 20),Z300,Z300⟩,(R u92 (R u76 Z1423 76) 92),Z2170,Z2888⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4126,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R Z1604 u79 79),Z2367,(R u121 Z3143 121)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1818,(R u121 Z2516 121),Z3449⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3954,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1169 85),Z2031,Z2776⟩,⟨⟨(R u1 Z420 1),Z4052,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1484 85),Z2251,(R u57 Z2928 57)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4145,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1723,Z2386,Z3209⟩,⟨Z924,Z1868,Z2591,Z3524⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3974 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1228,Z2057,Z2806⟩,⟨⟨Z479,(R Z4070 u32 32),Z479,Z479⟩,Z1532,(R u101 Z2304 101),(R u121 Z2944 121)⟩,⟨Z719,Z1757,Z2406,Z3292⟩,⟨Z988,Z1905,Z2644,Z3651⟩⟩,⟨⟨⟨Z180,Z4008,Z180,Z180⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2109 121),Z2841⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,Z1565,Z2343,(R u121 Z3039 121)⟩,⟨Z781,Z1788,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3318⟩,⟨(R u21 Z1078 21),(R u101 Z1940 101),Z2675,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3903 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),(R u101 Z2000 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z336,Z4034,Z336,Z336⟩,(R u92 (R u76 Z1432 76) 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2897⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4132,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u92 Z1645 92),Z2371,Z3167⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1840 u44 44) u164 164),Z2553,Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3960,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1192,Z2044,Z2791⟩,⟨⟨(R u65 Z440 65),Z4056,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1496,(R u76 Z2258 76),(R u121 Z2932 121)⟩,⟨⟨Z672,Z4152,Z672,Z672⟩,Z1729,Z2390,Z3226⟩,⟨Z936,(R u37 Z1875 37),Z2601,Z3604⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3981 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1245 57),Z2061,Z2814⟩,⟨⟨(R u76 Z489 76),(R Z4074 u32 32),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1540,(R u101 Z2316 101),(R u121 Z2975 121)⟩,⟨Z723,Z1762,Z2413,Z3299⟩,⟨(R u92 Z1033 92),(R u37 Z1910 37),Z2648,Z3666⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4018 u20 20),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1341,Z2135,Z2851⟩,⟨⟨Z530,Z4106,Z530,Z530⟩,Z1571,Z2347,(R u92 Z3096 92)⟩,⟨(R (R Z800 u12 12) u32 32),Z1798,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3323⟩,⟨(R u21 Z1083 21),(R u37 Z1959 37),Z2679,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3940 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1144 21),Z2017,Z2753⟩,⟨⟨(R Z377 u136 136),Z4041,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u92 (R u76 Z1440 76) 92),Z2214,Z2909⟩,⟨⟨(R u76 Z613 76),Z4137,(R u76 Z613 76),(R u76 Z613 76)⟩,(R u37 (R u1 Z1672 1) 37),Z2375,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z900,Z1845,(R (R Z2563 u58 58) u178 178),Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3965 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1216,Z2049,Z2795⟩,⟨⟨Z455,Z4061,Z455,Z455⟩,Z1510,(R u76 Z2264 76),(R u121 Z2936 121)⟩,⟨⟨Z684,Z4160,Z684,Z684⟩,Z1749,Z2395,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z959 u20 20),(R u101 Z1889 101),(R (R Z2615 u59 59) u179 179),Z3613⟩⟩,⟨⟨⟨Z154,(R Z3987 u32 32),Z154,Z154⟩,(R u121 Z1277 121),(R u57 Z2074 57),Z2826⟩,⟨⟨(R u76 Z496 76),(R Z4078 u32 32),(R u76 Z496 76),(R u76 Z496 76)⟩,Z1544,Z2332,(R u121 Z2980 121)⟩,⟨Z730,Z1771,Z2425,Z3304⟩,⟨(R u85 Z1061 85),(R u37 Z1914 37),Z2653,Z3745⟩⟩,⟨⟨⟨Z284,(R Z4022 u20 20),Z284,Z284⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2856⟩,⟨⟨(R Z534 u12 12),Z4112,(R Z534 u12 12),(R Z534 u12 12)⟩,(R Z1577 u32 32),Z2354,(R u57 Z3111 57)⟩,⟨Z817,Z1808,Z2483,Z3351⟩,⟨(R u85 Z1105 85),(R u37 Z1970 37),Z2685,Z3817⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
