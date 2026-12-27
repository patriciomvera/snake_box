import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2335967 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1744981) (lf 17249050849) (lf 141838207991812)) (node (lf 2214780937) (lf 139103053652125) (lf 3293515) (lf 2214780937)) (node (lf 12819243183) (lf 9076870068535266164902) (lf 1867876) (lf 12819243183)) (node (lf 125908377247941) (lf 2023635) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 4765048839) (lf 119311441748167) (lf 3547567) (lf 4765048839)) (node (lf 6509830173) (lf 15101321431) (lf 3490145) (lf 6509830173)) (node (lf 12483715218) (lf 139104396091621) (lf 138552827412566) (lf 12483715218)) (node (lf 1794255) (lf 17114783975) (lf 1794255) (lf 1794255))) (node (node (lf 44532435656713) (lf 16846135515) (lf 3195179) (lf 44532435656713)) (node (lf 6912532487) (lf 9445746397716005126304) (lf 3449251) (lf 6912532487)) (node (lf 8389107771) (lf 69826438291535) (lf 8389107771) (lf 8389107771)) (node (lf 5436465223) (lf 16980598971) (lf 5436465223) (lf 5436465223))) (node (node (lf 5704425477) (lf 105181121531399715726917660) (lf 3391803) (lf 5704425477)) (node (lf 12483674284) (lf 9003074085041038983332) (lf 1179664) (lf 12483674284)) (node (lf 516143) (lf 141303419363565) (lf 516143) (lf 516143)) (node (lf 132506252353743) (lf 1720444884832075838) (lf 132506252353743) (lf 132506252353743)))) (node (node (node (lf 9798992004) (lf 1531274456545656852) (lf 3162371) (lf 9798992004)) (node (lf 153933775536136) (lf 53332690034775) (lf 3490133) (lf 153933775536136)) (node (lf 16040583343) (lf 15638257893) (lf 2080894) (lf 16040583343)) (node (lf 1630279) (lf 1859795) (lf 1630279) (lf 1630279))) (node (node (lf 11208417415) (lf 9076798002144061571222) (lf 3408153) (lf 11208417415)) (node (lf 6509830161) (lf 17114587355) (lf 3424613) (lf 6509830161)) (node (lf 20669825044) (lf 132507057627309) (lf 131956428636256) (lf 20669825044)) (node (lf 6241787981) (lf 2023641) (lf 6241787981) (lf 6241787981))) (node (node (lf 7674638256168252850312) (lf 53332555817045) (lf 3211569) (lf 7674638256168252850312)) (node (lf 15503515783) (lf 194620404039779) (lf 3391869) (lf 15503515783)) (node (lf 1024061) (lf 132507192058031) (lf 1024061) (lf 1024061)) (node (lf 14027448519) (lf 1711436586065690716) (lf 14027448519) (lf 14027448519))) (node (node (lf 117108525670547) (lf 123709890977949) (lf 3506497) (lf 117108525670547)) (node (lf 7315234853) (lf 57731273252903) (lf 1277980) (lf 7315234853)) (node (lf 17114325179) (lf 8892402629997261095088) (lf 17114325179) (lf 17114325179)) (node (lf 132505178579089) (lf 9445881521099734106302) (lf 132505178579089) (lf 132505178579089)))) (node (node (node (lf 4630585349) (lf 9002984002601856041108) (lf 3260675) (lf 4630585349)) (node (lf 85837127663781805736280084) (lf 69825498701903) (lf 3490135) (lf 85837127663781805736280084)) (node (lf 7583703085) (lf 16175145189) (lf 126458065109076) (lf 7583703085)) (node (lf 1468229558850871302) (lf 2007269) (lf 1468229558850871302) (lf 1468229558850871302))) (node (node (lf 1140924423) (lf 14564384981) (lf 3195163) (lf 1140924423)) (node (lf 123705863938193) (lf 17114587343) (lf 3457383) (lf 123705863938193)) (node (lf 20804059158) (lf 139104127393965) (lf 139653412798566) (lf 20804059158)) (node (lf 14027432133) (lf 2056315) (lf 14027432133) (lf 14027432133))) (node (node (lf 12013707411) (lf 53332555767885) (lf 3506485) (lf 12013707411)) (node (lf 1368201) (lf 59930162520101) (lf 3539325) (lf 1368201)) (node (lf 8389107757) (lf 140203773452495) (lf 8389107757) (lf 8389107757)) (node (lf 16040714439) (lf 141304224768237) (lf 16040714439) (lf 16040714439))) (node (node (lf 188435) (lf 123709890928845) (lf 3162439) (lf 188435)) (node (lf 15906218125) (lf 13208337187768711561254) (lf 125354795368476) (lf 15906218125)) (node (lf 175926021685296) (lf 1007699) (lf 175926021685296) (lf 175926021685296)) (node (lf 6107603027) (lf 9408965512754617893054) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 13221666949) (lf 1540282755446358086) (lf 3350935) (lf 13221666949)) (node (lf 12819112087) (lf 12913288357932669026382) (lf 3318163) (lf 12819112087)) (node (lf 16174686383) (lf 1941613) (lf 123159664394326) (lf 16174686383)) (node (lf 126457663250566) (lf 16443547861) (lf 126457663250566) (lf 126457663250566))) (node (node (lf 95118293082253) (lf 6376104027) (lf 3490077) (lf 95118293082253)) (node (lf 15369347237) (lf 1585320401457250336) (lf 3457393) (lf 15369347237)) (node (lf 11585104751533025091610) (lf 1957999) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 15906480325) (lf 8523833435) (lf 15906480325) (lf 15906480325))) (node (node (lf 5704425491) (lf 53332555702301) (lf 3424567) (lf 5704425491)) (node (lf 163831125229612) (lf 9003074085041039229124) (lf 3441023) (lf 163831125229612)) (node (lf 103916332482716) (lf 1974385) (lf 103916332482716) (lf 103916332482716)) (node (lf 62128917192783) (lf 9445872513899808129212) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 5838659591) (lf 139103322218653) (lf 3293511) (lf 5838659591)) (node (lf 7449485359) (lf 131407143297191) (lf 139648446742556) (lf 7449485359)) (node (lf 1613893) (lf 2056437) (lf 1613893) (lf 1613893)) (node (lf 14698586323) (lf 17249067249) (lf 14698586323) (lf 14698586323))))) (node (node (node (node (lf 1106053) (lf 1531274456545771588) (lf 141304224686305) (lf 1106053)) (node (lf 153933775552532) (lf 8265136760400524181660) (lf 3342667) (lf 153933775552532)) (node (lf 16040468655) (lf 1908841) (lf 1884262) (lf 16040468655)) (node (lf 125908377182341) (lf 2056419) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 10134560903) (lf 122610110881991) (lf 3383707) (lf 10134560903)) (node (lf 270353) (lf 17114603743) (lf 3514795) (lf 270353)) (node (lf 169328817504276) (lf 132507057823949) (lf 139652339056726) (lf 169328817504276)) (node (lf 14631420108) (lf 17114783959) (lf 14631420108) (lf 14631420108))) (node (node (lf 44533509398537) (lf 16846151899) (lf 3244331) (lf 44533509398537)) (node (lf 1324114368627269638) (lf 9445746397715736690848) (lf 3187075) (lf 1324114368627269638)) (node (lf 4094124061) (lf 69826438291503) (lf 4094124061) (lf 4094124061)) (node (lf 6376005711) (lf 17114816731) (lf 6376005711) (lf 6376005711))) (node (node (lf 696341) (lf 105181121517887267174711324) (lf 3375425) (lf 696341)) (node (lf 1417261) (lf 1892455) (lf 116557896908816) (lf 1417261)) (node (lf 1040447) (lf 132507057856721) (lf 1040447) (lf 1040447)) (node (lf 123709085573265) (lf 1720444884831944766) (lf 123709085573265) (lf 123709085573265)))) (node (node (node (lf 1089541) (lf 9003002018649834406084) (lf 3187075) (lf 1089541)) (node (lf 1270064574820999186) (lf 69825498701915) (lf 3539285) (lf 1270064574820999186)) (node (lf 1450033) (lf 16175145191) (lf 117661971955796) (lf 1450033)) (node (lf 56630687948871) (lf 1728691) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 13355901063) (lf 9076770979996205891734) (lf 3424537) (lf 13355901063)) (node (lf 10805813393) (lf 140202699579599) (lf 3359079) (lf 10805813393)) (node (lf 169328817504276) (lf 139104127590605) (lf 138553498501216) (lf 169328817504276)) (node (lf 6241755205) (lf 2007273) (lf 6241755205) (lf 6241755205))) (node (node (lf 7674638256168252833928) (lf 68725987057755) (lf 3375413) (lf 7674638256168252833928)) (node (lf 127005338427527) (lf 15504023779) (lf 3416479) (lf 127005338427527)) (node (lf 8389107757) (lf 140203907735759) (lf 8389107757) (lf 8389107757)) (node (lf 14966989007) (lf 1711436586065690684) (lf 14966989007) (lf 14966989007))) (node (node (lf 117108525670533) (lf 139103053766869) (lf 3522881) (lf 117108525670533)) (node (lf 12685025453) (lf 61029808136231) (lf 116558702215196) (lf 12685025453)) (node (lf 17114325167) (lf 9445818464106941382832) (lf 17114325167) (lf 17114325167)) (node (lf 1080978823360118928) (lf 9445881521099733975230) (lf 1080978823360118928) (lf 1080978823360118928)))) (node (node (node (lf 2483200005) (lf 9003002017000365523092) (lf 3293443) (lf 2483200005)) (node (lf 85837127663781805736230924) (lf 69825364451415) (lf 3539287) (lf 85837127663781805736230924)) (node (lf 7583703057) (lf 16175145189) (lf 131955623329876) (lf 7583703057)) (node (lf 127008023109831) (lf 2007253) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1188959098322862084) (lf 15101272279) (lf 3244315) (lf 1188959098322862084)) (node (lf 1351717) (lf 1843297) (lf 3285391) (lf 1351717)) (node (lf 170428463366166) (lf 1080994217999302828) (lf 139654889193596) (lf 170428463366166)) (node (lf 14832771277) (lf 8523849851) (lf 14832771277) (lf 14832771277))) (node (node (lf 12013723795) (lf 68725987057749) (lf 3522869) (lf 12013723795)) (node (lf 1908913) (lf 13134568226422340206628) (lf 3359103) (lf 1908913)) (node (lf 8389107741) (lf 140203773452463) (lf 8389107741) (lf 8389107741)) (node (lf 13893165199) (lf 9445872513900345131228) (lf 13893165199) (lf 13893165199))) (node (node (lf 188423) (lf 139103322218709) (lf 3211591) (lf 188423)) (node (lf 1433647) (lf 131407277777095) (lf 126454307012636) (lf 1433647)) (node (lf 175926021685280) (lf 811091) (lf 175926021685280) (lf 175926021685280)) (node (lf 5704933395) (lf 17249067261) (lf 5704933395) (lf 5704933395)))) (node (node (node (lf 13221798021) (lf 1540282755446358038) (lf 3416479) (lf 13221798021)) (node (lf 1318945) (lf 123710025195735) (lf 3375457) (lf 1318945)) (node (lf 11879686289) (lf 68727060930661) (lf 125358687682646) (lf 11879686289)) (node (lf 181425459019852) (lf 2089207) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 112710479126669) (lf 6376087635) (lf 3178789) (lf 112710479126669)) (node (lf 15369281669) (lf 1585320401323032608) (lf 3482023) (lf 15369281669)) (node (lf 12819341499) (lf 69826572574823) (lf 12819341499) (lf 12819341499)) (node (lf 15906611405) (lf 8523833403) (lf 15906611405) (lf 15906611405))) (node (node (lf 5704425491) (lf 68725987057693) (lf 3473719) (lf 5704425491)) (node (lf 1433773) (lf 9003074085041039229092) (lf 3473791) (lf 1433773)) (node (lf 1564735) (lf 62129856946225) (lf 1564735) (lf 1564735)) (node (lf 62128917192781) (lf 9445872510601273245884) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 14429642899) (lf 139103053717709) (lf 3195211) (lf 14429642899)) (node (lf 4228243495) (lf 9076870068535266394310) (lf 1736788) (lf 4228243495)) (node (lf 55531042086981) (lf 2007267) (lf 55531042086981) (lf 55531042086981)) (node (lf 14295916691) (lf 17249067233) (lf 14295916691) (lf 14295916691))))) (node (node (node (node (lf 1204357) (lf 1531274456545771540) (lf 17248952545) (lf 1204357)) (node (lf 153933104447496) (lf 9298167940976811278492) (lf 3178833) (lf 153933104447496)) (node (lf 12819226791) (lf 62129454243941) (lf 1966192) (lf 12819226791)) (node (lf 116561924366468) (lf 2056403) (lf 116561924366468) (lf 116561924366468))) (node (node (lf 13355786375) (lf 9076798002144061571270) (lf 3178761) (lf 13355786375)) (node (lf 6509830161) (lf 140202699612375) (lf 3539297) (lf 6509830161)) (node (lf 20670021668) (lf 139104396091597) (lf 125359358771296) (lf 20670021668)) (node (lf 1679437) (lf 16577781975) (lf 1679437) (lf 1679437))) (node (node (lf 7674638247921714299016) (lf 9224371956933029675162) (lf 3309867) (lf 7674638247921714299016)) (node (lf 11745419399) (lf 9445746396616225063072) (lf 3219847) (lf 11745419399)) (node (lf 499757) (lf 140203907735783) (lf 499757) (lf 499757)) (node (lf 7449747535) (lf 17114816699) (lf 7449747535) (lf 7449747535))) (node (node (lf 5704491029) (lf 123709890978005) (lf 3408193) (lf 5704491029)) (node (lf 3288703013) (lf 61029942616135) (lf 117657408552976) (lf 3288703013)) (node (lf 8523341871) (lf 9445818464107210014928) (lf 8523341871) (lf 8523341871)) (node (lf 132505178595473) (lf 1720444884026638398) (lf 132505178595473) (lf 132505178595473)))) (node (node (node (lf 872488965) (lf 8117540287063797563540) (lf 3227907) (lf 872488965)) (node (lf 1270064576834265106) (lf 53332690001999) (lf 3359063) (lf 1270064576834265106)) (node (lf 3288719377) (lf 16175145191) (lf 123159530176596) (lf 3288719377)) (node (lf 56630687883271) (lf 9224480056518695862450) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 13356032135) (lf 9076798002144061472918) (lf 3490073) (lf 13356032135)) (node (lf 15100813469) (lf 14967038159) (lf 3408231) (lf 15100813469)) (node (lf 20804255782) (lf 139104127590573) (lf 139653010145376) (lf 20804255782)) (node (lf 7315497029) (lf 2105561) (lf 7315497029) (lf 7315497029))) (node (node (lf 1543675923) (lf 53332555816989) (lf 3391797) (lf 1543675923)) (node (lf 1368229) (lf 15436906723) (lf 3441021) (lf 1368229)) (node (lf 8389107741) (lf 140203907735727) (lf 8389107741) (lf 8389107741)) (node (lf 16040730831) (lf 1711436586065559612) (lf 16040730831) (lf 16040730831))) (node (node (lf 85771907383428) (lf 121510733455517) (lf 3547567) (lf 85771907383428)) (node (lf 15906250925) (lf 13208364209916567371846) (lf 117658213859356) (lf 15906250925)) (node (lf 4228358193) (lf 9445818463007429755056) (lf 4228358193) (lf 4228358193)) (node (lf 1728595) (lf 9445881521099197104318) (lf 1728595) (lf 1728595)))) (node (node (node (lf 4630814725) (lf 9003002018649834291348) (lf 3318163) (lf 4630814725)) (node (lf 88521223348365) (lf 69825364418639) (lf 3277149) (lf 88521223348365)) (node (lf 11216124826914795126800) (lf 1908965) (lf 138552693194836) (lf 11216124826914795126800)) (node (lf 127008023044231) (lf 16980549861) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 9731907719) (lf 15101272277) (lf 3277083) (lf 9731907719)) (node (lf 6778298373) (lf 53332690051153) (lf 3375473) (lf 6778298373)) (node (lf 4228341787) (lf 1135039063399170220) (lf 4228341787) (lf 4228341787)) (node (lf 15906513101) (lf 8389615707) (lf 15906513101) (lf 15906513101))) (node (node (lf 1220629) (lf 53332555767837) (lf 3359031) (lf 1220629)) (node (lf 1044931881714614408) (lf 130307766132933) (lf 3383707) (lf 1044931881714614408)) (node (lf 139100906021021) (lf 1080995317645164718) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040845519) (lf 9445872513900345131196) (lf 16040845519) (lf 16040845519))) (node (node (lf 5838659591) (lf 123709890928797) (lf 3227975) (lf 5838659591)) (node (lf 3288719399) (lf 128108608413863) (lf 131951865233436) (lf 3288719399)) (node (lf 175926021586976) (lf 203417839222866) (lf 175926021586976) (lf 175926021586976)) (node (lf 6107619411) (lf 141304359002353) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 1543577607) (lf 1540278906820018198) (lf 3449251) (lf 1543577607)) (node (lf 270365) (lf 123710025162959) (lf 3408225) (lf 270365)) (node (lf 16174686381) (lf 68727060930637) (lf 126458199326806) (lf 16174686381)) (node (lf 1695949) (lf 2023655) (lf 1695949) (lf 1695949))) (node (node (lf 11745239183) (lf 8255135771) (lf 3211559) (lf 11745239183)) (node (lf 1368103) (lf 9445746397716005191888) (lf 3391859) (lf 1368103)) (node (lf 1548349) (lf 69826572574799) (lf 1548349) (lf 1548349)) (node (lf 15906480269) (lf 17114833147) (lf 15906480269) (lf 15906480269))) (node (node (lf 237589) (lf 68725718556749) (lf 3506487) (lf 237589)) (node (lf 1532077) (lf 8707908163813707907236) (lf 3506559) (lf 1532077)) (node (lf 516155) (lf 13577312605488510992464) (lf 516155) (lf 516155)) (node (lf 62128917192721) (lf 2089087) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 14429642887) (lf 121510330736797) (lf 3244363) (lf 14429642887)) (node (lf 7449468967) (lf 9076870068535266394278) (lf 1753174) (lf 7449468967)) (node (lf 55531042021381) (lf 2007251) (lf 55531042021381) (lf 55531042021381)) (node (lf 14698602707) (lf 141304358904033) (lf 14698602707) (lf 14698602707))))) (node (node (node (node (lf 1204359) (lf 1531270608053633044) (lf 1157564759124345056) (lf 1204359)) (node (lf 153933775552520) (lf 1826911) (lf 3391829) (lf 153933775552520)) (node (lf 16040452263) (lf 15638257893) (lf 2064508) (lf 16040452263)) (node (lf 125358017388676) (lf 2056371) (lf 125358017388676) (lf 125358017388676))) (node (node (lf 13355835527) (lf 8191327264458147414166) (lf 3375385) (lf 13355835527)) (node (lf 794657) (lf 14967070935) (lf 3309923) (lf 794657)) (node (lf 20670021652) (lf 139104396091565) (lf 126458870415456) (lf 20670021652)) (node (lf 5436448837) (lf 2105591) (lf 5436448837) (lf 5436448837))) (node (node (lf 7674638256168252850316) (lf 1810525) (lf 3326251) (lf 7674638256168252850316)) (node (lf 15503581351) (lf 6913040483) (lf 3375485) (lf 15503581351)) (node (lf 499741) (lf 132507192058063) (lf 499741) (lf 499741)) (node (lf 6375989319) (lf 2072701) (lf 6375989319) (lf 6375989319))) (node (node (lf 5704425477) (lf 139103322218715) (lf 3440961) (lf 5704425477)) (node (lf 4094009381) (lf 61029942616103) (lf 123154966773776) (lf 4094009381)) (node (lf 8523341883) (lf 9445818464107210014896) (lf 8523341883) (lf 8523341883)) (node (lf 123709085556881) (lf 9445881521099734106334) (lf 123709085556881) (lf 123709085556881)))) (node (node (node (lf 2483101701) (lf 9003002018649834406036) (lf 3252619) (lf 2483101701)) (node (lf 14698127515) (lf 69825498701911) (lf 3408215) (lf 14698127515)) (node (lf 7583703087) (lf 1908967) (lf 125358553464916) (lf 7583703087)) (node (lf 1468220762757849094) (lf 2072821) (lf 1468220762757849094) (lf 1468220762757849094))) (node (node (lf 1122313) (lf 9076798001593970114710) (lf 3522841) (lf 1122313)) (node (lf 15100813457) (lf 17114587351) (lf 3424615) (lf 15100813457)) (node (lf 20804255766) (lf 130307497500845) (lf 138553901154406) (lf 20804255766)) (node (lf 7315628109) (lf 1153056760913527000) (lf 7315628109) (lf 7315628109))) (node (node (lf 10134659219) (lf 68725718605909) (lf 3424565) (lf 10134659219)) (node (lf 1450151) (lf 1876069) (lf 3473789) (lf 1450151)) (node (lf 4094009373) (lf 132507191861423) (lf 4094009373) (lf 4094009373)) (node (lf 14966972615) (lf 1711436585126035516) (lf 14966972615) (lf 14966972615))) (node (node (lf 1237015) (lf 139103053766813) (lf 3260741) (lf 1237015)) (node (lf 15906349229) (lf 13208364209916567371814) (lf 123155772080156) (lf 15906349229)) (node (lf 4228358177) (lf 1007715) (lf 4228358177) (lf 4228358177)) (node (lf 5839167571) (lf 9445881518900173848766) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 13221568645) (lf 1761367) (lf 3326211) (lf 13221568645)) (node (lf 103914654638229) (lf 12913153249393756520526) (lf 3211615) (lf 103914654638229)) (node (lf 11879702673) (lf 1974505) (lf 139652204838996) (lf 11879702673)) (node (lf 117661570228358) (lf 16980549845) (lf 117661570228358) (lf 117661570228358))) (node (node (lf 9731907717) (lf 123159866687700) (lf 3440925) (lf 9731907717)) (node (lf 1315106069726666756) (lf 1585320401457348640) (lf 3408241) (lf 1315106069726666756)) (node (lf 8254873627) (lf 1135037413527748780) (lf 8254873627) (lf 8254873627)) (node (lf 14832738501) (lf 8389615675) (lf 14832738501) (lf 14832738501))) (node (node (lf 172051) (lf 68725987057741) (lf 3408183) (lf 172051)) (node (lf 483375) (lf 130307497435301) (lf 3408255) (lf 483375)) (node (lf 139100905906333) (lf 1144046262788145326) (lf 139100905906333) (lf 139100905906333)) (node (lf 1712209) (lf 9445872513900345000124) (lf 1712209) (lf 1712209))) (node (node (lf 712727) (lf 123709890863261) (lf 3260743) (lf 712727)) (node (lf 4228259887) (lf 127008828350631) (lf 138548935098396) (lf 4228259887)) (node (lf 175925887369248) (lf 2023669) (lf 175925887369248) (lf 175925887369248)) (node (lf 14430150867) (lf 141304359002337) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 2617319431) (lf 1540282755446259734) (lf 3514795) (lf 2617319431)) (node (lf 6509830173) (lf 140202833862871) (lf 3440993) (lf 6509830173)) (node (lf 16174686353) (lf 68727060930605) (lf 131955757547606) (lf 16174686353)) (node (lf 1794253) (lf 2023639) (lf 1794253) (lf 1794253))) (node (node (lf 13892722831) (lf 14967087323) (lf 3309863) (lf 13892722831)) (node (lf 6912598055) (lf 9445746397716005191840) (lf 3252619) (lf 6912598055)) (node (lf 499771) (lf 69826572574767) (lf 499771) (lf 499771)) (node (lf 1695823) (lf 16980599003) (lf 1695823) (lf 1695823))) (node (node (lf 172037) (lf 68725718556701) (lf 3522871) (lf 172037)) (node (lf 1532079) (lf 9003056068993060733092) (lf 3539327) (lf 1532079)) (node (lf 8523341883) (lf 13577312605488510992432) (lf 8523341883) (lf 8523341883)) (node (lf 12396644407632502292496) (lf 1720444884832075870) (lf 12396644407632502292496) (lf 12396644407632502292496))) (node (node (lf 2214780949) (lf 139103053717661) (lf 3260747) (lf 2214780949)) (node (lf 11879702695) (lf 9076843046387410583718) (lf 1835104) (lf 11879702695)) (node (lf 1459221259950268420) (lf 2056439) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 14430134419) (lf 17249050865) (lf 14430134419) (lf 14430134419))))))
set_option maxRecDepth 65536 in
private def p2335967 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127e21584c1093d 0xf8a29ac1ef0435 0x123410f453786e2 0x21c29cc4270846) (w 0xf6c1bc83d88a77 0xf6e031812687b3 0x14f61d182ab0449 0x115229fc4d50919)) (q (w 0x150e213854189aa 0x18c2a2c083025e 0x152626584c88a8f 0xdec170454b893a) (w 0x10ec05b42dd85ba 0x2de00084090816 0xf82170c0770105 0xe141f3443b8676))) (q (q (w 0x640c3454d8702 0xf4c105820f0642 0x153e0fc8397077e 0x4ba2a8c53f084d) (w 0x154e248841f08ba 0x642aac0690011 0x8322abc20b041e 0x83a106c21506fa)) (q (w 0x8561cb83d3070a 0xe5c2acc3bd07a5 0x8a41d281988ab7 0x1354269455d844e) (w 0x8b22b0c4c70abf 0x12da113c2270702 0x8b61ae83c90a92 0x51c25bc05d024d)))) (q (q (q (w 0xe3c1f985588ac7 0x15961bf83d28ab3 0x10da2b3c2c705d9 0x48c049844f0982) (w 0x10de26584648247 0xf5a2b4c4c508f5 0x135424d456b877a 0xae42b7c4d30adb)) (q (w 0x15ce1c783ae8ae3 0x3822bac393075d 0xfcc1d7457782d6 0x15ee260844e8af3) (w 0x11a420f84a10571 0x15fe2a0844a8afb 0x12322c0c4cb090d 0x127415d448d8ada))) (q (q (w 0x12822b6c4870836 0x160e23484a18946 0x2322c2c4370899 0x4a209bc23d026e) (w 0x8f6244841f08a2 0xf522c3c2a10451 0x15f40bb4589877a 0x162e0b183e28afb)) (q (w 0xfdc2b5458d8766 0x10c626284308b1f 0x134c211846302e9 0x164e2a084628b23) (w 0x141c2cac3f30a11 0x166626a84b48b2f 0x164c0ba459b8956 0x10e620f84388b3b))))) (q (q (q (q (w 0x66c22284990901 0x1064223459f81b2 0x14dc10c444781b2 0x16861e080e08433) (w 0x83a2d1c33b07c9 0x68a2d2c27f072e 0x11322d3c26d04fa 0xc941ec45a98996)) (q (w 0x128c22845ab8502 0x81a2d7c4890b5b 0x16441f2423d847a 0x15b62b682088b23) (w 0x12aa2d8c4a30911 0xee41f144ab89aa 0x16d613781a28b67 0x1054222c44501b1))) (q (q (w 0x1664269441581c6 0x166629b821a89a7 0x13f2049c25b0125 0x164c0b945b78326) (w 0x49c2bd84cc8b27 0x54c2dcc3cd0af7 0x155a2ddc05d04b6 0xabc28445bd8b4e)) (q (w 0x17062c281268b7f 0x143a2e1c2db0a35 0x150426345c585b6 0xecc0b183cd025a) (w 0x17260b1812c8b8f 0x58c2e5c5930259 0x10de21b84c88b9b 0x108426845cf82e6)))) (q (q (q (w 0x65c0fb85bc8ba3 0x124410c45d3805a 0x117420e841f09b2 0x58c147812d08b2) (w 0x117c2e883ca8433 0x17561de83e68ba3 0x116626c84c108b1 0x10322ebc3e3025a)) (q (w 0x66c000847d097e 0x23c13782448bb3 0x17760b181748bb7 0x3822efc32b05b5) (w 0x16d20aac15502ae 0x106420b41578502 0x106624e82b6882f 0x1174248c4a30921))) (q (q (w 0x178e1df838c8bc3 0xf040d1833101c1 0x5541ec83d7077e 0x8dc1d7433182ae) (w 0x179e1d983cc8bcb 0x65a2a5c54b0575 0xe441d745e9839e 0xb415785e88bd7)) (q (w 0x173e2e783cc8bd3 0x17b612980a70292 0x17be093858502e5 0xd9c0e483290345) (w 0x56c2f6432986d6 0x17a41f383ef0762 0xd922f4c2f9073a 0xf9a2f6c36b01da)))))) (q (q (q (q (q (w 0xde41d745f18446 0x17ce1f783e90446 0x17d61c98231075d 0xf2c18c831b0b89) (w 0x106c1bc83b10992 0x5cc157846507ce 0x3342fa8149014e 0x170a2e2c5f302b6)) (q (w 0x13241e583190636 0x5240b984650836 0xec40ad80cd014e 0x65c0e783e707de) (w 0xb42e2850b0726 0x170e0a485ca8993 0x73c1f7815b014e 0x85c01680bd032e))) (q (q (w 0x122264c4c90b8b 0xbdc26445cb8156 0x13261ce82f505f2 0xcde1b285ed066d) (w 0x17121b2c32901c1 0x142a2e2c2f9073a 0xde41c983e7055e 0xf1406783648bef)) (q (w 0x41428983e70786 0xd962f985f50446 0x3fc2fcc3c501c1 0x73c1b585ed07ce) (w 0xd9428f81970392 0x13242e285f7075e 0xbd4016839d0bd2 0x10dc1e540ff85f2)))) (q (q (q (w 0x29c0a485cc86cb 0x148c264c0bd086f 0x17a62f081308b8b 0xf2a2f6c077043e) (w 0x86428445f7863e 0x2f40c485c50bf7 0x10be210842e8b8b 0x17142fa84c90a2d)) (q (w 0x3fe07f82f5073a 0x12241e683710409 0x114420e841f099a 0x10760a483db089e) (w 0x36220fc06304a6 0x1034000444f8886 0xb62244c40f081b 0xc6c28244c98722))) (q (q (w 0x107c07f45c58a02 0x1076031841c81ff 0xf221b4c31906d1 0x108422f41ad835a) (w 0x17f6031812888bf 0x1402210c42108a5 0x11f40cd445382fa 0x12e625d84b888fb)) (q (w 0xe3c1de85f1075d 0x17fe28485070be3 0xf0c154808f0489 0xbd41ce85fe811f) (w 0xb6a122c59705f2 0x3340d180e1065e 0x4141f383c3078a 0xe441d785f30446))))) (q (q (q (q (w 0x11342658428820b 0x17f42bf85c88447 0xeb4114432f817a 0xae4123828707ae) (w 0xe2c1c3838f0576 0xe2e1ff8504870f 0xe2c1b5833109e9 0x75e1c7838703ae)) (q (w 0xcc4070832909e9 0x8841c683bf0782 0x75c1c5838f075e 0x118c24d81750216) (w 0x51c22a806f0846 0x17342e48547027a 0x31c05e80a702c6 0xbdc0c9841f048a))) (q (q (w 0x75e1ce82f505f2 0x8860b1859d0b91 0x1bc05381630a8d 0x109401943878aba) (w 0xce00084090816 0x44c21184270112 0x884038807308aa 0x58c0318547025a)) (q (w 0x2c05380bd0717 0xe1c0ff802d0012 0xe2a1c3c193005a 0xe2e28080a7016a) (w 0xf1621184550b91 0xcbe05e838b065d 0xcbc2ef82a70345 0x64c17b83ad070e)))) (q (q (q (w 0x75c17a80cd071e 0x17320ebc41f048a 0xcc4274832f828e 0x31c0eb80a7017a) (w 0xe3c20f82450326 0x916233817483af 0x2221c3c32d05b5 0xe2e031812d0a86)) (q (w 0x141a204c5810851 0x8120ebc41f03ae 0x112a205c41b090e 0x154410e44258a7e) (w 0x29c0f7807705c2 0x1484243c0630312 0x17a410e455183ae 0x1024041455d80ee))) (q (q (w 0x107c2a84409840a 0x106c14384188aa3 0x103c007840c8833 0x36422584430bfa) (w 0x4fc0a2810f0846 0x88422a807100e6 0x17241c585470b9a 0x1304215438b82c6)) (q (w 0x20c207c467081b 0x148c1c5851e8857 0xffc1f980bd090e 0xe2e0eb8551014e) (w 0x1792221c3bd07d1 0x75c2a8838f0716 0xbd4159839d0402 0xdac0e4819683af))))))) (q (q (q (q (q (q (w 0x73c2ea85fa8717 0x2f410b8189032e 0x121e1ce82f9005a 0x15462e6814709d5) (w 0x64c2f883310a2e 0x2f41598237014e 0x75c1d780c705f2 0x165e1c782f5073a)) (q (w 0x51c27285cb09d9 0x148c11085cd0226 0x74c0e481cf0baa 0x165c1188197014e) (w 0x121c17c802d017a 0xe7406880cf075e 0x147a272c38f05ea 0x29c2a8438b8716))) (q (q (w 0x17d42f885170662 0x33c272838b0326 0x75c17c802d017a 0x31c1c782f5073a) (w 0x75c27d4331890e 0x154123820e83af 0x9ec13581a28717 0x13a4053832e890f)) (q (w 0x7dc27e432f817a 0xb4197827f0aae 0x2f40c48219071e 0x86427e432f83ae) (w 0x2f419782310312 0xcbe198859503ae 0x4c20c1c18305bd 0x103c043433188aa)))) (q (q (q (w 0x1dc198440f82ee 0xecc0b185ce89cb 0x155e02f80888aa3 0xadc03782870451) (w 0x51c2de84f68b2f 0x2f405384370b9a 0x7dc1188393005a 0x10de0eb832f0326)) (q (w 0x16dc27bc02d032d 0x62405e84370432 0xe601c80468433 0x10de20d844d024d) (w 0x106c0ad846502e5 0x49c1d8844d07e2 0x1740a480a70b76 0x167420c844c8b3b))) (q (q (w 0x1740a480a7024e 0x8c42e9441984b6 0x16da27bc39309ee 0xf34263842309ca) (w 0x120420a85f889cb 0x95c125819b018e 0x5741f883b109ca 0xe742e1815b02c2)) (q (w 0x52405382f9017a 0xda21f8c1cf037e 0x131c0bb83cb0216 0xdc4198842308c6) (w 0x148c203855d00ee 0x13dc0e4819307e2 0xbd405e82b30312 0x8640eb832f05f2))))) (q (q (q (q (w 0x42e2748149014e 0x8c40fb85970261 0x106c2918455093a 0x112c226855d0846) (w 0x10642dd812706e2 0x524085805d04b6 0xbe405e839d0312 0x42e053821903ae)) (q (w 0x75e21685ad024d 0x42c28342198106 0x123415c410b865e 0x3fc2834369843e) (w 0x65a07fc32f0216 0x160c15d410b8bea 0xdae1ff836a865f 0xf221f8c38f0a0d))) (q (q (w 0x15a424b43c98636 0x178410e44158336 0xf7c269835e8833 0xc6c16d85248837) (w 0x135426383cb0632 0x146403b81490662 0x91c20e84e28663 0x26c05182c10092)) (q (w 0x74c1f7815b0b86 0x8d40cb81cf0392 0x144a0cbc3af0662 0x147c11a855d03de) (w 0x7bc28a42c18a52 0x14ac29082350aba 0xebc19482c1032e 0xec41e183bd0bf2)))) (q (q (q (w 0xb40c480bd06f2 0x65e2bf8126805b 0x33401682a307cd 0x3fc06780c701a2) (w 0xbe41ce82f505ee 0xb042f685188583 0x2f401683e7050e 0x34406380cf0312)) (q (w 0xbdc17c80ff019a 0xf2a016c39d05ea 0xc6c03181490af6 0x14a4286852b0a4a) (w 0x4141d783290466 0xde41d883c30bf2 0x17c42fa82af07ce 0x33c063802d0326))) (q (q (w 0xbe417b82f5073a 0xb6a016c50901fe 0xfec27f40cf8372 0xb607f802d0a12) (w 0xf7a068c193046d 0x97c10241058676 0xb0626084d8846f 0xe7418382cb05fd)) (q (w 0xa7614e822485eb 0xd5a17bc2a307d5 0xdcc17842f983a2 0xca61b782ec85e3) (w 0x12ba198c4c10951 0x12ec25842c18582 0xa6c13482be86df 0xdce18d83ca8537)))))) (q (q (q (q (q (w 0xf52178c2f10439 0x105c00043d58642 0x108e14f8226882f 0x83a226c46d08d5) (w 0x19411b445584e6 0xfac1a685f8846f 0x56c1f5446b87de 0xfaa236c3b1025e)) (q (w 0x12362fc80e102d2 0xfb61f6837f07dd 0xe1a1f7c39f0be9 0xe640c14387872a) (w 0x104e20980008307 0x362000c4110001 0x118409c40d98882 0x104623d819a8273))) (q (q (w 0x66a220c47f0335 0x120c0cd44618902 0xb2625382c88337 0x4e21bac4bd06e9) (w 0x132c1ba41398996 0x10b6251842c86eb 0x362238c4c308e1 0x131420840d9898a)) (q (w 0x11d625f84748823 0x11da237c4b308dd 0x12cc00044778966 0x110625984408003) (w 0x104a23cc49908f1 0x126423044138932 0x11ee0cf854e88c3 0x11fe26f845f025d)))) (q (q (q (w 0x120619980ef07ad 0x83c10681b9070a 0x120e1398215072e 0x6e4240c48107a5) (w 0x154c29a44998416 0x7cc0f885d88947 0xf5c07685a0894f 0xef41f544a987b2)) (q (w 0x12260388488895f 0x66a258c28b0b65 0x176a259c1d903b6 0x12ee1df82a703fa) (w 0xa2c258856f056d 0x1c409744b18492 0x92414582b6897b 0xe8c15784ae897f))) (q (q (w 0x130e1d184ae8983 0x16042af85370409 0x131615b849d0936 0xf5a265c2a50345) (w 0xcec17644d58376 0x76c15d44d9858e 0x1226039848889c7 0x143c272c3b306e5)) (q (w 0x15410744f78a2a 0x1ec03e80088a47 0x3dc07a812c8a4b 0x14ae1fa85d48a53) (w 0x814104817b094d 0x14ce15785328a6f 0x153e0c48287044d 0xa1610881b70509))))) (q (q (q (q (w 0x15aa2aec3270b11 0x1504097456987ea 0xbec08380e08adf 0xc9c1c183c105fe) (w 0x61a2bdc3d907ae 0x15fe1078211036e 0xc020e1c1c3056d 0x5ac23543018692)) (q (w 0xd961b281728b07 0x165e148828b08c1 0xa2e148828b08f9 0x83a2cec389045d) (w 0xfba2d0c1f70462 0x137c1f245ad87f2 0x16261f985888b67 0x16de117838905fd))) (q (q (w 0x15ba2dec56f08c5 0x1034122456f82c6 0x170e0848354848b 0x1622261c4c30baa) (w 0x7fc00444d589aa 0x172e1a583368b13 0x9ee192827b0ab5 0x156e1a6816b07d1)) (q (w 0x17361cd83f9075d 0x173e08e811901c1 0x63a2e9c1b9030d 0x70c15d45db8042) (w 0x58405f812c8387 0x122406081308bbf 0x1786222844f0826 0x7160e281c105d9)))) (q (q (q (w 0xd601a80370011 0x82201bc2a50449 0xbf20bec17d00c2 0xe6c1ee82fb005a) (w 0x17960a483ca805b 0xbce17981d10331 0x99613882650345 0x9c619d83b30835)) (q (w 0xf4a106c2730419 0x13741f0441b8642 0x14fc10d44dd8922 0xdc410d45e98936) (w 0x17a62f482b68be3 0x6622f9c53f0a69 0xf3a2fac229039e 0x3fc17e454b8a96))) (q (q (w 0xb2c26445f985f6 0x7dc11545fb860e 0xc1c16585f88bff 0x134c1ae4601873a) (w 0x12ba269c33b020a 0x17cc21346038736 0x181613983d88be7 0xb4e163830505a5)) (q (w 0xa242f4c1f50bd1 0x8ec10246078496 0x1dc10e423b8472 0xe44165838c8c13) (w 0x82c00c820e8c17 0x20a306c3930033 0x29c041460f80ba 0x154e0b185528c23)))))))) (q (q (q (q (q (q (q (w 0xf9a2d7c5af024d 0x49a309c3a1068a 0xe94115461580ca 0xd2c15883ec8c2f) (w 0x156e1de855a8c33 0xe6c1de816b05ed 0x73c115461b8802 0x8c4114461d8452)) (q (w 0x8cc2c3461f873e 0x180e1f986028b0f 0x1152310c39d075d 0x84222ac38f046a) (w 0x83a311c20f036e 0xaac30f4285850a 0x189e2de81728c4b 0xc2c1d746298292))) (q (q (w 0xc1c310462b873a 0x89401582288c5b 0xe7c0fb82310057 0x18c60a483da8c5f) (w 0xbec06581d506ad 0x10141d740cb85fe 0x32c319c39f0466 0x108c115822706fa)) (q (w 0x65417f80290466 0x2b415f4029873e 0xe0416a83ae815b 0xfaa065c215041a) (w 0x106a106c3e70b86 0xe140154215872a 0xe541ea441b86fe 0x82c1c283d287ab)))) (q (q (q (w 0x108e1cb81b1036a 0x4ba0a5c14b0bed 0x17de03b85c382c6 0x16ca31ac1fd0055) (w 0x15c41f245b388be 0x7a401d804a8ae3 0x12e1fa855a8077 0xd3c1b3455b8746)) (q (w 0x28605081728c6f 0x8a231cc1990449 0x82a31dc1fd054e 0x5ca31ec273072e) (w 0x18c170463f8292 0x6740f085ca8c83 0x6542c443fd87fa 0x16261d282270452))) (q (q (w 0xd9a081c10306ad 0xf640aa83490232 0x6bc11c819a8b97 0x15d611a8574835f) (w 0x16e02d8067082d 0xf4c077813b01c1 0x117c245406787ae 0xe8c0fe803681df)) (q (w 0x190e0e08190806f 0x11602480950089 0xf8204ac45f0b91 0xc02322c16308b2) (w 0xd140164301818e 0x6f40788332805b 0x6f612884e281e3 0xb20e5c1cb0589))))) (q (q (q (q (w 0x6c0c2402d8616 0xcce1c985a08037 0x17e2271c1f70c3d 0x7dc31245a1873a) (w 0x108e0d984228bf3 0x182a2c3c39f0b0d 0xc34180460b873a 0x9ae135847a8603)) (q (w 0x135223dc30509b1 0xe8c26144d5877a 0x136618685ca8987 0x66a26ac3f309a9) (w 0x4a22e5c24904a2 0xfdc2ea461f816a 0x191e0dc83d88c4b 0x17622f9c5f30105))) (q (q (w 0x125c14c45d98316 0x7f411742998822 0x6b4101422f8746 0x6b62a4858104ba) (w 0x80e15882a90345 0x17520e5c1cb057d 0x16f40b8449787e6 0x1ec2c445bd82c6)) (q (w 0x68a324c0050542 0x84a0f1c1e703c6 0xada0f3c37b0712 0x15ca0d4c2b90352) (w 0x30a109c39f07fe 0x17ba1c4c413087e 0x187c019457380c6 0x192c00780b68c97)))) (q (q (q (w 0x125a325c0630bfa 0xe7429844978736 0x1dc2f9464d8736 0x193e11f81a28be7) (w 0x13aa0dbc1b70c8d 0x2da323c06300ba 0x2de09281270026 0xe94064819505fd)) (q (w 0x18560a386148193 0x642328c077025d 0x10ea329c47d08ea 0x7dc31c46558766) (w 0x167a31cc39f0c5e 0xe841f4431f863e 0xa3c2a9821e8caf 0x4fc0a284468cb3))) (q (q (w 0x5c62c281708cb7 0x1e60c6807905e1 0x1942178c0a702e9 0x11fc1f245858b26) (w 0xa3c03b81630b27 0x4bc02680b68cbb 0x52c1b980c1024e 0x117c1d981490b92)) (q (w 0x135c2a484df0842 0x175a026c1630caa 0x1974147865905d6 0x10ea05bc07702c6) (w 0x136c1b9835f02da 0x12ac1b78549096a 0xecc19d831b095a 0x1dc23f858c8297)))))) (q (q (q (q (q (w 0x9c0cc416d82c6 0xbae02b85e0804f 0xf7a23fc13d024d 0x12ca1a0c2910682) (w 0x92c25943df888e 0x412125c2b70572 0x29c31f44ad8766 0x1dc00f8130896b)) (q (w 0x30c06c843c89af 0x5940af8444887b 0x596194843a82bf 0x8a20d6c1ef0359) (w 0x30403c432986fa 0x10ee210861480f3 0x1106220849504c1 0x9a613482770345))) (q (q (w 0x66a13bc16307c1 0xa4c14a83b3035a 0x1254237817e89b7 0x11f20bfc1ab04c2) (w 0xb62130c25d049e 0xd4c312446f8706 0x58422245d78742 0x19660a483ce8c7f)) (q (w 0x197609f81450889 0x8e4129825d0531 0xc601880868473 0x30a32fc1d107cd) (w 0x13c00440c381f6 0x3a607481248cc3 0xc4c190839508dd 0xbe417e446f842a)))) (q (q (q (w 0x6ae0d5844085f3 0x167a2b5c3f30ad5 0x2e41c3466381c6 0x19961a482fc870f) (w 0x14d2220c17b0881 0x852333c28f0aa6 0xcb407046698806 0xf8419c82fc865b)) (q (w 0x19b622b812e8cd7 0x21a017c02f0109 0x62c1b4466f89ae 0xc7a338c28d03b2) (w 0x135c042431f863a 0x135e00f8388810b 0x19ce1cd83fb075d 0x2b217bc3bd05ed))) (q (q (w 0x160c246467584f2 0x160e1ad85e4891b 0x49c164807900b5 0x6b41b7849108c2) (w 0xa4c2d484db06ea 0x115c22d845d052a 0xecc0b1812f0946 0xf2a03cc14903de)) (q (w 0x15241ba812505a2 0x71c11c41ad8b52 0x3b607683348473 0xaea164c33d0b3d) (w 0x115a052c0a503ba 0x7bc03c812f035a 0x1dc0b183b30292 0x14d411c820480f3))))) (q (q (q (q (w 0x114429f85b10c12 0x91c20541ad8896 0xa8c056423988ae 0x1dc0f781ac815b) (w 0x524031807907b6 0x6342ec40798a0e 0xb0616085a2835b 0xb46054811302e9)) (q (w 0x185410384410409 0x5fa19ac5a90b02 0x4a41038205002a 0x115c2d485810c2a) (w 0x19b2094c1ef025e 0xa541498163066a 0x57431f417f83de 0xd4c0b58442852b))) (q (q (w 0x58c094416b8742 0x5542c741298526 0x71c0d5433584f2 0x124c21083da8357) (w 0x17cc29a84a302de 0x19020b7c07700c6 0xdbe04e86150446 0x16a4223814507b5)) (q (w 0x10a42e5815d02c2 0x184414685470812 0x100427f4375814e 0x4a2205c0790813) (w 0x5fe03b812982fe 0x102c03c828f0b29 0x5542bd440b82de 0x117c2e143018602)))) (q (q (q (w 0xf1c0bf816e8883 0x5ba0bfc07900c6 0xf5a0bfc17f051e 0x7bc1ba445b82aa) (w 0xdd603b816f00c6 0x81411d81ab0c11 0x11742c08491040e 0x12bc0ad865108ae)) (q (w 0xa1c1ba85090736 0x5fc031816f06de 0x102c03c83c703de 0x194411c806680f3) (w 0xf9c1f5815b0212 0x754257417f850e 0xbfa0d5c3bd07d2 0xc941b6423985f2))) (q (q (w 0x9be13783d68477 0x68a17cc32701c1 0x27427743e9864a 0x5a60b485768817) (w 0x6a248c55f0b15 0xe0c26482db036e 0xc841ff838f07aa 0xd54221401b8622)) (q (w 0xb2619f82c886ab 0xf4a196c3c10659 0xf5a1eac32b0502 0x1202251c4d50c9e) (w 0xcb41ec41b5836a 0xd52196c15507ae 0x186c19a43558356 0x6d60da83d2866b))))))) (q (q (q (q (q (q (w 0xcb2240c10f0cb9 0x2a42be44c984f2 0x58c0b8812689b7 0x13561c784d482e3) (w 0x18b2117c2a5045d 0xe541ea45778722 0x52e182814a87ab 0x16da2bdc2310c71)) (q (w 0xe54196457d874a 0xe561ca84c8865b 0x19a180c30d0601 0x1e2186c4af0bae) (w 0xdd429644c98606 0xef40bf458b87e6 0xdd4296816f0736 0x5fe2c5838f03de))) (q (q (w 0x14241b7833509d1 0xbe20bfc17f071e 0x5541eb83d90782 0x199c094816e85f3) (w 0x4a60bf83c700ee 0xb420b7c09d0105 0x2a605481dd065e 0x19ba0bfc33f0b21)) (q (w 0x118c2338541081a 0xd0c2d985de85a3 0x18c094432f82c6 0xcd61ff862a8253) (w 0xcfe1c7839b0af1 0xd0e088810f088d 0xdbe1c1837b07ad 0x13fa1bac06f0b85)))) (q (q (q (w 0x11121ecc4fb0aea 0x4fc0a2815f02fe 0x14e629c808282ff 0x15d20bfc48102fd) (w 0x10041ec45798802 0x7ec2d2458b89fe 0x127c041406980d2 0x5cc240817483f7)) (q (w 0x40608080e082eb 0x15e2240c30f0b15 0x60a24fc39d061e 0x13aa0c1c2cb0176) (w 0x68a2c5c27304f2 0x53c222458f807e 0x6c40c341438286 0xfdc151830c829f))) (q (q (w 0x15e2186c3bd0742 0xc3428b43a1873a 0x5bc2c5830f0742 0xbda186c129071e) (w 0x127c28b839d0802 0x109c2a0865102b6 0xbde0948077061a 0xaa40d1847f09a9)) (q (w 0x14b41f986030356 0x4ac0728176861b 0xe74240412b828a 0xe8603b86110252) (w 0x11fe03b85c30a11 0x98c32184770929 0xae40fa85630042 0x86c10f82b70352))))) (q (q (q (q (w 0x29c23f8603050e 0x56c17b839d061a 0x129432881310b86 0x10bc2d485410a7e) (w 0xf1c1d08429084e 0x98e03b82e30252 0x5c217bc1a50b3d 0x116a186c1450222)) (q (w 0x19aa1d0c39704fe 0xec61bf83830762 0x13a222dc1810345 0x4a427d447780ba) (w 0x61c001810a88ff 0xc841b581e70392 0x42e08c8665064a 0x100411a85770905))) (q (q (w 0x79e131805509fe 0x170c2a984590b31 0x1dc192c28f02c6 0x31c08541e783ce) (w 0xc2c1ce84d90602 0xffc13f82f90692 0xcd411a84ef071e 0x1540f38325071e)) (q (w 0x11fc03b826300ba 0x42e13781a2818f 0xe820f3c0c70a11 0x125a137c3bd02d6) (w 0xc961a883018562 0x79c1f9826f08ed 0x135408541e784c6 0xe3c0b5832502aa)))) (q (q (q (w 0x145c27583f3077a 0x174063812903ce 0x7d410d40c784c6 0x5ae0c3863c8217) (w 0x61e04f805d0431 0xd2c18041e780ee 0x18342e9820a83eb 0xe041d4839707a6)) (q (w 0x51c0c3426386fe 0x11bc1df845a830f 0xe14105426f842a 0xc9603b82188603) (w 0xe1c2e7863701c1 0xc4c19083830782 0xe5c00c816a81c3 0x384137416b84e6))) (q (q (w 0x9be027806c81c3 0x5aa0cbc1970ca1 0xe1431e416b870a 0x6d4211816a8627) (w 0x15e21a4c273072e 0x32c22a438786fe 0x32e11a8273072e 0x18141eb82d50625)) (q (w 0xf5c1c38273072e 0xb5611a8273072e 0xf5a12cc2590575 0xa52180c3970602) (w 0xc4e0bb81730222 0x68a12cc1db04b1 0x1dc307438783ca 0x17c02b84168753)))))) (q (q (q (q (q (w 0x10fe23c843e8783 0x23a22ac06b0011 0x63410f408f83f2 0x384334418d80ea) (w 0x17c2070c40304e6 0xa3c03b80b70aa6 0xeec0b383e2816f 0x7e6119867282cf)) (q (w 0xf821ddc37d0449 0x10842af84d10b06 0xecc09381710896 0x1942d7823682e3) (w 0x8de1fb84c280cb 0x67c0d0826b03d5 0xd8c10984fc84d7 0xf4c0cf81a103d6))) (q (q (w 0x67e1df8267071e 0x67c094826b09f5 0x99c15f80af057a 0x67e0158198815f) (w 0x1592133c3a30c49 0xddc1dd426b86ee 0x224008820886c7 0x1604252842f00c2)) (q (w 0x9b40474377893a 0x22400e8536811f 0x35200ec17d0106 0x5f605d82df002e) (w 0xc7a136c30705bd 0x132a16fc3b7076a 0x1014315431f8556 0xe6c1f98354876b)))) (q (q (q (w 0xa5e20a829686ab 0x8ba133c29f04cd 0x7240cc43bb8332 0xbbc2ed82ec87c3) (w 0xf8e212860885db 0xfde1cf82330449 0x16602c80610825 0xbfc17d810706ad)) (q (w 0x41e14f83f680c3 0xd5e1c982750415 0x2b210ec3710439 0xf8c1ed40ad87f6) (w 0x54c03243e383de 0x8d4065848280cb 0xfde12b82ba8197 0x1dc0928223010d))) (q (q (w 0x8fc0e7845a8447 0xe940fb85890456 0xbec0ea8224847f 0x75411342fb874a) (w 0x64c14e41d583a2 0x71c3294227874a 0x1d40188114853b 0x111406c84130892)) (q (w 0xc60bb817301ee 0x1d61c882cb04d9 0x17ba07bc43b0949 0x58c136c09d00ba) (w 0xff40cc414d829a 0xeac1b186130056 0xeae1cf837906fa 0xb0a1fec14b08f5))))) (q (q (q (q (w 0x41204cc1d50132 0x11d4208828b0772 0x7a411d410588e6 0x8ee292858883d3) (w 0xb0a036c00300d9 0xc3c31043b987c2 0x18ac1bd802c87c3 0x106c17981068807)) (q (w 0x4141764107870a 0xbce255855f020b 0x14411482430719 0x14c1c6404f809e) (w 0x83c1088241047e 0xe941cc81f7009e 0x7ec15d404f8596 0xdc31a819880a3))) (q (q (w 0x83e2a6853c83f7 0x8920e4c1cd0392 0x8461cf823103ee 0xcec255855f02c9) (w 0x8de14f823682cb 0xd2c15583a30a55 0xb2c18480c8847f 0x6560ca86168193)) (q (w 0x159a120c59b06b9 0x1552121c14b060a 0x1984271406b80d6 0x1f40ca435d8c5e) (w 0x1b6003806c832b 0x175213dc3f504f5 0xef41f580670212 0x18341ae833280cf)))) (q (q (q (w 0x1212084c1f70462 0x44c0ef818f08e2 0x134c13880210382 0xc140a582ef0486) (w 0xc6c1d982c70676 0x3541b080ec831f 0x3ac08040ed85fa 0x7f42f140eb8276)) (q (w 0xe6422d82d88203 0x64421f80c28277 0x1dc20c81328187 0xe3c19a419183de) (w 0x60e18481828383 0xb520efc3f90805 0xfd42ae41fd8802 0x9c611a83568487))) (q (q (w 0x722065c4010195 0x64c17d41c98556 0x83e155820e85ab 0x98a061c0210185) (w 0xfec1d54263874e 0xbbe094850685b3 0x224043807300b5 0xbee1d983c880b7)) (q (w 0x2b2184c153096d 0x18ca19ac275046a 0xa7410d43118622 0x30a14ec0770c12) (w 0x1dc304821b051a 0x160403182048187 0x7bc061821b891e 0x4a428384ff04a6))))))))) (q (q (q (q (q (q (q (q (w 0x94c0f7821a8187 0x86e27f81290a0e 0x18241abc2e900f1 0x4c406181ef0436) (w 0x140a061c077025e 0xf8c0c482e905fe 0xe6c1f583830292 0x1424151830307f6)) (q (w 0x4a4283816300f2 0x4c406180bd02b6 0x1822061c077025e 0x86e17482e709ba) (w 0x18ca0cfc19f06c5 0x44c2ee42e7862e 0xaa41f542e98146 0x12cc1fb42a98786))) (q (q (w 0x92c14682890336 0xa3e147816c8497 0xb420a0c1410c4d 0x137c13b42d180ee) (w 0x4cc0c8845f05ca 0x58c03b81ef0436 0x6460e883368267 0x67a10dc3910621)) (q (w 0x66401b419f86fa 0x9a01bc1a103be 0x1c42f0402783a6 0x70e0e1801c83a7) (w 0x13f20efc42b05e1 0x64c10742e5818e 0x4a4276420f86a2 0x105c12542f189d6)))) (q (q (q (w 0xc0e13f833285ff 0xb41a283830cad 0xc461728506805b 0xa7219bc5a70031) (w 0x150429f842d010a 0x112c228825d049e 0x1dc03183db083a 0x4a4283814903de)) (q (w 0x42e144810a810b 0x7be0c982ad0421 0xe4c0fb82310415 0x111c12580308423) (w 0x118c092817701ca 0x15042d4842d0942 0x15c053845708ba 0xf32018c14900be))) (q (q (w 0x87422385e5035e 0x39414685490a7e 0x103c29d8429084e 0x7c01080870446) (w 0x57401881310712 0x1dc0a4858502c2 0x141c02f8057014e 0x141a00fc0c705c6)) (q (w 0x5240934021818e 0x10a42d480210063 0x7e03b801f0c22 0x135a010c15d0281) (w 0x44c26d408781f6 0xc0c034845481f7 0x6be157823a8283 0x157c17e833904ed))))) (q (q (q (q (w 0x179c2e384c7017a 0x9a4056421d8766 0x88e0a282c8815b 0x8ac143806f0b25) (w 0x68a112c163044a 0x140c2422b8976 0x1bc05e857c800b 0xb12125c5c30b92)) (q (w 0xdaa134c2730692 0x33c03a41e583ca 0xa761f98066819f 0x2c414d81e30585) (w 0x11f419e85708163 0xb2c067428b8516 0x8cc27f40cf860e 0x58c01685088537))) (q (q (w 0xaac2ea402d82b6 0x9342f442c386a2 0x8c427e424d8512 0xbc217ec4fb0593) (w 0x4f40a384d50b6a 0x180c033815b0ae6 0xc0e1f9838f073a 0xef41f9838f0945)) (q (w 0x95407b82b6867b 0xa1c19e815505e2 0x29c1a983510606 0x4f4158833c81ef) (w 0x110c24b815b0ae6 0xfcc1ce80a701ee 0x13542da84e881ef 0x56c2b9813d028e)))) (q (q (q (w 0x29c157860300ce 0xe3c1ce80f70586 0xfcc06382fd0592 0xa6c17240678a12) (w 0x16742d0406780ce 0x68c0688347055a 0x51c27484bb0b56 0x151c2f7806f027a)) (q (w 0xc2c1ff80a7005a 0xbf403182c9073a 0xa6e11984ff018e 0x10b4089864b0111) (w 0x115c22e82210b52 0x15f412580bd0227 0x1c40378063061a 0x92e0b1854700e6))) (q (q (w 0x3cc22f843d0b91 0xdbc1d8823909be 0x3440d1828107ae 0xe74171824b01fe) (w 0xc341ee82c9071e 0x1cc09f813d00c6 0x51c27484bb0a8e 0x14140b180a70ae6)) (q (w 0xbf411984ff0536 0xc3c1d68067018e 0x764230817e81a3 0x12fc0de82b90bde) (w 0xbf403180a702c6 0x19c14d8505018e 0x344143823309fe 0x1cc07a843c82ff)))))) (q (q (q (q (q (w 0x1844125c3c50bba 0x17f40b380e7014e 0x1134210855f07b6 0xb8c0bf84a50936) (w 0x19c06382fd00c6 0x344143823309fe 0x29c125856e82ff 0xf6c2fe816701ce)) (q (w 0x10b42d4855f08d2 0x5fc1718429084e 0x13fc03380c705fa 0x19e06882870466) (w 0x1224019810d089d 0x4fc044807100e6 0x39c05386110bba 0x118c1ed85fd0c3e))) (q (q (w 0x11742a085a9085a 0x31c28d806308ae 0x12842e581c281a3 0x11a41488581081a) (w 0x17742c8846508ce 0xe2420b80f501fa 0x170c2e484bd00e6 0xb8c30f80a702c6)) (q (w 0x39e063851b00c6 0x17740a285290879 0x58c2e48173027e 0x19c18840f5814e) (w 0x51c1364067878e 0x74406682f481fb 0x3be0778206819b 0x7dc00c81950011)))) (q (q (q (w 0x31c27e8067071e 0x6613f806700d2 0x436033838f07c1 0x13ea0b3c13f0bdd) (w 0x3f427440198032 0x4341f9850902c6 0x58c07e40198032 0x4c40bc80ee82e7)) (q (w 0x7b40378075017a 0xb540ea80cd05ea 0xb2c00c80630326 0x9da066c067060e) (w 0x17f41b8844b0abe 0x1406780b3047a 0xce4031820102f2 0x40c0be80090a12))) (q (q (w 0x33403080ff071e 0xe7419f80190c02 0x70406482cb060e 0x14c31d400580ce) (w 0xcac1e881a30c16 0x240ff80050bf6 0x18408180ff02fa 0xe3c1ce80c9019a)) (q (w 0xcfc30082cb0382 0x160338577060e 0x2f421e80f30471 0x44c096405385c6) (w 0x4fc038807300a6 0x58c18685730a8e 0x1424002851f014e 0xe741658307067e))))) (q (q (q (q (w 0x18c03381c1018e 0x119407a40058032 0x34403980e70b52 0xb8c05381630a8e) (w 0x3dc28480050032 0xa2a029c0190402 0x5ec24484170966 0x1cc03884b108a6)) (q (w 0xa1c1b8849080c3 0x187c11d823d0896 0x15b2005c00b016a 0x105c259828b04a2) (w 0x1404030800b0912 0x1cc03884b100c6 0x141405381630a8e 0x70408683f30a12))) (q (q (w 0x14c002801900ce 0x14204810c800b 0xecc32285c2800b 0x10d409b85ba8017) (w 0x1c4039800d0002 0x22404180930122 0x96c228842d0872 0x27c02e830902a6)) (q (w 0x6600285068003 0x14e00280010a0d 0x10b402e809d0111 0x14283830908a2) (w 0x4d41c4812c80c3 0x244219808d01ae 0x17403980810912 0x10e4225854102a6)))) (q (q (q (w 0x4ba033c30908a2 0x440338131010e 0x19410481f103e6 0x150402e82e304be) (w 0xc2422885b10896 0x161c1be86728023 0x5bc037814d0a12 0x14342858233061e)) (q (w 0x10b402e80610022 0x14c283830908a2 0x9940844011800a 0x14e15081f7044e) (w 0x534284830f0ce5 0x141c27f80110726 0x8c428c4061800a 0x1860088061046a))) (q (q (w 0x18400280010a41 0x1bc29984e280cb 0x5cc0028001030e 0x6008806100ca) (w 0x8c41c981ef066d 0x107c00c401183ee 0x4ec0dd821080c3 0x24027845b0346)) (q (w 0x8c40fb818305aa 0x13ec06483070596 0x440d7404f80c2 0x8c40b1850909d2) (w 0xc6c01b84f480cb 0xf3c27882850a12 0x91c00180110aa2 0x1542a483330afe))))))) (q (q (q (q (q (q (w 0x19425a85ef08ca 0x13ec1c9823103ee 0x1840538149009e 0x400c82b3000a) (w 0x91c04d82be8023 0x5240b1821d0c52 0xdf4150822900de 0xc2c1da840506f6)) (q (w 0x141201bc233073a 0x58c0a4806302e2 0x134403f8440809f 0xc6c0b884f706ca) (w 0x58c027850f0a26 0x141c1d980370292 0x15cc27d4037800a 0x83c056404f8292))) (q (q (w 0x8cc01b850907f6 0x13fc119805309d2 0xa43248008806f 0x2618382330596) (w 0xf2c05e809509a1 0xb6c00b831901da 0x2405d8075019e 0xb2c002839d0292)) (q (w 0x14241d982330aee 0x13fc1c8830703f2 0x140088507006e 0x189a000c4fd0002) (w 0x1424004c14902c6 0x1dc1c982350ce6 0x30a008c30f0002 0x13ec03182e10a86)))) (q (q (q (w 0x13fa008c0010022 0x460008011003e 0x17dc005835b0ba1 0xecc03b81490b7a) (w 0xa619a8508802f 0x13a201bc01f0001 0x27400b84fb0052 0xb8c01b84ff010a)) (q (w 0x1428380110002 0x54407483ca800b 0x6414780008023 0x15d404284fa802f) (w 0x141427f830b080a 0x41ce82e3002e 0xf6200bc509000a 0xb40cb801f00c6))) (q (q (w 0x141418583f90292 0x40028019002e 0x15d427d4001873a 0x4c2002c3fb0736) (w 0x112c2a0808506ae 0x1dc0a483db07c6 0x1400bc1290a0e 0x7e410d82d8800b)) (q (w 0xf1c15184fd0466 0x18cc27e4019800a 0x64283401f871e 0x13f2002c005003e) (w 0x15d427d8233002e 0x83200cc3fb0736 0x13f414f83630cbe 0x643398379002e))))) (q (q (q (q (w 0xe6c2ba800109f6 0x141a002c00507f6 0x1344301846d06e6 0x112c21082a30a82) (w 0x51c0cb812702b6 0x1dc19a84e900ba 0xfec1cd84c909f6 0xc5428083170a0a)) (q (w 0x41c1f64019800a 0x8cc1fd839b07d6 0x28c027401f853e 0x13a419a80b109c2) (w 0xa7c11983fb01fa 0x99c0e480988053 0x141a016c29f046e 0xc5c000802d0052))) (q (q (w 0x13f4119801f02b6 0x161fd80050032 0xde41b1865f033d 0x15842724019853e) (w 0xa8427e401f895a 0x137c22f85f70053 0x142419d816307ca 0x1400085030a0a)) (q (w 0x384131402d850e 0x137c2c6850704e6 0x13f403b85c308be 0xc5c143857507de) (w 0xb40028509080a 0x13ec00b8028805b 0x4cc03c4029805a 0x141c1d980010a06)))) (q (q (q (w 0x8cc27e802d8252 0x14284823509f6 0x13e00b84fa806f 0xd7c23c80e502bd) (w 0x12e4176865505a6 0x133c0e2855f0662 0xbec11684c7099a 0xc6c19d814b058e)) (q (w 0x982029c3b3060a 0x63c0e382ed08ea 0xcec182805304ba 0x1414283814b07fa) (w 0xb1c15984050802 0xa5a030c0010a06 0x93c12e801f038e 0x141402983fd0292))) (q (q (w 0x3f433a84e880a7 0xacc029850702c6 0x18400085030052 0x13c01b80050a12) (w 0x7840c8405389f6 0x84c1b1819f033a 0x184029831705ce 0x402784fd073e)) (q (w 0xdc00285090052 0x141a027c2cf09f6 0xebc2828401009a 0x5c27e839f0436) (w 0x13c2808391062a 0x1424000850309f6 0x65a00bc037000a 0x13f413a83810a46)))))) (q (q (q (q (q (w 0x101417384e9075e 0x52428280fd062e 0xdc0008503009a 0x14240b180170726) (w 0x118c174404d800a 0x17dc0f085410a0a 0x78c27e81a309c2 0x2bc15e81090846)) (q (w 0x134283840104e6 0xdc00285090052 0x58c2f74005802e 0x131c0ed82f2802f) (w 0xc6c18283c9045a 0xa61d982c70676 0x95c15a82410209 0xb1c25683410052))) (q (q (w 0xcec18d83b3060a 0xcbc1ef85708053 0xeba01bc1630676 0x82a026c39f0652) (w 0x158417d404f88b6 0x7442ea40298052 0x14e1d182ab0a7a 0x75a030c2af0919)) (q (w 0xc742a540658292 0xa940fd406783b6 0xfe430c40758342 0x20600785fc80f3) (w 0xb72043c0010a21 0x226191836d0362 0x882046c0710825 0x6f2048c0bf021e)))) (q (q (q (w 0xa442cb85cb06ee 0x4fc32d8413006e 0x1c4039830d0cba 0x151c25880630ae6) (w 0x21c094851c806f 0x19e12b8066810f 0x189a049c38f0ad5 0x3ac1b34095828e)) (q (w 0xe6c14e40998886 0x2860b180a0815b 0x156c03081550485 0x10c0bb40af8746) (w 0xe3c17340418082 0xf5c0db816a8087 0x2c61cb82730602 0xf32030c3a300c1))) (q (q (w 0x94c27d40b38716 0x2ee0df81a2816b 0xcf40d183d502b1 0x180c15480db01be) (w 0xef400083550356 0x86205ec3f30736 0x58c01b40c380c6 0x13a201bc0a70122)) (q (w 0x140a048c4fb04aa 0x1427f40c78002 0x33624c83d28193 0x16a42a480b3024d) (w 0x33e053840a8167 0x84a068c0a709cd 0x28c06840d7862e 0x36e000857a81a3))))) (q (q (q (q (w 0x2b203ac3a300e9 0xe8c00c40ad871e 0x37e0ee80fa8033 0x33204cc3f50131) (w 0x29c0ef40cd872e 0x3960a4855081c3 0x16e0b0824500b5 0x36007800d0245)) (q (w 0xee2007c5c10625 0xd8c03780090136 0x1634143802b009a 0xc5c319837d07e2) (w 0x8cc202839f0002 0x13602984868057 0x662029c5f50bfd 0x26e0ce862300da))) (q (q (w 0x157c2d1854f02c9 0xa1c160847a81cf 0xe7c2ff84e30312 0x14e0fb805281d3) (w 0x8e01180250bfd 0x74a012c3430335 0x12ec1f440eb8256 0x22c1db813881db)) (q (w 0x454224843101b2 0x36620f85068117 0x104c02c80710c21 0x177c075861080b3) (w 0x46c01c4071814e 0xf9c01f81cd02d2 0x12201cc20d07d6 0xe1c055803b0b1e)))) (q (q (q (w 0x9201dc11f0076 0x88c2b8859103b2 0xa5201fc1670bde 0x10bc21080590256) (w 0x16fc0564049889a 0x16a404040598a12 0x38402d84650912 0x11f4012859f02ea)) (q (w 0x94412485cb08c2 0x15cc0a2806302ce 0x91c02c4025814e 0x94148803e80b3) (w 0x29c03182510492 0x96282805902c6 0xfe11f80ed0ab1 0x5142d580bb0b3d))) (q (q (w 0x2ac01d4059827a 0xf5c1df80588077 0x3cc0b38017027a 0x166031816305f2) (w 0x7a40d1834f03c9 0xacc25d805901a2 0x14241c783ff05f2 0xffc17c8119007e)) (q (w 0x9440128317071e 0x5a012c2470492 0xbf41d7403f80c6 0xe3c10b83ff062e) (w 0x13ea02cc39f004a 0x15642844025804a 0xc7c284405b8372 0x16e084821100b6)))))))) (q (q (q (q (q (q (w 0x140c280816301d1 0x8c4000818100fa 0x8940e7822a8103 0x404085030676) (w 0x16c11881f7073e 0x84411881410a0a 0x91c02c80250212 0x2b415283e8804b)) (q (w 0x24202cc23f0ab2 0x1b4029405b804a 0x8c4199860d04de 0x41cf805b03ee) (w 0x16fa012c247004a 0x34c02280d1002e 0x17fc1f7814f004e 0xa9c03e840708b6))) (q (q (w 0x1ac01182af055a 0x4241cf80010566 0x84411881f70c1a 0x8e0a4833300aa) (w 0x13e422d801f09e1 0x13d415782ad054e 0x844000802309e6 0x96c0a48109050e)) (q (w 0xbaa00fc507048e 0xc40ae81110026 0x12d40bb85df024a 0x524226845f0842) (w 0x9400f80b48027 0x30c046800e803f 0x7c283400f80c6 0x1cc007401f804a)))) (q (q (q (w 0x16b4284400f8186 0x7c12984fb062e 0x1540538016803f 0x7c27d81490666) (w 0x942838253048e 0x7e02184fe802f 0x58c2a0837501cd 0x5e00b80c88047)) (q (w 0x155a012c21705f9 0x10dc0078429001a 0x122006c05d028e 0x144252837700e6) (w 0x29c05481dd014a 0x554254400f80c6 0x69c2534027822e 0x81410482bb002a))) (q (q (w 0x16a42c084a50bfa 0x560318429085e 0x187431d8487009d 0x134066404383ee) (w 0x8c23180a0808b 0xdc2814023828e 0x13fc01285050002 0xe2012c5090466)) (q (w 0x16fc27084e90156 0x14141ee800f001a 0xef41f980a7001b 0x941cf8001002e) (w 0x13ec06c823109f6 0x3e11984ff0462 0x960a0807d0085 0x9201cc3150bd5))))) (q (q (q (q (w 0x112012c38f073e 0x26a022c3bd03ee 0x116c0d1821104fa 0x7dc1cf85ff0bf2) (w 0x12600080750726 0x140c012802309d1 0x3a2026c5050002 0x1340a0850100fa)) (q (w 0x140c0b1802309d2 0x13a2011c5050002 0x10c012806f012a 0x58c01183050a02) (w 0x4281839f014e 0x13ea011c38f0a0a 0x140c0078023006e 0xe2011c5050002))) (q (q (w 0x141c0148501080e 0x5c10b85090046 0x140c159800f073e 0x13ea011c5050002) (w 0xfcc01c8045001a 0xe7c00080a7077a 0x36c0df82de801b 0x16fc0b08659079a)) (q (w 0x1bc009862709a2 0xf7400085030092 0x1342012c149014e 0x942e283cf0026) (w 0x428180a70292 0x9600685070a0a 0x141c012841d09f5 0x3c00b8023001a)))) (q (q (q (w 0x2cc03f866c801b 0xecc07281630b72 0x34064400f8292 0x6600c85cc801b) (w 0x1424007c00f0a0d 0x3e007852c8047 0x8c4011c0d70045 0xfa012c39103ee)) (q (w 0x107c283801b027a 0x94053850909f6 0x8a012c21b09fe 0x8e0fb82310726) (w 0x117c210861f00e1 0x5400e848b089a 0x59c26280730522 0x13ec03181630a8a))) (q (q (w 0x29c00085030a02 0x5628480250046 0x3a00ec0d909f5 0x8c41c980d70c66) (w 0x7a007c31703ee 0xac286401f802a 0x179c263855f083a 0x7c28385090292)) (q (w 0x3400b8015001e 0x5618b85ac801f 0x1bc11780030331 0xb742a28283030a) (w 0x47405c815b0112 0xc8411f80610982 0x2641a681550c8e 0x402c801b0642)))))) (q (q (q (q (q (w 0x29c15983f9073e 0x5400e8317002a 0x1c03d83ba8007 0x6cc14181010242) (w 0x37408e832706da 0x16411f8061015e 0xacc1fc839f071e 0x7400082cd062e)) (q (w 0x3400780150006 0x411980188007 0xc18b84ff07f2 0x20a001c00d001e) (w 0xa6429a400780ca 0xf8c225818b0a7e 0x3617781490c62 0x22a003c0a7000d))) (q (q (w 0x16a42a480570022 0x2c22b819701f2 0x1dc2fb81630b7a 0x102005c3b30292) (w 0xfd4257400f889a 0x11840a181e68023 0x12940988259017e 0x10bc12686710a82)) (q (w 0x27c1d48077084e 0x4281850509d2 0x5627f800309fa 0x5200bc00309f9) (w 0x2dc27f4015800a 0x45c06a4019818e 0x11a00dc315065a 0x9c01e80f1036a)))) (q (q (q (w 0x13840ad80bd0156 0x4f414380df0c4e 0x2b42ac80770742 0x14241de83f30126) (w 0x5400c827f0726 0x13fc053800309fa 0xbbc27d401d8a0e 0x141400e800309fa)) (q (w 0x2c404b8268803b 0xb5c01a801a803f 0xb141ea827103d6 0xdfc1c0826b0396) (w 0xe5401c8097018a 0x100413c801f03fa 0x32c035823500d2 0x13ec00e8507002a))) (q (q (w 0x5600184fd05de 0xc9418982d10781 0x54230819b0292 0x5c1468289014e) (w 0x540a480a700ce 0x15c0c682fe8037 0xc9424984a500be 0x31c05381490026)) (q (w 0x13fc00a80170036 0x28c00540138a0a 0x1dc0b680090526 0x1600280128017) (w 0x93c12e80770019 0x1dc2a2400d883a 0xdfc10a82628027 0x5a00ac57504e6))))) (q (q (q (q (w 0x80c00840198032 0x9fc2b4401b82b6 0x1614279801d827a 0xe3c13d801b012a) (w 0x21c298864d014e 0x400185270a5e 0xe00b8077000a 0x38c1e182f70345)) (q (w 0xfb423583eb0696 0x5841438289051a 0x4c29c815b02ba 0x5c03b8005014e) (w 0x161400e84e8803f 0x9ec053801b012a 0x14241cd850709fe 0x5c03b80050726))) (q (q (w 0xa1c0d4859e8037 0x1294008810b0256 0x5842d4853f08d2 0x10bc0c5815b02ba) (w 0x4c2148427085a 0x1dc0028611003e 0x461cd80a7002e 0x7d4025815705f1)) (q (w 0x44323839b071e 0x6c28a850d0a2e 0xe00c80050006 0x10b4047802f0075) (w 0xc9422880cf01a2 0x460a480770062 0xa1c146866308d5 0x124c00780328027)))) (q (q (q (w 0x87c29d83690182 0x6940d680130bda 0x1e4047800f8346 0x84303815b02c2) (w 0x140c27480a70c52 0x17c02e805709fe 0x14284839b0022 0x52400b80770002)) (q (w 0x1e4154800e8023 0x17c02b815b02c2 0xe6c31480210c0e 0x143428b80a7000e) (w 0xc0a480110a22 0x5c00c8077000a 0x2cc22b40018002 0xe0a485f70766))) (q (q (w 0x141c00283170029 0x1422003c00109f6 0x15d42e683810006 0xc5c00b8393046a) (w 0x400384fb000a 0x401680168003 0x107c00680848007 0xc00b800105de)) (q (w 0x141c03b80088003 0x5c002800107fe 0xc04e800a8007 0x41ff83590a0e) (w 0xfe42848017000a 0x50002 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2335967 : (runProg 5 (evenMask 217) (s2335967,get4 s2335967 0) p2335967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h58 h59 h64 h79 h92 h100 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u84 := (R (R (R Z4022 u20 20) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have u91 := (R u124 (R u92 (R u84 Z1429 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1435 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1438 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1440 84) 92) 124)
  have u12 := (R (R (R Z3928 u36 36) u76 76) u100 100)
  have u26 := (R (R (R Z4038 u36 36) u90 90) u100 100)
  have u27 := (R (R (R Z4053 u36 36) u91 91) u100 100)
  have u32 := (R (R (R Z4067 u36 36) u96 96) u100 100)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2335967 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2117,(R u124 Z3302 124),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u12 Z570 12),Z2375,Z3668,(R u12 Z570 12)⟩,⟨(R u85 Z1157 85),Z2645,(R (R Z4106 u36 36) u100 100),(R u85 Z1157 85)⟩,⟨Z1755,(R u121 Z2937 121),Z1755,Z1755⟩⟩,⟨⟨(R u1 Z104 1),Z2198,Z3339,(R u1 Z104 1)⟩,⟨(R u32 Z793 32),(R u79 Z2415 79),Z3762,(R u32 Z793 32)⟩,⟨(R (R (R Z1282 u81 81) u90 90) u91 91),Z2790,Z4131,(R (R (R Z1282 u81 81) u90 90) u91 91)⟩,⟨(R u101 Z1895 101),(R u121 Z3036 121),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z371,(R u101 Z2310 101),Z3519,Z371⟩,⟨(R u27 Z956 27),Z2485,Z3861,(R u27 Z956 27)⟩,⟨(R u32 Z1504 32),Z2823,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u37 Z1959 37),(R u121 Z3138 121),(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R u12 Z474 12),Z2353,Z3591,(R u12 Z474 12)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2593,(R (R Z3906 u36 36) u100 100),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z2887,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2045,(R (R Z3233 u59 59) u64 64),Z2045,Z2045⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z2143 u44 44) u58 58),Z3317,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z2383,Z3713,(R (R (R u12 Z591 12) u28 28) u44 44)⟩,⟨(R u85 Z1170 85),(R u84 Z2677 84),(R (R Z4113 u36 36) u100 100),(R u85 Z1170 85)⟩,⟨Z1765,(R u121 Z2942 121),Z1765,Z1765⟩⟩,⟨⟨(R u65 Z128 65),Z2219,Z3433,(R u65 Z128 65)⟩,⟨(R u32 Z797 32),(R u79 Z2424 79),Z3778,(R u32 Z797 32)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2795,Z4137,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u37 Z1907 37),(R u124 (R u92 Z3088 92) 124),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z404,Z2330,Z3546,Z404⟩,⟨(R u84 Z972 84),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3874,(R u84 Z972 84)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z2839,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u101 Z1985 101),(R (R Z3179 u58 58) u64 64),(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z492,Z2359,Z3618,Z492⟩,⟨(R u21 Z1083 21),Z2604,(R (R Z3949 u36 36) u100 100),(R u21 Z1083 21)⟩,⟨(R u79 Z1595 79),Z2908,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2053,Z3259,Z2053,Z2053⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2167,Z3323,(R u1 Z39 1)⟩,⟨Z694,Z2390,Z3722,Z694⟩,⟨(R u32 Z1197 32),(R u124 Z2684 124),Z4117,(R u32 Z1197 32)⟩,⟨(R (R Z1788 u33 33) u36 36),(R u124 (R u121 Z2974 121) 124),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩,⟨⟨(R u12 Z146 12),(R u124 Z2252 124),Z3443,(R u12 Z146 12)⟩,⟨Z818,(R u79 Z2428 79),Z3789,Z818⟩,⟨(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2799,Z4153,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59)⟩,⟨(R u101 Z1932 101),Z3105,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R u65 Z440 65),Z2340,Z3569,(R u65 Z440 65)⟩,⟨(R u92 (R u84 Z1023 84) 92),Z2548,Z3879,(R u92 (R u84 Z1023 84) 92)⟩,⟨(R u26 Z1518 26),Z2849,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u101 Z1996 101),Z3186,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R u27 (R u12 Z515 12) 27),Z2366,Z3642,(R u27 (R u12 Z515 12) 27)⟩,⟨(R u85 Z1112 85),(R Z2618 u59 59),Z3953,(R u85 Z1112 85)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u57 Z2924 57),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R u57 Z2070 57),Z3263,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z2191 u44 44) u59 59),Z3328,(R u65 Z70 65)⟩,⟨(R u79 Z756 79),(R Z2406 u15 15),Z3756,(R u79 Z756 79)⟩,⟨(R u84 Z1215 84),Z2753,Z4124,(R u84 Z1215 84)⟩,⟨(R (R Z1814 u97 97) u100 100),(R u121 Z2980 121),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩⟩,⟨⟨Z287,(R u37 Z2278 37),Z3456,Z287⟩,⟨(R u84 Z922 84),(R (R Z2460 u44 44) u64 64),Z3829,(R u84 Z922 84)⟩,⟨(R Z1470 u25 25),Z2806,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u101 Z1937 101),(R u57 Z3117 57),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u12 Z463 12),Z2344,Z3575,(R u12 Z463 12)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2588,Z3883,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1547 u90 90) u96 96),Z2859,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2019,Z3208,Z2019,Z2019⟩⟩,⟨⟨(R u27 Z532 27),Z2371,Z3649,(R u27 Z532 27)⟩,⟨(R u21 Z1133 21),Z2639,Z3960,(R u21 Z1133 21)⟩,⟨Z1712,(R u121 Z2931 121),Z1712,Z1712⟩,⟨(R u121 Z2096 121),(R u124 Z3295 124),(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z2138 u44 44) u58 58),Z3304,(R u65 Z19 65)⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z2377,Z3670,(R (R (R u12 Z588 12) u28 28) u44 44)⟩,⟨(R u85 Z1159 85),Z2647,(R (R Z4107 u36 36) u100 100),(R u85 Z1159 85)⟩,⟨Z1758,(R u121 Z2939 121),Z1758,Z1758⟩⟩,⟨⟨(R u65 Z116 65),Z2201,Z3341,(R u65 Z116 65)⟩,⟨(R u32 (R u12 Z794 12) 32),(R u79 Z2418 79),Z3763,(R u32 (R u12 Z794 12) 32)⟩,⟨(R (R u26 (R Z1309 u25 25) 26) u28 28),Z2791,Z4132,(R (R u26 (R Z1309 u25 25) 26) u28 28)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3037 121),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z372,(R u101 Z2316 101),Z3521,Z372⟩,⟨(R (R Z959 u17 17) u20 20),Z2486,Z3866,(R (R Z959 u17 17) u20 20)⟩,⟨(R u26 Z1506 26),Z2824,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u37 Z1960 37),(R u121 Z3143 121),(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z2354,Z3614,(R u26 (R u12 Z475 12) 26)⟩,⟨Z1076,Z2594,Z3907,Z1076⟩,⟨(R u32 (R u27 Z1560 27) 32),Z2897,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2046,(R (R Z3234 u59 59) u64 64),Z2046,Z2046⟩⟩⟩,⟨⟨⟨Z35,Z2164,Z3318,Z35⟩,⟨(R (R Z640 u5 5) u15 15),Z2385,Z3715,(R (R Z640 u5 5) u15 15)⟩,⟨Z1182,(R u124 Z2678 124),Z4114,Z1182⟩,⟨Z1782,(R u121 Z2944 121),Z1782,Z1782⟩⟩,⟨⟨(R u65 Z129 65),Z2220,Z3434,(R u65 Z129 65)⟩,⟨(R u79 Z805 79),Z2425,Z3784,(R u79 Z805 79)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u58 58),Z2796,Z4139,(R (R (R u26 Z1314 26) u28 28) u58 58)⟩,⟨(R u37 Z1910 37),(R u124 (R u92 Z3093 92) 124),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z405,Z2332,Z3563,Z405⟩,⟨Z981,(R u121 Z2516 121),Z3875,Z981⟩,⟨(R u32 Z1515 32),Z2840,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u101 Z1986 101),(R (R Z3180 u58 58) u64 64),(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨Z503,Z2361,Z3619,Z503⟩,⟨(R u85 Z1104 85),Z2613,Z3950,(R u85 Z1104 85)⟩,⟨(R u79 Z1599 79),Z2910,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R Z2060 u100 100),Z3260,(R Z2060 u100 100),(R Z2060 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2168,Z3325,(R u1 Z43 1)⟩,⟨Z697,Z2394,Z3724,Z697⟩,⟨(R u32 Z1202 32),(R u84 Z2686 84),Z4120,(R u32 Z1202 32)⟩,⟨Z1808,(R u124 (R u121 Z2975 121) 124),Z1808,Z1808⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u124 Z2255 124),Z3445,(R (R Z164 u20 20) u36 36)⟩,⟨Z883,Z2435,Z3823,Z883⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2802 u117 117),Z4167,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨(R u101 Z1933 101),(R u57 Z3106 57),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u65 Z446 65),Z2341,Z3570,(R u65 Z446 65)⟩,⟨(R u92 (R u84 Z1033 84) 92),(R Z2563 u58 58),Z3880,(R u92 (R u84 Z1033 84) 92)⟩,⟨(R u26 Z1519 26),Z2850,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u101 Z1997 101),Z3205,(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z2367,Z3644,(R u27 (R u12 Z520 12) 27)⟩,⟨Z1129,Z2626,Z3954,Z1129⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u57 Z2926 57),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R u57 Z2074 57),(R u124 Z3291 124),(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z2193 u44 44) u59 59),Z3331,(R u65 Z71 65)⟩,⟨Z777,Z2409,Z3758,Z777⟩,⟨(R u84 Z1220 84),Z2764,Z4125,(R u84 Z1220 84)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u124 (R u121 Z3026 121) 124),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨Z288,(R u37 Z2287 37),Z3488,Z288⟩,⟨(R u84 Z925 84),(R (R Z2461 u44 44) u64 64),Z3830,(R u84 Z925 84)⟩,⟨(R u85 Z1475 85),Z2811,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z1939 101),(R u57 Z3118 57),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u26 Z469 26),Z2345,Z3577,(R u26 Z469 26)⟩,⟨(R u85 Z1060 85),Z2589,Z3884,(R u85 Z1060 85)⟩,⟨Z1553,Z2863,Z1553,Z1553⟩,⟨Z2025,Z3210,Z2025,Z2025⟩⟩,⟨⟨(R u79 Z551 79),Z2372,Z3663,(R u79 Z551 79)⟩,⟨(R u21 Z1140 21),Z2641,(R (R Z4103 u36 36) u100 100),(R u21 Z1140 21)⟩,⟨Z1729,(R u121 Z2932 121),Z1729,Z1729⟩,⟨(R u121 Z2100 121),(R u124 Z3296 124),(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2140 u44 44) u58 58),(R u124 Z3307 124),(R u65 Z21 65)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z2379,Z3689,(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u85 Z1166 85),Z2648,(R (R Z4110 u36 36) u100 100),(R u85 Z1166 85)⟩,⟨(R (R Z1760 u97 97) u100 100),(R u121 Z2940 121),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩⟩,⟨⟨(R u65 Z118 65),Z2217,Z3351,(R u65 Z118 65)⟩,⟨(R u12 Z795 12),Z2420,Z3764,(R u12 Z795 12)⟩,⟨(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),Z2793,Z4133,(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58)⟩,⟨Z1905,(R u121 Z3039 121),Z1905,Z1905⟩⟩,⟨⟨Z402,Z2325,Z3524,Z402⟩,⟨(R u84 Z968 84),Z2487,Z3868,(R u84 Z968 84)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z2837,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u37 Z1961 37),(R u121 Z3144 121),(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R u26 Z478 26),Z2356,Z3615,(R u26 Z478 26)⟩,⟨(R u21 Z1077 21),Z2600,Z3908,(R u21 Z1077 21)⟩,⟨(R u32 Z1562 32),Z2906,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2047,(R (R Z3236 u59 59) u64 64),Z2047,Z2047⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2165,Z3321,(R u1 Z36 1)⟩,⟨(R (R Z644 u5 5) u15 15),Z2387,Z3716,(R (R Z644 u5 5) u15 15)⟩,⟨(R u32 Z1190 32),(R u84 Z2680 84),Z4115,(R u32 Z1190 32)⟩,⟨Z1785,(R u121 Z2945 121),Z1785,Z1785⟩⟩,⟨⟨(R u65 Z130 65),Z2221,Z3437,(R u65 Z130 65)⟩,⟨(R u79 Z807 79),(R u79 Z2426 79),Z3786,(R u79 Z807 79)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2797,Z4140,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩,⟨(R u37 Z1911 37),(R u124 (R u92 Z3097 92) 124),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R u1 Z408 1),Z2333,Z3564,(R u1 Z408 1)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3876,(R u92 (R u84 Z1017 84) 92)⟩,⟨(R u32 Z1516 32),Z2841,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u101 Z1987 101),(R (R Z3181 u58 58) u64 64),(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z2362,Z3620,(R (R Z506 u76 76) u90 90)⟩,⟨(R u85 Z1106 85),(R Z2615 u59 59),Z3951,(R u85 Z1106 85)⟩,⟨(R u32 Z1608 32),Z2911,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2064,Z3261,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2169,Z3326,(R u1 Z45 1)⟩,⟨Z708,Z2399,Z3746,Z708⟩,⟨(R Z1205 u20 20),(R u124 (R u84 Z2688 84) 124),Z4122,(R Z1205 u20 20)⟩,⟨Z1811,(R u121 Z2977 121),Z1811,Z1811⟩⟩,⟨⟨(R u84 Z173 84),(R u124 Z2261 124),Z3446,(R u84 Z173 84)⟩,⟨(R u26 Z903 26),Z2437,Z3826,(R u26 Z903 26)⟩,⟨(R u21 Z1461 21),(R Z2803 u117 117),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z1934 101),(R u57 Z3111 57),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z459,Z2342,Z3572,Z459⟩,⟨(R u84 Z1038 84),Z2579,Z3881,(R u84 Z1038 84)⟩,⟨Z1536,(R Z2855 u117 117),Z1536,Z1536⟩,⟨(R u101 Z1998 101),Z3206,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R u12 Z521 12),Z2368,Z3645,(R u12 Z521 12)⟩,⟨(R u21 Z1130 21),Z2630,Z3957,(R u21 Z1130 21)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u57 Z2076 57),Z3292,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z2194 u44 44) u59 59),Z3333,(R u1 Z90 1)⟩,⟨(R u32 (R u12 Z789 12) 32),Z2413,Z3759,(R u32 (R u12 Z789 12) 32)⟩,⟨(R u84 Z1221 84),Z2767,Z4126,(R u84 Z1221 84)⟩,⟨(R u101 Z1889 101),(R u124 (R u121 Z3027 121) 124),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u79 Z334 79),(R u37 Z2296 37),Z3500,(R u79 Z334 79)⟩,⟨Z936,Z2482,Z3835,Z936⟩,⟨Z1500,Z2814,Z1500,Z1500⟩,⟨(R u101 Z1941 101),(R u121 Z3132 121),(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z2346,Z3578,(R u26 (R u12 Z471 12) 26)⟩,⟨(R u85 Z1062 85),Z2590,Z3885,(R u85 Z1062 85)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z2880 u64 64),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2031,Z3211,Z2031,Z2031⟩⟩,⟨⟨(R u79 Z556 79),Z2373,Z3665,(R u79 Z556 79)⟩,⟨(R u21 Z1142 21),Z2642,(R (R Z4104 u36 36) u100 100),(R u21 Z1142 21)⟩,⟨Z1732,(R u121 Z2933 121),Z1732,Z1732⟩,⟨(R u121 Z2102 121),Z3298,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2141 u44 44) u58 58),(R Z3314 u96 96),(R u65 Z25 65)⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z2382,Z3708,(R (R (R u12 Z590 12) u28 28) u44 44)⟩,⟨(R u85 Z1168 85),(R u124 Z2675 124),(R (R Z4112 u36 36) u100 100),(R u85 Z1168 85)⟩,⟨(R (R Z1761 u97 97) u100 100),(R u121 Z2941 121),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩⟩,⟨⟨(R u65 Z127 65),Z2218,Z3432,(R u65 Z127 65)⟩,⟨(R u32 (R u12 Z796 12) 32),(R u79 Z2421 79),Z3773,(R u32 (R u12 Z796 12) 32)⟩,⟨(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),Z2794,Z4134,(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58)⟩,⟨(R u37 Z1906 37),(R u124 (R u92 Z3085 92) 124),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z403,Z2329,Z3525,Z403⟩,⟨(R u84 Z969 84),(R u57 Z2490 57),Z3873,(R u84 Z969 84)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z2838,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u37 Z1969 37),Z3158,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R u26 Z479 26),Z2358,Z3616,(R u26 Z479 26)⟩,⟨(R u21 Z1081 21),Z2601,Z3909,(R u21 Z1081 21)⟩,⟨(R u27 Z1566 27),Z2907,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2052,Z3258,Z2052,Z2052⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2166,Z3322,(R u1 Z38 1)⟩,⟨(R u79 Z648 79),Z2388,Z3718,(R u79 Z648 79)⟩,⟨(R u32 Z1191 32),(R u124 (R u84 Z2682 84) 124),Z4116,(R u32 Z1191 32)⟩,⟨(R (R Z1787 u33 33) u36 36),(R u124 (R u121 Z2973 121) 124),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩⟩,⟨⟨Z141,Z2222,Z3439,Z141⟩,⟨(R u79 Z812 79),(R u79 Z2427 79),Z3787,(R u79 Z812 79)⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2798,Z4152,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩,⟨(R u37 Z1913 37),(R u124 Z3099 124),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u65 Z434 65),Z2335,Z3566,(R u65 Z434 65)⟩,⟨(R u92 (R u84 Z1020 84) 92),Z2541,Z3877,(R u92 (R u84 Z1020 84) 92)⟩,⟨(R u26 Z1517 26),Z2842,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u101 Z1995 101),(R (R Z3184 u58 58) u64 64),(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨Z512,Z2365,Z3637,Z512⟩,⟨(R u85 Z1111 85),(R Z2616 u59 59),Z3952,(R u85 Z1111 85)⟩,⟨(R u32 Z1609 32),(R u57 Z2923 57),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u57 Z2067 57),Z3262,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2170,Z3327,(R u65 Z65 65)⟩,⟨Z709,(R Z2404 u15 15),Z3752,Z709⟩,⟨(R u84 Z1214 84),(R u124 (R u84 Z2691 84) 124),Z4123,(R u84 Z1214 84)⟩,⟨(R (R Z1813 u97 97) u100 100),(R u121 Z2978 121),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z2271 u76 76) u100 100),Z3454,(R u84 Z179 84)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z2458 u44 44) u64 64),Z3827,(R (R Z906 u17 17) u20 20)⟩,⟨(R u21 Z1467 21),(R Z2804 u117 117),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z1936 101),(R u57 Z3112 57),(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u26 (R u12 Z462 12) 26),Z2343,Z3574,(R u26 (R u12 Z462 12) 26)⟩,⟨(R u21 Z1050 21),Z2586,Z3882,(R u21 Z1050 21)⟩,⟨Z1546,(R Z2856 u117 117),Z1546,Z1546⟩,⟨Z2011,Z3207,Z2011,Z2011⟩⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z2370,Z3647,(R u27 (R u12 Z522 12) 27)⟩,⟨(R u21 Z1131 21),Z2636,Z3959,(R u21 Z1131 21)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u121 Z2930 121),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨(R u121 Z2093 121),Z3293,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z2195 u44 44) u59 59),Z3337,(R u1 Z91 1)⟩,⟨(R u12 Z790 12),Z2414,Z3760,(R u12 Z790 12)⟩,⟨(R u84 Z1227 84),Z2768,Z4129,(R u84 Z1227 84)⟩,⟨(R u101 Z1891 101),(R u124 (R u121 Z3028 121) 124),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z2304 101),Z3505,(R u79 Z335 79)⟩,⟨(R u27 Z954 27),Z2484,Z3854,(R u27 Z954 27)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z2815,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨Z1958,(R u121 Z3137 121),Z1958,Z1958⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z2348,Z3579,(R u26 (R u12 Z473 12) 26)⟩,⟨(R u85 Z1066 85),Z2591,Z3886,(R u85 Z1066 85)⟩,⟨(R u32 Z1557 32),(R Z2881 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2033 u36 36),(R (R Z3232 u59 59) u64 64),(R Z2033 u36 36),(R Z2033 u36 36)⟩⟩,⟨⟨(R u12 Z566 12),Z2374,Z3666,(R u12 Z566 12)⟩,⟨(R u85 Z1156 85),Z2644,(R (R Z4105 u36 36) u100 100),(R u85 Z1156 85)⟩,⟨(R (R Z1735 u33 33) u36 36),(R u121 Z2935 121),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨(R u121 Z2106 121),(R u124 Z3301 124),(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2335967 ok2335967)
