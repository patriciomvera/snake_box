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
private def s2716604 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277139) (lf 57349) (lf 57349)) (lf 30239724199943) (lf 6375989319) (lf 62129722466349)) (node (node (lf 113809185431687) (lf 117658213859356) (lf 113809185431687) (lf 113809185431687)) (lf 16040452239) (lf 9003002017000365523092) (lf 1007667)) (node (node (lf 6641530511650192507012) (lf 139653010145376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 2039991) (lf 123709890978005) (lf 141304224522429)) (node (lf 8117414157133615890572) (lf 35738289045536) (lf 9445746396616225063072) (lf 3293453))) (node (node (node (lf 9463472261) (lf 3309923) (lf 9463472261) (lf 9463472261)) (lf 1368201) (lf 8781650092566125265038) (lf 1135039063399170220)) (node (node (lf 7674638256168252850312) (lf 138550545711156) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607919) (lf 9076798001593970114710) (lf 2056371)) (node (lf 14429659287) (lf 12819325083) (lf 8265136760400524181660) (lf 141304358985967)) (node (lf 999903581619536014) (lf 116561924366468) (lf 468429893160960036) (lf 3326241))) (node (node (node (lf 2582715319200744800263) (lf 3342715) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 3288703013) (lf 132505178579089) (lf 140203907735759)) (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 6376087635) (lf 16712130775)) (node (lf 17593863946248) (lf 7084401006900703232156) (lf 123710025162959) (lf 141304358969569)) (node (lf 10805813401) (lf 126457663250566) (lf 61029808136231) (lf 3326251))) (node (node (node (lf 9731907717) (lf 100065759117336) (lf 9731907717) (lf 9731907717)) (lf 4228259887) (lf 14295916691) (lf 508967238012370992)) (node (node (lf 83418980732527781374738436) (lf 123159530176596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12685058213) (lf 68725718605853) (lf 17114833147)) (node (lf 1286173) (lf 140200686117047) (lf 53332690051105) (lf 3195139)) (node (lf 1351717) (lf 7315628109) (lf 66528037642341) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (lf 1324114368627269638) (lf 6375989263) (lf 13429788193594314162220)) (node (node (lf 11745222791) (lf 131951865233436) (lf 11745222791) (lf 11745222791)) (lf 62126769446959) (lf 47834326425623) (lf 67076786634802)) (node (node (lf 30238247673863) (lf 139653278580836) (lf 30238247673863) (lf 30238247673863)) (lf 2039989) (lf 121510733455517) (lf 9445872513900345000124)) (node (lf 14966595739) (lf 17248559293) (lf 15504023779) (lf 3293461))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (lf 1908913) (lf 62127843434513) (lf 62129856897103)) (node (node (lf 5570207763) (lf 116560447045686) (lf 5570207763) (lf 5570207763)) (lf 16174686381) (lf 136904298930391) (lf 9224480056518695862450)) (node (lf 14429642899) (lf 139101174472891) (lf 69825498701915) (lf 140204578824383)) (node (lf 35736342732825) (lf 47834057990151) (lf 9003074085041039229092) (lf 3309861))) (node (node (node (lf 11208417415) (lf 100065222246416) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 1080978823360118928) (lf 140203773452463)) (node (node (lf 29139004465171) (lf 138551351017536) (lf 29139004465171) (lf 29139004465171)) (lf 12550840499) (lf 14967087323) (lf 16577781975)) (node (lf 1270046982634954770) (lf 69823350956091) (lf 15101321423) (lf 141304224751857)) (node (lf 10805780625) (lf 745551) (lf 495453140528185382) (lf 3309875))) (node (node (node (lf 9887797121270329483268) (lf 117657945423896) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3154436111) (lf 981902380739747986) (lf 132507192107185)) (node (node (lf 99516339626131) (lf 136353669906516) (lf 99516339626131) (lf 99516339626131)) (lf 34638307581975) (lf 68725987057741) (lf 17114816699)) (node (lf 414348759850450956) (lf 12819325111) (lf 53332622934048) (lf 3293443)) (node (lf 1315079681447600132) (lf 14832771277) (lf 136905372803303) (lf 3244363)))) (node (node (node (node (lf 1089541) (lf 3244383) (lf 1089541) (lf 1089541)) (lf 12282290311) (lf 14966989007) (lf 132507057823917)) (node (node (lf 44533509398537) (lf 100067638165556) (lf 44533509398537) (lf 44533509398537)) (lf 62126769446929) (lf 47834259308566) (lf 2007251)) (node (node (lf 47832446984199) (lf 139653412798566) (lf 47832446984199) (lf 47832446984199)) (lf 1116998272919437464) (lf 123709890928797) (lf 2089087)) (node (lf 14966546583) (lf 46734412128261) (lf 59930162520133) (lf 3293463))) (node (node (node (lf 1543577607) (lf 3260783) (lf 1543577607) (lf 1543577607)) (lf 483373) (lf 62128917192721) (lf 69826438291535)) (node (node (lf 3025491222364862709779) (lf 126456051843126) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12953460881) (lf 123709622493337) (lf 16980549861)) (node (lf 14429905047) (lf 139101174472885) (lf 69825364451415) (lf 9445881521099197104318)) (node (lf 53330676293661) (lf 1468220762757849094) (lf 9003074085041038983332) (lf 3260711))) (node (node (node (lf 1122313) (lf 117657408552976) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 5839167571) (lf 1144046262788145326)) (node (node (lf 46731190542357) (lf 1835104) (lf 46731190542357) (lf 46731190542357)) (lf 12550824083) (lf 14967070875) (lf 9445854497302812360920)) (node (lf 10537361555) (lf 69823216705591) (lf 17114587355) (lf 141304224555201)) (node (lf 15100813457) (lf 1794255) (lf 8781695141208057757862) (lf 3326271))) (node (node (node (lf 95118293082253) (lf 131951596797976) (lf 95118293082253) (lf 95118293082253)) (lf 4058562945784431820814) (lf 50583239802900) (lf 9445818464107210014928)) (node (node (lf 99516339658901) (lf 125358687682646) (lf 99516339658901) (lf 99516339658901)) (lf 34088551759894) (lf 51132995575837) (lf 68727664902236)) (node (lf 103914386186389) (lf 140200551833775) (lf 123710025179297) (lf 3178761)) (node (lf 15369347237) (lf 15906480325) (lf 16175145189) (lf 3178833)))) (node (node (node (node (lf 4630585349) (lf 3342687) (lf 4630585349) (lf 4630585349)) (lf 127005338427527) (lf 16040714439) (lf 139104127590605)) (node (node (lf 6493974569610265067656) (lf 123157382692916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953460911) (lf 8191327264458147414166) (lf 2023635)) (node (node (lf 10268893331) (lf 139654620758136) (lf 10268893331) (lf 10268893331)) (lf 549473243359494170) (lf 139103053717709) (lf 69827176546398)) (node (lf 855771900466610318) (lf 125908377247941) (lf 57731139018789) (lf 3326235))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (lf 1532077) (lf 123709085573265) (lf 13503584176538181550126)) (node (node (lf 12013723795) (lf 1572928) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 1117015867454554264) (lf 16443547829)) (node (lf 13745439023113) (lf 103915996946589) (lf 12913288357382577635406) (lf 141304359002353)) (node (lf 53330676293649) (lf 127007486173319) (lf 57731273252903) (lf 3195179))) (node (node (node (lf 1188963496369373188) (lf 138548129792016) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 15906218125) (lf 5839151123) (lf 62129856716849)) (node (node (lf 29139004465157) (lf 2031736) (lf 29139004465157) (lf 29139004465157)) (lf 3557179428) (lf 53332555817045) (lf 8389615675)) (node (lf 120407060603027) (lf 11732696719070832541742) (lf 17114587343) (lf 9482770504547611443392)) (node (lf 106113677893777) (lf 6241787981) (lf 1908841) (lf 3293509))) (node (node (node (lf 112711552966797) (lf 100066027552796) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 9003002018649834406084) (lf 9445818464106941382832)) (node (node (lf 99516339626117) (lf 125359358771296) (lf 99516339626117) (lf 99516339626117)) (lf 9076653868811560468630) (lf 105181121531399715726983196) (lf 8389492828)) (node (lf 8117288054694580748428) (lf 1581121) (lf 8302034753247350751392) (lf 3326217)) (node (lf 99517413499013) (lf 1695823) (lf 62129722662989) (lf 3293521))))) (node (node (node (node (node (lf 155653) (lf 3293523) (lf 155653) (lf 155653)) (lf 56628540203047) (lf 7449731143) (lf 68726792429645)) (node (node (lf 11745239183) (lf 123155772080156) (lf 11745239183) (lf 11745239183)) (lf 8781505959783715618958) (lf 9003002018649834291348) (lf 811091)) (node (node (lf 1237015) (lf 126459138850916) (lf 1237015) (lf 1237015)) (lf 1581237) (lf 139103322218715) (lf 139104127525053)) (node (lf 10805797015) (lf 4362469408) (lf 1859683) (lf 3178773))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (lf 1908903) (lf 1712209) (lf 1135037413527748780)) (node (node (lf 7674638256168252833928) (lf 139650057355316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849681) (lf 123709622509781) (lf 1859795)) (node (lf 118207768879239) (lf 12550824091) (lf 9298154428528259072156) (lf 141304358953199)) (node (lf 999903581216882830) (lf 125358017388676) (lf 486445941139210276) (lf 3178789))) (node (node (node (lf 11208302727) (lf 83572547584016) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 132506252353681) (lf 140203907735727)) (node (node (lf 15944596496403) (lf 126456722931776) (lf 15944596496403) (lf 15944596496403)) (lf 3691405331) (lf 8255168603) (lf 17114783975)) (node (lf 17593863929864) (lf 9298023808194401697964) (lf 140202833862871) (lf 141304358904033)) (node (lf 10805813393) (lf 126458200121478) (lf 495453140528414790) (lf 3178801))) (node (node (node (lf 10268778629) (lf 105563317338136) (lf 10268778629) (lf 10268778629)) (lf 3288719375) (lf 14698602707) (lf 508966138500743216)) (node (node (lf 83418980840616371454885892) (lf 125358553464916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 9002857884217955877012) (lf 53332555767885) (lf 16980599003)) (node (lf 51129505521685) (lf 12953575599) (lf 53332689952801) (lf 3227907)) (node (lf 29140078338053) (lf 6241755149) (lf 132506789404901) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3293533) (lf 1204357) (lf 1204357)) (lf 12282355879) (lf 7449731087) (lf 13429788191944442740780)) (node (node (lf 13892706439) (lf 136349911810076) (lf 13892706439) (lf 13892706439)) (lf 62125695688721) (lf 52232641372183) (lf 2023669)) (node (node (lf 47830433718279) (lf 131956831289446) (lf 47830433718279) (lf 47830433718279)) (lf 1581209) (lf 139103053766813) (lf 9445872513899808129212)) (node (lf 12819112087) (lf 9445602264933595480224) (lf 15436906723) (lf 3326229))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (lf 1908873) (lf 62128917192781) (lf 62129856897071)) (node (node (lf 1812127763) (lf 117659958689846) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 123709622509721) (lf 16980582645)) (node (lf 118209782145171) (lf 103916399665309) (lf 53332690001999) (lf 9445881521099734106334)) (node (lf 53328528777241) (lf 56630151012359) (lf 8707908163813707907236) (lf 3326245))) (node (node (node (lf 13355901063) (lf 105562780467216) (lf 13355901063) (lf 13355901063)) (lf 11879686285) (lf 1080987069898670224) (lf 131407143362735)) (node (node (lf 46732801122323) (lf 139650862661696) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 16846135515) (lf 16577781943)) (node (lf 1270064574820999186) (lf 35738356211759) (lf 17114603743) (lf 141304224751841)) (node (lf 12953329817) (lf 181425459019852) (lf 131407143297191) (lf 3211583))) (node (node (node (lf 9887797121271134789636) (lf 123155503644696) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449468967) (lf 1744981) (lf 132507191877809)) (node (node (lf 117108525670547) (lf 138552693194836) (lf 117108525670547) (lf 117108525670547)) (lf 34088551858214) (lf 53332555702301) (lf 16846119099)) (node (lf 103914654638235) (lf 140200551866551) (lf 53332622835744) (lf 3318163)) (node (lf 1315106069726666756) (lf 15906513101) (lf 16175145191) (lf 3260747)))) (node (node (node (node (lf 872488965) (lf 3277151) (lf 872488965) (lf 872488965)) (lf 15503646887) (lf 16040730831) (lf 139104396091597)) (node (node (lf 44533509529617) (lf 105565196386356) (lf 44533509529617) (lf 44533509529617)) (lf 11215908654132681342992) (lf 51682885550102) (lf 2007219)) (node (node (lf 10256632912558071889926) (lf 138554572243056) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 4228341811) (lf 139103322218701) (lf 69827243663423)) (node (lf 12819062927) (lf 55531042021381) (lf 59930162520101) (lf 3326231))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (lf 483375) (lf 12396644407632502292496) (lf 69826438291503)) (node (node (lf 10134659219) (lf 131953610063926) (lf 10134659219) (lf 10134659219)) (lf 16174817457) (lf 1117015867454570708) (lf 16980549845)) (node (lf 118209782145159) (lf 106115557073053) (lf 69825364418639) (lf 9445881518900173848766)) (node (lf 35736342700049) (lf 1468229558850871302) (lf 1892455) (lf 3309863))) (node (node (node (lf 13745036271623) (lf 123154966773776) (lf 13745036271623) (lf 13745036271623)) (lf 15906218149) (lf 6107603027) (lf 1974385)) (node (node (lf 29138736029701) (lf 1867876) (lf 29138736029701) (lf 29138736029701)) (lf 837769598330101906) (lf 14698569883) (lf 2056315)) (node (lf 12550643867) (lf 69823216672815) (lf 140202699579599) (lf 141303956250849)) (node (lf 15101075617) (lf 14631420108) (lf 9076843046387410583718) (lf 3350935))) (node (node (node (lf 112710479126669) (lf 138548666662936) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 46734747664404) (lf 9445818464107210014896)) (node (node (lf 117108525703317) (lf 126458199326806) (lf 117108525703317) (lf 117108525703317)) (lf 12282388647) (lf 68725718556701) (lf 8389607532)) (node (lf 103914654638229) (lf 17114325175) (lf 141302345441489) (lf 3211529)) (node (lf 12148056197) (lf 13758931085) (lf 16712081641) (lf 3211601)))) (node (node (node (node (lf 2483200005) (lf 3162467) (lf 2483200005) (lf 2483200005)) (lf 127005875298439) (lf 13893165199) (lf 139104127590573)) (node (node (lf 7674566190327676371080) (lf 125356405981236) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702673) (lf 9076798002144061571222) (lf 2023603)) (node (node (lf 118207768879251) (lf 139654889193596) (lf 118207768879251) (lf 118207768879251)) (lf 12819341499) (lf 121510330736797) (lf 69827176546366)) (node (lf 999887088542466190) (lf 117111747289221) (lf 59930162274341) (lf 3211553))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (lf 1532079) (lf 132505178595473) (lf 140203907735783)) (node (node (lf 12013756563) (lf 116561118134336) (lf 12013756563) (lf 12013756563)) (lf 3691421747) (lf 6376104027) (lf 16443416757)) (node (lf 18143619751945) (lf 139100905971885) (lf 123710025195735) (lf 141304359002337)) (node (lf 10625612834976674545680) (lf 127008023044231) (lf 61029808365639) (lf 3244331))) (node (node (node (lf 84122371432583) (lf 139647641436176) (lf 84122371432583) (lf 84122371432583)) (lf 8707709976289488437388) (lf 12470404365078758055954) (lf 62129722499121)) (node (node (lf 46732801187861) (lf 2064508) (lf 46732801187861) (lf 46732801187861)) (lf 3557179412) (lf 68725987057755) (lf 8523833435)) (node (lf 12550627475) (lf 12953575611) (lf 9371954918371161194702) (lf 9482761497348356702400)) (node (lf 123705863938193) (lf 7315529805) (lf 62129454243941) (lf 3342661))) (node (node (node (lf 918828892453707908) (lf 105563585773596) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452263) (lf 8117540287063797563540) (lf 9445818463007429755056)) (node (node (lf 117108525670533) (lf 126458870415456) (lf 117108525670533) (lf 117108525670533)) (lf 1499317) (lf 105181121531399715726917660) (lf 141304224768237)) (node (lf 8117414157133615939732) (lf 35738356162593) (lf 9445746397716005191840) (lf 3178765)) (node (lf 125906229502117) (lf 5436465223) (lf 62129722662957) (lf 3342673))))) (node (node (node (node (node (lf 155655) (lf 3178845) (lf 155655) (lf 155655)) (lf 56628540137479) (lf 5302181903) (lf 68726792429613)) (node (node (lf 13892722831) (lf 125354795368476) (lf 13892722831) (lf 13892722831)) (lf 1450033) (lf 1761367) (lf 811059)) (node (node (lf 30238247673875) (lf 131956697071716) (lf 30238247673875) (lf 30238247673875)) (lf 12953493657) (lf 123709890977949) (lf 9445872513900345131228)) (node (lf 10805797007) (lf 12953575613) (lf 6913040483) (lf 3227925))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (lf 1450149) (lf 62128917192783) (lf 1957999)) (node (node (lf 1543675923) (lf 105565330604086) (lf 1543675923) (lf 1543675923)) (lf 12953460909) (lf 136903762043093) (lf 1859763)) (node (lf 118209782161559) (lf 9224227824150620029082) (lf 1826911) (lf 141304358887647)) (node (lf 1318945) (lf 1630279) (lf 130307497435301) (lf 3195173))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (lf 3020201997) (lf 1080987069898670284) (lf 132507191861423)) (node (node (lf 29138736029715) (lf 131954281152576) (lf 29138736029715) (lf 29138736029715)) (lf 11289668611578937106450) (lf 6376087579) (lf 17114783959)) (node (lf 14563877013) (lf 1564735) (lf 15101321431) (lf 141304358904001)) (node (lf 12953329821) (lf 647245) (lf 495453140528414758) (lf 3211569))) (node (node (node (lf 10268844169) (lf 1245208) (lf 10268844169) (lf 10268844169)) (lf 7449485359) (lf 14430134419) (lf 141303419363565)) (node (node (lf 86321931657363) (lf 126458065109076) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 68725987057749) (lf 16980598971)) (node (lf 144131132739452940) (lf 140200686117039) (lf 53332555735073) (lf 3252619)) (node (lf 55528894341157) (lf 3984911095072614285324) (lf 136904835916005) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3342685) (lf 1204359) (lf 1204359)) (lf 11745419399) (lf 4058707078566841466894) (lf 139104396091621)) (node (node (lf 927837190414786694) (lf 138548935098396) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416605713) (lf 51682885648454) (lf 2056437)) (node (node (lf 47832447000599) (lf 136354877866086) (lf 47832447000599) (lf 47832447000599)) (lf 2040001) (lf 123709890928845) (lf 9335178535360133824700)) (node (lf 14966595735) (lf 1613893) (lf 1876069) (lf 3162391))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (lf 1044931881714614408) (lf 53331750395921) (lf 69826572574799)) (node (node (lf 3422740499) (lf 123157516910646) (lf 3422740499) (lf 3422740499)) (lf 132504104607917) (lf 136903762043033) (lf 16712114405)) (node (lf 12282159239) (lf 139100906021045) (lf 69825498701911) (lf 9445881521099734106302)) (node (lf 35736342732817) (lf 56630687883271) (lf 9003056068993060733092) (lf 3211559))) (node (node (node (lf 13356032135) (lf 1179664) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 1080987069898653840) (lf 140203773255855)) (node (node (lf 15944596496389) (lf 1736788) (lf 15944596496389) (lf 15944596496389)) (lf 12550856883) (lf 14967070931) (lf 16577650871)) (node (lf 1270064576834273307) (lf 69823350956087) (lf 140202699612375) (lf 141304224686305)) (node (lf 15100813465) (lf 1695949) (lf 9076870068535266394310) (lf 3277119))) (node (node (node (lf 86321394720901) (lf 125354526933016) (lf 86321394720901) (lf 86321394720901)) (lf 4228243471) (lf 51132995510293) (lf 132507057856721)) (node (node (lf 117110136283283) (lf 139652204838996) (lf 117110136283283) (lf 117110136283283)) (lf 34088551858198) (lf 68725987057693) (lf 2072701)) (node (lf 121506840682651) (lf 17114325179) (lf 53332488618016) (lf 3326211)) (node (lf 12148121765) (lf 14027432077) (lf 16712016103) (lf 3293515)))) (node (node (node (node (lf 1409359877) (lf 3293535) (lf 1409359877) (lf 1409359877)) (lf 15503515783) (lf 14027448463) (lf 139104396091565)) (node (node (lf 2951623176328392572936) (lf 1474612) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11216124835161333678124) (lf 122609976533143) (lf 2056439)) (node (node (lf 10256777027746147745798) (lf 139654083887216) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 4228341787) (lf 123709890863261) (lf 69827243532351)) (node (lf 14966841499) (lf 1459212463857246212) (lf 55531981545509) (lf 3244315))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (lf 163831125229612) (lf 12396716465226540220432) (lf 13503521126143398363182)) (node (node (lf 10403094675) (lf 138550679928886) (lf 10403094675) (lf 10403094675)) (lf 16174686353) (lf 1117012018962530456) (lf 16980549813)) (node (lf 1253401) (lf 139101174472877) (lf 12913153249393756520526) (lf 9408965512754617893054)) (node (lf 53328528744465) (lf 127008023109831) (lf 61029942616135) (lf 3326247))) (node (node (node (lf 13745036271621) (lf 125353990062096) (lf 13745036271621) (lf 13745036271621)) (lf 12684992653) (lf 5704933395) (lf 62129856946257)) (node (node (lf 46730922074117) (lf 1884262) (lf 46730922074117) (lf 46730922074117)) (lf 1482805) (lf 9224371956933029675162) (lf 8523849851)) (node (lf 14698127515) (lf 11732417495893935570990) (lf 14967038159) (lf 141303419248833)) (node (lf 88521223381137) (lf 1679437) (lf 9076870068535266164902) (lf 3178821))) (node (node (node (lf 95118293049477) (lf 139648178307096) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 50583239688212) (lf 8892402629997261095088)) (node (node (lf 117108257235077) (lf 138552827412566) (lf 117108257235077) (lf 117108257235077)) (lf 12819292327) (lf 68725718491165) (lf 8389607516)) (node (lf 103914386137229) (lf 17114325167) (lf 141302345441441) (lf 3227913)) (node (lf 15369412773) (lf 15906611405) (lf 1941613) (lf 3244369)))) (node (node (node (node (lf 4630683653) (lf 3195235) (lf 4630683653) (lf 4630683653)) (lf 1035927981531652230) (lf 16040845519) (lf 139104127393965)) (node (node (lf 7674638247921714299016) (lf 126455917625396) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16174686383) (lf 9076770979996205891734) (lf 2056419)) (node (lf 10268893319) (lf 12685107355) (lf 139103053717661) (lf 69827176415294)) (node (lf 999903581619568790) (lf 125907840311429) (lf 486445941139456068) (lf 3244321))) (node (node (node (lf 4764917767) (lf 3277179) (lf 4764917767) (lf 4764917767)) (lf 12483674284) (lf 132506252353741) (lf 132507192058063)) (node (node (lf 14161240211) (lf 117660629778496) (lf 14161240211) (lf 14161240211)) (lf 3959857203) (lf 6241869907) (lf 17114800375)) (node (lf 17593863946260) (lf 139100905971869) (lf 140202833862875) (lf 141304359002305)) (node (lf 10625756950164750401552) (lf 126458200178887) (lf 61029808365607) (lf 3260715))) (node (node (node (lf 9731907719) (lf 85772107743256) (lf 9731907719) (lf 9731907719)) (lf 1433647) (lf 14430150867) (lf 508967238281003088)) (node (node (lf 46732801122309) (lf 2080894) (lf 46732801122309) (lf 46732801122309)) (lf 29140413874196) (lf 53332555816989) (lf 8523833403)) (node (lf 14698373275) (lf 140200686117051) (lf 1843297) (lf 3162371)) (node (lf 123708011454621) (lf 6241755205) (lf 66527500755045) (lf 3211591))) (node (node (node (lf 9731956871) (lf 1277980) (lf 9731956871) (lf 9731956871)) (lf 12819226767) (lf 9003002018649834406036) (lf 1007715)) (node (node (lf 117110136348821) (lf 131956428636256) (lf 117110136348821) (lf 117110136348821)) (lf 1581239) (lf 105181121517887267174711324) (lf 139105067180221)) (node (lf 8117414157133615939724) (lf 4362584112) (lf 9445746397716005126304) (lf 3244301)) (node (lf 1026919682631049348) (lf 6376005711) (lf 68727060930637) (lf 3162451))))) (node (node (node (node (node (lf 141838207991812) (lf 3244381) (lf 141838207991812) (lf 141838207991812)) (lf 1324087980348203014) (lf 7449862223) (lf 13429734148748914294828)) (node (node (lf 113811198713999) (lf 126454307012636) (lf 113811198713999) (lf 113811198713999)) (lf 35737416622097) (lf 52232641470535) (lf 679987)) (node (node (lf 47830433718291) (lf 138553766936676) (lf 47830433718291) (lf 47830433718291)) (lf 1482905) (lf 139103053766869) (lf 9445872513900345131196)) (node (lf 12819112091) (lf 12953559217) (lf 194620404039779) (lf 3277077))) (node (node (node (lf 11074183301) (lf 3244397) (lf 11074183301) (lf 11074183301)) (lf 1908901) (lf 53331750412305) (lf 69826572574823)) (node (node (lf 3422724115) (lf 1490998) (lf 3422724115) (lf 3422724115)) (lf 11879686289) (lf 119311441764505) (lf 1728691)) (node (lf 12282159251) (lf 106115557187741) (lf 53332690034775) (lf 141304358887615)) (node (lf 18143888220177) (lf 56630687948871) (lf 9003074085041039229124) (lf 3227941))) (node (node (node (lf 13355835527) (lf 98965710602256) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 1008921229322190992) (lf 140203773452495)) (node (node (lf 46730922074131) (lf 136352327729216) (lf 46730922074131) (lf 46730922074131)) (lf 12282405043) (lf 4501428942933745877018) (lf 17114783927)) (node (lf 7969714099905612644488) (lf 35738356244535) (lf 140202833862863) (lf 141304358772929)) (node (lf 15100813469) (lf 745549) (lf 468430992672604198) (lf 3260721))) (node (node (node (lf 1155085) (lf 116558433779736) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 14698569875) (lf 132507192107217)) (node (node (lf 117108257235091) (lf 131955623329876) (lf 117108257235091) (lf 117108257235091)) (lf 34638307680295) (lf 53332555767837) (lf 17114816731)) (node (lf 414348759850500108) (lf 17114341567) (lf 53332622934096) (lf 3260675)) (node (lf 55528894275589) (lf 14027432133) (lf 15638257893) (lf 3195211)))) (node (node (node (node (lf 9798992004) (lf 3211615) (lf 9798992004) (lf 9798992004)) (lf 15503581351) (lf 14027448519) (lf 132507057823949)) (node (node (lf 26940249612301) (lf 139648446742556) (lf 26940249612301) (lf 26940249612301)) (lf 62126769446957) (lf 51682885648406) (lf 2007267)) (node (node (lf 47832446984211) (lf 138553901154406) (lf 47832446984211) (lf 47832446984211)) (lf 2039961) (lf 139103322218709) (lf 9445872510601273245884)) (node (lf 10403111055) (lf 55531042086981) (lf 57731139264581) (lf 3277079))) (node (node (node (lf 1006706695) (lf 3244399) (lf 1006706695) (lf 1006706695)) (lf 385069) (lf 62127843418129) (lf 69826572574767)) (node (node (lf 5570224147) (lf 125356540198966) (lf 5570224147) (lf 5570224147)) (lf 132503030833297) (lf 136904298930389) (lf 16712114389)) (node (lf 14429642887) (lf 139100906021021) (lf 69825498701903) (lf 9445881521099733975230)) (node (lf 53328528777233) (lf 1468229559387799623) (lf 9003074083391570215076) (lf 3227943))) (node (node (node (lf 7305658333200028598407) (lf 116557896908816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992677) (lf 1728595) (lf 1080995317645164718)) (node (node (lf 29139004497941) (lf 1753174) (lf 29139004497941) (lf 29139004497941)) (lf 12282388627) (lf 16846151899) (lf 2039929)) (node (lf 1270064576834265106) (lf 69823350956079) (lf 14967070935) (lf 141304224686273)) (node (lf 12953329809) (lf 1794253) (lf 9076870068535266394278) (lf 3309887))) (node (node (node (lf 95117487743109) (lf 126454038577176) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 50583239802948) (lf 132507057660081)) (node (node (lf 86321931657349) (lf 123159664394326) (lf 86321931657349) (lf 86321931657349)) (lf 30239925518358) (lf 68725718556749) (lf 68727732019293)) (node (lf 86322065875085) (lf 12819292335) (lf 141302345490649) (lf 3350935)) (node (lf 11611185285) (lf 14832738501) (lf 136905372803301) (lf 3342667)))) (node (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (lf 127005875364007) (lf 14966972615) (lf 132507057627309)) (node (node (lf 2951695233922430500872) (lf 116560312827956) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11216124826914795126800) (lf 9076798002144061571270) (lf 2023651)) (node (node (lf 10256777044238822162438) (lf 138555109113976) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 8254906427) (lf 139103322218653) (lf 69826438225983)) (node (lf 12819030159) (lf 1459221259950268420) (lf 59930430971973) (lf 3293467))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (lf 1433773) (lf 132506252353743) (lf 13503584177088541343790)) (node (node (lf 12013707411) (lf 139650191573046) (lf 12013707411) (lf 12013707411)) (lf 132504104607889) (lf 1117015867454570648) (lf 16443547861)) (node (lf 18143619768341) (lf 139101174472861) (lf 12913288357932669026382) (lf 141304359002361)) (node (lf 53330676293657) (lf 118211393151111) (lf 61029942616103) (lf 3162411))) (node (node (node (lf 1188959098322862084) (lf 131951059927056) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 15906349229) (lf 6107619411) (lf 62129856946225)) (node (node (lf 46732801155093) (lf 1966192) (lf 46732801155093) (lf 46732801155093)) (lf 29140480991253) (lf 1810525) (lf 8389615707)) (node (lf 102814874558611) (lf 11732696719620923932718) (lf 17114587351) (lf 9482770506747171700928)) (node (lf 123705863938201) (lf 5436448837) (lf 9076870067985174806694) (lf 3227973))) (node (node (node (lf 112710479093893) (lf 98966515908636) (lf 112710479093893) (lf 112710479093893)) (lf 16040468655) (lf 117112149942421) (lf 9445818464107209818288)) (node (node (lf 117110136316053) (lf 139652339056726) (lf 117110136316053) (lf 117110136316053)) (lf 16577388711) (lf 105180088500219139439820828) (lf 68727664902236)) (node (lf 6936696433977169445004) (lf 9371810785588751548590) (lf 9445746397716005191888) (lf 3293449)) (node (lf 15369281669) (lf 15906480269) (lf 68727060930661) (lf 3260753)))) (node (node (node (node (lf 4630814725) (lf 3228003) (lf 4630814725) (lf 4630814725)) (lf 1450151) (lf 16040714383) (lf 1080994217999302828)) (node (node (lf 7674638256168252850316) (lf 131953475846196) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783057) (lf 9076798002144061472918) (lf 2056403)) (node (lf 12282175639) (lf 16845873339) (lf 139103053652125) (lf 69826371108926)) (node (lf 999903581619568782) (lf 125908377182341) (lf 486445941139456036) (lf 3293473))) (node (node (node (lf 4765048839) (lf 3309947) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 123709085556881) (lf 132507192058031)) (node (node (lf 7748434236364146507923) (lf 123158187999296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187603) (lf 8255152219) (lf 16712130791)) (node (lf 13745371906056) (lf 139100905906333) (lf 15101321435) (lf 141304358969585)) (node (lf 10625756967207516209168) (lf 117661570228358) (lf 56631493189671) (lf 3309867))) (node (node (node (lf 10268778631) (lf 98966247473176) (lf 10268778631) (lf 10268778631)) (lf 3288719399) (lf 14698586323) (lf 508967238281003056)) (node (node (lf 83417800140907063963435012) (lf 117661971955796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557064724) (lf 68725718605909) (lf 13946306041455445753914)) (node (lf 981886983818403986) (lf 12953575607) (lf 53332690051153) (lf 3187075)) (node (lf 123708011454617) (lf 7315497029) (lf 66528037642343) (lf 3227975))) (node (node (node (lf 96216999387271) (lf 116558702215196) (lf 96216999387271) (lf 96216999387271)) (lf 16040583343) (lf 9002984002601856041108) (lf 1007699)) (node (node (lf 117110136283269) (lf 138553498501216) (lf 117110136283269) (lf 117110136283269)) (lf 1499289) (lf 105181121531399715324264476) (lf 141304224653501)) (node (lf 8117414155484147122316) (lf 4362584096) (lf 9445746397715736690848) (lf 3260685)) (node (lf 1368103) (lf 7449747535) (lf 68727060930605) (lf 3227987))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24761d3852b0919 0x247e45885df1165 0x123a490c6d50e39 0x19fc237492388a2) (w 0xd9411e49258de2 0x19fc38e492786ba 0x24ae3a385809253 0x1c2e387868d0e15)) (q (w 0xaec387c0d705b5 0x1b142a98496925b 0x24c606b813c925f 0x16ae2d5868f0b61) (w 0x1d7c2d8c7a303d5 0x173a499c0070eba 0x4f234dc69b0d4a 0x189c38d4935821a))) (q (q (w 0x7d40f6861e926f 0x1a9c23b83f105c6 0x1a6434f872a88ef 0x183401483a29273) (w 0x1b8c382847908fa 0xbb249dc45f0d66 0x14fc1e9493d8d02 0x123a4a0c549127f)) (q (w 0x3ac00749438d0e 0x120c348847a928b 0x120e34f847c88f7 0xbb24a3c6b30e0a) (w 0x1b8438249498576 0x11c24a6c6b31297 0x1b1424d494f88a2 0x3a4a9c12112a3)))) (q (q (q (w 0x255e08c8955823a 0x126624c8699093d 0x1a1c24fc0cf05b5 0x9e417a821c92b3) (w 0xbd641987b084f3 0x1ec635587371295 0x227c450860d1135 0x23fc0e988c89297)) (q (w 0xd6c1b1823c92b7 0x25762c285c286b7 0x257e370873d0e11 0x25324b0c0f708f9) (w 0x232c46288c10c1a 0x1f9a4b1c8bb1192 0x1b8438449659076 0xcc435a895e92cf))) (q (q (w 0x25ae35586d092d3 0x51a4b6c7470af5 0xdd411e496f839a 0x234425888cc92e3) (w 0x25d62ef866092e7 0x25de46884ab119d 0x12324bcc3670e5d 0xd7c45b497b8d06)) (q (w 0xbfc452435f86ce 0xbf4431497d8616 0x26064be886112ff 0x126a4c1c6d50e31) (w 0x19fc38c49858a8a 0x218a4c4c48d130f 0x11ca4c5c3070606 0x1b5438d498d88a2))))) (q (q (q (q (w 0x26463708706931f 0x1c724b0c6bb12c1 0x265636a8993869a 0x259a4cbc215009d) (w 0x177447c49998e76 0x21dc07b887e9337 0xa96152823c933b 0xbaa4cfc2bb05b9)) (q (w 0x66a134c26d04d2 0xd141c049a18382 0x135c2fa870c9347 0xaf438c8358934b) (w 0x183438549a78d02 0x1dae3b587909353 0x1e4635586b311d1 0x26ae183830b1125))) (q (q (w 0x26b635a86b3112d 0xf2c3df88170fd9 0x190c11e49af846a 0x26ce076800e9363) (w 0x102e202840b1311 0x1f0611a876f0f81 0x6824dac45d08f9 0x1ad438449b786ce)) (q (w 0x1b9411e49b9867a 0x254e2ab89529377 0x267407880f3112d 0x2676313871e81e3) (w 0x26f628e86b308f9 0x14244dfc51b07a5 0xc1c17f88909383 0x271617f88789387)))) (q (q (q (w 0x1c223c9c76f0f25 0x184c38549c78d22 0x178443649c98a3e 0x54405f49cb90e2) (w 0x3ac4e7c2cf139b 0xdae1b5823c93a3 0x274e17186a70901 0x1c724eac5450931)) (q (w 0x1b8c26a49d78db6 0x276e289857693b3 0x11ca4eec50b07a5 0x1efc11a49df8d0e) (w 0x7342a5857e8f7f 0x278e28b89b893c3 0xf4a4f2c1550335 0x1a4c38249e787de))) (q (q (w 0x119c0ac84d493d3 0x119e154867a82b3 0x152c4db49eb8c2a 0x24a424749b783a6) (w 0x27be1da88ce93db 0x1bd24f8c30d1171 0x155c46e49f389da 0x27de18088a693eb)) (q (w 0x26ce44a80ff1365 0x27e607a80e7001d 0x1bd24fdc39f08fd 0xd3417549fd8daa) (w 0x3bc072800e93ff 0x280e1f886209403 0x66420b84d10ab5 0x1bac35444d18342)))))) (q (q (q (q (q (w 0x281634382da8ab7 0x18d41e589651059 0x264a504c34f140f 0x1b8439549938d02) (w 0x283641b87629417 0x169c2d682530c41 0xcb419d823c941f 0x1c50687e89423)) (q (w 0xaec16c4a0d8796 0x285641b87e89427 0x123250bc67d0b3d 0x142c26a4a198a5a) (w 0xd341c04a1b82aa 0x287e34282ea943b 0x8f2510c2bb05d5 0x2772511c32f067e))) (q (q (w 0xc841bb49dd8a3e 0x1db21bbc1a10336 0x1a0c2ce476d8ede 0x3a4007476f88de) (w 0xb343544a2581f2 0x28a6228848c944f 0x2882515c6d50de1 0x1b8c3544a2d869a)) (q (w 0x139c06d8470945f 0x28ce2ab872a9463 0xefa51ac1b70ad1 0x17dc4594a37882e) (w 0x139437a4a39915e 0x28f615d82da9477 0x19cc207861707a5 0x93433846178cf2)))) (q (q (q (w 0x12943684a3f8cf2 0x6dc1bf4a418d5e 0x19c451f86229487 0x291e374823c948b) (w 0x14b4524c10d0925 0x29362ff86f29497 0xd6a527c6570de5 0x10c42b54a518666)) (q (w 0x2956068887694a7 0x1bc252bc4230ad9 0x1eec11a4a598bea 0x1c3b187650f77) (w 0x1d943b1800694b7 0x1d9635685a68ec7 0x297616e868708e1 0x19cc33c83eb0c45))) (q (q (w 0x29860a9819c94bf 0x298e46985f711ad 0x20d22adc4630ab5 0xc2444a4a658f82) (w 0x29a627289fc94cf 0x229a535c3df0de1 0x30423a4a6d8426 0x29c6107823c94df)) (q (w 0x5f2539c3450e35 0x35c4cf4a7582a6 0x29e61c988d294ef 0xe8253dc5f70de1) (w 0xe342d64a7d87e2 0x1a0416d4a7f83c2 0x2a0e37a80d71503 0x35c542ca3d114d))))) (q (q (q (q (w 0x11c433f86f0950f 0x2a2e33e859c9513 0x8f23f4c7e90795 0x1bd2546c3390656) (w 0x2a462378a8f8cfe 0x1544549c15509a9 0x35c16e4a958dce 0x295606b8a54952f)) (q (w 0x96a05dc0bb05a5 0x1dc402b4a9980e2 0x2a6e003875d0ebe 0xf4a54ec4311099) (w 0x1b40c04a9f8a9e 0x2a8e0a983249543 0x21ea552c61b0b51 0x1c72553c1b70356))) (q (q (w 0x1d740034aa98d02 0x5440ce475d8ebe 0x2aae27384708ebf 0x1242556c4e70ad1) (w 0x14b45144aaf821a 0x2ace08184929563 0x2ad627280d7129d 0x11ba55bc451155d)) (q (w 0x5541e94ab9871a 0x2af6370872c9577 0x299255fc34505e1 0x1c7413786350692) (w 0x103c1df4ac18e32 0x2b1615d82ee9587 0x2b1e06084d708f9 0x1464564c50707a5)))) (q (q (q (w 0x2b36230800e9597 0x2b3e248868705dd 0x1242568c39f0b59 0x5ac0d14ad38d0e) (w 0x2b5e0e2818095ab 0x50a56cc3730e69 0x5440bd4adb81a6 0x2b7e038809e95bb)) (q (w 0xb6c570c6810de9 0x2b960868ace95c7 0x2732573c2af013d 0x11844e849cd81d6) (w 0x2ba61b6873493a3 0x26405080730889 0x1d2433c4aeb83aa 0x2bbe28e847c95db))) (q (q (w 0xb6a578c15502f5 0x299431a4af381b6 0x2bde22e849a95eb 0x203a24ac495146d) (w 0x14e44b2c3cb12ca 0x2be618e8342946f 0x1242574c6e915d1 0xa444244afb8206)) (q (w 0x2bfe33f848c95fb 0x6840ce841b1575 0x117423f4b019282 0x2c160d483829607) (w 0x2c1e33c83eb0ce5 0x2c2624886830b85 0x282585c0d110f1 0x189c38c4b0d8106))))))) (q (q (q (q (q (q (w 0x2c462798470961f 0x125a589c0710301 0x14ec24b4b158a82 0x4ac0074b1788c6) (w 0xc9c199823c8257 0x2c6631d889e864f 0x194258dc54b0e5d 0x18cc4d74b1d8832)) (q (w 0x1a0c2e34b1f8c62 0x2c8e2c485ce9643 0x15fa592c67d0b85 0x15142bf4b27886e) (w 0x10dc2a0857e9653 0x2cb62fb86f29657 0x1242597c0830505 0x128c57b4b219642))) (q (q (w 0x2cce0a9817a9663 0x174a59ac60d0e0d 0x2240d04b37808a 0x1ee1fb807a8113) (w 0x12623b6c76d000d 0x20c0d04b398a86 0xdae1b8836a9677 0x171259ec4f30df1)) (q (w 0x150c4a84b3f8b0a 0x2d0e313865e9683 0x1cb25a2c5850b8d 0x143c23e4b47948e) (w 0xcd4194823c9693 0x2d2e06d8b108653 0x291a5a6c5890b99 0x2d3e399872f0c86)))) (q (q (q (w 0xe5c1e58a150fad 0x2d462fb85fd142b 0x1cba2d7c69d0b5d 0x2d4e523823d06da) (w 0x1cc639886950e65 0x2ea399c6c11481 0x1ac455240bb8646 0x290635b8ad08647)) (q (w 0x102a552c1c71601 0xaec4d3440b8a66 0x1da63b48006934f 0x1a3b0c761000d) (w 0x1edc11a40078ece 0x1ede3dc82348ecf 0xb1211ac7bd0469 0x1f941e542c58f92))) (q (q (w 0x1ef63f383ca8f73 0xf2a3e4c7eb0795 0x1fbc1e547e58fda 0x1f9e401845a8797) (w 0x116a3f5c7ff08b5 0x1ff422d47ed9002 0x1fbe40f858688b7 0x161a3fec8230b0d)) (q (w 0x20842c347ff903a 0x161e40d85869003 0x1b7a401c83d0dbd 0x20fc36f481b9082) (w 0x1e3641c878c8dbf 0x1ee23b3c8390ecd 0x20e422d47b99072 0x161e41c858688b7))))) (q (q (q (q (w 0x1d823d2c83b0f49 0x20ec3db47619076 0x1ef641d87bc8f6f 0x1dd23ffc83b0ffd) (w 0x20dc3c24775906e 0x1e9e41b87a68f0b 0x1f5a3d7c8370f5d 0x20dc3ef47d7906e)) (q (w 0x1fae41b87ea8fbf 0x20c23f7c8370fdd 0x20cc3bf481d9066 0x1f1e41987c68eff) (w 0x1a3fbc8330fed 0x20cc11a40079066 0x1f2641987c8846b 0x1e023bbc8170eed))) (q (q (w 0x205c3c44781902e 0x1e5e40b87968f13 0x1f623cfc8170f3d 0x205c3f047d9902e) (w 0x1fe640b87f88fc3 0x2052405c8171015 0x205c3b44815902e 0x1f9640b87e48ed3)) (q (w 0x1f423f3c8170fcd 0x1f4c3d547d18fa6 0x1e663e987988f57 0x1de23dac7d30f69) (w 0x1f4c3c547798fa6 0x1e863e987a08f17 0x11da3e9c3cf1275 0x1a1416e44778d22)))) (q (q (q (w 0xafc15e8a5a902f 0x84c36585d2903f 0x1b9415483409043 0x183438587050cf6) (w 0xf4a411c5f10d62 0x1c22418c53d0a8e 0x20de30f883384ae 0x11ec41cc3f10d3e)) (q (w 0x143c4a386b308fa 0x17ac31d86729077 0x20fe1488380907b 0x210645785e11165) (w 0x244a49dc5e111a5 0x242a568c9070bc2 0x1c12580c5dd0bc2 0x10dc2bb4837906e))) (q (q (w 0x11e41f8883696ab 0x1acc4a686e116af 0x17ac34d4b598a1e 0x84c2e74b5b8c76) (w 0x189438d4b5d8c76 0x2d7e34e86d30bae 0x28325b0c7d50729 0xb6a5b1c45508a6)) (q (w 0x9344dd49df93be 0x1cba4ddc70b0e12 0x189432f4b658dc2 0xa7c11e4b678bea) (w 0x4143b142ab8556 0x275e29489d696d3 0x2dae212842b0795 0x2dac5b6c6db0e31)))))) (q (q (q (q (q (w 0x2dc62fc865c96df 0x198a5b6c52916d9 0x2a8a4d2c56d134a 0xb0452d4b738592) (w 0x153c2318a1a96eb 0x4a405f4a1b8dc6 0x5441658b7788ca 0x1c3c74b7981d2)) (q (w 0x182a5bec11716f7 0xbb25bfc7e51052 0x2e0e0828b818586 0x13645c2c5290ad1) (w 0x1b142ab8b64970f 0x2e2e3628b649713 0xbb25c6c54d07a5 0x1b943844b8f8d0e))) (q (q (w 0x155c1b38b8a9723 0x1c3c34b938e7a 0x2e1626e8b848f0f 0x2e5642581c310f5) (w 0x1ad428e80fd08f9 0x2e661fa8708972f 0x1da254fc555153d 0x189c2e14b9b8186)) (q (w 0x166c3314b9d8b0a 0x2e8634082ea973f 0xe2a5d1c73d16c9 0x1c404c4ba586ce) (w 0x10ac2b64ba780fa 0x2eae203865c9753 0x15b25b4c10916d1 0x1b545964bad89ca)))) (q (q (q (w 0x238e47588e3175f 0x2ec61ab82350f99 0xe8a5d9c3450715 0x12041f98bb5804a) (w 0x2ede35d80fd0302 0x1cd25dcc6d90de9 0x4bc0074bbb8d8a 0x4cc0954bbd8252)) (q (w 0x984132871a8257 0x984132871e8267 0x2f0639e8990977f 0x98412f8ba10265) (w 0x2e963a28ba49743 0x1fc621a87b90fe1 0x1f6a304c2430c11 0x2f0e00e83950eda))) (q (q (w 0x282a5e2c36f165d 0xdcc5b24bc78e72 0x98412f82f09793 0x180c1c7876e9797) (w 0x38e3c380e28edf 0x232a3c3c1c51749 0xf42e34ba58aae 0x99412f8b3e979b)) (q (w 0x2f462c2859e979f 0x11c423a838f16c5 0x100420385c297a7 0x2f3601d8bcc97ab) (w 0x246a5ebc3db0c11 0x18ec33c4bd98aae 0x2f762c2859c97b7 0x2f7e1e483c70869))))) (q (q (q (q (w 0x22d4452874f1165 0xf741f085a297c3 0x31c06184fc8b47 0x1fa43e487631012) (w 0xb8c350870897c7 0x2f9e3e0882a97cb 0x1b7438e46098c12 0x1cf44624be98692)) (q (w 0x1d3c48a4beb8e72 0x246a5f6cbeb1196 0x2fb448988c90e8a 0x2fbe1f0859c97db) (w 0x1cc25f2c6b517c9 0x16145e64bf18c76 0x2fd622e848097e7 0x14bc2b583ff0e31))) (q (q (w 0x2fe61a4837e97ef 0x1bbc5fdc5930d11 0x2ff654586f28ddf 0xbe25ffc557116d) (w 0x90c37c4c01842e 0x1cd431d875a9807 0x3f42404c058e5e 0xd1438e4c0788ba)) (q (w 0x302e09882f89813 0x30361d285250931 0x25e648d8bd912f1 0x282a607c6dd0e35) (w 0x18544c84c118c82 0x305635a833b1827 0x1082539c62514e5 0x21421d863d076a)))) (q (q (q (w 0x147442c4c178aaa 0x1ce44b34859908a 0x249260cc6b512cf 0xe2a60dc3d707b6) (w 0xd9c0e28b4f055a 0x85c2e74c1d8e8a 0x1ce460a4c1f8c7e 0x308e3e683589843)) (q (w 0x1cba612c69d0e69 0x1b8439c8c1506d6 0x30a622e84a0984f 0x1c32615c45308dd) (w 0x264c1764c2d8dca 0x1d144938b4e9327 0xa844938b46985f 0x1cc25a3c745055a))) (q (q (w 0x73c1c54c3186ce 0x189438c42b7856e 0x173413d823c9867 0x185434e86e50ba6) (w 0xe8a61ac70b0e12 0x30de23e847f07de 0x1bc261cc6e50e0d 0x2d4a61dc46f0b2e)) (q (w 0x30545c58a0b04fe 0x30f631f85d4982b 0x8f450886150e0d 0x11f44f3847e987f) (w 0x31061ba8b4e93cf 0x310e29785290fc9 0x311629785290fd1 0x11f229cc4bb0a71)))))))) (q (q (q (q (q (q (q (w 0x1cca623c45d094a 0x1cdc4c84c498e7e 0x313620784449897 0x15b2627c4e50ad1) (w 0x13b42b44c51885a 0xab4150823c98a7 0x315636b86f0855b 0x193a4c9c34d1325)) (q (w 0x2e2c5058c5784fe 0x312e5cc8c4a9717 0x291262cc465001d 0x14644a64a458c82) (w 0x20c04f4c5b8c26 0xdd43964c5d8546 0x1f404c4c5f8c86 0x1af439f86d098c3))) (q (q (w 0x3196209865098c7 0x8f2633cbcf0701 0xe8a634c2a9053a 0x2f542b54c6b87e2) (w 0x31b601f83b097ab 0x181c1cb87d91051 0x180c1c789248fb3 0x31c6028822c98df)) (q (w 0xbaa639c21d0459 0xbba63ac34b0406 0x1da45b48c77840a 0x170a63cc7bf0f76) (w 0x2f5463dc3ff07f6 0x31f6030800e97ab 0xae43444c7f80ba 0x284010809e9903)))) (q (q (q (w 0x320e14683828043 0x2d72642c54d092d 0x35423a4b5d8bd6 0x10641e04c878726) (w 0x322e28083d29913 0x12c24a4c8d8a1a 0x1c3c78112892b 0x32460888208991f)) (q (w 0x260a649c1b11559 0x1b1c55e4c958c4e 0x32663a68704992f 0x11ea64dc5250919) (w 0x18343824c9d8a1e 0x1b0c31d8b46993f 0x12ac0908984968f 0x32862fa85aa930b))) (q (q (w 0x2af2021c043166d 0x105c1e04b378e7a 0x1b5461d4ca38936 0x1d743ea83969877) (w 0x18440fd85a8994b 0x32a62c485a8994f 0x257a655c45d0939 0x1c62656c3370a3a)) (q (w 0x102c2064caf8c5a 0x32ce2fa865c9963 0x1c2a4dac4a31369 0xa443304cb58a1e) (w 0x16142ed859e996f 0x6340c881789973 0x136c2938568831b 0x300e60183828323))))) (q (q (q (q (w 0xbb45c1820316e9 0x13042384b7585e2 0x16243544cbb8976 0x11e4014847c997b) (w 0x4f2660c6af197f 0x4f2661c1ab019e 0x139c23a4cc5836e 0x293c38d4cc781a2)) (q (w 0x33262968c92949f 0x682665c6430e61 0x333e3988ccd8502 0x15f24b0c4b112c1) (w 0x18ec39544438886 0x129c4a94cd18d86 0x151c3984cd388ba 0x68266bc64119ab))) (q (q (w 0x1b2424e4cd9882a 0x337619b870a99b7 0x120266fc3370e11 0x156439845a58b4a) (w 0x14743864ce18c82 0xcd43834ce38d66 0x339630d86b10dc2 0x278a673c7a703d5)) (q (w 0x1acc5a44ce98dc2 0x33b630c870c99d7 0x2c6a677c6e118bd 0x1d2c35e86e106ea) (w 0x1b04252849a99e3 0x11f41f7847e99e7 0x33de1da892e99eb 0x17a635f85e90da1)))) (q (q (q (w 0x1afe24b804b0935 0x126267cc3f10c3d 0x1afa67dc12f076e 0x33f6360845d094a) (w 0x173410c841d0ca1 0x4bc2504cff8ba6 0x12a43a986d09a03 0x1a4467f8d038d82)) (q (w 0x12a459c849d0932 0x1b041dd85d30092 0x2ce630685a88093 0xe8a682c1c70af5) (w 0x1cba683c60d0c26 0x294a62bc72b18ae 0xedc2504d09836a 0x1acc0798aee876f))) (q (q (w 0x342e22e84a715df 0x327a4e3c69f138d 0x17d46714c9f8d62 0x1a5434f86be9a1b) (w 0x1d440ef857a9a1f 0x344e15d86889a23 0x263a68ac1a906fd 0xacc33d4d178c4e)) (q (w 0x346e230847c9a33 0x19da61cc60d1871 0x9643104d1d84ea 0x34862c485ac9a3f) (w 0x2cd24ecc53b13b1 0xd341be4b358d62 0x32b63598cac9a47 0x349629e86e709a9)))))) (q (q (q (q (q (w 0x349e20884130e61 0x11e4694c69f0e09 0x34ae35983e707d6 0x15fa696c1cd0afd) (w 0x7342c04d2f83be 0x34ce1a682ec9a63 0x34de0868d358576 0x1afa69cc6d50d11)) (q (w 0x1cc0514d3b88c6 0xcf44d44d3d8882 0x350620986729a7f 0xaec24f4d438cf6) (w 0x33be39c8cee9a8b 0x1ce460a4d478d8a 0x35260f085aa982b 0xdfa6a5c6450ce5))) (q (q (w 0x190433c4d4d8362 0x27ee07a89fa9a9f 0x125a6a8c121028d 0x13942374d538782) (w 0x355e231849a9aab 0xbe26acc74d1351 0x1ce43824d5b8d9a 0x357635886e10c1a)) (q (w 0x2b626afc26b0c6d 0x1acc23c4ad98d8e 0x1cec4a64d618a1e 0x1b3457b4d638a1e) (w 0x359615c82da95ef 0x30426b3c4d70e19 0xdcc17c4c118a8e 0x35ae3538d698d8e)))) (q (q (q (w 0x1d0c1e684371489 0x35b64a182ee948b 0x31625b9c36d16e5 0x1b2424c849b0776) (w 0xeec03e899698b3 0x35be13b8650932f 0x19ca152c2990549 0x1c2c511863f053a)) (q (w 0x35ce22884909ae3 0xefa6bac6c30b99 0x35de2e785d10d92 0x35e61f084bb0795) (w 0x21ea513c6cb144d 0x9ac1034d7b867a 0x20826bec5c30b8e 0x288c6164d7f8b12))) (q (q (w 0x3743b64c2d847a 0x13945484d818196 0x140c23189d89523 0x360e190815e93b3) (w 0x325a6c2c73b1635 0x250c1764c9786d6 0xc6c11e4d87821a 0x1c2438282571b13)) (q (w 0x6c3b68d789b17 0xb6437a82db0de6 0x207e40f82da9b1b 0x321636284631909) (w 0x323a6c1cd830335 0xb7c15d82bf003e 0x8b26c7c46d05b6 0x364603081ef054e))))) (q (q (q (q (w 0x1eea6bfc5e71afd 0x130c40d4d9399ce 0xb6c4918d811b2b 0x365e22885bf0d12) (w 0x13bc6ccc2470df1 0x36043b483cb0f7e 0xb6c16c80dd0196 0x1a2426184011b2e)) (q (w 0x248c2288d730b7e 0xa0420f864e9b2f 0x36666cc82d89b37 0x444177803f0921) (w 0x367e1fd83b29b3b 0x36861a6852d13d9 0x1cd46d1c525091d 0x2c8e10b8b229b4b))) (q (q (w 0x123a6d3c7df105d 0x7ec1914987930e 0x18ec3618abc9b53 0xa440dc83829b57) (w 0x265e02e89969b5b 0xe8a6d7c7c90fd9 0x1a7c2504db18012 0x14b438c4db38e6a)) (q (w 0x13944a74db58daa 0x36e6361872e9b6f 0x35da61ec20f1879 0x50a6bbc5d1081e) (w 0x10641df4dbb834e 0x4dc2494dbd8b9e 0x36f66de88209b7f 0x135c55c4dc18086)))) (q (q (q (w 0xfdc12c861e9b87 0x371e2718ba89b8b 0x372602b877916d5 0x2c326e5c69f0901) (w 0x37360328b0d8536 0x1a226e7c4110b01 0xf6427e4dd18db6 0x28d62968a349ba7)) (q (w 0x28626eac12d0341 0x375e5fb83fb0cfe 0x2a8a591c6cb1645 0x108c2b54aa3859a) (w 0x376e01583a09bb3 0x19ea6eec6150e15 0x2cd26efc613087a 0x128c5a44de1866e))) (q (q (w 0x27225a4c45d0d66 0x1b4c3974de3866e 0x379e1f983a29bcb 0x2f5a68fc3f71a3d) (w 0x1abc623465b8cb6 0x311e22e8cf297af 0x36aa672c73d19c9 0x1d3c6f14cf38e72)) (q (w 0x301e35d8c069b57 0x2cfa5a2c5dd1689 0x17745f94de38bba 0x2d763618b5c97e7) (w 0x30e2695c3e91a55 0x4bc4cb4c398d62 0x30f62f58c3c932f 0x2e723e9c5070fa5))))))) (q (q (q (q (q (q (w 0x17745e84b9d8bb6 0x31be2778c6e97a3 0x258a625c6e11895 0x1cec5ac496397da) (w 0x309e3638c2696b3 0x2d7a5c5c6c51715 0x1ad461f4b5f8d2a 0x30163618c04987f)) (q (w 0x112a6b8c5eb1ae1 0x1752225c44d079a 0x312a226c5d10d2e 0x13bc3b745d18e6e) (w 0x1dbe2778c1a8bab 0xf2a60ac6c51829 0x2e6a60dc4d909c6 0x145c69f4b9b819a))) (q (q (w 0x2f9434f85a49897 0xcf428e87090e16 0xac63545a581fa 0x2f94385869f0902) (w 0x147407e833d1372 0x4c4452402b8d66 0x37166e281809a7f 0x79c16e4de98e16)) (q (w 0x37b639d8a0a9bd7 0x19ea221c7430885 0x11c2157c615055e 0x20a26f7c70509ae) (w 0xfc438547f98ff2 0x116408384909be3 0x37d625a857a9be7 0x17125e4c6c71791)))) (q (q (q (w 0x287e1328261143e 0x4fa6fbc05f001d 0x1cf46dc4df9821a 0x9dc6324db98dc2) (w 0x1b8436386a884ef 0x185419d870a9bf7 0x37f628983d28677 0x41c2474dff8a06)) (q (w 0x380e1d38a0c9c03 0x3816491848d020e 0x203e3de880f0a6d 0x1282703c5f90b39) (w 0xbba704c6c508c6 0x11ba705c10f0586 0x18e2535c4ef14d6 0x1e0c06f4e0d84d6))) (q (q (w 0x15441e94e0f8eba 0x235a709c5591c23 0xef40274e159276 0x385e324844c877b) (w 0x1c8639187210d51 0x2cb2391c6490e69 0x10c446b4a17942e 0x373e6e7857a9c33)) (q (w 0x383a70dc7371415 0x383e086810f0222 0x128270ec5170e19 0x15f270fc6c50a86) (w 0x159a710c43d0a2a 0x1982711c4bd0982 0x32ba712c25f04d6 0x128c6b04caf8cfe))))) (q (q (q (q (w 0x19841218b7e9c4f 0x13043f64e298cba 0x38b60d98c829c57 0x5ec13e82551b11) (w 0x26860ce89a102f2 0xbb4175803b0229 0x15140948c58822b 0x17ec4d74d898016)) (q (w 0x38be2d0859f07be 0x38c636d85310e31 0xeca719c93d0e35 0x14cc4d74e358fc6) (w 0xaf43874e378a62 0x10fc21c83d29c73 0x38ee39d8bc8887f 0x38f634786a30901))) (q (q (w 0x38fe2b583d90ad1 0x25ae360874912d5 0x39063b487b30411 0x390e45785dd1161) (w 0x21cc722c2ff1169 0x39263e488089c8f 0x1ecc1034e4b9ba6 0xa344d74e4d8ed2)) (q (w 0x179c2e7428d8fe2 0xf2a727c5890426 0x1da43d44e519b02 0x1eec3d782069ca7) (w 0x386e35e8e1a9cab 0x262a629c1b118a5 0x32b442e4e5786f2 0x80c1a98a209cb3)))) (q (q (q (w 0x5fc0c481809cb7 0x37c61f78df08313 0x1c1c38586e30a41 0x27a635089e89cbb) (w 0x397e06b80cf10fd 0x398612c82570301 0x2bda731ca710899 0x201427b4125824a)) (q (w 0x6c4994af78f72 0xd02732c2d905b6 0x207a733c2370476 0xb7c08580170482) (w 0x174a734c13d0286 0x39ae36482150776 0x39b629585270fd1 0x39be27980db15c5))) (q (q (w 0x1202738c36b0e69 0xbb207fc6bb01fe 0x393a739c2bb021a 0x1141df4e758d96) (w 0x39e6060899e9cef 0x16a273dc5e30b9d 0x1342e64e7d8bce 0x1f7c1d94e7f8b9e)) (q (w 0xeec6804e818fd2 0x3a0e13582089a03 0x1cb2742c5ff135d 0xe942264e878d86) (w 0x3a2e0868d6c9d13 0x2aca71ac76d1c69 0x175c559c2f9074a 0xa41d04e8d8d96)))))) (q (q (q (q (q (w 0xbbc3438aae9d1f 0x3a4e22c86889d23 0x2cda74ac10f091d 0x135c2b64b378d86) (w 0x2d605a800e9d2f 0x3a66296810d1325 0xbaa74dc3fd1419 0x2e3c5574e9d9552)) (q (w 0x11747134b8f821a 0x1acc22e8cbe9c4f 0x13945414e9f8a1e 0xd1408182f89d43) (w 0xeb40888b209d47 0x3a960db83809643 0x3a9e36b84df0de1 0x26ba754c04d0781))) (q (q (w 0x1b543794eab8c56 0x3abe1a6871e9d5b 0xb7a758c34d1a2d 0x17e44d74eb383c2) (w 0x11c1e04eb58bf6 0x3ae60628c789d6f 0x34c6f54ebb81a6 0x3afe0628a0c9d7b)) (q (w 0x1c62760c2bd05b1 0x15e2761c52f0c62 0x1da2762c5450946 0x14447624ec797e6) (w 0x3b2626f8c2a9d8b 0x118416781271399 0x3b2e06b89de939b 0x1f02766c349181d)))) (q (q (q (w 0x12ec3784ecf84d6 0x4dc4a74ed18dae 0x136c5b54ed39246 0x1db276ac5690ad6) (w 0x1bca76bc1070216 0x166c16c4ed98db2 0x64e0c980989db7 0x197276ec28f06f9)) (q (w 0x263276fc6610486 0xcc7484ee1871a 0x26f2748c10d006a 0x135c6fa4ee3896e) (w 0x53618a814c9dcb 0x198a18ac7b70f59 0xf6432e4ee787b2 0x1972774c5fd0de2))) (q (q (w 0x4c45984eeb8bee 0xc5618a82089ddb 0x1efa776c6cd1dd9 0x24da777c34f0692) (w 0x2fcc6b94b25964a 0x3bce2288a6a9de3 0x337277ac4030795 0x261277bc7510a2e)) (q (w 0x7fc17849858d22 0x3bee01281809df3 0x2c3c77ec67d0b89 0x149c4d74eff8c4e) (w 0x31462748c509e03 0x2c82781c3470f75 0x9bc2e24b21840a 0x2dec08a4f0584ce))))) (q (q (q (q (w 0x2bcc3438a30822b 0x3c1e35885a896f7 0x3c2620383fd0cc1 0x38ea785c1b3107d) (w 0x10042484e3b8a96 0x4443b64f0d9246 0x3c4639d8b649e1f 0x3b5c3b683ad0921)) (q (w 0x1dbc2fe86629e27 0xe3c5f7846e9e2b 0x21e46b4888e97df 0xdfc09b8f0c9e2f) (w 0x1a2426f83130fd2 0x1d8c3df86d91772 0x31c06a84510ed2 0x3c6625f86889e1b))) (q (q (w 0x123478dc4031305 0xeb47784f1d8a66 0x1f2440484fa9de3 0x32ec40684fa8f93) (w 0xf74248848d1dae 0x3c7e228847108e6 0x1232790c3c909f5 0x152c2214f239b3e)) (q (w 0x3c961b98cf28887 0x3c9e26f86d70de9 0x15a41fd84d90fd1 0x11442b5848d1c7e) (w 0x3cae30286f29e53 0x3cb61e5838f08dd 0x232a6bdc3311af5 0x3cbe45f88a51c76)))) (q (q (q (w 0x3cc6282851507a5 0x3c7c40284010f71 0x11cc1ee8cbb09f6 0x306a78fc45108e2) (w 0x1584295813d1dae 0x2c2799c45108e2 0x2e0c16181a7029a 0x1e643bc876d00ae)) (q (w 0xf741c98e910796 0x11cc49a8df91976 0x1144557840108e2 0x37d26fcc10d1246) (w 0x3cd60ee87510a2e 0x312a6dcc3671b71 0x16fc3444c4b8e9a 0x3ce61a6871a9e6f))) (q (q (w 0x329279dc33d1331 0x6450a4f3d8032 0x3cfe248813f0802 0x15847a0c0190285) (w 0x114423984711e66 0x248c65d8f3e9e67 0x1144238847307ba 0x38cc2e082f09e7f)) (q (w 0x29ae3408a6a9e87 0x228444c8e3b1145 0x1da41624f459122 0x30741998b4e858b) (w 0x1b5477983ca983b 0x15b27a3c5310a66 0x79416f4f49836e 0x1c7c25f8ef49e97))))))))) (q (q (q (q (q (q (q (q (w 0x3b5c3b48eef0e3a 0xf7406b83931e96 0x3c7a77ac10b020e 0x69c15f85851a72) (w 0xd402b876d0766 0x1f7c248813f027a 0xf2c3f487791dae 0x32ec23883dd0a66)) (q (w 0x114406b84730726 0x34e63a38df4834f 0x2174439873b19d1 0x33a642f886b10ea) (w 0x37d27a6ce3b10c1 0x38ec46e4f4f8e86 0x9bc59f4f51914e 0x3d562dd86889ea7))) (q (q (w 0xf2425f8e310766 0x3d6629e83d29eaf 0x28543c980030225 0x3d6e26c83dd1836) (w 0x217a7aec4031d01 0x86c2e94e579cae 0x21e439d89e29ebf 0x21327b0c6e1115a)) (q (w 0x110e0eb88d70886 0x26e27b1c3751675 0x1b8442e88710e72 0xfec201865c9ecb) (w 0x3da636d83ca9ecf 0x3dae38f871d0806 0x13a7b6c62f0e3d 0x38ec484404f80fa)))) (q (q (q (w 0x20027b7c8af11f2 0x1b1c17c4f718fca 0x13bc26f87e89ee7 0x3dde1b58f729eeb) (w 0x3de6468851710f9 0x3292790c3c51e41 0x3dee238847307ba 0x240444c896911fd)) (q (w 0xbac18b86889efb 0x3e0634086f09eff 0x226c4508d5d113d 0x378444f4f839146) (w 0xdac5b24de190ee 0x1c14459861b0d8e 0x3e1635886e1193e 0x3e1e39d873911f9))) (q (q (w 0x22bc48287391791 0xf4c5118cec9f13 0x55420f8d9b0c92 0x7040ce81a10e6a) (w 0x22cc44486c706e6 0x1ac47c2873910e2 0x22ca676c6e11f12 0x3e1439c8871023e)) (q (w 0x22b2676cf8919da 0x71c6fa4f859792 0x1d343a788be9f13 0x3e3679a885c9f17) (w 0x3b9a7c7c3df0cc5 0x2402773c7c907c2 0x12ec7734f859f0a 0x3e3c1e54ee79e12))))) (q (q (q (q (w 0xd845d14f8f96d6 0x22bc4608f918d8e 0x3e563a889009f27 0x3e5e39e873b117d) (w 0x3e567cb8f951195 0x21aa7cbcbc91149 0x43c0584f8d9f1a 0x3a1e31d8e868163)) (q (w 0x1b0c2c4863b1cf5 0x1b1c1b0872e9cf7 0x100408984909f33 0x360400383cb0f1e) (w 0x44e06580dd08a2 0x3e123c7cdf510d5 0x14ac29988ff1f2a 0x1b847cc4f9b8a4a))) (q (q (w 0x3e7645188911126 0x22ca7cfc69d0b4d 0x3e727d0c8ad0e9a 0x3e7645188930e7a) (w 0x37b27d1c7150d11 0x2e027d2c6c30c92 0x7471a4b81821e 0x3dfe1608f7e9f4f)) (q (w 0x224c4518db91139 0x3ea617386889b73 0x28527d5c0a5191d 0x74c4354fad803a) (w 0x10044074faf8396 0x3ece0de83829f63 0x1e3a7dac34b0f7d 0x3ede43a88710e86)))) (q (q (q (w 0x22fa7dccdb91141 0x3e744504f7d9efa 0xfdc730861e9f3b 0x3eee0c08c190e1a) (w 0x2f127a6cf4d10e9 0x85c7dec2a30c7e 0x2c6658c889c9f7f 0xcf437086b51f75)) (q (w 0xe3c78983ca9f77 0x321c238846f018e 0x7144224fc188a2 0x232a5cacb95039e) (w 0x3d4a7e1c8b705fa 0x18145ba87bf05ce 0x1a243b482c10dee 0xb9e0868585075a))) (q (q (w 0x224237bc3031171 0x3ccc5bac0d705fa 0x39427a9c6f71302 0x36dc15d838f1b3a) (w 0x1144439885f1aaa 0x3a045708d9c9ca3 0x22842ea8d731f82 0x3944799810d01ae)) (q (w 0x1756293852b08a2 0x224c43180d71e65 0x175637b85d51ea6 0x3d4e4c08b75129d) (w 0x3884320850507a5 0x3f1643588711f6e 0x197476883fd0a6d 0x217440c8fc50bee)))))) (q (q (q (q (q (w 0x18942388b4b1b02 0x1d1c15d87311b3a 0x21ac42f8faf06ce 0x1144242846b10e6) (w 0x2c627e2c5250d9e 0x130c3988a7b05ce 0x226440783670e8e 0x31c1c784011142)) (q (w 0x11c42378aaf01ae 0x11447a98fc5190e 0xb9e2ea86f70a4a 0x218c2eac0d708e1) (w 0x175443a4b199126 0x2c641738fc59146 0x3672173c4510dee 0xff45d54b198576))) (q (q (w 0x2eae2fb8ed1101e 0xb9e45c830b05cd 0x2bea768cb191b01 0x2d4437c4afb874a) (w 0x74c4414fc7803a 0x190c1934fc9838a 0x1d1415987310f0e 0xf7c742478786ce)) (q (w 0x1bd437c825d0db2 0x36647324fcb864e 0x3f3e15d8b191f9b 0x21cc42f80cb1302) (w 0x3f1c44f4fd188a2 0x35c4508d550f0e 0x14ac2938fd114aa 0x3d4a7e3c52508a2)))) (q (q (q (w 0x1144439885f1f9e 0xb9c181885f0196 0x3f3e29287869ea7 0x8a41128ca10cbd) (w 0x3c9c7e54ca1850a 0xe2c3128ca09f97 0x227c7e583670e62 0x2abc1c684011f9e)) (q (w 0x226c3a381dd08de 0x2dd406b88a11132 0x14947e38f5314aa 0x11441818fc505ce) (w 0x7c430885a885cf 0xc2c173894e96eb 0x39941208f8e85cf 0xaec58c82d91b02))) (q (q (w 0x16aa650c0cb08a2 0x3d4e2f881f10c22 0x14da173c2e71171 0x36e27c7c3c5078e) (w 0x36e672b83031f82 0x218458c8d811e59 0x3e642288db901ae 0x149c4a7873d0dc2)) (q (w 0x36e629282e70a56 0x11ac44c8f3514a9 0x121472b83031e5b 0x3e327e0c5250d9e) (w 0x11ac7e080d701b6 0x253c29286cf090a 0x3f126dcc2e71b72 0x11446dc8fc18606))))) (q (q (q (q (w 0x21bc14289749b73 0x18941c588710856 0x7143c38e6d0d86 0x1d8c5d18731066e) (w 0x32c58c836710ba 0x395c43080db01ba 0x1cf43708f9908a2 0xa1432f49758a4a)) (q (w 0x1cc41c585f50c4a 0xcdc1b381c50e0e 0x226c52a86b11bc2 0x25d406880d70606) (w 0x253c39e86e10a4a 0x395a4bac2e71b72 0x36e62358f8d01b6 0xc0c6f0c0d71e59))) (q (q (w 0x12144ba84711b72 0xb9c29286cf08a2 0x22e418584511f82 0x25d61ba8cca85cf) (w 0x199c6f44ccb9422 0x1c2c34586b11bda 0x36e62be86e10e12 0x4740458d830341)) (q (w 0x224406b88608117 0x3cb6778886e9b07 0x35c6c08f8d90da 0x1b3c1bc8c05112a) (w 0x22740638f129f33 0x3b427e0c45110be 0x3a443b14ed188a2 0x3f1e0638b690282)))) (q (q (q (w 0x3f2e6c18ed110be 0xe043b181111795 0x1efa7e7c34b1702 0x3d244324fd19806) (w 0x39b47e583ca9fa7 0x149c29583d70ac6 0xaec7e64fcb803a 0x394442f8b190196)) (q (w 0x360c7e58f4910e6 0x11bc4a785270a56 0x2ee47e84e5188a2 0x3f2c7e388729f97) (w 0x39b43f288a71f9e 0x149c29583d70ac6 0x3f4c228846f003a 0x44a7e3c94f05f6))) (q (q (w 0x2d747e080d71f1a 0x742928f990d3a 0xb941bc86cf0eb6 0x44c2c68a148227) (w 0x149c29583d70796 0xdcc228846f003a 0x15747e38311129e 0x44e7e983790d9e)) (q (w 0x35f25aecfcf1f95 0x181437c4f8d979a 0x1efc7d686890dbe 0xd2c1a382090b7e) (w 0x141618b811c16 0x1f943c287af01be 0x74293852b1cda 0xe3c4694f998362))))))) (q (q (q (q (q (q (w 0x3f1e2cd81ea9f83 0x3f2c1c1826106fd 0x3f2c4504fcd916a 0x747e68ed11f9e) (w 0x3f2e4a7845108de 0x3e667078f990921 0x1be445a4fcd9da2 0x3f4637c88da9f9f)) (q (w 0x181a7ccc1b11f31 0x1a046cc82d90b36 0x270c7238fcf0dea 0x6c47e682ff026a) (w 0xf2c3f288291f96 0x4d4293852b1cda 0x253c00e830705fe 0x270e173845108de))) (q (q (w 0x270c723c3df1fa1 0x1b3c3ad86530226 0x1144237855d06f2 0xd4248411385ce) (w 0x31c76b81410eda 0x2d727e8c451036e 0x3f4443988611f32 0x14ac73683cb0fca)) (q (w 0x1144237801d0a4e 0x3e661ef86f896bb 0xb627e9c45108de 0x1bd40f58fd58d02) (w 0x3f3c45985f70bfe 0x3f367e68891116a 0x3e9c1a583471b2d 0x365e248894905de)))) (q (q (q (w 0xf5c7a48fd310e5 0x11bc16a830716ba 0x2d76173894f08a2 0x3f2c32981b11f99) (w 0xf2c3f289c30f4e 0x74293852b1cda 0x4d44a7845108de 0x270e1738b5d1ca2)) (q (w 0xaec06584511b2d 0x11bc72389c296bb 0x1bd443949c388a2 0x3f441eb83ca9b2f) (w 0x1144237801d1e92 0x1b1c6f24e47929e 0x21d46cb83730226 0x14ac2938e470a4a))) (q (q (w 0x270c17f89c305ce 0x270e55788648227 0x203a6f2c4510802 0x44c4538de51e4e) (w 0x34826f2cfd3060e 0x379446d4d218bce 0x170c2f388b09bcb 0x22bc20084070b56)) (q (w 0xb640f0859b101e 0x1bd479386810cfa 0x44c4488fcf0bea 0x11446f2846f071a) (w 0xb642cd8e649ca3 0x2c6415d86f91b32 0x114423784710196 0x379472888951e93))))) (q (q (q (q (w 0x9041be4de59fa6 0x822728c2d91cca 0xbbc1a58fa78b7e 0x236a7e5c48b05da) (w 0x3f3617d8de59bca 0x3f3e0968127001d 0x3f4e43580d71131 0x217c3408edb0df1)) (q (w 0x2d6c17c4edb9b2e 0x227c44e83730426 0x1244775895d0206 0x203c20083fd080e) (w 0x44c1c78edb01ae 0x3f14363894f08de 0x2d6e6f284511f9a 0x170c2d585e710dd))) (q (q (w 0xb64200840703c2 0x19f437c880f0bea 0x365c42f886d0d02 0x1144237838d0226) (w 0x32927ebcb5b1f9a 0x203c20084910216 0x740898fd7018e 0x2d6c4a7845108de)) (q (w 0x44e228846f1f32 0x365c5adc0d71129 0x3f344a781130986 0x3e667ea86f48227) (w 0x236c6f282ff0225 0x191c6fe8d8a8227 0x1b0c6f68b650c92 0x391a6f2c73b0dc2)))) (q (q (q (w 0x2c6a6fec52b0a4e 0x38d4361803f157e 0x278c43e4abf910e 0x44c37088d10e76) (w 0x37f4228847101a2 0x391e46e82e710ca 0x16aa7e6c1b31089 0xf4a7ebc5f10c1a)) (q (w 0x3c4c55f4fd98c32 0xd1c36f86889fb7 0x29c5c084911f96 0x29e06f8e0f000a) (w 0x2852707c3071c8d 0x391e0d8856d07ae 0x2192667c375199d 0x35c44f4fcb9bfa))) (q (q (w 0x36c42f4fdd90e2 0x3e227efca5510ba 0x121423585170e76 0x3f4c7ef85250d9e) (w 0x383c2388fc51f96 0x3f2e089845105ce 0x1c3403880730c3d 0xdd43914fe18302)) (q (w 0x1d400747238d86 0x5ec0a98151047a 0x3b4405340758302 0x1f941e587850f5e) (w 0x149c29584511cda 0x1bb40b08fc1014f 0x1144238846f003a 0x44c7e588a7026a)))))) (q (q (q (q (q (w 0x3b4444a478585ce 0x11c4237838f0796 0x149c29584511c1e 0x226c5bd88849f83) (w 0x383c45387851f82 0x333c197823c8f0b 0x235c39c8b351ea6 0x32845ae81030dc2)) (q (w 0x15b40d288951632 0x14940b080a707ae 0x11bc00e838d0dda 0x14ac09a845108e2) (w 0x383c7e588a70a4e 0x1e142c682e70226 0x747238876814f 0x32865bd887c96bb))) (q (q (w 0x1e142c680a716ba 0x11c4237852b0a4e 0x29e22882e71c1e 0x1004203895d0411) (w 0x1b7c40782331efe 0x1e163d986890986 0x1bb43c2859505b1 0x3b4440c8f8f0226)) (q (w 0x11bc00e8b190ed2 0xaec22884710196 0x3e3c1cb80a7114e 0x225476887db1032) (w 0x383c238846f003a 0x29e45380a708a2 0x22543c2c0db10f9 0x1974144863896bb)))) (q (q (q (w 0x7040e688829c8f 0x29e05388dc9eff 0x8f47c7c07907a5 0x6040bd815302aa) (w 0x1c8c3238a2313ba 0xbfc4324fc18dc2 0x21126fecdfd1f97 0x37727f1c1c10392)) (q (w 0x3f7428b836b1446 0xdc42388fdf1fa6 0x1b1c2288f8716ca 0x36e40ed88469bbb) (w 0x145c42f8a231e16 0x20fc4214fe58e76 0x288c6dc81a503b6 0xd141b88fe501ae))) (q (q (w 0x3f4c28b873b16ca 0x37744a780c11fbe 0x14946fe82ff0d8e 0x29c707811305ce) (w 0xb9e0a8800e8227 0x29c08982ff1f89 0x2f8a053c4511c1e 0x43406a81411d22)) (q (w 0x377645a88730227 0x44e452811310c5 0x21946fec0d51fa1 0x135c6ee89690226) (w 0x138c2b084e50976 0x44e053852b1836 0x44a6eec011001d 0x3ccc4394113860e))))) (q (q (q (q (w 0x3f1679988629c1f 0x1f047e8c34706fd 0xcf44d28289051e 0x3ccc430885d1eca) (w 0x1b8435a89691f8a 0x139c27284d71c1e 0x14ac60d85610abe 0x332c60c4e0f814e)) (q (w 0xc1c7074c198e72 0x2292089c2fb0226 0x262c55b8ccb8606 0x2545d582969c1f) (w 0x8c4786806b1002 0x98410383590b92 0x1ecc3e7837f0706 0x1d743b4877b0f86))) (q (q (w 0x35409b81390216 0x101c20483fd10c2 0x203c2008d73014a 0x270c05384ef0976) (w 0x203c2008e0f08a2 0x25605384ef0976 0x4e643c8aaf10b9 0x1dee007807707a5)) (q (w 0x1e411e83750111 0x5440aa877b07a6 0x2260bd818102a6 0x22cc42482911e11) (w 0x333c0d087430106 0xef23bdc52506ea 0x179c115822300fa 0xa440fa85ab1092)))) (q (q (q (w 0x197478488af0bea 0x3c7a788b31756 0x2a3404480e901f2 0x1b3c45681c70ef6) (w 0x101c1fe83f90a4a 0x254239838d1386 0x383c6b981030272 0x1214235880f0802)) (q (w 0x13bc25d84d708a2 0x391c7734089814e 0x3d3c40e8f131226 0x71c46488131032) (w 0x1b3c24283030a6e 0x23fc43984d70a4a 0x1f241ec83e1111a 0x11cc06a80c70976))) (q (q (w 0x2adc20087c907ba 0x11ac04488b510e6 0x22605384bb08a2 0x22d44398fb1156d) (w 0x12ec04484f309e2 0x101c6594089814e 0x203c38288b307fa 0x22b4278873b1832)) (q (w 0x1b8425d85251ec2 0x29c26b80890d6a 0x31c7898638812b 0x11cc40e826501aa) (w 0x204c40c865d1dce 0x1f2429b83d907ba 0x3e1c55b85f50802 0xcf44dc8ce90e1a)))))))) (q (q (q (q (q (q (q (w 0x12ec26b845102c2 0x1b843768113014e 0x31c7ed41398d6a 0xf7440c847301aa) (w 0x1cec20087c90a6e 0x33a44418ab7021a 0x1bb405384bb08a2 0x32cc38243bd8dc2)) (q (w 0x21ac60c873b10e2 0x10041fe8407156e 0x4e41de84f1101e 0x12ec26b8525012a) (w 0x22435a86e1014e 0x3482044c3070226 0x22204ac6b903ea 0x13bc407408985f6))) (q (q (w 0x100405384bb09ca 0x22444a4113956e 0x4e614d80988113 0x5e40c0818f1446) (w 0x20c04c43bd80da 0x1cec5118db88ef7 0x204e02981408f9f 0x207605384e511a1)) (q (w 0xb546c18f3310c1 0x2e040a680b09227 0xb74239801f0ec6 0x114458c82bb1da2) (w 0x189465b40b18f32 0x218c39a814d90e2 0x71437087391086 0x21cc5e483730386)))) (q (q (q (w 0x210a3ccc6c701ae 0x70c39a8739029a 0x218c3708bc906e6 0x1e640e28f3310e6) (w 0x244c363855f0a4a 0x39b42958c1b0162 0x29c25d84e709c6 0x3cb4714414d8112)) (q (w 0x1cd443886251f82 0x2f241b986e10e72 0x30406b8d8110e6 0x244c363855f0a4a) (w 0x39b42958c1b0162 0x29c25d84e709c6 0x38ba0a6c14d0112 0x164414482dd057a))) (q (q (w 0x38a432e86610b36 0x1ce4312886310e2 0x2f241b987350e7a 0x11cc79988730dc2) (w 0x1b1c295852508a2 0x16440a68fde8b23 0x39b460d80b11226 0x14ac273855f09c6)) (q (w 0x22416a80a70976 0x37e40868f3e829b 0x1e6600f82de8b23 0x1144489c4731e3e) (w 0xe0c1448e689387 0x3e147cd8f870352 0x270c47f8525101e 0x3f4c23983dd0b22))))) (q (q (q (q (w 0x12ec228814d10d6 0x207404482d5014e 0x1ce466888b0829b 0x1b8467688b31de2) (w 0x1d651180749387 0x40c6d68f631091 0x1c8c45883ad0922 0xc2c45289c300ea)) (q (w 0x22d443c81c10dc2 0x270e016813508a2 0x270a659c2910705 0x2c40608d8105fe) (w 0x14ac60d84e30fd2 0x20740a684e70976 0x149405384d70112 0x33a615f82da996f))) (q (q (w 0x33b46dcc3930ec6 0x11ca676c8b508e6 0xaf41ac4db99b72 0x38a4315837f05b6) (w 0x12ec3f484511b72 0x54c11e4db9814e 0x6040bd80711bf3 0x22c43918e0f9446)) (q (w 0x1b8443c81c11b72 0x32dc6768cb31092 0x2294228852509ae 0x1f4440e88b50616) (w 0x1fa4058855f0ac2 0x4d42958c1b09c6 0x12ec04484e7029a 0xa9c04c4db9814e)))) (q (q (q (w 0x5bc1ba823d1c53 0x1f40cd81a102a6 0x394077800f023a 0x32cc42480651b72) (w 0x135c292845119da 0x21e40e08cb70ac2 0x2c440e830b114a 0x14ac60d84e30fd2)) (q (w 0x12ec273814d026a 0x270a0b7c089014e 0x21e40b7802d1402 0x2c440e84d70a4a) (w 0x14ac60d84e30fd2 0x12ec04484e7029a 0x5be0a682ff014e 0x5bc0a682ff1159))) (q (q (w 0x20646c08472829b 0x12ec407853707ba 0x203405888068a6f 0x2c6425d85371e42) (w 0xc2c45f40b188a2 0xaec57980b08a6f 0x29c40e816f029a 0x71c69c414d8112)) (q (w 0x16aa0b7c879114a 0xae40f08d690446 0x23042fa82db05be 0xbf44628bab0cba) (w 0x12ec407840707fa 0xe340e38f4f0aba 0x11ac4c080d708e6 0x14943678451090a)))))) (q (q (q (q (q (w 0x13bc0a6808909ae 0xbf443d481d814e 0x40c0b7881d1387 0x1144242846b0922) (w 0x100426b85250d9e 0x29c25d84ef101e 0x28a0b7c14d0aba 0xf4c03c8061087e)) (q (w 0x1f4041823d001e 0x210c0a9815102aa 0xa440d0819d050a 0x14947db83731e12) (w 0x16c240ec3f90aba 0x1bcc3ae859b048e 0xb6c16f8681003e 0x35c08581071d96))) (q (q (w 0x21840e3881c9403 0x35cc0818a0110ba 0x11ac407840102de 0x12ec26b86cf090a) (w 0x13bc0a6855d0112 0x35c489416f814e 0x5342ae808908a2 0x244e7a68872903b)) (q (w 0x5be0a6816f103a 0x15744ad81d31e5d 0x1cc43618d9a903b 0xd9c39d89b71746) (w 0x23224adc8b5114a 0x3e4479749b785fa 0x20747a7895b136e 0xa1c1c1481d8aba)))) (q (q (q (w 0x91440f806912b7 0x1df43ca814f02ca 0x38e416f801f0ec6 0x42c083881d0352) (w 0x203c20084910206 0x1214235891308e6 0x135c29286cf08a2 0x36c0a6855d0976)) (q (w 0x5bc27884f30112 0x53e45382ff014e 0x39920b7c2ff114d 0x7743c744f18196) (w 0x11ac42e88630e8e 0x157426b86cf090a 0x1e3e18588b88efb 0x29c0a781130efa))) (q (q (w 0x39923bec14d0a4a 0x20765d58f09051e 0x11ac42e81c71f6d 0x135c29286cf090a) (w 0x1244087881d0226 0x12ec407877d0802 0x2c6415d80a709de 0x5342ae814f08a2)) (q (w 0x1bbc5fe49b78112 0x91412080968ddf 0x110c3778e651757 0x16440e89b710fa) (w 0x43c06e875d0ee2 0x124451e82d91b1e 0x1df420083fd0812 0x135c2778113101e))))) (q (q (q (q (w 0x5342ae80a70976 0x53c15d84511632 0x3e9c34441138112 0x29c08980b08813) (w 0x2240a7814d0aba 0x2240a782bb15e6 0xdbc1b4823c8113 0x22604488dc814f)) (q (w 0x332a058ce5710c5 0x3b4c647411385f6 0x12342b4801d007a 0x248c4a780a508de) (w 0xbf4449414d88a2 0x44e089814f9122 0x37f476b8f4108e5 0xbec430444388a2))) (q (q (w 0xfec60d477d90be 0x6dc221c4430ad6 0x44c491848d0efa 0x5360448451029a) (w 0x22e43bec2fd114d 0x253e06e8faa903b 0x21940db84430ba9 0x53440e8923091a)) (q (w 0x248a0a6c08908a2 0x26de4328443821a 0x1caa0a6c089029a 0x10c44254cb38832) (w 0x33b6185814c996f 0x284463486430ced 0x1c1438383e9065a 0x34e635a86e10c26)))) (q (q (q (w 0x2252676cced1171 0x37f60a68db9860e 0x3062717c07d108d 0x1ce469c8e479c26) (w 0x3b9e0dc8a529cd3 0x3bc6246803d129d 0x12cc4268065028d 0x1d8c79481a50372)) (q (w 0x43c51e80c101ba 0x1b3c242846b02de 0x248c01e81030aba 0x33b46fe8451091a) (w 0x1c2a0a6c14d0112 0xbec44c44b3849e 0x2c2e585886099db 0x22408984430161))) (q (q (w 0x37f60a889a08227 0x3c32089c9ab0225 0x198440085ff0512 0xfec2018eeb0cba) (w 0x3b5c3b48e050796 0x1144246803d01aa 0x3baa4d5c923020e 0x1f8c1e58d9f0806)) (q (w 0xf41c98ed71c0a 0x3816228848d1246 0x26aa775c6d7098d 0x300c3dd82891e2a) (w 0x1e540a48eeb1da6 0x123401e80d50ec6 0x41c23880d11772 0x229a769c4511246))))))) (q (q (q (q (q (q (w 0x161444e4eeb85f6 0x1b4c31d889b0d12 0x2d3c58d87311ea6 0xe34162889f0e86) (w 0x11bc5dc8ed301aa 0x1144246803d08e2 0xb16491854b020e 0x50c00781b31c5d)) (q (w 0x38147bd8f3d0022 0x54444f89ab08e6 0x71c0d0819d1e9e 0x13cc27784df10ee) (w 0x152c1b982c509ae 0x226408386c71e8a 0xf4775885f0622 0x11ac4918103091a))) (q (q (w 0x2243678451090a 0x26dc0898379029a 0xa144d141138112 0x268e167800e858b) (w 0x44e44a83070225 0x23e24d5c4d71cd1 0x23424dbc8fb1afe 0x4d44a74e05829a)) (q (w 0x1bcc2cd8f7a9c5f 0x11cc34082bf003e 0x3b4e22882db05be 0x91412080971f65) (w 0xfec2028e6500b2 0xb646c78f750dde 0x1e6c71782bb1e92 0x3743b087630ee6)))) (q (q (q (w 0x11445a58ed3014a 0xb62122c03d026a 0xa941c5440583ca 0xb6a3cdc32702a6) (w 0x674667879b1fbe 0x40c7d783670a96 0xaec43189230e8e 0x534044881d0886)) (q (w 0x38be702811305aa 0x3b6c37c83df072d 0x1bb416a845108de 0x28044a78ed29db7) (w 0x35c4a74a01807a 0x1144246803d129f 0x3b4e08980891246 0x123450089131c09))) (q (q (w 0x44c22880891246 0x12147c488789227 0x3c362a5873b0d9e 0x1dcc3df895b00ad) (w 0x3cf43b087691e96 0xaf416f8143003e 0x22d47868af30352 0x1234500803d08d6)) (q (w 0x11cc23883dd09ae 0x256e491810708a2 0x12345008e3b11b5 0x244c4ad892308a2) (w 0x44c7028e2f1da6 0x17fc7b349138112 0x3dd43778fb703d6 0x3b6c16c84d708da))))) (q (q (q (q (w 0x534367848508d6 0x2bcc42e81c70a96 0x1d8c2218e050576 0x1d743d18d810fb6) (w 0x1144246803d01ba 0x44c4918913021e 0x333c3e745ff8112 0x21cc39d86ef8a2e)) (q (w 0x152c08180c10bfe 0xaec579885d038e 0x110c08989231c0a 0xaec16d80891226) (w 0x22e22ffc1131226 0x1e3c2ff47cf85fa 0x6f604b81bc9227 0x1bbe39d854b0ddd))) (q (q (w 0x18e4706834b1441 0x91437788da92b7 0x12347bf80c10206 0x244c4918e0508a2) (w 0x53408980db0112 0x44c06d887d0bfe 0x9147a88e449403 0x17fc0448923091a)) (q (w 0x244c228814d1c0a 0x44c5008a3d0226 0xa241c0408991ba 0x2ccc11e41138696) (w 0x91612e814d9446 0x2e042ffc2670411 0x2cc00749139c16 0x2cce37b88949403)))) (q (q (q (w 0x1022667c1d31159 0xbb4177871506a6 0x46608c8dfc8813 0x226c4a585f10ce5) (w 0x1f841d9494b913e 0xfc6fec2090f66 0x38cc17885c104d6 0x37f2702c4510922)) (q (w 0x3a7420185c104d6 0x123401e834d0e3e 0x3836044892308a2 0x1db2717c12d001d) (w 0x3812769c0c701aa 0x3816044834d0a66 0x219276dca8d05c5 0x2ccc7028f0d821a))) (q (q (w 0x18bc38d4e059dd6 0x38161838e049e2b 0x3baa5f7c58517dd 0x22545998e051c1a) (w 0x35fc58e8e4e9c0b 0x85403a4e4f8d96 0x199c2264075841e 0x3ca612382d89e3f)) (q (w 0x3bbc38d865706f9 0x3cb636a86f3149a 0x11cc797c0d710c9 0x229c17f8e0508a2) (w 0x3d2621b857c9e67 0x298411e4f4d8e9a 0x4cc1be4f4f814e 0x3d2c7778e371ec3)))))) (q (q (q (q (q (w 0x91c00f8fc69ec7 0x197a7b2c6f305be 0x71c43d4f678c5e 0x1eac7b28e049f0b) (w 0x3ccc04486d51e8e 0x35c2368d969ecb 0x22437686d51eca 0x365e0b78f331c0a)) (q (w 0xaf400f8f63072d 0x381457982df0d02 0x1ee43ea87e508da 0x224298853307ba) (w 0x3cfc3cc8ed69ec7 0x11b42968e05034e 0x14cc29883dd0796 0x1f247b189810112))) (q (q (w 0x14cc298852d07ba 0x69e6cb8f330112 0x69c22885d510c9 0x33320d3ce0502de) (w 0x20842e78b1d06de 0x3743b18f749303 0x3336239846f0196 0x3e7a647c03d191d)) (q (w 0x327c2f8860d0d62 0x1e663cc8f7a9b2f 0x11b42288ef5020e 0x15241e94ef5807a) (w 0xf477a8d8e9ec7 0x11442468e050112 0xd5277ac1a71246 0x1f3a7b2c7b70f96)))) (q (q (q (w 0x3bd64538f331dea 0x17540d38ef11245 0x381477a845108e2 0x1a242df83b2834f) (w 0xbb43d987150fc2 0x14cc245840905de 0x9a40de83808813 0x39420dec34d1742)) (q (w 0x1640de820917de 0xf8c3ce87710f5a 0x1d8c3ae876107b2 0x11cc66680dd0f92) (w 0xaec579834d145a 0x43c29985311b1e 0xaec58c84090922 0x69c2288e050112))) (q (q (w 0xaec36a8d8c837b 0xf7400f8a0c87c7 0x1e3a506c47305ba 0x2fbe09a855d037a) (w 0x36365108e830e3d 0x69c5f78e0d0f1d 0x11ac79a8fde97df 0xf8c4398a0d1d07)) (q (w 0x12440de810f10c6 0x14c42998409156e 0x22436784850a4a 0x114458c82bb05aa) (w 0x6f62ae8e05034e 0xf8e4c184031999 0x1f2474183d51281 0x3d5c1f18f2110e6))))) (q (q (q (q (w 0x36c76887e3101a 0xb54367848508e6 0x15742288b190576 0x248c4318d8f1452) (w 0x2fbc0de84431c1a 0x381404484511632 0x14b446841bd834e 0x10260de808907c7)) (q (w 0x1eec0dd8bab05b1 0x102c1a983510ad6 0x138c60d8f6b07f6 0x6ee3ce8a290576) (w 0x1640dd85371fa5 0x3b443b1875d0ee2 0x43c51e80db01ba 0x10242218e0d1246))) (q (q (w 0x114458c82d5037a 0x1660d38e050112 0x6ee15d834d1ca1 0x21ac4318e8310e5) (w 0xf2c1c781bb0f1e 0x14b429885331e8e 0xb5436784850a4a 0x3b4423785d50112)) (q (w 0x16423880cb1632 0x6ee70281a708a2 0x14fc0c483f707a5 0x145c77b83370a92) (w 0x218c7ef88731d06 0x626060878f10d6 0xe5c1e585851ba1 0x159c1fd83d71b3e)))) (q (q (q (w 0x28a470689fd0312 0x3b443ed87e30376 0x1754237847101ba 0xb54367848500b2) (w 0x2242288b190576 0xe2a02cc1a71c0a 0x40c6b44089855a 0x223c06888748313)) (q (w 0x220c068886a834f 0x6f611f89ae8377 0x173a156c1f10645 0x291c5b944098c7e) (w 0x15247a6440b847a 0x1dc61f5857c8bab 0x1cec2a588370e0a 0x191433b479d8dc2))) (q (q (w 0x1f265088703053a 0x2e9a4a0c52d1245 0x1d3464f4a0d80ba 0x18342f885a89453) (w 0x2dce30d823c956f 0x29ea5d3c2750341 0x2a342054a7b9516 0x2a2e0318df68817)) (q (w 0x16a2501ca030b51 0x1d8c7364bab94fa 0x1c141f58d3097df 0xfc71a4ccd906e) (w 0x363e1788aaf1a63 0x16b42d4802914f9 0x28361538a0c8053 0x2aba53ece910281)))))))))) (q (q (q (q (q (w 0x4344a04dd1874a 0x37de2fe8e849283 0x224a0fec00903f9 0x1c6a702c877066e) (w 0xffc32f4e0d84d6 0x1d043684e838cc6 0x145c6824e858d7a 0x31066208b529de3)) (q (w 0x37b23e4c4370f91 0x252a77ac6470d86 0xcbc5118c690c86 0x16824a5c6530dda) (w 0xd3c7b04f2185ae 0x3d1e1448f669e67 0xefa7abc6250899 0x366c39a4f618c8e))) (q (q (w 0x7c4ef4f678342 0x1a2c34b85ac9ed7 0xbbc2008d309f0f 0x34c622884911246) (w 0xbba7c4c0330b8d 0xc3c4324f9b83fe 0x13bc26f89ae9f3f 0x3ebe2ca84729f4f)) (q (w 0x23725f3cbe70c0d 0x10c42b64fb18a5a 0xdb45304fb3836a 0x3ede21b83d294c3) (w 0xbe2791cf230acd 0x84c7278fc186de 0x3f1e21e85809f8b 0x326a3cdc79b033d)))) (q (q (q (w 0xc045434c9b874a 0x3f9629289429fb7 0x5e2682c54b1a09 0x3a844684fe782aa) (w 0x380e1d68e029fd3 0x3d5a7f5c20514b5 0x10c43304f57874a 0x3dec00f84729fdb)) (q (w 0x6e441f4fef85ba 0x1c7c2e08d8c907f 0x3bba558ca2d1562 0x1b2c7e24d8d8ed2) (w 0x2fbe6e38bee9f8b 0x1bba7f8c4250ad5 0xd1c7da46ef8206 0x19241ba8abc9f6b))) (q (q (w 0x288c4cc4ff38d86 0x1a7455b4ff58a2e 0x26ea7fbc6b11452 0x31a46a54ff98532) (w 0x350a7fdc32f1446 0x18347fd8c3918d2 0x12d47784c398be2 0x3bc625a85809a87)) (q (w 0x8f27fdc05515b5 0xbe435282cd0812 0xf4a7fec6cb014e 0x400621b8fff887a) (w 0x208e51488230dc6 0xb7a3ccc79913bd 0xaec5795003802e 0x366c14c879aa00b))))) (q (q (q (q (w 0x71419b87870716 0xd9c5d186c30e62 0x1e6e69a88b88f0f 0x30d661e8a231869) (w 0x1c2261ec28f1ca9 0x3fd47ef50079446 0x140c6c550099fa6 0x1b845b28de51f4a)) (q (w 0x43406b8cc49bcb 0x40361a28e72a017 0xe82807c6e50549 0x403439750118012) (w 0x11c1df500d8a4a 0x33966728926a027 0x1b84396841d16c9 0x405e1ad838aa02b))) (q (q (w 0x2362268c28109a1 0x370c4dd501993e2 0xe2c11282991a42 0x36043f142258d62) (w 0xa6622884711e46 0x219259cc6b11671 0x192459b4dc38616 0x3c8e32485ce966f)) (q (w 0x26a472e83e90cf5 0x2cda72ec6b10c1a 0x249e1948335124e 0x1a6c11e84d10ba5) (w 0x2c3a179c2cd05e6 0x3d7438c44d18cfa 0x1a0450c839109b2 0x26347f78f7b08e2)))) (q (w 0xd6c044439188a2 0x2cde17e88b28113 0x3d76491810d0ef9 0x32927bdcff90715) (w 0x42c083898d1e82 0x1ff3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,7674638256168252850309),(20,73753035317191154599231637),(21,9445872501803636400285),(33,9076843046387410083975),(36,75264192600716641195188359),(39,7305658333200229924999),(44,66527433515093),(58,76473081477271087094145172),(61,1067447680156934276),(68,77380144655277889844248736),(69,549711271537550547573542109319),(74,127008962543797),(83,12819292332),(88,83567179104280),(90,85222151471236),(93,100067639189659),(113,25389360799403214108672004),(120,689132662241525788),(127,8117526774614708363397),(137,508942495712141344),(138,212944427136656475319624056836),(140,67103500276666613709832339),(146,8191327264458348617881),(149,118209782145156),(153,69827176046639),(156,6457081081462845964424),(166,76472675441738631404036244),(167,98960341909556),(172,9224371956933029240979),(183,1253430),(196,1148518522240155671),(198,8228238735114278961292),(200,563003285842878496),(201,57732701861173651116753032),(211,9371648634557662142485),(221,8264843990133075779605),(222,6382978816356022435886),(254,1026919682631049351),(274,42540427886744548079856708853112152146),(282,220455974060076),(290,76472675432724834878128175),(308,30239925592079),(315,1144046262788169905),(316,126456656355462),(326,2271852729299684337512623165022254),(332,252569087933745495694482251782),(338,12953534641),(341,106115355779217),(342,1139538264443338925),(343,77380587593332631719485585),(347,9445818439365111021713),(354,105015239254048),(371,86322065752196),(377,23204081800107925638518321399979564374103378100374),(378,3285287),(394,3763397025106856566790),(401,9335097462319832473764),(403,106115557081245),(404,139101174472878),(413,9445872508950931742893),(429,12953575596),(431,106115690905654),(437,140200551833772),(443,628940642424331266672850813070),(456,172880392081264146262529107531130179043334),(475,74357129229057803783684231),(478,5131994371703983926928839302774917),(485,224306412503116),(497,123153825914967),(514,55528894382125),(516,74357830281905344559308966),(517,1148517422460141725),(543,123709689569425),(545,423386199433338905),(549,131956429430928),(550,1071984270166769830),(557,14351972260597132320786),(563,9445818463007429755053),(571,72544293892951421138469045),(573,990910679573102740),(577,9261364524272049627284),(586,14966907031),(588,999917878962077846),(591,29140413816857),(601,9445872506202152607909),(616,572019281996046430),(632,30226281675576530985721862),(667,123155570753600),(668,12913288357382778961998),(685,74357940935341591244529842),(707,213861857525859),(712,391859900516605972),(721,468429892825489444),(722,77380587606841781669765277),(725,1062977070777794724),(727,9261364533069014925476),(728,1747451633954234372),(744,9408979025203169960124),(746,9335137992517053178016),(756,9445854496203099398360),(767,1324114369768120326),(772,307042983687456031321362907180),(779,633898146676441616215547707565),(813,1639378441399312433),(845,1071984270166614182),(863,9076798002144061571207),(879,14905536733288342437946),(887,77078356066331794546524183),(891,1482816),(901,1153060608667254972),(903,46732801359897),(912,77682892848727232232439986),(913,1148555359436914863),(920,1153061708313116862),(921,1153058409375523029),(942,213856219611140),(943,8191210140627708854419),(944,216055242866692),(945,218254266122244),(946,9187541525778134745284),(947,213858904293420),(948,222652312633348),(949,3318039),(950,224851335888900),(951,68725181653069),(952,77379997225459182223335584),(954,3252489),(955,3318025),(956,3350793),(957,6494042131851214160008),(958,1581110),(959,3285261),(960,3318029),(962,85767611654165),(963,9445881522747390566557),(964,3318037),(965,3350805),(966,3186967),(967,1253440),(968,139104663568468),(969,3350807),(971,3318043),(972,30226281806182567836270598),(973,864760951134920726),(974,631425893596726662734110490784),(975,3318049),(976,3350817),(978,3219749),(979,3252517),(981,3350821),(983,3252519),(984,1148557009912430812),(986,3350823),(987,216057927548972),(988,213861052039244),(989,217707194990636),(990,216060075294796),(991,222105241501740),(992,224854020571180),(995,3285297),(996,633901773564549400997741961397),(999,1499200),(1000,3350847),(1001,9445872508950864920789),(1003,3252549),(1004,33853944789819434383802372),(1007,3252551),(1008,3318087),(1010,222657145061452),(1011,14942268070955837972498),(1012,217709342736460),(1013,14647120165776485146642),(1014,14757800630218742456338),(1015,218259904036963),(1016,4132476041012858945552),(1019,3285329),(1020,2990417),(1022,224307217989731),(1023,216060880781411),(1024,222108194734179),(1025,14757962780698666025018),(1029,3318109),(1031,4649011904371877331020),(1033,144128933447737351),(1034,3318111),(1035,54429382639636),(1037,15053110685878018850874),(1038,524342),(1039,1955562061586669551620),(1040,1044962122311188663),(1041,5192923329040936284947637360558236),(1048,140202833862860),(1049,77380587633871627382128813),(1051,633901773896676373164203933900),(1052,5192923329948036532075826305982661),(1053,633901773527669425848832401556),(1054,9445881516151260635312),(1055,508960088569397265),(1056,8855464076159304409142),(1068,8154420226473410658320),(1137,9298185950421410783316),(1161,10847144930335655092230),(1166,463924093772251215),(1167,8855473083358559150134),(1168,69827377741886),(1169,51682885672982),(1170,563009333223923780),(1171,1148557008704118973),(1172,69825297276990),(1173,77077323026176458423279776),(1174,46732935602201),(1175,9408812373322977894598),(1176,382835107532316694),(1177,3689546993467687747588),(1178,391843406298685460),(1179,572024230469492798),(1180,1153061708313116883),(1181,125352446664809),(1182,67624126308374),(1183,123710025089228),(1184,4685909891720541560857),(1185,51682885394454),(1186,959353042293014660),(1187,77380587570808037050065044),(1188,34088551882774),(1189,5192928284428313445018814343053364),(1190,9445881522748330311893),(1191,3136189716049103593478),(1192,9408839395470833500310),(1193,1148536666665402521),(1194,84122774159492),(1195,10268893316),(1196,45633289560089),(1197,906210194015852816455990435893),(1198,495453140528439366),(1199,9408979022452780179644),(1200,8302025742199402438809),(1201,544751650374046837663964233792),(1202,192970331111500),(1203,9408979022454189686972),(1204,1148557007965921461),(1205,9335174030110970544343),(1206,77077323035185857238147232),(1207,8302007694811517321352),(1208,140200551858348),(1209,119307280056404),(1210,1153061708514443439),(1211,119307280056406),(1212,633901471665230462959920070780),(1213,54432134520902),(1214,10268180534),(1215,100615515013144),(1216,345767763420896643920314722378558913904790),(1217,69827377872990),(1218,1108020213608800409),(1219,572017632124526614),(1220,572017632124526662),(1221,12147228696),(1222,47834460618772),(1223,69827377872958),(1224,9445881522748867313852),(1225,572008834085085206),(1226,572025878461554743),(1227,127008022601863),(1228,9408979022453115945148),(1229,8412724170455587283040),(1230,572019281996005438),(1231,30240126828564),(1232,549711874266452900061037904020),(1233,100617327526020),(1234,42041906573270440252408935167459459104),(1235,96113661366432238636785710),(1236,9445872508951536042172),(1237,1148557009375109213),(1238,139104663273524),(1239,3320765255823988736044),(1240,1148550412171165868),(1241,117107988676660),(1242,9003024538847128756372),(1243,8265033158360258347104),(1244,9445872513898734067869),(1245,77380587606836832189685934),(1246,9335025395928627650708),(1247,995415378712182941),(1248,121510330744989),(1249,100615783448604),(1250,85772175065116),(1251,1153060607593439420),(1252,9445872508949925167261),(1253,8855464059666629992472),(1254,117110270566547),(1255,7748456756011550802067),(1256,959367336481177747),(1257,604181237950540163048856125588),(1258,1013428677844189334),(1259,69825498669118),(1260,1139534415481462938),(1261,77380587521269540660576461),(1262,139103053660317),(1263,46733808017428),(1264,9445881507353825247385),(1265,9445872513899069612189),(1266,8191340745016902598798),(1267,73752518749803148616515732),(1268,1153060608667254963),(1269,9445872508951737270445),(1270,572008835561537558),(1271,127007486173270),(1272,2039872),(1273,68727664812061),(1274,14967038078),(1275,2039862),(1276,117108257235078),(1277,73752924578172770226217093),(1278,8523849820),(1279,571992890495352870),(1280,83023128215684),(1281,5111771407403501709985382514655396),(1282,5570469908),(1283,33854018585810625662386222),(1284,2576143351784017104486727181410367),(1285,9445881522749001547998),(1286,779210707002597511),(1287,623995533130310267332200071364),(1288,139100905971886),(1289,3691421732),(1290,3689754181594427990020),(1291,4612194984565888819236),(1292,572010484829143110),(1293,139102919516317),(1294,571992890495336480),(1295,3837386668333064380454),(1296,34088551882790),(1297,139100905914525),(1298,99516339626118),(1299,75566866777478066511241399),(1300,9335178533710396661980),(1301,69827377856604),(1302,571992890495377446),(1303,76473634987712128990462130),(1304,436895898602479645),(1305,9445881521099734106327),(1306,4685909894469454929945),(1307,4649007398023202455628),(1308,8855464076159572877366),(1309,68727664812117),(1310,3691421716),(1311,9445818464106941382829),(1312,8560320698775009263749),(1313,53330676531225),(1314,77078319244940828349309135),(1315,140204578291884),(1316,423386198426705945),(1317,4685909891719534927897),(1318,68727664943149),(1319,4686036011753440526385),(1320,106115691421853),(1321,508960090515308561),(1322,810733700538114069),(1323,114905475416096),(1324,130300517498972),(1325,2140029502323630850052),(1326,414377898519330836),(1327,633901471333153050184327233708),(1328,9408839379524223475862),(1329,131956697178221),(1330,201764276387884),(1331,2039860),(1332,69827377766485),(1333,562996688169050163),(1334,15503515702),(1335,81919790981188),(1336,127006076666023),(1337,131404458352762),(1338,8117414171977224265868),(1339,382836208453320729),(1340,125350030385157),(1341,37783101313563761207640132),(1342,3209981184398831304711),(1343,9003056068993059692581),(1344,8254824468),(1345,563000536660877337),(1346,12214247444),(1347,100061262815257),(1348,563009333223923732),(1349,10268852361),(1350,103915996954781),(1351,8389361747),(1352,68725986992196),(1353,9224371956933029675165),(1354,1148538865957093533),(1355,382835108740366361),(1356,71333560125763489279221905),(1357,81073589989720068),(1358,79172421296209),(1359,14967038156),(1360,66497856775238581375606917),(1361,9224227824150620070045),(1362,8301953676907440742550),(1363,864776896871931929),(1364,69825297104947),(1365,436895898602283028),(1366,436900846605959197),(1367,391858252256043033),(1368,400193166961083209151281384770185281839110),(1369,609126650398519927660924878935),(1370,4612122915425703338009),(1371,9335151512112632447140),(1372,108308070047826),(1373,113263389155483),(1374,9445881522749001547966),(1375,23386869882627013968337878864188289554885959106564),(1376,314473646348514927369418973228),(1377,117661771554950),(1378,30240126844950),(1379,9002984002601855197205),(1380,1139532216055480524),(1381,139103053717710),(1382,117112149426308),(1383,391851654179504150),(1384,9298240002412830990441),(1385,47833453846550),(1386,67102393602628779622187150),(1387,8117436690524915531916),(1388,1148555359906676919),(1389,238708374114467845),(1390,8117414157133615890579),(1391,62870636653085369849487502),(1392,8389361715),(1393,68725651185684),(1394,391851654179504153),(1395,72845455256526777146785932),(1396,1148553160883421371),(1397,4868332964280174423327107244474504),(1398,76473745654672370307825840),(1399,9335025395928627650713),(1400,8117553784115428565140),(1401,46732801359901),(1402,33854018585804027250196524),(1403,29017651170518961356374044),(1404,9298023808193998979227),(1405,109411541114962),(1406,6715263423303387627569),(1407,67626274054214),(1408,1080990362527146085),(1409,9002984003701568995476),(1410,35737349365785),(1411,9445818464106941358256),(1412,4058752127208035762198),(1413,6715317487940734992405),(1414,936844940499099784),(1415,572024230469492830),(1416,562996688168656916),(1417,66497856833787026402869393),(1418,74357239914028594649227462),(1419,9076811514592278274246),(1420,391858251249393671),(1421,9445881521099733999806),(1422,1144046262788087982),(1423,38387490413869084560539692),(1424,468430991934283783),(1425,8781695141208258961583),(1426,38387564232378275183771710),(1427,77380144799411771631329440),(1428,9445746394417134698656),(1429,77380144799408473029337248),(1430,68727664943205),(1431,8781505959783715618961),(1432,9076811516241478590614),(1433,524340),(1434,9445872513900143747260),(1435,131954348261430),(1436,9335137996365948010660),(1437,8191210148874247389329),(1438,68726725189661),(1439,495453140528439334),(1440,9408852906269715611798),(1441,4685981960860727042096),(1442,544992186539229222),(1443,1148550411634352305),(1444,1139534415213011092),(1445,562996688168853533),(1446,9076870068535266418886),(1447,77380661402831873436532908),(1448,37783101318059662709923844),(1449,9445881518899099713708),(1450,77380144799411771899838671),(1451,348491185633614272747359012979740235178194),(1452,631425893449098665299034153170),(1453,98961750958101),(1454,98966516178965),(1455,9261305965378909757502),(1456,1747442840008957956),(1457,3136320334185749331972),(1458,9445881522749001416894),(1459,1076490610653593648),(1460,1787959290313760772),(1461,1837530776884428881),(1462,69826371133531),(1463,123315119582654135588864081),(1464,4169459613798752714829),(1465,1139541013222080686),(1466,9003096603039176081581),(1467,968371786755506323),(1468,118209647976595),(1469,53332018634781),(1470,3173083187703512612868),(1471,37480722248671019093557292),(1472,47832917008403),(1473,34088551653395),(1474,572010485097168925),(1475,572010485097603104),(1476,1153061709319692478),(1477,633902378470248625024578281678),(1478,1148540514956067020),(1479,391851654649405465),(1480,9445872510600199241915),(1481,140204712845505),(1482,88514981232656),(1483,9335025395928627847325),(1484,77380587633871627382005948),(1485,1823973793681547270),(1486,572019281996062790),(1487,34155991781788153232621605),(1488,69822679752751),(1489,9408979023552426025150),(1490,1004420927289540672),(1491,8191151602079091572878),(1492,508960090381459488),(1493,604184865318429938479120285828),(1494,563003285440167968),(1495,69827377897573),(1496,4648867771589467684908),(1497,9445602263833278414911),(1498,125358017388685),(1499,564567156693471044646867304605),(1500,8389361723),(1501,9408965508355497582782),(1502,14429642884),(1503,69825296998447),(1504,9408979022453853921468),(1505,3099395315889445421062),(1506,8781474434586324025489),(1507,9408979023553701462238),(1508,1153061709319749815),(1509,30239858483222),(1510,468430992672219143),(1511,468430992873758767),(1512,544994935452770340),(1513,30528771529027799841030148),(1514,3837386691975785865248),(1515,1121517267924459668),(1516,1135029716073300092),(1517,77380661380308928101482672),(1518,486445941273698372),(1519,1513271053555212304),(1520,9482446177196128600118),(1521,2515249074903823188992562502352900),(1522,77380587498732848476881044),(1523,33853944789819433645621292),(1524,69825297129531),(1525,1157565308946219072),(1526,1157494381789184064),(1527,2292152474295458453819199907217412),(1528,9445881516150925017278),(1529,544992186538844167),(1530,9003002018100078477460),(1531,572024229395554336),(1532,69823350923296),(1533,4501496501875354517541),(1534,563009334029361220),(1535,1004420926618452022),(1536,74357461157846294518423702),(1537,563000535318634528),(1538,5172638446277990141194655717916862),(1539,8117535783463230546077),(1540,105011884277854),(1541,9076766462650871070886),(1542,972895727079120967),(1543,69826370846779),(1544,77380661434359820882550991),(1545,77380661434358721370620077),(1546,9408979020803647135925),(1547,1085494518219399313),(1548,9408979020803647176885),(1549,1837521980522930254),(1550,633902378211998707192279056541),(1551,74357830281905344559374511),(1552,1148557009375109293),(1553,14757962747159199006766),(1554,9408947493957323702462),(1555,9408979020803646873781),(1556,9076798001594171441302),(1557,50583642480708),(1558,76473561164703735578198173),(1559,9408947495606255362220),(1560,1153061708313116865),(1561,131400163344478),(1562,42540427923887284501318277863484997789),(1563,73752887684684622807072900),(1564,9445872508951535935645),(1565,38388006931716396070641746),(1566,279794096063130213722599251974),(1567,77380587633869974691815598),(1568,9445881518900375175340),(1569,1824027674583752780),(1570,1783495277937418316),(1571,1121518367436087446),(1572,9408961006405808742613),(1573,9335137994716411764893),(1574,1080987069898653895),(1575,563003286044188704),(1576,563003284902903825),(1577,563003286044024861),(1578,68726725247067),(1579,633902378359595187678180262094),(1580,8523395679932774531204),(1581,9445881522748665798861),(1582,8892267488468502978700),(1583,9445881521099734130863),(1584,6493974569610130817159),(1585,9408961008055680303320),(1586,1144046262788169902),(1587,31435871794158843363450912),(1588,16174760113),(1589,130307430326404),(1590,1468220762757849127),(1591,68726255427661),(1592,1044931881714614281),(1593,574473698178451860763951825030),(1594,463906499438460975),(1595,463901001544548359),(1596,2089231806845254059076751080964100),(1597,468430992672694351),(1598,80274080735366),(1599,9799082121),(1600,98414478770258),(1601,35737148063761),(1602,1148538315999994054),(1603,454914145603756037),(1604,131407076188294),(1605,1013431426489106636),(1606,123709890928846),(1607,2619680866042317520900),(1608,88859811269309688327757847),(1609,436900846606229533),(1610,572025879736934494),(1611,9445881522748464226476),(1612,76473782561672966145056988),(1613,122608901873746),(1614,9335065929974743072916),(1615,9445872513900143747292),(1616,85768417222709),(1617,609136020532996765652402487430),(1618,3689691126247949647876),(1619,73753367372096930460377261),(1620,9003074085041173471396),(1621,9076770979996407218326),(1622,1148557007496159389),(1623,572019281391935567),(1624,38387453479846891496267846),(1625,77380661420849020725223623),(1626,9445872506202488479932),(1627,7084198304779726364736),(1628,508966138433806372),(1629,52232909922324),(1630,75566940623003906559590578),(1631,9003002018649834406021),(1632,9187469459386929922181),(1633,436878302859436054),(1634,436884899660742676),(1635,436895897662758937),(1636,4685909891720541642781),(1637,100067705356342),(1638,42540427933790804778689814218214670489),(1639,869294794445946934),(1640,9445881521099398504670),(1641,140202162692249),(1642,9445881514501254799550),(1643,9445881516150522241214),(1644,8191295734861366821014),(1645,8523368657784919343254),(1646,9445872506202152771741),(1647,77380587633871626241056925),(1648,1153061708514320574),(1649,9335178530960543547549),(1650,1148557008569901247),(1651,1787984030600568836),(1652,3556933651),(1653,9335065929974743187604),(1654,123157584019508),(1655,1148557009711145135),(1656,1148557009912340655),(1657,1148557009375518910),(1658,9002984002601856114836),(1659,9408879927867479834831),(1660,1080994217999245484),(1661,999917878962151559),(1662,1121518367436087431),(1663,5152341178370962201361577613508743),(1664,9076838537839242788999),(1665,9187577559523157352663),(1666,9445881507354093748381),(1667,1139543212782297220),(1668,508960090515251217),(1669,1139528917520195737),(1670,9335178518314481852525),(1671,1130525566757953671),(1672,76472860125378542650794137),(1673,549493036112338997),(1674,35738288889881),(1675,572025879736934462),(1676,9445818463007429755073),(1677,9003002018649833898131),(1678,77380144857966262831538351),(1679,138554573168781),(1680,1099005318040944804),(1681,69823350890544),(1682,9408852908469007302810),(1683,1153061706366836926),(1684,9445872510601273245907),(1685,9445872495206566863053),(1686,9445746397715736690841),(1687,77379554490087314971697305),(1688,252566065286988412263367589892),(1689,571992890495352854),(1690,571992890495377430),(1691,4685864843627626668057),(1692,9445881522748665733301),(1693,9076798003793396162695),(1694,72845344589573134576918664),(1695,968379483134885942),(1696,77380144848956864620781744),(1697,5192923331156408881806552664875160),(1698,30240126771225),(1699,1148557009375387823),(1700,1062977070777794597),(1701,77380144848956864486310063),(1702,53330676531229),(1703,77380661380308926557970608),(1704,7969961801733610045576),(1705,609136020754362200886062203014),(1706,563003285440184388),(1707,9076798003793396162710),(1708,9335137994716412084412),(1709,7932955736241568268438),(1710,1148557009375502556),(1711,13503584177088541343783),(1712,9335065929974743187652),(1713,1148557009039925461),(1714,12012920852),(1715,9335178535360133562461),(1716,1148518522240155798),(1717,1148533915738488982),(1718,423386197419933718),(1719,1144046262788145329),(1720,77380587593334832286630045),(1721,47834460635158),(1722,9408911461862038323398),(1723,71939646596776409890603142),(1724,1837528577726980174),(1725,1139514621720789020),(1726,88859885128367218314625030),(1727,127008962560183),(1728,1842018980395655174),(1729,6715425574331791884309),(1730,9408979025753060155582),(1731,423386197889835033),(1732,1040455223477985427),(1733,77380587633871626241040558),(1734,38385793133245025526792196),(1735,16949421718938937858779250646661087236),(1736,1044930232447017093),(1737,3689610048812018343940),(1738,15053110685878018891834),(1739,9445872508951536042180),(1740,563000534513369133),(1741,131957436235919),(1742,391858251249369095),(1743,1468229559052197894),(1744,4685909891719199383574),(1745,122601385639958),(1746,631424986976139899957829845014),(1747,3006791),(1748,9335097462319832539309),(1749,1139543210634780829),(1750,62128917061649),(1751,27204004159657838140555282),(1752,125358017388679),(1753,631423777755100336306609701014),(1754,572025879535558743),(1755,563003285574426644),(1756,1253428),(1757,130618134431408136),(1758,609136625549358436972127109254),(1759,3468379737510098706453),(1760,609136625549358436972127109257),(1761,1581080),(1762,594282856124500891624589729940),(1763,508960089911697440),(1764,279803768650400330518922051588),(1765,9261364524271848161428),(1766,936844940499165329),(1767,9445746396616225054880),(1768,896264160105914393),(1769,105181121517887267174752284),(1770,8191210153272293834887),(1771,4685909891720273322016),(1772,114905475432480),(1773,116561924366501),(1774,9798991877),(1775,77380587593332632860598448),(1776,344406965895083886101792406486083472400405),(1777,544996034964398118),(1778,633902378470275654319527960798),(1779,125357547167876),(1780,5192923328738667914020240177209492),(1781,454892702778163205),(1782,9408979023553500029150),(1783,633901773896676370955582980116),(1784,1153060606586691772),(1785,47833453633555),(1786,5192910944804581875748044407046296),(1787,37783101318059662709833774),(1788,95669055627419),(1789,77078356151936474907336882),(1790,3763487110843433541638),(1791,139103322218702),(1792,423386199231766547),(1793,31133160660864922755940356),(1794,9334903780586948034588),(1795,4169432590551519699012),(1796,9408839397120100843670),(1797,47832447107091),(1798,572024227046481959),(1799,76472675441732034132869265),(1800,140202699505868),(1801,17114587340),(1802,131956697145449),(1803,9408884439712303276198),(1804,131947905556497),(1805,1148557009912447198),(1806,76473782561670216627486877),(1807,9408852905719624155286),(1808,77380144799411770892746909),(1809,53332421533776),(1810,508963937866604583),(1811,1139534415213011140),(1812,6383294105168007757960),(1813,14757823148216879308818),(1814,35737148006417),(1815,100615448576132),(1816,69826371084375),(1817,572017629976780822),(1818,3763487110841554223108),(1819,38386900045993434027507756),(1820,46733204037657),(1821,140204712927415),(1822,1022438075987951764),(1823,53332622811168),(1824,3763342978061292322820),(1825,8486529194685113376822),(1826,138548733771830),(1827,9408979020803512828085),(1828,191870819483724),(1829,307037240588872628475169177628),(1830,1992455546985175367684),(1831,9372026980363983577262),(1832,30225543846347628920061958),(1833,161079661477892),(1834,2140065532221906542598),(1835,106113073053720),(1836,77078356012306740623409176),(1837,572013781216305199),(1838,42540427911504256888247734213413306524),(1839,954848886466486293),(1840,8744747577974843482260),(1841,8781695141206178611372),(1842,3689587533012904591366),(1843,864795044384989340),(1844,1148557009375428789),(1845,1044962122311327879),(1846,1783478785128718412),(1847,68725181423645),(1848,77078245480485829779841196),(1849,391847256133115929),(1850,130857387729079),(1851,117661570228361),(1852,81917307691044),(1853,1148550411634647206),(1854,9003074084491283415204),(1855,9076870068535266394247),(1856,3763541157889266212870),(1857,508966138500735024),(1858,9408961008055076266200),(1859,9445881521099398504638),(1860,1071984270166507591),(1861,423386197419933721),(1862,4827785482278566801817606686490711),(1863,116561924366485),(1864,391843405828792327),(1865,549493036447842323),(1866,423386199232012307),(1867,121502545084448),(1868,4685909891719199383577),(1869,28715308994614063085436932),(1870,572008833883758630),(1871,9335065929974877429893),(1872,563003285439946777),(1873,9076622340864583655447),(1874,436884902143983641),(1875,68726725238869),(1876,126457663250599),(1877,279808000370424894123485380652),(1878,8523849836),(1879,572017632124346423),(1880,4686036006804967137335),(1881,11073396756),(1882,34156176249234388490338350),(1883,126457663250575),(1884,17114986961677228093904426061900455940),(1885,2089231806845364757556692634509333),(1886,454892702778204165),(1887,222852783928994738480156295172),(1888,3959857188),(1889,572024229798355023),(1890,8302003224201131196573),(1891,122408203811973330150506500),(1892,68725584339012),(1893,46733808017433),(1894,69826370871355),(1895,1842033274382549031),(1896,15089828512194930057237),(1897,1842018978516606982),(1898,15053106176229332729888),(1899,1842020078028251140),(1900,8389492795),(1901,73751153519583464705466516),(1902,62126769553453),(1903,508967238012370989),(1904,108307734503444),(1905,5132063715691100230139965900783764),(1906,5192910944804581848725343641469021),(1907,508960090515578897),(1908,4612235519711716900941),(1909,1482806),(1910,1013431976379195575),(1911,1819524072808636460),(1912,5192910944804508061749052024553624),(1913,563017029469773901),(1914,9408979015306290381007),(1915,1139540463197888669),(1916,91813382119446),(1917,66498188942734347585355909),(1918,554003234286264358),(1919,4685981958661636603942),(1920,240189082819664412155060797484),(1921,14610114074992051601452),(1922,468430992672546863),(1923,9335115478367811158180),(1924,508963938873499696),(1925,508942496181723153),(1926,83568722632727),(1927,15089828495700107870212),(1928,9408979023552627589310),(1929,123616465476733266517180420),(1930,572024230469156911),(1931,53803323994527483543601180),(1932,441403896880578610),(1933,572025878461669447),(1934,572025877991931983),(1935,72846525433434467273851046),(1936,31435797993673398306627605),(1937,77078097843478997297914022),(1938,1148557009375518903),(1939,8389353557),(1940,59926940893229),(1941,68727664844845),(1942,1819524076835577921),(1943,83568588398613),(1944,123709890871453),(1945,69827176177711),(1946,5132063715993626837453504102244504),(1947,4501469469831491633191),(1948,572024230267854903),(1949,77078356151935925822595229),(1950,3689691126247949672454),(1951,3689740674640413638676),(1952,310765968152494085),(1953,4685936904520669257750),(1954,6641395388264651079732),(1955,4685981960860726730799),(1956,77380144799411771899764896),(1957,55528894341140),(1958,76473450434700800018735264),(1959,67102135280663800793243798),(1960,139103321440310),(1961,132506520682669),(1962,4501505510174121058354),(1963,1044962118283944007),(1964,1148541615004565708),(1965,16617317571325542482079106699482030086),(1966,869246410968178713),(1967,74357498236005667501957255),(1968,9408915964910768808070),(1969,123710025187532),(1970,2361467000100808409132),(1971,5172633493308612027649046307143830),(1972,1837538475210555468),(1973,382835107867820037),(1974,572019281391763503),(1975,9335079391288017813558),(1976,3763586205431351590988),(1977,9408695262138332397718),(1978,1783494178157273166),(1979,9408663734191759081622),(1980,139103052759068),(1981,633901773675207332047558770848),(1982,67707963033333395198836788),(1983,88520954478620),(1984,68726725247027),(1985,66497561474192870334038068),(1986,1013415480079679516),(1987,1112516666678870180),(1988,3837386691973973352455),(1989,1157564208629153856),(1990,88859885128367218314625047),(1991,981897980075548813),(1992,1148557008100139191),(1993,77078356079876674463203382),(1994,1157564200911634496),(1995,77380661434346623453364278),(1996,68725651185700),(1997,91812912316438),(1998,67102024384000181699788852),(1999,2039832),(2000,9482765964655509372982),(2001,4685914399718014181426),(2002,9408979015306290380975),(2003,37782363340203724858834988),(2004,4501446951832817950759),(2005,1992356458997481521156),(2006,3689754181594427990037),(2007,3726688205987186515988),(2008,139644487065687),(2009,508960090381033489),(2010,1819489987813892140),(2011,1085491219885859020),(2012,67102024384000184250007604),(2013,631425893006340754539971584148),(2014,8892371075658985816209),(2015,1085494516071653521),(2016,9076622340865188479126),(2017,139646432968758),(2018,76775645023141753464963222),(2019,77380144799410672119685280),(2020,106113677393948),(2021,1499160),(2022,5756032705080064180249),(2023,12282159236),(2024,35738087776288),(2025,8264952076524132671509),(2026,8254824484),(2027,1139543212245418148),(2028,1139541013222342862),(2029,136894902345753),(2030,8855247886883912065045),(2031,810733705034899477),(2032,344407298648360227072717044857660658319505),(2033,88520953921552),(2034,122601385386006),(2035,8117553768722064375948),(2036,1008875041712414745),(2037,255033179546521786635035754500),(2038,4169459613798484017169),(2039,247613700556247612207537471494),(2040,508960090515693600),(2041,1153061709319823535),(2042,9408979022453115568285),(2043,9335137994716412084388),(2044,247614305129941456860542590996),(2045,238708374114541573),(2046,72846340961463739788607638),(2047,1085491219885859022),(2048,132506252427473),(2049,29138400387077),(2050,46732935602205),(2051,77380587633871626240901277),(2052,5172640920342170968594467619774485),(2053,29319661241965289094422553),(2054,5192928283521803124359080448532505),(2055,139105066819761),(2056,116561924366471),(2057,117661570228367),(2058,9445881522749001294014),(2059,9445602263833278513312),(2060,983104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716604,get4 s2716604 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716604 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37825d9c1a51765 0x16644c64de1826a 0x27aa80dc059133e 0xe2c281835b1f6e) (w 0xacc6ef81d31bea 0x4d4242846b11a2 0x14b429280590bb2 0x24b444f501d9eba)) (q (w 0x407417e88b30606 0xab41ad8224a03b 0x247c4208ccf0b12 0x37842c882fd0bb2) (w 0x14b42928451090a 0x407402c86531eba 0x35c2c842258606 0x1642667c5251f72))) (q (q (w 0x1bb46674de19bc2 0x27c46e182251eba 0x1df480c80590bba 0x295455588849f73) (w 0x237415987871cba 0x222272ec55d08d6 0x24547ee87871556 0x114466785df1cba)) (q (w 0x1642ec81350dda 0x27c41128f5d0a4a 0x37846e190191f72 0x27c42428f5d0a4a) (w 0x896181877d1b86 0xcdc52a85910ef9 0x8966e182250662 0x3f742c882fd17c1)))) (q (q (q (w 0x1e1e02c81350bc2 0x1644221852d1fa5 0x26dc4564a55826a 0x1a0438c85b50722) (w 0x42c08383a51fde 0x1642288923091a 0x29545ad889507c6 0x40646e186ed0f0e)) (q (w 0xc0c11287510e9e 0x24142ef89028723 0x89439e88dc87c7 0x35c80d42258722) (w 0x8f45388f228723 0x89445c47878d86 0x240e309867a844b 0x1c224dbc4d708dd))) (q (q (w 0x185411e4a558a16 0x1b9460f870b17c3 0x19ca667c7090d3a 0xefa6f0c6150492) (w 0x11347fe8e5d825a 0x288c0e382170baa 0x2a8e551823c9e47 0x325a7aec61307a5)) (q (w 0x3ee6511833f0c86 0x288a7f7c6450ce1 0x1ac4370899118be 0x142c3864c5f8c1a) (w 0x7fc7ab501d8dc6 0x25c61b68970a03f 0x288c19f863f1e45 0x16a46f88dda9e47))))) (q (q (q (q (w 0x1aac59a869d0eca 0x1d962f7860d0e92 0x37c645b8c5f10f1 0x32a2810c0a70341) (w 0x29c6004ca98bc6 0x408e3248c969803 0x1e62812c64f1579 0x14945e45027820e)) (q (w 0x29c35282f2a053 0x2dce3728b7285e7 0x1c3430d80a71545 0x186428f87049547) (w 0x40b64d382d8a057 0x24d2817c3db16fd 0x3fcc5115031836e 0xaf44d750339bd2))) (q (q (w 0x40de1f58836a06b 0x288c3848b730e15 0x409680a902496e7 0x3d6281cc31b0681) (w 0x33c47fa503ba02a 0x40de81b870499e3 0x288c11e861d0e15 0x3f0610b8fc0a07b)) (q (w 0xc8e30d84b30645 0x2c8a259c7170cc1 0x18a47554b238c92 0x2dcc1798c009d57) (w 0x1b2c2c486b10646 0x2a860778aa085e7 0x11a25b9c6cb1f81 0x289c19280bd09a6)))) (q (q (q (w 0xee42e940bd859a 0x134e35585d0864b 0x4922e8c54d1c11 0x128c74f4125894e) (w 0x304639d8c109803 0x377a2d2c6b90b49 0x71c7624ddf8e9a 0x2ade3588ab69c13)) (q (w 0x40aa60fc6cb183d 0x155c60a4e9f8d62 0x18261218608982b 0x39c25a1c5df1685) (w 0x1ce469c4e718d8e 0x3b1639c8fb89a73 0x317a045c00d0115 0x7044d04c5f8e72))) (q (q (w 0x287e1018a1e9343 0x244a60ec3671839 0x1ce44a54913800a 0x1f263a687c89297) (w 0x30d2551c6b11545 0x16940154c358bd6 0x169601a8f3c8057 0x22a506c1c31419)) (q (w 0x39408c408b87a2 0x30763a28c1c8233 0x2a8a4a5c33d1295 0x70c1de4aa39446) (w 0x2d947d28d8a877b 0x3ee681882249e7b 0xdd461fc36d187d 0x40bc3304fc18dc2)))))) (q (q (q (q (q (w 0x7a672981e8a057 0x1cdc451900b1201 0x1af4370900c9ca7 0x3ee444c89010886) (w 0xc3c43282251ca6 0x33c443e4e5393ee 0x1aac46e8895200a 0x2f82678c9f71ca6)) (q (w 0x2f86384870b0dca 0xab411e4e539446 0x3ee6551869d0dca 0x2252805c3a10b55) (w 0x3e7c112900d9a6e 0x33c61848cf113ee 0x333637185031999 0x260610986cb1301))) (q (q (w 0x40be34a86a105f1 0x3d3a678ccf111b1 0x18d259dc0a71676 0x152c60c4da79b4e) (w 0x3fcc61f8cf2a07f 0x2642820c7390dc2 0x6a409e4b999732 0x18e65328638a087)) (q (w 0xbe42eb84951ce1 0x2f411e82170c92 0x2f61b586c70b12 0x363a10bcba706ed) (w 0x2e0422880d5021a 0x33c45ad886486ef 0x299646c8309061e 0x28b205ec2cd0179)))) (q (q (q (w 0x8ec3c34b5b9c82 0x1c644a78a80974f 0x123c50c803d0806 0x3a02678c4510a5a) (w 0xf414c84e309b2 0x28646788451091e 0x1c7a14cc4510a5a 0x14b450c8e9d203e)) (q (w 0x1ac44db870c9b1f 0x2f411e49b78c1a 0x186c80e83d2817b 0x1b843588a23017a) (w 0x114451840bd9646 0x263453f82de9463 0x29fe02c85d901b6 0xa6474ec34d1b1d))) (q (q (w 0xa6602c85d908a2 0x3cfc80ec53306ed 0x2372822c443021a 0x185c3c350479e4a) (w 0x35d42a8861798d2 0x33cc31d8cd106da 0x2374824c6e10e72 0x412e53280590bb2)) (q (w 0x31a411e86151079 0x1ce46798cef06da 0x412e825869711ba 0x208408183a51ae5) (w 0x1642ec82131ffa 0x24242ee8910a09b 0x41462ee88d4a09f 0x234c829ca6500b2))))) (q (q (q (q (w 0x266c47d5055a096 0x16cc14c88d09337 0xbe41a2871ea0af 0x174c22686a50c4a) (w 0x286424783a50206 0x226482cc52d0d96 0x84c02c85d908a2 0x2e846915057a0ae)) (q (w 0x2e0406e905b9c82 0xd34516901b1632 0x16cc2288299115a 0x224474e88988533) (w 0x23e474e88aea0bb 0x1764228905d0532 0x89482a905700b2 0x166416f429994ca))) (q (q (w 0x415e5328059131a 0x225482b80d71f95 0x9160e38244a0af 0x35c412e86150299) (w 0x2d7472081cd1ef2 0x219406080db01ba 0x28b480d8b191702 0x1144453834d0722)) (q (w 0xa643a6855d0b66 0x2994112905520ae 0x234c82988d3112a 0xe4650988b68533) (w 0x323c247501ba09a 0x323e2968e9d1432 0x2c64829c25d16b5 0x323c44188ad185a)))) (q (q (q (w 0x37406b846f09ae 0x263453f904d0196 0x16cc11284512036 0xe3465481e1055a) (w 0x4124358860d0b4e 0x299402c85d90b12 0x228c826905c985b 0x8942289049185a)) (q (w 0x176414c8589055a 0x35c2616ca6500b2 0x323e3a6860d0a2e 0x323c41185130741) (w 0x169c0fb8c2d0e9a 0x176423585891952 0x2994112837900b2 0x208e14c860d0d62))) (q (q (w 0x135c6ae82ff10e9 0xe344c6846f01ae 0x1642ec84510b4e 0x30b6532860d0d62) (w 0x50c09e8031204d 0x163422880d7036e 0x317c42e501b844a 0x1a5c80d82ff10ea)) (q (w 0xa644688a31185a 0x24747688c1a985b 0x135c6ae8911116e 0xa64228898d08de) (w 0x284c6f848239046 0x78434b83910e72 0x208c1c68fd70b4e 0x1ac402c85d91462))))))) (q (q (q (q (q (q (w 0xe4653282990c1a 0x2adc411c1e105b1 0x317c57988829463 0x22b415d8a310d2e) (w 0xa6461683911202 0xa1452b867a8723 0x21dc0d88a318706 0x1ce44c8894b09ae)) (q (w 0xe444518f831132 0x1642ec82250dda 0x1834358858d14ca 0x11ca1c8c6530532) (w 0xf44a784711eb6 0x406c50c8cf1091e 0x252e2c684510a5a 0x35c79f810b204d))) (q (q (w 0x3f5a4a7c58d08a2 0x11cc1c682df03c2 0x16d42464a5788a2 0xb944a588d095e7) (w 0x16e41358e40985b 0xf41a68a2d0e3e 0x14b450c894b1326 0x2994112805908a2)) (q (w 0xaec58c8e509297 0x252c4568c5f869a 0x295c06580dd185a 0xe4414c858d08a2) (w 0x37ba1c8c895044a 0x1d3430686b10dc2 0x23746ae851716ba 0xe461c8829908a2)))) (q (q (q (w 0x35c7e58c5f114d 0x11441c88a570196 0x225414c858d044a 0x107426683d28533) (w 0x1ce46138d39192e 0x162c8278dfb1842 0xb1e35a82c7208e 0x5042958e911c69)) (q (w 0x6dc221810d155e 0xe4622880c701aa 0xe441eb85dd1949 0x2abc0a0856d006a) (w 0x16406381b7021a 0x1144238846f003a 0x21b42ee886e899b 0x133452bc3071297))) (q (q (w 0x413c4cd8e431356 0x89402c82c72096 0x4162163c29914ca 0x299402c85d908a2) (w 0x26ae16388d10426 0x17642288e9d114d 0x3086532822500b2 0x2342613d01d0885)) (q (w 0x26ae16389ab1842 0x295a610c2fb0531 0x266c6108e431282 0x299402c82c71356) (w 0x33bc0d342c78532 0x26dc508833d131a 0x3f5c1c683070d2e 0x11440fa8ab70d3a))))) (q (q (q (q (w 0x21724cdc2c70532 0x2c2c0dd89411992 0x26dc19e899b131a 0x3f5c34e838d05f6) (w 0xb1c18381f5156e 0x6ee14c822508a2 0x1ad45088b910479 0x250682888d2858f)) (q (w 0x18fc7318dd1114d 0x266e16385d90476 0x135c19d8c2100b2 0xa64532845108e2) (w 0x26ae43281bb0e9a 0x1b846688d391061 0x309a418c74d11ba 0x89428b8b0b069a))) (q (q (w 0x26dc19d899a936f 0x20c42d9874d08a2 0x26ac5328c2100b2 0x250443282990376) (w 0xa641838a6500b2 0x2cd43e483d29063 0x2adc28185130d3a 0x1d3441881f51fee)) (q (w 0xf8a0ddc2990376 0x1a3c38442999602 0x385402c43e38d3a 0x393a3e4c1bb14ca) (w 0xbe405e883184fe 0x84c36582e51e2e 0x2f66bf8e750832 0xb3416e87871145)))) (q (q (q (w 0x186427380bd0572 0x34842d3847103c2 0x35cc1c6810320b2 0x11442358485131a) (w 0xab410986b10376 0x299402c85d90b12 0x2f63e48d7f074a 0x21bc79f81b71ff1)) (q (w 0x2634228847107ba 0x28540db8f409337 0x266c2ef891d10e2 0x6ec02c80bd09b2) (w 0x11c41ee87c90b1a 0x2994112898d08a2 0x22644a7886a817b 0x3ee205ec7c9017a))) (q (q (w 0x10644ee88751646 0x2fba4a7cd7f1cea 0x253c0db810b01aa 0xe946b9848d014a) (w 0x11446bf821320b2 0x8943e480590bb2 0x3f7c0dd8fdd14ca 0x227406b886e929f)) (q (w 0x3f747e985df129e 0x6ec5328059017a 0x227c2ef889c817b 0x266e0dd88d6929f) (w 0x266c4d5c5df11a9 0x2f617f80bc9337 0x26de47d85df11f9 0x229a52bc39110c9)))))) (q (q (q (q (q (w 0xe3469081e1133e 0x22543e486b1131a 0x8c47324ab7817a 0x13641cb8c2a9603) (w 0x2c04585c81b078e 0x3b443ed87fd1a26 0x229c74e82bb1632 0x114437680cb01ba)) (q (w 0x1f242c680590bb2 0x16cc5328225017a 0x2ade44a88d1156e 0x16b440d85831a25) (w 0xe3465281e1078e 0x306c2378c5f05b2 0x1642ec8451123a 0x3742c682bb1602))) (q (q (w 0x2ac25c8ca3d0196 0x344c585834d0a5a 0x1f6c3d68b910ffa 0x3747688b010ec2) (w 0x2c642c68a3d0196 0x247c4db84510576 0x1bb405e8ab7129e 0x6ec532822500b2)) (q (w 0x348205ec7c90d62 0x1ac44c6838d1d66 0xbfc79787fd8f92 0x299402c899b112a) (w 0x26ae4d588d6936f 0x2c6428b824516b5 0x11446c18fdf10ea 0x16cc11289b7017a)))) (q (q (q (w 0x17643e48589055a 0x35c0608a6500b2 0x9163fe80dd0196 0x23747bf90530299) (w 0x229c58c8b5d1ef2 0x2f42ae8451048a 0x29fc2ec82ad0b66 0x1f242c486b1136e)) (q (w 0x37406580c1044a 0x91653280590ffa 0x3fd2558cba72011 0x2ade43c87870476) (w 0x34c47bf86ef16b9 0x9145588ab70576 0x1ff406080cb01ba 0x2f42ae86b114fe))) (q (q (w 0x162415685b3136e 0x299402c85d90f92 0x177c46b40bd912a 0x16405e89aa848b) (w 0x25205eca650376 0x1bbe3e480bd1dc2 0x1ff653280591336 0x23424dbceeb0179)) (q (w 0x8944db85b314ae 0x26de05e83070ffa 0x31c06a8f131835 0x242c438891d099a) (w 0x21ba266c45111fa 0x13342ef88fb0722 0x26dc48f830700b2 0x16411287fd05f6))))) (q (q (q (q (w 0x6ee05e81bb14ca 0x1bfc37e8abf034d 0xddc171834d067a 0x2abc69884010572) (w 0x31c08680d101aa 0x16a42d984510886 0x7d435885d90b12 0x2f406082251dd6)) (q (w 0x1640dd86ef0f92 0x2f4183886514ca 0x2f653280591336 0x24a438c8bf71411) (w 0x6ee7918cce834f 0x220c28e8fbf1ca5 0x41c09e422590a6 0xe46085813c86ef))) (q (q (w 0x3d2c16f81e7103d 0x367c25e848c899b 0x123a377c7e10fca 0x1bbc25e86fd8216) (w 0x147443e46ef8fca 0x1f26777837e8dff 0x26f23fec4390af1 0x40524cdc0eb08c2)) (q (w 0x147466e436186c2 0x249e493895e936f 0x23b2504c63f0cf1 0x253252bc8e71e4a) (w 0x20ce35986e11066 0xcdc72982a10715 0xdcc1bf88ca8543 0x375c2b54a7f868a)))) (q (q (q (w 0x2ade15c82f89563 0x2afe3a687391201 0x2c2e03680fb0301 0x5540c7843f0135) (w 0x2d6e04281a0831f 0x2d764e88b0b001d 0x2e4612382410cc5 0x23625d3c2351845)) (q (w 0x35bc1164bef8602 0x9d613a823c9843 0x1332611c5891cf9 0x2fbc4534c278512) (w 0x20845b98b1c97df 0x1c241f186a10b9e 0x36f2615c2130d96 0x173a616c2130d96))) (q (q (w 0x946e54c5f98ca 0x3ec6e281810e1a 0xef2632c50f038e 0x281482c4cc981f6) (w 0x33c66b28d6899bb 0x4f40818cdd11da 0x225c47088bb036e 0x28d44474d31817a)) (q (w 0x34e626b851d1106 0x6a48218ea306fd 0x50c1428c709adf 0x6cc1124c718706) (w 0x7846b78c71036e 0x1b2c16d82df0572 0x40c09e42258426 0x108c4f58ffd1b07)))))))) (q (q (q (q (q (q (q (w 0x228c0db852d0ad6 0x3c9410982251132 0x22fc66e88ca844b 0x3c9411289eb9126) (w 0x30aa112c2131a62 0xf8c370882115f6 0x6dc441851d0e12 0x1a1c0f08d6f18e2)) (q (w 0x1b2c16d82df0572 0x3f3a1f1c2131a62 0xa6c5b9822d00c2 0x6cc44188531446) (w 0x7846b78c71036e 0xf8c16d82df0572 0x3bba1f1c2130d96 0xdfc3778afb851e))) (q (q (w 0x15ac71f84250706 0x367e29686ef946a 0x35a26dec1b70b66 0x8f41668dd19b06) (w 0x15441e985191066 0x228c5e48ff30ab2 0x226444f81b71b7a 0x8941098d3107c6)) (q (w 0x2a9c53f9014844b 0x1474283851907a6 0x40c7f243e38e22 0x20cc1b58f770e5e) (w 0xb6c37082b907c6 0x89444988bf13d6 0x89610986cb1a62 0x2f44708cdd14ad)))) (q (q (q (w 0x84c66e88dc87c7 0x29fe7598c7093d7 0x1b4c8178a730b9d 0x3ff430a870d0d3a) (w 0xef44294a738d96 0x4fc07d81b300a2 0x29cc0818fcf027a 0x194c1f18d391106)) (q (w 0x35ba1f1c9eb0426 0xf8c55f4bc99aca 0x84c5e4873913d6 0x3ef451143e38d96) (w 0x6dc0d9888310a6 0xf8c16f81e118e2 0xf8e10986cb1792 0x416433f8457034d))) (q (q (w 0x228c0db852d1c7e 0x194c39c83e31132 0x1c320d3c2130b66 0x784116824d1596) (w 0x1a6c16e87870c8e 0x84c15c86a5059a 0xf8e1098d690dc2 0x27ae10981b714fd)) (q (w 0x50c081805107c5 0x1a940214c71827a 0x1b2c6b483e316ba 0x2d76441851d0426) (w 0x3ec698c0610779 0x214c5ae8d6f9f9e 0x147463881a50366 0x1a1c64d4b5d9106))))) (q (q (q (q (w 0x288c16d87231c2e 0x27ac470888316ba 0x84c36580bd1792 0x141c38649eb8dc2) (w 0x8b412984b713ce 0x211c6c882a70202 0x191c0a18dad00a2 0xb34167869b0f0e)) (q (w 0x1b3c24286a50d4e 0x2f444b86e10426 0x225e44c81b7113e 0x16244f3c1f71481) (w 0x283412788969483 0x3644153800f045a 0x50c6d68051108e 0x1a9416682cf0f0e))) (q (q (w 0x227c0db8d831ad2 0x69c3ac89eb1132 0x2fbc11282130d9e 0x113434d8ab2834f) (w 0x24a438c83450c4a 0x1b2c29690590cfe 0xa9c65b89a4849f 0x3e4c11685e1050a)) (q (w 0x1e1c39281e1055a 0x1a94166869b05ba 0x40c0288d690572 0x1bb45f6813d0286) (w 0x84c12788cb0dc2 0x274463f83e2908f 0x2a9c425851d1ade 0x2f445d8847036a)))) (q (q (q (w 0xf8e109824f1196 0x288c324829b1789 0x37440da8aa71096 0x232c1f182db0572) (w 0x69c44988bf049e 0x69e1098bef044a 0x337409e818911d9 0x26b447088bb036e)) (q (w 0x2f40d386930d66 0x145c43f41898426 0x1a744c041a78a1e 0x6560be870d032a) (w 0x20840f084191841 0xae4352869b05ba 0x84c53f42258426 0xf4c29f8df487c7))) (q (q (w 0x370434e8d8a908f 0xd141be8285045a 0x84c36582f916e6 0x11343358276912f) (w 0x14941d2822d0afa 0x4fc4a1849100a2 0x40c44b42778d0e 0xb7c15c81e104ee)) (q (w 0x2f240d3848505b6 0x9de05e86cb0426 0x19ae0858c2706f9 0x28340c080b502f9) (w 0xbe405380711b22 0x1b2c1098bc910fe 0x8940218c7c816b 0x213c05a86a5059e)))))) (q (q (q (q (q (w 0x19ac42b40b58d96 0x1a7462f484f90aa 0x94c128870d0146 0xa9c10986cb045a) (w 0x2224335888484a3 0x17400789d104a7 0x84c5e48d9104a2 0x2dcc42780a70d96)) (q (w 0x2d417c8fc5068a 0x2d610986cb017a 0x656126824b0329 0x21140ca8eb30459) (w 0x144053821304a2 0xbe45b980b5027e 0x1b2c1098bc9034e 0x10c61640b5817a))) (q (q (w 0x10e36586a5044a 0x14409f8a2304a5 0xdf40f08285045a 0x3f1405a834505be) (w 0x84c5e482f916e6 0x10e24280430d96 0x124420080351c69 0xb6c34382bf1286)) (q (w 0x49c09f800f0022 0x16cc0218103025a 0x2d64188e748087 0x6cc13b874d0085) (w 0x10e71d83e3034a 0x6641f881710901 0x27a44108281154a 0x2dcc35286a70d36)))) (q (q (q (w 0x71c19f8a23014e 0x22520b8c50f0426 0x2141e940438086 0x3fd44199022832b) (w 0x22e20ccc50f0e76 0x211a021c1890086 0x37fc3a68d710c26 0x39745b94225838e)) (q (w 0x21fc71d8225163a 0x208445d84191792 0x1a4c35989ad0b9e 0x12140c480430d1e) (w 0x1b2c5f786cf017a 0x2a9c1bf40438426 0x32fc1d1903d1106 0xda46c5869f08f2))) (q (q (w 0x1b2c17c8b73068a 0x1a9c5ab89e88313 0x34e43ac81890d42 0x33220c4ccf10d9e) (w 0x220c00788530a3a 0x4fc0db81b300a2 0x40c0968127027a 0x1acc5e482130312)) (q (w 0x121425b88cd112a 0x84c36586cf017a 0x1c40c9817c8313 0x29c114822b1446) (w 0x84c36582f916e6 0x1b40e3818e8327 0x92e78588d6831f 0x1b8c5af83b907a5))))) (q (q (q (q (w 0x9465118709207a 0x2d7c12d83b91f1d 0x1332129c6e30df6 0x94c70e85f51e8e) (w 0x3c42d802d04a2 0x64c632885710aa 0x179c0e389d11446 0x38ec05e8bc9034e)) (q (w 0x8a4113836916e6 0xbe41a2824b014e 0x17642f586cb0426 0x1b2c1098bc910fa) (w 0xd3c26641939aca 0x3ec1de884c8497 0x6cc093812d001e 0x4f409f887d00a2))) (q (q (w 0x69c46681930206 0x2f436582131792 0xdfc57d83828327 0x64e0c9889484a3) (w 0x6240c986b31199 0x10c2f385eb017a 0x1b6c263404397de 0x22e20c4c53108ae)) (q (w 0x384a021c2fd0086 0x642d041938a32 0x1cec2a58f3c84a7 0x94213bc6e10d86) (w 0x10c45343698ed2 0x174027404390ca 0xdac16682f8809f 0xf8e15e82da877b)))) (q (q (q (w 0x38cc3128e89171d 0x19ae0868ef9021a 0x261a37dc4591c81 0x20865258d6d203e) (w 0x10e0218a3d1129 0x1bea418c0eb15b9 0x361c6b6848f06a6 0x3d5c4c346fb821a)) (q (w 0xb7c1208382908f 0x14b40868820909f 0x225e18688d89043 0x10441418df9033d) (w 0x1d3c22289a58826 0x2640508f7b00e6 0x27462878926935b 0x1d6449485eb1d39))) (q (q (w 0x27ae388834d0a5a 0x29fe29689291b1d 0xbbc559c03f0925 0x32445164add8222) (w 0x14748034afb9a6a 0x10fc2244b1d8d66 0x175a5abc3e7081e 0x394c43c4b5d8c96)) (q (w 0x11325afc213041e 0x19bc333822d1cee 0x2fbe2f5857d1e9a 0x18f41e98c691bbd) (w 0x1a7437286e30b9e 0x175a610c5eb0d2a 0x2d5c53883d30826 0x37a42be833f07ce))))))) (q (q (q (q (q (q (w 0x2fbc0fe83be96af 0x17ac2be8f1f1e9a 0x1b8c5ab848083fb 0x40dc197869d0d3e) (w 0x143c2be86b31bd2 0x229c43e86cb038e 0x21f4791870896af 0x17ac5af8c21114e)) (q (w 0x304242858d16ae 0x143c29286b3019e 0x21e47338e4e97df 0x30b40258980984f) (w 0x26062f385891afe 0x174c2e7841907a5 0x1b8c2408a710732 0x1acc34a869f0dca))) (q (q (w 0x6ea62fc5e70b12 0x6ee45788850d96 0x229c43e81c71301 0x323c43e4b5796ae) (w 0x2fbc5ab85eb0376 0x1c4406084850a1e 0x14943598043019e 0x11ec41c89468377)) (q (w 0x12dc28e86b3137a 0x4b45614839890a 0xa7431f8ffd0cf2 0x333c61a8e53067e) (w 0x84c36586b30bd6 0x2b5417949478a3a 0x2d47e782811856 0x179c5208e751c9e)))) (q (q (q (w 0x220c28e89471072 0x121429281bb115a 0x10c06787110182 0x30cc74640b58d66) (w 0x6ee34e86a10da6 0x194471e82cd1d19 0x399c1e683f10682 0x1c24382883704ae)) (q (w 0xa0635987110376 0xdbc38e86d31b15 0x21e41098281068a 0x30240dd42818d66) (w 0x1a9c17c41bb8da6 0xfc41fb8481031a 0xcfc0dd80a70e0a 0x152429f8de907a6))) (q (q (w 0x229c53685710d96 0x33c388848516ae 0x30441d850f0d66 0x3042c6828105e7) (w 0x2212140c50f019e 0x1c22179c0cf05e6 0xc8c3598c2718be 0xdbe2f3850f0b12)) (q (w 0x39d41d286251311 0x143c62f45719afe 0x35fc24a81708ca3 0x2d5c2f386b3114e) (w 0x1c2438880cf06de 0x179c2c483230ca2 0xa0417986b3090a 0x5c602180c10a1e))))) (q (q (q (q (w 0x3ff408188470925 0x21e40dd87050c2a 0x175449f81fc8503 0x184c384833f038e) (w 0x1acc2878c210e0a 0x2d7c1408c8f090a 0x33c28781710bd6 0x20e20b8c6b30086)) (q (w 0x22b444189470ae2 0x33c060848502e2 0xf4a05ac0b50086 0x6345b941718732) (w 0x3bc41f583ed13d2 0xf4c74f8de91446 0x14942a4853f0376 0x84c0e384851a86))) (q (q (w 0x6342ea8224831b 0x21fc0d381c7090a 0x2f405a88a911c2 0x2d602180cf0182) (w 0x21ec55386ef1111 0x179c41c418d8a5a 0x6ee2ae8213049e 0x229445981b70ddd)) (q (w 0x14b42d9818d0376 0x6ee109824e831b 0x3040c685eb0622 0x63605a8043019e) (w 0x6ea0fec1b71b3d 0x7f447382258bd6 0x2d40c688a91176 0xda205ac5b3017a)))) (q (q (q (w 0x314069810b026e 0x7f6067887c831b 0x3874127c3a31b95 0x31946e2818100f2) (w 0x71c3598a23029a 0x49c698800e8503 0xa0411b8b3b025a 0x6cc140c1c7109a)) (q (w 0x2f406781a70182 0x1c440e385251302 0x204c3b442f3890a 0x3041408251031a) (w 0x33c0d380c501a6 0xbcc46b8525017a 0x1c440e385251302 0xbce0fe88b9090a))) (q (q (w 0x33ac6bf856f0501 0x123c249844f074a 0x33c0d381370366 0x124a140c0c1017a) (w 0x6343b48141006a 0x235c12880c501a6 0x7f417988b90502 0x2d43888759114e)) (q (w 0x2f4466418d8086 0x29ca0c6c18d0503 0x10246168a23025a 0x1b2c25b89bd0d46) (w 0x84c2f5851d0d66 0x220c05e88e1090a 0x634329874d1f42 0x2d402180cf0182)))))) (q (q (q (q (q (w 0x288c332870c831b 0x1a7c35184090b9e 0x89445342f39dc6 0x634388855d0eb2) (w 0x186c32840b5816a 0x3bdc0ee87091bd2 0x89617e88ac831b 0x2d644a877d0169)) (q (w 0x2a4a191c10d0f35 0xda628e86e308be 0xc8e05a83231129 0x1acc43e83371ef5) (w 0x3cd443f436f8ea2 0x23821b7c1a706de 0x14941b788831dc6 0x5045258493034a))) (q (q (w 0x2c64019803f089e 0xbbc05e84851c82 0xd4c1a282bb021a 0x33c060836f9ce6) (w 0x6321f6c0c501a6 0x63628e83370ea2 0x2d419185b307d9 0x2acc37d40b58086)) (q (w 0x3082191c10d1ada 0xcdc7298709041e 0x225224ac50f0e9e 0x15be4fb80b5816a) (w 0x2d40868d3513e1 0x29541e940b58ade 0x2d605a88948adf 0x15c64478e3b1105)))) (q (q (q (w 0x2c2c7f08073049d 0x93e28e86b30302 0x1acc44789d11105 0x15c62b888788bab) (w 0x3902328c50f04ed 0x1bbe73982ef0696 0x1754656818d1201 0x2d446e418d8d66)) (q (w 0x17540cc88a68bab 0x3fcc58e46fb8d66 0x5641e9479b8dc2 0x21f437d88d082b3) (w 0x237237dc043019e 0x20e628e86b304ee 0x1924041829b0505 0x6940d988531c1e))) (q (q (w 0xbbc0ff8e73068a 0x390241dc2bb021a 0x20ec423c1411d22 0x22fc73982ef0696) (w 0x43415d88391202 0x31406985b30df6 0x2d4067887d0a3a 0x3040c680430182)) (q (w 0x63602180cf016a 0x9dc0e386b12065 0x21fc470873b034e 0x30405e818d11da) (w 0x63602180cf016a 0x334460886131eb1 0x220c37086c31ac6 0xc420d3cabf111e))))) (q (q (q (q (w 0x2afc24a8485128e 0x33c0c681a70d66 0x240213bc0b50086 0x33c0d382770f36) (w 0x2d40c68abf0086 0x9de76289c8834f 0x14f46c383d31152 0x334460883450a4a)) (q (w 0x238437086c319e6 0x2afc0d388ed10fe 0x33c05a80bd031a 0x3674377418d8086) (w 0xa0a0d3c2bb021a 0x83c14d808306ea 0x70c70784958c92 0x1bee6d6884c8ddf))) (q (q (w 0x32b445c851d0dde 0x6340fe88d70182 0x69a41cc5d50086 0x12dc45389bd089e) (w 0x22e42ae85b3090a 0x31406980c1195a 0x20ee7488a9a834f 0x10c0c681a703f9)) (q (w 0x20e414041a78baa 0x84c17989468503 0x147436586b30bd6 0x6342ae80cf111e) (w 0x3c9424280430182 0x2f8a0c6c0b50502 0x6340d342f387f6 0x361c52b88a8831b)))) (q (q (q (w 0x33cc66883450a4a 0x63447686e10e72 0x2d405e82810ca6 0x69e2ac8e1a831b) (w 0x1e6c0fe42818c8e 0x63402185d50e6e 0x288c269856e8bab 0x1b843558ff30502)) (q (w 0x1754476887f0e6e 0x10c06780b5017a 0x189456c4043831a 0x6360218894816b) (w 0x26a140c31d0681 0x134e1d180250046 0x28b408882891c81 0x17322b7cd351a46))) (q (q (w 0x1202111c5d70446 0x17561f383eb1a52 0x14c441cc457091d 0x1eec3d78afa927f) (w 0x175635985d4928f 0x28b24c0c18d10c9 0x1e0c0704989a0b6 0x6c16c49bd8eba)) (q (w 0x10943f249d1937a 0x94471f856b170a 0x116474a49e98362 0x295e0e18e0e94ab) (w 0x26f47d58459091d 0x7fc7ab8a1894e7 0x14b44ff89290e3e 0x1acc32849ff869a))))))))) (q (q (q (q (q (q (q (q (w 0x2ace28e86ee8ca3 0x1da2561c2ff1301 0xb944be4ad58192 0x2bee03e809a92fb) (w 0x25ba5abc0c11509 0x25ba5afc4b100c6 0x11845af800f00be 0x2d5c4c084b119d6)) (q (w 0x1e3c4c0496f9586 0x25be4b7889496bf 0x39e07380f512a9 0xf9c1e984130445) (w 0x124429283a50af2 0x40c28781cd091e 0x1a8c2278699193a 0x12c40738ceb08be))) (q (q (w 0x28f2073c96f1302 0x6c2b740f58182 0x43c15d8a3d05b2 0x23f42d982239a6a) (w 0x226445685371202 0x39e561898101ce 0x16046e787d31ffd 0x15be3a684b10a1e)) (q (w 0x26040738955839a 0xb6400d898892df 0x2e0408882bb147a 0x22b42d9834d1a6a) (w 0x185404449899586 0x226384870b0dca 0x24044c089890a6d 0x25544c0453792de)))) (q (q (q (w 0x39e07385371132 0x32a21d1c3a31ac1 0x14746f445378d62 0x1a745ae498981e6) (w 0x40dc6268aeb0d2a 0x2c3414d80830baa 0x2124538806514ae 0x2624197833f05fe)) (q (w 0x27a44e280f30a3a 0x1acc2d982231dce 0x14b42ae83790eb2 0xaec2028946865f) (w 0x288c17f825d1166 0x24145f485b31312 0xd3417f88b2928f 0x251c44481b106fe))) (q (q (w 0xde43ac852d065e 0x192c226432f8aba 0x2c342ea8445189a 0x179c03a806514ae) (w 0x3cc28e82ff1092 0x88c77389e9138a 0x1d6296855d0b66 0x22cc111c34d14fd)) (q (w 0xcbc03a85e70376 0x1d62ae83790eb2 0x37aa197c6c706c1 0x33c49a436181b2) (w 0x22240d58b370bab 0x251e43888c5195a 0x17c456586410ce5 0x21f24c4cd5d0c1a))))) (q (q (q (q (w 0x141c4af49c5995a 0x190c320832907a6 0x384c398495f8d66 0x257e62d836712be) (w 0x20cc384815d0681 0xf4c34c850709aa 0x2c743598ce10e5e 0x1b8462d8e1312ea)) (q (w 0x29fe4af88b893d3 0x1acc28e81c50111 0x175417e88b69587 0xcdc59bc88f0356) (w 0x2d745618b3696bb 0x228a59bc30b10ea 0x92433b4b5d8606 0x69a5b9c4110c2a))) (q (q (w 0xdd46c541a78c82 0x1a7459a4bef8dc2 0x1acc28e8cde9813 0x365c37181709843) (w 0xfc423d4c27993e 0x1b84359894d106e 0x15be0ef856e929b 0x1b1c64b8b731415)) (q (w 0x14f46684b738c82 0x30ce2ac89749857 0x2b0a5f0c32917c1 0x2ecc09e4ac3866e) (w 0x309a5d9c10d1ce6 0x352c11e4c359596 0x1a7437282ad18d2 0xca2626c5f10c1a)))) (q (q (q (w 0x223a62fc2b31a96 0x31c66108c65893e 0xdba1b2c36519a9 0x314067835118f2) (w 0x79c0f288651ce6 0xaec16d82d90182 0x143c5f0825d0ade 0x3514442436f8d66)) (q (w 0x21b40e983630542 0x2f842b7889506de 0xbf445386b30a1e 0xc744ba823c86c7) (w 0x266422f853d1a4a 0xf4c28788330d66 0x20ba1b7c8dd18b6 0x2fbc398456f8f5e))) (q (q (w 0xf0c6d88480905f 0x9f481c842102e6 0x1b0c3988f4d1b16 0x190441985470d32) (w 0x1acc37089991822 0x237421b83cd0a1e 0x40fc46e427d890a 0xe8a13ec50f04fa)) (q (w 0xe8e28786b3197e 0xf0e2408bb502f1 0x1c2418e86150681 0x1b8c22f84d51932) (w 0x309a1a0c50f0d66 0x35144564bb5989a 0x3df418582fd10d6 0x32b444186ed1596)))))) (q (q (q (q (q (w 0x21aa626c8bf1202 0x220c15d830b093e 0x22fc19788ad195a 0x77c495432f9202) (w 0x3dc4a6492b8962 0x344263ec50f0962 0x186428784b11eb2 0x2bbc1404c8f9ac6)) (q (w 0x266422f8d2512c2 0x2bbe25886b30a1e 0x16046668d2b07a5 0x143c35984b103be) (w 0x12c40ef8dce9923 0xd963268364992f 0x349c49c89612071 0x373c2bb81d70826))) (q (q (w 0x175a4b0c5470962 0x192e32582190772 0x1acc4958c8f206d 0x2f0a495c6e10a1e) (w 0x2f451e8b210192 0x323e17e88609787 0x323c2c28bc30b39 0x21744e5892710de)) (q (w 0x17d4656886d1cae 0x1b84287883707aa 0x28f24e5cd630d66 0x32b444a81fd83fa) (w 0x323e2878bc392d2 0x167478987db0729 0x1a1434382bf03ce 0x33c16d82df1ede)))) (q (q (q (w 0xbf44588879017a 0x17d46568711124e 0x143c41b83d51ac6 0x272c64786b30dc2) (w 0x25a464782fd1122 0xa624b4c9cb0a1e 0x143c3598969124e 0x3e445e188a692d3)) (q (w 0x25a47ec853d10ca 0x24ae2878d631256 0xca24e5c33718c9 0x143c359899906ca) (w 0x33c0ee888e86cb 0x27825d9cbb31ef6 0x1acc37090370962 0x368c5b24bc38a1e))) (q (q (w 0x3042408699089e 0x1acc7398a3d068a 0x193c398444f821a 0x402632ce672072) (w 0x325c6484c8f8166 0x30e461a4c918a1e 0x3f646948d609873 0x325e28786b302e2)) (q (w 0x5cc81c8e672049 0x143c35989991066 0x326e2a38ef49933 0x306265bc33b058d) (w 0x33841e985070aa2 0x101472a4c199f82 0x15b2666c6871993 0x1543b64ccf89d6))))) (q (q (q (q (w 0xddc1c883cb0fe2 0x38fc5c280cf0286 0x30621bbc52d0ad6 0xe34227439198b6) (w 0x33846198c3e9833 0x369c1d94c338dc2 0x28642e0826b0806 0x24a438f8aa905d6)) (q (w 0x14b46d0834d0222 0x182416b8bd0987f 0x2b2a16bc383099a 0x6c444788771866) (w 0x1b0c44346098a3a 0x33566bd8e049867 0x2c266eca551379 0xac44781ab060a))) (q (q (w 0xd52182c8cb1146 0x337e4ce8b0f062e 0x337c10382f50f99 0x261c1d68267021a) (w 0x189c5ce8de3133a 0xdfc1478fb499e3 0x4c0b24d118706 0x333a009c0cd0286)) (q (w 0x3fec5ef40cd8856 0x147407e8fba82cb 0x13f672484fc97bf 0x371467145a38b46) (w 0x29547874d278a3a 0x34a44a18adc9a53 0x2572694ca550eda 0x3752698c629074e)))) (q (q (q (w 0x2b342404d3980fa 0x1b405084d300b6 0xa8c62e808300e6 0x216c28e80f31c1e) (w 0xf4a02dc6b3111e 0x16c22082a38876 0x15ac0d281b910b6 0x117c0aa83c2959b)) (q (w 0x15ac56681a5079e 0x223c079851d0d66 0x2b362968ab08787 0x3bfc4ce826719bd) (w 0x1c64137863498bb 0x350e33f892919bf 0x1234247803d1d01 0x358605686889a97))) (q (q (w 0x35be29384dd0ad1 0x28f26b8c74f12bd 0x13745b54d7b82c6 0x28f26c1c56b0ad2) (w 0x360c6948d8f81b2 0x221c5f78cf29b23 0xd1c52d4d97911e 0xdfc00d82610482)) (q (w 0xaec51e82d90706 0xaec56e88b91b3f 0x391c44a4da194aa 0x368446e8c5b1b47) (w 0x36862b484d70616 0x36846d3c73911b9 0x58481c89e89b43 0x28f416c801b137a))))))) (q (q (q (q (q (q (w 0x1acc05e88330e12 0x36c637082bb05aa 0x6e41e1842300b5 0x16e0d288cb0362) (w 0x36c21e1c3911125 0x16c6d8c1350dfe 0x295418588b90362 0x16e15d8add1b42)) (q (w 0x316c1e186091b45 0x36846d3805b11ba 0x3734707405b8616 0x30fc45c43c381e6) (w 0x5bc329830b00b6 0x21341e1887c80b7 0xaec56e8d9e8787 0x3442304c78f14aa))) (q (q (w 0x235c2128d9f8fca 0x368671f856b1ade 0xb6a304c6091b71 0x18240b74da3a06a) (w 0x36f60d888b88c13 0xaec51e8add13a1 0x21f4127833d112a 0x4d452a80bd109a)) (q (w 0x30451e80f0849f 0x36f445c81b9049e 0x69402d830b017a 0x346202dc16f0c12) (w 0x183445c80f18e9e 0x30fc46e424f8be2 0x274632986099aba 0x15a426b878f1b42)))) (q (q (q (w 0xc2c6de4d1980b6 0x27441274d199a32 0x21340ea83c2849f 0x135c43e824f1c32) (w 0x27462b585690846 0x357442c82b51311 0x6e461f88dd1b4e 0x1bb4329830b1172)) (q (w 0x216602d8d1913a2 0x3c08e820d009d 0x1044207806d0232 0x20c14d8aeb0132) (w 0xf0c426806514ae 0x22e40dc887d01e6 0x69442c86ff0616 0x16c2ae8d1913a2))) (q (q (w 0x3a5c613405b82de 0x3c433984230826 0x18342f8874f0566 0x1ce45f789e8823b) (w 0xa0426a420d8d66 0x2d941e9869906d2 0x20cc1bf834519c2 0x1b8439c8c5b12ce)) (q (w 0xa0616a83790d66 0xbbc1a583470629 0x29fc46544119292 0x194c29686ed17da) (w 0x1ce426b8a3090b3 0x30c24c4c60d1aba 0x35c47cb4a318e7a 0x262253fc5250e72))))) (q (q (q (q (w 0x2c744434bef8be2 0x33444ba88c30362 0x3e6a618c6e10e72 0x36861418d198206) (w 0x8322ebc69d0bad 0x9043e0420d9ae2 0xb641e5834b068e 0xaec1c184eb06fe)) (q (w 0x1d843da891289d7 0x2c644ad882d106a 0x16740f386830b0a 0x13f41ee83e10b46) (w 0x13f41f0865d11a6 0x1bb414084eb11ae 0x14ac2968525017a 0x135c3c7805b0a4e))) (q (q (w 0x36840d045a38ada 0xf4c707808506ea 0xda43128285109a 0x21f432e866301e6) (w 0x36b41ea83e11fc6 0x2fbc27588d709fa 0x1bb42b684d70b46 0x149c2958525017a)) (q (w 0x13ae15d878f00b6 0xd142d1cce107a5 0x141c39c8c5b06fe 0x1e3c02d85250502) (w 0x235c2158d9e8503 0x149c29584eb0502 0x234a140c78f00b6 0x1a244018235080a)))) (q (q (q (w 0x2e0424883470b7e 0x36c422c810f1c16 0x6c4293852d0dda 0x1ce46188c751642) (w 0x16c292828106f2 0x3572087c78f0576 0xa040d8810f0dfe 0x34644d2410f8f1e)) (q (w 0x20c14d8aeb0342 0x383c032823706ea 0x1474079884d0786 0x6c40dc810f10fa) (w 0x157415d8281034a 0x43e3c7805b0a4a 0x36e211ac0cd1b3d 0x16c29688dd021e))) (q (q (w 0xd144f4405b82de 0x251c4af88631ce6 0xb5438886ed17da 0x16c2ea8864821f) (w 0x115c786848e8503 0x15a471f842509fa 0xf0e05e86ed0ad6 0x19743128a311171)) (q (w 0x1bb42b684fd07c2 0x396443144eb817a 0x34c062883a8dff 0x1bfc086813d0282) (w 0x14ac29384eb0862 0x43c14083c30a4a 0x6ac432428180b6 0x19741f084fc8787)))))) (q (q (q (q (q (w 0x34c062876c89d7 0x22e2401ca3d0dff 0x16c14083c3138a 0xfec26e8be28503) (w 0x15ac2b48e3f0926 0x39b42168cce8787 0x1d843b980570786 0xf0e00a80c30ec6)) (q (w 0x22e41818cad10ed 0x4f40a08e910786 0x2112216c10d0dda 0x1cf4656838b0562) (w 0x11dc23d477386ce 0x12dc07e851d172e 0x147467189671077 0x33543b9887b1126))) (q (q (w 0x10b40d281ab036a 0x1acc24282810162 0x1b8402d855d0d9e 0x9045908a5a8503) (w 0x21bc064834b068e 0x175451e837f05b2 0xaec0d883831b1e 0x1dce02d8864885b)) (q (w 0x15a424784571ba5 0x121c79b48458ad6 0x2a6c6d686371612 0x211429585270dbe) (w 0x1d743b4882d100a 0xd1c7488e410ec2 0xbbc06980c50696 0x4346628e730282)))) (q (q (q (w 0x1c4405e86ed0ee6 0xb544c0842d0576 0x2192216c05b0502 0xa042168637836e) (w 0x35bc11a442d80b6 0x1b7e41d8ce2846b 0x2441c14805867a 0x5452a856b1536)) (q (w 0x50437683c28123 0x20ee58e8876905b 0x338441d8acb1cd1 0x20ee370873912ea) (w 0x20ec44f88051111 0x20b40718b83068a 0x1b842ae86cf090a 0x3a440488525002a))) (q (q (w 0x1dcc0868cc50282 0x2f4140805b085a 0x17046198734905b 0x13ac2b6483b8c4a) (w 0x201441d8dc909d7 0x2e0c2488345112a 0xf0c07184591c16 0x149c41686531b5a)) (q (w 0x5404885250a56 0x43466281411d22 0x2f424286ed0ee6 0xa04370855d0d9e) (w 0x1b7a048c42d00b6 0x2f7c28e833d1aba 0x6dc0d8885f10ba 0xa042168091034a))))) (q (q (q (q (w 0x157436784850dc2 0xd84436409180b6 0xf2c4388d29023a 0x38fc5588b851b22) (w 0x16c04888750a5a 0x3d54246411d8576 0x13f422b84bf1c62 0xaec4c0886f023a)) (q (w 0x2ac405e86ed05aa 0x21d42968e3f0ad2 0x218c058805b0122 0x115c17940b180b6) (w 0x123c2b585691c7e 0x16f42ce411d8926 0x13ac73283dd1af2 0xd5c21582310ada))) (q (q (w 0x99c3e587e917da 0x1d843b1876d0716 0x31415282ef068a 0x54c48882bb1ce6) (w 0x7140bd89811146 0x223c28e83370606 0x14ac29388cb0786 0x3a4400a811d0a5a)) (q (w 0x43409e81410182 0x16c05e86ed0162 0x2fb459b40b18122 0x5ee37688cb023b) (w 0x38d4118c0d31479 0xa0601f84030b82 0x261c465811d1229 0x124c52a86ed0502)))) (q (q (q (w 0x2fb4182411d821a 0x15bc10442f38dda 0x261c20185c11a86 0xfc247811d05e6) (w 0xf2a179c10d0926 0xe9c2b3865d07c2 0x261c401891116d6 0xfc16a82811302)) (q (w 0x35b4249848f08ae 0x232a140ca55021a 0x1f843d9430596ba 0x32bc5878dfc86c3) (w 0x19fc1798281060a 0x124c2478267007e 0x24402d8d871ada 0xa063b980b1021a))) (q (q (w 0x283403e81ff1359 0x3c177834500ba 0xac458582bb1ce6 0xc1419b851d1062) (w 0x14b4465888f10b6 0x4340d581b50502 0x1acc05881a50ee6 0x2372058c0910aba)) (q (w 0x2c43b982819d32 0x32047b940918122 0x3992058c1ff0b7e 0xa3c7b98de30572) (w 0x288c1c1820b0cb2 0x1a0c24385c285e7 0x83610689468787 0x50422c80d31535)))))))) (q (q (q (q (q (q (w 0x124c1d6848f027a 0x50c8018a9a8807 0x32b445c442d819e 0x41c085842d1386) (w 0x83421888a70806 0x2442b5856909ae 0x2440a7805b0ee6 0x115c0698be2829f)) (q (w 0x38fc2b4848f027a 0x1d843fb8164841b 0xaf41aa87cb0f9a 0x16ec08581070d12) (w 0x38c4247848d04de 0x392c22b84bf13ae 0x38fc0bd8ab106ee 0x1bb405e856b0ad2))) (q (q (w 0x5960488773029e 0x2312243c0fb001d 0x244453816505fa 0x1f2c71887bc82cb) (w 0x10947e18c5d0c4e 0x2442b58e3f02ca 0x23520a7c895029e 0x53e0a7805b1302)) (q (w 0x38420b2c091114d 0x290c1a28b65202a 0x1b1c3b9873918b6 0x109c01a820c8adf) (w 0x15ac20181410926 0x1fc402a8e02841b 0xe9c0678d6f0286 0x25645ea8e4a8b7b)))) (q (q (q (w 0x235a36fc68308ae 0x53c2b7c1650ade 0x115c4ac8e4a8fef 0x8440274803891a) (w 0x70c1798b0b001e 0x12dc43e884d1336 0x2c41b9855d0d9e 0xdcc2168e4b097e)) (q (w 0x121437683a50912 0x36b426b805b017a 0x41c0858103084a 0x109471f88030ee6) (w 0x15a46d6840302ca 0x1bb405e87730ad6 0x13e44a814f0fee 0x234c2f8860d0ce9))) (q (q (w 0xe0c344828505ae 0x38c41a786250b76 0x108c46e8be913ae 0x392c25f84890216) (w 0x38fc10681070b7a 0x1bb405e83a70ad6 0x79c12940b18ad2 0x2c43b9420d95b6)) (q (w 0x1f444d340b191ae 0x19641448a4305b6 0x15ac1c180cf1b06 0x12fc58788dc8423) (w 0x123405882111c96 0x2f437686df123a 0x1dcc2b4856b1c7e 0x23540a7804f112a))))) (q (q (q (q (w 0x22ca027c05b1302 0x3e32058cbeb2052 0x122c76b8017102e 0x33c0a7c13d0286) (w 0x39b41e584fd0f5e 0x2292108c5270a56 0x94e3708ad91462 0x15b427580cd0421)) (q (w 0x53a108c5270a56 0x314789414f8f6a 0x8420a7c14f01a6 0xf0c0a7852716d6) (w 0x2c41298625029f 0x24405e86ed14fe 0x2452058c7730a4a 0x2c47e1417b82f6))) (q (q (w 0x149404886ed1f3a 0x2c62b7804f0a5a 0x2c60588fb1009d 0x1b842928ad9114d) (w 0x13c058814f0c4a 0x1bb405e80910ee6 0x2c61058bc48123 0x225402780911f61)) (q (w 0x13e02d898111aa 0x13e02782fb02c9 0x16740f0838d13a5 0x1acc38685f517a2) (w 0x6dc3e7405b8b0a 0x13e0b28773009e 0x21ba048cdc31171 0x1754443414f9302)))) (q (q (q (w 0x253c48f89470bbe 0x6340278cad1ae2 0x228a0b2c091026a 0x5ee02785df02f6) (w 0x13c2ef811d1ad9 0x1894718411d821a 0xddc21184fd0cf2 0x2ac42b585691c7e)) (q (w 0x1d3c0bd88950a5a 0x176405e86ed0566 0x4720bdc04f0bbe 0x24544a7891f0a5a) (w 0x63402785df02f6 0x5ee0b28091026a 0x227451e83ed1221 0x1b3c0b2817b1162))) (q (q (w 0x5960488135031a 0x231442c810f0239 0x224c46188a50bbe 0x24409a818d02ca) (w 0x16cc4a0410f809e 0x43c02785d91312 0x13c2d989ab023b 0x17644c4894082cb)) (q (w 0x19e20bdc10f009e 0x14941c082851bb2 0x18ec6798cd1068a 0x13c2ec873902f6) (w 0x13a0bdc6e1021e 0x8d44e842119356 0x43c2b588d7084a 0x94e0278e15114e)))))) (q (q (q (q (w 0x169a179ce15009d 0x5321f6c3eb07ce 0x21f407981c10a3a 0x229c37082350e46) (w 0xbcc2c482ad11ae 0x176412985250a56 0x5ec108810f009e 0x390a0a7c165029e)) (q (w 0x177c2d9904f187e 0x135c12788a682cb 0x3ec42b585690846 0x914027810f02ca) (w 0x23720b2c14f009e 0x13c2ec82bb13fe 0x13c4a0817b914e 0x244211ac10f029e))) (q (q (w 0x229a122c8b1187e 0x91465481e11426 0x43c35982350c1a 0x8d63298165029e) (w 0x224445182231139 0x43c02785d9046a 0x43a0b2c165029e 0x594108814f02f6)) (q (w 0x1a5c80a414f912a 0x38c42da8a1882cb 0x38fc1bb84fd08ae 0x22dc2968acd146a) (w 0x43c05e86ed0502 0x4740278653029e 0x224474c88a282f7 0x53c087811d02f6)))) (q (q (w 0xd2c42382ee823b 0x28f44a480d3018a 0x22c444e810d0576 0x177c08e88d682f7) (w 0x53c09a818d02f6 0xe42087c04f021e 0xc1c432411d8e72 0x53c14086f6829f)) (q (w 0x5ee453810f023a 0xcb416484770d51 0x88e37086c30f0e 0x16a40a7882111ba) (w 0x84404a85891b52 0x176435982f303ea 0x43c0bd88a7009e 0x21f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(9,144131132739493893),(16,7674638256168252850309),(20,73753035317191154599231637),(21,1153060607123431581),(33,76473081297118850762317849),(36,75264192600716641195188359),(39,9335011834545096630359),(44,66527433515093),(45,344407298161515535732258321798611853959269),(58,23204159874495687461519433482536707950019925778485),(61,1067447680156934276),(68,633901773675301922483341852832),(69,8191286701821307068551),(72,524312),(74,127008962543797),(83,12819292332),(88,1071957328440713361),(90,1148555358832615535),(93,100067639189659),(94,16979255381),(102,508960089374457885),(113,25389360799403214108672004),(115,76776124638478873618284631),(120,9335137998565172445377),(122,9999671349),(127,8117526774614708363397),(135,76472417223322354714337312),(137,508942495712141344),(138,212944427136656475319624056836),(140,8191345248616529993875),(142,1148557009375371445),(146,999917329071923353),(149,118209782145156),(153,69827176046639),(156,6457081081462845964424),(166,76472675441738631404036244),(167,1482776),(172,75566055071188231870718099),(178,9445881522747726225598),(183,1253430),(184,1031444175731146949),(196,572007736318550042),(198,9335092931777203462169),(199,68007870329103000978653317),(200,563003285842878496),(201,1148557008167477461),(202,119860458823823),(204,631425893596686128687391105181),(211,1148557009912471759),(221,8560329682328992096343),(222,6382978816356022435886),(244,1918659562391570792452),(254,85765598388249),(262,31435797993665150559920133),(264,76473413563725696289480791),(267,628940642424331268322118254734),(273,2843689419114300676869344381554841195428356268),(274,123158255108150),(280,30240126738437),(293,38387121307835979578638342),(296,1819524076029878304),(308,30239925592079),(314,105015844151468),(315,77380661434357069687218333),(316,126456656355462),(318,42540427911503047814804624650150068311),(326,2271852729299684337512623165022254),(332,1080990369707925609),(336,5192923329948073348983536592617629),(337,1085487370991141009),(338,12953534641),(341,106115355779217),(342,1139538264443338925),(343,77380587593332631719485585),(347,9445818439365111021713),(354,105015239254048),(355,9445872497403442348204),(363,11327987036862624958516339289936869663090185338886),(371,86322065752196),(378,3285287),(386,139646432968756),(394,3763397025106856566790),(401,38387158331941710465277956),(402,74357498236005668105797767),(403,106115557081245),(404,139101174472878),(407,5192923323902411174658627879829557),(413,9445872508950931742893),(416,42540427911502141009786474132311277724),(429,12953575596),(431,106115690905654),(432,2679079),(433,348491185593042022272599711579699550347351),(434,77380661434348274131263681),(436,1139532766214004893),(437,140200551833772),(439,77380587593328783764603006),(465,76472970819351584565772492),(475,74357129229057803783684231),(478,77078097640790622163222678),(481,4058752127208572772435),(485,224306412503116),(497,3959857172),(502,9003056068993060839629),(514,55528894382125),(516,74357830281905344559308966),(517,1148517422460141725),(520,252559415088166880182555295750),(543,123709689569425),(545,423386199433338905),(549,131956429430928),(550,1071984270166769830),(551,42540468506030397766556884941295493145),(557,14351972260597132320786),(563,9445818463007429755053),(573,990910679573102740),(577,9261364524272049627284),(579,959353042293112966),(586,140203236122769),(588,999917878962077846),(591,29140413816857),(601,38387564205351728073662512),(614,454892702509727750),(616,572019281996046430),(617,68916446482411162749247630),(632,30226281675576530985721862),(638,37480131907821365579317276),(667,9335137998565105508516),(668,12913288357382778961998),(685,74357940935341591244529842),(696,9334755132114578358300),(707,213861857525859),(712,391859900516605972),(721,9445881516150052454590),(722,3689691127350883926025),(725,1062977070777794724),(727,9261364533069014925476),(728,1747451633954234372),(744,1148538315932745878),(747,9261373541367915528358),(756,9445854496203099398360),(767,1324114369768120326),(772,5132046386041928415337598826324023),(779,42540468476325277691030001389921689786),(795,83569393803297),(796,38085258954455229361668140),(805,9076838540037728886919),(808,1148557008704381141),(813,1639378441399312433),(821,70126220505415531538866201),(845,1071984270166614182),(863,9076798002144061571207),(887,77078356093386377659580561),(891,1482816),(893,79172421296193),(894,423386199231766535),(895,1842001386330562566),(901,1153060608667254972),(903,46732801359897),(912,77682892848727232232439986),(913,1148555359436914863),(920,1153061708313116862),(921,1153058409375523029),(942,213856219611140),(943,8191210140627708854419),(944,216055242866692),(945,218254266122244),(946,9335174030110769184956),(947,213858904293420),(948,222652312633348),(949,3318039),(950,224851335888900),(951,68725181653069),(952,77379997225459182223335584),(954,3252489),(955,3318025),(956,3350793),(957,6494042131851214160008),(958,1581110),(959,3285261),(960,3318029),(962,85767611654165),(963,9408884439714182414508),(964,3318037),(965,3350805),(966,3186967),(967,1253440),(968,139104663568468),(969,3350807),(971,3318043),(972,30226281806182567836270598),(973,9445881522747994710173),(974,631425893596726662734110490784),(975,3318049),(976,3350817),(978,3219749),(979,3252517),(981,3350821),(983,3252519),(984,1148557009912430812),(986,3350823),(987,216057927548972),(988,213861052039244),(989,217707194990636),(990,216060075294796),(991,222105241501740),(992,224854020571180),(995,3285297),(996,1819524072808480800),(1000,3350847),(1001,9445872508950864920789),(1003,3252549),(1004,33853944789819434383802372),(1007,3252551),(1008,3318087),(1010,222657145061452),(1011,14942268070955837972498),(1012,217709342736460),(1013,14647120165776485146642),(1014,14757800630218742456338),(1015,218259904036963),(1016,4132476041012858945552),(1020,2990417),(1022,68010268698602297288294545),(1023,216060880781411),(1024,222108194734179),(1029,3318109),(1031,4649011904371877331020),(1033,144128933447737351),(1034,3318111),(1037,15053110685878018850874),(1038,524342),(1039,1955562061586669551620),(1040,70126220505421030774726681),(1041,11073396786),(1047,77380661434358721169572060),(1048,8117526762517664342163),(1049,9445881522747256512685),(1051,633901773896676373164203933900),(1052,51683154124822),(1054,9445881516151260635312),(1055,508960088569397265),(1056,8855464076159304409142),(1063,292763115857379348),(1099,1581176),(1137,9298185950421410783316),(1153,77380587593332631719747760),(1161,1324114371378864147),(1168,69827377741886),(1169,51682885672982),(1170,563009333223923780),(1171,9408979022453518598337),(1172,69825297276990),(1173,348491518001450539732610600796708817076311),(1174,46732935602201),(1175,9408812373322977894598),(1176,382835107532316694),(1177,3689546993467687747588),(1178,391843406298685460),(1179,572024230469492798),(1180,1153061708313116883),(1181,125352446664809),(1182,67624126308374),(1183,69825095983126),(1184,126459139006569),(1185,51682885394454),(1186,959353042293014660),(1188,34088551882774),(1189,8486529178192438960152),(1190,5192928284428276727193046584303764),(1192,9408839395470833500310),(1193,1148536666665402521),(1194,1139543211977121945),(1195,10268893316),(1198,495453140528439366),(1200,42540468436705755566625186876199633049),(1201,544751650374046837663964233792),(1202,192970331111500),(1203,9408979022454189686972),(1204,2854842515467882828920813313152198242449752151),(1205,9335174030110970544343),(1206,77077323035185857238147232),(1207,628950013038472994024095219799),(1208,17114325164),(1209,119307280056404),(1210,1153061708514443439),(1211,119307280056406),(1212,633901471665230462959920070780),(1213,54432134520902),(1214,12282175552),(1215,100615515013144),(1216,1139537711398584407),(1217,69827377872990),(1218,1108020213608800409),(1219,572017632124526614),(1221,12147228696),(1222,47834460618772),(1223,69827377872958),(1224,9445881522748867313852),(1225,572008834085085206),(1226,572025878461554743),(1227,127008022601863),(1228,9408979022453115945148),(1229,1139529467276009619),(1230,572019281996005438),(1231,30240126828564),(1232,67103500263154165560295572),(1233,100617327526020),(1236,9445872508951536042172),(1237,131956831363177),(1239,3320765255823988736044),(1240,1148550412171165868),(1241,117107988676660),(1242,9003024538847128756372),(1243,9445872506201683009693),(1244,9445872513898734067869),(1245,77380587606836832189685934),(1246,25388475337673277540712452),(1247,995415378712182941),(1248,121510330744989),(1251,1153060607593439420),(1252,9445872508949925167261),(1253,628950011636358266998304948249),(1254,117110270566547),(1255,7748456756011550802067),(1258,1013428677844189334),(1259,69825498669118),(1260,1139534415481462938),(1261,77380587521269540660576461),(1262,139103053660317),(1263,46733808017428),(1264,9445881507353825247385),(1265,9445872513899069612189),(1266,8191340745016902598798),(1267,1044961022799683717),(1269,42706479974168133111165781756300763191),(1270,572008835561537558),(1271,127007486173270),(1272,2039872),(1273,68727664812061),(1274,14967038078),(1275,2039862),(1276,117108257235078),(1277,73752924578172770226217093),(1278,8523849820),(1279,574473998380409084107232305202),(1280,83023128215684),(1281,5111771407403501709985382514655396),(1282,5570469908),(1283,33854018585810625662386222),(1284,77380144830941916288123055),(1285,9445881522749001547998),(1287,623995533130310267332200071364),(1288,139100905971886),(1289,3691421732),(1290,3689754181594427990020),(1291,4612194984565888819236),(1293,139102919516317),(1294,571992890495336480),(1295,468430989786751023),(1296,34088551882790),(1297,139100905914525),(1298,99516339626118),(1299,75566866777478066511241399),(1300,9335178533710396661980),(1301,69827377856604),(1302,571992890495377446),(1303,76473634987712128990462130),(1305,9445881521099734106327),(1307,4649007398023202455628),(1308,8855464076159572877366),(1309,68727664812117),(1310,3691421716),(1311,9445818464106941382829),(1312,1044962122512638085),(1313,53330676531225),(1314,77078319244940828349309135),(1315,140204578291884),(1316,423386198426705945),(1317,4685909891719534927897),(1318,68727664943149),(1319,4686036011753440526385),(1320,106115691421853),(1321,508960090515308561),(1322,51682885427219),(1323,9335043388883103547537),(1324,130300517498972),(1325,2140029502323630850052),(1326,414377898519330836),(1327,633901471333153050184327233708),(1328,9408839379524223475862),(1329,131956697178221),(1330,139096274690133),(1331,2039860),(1332,69827377766485),(1333,562996688169050163),(1334,15503515702),(1335,81919790981188),(1336,127006076666023),(1337,1906761929699527262400032484147204),(1338,8117414171977224265868),(1339,382836208453320729),(1340,125350030385157),(1341,37783101313563761207640132),(1342,3209981184398831304711),(1344,8254824468),(1345,563000536660877337),(1346,12214247444),(1347,100061262815257),(1348,563009333223923732),(1349,10268852361),(1350,103915996954781),(1351,8389361747),(1352,68725986992196),(1353,9224371956933029675165),(1354,1148538865957093533),(1355,382835108740366361),(1356,71333560125763489279221905),(1357,81073589989720068),(1358,79172421296209),(1359,14967038156),(1360,66497856775238581711151237),(1361,76473782494107423305220253),(1362,8301953676907440742550),(1363,864776896871931929),(1364,69825297104947),(1365,436895898602283028),(1366,436900846605959197),(1367,391858252256043033),(1369,77078356093382529368883345),(1370,4612122915425703338009),(1371,9076653868810755031091),(1372,108308070047826),(1373,113263389155483),(1374,9445881522749001547966),(1375,1157564208629399648),(1376,314473646348514927369418973228),(1377,9445872508950462079133),(1378,30240126844950),(1379,9002984002601855197205),(1380,1139532216055480524),(1381,139103053717710),(1382,572010484829118496),(1383,391851654179504150),(1384,9298240002412830990441),(1385,47833453846550),(1386,14942101406429315383300),(1387,8117436690524915531916),(1388,1148555359906676919),(1389,238708374114467845),(1390,423386197420032007),(1391,62870636653085369849487502),(1392,8389361715),(1393,68725651185684),(1394,391851654179504153),(1395,72845455256526777146785932),(1396,1148553160883421371),(1398,76473745654672370307825840),(1399,631425892895655804092420554905),(1400,8117553784115428565140),(1401,4095650118955552137298),(1402,33854018585804027250196524),(1403,29017651170518961356374044),(1404,9298023808193998979227),(1405,7674566190327542120583),(1406,6715263423303387627569),(1407,67626274054214),(1408,3689614556260338909190),(1409,9002984003701568995476),(1410,35737349365785),(1411,9445818464106941358256),(1412,4058752127208035762198),(1413,66498779238544706290983045),(1414,936844940499099784),(1416,562996688168656916),(1417,66497856833787026402869393),(1418,74357239914028594649227462),(1419,9076811514592278274246),(1420,391858251249393671),(1421,9445881521099733999806),(1423,38387490413869084560539692),(1424,468430991934283783),(1425,9408884439714383716527),(1426,38387564232378275183771710),(1427,77380144799411771631329440),(1428,9445746394417134698656),(1429,77380144799408473029337248),(1430,68727664943205),(1431,8781505959783715618961),(1432,9076811516241478590614),(1433,524340),(1434,9445872513900143747260),(1436,9335137996365948010660),(1437,67102135271650004267352209),(1438,68726725189661),(1439,495453140528439334),(1440,9408852906269715611798),(1441,4686017992406793510960),(1442,544992186539229222),(1443,1148550411634352305),(1444,1139534415213011092),(1445,562996688168853533),(1446,9076870068535266418886),(1447,77380661402831873436532908),(1448,37783101318059662709923844),(1449,9445881518899099713708),(1450,77380144799411771899838671),(1451,12215033909),(1452,631425893449098665299034153170),(1453,8191286718314249896081),(1455,1139537711398051904),(1456,1747442840008957956),(1457,3136320334185749331972),(1458,9445881522749001416894),(1459,1076490610653593648),(1460,1787959290313760772),(1461,1837530776884428881),(1462,69826371133531),(1463,123315119582654135588864081),(1464,4169459613798752714829),(1465,77380661434357069821485239),(1466,9003096603039176081581),(1467,968371786755506323),(1468,118209647976595),(1469,53332018634781),(1470,3173083187703512612868),(1471,37480722248671019093557292),(1472,47832917008403),(1473,34088551653395),(1475,572010485097603104),(1476,1153061709319692478),(1477,633902378470248625024578281678),(1478,1148540514956067020),(1479,391851654649405465),(1480,508963937866588197),(1481,140204712845505),(1482,88514981232656),(1484,77380661434362020106969276),(1485,1823973793681547270),(1486,572019281996062790),(1487,34155991781788153232621605),(1488,69822679752751),(1489,9408979023552426025150),(1490,1004420927289540672),(1491,4648863265240792809516),(1492,508960090381459488),(1493,604184865318429938479120285828),(1494,563003285440167968),(1495,69827377897573),(1496,4648867771589467684908),(1497,1569465522324317437721464952430305315405398436177254981657),(1498,77380587638373577205186773),(1499,564567156693471044646867304605),(1500,8389361723),(1501,9408965508355497582782),(1502,14429642884),(1503,69825296998447),(1504,9408979022453853921468),(1505,633902378470248623925267964057),(1506,8781474434586324025489),(1507,9408979023553701462238),(1508,609121813809266260121466642452),(1509,30239858483222),(1510,468430992672219143),(1511,468430992873758767),(1512,544994935452770340),(1513,30528771529027799841030148),(1514,3837386691975785865248),(1515,1121517267924459668),(1516,1135029716073300092),(1517,77380661380308928101482672),(1518,486445941273698372),(1520,77380587606848379209392302),(1522,77380587498732848476881044),(1523,33853944789819433645621292),(1524,69825297129531),(1528,9445881516150925017278),(1529,544992186538844167),(1530,9003002018100078477460),(1531,572024229395554336),(1532,69823350923296),(1533,4501496501875354517541),(1534,563009334029361220),(1535,1004420926618452022),(1536,1139534415213011077),(1537,563000535318634528),(1538,5172638446277990141194655717916862),(1539,8117535783463230546077),(1540,9445872508951536099516),(1541,9076766462650871070886),(1542,972895727079120967),(1543,69826370846779),(1544,9408979023553701355727),(1545,77380661434358721370620077),(1546,1148557009375387829),(1547,1085494518219399313),(1548,42540468506030397766065982686307459097),(1549,1837521980522930254),(1550,9408947495606255362205),(1551,8892375605650314944687),(1552,9445872513898264404125),(1553,1099008066954502308),(1554,9408947493957323702462),(1555,77380587593330983257678030),(1556,9076798001594171441302),(1557,77380661420846272550281435),(1558,8560329705974331269254),(1559,9408947495606255362220),(1560,5172640919437026306048063443836961),(1562,9445872508951535984846),(1563,73752887684684622807072900),(1564,9445872508951535984797),(1565,38388006931716396070641746),(1566,279794096063130213722599251974),(1568,9445881518900375175340),(1569,1824027674583752780),(1570,1783495277937418316),(1571,1121518367436087446),(1572,9408961006405808742613),(1573,9335137994716411764893),(1574,76472823191350295963369536),(1575,563003286044188704),(1576,563003284902903825),(1577,563003286044024861),(1578,68726725247067),(1579,633902378359595187678180262094),(1580,8523395679932774531204),(1581,9445881522748665798861),(1583,633901773564598946640957022397),(1584,6493974569610130817159),(1585,9408961008055680303320),(1586,348491517737754455177400495499302906724508),(1587,31435871794158843363450912),(1588,16174760113),(1589,130307430326404),(1590,1468220762757849127),(1591,68726255427661),(1592,42540448223629861058520081354314891289),(1593,574473698178451860763951825030),(1594,463906499438460975),(1595,463901001544548359),(1596,2089231806845254059076751080964100),(1597,468430992672694351),(1598,5192928284428276727195795161784473),(1599,9799082121),(1601,35737148063761),(1602,1148538315999994054),(1603,454914145603756037),(1604,131407076188294),(1605,1013431426489106636),(1606,123709890928846),(1607,6641530511650326749316),(1608,633901773527669425848630911129),(1609,436900846606229533),(1610,572025879736934494),(1611,633901773121827541580049457358),(1612,2854842515468004553090507766110338565773992085),(1613,1148557008704381135),(1614,9335065929974743072916),(1615,9445872513900143747292),(1616,85768417222709),(1617,609136020532996765652402487430),(1618,3689691126247949647876),(1619,73753367372096930460377261),(1620,9003096605238333579428),(1621,9076770979996407218326),(1622,1148557007496159389),(1624,38387453479846891496267846),(1625,77380661420849020725223623),(1626,9445872506202488479932),(1627,9445872508950931742894),(1628,508966138433806372),(1629,52232909922324),(1630,75566940623003906559590578),(1631,9003002018649834406021),(1632,9187469459386929922181),(1633,436878302859436054),(1634,436884899660742676),(1635,436895897662758937),(1636,250081419352518305884416565254),(1637,100067705356342),(1638,250088975286469355155329703942),(1640,9445881521099398504670),(1641,140202162692249),(1643,9445881516150522241214),(1644,8191295734861366821014),(1645,8523368657784919343254),(1646,1906761929699564155888179903250436),(1647,906210496653181138927253831743),(1648,1153061708514320574),(1649,9335178530960543547549),(1650,1148557008569901247),(1651,1787984030600568836),(1652,3556933651),(1653,9335065929974743187604),(1654,123157584019508),(1655,1148557009711145135),(1656,2576165635309224094175530104389657),(1658,9002984002601856114836),(1659,9408879927867479834831),(1660,1080994217999245484),(1661,999917878962151559),(1662,1121518367436087431),(1663,5152341178370962201361577613508743),(1664,9076838537839242788999),(1665,9187577559523157352663),(1666,9445881507354093748381),(1667,1139543212782297220),(1668,508960090515251217),(1669,1139528917520195737),(1670,9335178518314481852525),(1671,1130525566757953671),(1672,1819516376227176480),(1673,549493036112338997),(1674,35738288889881),(1675,572025879736934462),(1677,9003002018649833898131),(1678,77380144857966262831538351),(1679,138554573168781),(1680,1099005318040944804),(1681,69823350890544),(1682,9408852908469007302810),(1683,5132068672287477158941551637012628),(1685,9445872495206566863053),(1686,9445746397715736690841),(1687,77379554490087314971697305),(1688,4169432591651232735311),(1689,571992890495352854),(1690,571992890495377430),(1691,4685864843627626668057),(1692,8191210153272293859463),(1693,9076798003793396162695),(1694,72845344589573134576918664),(1695,968379483134885942),(1696,77380144848956864620781744),(1698,30240126771225),(1699,1148557009375387823),(1700,1062977070777794597),(1701,30831076793430702073430092),(1702,53330676531229),(1703,77380661380308926557970608),(1704,7969961801733610045576),(1705,609136020754362200886062203014),(1706,563003285440184388),(1707,9076798003793396162710),(1708,9335137994716412084412),(1709,7932955736241568268438),(1710,1148557009375502556),(1711,13503584177088541343783),(1712,549493036112076819),(1713,1148557009039925461),(1714,12012920852),(1715,9335178535360133562461),(1716,1148518522240155798),(1717,1148533915738488982),(1719,436899197472735261),(1721,47834460635158),(1722,9408911461862038323398),(1723,71939646596776409890603142),(1725,418865005472260125),(1726,88859885128367218314625030),(1727,127008962560183),(1728,1842018980395655174),(1729,15053052124237509427229),(1730,9408979025753060155582),(1732,1040455223477985427),(1733,77380587633871626241040558),(1734,38385793133245025526792196),(1737,3689610048812018343940),(1738,15053110685878018891834),(1739,5192923329948073348963191332061212),(1740,563000534513369133),(1741,131957436235919),(1742,391858251249369095),(1743,34155475169369098644021280),(1745,27203708975707366946603028),(1746,631424986976139899957829845014),(1749,1139543210634780829),(1750,62128917061649),(1751,27204004159657838140555282),(1753,631423777755100336306609701014),(1754,572025879535558743),(1755,563003285574426644),(1756,1253428),(1757,130618134431408136),(1759,3468379737510098706453),(1761,1581080),(1762,594282856124500891624589729940),(1763,508960089911697440),(1764,279803768650400330518922051588),(1765,9261364524271848161428),(1767,9445746396616225054880),(1773,116561924366501),(1774,9798991877),(1775,9335137996365679403184),(1776,77380587593335931865112749),(1778,633902378470275654319527960798),(1779,125357547167876),(1781,454892702778163205),(1782,9408979023553500029150),(1785,47833453633555),(1786,5192910944804581875748044407046296),(1787,37783101318059662709833774),(1791,139103322218702),(1792,423386199231766547),(1793,31133160660864922755940356),(1795,4169432590551519699012),(1796,1013428127954239645),(1797,47832447107091),(1798,572024227046481959),(1801,17114587340),(1802,131956697145449),(1804,131947905556497),(1807,9408852905719624155286),(1808,77380144799411770892746909),(1809,53332421533776),(1810,508963937866604583),(1811,1139534415213011140),(1812,6383294105168007757960),(1813,14757823148216879308818),(1814,35737148006417),(1815,100615448576132),(1816,69826371084375),(1817,572017629976780822),(1819,38386900045993434027507756),(1820,46733204037657),(1821,140204712927415),(1823,53332622811168),(1824,3763342978061292322820),(1826,138548733771830),(1829,307037240588872628475169177628),(1830,1992455546985175367684),(1832,30225543846347628920061958),(1833,77380587606848379209236637),(1834,2140065532221906542598),(1837,572013781216305199),(1839,954848886466486293),(1840,8744747577974843482260),(1842,3689587533012904591366),(1845,1044962122311327879),(1847,68725181423645),(1848,9408965508355497320620),(1849,391847256133115929),(1850,130857387729079),(1851,117661570228361),(1852,81917307691044),(1853,1148550411634647206),(1855,9076870068535266394247),(1856,3763541157889266212870),(1857,508966138500735024),(1858,9408961008055076266200),(1859,9445881521099398504638),(1861,423386197419933721),(1863,116561924366485),(1864,391843405828792327),(1865,549493036447842323),(1869,28715308994614063085436932),(1871,9445872513899338244253),(1872,563003285439946777),(1874,436884902143983641),(1875,68726725238869),(1876,126457663250599),(1877,34156250045217882449068076),(1878,8523849836),(1879,572017632124346423),(1880,4686036006804967137335),(1882,34156176249234388490338350),(1883,126457663250575),(1884,17114986961677228093904426061900455940),(1885,2089231806845364757556692634509333),(1886,454892702778204165),(1887,222852783928994738480156295172),(1888,3959857188),(1889,572024229798355023),(1891,122408203811973330150506500),(1892,68725584339012),(1893,46733808017433),(1894,69826370871355),(1895,1842033274382549031),(1896,15089828512194930057237),(1897,1842018978516606982),(1898,15053106176229332729888),(1899,1842020078028251140),(1900,8389492795),(1901,73751153519583464705466516),(1902,62126769553453),(1903,508967238012370989),(1904,108307734503444),(1906,5192910944804581848725343641469021),(1908,4612235519711716900941),(1909,1482806),(1910,1013431976379195575),(1911,1819524072808636460),(1913,563017029469773901),(1917,66498188942734347585355909),(1918,554003234286264358),(1920,240189082819664412155060797484),(1921,14610114074992051601452),(1922,468430992672546863),(1923,9335115478367811158180),(1924,508963938873499696),(1925,508942496181723153),(1928,9408979023552627589310),(1929,123616465476733266517180420),(1930,572024230469156911),(1932,441403896880578610),(1933,572025878461669447),(1934,572025877991931983),(1936,31435797993673398306627605),(1938,1148557009375518903),(1939,8389353557),(1940,59926940893229),(1941,68727664844845),(1942,1819524076835577921),(1944,123709890871453),(1945,69827176177711),(1948,572024230267854903),(1949,77078356151935925822595229),(1953,4685936904520669257750),(1954,6641395388264651079732),(1955,4685981960860726730799),(1956,77380144799411771899764896),(1957,55528894341140),(1958,76473450434700800018735264),(1959,67102135280663800793243798),(1960,139103321440310),(1961,132506520682669),(1963,1044962118283944007),(1966,1139543212782469326),(1967,74357498236005667501957255),(1968,9408915964910768808070),(1969,123710025187532),(1970,2361467000100808409132),(1971,5172633493308612027649046307143830),(1972,1837538475210555468),(1973,382835107867820037),(1974,572019281391763503),(1975,9335079391288017813558),(1976,3763586205431351590988),(1977,9408695262138332397718),(1978,1783494178157273166),(1980,139103052759068),(1983,88520954478620),(1984,68726725247027),(1986,1013415480079679516),(1987,1112516666678870180),(1988,3837386691973973352455),(1989,1157564208629153856),(1994,1157564200911634496),(1996,68725651185700),(1999,2039832),(2000,9482765964655509372982),(2001,4685914399718014181426),(2002,9408979015306290380975),(2003,37782363340203724858834988),(2004,4501446951832817950759),(2006,3689754181594427990037),(2007,3726688205987186515988),(2009,508960090381033489),(2010,1819489987813892140),(2011,1085491219885859020),(2018,76775645023141753464963222),(2019,77380144799410672119685280),(2020,106113677393948),(2021,1499160),(2022,5756032705080064180249),(2023,12282159236),(2024,35738087776288),(2026,8254824484),(2028,1139541013222342862),(2029,136894902345753),(2031,810733705034899477),(2032,344407298648360227072717044857660658319505),(2035,8117553768722064375948),(2036,1008875041712414745),(2037,255033179546521786635035754500),(2038,4169459613798484017169),(2039,77380144848956864553672879),(2040,508960090515693600),(2043,9335137994716412084388),(2046,72846340961463739788607638),(2047,1085491219885859022),(2048,132506252427473),(2049,29138400387077),(2050,46732935602205),(2053,71335183677954199131553924),(2054,6641399871521232969753),(2055,139105066819761),(2056,116561924366471),(2057,117661570228367),(2058,9445881522749001294014),(2059,9445602263833278513312),(2060,983104),(2064,8191178622027588354190),(2069,20605326119331164377508251374140653612),(2070,96113661366432238636744740),(2071,1130507972356915350),(2072,3579060199205053341716),(2075,633901773896676373164203933905),(2076,7084410015749225414812),(2077,633902378470275643873630453950),(2078,77380587498742194661343389),(2080,1148557009375518901),(2081,292749920375586836),(2082,314467601276627437511229497369),(2088,126451958227045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716604 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26da0bdc941009d 0x6ac45c887d0e9e 0x43c0bd860d0122 0x9164c58b5f046b) (w 0x47418288211995 0x91409a818d05aa 0x47602785d9046a 0x194c43e851d0c11)) (q (w 0x13c08789410362 0x5bc430418d823a 0x43c08e818d036e 0x1e6c0c98d96831b) (w 0x27fc46e87391862 0x176435988950576 0x16cc0d88379009e 0x634087811d114e))) (q (q (w 0x157436789ea8327 0xac43a886106f2 0x64c183885d2082 0x4740db81b1031a) (w 0x636108811d821e 0x6360c686f716bd 0x22520c9cab31099 0x3cc0c988dd00ea)) (q (w 0x694367814f10fa 0x6dc4d581b90362 0x13c08e810f031a 0x1d40a7898080eb) (w 0x4740c681b71356 0x25f403ac04f021e 0x34ac20983d2821f 0x1d3c07886730fa6)))) (q (q (q (w 0x12dc45c860d0566 0x38c208ec5d90d9e 0x5ea0c6c45715e6 0x1574242810f023a) (w 0xa74504410f809e 0xbec4c0411d996e 0x1d4087819385fe 0x8d60678bc8821f)) (q (w 0xf4a122c2ff00e9 0x264462d87d316e6 0x93e30686b30e72 0x19d412086252059) (w 0xa145df8eef0fa2 0xdfc1e587e50846 0x2b342b58e3f0706 0x94e29681b11ade))) (q (q (w 0x38fc725818d11a9 0x14b456685690ad6 0x93c46e82530c6e 0x1bb444a8245096e) (w 0x157436780bd090a 0x43c03a804f0bb2 0x1d417d817b0c1a 0x17640dd88dc821f)) (q (w 0x1d40878f25009e 0xafc0858932809f 0xb6c09e884f05be 0x400c0a1410f819e) (w 0x43e067810f02f7 0x1d40c9804f0421 0x1d61a6837e809f 0x6364b08aef07a5))))) (q (q (q (q (w 0x358c4cc88330c32 0x16020c9c50f0d66 0x31f481b86991932 0x1b8439d8b59129a) (w 0x10ca0ddc50f0d66 0x1ef477787f31e16 0x19842fd85f90fca 0x1a1478242118cbe)) (q (w 0x93e22f8a94848b 0x23420c9c19310c5 0x25544324253809e 0x1d44648428184a6) (w 0xa0612982811172 0x2192179c42f0cb9 0x30645ee42818502 0xc162878d630bea))) (q (q (w 0xd1418289cb1765 0x143c35982bb1ce6 0xc1e159877d060b 0xcb616a86cf06c5) (w 0xc1e196830711a5 0xc1c196c3031129 0x3e2c12982811282 0x31c2183c8b9009e)) (q (w 0xaec3a88305201e 0x33c41e18fa2860b 0xc142c288d70c4e 0xcb43be82bb1ce6) (w 0x4d4129875112d2 0x3ea2182c8d3009e 0x1d821b1ce330e2a 0x81c34487ad057e)))) (q (q (q (w 0xa021bbcf050e2a 0x22e41838299060a 0xc162458e328503 0x2672183c34d11b9) (w 0x235c3138b9d060a 0x25540dd830711ba 0x94c258828106f2 0x19f424585c2860b)) (q (w 0x38cc38d871f0723 0x24144848627069a 0x12c418289550376 0x6ee140825306f2) (w 0x20dc0e383cd18c9 0x2664419879d0a96 0x143c35986e10e76 0x90400f81e8860b))) (q (q (w 0x17d465c8bdd06fa 0x6ec43241e99ac6 0x1d341b483408377 0xda61208b428683) (w 0x395475a828f1685 0x34c459f8e31075a 0xd3c1a48627173a 0x10b60b788648807)) (q (w 0x25544a541bb8376 0x6ee12981bb0532 0xd3423bcf43171d 0x1a04664448b821a) (w 0x2cfc4ae8719075a 0x333225fc34f0692 0x1704249848d17e6 0x39540698f4a89d7)))))) (q (q (q (q (q (w 0x25741e183ad06ee 0xd242c28717167e 0x41c52d4377869e 0x27b4319840517e6) (w 0x3af438f8be91552 0x9f41b7456f9552 0xa04129874d06f2 0x11642028d8c84fb)) (q (w 0xb5a1b7c48f1286 0x4dc2d08bd107be 0x1a2477784cd03ca 0xdbc08384890ed2) (w 0x1c4c27585c7075a 0xd242c2848b097e 0x34c12542d7869e 0x122c1bb82d70002))) (q (q (w 0xf4a16bc6530497 0x3d342be843d0682 0x15bc292837f034a 0xb543a6850f06f2) (w 0x225216bc6ed05ae 0x122c16b83419dd6 0x6ec140825304fa 0x1da213ec94111a6)) (q (w 0xb6c7da80c501a6 0xb5e59082bb080a 0xdbe22c81071b49 0x2cfc4ae83ad1c99) (w 0xc5c189868886ef 0x1f343f4835908ae 0x124a189c0070ec6 0xc4a1acc10b075a)))) (q (q (q (w 0x15441b783d307aa 0x1b1c1a287250ab2 0x3802189c901115a 0x2d41bb436f88b2) (w 0x3c1448083130913 0x1332189c8ad0b0a 0xdbc18984bf81a6 0x16147828d3106b2)) (q (w 0x31416d431385ae 0x12fc1bb44eb857e 0x3c144ae83ad09d6 0x149418945818b0a) (w 0x16043128abd0e6a 0x1b8416b88ad0d8e 0x3442189c3451202 0x16060d490431736))) (q (q (w 0x147419e80fd00b5 0x434590858080b7 0x168417d88ac8b43 0xc4c44c805b1106) (w 0xc4e02789010dc2 0x168444c805b1105 0x288a2dac04f1ce6 0xa140d28fe10162)) (q (w 0x13341be837f0182 0x214c1b783770c4a 0x220c45688fd1e16 0x122445640b19a2a) (w 0x1b84058852509d6 0x2d2058c4bf1202 0x41ac83770a4a 0x240437080b1000a))))) (q (q (q (q (w 0x343432f40b1915a 0x974144862b1446 0x3454441851d0162 0x240437085b50d66) (w 0x22b4676804f11fa 0x240437083130b6a 0xb5a058c04f11fa 0xa040dd827d0532)) (q (w 0x203c2618688816b 0x1d7422c8a550586 0xf5400f83950faa 0x17d441b8cb917ba) (w 0x1acc05e8d630e76 0x2c842878585009e 0x16c44742c39a62 0x235c16188a30b42))) (q (q (w 0xb0c37083068587 0xa040dd80b1016a 0xc1205ac27d0532 0x9f414082c386f2) (w 0xa6405888dd05aa 0xb5e0dd828104fa 0xc1645982fb113d 0x1e741c181d115f9)) (q (w 0x16c17d85710352 0xc1437086ed1e8a 0xc1e027850f0d66 0xc4e45b82fb1145) (w 0x2c405a82d7060e 0xa040dd827d0532 0x2c840f488d6816b 0x15c20f4c8dd1706)))) (q (q (q (w 0xb0c02d837f0352 0x7a418982990dc2 0x13c05880b505ae 0x9f414c82810376) (w 0x1cec2278f6e80b7 0x13c47c850f1212 0x22142d088ae8163 0x2c444d802b05f6)) (q (w 0x266412b861f07e2 0x24242878d630e76 0x1acc02d88f9120a 0x6ec13e8299009e) (w 0x100c125402b8502 0x2f3c72a405b8916 0xeb434084050422 0x2e7449b8b3f181e))) (q (q (w 0x14cc29888d70c4e 0x13c376805b0ade 0x100c46b405b8916 0x2f3c61e40b18916) (w 0x2cfc60783ad0422 0x189c6988b9d1c62 0x13c02d80b1060a 0x6a4087405b8916)) (q (w 0xac02d88d28163 0xa040dd827d0532 0x42c1d68b088057 0x309c62f896280b7) (w 0x1634376850f1ab2 0x2d6329860d0be2 0x240461a8c5f1781 0x17c435980b5117e))))))) (q (q (q (q (q (q (w 0x30d205acabf0c1a 0x43e55f890119c2 0x6ee2878bb51451 0x26443208de12071) (w 0x240461c8c35021e 0x2afc05a83790376 0x1acc05e85f10c1a 0xcbc62640b585aa)) (q (w 0x24aa087c04f1f2a 0x13c0c981e986ca 0x232c18588748327 0x3e5405a810f0326) (w 0x5c464e40b5809e 0x1cec258896115de 0x186c28786b31332 0x28f406088651ac6))) (q (q (w 0x1cec0c6410f86f2 0x186428786b31332 0x1cba0c6cd630c36 0x63443086c72076) (w 0x1b846b1873b0c32 0x64c1b588608327 0x358c0c6861b021e 0x2d412988dd06f2)) (q (w 0xba42e440b58056 0x1d340dd410f9612 0x24dc1c8899c8327 0xd3469a88d70c4e) (w 0x64c04880b502de 0x2d0a048c02b04a6 0x1eb414787bd0c02 0x219205ac2071caa)))) (q (q (q (w 0x64c46840918122 0x2446dc41bb9356 0x2194015804f0376 0x6ee6a08c348123) (w 0x64c02781e91171 0x81e0278f9511ba 0xd8a108c19311ad 0x43c4c385bf0786)) (q (w 0x39cc17782110c4e 0x94c103810d0576 0xac0488b33103a 0xac12981931356) (w 0x81e15e8b00821f 0x152c417828f16cd 0x23743dd8d630e76 0x314069876311ae))) (q (q (w 0x28f45908c75068e 0x143c35982bb1ce6 0x94c0c9810f1ea2 0x2d0a108c02b0122) (w 0x1a14732828f1e52 0x189c10380b50b8a 0xa248158f468497 0x13ac117c24b045e)) (q (w 0x34dc2c68b09074e 0x92e3138e3100b6 0x189c71883a7045d 0x14cc1a780b4845f) (w 0x170c33e84d1126e 0x41c103822f0b92 0x189c02d8e310496 0x1bb41088d3711ae))))) (q (q (q (q (w 0xac12981930b1a 0x21f202dc091021e 0x168444a88dd1e76 0x143c0c988d70d66) (w 0x2d61298f5104a6 0x16c05a848b0681 0x26ac048810f0056 0xae01582530326)) (q (w 0x235202dc73b1785 0x1a7c5db402b8056 0x1602048c1c71a4e 0xd3433540b594fa) (w 0x255402d896e820f 0x94c0158981009e 0x43e11d8cb680b7 0x8b2103c6f700b5))) (q (q (w 0x10dc2268e7705c2 0x32dc08e8c690c7e 0x29c42f586b30e12 0x1d34287833b021e) (w 0x1a7420482c6823b 0x29c42f5811d0d2a 0x1d34287833b021e 0x16c129802b090a)) (q (w 0x4760a7805a821f 0x2d20a7c10f11ad 0x43444780b58352 0x1b843618d848423) (w 0x223a117c3450422 0xdfc0d281a90f3a 0x242117c33d045e 0x8bc4cc82110a1e)))) (q (q (q (w 0x143c01586b3029e 0x81c087805b04a6 0xa3c31a4091823a 0x1ed469187b7106a) (w 0xb0413582090f5a 0xbb47198533007e 0xd344c98b8f05e2 0xac2d9810d0122)) (q (w 0x16c775811d040e 0x434821887c8123 0x24406080fd1dd6 0x16e103805b023a) (w 0x88a048c0a51379 0x634073410f8d66 0x16c015804f1302 0x47439e81e8823b))) (q (q (w 0x64c015804f01ce 0xc92027c25300b6 0x117c0078171042a 0x33ac64e869908c2) (w 0x3dc2f38a410b12 0x41c1a040e78962 0xb5445c80e710ca 0x16a408788dd0606)) (q (w 0x94c0c986b303ea 0x13c04a85e7055a 0xae015805b0b12 0x1f0a027c107114d) (w 0xd4438e405b8ece 0x79c16c40e78dba 0x2e0417681111c82 0x193a07bc2bb1442)))))) (q (q (q (q (q (w 0x128413d85cb0832 0x1cbc398869f205e 0x12a4742410f8d8e 0x53e3f68688823b) (w 0x63622e84a3092d 0x125a0c9c63d1699 0xf0425041e98d22 0x8465028470840f)) (q (w 0x1ff2111c5f50de5 0x33642bc422f8a92 0xff44bd424b8a92 0x1cec5c5425398f6) (w 0xf443e9844884f7 0x25ac467427d879e 0xf3c1e884490cda 0x1b8c28186ab0e0a))) (q (q (w 0x299413e88cc8503 0x7442bb88d90502 0x233213ec5030af6 0xa6605e82818056) (w 0x1b2475482830479 0x233c1e88d570932 0x614224866f0cce 0xf440ae8183030e)) (q (w 0x74413e8299079e 0x1c2412b85770af6 0xb0e37185030e0a 0xa6416189d9119d) (w 0x126c46742c384fa 0x1a2c34884d50306 0x1b8c13e82990586 0xf020c1c5030af6)))) (q (q (q (w 0xac25a427d8d7e 0xa6646786cf0306 0x60c14c84a31199 0xa660c1855d12e6) (w 0xb0e34382bf0f31 0x1c2a026c04d05f1 0xb5e30a82c7866a 0xf4a170c6c51bd9)) (q (w 0x14ec0c142e9881e 0x7a634581e88307 0xc0e297862d0e3d 0x35d2127c509049d) (w 0x1232182c647076a 0x4f2183c9831eae 0x2b9200ac141002a 0x1eea189c205075a))) (q (q (w 0x3c42192cc031772 0x2f4a197c6c50a86 0x321c09e81430062 0x1c343708758866b) (w 0x143423c433b8e16 0xd8e35b83d302e2 0xf2a1b2ccdd14e5 0x645b1437789b6)) (q (w 0x50c23a84710062 0xd42e34391827a 0xeb65f981410066 0xf0e14382890fe1) (w 0x100e35d80fd1369 0x22a2227cbcb0701 0xa62230c8ab017a 0x20ac30542998a7e))))) (q (q (q (q (w 0x10ac5b844898f82 0x1a0411185aa8917 0x12fe16f82db03c2 0x130e05e802b11c1) (w 0x17a2266c5531719 0x183429b44d18ea6 0x140e255857e89d7 0x14d229bc3e115ed)) (q (w 0x150c170456f92ca 0x11ec26b86f885c3 0x2cd22b8c38d0b36 0x37122c0c6e10e72) (w 0x147c4b3870d0c32 0x32c06e81148b43 0x10044d740cb8576 0x106c20f8db28b6b))) (q (q (w 0xf042e8441f8d8a 0x107e20f81a08b77 0x81a2dec45508e1 0x1cbc398869f0c82) (w 0x103c1e042078d8a 0x1d1c2a185028bab 0x1edc3e282928a07 0x17ee1a88c0e8bd3)) (q (w 0x18062e28c6d0b85 0x2cc2304c4db18a9 0xfa42bd460b8a86 0x187e280857a8c37) (w 0x18ae2798a8f1621 0x1be231ac1311ad1 0x6cc1c1464f88da 0x144420146598522)))) (q (q (q (w 0x199e40584f68807 0x1b541a68a4f1a45 0x115c29886fc8cd7 0x33c06284f70ed2) (w 0x19b640580d301ae 0x2cea337c033027d 0x4844ea46df8262 0x155c25046e38956)) (q (w 0x1bf625184788def 0x3f52386c07102ed 0x2b8a392ca4d03ca 0x734045475d819e) (w 0x14ec35f408b8a92 0x1dce0ef896c8a93 0x1b9c37486171ae9 0x334431d85eb0d3a))) (q (q (w 0x37dc37946178e86 0x46c4fd800e8f33 0x1a5c253849b0d7e 0x1d82347c6a30d1e) (w 0x3c14633479b818a 0x39cc071479d8b0a 0x1d0468247b59702 0x1f0e35b8c228f7b)) (q (w 0x64a3e6c4e90ad9 0x105404c4193876a 0x1a0459644158146 0x132420b81708f9f) (w 0x1b2422e8c59093a 0x173420e8496893b 0xed458a441d8d92 0x14347e344c98d92)))))))) (q (q (q (q (q (q (q (w 0x1f4e12183828b9b 0x19e23eac3451291 0xd1c02d47ed9aee 0x204c14b405b852e) (w 0x1edc3b487c50216 0xe0c1bf82610f7e 0x4660e081188fe3 0x1fce0bc8af90301)) (q (w 0x355a0d6c1ad0705 0x166448447f78a76 0x17641c682df097e 0x35c48c8059131a) (w 0x1ff63a18bda8b33 0x200e272876f0ad9 0x51a402c5011f6d 0x9fc11e40ef81de))) (q (q (w 0x11062208902901f 0x40240bcbbd18b1 0x95c40741018012 0x19e618d867b0cf2) (w 0x2f72407c1210941 0xe2a2edc5f70bb6 0x155c60e4821864e 0xccc31f8a5e905b)) (q (w 0x54c0bb4333864e 0x20be2a1861682a7 0x1aa205fc2d1017d 0x2cc05b849b099e) (w 0x127405c86a88167 0x2cc23e847f0996 0x162436486b708ba 0x2de36481928167)))) (q (q (q (w 0x152423e8cbf1401 0x13241b185010fee 0x64e36486b708ba 0x64a005c00b0165) (w 0x34ec1e041938946 0x1b342504363990a 0x1d14668447f8262 0x132e49c892e893b)) (q (w 0x125a267c413081e 0x140636084a508ba 0x31da3fbc6271649 0x339480a4833979a) (w 0x3ce241bc73d0d8a 0xfc72a483b927a 0x9ee2a1827a908b 0x19042a986c5178d))) (q (q (w 0x2de2f180b6908f 0xe0a42cccdf0e39 0x70c36f485b836e 0x16242f38e6a8dbf) (w 0x13040548dae90bf 0x13061dd8cda8153 0x2512437c1b700e9 0x2804623487781f6)) (q (w 0xe6454f489199fa 0x226609784c09127 0x2a4a0adc15b16ed 0x34080489b8a12) (w 0x17ac109822c8203 0x227e2848fe6913b 0x29d2451c07d013d 0xa7e14f82ab064e))))) (q (q (q (q (w 0x2fd2155c6e718ad 0x2fc2481c6b7073e 0x1ce462d49158e8a 0x362c13f8a0a923b) (w 0x2f5a48fc6e10e5e 0x11742528cc11122 0x24ae0ed85789123 0x24be3598739123d)) (q (w 0xeda49cc9b11ce1 0xfcc1d043b7825e 0xc3c43943f3804a 0x1e6e069879a927b) (w 0x9d2129c3fb04a5 0x267a124c31b0492 0x9d656d80d3002e 0x21a643480cf1101))) (q (q (w 0x13e627f83c709f1 0x3d7a27fc6b9194d 0x28ba4a1c6cb0776 0x1ca417c494588c6) (w 0xef411e42f98d52 0x179c6908b2303e2 0x1adc0b883bd8d96 0x16a40f887868e53)) (q (w 0xef417c83f1059a 0x39d42f385890d96 0xbe43498d6885f3 0xeec025872908d2) (w 0x281a10dc3d30436 0x99432b84070976 0xf841be871d0e36 0xbe64fe86d50de6)))) (q (q (q (w 0x1be413083db135d 0x300c5dc838306fe 0xd40198ace877b 0xecc1b085fe88d3) (w 0x17fe0678dba86c3 0x2572163c61d058d 0x1ed2394cb451abe 0x24d41788015007e)) (q (w 0xbc23dac10d171e 0x251e0868b8f0b72 0xdfa4a5c6b71979 0x1b14305494d826e) (w 0x248413789828c17 0x25562f38a40929f 0x56a4acc5451dd9 0x754550415b85a2))) (q (q (w 0x256e39c8c1285a3 0x1522281c1df0a05 0x154c267454988c6 0x257e3668c0a899f) (w 0x40f222fc45f1135 0x1d3c5f0451f8a3e 0x25863a78ac29137 0x107220fc559083d)) (q (w 0x92433c441d876a 0x132e2a984ca8ab3 0x2cea1b0c03f06c1 0x1acc0cc46798386) (w 0x168637085a08333 0xa820ecc1d9053d 0xd2c227429f8e9e 0xa361e1828c8543)))))) (q (q (q (q (q (w 0x35ca1d6c5dd0759 0x11c41ee813f0b4a 0x22821e1c98d08a2 0x12fa1eec87301ae) (w 0x176406b844f9dc2 0x176422744bf80b2 0x17d46a4444f80b2 0xe3423686f91f32)) (q (w 0x347c73087f288db 0x40c55b86888b4b 0x1b544c78d73068a 0x3d4c7fe48a188a2) (w 0x26346b9838d0206 0xe9410980590bb2 0x3bcc7b849639afe 0x14cc71886d51142))) (q (q (w 0x11c2450c451091a 0x30aa4b2c46f1f5a 0x41124b3c7430dce 0x251e02c834d128e) (w 0xf724b4c36b169d 0x29ac70143dd85f6 0x16e406a80c705de 0x1647938d730b22)) (q (w 0x25a22c8c10d08a2 0x181477745b98d8e 0x25a636a82f90de6 0x25924b6c54b0c2d) (w 0xe4c4c6496f9876 0xe4e0858ed71da6 0x1a7452382730b9d 0x400451f42738d86)))) (q (q (q (w 0x1d0c2ec863b12ce 0x9e417b872e92e7 0x1b9c29e822d043a 0xe8400483d30046) (w 0x7c433d8437087a 0x250415486111ea6 0x1d0c2ec823712e6 0x1d0c2a585b884f3)) (q (w 0xbde235805904f2 0x152c3a189710e61 0x14f602c846b04f2 0x164235827912e1) (w 0x14143c2899e92e7 0x7d444a815d1a4a 0xbdc453894103c2 0x19041e98643047a))) (q (q (w 0x2d3c34c86170a7a 0x152c235827912e6 0x31ca0aec74300b2 0xe8401186690012) (w 0x1a5c0ae8f870b52 0x17644b98b4f0d16 0x185c4a082f70e86 0x16423582790a96)) (q (w 0x12d20aec53d0c86 0x1b3c2be8577039a 0x5743a1843d090a 0x267a13cc46b0a96) (w 0x7840fa889501b6 0x14541f7887d0b56 0x229c0ae860f04f2 0xbdc2a586171282))))) (q (q (q (q (w 0x29720aec0590bb2 0x21f42d580db03c2 0x176426b851507ea 0x38544d58095112a) (w 0x30b4006821a81b7 0xf3c1e685891afe 0x21f45a588da8437 0x1694060844e84f3)) (q (w 0x36c1f5857d0e8e 0x236c496886503ae 0x176410d88a704f2 0x38544d58095112a) (w 0x16405e845102ba 0x208c2d540db890a 0x25444a82bb01b6 0x38544d5821b114e))) (q (q (w 0x1640ae84850bb2 0x15dc0eb84b481b7 0x2c6427842798afa 0x8fc19c88950576) (w 0x5e40c0831d0f0e 0x11bc279887d038e 0x1764228898d0182 0x26ac70a85890b1a)) (q (w 0x57445380bd11b6 0xe341f983ef00b2 0x26ac10d846b01b6 0x1642ec815d1c2a) (w 0x2ae404a40db890a 0x26ac70a8e6f112a 0x152c06d421b89e6 0x35fc1d2848c81b7)))) (q (q (q (w 0x2684348802885ef 0x21940aa85051a4a 0x191c3c381f107a6 0xe940818d7514c2) (w 0x21f40e3848d1246 0x162423584430436 0x229c2a580db11b6 0x176470a89ab05ee)) (q (w 0x1640ae80bd08a2 0x9e40ed844885ef 0x1a4c7b987270af6 0xe8425a8505141e) (w 0x106400482ff07a6 0x84c73a8c2d0096 0x279213cc5891afe 0xc761df83d3008e))) (q (q (w 0xae407c86b91db5 0x2884175800f112a 0x173c0cd81ff02a2 0xc74323841b0772) (w 0xd144b8837503e2 0x35cc08181c7154a 0x229c3618589074a 0x236c10d887d04f2)) (q (w 0x36c17b852508a2 0x2f42ec8e151356 0x574367848508d6 0x289476d419b80b2) (w 0x225415c86b9063b 0x6741a28a2105d6 0x29843c381f11576 0x26ac70a85890bb2))))))) (q (q (q (q (q (q (w 0x1ae40fa831c8773 0x385415c82bb112a 0x71c08183b8863b 0x83c323831d05de) (w 0x174c6ba81ff042a 0x21f413c88a70336 0x36c17b85250436 0x26ac2c486c311b6)) (q (w 0x11ac242815d1c2a 0x176422886cf017a 0x5240c440db80b2 0x1fbc3cb87e51eea) (w 0xbac34483511002 0x7fc1078e0b063a 0x1b542d9858d08a2 0x121461688a710fa))) (q (q (w 0x26ac70a85890bb2 0x57602c80bd11b6 0x280a0c4cf710d11 0x8dc35c809503ea) (w 0x62415d831d112a 0x229c0ae83070a62 0x16342ec8485185a 0x26ac2d98e150b12)) (q (w 0x1b54779821b10fa 0x16405e88db1e3a 0x7d45d5415d88a2 0x2562c486b9012a) (w 0xaec453812d1f89 0x25444a81890572 0x2410a83070a62 0x1b547798f1d02ba)))) (q (q (q (w 0x236c46e858d0b66 0x2f42358e151356 0x4b602c85d908a2 0x21d20aec3dd12c5) (w 0x246c45b82ff0b32 0x22840ae419b817a 0x1b2c1d2862505fe 0x16cc05e8d7f1cea)) (q (w 0x14c43f2415d8b1a 0x66c0ae88a68437 0x57610a812d0d9e 0x20041838f1d0435) (w 0x114436a8ef30d12 0x66e2d980590bb2 0x66c10dc0bd11b5 0x57415d82150b1a))) (q (q (w 0x225406d88dd01b6 0x1642ec846b012a 0xbec44a40958012 0xb46c08db882bb) (w 0x163c6b087628337 0x21940cd898d14f2 0x1fa41e58d730726 0x3c7429888d31d02)) (q (w 0x85436a8ef3060e 0xb404a88db11ba 0x1642ec8451017a 0x35ca04ac5b301b6) (w 0x1fa47408763015a 0x26342cb8eac8337 0x2f402c88db11a6 0x370c4b488b884f3))))) (q (q (q (q (w 0xbec02788b885ef 0x35c6fa88950eaa 0x11ac24282f7026a 0x135c3f288d30bb2) (w 0x13cc43e81c704f2 0x352c29286cf12de 0x3c9c36a8ef30b66 0x114405e88db1e3a)) (q (w 0x36c096805911ba 0x46608c8ddc809f 0x20d41e5853110b1 0x307c11f8f4e84f3) (w 0x3ab44538607023e 0x21f406f8f7f1a26 0x14944c68685104a 0x6243dc878b09e6))) (q (q (w 0x9e44b28d4b142a 0x219436a8f1d1de6 0x11442ae88dd1e4e 0x4b432980590bb2) (w 0x16242c685b301b6 0x37e0008005009e 0x22e44b787551dc9 0x1b544a385251de6)) (q (w 0x3c9c1a08923034a 0xea406b814111ba 0x42c6b983c3006a 0x121400280df026a) (w 0x1144367805908d6 0x13c2c680db025a 0x3b4c227834081bf 0x3bcc74083cb155e)))) (q (q (q (w 0x237479386d51e3a 0x13c2d980db08a2 0x46443e411f81be 0x135c27985250336) (w 0x3bcc4b78d4b0312 0x3c9c43286d51e3a 0x16406f811f11ba 0x2542d980db08a2)) (q (w 0x9e2027c04f0b1a 0x13c46d40959ed2 0x12fc44a404f817a 0x25042c888a705f6) (w 0x13c05e88db11aa 0x37e7e5804f80b2 0x36e415d8ed105b5 0x13c43280df114e))) (q (q (w 0x3bcc78e8f270796 0x36c46e88db0daa 0x284a027c0bd08a2 0x1e6206dcead048e) (w 0x12ec37a40df8daa 0x7a448f41198dae 0x167a08fc5430e76 0x13c45e412d8482)) (q (w 0x3a0c4c8c71176 0x16bc59a41238246 0x66e358874f0c1a 0x9e628884af0f79) (w 0xbde36285430d7d 0x346a17dc74d1969 0x17bc681430781d6 0x151430d8b28863b)))))) (q (q (q (q (q (w 0x2f401588e48727 0xee6244865c8753 0x3c6a1dfccbb0add 0xff44c143c38802) (w 0x288c67143cf87fe 0x3c43a781ba87bb 0xacc4a085d90c1a 0x9bc2e440f19356)) (q (w 0x14fc30f41bb84ce 0x15ec1f4857e87ff 0x9f613e81e88887 0x340a227c9591169) (w 0xa4450e44b58be6 0x141426a44bf8366 0x17044c3415582aa 0x141618b8d9489e3))) (q (q (w 0x145637385510e5d 0x86422680470505 0xc423442198bc6 0x14f63a28bda88d3) (w 0x12ac08d84651681 0x16364f783d28aa3 0x1f322c7c51d180d 0x14ac29383cb16d6)) (q (w 0xfdc31145919daa 0x181475643f784b2 0x167e296894e8b33 0x2c5a2d2cecf1069) (w 0xa440d645af8782 0x17263dc8b60835b 0x2652302c1b71759 0x2b4c17646178a5a)))) (q (q (q (w 0x187e1cd847a8c37 0x9f218ec6ad0639 0x181c753427d8d22 0x2b9a334c82b0796) (w 0x40bc39a469980e2 0x8f45238a268f0f 0x12842e587348f17 0x1e66370875a8b97)) (q (w 0x1e1a1dec3bd0ad9 0x170c2e3862503fe 0xf6c37847878d8e 0x1d9a378c4e90ace) (w 0x96403d47678696 0xacc2f5853c80f7 0x14f6288892a84b3 0x48440b806301dd))) (q (q (w 0x3be1e882aa80c7 0x197433082430bd1 0x106e20d8eb68557 0x3d222f4c547164d) (w 0x372c61045478a8e 0x10042e147b98d66 0xcc619888948f9b 0x17223f7c02b11b5)) (q (w 0x178c27f45c9803a 0x18fc59744ff8b12 0x1c543e085048bc7 0x1d344ed4317862e) (w 0x2e041a58f028a0b 0x1ea43d3878901c2 0xd923c4c01b03d6 0x93c21f436595ba))))) (q (q (q (q (w 0x7643bd48019c12 0x142457841d9864e 0x1306260800e8a13 0xec23bdc50d0c3d) (w 0x153407748238fc2 0xcce1c3833281df 0x5521c3c1e11cf1 0x287c13841558a7e)) (q (w 0xd4c13486330406 0x20d613a8b688a7f 0x80c42ccba104e1 0x22861a982690c66) (w 0x115c37882311c05 0x123c1b784930cfe 0xf7c3ec4231821a 0x3e6437c859b07bf))) (q (q (w 0x19fc06e846f1b32 0xaec2728a3b15c6 0x175e2eb873488df 0x252417782671fd5) (w 0x15346ab47d98576 0x42474d48c78d8a 0x1154229801907ae 0x2ab409e856d0286)) (q (w 0x139c0688aab198e 0x13b457044558356 0xafc7494923893e 0x251e2a185b89257) (w 0x21fa1fac3f50c45 0x2fd2311c881009e 0x91c16f49638d6e 0x181a4b4cead12cb)))) (q (q (q (w 0x10d61ed84350ff2 0x23ca3fcce3f09f9 0x130c47743a98752 0x25be08b813e8987) (w 0x3afa4b9c04b0341 0x314732497b81a6 0x104c222497d85b6 0x1d2c2548182930f)) (q (w 0xe761ce83d28e97 0x1fca4c4c6810de5 0x2604467498b838e 0x2c2c418800e9303) (w 0x26466218250931b 0x132e32383b50995 0x22024c4c98905b5 0x130243fc87f017a))) (q (q (w 0x14745eb44c18256 0x26562fb8a169327 0x32fa4c0c98111b5 0xed422649999382) (w 0x1dbc4d7444d8c7a 0x2f46db88da8c7b 0x102610784088edf 0xb2e16580ed05c5)) (q (w 0x140241cc5271071 0x29ea280c3b50aaa 0x129423c49a18bee 0x187a4d2c6af08ba) (w 0x50230fc3d31382 0xd2c1778e410066 0xaec0db810d1ce6 0x27dc2d980d3018a))))))))) (q (q (q (q (q (q (q (q (w 0x61c0bf49a79172 0x5fe28d80790302 0x33120c3c24f07a5 0x22e44fb810d134e) (w 0xc1a4d3c30d14ce 0x266c2434307937e 0x155c40b44879326 0x26b667a8c8a9327)) (q (w 0x3ed4088801b0ed1 0x382c16c82db080a 0x26c615d8a2105de 0x32a3decf310f79) (w 0x149438f40cb8076 0xf4a4dac34d092e 0x32c17549bd9436 0x18e2065c2bb05da))) (q (q (w 0x316231cc34d0696 0x46c62c41238246 0x10ec57641238246 0x2ff42b88994937f) (w 0x12ec27e45718bee 0x1cdc48f44fd8ad6 0x20c1ba819e8e6f 0x102c546870c833f)) (q (w 0x3a60748151033e 0x67c0bb80710815 0x1c3636d856e82ef 0x265645d80bd1179) (w 0x270e32385531415 0x233a42bce1910ad 0x233a4e2c8cd094a 0x274646d89cb817a)))) (q (q (q (w 0x299c15d870f1f3d 0x3f6c53349d393ee 0x10c4e989c493ab 0x3e7c09a8a6705aa) (w 0x226644c800e93b3 0x2764355845d197e 0x299c16a8043119e 0x27644cd8f9f026a)) (q (w 0x249a021c8cd0a3a 0x10c0fe49279596 0x27544fb8f9f14ce 0x74c1c940439f3e) (w 0x299c6a289f693ab 0x10c46d49d99f3e 0x1324646889093b7 0x26624f2c54508ba))) (q (q (w 0x117425286af0a02 0x26665b489488a03 0x276c5338ea11f3d 0x30dc075889893b7) (w 0x1294280845d0d5e 0x3c059830681d7 0x16242f2841d10be 0x129422e850101d6)) (q (w 0x276c45d887b0d5e 0x21f428089928167 0x12944fb834d11ba 0x276c05988cd1486) (w 0x2ce18689d91f3e 0xdfc26b81a50af5 0x15ea075c34d13fa 0x13240758f311f0a))))) (q (q (q (q (w 0x13443a986910a8a 0x3ae43e84a913ee 0x3ac49688e311cd 0x10c46d8f9f13ee) (w 0x2332075c30d14ce 0x132c3de43078e1e 0x12a407588dd0e82 0x234425489e510fa)) (q (w 0x1246c4800e81d7 0x1262f284a90b12 0x1240fb82230b51 0x47446e86d50b12) (w 0x3ac46886ad0bca 0x276402180b311b6 0x31409e4043919e 0x2ce03a88dc8093))) (q (q (w 0x12bc1868e851172 0x3ae2f689f70d5e 0x3ac46680d71269 0x10c7cf89f714ce) (w 0x3ac4d388d081d7 0x2372075c0431f3e 0x269c7cf411d84f2 0x47443e42238086)) (q (w 0x24b40d48d37119a 0x88c468830d1172 0x10c5338f9f13ee 0x3ca4379404381d6) (w 0x47649688cc81d7 0x351443e8279060d 0xc044538f9f0576 0x32cc13e422394ce)))) (q (q (q (w 0x7a62a1868d03d2 0x1d44fe816305b5 0x193c16d41638576 0x272c466427997fa) (w 0x229c75788b8860f 0x23743138301061a 0x88c02188d511ae 0xc24806441d8a4a)) (q (w 0x1ccc18088cf114e 0x88c46e87530be6 0xc3445c830f10ca 0x274c466441d883a) (w 0x148a20ec41d0997 0xf342bb857f03ae 0x39cc46744d187a2 0x235475888d7096a))) (q (q (w 0x225426586af0086 0xc3445c834d0612 0x88c46e8301114e 0x224469b88ce8a03) (w 0x22e428088db0a1e 0xc2418688a7112a 0x88c46e841d0602 0x9e2111cf9f0996)) (q (w 0x212213cc5f70f9e 0x3f32184c8b30cb2 0x11446aa441d8352 0x132e1a3876688a3) (w 0x11e2280cc151129 0x180c3f4447982e2 0x3646ce87631cca 0x1be433f86d70192)))))) (q (q (q (q (q (w 0xaec6cc86f5147a 0x1bd41fd8afe8a47 0x1b4c52c43fb8a46 0x1d7a2bbc72b0cee) (w 0x7141b385570252 0x17965cd87be8aff 0x37a2f6c68d1b95 0x263c2fd853306a6)) (q (w 0x2a5a06fce311306 0x35c34286831f5e 0x26402285d48c9f 0x11620d807115be) (w 0x2fd41cd889f07a5 0x2660e189c100da 0x22522eac34d1075 0x3f444a44038806))) (q (q (w 0x141621e850481fb 0x19de3218d1d0e59 0xd8a36bc5571881 0x368a1b1c3d10a9a) (w 0xdfc1c18261109e 0x1cce26d85688e1f 0x14523a0c73f19c1 0x2ebc4be475f86e6)) (q (w 0x1d9e36a8a4d057a 0xb5a259c4b30701 0x33c42742d78e9e 0x9047ea47bd8352) (w 0x1f3e3e983830de6 0x1f4e2818747099d 0x225219cc3391129 0x7b444a41f983f2)))) (q (q (q (w 0xb4e16a82d283db 0x2252171c2e31129 0x3b444a40f981f2 0x1ad635a889481db) (w 0x225235dc6bb1129 0x7cc44a46b98d72 0xb26164889483e7 0x2252195c32b1129)) (q (w 0x7ec44a41f583ea 0xc4616a831083f7 0x22521a1c2d50685 0x26e444a433d867a) (w 0x217e54688949077 0x225205dc2d50175 0x2de444a48999422 0x239e603889491c7))) (q (q (w 0x22524becbe51129 0x312c44a49a793c6 0x3fe07f88949373 0x22524e9c2d51fbd) (w 0xb54647440b8816 0x1fce16a87f293b3 0x4024edca251129 0x163c44a410185aa)) (q (w 0xb2e16588948b1f 0x26024c5c2d51315 0x13fc44a42d585aa 0x3a6074889489ff) (w 0x2a5a0bbc1771129 0x5c44ac4730d0e 0x12ac1b140198032 0x2484203856e9303))))) (q (q (q (q (w 0xb7a4f1c6d50e36 0x16aa4f2c0dd1ed6 0x27a6307867b07ce 0x21a619b886905b5) (w 0x1cc24f5c5fb18f1 0x1e6636187350f32 0x159a291c4ed0a45 0x13b4291852b07f6)) (q (w 0x26bc1c789a087f7 0x148e2fb8ea71f4e 0x159e42f8b130815 0xcae164832b05c5) (w 0x128c22e86b708f1 0x26863628c2888f3 0x5de0bb819f10bd 0x38820cfc6270ba9))) (q (q (w 0x90c09649ed838e 0x1b9c2a6872a825b 0x3a3c171472b8d8a 0x2cd40cd83ef0d42) (w 0x1ae4198874f1352 0x30046838e268337 0x113c47a42fb85f6 0x2072198c8eb11fe)) (q (w 0x18a1f7c34f06a6 0x222a031c4ab0a8a 0xfa43b9444f8c46 0x181a281c5430a06) (w 0x188e37a86f307c2 0x16c23b9cbf7135d 0x32c50985b18996 0x92433940dd81ba)))) (q (q (q (w 0x11b45484249957a 0x2882236c4e515c6 0x364a137c26b04de 0x366437c86d90bee) (w 0x12c026488b8dea 0x18440fd85aa8097 0x292c2788322809b 0x34c296810d1d16)) (q (w 0x13c634b8c2483f7 0x1a5e3808fef1131 0x335a13ec68b04f9 0x4341aa468b8e86) (w 0x25422b87d1091e 0x7e41714095940e 0x2fe43b941f98672 0xe0c27484db0486))) (q (q (w 0x27f437981b71e66 0x1af439b42438daa 0xb64123865e86ab 0x118c0aa4701851e) (w 0xd3c7b641558dce 0x1b407c818088c7 0x1dce1208a128e6f 0x22523e8c0d705bd)) (q (w 0x169c2d4838d03c2 0x35c065489581ae 0x19f43ee860093ef 0x27ee607871b0f6e) (w 0x4ce099825f1df9 0x28824ffc41b0341 0x2522100c3530402 0x372500ca210076))))))) (q (q (q (q (q (q (w 0x37657182bb1b32 0x3532501c6811b31 0xf5c1c84a05869a 0x29bc17143d788ea) (w 0x2a442cd8f989413 0x1c3a506c4e50df2 0x1c3e0db8b8701ae 0x351c36b8a2312b5)) (q (w 0x74c6e7495b8d8a 0x2362507c7510a1e 0x233a508ca0f095e 0x128c5088a158056) (w 0x4766e1811d141e 0x275225ac6ab0969 0x274c4334a0f8ea2 0x284651e89d39cbe))) (q (q (w 0xa641e94a179b56 0x287e49688649433 0x4743a88a171432 0xe8a50bc30b112e) (w 0x128c0c18c97141e 0x285c01588cf08ba 0xe8e08e8751112e 0x117425180f519d5)) (q (w 0xa94163901681eb 0x1c2414c86e507a6 0xac07a81d310d2 0x11ac08e82bb0ea2) (w 0xc3446c86b30a1e 0x1d2c4ea83d281eb 0x47446c87510952 0x144c3b8870a8533)))) (q (q (q (w 0xcdc72f8a3c854b 0x28640e98545054a 0x1d4414c8865143e 0x23344e580f5023a) (w 0x3d6196830b01ea 0x390208eca010629 0x29420841d39402 0x1b5a002c2bb000a)) (q (w 0x383451040a58d8a 0x3ec04c429986a6 0x3b341a78e368133 0x189c68b8c951dd2) (w 0x32c2152c6d5149a 0xb1e1e786310a66 0xf3e3138efd126d 0x15da208cac70de9))) (q (q (w 0xd3417c451389ae 0x173c7b085d28aef 0x10c40d7856c8daf 0x22a402788aa835f) (w 0x75c03146e5915a 0x1c2617e88aa80c7 0x1c2e08b800300ad 0x2d6a041c0830271)) (q (w 0x2a7442b41398392 0x2334273887c8e97 0x1146228821a8ea3 0x23423b8c5df00b1) (w 0x104451e42238446 0xc1434e849c8823 0x17ac1f583d30aa6 0x1cac5a3883d04b2))))) (q (q (q (q (w 0xf4a12cc63b0e8a 0xb14583449d9a7a 0x1b1451942c58e5a 0x42454d45538dc2) (w 0x1cb609e8143020a 0x2bd23e9c4ab0fa5 0x1a045548f39080e 0x215e1f78f14907b)) (q (w 0x207a386c3db0e19 0xc41bf87bd04c2 0x33c0a1813d0706 0x346068862a8f7b) (w 0x2804048c01b0121 0x276c0c0462b9292 0x135c391856690d3 0x17dc59686f90da6))) (q (q (w 0x210c0db8852912f 0x6cc0dc886a9087 0x3c60088d090a7 0x2e6249bc45d0d7e) (w 0xac23049d58dc2 0xf6457b44619156 0x283e1f0856c87b3 0x25aa399c1190e65)) (q (w 0x14743dc4a178be6 0x1b1409086f68f73 0xb2e35d82ca8def 0x1d7a50cc55519f5) (w 0x214c421475f8d8e 0x3be36280ee9087 0x273a2a3c7430a8d 0x2ad410d4127824e)))) (q (q (q (w 0x187e07d861e90a7 0xd8a4e1c6c31385 0x74411743638d8a 0xd563558354845f) (w 0x862281c4ab0a05 0x1d0c4a342198c7e 0x26063628980928f 0x47a4e7c0431809)) (q (w 0x70c4c6411f8d8a 0x7a636281e8931b 0x1e62099c2650265 0x1b0c36b42658086) (w 0x1ca62ee87288daf 0x3cca2e5c6c30b95 0x73c0ec47998daa 0x5de0e1817683b3))) (q (q (w 0x9222b3c1c30acd 0x1c0c34b42498e72 0xb1e1d382c68d2f 0x62199c3890665) (w 0x16141d6401981aa 0x12608280488713 0xe9e35c81f50b59 0xeb63e8859b1d95)) (q (w 0x6cc381ce2d0f91 0x1f464b48f648f93 0x81e1b38915040d 0xbc4160826b1079) (w 0x4641de426b85da 0x28da08cc56d07fa 0xc92160c6091456 0xef61c4879d0ec6)))))) (q (q (q (q (q (w 0xd3479c8f2b04d5 0x5c16e426b8daa 0x2272304c0d3027e 0x7c4116483d856a) (w 0x184051489d8552 0xb8a48ac06f054e 0x5ec3de4a258d76 0x1ef60d4817b819e)) (q (w 0x3c0d089150119 0x15d420c85730776 0x1cd43c5849b08fe 0xb3c39189cf1636) (w 0x40bc34986a50d4e 0x84c1b986cb1ee6 0x1a3407c81f8811b 0x192413241f98d42))) (q (q (w 0x14bc60d437586ea 0xb6a2bac56d0ad6 0x203a324c2bb13ee 0x3d9c0d0869f0836) (w 0x484362878b8aae 0x1ce413b480f8382 0xe6c07d848084ef 0xe642d54a2788ba)) (q (w 0x117437e4a298c1e 0x14341cc86b7119e 0x2abc2df8ac48a1b 0x7aa2dfc683021a) (w 0x3b0416d86fd8036 0x28ae3d287b7057a 0xd601a803d027d 0x148a01ec157017d)))) (q (q (q (w 0x273a05fc5f71db2 0x3042b84157868a 0x328c6554523947a 0x27fe4ff8498945f) (w 0x1fde4ce8c0d0fed 0x1b0465583a51739 0x28be22e8a2e933b 0x7600f801d133d)) (q (w 0x17dc3928ed91761 0x1244200848e9463 0x124602e8c60891f 0x28ce1a78633131d) (w 0x25744c18f050b69 0x1b542c28b1f0e36 0x260e29683588b6b 0x1b1424f882d1105))) (q (q (w 0x1b14416449f8576 0x127c185886a905b 0x19da112c225065a 0x2754382889907d2) (w 0x127e35a86e10c26 0xf044d084b90931 0x57c02381a28c27 0x145409786e91342)) (q (w 0x25e45ec8367105a 0x81a023c6c5001a 0x2b5a0afc10317b2 0x1022103cc6b004a) (w 0x270c49344098bd6 0x25247a846778d66 0x25741d28e1f0206 0xcbc1a288d311aa))))) (q (q (q (q (w 0x1ba64a082e10c4a 0x169c59c8ddf1bb5 0x327c18f869d18d2 0x17c4358860d1352) (w 0x169e2a08b54863f 0x247a07ac0f50ef9 0x1b144e18dff130a 0x302459c47058a86)) (q (w 0x1a5e2f881f50d2e 0x119e2f8861108cd 0x16aa268c43709a1 0x354a493c5f103ea) (w 0x25e6362854305ee 0x26160b8860f124d 0x2d144ae85a50e51 0x1ff451f82728b4b))) (q (q (w 0x10644bc42738c76 0x1174251818d0e62 0x26b423e47298a86 0x26041e947fd9366) (w 0x2082281c5030fa6 0x12c469741dd83ba 0x15262a485ae8fa7 0x1f4c2e688050af5)) (q (w 0xf4a2d7c4b103be 0x128c1c983ff1656 0x17341ff8f628fa7 0x8643f643ff8b5e) (w 0x16242f5863f041e 0x184a0eec2b303ba 0x126435384190096 0x155c1b9849b15b2)))) (q (q (q (w 0x1b3c25c86e10d8e 0x229c367875b0262 0x1b3c3ad830702de 0x86602c88ce8097) (w 0x43a183c9ab119a 0x43e2ab83730262 0x12e18388a70096 0x203c2d7c3450c91)) (q (w 0x23345bd848510fa 0x139406e45cd8096 0x184e46d80dd941a 0x1734468463f826a) (w 0x2332183cdb9060e 0x17360258307143e 0x12647b3804512e1 0xb8a022c5570d8a))) (q (q (w 0x276c00782b903e6 0x238c081812f05da 0x1b44c3809a85db 0x276c00780510b42) (w 0x366c081812f0282 0x1ad437087351ece 0x155c471833d0d8a 0xa9c022409b8386)) (q (w 0x70c1a2897105da 0xcf46d6884d0136 0x6dc46b86e10d6a 0x3541cb8ec8808b) (w 0x1f5c1c88a37017e 0x18141928c0307fa 0x11446d84e5189e 0x6dc43e8dc70226)))))))) (q (q (q (q (q (q (q (w 0x235c43288cf08aa 0x1b3c25c871100b2 0x26ac02583070b9a 0x26bc200895c808b) (w 0x197476f83e10912 0xd1c1a587350c4a 0x12e25d8525068a 0x11645c80451199)) (q (w 0x1a7c6878c89092d 0x26e362872f0e62 0x15a2022c04511a1 0x2fe46d84e50232) (w 0xbb60f587a7104d 0xf4c4e4833f0149 0x1ce4423887d1436 0xc1e02c88cf200a))) (q (q (w 0xc1c1cbc501119d 0x19424e430780b2 0xc1c05f4497856a 0x125a05fc16f008a) (w 0x21f442688471436 0x69402c8045119e 0x2fe05f81b10372 0x2fc02c863f02dd)) (q (w 0x5941e940bf9b72 0x3a7c2858b39068a 0x28f443e81e10196 0x1b842ec90051426) (w 0x25046ae8739017a 0x2f609a80bd072e 0x2f446d846d1b71 0x5bc05f85d91282)))) (q (q (q (w 0x9dc43e40bd808a 0x211c1b183d3114e 0xdcc3af85a2817f 0x2fc230887f04ee) (w 0x1145bd8a1f0e72 0x2fe05e86cf0972 0xd8c065c49f07a5 0x59639c86c5108e)) (q (w 0x12e402280bf119e 0x2fe05e80590d9e 0x31c06a83bd07bd 0x28dc1c88ec91d4e) (w 0x15a41fe88d510ca 0x194c4018c030ada 0x2eea063c4e500b2 0x1a7405289710cca))) (q (q (w 0x155c1d38927009a 0xe34548404d8be2 0x236c31b80c681ab 0x2f402280bf0e22) (w 0x324c2928b4e817f 0xfa443e84670ab2 0x160442383d31d3e 0x176437087391aba)) (q (w 0x233c1b186c51282 0x176423688db0436 0x35402640c79282 0x12e4063816511b6) (w 0x3e0206ac9410d9e 0xa1c12f82eb086a 0x19a43e0834b0702 0x200c601856d07fa))))) (q (q (q (q (w 0x18dc2728bb90ad2 0x272c46d815d114e 0x2fc82880c701aa 0x194c36780bd0972) (w 0x12f478c4045808a 0x22e402288cc817b 0x16c476387d8808b 0x1f3c1bf83471f6a)) (q (w 0x11446840bf9426 0x9ec26789e0808b 0x31e2558e450e76 0x12ac51e80c11aa1) (w 0x104c2be40d59516 0x1cec13d82e10a2e 0x40147bc41658a86 0x15744bb80c7023e))) (q (q (w 0x236c13d82e10832 0x592063c04f119e 0x3c2c43e884d03b6 0x22e406388651a2a) (w 0x236c197834511ae 0x229a063c04f119e 0x15440eb82ff01aa 0x39bc43e804f119e)) (q (w 0x3aac1d585c281ab 0x91c5a886850586 0x262416d82df09de 0x35c71c8a831d96) (w 0x9e44f280d510ca 0x23544d58f2711ae 0x1ea063c045018e 0xa14383809f0042)))) (q (q (q (w 0xdf444c81a5083a 0x366c13f841306fe 0xb8435a89a7068a 0x1cec370827b065e) (w 0x1cc04083d28043 0x10fc03dc8a30142 0x1a7c20d8e1e8103 0x1b142a18f670342)) (q (w 0x1c403f823c813f 0x15242b988a30142 0x17404083d101de 0x1840c7407f8d8a) (w 0x150c097800f02ee 0x4bc04f408191c6 0x27a06ac9db038e 0x2060e380d50102))) (q (q (w 0x3c79884391229 0x1fa04fc07110d2 0x25c41b6809f054e 0x1fe0e388e30102) (w 0x1fc040833912e1 0x213446d80d110fa 0x36e443286590042 0x233c46b88b9018e)) (q (w 0x864668045009e 0x1ba203fca1b1eb9 0x37fc6ae891f0d22 0x150c36288db1822) (w 0x11401087430e22 0x206022804f119e 0x13440eb844307a5 0x150c3a184ab1302)))))) (q (q (q (q (q (w 0x31e1768622813f 0x219404f878505b5 0xf7a04fc2bb125a 0x3b2c4f28989075a) (w 0xbfc11f886501ae 0x194c04f88a7128e 0x20437680450042 0x206022804f119e)) (q (w 0x1d0c345851507a5 0x8428088da813f 0x6941bf40818102 0x13441a283d30886) (w 0x1d0c25589810136 0x1bb402285430042 0x10dc6a740d58102 0x17c40fa89e907a6))) (q (q (w 0x144c2a3411f8e86 0x5541e984370c82 0x150c3a181c713da 0x34443e41658d8a) (w 0x219405282a902ca 0x20402280210e86 0x11402788cf01aa 0x1166ff891e8043)) (q (w 0x8645c80211199 0x72c1b381210f15 0x21ca040c0210d8a 0x1df401040d59726) (w 0x845c988da82cb 0x1a0c4198ca482ef 0x11c41d685fd003a 0x35c54485bd08ea)))) (q (q (q (w 0x234446b886509ca 0x59446a832d0576 0x844d5808102ee 0x2061858020803b) (w 0x12e41b385570135 0x743a286cf0102 0xbf4543401d8042 0x596308900a8103)) (q (w 0x21920bbc32d0041 0x5dc28182fd150e 0x764668021003a 0x219406b876f11a1) (w 0x7401088cf0616 0x13c4664177919a 0x740bb818f919e 0x3fb200ec021065a))) (q (q (w 0x19347ec40218522 0x5b40b58aa30676 0x155c56c86b11436 0x20d409e416b8dc2) (w 0x43e3ad810e82db 0x28f41a3828f1d71 0x44c15d8a4310b6 0x72e0db817784ea)) (q (w 0x97e1f18be71311 0x2e9c36c80c71d81 0xa5c628825f01a6 0xdfc1308a2b0f8a) (w 0x97e0db87cf10b6 0x9de3e785611b31 0x2e9a13dc6030df1 0x9161f182db048a))))) (q (q (q (q (w 0xaec3c4827706c9 0x9de51e8a130036 0xd1c7da88230b49 0x16a13fca431c5a) (w 0xe0c521827f025a 0x9fe1c78e0680b7 0x3a9c741863d0cc5 0xe343528a08850f)) (q (w 0xa5e35c85ab0b52 0xb0e3678b3d089d 0x4c0b3828f00d1 0x1e040d880cd10b6) (w 0x16a009c1b11a22 0x16145ea83890f3a 0x13c467405b836e 0x59e0d580cc80d3))) (q (q (w 0x105412d83eb0889 0x18e212dc0710146 0x842b58f09068e 0x21340dc8291107e) (w 0x96c3a588d71172 0x288c530823d047e 0x21f42ab81210382 0x16cc5bd85570e46)) (q (w 0x1a8c37b40218dc2 0x8ac01088d0851f 0x1764367875b044e 0x12142d78b888043) (w 0x22e42428612844f 0x89c47f422b844e 0x8ac47c88fd04f2 0x8a42f385d90042)))) (q (q (q (w 0x254a010c8a710ca 0xcec0c08691028a 0x27741e9861d00f2 0x8f45118a1b0d9e) (w 0x219409081c114c2 0xa3a03cc55706ea 0x1e4242830513de 0x2dec06e887d11b6)) (q (w 0x22e400e848510ca 0x234400e8021114e 0x11b44e84021950e 0x1e6010801d0bce) (w 0x234403c8e150431 0x1e67e580218042 0x96a0a2cea111b5 0x1a9c4a841c1854e))) (q (q (w 0x1c444fa837312be 0x4d425c801d0426 0x6dc09e81030d9e 0x126a10cc8d101ae) (w 0x8645d28d3f1ad6 0x1b3c03c81350972 0x84c17286c30e22 0xb5203cc01d0042)) (q (w 0x3f2c46881351d42 0x8600e802100f2 0x231c348839d0b59 0x1cec38240799682) (w 0x7dc09080788433 0x157443289770246 0xc140108543009e 0x1e600e85890bce))))))) (q (q (q (q (q (w 0x89e7228279115d 0x18c44282791119 0x86610c8227200a 0x5541b6851f07a5) (w 0x1cec1978c9b1f4a 0x401413c885d10e6 0x150c10c886110da 0x7403c88d71c2a)) (q (w 0x13c4678a870042 0x4c404640798042 0x1e400e85431c76 0x8402788cf0042) (w 0x1e60b687ba8043 0x18ec46d87390aa5 0x374468408d803a 0x1214010808d085a))) (q (q (w 0x1ce45ff8a0a811b 0x18d206ec711116a 0x3740aac2130d36 0x24b42f5863b0d86) (w 0x74010808d1fd2 0x3a84216408d9172 0x2744468846f13a2 0x23604680210ca6)) (q (w 0x1a7413983051ffd 0x259c3a1854319a2 0x17ac046806901bb 0x1df4010c01d0042) (w 0x841858a1e80d3 0x2361a0806980d2 0x16b42fa838d1249 0x16240fa86b90b52)))) (q (q (q (w 0x127c39583d28433 0x36e2113c8470e72 0x704205422980d2 0x264c1ba81f300c2) (w 0x21f44fa833d0386 0x36b4432884d08aa 0x234445c88d70e22 0x23411486cf0972)) (q (w 0x70646d801d00d2 0x70c03882a70145 0x8662f3821883e7 0x200c2128a630581) (w 0x21940db8605189e 0x235c27284851b72 0x1394034801d0432 0x70646881c11172))) (q (q (w 0x1b0c31d822711b5 0x102434e87228453 0x291c0ab422b8d86 0xa14154829d1d4a) (w 0x28dc75385f50cea 0x200c211852507fa 0x1c440db86050ad2 0x55e27285eb0c76)) (q (w 0x12140ab8db910c9 0x8a4361863b044e 0x740e080691172 0x7064e8815791a2) (w 0x114446985970df1 0x86446784e500b2 0x740ab806909ca 0x1a419688d10382))))) (q (q (q (w 0x150c39d804482af 0x1cec35a8de4808b 0x236c0e0c5430d86 0x89e00e806902ae) (w 0xbbc1a281030b95 0x1a8435381ff05d6 0x8c171822d0572 0x188412682570742)) (q (w 0x16a42d6802907e2 0x16242f381f50d72 0x44c1434229803a 0x3b641488e2d0366) (w 0x265c4ed889684af 0x21f40e38257109a 0x21944698a6301a2 0x150c6dc88b911ae))) (q (q (w 0x89c04682291c2a 0x1a400e85430382 0x55c02788cf02ae 0x1d0c60880ca811b) (w 0x39ec10f811e8197 0x5f416140d192ce 0x1b3c0c482c5034a 0x1d0c21e86710bea)) (q (w 0x3a1c1fb83210636 0x9cc3388c6907ea 0xf4c21e8b07147e 0x32c46d80d1148a) (w 0x17ac4b3874301ba 0x74361808d0c76 0x1a4196815700d2 0xd3))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,30830006724629745713192979),(3,220453289377796),(5,69823915677937673894011027),(9,2292152473387952297259347254386704),(10,17593863946245),(12,382835107062423557),(14,140203169316985),(16,9408794346274111004725),(20,73753035317191154599231637),(21,139102516093015),(26,39034340671495),(30,7748474770410060284051),(33,2040039),(34,77078356160953570773622990),(35,42540468503560864622402696962653536380),(36,247727118711201811),(37,23295470272969535963071841104345736725923587678263),(38,9408924971010579005492),(39,123703179010133),(44,66527433515093),(45,171522419773476630708843453082706876227609),(49,1040455223410401433),(52,140201960611925),(58,69823350890528),(60,143617669242685874626925633556),(61,539804727765020336780639010951),(63,9335137999113787392157),(64,106108576768025),(65,788217905451991176),(68,633901773675301922483341852832),(69,1013423726082072711),(72,25388807397082652425232390),(74,11601918239147480104742537701976965884848447537177),(76,73752408055824055629127813),(77,77380661330763833635692734),(79,9408947495606456778942),(82,1153061708514386092),(83,12819292332),(84,28715161434176124608938005),(88,3689740663647176466457),(89,139642339254304),(90,34155364430346313942638614),(91,1085494519158989007),(93,100067571884085),(94,53882311630898),(95,2535600813078204044553334200352772),(99,37783433372969283640139780),(102,508960089374457885),(106,9408807857624829624344),(109,572025875844210733),(111,4686036006805437079607),(113,25389360799403214108672004),(115,69825297080375),(116,77077212075463598836686900),(117,563017027187785773),(118,117107988783156),(119,9445881515601102069975),(120,9335088446322269692009),(122,16980385985),(123,30831335034323189417549870),(124,86321663090740),(126,117108525670452),(127,8117526774614707970100),(128,702645114753835061),(131,70126220505415531740192793),(135,631425591512845709466798653623),(137,508942495712141344),(138,212944427136656475319624056836),(140,4612122919824219709472),(142,252558508504491642501588156455),(145,8523395679932774555780),(146,999917329071923353),(147,945856537599049875),(149,118209782145156),(150,468429893160804397),(153,572014334193311791),(156,8191286718313780134033),(162,1134960438115999769),(166,76472675441738631404036244),(167,990388907281769675807300927506),(169,6936818032816577216652),(170,9408911461862038233271),(172,75566055071188231870718099),(173,118210050556051),(174,1499188),(175,42540468503560864622312592533909110807),(177,4686035980413466746909),(178,596757225082654602035285229700),(179,508960089374433305),(181,2843689419778914654952343247352481827706347675),(182,14646962521644095184916),(183,1253430),(184,1031444175731146949),(187,279805582297312133344009650201),(189,292763114984939545),(191,64382863919840119001161876),(193,9445872500154771898583),(195,1148535016793931933),(198,9076811516241478590662),(199,123709421158521),(200,563003285842878496),(201,1040457423105220821),(202,119860458823823),(204,77078356093389130197033117),(205,76473450452709699157786676),(207,4685981958109330333718),(211,1148557009912471759),(214,62126769283089),(215,508960090381066257),(221,468430990793498671),(222,6382978816356022435886),(229,34155954870277360027344921),(233,252558508393802167011315433476),(236,66498041373283707463499912),(238,633898146418173692232620032157),(244,77380661398322226696749271),(246,11611185204),(249,936843840786145416),(250,15369281588),(252,1130498624762978356),(253,38386973832958183657906197),(254,85765598388249),(256,571987392802971655),(259,586852495510442991839427666068),(262,31435797993665150559920133),(264,50583239565332),(267,628940642424331268322118254734),(268,8523427155094132138036),(269,8322211925),(273,2039904),(274,9408924968261799911520),(277,1148550411634589871),(279,1013430876934627473),(280,309516143240291881923102810137),(282,74355690162263947768733721),(289,572025878662881305),(290,311992325771538845284184719380),(292,631425893670518148126872502461),(293,68010194893606654997430422),(295,140202431127709),(296,1819524076029878304),(297,468430991934496847),(300,1148550411634532545),(301,39881383598817348051967330852317307016),(303,2555893128923544553395338852343833),(306,631421964366411451708906930366),(308,30239925592079),(309,314474553042879642188718202902),(311,61026586763311),(314,247727118711201797),(315,20771215915286340538450540156099461144),(317,68726255485005),(318,9039940546092263465166),(319,4169432590551519764557),(320,139096341798996),(326,277325772619590373231521382449),(331,584377824689692690899568074804),(332,572024226576769071),(335,626471413245720453040263397533),(336,292764215503224854),(337,1085487370991141009),(338,38388006967746843095261249),(341,279807698175818434919547650064),(342,1139538264443338925),(343,77380587593332631719485585),(347,9445818439365111021713),(355,572025879065714767),(356,12550823988),(357,959370085729984564),(360,8117414155484079988869),(361,837769598262722613),(362,1040449171868319797),(363,1139543211641413805),(369,9002857882567748780084),(371,86322065752196),(372,119860794851527),(377,4169459615997977272337),(378,3285287),(379,9408852906269715611783),(380,572025878998425662),(381,9335137992516717682876),(385,572019281593229374),(386,9408884439714182652111),(388,8855256889681965924377),(392,1116998272919207989),(393,463918594066161671),(394,3763397025106856566790),(395,4575346525265165926444),(398,1121528813736173783),(399,77380587593330983593279700),(401,38387158331941710465277956),(402,14610384306913283522592),(403,106115557081245),(404,139101174472878),(405,9002853371271070253108),(406,1581108),(408,9297717512285738139702),(409,623994626140793147029368316061),(410,30528771529027800646492180),(413,5132063721736688662495436910100668),(414,139100905775156),(417,9298023808194401632309),(426,1148557009912316124),(428,463922444504342535),(429,12953575596),(431,106115690905654),(432,459410047710519335),(434,1906761929699564254969570930106372),(436,38387859393796452441759781),(437,140200551833772),(439,51682885181459),(442,77077876478042664596930735),(443,15053106167432971141196),(451,90719708962869),(452,4464575992126815543303),(457,9445746394417134674080),(465,9335137992515239993397),(467,1044961022799544372),(468,1139537163924217958),(475,9076798001593970188423),(476,20605326119329653072569700807524859948),(479,29017724939481407440912404),(481,69827377619015),(485,224306412503116),(487,4685981958661636341798),(491,27808430162463454560198676),(492,29017651170518961557717020),(494,9335178530960543432861),(497,3959857172),(502,9003056068993060839629),(503,8523341871),(505,14228693133),(509,4612122915423690072093),(511,633898146196754209955879583897),(513,1013428127953821748),(514,55528894382125),(516,1108018014988288175),(520,604180029024783564175888015413),(525,15436669071),(527,9408807865323961450646),(543,123709689569425),(544,77380587593332631518183569),(549,131956429430928),(550,8892375605649576943782),(554,436895896790343705),(557,14351972260597132320786),(559,1126021967331893405),(560,1139528365683712054),(561,572019281391788079),(563,1153054011127627949),(564,47832446869511),(571,38387195193890916597440534),(572,69219305198682468769243342),(573,990910679573102740),(575,999917328870719671),(577,9261364524272049627284),(579,76473745542069733964357766),(580,37480722248663321169739820),(581,4169459613798752854093),(583,47834259382294),(584,792721505079361671),(586,140203236122769),(588,999917878962077846),(601,314470925970241356379577516064),(602,1139547611097473239),(607,4685981937217938071569),(608,69823436044574058253271172),(609,1139533865389334624),(612,8523409190731657134287),(613,1751935993403334700),(614,140202699579596),(617,68916446482411162749247630),(629,1139543212379906212),(632,1148548762098712766),(636,12839492374438441811996),(638,2515258979331053215718157349814300),(639,1085494519158644788),(642,9335137992517187469517),(644,8080633274370245238932),(646,1031448024021835862),(650,1153061708849963198),(657,534854476883373740126638628917),(667,32946770778245046251143196),(668,12913288357382778961998),(670,68010268680586249578455185),(671,4685941425712012869679),(675,9408924968811891384480),(685,74357940935341591244529842),(691,77077138351537698848776244),(695,3542202753600629358668),(696,65289853238766847614845029),(698,15053115174631689027616),(699,572025878998425655),(703,1148536115432759443),(707,213861857525859),(710,1040451374381850710),(711,9335020892328060756020),(712,15053106176229332672544),(716,69827377799213),(719,572025878663061551),(723,77380144799410672119767247),(725,1062977070777794724),(727,860234813532463157),(728,30225543850852327656562692),(730,2576175536109455283082613892792364),(732,9445881516150320717996),(733,77077507489113046001041542),(735,3800475183379724541977),(740,3320792278522472734741),(744,1148538315932745878),(746,572017630178107414),(747,631423777755140872551546732710),(749,563012082741321796),(753,72846303883324159557943441),(754,17531121683041232512786438),(756,77380661380305078804144288),(758,1130524467044843668),(765,69826370822199),(767,238706724847099912),(768,98531513050719486512644174),(772,238718269719232517),(773,1148541614467752086),(779,4686035998007800373303),(781,391851654649405462),(783,8043753310768690602117),(789,207992666979528472166406488085),(804,387356301359243317),(805,9076838540037728886919),(807,454917993894682649),(808,1148557008704381141),(812,62126769250321),(813,1639378441399312433),(819,122407281429727605179383836),(821,572025879736623159),(822,8214690355266556165292223898001429),(823,175654130839355399),(827,77380661434351572800413889),(828,8191178622027387027601),(839,8449631224934608576665),(843,633901773564567415396318699572),(844,72845455256526777952116878),(860,16443547700),(861,16443416628),(863,9076798002144061571207),(875,77077581330138584218648710),(879,8191322743263783526545),(881,123709488152729),(882,7896161326732369723446),(887,77078356093386377659580561),(888,563017030140936269),(893,79172421296193),(894,1315106069726666773),(895,1842001386330562566),(896,34156213156219589218418733),(897,14905541204446269349905),(900,117660696887350),(901,688374454119849186072822095878),(902,314473948469262345536983933006),(903,314466089565910059669227216921),(912,77682892848727232232439986),(913,1148555359436914863),(914,563012082606710829),(916,633902378211949169247122006206),(918,2029285977041364189188),(920,1153061708313116862),(921,68725987041312),(923,66497856775238581174181940),(928,1148554810352066750),(933,131951059804241),(936,116558702321757),(942,563000534513197081),(944,216055242866692),(945,218254266122244),(946,9335174030110769184956),(947,38388006967722100727685126),(948,222652312633348),(949,3318039),(950,224851335888900),(952,544997684231725141),(953,30240126935085),(954,3252489),(955,3318025),(956,3350793),(957,8302007727800557142149),(958,1581110),(959,3285261),(960,3318029),(962,85767611654165),(963,5172564151739347282571593406758982),(964,16617114724940539780477122406007373845),(966,3186967),(967,1253440),(968,139104663568468),(969,3350807),(971,3318043),(972,69827377504303),(973,1769943792292634630),(974,3837386693622905561120),(975,3318049),(976,3350817),(978,3219749),(979,3252517),(981,3350821),(983,3252519),(984,1148557009912430812),(986,26297235908875983368978457),(987,216057927548972),(988,77380587467212049937047700),(989,217707194990636),(990,35737684910105),(991,222105241501740),(992,224854020571180),(993,1062976521022120100),(995,3285297),(996,1819524072808325137),(998,4058752127208774164559),(999,562985691106353184),(1000,2576175524018721153735848651767828),(1001,9445818456958974992544),(1002,105007051874326),(1007,3252551),(1008,3318087),(1010,222657145061452),(1011,14942268070955837972498),(1012,217709342736460),(1013,14647120165776485146642),(1015,117106310848599),(1016,2271845296823007332876176456826884),(1017,5111711971772292256281481385705525),(1019,534855082268683806469490794558),(1020,2515258979633616757054436358225948),(1022,604182749218571719067552497716),(1023,216060880781411),(1024,9408852905719825146001),(1029,3318109),(1033,144128933447737351),(1034,3318111),(1035,1040453574210543748),(1037,15053110685878018850874),(1038,524342),(1039,1955562061586669551620),(1046,1148550410560610461),(1047,1148550411634614487),(1048,8117526762517664342163),(1051,9408979014206107541697),(1052,53332421566486),(1053,9445872513898733871156),(1054,8892371075658247446664),(1055,508960088569397265),(1056,8855464076159304409142),(1057,1008889889078911009),(1058,2619698896935045136423),(1059,1148557009375387855),(1063,292763115857379348),(1065,436896998315434009),(1067,69827176570927),(1068,38387453335714109019439118),(1069,53330676416537),(1071,103915527053364),(1079,572010483352526873),(1083,117108525670534),(1093,309519165370188809832652644356),(1096,1121518367771648213),(1097,1031446924644491461),(1098,604186074354943536038498705433),(1100,139100905914420),(1101,9335151512112028197038),(1102,8892375604547246407816),(1103,8080633258976881049740),(1104,572013781216280623),(1137,118208037281844),(1139,8117535783463230349364),(1153,8449599695888791535749),(1161,1324114371378864147),(1162,936843840987472005),(1166,1148557009375371469),(1168,69827377741886),(1169,563003283292266521),(1172,69825297276990),(1173,549493036447866899),(1174,46732935602201),(1175,77078356160951921304895701),(1176,382835107532316694),(1177,3689546993467687747588),(1178,391843406298685460),(1179,626472017007635983251549601888),(1180,77078245457959033134047404),(1181,125352446664809),(1182,138555176222744),(1183,69825095983126),(1184,126459139006569),(1185,8560329705974398378119),(1186,76473634987712128990503090),(1188,34088551882774),(1189,75566940564456010818404530),(1190,292768062317453333),(1191,69827377741871),(1194,127008962683013),(1195,10268893316),(1196,123709488275639),(1197,77380661434358721370841245),(1198,495453140528439366),(1200,1139543211171651741),(1201,8449599695888791928980),(1202,59926940852244),(1204,572025875709927444),(1205,9335174030110970544343),(1206,140203907670241),(1207,688320655740154108318809391110),(1208,17114325164),(1209,8191250689517230866567),(1210,1153061708514443439),(1211,119307280056406),(1212,77077507516135194125549774),(1213,27203708975707365537128454),(1214,77380587498732847335899188),(1215,100615515013144),(1217,4685936918815997894663),(1218,72846230222468997331918900),(1220,68726724927508),(1221,5111724359635903771192778510401589),(1222,8117526762517462917254),(1223,69827377872958),(1224,38387564173826530413649952),(1225,1148544913069760644),(1226,1139528367697559616),(1227,127008022601863),(1228,14646994047942407692292),(1229,1139529467276009619),(1230,5050854846393859012713111079411813),(1231,30240126828564),(1233,100617327526020),(1234,1121517267924459716),(1237,131956831363177),(1239,3320765255823988736044),(1240,3726634151794729984038),(1241,117107988676660),(1242,4990007617582793537149608980389943),(1243,9445872506201683009693),(1244,9335137994716411568180),(1245,77380587606836832189685934),(1246,1139528917050818717),(1247,626472924403076057561642172561),(1248,121510330744989),(1250,136903760986196),(1251,1153060607593439420),(1254,117110270566547),(1255,631425591586592153365460287678),(1257,954848893110493205),(1259,69825498669118),(1260,5756068781163868618805),(1261,86321663098932),(1262,139103053660317),(1263,46733808017428),(1265,38388006891177951707627582),(1266,5704687621),(1267,1044961022799683717),(1268,77380144830940816575168676),(1269,21103725753174213833784206204711616516),(1270,9445818456959444689053),(1272,2039872),(1273,68727664812061),(1274,14967038078),(1275,3173222820734921252885),(1276,117108257235078),(1277,2576138397908276654113774499119148),(1278,8523849820),(1279,69521425955105634350530710),(1280,34088551882759),(1281,563017579560869933),(1282,572010483352526877),(1283,33854018585810625662386222),(1285,9445881522749001547998),(1287,490945691066671136),(1288,954848893110509621),(1289,3691421732),(1290,139102583955577),(1291,1139547611097399511),(1292,118761685901447),(1293,139102919516317),(1294,571992890495336480),(1296,34088551882790),(1297,139100905914525),(1298,7859159749997756579892),(1299,73752592532275843491405957),(1300,8892375604549931081892),(1302,571992890495377446),(1303,74357424381469331945603206),(1304,311998673001197845845612339246),(1305,572025879065534511),(1308,8855464076159572877366),(1310,3691421716),(1313,53330676531225),(1315,140204578291884),(1316,423386198426705945),(1317,4685909891719534927897),(1318,68727664943149),(1320,106115691421853),(1321,508960090515308561),(1323,9335043388883103547537),(1329,131956697178221),(1331,2039860),(1332,69827377766485),(1334,15503515702),(1339,382836208453320729),(1344,8254824468),(1346,12214247444),(1347,100061262815257),(1349,10268852361),(1356,71333560125763489279221905),(1357,81073589989720068),(1363,864776896871931929),(1366,436900846605959197),(1367,391858252256043033),(1376,314473646348514927369418973228),(1378,30240126844950),(1380,1139532216055480524),(1381,139103053717710),(1382,572010484829118496),(1384,9298240002412830990441),(1386,14942101406429315383300),(1388,1148555359906676919),(1390,423386197420032007),(1396,1148553160883421371),(1403,29017651170518961356374044),(1405,7674566190327542120583),(1409,9002984003701568995476),(1410,35737349365785),(1413,66498779238544706290983045),(1414,936844940499099784),(1420,391858251249393671),(1424,468430991934283783),(1428,9445746394417134698656),(1429,77380144799408473029337248),(1430,68727664943205),(1433,524340),(1436,9335137996365948010660),(1444,1139534415213011092),(1447,77380661402831873436532908),(1449,9445881518899099713708),(1451,12215033909),(1458,9445881522749001416894),(1460,1787959290313760772),(1461,1837530776884428881),(1462,69826371133531),(1463,123315119582654135588864081),(1466,9003096603039176081581),(1470,3173083187703512612868),(1471,37480722248671019093557292),(1473,34088551653395),(1475,572010485097603104),(1477,633902378470248625024578281678),(1479,391851654649405465),(1480,508963937866588197),(1482,88514981232656),(1487,34155991781788153232621605),(1488,69822679752751),(1489,9408979023552426025150),(1491,4648863265240792809516),(1492,508960090381459488),(1495,69827377897573),(1496,4648867771589467684908),(1500,8389361723),(1501,9408965508355497582782),(1506,8781474434586324025489),(1510,468430992672219143),(1514,3837386691975785865248),(1515,1121517267924459668),(1523,33853944789819433645621292),(1524,69825297129531),(1530,9003002018100078477460),(1533,4501496501875354517541),(1536,1139534415213011077),(1537,563000535318634528),(1547,1085494518219399313),(1559,9408947495606255362220),(1569,1824027674583752780),(1570,1783495277937418316),(1572,9408961006405808742613),(1575,563003286044188704),(1576,563003284902903825),(1577,563003286044024861),(1585,9408961008055680303320),(1588,16174760113),(1591,68726255427661),(1594,463906499438460975),(1596,2089231806845254059076751080964100),(1599,9799082121),(1601,35737148063761),(1606,123709890928846),(1615,9445872513900143747292),(1616,85768417222709),(1620,9003096605238333579428),(1622,1148557007496159389),(1629,52232909922324),(1631,9003002018649834406021),(1632,9187469459386929922181),(1633,436878302859436054),(1634,436884899660742676),(1641,140202162692249),(1649,9335178530960543547549),(1651,1787984030600568836),(1652,3556933651),(1655,1148557009711145135),(1659,9408879927867479834831),(1660,1080994217999245484),(1663,5152341178370962201361577613508743),(1664,9076838537839242788999),(1668,508960090515251217),(1669,1139528917520195737),(1674,35738288889881),(1675,572025879736934462),(1681,69823350890544),(1683,5132068672287477158941551637012628),(1686,9445746397715736690841),(1689,571992890495352854),(1690,571992890495377430),(1691,4685864843627626668057),(1692,8191210153272293859463),(1694,72845344589573134576918664),(1698,30240126771225),(1709,7932955736241568268438),(1714,12012920852),(1715,9335178535360133562461),(1725,418865005472260125),(1726,88859885128367218314625030),(1727,127008962560183),(1729,15053052124237509427229),(1737,3689610048812018343940),(1740,563000534513369133),(1742,391858251249369095),(1743,34155475169369098644021280),(1750,62128917061649),(1754,572025879535558743),(1756,1253428),(1759,3468379737510098706453),(1763,508960089911697440),(1764,279803768650400330518922051588),(1779,125357547167876),(1781,454892702778163205),(1782,9408979023553500029150),(1785,47833453633555),(1791,139103322218702),(1793,31133160660864922755940356),(1796,1013428127954239645),(1797,47832447107091),(1801,17114587340),(1802,131956697145449),(1809,53332421533776),(1810,508963937866604583),(1812,6383294105168007757960),(1813,14757823148216879308818),(1814,35737148006417),(1815,100615448576132),(1817,572017629976780822),(1819,38386900045993434027507756),(1820,46733204037657),(1823,53332622811168),(1824,3763342978061292322820),(1826,138548733771830),(1832,30225543846347628920061958),(1833,77380587606848379209236637),(1837,572013781216305199),(1839,954848886466486293),(1842,3689587533012904591366),(1847,68725181423645),(1849,391847256133115929),(1850,130857387729079),(1855,9076870068535266394247),(1864,391843405828792327),(1874,436884902143983641),(1876,126457663250599),(1878,8523849836),(1882,34156176249234388490338350),(1885,2089231806845364757556692634509333),(1888,3959857188),(1889,572024229798355023),(1893,46733808017433),(1894,69826370871355),(1899,1842020078028251140),(1900,8389492795),(1902,62126769553453),(1911,1819524072808636460),(1917,66498188942734347585355909),(1920,240189082819664412155060797484),(1922,468430992672546863),(1923,9335115478367811158180),(1924,508963938873499696),(1925,508942496181723153),(1929,123616465476733266517180420),(1930,572024230469156911),(1934,572025877991931983),(1936,31435797993673398306627605),(1939,8389353557),(1941,68727664844845),(1942,1819524076835577921),(1948,572024230267854903),(1955,4685981960860726730799),(1958,76473450434700800018735264),(1959,67102135280663800793243798),(1966,1139543212782469326),(1970,2361467000100808409132),(1971,5172633493308612027649046307143830),(1977,9408695262138332397718),(1980,139103052759068),(1983,88520954478620),(1988,3837386691973973352455),(1999,2039832),(2000,9482765964655509372982),(2009,508960090381033489),(2010,1819489987813892140),(2020,106113677393948),(2023,12282159236),(2024,35738087776288),(2028,1139541013222342862),(2040,508960090515693600),(2043,9335137994716412084388),(2046,72846340961463739788607638),(2050,46732935602205),(2056,116561924366471),(2057,117661570228367),(2060,983104),(2064,8191178622027588354190),(2071,1130507972356915350),(2072,3579060199205053341716),(2081,292749920375586836),(2088,126451958227045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2716604 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38431584cb0f05 0x1a4466408d8036 0xf8c2fb86fc80d3 0x1eac3e08ed91d82) (w 0x216c2c887cf0512 0x1404640cb836e 0x1d8a068c27703ca 0x55206ec7af1226)) (q (w 0x28f2070c5eb0c76 0x3461fd8a1301a2 0x3b6433f8b190629 0x17dc3928b2d1362) (w 0x47e15d82d90b62 0x543dd846901b9 0x38b40898fd10282 0x1afa06ec10d0366))) (q (q (w 0x156a0aac00f0972 0x13a45d441578592 0x126c08187d48313 0x1a422e86c50136) (w 0x7963158a128383 0x295a10fccd300d1 0x72c43242278182 0x72e46b88d111aa)) (q (w 0x8a610f88a71172 0x338c1f8864d07a5 0x3f419e8567049e 0x95e28e86e10b1e) (w 0x12e2b5804b0ad9 0x13742b484c50025 0x33402584251b3e 0xd1439a825710fa)))) (q (q (q (w 0x21340db86ed0d8a 0x235c03486e11b5a 0x23544328a430027 0x1b3c3ad88a70452) (w 0x23442ab89ab043e 0x79451e404b9172 0x2354009837e819b 0x26ac45389f5036e)) (q (w 0x5c447340138e22 0x14e4531887d07f2 0x15ac32e84d709da 0x121403487110ada) (w 0x1ccc5b541e591ae 0x3ed43e0881503ca 0x1cc43698625149a 0x1b141a283470e5e))) (q (q (w 0x236c089871113ea 0x6dc0098a4311ae 0x3bc45388650396 0x23444d5821f0096) (w 0x49443240139172 0x4c2ab80690097 0x21340e1887c81df 0x3d9c20c8ea9046a)) (q (w 0xdcc098847f15b2 0x1b8422e86c51b5a 0x2412089c15d00d2 0x18940d1895d02d6) (w 0x2b647b383a50836 0x22241b9813108fe 0x574089890b02f6 0x117436286cf0dc2))))) (q (q (q (q (w 0x6dc4d5801300d2 0x4c367810f01de 0x4e45c88d10aae 0x24744238ac9125d) (w 0xb9c0bc40ef8d8a 0x146c039805d00c2 0x219202ec2b51a7a 0x13b408c4113843e)) (q (w 0x1cc248411998a6 0x26604c83d3001e 0x9d406280bf11a9 0x6dc46d88a7147a) (w 0x1cd434c8a4682d7 0x190421d80850506 0x2b141e9834503fe 0x4dc15a805d1292))) (q (q (w 0x93c05f81a51086 0x220c06080c501a6 0x22b447f8d45147a 0x1a4077816b11f6) (w 0x44c09a80130d8a 0x5ae0778068817f 0x236a0bcc39f0099 0x8b20b5c01302d6)) (q (w 0x2620d1c1f50be2 0x16c46941cb8386 0xf4c4c2805b9282 0x93c32984850e22) (w 0x5e402d41e580d2 0x238c0f283b7001e 0x1b14242871110fa 0x229c329806908ba)))) (q (q (q (w 0x5ac46a81b70232 0x234405f81130026 0x2fe39e8b8a80b7 0x22d46a28e091119) (w 0x135c3ae887882d7 0x2294184822f0a7a 0x1a34369841082f3 0x5e44a483451776)) (q (w 0x37b40b5860b0206 0x1b140c6840f0832 0x4c251845d12f2 0x1a44ac80690226) (w 0x744269416b8026 0x4a4007839f10aa 0x236c43e85db035a 0xe3420188d51172))) (q (q (w 0x235c35d84a31606 0x10646f6816b1366 0x6341e6841b081e 0x182c251897905ee) (w 0x1a422e86c50026 0x106c4b983c08027 0x240c51888d282d7 0x2b14007826701f6)) (q (w 0x1284081812f1292 0xd9c0e2857f02d6 0x236c491887d1382 0x1b1438888d1114e) (w 0x44c1bc806908ba 0x2fe46b8013017e 0x1aa425080b905a5 0x282c2c5835d0832)))))) (q (q (q (q (q (w 0x20dc359873d1746 0x2e622e86c50dc2 0x1d8c5dc8d990f75 0x28f448180c509ae) (w 0x99c1028a3111a6 0x4407d8949158a 0xedc20f800f0206 0x21f40e2857f06ce)) (q (w 0x229c46d89230576 0x2e446b88d111aa 0x11743628711017e 0x44c009837900d2) (w 0x26c0e0835e8023 0x1c4400884a30e8e 0x4a008c01300d2 0x4c196801105fa))) (q (q (w 0x223466180d48023 0x33dc5658cbe8027 0x1acc22e84a70246 0x11743628d008137) (w 0x288c4c640b980d2 0x22946d687231092 0x89a05fc0690dc2 0x9d4396884d0e46)) (q (w 0x229c45c81b71b5a 0x2b2c00888d70dc2 0x5ec45240d580d2 0x44e55381fd10f2) (w 0x252445980b9017d 0x99425083450206 0x147406a8647076a 0x219422e86c50226)))) (q (q (q (w 0x234400880690136 0x2e60d881188137 0x2d4c11f8005011a 0x218c5098a3d06ea) (w 0x11ac439886b10c2 0x1b3c3ad85b300d2 0x16c43698b2c800b 0x34c3e7808d939e)) (q (w 0x290c51e81b7068a 0x235c46d88b91426 0x1b140088005114e 0x252205fc09b043e) (w 0x23206ac37f026e 0x2d4c11f80d5068a 0x284c51e80d306ea 0x23f445f88ad11fe))) (q (q (w 0x1b1410f8005017e 0x1b3c04d875b0022 0x23639e8676800b 0x16b204dc30b0009) (w 0x179c0b88963070e 0xd140ff85d6817f 0x12840818949158a 0x11743628647076a)) (q (w 0xe6c2f640d580d2 0x44e2bf800f01f6 0x44034808d11b5 0x4666808112811b) (w 0x44c0c08723064d 0x3c1e980fb00ee 0x7142bf89c1049e 0x234491887d1a02))))) (q (q (q (q (w 0x354034845d0d8a 0x1445388650022 0x1dc0c0408d8136 0xf4c007832701f6) (w 0x3404127857f0e46 0x270422e86c51f92 0x3540348d451106 0x4641e940778022)) (q (w 0x220c4e080770dce 0x22b443580d51a8a 0x1174362809b011a 0x160348011000a) (w 0x1b9c26a80bb1295 0x1adc22e86c5017e 0x11203bc58900d2 0x21b2022c6c50d66))) (q (q (w 0x21c464680770a46 0x128c264804510e6 0x1a4002801108ba 0x187a03bc21f114e) (w 0x1a44468993049e 0xf9c4008448811b 0x1324288847b0af2 0x1a422e80050946)) (q (w 0x2554442409b8022 0x1a444489930a46 0x2ec0e3809a8177 0x35140468a3d0182) (w 0x128c264804500ee 0x1a4002801108ba 0x2c0074045914e 0x3854286895507a6)))) (q (q (q (w 0x128c17b84c9008a 0x4422e8485000a 0xeec4d1400580d2 0x1b1409584a11ee6) (w 0x12c002400b8426 0xd14521404580d2 0x1a4008845d0016 0x2fd41cd81868097)) (q (w 0x114025807781f6 0x1a456586b3000a 0x84c362823510fa 0x22e40088005008a) (w 0x3c30e81588097 0xdc41b583bb07ba 0x1b14095800b0942 0x1dc56586e108ba))) (q (q (w 0x12c45f82351106 0x84c36286b31596 0x1a400280450022 0x2e00286cf021e) (w 0x11fa022c4fd0ad9 0x4422e800b076a 0x1417e800500d2 0x16034800512b2)) (q (w 0x56c16581ed0479 0x61404e400b81da 0x1bec468404b922a 0x93426a804b11ae) (w 0x8c67c83d3088a 0x255407f839b004a 0x226419d800b001e 0x1b1436783751a02))))))) (q (q (q (q (q (q (w 0x1435d801108ba 0x22e40348acb0dc2 0x3c1cd83d28017 0x238c12789c111ce) (w 0x236c05c887c8097 0x1b14680804b11a2 0x1a4002801108ba 0x38a2005c00b1172)) (q (w 0x3c225806100de 0x65c4b881290842 0x128432383b70316 0x191c13286c5076a) (w 0x1a4008845d0016 0x2c002832c8017 0xbdc26487fc8017 0x2c35d845d0946))) (q (q (w 0x160348011000a 0x4a005c05b1171 0x1a4388804702be 0x27cc43e40118e8a) (w 0x20b439786d30022 0x1a40778cd306ce 0x89400286c50e8a 0x2b12008c0050016)) (q (w 0x334c188401396d2 0x14367801104b2 0xcb4005401180d2 0x5fc1e9400b8022) (w 0x7e435289cf060a 0x93c42f800f144a 0x1b1422e8d0111c6 0x340405c89b310fa)))) (q (q (q (w 0x2ba411e81ed08ba 0x964115863b0d8a 0x1a400280ef0bd6 0x2c12c88db1172) (w 0x1a400280ef0022 0xc9c54c400b91a2 0x111c432892310fa 0x16a451486410d1e)) (q (w 0x18440f884670ce6 0x236c2ec89410d6e 0xacc03488d101de 0x1b1461782370e8a) (w 0x279c0954011800a 0x82c49c84f1205e 0x11e2f8823b0c86 0x189439085830b85))) (q (q (w 0x291c11e8735059a 0x1b141b585b9008e 0x1a435b800508ba 0x241c35b85f116ea) (w 0x243c3c385830b0a 0xe941b9800501de 0x1a422e813108fe 0x164c3c388d4808f)) (q (w 0x1b6476c801b018e 0x1f3c5d38ec107c6 0x1c441c1837f04c2 0x12e0d2837305ca) (w 0x248c45c882d10f9 0x14329804b12fe 0x106c0d083a5024a 0xdcc034845d08fe))))) (q (q (q (q (w 0x2c46880470262 0x11e005800501c2 0x44432825f1171 0x1c4446d88d120a2) (w 0x49400280ef0ca6 0x11c00582e500d2 0xd1452188d08023 0x173c45c886509e2)) (q (w 0x4431d82590426 0x1436280470bb2 0x574034800b024a 0x62c394400b8016) (w 0x1d0c30587d3105e 0x1a436280050016 0x2e0b88962800b 0xf2002c5570009))) (q (q (w 0x8f4232811b01ca 0xb440438071001e 0xcdc03d80a10146 0x286c46d40118562) (w 0x26443c7403d89ca 0x235c00288dd008f 0x12c01e85688097 0xf646b8dc707a6)) (q (w 0x23746e380470ad5 0xd6c09c404b800a 0x264445c812103e6 0x19400288dd0a4a) (w 0x94400888b880b7 0x15a426b84e511b6 0x1d2c03281d500b6 0xfe43f2804b0846)))) (q (q (q (w 0x235c6e3803d07a2 0x4600288dd170e 0xac4051806702d1 0x108c45c80650392) (w 0x6bc2b68991109a 0x21f43a88785155a 0x235c4328dc70022 0x4600288cd11ba)) (q (w 0x311445c8b690ef9 0x235c00288dd1322 0x294c6e4856a807b 0x50c00c8031007a) (w 0x35c4988dc7170e 0x1446688dd11ae 0x11a008c011007b 0x235c00288dd07aa))) (q (q (w 0xac412888b88097 0x1cc0ea87e50146 0x108c3a5842500ca 0x21945c3804b0ad6) (w 0x233446e88d7007a 0x12e00883d5000a 0x21f443280471559 0x233446e88d7007a)) (q (w 0x1400883d50096 0x34f40ca80a08023 0x1d4453403d8386 0xc2c45c82ff008f) (w 0xf2025c00511ba 0x12c432403d856a 0x38fc14683828097 0x22e202dcbe90ad6)))))) (q (q (q (q (q (w 0x41445382fd0e1e 0x15b42ba84e30eda 0xf5a032c8dd0a5e 0x237429780650abe) (w 0x2132032c93101ae 0x16c2138a1b007a 0x23742b584230ca6 0x109c3f4403d800a)) (q (w 0xbf4453816d0e5a 0x15ac46d803d1172 0xc40328c4f1c7e 0x24c40a180510032) (w 0x23745c3804b01ae 0x460088005119a 0x460088ca11199 0x1c7a00cc1511515))) (q (q (w 0x67201ec35304de 0xd3432440198032 0x237424282ff114e 0x21943c78865000a) (w 0x6dc04088b88097 0x4646680110096 0x2372025ca810e31 0x2b416d405b800a)) (q (w 0x1554810406596fa 0x4c421d80850d32 0x27d41aa40678386 0x1be26b88d911ba) (w 0x942039c52f1fe1 0x138c26c80730fca 0x3e7c46c4073836e 0x1be46b806f00e6)))) (q (q (q (w 0x1ce423807f0f61 0x11041e98645137d 0x157450d80751086 0x1d24729896b095a) (w 0x1cc45388dd0d56 0x1d247298301053a 0x1bc46c85f30d56 0xfb41e9406f89ae)) (q (w 0x19ec339869d0c8a 0xad403381ca80e7 0x27143684067939a 0x1e4424287490be6) (w 0x1de46c86c100de 0x2372037c06f1199 0x237203fc3f10f62 0x22444d2807f099a))) (q (q (w 0x23544ce88d280ff 0x12940218399025e 0x26d420b89bc8103 0xc0446a88a70c4e) (w 0x117436080430102 0x121c46b807f094a 0x1bc44889a5094a 0x1be26b88d900ee)) (q (w 0x1ec41aa854d1eb9 0x1bc3a84077908e 0x27640808a2e80ff 0x12945eb8cc1061e) (w 0x10c360807f08ba 0x1be26b806f11b2 0x23345eb830116ad 0x236c27288d909ae))))) (q (q (q (q (w 0x5ac24c406f80de 0x12d4468407f8496 0x3c013825a8103 0x5f4248815118fe) (w 0xcfc11b81c314ae 0x88a013c071054e 0x5cc3e9406f80de 0x1c65a482fb0e9a)) (q (w 0xf4a037c06f11b1 0x15140e389ed1e9a 0x27b41e940858e9a 0x21e0e385470e86) (w 0x14140c185a707a5 0x12ac2a2808d8e9a 0x22fc27288c88137 0x1be03789f0813b))) (q (q (w 0x1ce64f860d00e5 0xb5c0e2835b053d 0x28e14586608143 0x2b643b8903001d) (w 0x21dc0078efb17e9 0x1be03788d88177 0x5444188a510339 0x16244a180ac817f)) (q (w 0x4a405f40c78bce 0x255400740bf838a 0x35622e86c91a02 0x2c2c036806103b1) (w 0x150423c4061838a 0x389442c40e18a76 0x26ea072c35304d2 0x264077c29b1446)))) (q (q (q (w 0x286c01386df0aaa 0x9e0e1851d0d66 0x19e3598a1b00cd 0x1b7a04cc3b51fb1) (w 0x38404640ff8a8a 0xc7a046c4a30a1e 0x1c628b80710e9a 0xaec06480d90229)) (q (w 0x37fc0e68b2a81b3 0x8f204dc74d0136 0x4060418a2302a6 0x288c15381ef04b5) (w 0x40603680830202 0xaec5c18e3918f1 0x43e1808046820b 0x23541808177114d))) (q (q (w 0x22e443281b70086 0x44e46c88d7061a 0x44e089822311b1 0x44e089830f11b1) (w 0x1b8c594839305d1 0x7a46314115839a 0x23744fe88da8233 0x48e2528a170237)) (q (w 0x23440db810f11b9 0x27f449e410f863a 0x2772092c4a5142e 0x1cc421867b0876) (w 0x18345118075053a 0x21cc50d87490eca 0x1ab42f78a691422 0x1ce433831d10d6)))))))) (q (q (q (q (q (q (q (w 0x494039830110c1 0xcd2039c10f10ea 0x233406b85690a5e 0x1cc09181b711a6) (w 0x514466407391ba 0x46c0398080821f 0x44c46c806f10ca 0x17cc624406fa032)) (q (w 0x174400483c080e7 0x4f429083a10206 0xaa40f889e90b56 0x274c3068847014a) (w 0x183412486431446 0x1b0402180770eca 0x1cc0db855d0e7e 0x26039810f0be6))) (q (q (w 0xb4c00681290b75 0x19ec1f48521128a 0x256c11c82a90c2a 0x1dc1808847014a) (w 0x157439f86c10d56 0x43c021858b0be6 0x406403780730012 0x462004c8d90226)) (q (w 0x234439f80430952 0x44c03780090be6 0x2364187886511b2 0x24844a78f648013) (w 0x1a34241400d8a62 0x1ce4958c7880df 0x21a03bc1b51025 0xd0a040c511049e)))) (q (q (q (w 0x227c28486eb04aa 0x27b404f408788be 0x27e3a186c706e6 0x1b544fe85370de5) (w 0x4661098ffc821f 0x255401285ed1a4d 0x147452b40258302 0x48e39c8b648237)) (q (w 0x16aa00cc019028d 0x7c4308821d2022 0x592092c5f1113a 0x152c04f412993d2) (w 0x2600488ce813f 0x2332095c7f90ad1 0x2ee209cc8cf0436 0x20e4701414589b6))) (q (q (w 0xaec0868a4b0c12 0x40620a8c52d06de 0x48a0a9c0091a6e 0x247473983451c26) (w 0x44c46e86bd11b6 0x22091c00911b2 0x27747294159a062 0x1af435581a719de)) (q (w 0x238447681591cbe 0x4064089812311d6 0x2d3a091c8d902a6 0x2924292852b037a) (w 0x5661e983d51c06 0xd141a58741049e 0x6dc1bf8fd10322 0x31446888d510fa))))) (q (q (q (q (w 0x1af451e80d3019e 0x2364021811311ba 0x5620add0190012 0xd141a587410a2a) (w 0x3f440c880d3018a 0x6dc66286bd06fe 0x56c47288e111da 0x43480c81130246)) (q (w 0x2364021800902a6 0x34dc46e4043914e 0x2435784af18c6 0x406446c81130be6) (w 0xc044538043119a 0x23641808a8711b2 0x11e02390188087 0x11c0db8d371159))) (q (q (w 0x44c02187532032 0x1cfc46e88d90012 0xc0408988d90086 0x2646c8f9f11b2) (w 0x2b2021c1fb1479 0x534418800b0c96 0x16242f382ad0a3a 0x4a005c6c90a12)) (q (w 0x379a009c7bb062a 0x9bc0724025804a 0x2e8408e40478576 0x6dc1a68a2d143a) (w 0x3964a682da815b 0x25240a58b690f29 0x39c1a883190a52 0x33c509801b0dba)))) (q (q (q (w 0x44e15d82db018a 0x31463c824706d1 0xaec50982db0036 0x388c22d41238012) (w 0x7ac3d185870d12 0x18b429787188297 0x9e4e68026829b 0x22020a9c3a9121d)) (q (w 0x22f20acc88d0056 0x26620adc8f5195a 0x2ee46cc87bb1762 0x26444a415f8576) (w 0x1ac42c485e71afe 0x59657d88768133 0x5a671c8d9305bd 0x5ae2e188450b89))) (q (q (w 0x9141be82890cae 0x6ec7b2416d8d0a 0x5ce1f18d1712d2 0x24fc006810b0ecd) (w 0x230a006c6d5149a 0x23020bbc8870162 0x5dc3e188850162 0x78459686f30bea)) (q (w 0x5de16d82df0d02 0x152c1b98d391319 0x13020bcc1db0a22 0x128c22e8c011336) (w 0x1b60368e2e82f7 0x10fc0f987f31e9e 0x152c0e3849518fe 0x141c15182ae82fb)))))) (q (q (q (q (q (w 0x73c15b808906b6 0x81a044c74f0d66 0x14744db87b9066e 0x178a0c2c4eb0e9e) (w 0x2241948385041e 0x17ac159874f0882 0x21650d80848113 0x61e488800511e5)) (q (w 0x62e4558005116d 0xf741e9817f205d 0x8dc0988a1b067e 0x2e0c5008e5082ff) (w 0x23d20c8c2bb069a 0x52a0cac91b000a 0x27f406980c50aca 0xaec36a8a3d1426))) (q (q (w 0x3f243e9414b81b6 0x65e2ae88b90eaa 0x67676c85371771 0x3f3a0d3c2431159) (w 0x3cac7fe88f912aa 0x3bbc2f58213047e 0x90c33688fb11c2 0x1bcc4fe83e105f2)) (q (w 0x69e69b81a70daa 0x6b647780051201 0x20f20d7c1dd0665 0xaec75d41b198fe) (w 0x4cc1a78ea4836b 0xd340728d328267 0x118445a40e58576 0x6f64b289888377)))) (q (q (q (w 0x141c0ff844d07a5 0xd4c44d82eb0a32 0x3a0e0c6b304ba 0xf7407d869d1286) (w 0x3ee11b89cd02fe 0x348a0bfc34d13ed 0x5fc04841c38ee6 0x58c51e8a131402)) (q (w 0x28f20bfc34d1a6a 0x1e9c3be8a130dfa 0x4dc02041c98f76 0x44c3be41cb8276) (w 0x5c4b741cf8392 0xb6c0f582bf0002 0x38aa00bc0cf05be 0x2054344853508a6))) (q (q (w 0x1eb43d982f50ffe 0x2e0c5108a010412 0x39c1a885fb080e 0x7243be86dd057a) (w 0x10ac5bf40e7839e 0x11c36d852f0cbe 0x18bc14c803d1742 0x72673a88d2807b)) (q (w 0x1df20e7c8a711aa 0x15ba01ec0e7007a 0x11c32f8f0907b6 0x1822023c62f1742) (w 0x11c3be41d5822e 0x215c1f786db0e3e 0x39c317803d008f 0x39e0e98a20807b))))) (q (q (q (q (w 0x74e75a8b6b0cc5 0x7667118bfb0cc5 0x15942ce8683098d 0xf1c1ca81d90caa) (w 0x1c4c684829303a6 0x1f043ed862d0e2e 0x2dba0e9c7b70f8a 0x1dc24582ab1886)) (q (w 0x2b14019814103a6 0x1e5c5b48a130292 0x1f043df87bb0026 0x34c06280e706a2) (w 0xaec6a28a3d01ae 0x1efc6218d8283a7 0x6ac0b383e30f82 0x74c3be4167819e))) (q (q (w 0x16541f241d3807a 0x10bc3318689011e 0x1efc4d78eb50fce 0x195432b8096811f) (w 0x1ac1ca86830b3a 0x1c4c04783c7098e 0x1f043ed862d0e2e 0xbca047c7bf0f02)) (q (w 0x197a0ecc9af1d6a 0x1a22049c65d0126 0x76436d87190152 0x103418b86888153) (w 0x2a41e484290fce 0xfc04985f90b26 0xcc0a081bf011e 0x13e40a48ac50072)))) (q (q (q (w 0x1e5c3cf8b691426 0x1efc3dd8013101a 0x31407383510f82 0x351451e80d701a6) (w 0xc40a1408f8576 0x2a65fd82dc8127 0xb62049c0930279 0x1a14790414997f6)) (q (w 0xf4047877c83b3 0x10c4051408f83a6 0x74e5408f148147 0x1a1438c85630419) (w 0x15a0edcdeb0d02 0x158c3ba81430126 0x19840ed804b188a 0x28c24581d304c2))) (q (q (w 0xdc13840a38c5e 0xbc13840378076 0x196c01b81410066 0x98c020402f808a) (w 0x4dc2b18e250cc2 0x1f7c1d7802f0276 0x1fa42ce88290dfe 0x172433e87e50796)) (q (w 0xc0c78a89d70e3e 0x33c06b862f0916 0x1c540e5812a805f 0x1fac0ec83af0292) (w 0x1fa42e486ff0fbe 0x31406780d70796 0x197c330842516da 0xbc133826d04c2))))))) (q (q (q (q (q (q (w 0x11c317848b0146 0xbe01e808f0c5e 0x1a4002815b02b1 0xbf40c58d4511ba) (w 0xbe45c802f0012 0xa4452984310965 0x50c049870a806f 0x18940e7403b827a)) (q (w 0x229c013884c807b 0x9e43e88db119a 0x1972020c6db16d5 0x1f04244899116de) (w 0x283c32e40459d9a 0xf601e80450856 0x21e4424811b1151 0x116109820f116a))) (q (q (w 0x147408d80ef1789 0x23d444088510d66 0x11401388df1156 0x15aa022c62511aa) (w 0x1f044c887190082 0xf40228ecd0916 0xdc01d80c101ae 0x1d6412887770ed6)) (q (w 0x1b3c2ae81b710de 0x1ef438883790ca6 0x474516403d8012 0x7244534041869a) (w 0x10bc26387e4808b 0x2a4327866309f2 0x2ac38b87130d12 0xa4478582bf015e)))) (q (q (q (w 0x1ddc3de803b022e 0x24c09e862d0ed6 0x11e31288d5008a 0x2334453817b11a1) (w 0xcc4467808f90fa 0xdec5cf82de8147 0x10cc1df86db0e3a 0x3b2c327827f0fca)) (q (w 0x11c0d980450146 0x1ef446a86250c5a 0x1dac6748116808b 0xf141fe83b8808f) (w 0x2a60518cbb0a6a 0x9fc65d84fb0421 0x12c05480a30c9e 0x203440c8041008a))) (q (q (w 0xf8c3e087bf0ff6 0x1063de803d11aa 0x2352022c34d01cd 0x35c3de803d0146) (w 0x10406980c5008a 0x1061f18078807b 0x36b428e86ef10a1 0x1a40028881008b)) (q (w 0x6dc02080c111ba 0x23ba020c0091a8a 0x237403480050ca2 0x10600481870082) (w 0x1ddc5d3883f0075 0xee0db87bf0ed6 0x12e484800511e1 0x75201dc3e30075))))) (q (q (q (q (w 0x8d405140798006 0x240c582130d96 0x11ac01088dc8153 0xde401d80a90043) (w 0xf40ca8041030e 0x114477403b8012 0x144408199008b 0xec06088dd00d2)) (q (w 0x62c10986cb046a 0xf40c381950082 0x3a94386403b8012 0xd3c3308f091e2a) (w 0xa247a3862f08c6 0x106144885a807b 0x10cc1e4881b029d 0x2da43b680070fea))) (q (q (w 0xf6c15d8deb0b26 0x179c2c48f06800f 0x201c22984fa8153 0x1c5b4847308ea) (w 0x2a40258deb0b36 0x19840f085f507b6 0x2e0c4cf8f0b0cbe 0xd2c13789491402)) (q (w 0xa2411982bb1a8a 0x1e00481950082 0x1041bc80210145 0x62c10986cb046a) (w 0x2202003c009000e 0x1a40028651008a 0x1c06080cf11ba 0xec01e8187032a)))) (q (q (q (w 0x21f2003c009005e 0x284c0f088b9030a 0x235451e80cf0182 0x22f2017c00711ae) (w 0xbc40e403b8e12 0xea017c8db119a 0x24496846b0022 0xe8c468402f805e)) (q (w 0xbc40e88db1172 0x233a017c00711ae 0x185407d403b80b6 0x21f422681310232) (w 0x236c00888a714da 0x233c01ec5eb0012 0x1ef443788d711aa 0x21f47bc80848083))) (q (q (w 0x235c3de88db11a2 0xbc0038041119e 0x233c02d8008800f 0x8044994007800e) (w 0x59c4cf82750092 0x33fa017c0cf0356 0x20c405d80d50776 0x21f419b851d038a)) (q (w 0xbf42c488a7005e 0x22e4008893b0d66 0x194c36480050bb2 0xbe46d80090bc2) (w 0x14c06783e30025 0x213443e85ff00aa 0xaec0e0808912c2 0x22e446d8011103a)))))) (q (q (q (q (q (w 0xbc46b80090bb2 0x31a017c8d5000e 0x1d449d88a7139a 0x44c05640418012) (w 0x147402088d6808b 0x236c008887d007a 0x1ef402281b70012 0xbe46a8007005e)) (q (w 0x35c04c8d651289 0x1ac40c888a7011e 0x1b242f0893b0b12 0x234407a88b90f7a) (w 0x21446b403d8012 0x1ef47bc887d007a 0x236c46880f51172 0x237400388d5005e))) (q (q (w 0x1e4678009000a 0x1214017c2d502a5 0x92003c009000e 0xcdc0e281810016) (w 0x147445c84810142 0x21f40e1845d0d66 0x30406b80cf119a 0x2400288dd147a)) (q (w 0x1464513800e8017 0xf4c34982cf0022 0x286c2aa8d5b11a2 0x1b7c09880a701fe) (w 0x38b443e884d132e 0x2411f881d0f7a 0x23540058a6d114e 0x2401788db000e)))) (q (q (q (w 0x189c2fd8122800f 0x7f2005c2bb0a7e 0x3c400588d712c2 0x1df400485b31172) (w 0x22e4008800511ba 0x2e0038009119e 0x24005821b0501 0x960db80b28017)) (q (w 0x9a017c009000a 0x177c3ac80370f7a 0xde42ae86cf0ca6 0x2c0178005036e) (w 0x9e2358009000e 0x4f404980470f7d 0xde0db83e3109e 0x240c44983b7001d))) (q (q (w 0x1c0a01ec45d02e2 0xf446983890ed2 0x19c50d8bf5109a 0x21f4366851d024e) (w 0x117435988a711ae 0x34c06080090f7a 0x6dc0998037018a 0x19201bc02f090a)) (q (w 0x21f4033884d00aa 0xc424288a711ae 0x2fd2018c13d0286 0x273401880c1007a) (w 0x2504366851d1436 0x1ef401b88a710fa 0xbc0db80090b66 0x1c00580270d66))))) (q (q (q (q (w 0x1446e80090022 0x2854004400b8012 0x6d2005c00b0272 0xdfc5098241068e) (w 0x31d40db8a3d0706 0x3d446840278576 0x19f43e6402f9172 0xd3479c89fb0e3e)) (q (w 0xde072802e8063 0x5ac6be86310761 0x408b86090d0a 0x1efc3f0876b0006) (w 0x61f187b70f5a 0xd45e6866f0b8d 0x1a1415f87690007 0xf8c3df800105b6))) (q (q (w 0x2df454d813e8003 0x1a1415f81e30006 0x213c0d982db05be 0x121401b80018002) (w 0x2d244664003805e 0x2c00180c111a2 0x1f7c4084003800e 0x170c20086010a6a)) (q (w 0x1c6c38f867d0db6 0x24a201bc633069e 0x205423984530a6a 0xc43df801f0c62) (w 0xd340e18a77020a 0x7e71c80d7006e 0xdc00180d70002 0x1c005802f090a)))) (q (q (q (w 0xf614088ce8007 0xdc00040418012 0x10402780d7003e 0xbc00480030986) (w 0x235a000c0070016 0x234443e88d300e2 0x1774005802f0f7a 0x1c00480010bbe)) (q (w 0x233c01581388003 0xf2000c0090002 0x22001c00900b6 0xbc1bc80030042) (w 0x646d800b0002 0xe45c82fd1509 0x3a003cbaf0295 0xf4c030854f017e))) (q (q (w 0x235c02e8c171382 0x21340198141000e 0xb40848077158a 0x4443e8013038a) (w 0x248c46788d51172 0x1b5414c811301b6 0x35c06080010012 0x1e40e800301a6)) (q (w 0x3b02005c3e30fa1 0x3d943f48baf19ce 0x1bc4526814d001a 0x248400580d30daa) (w 0x2b32006c59f0a5a 0x7e29683c31b7e 0x7c50381450129 0x2484378800b001a))))))))) (q (q (q (q (q (q (q (q (w 0x10c296859f1b6a 0x90c00086d5000e 0x1444040078002 0x2804009400d911e) (w 0x1c01d40139762 0x15840af401f8012 0x39047488add0282 0x34c0628ac504ce)) (q (w 0xaec51e8e73021a 0x4003801f103a 0xb603488ec8043 0xd1c06280cb0fe1) (w 0x1f3c5218a3d04ea 0xf9c709402f836e 0x273c31d85eb0cea 0x1f0c23d806f14c6))) (q (q (w 0x1bb446a84b711ba 0x30426b81e10bea 0xf8c5dc8ec11db2 0x984142802f174e) (w 0x290c42d87cf068a 0xb40108379036e 0x1c00f848510a6 0x24000855d0d9e)) (q (w 0x22840da8a3c800f 0xec08980db0576 0x4003881d0012 0x7c121803a803f) (w 0x27f200fc0090002 0x2c37f83cb09b6 0x90c49086f102a2 0x260c761859f0a5a)))) (q (q (q (w 0x25ec49a40218daa 0x57c295856109d2 0xaec30488390462 0x4345628203040a) (w 0x1c00f881d0042 0x13a41bb402f8002 0x14ac129856a806f 0x1a0c7c48140807b)) (q (w 0x380c37f8f131dae 0x34c27484db006e 0x1bd201ec03d018a 0x177412f40419406) (w 0x9c0db80cb007a 0x2e9c1f18bb90012 0x216c3e7802704c2 0x8401781b71486))) (q (q (w 0x1e0008007003e 0x20ac3c687ab002d 0x234a00bc607104a 0x7e46788cd0326) (w 0x233c010c1971199 0x23445d7801e804f 0x7e004803b11aa 0x9e46b802711a1)) (q (w 0x33c0038001003e 0x7aa00fc00301ae 0xb743d2879300f2 0xec434287dd0fc6) (w 0x2c1e180351e0a 0x345c0de8a3d02e6 0x242ef8ead0bee 0x16d2005c0090076))))) (q (q (q (q (w 0x138427a80170bba 0x6f451e89fd1d5a 0x234200bc00907c6 0x1d541c540218042) (w 0x24b4010402f8566 0x2c46b88cf002e 0x2e004803b103a 0x207415d8e5b13d5)) (q (w 0x34c36a8627149a 0x4003800b018a 0x33c01d8027003e 0x2400f800b01ae) (w 0x37a005c0070002 0x207473983230e2e 0x4005800301a6 0x17f433387a8802f))) (q (q (w 0x293450986f303d6 0x57c6ce84bd0cfe 0x2b141338e411462 0x207415d8e73021a) (w 0x33c06980d7002e 0x1c0058003018a 0x6bc01740178002 0x22e443e85eb0eaa)) (q (w 0x5040d288d111aa 0xd1456283150066 0x43406d835106a6 0xc06786ed1ce6) (w 0xa5404b81be803f 0x1dfc3e387a100d6 0xff427b8809101a 0x4c379819d07c2)))) (q (q (q (w 0x12f433f849301d6 0x57c6ce803f0282 0x99c72080330072 0x39cc086801f158a) (w 0x5c46b881d0576 0x35c06980cf018a 0x2c00380010006 0xd4430480728007)) (q (w 0x4342df8e5b01b6 0x207436a82bb1ce6 0x13dc1e2819c8027 0x1bfc3e5880d06ae) (w 0x2f451e80d70f36 0x2b14102820302be 0x4342df8d450c12 0x4c40e82bb1ce6))) (q (q (w 0x1c000800b0006 0x123408583b28007 0xf242988457127e 0x35c4f281688017) (w 0x1f84405800b09ee 0x3cb452680b10bfa 0x1e644fe8baf1d5a 0x5d40b240138daa)) (q (w 0x5e463f843f02fa 0x93c0e389cd0a22 0x237443e88a7109a 0x19641bc86ed11aa) (w 0x5e004804f005a 0x5c0b080cf02ed 0x241bc804f005a 0xa92009c01311a2)))))) (q (q (q (q (q (w 0xb6a00bc0090bbe 0x26241f181bd02da 0x19e200fc0090bbe 0x10fc0f9898b00da) (w 0x93c4e6851118fe 0x21f4453884d0a96 0x33c06086ed11ba 0x5c016801f11a2)) (q (w 0x19641bc80130ee2 0x19fc6ce40138012 0xaec08f8e41149a 0x18a41ec40178696) (w 0x6d43808b91017a 0x31400b85df0b7e 0xd2c56286091116 0x4344968a3d068e))) (q (q (w 0xaec5098d451ce6 0x38ba009c0090026 0x6c408c88d303ee 0x3bbc426823f0b32) (w 0xbe433689cd0f92 0x21f445388cd0bd6 0x34dc00988d511ae 0x13c4fe8ead07c2)) (q (w 0x2c27b40178012 0x6f43e087e3101a 0x1e64027801707c6 0x244fe8ead07c2) (w 0x5e06b81a68017 0x38dc3438f1d1581 0xd2400b81bd05b6 0x1e6436a88fd05f2)))) (q (q (q (w 0x5e4fe8ead07c2 0x4c00b87bd0015 0x23744b688d68017 0x2c468801791aa) (w 0x400380030026 0x4dc3e78eee8017 0x19b4298893f1242 0xf8416380cf021e)) (q (w 0x2402789fd1d5a 0x14c41ac881e803f 0xb7c5f381e7135e 0xb1c51983e3037a) (w 0x864fe8ead07c2 0x4c010801f11a1 0x862a58080803f 0x33c46e88d710fa))) (q (q (w 0x9e004804f005a 0x235c43e809f114d 0x9c51e87bd11ba 0x4c005801f11a2) (w 0x2e0008003000e 0x71c043877b0b19 0x128c40b86c9031a 0x235443e88cd0a8a)) (q (w 0x437680c1119e 0x35c005800306f2 0x10dc13e4013819e 0x11742bd847d0eae) (w 0x128c70481c70a22 0x233c43e88cd0a8a 0x1bb400486cf0e22 0x30400183790002))))) (q (q (q (q (w 0x35c00985b3019e 0x2c004803b0016 0x5a2009c00711a2 0x277c16f859b0f32) (w 0x7e4f281bd1312 0x233c46689591509 0xc009800b003e 0xec00388d10002)) (q (w 0x643280090016 0x17dc2b880c11311 0x1e17f80008007 0x452005c93b0011) (w 0x5bc00040138306 0x4d406c82da803f 0xd3450082bb0002 0xbe1858000804f))) (q (q (w 0x7c031802710f9 0xce467800111aa 0x1e3a01acbaf1181 0x2401d80010066) (w 0xbfc455403391a2 0x236a01cc0010aee 0x24015803d8aee 0x1d541ff403f8066)) (q (w 0x425888b903be 0x235c00f88d1007e 0xcc468804f119a 0xbfc51c403f8012) (w 0x391432980011d5a 0x2400080330056 0x108c2928d2c8087 0x3dc5168e2508c6)))) (q (q (q (w 0xd342bb8ad1120e 0x1b3c1bc87570086 0x2401586530e22 0x401988d10962) (w 0xc2c01a88c88087 0x401980090056 0x13c466803f0086 0xd6004803311a2)) (q (w 0xa01fc8d1002e 0x12140dd88af1082 0x234a001c6530012 0x13c01684b10a46) (w 0x401988d10012 0x11611086d68087 0xc005804311b5 0xac258803f000e))) (q (q (w 0x23440278035005a 0xe00480330002 0xac17f803d114d 0x22e400080330012) (w 0x682003c0010616 0x174c2bd90130e4e 0x22c10a8e7f191a 0x73425880f313f2)) (q (w 0x112005c54b0d86 0x2374005814700be 0x12144ab81cd0962 0x1c4aa85890bce) (w 0xcc00088d10006 0xcc468804f119a 0x342001c8d50012 0x1e0018001026a))))))) (q (q (q (q (q (q (w 0x11ac2d9802b11b6 0x2401d801f0012 0xb6404882da8017 0x280401ac001026a) (w 0xc4a48a05007b 0xd3415d846b0b66 0x148a005c00b003e 0x44401a403f8bc2)) (q (w 0x4d41b240438576 0xb6c16c801b0002 0x2c45c40458576 0x22e2005c0010616) (w 0x2403488dd0c2e 0x23dc01c88bc808f 0x16cc0018069008e 0x2c09c80090016))) (q (q (w 0x2c2d980030022 0xe6000830b0012 0x11e004806911b9 0xbfc024ca691151) (w 0xc00580390002 0x4e400580470b66 0xc00580110016 0x230a005c0090b66)) (q (w 0x9ea003c00b000e 0x149c3e087e5006e 0x1141a38fb50a56 0x31d413b8405019a) (w 0xfec15d8001026a 0x236c23580071172 0x1e22003c0090056 0xfc5c88e650192)))) (q (q (q (w 0x15ec211874311ae 0x2423581350af2 0x73451e84b10576 0x1efa01cc54b0002) (w 0x1045dc887d15aa 0x2c8401c84d70a22 0x28f400d82bb18ea 0x32342bd401b9426)) (q (w 0x6c4d587430bd2 0x22e446e81cd0a96 0x425880030016 0x2401588db0012) (w 0x4185800711a2 0xe00f80090076 0xc45c8617114d 0x14c46bd8af6800f))) (q (q (w 0x24841bf83e10a66 0x11ac1a68ead13fa 0xc00388a71172 0xc2c004802b11b6) (w 0x233c00082ff0002 0x22e430b80488007 0x34d40b18042800f 0x234437288b9009e)) (q (w 0xc00e88dd000e 0x4e401780090016 0x15dc46140038006 0xbfc00140079162) (w 0x16c001c8cf0002 0xf469a401b8012 0x11ac15d834d004e 0x22e44538003090a))))) (q (q (q (q (w 0x44001401b8036 0xd200ec01b0012 0x34d450086490576 0xc242834d004e) (w 0x1fdc7d08012803f 0x7342a289ff068a 0x22d445684ab0242 0xcc0058001003e)) (q (w 0x4e0018485003a 0x7342a285af13fd 0x229445f84ab0242 0x2c00080131176) (w 0xc242801d0036 0xc24280090076 0x15141a2807e8027 0x135c7bf89e30242))) (q (q (w 0x3c9c1f08e6f0956 0x1bcc45488ad13fa 0x2c000813502fe 0x22e436a8003090a) (w 0x4e009801d0036 0x4842a283450031 0x3406081d713ee 0x6b48028a3d0956)) (q (w 0x7400988ed0316 0x1424280010036 0x236a009c0090006 0x24008887d1a16) (w 0x4650280030002 0x236c4d5809b11a1 0x4004801112ee 0x4c00184850016)))) (q (q (q (w 0x263a008c8b9114e 0x28b4003834d0b6e 0x1e00880130016 0x2e27784df13c5) (w 0x237445c8007114d 0xc2c0048003000a 0x600082ff0002 0x40ab40039b72)) (q (w 0x1e000832c800b 0xd342ea81030fed 0xc43240098c4e 0x23444378b328007) (w 0xac01d8003011a 0x2342008c00111b6 0x4e015803b10de 0x1b244d5800911a9))) (q (q (w 0x128c07680e1126e 0x4c2ae8b490a1e 0x446b802b0076 0xc46d80111666) (w 0x40ae40098002 0x24009c8a70023 0x299a004c8db142a 0x6e46c80198002)) (q (w 0x7d47fb40098012 0x31fc586401d8002 0x3f428880e90ace 0x7e00081d10a96) (w 0x21bc013c0071171 0xae001803b11a2 0x68c43e832b18d1 0x235c00081f50d72)))))) (q (q (q (q (q (w 0x3a440718e0b03fe 0x50400a80c100a2 0x11ac0db80b9198a 0xc015810d0012) (w 0x234400388b90002 0x11642478d9e805f 0x50400a8e9101c6 0x6dc05c8cc50312)) (q (w 0x22e4000810d1072 0xac003846b0012 0xae468802f0006 0xd34017cd1510f9) (w 0x4467803b0806 0xc0158033804e 0xbc42e088d4806b 0xd3479c81070c36))) (q (q (w 0x2a6a01cc10d0daa 0x3a443b487bf1c5a 0x547e882a10186 0x21f40d490430282) (w 0x22e401c88dd0042 0x2408685f1000e 0xac001803511ae 0xe42f388d4806b)) (q (w 0x7a01cc10d033e 0x213200fc24f087e 0x237443e801f0cb2 0xe401ec10d016a) (w 0x459980090066 0x2364001802b006a 0x234420188ce8013 0x229a015c00110fa)))) (q (q (q (w 0x2600c80110012 0x435c8d67052d 0xd600488cc8067 0x2ce419e869d0065) (w 0x42f881f50c1a 0xf4c2aa81548067 0x25f434a861901f2 0xcf441d833b138e)) (q (w 0x2435c88e31436 0x1a401240398002 0x9600188a70012 0xfe00480071175) (w 0x106000832d1191 0x66c019845510f5 0xfc0fa8a690082 0x40018009004a))) (q (q (w 0xcc00388ca8067 0xce012800900d2 0xcc01280071149 0x2744fe88c88067) (w 0x24034855d1196 0xfe0128035000e 0x26543ac803910f5 0x139c19680398012)) (q (w 0x1a409a855d09ae 0x10600081f50012 0x28644ed8101001d 0x27744718c7f0972) (w 0xe443d884b172a 0x265446284551f66 0x2403481350aba 0x104196800103ea))))) (q (q (q (q (w 0xc01a803f0002 0x23644538033004a 0x417140258032 0xd600086b88067) (w 0xcf201cc0010591 0x444c403f8002 0x10e00088e28083 0x26e2022c00101c5)) (q (w 0x427f40478002 0x12e00087368093 0xe9a028c0010655 0x40fa40538002) (w 0x136000804c80ab 0x86202ec0010d2d 0x9446840018002 0x37fc21b805c80bf))) (q (q (w 0x236a00ec74d003a 0xd34017805f008e 0x245c0018485032a 0x7602f831d003a) (w 0x8f4307800507a5 0x2dc36484091952 0x27f2002c5890092 0x9400488cd0016)) (q (w 0x121400e800b869a 0x27a40118124808f 0x1344ba82a90252 0x17c402a8009014a) (w 0x16c48c87430a86 0x17c18e85b3008e 0xd4002890c808f 0x144006400580aa)))) (q (q (q (w 0x4014823d09e6 0x162402486c90812 0x1a400588ed030e 0x17c400e8047000a) (w 0x1214004803500aa 0x63a000c05f063a 0x4002c05f0012 0x229c46b80270036)) (q (w 0x3b7410180308003 0x4313834d079e 0x194c4d58485004e 0x85a006c8d50002) (w 0x3446c401d80fa 0xe4019400d8032 0x7440418041047a 0x236c15684bf109a))) (q (q (w 0xa402f80011172 0xfc41d0802307e6 0x14c01a80550b52 0x179c00380030012) (w 0x22e2000c00d0b12 0x121400380010016 0x600c88d9000a 0xea002c02d11d1)) (q (w 0x2402005c8d90002 0x2c46c8069009e 0x240008005004a 0x7403d40018032) (w 0x10fc025800f025e 0x31fc50d803f0a2e 0x260e885450086 0x60088001114d)))))))) (q (q (q (q (q (w 0x21bc453400b91a6 0x4446888b90006 0x6a403a400d800e 0x21f428b8084801f) (w 0xc006800f11b6 0x31bc79389e2801f 0xd34005800d0aba 0x233468a802a803b)) (q (w 0x15741a6800f003a 0x9c0098003001a 0x41a007c8d7119e 0x2e3c2e081530bd6) (w 0x4341a68e3305e2 0x9aa009c4850376 0x3c086834d08ee 0x3c00988a70016))) (q (q (w 0xc00388b90022 0x3e46b801911b2 0x1c444268009005d 0x12fc1a68379001a) (w 0x229c00188db001e 0x24335800e8013 0x194c51c8eac8027 0x240098001001e)) (q (w 0x1c45c88cf0022 0x13c14088da8013 0x3a004c009001a 0x44698009175e) (w 0x2601d80018036 0x86c01d400d8fde 0x2364000800d000a 0x3e00488d8801b)))) (q (q (q (w 0x4e26d8c83135d 0x4c2b48c031e01 0x3f443ce8bd518a2 0x4e0dc85dd0b0a) (w 0x1de43ba80370649 0x50400a801300ae 0x16140db8bd50f3a 0x4e2ee8313021a)) (q (w 0x2344010803d11ad 0x4e000801311ba 0x1e747e8812d0bc9 0x16140d48b052086) (w 0xc4c009887d0bba 0x1400188a7021a 0x2c00685dd00b2 0x4446c8001001e))) (q (q (w 0x2e00088dc800b 0x37cc705848f06c1 0x1ed4234804508b2 0x6dc6628141002a) (w 0x374426400d821a 0x40348017003e 0x1400688d110fa 0x24005806908d6)) (q (w 0x123c1d940018006 0x1f741778687155e 0x30c23487611c82 0x410c0a082a1002a) (w 0x1408680010352 0x236445380030012 0x1c45c80190022 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h30 h36 h44 h58 h59 h64 h79 h92 h100 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u84 := (R (R (R Z4022 u20 20) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2716604 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3703,(R u1 Z3 1),(R u1 Z3 1)⟩,Z953,(R u37 Z1969 37),Z2769⟩,⟨⟨Z333,Z3951,Z333,Z333⟩,(R u85 Z1171 85),Z2168,(R u57 Z2925 57)⟩,⟨⟨Z506,Z4140,Z506,Z506⟩,(R u92 (R u84 Z1429 84) 92),Z2356,Z3200⟩,⟨Z723,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2487,Z3378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u92 (R u84 Z1023 84) 92),Z2009,(R Z2803 u117 117)⟩,⟨⟨Z404,Z4048,Z404,Z404⟩,Z1217,Z2222,(R u121 Z2941 121)⟩,⟨(R u79 Z545 79),(R u85 Z1487 85),Z2377,Z3239⟩,⟨(R u79 Z775 79),(R (R Z1760 u97 97) u100 100),(R (R Z2565 u58 58) u178 178),Z3475⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3872,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1077 21),Z2053,Z2840⟩,⟨⟨Z459,Z4071,Z459,Z459⟩,(R u57 Z1248 57),(R u37 Z2287 37),(R u121 Z3028 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1547,Z2413,Z3296⟩,⟨(R u79 Z804 79),(R (R Z1814 u97 97) u100 100),Z2613,Z3525⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3924,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u21 Z1131 21),(R u121 Z2100 121),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z481,Z4115,Z481,Z481⟩,(R u92 Z1325 92),Z2339,(R u121 Z3132 121)⟩,⟨Z671,Z1586,Z2439,Z3319⟩,⟨Z883,(R u37 Z1913 37),Z2658,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z959 u17 17) u20 20),(R u37 Z1973 37),(R Z2777 u53 53)⟩,⟨⟨(R u79 Z343 79),Z3957,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1191,Z2185,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z520,Z4147,Z520,Z520⟩,(R u92 (R u84 Z1435 84) 92),Z2362,Z3207⟩,⟨(R u79 Z754 79),(R u92 Z1645 92),(R u121 Z2516 121),Z3418⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 (R u84 Z1033 84) 92),Z2021,Z2812⟩,⟨⟨(R u1 Z415 1),Z4054,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u84 Z1221 84),Z2255,(R u121 Z2945 121)⟩,⟨(R u79 Z551 79),Z1530,Z2385,Z3252⟩,⟨Z789,Z1783,Z2589,Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3902,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1104 85),(R Z2060 u100 100),Z2850⟩,⟨⟨Z465,Z4077,Z465,Z465⟩,(R u121 Z1268 121),(R u101 Z2304 101),(R u121 Z3039 121)⟩,⟨(R (R Z639 u5 5) u15 15),Z1557,(R u79 Z2417 79),Z3301⟩,⟨(R u79 Z808 79),(R u37 Z1879 37),(R (R Z2619 u59 59) u179 179),Z3560⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3930,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1141 21),(R Z2112 u97 97),Z2889⟩,⟨⟨Z491,Z4121,Z491,Z491⟩,Z1358,Z2343,(R u121 Z3144 121)⟩,⟨(R (R Z697 u30 30) u142 142),(R u79 Z1591 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3325⟩,⟨(R (R Z904 u17 17) u20 20),(R u101 Z1933 101),Z2678,Z3665⟩⟩⟩,⟨⟨⟨⟨Z35,Z3753,Z35,Z35⟩,(R u84 Z970 84),(R u101 Z1986 101),Z2792⟩,⟨⟨Z372,Z4034,Z372,Z372⟩,Z1202,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2933 121)⟩,⟨⟨Z532,Z4153,Z532,Z532⟩,(R u92 Z1443 92),Z2368,Z3211⟩,⟨(R u79 Z763 79),Z1730,Z2547,Z3428⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3822,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1046 21),Z2031,Z2823⟩,⟨⟨(R Z429 u137 137),Z4058,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u84 Z1225 84),Z2262,(R u121 Z2977 121)⟩,⟨(R u79 Z557 79),Z1539,Z2394,Z3261⟩,⟨Z793,(R (R Z1787 u33 33) u36 36),Z2593,Z3503⟩⟩,⟨⟨⟨Z141,Z3908,Z141,Z141⟩,(R u85 Z1108 85),(R u57 Z2067 57),(R Z2856 u117 117)⟩,⟨⟨Z472,(R (R Z4105 u36 36) u100 100),Z472,Z472⟩,(R u121 Z1280 121),(R u101 Z2317 101),Z3099⟩,⟨(R u79 Z645 79),Z1566,(R u79 Z2424 79),Z3306⟩,⟨(R u79 Z812 79),(R u101 Z1895 101),Z2643,Z3612⟩⟩,⟨⟨⟨Z287,Z3936,Z287,Z287⟩,(R Z1154 u151 151),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2906⟩,⟨⟨Z497,Z4125,Z497,Z497⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2347,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z703,Z1597,Z2468,Z3351⟩,⟨(R u84 Z922 84),(R u101 Z1937 101),(R u84 Z2686 84),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3757,(R u1 Z39 1),(R u1 Z39 1)⟩,Z981,(R u101 Z1996 101),Z2796⟩,⟨⟨Z400,Z4041,Z400,Z400⟩,(R u84 Z1213 84),Z2218,(R u121 Z2937 121)⟩,⟨⟨(R u79 Z539 79),Z4166,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1470 u30 30) u157 157),Z2372,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z771 79),Z1755,Z2557,Z3449⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1062 85),Z2046,(R Z2832 u53 53)⟩,⟨⟨(R u65 Z446 65),(R (R Z4067 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1235,(R Z2275 u100 100),(R u121 Z2981 121)⟩,⟨Z567,Z1543,(R Z2408 u15 15),Z3292⟩,⟨Z797,Z1810,Z2604,Z3519⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3916,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,(R u85 Z1112 85),(R u57 Z2080 57),Z2869⟩,⟨⟨Z476,(R (R Z4111 u36 36) u100 100),Z476,Z476⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2330,(R u57 Z3112 57)⟩,⟨Z651,(R Z1579 u15 15),(R u79 Z2428 79),Z3315⟩,⟨Z817,(R u37 Z1907 37),Z2647,Z3639⟩⟩,⟨⟨⟨Z293,Z3945,Z293,Z293⟩,(R u85 Z1166 85),Z2164,Z2910⟩,⟨⟨Z502,Z4133,Z502,Z502⟩,Z1393,Z2352,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z719,Z1606,Z2483,Z3359⟩,⟨Z926,Z1958,Z2765,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3704,(R u1 Z5 1),(R u1 Z5 1)⟩,Z954,(R u37 Z1970 37),Z2770⟩,⟨⟨(R u79 Z334 79),Z3952,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1180,Z2169,(R u57 Z2926 57)⟩,⟨⟨Z512,Z4141,Z512,Z512⟩,(R u92 (R u84 Z1431 84) 92),Z2358,Z3204⟩,⟨(R u79 Z751 79),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2488,Z3412⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 (R u84 Z1024 84) 92),Z2011,(R Z2804 u117 117)⟩,⟨⟨Z405,Z4049,Z405,Z405⟩,Z1218,Z2250,(R u121 Z2942 121)⟩,⟨Z547,(R u85 Z1490 85),Z2380,Z3242⟩,⟨(R u79 Z776 79),(R (R Z1761 u97 97) u100 100),(R (R Z2567 u58 58) u178 178),Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3895,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),Z2057,Z2841⟩,⟨⟨Z460,Z4072,Z460,Z460⟩,(R u57 Z1251 57),(R u37 Z2290 37),(R u121 Z3036 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1548,Z2414,Z3298⟩,⟨(R u79 Z805 79),(R (R Z1815 u97 97) u100 100),(R (R Z2615 u59 59) u179 179),Z3545⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3925,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u21 Z1132 21),(R u121 Z2102 121),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z484,Z4116,Z484,Z484⟩,Z1339,Z2340,(R u121 Z3137 121)⟩,⟨Z684,(R u79 Z1587 79),Z2444,Z3321⟩,⟨Z900,(R u37 Z1914 37),Z2674,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3747,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z967 84),(R u37 Z1974 37),(R Z2778 u53 53)⟩,⟨⟨(R u79 Z344 79),Z3958,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1192,Z2188,(R u121 Z2930 121)⟩,⟨⟨Z521,Z4150,Z521,Z521⟩,(R u92 (R u84 Z1437 84) 92),Z2365,Z3208⟩,⟨(R u79 Z756 79),Z1656,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3420⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 (R u84 Z1035 84) 92),Z2025,Z2813⟩,⟨⟨(R u1 Z417 1),Z4055,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1222,Z2256,(R u121 Z2973 121)⟩,⟨Z554,Z1532,Z2387,Z3258⟩,⟨Z790,Z1784,Z2590,Z3496⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3903,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1105 85),(R Z2062 u100 100),Z2851⟩,⟨⟨Z469,Z4078,Z469,Z469⟩,(R u121 Z1271 121),(R u101 Z2310 101),(R u121 Z3040 121)⟩,⟨(R (R Z640 u5 5) u15 15),Z1558,(R u79 Z2418 79),Z3302⟩,⟨(R u79 Z809 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2639,Z3608⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3931,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1142 21),Z2117,Z2895⟩,⟨⟨Z492,Z4122,Z492,Z492⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2344,(R u121 Z3150 121)⟩,⟨Z700,Z1592,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3326⟩,⟨(R (R Z906 u17 17) u20 20),(R u101 Z1934 101),(R u84 Z2680 84),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3754,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z971 84),(R u101 Z1987 101),Z2793⟩,⟨⟨Z373,Z4035,Z373,Z373⟩,(R Z1203 u20 20),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2934 121)⟩,⟨⟨(R Z533 u15 15),Z4163,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u21 Z1458 21),Z2369,Z3226⟩,⟨(R u79 Z764 79),Z1732,Z2548,Z3430⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1050 21),(R Z2033 u36 36),Z2824⟩,⟨⟨(R u65 Z434 65),Z4061,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u84 Z1226 84),(R Z2270 u100 100),(R u121 Z2978 121)⟩,⟨Z558,Z1540,Z2399,Z3262⟩,⟨Z794,(R (R Z1788 u33 33) u36 36),Z2594,Z3505⟩⟩,⟨⟨⟨Z146,Z3909,Z146,Z146⟩,(R u85 Z1109 85),(R u57 Z2070 57),Z2859⟩,⟨⟨Z473,(R (R Z4106 u36 36) u100 100),Z473,Z473⟩,(R Z1282 u81 81),(R u101 Z2320 101),Z3105⟩,⟨(R u79 Z647 79),Z1571,Z2425,Z3307⟩,⟨(R u79 Z813 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2644,Z3613⟩⟩,⟨⟨⟨Z288,Z3938,Z288,Z288⟩,(R u85 Z1156 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2907⟩,⟨⟨Z498,Z4126,Z498,Z498⟩,(R u92 Z1369 92),Z2348,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z709,(R u79 Z1598 79),Z2478,Z3352⟩,⟨(R u84 Z923 84),(R u101 Z1938 101),(R u84 Z2691 84),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3765,(R u1 Z43 1),(R u1 Z43 1)⟩,Z982,(R u101 Z1997 101),Z2797⟩,⟨⟨Z401,Z4042,Z401,Z401⟩,(R u84 Z1214 84),Z2219,(R u121 Z2938 121)⟩,⟨⟨Z542,Z4167,Z542,Z542⟩,(R u85 Z1475 85),Z2373,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z772 79),Z1756,Z2560,Z3470⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1066 85),Z2047,Z2837⟩,⟨⟨(R u65 Z449 65),Z4068,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1239 57),(R u37 Z2278 37),(R u121 Z2982 121)⟩,⟨Z576,Z1544,Z2409,Z3293⟩,⟨(R Z798 u15 15),Z1811,Z2606,Z3521⟩⟩,⟨⟨⟨Z172,Z3917,Z172,Z172⟩,Z1128,(R Z2086 u33 33),Z2875⟩,⟨⟨Z478,(R (R Z4112 u36 36) u100 100),Z478,Z478⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2332,(R u57 Z3117 57)⟩,⟨(R u79 Z656 79),(R u79 Z1582 79),Z2429,Z3316⟩,⟨Z818,(R u37 Z1908 37),Z2648,Z3641⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3946,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1168 85),Z2165,Z2911⟩,⟨⟨Z503,Z4134,Z503,Z503⟩,(R u92 (R u84 Z1422 84) 92),Z2353,Z3186⟩,⟨Z720,Z1614,Z2484,Z3372⟩,⟨Z927,(R u37 Z1959 37),Z2766,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3742,(R u1 Z9 1),(R u1 Z9 1)⟩,Z956,(R u37 Z1971 37),Z2771⟩,⟨⟨(R u79 Z335 79),Z3953,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1182,Z2170,(R u57 Z2927 57)⟩,⟨⟨Z515,Z4144,Z515,Z515⟩,(R u92 Z1432 92),Z2359,Z3205⟩,⟨(R u79 Z752 79),(R u92 Z1633 92),(R u57 Z2490 57),Z3415⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 (R u84 Z1026 84) 92),Z2019,Z2806⟩,⟨⟨(R u1 Z408 1),Z4050,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u84 Z1219 84),Z2252,(R u121 Z2943 121)⟩,⟨Z548,Z1496,Z2382,Z3245⟩,⟨Z777,Z1765,Z2586,Z3489⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3896,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1082 21),(R Z2058 u100 100),Z2842⟩,⟨⟨Z462,Z4075,Z462,Z462⟩,(R Z1256 u17 17),(R u37 Z2291 37),(R u121 Z3037 121)⟩,⟨(R u92 Z607 92),Z1553,(R u79 Z2415 79),Z3299⟩,⟨(R u79 Z806 79),(R u37 Z1873 37),(R (R Z2616 u59 59) u179 179),Z3546⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z3928 u36 36) u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u21 Z1133 21),(R u121 Z2106 121),Z2887⟩,⟨⟨Z486,Z4117,Z486,Z486⟩,Z1341,Z2341,(R u121 Z3138 121)⟩,⟨(R (R Z692 u30 30) u142 142),Z1588,Z2450,Z3322⟩,⟨Z901,(R Z1931 u166 166),Z2675,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3749,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z968 84),(R Z1983 u167 167),Z2790⟩,⟨⟨(R Z349 u69 69),Z3959,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1196,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2931 121)⟩,⟨⟨Z522,Z4151,Z522,Z522⟩,(R u92 (R u84 Z1438 84) 92),Z2366,Z3209⟩,⟨(R u79 Z757 79),Z1712,Z2541,Z3422⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,(R u84 Z1038 84),Z2026,Z2814⟩,⟨⟨(R u1 Z420 1),Z4056,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1223,Z2259,(R u121 Z2974 121)⟩,⟨(R u79 Z555 79),Z1533,Z2388,Z3259⟩,⟨Z791,Z1785,Z2591,Z3500⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3906 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),(R Z2063 u100 100),Z2852⟩,⟨⟨Z470,(R (R Z4103 u36 36) u100 100),Z470,Z470⟩,(R u121 Z1274 121),(R u101 Z2313 101),(R u121 Z3041 121)⟩,⟨(R (R Z642 u5 5) u15 15),Z1560,Z2420,Z3304⟩,⟨(R u79 Z810 79),(R u101 Z1889 101),Z2641,Z3610⟩⟩,⟨⟨⟨Z284,Z3932,Z284,Z284⟩,(R u21 Z1143 21),Z2135,Z2897⟩,⟨⟨Z495,Z4123,Z495,Z495⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2345,Z3158⟩,⟨Z701,(R u79 Z1595 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3327⟩,⟨(R u84 Z920 84),(R u101 Z1935 101),(R u84 Z2682 84),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3755,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z972 84),(R u101 Z1988 101),Z2794⟩,⟨⟨(R Z375 u136 136),(R (R Z4038 u36 36) u100 100),(R Z375 u136 136),(R Z375 u136 136)⟩,(R Z1204 u20 20),Z2214,(R u121 Z2935 121)⟩,⟨⟨(R Z534 u15 15),Z4164,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u21 Z1461 21),Z2370,Z3227⟩,⟨(R u79 Z766 79),(R (R Z1734 u33 33) u36 36),Z2551,Z3445⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2034 u36 36),(R Z2829 u53 53)⟩,⟨⟨(R u65 Z437 65),Z4063,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u84 Z1227 84),(R Z2273 u100 100),(R u121 Z2979 121)⟩,⟨Z565,Z1541,(R Z2404 u15 15),Z3263⟩,⟨Z795,Z1808,Z2600,Z3506⟩⟩,⟨⟨⟨Z152,Z3910,Z152,Z152⟩,(R u85 Z1110 85),(R u57 Z2074 57),Z2862⟩,⟨⟨Z474,(R (R Z4107 u36 36) u100 100),Z474,Z474⟩,Z1288,Z2325,(R u57 Z3106 57)⟩,⟨(R u79 Z648 79),(R Z1574 u15 15),(R u79 Z2426 79),Z3310⟩,⟨Z814,Z1905,Z2645,Z3632⟩⟩,⟨⟨⟨Z290,Z3939,Z290,Z290⟩,(R u85 Z1157 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2908⟩,⟨⟨Z500,Z4131,Z500,Z500⟩,(R u92 Z1372 92),Z2349,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z714,(R u79 Z1599 79),Z2480,Z3353⟩,⟨(R u84 Z924 84),(R u101 Z1939 101),Z2753,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3767,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z988 u81 81),(R u101 Z1998 101),Z2799⟩,⟨⟨Z402,Z4043,Z402,Z402⟩,(R u84 Z1215 84),Z2220,(R u121 Z2939 121)⟩,⟨(R u79 Z543 79),(R u85 Z1481 85),Z2374,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z773 79),Z1757,(R (R Z2562 u58 58) u178 178),Z3471⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3870,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2051,Z2838⟩,⟨⟨(R u65 Z450 65),Z4069,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1242 57),(R u37 Z2281 37),(R u121 Z3026 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1545,Z2411,Z3294⟩,⟨(R Z799 u15 15),(R (R Z1812 u97 97) u100 100),Z2607,Z3522⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3918,(R u84 Z173 84),(R u84 Z173 84)⟩,Z1129,(R u121 Z2093 121),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z479,(R (R Z4113 u36 36) u100 100),Z479,Z479⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2333,(R u57 Z3118 57)⟩,⟨(R u79 Z660 79),Z1583,Z2435,Z3317⟩,⟨Z819,(R u37 Z1910 37),Z2649,Z3644⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R Z3949 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1169 85),Z2166,(R u57 Z2923 57)⟩,⟨⟨Z504,Z4137,Z504,Z504⟩,(R u92 (R u84 Z1425 84) 92),Z2354,Z3193⟩,⟨Z721,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2485,Z3375⟩,⟨(R Z934 u81 81),(R u37 Z1960 37),Z2767,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3745,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R Z957 u17 17) u20 20),(R u37 Z1972 37),(R Z2776 u53 53)⟩,⟨⟨Z336,Z3954,Z336,Z336⟩,Z1190,Z2181,(R u57 Z2928 57)⟩,⟨⟨Z516,Z4146,Z516,Z516⟩,(R u92 (R u84 Z1434 84) 92),Z2361,Z3206⟩,⟨(R u79 Z753 79),(R u92 Z1643 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3417⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 (R u84 Z1030 84) 92),Z2020,Z2811⟩,⟨⟨(R u1 Z414 1),(R (R Z4053 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u84 Z1220 84),Z2253,(R u121 Z2944 121)⟩,⟨(R u79 Z550 79),Z1529,Z2383,Z3246⟩,⟨Z788,Z1782,Z2588,Z3491⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3901,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),(R Z2059 u100 100),Z2849⟩,⟨⟨Z463,Z4076,Z463,Z463⟩,(R u121 Z1265 121),(R Z2299 u173 173),(R u121 Z3038 121)⟩,⟨Z613,Z1554,Z2416,Z3300⟩,⟨(R u79 Z807 79),(R u37 Z1875 37),(R (R Z2618 u59 59) u179 179),Z3548⟩⟩,⟨⟨⟨Z247,Z3929,Z247,Z247⟩,(R u21 Z1140 21),(R u121 Z2109 121),Z2888⟩,⟨⟨Z489,Z4120,Z489,Z489⟩,Z1352,Z2342,(R u121 Z3143 121)⟩,⟨(R (R Z695 u30 30) u142 142),(R u79 Z1589 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3323⟩,⟨Z903,(R u101 Z1932 101),(R u84 Z2677 84),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3752,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u84 Z969 84),(R u101 Z1985 101),Z2791⟩,⟨⟨Z367,Z3960,Z367,Z367⟩,Z1197,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2932 121)⟩,⟨⟨Z528,Z4152,Z528,Z528⟩,(R u92 (R u84 Z1440 84) 92),Z2367,Z3210⟩,⟨(R u79 Z761 79),Z1729,Z2544,Z3427⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1044 21),Z2027,Z2815⟩,⟨⟨(R u1 Z421 1),Z4057,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1224,Z2261,(R u121 Z2975 121)⟩,⟨(R u79 Z556 79),Z1536,Z2390,Z3260⟩,⟨Z792,(R (R Z1786 u33 33) u36 36),Z2592,Z3501⟩⟩,⟨⟨⟨Z139,Z3907,Z139,Z139⟩,(R u85 Z1107 85),Z2064,(R Z2855 u117 117)⟩,⟨⟨Z471,(R (R Z4104 u36 36) u100 100),Z471,Z471⟩,(R u121 Z1277 121),(R u101 Z2316 101),Z3052⟩,⟨(R (R Z644 u5 5) u15 15),Z1562,(R u79 Z2421 79),Z3305⟩,⟨(R u79 Z811 79),(R u101 Z1891 101),Z2642,Z3611⟩⟩,⟨⟨⟨Z285,Z3933,Z285,Z285⟩,(R u21 Z1144 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2901⟩,⟨⟨Z496,Z4124,Z496,Z496⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2346,Z3166⟩,⟨Z702,(R u79 Z1596 79),Z2467,Z3328⟩,⟨(R u84 Z921 84),(R u101 Z1936 101),Z2684,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,Z980,(R u101 Z1995 101),Z2795⟩,⟨⟨(R Z376 u136 136),Z4039,(R Z376 u136 136),(R Z376 u136 136)⟩,(R Z1205 u20 20),Z2217,(R u121 Z2936 121)⟩,⟨⟨(R Z538 u15 15),Z4165,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u21 Z1462 21),Z2371,Z3231⟩,⟨(R u79 Z767 79),(R (R Z1735 u33 33) u36 36),Z2553,Z3447⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1060 85),Z2045,(R Z2830 u53 53)⟩,⟨⟨(R u65 Z440 65),Z4064,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1228,(R Z2274 u100 100),(R u121 Z2980 121)⟩,⟨Z566,Z1542,(R Z2406 u15 15),Z3291⟩,⟨Z796,Z1809,Z2601,Z3517⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3914,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u85 Z1111 85),(R u57 Z2076 57),Z2863⟩,⟨⟨Z475,(R (R Z4110 u36 36) u100 100),Z475,Z475⟩,Z1296,Z2329,(R u57 Z3111 57)⟩,⟨Z650,(R Z1577 u15 15),(R u79 Z2427 79),Z3312⟩,⟨Z816,(R u37 Z1906 37),Z2646,Z3635⟩⟩,⟨⟨⟨Z291,Z3944,Z291,Z291⟩,(R u85 Z1159 85),Z2152,Z2909⟩,⟨⟨Z501,Z4132,Z501,Z501⟩,(R u92 Z1376 92),Z2351,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z718,Z1601,Z2482,Z3357⟩,⟨(R u84 Z925 84),(R u101 Z1941 101),Z2764,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3769,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 (R u84 Z1020 84) 92),(R u101 Z2000 101),(R Z2802 u117 117)⟩,⟨⟨Z403,Z4046,Z403,Z403⟩,Z1216,Z2221,(R u121 Z2940 121)⟩,⟨(R u79 Z544 79),(R u85 Z1482 85),Z2375,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z774 79),Z1758,(R (R Z2563 u58 58) u178 178),Z3473⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3871,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,Z2052,Z2839⟩,⟨⟨Z455,Z4070,Z455,Z455⟩,(R u57 Z1245 57),(R u37 Z2284 37),(R u121 Z3027 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1546,(R u79 Z2412 79),Z3295⟩,⟨(R Z801 u15 15),(R (R Z1813 u97 97) u100 100),Z2610,Z3524⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3923,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u21 Z1130 21),(R u121 Z2096 121),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z480,Z4114,Z480,Z480⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2335,(R Z3129 u53 53)⟩,⟨(R Z669 u69 69),(R u79 Z1585 79),Z2437,Z3318⟩,⟨Z822,(R u37 Z1911 37),Z2652,Z3645⟩⟩,⟨⟨⟨Z332,Z3950,Z332,Z332⟩,(R u85 Z1170 85),Z2167,(R u57 Z2924 57)⟩,⟨⟨Z505,Z4139,Z505,Z505⟩,(R u92 (R u84 Z1428 84) 92),Z2355,Z3199⟩,⟨Z722,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2486,Z3376⟩,⟨Z936,(R u37 Z1961 37),Z2768,Z3701⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
