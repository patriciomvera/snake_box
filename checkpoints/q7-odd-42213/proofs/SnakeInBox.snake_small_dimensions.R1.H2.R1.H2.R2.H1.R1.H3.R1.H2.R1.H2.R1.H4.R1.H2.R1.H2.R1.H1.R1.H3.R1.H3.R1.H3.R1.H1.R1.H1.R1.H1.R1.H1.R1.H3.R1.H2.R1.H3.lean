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
private def s2716604 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 57349) (lf 57349)) (lf 15503581351) (lf 16040845519) (lf 1117024664621465828)) (node (node (lf 1216014783430647814) (lf 100065759117336) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11216124826914795126800) (lf 47834259308566) (lf 9445818464107210014928)) (node (node (lf 30238247673875) (lf 2080894) (lf 30238247673875) (lf 30238247673875)) (lf 1007675) (lf 121510733455517) (lf 17114816699)) (node (lf 12819112087) (lf 1459212463857246212) (lf 15504023779) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3244381) (lf 4630683653) (lf 4630683653)) (lf 1908873) (lf 132506252353743) (lf 139104396091597)) (node (node (lf 7674638256168252850316) (lf 116558702215196) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607889) (lf 136904298930389) (lf 2007251)) (node (node (lf 14429642899) (lf 126458870415456) (lf 14429642899) (lf 14429642899)) (lf 8389140533) (lf 1826911) (lf 69827243532351)) (node (lf 53328528777233) (lf 127007486173319) (lf 486445941139210276) (lf 3162395))) (node (node (node (lf 2617434119) (lf 3195245) (lf 2617434119) (lf 2617434119)) (lf 11611185293) (lf 12470404365078758055954) (lf 69826438291535)) (node (node (lf 15944596496403) (lf 131953475846196) (lf 15944596496403) (lf 15944596496403)) (lf 3557187621) (lf 14967087323) (lf 16712114357)) (node (node (lf 1269787) (lf 139654620758136) (lf 1269787) (lf 1269787)) (lf 69823350956079) (lf 15101321431) (lf 141304359002353)) (node (lf 15100813465) (lf 7315529805) (lf 61029808136231) (lf 3309863))) (node (node (node (lf 9731907719) (lf 83572547584016) (lf 9731907719) (lf 9731907719)) (lf 12819243183) (lf 117112149942421) (lf 1144046262788145326)) (node (node (lf 86321931657363) (lf 117660629778496) (lf 86321931657363) (lf 86321931657363)) (lf 9076653868811560468630) (lf 68725987057741) (lf 2039929)) (node (lf 2214830101) (lf 12819292335) (lf 53332622934096) (lf 141303956250817)) (node (lf 11611185285) (lf 5436465223) (lf 1908841) (lf 3326269)))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 1712209) (lf 62129722662957)) (node (node (lf 11745239183) (lf 117657945423896) (lf 11745239183) (lf 11745239183)) (lf 106114751783057) (lf 122609976533143) (lf 9445818464106941382832)) (node (node (lf 47832447000599) (lf 126458065109076) (lf 47832447000599) (lf 47832447000599)) (lf 12819325083) (lf 123709890928797) (lf 8389615709)) (node (lf 14966841499) (lf 125908377182341) (lf 57731139264549) (lf 3326217))) (node (node (node (lf 11074117765) (lf 3211615) (lf 11074117765) (lf 11074117765)) (lf 163831125229612) (lf 123709085556881) (lf 139104127590573)) (node (node (lf 3422724115) (lf 126454307012636) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 1008925627905638552) (lf 2023635)) (node (node (lf 14429905047) (lf 126459138850916) (lf 14429905047) (lf 14429905047)) (lf 3557138461) (lf 69825498701911) (lf 69827176415294)) (node (lf 53330676293657) (lf 126457663250566) (lf 9003074085041039229092) (lf 3211553))) (node (node (node (lf 11208302727) (lf 3211631) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 14698602707) (lf 13503584176538181550126)) (node (node (lf 46732801122323) (lf 1490998) (lf 46732801122323) (lf 46732801122323)) (lf 1098977826827436180) (lf 16846119067) (lf 16443547861)) (node (lf 10537361555) (lf 96114251527134608856891438) (lf 140202699612375) (lf 141304358969569)) (node (lf 88521223381137) (lf 7315628109) (lf 495453140528185382) (lf 3244331))) (node (node (node (lf 10268844169) (lf 105562780467216) (lf 10268844169) (lf 10268844169)) (lf 16040452263) (lf 8117540287063797563540) (lf 62129856716849)) (node (node (lf 117110136283283) (lf 131954281152576) (lf 117110136283283) (lf 117110136283283)) (lf 2039991) (lf 51132995575837) (lf 2056315)) (node (lf 121506840682651) (lf 9371810785588751548590) (lf 141302345490649) (lf 9482770504547611443392)) (node (lf 15369281669) (lf 7449731143) (lf 66528037642341) (lf 3326271)))) (node (node (node (node (lf 1089541) (lf 3293521) (lf 1089541) (lf 1089541)) (lf 1368229) (lf 62128917192781) (lf 68726792429645)) (node (node (lf 13892706439) (lf 131951596797976) (lf 13892706439) (lf 13892706439)) (lf 11879686289) (lf 9076770979996205891734) (lf 1007667)) (node (node (lf 10256777027746147745798) (lf 139652204838996) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 4362559541) (lf 139103053717709) (lf 9445872513900345131228)) (node (lf 999903581619568790) (lf 56630687948871) (lf 59930430971973) (lf 3227925))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 1080987069898670224) (lf 1135039063399170220)) (node (node (lf 3025491222364862709779) (lf 100067638165556) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12282405043) (lf 1794139) (lf 2056371)) (node (node (lf 13745439023113) (lf 139653278580836) (lf 13745439023113) (lf 13745439023113)) (lf 11658630516849915559964) (lf 12913153249393756520526) (lf 140204578824383)) (node (lf 10625756967207516209176) (lf 181425459019852) (lf 9003074085041038983332) (lf 3178789))) (node (node (node (lf 13356032135) (lf 3309935) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 1744981) (lf 140203907735759)) (node (node (lf 29138736029701) (lf 125356540198966) (lf 29138736029701) (lf 29138736029701)) (lf 34088551858214) (lf 68725987057755) (lf 16712130791)) (node (lf 120407060603027) (lf 140200686117051) (lf 14967038159) (lf 141304358772929)) (node (lf 123708011454617) (lf 14832771277) (lf 127008828350631) (lf 3178801))) (node (node (node (lf 95117487743109) (lf 123154966773776) (lf 95117487743109) (lf 95117487743109)) (lf 1450033) (lf 9003002018649834291348) (lf 508967238280806448)) (node (node (lf 117108257235077) (lf 1736788) (lf 117108257235077) (lf 117108257235077)) (lf 2039989) (lf 105181121531399715726983196) (lf 8523833435)) (node (lf 990879889489084564) (lf 4362477601) (lf 8302034753247350751392) (lf 3195139)) (node (lf 1368103) (lf 7449731087) (lf 15638257893) (lf 3293509)))) (node (node (node (node (lf 4630585349) (lf 3277139) (lf 4630585349) (lf 4630585349)) (lf 1450149) (lf 12396716473473078771788) (lf 13429788191944442740780)) (node (node (lf 2951695233922430500872) (lf 98966515908636) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 132503030833297) (lf 136903762043093) (lf 67076786634802)) (node (node (lf 12282175639) (lf 131955757547606) (lf 12282175639) (lf 12282175639)) (lf 8389091381) (lf 9298167940976811344076) (lf 1139548161054703836)) (node (lf 1318945) (lf 1468220762757849094) (lf 486445941139456068) (lf 3227927))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (lf 368653) (lf 6107603027) (lf 62129856897103)) (node (node (lf 12013756563) (lf 117659824472116) (lf 12013756563) (lf 12013756563)) (lf 12282388627) (lf 6376087635) (lf 9224480056518695862450)) (node (node (lf 17593863946248) (lf 139653412798566) (lf 17593863946248) (lf 17593863946248)) (lf 35738356244535) (lf 140202833862875) (lf 9445881521099197104318)) (node (lf 12953329821) (lf 14631420108) (lf 57731273252903) (lf 3162407))) (node (node (node (lf 13745036271621) (lf 3219847) (lf 13745036271621) (lf 13745036271621)) (lf 4228243471) (lf 50583239802900) (lf 140203773452463)) (node (node (lf 46732801187861) (lf 138550679928886) (lf 46732801187861) (lf 46732801187861)) (lf 12819292339) (lf 68725718605853) (lf 17114783927)) (node (lf 981886983818403986) (lf 17114341567) (lf 53332690051153) (lf 141304224686305)) (node (lf 55528894275589) (lf 13758931085) (lf 8781695141208057757862) (lf 3309875))) (node (node (node (lf 112710479093893) (lf 138548129792016) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446957) (lf 47834326425623) (lf 132507192107217)) (node (node (lf 117110136348821) (lf 1884262) (lf 117110136348821) (lf 117110136348821)) (lf 1116998272919437464) (lf 123709890978005) (lf 17114833147)) (node (lf 10805797015) (lf 55531042086981) (lf 9445746396616225063072) (lf 3293443)) (node (lf 1324087980348203014) (lf 14027448463) (lf 136905372803301) (lf 3293511))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 155653) (lf 155653)) (lf 12282290311) (lf 14966972559) (lf 1941613)) (node (node (lf 9731956871) (lf 105563317338136) (lf 9731956871) (lf 9731956871)) (lf 12953460911) (lf 51682885550102) (lf 9445818464107210014896)) (node (node (lf 47830433718291) (lf 117661971955796) (lf 47830433718291) (lf 47830433718291)) (lf 4228341811) (lf 139103053766813) (lf 16846119099)) (node (lf 10403111055) (lf 1459221259950268420) (lf 15436906723) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3277149) (lf 4630814725) (lf 4630814725)) (lf 1044931881714614408) (lf 123709085573265) (lf 139104396091565)) (node (node (lf 7674638256168252850312) (lf 117658213859356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466419) (lf 123709622493337) (lf 2007219)) (node (node (lf 118209782145171) (lf 131956428636256) (lf 118209782145171) (lf 118209782145171)) (lf 4362444829) (lf 53332690034775) (lf 69826438225983)) (node (lf 53330676293661) (lf 127008023044231) (lf 130307766132933) (lf 3244315))) (node (node (node (lf 4764917767) (lf 3260781) (lf 4764917767) (lf 4764917767)) (lf 15906218149) (lf 14430150867) (lf 69826438291503)) (node (node (lf 29138736029715) (lf 138550545711156) (lf 29138736029715) (lf 29138736029715)) (lf 3557187605) (lf 14832853147) (lf 16980549861)) (node (node (lf 1270046982634954770) (lf 139654889193596) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 69823216705591) (lf 140202833862863) (lf 141304359002337)) (node (lf 12953329809) (lf 6241755205) (lf 495453140528414790) (lf 3326247))) (node (node (node (lf 10268778631) (lf 85771570872336) (lf 10268778631) (lf 10268778631)) (lf 16040468655) (lf 121510599237829) (lf 1974385)) (node (node (lf 117108257235091) (lf 123158187999296) (lf 117108257235091) (lf 117108257235091)) (lf 1499317) (lf 53332555702301) (lf 16712114409)) (node (lf 6241394717) (lf 140200551833775) (lf 53332622934048) (lf 141303419248833)) (node (lf 15369347237) (lf 6376005711) (lf 62129454243941) (lf 3211583)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (lf 127005338427527) (lf 62128917192783) (lf 68727060930637)) (node (node (lf 13892722831) (lf 123155503644696) (lf 13892722831) (lf 13892722831)) (lf 132504104607919) (lf 9076798002144061571270) (lf 9445818463007429755056)) (node (node (lf 47832446984211) (lf 131955623329876) (lf 47832446984211) (lf 47832446984211)) (lf 12550824091) (lf 139103322218701) (lf 8389501021)) (node (lf 12819030159) (lf 116561924366468) (lf 59930162520133) (lf 3293455))) (node (node (node (lf 13221601413) (lf 3244383) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 132505178579089) (lf 130307497500845)) (node (node (lf 1812127763) (lf 131951865233436) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 1117012018962530456) (lf 2023603)) (node (node (lf 118209782145159) (lf 131956697071716) (lf 118209782145159) (lf 118209782145159)) (lf 8389042221) (lf 69825498701903) (lf 69826371108926)) (node (lf 53330676293649) (lf 647245) (lf 8707908163813707907236) (lf 3244321))) (node (node (node (lf 13355786375) (lf 3244399) (lf 13355786375) (lf 13355786375)) (lf 3288719399) (lf 14430134419) (lf 140203907735783)) (node (node (lf 15944596496389) (lf 116560447045686) (lf 15944596496389) (lf 15944596496389)) (lf 1499191) (lf 9224371956933029675162) (lf 16443547829)) (node (lf 12550643867) (lf 11732696719620923932718) (lf 14967070935) (lf 141304358969537)) (node (lf 123705863938201) (lf 6241755149) (lf 128108608643271) (lf 3260715))) (node (node (node (lf 1155085) (lf 1179664) (lf 1155085) (lf 1155085)) (lf 16040583343) (lf 9003002018649834406036) (lf 62129722499121)) (node (node (lf 86321931657349) (lf 136352327729216) (lf 86321931657349) (lf 86321931657349)) (lf 1581237) (lf 68725718556701) (lf 8523849851)) (node (lf 86322065875085) (lf 1581121) (lf 123710025179297) (lf 9482761497348356702400)) (node (lf 99517413499013) (lf 5302181903) (lf 1621357445551800420) (lf 3350935)))) (node (node (node (node (lf 872488965) (lf 3342673) (lf 872488965) (lf 872488965)) (lf 1450151) (lf 53331750395921) (lf 13429788193594314358828)) (node (node (lf 13892968591) (lf 136349643374616) (lf 13892968591) (lf 13892968591)) (lf 16174686381) (lf 9076798002144061472918) (lf 811091)) (node (node (lf 10256777044238822162438) (lf 123159664394326) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 4362559517) (lf 121510330736797) (lf 1153060609606975724)) (node (lf 999903581619568782) (lf 47834057990151) (lf 59930430971941) (lf 3277077))) (node (node (node (lf 1105927) (lf 3342687) (lf 1105927) (lf 1105927)) (lf 401453) (lf 1080987069898653840) (lf 1135037413527748780)) (node (node (lf 10134659219) (lf 105565196386356) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 6376104027) (lf 1859795)) (node (node (lf 18143619751945) (lf 131956831289446) (lf 18143619751945) (lf 18143619751945)) (lf 11658900736126495326236) (lf 12913288357932669026382) (lf 9445881521099734106334)) (node (lf 10625756967207516209168) (lf 1695949) (lf 1892455) (lf 3195173))) (node (node (node (lf 7305658333200028598407) (lf 3342703) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228243495) (lf 51132995625029) (lf 140203907735727)) (node (node (lf 46730922074117) (lf 126456051843126) (lf 46730922074117) (lf 46730922074117)) (lf 34088551858198) (lf 53332555816989) (lf 16712130775)) (node (lf 12550627475) (lf 140200686117047) (lf 17114587351) (lf 141304224751857)) (node (lf 123708011454609) (lf 15906513101) (lf 131407143297191) (lf 3211569))) (node (node (node (lf 95118293082253) (lf 125353990062096) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622097) (lf 1761367) (lf 508967238012370992)) (node (node (lf 117110136316053) (lf 1753174) (lf 117110136316053) (lf 117110136316053)) (lf 1581209) (lf 105181121531399715726917660) (lf 8523833403)) (node (lf 990879889489084556) (lf 35738289045536) (lf 9445746397716005191840) (lf 3227907)) (node (lf 30239724199943) (lf 14027448519) (lf 136905372803303) (lf 3342661)))) (node (node (node (node (lf 1409392645) (lf 3293523) (lf 1409392645) (lf 1409392645)) (lf 1351817) (lf 12396644407632502292496) (lf 139104396091621)) (node (node (lf 6493974569610265067656) (lf 100066027552796) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953460881) (lf 119311441764505) (lf 2023669)) (node (node (lf 14429659287) (lf 138552827412566) (lf 14429659287) (lf 14429659287)) (lf 8389091357) (lf 8265136760400524181660) (lf 1153060609204256988)) (node (lf 18143888220177) (lf 1468229558850871302) (lf 486445941139456036) (lf 3277079))) (node (node (node (lf 4764803079) (lf 3342691) (lf 4764803079) (lf 4764803079)) (lf 892973) (lf 5704933395) (lf 62129856897071)) (node (node (lf 14161240211) (lf 123157382692916) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 8255168603) (lf 16980582645)) (node (node (lf 17593863929864) (lf 136355548954736) (lf 17593863929864) (lf 17593863929864)) (lf 69823350956091) (lf 15101321435) (lf 9445881518900173848766)) (node (lf 15100813469) (lf 1679437) (lf 61029808365639) (lf 3211559))) (node (node (node (lf 1188959098322862084) (lf 3277179) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7449600047) (lf 46734747664404) (lf 131407143362735)) (node (node (lf 46732801122309) (lf 139650191573046) (lf 46732801122309) (lf 46732801122309)) (lf 12819292327) (lf 53332555767885) (lf 16577781975)) (node (lf 1286173) (lf 12819325111) (lf 53332690051105) (lf 141304224686273)) (node (lf 1315079681447600132) (lf 15906611405) (lf 9076843046387410583718) (lf 3178813))) (node (node (node (lf 112711552966797) (lf 139647641436176) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446929) (lf 52232641372183) (lf 132507192107185)) (node (node (lf 117110136283269) (lf 1966192) (lf 117110136283269) (lf 117110136283269)) (lf 516155) (lf 139103322218715) (lf 16980599003)) (node (lf 10805797007) (lf 46734412128261) (lf 1859683) (lf 3318163)) (node (lf 1324114368627269638) (lf 14966972615) (lf 16175145189) (lf 3342663))))) (node (node (node (node (node (lf 155655) (lf 3293515) (lf 155655) (lf 155655)) (lf 15503646887) (lf 16040714383) (lf 68727060930661)) (node (node (lf 96216999387271) (lf 1245208) (lf 96216999387271) (lf 96216999387271)) (lf 11879702673) (lf 122610110881991) (lf 8892402629997261095088)) (node (node (lf 30238247673863) (lf 123159530176596) (lf 30238247673863) (lf 30238247673863)) (lf 4228341787) (lf 123709890928845) (lf 1144052860663316666)) (node (lf 12819062935) (lf 125908377247941) (lf 1876069) (lf 3227913))) (node (node (node (lf 9463472261) (lf 3293533) (lf 9463472261) (lf 9463472261)) (lf 385069) (lf 132505178595473) (lf 132507057627309)) (node (node (lf 7674638256168252833928) (lf 123155772080156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691421747) (lf 136904298930329) (lf 2056439)) (node (node (lf 12282159239) (lf 138553498501216) (lf 12282159239) (lf 12282159239)) (lf 8389140525) (lf 69825498701915) (lf 69827176546398)) (node (lf 35736342700049) (lf 126458200178887) (lf 130307497435301) (lf 3293467))) (node (node (node (lf 4765048839) (lf 3309933) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 14698586323) (lf 13503521126143398363182)) (node (node (lf 46730922074131) (lf 139650057355316) (lf 46730922074131) (lf 46730922074131)) (lf 3557072917) (lf 14967070931) (lf 16980549845)) (node (lf 1270064576834273307) (lf 69823216672815) (lf 15101321423) (lf 141304359002305)) (node (lf 15100813457) (lf 7315497029) (lf 495453140528414758) (lf 3162411))) (node (node (node (lf 9731907717) (lf 98965710602256) (lf 9731907717) (lf 9731907717)) (lf 12819226791) (lf 119311307415701) (lf 62129856946257)) (node (node (lf 99516339626131) (lf 125357211287616) (lf 99516339626131) (lf 99516339626131)) (lf 1581239) (lf 68725987057693) (lf 17249018073)) (node (lf 6241361941) (lf 17114325175) (lf 53332622835744) (lf 9482770506747171700960)) (node (lf 12148056197) (lf 7449747535) (lf 66527500755045) (lf 3277119)))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 53331750412305) (lf 68727060930605)) (node (node (lf 113811198713999) (lf 125354526933016) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849681) (lf 8191327264458147414166) (lf 1007715)) (node (node (lf 47832446984199) (lf 136353669906516) (lf 47832446984199) (lf 47832446984199)) (lf 16845856923) (lf 123709890863261) (lf 68727664902236)) (node (lf 855771900466610318) (lf 125358017388676) (lf 59930162520101) (lf 3326223))) (node (node (node (lf 11074183301) (lf 3277151) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 1080987069898670284) (lf 139104127393965)) (node (node (lf 3422740499) (lf 138548935098396) (lf 3422740499) (lf 3422740499)) (lf 3691405331) (lf 1117015867454570648) (lf 2056419)) (node (node (lf 1253401) (lf 136354743648356) (lf 1253401) (lf 1253401)) (lf 8389042205) (lf 69825364451415) (lf 141304358887647)) (node (lf 10625612834976674545680) (lf 745549) (lf 9003056068993060733092) (lf 3293473))) (node (node (node (lf 13355835527) (lf 3260783) (lf 13355835527) (lf 13355835527)) (lf 4228259887) (lf 14698569875) (lf 132507192058063)) (node (node (lf 29139004497941) (lf 117659958689846) (lf 29139004497941) (lf 29139004497941)) (lf 34638307680295) (lf 1810525) (lf 16443416757)) (node (lf 14698127515) (lf 11732696719070832541742) (lf 17114587355) (lf 141304358904033)) (node (lf 123705863938193) (lf 3984911095072614285324) (lf 131407277777095) (lf 3309867))) (node (node (node (lf 42333143965709) (lf 116557896908816) (lf 42333143965709) (lf 42333143965709)) (lf 16040452239) (lf 9002984002601856041108) (lf 508967238281003088)) (node (node (lf 99516339658901) (lf 138551351017536) (lf 99516339658901) (lf 99516339658901)) (lf 12953493657) (lf 68725718491165) (lf 8389615707)) (node (lf 720662262378037388) (lf 4362592305) (lf 141302345441489) (lf 3162371)) (node (lf 125906229502117) (lf 7449862223) (lf 132506789404901) (lf 3178821)))) (node (node (node (node (lf 1409359877) (lf 3162451) (lf 1409359877) (lf 1409359877)) (lf 1368201) (lf 62127843418129) (lf 13429734148748914294828)) (node (node (lf 44533509398537) (lf 138548666662936) (lf 44533509398537) (lf 44533509398537)) (lf 106114751766673) (lf 9076798001593970114710) (lf 811059)) (node (node (lf 118207768879251) (lf 125358687682646) (lf 118207768879251) (lf 118207768879251)) (lf 8389140539) (lf 139103053717661) (lf 1153060609606975708)) (node (lf 999903581619536014) (lf 56630687883271) (lf 57731139018789) (lf 3326229))) (node (node (node (lf 1006706695) (lf 3195235) (lf 1006706695) (lf 1006706695)) (lf 7315267629) (lf 1728595) (lf 1957999)) (node (node (lf 10403094675) (lf 1474612) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 6241869907) (lf 1859763)) (node (node (lf 17593863946260) (lf 136354877866086) (lf 17593863946260) (lf 17593863946260)) (lf 11658900732827557789724) (lf 12913288357382577635406) (lf 9445881521099734106302)) (node (lf 10805813401) (lf 1794253) (lf 61029942616135) (lf 3227941))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (lf 3154436111) (lf 51132995510293) (lf 132507191861423)) (node (node (lf 46732801155093) (lf 131953610063926) (lf 46732801155093) (lf 46732801155093)) (lf 30239925518358) (lf 68725718605909) (lf 17114783975)) (node (lf 14698111123) (lf 12953575599) (lf 17114587343) (lf 141304224751841)) (node (lf 1351717) (lf 14832738501) (lf 9076870068535266394310) (lf 3244337))) (node (node (node (lf 112710479126669) (lf 126453501706256) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446959) (lf 52232641470535) (lf 508966138500743216)) (node (node (lf 99516339626117) (lf 1835104) (lf 99516339626117) (lf 99516339626117)) (lf 2040001) (lf 105181121517887267174711324) (lf 8255135803)) (node (lf 990878240020267148) (lf 1153027620231053472) (lf 9445746397716005126304) (lf 3252619)) (node (lf 56628540203047) (lf 14966989007) (lf 16175145191) (lf 3211591)))) (node (node (node (node (lf 2483134469) (lf 3342675) (lf 2483134469) (lf 2483134469)) (lf 1908901) (lf 12396716465226540220432) (lf 132507057823949)) (node (node (lf 7674566190327676371080) (lf 105563585773596) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16174817457) (lf 136904298930391) (lf 2056437)) (node (node (lf 118207768879239) (lf 139652339056726) (lf 118207768879239) (lf 118207768879239)) (lf 4362510381) (lf 9298167940976811344028) (lf 2089087)) (node (lf 35736342732825) (lf 127008023109831) (lf 468429893160960036) (lf 3293463))) (node (node (node (lf 1543626759) (lf 3228009) (lf 1543626759) (lf 1543626759)) (lf 11879686285) (lf 6107619411) (lf 69826572574799)) (node (node (lf 7748434236364146507923) (lf 125356405981236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 837769598330101906) (lf 6376087579) (lf 16712114405)) (node (node (lf 14563877013) (lf 138554572243056) (lf 14563877013) (lf 14563877013)) (lf 35738356211759) (lf 123710025162959) (lf 9408965512754617893054)) (node (lf 10805780625) (lf 5436448837) (lf 61029808365607) (lf 3227943))) (node (node (node (lf 1188963496369373188) (lf 3309947) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 4058562945784431820814) (lf 50583239688212) (lf 140203773255855)) (node (node (lf 83417800140907063963435012) (lf 1572928) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819292311) (lf 68725987057749) (lf 16577781943)) (node (lf 2214830107) (lf 140200551866551) (lf 53332689952801) (lf 141304224555201)) (node (lf 1315106069726666756) (lf 15906480269) (lf 9076870068535266164902) (lf 3277117))) (node (node (node (lf 918828891648401540) (lf 85772107743256) (lf 918828891648401540) (lf 918828891648401540)) (lf 11215908654132681342992) (lf 51682885648454) (lf 132507057856721)) (node (node (lf 6641530511650192507012) (lf 2031736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 483379) (lf 123709890977949) (lf 16980598971)) (node (lf 12819112091) (lf 55530505150469) (lf 6913040483) (lf 3326211)) (node (lf 1324114369164140550) (lf 16040714439) (lf 16712016101) (lf 3162443))))) (node (node (node (node (node (lf 141838207991812) (lf 3342667) (lf 141838207991812) (lf 141838207991812)) (lf 15503515783) (lf 8781650092566125265038) (lf 62129722662989)) (node (node (lf 113809185431687) (lf 116558433779736) (lf 113809185431687) (lf 113809185431687)) (lf 16174686383) (lf 118211661586583) (lf 9445818464107209818288)) (node (node (lf 47830433718279) (lf 125358553464916) (lf 47830433718279) (lf 47830433718279)) (lf 8254906427) (lf 139103322218709) (lf 2072701)) (node (lf 12819062927) (lf 117111747289221) (lf 57731139264581) (lf 3293449))) (node (node (node (lf 13221568645) (lf 3342685) (lf 13221568645) (lf 13221568645)) (lf 483375) (lf 132506252353741) (lf 139104127590605)) (node (node (lf 1543675923) (lf 125354795368476) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 1117015867454570708) (lf 2023651)) (node (node (lf 14429642887) (lf 139653010145376) (lf 14429642887) (lf 14429642887)) (lf 8389140509) (lf 53332690001999) (lf 69827176546366)) (node (lf 53328528744465) (lf 117661570228358) (lf 9003074085041039229124) (lf 3326235))) (node (node (node (lf 2582715319200744800263) (lf 3342701) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 1062946280693858444) (lf 14295916691) (lf 13503584177088541343790)) (node (node (lf 29139004465171) (lf 105565330604086) (lf 29139004465171) (lf 29139004465171)) (lf 29140413874196) (lf 14698569883) (lf 16980549813)) (node (lf 1270064576834265106) (lf 11732417495893935570990) (lf 17114603743) (lf 141304358969585)) (node (lf 15101075617) (lf 5167947789) (lf 468430992672604198) (lf 3195179))) (node (node (node (lf 10268778629) (lf 100065222246416) (lf 10268778629) (lf 10268778629)) (lf 11745419407) (lf 9003002018649834406084) (lf 62129856946225)) (node (node (lf 117108525670547) (lf 126456722931776) (lf 117108525670547) (lf 117108525670547)) (lf 1499289) (lf 68725718556749) (lf 9445854497302812360920)) (node (lf 3394345040695296950284) (lf 17114325167) (lf 53332488618016) (lf 9482770506746634698944)) (node (lf 15369412773) (lf 6375989319) (lf 66528037642343) (lf 3309887)))) (node (node (node (node (lf 9798992004) (lf 3260753) (lf 9798992004) (lf 9798992004)) (lf 1035927981531652230) (lf 62127843434513) (lf 62129722466349)) (node (node (lf 11745222791) (lf 126454038577176) (lf 11745222791) (lf 11745222791)) (lf 12953460909) (lf 9076798002144061571222) (lf 1007699)) (node (node (lf 10256632912558071889926) (lf 138552693194836) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1126004372998078618) (lf 139103322218653) (lf 141304224768237)) (node (lf 999887088542466190) (lf 1630279) (lf 55531981545509) (lf 3178773))) (node (node (node (lf 13221666949) (lf 3293535) (lf 13221666949) (lf 13221666949)) (lf 12483674284) (lf 1080978823360118928) (lf 1080994217999302828)) (node (node (lf 5570224147) (lf 139648446742556) (lf 5570224147) (lf 5570224147)) (lf 11289668611578937106450) (lf 1117015867454554264) (lf 2056403)) (node (node (lf 18143619768341) (lf 138553766936676) (lf 18143619768341) (lf 18143619768341)) (lf 8388976669) (lf 69825364418639) (lf 141304358887615)) (node (lf 10625756950164750401552) (lf 745551) (lf 9003074083391570215076) (lf 3326241))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (lf 3288719375) (lf 981902380739747986) (lf 132507192058031)) (node (node (lf 46731190542357) (lf 123157516910646) (lf 46731190542357) (lf 46731190542357)) (lf 34638307581975) (lf 53332555817045) (lf 17114800375)) (node (lf 102814874558611) (lf 12953575611) (lf 140202699579599) (lf 141304358904001)) (node (lf 123708011454621) (lf 14027432133) (lf 128108608413863) (lf 3326251))) (node (node (node (lf 86321394720901) (lf 117657408552976) (lf 86321394720901) (lf 86321394720901)) (lf 8781505959783715618958) (lf 9003002017000365523092) (lf 508967238281003056)) (node (node (lf 117108525703317) (lf 139650862661696) (lf 117108525703317) (lf 117108525703317)) (lf 1482905) (lf 105180088500219139439820828) (lf 8389615675)) (node (lf 8117288054694580748428) (lf 4362592289) (lf 9445746397716005191888) (lf 3187075)) (node (lf 1026919682631049348) (lf 6375989263) (lf 136904835916005) (lf 3227973)))) (node (node (node (node (lf 2483101701) (lf 3227987) (lf 2483101701) (lf 2483101701)) (lf 1908903) (lf 62128917192721) (lf 13429788193594314162220)) (node (node (lf 2951623176328392572936) (lf 139648178307096) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 132504104607917) (lf 123709622509781) (lf 679987)) (node (node (lf 10268893319) (lf 126458199326806) (lf 10268893319) (lf 10268893319)) (lf 3959857181) (lf 139103053652125) (lf 1153060609606910172)) (node (lf 999903581216882830) (lf 1468229559387799623) (lf 59930162274341) (lf 3211543))) (node (node (node (lf 1543577607) (lf 3228003) (lf 1543577607) (lf 1543577607)) (lf 368677) (lf 5839167571) (lf 69826572574823)) (node (node (lf 12013723795) (lf 116560312827956) (lf 12013723795) (lf 12013723795)) (lf 12550856883) (lf 8255152219) (lf 1728691)) (node (node (lf 13745371906056) (lf 138553901154406) (lf 13745371906056) (lf 13745371906056)) (lf 1564735) (lf 123710025195735) (lf 9445881521099733975230)) (node (lf 10805813393) (lf 1794255) (lf 61029942616103) (lf 3309861))) (node (node (node (lf 13745036271623) (lf 3187075) (lf 13745036271623) (lf 13745036271623)) (lf 7449468967) (lf 50583239802948) (lf 140203773452495)) (node (node (lf 29139004465157) (lf 136351656640566) (lf 29139004465157) (lf 29139004465157)) (lf 34088551759894) (lf 51133398294557) (lf 17114783959)) (node (lf 14698373275) (lf 140200686117039) (lf 1843297) (lf 141304224751809)) (node (lf 29140078338053) (lf 15906480325) (lf 9076870068535266394278) (lf 3309873))) (node (node (node (lf 95118293049477) (lf 131951059927056) (lf 95118293049477) (lf 95118293049477)) (lf 62125695688721) (lf 52232641470487) (lf 141303419363565)) (node (node (lf 117108525670533) (lf 1867876) (lf 117108525670533) (lf 117108525670533)) (lf 2039961) (lf 105181121531399715324264476) (lf 13946306041455445753914)) (node (lf 990879889489035404) (lf 1613893) (lf 9445746397715736690848) (lf 3260675)) (node (lf 56628540137479) (lf 16040730831) (lf 16712016103) (lf 3227975)))) (node (node (node (node (lf 4630618117) (lf 3178845) (lf 4630618117) (lf 4630618117)) (lf 1908913) (lf 12396716473473078771728) (lf 132507057823917)) (node (node (lf 7674638247921714299016) (lf 1277980) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16174686353) (lf 123709622509721) (lf 2007267)) (node (node (lf 12282159251) (lf 125359358771296) (lf 12282159251) (lf 12282159251)) (lf 4362510365) (lf 9298167940976408625308) (lf 69827243663423)) (node (lf 53328528777241) (lf 118211393151111) (lf 486444291670442020) (lf 3326231))) (node (node (node (lf 4764852231) (lf 3178861) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 5839151123) (lf 69826572574767)) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 4501428942933745877018) (lf 16712114389)) (node (node (lf 7969714099905612644488) (lf 139654083887216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 69823350956087) (lf 140202833862871) (lf 141304359002361)) (node (lf 12953329817) (lf 6241787981) (lf 56631493189671) (lf 3260711))) (node (node (node (lf 84122371432583) (lf 3342715) (lf 84122371432583) (lf 84122371432583)) (lf 11879702695) (lf 119311307530389) (lf 1080995317645164718)) (node (node (lf 83418980840616371454885892) (lf 116561118134336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16577388711) (lf 53332555767837) (lf 16577650871)) (node (lf 6241361947) (lf 17114325179) (lf 53332555735073) (lf 141303956250849)) (node (lf 12148121765) (lf 1695823) (lf 9076870067985174806694) (lf 3309885))) (node (node (node (lf 918828892453707908) (lf 98966247473176) (lf 918828892453707908) (lf 918828892453707908)) (lf 11216124835161333678124) (lf 51682885648406) (lf 132507057660081)) (node (node (lf 1237015) (lf 2064508) (lf 1237015) (lf 1237015)) (lf 483355) (lf 139103053766869) (lf 17114816731)) (node (lf 14966595739) (lf 55531042021381) (lf 194620404039779) (lf 3350935)) (node (lf 11745419399) (lf 13893165199) (lf 16712081641) (lf 3195211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25161c8852708f9 0x251e46985e711a9 0x11fa4a4c6eb0e51 0x9040b6494b886e) (w 0x1c343478456929b 0xd441ab822e929f 0x2546347872886af 0x1c5e38d869d0e2d)) (q (w 0x1c6e36b854f0915 0x5d24a9c0d50269 0x16c24aac3d907aa 0x7722d5c5ab0d3e) (w 0x1c3b6876f0f62 0x1aac35a85d68b63 0x2566084813492af 0x18ba4adc6370e4d))) (q (q (w 0xf5c16481e703be 0x1cca230c6b708c2 0xe324aec6a90d5e 0x119c235861b005e) (w 0x111436286fb0e22 0x258634882d292bf 0x258e2a2853b0771 0x3a4b2c69708fd)) (q (w 0x11ac017896781ce 0x1a84234496988ce 0xa94169446988e2 0x25ae37c871088e3) (w 0x10dc22c496d8d8a 0x25c636b848e92df 0x45c00749738236 0x1234354849292eb)))) (q (q (q (w 0x99416d820e891b 0x124e42787be85b7 0x1efe35d873f12d5 0x25ae49281c711d9) (w 0xd3e1a78355045d 0x23d24bbc57d0b85 0x129644288fd094a 0x25e637c87450e29)) (q (w 0x25ee3a5873f11d9 0x25ec4a1875711dd 0x25f642c87fe92f7 0x1c52421c84f1085) (w 0x1b1c4bc497f8df2 0x260e35d86e69303 0x4fa4c2c6bf0dcd 0xd9c11749878382))) (q (q (w 0x23d425188f09313 0x263639f86e69317 0x23ca4c7c5e70ce5 0x1cda4c8c8f5093e) (w 0xb9c463499386b2 0xb94441499585e6 0x1c924cbc9951102 0x1a3c39249998dd6)) (q (w 0x220a4cec47d1337 0x116a4cfc2ef05d6 0x1bac39349a1886e 0x269637c87129347) (w 0x1bac4d3c33f0e51 0x26ae10380529353 0x247a4d6c74312fd 0x3cc45049af8bca))))) (q (q (q (q (w 0xa3c11749b19132 0x26d615282c69367 0x95612c825505a1 0x1c624dbc33706e5) (w 0x24024dcc4cd0c06 0x26f647f89bb8e7e 0x1e724dfc61b0e2d 0x1ac4389477b8ef6)) (q (w 0x1b14486479d8d46 0xbcc45949c18d76 0x1b1445b49c385de 0x20c440249c58d8e) (w 0x271e11483b10f9a 0x22d24e4c653045d 0x3a400746c18d82 0xfac1f8899c9397))) (q (q (w 0x2676266871487d7 0x1f3e114877f0f9d 0x6524e6c44308d5 0x1b1c38a49cf86b2) (w 0x274e37e822e93a3 0x4fa4b9c55312e5 0x21543cc49d5836a 0x3b407788b68f33)) (q (w 0x18dc39540ed9362 0x1454362846a9363 0x140428983b893af 0x1e7e3bf879e93b3) (w 0x1c5a4edc6a10e29 0x277e28b89dd8c42 0xae44f0c1490179 0x8ba4f2c0e713c7)))) (q (q (q (w 0x1adc237435d86ba 0x150424649e78592 0x27ae378872893d3 0x15ba4f6c6fb0995) (w 0x140c1dc49ef8a16 0x27ce34b845a93e3 0x27423e6c7cd0451 0x5340c749f58a1e)) (q (w 0x27e61ea83b893ef 0x54622681510995 0x113631182930d15 0x273e0e38547139d) (w 0x23ca4fdc95108fd 0xbd446e49fd873a 0x25a64ec896893ff 0x2322500c5531201))) (q (q (w 0x3ec4e54a0385d2 0xcfc16849cb916a 0x3ac070800e940b 0x1c0e38186b8940f) (w 0x19141d8897d1091 0x1a444d34a098682 0x14a4506ca051417 0x284637c8732941f)) (q (w 0x18c2509c8550ee5 0x28562d385ad0486 0xec40038a131001 0x285e42a88009427) (w 0x132a50cc52908f9 0xdca50dc14d0a06 0x189c2d44a1d867e 0x288634a82d0943f)))))) (q (q (q (q (q (w 0x27c2511c2a505a1 0xc241b44a258a2e 0x1df21b4c195031e 0x1a4c2cc477d8efe) (w 0x394007477f88ae 0xadc35c4a2781ea 0x115c1bb85a69453 0x28b621b847c9457)) (q (w 0x288a517c6eb0e19 0x1bec35c4a31867e 0x137c06c84589467 0x28de25486e6946b) (w 0x158a51cc5530e65 0xfec1d34a3b8352 0x28fe35e86e6947b 0x290602885531479))) (q (q (w 0x290e468860511a9 0x291647483211181 0x16a445e832111c9 0x137438686030c0a) (w 0x292619088c6948f 0x1a0c1f986250771 0x291c52246258d12 0xbd410882130c4a)) (q (w 0x1c04132822f05e2 0x1cec34e86e90dfe 0x173c3688a410e66 0x1a02520c5d10ba6) (w 0x1cca522c689047e 0x12643734485890a 0xc8446f4a478d7e 0xbc417a8a47116e)))) (q (q (q (w 0xbc419088b89497 0xfec39d835911c2 0x292e0288a4b074e 0x2374526c3211169) (w 0xd64528c2f1149f 0x1441d383fb0e76 0x173c2e98a4b08e6 0x29143194a4b8da2)) (q (w 0x29045254a538d02 0x292e380822e9483 0xbd445c8a3111c1 0x8140f888cd05e2) (w 0x4242414a55923a 0x232252cc52914af 0x295c4634a5b941e 0x24042948a5b14af))) (q (q (w 0x295410282f514b7 0x237a52ac1f1071e 0xbd446588b71462 0x24440f8820505e2) (w 0x173c3688a55148e 0x159252aca41110a 0x1a0c4604a5d882e 0x226252fc6030c0a)) (q (w 0x297c5174a61819e 0x173c1788213118a 0x1c3252fc4dd0ba6 0x8442d48a638c06) (w 0x231445e86eb0d7a 0x297c26e85d10b9e 0x7c451888dc8423 0x299619088ee94bf))))) (q (q (q (q (w 0xbd4178821114be 0x8a2108c2051192 0x1dcc3ba87c98f92 0x1dcc0034a5f800e) (w 0x1af42d347738eea 0xb1c34b84588eeb 0x99412f837494cf 0x29a60a5819084cb)) (q (w 0x29ae47b860511f5 0x846520821114a9 0x214a381c4490e05 0xbc445a4a418f9e) (w 0x1c32536c32114ab 0x8144644a6f878a 0x29ce10288b094e3 0x8ba53ac0bf08b9))) (q (q (w 0xcdc3934a778402 0x29ee06a89b494f3 0x13743758a630ee9 0x22d406a845c94fb) (w 0x29f653e837709ba 0x1c3253fc37f11ed 0x23dc47d8a818c0a 0x237426e87610dd6)) (q (w 0x29b42e885cf14fa 0xe2a2e8c211110a 0xbc42e8476187ae 0x29f619088dc94db) (w 0x293c541c74b1201 0x29b61088a6d05e2 0x1744480874b11b9 0x174610882bf0642)))) (q (q (q (w 0x1d2e22c868f0e19 0x1662542c20511b5 0x20041d84a878d1a 0x1be424286e69003) (w 0x240447f84858d76 0x2a2e0a684ca9513 0x2a22546c6ff0a9a 0x26f42e985cf0da2)) (q (w 0x18ae31585a8937b 0xb1a544c0cf113d 0x1d4c47d4a8f81aa 0x298606a8a609523) (w 0x16a05cc0b90579 0x1c3b6876f0f02 0x7c451888b49527 0x2a5610288c911ba))) (q (q (w 0xee254bc41710d5 0xbc454a4a998a96 0x26f653689bd05ea 0xc3a536c06f02ed) (w 0x18a42d44a958296 0x6a40cf889c9537 0x2a7e3488728953b 0x1db63b7876d000d)) (q (w 0x6423b7c20511b1 0x137c22c4aa18292 0x6a44ac876e9547 0x246c17888c301aa) (w 0x23b23b7c885137a 0x1dbe3b78aa585ea 0x158a553c4df0ac5 0x4242404aa9833e))))))) (q (q (q (q (q (q (w 0x2ab62948a2c9557 0x25ba557c0ff0905 0x2aaa558c4dd01aa 0xe3c4648ab3886e) (w 0xbc445c4ab5840a 0x26f43b78ab50ba2 0xddc22b45d1910a 0xe3c2948a568edf)) (q (w 0x2384383897b110a 0x8142e88757137a 0x295e51888cc92f7 0x1cfc5424ab5840a) (w 0x286406a81a912b2 0xee2542c38f086e 0x2ad448e4ab7829a 0x2a1639f81f1150a))) (q (q (w 0x22e44628a0f14e5 0x25ec54282f103e2 0x22144de85d10e7e 0x283e37c873492f7) (w 0x992539c33705ad 0x25ec51b42658372 0x11444de85d10d76 0x17462e785570da2)) (q (w 0xe9c1fd8a1114b5 0x7c41028473071e 0x1b4444285d300a2 0xa94502891092f7) (w 0x232c25488b7090a 0x174c0f8855711be 0xbc410285d10dce 0x121635d85cf0da2)))) (q (q (q (w 0xa945088a051239 0xe9c46688b907f6 0x7c4242849911c2 0x1b9c4bd85d300a2) (w 0x173c36882f1040a 0xa9416a44858d76 0x121617a84848b9f 0x22e22e8c5d111e1)) (q (w 0x14a40f888e114ae 0x247627f83b89173 0x25ee236846b07aa 0x119c4dec5111239) (w 0x25ec059800f005e 0xe7424c8443091e 0x22e435d80510da2 0x22e610285210eae))) (q (q (w 0x7c445c8a0d1191 0x8142e8875711ba 0xbc424289bb090a 0x22e6223800e890b) (w 0x25ee240869705a9 0x12024ddc3890b59 0xd9439e4a0d8d2e 0x295e068813a946f)) (q (w 0x14417a89691139 0xcb455249698d7e 0x25a6221849912d2 0x28c452dc32111b1) (w 0x12141ce81f112d2 0x1441d345d18ba2 0x2a160a4817092d3 0x174452c89fd12d1))))) (q (q (q (q (w 0x1746464838f110a 0x1e824b4c0730141 0x4244bd47a190ae 0x2ad619088fe954b) (w 0x174454188dd090a 0x278607389e08ba3 0x1cf24f2c44713c9 0x174445a4a8386be)) (q (w 0x23fa2e8c2f1040a 0x84624285d10422 0x26c05180750859 0xbdc10844858392) (w 0x174628a846a8423 0x5c255cc75711b9 0x29043224abb829a 0x2afe221848e957b))) (q (q (w 0xc36186830b0d71 0x20a2244c4891479 0x14d44bec3b112fa 0x2a0e3808a82947b) (w 0x6540c883ff156d 0xf5c2d44ac192c6 0x2b161f985709587 0x2b1e34483d30d05)) (q (w 0x170a254c39d0951 0x226a564c4810d26 0x13ac4b74acb819e 0x2240514acd819e) (w 0x2b4631b8724959f 0x176a569c4eb08b1 0x2b5636885ef0b02 0x122a56bc07302ed)))) (q (q (q (w 0x14dc2454ad98a7a 0x48c0074adb8892 0x2b7632588c08247 0x198256fc5470e6d) (w 0x190c4e34ae187fa 0x1a4c2e34ae38c82 0x2b9e2c085d695cb 0x15da574c68d0b85)) (q (w 0x14f42bb4aeb8a82 0x2241374aed8842 0x2b96572848095df 0x5c255fc497157d) (w 0x186c3894af18296 0x2bd602585da95e7 0x15e257bc08f0329 0xf7403f4af987a6))) (q (q (w 0x1df63be800680ff 0xd7257dc0890329 0x1084344435d86c6 0x2bf62be85c486c7) (w 0x171a57fc6370cdd 0x292c39a4b018afa 0x2c16283846a9607 0x1752569c0d915a5)) (q (w 0x194c5254b078b02 0x227a584c73b0e6e 0x2c3647f8b0b864e 0xe0c1d88a170fdd) (w 0x2c3e302860b142f 0x292c117835f0e6d 0x1ce4352873a9623 0x1cee3698a468e73)))))) (q (q (q (q (q (w 0x287a05cc30b0171 0x1b0c54d430b8d86 0x26ee36489ba943f 0xfaa523c1bb1581) (w 0x1de400343eb8a5e 0x1dc63b880068ef3 0x8a2003c777000d 0x1f1c11447778f8a)) (q (w 0x8a63e582288f8b 0xec2157c7d9055d 0x1ffc1d847c78ffa 0x1f6640183b08f97) (w 0xec23fec8050761 0x206c22043b1900e 0x200e40b84408fff 0x1102402c8190881))) (q (q (w 0x20542204807903a 0x205641b857e8883 0x15fa40bc83b0afd 0x20e42bf4819906a) (w 0x206e42d86f68aff 0x1bda40ec85f0ded 0x215c3dc46f790ba 0x1dde42b87768f73)) (q (w 0x11023e3c8570f8d 0x21643d9444190ae 0x20d642c88408f67 0x1f123b8c8590ee1) (w 0x21643e547c590b2 0x206642c88188f97 0x1e423c2c8550f09 0x21543da479190aa)))) (q (q (q (w 0x1ef642a87bc8f6b 0x1fda3f7c8550fdd 0x215441e47f790aa 0x200e42a8802906f) (w 0x213240ac8551029 0x213c4074839909e 0x1e4278006901f 0x1f62114c84f0451)) (q (w 0x20c43c347d9909e 0x1e2e418878a8f0f 0x1eb23d2c8310f49 0x20c43f847ad9062) (w 0x1fe641887f88fe3 0x2092408c8311021 0x20c441748259062 0x1de64188778905f))) (q (q (w 0x1ffa3fec8310ff9 0x1fac3f447ff9062 0x1e363f5878c8fd3 0x1f0a3d3c7eb0f4d) (w 0x1fac3c447c38fd6 0x1e563f587948f13 0x1eba3f0c7eb0fc1 0xed44af47af8fd6)) (q (w 0x118635084608fd7 0x22b2418c695058d 0x176a41dc31f0642 0x2106102883d8dba) (w 0x213629c85430771 0x11ac427c6af0e29 0x271a42ac5070d8a 0x166c2ce8235078a))))) (q (q (q (q (w 0x17d4325868290af 0x216e13d837290b3 0x217646085e91179 0x217e46885e911a9) (w 0x242a4afc5e911ed 0x24ca54dc9070bd2 0x15ba560c5e50bd2 0x1b144bf4b138842)) (q (w 0x1c9a58bc507162b 0x1ab437485df0c6a 0x2c6e3f683809633 0x2c762cd868d0e19) (w 0x2c7e21d84391425 0x1c5c38a823f13a5 0x2c8637c873693a7 0xa2614a8289045d))) (q (q (w 0x177a14ac1010ee5 0x14944f54b238cc2 0x102c20883b093d7 0x2c9e30383b0964b) (w 0x2c94594c6f10e49 0x2cb6303866c9657 0x19d2594c5251651 0x2a524dcc5671372)) (q (w 0xaac52f4b2f8566 0x152c2248a1a9663 0x48405e4a1b8df6 0x52415a8b338896) (w 0x1c3cd4b3581ca 0x186259cc113166f 0x117259dc7fd108a 0xab41694b3d878a)))) (q (q (q (w 0x158a5a0c101167f 0x2d162678b438a4a 0x11725a3c6d71641 0x15241dc4b498046) (w 0x2d3634b82d29697 0x1f725a7c6fd0e29 0xcd619a8b518452 0x1d142a98359168d)) (q (w 0x1e4e003879296a7 0x22725a1c4d31685 0x11aa5aac869036e 0x2d5e363851501f2) (w 0x11aa5acc3db0e29 0x154454c4b5b81f6 0x2d7606087789533 0x2d7e2be86370b85))) (q (q (w 0x2c825b0c69105a1 0xd641ba4b638e8a 0x20c039809a96cb 0x2da6208856696cf) (w 0xa525b5c3ed0cd9 0x18dc3364295820a 0x2dbe26e856696db 0x2dc63bb87db0661)) (q (w 0x137458e4b738602 0x8a43f24b1d8c0a 0xbec5bbc34b16eb 0x2dce5b9870c96f3) (w 0xe325bdc33706e9 0x2dfe1ec8b7d8056 0x1b3407c817708de 0x2e0e36b873c9703)))))))) (q (q (q (q (q (q (q (w 0x2e160908127001d 0x1c9a091c12b0245 0x1caa095c24d04a2 0x185a5c3c24d04a2) (w 0xf045c4c7c7107e 0x8d45c44b8b846a 0x92c5b0812a9713 0x1d3c5b24b61849a)) (q (w 0x10743e3880896cb 0x185e11a86169013 0x2842577c36115dd 0xd945904b8d8e82) (w 0x93412582d6971f 0x18441bc877e9723 0x37e3c980de8eff 0x23ba3c9c1b916c9))) (q (q (w 0x10c2e34b658aa6 0x9441258afc9727 0x2e5e2be859a972b 0x116422e8379163d) (w 0xf9c1f685c29733 0x2e4e0208b929737 0x250a30bc3c10c2d 0x192c3444b9d8aa6)) (q (w 0x2e862be8598973f 0x2e8e1d783ad0839 0x2364463875b11a9 0xf0c1e485a0974b) (w 0x31406084f4974f 0x20043ec87731046 0xb2435887149753 0x2e261e48b889757)))) (q (q (q (w 0x2eb619d86f30e51 0x2ebe3a0874511d1 0x2ebc477875b127d 0x23b43a789429763) (w 0x2eaa5d8cbb1127a 0x192c39c4bab8d8e 0x2ed62be8b929767 0x1c925dbc44308dd)) (q (w 0x2ee6295856507ca 0x3a5ddc58d0d31 0x2bc22c4bbd8062 0x192c3b54bbf818a) (w 0x11ba5e0c7370e7a 0x1ca25e1c44301f2 0x4a41704bc5866e 0xe3c290848c978f))) (q (q (w 0x250c5ce89929793 0x2f2e29587289327 0x28425e6c6f30e4d 0x188c4d24bcf8ca2) (w 0x29e25e9c6c717a3 0xe742034a798c6a 0x154404584250c9a 0x218c28a887897ab)) (q (w 0x2f5e3a0897e90f3 0xf044a74bd98d8e 0xa5c1ba4bdb877a 0x1d3c1ac81b91612) (w 0x1cc311824697bb 0x2f861928a5e97bf 0x175a5f1c34106e5 0x2f4a5f2c64f0412))))) (q (q (q (q (w 0x1f941a64be78e82 0x2fae356873c97d3 0x1d045e9835d0e6d 0x110c24a4bed8df2) (w 0x2fc65d689c697df 0x1c625f9c43908ad 0x282c1694bf58dfa 0xa2c1ab8b029417)) (q (w 0x1ce2581c74f052e 0x1bec1dc4bf786b2 0xa840e1837497f3 0x2fee31a87248543) (w 0x1c325fec7fb0731 0x158a5ffc4570b22 0x9ac5884c0187c6 0x2f4e5e98b471422))) (q (q (w 0x300e11786230e25 0x27e623589f908d9 0x1ff2602c3671611 0x2002603c52b0a4a) (w 0x14d2604c52b0a4a 0x1acc24a45358966 0x110c24c846a9817 0x303e39f89a4981b)) (q (w 0x159a608c4dd0ac5 0xa2c1174c138826 0x1acc2ed4297852e 0x1bb43864c15892a) (w 0x282e19f8a0a982f 0x284460cc26b0cbd 0x2d646074b47968e 0x306e225800e981f)))) (q (q (q (w 0x25b260ec65114a5 0x28260fc6210a22 0x1cd2610c28d0112 0x26a611c65306ce) (w 0x1d1c3734c258106 0xfdc3304c278d9e 0x30ae17188d09853 0x1a62616cb9506e5)) (q (w 0xa1c1174c2f8972 0xf5c1c64c318526 0x2e6e5cd85649867 0x211261ac0450731) (w 0x30de30a83830fe2 0x30e622c823b0042 0x18463088379129d 0x88a600cc010acd))) (q (q (w 0x7d41684c3b841e 0x7dc16a4c3d867a 0x1f243bc8295187f 0xf842e14c418f9a) (w 0x3a5cdcb9b07ca 0x31160308c4380ca 0x282623c2a30d31 0x122a012c0a3004a)) (q (w 0x34c22e4c498a92 0xff41d44c4b86fe 0xee2627c5cd189b 0x119c2828c5189f2) (w 0x1226027848898a7 0x147628f83b50a39 0x147e003879b021d 0x283a3cdc6371331)))))) (q (q (q (q (q (w 0x141c2344c558db2 0x316630d871098af 0x2c0e36a864b1605 0x16aa62dc04b0751) (w 0x12457a4c5d8c06 0x123c1fd83a88093 0x2ffe3758bfe95eb 0x317e3b687ed0705)) (q (w 0x16a2630c6290e31 0x175a631c61f03da 0x16a2632c5d50422 0x16043ba4c678b02) (w 0x110c2484c698bde 0x31b628a897898d7 0x1b442f7858118c9 0x31c631e872498df))) (q (q (w 0x26a639c6030cd9 0x125c4e640298052 0x31d62838716939b 0x166a63bc27b0ce5) (w 0x2cc263cc57d0bc6 0xb5c1698b4103ea 0x12cc25c84589663 0x31f62c086b898f7)) (q (w 0xbc2354c7f8d7a 0x320e35f8c8188ce 0x67c642c0cd0269 0x32260d48134990f) (w 0x322e06784df08b9 0x652646c6530e71 0x324639c8c8f84da 0x1cca40dc2291035)))) (q (q (q (w 0x25ca649c6d50c96 0x2b1264ac4430936 0x150c39c4ac58a7a 0x326636d8490992f) (w 0x1ce22d2c5a508dd 0x1c6264dc6510aaa 0x269264ec6c50a2a 0x32863148c9f8d86)) (q (w 0x27d2651c7b503b9 0x1b145824ca58df2 0x32a63138718994f 0x1242611c6f91845) (w 0x123a655c48f07f6 0x1b9a656c6d30932 0xf542364caf8da2 0xe7438d446d88d6))) (q (q (w 0x1b442f986e69963 0x32d62f78cae9967 0x32de245804f091d 0x123265cc3d70c5d) (w 0x32da65dc127073e 0x32f636984430932 0x175410584010cc1 0x49c24a4cbf8bb6)) (q (w 0x12743af86e69983 0x186c2d44cc38da6 0x331e0dd8572998b 0x30663998c190e6d) (w 0x1252664c1a714b9 0x3bc2e84ccb873e 0x1746221849b0d8a 0xb224edc6af13b5))))) (q (q (q (q (w 0x1b0c62c4ccd843a 0x333e3018c9c98b3 0x334635286af196d 0x1a6257ccaf90e2d) (w 0x18dc4d14cd3854a 0x335e14e868a99ab 0x27b266cc5810b59 0x1b0c5794cdb8a6e)) (q (w 0x31b63628c6c95e7 0x337629c86ff0995 0x337e1fa83f70e71 0xf4c23386af0e21) (w 0xb4a670c6c5079e 0x424671c2a5067e 0x339e375869899cb 0x292674c449196d))) (q (q (w 0x1a0a675c42b00ea 0x1d046114ced87ee 0x2f4e3a08bd29847 0x1a2232ac6550d05) (w 0xea42454cef8ca2 0x33ce26e845699e3 0x152e224854b091d 0x1c6467ac6030ce9)) (q (w 0x33e63ac89be99ef 0x1be430d87410e21 0x95c3234cfb8d86 0x28de36c8a3699fb) (w 0x33fe28386c508cd 0x25b6283874312d9 0x2f3a680c4cd0e31 0xd941704bcf8a86)))) (q (q (q (w 0x341635b8d038db2 0x1d341d984211839 0x341e4b282d4983b 0x306a597c35f165d) (w 0x1b6c246848f0746 0xe8c04189aa9837 0x98e13186609357 0x12024d9c2831365)) (q (w 0x1b542ea4d09886e 0xf2425983b09a17 0x28a636e8a289a1b 0x343e1a18345138d) (w 0x7e24c2c4a11309 0x34462e185c704ae 0x8ba689c5811081 0x36c3be4bf597ea))) (q (q (w 0x112466d4d158192 0x1d0c56f4cdb89f6 0x31561ae8c549a2f 0x3466084896505a5) (w 0x312636b84491891 0x88a4eac11713a9 0x346e03281e10522 0x26ca689c5f11a25)) (q (w 0x1ab40dc8375152a 0x328c3e44d1d8d6a 0x9b4202865e9947 0xb5402284809a3f) (w 0xf841cd4d21821a 0xcfc29489fa9a47 0x349e3fe86f69a4b 0x11fa694c6ed0d31))))))) (q (q (q (q (q (q (w 0x2b9a695c73d0a42 0x1fdc4254ae78412 0x266e4cd847e9a5b 0x283a697c1ed143d) (w 0x26e2698c64b0daa 0x34ce13d84170356 0x15824d5c0611355 0x1abc24a4d35899a)) (q (w 0x14a43924d378e7a 0x13744b74d398dd6 0x34f636a87369a77 0xe9a69fc19b0275) (w 0x350642085d707fa 0x18ba6a1c4cd0edd 0x2da26a2c3dd048a 0x1e245924b6989b6))) (q (q (w 0x1abc2374d4780b6 0x2b3e1428ace9a93 0xfd42bc4d4b80d2 0x353e37886989a9b) (w 0x28ea6a8c3bf09e9 0x1a3c50c4a3b8a52 0x2b9a6a9cbb907c2 0xadc54a4ae78dba)) (q (w 0x35562048564952b 0x1c5a6abc0310715 0x109c3454d598c46 0x142c57c4d5b8c42) (w 0x1b1424b8b0495f3 0xf641c64b058886 0x11a43648b7e9abb 0x185a5bfc46b02ee)))) (q (q (q (w 0x1afc60646178cd6 0x32b62218cac981b 0x34c2650c7451941 0x1d6c4ef4d318e82) (w 0x2f0e3668bc29abf 0x2bf2580c5e51601 0x17945da4d618bca 0x31963688c649ac7)) (q (w 0x31fa670c3d119c1 0x1b345ad4c7f8da2 0x26ae09389aa96b7 0x2d7a3f5c4ff0fd5) (w 0x17945cb4b5f8bc6 0x19ae3358b8a972f 0x303a308c4e70c21 0x1d0c58b4b8b8df2))) (q (q (w 0x2fb636c8bec962f 0x2c625a3c6d7168d 0x1b1c6014b198d4a 0x2f0636a8bc09807) (w 0x10c621983b30861 0x10ce2ec86a70bb9 0x1dfa2ecc73f1715 0x139c5ed45dd89ce)) (q (w 0x2e2e36b8bd28eff 0x2f4e26784db0761 0x26fa5aec0cb16b9 0x1abc2d24bdb8a1e) (w 0x145438a87171756 0xc461945a581f2 0x2eac38b86af08de 0x1b1428a80f913a2))))) (q (q (q (q (w 0x303e09488c68063 0x1c5c6b2cd4502ed 0x35a60ec82c69acf 0x1a2a6b5c7431421) (w 0x211214cc6230532 0xf5c38b4d6d9022 0x10fc08184809adf 0x35ce25585729ae3)) (q (w 0xb425c7c6d9171d 0x17126bac2fb05fa 0x2886128824d1442 0x4da6bbc063001d) (w 0x1d1469e4d798212 0x1b6435c4d3d8df2 0x142c1dc4d7b8df2 0x11fa6bfc4fb1afb))) (q (q (w 0xe445094d818206 0x252c23e81031b07 0x1f2c41485329b0b 0x362630385989b0f) (w 0x362e36b84490929 0x363608582ad05a9 0x363e2738a6f08ad 0x116422b802117c1)) (q (w 0x364e12b86489b23 0x36563b6878f01b9 0x365e2aa854d0771 0x14a6ccc95f11f5) (w 0x196439e43a5874a 0x367620b88fa9b37 0x28426a6cd4d0ae5 0x4346ca4d9f8e7e)))) (q (q (q (w 0x1c626d0c1090216 0x14fc24a4da38a1e 0x14342ba4da58dae 0x95c3394da7884e) (w 0x1a3c6384da98496 0x19cc11a8b3a98e3 0x12e44024dab8cda 0xb4402081108973)) (q (w 0x18244e34dad85a6 0x36be2ce859b078a 0x36c6378852d0e49 0xe6a6d9c9610e4d) (w 0xdec22d4db58ff6 0x14b429789c69b6f 0x10a421183b89b73 0x36ee3a18b8e8853))) (q (q (w 0x36f62b283bf0ac5 0x260e36987531305 0x36fe3bc87c103f5 0x370646885e511a5) (w 0x208a6e1c2e711b1 0x371e6a88dc58fb2 0x37263bc87c103f1 0x160410285f10bad)) (q (w 0x373605a84ca9b97 0x7e26e7cd150761 0x367a6e8c7c90f7a 0x14bc3954d9f8d9e) (w 0x2e6425b8d269ba7 0x14a43954d278d32 0x375e1b5899e9bab 0x21f2260c4c10771)))))) (q (q (q (q (q (w 0xd145114dd998da 0x5fc0bb4ddb83ea 0xf546b7417f82ea 0x1c5c37d851a9adf) (w 0x334450451b8e26 0x9140bb4ddd81aa 0x378653b84329bbf 0x288a6f1c23f06e9)) (q (w 0x343c4e389a304ae 0xcac18c84e709aa 0x1c941f1866c9bcb 0xe8c2ed4de78c7a) (w 0x37ae36d8de9840e 0x20026f6c0a71b29 0x19126f7c5270a46 0xd7439e4df184a2))) (q (q (w 0x1b3407d846e9be7 0xa9408482d281f7 0x37de36e8dca9beb 0xe6a6fcc5ed0bad) (w 0x33026fdc8010fee 0x95c0fd4cc18746 0x37fe1d385de9bfb 0x271a700c0d5026d)) (q (w 0x1b5439a4e038c1a 0x381e1c784329c0b 0x36d2704c1091a0d 0xe3c5574db58efa) (w 0x1b742ef8aaf85c2 0xb5434b8aaa9c17 0x383e21f86989c1b 0x159a708c10b08fd)))) (q (q (q (w 0x2d40074e13899a 0x14a40848a0a816b 0x385e1f18a129c2b 0x135e26b84e91001) (w 0x2aaa70cca9f05a1 0x32025a6c109169a 0x386e28386c50886 0x387611b823b0b35)) (q (w 0x387e188831d0f9d 0x2b961ca810d15c9 0x1c32710c1a906e5 0x4fa711c6ed09aa) (w 0x271a248c49118b6 0xcfc3954c5b8c76 0x389e19f8cd49c4b 0x271a714c4d115c5))) (q (q (w 0xea2715c6090c0e 0x30c6204e2d809a 0x1f22718c0d11c5f 0x3446b44e33852a) (w 0x14ac32087249c6b 0xb1c06883809c6f 0x125c2b84381951e 0x2fca71cc5090a82)) (q (w 0x47c4f04e3b89aa 0x2f324f0c4470572 0x95c3e74e3d8676 0x1bb4259870c9c7f) (w 0x252c097896e9c83 0x15942688b249c87 0x41c3be4e458ac6 0xf0430c4e478206))))) (q (q (q (q (w 0x392e11989c69c93 0x19b2726c1870135 0x2682727c673046a 0x13945544e5186ee) (w 0xec01c8e0c9ca7 0x12b44eb4e0d8212 0x395e2668d729cab 0x1eea182c3050289)) (q (w 0xefc33a4e598f8a 0x1c341df866c9cb7 0x18143364e5d8c16 0x39860948abe9cbf) (w 0x398272cce5903f5 0xcec3e64e618dbe 0x2ba44ad4e638682 0x39966b18d0895d3))) (q (q (w 0xec2733c4371b1d 0x143c38b4e6987d2 0x7c416b4e6b8eba 0x39be01581769cdb) (w 0x2b44738c68d0b89 0x148c4e34e738c6e 0x304e2708c129ceb 0x1712572c1f715c9)) (q (w 0x36b273bc25304b6 0x1b0c2d44b37966e 0x275625389d49cf3 0x19ca73dc0db0ee5) (w 0x216a73ec3ed07c6 0x10c6f64e7f834a 0x36ee2a38dba9d03 0x1df2741c16106e5)))) (q (q (q (w 0x1d0c5904e85821a 0x1df41ca84809d0f 0x182c33a4e899c8e 0x398c6e94e8b8efe) (w 0x226c68188ae9d1b 0x1de418a87cc9d1f 0x1a62748c0c501a6 0xfa44cc4e93896e)) (q (w 0x3a5e297847d1d2b 0x13ca732c3951cc9 0x13ca411c7d91046 0x11f47238c7b104e) (w 0x116422d83c30902 0xebc2794e99886e 0x3a76691847c9d37 0x200274fc3651a61))) (q (q (w 0x36f42b183e1099e 0x3a8621b856508fa 0x3a8e1d8837908ad 0x23ba752c33d1661) (w 0x3a9e47188c71b76 0x3aa627e850d0771 0x3a6440f83e70f8d 0x116c1e18c7b09e6)) (q (w 0x2f4a74cc43708b2 0x149c09a8eab9c8e 0x3ab621b84590ab6 0xab40cd83050161) (w 0x1e243be805b1682 0xdfc70683b10f4e 0x25646bc8c7b0786 0x2aac1f3845908b6))))))))) (q (q (q (q (q (q (q (q (w 0x3abe084894b086e 0x73c3ae850f1ae5 0x34f61ac8d3c9d63 0x1a625edc75917b5) (w 0x16fc34c4eb38b7a 0x3ade19f87269d6b 0x285a75cc01918bd 0x120409b83e70032)) (q (w 0x3af600c813a9d77 0x116c22c8ead0ab6 0x31ec75d4ead886e 0x116422d83c31296) (w 0x170416b4ebb886e 0x1a446c74ebf9b66 0x22ec6dd88c49d83 0xcca761c8b11186))) (q (q (w 0x1de41574b5196a2 0x1bac73383b0855f 0x159a762c52d0a5e 0x12dc7344ec78352) (w 0x1de473187290e56 0xf0c1bf831d1c8e 0x3a62734c1070206 0x66c154857d19ce)) (q (w 0xec02d877d0736 0x1fdc2408137026a 0xec440087891c8e 0x31ec22c83c30a5e) (w 0x10dc06a845b06fe 0x3b263a88d7299cf 0x21f444a87431949 0x329643f888b112e)))) (q (q (q (w 0x35ca765cdbb1101 0x36ec4804ecd8e9a 0x16ec34c4ecf9192 0x12dc6d8839b1da3) (w 0x14e41dc4ed3875e 0x3b5e18086989dab 0x285c3cf8003021d 0x43e26783c317a6)) (q (w 0x21fa76cc3e91bf5 0x8342ed4dd79bae 0x226c3a189f49db7 0x2bea76ec6f9119e) (w 0x1d044e84edf86ce 0xec2770c6f91122 0x1cac39483e90de2 0x1bc41f488229dc7))) (q (q (w 0x1caa772c7290e56 0x18a42d74ee78c7e 0xcac1a287c89dd3 0x20c0294eeb9292) (w 0x1bcc17d87289ddb 0x3bc63fe857e9ddf 0x2002779c6d905c1 0x227a77ac4e709aa)) (q (w 0x3a6a77bc8f50a1e 0xf0c62f4e9b8756 0x207277cc45908b6 0x20277dc4b70602) (w 0xc1c34c425984b2 0x1a443864efd85a2 0x3c0657988c09dff 0x115c23e80211d01))))) (q (q (q (q (w 0x2c82740c4371296 0x235431486d906ba 0x1b0c37c8c590e22 0x1d0c3a089229e07) (w 0x2e3a783cf031e0b 0x3c26468892b0e82 0x5342028ca90771 0x6d40c881950e7a)) (q (w 0x235445586d906ca 0x1b0c78187411122 0x2352654c6f91e12 0x3c0c3a088910232) (w 0x233a08ccf091952 0x6ec6b94ca9971e 0x1d643ad88e29e07 0x3c2e758887c9e13))) (q (q (w 0x396a786c3c50ce9 0x249a72dc8230792 0x12cc72d4ca99952 0x3c341d84e5b9cfa) (w 0xd4c5b14f0d964a 0x23444728f0f8db2 0x3c4e3ae89269e23 0x3c563a2874311c5)) (q (w 0x3c4e78a8f1311dd 0x222a78acb8f118d 0x42c0584f0b9e16 0x38163258e049e2f) (w 0x1b542c0864b1bf1 0x1b641a987369bf3 0x3c666b9888a86a7 0x14bc4928f131951)))) (q (q (q (w 0x1eda654c5210a4e 0xd4a3dbc3830fe2 0x231445888b30df2 0x3c4e35685a68fe3) (w 0x3c6e467875911a9 0x231445987450fe1 0x3c7639086988fe3 0x3c7e36a86591ad5)) (q (w 0x1a6259fc10b167d 0xaac77e4f218556 0x231469e88be9dfb 0xaac76b4d3d9166) (w 0xb3616686989daf 0x3c82791c0a70a3d 0x8450b46ef8dde 0x6fc0e3888a9e43))) (q (q (w 0x3c9e1f38d869e4b 0xcc2794c33d0f99 0x1d3478c43319c3a 0x361a795c8971122) (w 0x34f44614f2d9a1e 0x1fc63f888c29e5f 0x1c641ee8ddf0c5d 0x225a6efc17717b2)) (q (w 0x2b7445f4ecb9d96 0x1be43638dde95bb 0xde474483b09bbf 0x312c22c8457018a) (w 0x6e44314f31886e 0x23ba5aacb550386 0xcc2799c8db05ca 0x1a643b682ab0fb6)))))) (q (q (q (q (q (w 0x237279ac57d072a 0xb944584f3785d6 0x265c7568f3981aa 0x34846e74f3b9e6e) (w 0x33cc69d82a506f2 0x373e21b889510fe 0x348434a82ab0661 0xec47988dfb0fc2)) (q (w 0x33c46185dd1a12 0x373c756810901aa 0xcc62918527086e 0x22cc44180d51d59) (w 0xcc679b83311e76 0x25ba2eec7011365 0xee26e7c9971e72 0x3cac6d3865109fa))) (q (q (w 0x14ca795c88b1122 0x18143368e4107c6 0x345443e88331e56 0x348431a845915a6) (w 0xd643a882a50e72 0x2254445887f1e4a 0x1b8421b847308a2 0x3cd456e4f2b8a42)) (q (w 0x1d4425d87391502 0x230c45d8d8706b2 0x33c062837907ce 0x116422b8aab01aa) (w 0x10dc6e78f2b1896 0xcc61988f370a42 0x220c56ec0d508b1 0x2b7444b4dcf9166)))) (q (q (q (w 0x373c1988f2b918a 0x3482198c4371e6e 0xf8c5b54dcf854a 0x2dae3028e411b0e) (w 0xcc646e82f30661 0x285a79acdcf1a29 0x5845b94f3996d2 0x3a2c336823304a2)) (q (w 0x15740108a17161e 0x71c45241619e72 0xa743c94b0f8372 0x6b413b87cc8f27) (w 0x1de478687ab0632 0x373c1958d150ee6 0x1e4c4488f39132e 0x36406d80c910fa))) (q (q (w 0x10dc44a887f19e6 0x1e4c0b088c096e7 0x34c06a88c319e6 0x149c2918b7314c2) (w 0x1a6c5884161886e 0x87c10c828f0b5a 0xd641ba8d1d0506 0xddc44581cf0ea2)) (q (w 0x10dc795888d08ae 0x148443f80d910fa 0xbac21b8f2b02c2 0x3174337428f8662) (w 0x18d4138821f0432 0x23041ac873906ea 0x73c22b83770f26 0x35445d88bd0ea2))))) (q (q (q (q (w 0x14840b0828f14c2 0x10dc1758f2b0662 0x6b20b0c2f312de 0x187c2d5428f84ee) (w 0x2372198c5fb03c6 0xa3c3e4416182c2 0xeb4299428f8f56 0x3cc469e4b738756)) (q (w 0x3a8a62ecdd705d6 0x3544408dcf1a2a 0x1be41a9843718ba 0x149c291896f0e8a) (w 0x298262ec52102c2 0x347622888bb1d62 0x1b842398dd705d6 0x3647854d3d8a42))) (q (q (w 0x11cc2288d3d01aa 0x31744b785210dc2 0xbac7954c5d82c2 0x317621b8c5d1a7b) (w 0x10444478271131d 0x1b5431a83751122 0x1ce40dc87931bde 0xd6443e877316c6)) (q (w 0x36406d80c91b9e 0xd4c21b8dd71102 0xd4e29087450df2 0x180c31a82710cdd) (w 0x6e4389873906ea 0x29843618f0106b2 0xd4c06a82eb117a 0x25bc3a286f90a42)))) (q (q (q (w 0x375a1a9c16118ba 0x263e2288f0b01b2 0xbac62ec0d51a39 0x11cc1a98459131e) (w 0x58429086e1086e 0x237417984371a7a 0xd4e1b38c8c82c3 0x359a4c7c5bd1dad)) (q (w 0x1a6c3618d6b0cf2 0x15d437c87150e2e 0xacc4e4873c8cf3 0x35444049c98d62) (w 0x39944474c8d9162 0x34f621b8f349a3b 0xa5409c8e0d0ee5 0x323469e887f018a))) (q (q (w 0x1dcc0868b909d47 0x3c0619e8b3f06e6 0xec2785c3250f99 0xef42ae8def1d46) (w 0x3a8e01085230a4e 0x3cc644a832110fd 0x115c4b78ea31d8e 0xc547854ea3886e)) (q (w 0x344279acf011e17 0xdbc59f4f399726 0x846f7879101ba 0xde447b4f3b8346) (w 0x296e52d88b09e7b 0x34f47808f0b1185 0x10dc22b802114b6 0x34f479d4f0192de))))))) (q (q (q (q (q (q (w 0x399c1b789609e17 0x230c7a0cda11e7f 0x2ad421b84570042 0x3c2c1738a5a9e87) (w 0x37bc1d887fd1e02 0xb9c09685230a4e 0x10dc22b896f05de 0x68c7a14f0182c2)) (q (w 0x296e1de856714b6 0x4e43be803b0901 0x10dc0d480c51c8e 0x220479d8f349e17) (w 0xec43fe8f0b112a 0x8429185271bde 0x3d0279dc43708ae 0x159c44a88810346))) (q (q (w 0xbbc79d83bd1d8e 0x10dc22b8021057e 0x3a8a79dc16112de 0x3a8e0b08f3b1e02) (w 0x34f4780c3711e19 0x3cec52d8ea29e1b 0x5844b7843708ae 0x3c2c1de83b094b7)) (q (w 0x10dc22b80211d8e 0xb8c52d4ea392de 0x148c7518f309d8f 0xb9c76381610a4e) (w 0x2aac4424a5b94b6 0x36447528db49d8f 0x120419283151c1a 0x2cc46da4d91886e)))) (q (q (q (w 0x4e41b782d7008a 0xcf416b4b319b22 0x36543c780450eee 0x1f3c40b4d9181ba) (w 0x1a6419e858b0b7e 0x36560548b3f1b1a 0x3cfc415882f1e69 0x841938da10a66)) (q (w 0x10dc22b83ad0756 0x10dc1f38ec69d4b 0x36545988d909e6b 0xc941938da10902) (w 0x3cd46c384bb1c82 0x8415f8a5b1192 0xc544b7843708ae 0x2322598c2ef02c2))) (q (q (w 0x296c0b08b311d4a 0x336252dc96f057e 0x296c47f4b318be2 0x7ea526c161149a) (w 0xb5419e8a5b8b7e 0x1f3266cc47b05a6 0x23fa6c8c311063a 0x36561718a4d949a)) (q (w 0x3a96092811f001d 0x3cd644580d51175 0x3cc479dc0d51169 0xb9c6ca816112de) (w 0x35f438a4a4d949a 0x1be436a8d6b0cae 0x148c7514d7d8e86 0x29cc56f4d958a4e))))) (q (q (q (q (w 0x22a46da86d5008a 0x1d0c4fa889e94e7 0x33c52686f911ea 0x22146ca843708b2) (w 0x16aa751c90102c2 0xee279fc5fb0c36 0x3a245394f418c4e 0xce437b869894e7)) (q (w 0x2a459f848119b2 0x2a606e8da1000a 0x285a66cc2ef1d45 0x3a8e0d18567077a) (w 0x6527a1c57d0b39 0x1b541af87391a3e 0x32427a2cb11045e 0x36544424c9186ce))) (q (q (w 0x224406a88c09e8f 0x21f406c887e9e93 0x1d0c7814f4b94c2 0x1b8423984510a1e) (w 0x3d1c79a8f4b0a42 0x58466c84591e56 0x18ba7a3ca4d086e 0x5dc38c807300ea)) (q (w 0x1b541b38d9a9e9b 0x8bc03b800e9b37 0x5dc0b8814b0292 0x5244ea800e9e9f) (w 0x6d40bb817100de 0x1ef469e80a893ab 0x37bc3fe83b10f22 0x2a62918527086e)))) (q (q (q (w 0x84383815b1e7a 0x4b421b845908ae 0x5845268f471192 0xec469e88b48f23) (w 0x336422c845706f2 0x3cf62918527086e 0x3cf445e831f114d 0x58466c88c90f22)) (q (w 0x23ec3a08af28f23 0x159c45a8f0d0df2 0x1c1c0ad80a9077a 0x10dc22c84570042) (w 0x23242918527025a 0x5845268cd91e8e 0x3a8c44c40a98f22 0xc7c44f4ea38042))) (q (q (w 0x16140548ea31e1b 0x115c29385230f22 0x10dc0b08cd908b2 0x7ec77e87c88153) (w 0x25dc13a82790b16 0xf8c1f68e7d0cda 0x95c337479187ce 0x1f2419e82751446)) (q (w 0x1a642c58311063a 0xa943c88d870976 0x23d477b86788f23 0x293429087911e0a) (w 0x2dcc3b9815b017e 0x1de43e08d3d1066 0x32422b80211b9e 0x23240da843708b2)))))) (q (q (q (q (q (w 0xe0c7a380a902c2 0x34f43f9883316e6 0x116422b8021116a 0x2324054843719b2) (w 0x1e4606c889e8153 0x11640548b73916a 0x1922054c43719b2 0x3d12751c66d04ea)) (q (w 0x7044524c919922 0x2a44804efd836a 0x3cf603d83b88153 0x5c40a5814d045e) (w 0x366c32b8a2502ee 0xb9c4424f458df2 0x218a6cacd951e8f 0xd727a8c1b5037a))) (q (q (w 0x3cd47a4850f1ab2 0x3c1459084591e96 0x21927a9c6d9086e 0x21fc73f8679039a) (w 0x21827aac7430a1e 0x19e40cc81cd10b6 0x2c8419b8f5501aa 0x3d2c79a850f0e86)) (q (w 0x1b647a9896f017e 0x3d5618e89c69ea7 0x14846ca82e71ea5 0x2a466c8a4d02c2) (w 0x29360a4800e82c3 0x2a40b082e71e55 0x2ea2054c43719b2 0x42406981391c1a)))) (q (q (q (w 0x336646c889502c3 0x58646381611105 0x22146cac0d31e15 0x133466c898102c2) (w 0x136c2ad84dd0966 0x586054852717a6 0x58266cc011001d 0x3ab444a416185de)) (q (w 0x3cae75688829e17 0xce4324898f05a1 0x180c3e7866d0556 0x26e438c827504f2) (w 0x3cac75688811dc2 0x3c2c37c86c71302 0x156426e84cd086e 0x1ff44288bd30ab6))) (q (q (w 0x2a426d84b30a4e 0x586171816105de 0x2acc428c2eb118d 0x1d41dc4981933e) (w 0x534035809710ce 0x4c40dd817102ee 0x133444088cf025e 0x2fc1f783e307be)) (q (w 0x12cc6c383e71a12 0x10dc76380a909ce 0x139c2598d8707ce 0x2aac43e41318152) (w 0x1e41dc498f9136 0xd9c57b4ee1801e 0x3b841dc807b045e 0x5dc0a58149029a))))) (q (q (q (q (w 0x20c1d24af782e2 0x219c2f88221042e 0x180c13d81e70b56 0x2dac3368e7d11a2) (w 0x3d40078ecd11aa 0x233c0dd8af701ca 0xf8c1ef85210dc2 0x116c1bb8ec707da)) (q (w 0x342407f898f0262 0x11446c383e71302 0x12cc266843708e6 0x396a098c0a909ce) (w 0x20e4744893d1d46 0x23b441688331d9a 0x11cc17585330376 0x225426685210dc2))) (q (q (w 0xefc1e488ad124a 0x34c06284b31046 0xf9c41183c308b6 0x4c446c88951566) (w 0x2a4259843708a2 0x22547938ab28263 0x4c427584e911b2 0x31ca098c0a90966)) (q (w 0x1c4446a83e307da 0x13a43a18bd91b0e 0x1be42598edd119e 0x2a426681310d8e) (w 0x3147448648874b 0x116c41c825101a6 0x20b4419866d1cb6 0x208c29983bf0786)))) (q (q (q (w 0x3c14559860307ce 0x56c4e88ca50e32 0x2a425984cd086e 0x1b1c37c870702c2) (w 0x34c0628a72905b 0x14cc1e1883308b6 0x4243a183e71046 0x10dc65288a51566)) (q (w 0x1be438380a90966 0x224463987109073 0x2acc4458bd90e86 0x361c1f383e307da) (w 0xe94416883909d2 0x1be405484b3099a 0xbbc0b081310d8e 0x1b2c0f38b308263))) (q (q (w 0x4c6171813082c3 0x12cc26e84e71b0d 0xe9655983e70152 0x26a098c1311169) (w 0x1d0c33c482d850a 0x20e602b81388cf3 0x24f605484dd11e9 0xafc6468ead1101)) (q (w 0x2cfc1828f169303 0xb1c22d80230ee6 0x10dc6e782a51a7a 0x18d463b43058f4e) (w 0x220c39e898f9122 0x6e437c874110c2 0x22545c78365036e 0x2182539c6d901aa)))))))) (q (q (q (q (q (q (q (w 0x6dc39e8741131e 0x220c37c8b8f06ca 0x29cc0dc8ead112a 0x260436c85590a42) (w 0x37bc2938bd3060a 0x2a425984df09b6 0x34746d548618262 0x1cf444886351e8a)) (q (w 0x2e3c1b286f90e82 0x2fc06a8d15112a 0x260436c85590a42 0x37bc2938bd3060a) (w 0x2a425984df09b6 0x36ba430c8610262 0x162c13a82c7054e 0x36ac33686730b2e))) (q (q (w 0x1d0431a88831122 0x2e3c1b2873d0e8a 0x116c75688950df2 0x1b642938521086e) (w 0x162c4308f4a8b17 0x37bc5e983051302 0x149c26f855909b6 0x4c415f80a90966)) (q (w 0x3abc0848eba8b17 0x3c1c1b88e5a90c3 0x64654891f0276 0x148474c882306fe) (w 0xf0c49284b3099a 0x2606430843708b6 0x26046c3831f1951 0x3cd422d83c310c2)))) (q (q (q (w 0x12cc21b858b1116 0x24f409882bf0152 0x1d0464988d28b17 0x1be408c88d51cca) (w 0x34cc76f88669303 0x234424086c301fe 0x366c4698e65072a 0xbcc46389811e9e)) (q (w 0x236444d81b50df2 0x2606019812d086e 0x19cc17d825b0699 0x26024c7c27b10b6) (w 0xc1405f8d1505ce 0x149c5e984db1002 0x24f42c584df0966 0x148405484cd0262))) (q (q (w 0x15f41888d2694e7 0x1dcc64982a911a6 0x46446a837f0e82 0x46646c86f908b6) (w 0x1b84239845113a9 0x275603480a9099a 0x1cc57bc14b045d 0x226a5b5c17702e2)) (q (w 0x4644c7886713aa 0x10dc29084cd14e6 0x1fa449e82f3118e 0x200418285590ab6) (w 0x4b42938bd309b6 0x12cc09884df0b16 0xa4404d49d58152 0x5ac1b3822f18e7))))) (q (q (q (q (w 0x20c0c781950296 0x384075800f022e 0x263c433806913aa 0x133429084370232) (w 0x29cc3f4855b0ab2 0xbcc463889b036a 0x136c4008305127a 0x162c096852717a6)) (q (w 0x4c405484b309be 0xcc50389808233 0x1334290889b0232 0x136c4008305127a) (w 0x137c2c5852717a6 0xb9c05484b30262 0xb9c46741198b16 0x116a4c0c1190b16))) (q (q (w 0x14cc1e188331a2a 0x20824c7c4b31b0e 0x263c74d8827060a 0xc1621b8dcf0966) (w 0xc7c4eac2f311c5 0x162c08c8981060a 0x46609880a9127a 0x226c46381bb1d91)) (q (w 0x23a4385866c8b17 0x361c1f683e305ca 0x6ec76685570966 0x1484370847308a2) (w 0x2a42738119099a 0x2606172889c927b 0x11cc228858b127a 0x2a426685210dc2)))) (q (q (q (w 0x162e09883210232 0xa9c04c82330665 0xb1c3f087af0366 0x8c00f88270276) (w 0xf8c1f78e9b0032 0x3a64000898f08b6 0x4c4054843701aa 0x225200fc1190aae)) (q (w 0x7f412e47af9d96 0xdbc18e87b90eee 0x207c15385c306e2 0x20c41f383ef07da) (w 0x208c279813b058e 0xf0c00c80230002 0x35422d801f1d32 0x12cc21b858b0f5e))) (q (q (w 0x4642ab81310152 0x25ac0e38ea6803f 0x1b5468f41fd8aae 0x1d0c4e78b630e72) (w 0x162e46c88c706b2 0x3a9a3d7c2e511d9 0x3b342c587af1e1e 0x3fc18f855703fa)) (q (w 0x11446c383e70902 0x1484370843708e6 0x4642ab84b3099a 0x7c27484eb0262) (w 0x7e46482e70152 0x3c620fec2e71191 0x21f44418751039e 0x1334370847308a2)))))) (q (q (q (q (q (w 0xbcc46e44e98aae 0x7c1d284e90b17 0xc8408c85210152 0x296c34c43a58262) (w 0x2a41d2830489d3 0x4c400f81190aae 0x1a642c781dc8233 0x1df43b6881d0f62)) (q (w 0xc5c0af83291e2e 0x13ac4da845b0046 0x373c152811901b2 0x12cc21b8131003e) (w 0xd6c117401f8152 0x7c48040a986c2 0x4666eb8882803f 0x147a098c2e310a1))) (q (q (w 0x158c01080431c86 0x25bc053845708fa 0x22ca0afc4371296 0x4c4182c8b105ca) (w 0x391c75e845a8263 0x22021d2c4371b2a 0x2f4a3d7c87f05c6 0xe961d2856507c2)) (q (w 0x252c23e87af0352 0x7c21b815f0262 0x1ebe17288c882bf 0x36c791493d91ba) (w 0x11f4021896f12d7 0x2b724c7c94b086e 0x11f444281a9074a 0x10dc0af893d1296)))) (q (q (q (w 0x4244a5415f803e 0x3a024e7c885074b 0x10dc22c85630346 0x7c4e7815e940f) (w 0x296e1fe873282bf 0x1a62539c41710d1 0x31de3be858f1df6 0x57a652c0231df2)) (q (w 0x18843894ca985e6 0x237268ec6c70df2 0x32944da4ca99952 0x31da652c2a508b6) (w 0x31de22d82c71ad2 0x1a6437a831d0f91 0xec41528c3d0afa 0x263c3b98c5f1b6a))) (q (q (w 0x8468a83bd07c2 0x158422b8a07014e 0x10dc23e804312de 0xbbc45a46f59296) (w 0x21924c7c15f12df 0x10c4b54a078106 0x1a409f4d2788fa 0x6640d584a710d6)) (q (w 0x2fc06d87731d42 0x11440fe810b194a 0x3fc2ab86e108e6 0x11f44a5804309ba) (w 0x32a437a898f086e 0x57e0af812d003e 0x2202253c2e31175 0xe9408c46f59596))))) (q (q (q (q (w 0x4c64e1801f0262 0x19cc30682751d21 0xec41f083e90cda 0x11f402180d31c8e) (w 0x397a4c7c94b086e 0x1fec1d88d2307d2 0x10c1bf8e471b0a 0x270e21b847d1296)) (q (w 0x263a376c6ed097d 0xc943e482751d16 0x1dcc3d181430dda 0xc5423e804301a6) (w 0x252c0818459019e 0xb8c46446ed886e 0x1a642be88be9597 0xcc4374864b117a))) (q (q (w 0x1d345848adf0e72 0x34c1bb82af1182 0x116422b83150dda 0x40c21b847d0086) (w 0x281a157c94b0a8e 0x4409d800f034a 0x116c4e18ef91d72 0x3b340a488c1131e)) (q (w 0x22640dd81950322 0x133427584e709aa 0x3b0c2a38365055e 0xbe445d81030db2) (w 0x11f40218acb10fe 0x11cc228894b01fe 0x57c00f86e1086e 0x7c4e7813106d6)))) (q (q (q (w 0xabe13889b68263 0x4c2376c2b9001d 0x2f62098c8b505de 0x8c77c48bd899a) (w 0x2484689891e931f 0x270e0af88f4936f 0x11641638c77131d 0x26cc1ba498f88b6)) (q (w 0x2b4c4c749cf8296 0x6444e7887d1e96 0x42c79283590a8e 0x220c4a5875101fe) (w 0x24f41d282a51b9e 0xafc0af801f086e 0x25aa4c7c9c30262 0x11f4021896b81aa))) (q (q (w 0x4c400f894b086e 0x223436189ac940f 0x225422c84cd18ee 0x11cc781889a95a7) (w 0xc7c2a387430dc2 0x1334190845111b2 0x23fa56fc43708b2 0x281c56f83211b76)) (q (w 0x281e09889c3131e 0x2b7e0988321131d 0x225433cc50f0cf1 0x6ec2a380bf15be) (w 0x263c4e1831f10fa 0x7c50383a50262 0x2b7c1908ad295bf 0x281c1d282a50216))))))) (q (q (q (q (q (q (w 0x263c4a5847d0086 0x270c098801f086e 0x281e17288dc931f 0x6ba569c58b131d) (w 0x151c33c41af8132 0x364c19e8a228cf3 0x19e447f4adf8c92 0x270c77e80bf0642)) (q (w 0x57c09880d915a6 0x4c406c889f131e 0xc847678dc282bf 0x4c456989c3131e) (w 0x8c18e85b0931f 0xa9408589b518ee 0x57c22c845b131e 0x252c23e80430642))) (q (q (w 0x7c21b813115a6 0x9d41b9401f9202 0x2bc41174131867a 0x7ea4c7c24902bf) (w 0x363459f89c384a6 0x2bc67238ec495a7 0x22d263bc0b3001d 0x71c4674ca59e6e)) (q (w 0x1c841a284e89953 0xe6a274c2d305aa 0x7ec3e08d858ff2 0x170412b80451b0f) (w 0x10dc2408db305ae 0x170412b8d869b27 0xcfc3958e1907d2 0x252c21b847d0086)))) (q (q (q (w 0x34c3be4d95803e 0x14bc6c94dab818a 0x22126c9c01f067e 0x32946c98daf8212) (w 0x18fc3934d939596 0x364e1778d929b87 0x32946c98d951595 0x2b846e54d93916a)) (q (w 0x22126e5c6dd1a26 0x10dc22d8dd781aa 0x390e46482e71b26 0x1d6472dc4210ae9) (w 0x2a4534822e9cbf 0x3a0631f866e9ccb 0x372c17083310151 0x344447386dd040a))) (q (q (w 0x36e415186950492 0x8c19583190702 0x3fc23d8af1020e 0x265c6738ebb11ca) (w 0x14a46c9871d0642 0x1fb476287c306ee 0x14bc3758e670f8e 0xb94721801f0a5a)) (q (w 0x35479888828703 0xafc38382e50702 0x364a1c0c1fd1b26 0x58c52b47ed863e) (w 0x339c75d8e470032 0xec422a85291b26 0x7c297852d0786 0x208c3f6899715e3))))) (q (q (q (q (w 0x14bc29685290786 0xe061c08e43003e 0xe0421b8add1109 0x323a1c0cd9303fa) (w 0x21042eb8ae106c2 0x23543b18d72932f 0x1c2c3e6812b1d02 0xc84463832b0632)) (q (w 0x208c3fe81bb0dd6 0x2bc426683c31136 0xe04467888115ba 0x10dc239845103fa) (w 0x14a42908d930dc2 0x390c00f852f0a5a 0xf0c3f688228703 0x7c297852d0a52))) (q (q (w 0x36c3b98ef48fdb 0x2bc622d84570192 0x1f8c7778321068d 0x1bac73384d50f96) (w 0x11f44cc83e904b6 0x36c52f4c8f886e 0x11641958eef0192 0x2664021825b191e)) (q (w 0x10dc4a4894b08fa 0x323e1c08d93003e 0x3c4a28fc0430a3d 0x31642fd861b0d86) (w 0x3ae41b7813a99cf 0xf0c22a8e690206 0x277c4b14e698086 0x21f43ac81bb1e32)))) (q (q (q (w 0x3b9473488951122 0x1334370847308a2 0xe6a745c5570786 0x1fe44128e731d36) (w 0xd0418e8e631ba2 0x2eb418f8ee51d16 0x155c1e18d93003e 0x252c21b847d0086)) (q (w 0x1f8c1a34e8b8702 0x3a2c5034e918f8a 0x3a2e1738e43191e 0xc747318ae30e55) (w 0x3a661c883c30ffa 0xf0c4458e691dc9 0x3a861b7872a9cd3 0x3a8e1f083e90aca))) (q (q (w 0x39a42678e991bf6 0x10c1e18bad063e 0x281c4a5843708fa 0x3a2c1738d931c86) (w 0x323e00f8381191e 0x2322721c7bd1001 0x349c4a54c8f991e 0x10dc22c8add0702)) (q (w 0x7721c0cd93191e 0x16fc1cd4c8f846e 0x1f0439087f90d32 0x11ec27482d505a6) (w 0x6bc1b944e98a5e 0x364419f8b6104aa 0x1eac3c0805d035f 0x1db43bc83bf0796)))))) (q (q (q (q (q (w 0x2bc406d88230ee6 0xefe152831f08b6 0x14b41df8de50fd9 0x13a4240810b0a5e) (w 0x364c00f82a51b9e 0x284a1dfc381086e 0x116c16383c30046 0x155c1df858a8797)) (q (w 0x37f439547ed825a 0xd147714a139446 0x8dc3be87730f92 0xf0c1638eef0046) (w 0x162a22ac4551a4f 0x1fb61c087ed1b2a 0x37f62288eb11e95 0x220c6f288950796))) (q (q (w 0x2acc24083bf0216 0x1484296852f09d2 0xafc00f86e108e6 0xe0421b8dcf054a) (w 0x2bc21dfc5571b26 0x258a1e5c99907d2 0x22544118dfd0776 0x209c76983cb1d36)) (q (w 0x116c06c8d3d0ff6 0xa9415f86e108e6 0x28b42ab84371b9e 0x252c441810b08aa) (w 0xefc1d28a2d1b2a 0x10dc6e782a50fda 0xefe1c08d93003e 0x7c1e5c52911e9)))) (q (q (q (w 0x349c22d4455877e 0x8cc04c44e9854a 0x15943e481ad0472 0xf841f583450686) (w 0x28b426d8bd31dc6 0x275479a42398f56 0x1db43c0805d0472 0x36406d8d3d0ee6)) (q (w 0x36544a5810b09d2 0xefc22a83a5145a 0x7c21b8dcf057e 0x6ba11cc3811b26) (w 0x37f444a41af854a 0x6bc2c5888b1106 0xec402e83c7077a 0x14a4296852f1d8a))) (q (q (w 0xafc37084730a42 0x36422b8add003e 0x1dcc3d587791a7a 0x373c06d876d0f02) (w 0x10dc11c84590192 0x3baa0d7cd930702 0xee21dfc9490686 0x151429d817f07ba)) (q (w 0x22546fe850f1cd6 0x162c44588831e96 0x15f46a7417f817e 0xef469183830762) (w 0xefc0bf856107c2 0x1fec0d78a2d1b2a 0x36c69e87730fe6 0x2b7422b84590192))))) (q (q (q (q (w 0xafc37084730472 0x7c21b8dcf054a 0xdd200fc3811b26 0x3fc681417f852e) (w 0x8e657085d6835f 0x1de214bc01f11f9 0x8ec5b84381820e 0x208a1f5c25b077f)) (q (w 0x1cfc4bf44558786 0x1fb60f18a1e89d3 0x2cba411c64f0bad 0x397a4b1c22f1496) (w 0xf4c2ba4a1f8a8a 0x2ace294894a945b 0x16a256ec06116cd 0x8ba578c61b0bf6))) (q (q (w 0x9840ca4b2f8c52 0x2a1e5438a8084c3 0x16a25b3c0671aed 0x1dcc6f74d278ec2) (w 0x1c9c31a85d69a9f 0x364e0958e809aef 0x2aac6cac0451b69 0xbc3b04dfd85ae)) (q (w 0x2b72017c5ad0b52 0x383409c47618522 0x39a61c78aaa95bb 0x1712559c1091565) (w 0x380a745c63b03ea 0xbc414b4e038c16 0x3a9e12b87269d33 0x3ab633a83e50cdd)))) (q (q (q (w 0x3abe110821f0145 0x3b0e36787490dcd 0x2c42762c50f198d 0x3a6445a4c05980a) (w 0x195c36a8d6a9d33 0x3b2613a8e809d8f 0x1cf2765c6350865 0x16b2766c1951a3e)) (q (w 0x3652769c69b0d4e 0x12044a582d507ce 0x7c416a4d95886e 0x3b7e17b88849dbb) (w 0x3b8627384d5138d 0x2de22c7c58f08b5 0x3b9616a8ee384a6 0x159a775c5291201))) (q (q (w 0x29a2781c1a7082e 0x10841dc4a6986be 0x3a7674e85609e0b 0x372c1b0c36105c1) (w 0x273c0c94f07840a 0x3c2e76f8296939f 0x23fc46e83211d31 0x331e2a38cc69e1f)) (q (w 0x5ba78bc1091191 0xbd47874f19829a 0xe546c14f0f852e 0x3b2e1c78eca9b07) (w 0x116a791c4170ce5 0x3c961638ef90046 0x1ec242dc1ab10b5 0x77426781450f42)))))))))) (q (q (q (q (q (w 0x42c058831d0622 0x3c9416384590006 0x51621b8a35054a 0x1e86163831d03b9) (w 0x284a51ac285045d 0x28c4556872b0b82 0x116c22a84589427 0x3c9e3bc8e62955b)) (q (w 0x353a783c6dd1e0d 0xdfc7554d4f96d2 0x3aae21b845b08b2 0x13cc31e88251d19) (w 0x3547554e8d88aa 0x3cae20585649d57 0x3ca2755c1a91d56 0xd9c5074f298672))) (q (q (w 0x26b2798c6d50cb2 0xa0c4e94f458a1e 0x3d4e31489a49e9f 0x295a7abc4ab1d89) (w 0x3aac09a4f5980b2 0x3aae06a81a90a52 0x1ad415b8823045d 0x3d6e36e80a905c2)) (q (w 0x10847aec4270771 0x3d8611b8b509ebf 0x347c4e74f6385f6 0x1b5439c81b90f26) (w 0x23d23c9c35916c6 0x3c3c14b89cf8eaa 0x3c3c54882969ecb 0x3d9e50182969523)))) (q (q (q (w 0x26c27b4cce311b9 0x3af477c4f6b867e 0x2a4421b8eab08b6 0x6a409a8103020e) (w 0x3a647b28f0b01aa 0xa5c787873f1202 0x7541bb8b309523 0x2a4455c8f0e9d57)) (q (w 0x33945014a91852e 0x2ae614b8e991e16 0x3d2a7b2c2791ba1 0x1c527b6cf351e8a) (w 0x1be46be8f6f89f6 0x42406a8c889afb 0x3dce19b8df49ee3 0x148448086cf1642))) (q (q (w 0x2ae47b38f0b074a 0x2a4414b8f0f1d32 0x2a4637e89b2852f 0x1cda55cc0090715) (w 0xd5a74cc5211ee6 0x100459043579942 0xdd2650c6f90e6a 0x3d4c5884f0b869e)) (q (w 0x23f2588cb2106ce 0x350c4e94f0f93fe 0xdd410c82831662 0x34543fd42198d86) (w 0xa0e21b84591d3a 0x2212662c6c31989 0x19642eb4d4385e6 0x146c1e8868a9ea7))))) (w 0x146e361861b137e 0x2bcc26686ad1455 0x28ae361861b137e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(15,66527433515093),(18,7674638256168252850309),(20,53198824209243672341971077),(23,73753035317191154599231637),(24,9445872501803636400285),(36,9076843046387410083975),(63,1067447680156934276),(84,12819292332),(90,85222151471236),(92,100067639189659),(111,25389360799403214108672004),(118,689132662241525788),(125,8117526774614708363397),(135,16617317571325542482079106699482030086),(140,83567179104280),(145,118209782145156),(149,69827176046639),(152,508942495712141344),(162,2028481147030061222042986638114822),(168,9224371956933029240979),(175,8117351113336103870612),(176,127008962543797),(191,9445818439365111005344),(215,1148518522240155671),(254,1253430),(264,1121523314164293729),(268,5192923326018621591779381525258322),(276,220455974060076),(284,5152341178370962201361576002699430),(298,30239925592079),(300,1216014784571498502),(304,8191151602079091572878),(305,1144046262788145329),(306,1153027619224346781),(321,252569087933745495694482251782),(324,106115355779217),(327,8032113996839893140672429026410520),(330,1787959290313760772),(331,57180443811905),(332,77380587593332631719485585),(336,1153054008711561361),(343,105015239254048),(358,4501446951832817950759),(365,126456656355462),(386,98960341909556),(389,9335097462319832735908),(390,9076897086833086128283),(408,132506520682669),(410,4575053767648745979932),(423,12953575596),(425,1153061708514443439),(427,1148557008569901247),(430,140200551833772),(432,9076622340865188479126),(433,77380144857964064949264560),(436,628940642424331266672850813070),(448,14942254526617757040644),(466,423386199433338905),(472,224306412503116),(479,4021678470334161207324),(485,123153825914967),(501,33551713172779042941075484),(532,123709689569425),(536,131956429430928),(537,1071984270166769830),(544,14351972260597132320786),(550,9445872508951737270445),(554,37480242601799905253564444),(560,8855504625604421525685),(564,990910679573102740),(566,9002984002601856114836),(568,34088551882774),(578,4868332964280174423327107244474504),(580,14966907031),(582,999917878962077846),(584,40878426359450087458638480498427609236),(585,3285287),(594,119305065463832),(595,123157584019508),(596,69823731201487537983512728),(604,14757823148216879308818),(608,122610379243724),(619,1783476585434300445),(628,1148557009912496348),(653,5192923329041046983428678492749980),(654,1135030266232471708),(655,2619680866042317520900),(666,12913288357382778961998),(677,1108005919353659542),(703,222108194734179),(709,1253440),(711,3726688205987186515988),(722,77380587606841781669765277),(725,1062977070777794724),(728,3689546993467687747588),(743,30240126844950),(744,1139528917520195737),(748,1148557009912496333),(750,140204578447537),(776,68726255427661),(779,1639378441399312433),(786,633898146676441616215547707565),(789,73753035317191154129543332),(810,77380144848956864486310063),(821,4575283472122811891761),(828,9408979012003392888980),(864,16712114228),(886,100617327526020),(887,563003834994483255),(890,6715317487940734992405),(891,14905536733288342437946),(897,74357940935341591244529842),(907,140754468831452),(909,9408812373322977894598),(924,1153061708313116862),(925,1153058409375523029),(933,563009333223923732),(944,779210707002597511),(950,213856219611140),(951,108308070047826),(952,216055242866692),(953,218254266122244),(954,9187541525778134745284),(955,213858904293420),(956,222652312633348),(957,3318039),(958,224851335888900),(959,68725181653069),(962,3252489),(963,3318025),(964,3350793),(965,3318031),(966,3350799),(968,85767611654165),(969,9445881522747390566557),(970,3350805),(972,3252503),(973,572025879736934494),(974,140754468831411),(975,3350807),(976,88255274473445787856699396),(978,3318043),(979,3350811),(982,3318049),(983,1581110),(985,3219749),(986,3252517),(987,1319609671501783044),(988,3186983),(990,3252519),(991,1148557009912430812),(993,3350823),(994,216057927548972),(995,213861052039244),(996,217707194990636),(997,216060075294796),(998,222105241501740),(999,224854020571180),(1004,220458121805900),(1008,3350845),(1012,3350847),(1013,9445872508950864920789),(1014,1139538264443338925),(1015,3252549),(1016,67102024384000181699788852),(1019,3252551),(1020,3318087),(1022,222657145061452),(1023,14942268070955837972498),(1024,217709342736460),(1025,14647120165776485146642),(1026,14757800630218742456338),(1027,15052948535398095282194),(1028,4132476041012858945552),(1031,3285329),(1032,3318097),(1034,218259904036963),(1035,224307217989731),(1036,216060880781411),(1037,38085738664383335054557228),(1038,15053110685878018850874),(1041,74357830281905344559308966),(1042,3318109),(1046,6457081081462845964424),(1047,3318111),(1048,54429382639636),(1050,3219821),(1051,3252585),(1052,144128933447737351),(1053,138548934615093),(1054,8560329705973257527462),(1056,1044962122311188663),(1057,3285357),(1062,140202833862860),(1063,1153060609204125907),(1064,100067705356342),(1066,9445872500154570547348),(1067,2109620692289712716710386317246500),(1068,9445881516151260635312),(1069,508960088569397265),(1070,8855464075059792781364),(1071,8855464076159304409142),(1072,391859900516605972),(1084,8154420226473410658320),(1116,117112149426308),(1118,1148557009375109213),(1166,1139532216055480524),(1182,524342),(1186,463924093772251215),(1187,8855473083358559150134),(1188,69827377741886),(1189,51682885672982),(1190,6383316631413488566420),(1191,563009333223923780),(1192,69825297276990),(1193,382835107532316694),(1194,923346236043640980),(1195,1071984270166614182),(1196,391843406298685460),(1197,572024230469492798),(1198,1153061708313116883),(1199,125352446664809),(1200,67624126308374),(1201,1148517422460141725),(1202,51682885394454),(1203,959353042293014660),(1204,62870636653085369849487502),(1205,3136189716049103593478),(1206,1148557009039925461),(1207,1253428),(1208,9408839395470833500310),(1209,1148536666665402521),(1210,84122774159492),(1211,495453140528439366),(1212,1148557009576755393),(1213,391851654179504150),(1214,192970331111500),(1215,1153061709319930076),(1216,100615783448604),(1217,9335174030110970544343),(1218,9445854497302006997205),(1219,8302007694811517321352),(1220,140200551858348),(1221,119307280056404),(1222,77078356174465470442569944),(1223,8117342099539577962543),(1224,119307280056406),(1225,633901471665230462959920070780),(1226,10268180534),(1227,345767763420896643920314722378558913904790),(1228,69827377872990),(1229,572017632124526614),(1230,1153060609606975581),(1231,12147228696),(1232,47834460618772),(1233,69827377872958),(1234,1153061709319930092),(1235,572024229194113079),(1236,572025878461554743),(1237,127008022601863),(1238,1148557009576796380),(1239,8412724170455587283040),(1240,572019281996005438),(1241,12953534641),(1242,30240126828564),(1243,8265033158360258347104),(1244,5132068673492159736476835082797088),(1245,8560320698775009263749),(1246,139103053717710),(1247,1153060609002873052),(1248,139104663568468),(1249,1324114369768120326),(1250,139104663273524),(1251,3320765255823988736044),(1252,631423777865780787003830722732),(1253,117107988676660),(1254,9003024538847128756372),(1255,141304224751712),(1256,1153060609606779061),(1257,9445872510600199151790),(1258,123155570753600),(1259,9335025395928627650708),(1260,121510330744989),(1261,140754468700371),(1262,1153060609002799309),(1263,1153060609002676381),(1264,117110270566547),(1265,7748456756011550802067),(1266,959367336481177747),(1267,73752592523259296777273492),(1268,1013428677844189334),(1269,69825498669118),(1270,9335052421375286984858),(1271,77380587521269540660576461),(1272,1139532215585702045),(1273,46733808001044),(1274,9445872513899069612189),(1275,8191340745016902598798),(1276,73752518749803148616515732),(1277,572008835561537558),(1278,127007486173270),(1279,2039872),(1280,14967038078),(1281,2039862),(1282,571992890495352870),(1283,1499200),(1284,2576143351784017104486727181410367),(1285,572008834085085206),(1286,47833453846550),(1287,9445881522749001547966),(1288,9445881522749001547998),(1289,400193166961083209151281384770185281839110),(1290,623995533130310267332200071364),(1291,3689754181594427990020),(1292,572010484829143110),(1293,139102919516317),(1294,571992890495336480),(1295,9335137992517053178016),(1296,3837386668333064380454),(1297,34088551882790),(1298,139103053660317),(1299,99516339626118),(1300,75566866777478066511241399),(1301,77380587593332633128050770),(1302,77379997225459182223335584),(1303,69827377856604),(1304,571992890495377446),(1305,76473634987712128990462130),(1306,102266461061265),(1307,1148555359906676919),(1308,9445881521099734106327),(1309,4685909894469454929945),(1310,4649007398023202455628),(1311,9445854497302007029976),(1312,201764276387884),(1313,8855464076159572877366),(1314,9445818464106941382829),(1315,8301953676907440742550),(1316,864791192402313269),(1317,140204578291884),(1318,86322065752196),(1319,12886376573),(1320,16711680125),(1321,633901471333153050184327495884),(1322,2039860),(1323,238708374114467845),(1324,4685909891719534927897),(1325,77380661420849020725223623),(1326,508960090515308561),(1327,2140029502323630850052),(1328,810733700538114069),(1329,130300517498972),(1330,1144019866925113397),(1331,414377898519330836),(1332,9408839379524223475862),(1333,131956697178221),(1334,8117288054694178070661),(1335,563017029805252677),(1336,15503515702),(1337,7084198304779726364736),(1338,81919790981188),(1339,127006076666023),(1340,131404458352762),(1341,382836208453320729),(1342,12885925941),(1343,125350030385157),(1344,563017031214735452),(1345,1148553160883421371),(1346,990879889489035411),(1347,37783101313563761207640132),(1348,85767611424789),(1349,9224371956933029675165),(1350,1148538865957093533),(1351,382835108740366361),(1352,139105066819761),(1353,81073589989720068),(1354,1126004372998119581),(1355,79172421296209),(1356,14967038156),(1357,8855464092651978825812),(1358,864776896871931929),(1359,69825297104947),(1360,8191210140627708854419),(1361,436895898602283028),(1362,391851654179504153),(1363,436900846605959197),(1364,436900847075696665),(1365,391858252256043033),(1366,307038147283241843596432998420),(1367,609126650398519927660924878935),(1368,4612122915425703338009),(1369,4685909891720541560857),(1370,16911966261),(1371,113263389155483),(1372,116561924366471),(1373,990912325283455124),(1374,33854018585804027250196524),(1375,9076811516241478590614),(1376,1080990362527146085),(1377,73753035317191154129739940),(1378,68010194893611054185111712),(1379,9445818464106941358256),(1380,4058752127208035762198),(1381,1482806),(1382,562997787881611289),(1383,936844940499099784),(1384,572024230469492830),(1385,10847144930335655092230),(1386,1121523316177813670),(1387,8117346603139205333137),(1388,74357239914028594649227462),(1389,9076811514592278274246),(1390,3209981184398831304711),(1391,906210194015852816455990435893),(1392,1144046262788087982),(1393,38387490413869084560539692),(1394,468430991934283783),(1395,8781695141208258961583),(1396,38387564232378275183771710),(1397,9445746394417134698656),(1398,77380144799408473029337248),(1399,8781474434586324025489),(1400,9335151512112632447140),(1401,1153060609606951141),(1402,609136020532996765652402487430),(1403,95669055627419),(1404,9445872500154570481824),(1405,8191210148874247389329),(1406,495453140528439334),(1407,4685981960860727042096),(1408,544992186539229222),(1409,1148550411634352305),(1410,1139534415213011092),(1411,9076870068535266418886),(1412,77380661402831873436532908),(1413,10470006849),(1414,16912711745),(1415,106113677393948),(1416,77380661434359821083910366),(1417,77380144799411771899838671),(1418,1153061709319733461),(1419,140204712927445),(1420,9261305965378909757502),(1421,1747442840008957956),(1422,37783101295547713162223652),(1423,3136320334185749331972),(1424,9445881522749001416894),(1425,5152341178370925285344435263357094),(1426,1837530776884428881),(1427,15053052130835049431118),(1428,69826371133531),(1429,123315119582654135588864081),(1430,4169459613798752714829),(1431,1139541013222080686),(1432,1099005318040944804),(1433,968371786755506323),(1434,118209647976595),(1435,212944427136656475319624056836),(1436,3173083187703512612868),(1437,37480722248671019093557292),(1438,490942942623146004),(1439,47832917008403),(1440,34088551653395),(1441,572010485097168925),(1442,572010485097603104),(1443,633902378470248625024578281678),(1444,414377897445457925),(1445,1148540514956067020),(1446,391851654649405465),(1447,1153060609204125883),(1448,4575080792545045086236),(1449,140204712845505),(1450,88514981232656),(1451,9335025395928627847325),(1452,9445872513900345139405),(1453,8117540287063797440645),(1454,1823973793681547270),(1455,572019281996062790),(1456,69822679752751),(1457,9408979023552426025150),(1458,1004420927289540672),(1459,10268852361),(1460,508960089911697440),(1461,8117351106738832703633),(1462,4685981960860727042128),(1463,563003285440167968),(1464,2361444478803599786012),(1465,98966516178965),(1466,175375997321260),(1467,4648867771589467684908),(1468,567488741649006636),(1469,1153027619291398207),(1470,125358017388685),(1471,66498890031626627224674452),(1472,68916889244808476659810461),(1473,9408965508355497582782),(1474,14429642884),(1475,69825296998447),(1476,37480832969669508069965873),(1477,9408979020803647135925),(1478,9408979023553701462238),(1479,1153061709319749815),(1480,30239858483222),(1481,468430992672219143),(1482,468430992873758767),(1483,544994935452770340),(1484,30528771529027799841030148),(1485,3837386691975785865248),(1486,1135029716073300092),(1487,77380661380308928101482672),(1488,486445941273698372),(1489,1513271053555212304),(1490,9482446177196128600118),(1491,468429892825489444),(1492,2515249074903823188992562502352900),(1493,9445872497403442266260),(1494,69825297129531),(1495,1157565308946219072),(1496,1157494381789184064),(1497,9445881516150925017278),(1498,468430992873545735),(1499,9003002018100078477460),(1500,572024229395554336),(1501,4501496501875354517541),(1502,108312969494662),(1503,414377896640176147),(1504,5172638446277990141194655717916862),(1505,8117535783463230546077),(1506,105011884277854),(1507,9076766462650871070886),(1508,972895727079120967),(1509,572024229395554366),(1510,69826370846779),(1511,77380661434359820882550991),(1512,9445881522748867354797),(1513,1837521980522930254),(1514,1085494518219399313),(1515,1148557009576927452),(1516,1148557009375428789),(1517,1139543212245655709),(1518,9408947495606255362205),(1519,76473450213997476484194449),(1520,37781330200920812314214404),(1521,571992890025566240),(1522,74357830281905344559374511),(1523,1148557009375109293),(1524,14757962747159199006766),(1525,9408947493957323702462),(1526,9408979020803646873781),(1527,9076798001594171441302),(1528,314465183056012789434441646124),(1529,50583642480708),(1530,9335151509363248971948),(1531,1153061708313116865),(1532,139105066926284),(1533,131400163344478),(1534,1837515932202229766),(1535,38388006931716396070641746),(1536,53332488609824),(1537,77380587633869974691815598),(1538,9445881518900375175340),(1539,1824027674583752780),(1540,1783495277937418316),(1541,9076820523440733208726),(1542,1121517267924459668),(1543,968379483134885942),(1544,563003286044188704),(1545,563003284902903825),(1546,609136625549340423124380074134),(1547,68726725247067),(1548,633902378359595187678180262094),(1549,8523395679932774531204),(1550,77078319244940828349309135),(1551,9445881522748665798861),(1552,8892267488468502978700),(1553,1148557009711145135),(1554,6493974569610130817159),(1555,9408961008055680303320),(1556,1144046262788169902),(1557,125356473090102),(1558,31435871794158843363450912),(1559,549493036985049138),(1560,16174760113),(1561,130307430326404),(1562,1468220762757849127),(1563,33853944789819434383802372),(1564,277331515718272872864790708293),(1565,574473698178451860763951825030),(1566,463906499438460975),(1567,463901001544548359),(1568,2089231806845254059076751080964100),(1569,80274080735366),(1570,9799082121),(1571,98414478770258),(1572,1148538315999994054),(1573,454914145603756037),(1574,131407076188294),(1575,131407277514886),(1576,1013431426489106636),(1577,73752777004220180550238404),(1578,9445881522748464226476),(1579,9335065929974743072916),(1580,9445872513900143747292),(1581,279808000370424894123485380652),(1582,344406965895083886101792406486083472400405),(1583,3689691126247949647876),(1584,9335178535359664062637),(1585,73753367372096930460377261),(1586,9187550532977523703905),(1587,9003074085041173471396),(1588,1121526065091354820),(1589,9076770979996407218326),(1590,1148557007496159389),(1591,1121527164602982497),(1592,572019281391935567),(1593,6383294105168007757960),(1594,1153060608667295957),(1595,83023128215684),(1596,508966138433806372),(1597,52232909922324),(1598,75566940623003906559590578),(1599,9224493560170953719986),(1600,9003002018649834406021),(1601,9187469459386929922181),(1602,238708374383042582),(1603,436878302859436054),(1604,436884899660742676),(1605,436895897662758937),(1606,6715425574331791884309),(1607,160535408844804),(1608,77380661375799826956157078),(1609,9445881521099398504670),(1610,140202162692249),(1611,9445881514501254799550),(1612,8523368657784919343254),(1613,1153061708514320574),(1614,1139548160517644445),(1615,1153061709319864549),(1616,9445881522749001294014),(1617,3689610048812018343940),(1618,524340),(1619,9335065929974743187604),(1620,869294794445946934),(1621,9076770979996205965462),(1622,1121518367436087446),(1623,9445854496202495418584),(1624,9408879927867479834831),(1625,9445854496203099398360),(1626,9445854496202428293336),(1627,9076798002144061571207),(1628,1080994217999245484),(1629,999917878962151559),(1630,1121518367436087431),(1631,5152341178370962201361577613508743),(1632,9076838537839242788999),(1633,9187577559523157352663),(1634,9335137996365948010660),(1635,9445881507354093748381),(1636,508960090515251217),(1637,74357129229057803783684231),(1638,1099006414331199636),(1639,1139548158973681773),(1640,1130525566757953671),(1641,549493036112338997),(1642,572025879736934462),(1643,9445818463007429755073),(1644,9798991877),(1645,1139534415481462938),(1646,9408852908469007302810),(1647,1153061706366836926),(1648,9445872495206566863053),(1649,571992890495377430),(1650,4685864843627626668057),(1651,9445872508951536042180),(1652,9076798003793396162695),(1653,72845344589573134576918664),(1654,77380144848956864620781744),(1655,77380661380308926557970608),(1656,609136020754362200886062203014),(1657,563003285440184388),(1658,1067415241073754160),(1659,626473226745130295440045637680),(1660,1139543212245655772),(1661,1148557009375502556),(1662,13503584177088541343783),(1663,9335065929974743187652),(1664,1139548161054703709),(1665,1148518522240155798),(1666,1148533915738488982),(1667,423386197419933718),(1668,47834460635158),(1669,9408911461862038323398),(1670,1837528577726980174),(1671,38386715538020300621275180),(1672,88859885128367218314625030),(1673,127008962560183),(1674,1842018980395655174),(1675,9408979025753060155582),(1676,423386197889835033),(1677,1044930232447017093),(1678,9445881522748665733301),(1679,131957436235919),(1680,391858251249369095),(1681,1468229559052197894),(1682,4685909891719199383574),(1683,604184865318429938479120285828),(1684,563003835598651442),(1685,631424986976139899957829845014),(1686,3006791),(1687,9335097462319832539309),(1688,1148557009375518910),(1689,626473226744648405331644784657),(1690,121502545199184),(1691,631423777755100336306609701014),(1692,572025879535558743),(1693,563003285574426644),(1694,15089828512194930057237),(1695,130618134431408136),(1696,609136625549358436972127109254),(1697,1581080),(1698,131957302001805),(1699,279803768650400330518922051588),(1700,9261364524271848161428),(1701,936844940499165329),(1702,9445746396616225054880),(1703,2292152474295458453819199907217412),(1704,105181121517887267174752284),(1705,4685909891720273322016),(1706,114905475432480),(1707,116561924366501),(1708,1153060609002799277),(1709,77380587593332632860598448),(1710,125357547167876),(1711,1139543210634780829),(1712,544996034964398118),(1713,544992186538844167),(1714,72544293960510360868069524),(1715,633901773527669423096294776980),(1716,454892702778163205),(1717,9408979023553500029150),(1718,2990417),(1719,140754468577477),(1720,47833453633555),(1721,5192910944804581875748044407046296),(1722,3959873574),(1723,609136625549358410580089585726),(1724,391843405828882440),(1725,77078356151936474907336882),(1726,77380661434358720699834590),(1727,139103322218702),(1728,423386199231766547),(1729,31133160660864922755940356),(1730,1824013929413140486),(1731,3763487110843433541638),(1732,4169432590551519699012),(1733,9408839397120100843670),(1734,47832447107091),(1735,563017029335531597),(1736,222105711321134),(1737,4686022496006420889647),(1738,252566065286988412263367589892),(1739,17114587340),(1740,131956697145449),(1741,1148555359436914863),(1742,131947905556497),(1743,1148557009912447198),(1744,26296165952668867930267652),(1745,9335178535360133865629),(1746,9408852905719624155286),(1747,77380144799411770892746909),(1748,508963937866604583),(1749,1842018978516606982),(1750,84023517582450822507331602),(1751,83568722632727),(1752,69826371084375),(1753,572017629976780822),(1754,3763487110841554223108),(1755,382851053470777349),(1756,38386900045993434027507756),(1757,140204712927415),(1758,53332622811168),(1759,3763342978061292322820),(1760,8486529194685113376822),(1761,572024230469156911),(1762,191870819483724),(1763,307037240588872628475169177628),(1764,1992455546985175367684),(1765,9372026980363983577262),(1766,75566055071195379098886291),(1767,391858251249393671),(1768,2140065532221906542598),(1769,572017631654699070),(1770,572017632325853246),(1771,83568588398613),(1772,77078356012306740623409176),(1773,572013781216305199),(1774,954848886466486293),(1775,631425893006340754539971584148),(1776,8781695141206178611372),(1777,9445800424966601416864),(1778,38388006877664403509403701),(1779,4686022496006420889679),(1780,9076843046387410722951),(1781,1044962122311327879),(1782,15717068780757343856017412),(1783,1783478785128718412),(1784,13503521126143398363185),(1785,77078245480485829779841196),(1786,391847256133115929),(1787,130857387729079),(1788,1148550411634647206),(1789,3763541157889266212870),(1790,16949421718938937858779250646661087236),(1791,609138438938087858917432672390),(1792,382835107062530056),(1793,37783101318059662709833774),(1794,9445881521099398504638),(1795,1071984270166507591),(1796,423386197419933721),(1797,4827785482278566801817606686490711),(1798,391843405828792327),(1799,549493036447842323),(1800,423386199232012307),(1801,121502545084448),(1802,4685909891719199383577),(1803,28715308994614063085436932),(1804,572008833883758630),(1805,9335065929974877429893),(1806,57181383442477),(1807,224854490390574),(1808,436884902143983641),(1809,68726725238869),(1810,572017632124346423),(1811,4686036006804967137335),(1812,2576175538225075449395465706487852),(1813,34156176249234388490338350),(1814,126457663250575),(1815,17114986961677228093904426061900455940),(1816,2089231806845364757556692634509333),(1817,17531453733450004876681220),(1818,454892702778204165),(1819,572024229798355023),(1820,8302003224201131196573),(1821,68725584339012),(1822,69826370871355),(1823,1842033274382549031),(1824,68726725271643),(1825,162184005533772),(1826,15053106176229332729888),(1827,1842020078028251140),(1828,13429788191944442781740),(1829,3320765255823988760622),(1830,57732701861173651116753032),(1831,508967238012370989),(1832,108307734503444),(1833,563003286043729945),(1834,5132063715691100230139965900783764),(1835,5192910944804581848725343641469021),(1836,3763397025106856566790),(1837,77380144799411771899764896),(1838,4612235519711716900941),(1839,76473450434700800018735264),(1840,1013431976379195575),(1841,1819524072808636460),(1842,67102135280663800793243798),(1843,563017029469773901),(1844,896264160105914393),(1845,1139540463197888669),(1846,91813382119446),(1847,8117454689530262225029),(1848,554003234286264358),(1849,4685981958661636603942),(1850,240189082819664412155060797484),(1851,468430992672546863),(1852,9335115478367811158180),(1853,14647097629632178044934),(1854,508963938873499696),(1855,508942496181723153),(1856,4685981960860726591535),(1857,292768063861006357),(1858,15089828495700107870212),(1859,9408979023552627589310),(1860,123616465476733266517180420),(1861,4169432591651031146543),(1862,1416266118937980137033334557343271397569691676),(1863,53803323994527483543601180),(1864,2361467000100808409132),(1865,441403896880578610),(1866,572025878461669447),(1867,572025877991931983),(1868,5192928283521803124359080448532505),(1869,12839492374438441771036),(1870,807167736801559851526183862278),(1871,1148557009375518903),(1872,572017632124346401),(1873,4685909895568429736001),(1874,12282159236),(1875,572024227046481959),(1876,123709890871453),(1877,1099005318039904293),(1878,508966138500735024),(1879,1049453073125220494),(1880,5132063715993626837453504102244504),(1881,4501505510174120886311),(1882,4501469469831491633191),(1883,572024230267854903),(1884,3689691126247949672454),(1885,3689740674640413638676),(1886,310765968152494085),(1887,4685936904520669257750),(1888,562996688169050163),(1889,9408961008055076266200),(1890,9445872500154973225117),(1891,9408979015306290381007),(1892,4685981960860726730799),(1893,1044962118283944007),(1894,5172633493308612027649046307143830),(1895,139103321440310),(1896,4501505510174121058354),(1897,1112516666678870180),(1898,1148541615004565708),(1899,53881573171255),(1900,4095636601008636354566),(1901,74357498236005667501957255),(1902,91812912316438),(1903,2039832),(1904,37782363340203724858834988),(1905,567488741648990247),(1906,38083524784859270275760150),(1907,572019281391763503),(1908,76473561133181838197891236),(1909,139644487065687),(1910,7305658333200229924999),(1911,8523595835),(1912,3763586205431351590988),(1913,9408695262138332397718),(1914,1783494178157273166),(1915,139103052759068),(1916,30226281806164425760096260),(1917,1837537925522219101),(1918,88520954478620),(1919,68726725247027),(1920,8275502924174410412610115970015265),(1921,508960090381033489),(1922,1085491219885859020),(1923,76775645023141753464963222),(1924,1157564208629153856),(1925,1153027619291496608),(1926,10469515317),(1927,983104),(1928,77078356079876674463203382),(1929,9261364533069216522436),(1930,77380661434346623453364278),(1931,100061396803607),(1932,8117553768722064375948),(1933,9482765964655509372982),(1934,4685914399718014181426),(1935,9408979015306290380975),(1936,3689754181594427990037),(1937,4169459613798484017169),(1938,247613700556247612207537471494),(1939,38385793133245025526792196),(1940,1819489987813892140),(1941,508960090515693600),(1942,237713202851774116047855476780),(1943,67102024384000184250007604),(1944,1153061709319823535),(1945,139646432968758),(1946,8264952076524132671509),(1947,1482816),(1948,88859885128367218314625047),(1949,98961750958101),(1950,981897980075548813),(1951,1139543212245418148),(1952,1139541013222342862),(1953,468430992873914404),(1954,1148557009576796317),(1955,1499160),(1956,8855247886883912065045),(1957,810733705034899477),(1958,42041906573286160531337514496486965393),(1959,9445872510600199282865),(1960,88520953921552),(1961,77078097843478997297914022),(1962,27203708975713964821749806),(1963,5192923331156408881806552664875160),(1964,238708374114541573),(1965,72846340961463739788607638),(1966,1085491219885859022),(1967,132506252427473),(1968,4575080792545045028892),(1969,4575080795293824098332),(1970,279794096063130213722599251974),(1972,864760951134920726),(1973,4685981958111276572727),(1974,631425893596456404966368256021),(1975,9445872513900345041115),(1976,29319661241965289094422553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716604,get4 s2716604 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716604 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b4211cc2390bb5 0x3b643924f678d1a 0x1a4450c837b099e 0x26847928ef908b2) (w 0xd3c0bf4ed9886e 0x3be617288d482ff 0x3dce4a581090f5d 0x317a7a7cf4f06e9)) (q (w 0x41c08189a11d7a 0x2dee0cc8b7a9eeb 0x3172647cc8f14f5 0x16544d04c5d825a) (w 0x11327bbc01f136a 0xdd427d834f1e0a 0xa746ad81c71ae6 0x4b4239845111ea))) (q (q (w 0x14a4290801f0bc2 0x1ec4647444d9ee6 0x3cb43bb89a106f6 0x37d411b83450686) (w 0x3d244608f7714f6 0x113417288d505d6 0x14b42978529025a 0xd3c10c437b9ee6)) (q (w 0x217c65485810fda 0x218417285e1128e 0x148421b847318ba 0x7c3318f730a52) (w 0x218210cc2eb06f6 0xdee2908f2f01aa 0xdea226cc5d10c1 0x350c10c8f730e0e)))) (q (q (q (w 0x3c3c00f85e513fe 0x2a8c4534c5d8f5e 0xa743c9851b14c2 0x146e2ab84511202) (w 0x3d243c98aa31155 0xdec2f3851b127e 0x17840968707086e 0x8647b98521003e)) (q (w 0x350c7878c5d13fe 0x11cc7b98521089a 0xbac3d78d4313fe 0x21841728ba48433) (w 0x7c09685e91e92 0xe942948f3486f7 0x233a226c12d10c2 0x1c942da8ed9136e))) (q (q (w 0x40c1c78f250d22 0x10dc4a5847d020e 0x3cec45a83cb003e 0x350c383837b089a) (w 0x8643ae875b1e1e 0x179c494437b85d6 0x1d1448043cb9256 0x26d210cc37b0432)) (q (w 0x3dda1bdc9a11d56 0x29dc7a9444d81aa 0x237228dc6d5045e 0x188434542198432) (w 0x24a626684568f27 0x8ba4dbc5030e29 0x2f9438b8a618c46 0x2e9638a86ad0dfa))))) (q (q (q (q (w 0x8ba5f2c125074d 0x6744524a95952a 0x327e30d8c9e98bb 0x140e37d85030e31) (w 0x2622654c1f11d95 0x35bc6ab498986be 0x2bcc35687750b52 0x17e430d87530d76)) (q (w 0x319e2f68c668eeb 0x2e3a6abc24502d9 0x1de46c84eab8a42 0x2cbe37e8b2e9db3) (w 0x1c6431480a91529 0x189c28b8710952b 0x3cb61e08b3a9e0b 0x1c52797c1a912b1))) (q (q (w 0x1c5a260c5d90982 0x1c5a597c715165e 0x3dce1178f538c5a 0x1c5a1b0c20906c1) (w 0x1c8c3394f798c52 0x3df613a8d909ef7 0x2b9a597c50f165d 0x18e462d4ae78cb2)) (q (w 0x3dfe0758a6c98b7 0x113a1b0c6dd06c1 0x28a418780bb098e 0xe842ed40bb856e) (w 0x23c1368dfe898f 0x1aec2ec40938126 0x17662a48d8a84db 0x3bea6c5c4971c35)))) (q (q (q (w 0x1af465a47098e12 0x2f3e3a18bce996b 0x356a2d2c6cb0b49 0x6ec71c4d5b8eb2) (w 0x2bc63618af09bff 0x2e2a70dc6c31e09 0x179c57f4b8b8aa6 0x37ce36c8df295ff)) (q (w 0x347260ac6db1829 0x1b0c5974d1d8e82 0x272635589c8965f 0x24a64fc741193d) (w 0x6d40b8409384ce 0x28860fa8a2084cf 0x2a52569c00515a5 0x16940184a958d86))) (q (q (w 0x169601d8eb88063 0x2a123b0c1b70ec1 0x6dc5364e3981c2 0x3ae6797821894db) (w 0xd9c601c35f1805 0x151c5884efb8df2 0x3c1679686729623 0x249a796c5e1052d)) (q (w 0x3dc639f88c51ee2 0xe9436786f91d31 0x3dc475c88bb124e 0x280c17b88850432) (w 0xc7c7a2889e9d33 0x86435d8901116a 0x1bf45304e999d32 0x8ba530c7150e2e)))))) (q (q (q (q (q (w 0x2a5435686fd0fda 0x3dc61c585aa9d73 0x8647c0cce51169 0xbc474c8a031dbe) (w 0x3dbe37d8f6e9d33 0x265e10286dd132d 0x3e0e35286b105c1 0x1c6274cce9911f9)) (q (w 0x3c4c38c4f858d5a 0x19ba789c4cd06ee 0x2bec7324f878476 0x34b43224afb8152) (w 0x3cc46018d309a5b 0x2692601c7410df2 0x67409a4b5996b2 0x3cc652086489ccb))) (q (q (w 0x3e260d181a910f9 0xb842ef84891be5 0x2ec11782090cb2 0x2ee1ae86d90b02) (w 0xda2104ca891109 0x4246fe426184c2 0xda659f843701a6 0x122674c8f3b1109)) (q (w 0x2632544c7531965 0x12224c6c6bb0d9e 0x122647e82f105ee 0x28c205dc2b70175) (w 0x3c4c22c4cb39b7e 0x7c2f084371342 0x3a8c50c4df38912 0x37ea6fec4370a52)))) (q (q (q (w 0x10c14184db099e 0x28646fe843708fe 0x1caa141c4370a52 0x14a450c8e191952) (w 0x1b0c49487189d33 0x2ec11749298c36 0x18a428183b88177 0x2b9c37c86c30176)) (q (w 0x140e19f8e988177 0x3aec1b4c52f06d1 0x2402751c3a50212 0x189428d4f139d3e) (w 0x342c2a686259862 0x34c43258c9306be 0x240479dc6f90e82 0x3e2e244801f0bc2))) (q (q (w 0x30c4117862310b1 0x1d046988c2306be 0x3e2e7c586a71202 0x210407f838f1a11) (w 0x7c2f082051eb6 0x24c42f289389f1b 0x3e462f288f89f1f 0x23dc7c9c489003e)) (q (w 0x26bc4904f959f16 0x16cc14188f4935f 0xb8419b872a9f2f 0x176c21986b50c6a) (w 0x286423f838f01fe 0x22ec7ccc5290dba 0x81400f85e1086e 0x34342cf4f979f2e))))) (q (q (q (q (w 0xec4346837908ae 0x1cac6e98727058a 0x34546df82571b62 0x3ddc6e78b3f01b6) (w 0xa0c467833f1462 0x22ea141c5b3086e 0x23422cfc8b10a06 0x167c141891f0a06)) (q (w 0x3e5c00f85e1086e 0xa0e24482191f2a 0x2e94311869f1f19 0x10dc22c84cd0e2e) (w 0x122436e801f0bc2 0x343406a8f469a1b 0x343614188b50eb2 0x57a4c7c1bb131d))) (q (q (w 0x3bdc38b82490c46 0x36c5b98dbf0382 0x2cfc44280bf01b2 0x11345188f771b9e) (w 0x16cc21b88c9067e 0x343414187590aae 0x22d424482191f2a 0xa0e47b8f9311ee)) (q (w 0x115c40b870919a5 0x26847c688db1a7a 0x11fa226c5b3086e 0x14a42818a190a3e) (w 0x34361248cb28a3f 0x147c4678bf51b9e 0x36c06a8457099a 0x11344d08f8d0192)))) (q (q (q (w 0x16cc2c28219086e 0x186c2d383770fda 0x17842c08f3b0d86 0x167a226c489003e) (w 0x3cec22688c51f1a 0x16043f68219086e 0x122400f85e10506 0x26fc285838a889b)) (q (w 0x169c0f4844d0eb2 0x1784228858118ce 0x186c3618489003e 0x3546f9444d8506) (w 0x327c44b451f8d86 0xa0c30d851f05ce 0x251469e8bd28b3f 0x133467d893911b6))) (q (q (w 0xa0c21b89a108ae 0x36c76c49bf889a 0x26d46e78c3d0192 0x10dc49c88db054a) (w 0x3cee3a089a497eb 0xddc79f81d517ea 0xa0c30d86c3137e 0x249a4dfc219089a)) (q (w 0x1b0c2cf89bf1e76 0x23122cfc2830c36 0x186c361859f1e76 0x43c22d459f8506) (w 0x11fc021896b08b2 0x14a428f8a191bfa 0x43e10c8585086e 0x25ae30d86c31be5))))))) (q (q (q (q (q (q (w 0x23d24dfc5b508f9 0x36fa5fac2cb021e 0x28c439585b904ae 0x43c5058043067e) (w 0x7c21b85291432 0x3b62087c4890432 0x233c5188dcf03ea 0x36c5fa810f1242)) (q (w 0x186c21b896b0192 0x8642cf844d0506 0x10dc515410f916a 0xa0c244801f0bc2) (w 0xee2087c10f0eb2 0x347462a8401098a 0x35ec5f3874117da 0xac478985831f1e))) (q (q (w 0x38346da42838d8e 0x42455581390a4e 0x31406981a9074a 0x179462f42b1886e) (w 0x159c01d82b1077a 0x6a40848aab0272 0x115c010801f018a 0x223a158c43708b2)) (q (w 0xbbc226c88d0bca 0x370445e82b1098b 0xa0c7c58f8f135e 0x43c2448219003e) (w 0x178421b8f988507 0x23d41028489003e 0x140c46442b18506 0x86400f85e1086e)))) (q (q (q (w 0xda41d2459f8912 0xac42cf88f486d3 0xb8c08742b18506 0x370455984c48b3f) (w 0xa0c15889af0b3e 0xa0e0878489003e 0x3cfc35683771251 0x10dc14181e715e2)) (q (w 0x2d3c1174283821e 0x3e4447b42b18d8e 0x378473488c8898b 0xac42f0822d0c9e) (w 0x35642cf801f0c9f 0x122421b8459099a 0x22141418759021e 0x324c68e884c917b))) (q (q (w 0x21363ac89010df2 0x143c37a833f06d1 0x356432743698432 0x16cc3ac843706d2) (w 0x12242cf801f109a 0x22140878283117a 0xbbc244801f098a 0x1ab45794369821e)) (q (w 0xda40f3859f95e2 0x43e08782830eb2 0x1c52141cac10795 0x5121b4c6ad0d3e) (w 0x51621b8f771b9e 0x43c2448d99003d 0x193e1358dca8797 0xb2c74782e10176))))) (q (q (q (q (w 0x37dc1fe82050dba 0x146c46240bb9a26 0x2ec15182b7058e 0x11640ea862709be) (w 0x3fc7cc8b310b4e 0x11cc4d08d0906ee 0x1b0c087843708a2 0x17842c087ed040a)) (q (w 0x344c1c78489003e 0x6a47ba40bb8796 0x11641e1888f1d76 0x3af237ac9a1086e) (w 0x25144488a170352 0x2ec26786f50bce 0xf2c2c2810f003e 0x268421b84590786))) (q (q (w 0xb8205dc4890432 0x1b7410282a30152 0x248431480ff1e4a 0x147c75d81070206) (w 0x22ec491888b0bce 0x43c00f84370176 0x2ee24483cb0b0a 0x225c28fcae71d71)) (q (w 0x344c6fb83fd144a 0x41c0698d4e8deb 0x11f405386f50352 0x8147cc838f1a12) (w 0x7c2f084371a26 0x3d2424482190796 0x223a053cf4b021e 0x179c05388bf01aa)))) (q (q (q (w 0x7c05d8f491e6a 0x22fa053c10f0912 0x23ea05dc8c10bce 0x179c47c46f5821e) (w 0x29a37ac6f5109b 0x179c49140a785ce 0x26d446448bd9242 0x26841bb8b3103aa)) (q (w 0x29c45a83cb0d86 0x133c1c18bf29243 0xc44494c81d075a 0x34f43f9881719a6) (w 0x1c1c06d88c90a06 0x161400f85e1086e 0x122410c80a70796 0x22d447a89210b66))) (q (q (w 0xa9461e8d909243 0x51406480db0ef2 0xcfc2948a1292d7 0x25ac40b8cd31252) (w 0xc443b887f30f76 0x51406480db1a7a 0x22f421b8dcf0b0a 0x29c49080bb128e)) (q (w 0x122410c801f0e0e 0xb82053c3cb021e 0xb1c15189ad0c9e 0xddc2668b3103aa) (w 0x43c21b89a108b2 0x81436e8df70d86 0x344c1c78d0901fe 0xb9c0538dd70796)))))) (q (q (q (q (q (w 0x122400f86f5116a 0x193e42688fa828b 0x2a7c0218d851cc5 0xebc296894b08fa) (w 0xc744d688db1d1a 0xf0c59881d5058e 0x11641bb88d5099a 0x10dc38389a106f6)) (q (w 0x16cc0538557021e 0xf2c3618145063e 0x263c659437b8432 0x3d2c44b8dcf0a1e) (w 0x5140538437191a 0x16043f685b30432 0x122400f85e10796 0x36c06480d5017e))) (q (q (w 0x34340af47f386f6 0x2dcc77b89011dfa 0x10dc3f988c91b9e 0x1fb42d980a70aae) (w 0x16040a2831f0bc2 0x32405f82190796 0x122400f837b01b6 0x3bf433c8b72828b)) (q (w 0xdec05f81451eda 0x29c2ab86c3063e 0x29e45a83cb0432 0x23ea0a2c0ff19c5) (w 0x29c32742198bce 0x29e244810f003e 0xf2c0538e5102c1 0x365415182c8821f)))) (q (q (q (w 0x16cc062810901a6 0x2fc56581e70d86 0x221408783cb014e 0x7c37a80a705de) (w 0x2ee450440a78912 0x1f32087c9510e4a 0x4d21bdce631dce 0xc741bd43cb8206)) (q (w 0x41c09a437b8622 0x348c25a847c8cf3 0x11fa37ac7f90ffa 0x1ff437a84b5020e) (w 0x145444f46f58816 0x2612426c7150fe7 0x1bec38a48bd8eaa 0x213618f884c9243))) (q (q (w 0x24a6073844713ad 0x24424b5c5150e2d 0xdd24c7c90b1d3e 0x1cf2145ca610516) (w 0x22bc29083650cae 0x22741dc8a3b0ac6 0xc7c46249af8dba 0x1592504c36511de)) (q (w 0x10f45924a0b9aa6 0xb82509c5611d3a 0x1d044934a2b8546 0x3df41b94ab38eb2) (w 0x5da578ce631583 0x272579c06f01ee 0x2d3e0a681830852 0x3a5b9c08b0329))))) (q (q (q (q (w 0x16ba5f3c9e515e6 0x16be3628627070a 0x23f25f4c22917d1 0x98c1114bed85d2) (w 0x2fb65f688c897eb 0x175c420836115c1 0x1b7438a83690d62 0x1b746a04c55840a)) (q (w 0x30a42eb4c8d840a 0x1dc0548f829853 0x3dc6b281770e32 0x1c640158d4880ef) (w 0x6ec07b8d6502ee 0x3dc5364cb38a0e 0x2ee41a08f549a1b 0x36f4347843d12a2))) (q (q (w 0x34762948f99175a 0x2e3c290899d0ac5 0x6a468e89110df2 0x29c45b890511be) (w 0x229451d88ae933b 0x2e94691c4cd0a2a 0x34f674f86dd063e 0x6a429484cd0ac5)) (q (w 0x1b7445d88c5174a 0x158a69ece9f1a7a 0x14a42668515153a 0x34f447188ef174a) (w 0x3a7c102899d0dba 0x350607f81349a7b 0x6a41b78727124d 0x9ac7c180ff026a)))) (q (q (q (w 0x175c420863515c2 0x348c38a83690dd2 0x26ba6a7c2050dba 0x13fc4d7c8a5153a) (w 0x1c541ed84cd0a2a 0xc7c6a786f9134a 0x31526a7c205133a 0x231451d84cd1a82)) (q (w 0xf6c6cb4c558352 0x1be44d28b8f0e2a 0x34f46a788bb18aa 0x2c9469a836898ab) (w 0x18d431f87cf0bae 0x10f41638725046e 0x3e6477786970d1e 0x238c36e88ef0a52))) (q (q (w 0x28246504d359166 0x145427f83b9113a 0x1be44d2871507b6 0x267436e8d350e3a) (w 0x81469e8c5511d2 0x263c0d48d1c933b 0x24024d2c0a7120a 0x282610281a91a3a)) (q (w 0x1ba47c18a790bad 0x3d6c31187190d5a 0x29b44384a798dba 0x3a9409a80f7034a) (w 0x348c4528a7901fe 0x28241028663134a 0xc7c3a08a091566 0x1a3c21e810e934b)))))))) (q (q (q (q (q (q (q (w 0x6a42948dbd1f32 0x1d044d288bb118a 0x43e10285b30cc6 0x2a6c1488d3310d9) (w 0x146c0ea87ed0446 0xa8c35a82b7058e 0x1c74102898f1a06 0x26f438c49a58df2)) (q (w 0x195c0ea8223047e 0xadc4ab82c70a36 0x1be410282a30d6a 0x2694504c2051a06) (w 0x4d409d80ff00aa 0x15450449a58352 0x2a6e09a813b01fe 0x28245f386b50091))) (q (q (w 0x145410286dd1a06 0x34347524be7914a 0x6944388be718ab 0x229428a8a9b0332) (w 0x29c18f89a5120a 0x27e427f8718934b 0x3f41118243095a 0x1544328d1b0522)) (q (w 0x1fb442e813b1a66 0xae44ab851b0cae 0x11cc35a86b7056e 0x22dc37c82050dc2) (w 0x22ec0d488c1014e 0x16040f489ba916f 0x3c3b088b69377 0x217469988651a36)))) (q (q (q (w 0xadc15c851b0fda 0x6a46a08d030d6a 0x1be44d288bb1182 0x814370810f0ed2) (w 0x2aba087cbed133a 0xcdc31a843312ae 0x3e6434789510e4a 0x26e242ec6dd0a52)) (q (w 0x17a4138829114e6 0x7543f68f110446 0x255c163851b0e5a 0x340c15186b5056e) (w 0x4d409d80ff00aa 0x23bc37c87071762 0x2822432c20510ba 0x145462a89e5188a))) (q (q (w 0x21940d38a9d10d2 0x217447780a711be 0x43c45988e3040a 0x2442087cbed133a) (w 0x6a468e8135035e 0x1b144e2890511be 0x814053810f0d46 0x1c5450f8bf8821f)) (q (w 0x228428781bb13be 0x6bc2838ba4835f 0x143c45041af8dba 0x6bc57048658a0e) (w 0x3e0c2eb884104d6 0x81436e871506d2 0x1ab44cb41af90ca 0x6260b987190312))))) (q (q (q (q (w 0x88c0f782410486 0xcdc659837304e2 0x81436e82e11e0e 0xff45fa41ef8376) (w 0x255c163884103aa 0x9ae10282a30d6a 0x5c00c88310b39 0x22ac2f48af10ef2)) (q (w 0x3c1c0f788a7115e 0x154135886511e2 0x41c18e81af0eb2 0x4d409d80ff0206) (w 0x32320f7c31f014e 0x6bc1b48841009e 0x6be053886508e6 0x22de1dc853b1ae5))) (q (q (w 0x36e20d7c31f035d 0x370c2ce859b078a 0x1a4434a82c1153e 0x374c6d88b26933b) (w 0x1dcc3e4863f1d92 0xc444ce8d691c8e 0x26960838103063a 0x1d840bb80b502e5)) (q (w 0xb8405480731a36 0x1b74102831f1142 0x9ac0248c42816b 0x21b405a86b50572) (w 0x1d8400740b58dba 0x21ec03b80a913ca 0x166c4394077915e 0x368c3b086031b32)))) (q (q (q (w 0x14844cb86ad001e 0x166e34a82c1153e 0x21cc43b85e91349 0x2943568c289373) (w 0x88c12182410e32 0x90614882050dba 0x279445589a5114d 0x9040308d99001e)) (q (w 0x2a4102831f1a36 0x1dc19b83611372 0x29c05a82e11e0e 0x90e10286dd063e) (w 0x62611f823d0311 0x88c0ea859b058d 0x218c4f28cb30312 0x81403b83370482))) (q (q (w 0x90c09b80550152 0x2d417083611e0e 0x1b74102831f10ca 0x1246464077814e) (w 0x12636e86b504d6 0x28d203bc47300ee 0xb40b982230296 0x3c68d8a6d00de)) (q (w 0x27205ac8a110da 0x60c317842907ba 0x1bf4187871902ae 0x22401482228307) (w 0x346c0c1822f050a 0x3c4dd8cb310c6 0x2d408f8125040a 0x47c0928865040a)))))) (q (q (q (q (q (w 0x3fc09b805505ba 0x12418f80a700ee 0x6940d7875908e6 0x22d46dd81ef0332) (w 0xb1c153899c8053 0x1de04583b88093 0x43c5f6802911b9 0x1c5c31088b68053)) (q (w 0x2d60dd8d7f0eb2 0x2d45708be506c1 0xff418f88a11b76 0x27142eb884111be) (w 0xa434f86a30d8a 0x1b840538473021e 0xa610286dd17da 0x119c6408d6f0719))) (q (q (w 0x348c3b487150d5e 0x14444d7410f8dc2 0x60e266851509fe 0x119c6408c330e31) (w 0x1be468186b70306 0x1454686410f821e 0x694452800f10e2 0x49408f81350352)) (q (w 0xc7c102810f01fe 0x12b447888b50d8a 0x43e37080a708e6 0x8840398e4d02e5) (w 0x1b7417080a9043e 0x6ec5a74183840a 0x26e443d418980de 0x7be73f88fa835f)))) (q (q (q (w 0x1bec58c83a10771 0x14a11ec7151ee6 0x5cc35c81870b96 0x368c6b2824508be) (w 0xe8479e40538376 0x1bec3878b19048e 0x1de421a80b08483 0x364467f81410582)) (q (w 0x914764838d02e6 0x368c02986030c5a 0x4dc00b823d0482 0x21ec0d780330092) (w 0x32cc43b8873001e 0x17c40dd89e50306 0x36ec053831f10ca 0x87c10e835b06c2))) (q (q (w 0x7bc05482310442 0x1b7410282e1066e 0xc7c44f85e10bea 0x1340498b228093) (w 0xb640ca800f0122 0x17d410286dd08e6 0x6ec15c86b51b76 0x17c46198cff0ad2)) (q (w 0x1c5444f8cb30d6e 0x17d402486b10e32 0x29c18f88650be2 0x3dc536886a8093) (w 0x69408f8125001e 0x12407f8135113e 0x2fb418f886511e2 0x40c1c04049814e))))) (q (q (q (q (w 0x14e6b4836f026a 0x24618983230f99 0x23c2024c0491169 0x29c08780490d8a) (w 0x2fb401485f10bea 0x10f437884be8053 0xca43e640498a5a 0xa446e4093862e)) (q (w 0x14446cb402985ca 0x50600c859c821f 0x60e57882251b21 0xa446441af8ef2) (w 0x1847764029910a 0xd7415b82e083df 0x9061b88cf6847b 0x36cc31a8e071699))) (q (q (w 0x90e0848e6d0212 0x3962135c43f1b7d 0x94c706823705f6 0x26d46fa82d51af2) (w 0x266a15cc109054a 0xb6652c8d071952 0x16cc01482b91169 0xb760738a848053)) (q (w 0x341c23f834504d5 0xb62135c1091a32 0x23f216cc5290212 0x2bdc0c9430f85ea) (w 0xd6e1fb83f504de 0x3d3c03a875b085a 0x140a1b0c09b0146 0x14a43b489510bea)))) (q (q (q (w 0x22121c0c71d067e 0x32844de40298052 0x14a44a88e9887eb 0x140e022848288bf) (w 0x1c522cdc10d05aa 0x29822e5c6c50a2a 0x1ba46bb469f8402 0x356a420c6a50d5a)) (q (w 0x175c32683b91862 0x1a9435686fd0df6 0x141c6b3486d8bea 0x1c52438c89f0376) (w 0x22de34f886d90da 0x33405f858510e2 0x265a4cec5070d8a 0x16046898c8d009e))) (q (q (w 0xff41dc49978be2 0x29dc1c285db0bae 0x1abc37e86fb08de 0x17c42c086c50d4a) (w 0x234436e8ba4934b 0x227c0dd8996935f 0x227a438c8711192 0x21c42fa89af17b6)) (q (w 0x2fc2398507133a 0x1b1401480cd0e3a 0x213c4eb499d8a42 0x11cc25685150d8a) (w 0x1b142fa8ba4909f 0x22924d7c5150dba 0x2fc4ce89b9909e 0x382a4cec029019a))))))) (q (q (q (q (q (q (w 0x1ab435886e917f6 0x27e6362871513cb 0xcdc39486e90e29 0x1b1444d820513f2) (w 0x1ba45e289e493f3 0x21c42b58d6693cb 0x141c066871d08e6 0x27e42b5c0bf10aa)) (q (w 0x215628380cd0b0a 0x15ae066856b114d 0x3de438a85071349 0x141c42a856b0d8a) (w 0x21b22b5c029017e 0x15ac34f86c50a0e 0x2fc4dc86c50a0e 0x15ae4ce8029019a))) (q (q (w 0x359a34fc3850771 0x14ec4f283b91c36 0x11cc7ab85210a8a 0x2d242ac2050376) (w 0x6ec2398855143e 0x232c48288a110ca 0x33405f80a70ad6 0x1bd40c140b58052)) (q (w 0x15ae51d85651b7a 0x14a444e8a9d1156 0x1bd42ab884e8deb 0x81442e46f58b66) (w 0x1bd42fa82f9109f 0x2d401480cd017e 0x6a4294856a8deb 0x21562fa884e8ad7)))) (q (q (q (w 0x232c46f856b1216 0x16cc05380b50dea 0x41c09781ae816b 0x227a0d7c0c301a2) (w 0xe346a4456b819a 0x5dc03d8da30deb 0x1b140af8cb31aca 0x29b4007485d8376)) (q (w 0x8ac57d8125023e 0x21760dd886b10ba 0x33443280bf034a 0x6ec2908997014e) (w 0x1de2436c4730e3a 0x21740c181af1072 0x219406180d1017e 0x23ec29080a7019a))) (q (q (w 0x6ec290899710da 0x15ac46e84730e3a 0x344c2b4885c90db 0x120c21a838f194e) (w 0x219409781a508fe 0x15a605f80a7019a 0x1de409c803b0905 0x60c06180d1035e)) (q (w 0x21b446e856911f6 0x1c743b488c90ad6 0x23c20d7c029016a 0xf043374569814e) (w 0x6be0d7856890bb 0x1acc646812514f1 0x145436284ad13ae 0x241423982050bea))))) (q (q (q (q (w 0x1d6478d88a5014e 0x33405f81af0cc6 0x1c620d7c0b50052 0x1abc35985d70cee) (w 0x2154464486d9caa 0x6bc38e85570ed2 0x2d645a87af016a 0x2a2a0d7c1091ed1)) (q (w 0x215628a86fb088a 0x6be05a81af1169 0x21c63ae86c51e9d 0x21944388eb11141) (w 0x229472a890490e3 0x120c0cc852110e2 0x11421a813914b2 0x11cc6df8dcf0072))) (q (q (w 0xa9408482d5014e 0x2fc6fa8345066e 0x21c606180d1019a 0xa405a81af0b66) (w 0x341c281826a816b 0x1d6c45b41af8212 0x2d445a426b8a0e 0x27fa281ca03016b)) (q (w 0x140c05a810919c6 0x140e4db83b8816b 0x1bd205ac0b51169 0x5dc5798f4d00ea) (w 0x26b237ac5150d8a 0xcf46df48b78a0e 0x24024cbcdf505aa 0x1b147a2899d816a)))) (q (q (q (w 0x26e637c85ca936f 0x33444f89b711e9 0x38346df49b78052 0x1b0c6b349e58272) (w 0x1d0c43289ad0376 0x26dc48888a1120a 0x33405a80bf014e 0x188476a49b78052)) (q (w 0x1b544b68c93179e 0x2acc45788a50df2 0x9ac4d782f88c43 0x26dc31086c51566) (w 0x9ae05a8029019a 0x188413589b9124d 0x26dc5598029019a 0x277c1dc426b816a))) (q (q (w 0x324c5e785390c43 0x228448286f90daa 0x26dc559826b1222 0xa406680b5014e) (w 0x424690899684d7 0xd9c137496d854a 0x196410082850112 0x36624cbc1b716d6)) (q (w 0x21ac69985e10a3e 0x145436289970df2 0x23ec05f8c6d11ba 0x2674014826b0ad6) (w 0x275c21a896c8a3f 0x16cc23984ad1192 0x2fc63688dd0aae 0x2a4a4b6c0c301a2)))))) (q (q (q (q (q (w 0x25b42b549b79c1a 0x25b64ce802904d6 0x147e2b488fd0a3e 0x17d4102886d135d) (w 0x22bc28a86dd0d8a 0x2fc1358557019a 0x147c74f84730052 0xf845d4426b816a)) (q (w 0x9ae135896c8ad3 0x148468c898f1195 0x1d046988c93066e 0x198c13589110df2) (w 0x9ae05a80a70a3e 0x195c28fc5551b3d 0x1cfc4dc856a90db 0x15ae1358029133a))) (q (q (w 0x1aec436826d0a05 0x2444450873f0df2 0x33405a80a70ad6 0x28da014c26b0052) (w 0xa445a40b58c6a 0xac013809c84d7 0x85c2ea4503871a 0x10f423f42178bbe)) (q (w 0x2212436c52d0ad7 0x10fc708496d84d6 0x26760db8b6a931f 0x1cac0f88ecb1431) (w 0xcfc2948a0512a2 0x275e28a8996935f 0x26524fcc2e712d9 0x3bc78649958596)))) (q (q (q (w 0x19c4c34a0992da 0x18c4c34a1f8946 0x329c2238a1f001e 0x18e504896d0946) (w 0x18c4c3c58b12d9 0x3c44ba4063916a 0xfdc10b497581c6 0xe3c2b883cf0772)) (q (w 0x70423f84810a42 0x1aa462b80ff0a0e 0x329c22286b3086a 0x18c4b684a312ea) (w 0x3bc18f88a480c7 0x21042d1846e842f 0x1c5438b8d670d5e 0xc7c4528efd0a2a))) (q (q (w 0xcfc3b481f1042e 0x249c362836b1462 0x18c45d88cf13aa 0x3d72031c9f912da) (w 0x141c2bc8d4d0fd6 0x85e0e087590946 0x5fa031c96d00c6 0x1c5438b86fd0c46)) (q (w 0x31c06b877882ff 0xe361c68cfe818f 0x319a063c0c70125 0x35341dc49758d86) (w 0x219618f8af910ca 0x35a24eac33f08bd 0x3344ac49f981ae 0x22ac0cf8ef91413))))) (q (q (q (q (w 0x287e44888e918da 0x17ec4de86510d05 0x227a51accfb0c36 0x13fc4bc4a6d98da) (w 0x29ce36286510772 0xd645398d970e71 0x13fc38a4a73983e 0x307c3628c9b0772)) (q (w 0x29cc46e4a798df2 0x2a2e0848c86950b 0x1b1428a81b902fd 0x2a7617288da9537) (w 0x2a6c457819f1412 0x2312557c2f3112e 0x194428f4ab385d6 0x339c37d869e8a3f))) (q (q (w 0x1b1438a4ae198b2 0x2bde357846695e3 0x4d257cc5391925 0x2c8e0848df516f6) (w 0x8ba593c9bd15c1 0x1bf43f68c310caa 0x19562fd861b0d5a 0x2d3e28386c51241)) (q (w 0x1b1428381c702fd 0x344706877896f7 0x2c5c4804ba58186 0x212e3de884a978b) (w 0xcf419c8ba50f99 0x37d418e81350272 0x32041c64ba58212 0x5ba1c6c5070d8a)))) (q (q (q (w 0x25e25bec46f16fa 0x33841dc4be5937a 0x128c0e885791ede 0x35322bcc5070d8a) (w 0x177a0e8c4a303a2 0x82e32d820b0742 0x3d3c06681cf115d 0x2cc07e465b9646)) (q (w 0x141c0e885788167 0xe36357838c83a3 0x22f22bcc6af19fd 0x168c2bc48bd8d4a) (w 0x141c3628c750e2a 0x141c3628715117a 0x150c76345798942 0x22f66ac82b08b47))) (q (q (w 0x2f62591c3430f99 0x3bec64d83b909fe 0x2fb618e8dd097cf 0x1df25fac4e30acd) (w 0x19e41d8880900b2 0x2d0c066813b0796 0xf2e29485651b7a 0x226a33ccc1f17cd)) (q (w 0x22bc2aa88af171e 0xe6a5c7c515137a 0x170412b83e91a5a 0x1cac54f82d11432) (w 0x349419f810d12a2 0x378c3174be78a52 0x2fee36a88a897f3 0x22bc0cf82ed0231))))))))) (q (q (q (q (q (q (q (q (w 0xbb647788c50062 0x26c45688307068d 0x1b1457b87149853 0x2bfc724867295ef) (w 0x124c3f24c558c6e 0x94c0848c2903f2 0x35844d8899b072a 0x2fd262cc63716be)) (q (w 0x3d645d14c758822 0x364440887791747 0x40c4f583410352 0x377a654c43d08fe) (w 0x13d2659c51501f2 0x339e5d384f59b8a 0x33de28a8d651939 0x166a67fc98f1d09))) (q (q (w 0x263c3be8cff12ca 0x18e41c889768b37 0x17c45c846e92cb 0x1d403780a30a06) (w 0x2dac1468c210112 0x22bc43d851501de 0x10941dc405f8d8a 0x21ec02f842b051b)) (q (w 0x10962b281990356 0xed4222814d16f9 0x1b142b284250332 0x109645780ef0a2a) (w 0x30a2281c5291415 0x22e673989b104a6 0x1916392825b0c89 0x37ea5bec68f12a2)))) (q (q (q (w 0x308623e847f0086 0x158a614c0ad0d31 0x29ca67fc52309a6 0x134c5924d0d8eb6) (w 0x3a0268dc5650ac6 0x75c0498b3b16c2 0x166c06b89f9136a 0xa945a18d1b0ffa)) (q (w 0x22ba049cdbd1416 0x1be448040d792fe 0x158c26686c50e2a 0x34763a0890083af) (w 0x102402f41d783ae 0x23bc0d181ab084a 0x1fcc58a405f8332 0x23740d1805f084b))) (q (q (w 0x17e68e81d705e6 0x75e0778d4b16d5 0xbcc02f8be711b9 0x227a02fc1fd0cc6) (w 0x3d440ebc86b03ae 0x17c18f88fb082e 0x158c26685650812 0x4c40484b158b16)) (q (w 0x102c692c7fd1a47 0x36f42b28cff11f6 0x2c5658a896e9a5b 0x227a69ac1a311b9) (w 0x284a37ac86b0dea 0x36446d48c3d0abe 0x166c3bc8a230ff6 0xa940198d6906de))))) (q (q (q (q (w 0x3bc076800f114e 0x1bd405f80f101c6 0x34d447d88dd0356 0x17c17980a7131e) (w 0x17e0fe8b150332 0x2374071c75b19ad 0x2402076c5fb0c36 0x198c078ccfb17ce)) (q (w 0x13342c58d2d0deb 0x34d2509c05f0ac6 0x3b2509ca1305e6 0x7240eb40ed8dea) (w 0x227c0768d9d10d6 0x15942b18409099a 0x21e414f8a348deb 0x2f9c4808d1d19f6))) (q (q (w 0x198c17988dd0356 0x17c50986f50e0e 0x45c0ff81ee90f3 0xfcc0378e39001e) (w 0x22414284850136 0x75c4358069133a 0x23740d5889f01de 0x66443c87f305e6)) (q (w 0x17c2ab8a130dea 0x384c570405f83fa 0x38c341840907ee 0x186c2fd875b053a) (w 0x1fce3628bd6822f 0x1c1c5d88a8511dd 0x2fda43cc6630a52 0x343478a4a138e8a)))) (q (q (q (w 0x22a251ac5210e82 0x324c47381a30b96 0x3b72542c6f90e82 0x2c561378ae181fe) (w 0x2b4a5fbc6ad0bbd 0x212442987710f86 0x1a4c2be8dcf15be 0xf24673859903b2)) (q (w 0x19b447b84f50786 0xc7c47d84f50792 0x14a405387070fe6 0x162c02f85230a4e) (w 0x65256fc567099a 0x2dac0458367162a 0x18d4138886b0772 0x19b433a80ef10aa))) (q (q (w 0xeec1e48f51113e 0xc7c47d84f51a66 0x159c2668adf193e 0x148436280a70e0e) (w 0x1be402f85230a4e 0xee242ac2a50b16 0x1d044264adf9936 0x21362c586f90d8a)) (q (w 0x104409887fd1b21 0x149c42a884d11f6 0x21362c5805f0a46 0x21343a081a30849) (w 0x2b841ad44258b16 0x2241428485032a 0x2dac034822b06ce 0x1454077886b03ae)))))) (q (q (q (q (q (w 0x68c0d58425113e 0x155c152884d0332 0x75e2c5805f0a42 0x25ba212cc751a49) (w 0x17c294890103ae 0xcdc53c405f83fa 0x287c53988831bea 0x75e38e87071762)) (q (w 0x121602f8a091109 0x13d421e8daf08fd 0x15942b18dbd0816 0x2372426c0a70e0e) (w 0xf2433686351426 0x29c383856709ea 0x29ce6ec888290ab 0x4e406880c3136d))) (q (q (w 0x105c5398109026a 0x1484293852310aa 0x17c0eb8485109a 0x21360cf8884890b) (w 0x215633683c909e9 0x26de06880c30ef9 0x1fa41a5c2fb0695 0x213453688dc8fd3)) (q (w 0x2ea2242c05f090a 0x36f424183e109a6 0x2fd21f0c5650ac6 0x16c1f08def0826) (w 0x3043b987710f06 0x31b444c43e1802a 0x38341f088dd05d6 0x42438381350272)))) (q (q (q (w 0xdd414d88628f07 0x21361ac874518da 0x14545ab846108d1 0x2f5c431c4ad01f2) (w 0x22744598515193a 0x6640cf81a7109a 0x11cc24281190f06 0x17c2ab86e10d8a)) (q (w 0x17c44244858df2 0x11fc21e8d508f07 0x3ad2426c5650ac6 0x34cc3238ac908ea) (w 0x149c29186f71526 0x1de4424881f109a 0x38346df87710eda 0x344061833d0672))) (q (q (w 0x32246fa813905aa 0x29c38387830212 0xa9437c871d0d8a 0x2212323c485063e) (w 0x121432386f78352 0x33fc212464780be 0x218e4318c9c909b 0x263c2b1816501bd)) (q (w 0x1c1c1f04165802a 0x172c44c4a6d8272 0x172c4de8bd88b97 0x172e37c87411936) (w 0x172c46088631155 0x29b406f8b41066e 0x1be42ab86e108e6 0x322409c8e0d002a))))) (q (q (q (q (w 0x17c32387830212 0x1cf22e5c0a7090a 0x226631a85c117f6 0x351c42ac8550acd) (w 0xcdc45a88631132 0x10fc6c68b410902 0x198c69983e101be 0x148429385230b96)) (q (w 0x4e4706801502ca 0x1c1c3c181091912 0x1b8436280a708e6 0x17c24286f90aae) (w 0x33ec43141658c8e 0x21fc43e8cb30a2a 0x5940cc81a90346 0x11cc37c84850c8e))) (q (q (w 0x59602f85570dc2 0x166c08b89f91119 0x2d0c04983b11122 0x14a46de8a0b0e0e) (w 0xa9402f8165112e 0x36c4768847c8127 0x24c27a843d096e 0xafc152896d111e)) (q (w 0x158c50580a70e0e 0x59444b85291b7a 0x17c441811900be 0x36f421e85688127) (w 0x120c23f85650ac6 0x94c3f1834a822f 0x37d406182d50ee2 0x23bc17588c5054a)))) (q (q (q (w 0x383400a81170a52 0x24c08481350272 0x2aba049c1650e0e 0x1c1c47781179762) (w 0x36d406882b88233 0xd2e02283e90b82 0x266c4778117127d 0x120c4c787070696)) (q (w 0x2ec417641178212 0x212c0fd42ed8e0e 0x266c1f485c116fa 0x11423f811705da) (w 0xec2176c1090906 0xe442b0866d0792 0x266c3f48939164a 0x10f415f834b12da))) (q (q (w 0x3464129848308fe 0xd2e4c781091a0e 0x1f021f0cab311dd 0x2b446c343e98ff2) (w 0xbb41a583e118e2 0x11fc12980450d1e 0x17c68c8d070906 0x1e0c049810902ca)) (q (w 0x20c0f8836085db 0xb5419b80610ec2 0x2bcc1528df5001e 0xf8428a82dd0536) (w 0x14a447788af10f6 0x4240cf81a705da 0x1b1404981990f06 0x2402049c1650aae))))))) (q (q (q (q (q (q (w 0x24c3c182ed9c2a 0x311c779409382ca 0x170a0b2c1f10b7e 0x287a1a5c69308ea) (w 0x34454943618fe6 0x11fc09a8139087e 0x171223ac483072a 0xa9c194816518b6)) (q (w 0x5c16386910d2a 0x334269813b1526 0x260463688dc82cb 0x41c07f847902ca) (w 0x3ce2242c3650206 0x11f4349843d1c86 0x105c4648475090a 0x36f426683610816))) (q (q (w 0x1e0c04985650ac6 0xc16049830500be 0x4d421e80d11751 0xd866de856308fe) (w 0x1f943b8880f1745 0x1a6415383470fc6 0x96c2dd81070206 0x27ac6d8847f08fa)) (q (w 0xf2c6e3843d096e 0x158c6de81191416 0xc1438380a70aca 0x3a242c0930f06) (w 0xb94474456981ee 0x121604988c9090a 0x18dc3f18db10f95 0x12142058f331172)))) (q (q (q (w 0xc1404985651b7a 0x25b447c4305916a 0x2322182c30500be 0xec1b044858126) (w 0x11d409c8483081a 0x1646c143618aca 0x33467f813b1012 0x2e6c6e3459b8722)) (q (w 0x16ee349843d063e 0x158c26687f311f5 0x10f418f8dc68b97 0x80c0f7464788fa) (w 0x24a40db8af3001e 0x1b84256889f10d6 0x11e41b281650aae 0x133402f8473071e))) (q (q (w 0x3fc36286f91a66 0x191c3c18103020e 0x11d4242840b1b7a 0x15942b186c51a66) (w 0x1be438380a70f06 0x59645a83050b96 0x371c0838ca91201 0x36f41b081030b36)) (q (w 0x1c1c05383910aca 0x7640a043618ac6 0xd843c1414194ae 0x12dc568890086c3) (w 0x11f41b0831f1b8e 0x29c38385bb128a 0x22d42b185651b7a 0x25b447c830502ca))))) (q (q (q (q (w 0x3aac46a416580be 0x20c479c4305975e 0x4ec23d8e47002e 0x1ef40668361826a) (w 0x149c6f783b109ea 0x284c46344758a46 0x11d223cc6f9146e 0x149c2b3885518ea)) (q (w 0x1f0c1b044758a46 0x3440618e8886c3 0x2c9423a436186c2 0xd861a583610a46) (w 0x28d418284790c6a 0x148404980a70e0e 0x46449f43058f06 0x1fc41828f328233))) (q (q (w 0x14a429080930e0e 0x2e3c3f9430582ca 0x59429480930e82 0xc16182831f11f6) (w 0xc161828eeb02c9 0x1be42908a371191 0x59418283610c6a 0x1c1c05380930f06)) (q (w 0x23e445a81651dd6 0x121202fc05f12da 0x279a02fc05f05c6 0x2e5c2cc81d506ee) (w 0x15f436287190c06 0x17c0d48a068127 0x237202fc4850f06 0x25b444741659a86)))) (q (q (q (w 0x179c50488a8860b 0x343405d8947143e 0x4b4135805f18da 0x464462436182ca) (w 0x341a08cc05f0bce 0x42402f85e7022e 0x1a2431a8db0822f 0x36f41e5840909ea)) (q (w 0x14a450585650ac6 0xa743ad8119116a 0x179c2f080a70e0e 0x14a408b411980be) (w 0x46449f80bb128e 0x4b4135805f0bce 0x24e205dc36102ca 0x234c45f82b910e2))) (q (q (w 0x9ac37083610176 0x45a05dc165025a 0x179c474887903ae 0x2ec45988e7118e) (w 0x17c0b2812d04d6 0x327c2d984c48177 0x16cc327811780be 0x327c262411980be)) (q (w 0x1a221b0c05f03af 0x14841b982711aaa 0x192c6988c93066e 0x17c2f0874106c2) (w 0x17a1b0c6f90176 0x213437a44758c9e 0x2ec2b288fb0816 0x11e602f8d991192)))))) (q (q (q (q (q (w 0x57a242cd9900bd 0x227c07781b50a2a 0x232437c884d1b36 0x12142c087ed11f6) (w 0x178423c85210a4e 0xd8423a80bb00be 0x370208cc119060a 0x179c2d98f8f17ce)) (q (w 0x133407688c8860b 0x3bac2b285630812 0x86402f80bb060a 0x2402076c11900be) (w 0x17c2f082a5135e 0x17c26282199192 0x24e2182c0bb0232 0x32721b0c8d317ce))) (q (q (w 0xc7c4578515134a 0xa944da89af017e 0x17c2f085810fda 0xd8463381d51192) (w 0x2ec36283050c36 0xc1633180ed0232 0x22c446289d5117d 0x2ec02f85e1060a)) (q (w 0x2ea076c0ed0232 0x3b423a81190432 0x16d450c40ed916a 0xf2c27a843d1b62) (w 0x14a42818a3b1b7a 0x29c38382ed11b6 0x17c33180ed0176 0x38544624119822e)))) (q (q (q (w 0x2ec08b81191162 0x279416a411781da 0x11c406880c3067a 0x22fc08482a50572) (w 0x45c47d411991a6 0x4b413581190bce 0x2ee02f80bb01da 0x2212076c7410cf1)) (q (w 0xbb479b411785de 0x232405d80ed022e 0xacc23086b88233 0x86637c86d50a36) (w 0x16a408b82d91202 0x11d40b085811a5e 0x1784362848503ce 0x2ec08c88c900be))) (q (q (w 0x239c2f288e48177 0xbb6262805e8233 0x237444f875b12d5 0xbb430d8165033e) (w 0x267c4c383058176 0xf8416c885086c3 0x4b413582bf01da 0x17c2f0830506c2)) (q (w 0x227c28a80f081db 0x2ec26281a30cc6 0x2202078c0ed00be 0x3b407881a903fa) (w 0x43c06b40f18176 0x24043a08a851372 0x1b1445a82a5135e 0x68c1b5805f0bc2))))) (q (q (q (q (w 0x2ec07688c90b66 0x1b841c040d781e2 0x225c440836b0aae 0xbbc43e8c030062) (w 0x6a40d180f101ae 0x11d406bc0bb01da 0x3b479b898681db 0x3c64eb886a81db)) (q (w 0x269407887690e29 0x1fb444f851501de 0x1b843628d990b02 0x68c1b585e10aae) (w 0x2ec076864f0356 0x25b2078c05f01ae 0x6a432780f1022e 0x17c05d80d701da))) (q (q (w 0xee206bc9950177 0x1a0c3f58ce107ee 0x186c14e875b01c6 0x178437084ad11ba) (w 0x10f44df8db081db 0x35c07682ec81e3 0x35e02f855708e6 0x3b617382e312d9)) (q (w 0x2ea06bc0bb01ae 0x1b1479d410f85ce 0x3c447c426b8c36 0x158c2b28dbd1b8e) (w 0xc7c37b85290a06 0x22d4087826b1202 0x35c02f80a70e0e 0x35e05d82e305da)))) (q (q (q (w 0x17c2f0884f1201 0x11d405d80d71d3e 0x24202fc0bb01da 0x39fc20d40bb96ba) (w 0x1ff43e58e631016 0x19bc33986090c0e 0x3b62228a8c81af 0x742078c05f11e9)) (q (w 0x221407888dd0eba 0x141c3628978821f 0x1b146fa83370cb6 0xbac45a41d18a0e) (w 0x3c245bd80f084d7 0x2bc216cc8dd00be 0x1d7428381d11522 0x31641a58f1c83a3))) (q (q (w 0x7442be88fb0c6e 0x9ac3d782a51bea 0xb320e8c8f701e2 0x43a166cdb30e42) (w 0x237416c828303a2 0x74623d8db2821f 0x26c216cc33f1201 0x23ec31b8b5f03a2)) (q (w 0x85c58b82d91202 0x170a0e8c0f1021e 0x1cac16cc68d08f6 0x18dc19f8db30e4e) (w 0x85c58b892b1262 0x221408780f103a2 0xbb63ac8b4e83a3 0x3744715827915fd)))))))) (q (q (q (q (q (q (w 0x259457e8db1072a 0xd0419d863716be 0xc160fe888485df 0x85c22641d183a2) (w 0x74607881d10506 0xcfc10bcebf1699 0xe545f643618212 0xcec1c0cafd12ee)) (q (w 0x358c5f643cb8682 0xe021f0c5c10906 0xe061a0833b0e46 0xc746b1810314bd) (w 0x1cac5d689fb0c86 0x3c2226ca9f1c6a 0xc747934461978a 0x3b6223ac47f087e))) (q (q (w 0x171c1ca84750206 0x15f41b083cb07c2 0x50219dc3410676 0xe0419d83cb86de) (w 0x4d219dc57d06c2 0xb04162869908ee 0xc4438a88570dd2 0xb062be8373172a)) (q (w 0x15d421382ed0771 0x14b416081991cbe 0x1b1422685210a5e 0xb0619d87590a0e) (w 0xb04176cacb1169 0x43c078846106c2 0xb0626288f703a2 0x34aa1c0c36f1749)))) (q (q (q (w 0x37221f0c43f0206 0x11d657e8977072a 0x10f418383030d31 0x1dcc3f28801069a) (w 0xe542414303800e 0xeec1814307820e 0x15542a683e10772 0x233c36c83370e5a)) (q (w 0x10fc6c04303924e 0xf8605a8474869b 0x15f473b89270606 0xc1c1a683cb119e) (w 0xc0e1c0857d12ca 0x14e15480c300a5 0x1f0402983cb08e9 0x2bf44bb839503f2))) (q (q (w 0xc0a029c57d1cee 0x18d4507873d0a42 0xe0446786d900a6 0x14e19b89270df2) (w 0x24a181c0bb1cc9 0xc0a049c51501f2 0x233a1c0c10915ca 0x24c452838105c6)) (q (w 0x15f473b80531176 0x14e02f89270df2 0xe0445d80931149 0x17c2be8e8b1bea) (w 0xe061a68ed88127 0x206a1e5c3e1119d 0xc7434c82ff097a 0x40c15480c30162))))) (q (q (q (q (w 0xe0429083cb087e 0x249c37c857d0e0e 0x204420d82408163 0x5042ce8d9106fa) (w 0x25942be80b103b2 0x248c73f89270df2 0x11d429080b48163 0x2c40028001060e)) (q (w 0x2c646789270df2 0x9d431d8ccf0cdd 0xc7c45285150162 0x249c37c80930d8a) (w 0x233c253805f1246 0x249c37c80530126 0xa0c5e2805f1246 0x14e0e8810f0582))) (q (q (w 0x24e46a82e31181 0x14c48f88b71261 0x3742029c05f0d8a 0xe5418e80d7172a) (w 0x18dc5af8afd179a 0x1134297852d11f6 0x2c61b0805f0676 0x2d61b082ef11f5)) (q (w 0xe5406b8b951ec9 0x2d7c6d88afd179a 0x2d4049863712ca 0x23dc1b0805f0162) (w 0x744160828300a6 0xe545644053821e 0x141c67c4093820e 0x2b2416785c88163)))) (q (q (q (w 0x256c16c89b0816b 0xcfc67188fb0c6e 0x2c40b2846103fa 0x2bfa06bc05301e2) (w 0x1eec13c87cb0c1e 0x2212081c1f91ba2 0x2c447a40d781ae 0x35c4b7410f8c9e)) (q (w 0x2214029805f021e 0x43e6768b2681af 0xb320e8c0b111f5 0x2d44cd85bf0696) (w 0x37d416a81d10c6e 0x3c45e28109054a 0x14c06b8ca5127a 0x14c07880b10c9e))) (q (q (w 0x20fc1b68c54816b 0x256c18e83110eee 0xc4408185c50d1a 0x3c1476441d18c6e) (w 0xe440e8822504ea 0x40a0e8c6371b62 0x3d9c4ad852f0682 0x7442e485c30d1a)) (q (w 0x18dc0498db10622 0x1c1c2308ce511f6 0x14c07880b10b0a 0xbb2049c0d7016a) (w 0x2d4049846106c2 0x3c4058864f01ae 0x2e02029c8f900a6 0x24e0dd8cf70d5e)))))) (q (q (q (q (w 0x90a05acadd0605 0x2c5c03140d7867e 0x3c4029805f0dc2 0x18e11688bc80bf) (w 0x2bc2081cf3700bd 0xac20e8c7590a0e 0x74435286ad1046 0x35640318a770bea)) (q (w 0x3c402987590a0e 0x45c02f406380be 0x74603188fa822f 0x424457819d0169) (w 0x1be436a8d16816b 0x7e619b833d016a 0x3a0a049c5070125 0x2d40fc8e6504ea))) (q (q (w 0x7444d68093115e 0x3c428380530d8a 0x424081806300be 0xa8c6664063822e) (w 0x18c06b833f05a6 0x17c02986c50212 0x17c56581170206 0x424732889e80c7)) (q (w 0x18c05f80f91596 0x18e081805f022e 0x131a049c6c50431 0x1114007869f040e) (w 0x329c62b86a9088e 0x3cc2f889bb0b02 0x35c17640b58946 0xafc46e80b5110a)))) (q (q (w 0x16a4049890105d6 0x3c405886c503ce 0x17c0b085f10fda 0x14e02980630b02) (w 0x1f4202fc0d71191 0x1ca2031c2810eee 0x1f12049c6f30686 0x2c60fd87bb0622)) (w 0x9a42e983fd0cbd 0x1ce43578f83092a 0x5ac6d90e6e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(15,66527433515093),(18,7674638256168252850309),(20,76473081297118850762317849),(23,73753035317191154599231637),(24,1153060607123431581),(36,572007736318550042),(41,139102516093015),(47,70126220753135502954602521),(49,4132331908230449299472),(59,119860458823823),(63,1067447680156934276),(72,222105711263773),(73,69825297080375),(83,16979255381),(84,12819292332),(88,30830006715618698167902214),(89,6641530511650326749316),(90,633902377990552206066352316566),(92,100067639189659),(93,2398283911109697249286),(99,238716070964404230),(107,70126220505415531740192793),(111,25389360799403214108672004),(113,9335137998565172445377),(118,1148538865957118109),(125,8117526774614708363397),(135,5192923329041194570894815897723056),(140,8486529200182671515712),(145,118209782145156),(149,69827176046639),(152,508942495712141344),(160,31435797993665150559920133),(162,680113367083835445),(168,9224371956933029240979),(175,8117351113336103870612),(176,127008962543797),(178,524312),(191,77380587606848379209392288),(193,14905541230836763238432),(196,68007870329103000978653317),(215,38387158331941710465277956),(235,9408979020804183236713),(247,891803995751981191),(254,1253430),(260,85772108210197),(261,9076838540037728886919),(264,1121523314164293729),(267,38387195193890916597440534),(276,220455974060076),(284,628947897750361596845895303334),(286,77078097640790622163222678),(298,30239925592079),(300,1216014784571498502),(304,628940642424331268322118254734),(305,1144046262788145329),(306,1153027619224346781),(307,990878240020308116),(309,1581108),(310,140204713124045),(324,106115355779217),(325,633901773675301922483341869216),(326,1085487370991141009),(327,8032113996839893140672429026410520),(330,1787959290313760772),(331,57180443811905),(332,77380587593332631719485585),(336,1153054008711561361),(343,105015239254048),(348,3763527634444456501268),(365,126456656355462),(366,990909026748571795),(374,442420),(386,442392),(389,9335097462319832735908),(390,9076897086833086128283),(391,1581176),(408,132506520682669),(410,4575053767648745979932),(422,51682885181459),(423,12953575596),(425,1153061708514443439),(427,1148557008569901247),(429,4239536171769933726358021428453518),(430,140200551833772),(433,77380144857964064949264560),(436,140754468757724),(445,14905541230838709493813),(454,76473819383094722090934476),(466,423386199433338905),(472,224306412503116),(479,4021678470334161207324),(500,2679079),(501,33551713172779042941075484),(506,77380661434359819540275390),(530,279803768650386846661162041373),(532,123709689569425),(536,131956429430928),(537,1071984270166769830),(544,14351972260597132320786),(554,37480242601799905253564444),(559,70126220505421030774784055),(564,990910679573102740),(566,9002984002601856114836),(568,34088551882774),(580,139096274690133),(582,999917878962077846),(584,40878426359450087458638480498427609236),(585,3285287),(594,119305065463832),(596,69823731201487537983512728),(604,14757823148216879308818),(608,633902378470293671467688911054),(610,126459139006569),(619,1783476585434300445),(628,1148557009912496348),(634,37480131907821365579317276),(653,9408884439714182414508),(654,1135030266232471708),(655,1148557009912471759),(666,12913288357382778961998),(677,1108005919353659542),(692,959353042293112966),(693,51683154124822),(700,9445872513349582594261),(703,222108194734179),(709,1253440),(711,3726688205987186515988),(719,1153060609002872996),(721,1148557008704381135),(722,3689691127350883926025),(725,1062977070777794724),(727,9335083949870810767524),(728,3689546993467687747588),(743,30240126844950),(744,1139528917520195737),(748,1148538315932745878),(750,140204578447537),(776,68726255427661),(779,1639378441399312433),(784,9445872508950797729949),(786,42540468476325277691030001389921689786),(789,73753035317191154129543332),(802,906210496653181138927253831743),(807,131956831363177),(810,9445872514449899561167),(821,4575283472122811891761),(847,1031444175731146949),(864,16712114228),(886,100617327526020),(887,563003834994483255),(891,83569393803297),(897,74357940935341591244529842),(900,224308828790877),(907,140754468831452),(909,9408812373322977894598),(924,1153061708313116862),(925,1153058409375523029),(933,563009333223923732),(950,213856219611140),(951,108308070047826),(952,216055242866692),(953,218254266122244),(954,1139547611097506004),(955,213858904293420),(956,222652312633348),(957,3318039),(958,224851335888900),(959,68725181653069),(962,3252489),(963,3318025),(964,3350793),(965,3318031),(966,3350799),(968,85767611654165),(969,77380587593332631719747760),(970,3350805),(972,3252503),(973,572025879736934494),(974,140754468831411),(975,3350807),(976,88255274473445787856699396),(978,3318043),(979,3350811),(982,3318049),(983,1581110),(985,3219749),(986,3252517),(987,1319609671501783044),(988,3186983),(990,3252519),(991,1148557009912430812),(993,3350823),(994,216057927548972),(995,213861052039244),(996,217707194990636),(997,216060075294796),(998,222105241501740),(999,224854020571180),(1004,220458121805900),(1008,3350845),(1013,9445872508950864920789),(1014,1139538264443338925),(1015,3252549),(1017,1148557009375428821),(1019,3252551),(1020,3318087),(1022,222657145061452),(1023,14942268070955837972498),(1024,217709342736460),(1025,14647120165776485146642),(1026,14757800630218742456338),(1027,15052948535398095282194),(1028,4132476041012858945552),(1032,3318097),(1034,218259904036963),(1035,224307217989731),(1036,216060880781411),(1038,15053110685878018850874),(1041,74357830281905344559308966),(1042,3318109),(1046,6457081081462845964424),(1047,3318111),(1050,3219821),(1051,3252585),(1052,144128933447737351),(1053,138548934615093),(1054,8560329705973257527462),(1056,9261310487120478986302),(1057,3285357),(1061,3006759),(1068,9445881516151260635312),(1069,508960088569397265),(1070,4169459613797410512944),(1071,8855464076159304409142),(1072,391859900516605972),(1074,5192923324204827137554109807730741),(1078,69825095983126),(1166,1139532216055480524),(1168,1153060609204125915),(1172,1139529467276009619),(1182,524342),(1188,69827377741886),(1189,51682885672982),(1190,6383316631413488566420),(1191,563009333223923780),(1192,69825297276990),(1193,382835107532316694),(1194,923346236043640980),(1195,1071984270166614182),(1196,391843406298685460),(1197,572024230469492798),(1198,1153061708313116883),(1199,125352446664809),(1200,67624126308374),(1201,1148517422460141725),(1203,959353042293014660),(1204,62870636653085369849487502),(1206,1139537711398584407),(1207,1253428),(1208,9408839395470833500310),(1209,1148536666665402521),(1210,9335137998565105508516),(1211,495453140528439366),(1213,391851654179504150),(1214,192970331111500),(1215,1153061709319930076),(1217,9335174030110970544343),(1218,9445854497302006997205),(1220,17114325164),(1221,119307280056404),(1222,1148557009912398040),(1224,119307280056406),(1225,633901471665230462959920070780),(1227,9408879930062610268305),(1228,69827377872990),(1229,572017632124526614),(1230,990887586070429841),(1232,47834460618772),(1233,69827377872958),(1235,572024229194113079),(1236,572025878461554743),(1237,127008022601863),(1238,1148557009576796380),(1240,572019281996005438),(1241,12953534641),(1242,30240126828564),(1243,1842001386330562566),(1245,1044962122512638085),(1246,139103053717710),(1247,4095650118955552137298),(1248,139104663568468),(1249,1324114369768120326),(1250,139104663273524),(1251,3320765255823988736044),(1252,77077913330979720920457388),(1253,117107988676660),(1254,9003024538847128756372),(1255,141304224751712),(1256,1153060609606779061),(1257,9445872510600199151790),(1260,121510330744989),(1261,140754468700371),(1262,1153060609002799309),(1263,1153060609002676381),(1264,117110270566547),(1265,7748456756011550802067),(1268,1013428677844189334),(1269,69825498669118),(1270,9335052421375286984858),(1271,77380587521269540660576461),(1272,1139532215585702045),(1273,46733808001044),(1274,9445872513899069612189),(1275,8191340745016902598798),(1276,454892702778236933),(1278,127007486173270),(1279,2039872),(1280,14967038078),(1281,2039862),(1282,571992890495352870),(1286,47833453846550),(1288,9445881522749001547998),(1290,623995533130310267332200071364),(1291,3689754181594427990020),(1292,572010484829143110),(1293,139102919516317),(1294,571992890495336480),(1296,468430989786751023),(1297,34088551882790),(1298,139103053660317),(1299,99516339626118),(1300,75566866777478066511241399),(1301,9076653868810755031091),(1302,77379997225459182223335584),(1303,69827377856604),(1304,571992890495377446),(1305,76473634987712128990462130),(1307,1148555359906676919),(1308,9445881521099734106327),(1309,4685909894469454929945),(1310,4649007398023202455628),(1311,9445854497302007029976),(1312,201764276387884),(1313,8855464076159572877366),(1314,9445818464106941382829),(1315,8301953676907440742550),(1316,864791192402313269),(1317,140204578291884),(1318,86322065752196),(1319,12886376573),(1320,16711680125),(1321,633901471333153050184327495884),(1322,2039860),(1323,238708374114467845),(1324,4685909891719534927897),(1325,77380661420849020725223623),(1326,508960090515308561),(1327,2140029502323630850052),(1328,9445872510601608790190),(1329,130300517498972),(1330,1144019866925113397),(1331,414377898519330836),(1332,9408839379524223475862),(1333,131956697178221),(1335,563017029805252677),(1336,15503515702),(1338,81919790981188),(1341,382836208453320729),(1342,12885925941),(1343,125350030385157),(1344,563017031214735452),(1345,1148553160883421371),(1347,37783101313563761207640132),(1348,9335174031760842088664),(1349,3579060193707361017881),(1351,382835108740366361),(1353,81073589989720068),(1354,76473782494107423305220253),(1355,79172421296209),(1356,14967038156),(1357,9445872508950462079133),(1358,139650929770550),(1359,69825297104947),(1360,8191210140627708854419),(1361,436895898602283028),(1362,391851654179504153),(1363,436900846605959197),(1364,436900847075696665),(1365,391858252256043033),(1366,307038147283241843596432998420),(1368,4612122915425703338009),(1370,16911966261),(1371,113263389155483),(1372,116561924366471),(1373,990912325283455124),(1374,33854018585804027250196524),(1375,9076811516241478590614),(1376,14905478154053499658272),(1377,73753035317191154129739940),(1378,68010194893611054185111712),(1379,9445818464106941358256),(1382,562997787881611289),(1383,936844940499099784),(1384,572024230469492830),(1385,1324114371378864147),(1386,1121523316177813670),(1387,8117346603139205333137),(1388,74357239914028594649227462),(1389,9076811514592278274246),(1391,9445881516150052454590),(1392,91819354808370),(1393,38387490413869084560539692),(1395,9408884439714383716527),(1396,38387564232378275183771710),(1397,9445746394417134698656),(1398,77380144799408473029337248),(1399,8781474434586324025489),(1401,8117526747124300128389),(1402,609136020532996765652402487430),(1403,9445872497405791477956),(1404,77380661420846272550281435),(1405,67102135271650004267352209),(1406,495453140528439334),(1408,544992186539229222),(1409,1148550411634352305),(1410,1139534415213011092),(1411,9076870068535266418886),(1412,77380661402831873436532908),(1413,10470006849),(1414,16912711745),(1415,106113677393948),(1416,77380661434359821083910369),(1417,77380144799411771899838671),(1419,140204712927445),(1420,9261305965378909757502),(1421,1747442840008957956),(1422,37783101295547713162223652),(1423,3136320334185749331972),(1424,9445881522749001416894),(1425,14905541203348301398060),(1426,1837530776884428881),(1428,69826371133531),(1429,123315119582654135588864081),(1430,4169459613798752714829),(1431,9445872502354197463197),(1432,1099005318040944804),(1433,968371786755506323),(1434,118209647976595),(1435,212944427136656475319624056836),(1436,3173083187703512612868),(1437,37480722248671019093557292),(1438,490942942623146004),(1439,47832917008403),(1440,34088551653395),(1441,572010485097168925),(1442,572010485097603104),(1443,633902378470248625024578281678),(1444,414377897445457925),(1445,1148540514956067020),(1446,391851654649405465),(1448,4575080792545045086236),(1449,140204712845505),(1450,88514981232656),(1452,9445881522749270032589),(1453,8117540287063797440645),(1454,1823973793681547270),(1455,572019281996062790),(1456,69822679752751),(1457,9408979023552426025150),(1458,1004420927289540672),(1459,10268852361),(1460,508960089911697440),(1462,4685981960860727042128),(1463,563003285440167968),(1464,2361444478803599786012),(1465,8191286718314249896081),(1466,175375997321260),(1467,4648867771589467684908),(1468,567488741649006636),(1470,110621398472192531379150926),(1471,66498890031626627224674452),(1472,68916889244808476659810461),(1473,9408965508355497582782),(1474,14429642884),(1475,69825296998447),(1476,37480832969669508069965873),(1477,1148557009375387829),(1478,9408979023553701462238),(1480,30239858483222),(1481,468430992672219143),(1484,30528771529027799841030148),(1485,3837386691975785865248),(1486,1135029716073300092),(1487,77380661380308928101482672),(1488,486445941273698372),(1491,468429892825489444),(1493,9445872497403442266260),(1497,9445881516150925017278),(1498,468430992873545735),(1499,9003002018100078477460),(1500,572024229395554336),(1501,4501496501875354517541),(1502,108312969494662),(1503,414377896640176147),(1504,5172638446277990141194655717916862),(1505,8117535783463230546077),(1507,9076766462650871070886),(1508,972895727079120967),(1509,572024229395554366),(1510,69826370846779),(1511,9408979023553701355727),(1512,9445881522748867354797),(1513,1837521980522930254),(1514,1085494518219399313),(1515,1148557009576927452),(1517,1139543212245655709),(1518,9408947495606255362205),(1519,76473450213997476484194449),(1520,37781330200920812314214404),(1521,571992890025566240),(1522,9408979022452310524097),(1524,4648863265240792809516),(1525,9408947493957323702462),(1527,9076798001594171441302),(1528,314465183056012789434441646124),(1529,50583642480708),(1531,9261373541367915528358),(1532,633897844408075202315341512864),(1534,1837515932202229766),(1535,38388006931716396070641746),(1536,53332488609824),(1538,9445881518900375175340),(1539,1824027674583752780),(1540,1783495277937418316),(1541,9076820523440733208726),(1542,1121517267924459668),(1543,968379483134885942),(1544,563003286044188704),(1545,563003284902903825),(1546,70126220933327874010955926),(1547,68726725247067),(1548,633902378359595187678180262094),(1549,8523395679932774531204),(1550,77078319244940828349309135),(1551,9445881522748665798861),(1552,30831076793430702073430092),(1553,1148557009711145135),(1554,6493974569610130817159),(1555,9408961008055680303320),(1556,549493036112076819),(1557,125356473090102),(1558,31435871794158843363450912),(1559,549493036985049138),(1560,16174760113),(1561,130307430326404),(1562,1468220762757849127),(1563,33853944789819434383802372),(1564,277331515718272872864790708293),(1565,574473698178451860763951825030),(1566,463906499438460975),(1567,463901001544548359),(1568,2089231806845254059076751080964100),(1569,80274080735366),(1570,9799082121),(1572,1148538315999994054),(1573,454914145603756037),(1574,131407076188294),(1575,131407277514886),(1576,1013431426489106636),(1577,73752777004220180550238404),(1582,8264843959344669401113),(1583,3689691126247949647876),(1584,9335178535359664062637),(1585,73753367372096930460377261),(1586,9187550532977523703905),(1587,9003096605238333579428),(1588,1121526065091354820),(1589,9076770979996407218326),(1590,1148557007496159389),(1591,1121527164602982497),(1592,572019281391935567),(1593,6383294105168007757960),(1594,508960089374457885),(1595,83023128215684),(1596,508966138433806372),(1597,52232909922324),(1598,75566940623003906559590578),(1599,9224493560170953719986),(1600,9003002018649834406021),(1601,9187469459386929922181),(1602,238708374383042582),(1603,436878302859436054),(1604,436884899660742676),(1605,436895897662758937),(1606,8560329705974331269254),(1607,88255274563518880117104644),(1608,77380661375799826956157078),(1609,9445881521099398504670),(1610,140202162692249),(1611,9445881514501254799550),(1612,8523368657784919343254),(1614,1139548160517644445),(1616,9445881522749001294014),(1617,3689610048812018343940),(1618,524340),(1621,9076770979996205965462),(1622,1121518367436087446),(1623,9445854496202495418584),(1624,9408879927867479834831),(1626,1153058409308528856),(1627,9076798002144061571207),(1628,1080994217999245484),(1629,999917878962151559),(1630,1121518367436087431),(1631,5152341178370962201361577613508743),(1632,9076838537839242788999),(1633,9187577559523157352663),(1634,9335137996365948010660),(1635,9445881507354093748381),(1636,508960090515251217),(1637,74357129229057803783684231),(1640,1130525566757953671),(1641,549493036112338997),(1642,572025879736934462),(1644,9798991877),(1645,1139534415481462938),(1646,9408852908469007302810),(1647,1153061706366836926),(1649,571992890495377430),(1650,4685864843627626668057),(1652,9076798003793396162695),(1653,72845344589573134576918664),(1655,77380661380308926557970608),(1656,609136020754362200886062203014),(1657,563003285440184388),(1658,1067415241073754160),(1659,626473226597592426626728304788),(1661,1148557009375502556),(1662,13503584177088541343783),(1664,1139548161054703709),(1665,1148518522240155798),(1666,1148533915738488982),(1668,47834460635158),(1669,9408911461862038323398),(1671,38386715538020300621275180),(1672,88859885128367218314625030),(1673,127008962560183),(1674,1842018980395655174),(1677,15053052124237509427229),(1679,131957436235919),(1680,391858251249369095),(1681,14905478154053029724189),(1682,279801652587471656091822325789),(1683,604184865318429938479120285828),(1684,563003835598651442),(1689,626473226744648405331644784657),(1691,631423777755100336306609701014),(1692,572025879535558743),(1693,563003285574426644),(1695,130618134431408136),(1697,1581080),(1698,131957302001805),(1699,279803768650400330518922051588),(1700,9261364524271848161428),(1702,9445746396616225054880),(1707,8744535901645330137236),(1708,1153060609002799277),(1710,125357547167876),(1711,1139543210634780829),(1713,544992186538844167),(1714,72544293960510360868069524),(1716,454892702778163205),(1717,9408979023553500029150),(1718,2990417),(1719,140754468577477),(1720,47833453633555),(1721,5192910944804581875748044407046296),(1722,3959873574),(1726,77380661434358720699834590),(1727,139103322218702),(1729,31133160660864922755940356),(1732,4169432590551519699012),(1733,1139534415213011077),(1734,47832447107091),(1735,563017029335531597),(1736,222105711321134),(1737,4686022496006420889647),(1738,252566065286988412263367589892),(1739,17114587340),(1740,131956697145449),(1741,1148555359436914863),(1742,131947905556497),(1743,1148557009912447198),(1744,26296165952668867930267652),(1746,9408852905719624155286),(1747,77380144799411770892746909),(1748,508963937866604583),(1749,1842018978516606982),(1750,84023517582450822507331602),(1752,69826371084375),(1753,572017629976780822),(1755,382851053470777349),(1756,38386900045993434027507756),(1758,53332622811168),(1759,3763342978061292322820),(1761,572024230469156911),(1766,75566055071195379098886291),(1768,2140065532221906542598),(1770,572017632325853246),(1773,572013781216305199),(1774,954848886466486293),(1778,38388006877664403509403701),(1779,4686022496006420889679),(1780,9076843046387410722951),(1781,1044962122311327879),(1782,15717068780757343856017412),(1784,13503521126143398363185),(1786,391847256133115929),(1787,130857387729079),(1788,1148550411634647206),(1789,3763541157889266212870),(1791,1013428127954239645),(1792,382835107062530056),(1793,37783101318059662709833774),(1794,9445881521099398504638),(1796,423386197419933721),(1798,391843405828792327),(1799,549493036447842323),(1802,4685909891719199383577),(1803,28715308994614063085436932),(1804,572008833883758630),(1806,57181383442477),(1807,224854490390574),(1808,436884902143983641),(1809,68726725238869),(1810,572017632124346423),(1811,4686036006804967137335),(1812,2576175538225075449395465706487852),(1814,126457663250575),(1815,17114986961677228093904426061900455940),(1816,2089231806845364757556692634509333),(1817,17531453733450004876681220),(1819,572024229798355023),(1820,990879889489076371),(1821,68725584339012),(1822,69826370871355),(1823,1842033274382549031),(1824,68726725271643),(1826,15053106176229332729888),(1827,1842020078028251140),(1829,3320765255823988760622),(1831,508967238012370989),(1833,563003286043729945),(1835,5192910944804581848725343641469021),(1836,3763397025106856566790),(1837,77380144799411771899764896),(1838,4612235519711716900941),(1839,76473450434700800018735264),(1840,1013431976379195575),(1841,1819524072808636460),(1842,292749920375586836),(1843,563017029469773901),(1845,1139540463197888669),(1847,8117454689530262225029),(1848,554003234286264358),(1850,240189082819664412155060797484),(1851,468430992672546863),(1852,9335115478367811158180),(1853,14647097629632178044934),(1854,508963938873499696),(1855,508942496181723153),(1856,4685981960860726591535),(1859,9408979023552627589310),(1864,2361467000100808409132),(1865,441403896880578610),(1866,572025878461669447),(1867,572025877991931983),(1869,12839492374438441771036),(1872,572017632124346401),(1873,314467601276627437511229497369),(1875,572024227046481959),(1876,123709890871453),(1878,508966138500735024),(1879,1049453073125220494),(1881,4501505510174120886311),(1883,572024230267854903),(1888,562996688169050163),(1889,9408961008055076266200),(1890,9445872500154973225117),(1892,4685981960860726730799),(1893,1044962118283944007),(1894,5172633493308612027649046307143830),(1895,139103321440310),(1897,1112516666678870180),(1899,53881573171255),(1900,2398315445652467793924),(1901,74357498236005667501957255),(1903,2039832),(1904,37782363340203724858834988),(1905,567488741648990247),(1906,38083524784859270275760150),(1907,572019281391763503),(1908,76473561133181838197891236),(1911,8523595835),(1912,3763586205431351590988),(1913,9408695262138332397718),(1914,1783494178157273166),(1915,139103052759068),(1919,68726725247027),(1920,8275502924174410412610115970015265),(1921,508960090381033489),(1923,76775645023141753464963222),(1925,1153027619291496608),(1926,10469515317),(1927,983104),(1931,100061396803607),(1932,8117553768722064375948),(1933,9482765964655509372982),(1935,9408979015306290380975),(1936,3689754181594427990037),(1937,4169459613798484017169),(1940,1819489987813892140),(1941,508960090515693600),(1942,128098943803457),(1943,3579060199205053341716),(1944,38085258954455229361668140),(1946,8264952076524132671509),(1952,1139541013222342862),(1953,468430992873914404),(1954,1148557009576796317),(1955,1499160),(1961,1153060607593390253),(1965,72846340961463739788607638),(1966,1085491219885859022),(1967,132506252427473),(1968,4575080792545045028892),(1969,4575080795293824098332),(1973,4685981958111276572727),(1975,1153060609204166875),(1976,71335183677954199131553924),(1977,9445872497405053059246),(1981,38387564205351728073662512),(1983,8117288054694513614981),(1984,6641399871521232969753),(1985,1130507972356915350),(1986,1139544861982875868),(1987,508967238012108845),(1988,702645111263600673),(1992,126451958227045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716604 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b0a078c4c30a31 0x201434c40f3893a 0x110c24b848a8207 0x7463268b06822f) (w 0x12520fcc6a10915 0x7d457e42198752 0x9063a18b46844b 0xed41db87eb085d)) (q (w 0x19f44c188f28487 0x1c441da83b7085e 0xa0e37d84fb0d76 0xa0c244824311e1) (w 0x15cc0e2856f11fa 0x14c478424389f6 0x23ca158c0a70507 0x1a842658179091e))) (q (q (w 0x90c1588f6f0d36 0x5e627d85730df6 0x18ba121ccb70751 0x14c25542b18d86) (w 0xb0647986e102f2 0x5e4160849711e1 0xb060bc85571316 0x177a028c05105c1)) (q (w 0x1b5c6b542cd8d66 0xbae1f983b885b3 0x7e20bcc53702f1 0x18f439541f98d36) (w 0x3b2181c52b05df 0xe7468540ed8a02 0x3b2c23e43078cae 0x5409a433b9332)))) (q (q (q (w 0xe5455240158272 0xc543e4434b83ee 0x14fc7434361864a 0xdc5cc436d8dae) (w 0xdf662581350276 0x1c5c38c86f90ed1 0x16b401382228703 0x74c05141e983d2)) (q (w 0xe4626883b083a7 0x116401b8019163d 0xe5609a813b08ba 0x4e401c803b0b8d) (w 0x3e44e643cb9ac6 0x2e441b943e18d9a 0xaac01c8a5e887b 0xb4c16b80150272))) (q (q (w 0x232a222cb41087a 0xb02223c8cd014e 0x211c30c42c18a76 0x1044596444d8f9e) (w 0x11d62f785ac88c3 0x11de05380531209 0x25d223cc54f1695 0x25f4298447b8c36)) (q (w 0xb6629f82d88907 0x2f5c38c86271ac9 0x36c59b44858a2e 0x34da244c2a50192) (w 0x65436b83ff080a 0x128e0648e7a880b 0x324253c43b08b1 0x130e3f08332895b))))) (q (q (q (q (w 0x1ce435786510431 0xea210cc6d70e6e 0x1f4c13e44c787e6 0xd0c5e645038f8a) (w 0x171461a85c28a33 0x16762688c168b37 0x15ca2dac53f157d 0x13e42b943d187a2)) (q (w 0xf8628483e089f3 0x4da2ddc0d50571 0x4a457d45cb8072 0x1b4c24e848a8bbf) (w 0x127c08d89e88c13 0x18be2a984948c1f 0x18ee06280d30ef1 0x176c2ea82690cc1))) (q (q (w 0x175629f860884d3 0x271a304c07302d9 0x136418d832f1b26 0x14dc65b44d989da) (w 0x1c043128d0a89db 0x192c2fa86ad0dfe 0x1f3a312c74d1926 0x379c26c4647865e)) (q (w 0x136630286eb145e 0x196e59f8df501bd 0x197e2be8e771859 0x159a330c749198d) (w 0xe740e8467989c2 0x2941fc809a83a3 0xff4200848c8cfb 0x1b6c1ce8ad88803)))) (q (q (q (w 0x1a262c0883c8d07 0xb4a37ac1b51c71 0x160423a47119dca 0x1d345cf44758d7a) (w 0x13743bf85668e43 0x1d86075813e8e5b 0xea23c1c63d1dc1 0x7e46498cb7183a)) (q (w 0x1b4c34e86a10dc6 0x10040c085768dc7 0x30243788ad08aef 0x1f863fa87f70f96) (w 0x306a215c42b0f25 0x2407e4793970a 0x1f8e2fb8cae81fb 0x1abc6688c4f0ba9))) (q (q (w 0x1f9608d84948bab 0x2dc23f4c55317b9 0x166a3f5c343068a 0x132438247e18fc2) (w 0x5b2186c30d0d72 0x14fc312414b8296 0x2f615d80bc8993 0xea20e8c6db03a1)) (q (w 0x1252382cc4919d2 0x324a3f8c1290dbe 0x257438d480f8e9e 0x1fae19f87ea8e37) (w 0x1c6a40dccdf0771 0x4ea38dc3f707e6 0x6e02c80970036 0x30fa418c63715d1)))))) (q (q (q (q (q (w 0xd5c650483d9726 0x3ada1abc7450dae 0x1146e8484d92c2 0x90629f8240909f) (w 0x19442a786d71719 0x7462f681d090a3 0x177a322c6450e51 0xfac4cc45df836e)) (q (w 0x1bac4a482fb0e1a 0x16042f88dea87d7 0x215e1d18c9890ab 0x259a431c6db091d) (w 0x31dc656487181ee 0xe1454c4879997a 0x21f6093885690f7 0x16820a9c1531665))) (q (q (w 0xc941a345a1846e 0x266412d8eef138e 0x1ff43f386eb0e52 0x3f600680fc868f) (w 0xdca3f3c5011e31 0x2206222887f8466 0x282441c1a9067e 0x1bfc60c488d8106)) (q (w 0x1b241c48bb6911f 0x22663a78bb2912f 0x3032457c741183d 0x110c24c8c8310f2) (w 0x22c60938cca90f3 0x22ce2c085f10fd9 0x22de01583d90715 0x295c06880171369)))) (q (q (q (w 0x1ddc41f86129173 0x13dc1d684f08c27 0x13de3658c6289e3 0x20fe36e83a31db5) (w 0x3ba245dc4491465 0xb8245ec6cb03da 0x169a398c6b90e62 0x8f411748c18d3e)) (q (w 0x17c45988ae703c6 0xcb444f423d8dba 0x2302469c8ff118b 0x1a7c11e48c18d92) (w 0x78c28d491f8d92 0x1cc41eb82b70b52 0x17c42c086dd047a 0x1a8c681423d9bee))) (q (q (w 0x13c48f844f047a 0x8361dc820d0746 0x25ea11ec2fb077d 0x270a15bc03b0072) (w 0x34fa1dfc39b07d2 0x33f44bb43e9819a 0x11432d444f9602 0x2d344ac82d7002a)) (q (w 0x16e416b465b8212 0x31f2398c109169a 0x1b5c2da491f8d92 0xb4c4e182d48b6b) (w 0x37c45b08a409247 0x252412d8998927f 0x251e35d8a88928b 0x39824aec5f11375))))) (q (q (q (q (w 0xaec0a949618a82 0xaee0e48f7e82a7 0x2f422bcc7550af1 0x112427649658e82) (w 0x1c6e2a7871a89db 0x3dca4b3c6df178d 0x1d6c530496b8a2e 0x25e63ad8a9a92eb)) (q (w 0xefa202c5550809 0x1b147a24045808a 0x121637c8484877f 0xa2a4bdc6c71621) (w 0xcf421e428b8eb6 0x12466558490887b 0x13621adc3f906b5 0x17941e543f98bd2))) (q (q (w 0x13663a486e28797 0x3422212c1a30849 0x11641e181370b4a 0x230a2d2c9a1086e) (w 0x1a62371c89501aa 0x342419b80ff1456 0x25f621b86eb1346 0xddc07f83311eb5)) (q (w 0x7c2f089a11a12 0x2606689838f040a 0x1bac4be8e671de1 0x10dc23e852f1b62) (w 0x115c790845892fb 0x388c61c8bf2930f 0x262e21b83ad09aa 0x263e3a686ff15f1)))) (q (q (q (w 0x7c19f87311d45 0x26564df89988e63 0x1b8a4cfc35d1611 0x3b046c146e385c6) (w 0x16e406980c505aa 0x7c4c58d0910c2 0x267a430c109086e 0x16445f9499f8db2)) (q (w 0x7c26a8e231316 0x26be2a38624934b 0x26824dccbff130d 0x41c7238dab06fe) (w 0x292c12f85d69377 0x291212fc6d50d5a 0x1784325898f1ebe 0xb7c39b49bf8e9a))) (q (q (w 0x14e4111820f05b6 0x241dc80270dfe 0x1a2c21084270716 0xa4c30f833103c6) (w 0x178411589bf098a 0x151c4cf42db8e9a 0x114400f82db0e9a 0x1d344c4873885bf)) (q (w 0x7c22882db0a8e 0x114416d89888663 0x1e444da499f803e 0x22d40ab8cdd09fa) (w 0x232426281d503ce 0xee4329822f05be 0x1aa431283310ca2 0x114416d899f1612))))))) (q (q (q (q (q (q (w 0x1aa63a6801f0a8e 0x9c33d80091875 0x1aa476985a90716 0x267c584869b0d4e) (w 0x131416f874d0bc2 0x114416d85470c4a 0xb6e1988653003e 0x15d42b781c10955)) (q (w 0x1d3421384730dc2 0xcc6228854705b6 0x79c45a80d91369 0xf5444f85ab03aa) (w 0xb6c30e83310a1a 0x151c31284c51192 0x36600f85e105be 0x344c646800d0419))) (q (q (w 0x8361da83b30b02 0x16ec44283210b15 0x23fc2d98161116a 0x193c10688c9014e) (w 0x36423985e11b32 0x72c255420d803e 0x5da16dc5750ade 0x115c275889f0376)) (q (w 0x23fc21b89a1017e 0xddc45b83d5014e 0x582106c451041a 0x366419688b50ede) (w 0x11f216fc4eb0c9e 0xba198cd13071e 0x13f466e82670d42 0x78c1dc8885029a)))) (q (q (q (w 0x342c53486570a36 0x11f44a5838f01fe 0xe9416f889f0376 0x83447f858108a2) (w 0x193c19888c90a8e 0x29c21b85e11b32 0x10ba133c01f01b2 0x1cbc2b982db039a)) (q (w 0x13f450a86a31de6 0xb9c1dc838b0956 0x323402783fd0012 0x160468982051bee) (w 0xee402689f685b7 0x1b2c1644331874e 0x3c45a82a301ea 0x7c40a48a2305a2))) (q (q (w 0xffc1d085d7031e 0x26240f183310cae 0x3fc0dd8a47066e 0x1b542c0838f1a12) (w 0xb7c44f82db1192 0x99c290843711fe 0x17846cc864f041a 0x1b842398451014e)) (q (w 0xb220c7c01f01b2 0xa8c3658331944e 0xcdc51182d1116a 0x146c0f18ab70322) (w 0x36642c085e114d2 0x79c19843a18c9e 0xa8c15288b50d96 0x3fc1d043319b32))))) (q (q (q (q (w 0x195c19882d50376 0x176c68581f1040e 0x227c16d88c9031e 0x834133852105be) (w 0x193c2c086d511fe 0x114423980d91b32 0x178421b86e1014e 0x50c02440d9803e)) (q (w 0x20543d287fd1dea 0xb4434c83430afe 0x10dc0f88d8d0662 0x227c37585b30b0a) (w 0x17842398c8d1192 0x23fc3278d990b02 0x1a620a1c01f014e 0x14b4198818f9de2))) (q (q (w 0x323446481430676 0x16042c285e108e6 0x227c32785b31b32 0x3a5c3758e6705be) (w 0x10dc00f80a711fe 0x5840f38d268287 0x3c1a0b0c5810d96 0xa8c15288c9024a)) (q (w 0x14b40b088b5031e 0x50c00482070676 0x16cc3758e671d2e 0x193c47f89010b0a) (w 0x10dc05384511b32 0x2602092c01f0bc2 0xb9453241438dc6 0x836053894311b6)))) (q (q (q (w 0x18d4173897d0285 0x344c6fb86dd071e 0x50e2c285b3014e 0x2322133c52d0ff9) (w 0x81c092820d0286 0xcec74b82668287 0x1bac73386990afe 0x16cc00f85e1086e)) (q (w 0x99e05388fe841b 0xa941038585041a 0x36448080d90286 0x17842288161116a) (w 0x22d2004c009003e 0x34544b7414385c6 0x30a43b941618066 0x5844d08a7f0b0e))) (q (q (w 0xec468489bb110a 0x14b447b8dfb1002 0x1bac733833b1d2e 0x2447f8901040e) (w 0x178421b80a70066 0x262d980d9003e 0x37ec3b980ad1a11 0x43418241619002)) (q (w 0xdc40d8410d820e 0x21ac0358099012e 0x3c07582bb02ee 0xec09b88850dea) (w 0x5840868d09007e 0x268453f85870d32 0x1ea426688f70b66 0x10644dc84eb113e)))))) (q (q (q (q (q (w 0x399c4d287cb1016 0x23fc74b86630dd6 0xfe21b80a7003e 0x146a18a7d01b9) (w 0x17c46e40978002 0x35cc45a876305c6 0x11cc04b812d01aa 0x1e3c26685e108a2)) (q (w 0x227c0dd803f0f8e 0x148437089b909d6 0x1bac73385b31842 0x23fc74b8663134a) (w 0x7c4808437014e 0x155c06c81250012 0x25e37a8cd880bf 0x36ac68488851bda))) (q (q (w 0xfc02f8dfb1a2a 0x1334275889f0376 0x155c4d289b90762 0x242d981250cc6) (w 0x240474b86eb1cce 0x29c00f88ff01b2 0x14b4322403f886e 0x37202fc8530762)) (q (w 0x1e5427589a10586 0x17c4c38a17031e 0x262c3758e971cce 0x49433184371202) (w 0xfc2c285b301b2 0x395a02fc001000a 0x399c46e89b90ec6 0x66437587310a42)))) (q (q (q (w 0x24044c582ed1296 0xec1c980d50272 0x4b40838d090b4a 0x1144239800500be) (w 0x198c21b86e1003e 0xfc2c280d9024a 0x6ec3b1857280bf 0x1484176832111ba)) (q (w 0x26e46108aab099a 0x1bac74b8e671bf6 0x7c480898b113e 0x3640928663086e) (w 0x17c01f85850b66 0x11cc228812d0956 0x227a06ec6e1159a 0x13342758161012e))) (q (q (w 0x3a5c73389b9031e 0x24044c588850dd6 0x10dc00f805f01ba 0x16cc06c81250cc6) (w 0x23fc01f85850012 0xb8c5274009814e 0x21846b988c90ec6 0x13342288473025a)) (q (w 0x23e44ca81bb0a42 0x399c4dc84eb113e 0x3e444c58e970dd6 0x36448081250cc6) (w 0x29c47f86e1086e 0x3d1c01fc01f0012 0x10dc74b8de480bf 0x221402f88c912de))))) (q (q (q (q (w 0x3a5c4c589b9007e 0x3e4447f86eb1cce 0x49433180091202 0x7c053843701b2) (w 0x191c2778a2e8013 0x1f1c40f83b11c06 0x17e14e8d98807f 0x14fc3a181f912fd)) (q (w 0x3660538906812f 0x4ec09c81051b55 0x237c00488e081bb 0x1bac54040eb91d6) (w 0x19941f28abc820f 0x26642b08ae304b6 0x474007410d9292 0xbf417d82d2823b))) (q (q (w 0x14242508660824b 0x1b5c29f8cb682c3 0x6c62fc8cc2831f 0x2aaa103c5b91b29) (w 0xf44575420d8b72 0x14c48442c38a82 0x113433642db814e 0xb8e63d848285bf)) (q (w 0x266217ec3e71d29 0x43a198c3e507c6 0x178430d80e30eb6 0x38e327829d098a) (w 0x43e129825b0b91 0x7e219dc53b09f1 0x258446c42438486 0xe862ff8cc28727)))) (q (q (q (w 0xe960d2827b1439 0x5360a684fd0995 0x1121d3c5c11335 0x363459f8d090b72) (w 0x1cda085c01f0216 0xada1dac6ff0a9a 0x31c4da42b7806e 0xf463a78b9e818f)) (q (w 0x16414083030849 0x1de45ae87d10276 0x27ac5b080910eee 0xc8c0828101143a) (w 0xcfc0d488830626 0x106645c8ed887cb 0x1252212c1051b7d 0x4400783a3059a))) (q (q (w 0x7c42908635084a 0x2cd46ba80931c7a 0xcfc5a088ad066a 0x3fc49b86db0466) (w 0x41420c83e51186 0xcfc5a0891b1106 0x38540d48a1d16c2 0x2c644fe83b8859b)) (q (w 0x159c26687150df6 0x2da45928769138a 0x214c1dd8df10cc6 0x7ec3dd87c30f96) (w 0x35d471e8bcb03e2 0x155c16683350602 0x385438e836b0dc2 0x41420c823313d6)))))))) (q (q (q (q (q (q (q (w 0x2d0450e8b611106 0x16cc1f281a9067e 0x380c270870c884b 0xc545e5893f138e) (w 0x109422bc6eb1346 0xcfc4f58b610b66 0x10960d48a1d0466 0xcfc4f58b6108ad)) (q (w 0x7bc43a44578466 0x37c41dc827b073e 0x3c3e588530776 0x7ec00887bb0f86) (w 0x38f45e581f11b7e 0xcd450d83011aea 0x22a459a8457059a 0x27ac70a8917117e))) (q (q (w 0x41420c80ff0466 0x2d0450e8b611106 0x10941f281a9067e 0xb3628a8bc283df) (w 0x19e21cfc5e51741 0x149c29183b1164a 0xf7431944199c8a 0x5741f543dd848a)) (q (w 0x14a426880490ac6 0x57629489448093 0x2b6a1f5ce3f10a5 0x1f1c58d44258752) (w 0x11f60d48b6e88af 0x12ae302859d1649 0xb4a275c5291351 0xe1c23444ef941a)))) (q (q (q (w 0x10dc10682d688d3 0x294a106c33f0212 0x1af40d844f987fa 0x90e35082428363) (w 0x388a27ec63b0f99 0x143642383b10c2a 0x318211ec23d145d 0x292c514451b8d86)) (q (w 0x174c39e452d845e 0x1be43b5454d892a 0x15fe35187188ae7 0x13842b083c10e19) (w 0x161e2928e028ac3 0x294051807500ed 0x16960da829f00d2 0xf4203fc24500fd))) (q (q (w 0x15d2122c29d0bea 0x19c3b045b9838e 0x223a033c11b0f26 0x8d428145bb876e) (w 0x38b211ac66d0ce6 0x6741be43ff87fe 0x150e2a18e5a8a07 0x29ba2e9c3e70b85)) (q (w 0x14c47f45f98786 0x19160808c408c4b 0x13da22bc02108ad 0x1cda27bc5810bda) (w 0x27ba2f6c6d50dfe 0x14c06c46478eb2 0x364275892e81b3 0x14062808aba81b3))))) (q (q (q (q (w 0x16ea330c857001d 0x14ec0a645bb8a92 0x7d4510825c829b 0x14ee1a282550c86) (w 0x97233cc8b90529 0x190c0fa867b96c2 0x242a354c34504aa 0x3d82371c053014e)) (q (w 0xb54169812504a6 0xf161e28c368deb 0x30da397cbf70e79 0x1d2c22e80230b2e) (w 0x41470b4731936a 0x10ec21c8019077a 0x2a9c09a85670276 0x137c0678aa31916))) (q (q (w 0x30041be40cf833e 0x644201818c8ec3 0x1dbe1548e0e8807 0x299a1edc3db0c65) (w 0x1b245db463381aa 0x10746b686148f1f 0x1584086441d8782 0xcbc18d8049145e)) (q (w 0x245a024c4e50dd6 0x11dc489410d85b6 0xc6e2708e2885b7 0x16a2197cf411181) (w 0x65223bc94d1aae 0xfdc2164615809e 0x14e629c85ec8f2b 0x3a3d2c96d11e5)))) (q (q (q (w 0x60a3d4caf305ba 0xc943e747c7980e 0x228405388a28f97 0x198609186609017) (w 0x23fa40ac5151819 0xe7421947a58f4a 0x29c55a44338c9a 0x1dfe3bf89c6903f)) (q (w 0x211e0538d3b11fd 0x208a078c0f102d9 0x3a416448238402 0x148c2b54857856a) (w 0x15ae3028a868a47 0x1afc221849908cd 0xee44ec846890c3 0x5dc0be817488d3))) (q (q (w 0xee20bac51300f6 0x24a42b4487581da 0x154c3c94569902a 0x11b62368c50902b) (w 0xb1c244c0410911 0xa9419f8ce31462 0x122c290872a9107 0x286c1dc488f867e)) (q (w 0xb4c24482d0917f 0x2c1c54489854a 0x3fc0f88c148017 0x3cc2460cce31462) (w 0x325a461c33f067a 0x47460d49078cae 0x47408a8c1a823b 0x11d65618474823b)))))) (q (q (q (q (q (w 0x13d62b284b309e9 0x64a497c5151145 0x258a0c9c08906ce 0x5240c9c1930c12) (w 0xc9c45140e581ca 0xbbc400460991c2 0x1bc424142ef9812 0x17bc2c08474927f)) (q (w 0x237c05388e088eb 0x195c2a78a10928b 0x25b65a08772929b 0x281243bcd9d10ed) (w 0x1264479497d8d2e 0x23ca4c5c8f11303 0x267e47f8995814e 0xc7c13689f11015))) (q (q (w 0x1cfc35d8a5512fe 0x1cfc35d84c09343 0x195c4d044c18df2 0x367c2aa84c09343) (w 0xafc01488e11342 0x130676f812d14aa 0xc7c13689f1113d 0x13044a688dd12fe)) (q (w 0x260435d86d105ea 0x4b452a82bf0052 0x9b6480873f1dbe 0x19342a88c0b18c9) (w 0x286c4ef83b90952 0x254c07f831f113e 0xbd43a988dd0352 0x262c4c086d10be6)))) (q (q (q (w 0x3b7c09682bf0052 0x130624e88f514aa 0x1c522aace591409 0x12a41dc85171082) (w 0x260435d88c10422 0xcfc18f889f1436 0xa446e849d11ea 0x3b7c0968a55057e)) (q (w 0x17dc3728a0304da 0x1ff41bd44a985ea 0x2d145b485650816 0x262c17a88dd0352) (w 0x3b7c09682bf0052 0x9b426088fb14aa 0x12a4290849d11ea 0x295415f87070f4a))) (q (q (w 0x3a136cedf025a 0x1aec2218c8110fa 0xafc01488f304da 0x24a476f812d14aa) (w 0x1f8a1bdc51504da 0x23c2254c26d0d76 0x237452a8f0d06f6 0x2b8456a437b85ea)) (q (w 0x280c152839d0802 0x29ea200c26d14aa 0x1144005847503aa 0x1aec13181e9001e) (w 0x31bc20082690422 0x17bc368898d06f6 0x295450188550b02 0x2e13689471dbe))))) (q (q (q (q (w 0xee463f80b70a95 0x2c63486270e1e 0x8440f4800f0896 0x2154200826904c6) (w 0x16044a386bb0da2 0x32d42f7898d18de 0x92411c400b84da 0x7a62d981f11cb2)) (q (w 0x254c18881051446 0x23840d4833f063a 0x26343ab89010016 0x1b442c085ef196a) (w 0x4b415f80291406 0xdec52a826d128e 0xa54177400b9dbe 0xa64f58a7f06f2))) (q (q (w 0x1172108c2a51ad1 0x84414a82ef09b6 0x27ac06a88f70052 0x23ec0d4833f12a6) (w 0x280c254873f1202 0xdec136894714aa 0x2e4ff800b1dbe 0x23fc00589cf0951)) (q (w 0xa614a84708017 0x1f22005ca510015 0xbd400542118656 0x98e53e88fe8017) (w 0x29f2134c0c30269 0x2614478426d85ea 0x2372177c7490d9e 0xbd4177837b903e)))) (q (q (q (w 0x1362177c2f1116a 0x23cc24e80f30362 0x3ce17787070a8e 0x100635d8cc311e5) (w 0xbbc20080f311fd 0x23cc40f89fe81e7 0x22d44c288f1093a 0xbbe3a486cf05e2)) (q (w 0x14fc0fc8a5b1831 0xbd446e881f11e6 0x23c41778ec30d3a 0xbc445a89850016) (w 0x3ce07987490d9e 0xbc445a81611e19 0x5860798f2d11e2 0x1b3c39b85d50e71))) (q (q (w 0xbbe29f849d0e92 0x90416c871b0aed 0x17fc0058ab50a7e 0x23cc24e8a5505de) (w 0x27fc3a480f302c2 0x5862a0891481e7 0x23ca177c99511e1 0x389446e44018a82)) (q (w 0x18dc17482f51192 0x2c47c88fb1202 0x3e0223ac52101e6 0xba447988c905e2) (w 0x24043af85ff0e76 0x237417b888501e6 0x100223ac47505ea 0x237417888b5103e))))))) (q (q (q (q (q (q (w 0x100623a88f105ea 0xa5c174820d1191 0x2c47c82f511ba 0x23cc2ab86e1094a) (w 0x240425088f1093a 0xdec45a420d81e6 0x23c414bc2f105ea 0x166c3fb8ef486f7)) (q (w 0x178c083879b07ce 0x23ec47f8b5f0c6e 0x23e42be875f0eaa 0xf9c24144758016) (w 0x2d7c26a84e70f36 0x227a252c8fb020e 0x129447f831f1d8a 0x2c47c84010aae))) (q (q (w 0x3cc480847514aa 0x23c41bd89ff041a 0xecc21084f8894b 0xe844c181f90486) (w 0x1b4c23a84a50bfe 0x1004005837b11e6 0x23c410680f31202 0x389c47f41f98b0a)) (q (w 0x6c437388fb0eaa 0xa5c46e88f30da6 0x17f417488c905ea 0x23c40fc88f70d7a) (w 0x3cc480800b11f2 0x37d447941f9841a 0x23e471388fb0742 0x22d40fc86bf0016)))) (q (q (q (w 0xbd446e833f05e2 0x3cc48082e91192 0x21e467288f2841b 0x237410688ff0a0e) (w 0xbc417a88c9116a 0x3cc480840105d2 0x1f82079cedf03f2 0x15f471b810709c2)) (q (w 0x7e631b86eb0bc6 0x1c52106c43719e5 0x22d214bc7170562 0x1a7c23342b19716) (w 0x1a1c3748a6285e3 0x484550437b8e66 0xece0dc83590aa6 0x261a200c1490805))) (q (q (w 0x10dc733870d0b22 0x1a4410382d48807 0x42c68480210806 0x137400f820d108e) (w 0x81e34e8d488217 0x100e0fa81f709f9 0xfa233c59708b9 0x146472e852f068a)) (q (w 0x1bac6d889991346 0x1a4c2c78a8e88eb 0x131a252c0d50d2a 0x1cc4b4809b0096) (w 0x1f9c1dc44a987fe 0x27640378bb7070e 0xcfc42644c1836e 0xf861f088b4898f))))) (q (q (q (q (w 0x191a07cc0f91169 0x154c60244d9884e 0xedc2a4870489f3 0xad615a88b489fb) (w 0xed228bc4d10ac5 0x3dec1b9457786ca 0x16463ad8d588b1f 0x37544a885c11431)) (q (w 0x7ae0f588b48bab 0xaf20efc1df1169 0xb2445a42bd857e 0x3d607a88b48593) (w 0x22d2074c0e91169 0x1b3445a45ef8d8e 0x17de36588b48be7 0x22d20f2c1e51169))) (q (q (w 0x79c45a42b38566 0x7b60f688b483cf 0x22d217cc2bf05f1 0xafc05c464793a2) (w 0x1a1e59a88b48173 0x22d235ecbc31169 0x2eac45a46c79702 0x1b364fa88b48d97)) (q (w 0x22d2368cc2b1169 0xc445a46e596b6 0x3ee07d88b48063 0x22d2374c2bf1e69) (w 0x258c45a47059392 0x1c3e4bd88b48e1b 0x22d2059c2bf0165 0xafc07e471b944e)))) (q (q (q (w 0x1cee45e88b481fb 0x22d2166c2cd1169 0xafc3d2474990ae 0x13de27b88b4857f) (w 0x22d2072c0e51169 0x27cc6b441938326 0x1a5c547475786fe 0x6400b875f88b6)) (q (w 0x25241f684828033 0x4da3d2c6eb0e4e 0xf3c2d547e1852a 0x2812345c61d0d16) (w 0x2da460347e383ea 0x31023f3cd911ed6 0x4ac72548418a32 0x379c3378e4105f6))) (q (q (w 0x1bac72e89991346 0x1cf42b98738909b 0xacc35c45738daa 0xde42b548558e02) (w 0x18147118ee1138e 0x215e56b870c8ad7 0xbc245ac2b30591 0x22f624b84430d92)) (q (w 0x1f2a460c6d717dd 0x18dc26347cb862a 0x258e0dd8da6928f 0x1cca23acd3908e9) (w 0x25ee36b86ff0a92 0x243c49283931235 0xd041a2893c8727 0x127c2a080669303)))))) (q (q (q (q (q (w 0x11742fc873080cf 0x1cc24c2c6eb09ba 0x6a398c74b167a 0x6e14080810826) (w 0x246a040c6bb09d1 0x13a6190831f125e 0x24be12b825b1445 0xca618b83291c65)) (q (w 0x16aa027c04f00a1 0x6ba028c61f03da 0x4247048a59074e 0x2faa0f6c0d10a52) (w 0x15841a343a78d4e 0x14a431b899a868f 0x12629480488d4f 0xb22121c69b0485))) (q (q (w 0x149428b41eb83d6 0x261e3018b6c8a2f 0x5324c6c2791f0d 0x3b9a0a6c6ff0892) (w 0x3d40bb499b8682 0x1c2c31949a180de 0xddc0ea875e8c67 0x169e06a85a70b52)) (q (w 0x166a244c0d50911 0x1c9c3e2868d0fea 0x92c738475f979a 0xffc0ca49a58256) (w 0xd140f98a229373 0x288c020847083e7 0x22dc1ea80f09377 0xef41ca40f18a3a)))) (q (q (q (w 0x29d416443bd88ba 0x387c1398e2087ab 0x1d5c01b805b1cc6 0x3544a9813b063a) (w 0x259427c451d8352 0x8ec2d047578dae 0x1686385845c8477 0x36844a585270215)) (q (w 0x3532085c267108e 0x149e3ae8507038e 0x252e29384a111f9 0x252c4b2c05311e5) (w 0x16aa293c527092e 0x22dc10d850f00fe 0x74c2ba8eaf004a 0x108c045829b0142))) (q (q (w 0x195438940258eba 0x2863ae837480ff 0x962a281c70049 0xd5413289b306b5) (w 0x2cbc2ba8629045a 0x74e3ae850f1cd6 0x1b0c3ae861b00fd 0x17c326836280ff)) (q (w 0x17e2f084c51b32 0x114c22a84b719a5 0x12940ec8b990b32 0x74c082860311ee) (w 0x155c44f86f51cd6 0xa944ca853d07be 0x23c406a81c7136a 0x1c1c1b58d430a4e))))) (q (q (q (q (w 0xde468789ba83a7 0x10e401288f71732 0x117422c886b0046 0x8dc1ef81630336) (w 0x3545a98901136a 0x149c47889951a86 0x135c5cc402583a6 0x6408082950b62)) (q (w 0x9409d8c85006e 0xf7c4da823703a6 0x350c29388f101aa 0xd3c10980a0804b) (w 0x27f42c088b30bb6 0x71c03f864f0db6 0x943ae805f0bc2 0xc3c47880a7132a))) (q (q (w 0x3cc47e40258a4e 0x1fe35d83a080bf 0x2863ae850b13b9 0xee20e9c2c10771) (w 0x19fc785422d89f6 0x8b42c887170aea 0x943ae81c70a82 0x1d7405081d3132a)) (q (w 0x3c2a050c30f004a 0x1bf41dc89b31ea6 0x1d740e387150582 0x1b142838451004a) (w 0x310a0e9c2f511fa 0x61c24a809b0096 0x11246a28bf9030a 0x12e0aa81570512)))) (q (q (q (w 0x10ba04dc8b90b61 0x71c2ba804b8096 0xa5c38a86290d36 0x14dc66d86fb0e2e) (w 0x943ae83b909f6 0x5842dc41558142 0x142c38b862707a6 0x556239875d02aa)) (q (w 0x55e2858a2d0e2d 0x1c5c2ba869b0095 0xee427d8cdb1242 0x1d740e3854102ae) (w 0x28401281550b0a 0x9ac0e988f1132a 0x12e4dd8e58804b 0xe320aac9bb1b7d))) (q (q (w 0x141c57b87151ade 0x1b5c27c41578d8a 0xd147538a2282c3 0x61e07b84c0830b) (w 0x71e31b8e7112b5 0x1d2a0e9c4cd06f5 0x524599422d89ba 0x6442a0876484cb)) (q (w 0x5240dc83b306ea 0xa262438ef28323 0xa5e08081050ed9 0x173c70080391245) (w 0x323c3d887b9052e 0xd141958b228583 0x2a60548966861f 0x159a078c0f102ed))))))))) (q (q (q (q (q (q (q (q (w 0xee20d0c4170342 0xa94160435587be 0x19e0e5806686b7 0xd8e01282e51199) (w 0x6a415287e30fcd 0x44c001805a86f7 0x226044882c871b 0x2f8a217c1bd16e5)) (q (w 0x145c1d887cb0256 0x114e37581ab1826 0x227a22aca9710ed 0x99a243c8f109be) (w 0x3cc47a420d841a 0xc1c356880e81e7 0x17d41e983b90a9e 0x25ec5818859048a))) (q (q (w 0xf42122c64b0e9e 0x1bfc5818ac71036 0x192c36a83590e6a 0x2b1a1e8c5f50e9e) (w 0xb22157c735055e 0xbec5e644b79396 0x1be436b8a3885f7 0x4040828a928983)) (q (w 0x2af226bc1350276 0x2a7c75b84f987da 0x26046e144fb8d22 0x145e1e0893e8a17) (w 0x5da293c60b16d9 0x317444545458e36 0x362c47a454f9f12 0x16e62218cb7001e)))) (q (q (q (w 0x111a2edc6f916b1 0x159a223c8cd00a6 0x17fc4c146298792 0x1b5c08d862e8c9b) (w 0x19562f987488c5f 0x15da33fc5511975 0x1b5c2dd45778db2 0x150e3a685428b77)) (q (w 0x11a208fc11f13c5 0x1b544a6446981ee 0x13f636b84fc8d37 0x1c3a37ec00b1781) (w 0x190c112470f8e86 0x1c4e0db87a8844b 0x269206dc0db1ad1 0x2c2b9425184a2))) (q (q (w 0x12de2f984b68ae7 0x1532227c5e5089d 0x6dc0c9454d8daa 0x1cd60db88568327) (w 0xf2a00cc0d30031 0x4840c843cb8afa 0x9a608082688323 0x16b223ac01f08e9)) (q (w 0x17ec3a4c5f703ce 0x18cc2cb85a08ebb 0xcac74845a181aa 0xd6444c82188c67) (w 0x18e09580628433 0xb5c155825709f5 0x28bc51e412b85a6 0x1dcc1b042ab8b3a))))) (q (q (q (q (w 0x4aa27dc3cb0cbe 0x1bac19f8eb7064a 0x4dc00b82c68257 0x78c11147b981a2) (w 0xe470047e38526 0x19405247e79ac6 0xb22407c0710522 0x3d40f5481b8be6)) (q (w 0x15ca0f5c6b10d3a 0x2f4a1b3c3670cb2 0x20b62b385650a56 0x4443d8800303b9) (w 0xc4418e877b0eee 0xb4c0fb82c71b22 0x44615282d10912 0x65435783ff0fc9))) (q (q (w 0x1b5c0fbc5531d9a 0x277a3f2c1b50236 0x16fc2e748578e82 0x216634981091556) (w 0x21de44a8053110d 0x221e06182a9058d 0xee01d8043026d 0x15aa021c14f0179)) (q (w 0xcdc37e40bd862a 0x226657a8c6a829f 0x20c2459c9b90919 0x2d7a418c9b11792) (w 0x24863698c6b071e 0x26d244cc4431131 0x2dda010c0230042 0x11fa491c32b0632)))) (q (q (q (w 0x3092240c48107ce 0xa6c1ba493f80c2 0xcb43f488a49297 0x1b5c3f448a58dae) (w 0x2494452826a8fd3 0x24962f785da914b 0xea446084af0919 0x5640268196929b)) (q (w 0xed409387011182 0x264c5ce83590fd2 0x862006c6d7001a 0x208a026c0ff173a) (w 0x1a6c5f241598bea 0x11c476742198d8a 0x25dc1c78da501fe 0xdb419b88f711f2))) (q (q (w 0xed626282d90c6a 0x1eba411c53d1625 0x79c2d5495b804a 0x63c67849838bf6) (w 0x260a4c9c6d70a7e 0x113a4d2c69f0c3a 0xfae580897707d6 0x192c3908a4504bd)) (q (w 0x8bc0f1862a84bf 0x1a7438083b90cb2 0x160439b85ed0e72 0x1ce41fe8992889f) (w 0x14fc2218497022e 0x272c236846a8bdb 0x241c29c83b888d7 0x109627684248a73)))))) (q (q (q (q (q (w 0xb0c19d8aed0771 0x1de4560433b892e 0xff4027894c89db 0x123c51b848d0d6e) (w 0x1be436c855306ca 0x1dac09486e1095e 0xbbc0fe88c90dc2 0x23ca027c6e10ed6)) (q (w 0xbbe32788f1003e 0x154c1b281290169 0xbbc464804f016b 0x288c4dd80b0809f) (w 0x4c43f28337063a 0x88a058c9331152 0x75403486018c02 0x26d4138886b0b0a))) (q (q (w 0xdcc42d811103e2 0x1f9419b8a230912 0x2c461e88fb113e 0x11cc152812d0dc2) (w 0x161430040b1863e 0x30f408880690522 0x26d40ea88f910d6 0x2624511848903e2)) (q (w 0x6640d58ecd066e 0x1b8408d85530162 0x1b5c23982a5025a 0x13c46e88f10df2) (w 0x25bc17788f504c6 0xbbe18e86448163 0x6a418888b912a6 0xa9447c8885187a)))) (q (q (q (w 0x13b65a084ec8c03 0x2c446e860111e1 0x2622315c8f5009e 0x1b5c2468ecd0952) (w 0x794164448d8aa6 0xb4c38d800f0546 0xb4e34380ff024e 0x121403787950139)) (q (w 0x4e438d800f00aa 0x3b3468f80ff024e 0x1b5c2f786f90e7a 0x2760db85530d0e) (w 0x262416982910919 0x21ac04e81b7066e 0x23ec37c85ef1a66 0x38ea04ec64f0352))) (q (q (w 0x28f405e80d30706 0xc941f187ef072a 0x1374608847d06c2 0x2da4098809d11fe) (w 0x23cc06781a9113e 0x1c7400f88fb110a 0x2c431586e1095e 0x25da027c64f009e)) (q (w 0xf2422689c707ce 0x1cf431a866d1c9e 0x148419b8339067a 0x13c478409d8966) (w 0x3134245404f91ba 0x1cdc39c86af19a2 0x13c47a40b18dae 0x227c50d8620809f))))) (q (q (q (q (w 0x23cc18f874110a2 0xac447940bd803e 0x25ba05ec01f017a 0x13c05e82d3956a) (w 0x2f40eb82d2817b 0x215c44f40bd809e 0xb4e42884fd0772 0x215c1b2857715bd)) (q (w 0x1d0416984471016 0x12bc027831f0c02 0xee2169c0bd0dc2 0x214427e83c9924a) (w 0xb4c47984858e82 0x7c37084af009e 0x13ec1e242d3817a 0x38ec71180c501a6))) (q (q (w 0x23e44428a3d072a 0xc942b3856307c6 0x137400f86630e5a 0x262433b8b82818b) (w 0x260c02886ad02c2 0x1462fd85530e92 0x22dc22e80bf01e1 0x312078c4dd06ee)) (q (w 0xb4c38e88ff0dee 0x23fa062c0bd009e 0xb220ebc32103ae 0x123c35b86b3005e) (w 0x14343e7843d01fe 0xc942b3852107c6 0xc542fb85630e5a 0x3c402842d389ba)))) (q (q (q (w 0x232416981990a9e 0x1b5c24288ff0286 0x79c7c885e10cc6 0x131437084af03ae) (w 0xb4420e8efe81e3 0xcf41b982730496 0x159c1f1850d0f9e 0xc542b1872d064a)) (q (w 0x50c46486f709ba 0x75c078899511fe 0x198c05e80c51f22 0x12d4749404f809e) (w 0x237402788f0817b 0xfdc2ba404f91ea 0x1d0c12082d90a1e 0x2dd41a440c58a7e))) (q (q (w 0x25c18f8ef681e3 0xff446e85571322 0x23cc47f824105b2 0x73406240978012) (w 0xc7c73f889f10d6 0x23ec46e8097110a 0x23cc47f836d066e 0x13c46e83210012)) (q (w 0x1d404383b8812f 0x10a4043c88d0146 0x1abc1ff8da4818b 0x1b5c29f8ecd032a) (w 0x1cc042822e832b 0x10942b6888d0146 0x18406283b70b76 0x1940c440858dae))))))) (q (q (q (q (q (q (w 0x14fc093800f0326 0x49c0ca40c58d0e 0x64e38d81bb0313 0x6ec0c980c50329) (w 0x3aa4211880e8327 0x7360398545001e 0xd7c0e682910109 0x6ec34381931312)) (q (w 0x4bc20182d6810b 0x23dc10485028327 0x1b341ef84cd1dee 0x9042f789ad0e1e) (w 0x1b5c2ab87430df2 0x15c31d41cd910a 0x31409c813510d6 0x6240ca871b01fe))) (q (q (w 0x23cc19b836f1e52 0x21aa062c1bb0012 0xc940628e7f010a 0xbb40e688ff161a) (w 0x23ec479896f110a 0x13c004809711ba 0x1a841da408591e2 0x2f3c6bf8cfb12fe)) (q (w 0x1d3438e86d711fe 0x24479804f010a 0x23fa04bc321009e 0x25e04b80850562) (w 0x1a2c1dc842119dd 0x3163a685fb03ce 0x108432881d30a85 0x6ec4b1814d0772)))) (q (q (q (w 0x2c3436b853f0e9a 0x2143a681610526 0x23cc04b8707009e 0x25fa027c04f0012) (w 0x13c47840859afe 0x46c0fb404f91ba 0x13c36b81bf06b2 0x6265a98894812f)) (q (w 0x23fa0cac7af009d 0x73602781bf96a6 0x84349883d18bd 0x117422c85a10c16) (w 0x137406a874b094e 0xa9447a88fb110a 0x7340ca88f904d6 0x25e027864f012e))) (q (q (w 0x2c20cac2f3009d 0x65425783590aa6 0x13c04b874f0dc2 0x1cdc2ee8374812f) (w 0x9446981cf06b2 0x2c63a882e51192 0x14fc02786d704d6 0x187c7b84097812e)) (q (w 0x25e04b88f0832b 0x221406a884711e9 0x25c02788f305e6 0x2447841cd91e2) (w 0x25c0e681cf91e6 0x1cc2027c04f04d6 0x9ec79140978656 0x8c3db87a0839b))))) (q (q (q (q (w 0x74e22c845b09b6 0x2a541c0865d1e81 0x28dc3618a1b02d2 0x4d20b4c6f90aa6) (w 0x1dac05a41d78cf2 0xf2c1cc8d10816b 0xde46c441f78afa 0x3ab43bf86748483)) (q (w 0x1ad41ea42739c46 0x17dc2d585a906ee 0x59a169c6030563 0x4e09d84d70026) (w 0x32c16482a31881 0xc4c00980bf0182 0x4e0d181310646 0xa1c0ff808f04dd))) (q (q (w 0x1c344c4800f0ca6 0xfaa047c1df03ca 0xc9418a87cb17fa 0x2c74162822c8197) (w 0x9be00488f283ff 0x26d418c832b1945 0xc8e0cf8c7485b3 0x10b21a4c31f11b9)) (q (w 0x29433e824707a6 0xce4461437980e6 0x216c0e685651cfa 0x237443581ab04f6) (w 0x8c41bc845511f6 0x46c0da8a69045e 0x154c6cd889f0aa6 0x73637c85b30692)))) (q (q (q (w 0x23d2118c6b30c5d 0x1dac10e8221039a 0xee20e6c5e10dc2 0x18bc2ec86a10bb6) (w 0x46c34d84c10b9a 0x221410f81cd04c6 0x4f44b941cd9192 0x1ec1c081770d42)) (q (w 0x1b8451283b90c5a 0x6d4534822f1436 0x154c1b388850236 0xc1c4fe823080f7) (w 0x227c47f807b08e6 0x13c44283490642 0x1ee02781cd11ba 0x1c244b8843519a5))) (q (q (w 0x1d8407f81050efa 0x1c740d48c8904d2 0x4440a413d81aa 0x12942a9813c839b) (w 0x4b425781cd06b6 0x23d402785b30dc2 0x1ee03d88c911ba 0x1ec09ec321133d)) (q (w 0x7367a3807b91ba 0xd7429686b70511 0x2b9c2c086c30fda 0x87e10285f10d12) (w 0x25c2110c29106f1 0x28041b289670d6e 0x12bc02782050e3a 0x4d407f86e1025a)))))) (q (q (q (q (q (w 0x8c647a80d50352 0x2d946078d05091d 0x73409684af0462 0xb2c36a871d0dc2) (w 0x736027807b040a 0x3d1c0968321057d 0x13c03d81cd11ba 0xd7c4b583b880f7)) (q (w 0xdb42d18f1f029a 0xc7c47f889f0e86 0x1ec027853f0642 0x1ec00488f311ba) (w 0x7360eb87c880f7 0x9540d6828f0131 0x2da420883c700ba 0x1d04260405d8f9a))) (q (q (w 0xc84027864b11fe 0x237409e88dd00f6 0x97c1838f5c80f7 0x1d3429f8c930d5a) (w 0x1ebc03d413d931e 0x6fe0df807a835b 0x8c65478b4906b5 0x23ec47b8a6b03fd)) (q (w 0x221406a823083ff 0x7fc2c2823185e6 0x7fe26e82a50b66 0x23ec0ff85e90461) (w 0x13c2d981bf09ba 0x23d40d682a500f6 0x181401082c0837f 0x137406a822d08ba)))) (q (q (q (w 0x6fc4cf41ff854a 0x24640ff88888463 0x1bbc3c0805c83ff 0x1eac3b6877918be) (w 0x8406485e9102e 0x211c4488d150946 0x10dc5588d21041a 0xa9419581ff003e)) (q (w 0xae4489405d865a 0xbcc02e888b0dd2 0x16cc0df8231035a 0xf4403d836b009e) (w 0x2c202ec07b009e 0x17413786d50a7e 0xbb402ec04f00f6 0x180c1bb894e8163))) (q (q (w 0x79c2fb85a90b5a 0x25ec1dc40c98b02 0x6b64288741124a 0x1c320dfc05d12dd) (w 0xd9c0f280650442 0x227c50081b7102a 0x34cc442886b019e 0x17842f786f903cb)) (q (w 0x23d446e88fb0e3a 0xd9c11741ff91fe 0xee42a4844910aa 0x79c3f683070616) (w 0x8862f786d50b02 0x17bc37c871d03c9 0x23d446e8d9911f6 0x1b8425781ff0442))))) (q (q (q (q (w 0x13c02e80b1037e 0x2541b941bf91fe 0xec43fe80dd1e52 0x29204ac1a9081a) (w 0x7960db80730522 0x32204ac4130129 0x29ac15540c98be2 0x11f4608872d0816)) (q (w 0x11cc4b788850352 0x13c06488fb09ba 0x6fc46e84dd00ba 0x6b447f41bf91ea) (w 0x1ab46cd41ff8c96 0x53a110c6d502b2 0xa4c1438e211496 0x388c301868504e2))) (q (q (w 0x102429083e3147a 0x6a423e85630e5a 0x13742fa864b0e3a 0x53c4b78884829f) (w 0x7fc32581ad08e6 0x13c0df805d11ba 0x6b64cf814f91ea 0xc9c6d085230215)) (q (w 0x23cc106884714fe 0x17405884dd0192 0x23740d6804f029e 0x42e02e826b11ea) (w 0x35f2042c7430109 0x53e29f87430bde 0x13c02e810b11fe 0xcdc07f854c835b)))) (q (q (q (w 0x1adc0f882d105aa 0xb2411182a30d62 0x18c411f838b004e 0x16a42d6802f07ae) (w 0x16042f881e70bee 0x87416441bf809e 0xe9c2eb869d0d62 0x262432c82011b36)) (q (w 0x9ca0ffc6d50e1a 0x9ec19281a50262 0x203c0ff420d862a 0x10a44d5800f0e36) (w 0x534343820d10d6 0x29ac193889f0376 0x25bc46e88fb110a 0x2c40df8d990a7e))) (q (q (w 0x13c29f814f035a 0x24479810b00ba 0x2f3c1e440b18216 0x84c062414d8e9a) (w 0x1822062c98f1bf2 0x3ac157819902e6 0xc243a680090dc2 0x30c41ed8e0507ba)) (q (w 0x2b1c522825f0d02 0x31460e83b9084e 0x1d3409e814d11fe 0x2c432585f5131e) (w 0x42c02e804f0daa 0x13e478805d04d6 0xadc3de8ad30ee5 0xc5409c80150f92)))))))) (q (q (q (q (q (q (q (w 0x4240d283250262 0x2c6756841a80bb 0x31600784af196d 0x1a62075c2b30e05) (w 0x1862085c2ad0876 0x536337813d8822 0x53e26e84670459 0x13a0d6c7e10f91)) (q (w 0x2fc4ce41bf992a 0x30f41778c8883ff 0xc4445c8e2f054a 0x221461e81a9063a) (w 0x83615288f511f2 0x84e0df88c911ba 0x32741eb865d0771 0xb3407c873501da))) (q (q (w 0x159a10ec5150df2 0x4a04ec565013a 0x158c47b84bd03ce 0x34942cd84d30afa) (w 0x2443fc809d0816 0x18d410e889f18ea 0x11cc19b833d0e7a 0x21ac0d487070dae)) (q (w 0x13c36286f91a66 0xe7c47b401391f6 0x28f44c483c30a36 0x19b431a86391706) (w 0x133425983810c06 0x1c7437085650ace 0x13c36286f908e6 0x12c4692409191f6)))) (q (q (q (w 0x8741fe889f0772 0x1cea04ec8fb009e 0x2e0c4c4851b08c6 0x15ec0f385af013a) (w 0x19a44bb85c311ee 0xe3c048840b0822 0x111407f8971092a 0x21ac0098e2110fe)) (q (w 0x23e44428d330352 0x1be422186d711f6 0x2324109804f0d8a 0x193c0df86e10ed6) (w 0x24646e88f50aa6 0xfdc4c4829112d1 0x306439b87330116 0x230407f84448117))) (q (q (w 0x284400983fd10fe 0x23e436b804f168e 0x193c4648a010352 0x1a7c35e40138e3a) (w 0x14d4535889f07be 0x159433684cd09ca 0x11cc027871d0ace 0x3e440d409d91f6)) (q (w 0x12ac47b81e7161a 0x3ca43e7882f013a 0x1ce43588635064a 0x13c19b83390e6e) (w 0x4c438e8a010dae 0x324204ec8fb11fe 0x3fc0db84950952 0x2204586827110d6))))) (q (q (q (q (w 0x4c04e8e2110b6 0x221410681a91402 0x1b5c38e88fb1192 0x2442dd804f0886) (w 0x237447a864f037e 0x21ac0db889e8027 0xd940948ecd063e 0x1be432786d71a66)) (q (w 0x2460a1804f0d8a 0x65c4bb81691255 0x3b341c783ff0c6a 0xd9409487f1146e) (w 0x244499831f1156 0x1b5c37086f90286 0x193c009804f0886 0x154c00986e1016a))) (q (q (w 0x1fca009c8dd11ea 0x2464578851123a 0x1840328a4d02dd 0xa7c675851300ea) (w 0x5a60df8884813b 0xee40078075127d 0x24455a416f830e 0x13a0c3c013009e)) (q (w 0xe2402841978122 0x4c0cb88fe837f 0x79c2fd8222832f 0x206c0be8704841b) (w 0x30c43638955048e 0x215404783d907ae 0x269428985830d7a 0x17cc22186d70772)))) (q (q (q (w 0x1a1c02780ed01f2 0x197c1e580ca811f 0x3c0df84c511ee 0x1a1c04783df1162) (w 0x1b5c239871d113e 0xc9c331804f0886 0x4c0cb88f90352 0x23e47a818702d2)) (q (w 0x22b2065c745168d 0x5a6476831f1bfe 0x173c19583211dc5 0x3fc38e8a4908e2) (w 0xff46b581690b6a 0x264c36b811707e6 0x13c00984970886 0x5a6009804f12c2))) (q (q (w 0x5a41f08b0d11b9 0x264c08b83fd1ad6 0x110c36b8013092e 0x12e47594013809e) (w 0xffc30a83a8822f 0x173c129892282d3 0x12540bec0ff08e2 0x227c1ac81b902d2)) (q (w 0x1c7446488ff065a 0xdac02784430dae 0xaf2065c0130196 0xff435c8495016e) (w 0x2d8c508858306a2 0x1be41ab86c50e8a 0x84205bc4430dae 0x5f420241698632)))))) (q (q (q (q (q (w 0xcb444f81b906b2 0x32c05b88c911fe 0x4c1b5804f0e3a 0x2dc1728012816f) (w 0x622009c01304d6 0x320205bc8ad190e 0x126c08e8cb1137a 0x3302065c6c50886)) (q (w 0x47602784430dae 0x231c699871310cd 0x5f602786c50df2 0x135c4358d9b03fd) (w 0x23740d48d331172 0x13c36286f91192 0x13c4de801311f6 0x62678688dc830f))) (q (q (w 0x11c446a811d02f9 0x15cc24a833701fe 0x14540c38657073a 0x221422186d70312) (w 0x23d4009804f0196 0x27b419740cb84c6 0x1be44de891f0172 0x126c17c411d8b02)) (q (w 0x1b8423880ff12e2 0x113c19b804f0886 0x1604183811d0ed6 0x32c2f088c91b32) (w 0x4c22186d70dc2 0x1d1410c40cb809e 0xcdc0f8872e823b 0x125407f84710b9e)))) (q (q (q (w 0x110c36b8657073a 0x47447f417d809e 0x5da08ec013009e 0x3c1dc80f700f2) (w 0x6e41d989d901da 0x474196889f1982 0x5f402784430dae 0x1e606588c90026)) (q (w 0x11a2042c6c50109 0x13c456881501da 0x21446e831f0642 0x4c22184970d06) (w 0x15ba042c04f00f2 0x1a742828c53079e 0x2143a887370a72 0x1b5c4648471066e))) (q (q (w 0x4c22184970d06 0x13c03c85b501fe 0x3bcc1d186ec80f3 0x81436b8123092a) (w 0x2edc6e683b8810b 0x3c1c08c330c5a 0x21424a835d0746 0x110c36b86e10246)) (q (w 0x4c10f86c50df2 0x21d2042c04f137a 0x21407b8bb7070e 0x13c4de86c500f2) (w 0x2d446e831f113e 0x159a042c0790dc2 0xe743f840b589ea 0x13c0098443010a))))) (q (q (q (q (w 0x258403c82e500f2 0x8ba03cc04f00f2 0x3a40a9865503be 0x203c0bd809e810b) (w 0x23d4699886a813f 0x8fc265809f11f6 0x9c65c83b9085a 0x257407d83870056)) (q (w 0x33041c08085001e 0x110c36b86e106ce 0x1be403c85f30026 0x21646e804f137a) (w 0x1af400783870771 0x2c3434380ed13b2 0x4c22186d71982 0x21446e804f00f2))) (q (q (w 0x1940388c72810b 0x484203800f0862 0x22c40c0818b1312 0x1b5c1ce84950cae) (w 0x110c04286570ae6 0x9aa038c04f0026 0x11aa038c07100f2 0x110c24b818f0d06)) (q (w 0x37a400740858be6 0x1a7c37f891f056a 0x79c2c083070b5a 0x1c42f08d9912ba) (w 0x4c03c85f3010a 0x4e02784430dae 0x2da038c08f11b9 0x13c38e800d009a)))) (q (q (q (w 0x32543f488c50e9e 0x2294009804f0122 0x13c009809100e2 0x13614a85ce801b) (w 0x341228c9505f1 0x1e602780130dc2 0x1c603c826b00e1 0x1bf418381750771)) (q (w 0x3c40d81eb0d6a 0x110c660868701da 0xc9c4e5889f0dae 0x8bc0ef84431982) (w 0x88432586d71506 0x4c04885f5048a 0x91447f88dd009e 0x4c048807900e2))) (q (q (w 0x3dc44b4071809e 0x34122826280f3 0x50c02780130122 0x6042f6400d80e2) (w 0x1d342da833b0992 0x13c36b8013001a 0x4e34f878e801b 0x33aa006c5530019)) (q (w 0x38402140718392 0x3c117844b022a 0x29415d808d00e6 0x10e14d80870146) (w 0x21626e8a1b11fd 0x2404046c7c70b15 0x158a047c8fb001a 0x2da41dc808f010a))))))) (q (q (q (w 0x2342b2408591f6 0x23e006890116d2 0x46c0f2834f085d 0x240429087c711ba) (w 0x2372048c069001a 0x158c26681830086 0x115403481c90122 0xf7c3fe808f0812)) (q (w 0x23ec5b48085076e 0x10e0068901168a 0x1ac0b382ff028d 0x6f43d3829b014a) (w 0x102459288dd00d2 0x159c25687c710d6 0x121c3c88aa70342 0x2da45a28043113e))) (w 0x23c448088fb110a 0x43801a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,220453289377796),(4,123703179010133),(5,2040039),(6,17114521721),(9,69219120722232883017269396),(10,17593863946245),(12,382835107062423557),(13,27771541862351575932242049542045798232490286039045),(15,66527433515093),(16,37936842579973),(18,139103321989175),(20,14646994047942407692292),(23,73753035317191154599231637),(24,1153060607123234868),(29,39034340671495),(31,21104030014089462360109902238228889646),(33,4868310683173888871411851471355928),(34,459410047710519335),(36,38388006895679900590964765),(37,252558508504491642501588156455),(38,14646962521644497838084),(39,17114497145),(40,9408924971010579005492),(41,139102516093015),(46,309519165739276821941115363345),(47,1843320),(49,38387896282753508818911248),(51,1040455223410401433),(56,72845344589571485041041544),(59,119860458823823),(60,8449599695888791609477),(61,9408794346274111004725),(63,1139547611097473239),(64,140204713124060),(67,539804727765020336780639010951),(68,788217905451991176),(69,42540468498610616544949474973264879761),(70,378848039585500190649545564192),(73,69825297080375),(74,1967616586453945731687391428812817),(75,37783064348007571302817812),(77,2028377149789379024248067114287110),(78,72845639868082703123513489),(80,9335137992515239993397),(83,16979255381),(84,968374537145385126),(88,6815169433920674243140822487138320),(89,5756068781163868618805),(90,307038449293313298171917762588),(92,100067571884085),(93,2398283911109697249286),(94,53882311630898),(98,41211057896759131286836115241543286916),(99,2029380564179484909574),(100,8523427155094132138036),(103,436895896790343705),(107,70126220505415531740192793),(108,564539045773468648962899058743),(109,454910295165779973),(110,15089819488501457166344),(111,25389360799403214108672004),(113,9335088446322269692009),(114,77077212075463598836686900),(116,117107988783156),(117,74357940935341591244529716),(118,140202431127709),(120,38083524784860919811653676),(121,2039904),(122,86321663090740),(124,117108525670452),(126,702645114753835061),(129,990388907281769675807300927506),(131,572025879736918108),(133,549493036313665555),(134,1139537163924217958),(135,468430990793498671),(136,17115838899642535859787111778115502104),(139,66463874518071261215460302063141183506),(140,8486529200182671515712),(143,945856537599049875),(146,3959873558),(149,38388006963242141405863958),(152,508942495712141344),(158,901257829469620001630811988012),(160,31435797993665150559920133),(161,1499188),(162,680113367083835445),(165,842261101785809036),(166,60482389106812223200164315757495582764),(167,4612140935321770827796),(168,9224371956933029240979),(170,252558508393802167011315433476),(171,9445872501804441993429),(172,1108018014988288175),(174,572025878663061551),(175,8117351113336103870612),(176,1153061708514386092),(178,524312),(180,217711691341870),(183,40545875969112129981177812923727364241),(186,7859236318338851512468),(188,9445872500154771898583),(191,77380587606848379209392288),(193,14905541230836763238432),(194,572024226576769071),(200,5111781310923188641579696378847379),(201,2089298657723290842374773225496597),(202,596757225082654602035285229700),(214,143617668984422439949571260420),(215,38387158331941710465277956),(216,1121528813736173783),(227,4685981958661636341798),(230,143617669242685874626925633556),(231,123709421158521),(232,1085494519158989007),(233,2028481146425487631770130080636948),(235,14646962521644095184916),(243,15369281588),(244,42207978933214922353553953089818779654),(246,38386973832958183657906197),(247,38387859344250806676676633),(249,571987392802971655),(251,443777058048177936718159668127330583445529),(252,38388006967746293205311574),(254,1253430),(259,1130524467044843668),(260,85772108210197),(261,9076838540037728886919),(262,8892362064610836152372),(267,38387195193890916597440534),(274,4685941425715099918383),(276,220455974060076),(282,279807698175818434919547650064),(284,628947897750361596845895303334),(285,57181383196717),(286,314474552304838721562902642716),(288,4169432590551519764557),(289,9039940546092263465166),(296,572014334193311791),(298,30239925592079),(300,1216014784571498502),(304,628940642424331268322118254734),(305,16913006645),(306,968371786956832915),(307,8322211925),(308,247727118711201811),(309,1581108),(310,16711131189),(321,139096341798996),(325,76473561187221734990266528),(326,1085487370991141009),(330,1787959290313760772),(331,1751930493294796804),(332,77380587593332631719485585),(336,1153054008711561361),(344,71335183677927803335647284),(347,47832446869511),(348,3763527634444456501268),(351,1040449171868319797),(353,9445746394417134674080),(358,9335020892328060756020),(361,70126146885084519554785332),(364,37782621459499023270576132),(365,1139533865389334624),(366,990909026748571795),(367,20605326119329653072569700807524859948),(369,29017724939481407440912404),(373,119860794851527),(376,604183958291987807583545737422),(380,1116998272919207989),(381,8523726907),(382,69827377619015),(385,572019281593229374),(386,442392),(390,628949711360505988119847649435),(391,14905541237433698803765),(397,314474553005990655443782287404),(401,508960089374433305),(404,16624685581754491820236804),(408,69827377635407),(410,4575053767648745979932),(413,9445818456958974992544),(419,314474553411792001818159595574),(421,463918594066161671),(422,51682885181459),(423,12953575596),(425,1153061708514443439),(426,14631403599),(429,30831298131823994318561284),(432,217711691440174),(433,1139534415145738326),(436,140754468757724),(444,4868332955213120127281992664490120),(445,2576145825246059546052135162912793),(446,30528771529027800646492180),(448,626472622282310627746025013440),(454,688374454119849186072822095878),(456,15053106167432971141196),(457,9297717512285738139702),(464,1121530463808921815),(466,4685981937217938071569),(472,224306412503116),(478,27808430162463454560198676),(479,1148557008301629597),(496,1013428127953821748),(498,4685909879623900176409),(500,238706724847099912),(506,77380661434359819540275390),(508,4686036011203685031965),(512,7637807818416422305939),(524,15053106176229332672544),(532,123709689569425),(533,77380587593332631518183569),(537,8892375605649576943782),(542,292764215503224854),(544,14351972260597132320786),(546,19647332212725034982252566),(547,1139528365683712054),(550,37480722248663321169739820),(553,4686035998007196393489),(554,131951059804241),(555,3320792278522472734741),(559,70126220505421030774784055),(560,4169459613798752854093),(566,604182749403052672253066592404),(568,34088551882774),(570,314474553374970580061811040311),(571,4949482416688577880360226479358100),(572,140202699579596),(573,1139543212379906212),(576,47834259382294),(577,3542202753600629358668),(579,116558702321757),(580,3173222820734921252885),(584,4990042280206309504203040901742740),(585,3285287),(594,454917993894682649),(598,50583239565331),(603,959364588171739188),(604,14757823148216879308818),(609,15089995133836471926812),(610,126459139006569),(611,572017630178107414),(619,2029285977041364189188),(620,9335137992517187469517),(628,8154424768003639353397),(629,4686035998007800373303),(630,2292073236158125441925010654543876),(631,391851654649405462),(632,12839492374438441811996),(635,1085494519158644788),(636,33854018585813373099032620),(637,20771641863224014103992511273524936708),(640,986405427121201300),(645,69827176570927),(651,314473948469262345536983933006),(652,69826370822199),(654,67964976031654427141191159056177733657),(655,1148557009912471759),(657,53332421566486),(659,38388006967746843095203917),(669,4685941425712012869679),(673,9408924968811891384480),(677,1108005919353659542),(682,2576118579078961000193125115068422),(688,563017030140936269),(692,76473745542069733964357766),(693,2535581006341135234067634657280044),(700,1139547610292166869),(703,1139548160517701811),(707,2576175538829759720132764454305838),(709,1253440),(711,314470925970241356379577516064),(712,1139543211641413805),(717,98531513050719486512644174),(718,68726725288027),(719,1153060609002872996),(722,8892312542606517280913),(723,604186074354943536038498705433),(725,1062977070777794724),(728,3689546993467687747588),(732,626472017007635983251549601888),(741,175654130839355399),(743,30240126844950),(744,1139528917520195737),(745,4058752127208774164559),(746,38387195238944507204976679),(751,8191322743263783526545),(761,16443416628),(763,16443547700),(764,68727664648261),(775,123709488152729),(776,68726255427661),(777,37480832969673354212917292),(779,1639378441399312433),(786,117106310848599),(788,490945691066671136),(793,37781293329957262518034478),(797,1824004580007124998),(802,2089231806845254059076751081005060),(803,1153060609606778932),(806,1139547611097399511),(807,131956831363177),(810,117108995416116),(813,26297235908875983368978457),(815,3837386693622905561120),(816,69823436044574058253271172),(821,4575283472122811891761),(829,38387453335714109019439118),(831,118761685901447),(833,8523409190731657134287),(835,118208037281844),(837,77380144830940816575168676),(847,1031444175731146949),(851,4685981958111478079510),(852,572013781216280623),(864,16712114228),(869,9445872497402301284404),(872,125351036895284),(881,1139542655241158743),(882,8117540287063797047348),(887,563003834994483255),(890,37479061839020409017827350),(904,4648867767190884286486),(907,140754468831452),(909,86321663098932),(922,77077138351537698848776244),(932,1044961022799544372),(939,9445881522748867354839),(942,1085493419445878836),(943,2576138397908276654113774499119148),(951,549493036447866899),(952,216055242866692),(953,218254266122244),(954,1139547611097506004),(955,213858904293420),(956,222652312633348),(957,3318039),(958,224851335888900),(961,2576175538829833489089161882615852),(962,3252489),(963,3318025),(964,3350793),(965,3318031),(966,3350799),(969,1040453574210543748),(972,3252503),(973,572025879736934494),(974,140754468831411),(975,3350807),(976,88255274473445787856699396),(978,38388006891177951707627582),(980,8117526747124300128390),(982,3318049),(983,1581110),(985,3219749),(986,3252517),(988,238718269719232517),(990,3252519),(991,1148557009912430812),(993,3350823),(994,216057927548972),(995,314470925711986937148620578848),(996,217707194990636),(997,224858517020718),(998,222105241501740),(999,224854020571180),(1004,220458121805900),(1009,8892375604547246407816),(1011,299612623073542241224168251399),(1013,4685756751738810236956),(1014,1139538264443338925),(1015,3252549),(1019,3252551),(1020,3318087),(1022,222657145061452),(1023,14942268070955837972498),(1024,217709342736460),(1025,14647120165776485146642),(1026,14757800630218742456338),(1027,15052948535398095282194),(1028,4132476041012858945552),(1032,3318097),(1035,224307217989731),(1036,216060880781411),(1037,959364588171853876),(1038,15053110685878018850874),(1039,47834460594229),(1041,77380144799410672119767247),(1042,3318109),(1046,15053115174631689027616),(1047,3318111),(1048,534855082268683806469490794558),(1050,3219821),(1051,3252585),(1052,144128933447737351),(1053,138548934615093),(1054,3837386691972967055367),(1055,8560329705974398378119),(1056,21103725753174213833784206204711616516),(1057,3285357),(1061,3006759),(1062,4686036006805437251688),(1063,2619698896935045136423),(1068,3800475183379724541977),(1069,508960088569397265),(1070,4169459613797410512944),(1071,8855464076159304409142),(1072,1121517267924459716),(1073,8523395679932775022742),(1074,5192923324204827137554109807730741),(1078,69825095983126),(1080,117108525670534),(1083,5608368711287790272536),(1084,1121518367771648213),(1085,1031446924644491461),(1086,1040450275608510599),(1087,35738289020960),(1088,2398355982997856133142),(1089,314462765019847561098163421208),(1091,29139474259987),(1095,4990007617582793537149608980389943),(1099,8449599695888791535749),(1100,74357424381469331945603206),(1111,1148557009375371469),(1112,9076798001593970188423),(1113,69521425955105634350530710),(1114,1098981124422664244),(1115,14228693133),(1116,247727118711201797),(1117,76473634987712128990503090),(1118,69219305198682468769243342),(1119,1139528917050818717),(1129,16912711733),(1168,5050854846393859012713111079411813),(1172,1139529467276009619),(1175,61026586763311),(1182,524342),(1183,792721505079361671),(1186,1139528367697559616),(1187,4685981958109330333718),(1188,69827377741886),(1189,1153027620230922385),(1192,69825297276990),(1193,382835107532316694),(1195,1071984270166614182),(1196,391843406298685460),(1197,16980385985),(1198,127008962683013),(1199,125352446664809),(1201,9445818456959444689053),(1202,139102583955577),(1206,14646994047940528488452),(1207,1253428),(1210,9335151512112028197038),(1212,1139543211171651741),(1214,572002786771132454),(1215,1153061709319930076),(1216,8523341871),(1218,2576175538527085489306150692552724),(1219,8744328710220390654032),(1221,136903760986196),(1222,508967238012248109),(1224,119307280056406),(1227,9408879930062610268305),(1228,69827377872990),(1229,572019281391788079),(1230,990887586070429841),(1232,8117288054693976645684),(1233,69827377872958),(1235,572024229194113079),(1236,572025878461554743),(1237,127008022601863),(1239,140203907670241),(1240,572019281996005438),(1242,30240126828564),(1243,1842001386330562566),(1245,34088551882759),(1246,139103053717710),(1248,139104663568468),(1251,3320765255823988736044),(1253,117107988676660),(1257,9445872510600199151790),(1260,121510330744989),(1261,140754468700371),(1263,1153060609002676381),(1264,117110270566547),(1269,69825498669118),(1276,454892702778236933),(1279,2039872),(1280,14967038078),(1281,2039862),(1282,571992890495352870),(1293,139102919516317),(1294,571992890495336480),(1297,34088551882790),(1298,139103053660317),(1303,69827377856604),(1304,571992890495377446),(1309,4685909894469454929945),(1311,9445854497302007029976),(1313,8855464076159572877366),(1316,864791192402313269),(1322,2039860),(1324,4685909891719534927897),(1326,508960090515308561),(1328,9445872510601608790190),(1333,131956697178221),(1336,15503515702),(1341,382836208453320729),(1342,12885925941),(1344,563017031214735452),(1349,3579060193707361017881),(1351,382835108740366361),(1353,81073589989720068),(1358,139650929770550),(1363,436900846605959197),(1364,436900847075696665),(1365,391858252256043033),(1366,307038147283241843596432998420),(1370,16911966261),(1372,116561924366471),(1374,33854018585804027250196524),(1378,68010194893611054185111712),(1383,936844940499099784),(1397,9445746394417134698656),(1398,77380144799408473029337248),(1399,8781474434586324025489),(1401,8117526747124300128389),(1408,544992186539229222),(1410,1139534415213011092),(1413,10470006849),(1414,16912711745),(1415,106113677393948),(1419,140204712927445),(1423,3136320334185749331972),(1424,9445881522749001416894),(1426,1837530776884428881),(1428,69826371133531),(1429,123315119582654135588864081),(1436,3173083187703512612868),(1437,37480722248671019093557292),(1440,34088551653395),(1441,572010485097168925),(1442,572010485097603104),(1446,391851654649405465),(1448,4575080792545045086236),(1449,140204712845505),(1450,88514981232656),(1456,69822679752751),(1459,10268852361),(1460,508960089911697440),(1464,2361444478803599786012),(1467,4648867771589467684908),(1468,567488741649006636),(1470,110621398472192531379150926),(1471,66498890031626627224674452),(1475,69825296998447),(1476,37480832969669508069965873),(1481,468430992672219143),(1485,3837386691975785865248),(1491,468429892825489444),(1498,468430992873545735),(1499,9003002018100078477460),(1500,572024229395554336),(1501,4501496501875354517541),(1502,108312969494662),(1503,414377896640176147),(1509,572024229395554366),(1513,1837521980522930254),(1514,1085494518219399313),(1517,1139543212245655709),(1519,76473450213997476484194449),(1520,37781330200920812314214404),(1524,4648863265240792809516),(1528,314465183056012789434441646124),(1539,1824027674583752780),(1540,1783495277937418316),(1542,1121517267924459668),(1544,563003286044188704),(1545,563003284902903825),(1553,1148557009711145135),(1555,9408961008055680303320),(1559,549493036985049138),(1560,16174760113),(1566,463906499438460975),(1568,2089231806845254059076751080964100),(1570,9799082121),(1587,9003096605238333579428),(1590,1148557007496159389),(1592,572019281391935567),(1596,508966138433806372),(1597,52232909922324),(1601,9187469459386929922181),(1602,238708374383042582),(1603,436878302859436054),(1604,436884899660742676),(1607,88255274563518880117104644),(1614,1139548160517644445),(1618,524340),(1621,9076770979996205965462),(1631,5152341178370962201361577613508743),(1632,9076838537839242788999),(1634,9335137996365948010660),(1636,508960090515251217),(1640,1130525566757953671),(1642,572025879736934462),(1649,571992890495377430),(1650,4685864843627626668057),(1653,72845344589573134576918664),(1658,1067415241073754160),(1659,626473226597592426626728304788),(1664,1139548161054703709),(1672,88859885128367218314625030),(1673,127008962560183),(1677,15053052124237509427229),(1681,14905478154053029724189),(1684,563003835598651442),(1689,626473226744648405331644784657),(1697,1581080),(1699,279803768650400330518922051588),(1710,125357547167876),(1711,1139543210634780829),(1716,454892702778163205),(1720,47833453633555),(1722,3959873574),(1727,139103322218702),(1729,31133160660864922755940356),(1733,1139534415213011077),(1734,47832447107091),(1735,563017029335531597),(1736,222105711321134),(1737,4686022496006420889647),(1739,17114587340),(1740,131956697145449),(1748,508963937866604583),(1749,1842018978516606982),(1750,84023517582450822507331602),(1753,572017629976780822),(1755,382851053470777349),(1756,38386900045993434027507756),(1758,53332622811168),(1759,3763342978061292322820),(1761,572024230469156911),(1773,572013781216305199),(1774,954848886466486293),(1778,38388006877664403509403701),(1779,4686022496006420889679),(1784,13503521126143398363185),(1786,391847256133115929),(1787,130857387729079),(1793,37783101318059662709833774),(1798,391843405828792327),(1802,4685909891719199383577),(1804,572008833883758630),(1806,57181383442477),(1807,224854490390574),(1808,436884902143983641),(1811,4686036006804967137335),(1816,2089231806845364757556692634509333),(1819,572024229798355023),(1822,69826370871355),(1824,68726725271643),(1833,563003286043729945),(1836,3763397025106856566790),(1839,76473450434700800018735264),(1841,1819524072808636460),(1842,292749920375586836),(1847,8117454689530262225029),(1850,240189082819664412155060797484),(1851,468430992672546863),(1852,9335115478367811158180),(1854,508963938873499696),(1855,508942496181723153),(1856,4685981960860726591535),(1864,2361467000100808409132),(1869,12839492374438441771036),(1872,572017632124346401),(1878,508966138500735024),(1883,572024230267854903),(1892,4685981960860726730799),(1899,53881573171255),(1900,2398315445652467793924),(1903,2039832),(1915,139103052759068),(1920,8275502924174410412610115970015265),(1921,508960090381033489),(1926,10469515317),(1927,983104),(1931,100061396803607),(1933,9482765964655509372982),(1940,1819489987813892140),(1941,508960090515693600),(1943,3579060199205053341716),(1944,38085258954455229361668140),(1952,1139541013222342862),(1953,468430992873914404),(1965,72846340961463739788607638),(1968,4575080792545045028892),(1969,4575080795293824098332),(1985,1130507972356915350),(1986,1139544861982875868),(1987,508967238012108845),(1992,126451958227045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2716604 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x302446e82950f5d 0x23ec00689010f8e 0x29746a3856480d7 0x4ec00c803700d6) (w 0x3544a98b69168a 0x34478890111f6 0x232021c04300d7 0x23ec00689010776)) (q (w 0xa6c0c188dc810b 0x1d40e487fd014a 0x102422a840b00d2 0x22145a280850aca) (w 0x23c448088fb00d6 0x1d602183bb001a 0x227c442808d154d 0x23c448088fb00d6))) (q (q (w 0x3402183bb00ea 0x398c5c383728087 0x26d2035c7fd17e2 0x114c03140759ec2) (w 0x1dc0514063862a 0xa8203bc1b719d6 0x2d846c840858eb6 0xb9c464833f06e6)) (q (w 0x136c60382f311ba 0x23600689010ace 0x2324152833f1b59 0x11cc604879905ce) (w 0x23e0068901110a 0x21aa048c29f00ed 0x286c04784130b4a 0x12b4204832111fe)))) (q (q (q (w 0x162c442808d0ab2 0xc74035408d910a 0xa7c038406b9b7a 0x10341dc886b00d2) (w 0x237450d806b07be 0x158c26e88ff05e6 0x2d14442808d0aca 0x2372038c00d1202)) (q (w 0x23241c182e50a3a 0x2c7c08087ef08b6 0x1e243be8c09180e 0x3542b3882d09b6) (w 0xef2046c9010a56 0x2404295808d0ab2 0x21aa046c95301aa 0x1ac2068a1b0122))) (q (q (w 0x3448085650812 0x135c206880080d7 0x237417288c903ae 0x36f42b288ff00d6) (w 0x6401b808d1822 0x3544a9813b00aa 0x23c44808b4500e2 0x2212021c043001a)) (q (w 0xb9417988c9019e 0x23c444f831f11ba 0xa3403b40438086 0x1c5a035c29f19d6) (w 0x1caa038c37119ea 0x1d403bc345125e 0x13342af8070811b 0x286c035876911f6))))) (q (q (q (q (w 0x21ac034832111fe 0x341b581990356 0x3c02038c5570dc2 0xc0c6d6845d0f3e) (w 0xa9419f89eb0912 0x1c425682e71192 0x1a450d806b11f6 0x6ac190886b11fe)) (q (w 0x2404442819908e6 0x843b84069801a 0x36b4244879708ba 0x1c625682a51376) (w 0x10c44280690b15 0x1374049808c80d3 0x18dc6df408d8ab6 0x1d40828d750a32))) (q (q (w 0x212047c2a50dea 0x261447f8bdf069e 0x2a0416c409191f6 0x840c28091011e) (w 0x12b422c845d0d1e 0x29ec11b81d5011a 0x21ac14d82e51192 0x69c06a890111ba)) (q (w 0x10c00680690352 0x2f7c1a7406982b6 0x286c042806b0436 0x1a447840858536) (w 0x10c0d1889e80d3 0x236442858b00d2 0x10c046819f113d 0x34480404380d2)))) (q (q (q (w 0x116c2ca81d280d3 0x2ce421d80ad110e 0x4d409d80370032 0x35423980430352) (w 0x7a200cc93d060a 0x193c47f83690db6 0x178400686e10ed2 0x186c7c28cc4811b)) (q (w 0x178426288ff0d86 0xdcc2ad8ea0811f 0x16cc72c8b6104ae 0x8dc188808d011e) (w 0x1c444184cd03aa 0xcfc1908a311376 0x10c2ab847300d2 0xbe2046c36b0032))) (q (q (w 0x1b841b5808d025a 0x2374046c0190596 0x6145a8408f9a86 0x156c26e868f0126) (w 0x8445c845d08b6 0xa94547823701aa 0x16cc2c2835a8123 0x1bd204fc64f1b32)) (q (w 0x323c3d88985052e 0xa94547823701aa 0xee2051c09f0cc6 0x286c07f84351956) (w 0x1b6c37a845b1abe 0x53c2ca88dd11fe 0x24404f80a31f22 0x35454784af1202)))))) (q (q (q (q (q (w 0x56c046808f025a 0x10c2ab800d0dc2 0x227a021c019054a 0x64021808f019e) (w 0xbec5a8401991e2 0x2367b182c68087 0x23f4040c0811201 0x14ac795408f899a)) (q (w 0x2443fe81828123 0x2460d484db099e 0x24404fcedf11f9 0x271a047c8fb011e) (w 0x24618e89df06aa 0x242035c1b700d5 0x92418887150df6 0x24635d875314c2))) (q (q (w 0x23f2051c6b10afd 0x133c26d808f0122 0x262c373408f899a 0x270423987530bfe) (w 0x24647e86d3011e 0x2402047c08f11e1 0x2402052c3d70f7e 0x21e443080a508f2)) (q (w 0x23e449088f6814b 0x12640058385024e 0x223c1fd88be815b 0xba447c88c90c6e) (w 0x110c369800b015a 0x15a447d80a50932 0x23c43c88610932 0x23e26688fd0122)))) (q (q (q (w 0x3f444c4091890e 0x303464182f70166 0x1b4c04884430932 0x133404788fd0016) (w 0x1fc47a408f956a 0xcfc0a2883080ff 0x3c01683788123 0x5cc49f8149188a)) (q (w 0xa4411581b7133a 0x23c079402d80e6 0x397c1dc407391fa 0x1d642a081bb12c6) (w 0x1d344b183b8811f 0xee2052c1bb0a86 0x1d6426c81791046 0x2ce24f8541015b))) (q (q (w 0x2de47184dd11d9 0xa2a039c07313fd 0x32e2c881b9069e 0x19ca070c4731315) (w 0x225c00740fb84ee 0x39bc5db40fd90e2 0x23f208ac871001e 0x20fc07e407380e6)) (q (w 0xb7208ec5f10b02 0x257400741238372 0x110c36d8cc1028b 0x53e0dc8af28293) (w 0x22f20a9c6db1981 0x1e0a0b9c5370a7a 0x36a433d417b8c7e 0x13b20bec34504aa))))) (q (q (q (q (w 0x60619f8ce3020a 0x5bc0c3c28513a5 0x286c01685df0aa2 0xb60db85150d8a) (w 0xdc3bd8bbf0225 0x6a409d89530306 0xe747a0416f81aa 0x141c0b980ac8313)) (q (w 0x26f4178418b892e 0x63e2218cab0a96 0x2cc6bf81c115d9 0x52c11740b38eb2) (w 0x7841bc414b8112 0x1be037814b0522 0x5ba070c0e111f9 0x221447c814b86f6))) (q (q (w 0x38447d800b08e6 0x3102070c8fd00e6 0x5be1528b410622 0x23f424e80e111e9) (w 0x38647e89ff1202 0x21ac44f81b70115 0x1c74781831f1402 0x1cfc5a988dd11f6)) (q (w 0x2c039808b8df2 0x221447e80e10da6 0x65e13688fe81c3 0x127447a88fd01c2) (w 0x49c0c740e191fa 0x17f451f418f8ad2 0x1aec369818e8343 0xbd404888dc831f)))) (q (q (q (w 0x23ec47e800b11f2 0x23dc0c78f0c8347 0xba446481a30bc6 0x2c47c82f511ba) (w 0x23720c7c8fd11f6 0x63c47882f50296 0x2214070807308e6 0x23ec47e800b11f2)) (q (w 0x68417a87668297 0x52c47f81f911ee 0x38436984731202 0x23f400588f90aae) (w 0x2c04540e191f6 0x3840cb88850da6 0x23f2045c8fd00e6 0x23f2045c08b01e6))) (q (q (w 0x22e04580e185ee 0x183c57582c305d5 0x2c9429340f38382 0x2ad20a5c525180e) (w 0x23fa0c7c4990c9a 0x65e0c783210eea 0x3542b1852b06f9 0x63c0d488f711e2)) (q (w 0x2ad403f8901032e 0x22c47e8073110a 0x1aec3ab40739e1e 0x3c3c0398ab50e8e) (w 0x23f417b88fd0116 0x1fe05c830c80e7 0x20e2045c76f1881 0x3b405240b9834e))))))) (q (q (q (q (q (q (w 0x8147ad40a58a12 0xac1038cf6831f 0x2672015c17712ba 0x1d0459041978a2a) (w 0x83c55c85aa8343 0x17ec3f181e30c3e 0x65634581948347 0xba43538f171109)) (q (w 0x1cc47988f911f6 0x23d448088fd0016 0xfd44bf400b81c2 0x23c454588c906ca) (w 0x1aec3678885113e 0x23cc053800b0e7e 0x23f417b88fd00e6 0x23ca005c8d311ea))) (q (q (w 0x17c00540a780e6 0x23d470a8a028017 0x17c28a808080bf 0x1cc47e88f30016) (w 0x1ff2005c8ff1e1e 0x2c04f405f8de2 0x23cc13388f08017 0x2e00580730103)) (q (w 0x12843aa857902ad 0x23c400588fd11fe 0x2e03988f304ce 0x29643dc85231b05) (w 0x14a41a682a50212 0x3c3c190800a80e7 0x29c6728f0e8017 0xcdc6cb81a0813f)))) (q (q (q (w 0x1b3c47f88af1bea 0x29c47e800b1202 0x55e79780a681c3 0x147c6118a2514c1) (w 0x55c6ee86cf0d76 0x38448789051222 0x23f404f8f0f0016 0x27e4648f0f0642)) (q (w 0x12846138ce51201 0x2c2ff80a70d7e 0x27c4788f0f11fa 0x27e47e82e91192) (w 0x27c787881f014d 0x27c3a98ab4813f 0x3b7c78788fd0016 0x7b415c400b91fa))) (q (q (w 0x4c10580fc813f 0x1fb428a815f05ba 0x1b6c28085810be2 0x144c4a5807c8027) (w 0x11dc0b8816d069e 0x1b6c009876500fe 0x17c400586e10886 0x1f6364858112ba)) (q (w 0x1eec11381fb1ae9 0x4043ed87710666 0x1fe11b86f5052e 0x1363e48e590099) (w 0x39f474086070905 0x142c03b8b610976 0xa9403f8317009a 0xac6ae40a7846e))))) (q (q (q (q (w 0xa94497817c8057 0x13446f387fc81c3 0x41c30287cd09c2 0x12a07ec6eb0632) (w 0xcfc5188a1d16c2 0x8cc7c341078352 0x52e0a5879a82af 0x57e31e852b0e49)) (q (w 0x24da016c9e10059 0x14c451410d821a 0x31b4470416d915a 0x2ddc01441719236) (w 0xa618c832b0f92 0x17c468981890b4d 0x6020bec6c30b02 0xd8c47041819172))) (q (q (w 0x68618c81ac8313 0x6b62e1884f0b89 0x2a720c4c1891235 0x43c7484025804a) (w 0x43e18c8cd50656 0x110c6c589290cc1 0x54c00741b7892e 0x13fc14682988377)) (q (w 0x70c150817f069e 0x1d6c215875b0d8a 0x23a0bfc5f5053a 0x3448b408f9436) (w 0x3446d41bd9272 0x5d47c141bf919a 0x4a450d8c9d0772 0x250c006891a82eb)))) (q (q (q (w 0x12e41d78b7c8387 0x2c3c19d41c99006 0x74e2ab88dd0ec6 0x3c1dc81210801) (w 0x88c03080650a02 0xa9471840618372 0x9441a08e2080cb 0xcfc4dd8ed88243)) (q (w 0x30c06882a50a76 0xa9461e864483bf 0x78e22388d883c3 0x13fc0f884330771) (w 0xd144ba82d10a22 0x3a0f2c6c50492 0x327407b86ad107e 0x2d420bac9e102ea))) (q (q (w 0x3a4415280bd1552 0x9f433a8b2513d6 0x1f342268c071992 0x1f143e987cf102e) (w 0x2f41918b50817b 0x11743ff8ed6817b 0x1eec3e0855b1032 0x7ec45c802101a2)) (q (w 0x2d0451189bb1b7e 0x7ae04983430a4a 0x19d205ec0bd0f5e 0x8d2058c44d0162) (w 0x201c34c871f10ba 0x396451180b1075a 0x4010827d08ba 0x7740cd81630006)))))) (q (q (q (q (q (w 0x2d4406689b503ae 0x1f3c40b8813054a 0x1f243da87c50fa6 0x12e2058c0bd0f5e) (w 0x20bc34c85310872 0x1eec3e084931032 0x2d0451189bb03f6 0x24c1a1851907da)) (q (w 0x2c43d786f3054e 0x104459d40b1817a 0x384378852b0cde 0x18fc0c2807716c2) (w 0x58e6fb88f6817b 0x1eba0cdc8c911f2 0x120a05ec0b1017a 0x3843378e7d0782))) (q (q (w 0x1ee2070c63f16c2 0x3843d741ed8226 0x142c4c086f10e56 0x2c431f80bd01c3) (w 0x321c4fc83288163 0x26ec03f40bd854a 0xa944da8d69011a 0x5560aa8a2283f3)) (q (w 0x7fe0aa834316a1 0x81e0fc80d10186 0x301c68d420b817a 0xc8c18b87cf0f9a) (w 0x82c3d7420f833e 0x172c2e7420b8162 0x27e44da80a7020a 0x262053c2a5019a)))) (q (q (q (w 0x81a108c6650cce 0xdc09d40a7814e 0x81e0668c85006f 0x4d2109cbbb058d) (w 0x6244894037806e 0x2c405387ae8313 0x25b460440a78416 0x1dc1a281f31ad2)) (q (w 0x105c07d420b854a 0x1e246b4805a81f7 0xc0c6e183b10d22 0x1e243cf838c8433) (w 0x8641268673164a 0x321c5a1813b040e 0x118410580fb033e 0x1f7c199420b8c7e))) (q (q (w 0xc0c4f582198ffa 0x15740a0421b844e 0x35a434886950e4a 0x4ec01b805a8283) (w 0x876604855d0f0a 0x1c9437884c31649 0x9343398141043a 0x1184113820b0436)) (q (w 0x9720a0c63f01f6 0x97201ec041007a 0xf409c8039006a 0x11a01ac0b50c2e) (w 0x15746d48673049e 0xe5c01a8133025e 0x166442289b70fee 0x1a343fe83b11002))))) (q (q (q (q (w 0x370c4f5872b08ae 0x35431f84610606 0x33410c4035819a 0x934339840b1652) (w 0x89c2308141006a 0x29c31f80e10c7e 0xfb468d40358162 0x67c18b87cf1e62)) (q (w 0x7ec51187ae807b 0x1f0c16381dd0002 0x212442982a70f66 0x3ab2020c6491e62) (w 0x20d43ea861904fa 0x26ec0fd87bb0f7a 0xfb466487af1446 0x3c2020c0410756))) (q (q (w 0x10404682a7054a 0x105c13e403d807a 0x1f14336866f0fa6 0x1061918317089a) (w 0x11e337813d0ce5 0x69c41a87d504fa 0x7ec45c87bb0f7a 0x2346ba810502aa)) (q (w 0x1d44da86f50202 0x6fc152803d0082 0x55201ec00b05ca 0xf406880c316f2) (w 0xf600582e5037e 0x13c006817102d9 0x6fc05e80419202 0xf6005803d05ca)))) (q (q (q (w 0x6240068025124d 0x22e454940258386 0x92c0a6408d8276 0x93402340a79b52) (w 0x1f7442180a71446 0x404046819f0666 0x24bc07d8711020a 0x89c17281bf054a)) (q (w 0x11e0058025007a 0x40403f819f0119 0x35a407d8711020a 0x6fc152892f136a) (w 0x9401e804705ca 0x33402040258016 0x23740058035004a 0x297420b858e804b))) (q (q (w 0xdc1c6403584f6 0x66a01ec1350276 0xb443540418c6a 0x227c47f88f11192) (w 0x11e3788b24805b 0x11343e38b2b0cd9 0x19b2053ce3d0f9e 0x10405384110c52)) (q (w 0x219c0cb88ca8083 0x81410088d91136 0x65c0c38aee814f 0x228c43786c50a2a) (w 0xb448188cd1236 0x29e31a88f9014e 0x1f1c39280470ac9 0x29c71e84610f9e)))))))) (q (q (q (q (q (q (q (w 0xf405f80d50082 0x60c3c3877b006a 0x155c0d481ef0ed2 0x1c741b586630dc2) (w 0x28c2020c00b063e 0x2322023c33f0096 0x12fc3fe404b82c6 0x129433a84f1082a)) (q (w 0x1c8c38f86990426 0x39fc15480af0156 0xc7c01e811304f6 0x4d431e877b0f0e) (w 0x18d447c804b006e 0x23240db88f4814f 0x23cc055c89f11e2 0xdbc39440b18726))) (q (q (w 0x9043fe82e30de2 0x29c02580b1094a 0xc7c47c86350c7a 0x84c207805e8097) (w 0x19bc33987a10c0e 0x9ec02c82a9015e 0x1dec3c3803d0226 0x1ed401b813b026a)) (q (w 0xeac1f182de80bf 0x29e0588c7b0a62 0x31ec3fe83711cf9 0x29c05884a50482) (w 0x11c025805f1d42 0x1f343e488271066 0x10447c83110f9e 0xcfc0aa404b863e)))) (q (q (q (w 0x10405888f880bf 0x30c02f80d5063e 0x732020c04b01a2 0x265c437404b8622) (w 0x228c02fcd330a2a 0x13c00686f90d8a 0x6a402580bf1202 0x244a025c00b063e)) (q (w 0x2404027800d162e 0x12e00581bd0096 0x1e1c5f4885b0079 0x29e0d487cd0ef6) (w 0x2be498800d1229 0x7b2053c311014d 0xc7c05840b58006 0x114403d890081c3))) (q (q (w 0xdac05380e100f7 0x1040e1804b037a 0x17c489404b8016 0x1be436288a3077e) (w 0x17e480804f001a 0x70c18f804b017e 0x1060058041037a 0x39f46e18e210a2d)) (q (w 0x18fc4cd83410ce6 0x13a2025c2751d92 0x1c643b4804f001a 0xb8430186a30f3a) (w 0x19bc10286dd1f06 0xcdc12d81bf01fe 0x6a47108131026a 0x2c33186e10aae))))) (q (q (q (q (w 0x40a053c27506d6 0x203420d83af103a 0x163414a877d000e 0x3861e082a51ad2) (w 0x3c62f885811cf1 0x1174410843909e5 0x165c070829508b6 0xf0407880af1ad2)) (q (w 0x19bc33981d50c06 0x26ec5a089b51cfe 0xc7c19e892f08e2 0x29c13a8227054a) (w 0x2c2057c00b0386 0x70c053836b00f6 0x29e00580af063e 0x29c05f80cd00bd))) (q (q (w 0x10402581bd0386 0x16c2012c00b004a 0x2f410388b904d2 0x1d2020c9b5033e) (w 0x10602081f903d6 0x51c271806d02cd 0x75c04687a31812 0x214439404b833e)) (q (w 0x69c4728915114e 0x1fc45c81d90332 0x7cc3788b410096 0x89c0c28077068a) (w 0x26d40ea847b0082 0x3440ff4041854a 0x23e402080c3019a 0xcca025c02511f6)))) (q (q (q (w 0x89c0f980070fba 0x34406680c30096 0x9447c88fb0082 0x23d2003c8ff127a) (w 0x24f447f88dd0142 0x1e01288fb000e 0x1c020c06911e5 0x188c0ba40078016)) (q (w 0x227c2198129031e 0x23fc00c88c914e2 0x23cc025c5f50016 0xc7c0f788fb11f2) (w 0x3bdc047405f8016 0xc7c47f88f5113e 0x9402f88f311f6 0x1a40054007800e))) (q (q (w 0x16c2003c00711e6 0x26d445c826903e6 0x96066819f041e 0x4540a483a3197d) (w 0x227c28a81b905ba 0xb942c088c9004a 0x237400c895f0d8a 0x198c36d800d0bc2)) (q (w 0x9647f800b0bd2 0x16402b83170099 0x25e4435889f07d2 0x24f415281e502fe) (w 0x178446e88ff0032 0x1c01288fb0016 0x278408e402591f2 0x2c0c0895f1192)))))) (q (q (q (q (q (w 0x17e188810680af 0x12c28a805711f5 0x2c47f8019113e 0x9418f805f0352) (w 0x7a2012c8f9000e 0xcfc51889bb0622 0x3c00887a08097 0x1f240a882a30f6a)) (q (w 0x92429b86fb1176 0x8e406a831102fa 0x232453880ab107e 0x257c2c086c30096) (w 0x342f086630bd2 0xc7c44f8ef70db6 0x2c47a895b11ba 0x12c04788fa8097))) (q (q (w 0x237418f8ef7113e 0x9447f88f512b6 0x34480800711f2 0x432003c8f30016) (w 0x1c2398025857e 0x8dc4da40078016 0x5dc009802a8097 0x237423780cb0372)) (q (w 0xc7422186c50a2a 0x35406688f1113e 0x24f2009c04b017e 0x1c47c8013063a) (w 0x1e005802511fe 0x18dc0ab820f0085 0x26a009c2a50a76 0x81c063804b0202)))) (q (q (q (w 0x33405e8c87033e 0x4c47d8979113e 0x237407182a50a76 0x24043d7800b0b66) (w 0x23cc46e8019001a 0xa0a009c0070016 0x2c009802584ce 0xc7418881e08027)) (q (w 0x6a445c890119c6 0xb2015c00b001a 0x179c3b48035063e 0xdac2ab86e10cc6) (w 0x4c015800d0352 0xb6228800b000e 0x1e842be8b9b03ed 0xf408980590552))) (q (q (w 0x1dec3fc87b50f7a 0xdc3e687c90f0e 0xc4418e81350276 0x3a01ac1a90016) (w 0x1a7c44b887b1162 0xb147a1403d8886 0x2edc1bb803d11ee 0x1b7c28a811f1436)) (q (w 0x110c36288c9113e 0x48401a80bf063e 0x2a201ac02b08e6 0x3c10187e30146) (w 0x14544f0861b00f2 0x232447d889f098a 0x4ec02a85e10016 0x2fc01e8bb68087))))) (q (q (q (q (w 0x145450d89e10086 0x232444f84c50dbe 0x2c2d9831f006a 0xb4362802b0352) (w 0x2c00c80070026 0x4e005800d1202 0x4c04089650015 0x23744ad88f48027)) (q (w 0xec3f38b008057 0x269a016c00b01aa 0xf341d886f1185e 0xa9432085bd083e) (w 0x1a342e940359462 0xcfc75b875f0e56 0xd40d288b8807b 0x13c401e86370c26))) (q (q (w 0x20940108d69003a 0x364470f87791022 0x14ec5a089bb0622 0xcfc18e81df136a) (w 0xd60158473054a 0x6b468886410731 0x44c3dc86950087 0x1fe43bd80030002)) (q (w 0xc443e287bb0f9a 0x2e4c2e585c68097 0x1a5415487790076 0x1ddc3d8804b0f42) (w 0x12e18e83110f9a 0x1eec3e687f90085 0xd402540438f8a 0x15e0158473063e)))) (q (q (q (w 0x2fc47a8b0511e1 0x2c0202bc05700bf 0x2ed401d81370072 0x11cc188831d0086) (w 0x17c2be800b0056 0xac18f803500ae 0x20aa01ac0070026 0xf9c2cd85310fee)) (q (w 0x1cac34686f10b86 0x15e32183410e4e 0x116c21c853112a1 0x1f340118641105e) (w 0xc7453d816f007a 0xc4406a8057067e 0x10e18e80428047 0x8c025857d005a))) (q (q (w 0x15c01a80d50622 0x1c009802b08e6 0x15f41888042806b 0x17e14188f28087) (w 0xb4021406d8016 0x35401180570096 0xd416d806d0012 0x1c009802b0016)) (q (w 0x23dc5ed88fa8047 0xac18f88f5113e 0x8c2f385e50026 0x17a003c0070016) (w 0x2a011c00b00d2 0xac1b5802300f6 0x1e47f8013000e 0x3f4438807d11ed))))))) (q (q (q (q (q (q (w 0x6438e85570cc6 0x4e17281b90016 0x23ec5ea89d90f51 0x69c43589ab0026) (w 0x6e400c832b03ae 0xb94464818502d2 0x1bac46e832d113e 0x119443e40138016)) (q (w 0x1b2403e85ad10e2 0x2c331895f0b02 0x178417281b90886 0x13400288048047) (w 0x164c6b486990b3a 0x4c01185eb0b12 0x7540b48229106e 0x232415289b5030a))) (q (q (w 0x6444f845105ca 0x155c47988f911ba 0xc64375871d065a 0x173a002c00b0656) (w 0x1340d082950072 0x1a009c1690632 0x1d941ba4005800a 0x155c38386e10cc6)) (q (w 0x3a011c00b0e3a 0x2f544ec814f0246 0x21ac14d802311f6 0x26ec08280b9066e) (w 0x227c02681b90066 0x23cc47c88dd0032 0x61418c832b065a 0x344003800b0dd6)))) (q (q (q (w 0x18ca002c93d000a 0x14a44a480238632 0x1c002809f02ba 0x104002c0070642) (w 0x94c014402b8016 0x424068802d8b9e 0xac49e82b91bea 0x2442002c007000a)) (q (w 0xc84002402b809e 0x16c0d04005800e 0x23dc2be8d69107a 0x75c47d81a70bf6) (w 0x1f2403285e10296 0x1ddc3c087cd0f9e 0xcac18c82a50d52 0x2c2f3814a806b))) (q (q (w 0x20c0b5818c8087 0x3dc0078127127e 0x854030404b81ce 0x12c280809d00d6) (w 0x288a025c29d0372 0x268c4a48b41022e 0x69c435804b066e 0xd402188fb03ae)) (q (w 0x1f3422889b503aa 0x1943e482290f9e 0x23cc46e8019113e 0xa9435486eb065a) (w 0x10400583190656 0x1c002893d0016 0x8a01ac0070642 0xc844a4856100e6))))) (q (q (q (q (w 0x10e375815d0a52 0x7d415287b90051 0x10c014c1090b9e 0x1c0028035127a) (w 0xd62708390800b 0x1600383210009 0x1bac009c1850025 0x22e400940438656)) (q (w 0x1c49e832b0dd6 0x28ba009c00b0082 0x12d44cc82590422 0x288c40184b9075e) (w 0x1ef40fd86990366 0x7440b878b0f5a 0x8a40018001002e 0x35a43e787cd0f92))) (q (q (w 0xa944da81850086 0x12e18c832b0dd6 0x23740a98191001d 0x227c37088f311f2) (w 0x19c4290833704e2 0x10d41988c711446 0x1ef40fd817b0e16 0x422e845b1bca)) (q (w 0x8402587c90022 0x1bac38381850086 0x2c02083190656 0x1c49e832d0cc6) (w 0x2662008c013000a 0xcc404c83ef07e2 0x9fc0e480971bca 0x1eb43e886990366)))) (q (q (q (w 0x5c00e8853102e 0x1f243bb82290006 0x10c6b487cf0f9a 0x1bac15289b5030a) (w 0x2c02083190656 0x4c008893d065a 0x23c2001c005000e 0x4e479801183a6)) (q (w 0x2c3c24b850916fd 0x23c444f88f50886 0x23d200bc8f311ba 0x5a009c8fb0026) (w 0x2fc06a80cd000a 0xbf41cc40038006 0x1ee43fc82cf0b92 0x1aa416c830f0002))) (q (q (w 0x2d40ee4017854a 0x1fec16387b30f3e 0x39dc1cc86950fea 0x43c01182fd0076) (w 0x181466a832b002e 0x2c2f38637109a 0x23d200bc00b0082 0x1d8c1ba40118022)) (q (w 0x7647a88dd053a 0x75c3d28199066e 0x25c3e484d509ce 0xc6419582a50d52) (w 0x23ec479832d0022 0x2c020893d002e 0xa946ed88408023 0x34431b832b127a)))))) (q (q (q (q (q (w 0x1c00280110186 0x33402080130006 0x2c001801101aa 0x24f2001c005000e) (w 0xb740a240118572 0x2c47c889f12be 0x4e45178199099a 0x11d401c80331c06)) (q (w 0x21b42e7804d0a5e 0xd0c47881af0e46 0xcac6fa8109030a 0x35449e800b0dd6) (w 0xc00880cd01a2 0x4240164013800e 0x344009893d1bea 0x4e00380030022))) (q (q (w 0xe409c81990039 0xd1419b85cf1cb2 0x37d4084832b0686 0x24f46fa8109005a) (w 0x44068801311f6 0x160018005000e 0xcac1a187b90115 0x37d408488591bb6)) (q (w 0x4649e86eb054a 0x1400880291279 0x23ea001c0070006 0x1647c8901135e) (w 0xe00383210005 0x2212003c5470149 0x99c43b40038006 0x4e0bc80f28023)))) (q (q (q (w 0xa00bc1fd0005 0x19c786401d85e6 0x162c479800311f2 0x2ad2010c8f50006) (w 0x84011c00b00a6 0xc077883a8053 0xbcc01488dc805b 0x23d400488f10006)) (q (w 0x102014c00b0042 0x65a011c00b0046 0x2c0b6886f01de 0x110c43140338006) (w 0xcc48d40398936 0x1cac0d585210072 0x924125825706e6 0xc745028311008e))) (q (q (w 0xc23880ff063e 0xcfc15285b30052 0xce1908023002e 0xcc02984eb11fd) (w 0x2c2d980290046 0xc17988dd002e 0x8e27588dc802f 0xce005804f1202)) (q (w 0xa4019832111c1 0x5c04080170b66 0x5c2d980290032 0xce00182f30016) (w 0xcc00182e71491 0xc17980170102 0x16cc01480170032 0xc8447340178016))))) (q (q (q (q (w 0x2c02982628053 0xce479800305e6 0xcc040801d14f9 0xce2ea8e18803b) (w 0xe600580690039 0x12445b386ab04c9 0xb445681b5027e 0xc7c22180030936)) (q (w 0x5c00e8ce301fe 0x174444f402d8072 0x2374001831f005a 0xb64648a7d003a) (w 0xb400580190039 0x1d640bc88648073 0x127c0e580911216 0xee00188a1120a))) (q (q (w 0x1bc40388e9b1559 0x1de4412843b0216 0x4442be80db1b22 0x26ec47f803b0912) (w 0xa9419f831f0a76 0x840168003025a 0xee00e84730072 0xcdc4188f1b0025)) (q (w 0x46c0e085411166 0xec46c88cf093e 0xe401080170006 0x1c62009c01d08e6) (w 0x10244748cd1130e 0x15c405683a90486 0xcdc03884cd158a 0x46c0e085411166)))) (q (q (q (w 0x238c476849f0c1e 0x4b400988df118e 0x8401680170006 0x10400e84730072) (w 0x29f400e84730016 0x227c2e888fe8027 0x74001800b0032 0x2cc47a4019863e)) (q (w 0x644c888ff0c9e 0x11cc00b80030016 0x6646e8013003a 0xa419f85b71345) (w 0x6400980171462 0x139c26a87a48027 0x237400988c8802f 0x2c00e800d1202))) (q (q (w 0xc173800305e6 0x3aa005c96f0007 0x1a7c11780138006 0x13dc0e881590eba) (w 0xc2fb86db0b02 0x76001826a8033 0xcfc26380ff1061 0x2c44240218c6e)) (q (w 0x227c1f28ca48053 0x331447a86ad193a 0x79c0c5861b0bf6 0x23fc02980410052) (w 0xf9444f402d8006 0x1b8447a87690062 0xdac0298041001a 0x8447c400d8006))))))))) (q (q (q (q (q (q (q (w 0x16e436d864f0043 0x141c24b80e902e6 0x1040068557160a 0x329400188fb00a6) (w 0xc01488ff005a 0xb60018142801b 0x259400680319192 0x21ec0dd400d91fe)) (q (w 0x295201cc4430712 0x10e47e803b8006 0x3114567400d801a 0x3e428480e50e6a) (w 0x11e00181c50a8e 0xcfc710832500c5 0x23e471b801d11ba 0x10447a80190dd6))) (q (q (w 0x6647d800d11e6 0x23d4426815f0b0d 0x1e6c1a183450dd6 0x12e0068cd50c6e) (w 0x7bc026c01d11b9 0x12e00c804b11ea 0x16043a486550071 0x17842f388f311f2)) (q (w 0xc00c81e70096 0x18c71040198082 0x1bac19f83251796 0x6600c80288073) (w 0x17dc10688b51861 0x7c447d800303ce 0x15470680df1b1a 0x322409c8015017e)))) (q (q (q (w 0x3422881a9064e 0xc01480190212 0x12e47a801d11ba 0x6a409887cb0831) (w 0x6400e800d11ba 0x6647a804b0052 0x1c1c47983e11619 0x12e0268003001a)) (q (w 0x170447c40558032 0x3adc06b84ef05ae 0x15e08486eb067e 0x10f40608e0d17c1) (w 0x399409c8015062a 0x2404003889f033a 0x17ec00e88dd00ae 0x15447d800d0212))) (q (q (w 0x23e202ac0190052 0x4244a380570be2 0x3b4214804680af 0x16fc6948532808f) (w 0x36341a68d710902 0x3ca441780df087e 0x2564192834b1cfe 0xc08481a5002a)) (q (w 0x21ac40d82a300ba 0x114444f80f9008e 0xc9c00189010aae 0x12c0f3805700bf) (w 0xc6528003001a 0x23f4014801900aa 0x23d41f088f2801b 0x232200cc003113e))))) (q (q (q (q (w 0x3601d802d001a 0xc2fb8d010561 0xc1698a2e8097 0x15e275801080ab) (w 0x12a030c00d11e1 0x79c30d8cc50d5a 0x312025c0030bf6 0x189c07a83b90aa2)) (q (w 0xe044ed86cb0d4a 0x17dc3438a1b0c8e 0xa02031c003001a 0x3740fd80590c6e) (w 0x2f4c3de87730fae 0x35d45dc8c09180e 0xcd418080930a32 0xc11984dd09b6))) (q (q (w 0x2c943eb828080cb 0xef404a8dab0c76 0x1942b185670a56 0x33c5b08233020a) (w 0x28745a288811682 0x2404032c1a9067e 0x23240068061009e 0x7446f40678052)) (q (w 0x9ac476406b801a 0x1374025c04b0006 0x12a036c06700d6 0x79c2fd806d00aa) (w 0x12e001806700d6 0x13c025801d11dd 0x231a025c067001a 0x324473406b803a)))) (q (q (q (w 0x28bc30687eb19aa 0x2dc47688e9019e 0x34027855711de 0x12c030801d0006) (w 0x2272036c02900ce 0x344a2876900c6 0x133426f826b00c7 0x34027812d0aae)) (q (w 0x3a038c00303ce 0x12bc33f871b00de 0x2d545128687188a 0x3c0c031889d10d2) (w 0x155c4a288e9019e 0x79c006804f025a 0xc038826b0006 0x19c014806100da))) (q (q (w 0xec47e88c90096 0x18600181da8097 0x17ca031c0030d81 0xc2fb40678006) (w 0x1be001868680db 0x37a038c0030669 0xc36840738006 0x1de00186e480eb)) (q (w 0xf8203cc00316e1 0xc3f5407b8006 0x1fe00189ca80fb 0xb32040c0030479) (w 0xc27b40858006 0x12600180488117 0x22d2046c0031341 0xc3a440918006)))))) (q (q (q (q (q (w 0x25e00181e6812b 0x14204cc003096d 0x12c47a40038006 0xc5419284f880a3) (w 0x167a04dc9491346 0x14404b88ff0eb2 0x187400983b8813b 0x1b6c0ac8c67045e)) (q (w 0x4e2c0808b03a2 0x34478801700a9 0x27400bc33f0096 0x15623980970bf6) (w 0x65434580270345 0x58400183530526 0x14fc2fd8097001a 0x15403489410e9a))) (q (q (w 0xe02881b10b66 0x25c03680131269 0x156048822e8027 0x22c36d8159005e) (w 0x4c00b81bd0b02 0x25c2fd809d0006 0x6c4239800d00da 0x340e7400380a2)) (q (w 0x10c001801380a2 0xe46488fb009a 0xf2034c97d08b5 0xcfc0e3898d03ea) (w 0x36da045c0030c6e 0x20a441987711b56 0x170c1f384830a62 0x414346868f0de2)))) (q (q (q (w 0x36cc3938b411362 0x22c02640918c6e 0xc331864f08e6 0x20c130408b91f2) (w 0x27618a89c68107 0x22e01d808b11f9 0x21ac0e2808900a9 0x237447f87ed074a)) (q (w 0x22dc01780510006 0x16a41eb838b004e 0x3404a806d012e 0x16042f8801d0052) (w 0x5c46e40038116 0x22c2f8801d0006 0x23f40098473012e 0xac48640038076))) (q (q (w 0x23f400180408027 0x13c0048926802f 0x4c025801711fa 0xe01d800d0006) (w 0x3c0938083010d 0x286c2878429011a 0x7142a0806f188a 0xb400188c8801b)) (q (w 0x3e01c88fe8007 0x159a00bc00311ed 0x5c2cc8b890cd6 0x9e0d481ef0b7a) (w 0x255c0a98bbd0131 0x18d401385e1098a 0x14645e581f10a42 0x1c43798d750126))))) (q (q (q (q (w 0x28745b089eb0466 0xddc19f84430352 0x56c03780850006 0x16409d40278e0e) (w 0xa543e880bb0502 0x11143e48777020a 0x28745b082330626 0x9c44f802b867e)) (q (w 0x23f446481a9001e 0x6c3ec400f8052 0x12e43e8878d0efa 0x6e0d48441100e) (w 0x37c2007c00f11e1 0x3b5c2be81fb1096 0x14640498bb90036 0x8cc03886f31aea))) (q (q (w 0x2d045b089eb020a 0xe4710802b1102 0x3c4668915067e 0x237400180290352) (w 0xf2007c02d11ea 0x4c4710863704f2 0x198c19f8d9903de 0xa446480030352)) (q (w 0x237447a88fd001e 0x194464400f805a 0x3e007802911ea 0x1de472c837f00d1) (w 0x3c46e401b8626 0x3e01d801d005a 0xc49680d911c9 0x59402b8892804f)))) (q (q (q (w 0x14c47e402f8016 0xca01ec00f0073 0x14a42398945067e 0xce47f803d001e) (w 0x202025c4eb001d 0x8941a18e1d0636 0x4644a480491332 0x16cc007852911d6)) (q (w 0xcc02580030afa 0x117a013c00f004e 0x2514484833f0bea 0x9c01e800f08e6) (w 0x9e007826711fe 0x23fc01386e31275 0x8c0074027801e 0x9447f4023804e))) (q (q (w 0x9e01688d6804b 0x96011800f004a 0x2022011c0230609 0x28ec2b2845309a2) (w 0x14a40d485611772 0x8c46e86eb001e 0x235a011c03b004a 0x14a4729402583c6)) (q (w 0x8e00e80228067 0xe6007803911fd 0x4201ece15001d 0x237c486803d0016) (w 0x2e00782670072 0x11cc005802d0049 0x387403e400b801e 0x17a44a4847f0d26))))))) (q (q (q (q (q (w 0x42447288eb0066 0x3c294802f09d6 0x46001800b0046 0x17a46f3859d068d) (w 0xbe0018074804b 0x181437585290049 0x3c008802f004e 0x7401d800b0046)) (q (w 0x674015400b91ea 0x1a5c6c782e2801f 0xdcc50282d7025e 0x2c2ab8b6104ae) (w 0x3adc4d483ed067e 0x18c1d040118dd6 0x227c287808e8047 0xa4005800f11fe))) (q (q (w 0x1bbc0c984fa801f 0xb8c21c857d01a6 0x44308809d0136 0x25241f6800b0aae) (w 0x5c5a083251346 0x62012c33f0052 0x944788557064e 0xc5455e40198016)) (q (w 0x4419287a5075e 0x2c2ab89a30c22 0x4619f80170052 0x44478807b1619) (w 0x3c38380190bca 0x13401880170016 0x11b403b400f91e6 0x54c3c9868300fe)))) (q (q (q (w 0x125c22180670a82 0x23f400788fa8023 0x23ec479800b0046 0x4342fa80d6801f) (w 0x36cc16b8b4d0b82 0x11cc0f18109067e 0xcfc10b812a8033 0x64464800f0212)) (q (w 0x7446e802d001e 0x23ec01d88fd0052 0x2c24b8020801f 0x24447c4019801e) (w 0x2c2ab801911e2 0x66014800f067e 0x6a008c0110015 0x348c01b813110fe))) (q (q (w 0x3444f8209033a 0xdac005871d10d6 0x3c1d2833f025a 0x642d9801111e2) (w 0x17a419f8b4111fe 0x23240078029002e 0x29ac720400d91fa 0x18f43e588330a62)) (q (w 0xcfc4a489a30c7e 0x3c331800b0aae 0x232a008c003001a 0xc54192807b0ad6) (w 0x21346f3889b0c7e 0x234442f8a4307f2 0x1bac00786630016 0x23f400680110006))))) (q (q (q (q (w 0x2374479803b005a 0x1ddc3d88060801b 0x3600e800c8023 0x2c004828311fd) (w 0x42aa4019801a 0x2e9c2cc80110d2a 0xc9431f8db90bf2 0x28bc4d18949062a)) (q (w 0x1bac00686050bd2 0xcfc00c800f1c4e 0xb4464800311ee 0x1e42fc823a8003) (w 0x242ab83f9007e 0x1bac6c98de70016 0x17a400680190c0a 0x4244368125001e))) (q (q (w 0x594035800d0002 0x10c0168001002e 0x1894004c0410003 0x4c13380408017) (w 0x2e47e80010016 0xd2006c00911f9 0xc9473a400f8f96 0x2e6c609800f0ac6)) (q (w 0x17942be83150cbe 0x1e141b0400f8356 0x4e400a800f00b6 0xd2c08481a90cbe) (w 0x75402f400f8bca 0x1c47d8a6b18f2 0x4007890111ea 0xa44648b0b0006)))) (q (q (q (w 0x2c2f2801f0026 0x23f4000800d002e 0x44804003805a 0x36342408044800f) (w 0xadc039843f1ae2 0x322409c80150cb6 0x21aa005c1090352 0x13c002804700ba)) (q (w 0x13c02988ff0002 0xc00588f5113e 0x24003804f08a2 0x12041cd40018052) (w 0x1fd416a86971556 0x30415b87711b7e 0x399409c843d002a 0xc0848001033a))) (q (w 0x23f446480290012 0x7446e803b005a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h30 h36 h44 h58 h59 h64 h79 h92 h100 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have u94 := (R u30 Z1500 30)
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
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2716604 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u84 Z969 84),(R u101 Z1998 101),(R Z2694 u100 100)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3924,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R Z1205 u20 20),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2906⟩,⟨⟨Z515,(R (R Z4113 u36 36) u100 100),Z515,Z515⟩,(R u30 (R u21 Z1456 21) 30),Z2362,(R u121 Z3144 121)⟩,⟨(R u79 Z756 79),(R (R Z1734 u33 33) u36 36),(R u121 Z2516 121),Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3745,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 (R u84 Z1035 84) 92),Z2045,Z2793⟩,⟨⟨Z403,Z3950,Z403,Z403⟩,Z1228,Z2261,(R u121 Z2933 121)⟩,⟨⟨(R u79 Z551 79),Z4134,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u30 Z1513 30),Z2382,Z3227⟩,⟨Z792,Z1810,(R (R Z2567 u58 58) u178 178),Z3441⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3811,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1108 85),(R Z2086 u33 33),Z2823⟩,⟨⟨Z460,Z4046,Z460,Z460⟩,(R u30 Z1293 30),(R u101 Z2304 101),(R u121 Z2976 121)⟩,⟨⟨Z618,Z4166,Z618,Z618⟩,Z1562,(R u79 Z2415 79),Z3292⟩,⟨(R u79 Z810 79),(R u37 Z1908 37),Z2613,Z3505⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3895,(R u84 Z173 84),(R u84 Z173 84)⟩,(R u85 Z1157 85),Z2152,(R Z2856 u117 117)⟩,⟨⟨Z486,Z4069,Z486,Z486⟩,Z1393,Z2343,Z3052⟩,⟨(R u30 Z683 30),(R u79 Z1596 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3308⟩,⟨(R u84 Z921 84),(R u37 Z1959 37),Z2647,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,Z980,Z2011,Z2766⟩,⟨⟨(R u79 Z334 79),Z3930,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1216,Z2214,Z2910⟩,⟨⟨Z522,Z4117,Z522,Z522⟩,(R u85 Z1487 85),Z2368,(R u30 Z3168 30)⟩,⟨(R u79 Z766 79),Z1758,Z2545,Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2052,Z2797⟩,⟨⟨(R u1 Z414 1),Z3954,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1245 57),(R Z2271 u100 100),(R u121 Z2937 121)⟩,⟨⟨(R u79 Z557 79),Z4141,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u30 Z1517 30),Z2388,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z796,(R (R Z1814 u97 97) u100 100),Z2589,Z3470⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,(R u121 Z2102 121),(R Z2832 u53 53)⟩,⟨⟨Z469,(R (R Z4053 u36 36) u100 100),Z469,Z469⟩,(R Z1339 u94 94),(R u101 Z2322 101),(R u121 Z2980 121)⟩,⟨(R u79 Z645 79),Z1575,Z2420,Z3296⟩,⟨Z814,(R u37 Z1913 37),(R (R Z2619 u59 59) u179 179),Z3521⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3903,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u85 Z1168 85),Z2165,Z2869⟩,⟨⟨Z495,Z4075,Z495,Z495⟩,(R u92 (R u84 Z1429 84) 92),Z2347,Z3105⟩,⟨Z701,Z1601,Z2467,Z3315⟩,⟨(R u84 Z925 84),(R u37 Z1970 37),Z2658,Z3612⟩⟩⟩,⟨⟨⟨⟨Z35,Z3694,Z35,Z35⟩,(R u92 (R u84 Z1017 84) 92),Z2025,Z2770⟩,⟨⟨(R u79 Z344 79),Z3936,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u84 Z1220 84),Z2220,(R u57 Z2925 57)⟩,⟨⟨(R Z534 u15 15),Z4123,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u30 Z1501 30),Z2372,Z3205⟩,⟨(R u79 Z773 79),Z1782,Z2553,Z3415⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R Z2062 u100 100),(R Z2803 u117 117)⟩,⟨⟨(R Z429 u137 137),Z4034,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u121 Z1265 121),Z2276,(R u121 Z2941 121)⟩,⟨⟨Z567,Z4147,Z567,Z567⟩,(R u30 Z1521 30),(R Z2404 u15 15),Z3252⟩,⟨(R Z800 u15 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2593,Z3488⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),Z2117,Z2840⟩,⟨⟨Z473,Z4057,Z473,Z473⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2332,(R u121 Z3027 121)⟩,⟨Z651,Z1583,(R u79 Z2426 79),Z3300⟩,⟨Z822,(R u101 Z1933 101),Z2636,Z3545⟩⟩,⟨⟨⟨Z285,Z3909,Z285,Z285⟩,Z1182,Z2169,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z500,(R (R Z4103 u36 36) u100 100),Z500,Z500⟩,(R u92 (R u84 Z1435 84) 92),Z2352,(R u57 Z3117 57)⟩,⟨(R Z720 u94 94),(R u30 Z1620 30),Z2483,Z3319⟩,⟨Z936,(R u37 Z1974 37),(R u84 Z2677 84),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3703,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 (R u84 Z1026 84) 92),(R Z2032 u36 36),(R Z2778 u53 53)⟩,⟨⟨(R Z376 u136 136),Z3944,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1224,Z2252,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u79 Z544 79),Z4129,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u30 Z1507 30),Z2376,(R Z3209 u94 94)⟩,⟨Z777,(R (R Z1787 u33 33) u36 36),(R (R Z2562 u58 58) u178 178),Z3425⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u30 (R u21 Z1084 21) 30),(R u57 Z2070 57),Z2812⟩,⟨⟨(R u65 Z449 65),Z4040,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1277 121),(R u37 Z2287 37),(R u121 Z2945 121)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4153,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1554,Z2411,Z3261⟩,⟨(R u79 Z806 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2604,Z3498⟩⟩,⟨⟨⟨Z152,Z3868,Z152,Z152⟩,(R u21 Z1143 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2850⟩,⟨⟨Z478,Z4063,Z478,Z478⟩,(R u92 Z1368 92),Z2339,(R u121 Z3038 121)⟩,⟨(R Z669 u69 69),(R u79 Z1589 79),Z2437,Z3304⟩,⟨Z903,(R u101 Z1938 101),Z2643,Z3560⟩⟩,⟨⟨⟨Z291,Z3916,Z291,Z291⟩,Z1197,Z2185,Z2888⟩,⟨⟨Z504,(R (R Z4107 u36 36) u100 100),Z504,Z504⟩,(R u92 Z1443 92),Z2356,(R u121 Z3132 121)⟩,⟨(R u79 Z751 79),Z1729,Z2487,Z3325⟩,⟨(R (R Z957 u17 17) u20 20),(R u101 Z1988 101),Z2684,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z970 84),(R u101 Z1999 101),Z2753⟩,⟨⟨(R u79 Z331 79),Z3925,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u84 Z1213 84),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2907⟩,⟨⟨Z516,Z4114,Z516,Z516⟩,(R u21 Z1458 21),Z2365,(R u121 Z3150 121)⟩,⟨(R u79 Z761 79),(R (R Z1735 u33 33) u36 36),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3746,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1038 84),Z2046,Z2794⟩,⟨⟨Z404,Z3951,Z404,Z404⟩,Z1235,Z2262,(R u121 Z2934 121)⟩,⟨⟨Z554,Z4137,Z554,Z554⟩,(R u30 Z1514 30),Z2383,Z3231⟩,⟨Z793,Z1811,Z2579,Z3445⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3814,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1109 85),(R u121 Z2093 121),Z2824⟩,⟨⟨Z462,Z4048,Z462,Z462⟩,(R u30 Z1294 30),(R u101 Z2311 101),(R u121 Z2977 121)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4167,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1566,Z2416,Z3293⟩,⟨(R u79 Z811 79),(R u37 Z1910 37),(R (R Z2615 u59 59) u179 179),Z3506⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3896,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u85 Z1159 85),Z2154,Z2859⟩,⟨⟨Z489,Z4070,Z489,Z489⟩,(R u92 (R u84 Z1422 84) 92),Z2344,(R u92 Z3093 92)⟩,⟨(R u30 Z687 30),Z1597,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3310⟩,⟨(R u84 Z922 84),(R u37 Z1960 37),Z2648,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,Z981,Z2019,Z2767⟩,⟨⟨(R u79 Z335 79),Z3931,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1217,Z2217,Z2911⟩,⟨⟨Z528,Z4120,Z528,Z528⟩,(R u85 Z1490 85),Z2369,(R u30 Z3178 30)⟩,⟨(R u79 Z767 79),(R (R Z1760 u97 97) u100 100),Z2547,Z3388⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3753,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),Z2053,Z2798⟩,⟨⟨(R u1 Z417 1),Z3957,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1248 57),(R Z2273 u100 100),(R u121 Z2938 121)⟩,⟨⟨Z558,Z4144,Z558,Z558⟩,(R u30 Z1518 30),Z2390,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z797,(R u37 Z1873 37),Z2590,Z3471⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1130 21),(R u121 Z2106 121),Z2837⟩,⟨⟨Z470,Z4054,Z470,Z470⟩,Z1341,Z2325,(R u121 Z2981 121)⟩,⟨(R u79 Z647 79),(R Z1577 u15 15),(R u79 Z2421 79),Z3297⟩,⟨Z816,(R u37 Z1914 37),Z2623,Z3522⟩⟩,⟨⟨⟨Z247,(R (R Z3906 u36 36) u100 100),Z247,Z247⟩,(R u85 Z1170 85),Z2166,Z2875⟩,⟨⟨Z496,Z4076,Z496,Z496⟩,(R u92 (R u84 Z1431 84) 92),Z2348,(R u57 Z3106 57)⟩,⟨Z702,Z1606,Z2468,Z3316⟩,⟨Z926,(R u37 Z1971 37),(R (R Z2670 u20 20) u36 36),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3696,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u92 (R u84 Z1020 84) 92),Z2026,(R Z2775 u53 53)⟩,⟨⟨(R u79 Z346 79),Z3937,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u84 Z1221 84),Z2221,(R u57 Z2926 57)⟩,⟨⟨(R Z538 u15 15),Z4124,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u30 Z1503 30),Z2373,(R Z3206 u94 94)⟩,⟨(R u79 Z774 79),Z1783,Z2554,Z3417⟩⟩,⟨⟨⟨Z88,Z3757,Z88,Z88⟩,(R u30 (R u21 Z1078 21) 30),(R Z2063 u100 100),(R Z2804 u117 117)⟩,⟨⟨(R u65 Z434 65),Z4035,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1268 121),(R u37 Z2278 37),(R u121 Z2942 121)⟩,⟨⟨Z576,Z4150,Z576,Z576⟩,(R u30 Z1524 30),(R Z2406 u15 15),Z3258⟩,⟨(R Z801 u15 15),(R u101 Z1889 101),Z2594,Z3489⟩⟩,⟨⟨⟨Z139,Z3825,Z139,Z139⟩,(R u21 Z1140 21),Z2122,Z2841⟩,⟨⟨Z474,Z4058,Z474,Z474⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2333,(R u121 Z3028 121)⟩,⟨(R u79 Z656 79),Z1586,(R u79 Z2427 79),Z3301⟩,⟨Z823,(R u101 Z1934 101),Z2639,Z3546⟩⟩,⟨⟨⟨Z287,Z3910,Z287,Z287⟩,Z1190,Z2170,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z501,(R (R Z4104 u36 36) u100 100),Z501,Z501⟩,(R u92 (R u84 Z1437 84) 92),Z2353,(R u57 Z3118 57)⟩,⟨(R Z721 u94 94),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2484,Z3321⟩,⟨Z953,(R u101 Z1985 101),Z2678,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3704,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u92 (R u84 Z1029 84) 92),(R Z2033 u36 36),Z2790⟩,⟨⟨Z400,Z3945,Z400,Z400⟩,(R u84 Z1225 84),Z2253,(R u121 Z2930 121)⟩,⟨⟨(R u79 Z545 79),Z4131,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u30 Z1510 30),Z2377,(R Z3210 u94 94)⟩,⟨Z788,(R (R Z1788 u33 33) u36 36),(R (R Z2563 u58 58) u178 178),Z3427⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u30 (R u21 Z1085 21) 30),(R u57 Z2074 57),Z2813⟩,⟨⟨(R u65 Z450 65),Z4041,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1280 121),(R u37 Z2290 37),(R u121 Z2973 121)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4162,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1557,(R u79 Z2412 79),Z3262⟩,⟨(R u79 Z807 79),Z1905,Z2606,Z3500⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3870,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u21 Z1144 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2851⟩,⟨⟨Z479,Z4064,Z479,Z479⟩,(R u92 Z1372 92),Z2340,(R u121 Z3039 121)⟩,⟨Z671,(R u79 Z1591 79),Z2439,Z3305⟩,⟨(R (R Z904 u17 17) u20 20),(R u101 Z1939 101),Z2644,Z3598⟩⟩,⟨⟨⟨Z293,Z3917,Z293,Z293⟩,Z1202,Z2188,Z2889⟩,⟨⟨Z505,(R (R Z4110 u36 36) u100 100),Z505,Z505⟩,(R u30 (R u21 Z1449 21) 30),Z2358,(R u121 Z3137 121)⟩,⟨(R u79 Z752 79),Z1730,Z2488,Z3326⟩,⟨(R (R Z959 u17 17) u20 20),(R u101 Z1995 101),(R u84 Z2686 84),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u84 Z971 84),(R u101 Z2000 101),Z2764⟩,⟨⟨Z332,(R (R Z3928 u36 36) u100 100),Z332,Z332⟩,(R u84 Z1214 84),Z2201,Z2908⟩,⟨⟨Z520,Z4115,Z520,Z520⟩,(R u21 Z1461 21),Z2366,(R Z3155 u117 117)⟩,⟨(R u79 Z762 79),Z1755,Z2541,Z3353⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3747,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1044 21),Z2047,Z2795⟩,⟨⟨Z405,Z3952,Z405,Z405⟩,(R u57 Z1239 57),Z2268,(R u121 Z2935 121)⟩,⟨⟨(R u79 Z555 79),Z4139,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u30 Z1515 30),Z2385,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z794,(R (R Z1812 u97 97) u100 100),Z2586,Z3447⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),(R u121 Z2096 121),(R Z2829 u53 53)⟩,⟨⟨Z463,Z4049,Z463,Z463⟩,(R u30 Z1305 30),(R u101 Z2313 101),(R u121 Z2978 121)⟩,⟨(R (R Z642 u5 5) u15 15),Z1571,(R u79 Z2417 79),Z3294⟩,⟨(R u79 Z812 79),(R u37 Z1911 37),(R (R Z2616 u59 59) u179 179),Z3517⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3901,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u85 Z1166 85),Z2158,Z2862⟩,⟨⟨Z491,Z4071,Z491,Z491⟩,(R u92 (R u84 Z1425 84) 92),Z2345,(R u92 Z3097 92)⟩,⟨(R u30 Z690 30),(R u79 Z1598 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3311⟩,⟨(R u84 Z923 84),(R u37 Z1961 37),Z2649,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,Z2020,Z2768⟩,⟨⟨Z336,Z3932,Z336,Z336⟩,Z1218,Z2218,(R u57 Z2923 57)⟩,⟨⟨Z532,Z4121,Z532,Z532⟩,(R u85 Z1493 85),Z2370,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z771 79),(R (R Z1761 u97 97) u100 100),Z2548,Z3390⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),(R Z2058 u100 100),Z2799⟩,⟨⟨(R u1 Z420 1),Z3959,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1251 57),(R Z2274 u100 100),(R u121 Z2939 121)⟩,⟨⟨Z565,Z4145,Z565,Z565⟩,(R u30 Z1519 30),Z2394,Z3245⟩,⟨(R Z798 u15 15),(R u37 Z1875 37),Z2591,Z3473⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3822,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1131 21),(R u121 Z2109 121),Z2838⟩,⟨⟨Z471,Z4055,Z471,Z471⟩,Z1352,Z2329,(R u121 Z2982 121)⟩,⟨(R u79 Z648 79),(R Z1579 u15 15),(R u79 Z2424 79),Z3298⟩,⟨Z818,(R Z1931 u166 166),Z2626,Z3524⟩⟩,⟨⟨⟨Z262,Z3907,Z262,Z262⟩,(R u85 Z1171 85),Z2167,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z497,Z4077,Z497,Z497⟩,(R u92 Z1432 92),Z2349,(R u57 Z3111 57)⟩,⟨(R Z718 u94 94),(R u30 Z1608 30),Z2478,Z3317⟩,⟨Z927,(R u37 Z1972 37),Z2674,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3697,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 (R u84 Z1023 84) 92),Z2027,(R Z2776 u53 53)⟩,⟨⟨Z372,Z3938,Z372,Z372⟩,Z1222,Z2222,(R u57 Z2927 57)⟩,⟨⟨Z542,Z4125,Z542,Z542⟩,(R u30 Z1504 30),Z2374,(R Z3207 u94 94)⟩,⟨(R u79 Z775 79),Z1785,Z2557,Z3420⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1080 21),Z2064,Z2806⟩,⟨⟨(R u65 Z437 65),(R (R Z4038 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1271 121),(R u37 Z2281 37),(R u121 Z2943 121)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4151,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R u30 Z1525 30),(R Z2408 u15 15),Z3259⟩,⟨(R u79 Z804 79),(R u101 Z1891 101),Z2600,Z3491⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,(R u21 Z1141 21),Z2135,Z2842⟩,⟨⟨Z475,Z4061,Z475,Z475⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2335,(R u121 Z3036 121)⟩,⟨(R u79 Z657 79),(R u79 Z1587 79),(R u79 Z2428 79),Z3302⟩,⟨Z883,(R u101 Z1936 101),Z2641,Z3547⟩⟩,⟨⟨⟨Z288,Z3911,Z288,Z288⟩,Z1191,Z2181,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z502,(R (R Z4105 u36 36) u100 100),Z502,Z502⟩,(R u92 (R u84 Z1438 84) 92),Z2354,(R u57 Z3124 57)⟩,⟨(R Z722 u94 94),(R Z1656 u94 94),Z2485,Z3322⟩,⟨Z954,(R u101 Z1986 101),(R u84 Z2680 84),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3706,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u92 (R u84 Z1030 84) 92),(R Z2034 u36 36),Z2791⟩,⟨⟨Z401,Z3946,Z401,Z401⟩,(R u84 Z1226 84),Z2255,(R u121 Z2931 121)⟩,⟨⟨Z547,Z4132,Z547,Z547⟩,(R u30 Z1511 30),Z2378,Z3211⟩,⟨Z789,Z1808,(R (R Z2565 u58 58) u178 178),Z3428⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3795,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1105 85),(R u57 Z2076 57),Z2814⟩,⟨⟨Z455,Z4042,Z455,Z455⟩,(R Z1282 u81 81),(R u37 Z2291 37),(R u121 Z2974 121)⟩,⟨⟨(R u92 Z607 92),Z4163,(R u92 Z607 92),(R u92 Z607 92)⟩,Z1558,Z2413,Z3263⟩,⟨(R u79 Z808 79),(R u37 Z1906 37),Z2607,Z3501⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3871,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,(R Z1154 u151 151),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2852⟩,⟨⟨Z480,(R (R Z4067 u36 36) u100 100),Z480,Z480⟩,(R u92 Z1373 92),Z2341,(R u121 Z3040 121)⟩,⟨(R u30 Z674 30),Z1592,Z2444,Z3306⟩,⟨(R (R Z906 u17 17) u20 20),(R u101 Z1941 101),Z2645,Z3602⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3918,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1203 u20 20),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2897⟩,⟨⟨Z506,(R (R Z4111 u36 36) u100 100),Z506,Z506⟩,(R u30 (R u21 Z1452 21) 30),Z2359,(R u121 Z3138 121)⟩,⟨(R u79 Z753 79),Z1731,(R u57 Z2490 57),Z3327⟩,⟨(R (R Z960 u17 17) u20 20),(R u101 Z1996 101),(R u84 Z2688 84),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3670,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u84 Z972 84),Z2009,Z2765⟩,⟨⟨Z333,Z3929,Z333,Z333⟩,(R u84 Z1215 84),Z2211,Z2909⟩,⟨⟨Z521,Z4116,Z521,Z521⟩,(R u21 Z1462 21),Z2367,Z3158⟩,⟨(R u79 Z764 79),Z1756,Z2544,Z3357⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3749,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1050 21),Z2051,Z2796⟩,⟨⟨(R u1 Z408 1),Z3953,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1242 57),(R Z2270 u100 100),(R u121 Z2936 121)⟩,⟨⟨(R u79 Z556 79),Z4140,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u30 Z1516 30),Z2387,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z795,(R (R Z1813 u97 97) u100 100),Z2588,Z3449⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3817,(R Z113 u131 131),(R Z113 u131 131)⟩,(R Z1128 u94 94),(R u121 Z2100 121),(R Z2830 u53 53)⟩,⟨⟨Z465,Z4050,Z465,Z465⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2320 101),(R u121 Z2979 121)⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1574 u15 15),(R u79 Z2418 79),Z3295⟩,⟨(R u79 Z813 79),(R u37 Z1912 37),(R (R Z2618 u59 59) u179 179),Z3519⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3902,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u85 Z1167 85),Z2164,Z2863⟩,⟨⟨Z492,Z4072,Z492,Z492⟩,(R u92 (R u84 Z1428 84) 92),Z2346,Z3099⟩,⟨(R Z693 u142 142),(R u79 Z1599 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3314⟩,⟨(R u84 Z924 84),(R u37 Z1969 37),Z2652,Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3692,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z988 u81 81),Z2021,Z2769⟩,⟨⟨(R u79 Z343 79),Z3933,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u84 Z1219 84),Z2219,(R u57 Z2924 57)⟩,⟨⟨(R Z533 u15 15),Z4122,(R Z533 u15 15),(R Z533 u15 15)⟩,(R Z1496 u94 94),Z2371,Z3186⟩,⟨(R u79 Z772 79),Z1765,Z2551,Z3412⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3755,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2060 u100 100),(R Z2802 u117 117)⟩,⟨⟨(R u1 Z421 1),Z3960,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1256 u17 17),(R Z2275 u100 100),(R u121 Z2940 121)⟩,⟨⟨Z566,Z4146,Z566,Z566⟩,(R u30 Z1520 30),Z2399,Z3246⟩,⟨(R Z799 u15 15),(R u37 Z1879 37),Z2592,Z3475⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1132 21),(R Z2112 u97 97),Z2839⟩,⟨⟨Z472,Z4056,Z472,Z472⟩,Z1358,Z2330,(R u121 Z3026 121)⟩,⟨Z650,(R u79 Z1582 79),Z2425,Z3299⟩,⟨Z819,(R u101 Z1932 101),Z2630,Z3525⟩⟩,⟨⟨⟨Z284,Z3908,Z284,Z284⟩,Z1180,Z2168,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z498,Z4078,Z498,Z498⟩,(R u92 (R u84 Z1434 84) 92),Z2351,(R u57 Z3112 57)⟩,⟨Z719,(R u30 Z1609 30),Z2482,Z3318⟩,⟨(R Z934 u81 81),(R u37 Z1973 37),Z2675,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3701,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 (R u84 Z1024 84) 92),Z2031,(R Z2777 u53 53)⟩,⟨⟨(R Z375 u136 136),Z3939,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1223,Z2250,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z543 79),Z4126,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u30 Z1506 30),Z2375,(R Z3208 u94 94)⟩,⟨(R u79 Z776 79),(R (R Z1786 u33 33) u36 36),Z2560,Z3424⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3769,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u30 (R u21 Z1081 21) 30),(R u57 Z2067 57),Z2811⟩,⟨⟨(R u65 Z446 65),Z4039,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1274 121),(R u37 Z2284 37),(R u121 Z2944 121)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4152,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,Z1553,Z2409,Z3260⟩,⟨(R u79 Z805 79),(R u101 Z1895 101),Z2601,Z3495⟩⟩,⟨⟨⟨Z146,Z3866,Z146,Z146⟩,(R u21 Z1142 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2849⟩,⟨⟨Z476,Z4062,Z476,Z476⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2336,(R u121 Z3037 121)⟩,⟨(R u79 Z660 79),Z1588,Z2435,Z3303⟩,⟨Z900,(R u101 Z1937 101),Z2642,Z3550⟩⟩,⟨⟨⟨Z290,Z3914,Z290,Z290⟩,Z1192,Z2183,Z2887⟩,⟨⟨Z503,(R (R Z4106 u36 36) u100 100),Z503,Z503⟩,(R u92 (R u84 Z1440 84) 92),Z2355,(R Z3129 u53 53)⟩,⟨(R Z723 u94 94),Z1712,Z2486,Z3323⟩,⟨Z956,(R u101 Z1987 101),(R u84 Z2682 84),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3742,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u92 (R u84 Z1033 84) 92),(R Z2036 u36 36),Z2792⟩,⟨⟨Z402,(R (R Z3949 u36 36) u100 100),Z402,Z402⟩,(R u84 Z1227 84),Z2256,(R u121 Z2932 121)⟩,⟨⟨(R u79 Z550 79),Z4133,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u30 Z1512 30),Z2381,Z3226⟩,⟨Z790,Z1809,(R (R Z2566 u58 58) u178 178),Z3430⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1106 85),(R u57 Z2080 57),Z2815⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,Z1288,(R Z2299 u173 173),(R u121 Z2975 121)⟩,⟨⟨Z613,Z4164,Z613,Z613⟩,Z1560,Z2414,Z3291⟩,⟨(R u79 Z809 79),(R u37 Z1907 37),Z2610,Z3503⟩⟩,⟨⟨⟨Z172,Z3872,Z172,Z172⟩,(R u85 Z1156 85),Z2147,(R Z2855 u117 117)⟩,⟨⟨Z484,Z4068,Z484,Z484⟩,(R u92 Z1376 92),Z2342,(R u121 Z3041 121)⟩,⟨(R u30 Z681 30),(R u79 Z1595 79),Z2450,Z3307⟩,⟨(R u84 Z920 84),Z1958,Z2646,Z3603⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3923,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1204 u20 20),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2901⟩,⟨⟨Z512,(R (R Z4112 u36 36) u100 100),Z512,Z512⟩,(R u30 (R u21 Z1455 21) 30),Z2361,(R u121 Z3143 121)⟩,⟨(R u79 Z754 79),Z1732,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3328⟩,⟨(R u84 Z968 84),(R u101 Z1997 101),(R u84 Z2691 84),Z3663⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
