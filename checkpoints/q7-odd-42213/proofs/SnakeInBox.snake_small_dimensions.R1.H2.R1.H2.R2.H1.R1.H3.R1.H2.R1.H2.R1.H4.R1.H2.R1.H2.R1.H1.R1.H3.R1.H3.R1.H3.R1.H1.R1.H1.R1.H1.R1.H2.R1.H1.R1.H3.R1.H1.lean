import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2722820 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375461) (lf 57349) (lf 57349)) (node (lf 97318121824393) (lf 136354743648356) (lf 97318121824393) (lf 97318121824393)) (lf 1679555) (lf 13208364209916567371846)) (node (node (lf 918828891648401540) (lf 286744) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959873587) (lf 5839167571) (lf 140753461969072)) (node (node (lf 30238650327047) (lf 13422362659) (lf 30238650327047) (lf 30238650327047)) (lf 106115557187741) (lf 8255168603) (lf 1720444884831944766)) (node (node (lf 8191210140077751713934) (lf 13087801408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 55530505183301) (lf 123710025162911) (lf 3195179))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (lf 3288703013) (lf 14832771277) (lf 1621361843598311496)) (node (node (lf 7674638247921714299016) (lf 16643981336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 99517749035156) (lf 12544200348022960848916) (lf 1859795)) (node (node (lf 10330320810210796666888) (lf 16912449571) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1564735) (lf 53332555767885) (lf 17249067233)) (node (node (lf 88521357631633) (lf 14362001475) (lf 88521357631633) (lf 88521357631633)) (lf 8412670172895966150788) (lf 1843297) (lf 3244351))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (lf 7449468967) (lf 14027448519) (lf 15906676909)) (node (node (lf 1220629) (lf 126454307012636) (lf 1220629) (lf 1220629)) (lf 4362526745) (lf 1540282755446259734) (lf 16712122584)) (node (node (lf 981886983952621714) (lf 16644374648) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200551866527) (lf 123709890928845) (lf 3219847)) (node (node (lf 1368227) (lf 117661166649416) (lf 1368227) (lf 1368227)) (lf 127008023109831) (lf 8302034753247350751392) (lf 3260747))) (node (node (node (lf 110512261111943) (lf 10939924496) (lf 110512261111943) (lf 110512261111943)) (lf 106114751783057) (lf 53331750363153) (lf 16040714415)) (node (node (lf 99516339626117) (lf 126454441230366) (lf 99516339626117) (lf 99516339626117)) (lf 12819325083) (lf 119311441764553) (lf 68727732019293)) (node (node (lf 8117414157133615939732) (lf 139650057355316) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1153027620231151792) (lf 53332690001999) (lf 3375385)) (node (node (lf 6641602578041397330052) (lf 123159664394326) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 110514274869385) (lf 13134568224772871192612) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 1335429) (lf 1335429)) (node (lf 92919873962120) (lf 136354877866086) (lf 92919873962120) (lf 92919873962120)) (lf 1925327) (lf 127008828350631)) (node (node (lf 43432789811215) (lf 442392) (lf 43432789811215) (lf 43432789811215)) (lf 12148170899) (lf 5839151123) (lf 1007667)) (node (node (lf 84023517438318590189256710) (lf 14362001443) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 139100906021021) (lf 14832853147) (lf 9445881521099734106302)) (node (node (lf 53328528793629) (lf 123158187999296) (lf 53328528793629) (lf 53328528793629)) (lf 55531042086981) (lf 122610245099679) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 13758931085) (lf 1007723)) (node (node (lf 1204243) (lf 10940022812) (lf 1204243) (lf 1204243)) (lf 3691405335) (lf 119311307415701) (lf 17114800375)) (node (node (lf 50029859676187) (lf 12080971828) (lf 50029859676187) (lf 50029859676187)) (lf 69823350956063) (lf 53332555702301) (lf 141304224751841)) (node (node (lf 123708011454623) (lf 15301640259) (lf 123708011454623) (lf 123708011454623)) (lf 56630687899719) (lf 1585320401457348640) (lf 3547567))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (lf 16040468655) (lf 16040714439) (lf 139104127590573)) (node (node (lf 46732801122323) (lf 139648446742556) (lf 46732801122323) (lf 46732801122323)) (lf 8120705077) (lf 122610110881943) (lf 8389615707)) (node (node (lf 51129237069845) (lf 105565196386356) (lf 51129237069845) (lf 51129237069845)) (lf 1144019871287591070) (lf 123709890863261) (lf 3293443)) (node (node (lf 55528894341157) (lf 13422649416) (lf 55528894341157) (lf 55528894341157)) (lf 8486430125394151096454) (lf 9445746396616225063072) (lf 3178833))) (node (node (node (lf 110512261177481) (lf 105562780467216) (lf 110512261177481) (lf 110512261177481)) (lf 97318390276241) (lf 15101206735) (lf 9372022478413690945710)) (node (node (lf 810733704834072708) (lf 138549069316126) (lf 810733704834072708) (lf 810733704834072708)) (lf 9224227824150620029082) (lf 136903762043081) (lf 14020088513050138345532)) (node (node (lf 34636831121435) (lf 13422362678) (lf 34636831121435) (lf 34636831121435)) (lf 1153027620096835744) (lf 53332689936415) (lf 3277083)) (node (node (lf 30239724199943) (lf 15772336214) (lf 30239724199943) (lf 30239724199943)) (lf 119311039013001) (lf 129757741858980) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 876603) (lf 16644923512) (lf 876603) (lf 876603)) (lf 5436448837) (lf 1071983720075411622)) (node (node (lf 96217938927759) (lf 13422362648) (lf 96217938927759) (lf 96217938927759)) (lf 33538661834773) (lf 14698602707) (lf 1666398938913718322)) (node (node (lf 117658348609682) (lf 15301640227) (lf 117658348609682) (lf 117658348609682)) (lf 106115557073053) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (node (lf 18143888220177) (lf 15772155968) (lf 18143888220177) (lf 18143888220177)) (lf 125907840344261) (lf 140202699579551) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (lf 12684992677) (lf 1695823) (lf 2056427)) (node (node (lf 82814444134824463330082835) (lf 105563585773596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 34638307680295) (lf 972894631594852500) (lf 17114783959)) (node (node (lf 120407194837147) (lf 13423149128) (lf 120407194837147) (lf 120407194837147)) (lf 69823216672799) (lf 68725718556701) (lf 141304224555201)) (node (node (lf 123708011454609) (lf 1925187) (lf 123708011454609) (lf 123708011454609)) (lf 98530627489893313900199942) (lf 123710025212065) (lf 3375433))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (lf 12819226767) (lf 8781650092566125265038) (lf 69826438291503)) (node (node (lf 46732801155093) (lf 10603642910) (lf 46732801155093) (lf 46732801155093)) (lf 1405189058061565976) (lf 135804653068439) (lf 17114833147)) (node (node (lf 88521223397525) (lf 116560312827956) (lf 88521223397525) (lf 88521223397525)) (lf 4362575905) (lf 139103053717661) (lf 3449251)) (node (node (lf 99517413531813) (lf 117661971955796) (lf 99517413531813) (lf 99517413531813)) (lf 44535120453641) (lf 8634112179769926238370) (lf 3424597))) (node (node (node (lf 15944059559941) (lf 117657408552976) (lf 15944059559941) (lf 15944059559941)) (lf 11879686289) (lf 14027432137) (lf 17248936113)) (node (node (lf 47830433718291) (lf 12080021539) (lf 47830433718291) (lf 47830433718291)) (lf 68723570860061) (lf 136904298930377) (lf 1153060609606910172)) (node (node (lf 88521357615247) (lf 15301640246) (lf 88521357615247) (lf 88521357615247)) (lf 680003) (lf 69825364418639) (lf 3490079)) (node (node (lf 10847144907794593103878) (lf 125359358771296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 972888033719779464) (lf 1892455) (lf 3408225)))) (node (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 1925293) (lf 139654620758136) (lf 1925293) (lf 1925293)) (lf 7315497029) (lf 66527500755045)) (node (node (lf 44531361898505) (lf 15301640216) (lf 44531361898505) (lf 44531361898505)) (lf 11363464594523139899412) (lf 1531274456545771588) (lf 2023603)) (node (node (lf 1677910037) (lf 1335403) (lf 1677910037) (lf 1677910037)) (lf 139100905971885) (lf 53332555816989) (lf 141304359002305)) (node (node (lf 53330676293661) (lf 13422362691) (lf 53330676293661) (lf 53330676293661)) (lf 125908377247941) (lf 9371954918371161194654) (lf 3522871))) (node (node (node (lf 4764917767) (lf 3506553) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 6375989319) (lf 13429720636300764741676)) (node (node (lf 10403111059) (lf 116558702215196) (lf 10403111059) (lf 10403111059)) (lf 11437260579116744491030) (lf 52232641372183) (lf 141303956299993)) (node (node (lf 120409073901723) (lf 15302197348) (lf 120409073901723) (lf 120409073901723)) (lf 140200686117051) (lf 123709890977949) (lf 17248821441)) (node (node (lf 319523) (lf 16913031292) (lf 319523) (lf 319523)) (lf 113812943986823) (lf 123709890896033) (lf 3490121))) (node (node (node (lf 40133852209157) (lf 3539327) (lf 40133852209157) (lf 40133852209157)) (lf 1369121227842879504) (lf 53331750412305) (lf 16040911055)) (node (node (lf 83417800140907063963435012) (lf 116558836432926) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819341499) (lf 9076770979996205891734) (lf 17114816699)) (node (node (lf 121508719730843) (lf 126455917625396) (lf 121508719730843) (lf 121508719730843)) (lf 106115557105825) (lf 1826911) (lf 3522835)) (node (node (lf 125905424130181) (lf 15772319828) (lf 125905424130181) (lf 125905424130181)) (lf 12101532526851584983048) (lf 59930430971973) (lf 3359063))) (node (node (node (lf 95117487743109) (lf 138548129792016) (lf 95117487743109) (lf 95117487743109)) (lf 12953460881) (lf 15101206729) (lf 140753462198480)) (node (node (lf 47830433718279) (lf 12885426211) (lf 47830433718279) (lf 47830433718279)) (lf 68723570810909) (lf 1117015867454570696) (lf 1153060608667254972)) (node (node (lf 8191075032088930599054) (lf 16643981366) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1728707) (lf 123710025195735) (lf 3227943)) (node (node (lf 783718705347707014) (lf 138553498501216) (lf 783718705347707014) (lf 783718705347707014)) (lf 745551) (lf 57731273252903) (lf 3539297))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 97318121808009) (lf 138553766936676) (lf 97318121808009) (lf 97318121808009)) (lf 1794253) (lf 13208364209916567371814)) (node (node (lf 918828892453707908) (lf 1335320) (lf 918828892453707908) (lf 918828892453707908)) (lf 3691405331) (lf 6107603027) (lf 140753327751344)) (node (node (lf 47832447049751) (lf 13423108168) (lf 47832447049751) (lf 47832447049751)) (lf 139101174472891) (lf 6376087579) (lf 1720444884026638398)) (node (node (lf 1318945) (lf 109964048269376) (lf 1318945) (lf 1318945)) (lf 55531042054213) (lf 140202833862863) (lf 3244331))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (lf 7315267629) (lf 15906513101) (lf 893035)) (node (node (lf 7674638256168252850316) (lf 16912449560) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 846776247694688404) (lf 1531274456545656852) (lf 1859763)) (node (node (lf 1269787) (lf 16912769148) (lf 1269787) (lf 1269787)) (lf 69823350956091) (lf 68725987057749) (lf 17249067201)) (node (node (lf 106113677910173) (lf 14362894422) (lf 106113677910173) (lf 106113677910173)) (lf 1630279) (lf 53332689952801) (lf 3309887))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (lf 7449600047) (lf 14966989007) (lf 16980484301)) (node (node (lf 15944596496403) (lf 10469859356) (lf 15944596496403) (lf 15944596496403)) (lf 8120705079) (lf 12617996332616565440534) (lf 17181909208)) (node (node (lf 1286173) (lf 16912810108) (lf 1286173) (lf 1286173)) (lf 140200551768223) (lf 139103322218709) (lf 3227907)) (node (node (lf 1466531) (lf 123158724870216) (lf 1466531) (lf 1466531)) (lf 118211393151111) (lf 9445746397716005191840) (lf 3293515))) (node (node (node (lf 92918464454789) (lf 11275468816) (lf 92918464454789) (lf 92918464454789)) (lf 12953460911) (lf 12396576851988690042896) (lf 140203773452495)) (node (node (lf 117108525670533) (lf 10604077086) (lf 117108525670533) (lf 117108525670533)) (lf 16845889723) (lf 136903762043093) (lf 1711436586065690716)) (node (node (lf 8117414155484147122316) (lf 12885426230) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1153027620231151776) (lf 69825498701911) (lf 3408153)) (node (node (lf 8412490009117514285188) (lf 125358687682646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 114912455614601) (lf 13134568226422339960868) (lf 3539287)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 96768366002312) (lf 138553901154406) (lf 96768366002312) (lf 96768366002312)) (lf 1794243) (lf 131407143297191)) (node (node (lf 87420906365063) (lf 12885426200) (lf 87420906365063) (lf 87420906365063)) (lf 12550824083) (lf 14430150867) (lf 811091)) (node (node (lf 118208171532435) (lf 14362632278) (lf 118208171532435) (lf 118208171532435)) (lf 106115557138605) (lf 14967070875) (lf 9445881521099733975230)) (node (node (lf 53328528793625) (lf 125357211287616) (lf 53328528793625) (lf 53328528793625)) (lf 55531042021381) (lf 140202699612319) (lf 3227955))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 15906611405) (lf 1941739)) (node (node (lf 1543675923) (lf 11275567132) (lf 1543675923) (lf 1543675923)) (lf 4228309031) (lf 121510330671253) (lf 16712130791)) (node (node (lf 10404369013426501148690) (lf 1376310) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823216705591) (lf 68725987057693) (lf 141304224751809)) (node (node (lf 106113677893777) (lf 15302418532) (lf 106113677893777) (lf 106113677893777)) (lf 47833655336967) (lf 12986944728738600452128) (lf 3178821))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (lf 12819226791) (lf 13893165199) (lf 9298226494919463764140)) (node (node (lf 15944596496389) (lf 10940039198) (lf 15944596496389) (lf 15944596496389)) (lf 8120606745) (lf 119311441649815) (lf 8389615675)) (node (node (lf 33537319477269) (lf 12080144436) (lf 33537319477269) (lf 33537319477269)) (lf 1144019321196232862) (lf 139103322218653) (lf 3326211)) (node (node (lf 55528357404677) (lf 136352864600136) (lf 55528357404677) (lf 55528357404677)) (lf 8486466154191170060422) (lf 6913040483) (lf 3211601))) (node (node (node (lf 756683911430455428) (lf 9664225296) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879686313) (lf 123709085573265) (lf 17248936173)) (node (node (lf 954848892909928580) (lf 139648580960286) (lf 954848892909928580) (lf 954848892909928580)) (lf 1548349) (lf 123709622493385) (lf 1711436585126035516)) (node (node (lf 86441664369572614550798358) (lf 14227767350) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1597507) (lf 69825498701855) (lf 3440925)) (node (node (lf 56628540203047) (lf 136353804124246) (lf 56628540203047) (lf 56628540203047)) (lf 972891882211819716) (lf 125909249589412) (lf 3211615)))) (node (node (node (node (lf 1335443) (lf 3506535) (lf 1335443) (lf 1335443)) (node (lf 10994736881380318609442) (lf 16912449643) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 6241787981) (lf 1108012517094375590)) (node (node (lf 113810124972175) (lf 14227767320) (lf 113810124972175) (lf 113810124972175)) (lf 29140480991253) (lf 14430134419) (lf 2056439)) (node (node (lf 117657878806662) (lf 15302156388) (lf 117657878806662) (lf 117657878806662)) (lf 139101174472877) (lf 1810525) (lf 141304359002361)) (node (node (lf 35736342732825) (lf 136352327729216) (lf 35736342732825) (lf 35736342732825)) (lf 125908377215173) (lf 140202699514015) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 5436465223) (lf 1941613)) (node (node (lf 10134659219) (lf 10469531676) (lf 10134659219) (lf 10134659219)) (lf 34638307680279) (lf 990909030104334484) (lf 16577781975)) (node (node (lf 120407060603027) (lf 14228455508) (lf 120407060603027) (lf 120407060603027)) (lf 69823216607263) (lf 68725718491165) (lf 17249018081)) (node (node (lf 864779649745649808) (lf 16643981379) (lf 864779649745649808) (lf 864779649745649808)) (lf 98531217785703672605851654) (lf 123710025179297) (lf 3408201))) (node (node (node (lf 13745036271623) (lf 3441023) (lf 13745036271623) (lf 13745036271623)) (lf 16040583343) (lf 1712209) (lf 13503516619794991923246)) (node (node (lf 46731190509573) (lf 105563719991326) (lf 46731190509573) (lf 46731190509573)) (lf 4228358203) (lf 9076798002144061571270) (lf 16980599003)) (node (node (lf 103914654638235) (lf 117659824472116) (lf 103914654638235) (lf 103914654638235)) (lf 11806208975238779502624) (lf 139103053652125) (lf 3547567)) (node (node (lf 125905692598437) (lf 123159530176596) (lf 125905692598437) (lf 125905692598437)) (lf 44535120437257) (lf 1876069) (lf 3473749))) (node (node (node (lf 24740957921293) (lf 123154966773776) (lf 24740957921293) (lf 24740957921293)) (lf 106114751733905) (lf 15101206733) (lf 17248919761)) (node (node (lf 30238650343447) (lf 12080930868) (lf 30238650343447) (lf 30238650343447)) (lf 68723839311917) (lf 1008925627905638600) (lf 1153060609606910140)) (node (node (lf 105014166282395) (lf 15435874358) (lf 105014166282395) (lf 105014166282395)) (lf 811075) (lf 52232641437727) (lf 3522847)) (node (node (lf 96218610196615) (lf 126458870415456) (lf 96218610196615) (lf 96218610196615)) (lf 972891882211819656) (lf 57731273482279) (lf 3440993)))) (node (node (node (node (lf 1409359877) (lf 3211631) (lf 1409359877) (lf 1409359877)) (node (lf 1532079) (lf 139654889193596) (lf 1532079) (lf 1532079)) (lf 7315628109) (lf 57731273498697)) (node (node (lf 44531361882121) (lf 15435874328) (lf 44531361882121) (lf 44531361882121)) (lf 103915996881045) (lf 12544200348022960848916) (lf 2056419)) (node (node (lf 1677910025) (lf 1925283) (lf 1677910025) (lf 1677910025)) (lf 139100905971869) (lf 68725718605909) (lf 17249067257)) (node (node (lf 53328528744465) (lf 13423370312) (lf 53328528744465) (lf 53328528744465)) (lf 125908377182341) (lf 9371954918371161129118) (lf 3211577))) (node (node (node (lf 79187223900077411688054791) (lf 3539321) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1433647) (lf 7449731143) (lf 13429788191944845393964)) (node (node (lf 12013756563) (lf 117658213859356) (lf 12013756563) (lf 12013756563)) (lf 4362526773) (lf 1540282755446358086) (lf 140754200477912)) (node (node (lf 837756402579759250) (lf 15436415078) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691307167) (lf 139103053766869) (lf 3162371)) (node (node (lf 417827) (lf 17046683715) (lf 417827) (lf 417827)) (lf 127008023060679) (lf 123709622460577) (lf 3162443))) (node (node (node (lf 40133852274697) (lf 9663873040) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783081) (lf 53331750395977) (lf 16040911023)) (node (node (lf 99516339626131) (lf 117658348077086) (lf 99516339626131) (lf 99516339626131)) (lf 12685107379) (lf 9076798002144061472918) (lf 16846119099)) (node (node (lf 103914654638229) (lf 12080472116) (lf 103914654638229) (lf 103914654638229)) (lf 141300197728433) (lf 53332690034775) (lf 3178773)) (node (node (lf 99517413499013) (lf 136353669906516) (lf 99517413499013) (lf 99517413499013)) (lf 12101532530700077023240) (lf 13134568226422340206660) (lf 3408215))) (node (node (node (lf 95118293082253) (lf 139647641436176) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 14027399313) (lf 140753462198448)) (node (node (lf 47832447000599) (lf 12886237248) (lf 47832447000599) (lf 47832447000599)) (lf 68723570745373) (lf 1117015867454554312) (lf 2089087)) (node (node (lf 8191210140627843104918) (lf 16912449590) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1859779) (lf 140202833862875) (lf 3309863)) (node (node (lf 1035923583015338118) (lf 139653010145376) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 745539) (lf 61029808365639) (lf 3228003))))) (node (node (node (node (node (lf 1106053) (lf 3424613) (lf 1106053) (lf 1106053)) (node (lf 792726454291169416) (lf 139653278580836) (lf 792726454291169416) (lf 792726454291169416)) (lf 1695939) (lf 13208337187768711561254)) (node (node (lf 17043571204103) (lf 1376280) (lf 17043571204103) (lf 17043571204103)) (lf 92484965266054652776169490) (lf 5704933395) (lf 1007715)) (node (node (lf 47832446984199) (lf 14227767331) (lf 47832446984199) (lf 47832446984199)) (lf 103916399665309) (lf 104576584825608357357961242) (lf 14093884496544365527102)) (node (node (lf 18144022470681) (lf 116561118134336) (lf 18144022470681) (lf 18144022470681)) (lf 46734143692805) (lf 140202833862815) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (lf 4094009381) (lf 14832738501) (lf 909419)) (node (node (lf 7674638256168252850312) (lf 17046683672) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103366241058964) (lf 121510599237829) (lf 1728691)) (node (node (lf 17044376608787) (lf 17046683683) (lf 17044376608787) (lf 17044376608787)) (lf 69823350956087) (lf 53332555767837) (lf 141304358772929)) (node (node (lf 123705863954589) (lf 15033172035) (lf 123705863954589) (lf 123705863954589)) (lf 47834058006599) (lf 1585320401457348688) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (lf 11879702695) (lf 16040730831) (lf 16980484269)) (node (node (lf 46730922074131) (lf 136349911810076) (lf 46730922074131) (lf 46730922074131)) (lf 8120623129) (lf 119311441748167) (lf 2056315)) (node (node (lf 33537319477275) (lf 17047027838) (lf 33537319477275) (lf 33537319477275)) (lf 1144019871287689390) (lf 123709890928797) (lf 3252619)) (node (node (lf 1859747) (lf 125357748158536) (lf 1859747) (lf 1859747)) (lf 127008023044231) (lf 9445746397716005126304) (lf 3342667))) (node (node (node (lf 110510650499205) (lf 98965710602256) (lf 110510650499205) (lf 110510650499205)) (lf 11879702673) (lf 123709085573321) (lf 140203773452463)) (node (node (lf 117110136348821) (lf 15771877406) (lf 117110136348821) (lf 117110136348821)) (lf 12550824091) (lf 123709622509769) (lf 1711436586065690684)) (node (node (lf 8117414157133615890572) (lf 548918) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9445602264933595480224) (lf 53332690001951) (lf 3490073)) (node (node (lf 8412526040113556504708) (lf 126458199326806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 119311039013061) (lf 130307497435301) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 96768365985928) (lf 139653412798566) (lf 96768365985928) (lf 96768365985928)) (lf 1053962173398220994) (lf 1108016365720846534)) (node (node (lf 96216999387271) (lf 548888) (lf 96216999387271) (lf 96216999387271)) (lf 837768498751226002) (lf 14698586323) (lf 811059)) (node (node (lf 118208171532423) (lf 15033172003) (lf 118208171532423) (lf 118208171532423)) (lf 106115557138589) (lf 14698569883) (lf 9445881521099197104318)) (node (node (lf 53328528793617) (lf 126456722931776) (lf 53328528793617) (lf 53328528793617)) (lf 97926681079912863791333380) (lf 140202699579599) (lf 3277107))) (node (node (node (lf 13221601413) (lf 3506547) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 14832738445) (lf 1958123)) (node (node (lf 1812111379) (lf 98966515908636) (lf 1812111379) (lf 1812111379)) (lf 4228309015) (lf 990910679573217476) (lf 16712130775)) (node (node (lf 87421711769747) (lf 12886278208) (lf 87421711769747) (lf 87421711769747)) (lf 69823216705567) (lf 68725718556749) (lf 17249050849)) (node (node (lf 123705863938193) (lf 15435874371) (lf 123705863938193) (lf 123705863938193)) (lf 56630687948871) (lf 1585320401457250336) (lf 3227975))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 16040845519) (lf 1957999)) (node (node (lf 46731190542357) (lf 11275583518) (lf 46731190542357) (lf 46731190542357)) (lf 8120705049) (lf 135804653068487) (lf 8523833435)) (node (node (lf 85837127663781805736280084) (lf 13087703092) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1581121) (lf 139103053717709) (lf 3350935)) (node (node (lf 55528894275589) (lf 138551887888456) (lf 55528894275589) (lf 55528894275589)) (lf 8486466157489704943750) (lf 106993846205060452603936802) (lf 3375445))) (node (node (node (lf 900799099506311300) (lf 13087408144) (lf 900799099506311300) (lf 900799099506311300)) (lf 106114751766673) (lf 14027448465) (lf 16040960209)) (node (node (lf 1237015) (lf 1376291) (lf 1237015) (lf 1237015)) (lf 68723839311931) (lf 136904298930389) (lf 141304224522429)) (node (node (lf 86441664369572614550765582) (lf 14362001462) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 565315) (lf 69825364451415) (lf 3522845)) (node (node (lf 56628540137479) (lf 138552827412566) (lf 56628540137479) (lf 56628540137479)) (lf 7969930299079227113608) (lf 1062975421309026468) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 1433773) (lf 17046683755) (lf 1433773) (lf 1433773)) (lf 7315529805) (lf 1108016365720617126)) (node (node (lf 113811198713999) (lf 14362001432) (lf 113811198713999) (lf 113811198713999)) (lf 4094074901) (lf 14698569875) (lf 2023651)) (node (node (lf 117658348609670) (lf 15435874339) (lf 117658348609670) (lf 117658348609670)) (lf 139101174472861) (lf 53332555817045) (lf 17249067261)) (node (node (lf 53328528777241) (lf 138551351017536) (lf 53328528777241) (lf 53328528777241)) (lf 117111478853765) (lf 9371954918371161194702) (lf 3408183))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 6376005711) (lf 68726792429645)) (node (node (lf 10403094675) (lf 13087506460) (lf 10403094675) (lf 10403094675)) (lf 30239992635415) (lf 990910679573102740) (lf 2039929)) (node (node (lf 102815008776339) (lf 14362673238) (lf 102815008776339) (lf 102815008776339)) (lf 96111964126363120197550110) (lf 123709890978005) (lf 17249018049)) (node (node (lf 1008894837821505680) (lf 16644595832) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 118211393167559) (lf 123710025113761) (lf 3424585))) (node (node (node (lf 40133315338247) (lf 3473791) (lf 40133315338247) (lf 40133315338247)) (lf 16040452239) (lf 53331750412361) (lf 13503584176538449985582)) (node (node (lf 46732801187861) (lf 10603749406) (lf 46732801187861) (lf 46732801187861)) (lf 4094124083) (lf 8191327264458147414166) (lf 16980598971)) (node (node (lf 121506840682651) (lf 123157382692916) (lf 121506840682651) (lf 121506840682651)) (lf 106115691421857) (lf 8265136760400524181660) (lf 3383707)) (node (node (lf 99517145063557) (lf 125358553464916) (lf 99517145063557) (lf 99517145063557)) (lf 12101532530700077023300) (lf 59930162520133) (lf 3490133))) (node (node (node (lf 42333143965709) (lf 126453501706256) (lf 42333143965709) (lf 42333143965709)) (lf 12953460905) (lf 123709085556881) (lf 17248919729)) (node (node (lf 47830836387863) (lf 442403) (lf 47830836387863) (lf 47830836387863)) (lf 68723839311901) (lf 1117015867454570708) (lf 1153060609606779068)) (node (node (lf 122606218076311) (lf 876598) (lf 122606218076311) (lf 122606218076311)) (lf 1614019) (lf 69825364418591) (lf 3227941)) (node (node (lf 127005338443943) (lf 15033262176) (lf 127005338443943) (lf 127005338443943)) (lf 972891882211803272) (lf 61029942616135) (lf 3490145)))) (node (node (node (node (lf 2483101701) (lf 3244399) (lf 2483101701) (lf 2483101701)) (lf 1532067) (lf 100344827939109294114897932) (lf 66527500755017)) (node (node (lf 114908697059469) (lf 876568) (lf 114908697059469) (lf 114908697059469)) (lf 103366241173668) (lf 1531274456545771540) (lf 2056403)) (node (node (lf 2214797333) (lf 16643981347) (lf 2214797333) (lf 2214797333)) (lf 139100905906333) (lf 51133398294557) (lf 141304358969569)) (node (node (lf 53330676293657) (lf 14227767363) (lf 53330676293657) (lf 53330676293657)) (lf 7822338331541218279556) (lf 9371954918370892693662) (lf 3227961))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (lf 7449485359) (lf 7449862223) (lf 16980484325)) (node (node (lf 14161240211) (lf 123155772080156) (lf 14161240211) (lf 14161240211)) (lf 3691421721) (lf 1540282755446358038) (lf 17181909238)) (node (node (lf 981886983952629915) (lf 1376363) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200686117039) (lf 121510733455517) (lf 3187075)) (node (node (lf 811043) (lf 17047249022) (lf 811043) (lf 811043)) (lf 118210990497927) (lf 141302345441441) (lf 3195211))) (node (node (node (lf 92918464454791) (lf 85771570872336) (lf 92918464454791) (lf 92918464454791)) (lf 97318524493969) (lf 44535388905489) (lf 17114718415)) (node (node (lf 117108525670547) (lf 123155906297886) (lf 117108525670547) (lf 117108525670547)) (lf 12685107355) (lf 9076798001593970114710) (lf 9372081034554964132026)) (node (node (lf 121506840682645) (lf 136351522422836) (lf 121506840682645) (lf 121506840682645)) (lf 141300197728417) (lf 69825498701915) (lf 3227925)) (node (node (lf 125906229502117) (lf 138552693194836) (lf 125906229502117) (lf 125906229502117)) (lf 12101532530700077006856) (lf 13134568226422340206628) (lf 3424599))) (node (node (node (lf 112710479126669) (lf 10469212184) (lf 112710479126669) (lf 112710479126669)) (lf 3691421747) (lf 15101206673) (lf 130857723101360)) (node (node (lf 47830836371475) (lf 1335363) (lf 47830836371475) (lf 47830836371475)) (lf 95507501207548606221221916) (lf 1794139) (lf 1720444884832075870)) (node (node (lf 8191210140627843104910) (lf 17046683702) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1613893) (lf 123710025162959) (lf 3326247)) (node (node (lf 97318121824421) (lf 126459138850916) (lf 97318121824421) (lf 97318121824421)) (lf 12175328519692063703106) (lf 61029808365607) (lf 3309923))))) (node (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (node (lf 96768366002340) (lf 15435915366) (lf 96768366002340) (lf 96768366002340)) (lf 1794255) (lf 13208364209366475784230)) (node (node (lf 25840603766799) (lf 12080021528) (lf 25840603766799) (lf 25840603766799)) (lf 12550840499) (lf 6107619411) (lf 1007699)) (node (node (lf 84022336846697872777953286) (lf 14228414548) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 139100906021045) (lf 16846135515) (lf 9445881521099734106334)) (node (node (lf 18144022470673) (lf 117660629778496) (lf 18144022470673) (lf 18144022470673)) (lf 55530236715013) (lf 140202699612375) (lf 3326251))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 15906480325) (lf 876643)) (node (node (lf 7674638256168252833928) (lf 86871887822876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405351) (lf 121510599237781) (lf 1126035161941164210)) (node (node (lf 32437673631771) (lf 17046986878) (lf 32437673631771) (lf 32437673631771)) (lf 69823350956079) (lf 68725987057741) (lf 17249050873)) (node (node (lf 106113677910161) (lf 15033983072) (lf 106113677910161) (lf 106113677910161)) (lf 56630151028807) (lf 12986944728738600452128) (lf 3408193))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 14966972615) (lf 15906480301)) (node (node (lf 46731190509587) (lf 138548935098396) (lf 46731190509587) (lf 46731190509587)) (lf 4362510361) (lf 122610110881991) (lf 8523849851)) (node (node (lf 33537051025429) (lf 12080037940) (lf 33537051025429) (lf 33537051025429)) (lf 1144019871287689374) (lf 139103322218701) (lf 3260675)) (node (node (lf 1351717) (lf 126457259802696) (lf 1351717) (lf 1351717)) (lf 7896134315035445444742) (lf 9445746397715736690848) (lf 3391821))) (node (node (node (lf 110512261111941) (lf 9664118800) (lf 110512261111941) (lf 110512261111941)) (lf 106114751766697) (lf 14027448521) (lf 140203773255855)) (node (node (lf 117110136283269) (lf 136350046027806) (lf 117110136283269) (lf 117110136283269)) (lf 16845856923) (lf 136904298930391) (lf 1711436586065559612)) (node (node (lf 1302559) (lf 1597494) (lf 1302559) (lf 1302559)) (lf 1153027620231053472) (lf 69825498701903) (lf 3522841)) (node (node (lf 1368103) (lf 14362173526) (lf 1368103) (lf 1368103)) (lf 119310502109321) (lf 129757741859012) (lf 3440987)))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (node (lf 483375) (lf 16643981419) (lf 483375) (lf 483375)) (lf 1679437) (lf 1108016365720846502)) (node (node (lf 113809185431687) (lf 1597464) (lf 113809185431687) (lf 113809185431687)) (lf 1482805) (lf 14295916691) (lf 679987)) (node (node (lf 86871553228934) (lf 15033720928) (lf 86871553228934) (lf 86871553228934)) (lf 139101174472885) (lf 16846119067) (lf 9445881518900173848766)) (node (node (lf 53330676293663) (lf 12885778496) (lf 53330676293663) (lf 53330676293663)) (lf 117111747322053) (lf 122609976598687) (lf 3309875))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 15906480269) (lf 1925347)) (node (node (lf 3422724115) (lf 10469425180) (lf 3422724115) (lf 3422724115)) (lf 3691307031) (lf 990910679573217428) (lf 17114783975)) (node (node (lf 102815008792731) (lf 1376323) (lf 102815008792731) (lf 102815008792731)) (lf 69823216672815) (lf 51132995575837) (lf 17249050817)) (node (node (lf 123708011454621) (lf 15436636262) (lf 123708011454621) (lf 123708011454621)) (lf 56630687883271) (lf 1585320401323032608) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452263) (lf 16040714383) (lf 69826438291535)) (node (node (lf 46730922074117) (lf 98966650126366) (lf 46730922074117) (lf 46730922074117)) (lf 1405189058732671028) (lf 122609976533143) (lf 8523833403)) (node (node (lf 85837127663781805736230924) (lf 109963242962996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738356260897) (lf 121510330736797) (lf 3416479)) (node (node (lf 10773132750418740527108) (lf 139651399532616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1646665) (lf 15504023779) (lf 3391829))) (node (node (node (lf 900812293645844612) (lf 116557896908816) (lf 900812293645844612) (lf 900812293645844612)) (lf 12953460909) (lf 123709085556937) (lf 16040960177)) (node (node (lf 30238247673875) (lf 1376419) (lf 30238247673875) (lf 30238247673875)) (lf 68723570860085) (lf 136903762026697) (lf 139104127525053)) (node (node (lf 88521357615255) (lf 15033172022) (lf 88521357615255) (lf 88521357615255)) (lf 581699) (lf 52232909938719) (lf 3440927)) (node (node (lf 10846928735012479320070) (lf 139652339056726) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 936859236700815496) (lf 129757741613220) (lf 3375457)))) (node (node (node (node (lf 873787397950718084) (lf 3178861) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1532077) (lf 138555109113976) (lf 1532077) (lf 1532077)) (lf 6241755205) (lf 9076870067985174806694)) (node (node (lf 927837191354310790) (lf 15033171992) (lf 927837191354310790) (lf 927837191354310790)) (lf 33538661720085) (lf 1744981) (lf 2023635)) (node (node (lf 18143619768341) (lf 15436374118) (lf 18143619768341) (lf 18143619768341)) (lf 103915996946589) (lf 68725987057755) (lf 141304359002337)) (node (node (lf 53328528777233) (lf 139650862661696) (lf 53328528777233) (lf 53328528777233)) (lf 125907571875973) (lf 8265145767599913156766) (lf 3506487))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 7449747535) (lf 68726792429613)) (node (node (lf 12013707411) (lf 109961632350236) (lf 12013707411) (lf 12013707411)) (lf 34638307581975) (lf 1761367) (lf 25233924200)) (node (node (lf 120407194820755) (lf 15033761888) (lf 120407194820755) (lf 120407194820755)) (lf 106115691405471) (lf 139103322218715) (lf 141303956119745)) (node (node (lf 303139) (lf 16912449603) (lf 303139) (lf 303139)) (lf 127007486189767) (lf 123709890961569) (lf 3457353))) (node (node (node (lf 40133852209159) (lf 3506559) (lf 40133852209159) (lf 40133852209159)) (lf 8781505959783715618958) (lf 44535523123217) (lf 17114718439)) (node (node (lf 46732801122309) (lf 109961766567966) (lf 46732801122309) (lf 46732801122309)) (lf 4228341811) (lf 9076798002144061571222) (lf 17114816731)) (node (node (lf 121506572230805) (lf 125356405981236) (lf 121506572230805) (lf 121506572230805)) (lf 141300197744801) (lf 9298167940976811278492) (lf 3490055)) (node (node (lf 125906229469349) (lf 126458065109076) (lf 125906229469349) (lf 125906229469349)) (lf 12101424440460528091144) (lf 59930162520101) (lf 3539285))) (node (node (node (lf 86321394720901) (lf 136349106503696) (lf 86321394720901) (lf 86321394720901)) (lf 11879653521) (lf 14027432081) (lf 15906513073)) (node (node (lf 30238247673863) (lf 1335350) (lf 30238247673863) (lf 30238247673863)) (lf 68723570810925) (lf 1117012018962530504) (lf 1139548160517701820)) (node (node (lf 122606218076303) (lf 1925174) (lf 122606218076303) (lf 122606218076303)) (lf 1630403) (lf 105785658228184424664121374) (lf 3309861)) (node (node (lf 127004935774343) (lf 136354475212896) (lf 127004935774343) (lf 127004935774343)) (lf 647245) (lf 61029942616103) (lf 3514795)))) (node (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (lf 1053944579064430754) (lf 14027432133) (lf 66527500738633)) (node (node (lf 6493974569610265067656) (lf 1925144) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103366241173652) (lf 1531270608053633044) (lf 2056371)) (node (node (lf 1677893641) (lf 16644333688) (lf 1677893641) (lf 1677893641)) (lf 9298023808194401632412) (lf 68725718605853) (lf 141304358969537)) (node (node (lf 53330676293649) (lf 14228676692) (lf 53330676293649) (lf 53330676293649)) (lf 8412634141899923931268) (lf 9371950412022486253726) (lf 3178813))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (lf 4228243495) (lf 7449731087) (lf 15906676941)) (node (node (lf 7748434236364146507923) (lf 125354795368476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8120623157) (lf 1540278906820018198) (lf 140754200477912)) (node (node (lf 981886983818403986) (lf 1925288) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200686117023) (lf 139103053766813) (lf 3195139)) (node (node (lf 1351843) (lf 116561655005256) (lf 1351843) (lf 1351843)) (lf 127007083520135) (lf 9445746397716005191888) (lf 3244363))) (node (node (node (lf 110510650499207) (lf 86871082516496) (lf 110510650499207) (lf 110510650499207)) (lf 11879702697) (lf 53331750395921) (lf 17114718383)) (node (node (lf 117110136283283) (lf 125354929586206) (lf 117110136283283) (lf 117110136283283)) (lf 16845873339) (lf 123709622509781) (lf 2072701)) (node (node (lf 6936696433977169445004) (lf 138550545711156) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 869299194305052832) (lf 53332690034719) (lf 3211543)) (node (node (lf 125906229436549) (lf 139652204838996) (lf 125906229436549) (lf 125906229436549)) (lf 119310502125765) (lf 13134550210374361710628) (lf 3473751))) (node (node (node (lf 112711552868493) (lf 10603446296) (lf 112711552868493) (lf 112711552868493)) (lf 3557187603) (lf 1728595) (lf 1153052362329948336)) (node (node (lf 47832446984211) (lf 1597603) (lf 47832446984211) (lf 47832446984211)) (lf 106115557187765) (lf 6241869851) (lf 1720444884832075838)) (node (node (lf 8191210140627843072142) (lf 12885450816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 46734412161093) (lf 140202833862871) (lf 3162411)) (node (node (lf 92919941079177) (lf 15301697636) (lf 92919941079177) (lf 92919941079177)) (lf 1695949) (lf 61029808136231) (lf 3342691))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa50ec3a90975 0xa9250fc0ff020a 0x76e07081db062e 0x288607081d50549) (w 0xcc4511c6c70e01 0x289e24084bc944b 0x28a637186870931 0xce619c833d043d)) (q (w 0x200a515c6870e01 0x15942604a2d908a 0x28c6186829e945f 0x28ce358858d09a5) (w 0x1ec451ac84f0fb1 0x28e62b58a24946f 0x1fc451dc8451085 0x16a451fc6e3147b))) (q (q (w 0x290e31a85271483 0x1034041808f0141 0x1a5c34e8706811f 0x18f4018839e948b) (w 0x1b4c37884ad095e 0x2d409d4a47891a 0x28d43b0415182a2 0x1bc434e84ae9493)) (q (w 0x293636886f09497 0x2132527c4810939 0x294e4208a51909e 0x295609680db02bd) (w 0x295e2408103097d 0x135626a869709b5 0x12c226dc57d076a 0x296e0738a59872a)))) (q (q (q (w 0x3d45174a5d8d3a 0x257c31e8956945f 0x1cac394898894bf 0x298e34986f094c3) (w 0x299619b833b043d 0x2542533c5cb0c01 0x29a64ae894f09de 0x264c4c184ef1309)) (q (w 0x2244277889294d7 0x13c444b4a6d9142 0x20c2537c8a11122 0x1bd2538c84d109e) (w 0x1f32539c6d10e32 0x264a53ac7d9109e 0x29de4fb88e70352 0x209e3aa88270d21))) (q (q (w 0x29e638f87131329 0x29e450d872b132d 0x29ee41f87bc94f3 0x29ca53ec6d10de9) (w 0x228c4528a7f861e 0x213c3f74a819116 0x16b4542c84d1507 0x2a2653a849e950f)) (q (w 0x12ea24dc4810935 0x1c644c94a8b8d16 0x2a3653c8a171432 0x2a3e40888250fbd) (w 0x177a548c71b0d85 0x21143e74a938d16 0x1f6254bc7f1152b 0x1fc42d74a839506))))) (q (q (q (q (w 0x12ea54cc7cf0e9e 0x21343814a9b9506 0x1fd254ec7ef0eaa 0x1b1c37e47f58fee) (w 0x2a8642486e6953f 0x17aa551c8370fa1 0xe3c2564aa583ae 0x2aa636386fe954f)) (q (w 0x1352555c6d10de5 0xc943804aad877a 0x29f2558c6c7155f 0x1d7c0834a7d8e2e) (w 0x140c27f85aa820f 0x140e0e8821e89ff 0x87a2d5c699053d 0xe3c25a4ab384ce))) (q (q (w 0x2ade13a8368956b 0x1bca55cc63d0df1 0x1fb43e14abb8d3e 0x2af610983fd0f0a) (w 0x270455fc6ad0d7d 0xa2414f4ac19396 0x5a562c0df1587 0x9d41b04ac781be)) (q (w 0x2b2e1de80169593 0x1bd2566c1d10549 0x1f442514acf861e 0x1d343c34ad18ea2) (w 0x122c25747878426 0x74419c836095a7 0xc6c37a4ad5861e 0x2b6636a821e95af)))) (q (q (q (w 0x2b6e1f8841f07e5 0x5a56ec22b043d 0x1be24dac91f136a 0x1f4a56fc5530c86) (w 0x127c570c807104a 0x37425a4ae38bbe 0x16b2572c38f0a9e 0x2a642514ae78ac6)) (q (w 0x1f563fb87d49533 0x228a574c7130d79 0xddc5654aeb8a46 0x2bb613a820c9597) (w 0x2bbe0df81c10411 0x20ca578c8371069 0x213c4054af3952a 0x2bd636687009017))) (q (q (w 0x16fa57bc6d30a21 0x1e141094af98a8e 0x2bee35486be8f0b 0x82a57ec54314f9) (w 0x152c56b4aff83ee 0x2c0e22486689603 0x1442582c7390d01 0x1ada583c4950266)) (q (w 0x19343814b0995e6 0x99c0e8820c9617 0x19141358682961b 0x2c4651584bc961f) (w 0x1fbc3aa87d9109a 0x19ea58ac5ad1627 0x2c5258bc20d046a 0x9d41054b158ac6)))))) (q (q (q (q (q (w 0x2c6e41b88469633 0x1a9a563c0e7158d 0x1aac3604b1d8a0e 0x2ad62a78ab4963f) (w 0x148c590c7351309 0x9141af4b238dce 0xe4c2f54b258496 0x2ca636d86a6964f)) (q (w 0x1aac595c4ef0d81 0xff453d881a965b 0x20dc3ee4a7b8ca6 0x1ed2598c853165f) (w 0x2cce3f987b5906e 0x2cde2d68b3587b6 0x21fa59cc6d10e0d 0x20bc3a14b3b8206))) (q (q (w 0x2cfe0018783167b 0x2d061838319043d 0xff40018b3d0f7d 0x2d0e31986e4967b) (w 0x1a9c05f82e70db9 0x149c1fe42e78512 0xbac3a286e70f7e 0x75450f82a50e86)) (q (w 0x3b417380170032 0x12ec260847f090e 0x1d543a888410fba 0x221c4268853158e) (w 0x221444482bb155e 0x1c9c44588a30d8e 0x70437d85630e6a 0x223444e8881113e)))) (q (q (q (w 0xf1c35e8431080e 0x2c7c271889506ee 0xe8c0268609165a 0x210c37340198d56) (w 0x28f437344318e9e 0x1b925a2c5af143f 0x140c1504b479082 0x6438d88a48a07)) (q (w 0x12ea00cc6ab0d7a 0x13cc3604b498ac6 0x168435584b71697 0x87a5a6c3cf0032) (w 0xbac14f4b4f850e 0xc2418e821e96a3 0xc7654287008613 0x5fc0bc82e10689))) (q (q (w 0x1d2e3a6874a868b 0x22623a6c289017d 0x2a961be8383154a 0x75c2f486750419) (w 0x2d5615d888a96a7 0x2d664438b578e6a 0x30442d819f1531 0x1b6c20682e708ee)) (q (w 0x7f40e8867d043e 0x228c291889f0382 0xa725adc2890d4e 0x87c14386a705be) (w 0x2b425aec20d04d6 0x1b8c17388470182 0x2d6c35386330db6 0x74400b821f0512))))) (q (q (q (q (w 0x13142658b5d03aa 0x229444386c70d82 0x1cd438d8b571116 0x227c02681c106ee) (w 0x222444988a30a46 0xbac1528b5885cf 0x128c34380c10dce 0x1d3c3e788430932)) (q (w 0x1440ff83d70f66 0x228c29183a305ce 0x2d620ffc8891126 0x222444981ff154a) (w 0x126434585da83ff 0xb9e3a787cf1006 0x8f406c82f506a5 0x206c08486530002))) (q (q (w 0x1cf43a0875b0ebe 0xff415c87bb0f7a 0x15742d1868f090a 0x288c37f84990946) (w 0x21343d387d11472 0x1d543a787510f26 0x1b8c4208843108e 0xc943638aa50c66)) (q (w 0x222c45288870cfa 0x1cd438d8b5704ee 0x116c22a846110b6 0x7d444481ff08a6) (w 0x182c0f386ab0be2 0xf04446889d0c12 0x224c4518523112a 0x1fd42d240018032)))) (q (q (q (w 0x42651c856b10ae 0x22120ffc37d0bcd 0x65a687270002 0x1e5c11ec7f70fc1) (w 0x1b6e06d8ac28b47 0x1c023a0ca21002e 0x1e4e190875f8d8a 0x16a4373834f1445)) (q (w 0x1d443f7884110a6 0x12ec3ec87dd0eaa 0x158c3638523069f 0x1c9c44588a51146) (w 0x225424087350e36 0xe8c00088910776 0xd3a000c0191126 0x6629186c70902))) (q (q (w 0x12721a7c6c70dc5 0x1af23cbc52501aa 0x600088038d56 0x16ba552c6c70dcd) (w 0xaec4444a3d947a 0x2a6e54d85a89587 0x2b464c583831305 0x25b25a6ca970b51)) (q (w 0x120425d4b57857a 0x1104323840c96b7 0x191e1bb86810cf6 0x19e250fca1f0b51) (w 0x16a25afc681045e 0x138c35d4b619506 0x2d9615e896a96c7 0x2d9e33c8b5f0c95))))))) (q (q (q (q (q (q (w 0x1ee25b4c6d9043d 0x1d4c3b347b98fee 0xd9c1888a648ecf 0xd8a5b5c1a306d2) (w 0x99c10f8a650602 0x12625b6c1a316d6 0x3344564b6f8706 0x2dce551884696e3)) (q (w 0x18cc1be86e30946 0x12725bac5e90bd6 0xd8a5bbc6e70d0e 0x1d0c0014b798346) (w 0x29d45a447438e8a 0xd823a2c481093a 0x19e25bdc24b048a 0x108c3254b7d88a6))) (q (q (w 0x1a025bfc67b0d02 0x107c1ce4b8188a6 0x2e0e2f4867d0066 0x10345c2c4911651) (w 0x18ac320863f043e 0x253c1c18956970f 0x2e2e3c388229713 0x1b8c22986330cf9)) (q (w 0x1d443f888470b5e 0x148c3e787d10e9e 0x25c41c18968971b 0x106620c86e2971f) (w 0x24aa5c8c4530cf9 0x2e3c2f5894703ae 0x18241be82c70582 0x3444a34b938776)))) (q (q (q (w 0x87c2518287172b 0x19d43208b87171a 0x2e0a5c3c9770a46 0x2e1c2f385e903fa) (w 0x125c0e086ab03ea 0x182430583771256 0xb041e083bb0d8e 0x1e625c1cb93033a)) (q (w 0xb044a347998ea6 0x2d725cbc2c7170f 0x8060e081fd0402 0x47c2d78b3307ad) (w 0x2e3433e84a308a6 0x25a44bb81f50402 0x67429182c11256 0x2e66144801696bb))) (q (q (w 0x2d725cdc29f1442 0xe8c5cb86c1098a 0x1b1c304860b0d56 0x87a5aecb930776) (w 0xc5c1828b9d83ea 0x17840e382a51256 0x251c0e08971115e 0x30406688050582)) (q (w 0x126425187510d16 0x19d43718b8d108e 0xb1c5ae862b0c66 0x182c0ce8b931706) (w 0x148c36388030002 0x2e0e39a894896bb 0x258a5c9c7351259 0xaf45c14b9f8e6a))))) (q (q (q (q (w 0x1d4c3c84ba1973e 0x1e4659f82128ea7 0x259fc2bd173d 0x2e865ae88031742) (w 0x17ac01484270739 0x2e8e0eb8b530bd2 0x125c30483771726 0x2e845ae88030776)) (q (w 0x2e9e59985ae974b 0x2e8c5d4c71b1289 0x1c6c4cb4ba386ee 0x25225d6c2c71757) (w 0x2eb65d68baf970e 0x25845d8c2bd12f9 0x2e945d18bad0e3e 0xeec24b80010c12))) (q (q (w 0x1cd45d54ba39006 0xa3c1638ba1174b 0x84a5d5c8030002 0x2dcc24e47838f06) (w 0x1b8a5d9c6e3175b 0x1f34420849d0d0e 0x2ede1608968976b 0x176a5dcc2c112f9)) (q (w 0x1c6c5dc4bbb8d0a 0x5a5d2cba5177b 0x21a404e8a2114aa 0x6540cd83451162) (w 0x80433e8b8d0306 0x131c26584c511a6 0x7d44b186c11472 0x1340e086ab06ee)))) (q (q (q (w 0x264437d86090c16 0x18cc3e68755109a 0x1f443a888470dc6 0xbac49686c70a46) (w 0x1f443a888471646 0x125c39a8ad10946 0x27636385230776 0x1d02100c7bf07f9)) (q (w 0xbfc10f4345861a 0x2d7404e8ba08f7f 0x2e8c4018001174a 0xc5c182821e813b) (w 0x7d43e8cb9b062f 0x1cd44c888b11726 0x7041bb8b5d1742 0x3340608803009a))) (q (q (w 0x2e62426c001013a 0x2956152829f03aa 0x2c8e4c883171161 0x22ba5aec2c112ed) (w 0x2e365ae83170582 0x18c434f82df0a05 0x2e661a288c88a07 0x29545c68b230e3e)) (q (w 0x1340e0837703ea 0x1340e081f8971b 0x2e8634386e69737 0x1d3c3e788430932) (w 0x3045c68ba89087 0x1c6c4b04b8d819a 0x2eac04e884d171a 0x25ea04ec0011006)))))) (q (q (q (q (q (w 0x2e3653c884d8582 0x1eca5d1c5251531 0x33445b4ba5945a 0x1be013806e9753) (w 0x24aa5d5c231053d 0x2f064968bbf8582 0x258c5e1c2bd1291 0x2f160008b97972e)) (q (w 0x1af25e3c7270d79 0x1aac5e34bc98e56 0x1ede41287b69797 0xa325b8c0d116e1) (w 0x1f3c251428d8176 0x19242f4474f8e9e 0x6740ca88b08f9f 0x2f3e3448700979b))) (q (q (w 0xa5e8ca950ec5 0x25ea39dc73d0e76 0x1cd435e473d857a 0x1aac426899517a7) (w 0x276000809d1796 0x7e25eac5250939 0x231c1868345164a 0x60c0ce8195132a)) (q (w 0x14942d44b258382 0xd142b188c717af 0x2c94160899514f2 0x1cf44af81c112f6) (w 0x2c960ca85a8868b 0xd144a14bd98a4a 0x1f645a48b8c868b 0x1af41a287ef0eaa)))) (q (q (q (w 0x13435583a306ee 0x2744f684810002 0x2e3638f8944868b 0x2da200cc5630031) (w 0x2f4424e46318c62 0x7043e881f896d3 0x1f460d3835e83f3 0x25b41608735130d)) (q (w 0x2f6e000809d1006 0x1d145a4811d16c1 0x2e623a2c4810ac6 0x1f344b0849d019a) (w 0x12fc3ec884f057a 0xddc38f897d01f6 0x22c25ccc4810746 0x127406080cd03f2))) (q (q (w 0x12fc3ec87550f9a 0xddc4b1899101f6 0x2ef4240804d0746 0x7040fa8b99172e) (w 0x2e345e04b99809a 0x1f6425f4b8d9732 0x2e6624e87cd0eaa 0x148c5ed87451719)) (q (w 0x41d183451006 0x1d165dc8a78868b 0x149445783090e81 0x1f643aa87ef0b52) (w 0x25dc24085631692 0xddc0ce82c112da 0x2c8c3a04a798746 0x1d543f78bd91162))))) (q (q (q (q (w 0x12042b18b490fb2 0x2f040fa8a79130e 0x1cac3898745172e 0x1aac1d183770d7a) (w 0x1c4e36f804d0382 0x1d062b18b611691 0x2d223a2c6d10e11 0x14944574a798902)) (q (w 0x2e3607a88d09647 0x404e87130689 0x194c1918b8a813b 0xd1637e87010486) (w 0x1cac389c2c11309 0x25ac000809d1006 0x1cac5e24b8b813a 0x2d0452a4bbd9006))) (q (q (w 0x26425e2c1c103ea 0x2f145ecc9770582 0x2e2c5de8ac71782 0x7041bb88030e56) (w 0x5a5c5c001009a 0x1a9414484b30052 0x74411682a1041a 0x5a5decac714aa)) (q (w 0xa8435381d5091e 0x155c5de8b4f158e 0xffc203840903f2 0x140c27184ef078e) (w 0x1aac0fa8a550d82 0x7040268ac70c12 0x2abc5c941f986ee 0x158c3ee875110a6)))) (q (q (q (w 0x11fc4a28b490d8e 0x140e1d186a70e22 0x140c36e871f1781 0x140e495893f1286) (w 0x2334496835d02fd 0x1d444298a39155e 0x1b1c2b184c10fba 0xa243888113128a)) (q (w 0x250c1d185030d3e 0xf1c223844b080e 0x24d449580fb06ee 0x1d543f785a88227) (w 0x144c43187d90336 0x158c25980a10982 0x5c4a280330056 0x1a94144806f0e22))) (q (q (w 0x44c14f82a50d3e 0x92c122892b01f6 0x11042238b9b0436 0x138c49a83c70896) (w 0x182c35583a30d82 0x13456380010c12 0x200c59683770382 0xae5c585a103f2)) (q (w 0x25aa037c39b0bd5 0x404e802b0582 0x27401588031642 0x27609681608057) (w 0x44e2608a830b59 0x25120fcc39b0969 0x251a1aec9350ac6 0x2e1c5c1450381f6)))))))) (q (q (q (q (q (q (q (w 0x2e7a015c02b0002 0xac304c2bd058e 0x635586bd0002 0x257a015c4e30d81) (w 0x2652305c6bd0e4e 0x1c9c34046dd8e6a 0x1d5639a89968ea3 0x127252ac0c10939)) (q (w 0x12fa541c5dd15c2 0x1efa2d1c2b90b46 0xaf44b747bf8616 0x2b1e5dc88a4955f) (w 0x168a590c84f1001 0x19ea5a7c3310206 0x1c125c1c6810846 0x13025c3c6010d0a))) (q (q (w 0x18025c5c3a90aea 0x1efa5cdc4bf0d16 0x2e7e1b3836304c2 0x293a5dec0cd115d) (w 0xce25e2c0cd0a62 0x2f6e1b1836904da 0x139c55f4bdd861a 0x2f7e08c84be957f)) (q (w 0x1bcc34f822b0539 0x29240904be1845e 0x3040904a499716 0x2f9604880a497c7) (w 0x2af25f3c5310939 0x482093c1270252 0x20dc4294bd197a2 0x289c598870497d3)))) (q (q (q (w 0x2fb639986bc97d7 0x173c3094bef8d56 0x2f4424f4bf18d56 0x2afa5f9c185019a) (w 0x2c6c4024bf58e6e 0x2fe62be84d297ef 0x2fee248857909a5 0x2ff61c18a93093d)) (q (w 0x13625ffc0ed0241 0x1272600c4dd0b66 0x87a601ca2714ea 0x482602c3010622) (w 0x2b4424f4b6996d2 0x14c45d686e6980f 0x30260668bad8d8e 0x85c14381e30539))) (q (q (w 0x30360d783689817 0x303e32786511579 0xf62608c68b0c09 0xea45cc4a37946e) (w 0x15d45124b998902 0x305613183669827 0x1a343fb88130c09 0x1f8625f85a30fc2)) (q (w 0x305e2a3846f0b91 0x1284374cb730dd1 0x201641b88048943 0x176a60cc7f71011) (w 0x18cc3794c1b95c2 0x2fa65f4880e983b 0xd8c1b4826f14c9 0x20464128810983f))))) (q (q (q (q (w 0x171a610c5810b8d 0x170a611c4690afa 0x49a612c5790a72 0x29d424c4c27810e) (w 0x201e41288069853 0xd9a412c7330d85 0x1efc5328c2b848a 0x9b45324c2d8616)) (q (w 0x95a617c36306d2 0x30b453282610122 0x30b6617830b0f7e 0xce43df826d06d1) (w 0x30c60d88b9f067a 0x1bd4619c69f053d 0x126424f85130182 0x1a7c60e85e2986b))) (q (q (w 0x3076152829f038e 0x1adc3738b1b1069 0x20c258dc6c7106b 0x1adc2608c37946a) (w 0x29c435b4c398752 0x1adc61b84bc94e3 0x4bc1744c3b8902 0x2cc65988a2685d3)) (q (w 0xa9261eca711445 0x127261fc025004e 0x1bca579c6b715e6 0x2c843ec4c418c7a) (w 0xe0c25f85df1643 0x2b72621c5cb0752 0x2cc46094add848e 0x2b72598c1030aea)))) (q (q (q (w 0xda414f82a5050e 0x30de61b86b6988b 0x30ea623cb730dc5 0x1a6c3844c498aea) (w 0x3136351829c9897 0x1c22627c6a30541 0x11e43404c518492 0x10be217808298a7)) (q (w 0x49a3a5c74b0005 0x61c0a6814f00e6 0x315e357860e98ab 0x315262cc57909a9) (w 0x224043812705f6 0x1dac3b7816d02d6 0x22c0524087830e 0x1dae10d831e824f))) (q (q (w 0x5aa62ac1df0541 0x1dbc24f84990292 0x1f7442788370f9a 0x12041c184bd0fb2) (w 0x1f662e586028293 0xa823eecb0917cd 0x20cc35b484f9756 0x316e2e586049757)) (q (w 0x18c43844c5d8752 0x318623c83f298bf 0x30225e8cbd10945 0x30642ef4c098902) (w 0x2fcc090868b0eca 0x2f044454bf3830a 0x45400681109833 0x6a453283668223)))))) (q (q (q (q (q (w 0x3400280ea822b 0x31965f4870298c7 0x12ba407c837101d 0x9243184c678a86) (w 0xc4c181821e98d3 0x31b606a8be698d7 0x300a637c5cf0c19 0x1ea43b94c038902)) (q (w 0x31c627886c28ee7 0x22ba639c3bf18c1 0x18c263ac97b05ea 0x31de387870b0cbe) (w 0x31e650582f51181 0x31ee185826f06d1 0x1c2a63ec69b0bd9 0x31fe318821f0682))) (q (q (w 0x311434f862b0de5 0x31161878363053e 0x1c3638686930e1d 0x1c3e470810312e5) (w 0x32064e683831405 0x19a2641c5751445 0xddc1e646698c5a 0xf261bb83c8879b)) (q (w 0xf1a2e8c37b0ba1 0xdd41d043c786ee 0xe761ba839c8743 0x136a1cfc375073d) (w 0x7040fd44db89ca 0xf2e1bb83ca83f7 0x78a325c62b0c95 0x6fc0f041e3837e)))) (q (q (q (w 0x7960df81e483c3 0x2d8a581c62d1605 0xb941464b638d5a 0xae356802a851b) (w 0x31c256ec1bf15b9 0x188c31d4c858e66 0x18e631186388c77 0x7c20f7c1b903dd)) (q (w 0x6ec14241f18372 0xe361b6838c850b 0xeca1d8c36f0761 0x6dc0e743b386de) (w 0x73e3128654836f 0x1732329c6250ca5 0x18457f45cd8c4e 0x317630d8c5c8cab))) (q (q (w 0x2f825c5c0f51715 0x9ac58b4be18632 0x86610c8646962f 0x30c2323c21d1815) (w 0x69c6174c0b8e4a 0x291e2058a46985f 0x30b2607c625181d 0x6fc56a4c2d834e)) (q (w 0x23e008808e95ab 0xa5f9c0cd17e5 0x1cfc00147498e92 0xe3a380028e7f) (w 0x2c201dc7570075 0x1dfc10940b18eb2 0x84e3c082128e8f 0xa123abc78b0509))))) (q (q (q (q (w 0x1e3c14247598f1a 0x1dfe3dd83fc850b 0xff23c0c7bd07f9 0x1f0c1fe478b8f82) (w 0xff63e283fc8f1b 0x141220ec7c70839 0x1fa4282478f8fca 0x14163f385048f77)) (q (w 0x17323dec7fb0b99 0x1ff42e647c18ffe 0x1f0e41486908b9b 0x1a423e2c82b0d21) (w 0x211420e4691905a 0x1e3e422878e883b 0x1f123e1c8450f85 0x1fdc3b247c5906e))) (q (q (w 0x1dc63fb87708ecb 0x1eea01dc7f70075 0x1ea43b647bb8fee 0x2c63d480b08edb) (w 0x1dfa3a3c83d0e8d 0x20fc39f477f907a 0x84e41f82128e7f 0x1d723c0c83f0f01)) (q (w 0x20bc3ba475d905e 0x1de641787788eeb 0x1eb23cec82f0f39 0x20bc40a47a9905e) (w 0x1d5e41787568f5b 0xa3dec82f0f79 0x207c3c54003903e 0x1d263f687488f17)))) (q (q (q (w 0x1df23c6c7ed0f19 0x101400b477d8f4a 0xde61bc8016880b 0x5a1bac375002d) (w 0xddc00b436b86d6 0xdee1bd801686ef 0x5a200c401002d 0x26ac00b440b8816)) (q (w 0x1f1e4cd80168f4b 0x5a3f2c99f002d 0x26e400b47e79302 0x1fb64de80168fd3) (w 0x5a3fbc9a3002d 0x26bc00b47fb92ce 0x1ffe44780168ffb 0x5a40ac9a7002d))) (q (q (w 0x21b400b481f929a 0x5e45a80169053 0x103200ac0150819 0x2c206482b91fe) (w 0x46008840c8017 0x1742206c91b1055 0x70c14645d1838a 0xdae47e836a851b)) (q (w 0x1f021bdc1c506f5 0x6f42e647c1837a 0x1ef60de87bc8b9b 0x1f1a3d2c9130f49) (w 0x241c3f247c79206 0x1f9e47d87e68fcb 0x1fb23f4c9230fd1 0x242c3fb47ed924e))))))) (q (q (q (q (q (q (w 0x1fee47b87fa8fef 0x1ffa3fec9170ff9 0x243c40a47ff9106 0x207e479881e902b) (w 0x5a414c8611051 0x100c52340179152 0x20b630e8c389057 0x310a047c005011d)) (q (w 0x2c1bc482f8c36 0x291432e88378022 0x18cc2f6483d891e 0x160c41b483f8dd6) (w 0x12343158643107a 0x150c2578a4b091e 0x11e41c983f4906f 0x4400a89b4907b))) (q (q (w 0xa82422ca110016 0x251a430c1d70512 0x2562436c2c30592 0x1d0a447c94f0752) (w 0x12f426084890756 0x1d422e841c916b 0x107631a85330702 0x11764b8861f12d1)) (q (w 0x23fe4ea861f137d 0x255a483c4690b7d 0x5b248dc94f0c3e 0x5b4044816b184e) (w 0x25361168c688113 0x12ca4b3c33d06cd 0x193437f498186fa 0x267e017829c9337)))) (q (q (q (w 0x87c323c647050e 0xda41b18be1048e 0x120c59e49a3988a 0x33425149a7890a) (w 0x14940668a989357 0x26e65d383dc935f 0x1a2c15281c70bbd 0x26f625184990182)) (q (w 0x2b62523ca95145a 0x292e37c86f5045e 0x268a56cc6d10e15 0x191c14f49a3861e) (w 0x98410f4647850e 0x3bc3a1426184da 0x9b6190835e81df 0x136257ac55d15e9))) (q (q (w 0x157c2d44ba78d3a 0x309e01880ea8abf 0x2fa618c28705d1 0xa2461cc4930216) (w 0x22ba621c0db025a 0x16a2634c8670356 0x157457a8c87950a 0x15742d44c898a2a)) (q (w 0x2342646c5151917 0x157a647c97d067e 0x28ac24e455f8a2a 0x1fc43f78a9514a2) (w 0x161c4224c918b52 0x32562ea88269927 0x322a64bc6d50de9 0x10a40414c8b8a32))))) (q (q (q (q (w 0xcc42b587028107 0x37c073836a9933 0x327607284ae9937 0x28ca64fc42b0de9) (w 0x15345534ca1876a 0x329607384ae9947 0x329e2c785891089 0x1bf2654c0c30e91)) (q (w 0x1dc053485590aa 0x1dc03280a69957 0x32b638c8ad880cb 0xd92657c5130939) (w 0x1ec04f4cb1867e 0x3dc077407b8116 0x1c6419f8ad8813f 0x3de0868aac81df))) (q (q (w 0xbf2556c5230b5d 0x18a437142fd8f3e 0x39427084ae8f3f 0x32ce36586e695b3) (w 0x4344da4cb585e2 0xdb424c4cb78216 0x1c645554cb986e2 0x32f6326867e9977)) (q (w 0x188c3bf88170c75 0x32c63918cb0997f 0x1dfe231877f0f91 0x1e0a3e4c7151671) (w 0x2d023abc2d70eae 0x33060e0862d049e 0xb9a3cfc6230f3d 0x32ca661c6350712)))) (q (q (q (w 0x68c6584cc585da 0x331e01c86049963 0x12742518389134d 0x10f43004cc99972) (w 0x231a666c4391997 0x331a667c30f061a 0x195c3404cc7806e 0x334e2e585da99a3)) (q (w 0x33564bd872f12c5 0x1bd266bc64514c9 0x336618782a30d3e 0x336e31486250df9) (w 0x284c4c78a7f1429 0x106e20d85da99bb 0x183266fc6570e19 0x172c6634ce18776))) (q (q (w 0x339624584b299c7 0x1bc2673c47b07dd 0x10dc37e4ce98c66 0x2b62675c5670b5a) (w 0x2eec3724ad98916 0x33b601983749777 0x78a677c46107b9 0x15ac61e4cf18c8a)) (q (w 0x33d607387e899e7 0x33de35886570c29 0x12ca093c1a7024d 0x33b267cc48b01ca) (w 0x10541734ced837e 0x9e44334cfb8822 0x188c31385da99fb 0x340636786fe99ff)))))) (q (q (q (q (q (w 0x340e25884250aad 0x341618c86451555 0xd92683c01506ed 0xcfc0d18c7704de) (w 0x206431c4d098e46 0x208c3294d0b8f1a 0x343e3d482009a1b 0x1a0a3c8c2f30f21)) (q (w 0x341266bc36519ae 0x443fb4d118e2a 0x27a64f480150016 0x2cce2d68b3307b9) (w 0x16ba689c48b09b9 0x120c24c4b35966a 0x1c8c19c8c769a2b 0x98c19c8c5e9a2f))) (q (q (w 0xf6262fc72304de 0x18cc65e4d19870e 0x1b8c5fb85da9a37 0x335a5fbc6350822) (w 0x1cbc13c847b034e 0x3476197878499af 0x347e175832106c1 0x348623384711089)) (q (w 0x12bc2588425073d 0x349600380df1a47 0x1b8a693c6d50de5 0x34ae24c8d298bb2) (w 0x288a696ca951476 0x196c30a4c87990e 0x1ab436084cb1a5f 0x2d0432286f28997)))) (q (q (q (w 0x12c0874d31843e 0x287a699c4d709a6 0x34de2b58d358d8e 0x183a69cc01119d9) (w 0x1c6c32b87070d36 0x1c1c34d860c9a77 0x1c6c69d86570002 0x34f61a18c769a77)) (q (w 0x34fe2b3855d0f19 0x35062b3855d0401 0x350e29280cd1921 0x351624584e3095d) (w 0x351e393831b15bd 0x30b45cf82530f7d 0x16a2616c1a7185e 0x117c2d74d498a46))) (q (q (w 0x98c10f4d4b8a42 0x1184599426f84de 0x70c0df829c9a9b 0x341668283389a9f) (w 0xd826a8c15d01d5 0x1a843094d5384de 0x148c4bd4d5589ba 0x291c17588429aaf)) (q (w 0x356e18682a49ab3 0x23ac4538bdd10bd 0xda2465c8e51196 0xc346a748e584f2) (w 0xef468348a99152 0x37c1bb4bdd876a 0x35762458a5a9a0f 0x17e02f847b07e5))))) (q (q (q (q (w 0xfaa2e8c62f0ba1 0xfaa317c3f30052 0x37c2584d5f8742 0x2a5e54b849c9ac3) (w 0x267c14f4d638b52 0x359601f83ec933f 0x22ba6b3c64d0fb1 0x35a6289852515ae)) (q (w 0x1bf26b5c49306f1 0x2d9a542c5a9150a 0x197c3844d6d8cba 0x190c2a68a4c9adf) (w 0x197c1a18708949b 0x39418b829e8687 0x35ce07988da9ae3 0x1bcc4cf8cf10539))) (q (q (w 0x33ba678c6930d32 0x3345f34cef80b6 0x35de1d38cca9aeb 0x35e61c086350bb5) (w 0xe7a6bdccb91339 0x33342d64d7d884e 0x20243ea8498999b 0x2fdc2ed86871aff)) (q (w 0x28a25fbc4110c6a 0x28ec54a86350712 0x10dc21986009453 0x1f9a666cccd1b03) (w 0x294053808b00ee 0x17403187e69b07 0x361e40d81ce9b0b 0x8e05280230145)))) (q (q (q (w 0x82a2b4c5690b59 0x161c2694d8983ce 0x363611381b69b17 0x363e1c580cf0945) (w 0x1ada41ac6871069 0x364e3f98d9195e2 0x11241e44d958b52 0x366639a86c29b2f)) (q (w 0xea44988d9b89de 0x13bc3614d9d8982 0x368623085ac9b3f 0x6645eb4da38336) (w 0x369e23285c69b4b 0xd226d4c7290d7d 0x2bea1a3c3470436 0x111c1e643498e3a))) (q (q (w 0x36b62408af29b57 0x87c31e82e30de5 0xc3c1b4824717c2 0x2512171c8ef127e) (w 0x1cc46224daf9662 0x15d42988c029b63 0x36d639686f09b67 0x187435b4db78c7a)) (q (w 0x36ee31e86f09b73 0xb8e4d182e306c5 0x2eaa4d1c6c31281 0x1afa5d5c3831ab2) (w 0x1a2c2504dbd8e66 0x1cdc36144a18d0a 0x1abc32b8c5e9b7f 0x37061c183d898bf))))))))) (q (q (q (q (q (q (q (q (w 0x181257dc71f15f5 0x12ec260868b055e 0x12f26e1ca351016 0x37162d487ef146a) (w 0x32ea6e3c6330bb5 0x197c63583610cde 0x10c4428466f8e8a 0x14ac17c8a230d8e)) (q (w 0x372638c87448863 0x24d41ae84811b89 0x373639586be9b97 0x1afa6e7ca35144d) (w 0xab43804dd18e4e 0x374e51a8a51097a 0x1f3437382950939 0x148c3638dd31082))) (q (q (w 0x1aa46e542958902 0x111c1e44dcb8d5a 0x1ab4360444789ae 0x37566c98bd69ba7) (w 0x375e63d833906c5 0x24ea6ecc103144d 0x16ba6edc9310c3a 0x1a1c6e24d939b26)) (q (w 0x17aa6efca1f1bbb 0x1eac1c64de1989e 0x28f4375438d8e76 0xa8442781e28dd7) (w 0xe0c6148a1c8f57 0x30466088a1c947b 0x17a2614c1831b29 0x1af20eec64103ba)))) (q (q (q (w 0x37964a08de38d52 0x183a6f3c6930d79 0x3652000c60d0002 0x173c2f44de98a26) (w 0x2eae30f8baa9bd7 0x179a6f6c71b0d79 0xbd45524def8b9e 0x37ce24584d89be3)) (q (w 0x19ba5dfcbbf1109 0x114c33f4df59a0a 0xe0c4d54df78c66 0x37e6162892a9357) (w 0x37966f28dfb910a 0x24a46fec2bd1255 0x250438f8de49bff 0x2efc4968de59bf6))) (q (q (w 0x380e38f86bc9c03 0x38163548bbf125a 0x2502701c6a91c05 0x9845b54df99bf2) (w 0x1aa46f642618602 0x381e1878dfe8603 0x221218ec31d0b51 0x36744994e099bf2)) (q (w 0x372c32989351b3b 0x18e435e83f70d5a 0x16a43f78a350e6a 0x1aac2e7800087ef) (w 0x191c5c98d529b97 0xb3c15683f70ba6 0x1d1c3cd881b102e 0x288c19082430426))))) (q (q (q (q (w 0x24f4476893f150a 0x1ad45df892d11de 0xbac2d487ef14a2 0x1b1c50f8a410452) (w 0x38244948e01128a 0x1fbc5288a2305a6 0x25143638a1f0b52 0x84e4428dfd1c02)) (q (w 0x24d449580fb0979 0x12046ce42cf8d5a 0x24d4495893b01f6 0x221435686ab059e) (w 0x3ec49542cf946a 0x1cac16786bc87ef 0x16a43f782131286 0x84e7048bbf125a))) (q (q (w 0x1d2a3cdc227197d 0xff445a80f101f2 0xb3c5e948b58402 0xb3e7048bbf125a) (w 0x2e4e2608a8f0c01 0x3ec30d85cb0752 0x1934355892b1276 0x9e439a86810d7a)) (q (w 0x16b46d1845310c6 0x24b444282cf0fde 0x250a167ce09177e 0xac49985231792) (w 0x24b416789350d5a 0xb3e1098e09177e 0xaf449480e51461 0x22ac35e86991256)))) (q (q (q (w 0x2214291852b1266 0x24b470482130e6a 0x298c5e34d53977e 0x354c4a18a638c7a) (w 0x24b416789390e6a 0x84c2898e09177e 0x354e15e8928859f 0x22143498e070de9)) (q (w 0x38245df892d0d7a 0x24ca6cec2130a26 0x36744a185231b3e 0xb3c49882131c12) (w 0x38245df892d0e6a 0xb3e27486c08427 0x1cd4130c261185d 0x66c43181951156))) (q (q (w 0x2214109818b119a 0x2efc496893f11de 0xe0c57142139c12 0x36765e08884977f) (w 0x36726fec26306c1 0x84c1ae86ad17a6 0x1c7c38542139c0a 0x22141098df886bb)) (q (w 0x2b4e26f8ad28427 0x2e6e51a880b1735 0x1cdc6cec4ed0d85 0x84c49b8dfb1282) (w 0x24d460488849c03 0x84c49b8737157e 0x16c1fb81209813 0x13c443189310322)))))) (q (q (q (q (q (w 0x30244a283491816 0x120424e87d70ece 0x38044998531019a 0x250439b8abf126a) (w 0xc3c45589431bf6 0x23bc49f82eb061a 0xfde1098937110a 0x2f841a581a906d1)) (q (w 0x482604c215042e 0x218c455805b019a 0x22140c181b1035e 0xb8c431c213126e) (w 0x15d451387e30ece 0x24fc6048a65119a 0x13c449883f711de 0x24d407d8de5128a))) (q (q (w 0x84c49b8737157e 0x15d46e742e3910a 0x6a443188cd0ec2 0x36ba431c213126e) (w 0x307c46648ab9bca 0xd8c17189431156 0x23bc49f80fb10c6 0x13c449883f7110a)) (q (w 0x24dc39b8abf126a 0x24ac6f289450426 0x3d42ba8c0285c7 0x22141718df887ef) (w 0x1cdc6fc42e39266 0x84c49b888510c7 0x24ac16289a29157 0xb8e17188ab110a)))) (q (q (q (w 0xb8c1098d9d126d 0x221449582c51282 0x22ae2a186f885c7 0xb8a466c4790d05) (w 0x84c49b888510c6 0xb8e5f486fe8427 0x12fa431cc1b093d 0x28d43db83d90236)) (q (w 0x120424f87cd0fa6 0x22141098dfe8237 0x128a109c8851782 0x121c6e249a38706) (w 0x2fa628b855b157f 0x2b72604c0fb097d 0x2b761b4836305c2 0x12ba605c5cf0d4d))) (q (q (w 0x5aa6d7c4ad0062 0x15ac42c87730662 0x6542d74dcf9472 0x37e63568bd29bcb) (w 0x25fc6fdc2c11119 0x38064b28df91bff 0x37e44bf82c112c9 0x381e160897e9c0b)) (q (w 0x32e2704c2bd1295 0x37347034e0b8a46 0x125c2798e0b136e 0xdc460487db152a) (w 0x38362d089a106de 0xa9414f828919d9 0x1c430839e9c1f 0x22cc09888d49c23))))) (q (q (q (q (w 0x38561878e089c27 0x83270bce0f0965 0x96c1b58ced0052 0x25fc49787bf1c22) (w 0x326c2598e170582 0x38344ce82bd1296 0x143420189b111fa 0x326c2574e0d8a12)) (q (w 0x2f147094e1989da 0x36a44dd89b71826 0x215c3ed8a950692 0xdbc1b88c09047a) (w 0x114c39985c49827 0x384e1b6836f07ae 0xdc470dc11f093d 0x142470c899d06da))) (q (q (w 0x16f435e4e1d8a1a 0x26746098e1d1c26 0x1424285850d1c32 0x1f7c3db87db152a) (w 0x26941b783711812 0x26844cc8e0d1c12 0xb046df897e8b7b 0x13bc6d74c1389e2)) (q (w 0x33429284a29b7f 0x384e05a836a9c1b 0x14342778dbf095e 0x1cac7034dbf8a12) (w 0x386456b8e089c33 0x382c70689b71166 0x1f6c54a8dbf133a 0x16f460989a51812)))) (q (q (q (w 0x143c1b6837106de 0x26ea287c9a10a12 0x143c44645bd8e36 0x252a287c9651c02) (w 0xdbc6044c138576 0x158c6d24e1986e2 0xa847088cec9b4b 0x24bc4a58c9b0966)) (q (w 0x36fc4468699057a 0x1426284850d0806 0xdb41b880cd093d 0x252c0708a308a1b) (w 0x22cc099836b057a 0x38643ed8a950a1a 0x14c465c413392fe 0x36fe3958ace8a1b))) (q (q (w 0x14244ce81331119 0x268428786991bf6 0x1c32099c9651c02 0x6246e245098cbe) (w 0x16fa287c1030aca 0x2682700c47909ca 0xe5425a4e119812 0xb144d94e1d81c6)) (q (w 0x22344b281331c3f 0x198c1db860c8267 0x75c1524e218d5e 0x1abc32b87069c47) (w 0x33863598ce09c4b 0xdaa713c5830e19 0x38a623480150016 0x4fa715c1d5125d))))))) (q (q (q (q (q (q (w 0x1362716c2dd061a 0x8d40f04e2f8d66 0x38ce18a86f89c63 0x38a271ac3150de9) (w 0x2b741524e2988e6 0x4f412d811495bb 0xb74186830b0f7e 0x2b764d888fd15ba)) (q (w 0xa9414481d506d5 0x38ac1b54e37853e 0x38e61c984b09c57 0x190c6afc62f1abd) (w 0x38ee466847909ca 0x1b4471ec3130de5 0x38c1b54e3f8c92 0xb144464e41816a))) (q (q (w 0x252a722c9651c87 0x4fc16e82bb133e 0xc6c4cf4e4792fe 0x304e723897f1826) (w 0xdaa1a1c6d10685 0x304e4b281331826 0x24ba723c7291601 0xb9409f831b1442)) (q (w 0xdac0998c13051a 0x5045b6892e851b 0xda41b182e1048e 0x1cac4d888fd02aa) (w 0x91c5254b6d862a 0x5040d18b6b06c6 0x23f45b686f50daa 0x4cc18a872b1362)))) (q (q (q (w 0x50672289b3051a 0x2232146c46b0b8d 0xb744cf894b057a 0xdac0a0813f05ca) (w 0x382209fc13312ca 0x2ec05a888d053e 0x1ab427184d68283 0xdae3548ae885cb)) (q (w 0x22341608e1512fd 0x4fe4b2813f0282 0x340a0a0c4250961 0x2ba62458d4509c6) (w 0x12ba0a0c141095d 0x196c33e4b6d9a06 0x18cc30d8453135a 0x26642f085df07ae))) (q (q (w 0xa844d484ef038e 0x218412d811f16da 0x1efc0a680bd0176 0x1edc71b82eb1c5a) (w 0x1f6c3ef876d145a 0x2ba44d08c090fc6 0x25fc497894b1936 0xdbc0ca82c1057a)) (q (w 0xdb41b889b111fa 0x22cc295812306e6 0x2ee44689b7134a 0x382205ec6970d81) (w 0x12bc0ac892f1c6e 0x2ec4468e41017a 0x4cc72289b3027e 0x380c4dd40bd92ca))))) (q (q (q (q (w 0x56613e87c30d8e 0xdcc4978e371296 0xdbc1b88c090fb6 0x562574c9a1111a) (w 0xdc460487db06e6 0x252c4d0888d06de 0x138c7038ae9061a 0x39044db888d017a)) (q (w 0x39144d9813f0176 0x37b205dc9650266 0x267c70940bd8d5a 0x1b9c4a582eb053e) (w 0x209c424827b04fa 0xdc470587cd0faa 0x26ec363852306e6 0x259472289b3017a))) (q (q (w 0x267409f89b7134a 0x16a205ec9a10176 0xc044dd41598316 0x39144d9836f14f2) (w 0x269470587cd146a 0x2ec4ce813f136e 0x26c471440bb817a 0x2ba607d84c2817b)) (q (w 0x2682609c4e71c21 0x326e36086ad1c32 0x304e1b8836f1825 0x2ba61b8836f15d1) (w 0x2ba435d86ad1341 0x30456e4ae99826 0x16cc4ce892f093e 0x2ac44bf86c309da)))) (q (q (q (w 0x1f6c11e8a9510ae 0x1ccc15e894b15d2 0x16ce1b683710ab2 0x22cc28981af0b89) (w 0x2f44ce850d1972 0x2f639b86c309da 0xdcc1b8827d0d21 0x2f44bf4add8d8e)) (q (w 0x215c3ed8a951562 0x38ac15040bd847a 0x235445980c1025a 0x26742ba850d093e) (w 0x209427384ed1342 0xdb41b887c304f6 0x1f6c54a86c706e6 0x2f411e8add1296))) (q (q (w 0x304c64d40bd8b66 0x4cc09f89b7017a 0x39144d980bb111a 0x1c746f140bd92ca) (w 0x2ec05e89bb0267 0x135a05dce451366 0x1352025c4d30096 0x1af205ec10d0786)) (q (w 0x1436393813f8d5a 0x1ab424584e30095 0x26a430d85de8b67 0xbac14e81c703ae) (w 0x209c373894b04f6 0x1c6c4dd86c715ba 0xdcc1b683710d7a 0x21243e988070a46)))))) (q (q (q (q (q (w 0x382c3e6892f0faa 0x13a44d2899d1332 0x1ab46e984e709c6 0x9ec28689b684f7) (w 0x7dc497427b92ca 0x137256ec6130e3b 0x23542ac8ae9821a 0x34b44288a390dfa)) (q (w 0x304e36383710a46 0x1ab464dc4e71b79 0x142c0ba859a9a07 0x1ab427185b309b2) (w 0x34b4609899c9a5b 0x19644dd8d03134a 0x33dc35089a90c9a 0x1c743098bf10c2a))) (q (q (w 0xf14356850d136e 0x22340ce8dce8e3b 0x26ec4db897f11aa 0x1c9c39a80ed02ea) (w 0x1aec26c8a910096 0x5d635086ad0246 0x62c6e78bc7136d 0x1ab4076810d11aa)) (q (w 0x21ac0cd8d4c91ab 0x5dc027805100ba 0x13742ac850b0b36 0x33dc32c89bb11aa) (w 0x266449781f70c2a 0xdb40ba84e9111a 0x1a841e286ad0246 0x5d63568c9b134a)))) (q (q (q (w 0x2b720bbc63d0bd1 0x26b41e2871d02ea 0x1ab405d896504f6 0x9ee558897e82eb) (w 0xdb41b880d1093d 0x1cd413d89b68a17 0x2d2411e88570e4e 0x16f41b8836f0ac6)) (q (w 0x5d440189a104f7 0x1cdc6ff459b92ca 0x2594401859b134a 0x75c41789a88b37) (w 0x1af434c82a1038e 0xdb41b8849f0182 0x142c4a5892f01f6 0x267470c87db152a))) (q (q (w 0x2664399888d09da 0x269441289a509e2 0x18f4321839e8b7b 0x26842de89ac8e3b) (w 0x16f64b281750b36 0x1a6456b8157053d 0x22cc18d86bd0d26 0x142c70689b71296)) (q (w 0x30243ed8a951c16 0x1b0c277888d133a 0x26841b6837106de 0x55e2de896502ea) (w 0xdbc5a48de31375 0x9dc34048d586e2 0x1184326886b15bb 0xdbc1ea860108a6))))) (q (q (q (q (w 0x181a5f8c37306da 0x174340864d1b12 0x114c230886b04ee 0x1f7c408837306de) (w 0x2b9c4dd460791aa 0x21ac4bf819f0602 0x25fa435c27704ea 0xb7417082bb06c2)) (q (w 0x75c0e9821f1296 0x23f4105820d03e6 0x21ac30d89a91362 0x2fc430383d700a2) (w 0x28d43db88110fde 0x266449788d50fbe 0x2ec1b6836f02ae 0x26b44b281751342))) (q (q (w 0x2ac205dc5bd0b36 0x9ec05d41578ac6 0x25940ba89a10b7a 0x122c2708ca28177) (w 0x2ec72189b282eb 0x119c1fa40bb92ca 0x166e34e86f485c3 0x16f6349869d0095)) (q (w 0x3da303c27d0f85 0xc34711486b8b02 0x23f6186816091ab 0x3344a588b3035e) (w 0x127c28585130182 0x26741b683711af6 0x2b9e13a86829363 0x12ba609c30f156d)))) (q (q (q (w 0x92c1b34c9b891e 0x349a651c25f040e 0x91c33f4cf78c7a 0x34b62e785ea9a4f) (w 0x2b3a57bc57915ed 0xeec30a4d458e62 0x20944d94d4d8d66 0x12440254d7b9c8a)) (q (w 0x2ec4d88e069b13 0xdc460487db152a 0x259427389a106de 0x26cc6bd84ed111a) (w 0x13a435f40bb9c8a 0x29d470c46bf8d5a 0x26c64ce888d1c16 0x26c26bdc4e91ba5))) (q (q (w 0x2ec4d2896509de 0x1b0a4d8cd7b1342 0x37ec4b24dbd8e4e 0x374c5e9897e9ba7) (w 0x1cd44d886c29bc7 0x126a4d8cdd312fe 0xc3414f85130182 0x38344a588b31b7e)) (q (w 0x1a4c34c899d0a16 0x26dc6de8de309de 0x38643ed8a951362 0x2ec4d2896506da) (w 0x374c4bf8d7b1342 0x158c50e449b911a 0x252e27986c28a17 0x12a415049b1892e)))))))) (q (q (q (q (q (q (q (w 0x75c6f1c5eb1ba7 0x2fc430d89a91bf7 0x1a6435586c3135a 0x29a4d4c6bd0d2a) (w 0x38224d6c47700fa 0x12dc4d8899d1352 0x1f7c40887b704f6 0x126c4cc888d1c32)) (q (w 0x24bc4b280bb134a 0x2ec70289a08177 0x119c34040bb911a 0x1a0c222867a84f7) (w 0xd0e38a83428937 0x387a497c1e7040d 0x19ea05dc9650176 0x7cc10549658cc2))) (q (q (w 0x267622183ec9333 0x134a4d2c5650b51 0x2ec44649a98792 0x148c58484988177) (w 0x26c630f86b6911b 0x179a584c49109ad 0x38c42f34bf18d42 0xfd26ffc6a10bd6)) (q (w 0x1cb455c4e0588f2 0x382612081ce9c0f 0x33a62ed851319d1 0x12b2705c2930f85) (w 0x12a42f54e118a86 0x384e18688b28953 0xfac31784270741 0xffc2348d6c8c5f)))) (q (q (q (w 0x543f24d6d8e42 0x27664ec80110016 0x35aa1a0c3411861 0x1acc26a84d7078a) (w 0x75c143829c9863 0x38561d68a789ad7 0x82a559c25b1565 0xf3270cc1f504be)) (q (w 0xfac1fa84490086 0xc425583a09c3f 0x38ae357860c9c53 0x183c30886b3078d) (w 0xcac1978abc9c5b 0x148c3638a409c63 0x390601981e09c6f 0x75c1ed861b1315))) (q (q (w 0x3043ef82a10f6e 0x4842608b971832 0x3ec02d84610752 0x22c2721c19b12c6) (w 0x3342d58e458636 0x2f544584e498182 0x13c44c485ab0636 0x392e27489870902)) (q (w 0xa6c10682450411 0x32bc37a4e4d9682 0x2f340288120995f 0x392c657831b1c9a) (w 0x1f8c3ed8767152a 0x265c7248563144e 0x1aa435c8b971832 0x26244c888fb0d26))))) (q (q (q (q (w 0x13a44c3848109e2 0x181412081ee9833 0x12044c34caf8c02 0x264c1e784e914d6) (w 0x148c3638a849c93 0x39361638ac29c97 0x32606480d70e95 0x1ffa06bc5231085)) (q (w 0x227c0058011002a 0x123c06f874c9087 0x14dc2488af69c9f 0x1194237801095ef) (w 0x8dc16c821e9ca3 0x812729c6f50de2 0x362a72ac02f004a 0x1b9a6c5c6b10922))) (q (q (w 0x6342d642f785ee 0x15045534e5788c2 0x1a4411e8a26954f 0x6f40dd84810ac6) (w 0x20be240882e9cb3 0xea462e8a8f0981 0x14ac17a8a1e9cb7 0x397e2b585a89cbb)) (q (w 0xa826aec4e11ab9 0xb1448e4e618d4a 0x398e44088f50e52 0x399644082c511e9) (w 0x120419083a90b45 0x3ec48283631202 0x245427685b709e2 0x1aac3618acf1212)))) (q (q (q (w 0xc3c35e86930d5a 0x220447a81bb0372 0x398e732891d1cc6 0x23d473182c111f1) (w 0x158c72d4e639102 0x1aa43558925122a 0x39a635e8e678372 0x1a5434c8de309e5)) (q (w 0x24440eb86bd0d86 0x23d425b80fb1cd2 0x378e731890d079e 0x4fe6f1813f1211) (w 0x3064190830f1591 0x1f8c3cc82b90582 0x24942408563097a 0x2424354890501f6))) (q (q (w 0x1b0c35f86bd09de 0x6ec0dc813f1202 0x4fe731890d11ea 0x22020dcc1d702ed) (w 0x38e209fc8ed027e 0x1d1260cc48b09c2 0x22023a2c6570d5e 0x399448e4de3858a)) (q (w 0x398e393813f827e 0x2474161872f11f1 0x4fe09f88f51cc6 0xe72632cc650c05) (w 0x39960148e63884e 0x23d4734c2c11101 0x39b60608b749cd7 0x39be7358df911f1)))))) (q (q (q (q (q (w 0x12043e187db1811 0x13b449289050d8e 0x1af436188810d52 0x248447a81bd0376) (w 0x24041d48737027e 0x24245f78915190a 0x39a447c41bb9cde 0x6ee47a81bb037b)) (q (w 0x245636385630df9 0x220436380fb1cb1 0x367c3548905124a 0x39ac47c87350d7a) (w 0x242409f892111ea 0x4fe0dd890d1cde 0x13cc7338dfb1221 0x242409f890101f6))) (q (q (w 0x1a6434a86c31cde 0x243439a88ed0d7a 0x6f444088f50376 0x14ac2d7413f91ea) (w 0x6f62918a4e8377 0x34ba476c4610b5d 0x3b426e48f983ea 0x18442208e2c9203)) (q (w 0x4fc6f1891c920b 0x195c5bf413f91ea 0xbfc6b549098e46 0x1efc19c8c14921b) (w 0xf1a488cdd718f6 0x269248ec60f0892 0x197413d49218316 0x4fc15e88f084f7)))) (q (q (q (w 0x1bd209fc8f51102 0x1ca46ce48818a96 0x23d632f8c6a91e3 0x172212ec25d17c9) (w 0x2d22492c47909d6 0x269667584330d0e 0x19ec34184450cd1 0x2f96019839c949f)) (q (w 0x305632184730d05 0x171a675c3151881 0xc5456f4d2f88fa 0x10a6214839e95bf) (w 0x17325c8c64d1721 0xdcc3de45cd86e6 0x1f061b987c08f7b 0xb926ebc4251c51))) (q (q (w 0x139443542e58916 0x378e38c8e3e90d7 0x37b23a2c7150e89 0x1cbc56f4dfb8d5e) (w 0x20f6275883c95bf 0x34ea62dc61918b5 0x1aac0004d3b8d5e 0xd76354835c8003)) (q (w 0x20aa531c72714c5 0x14b4514482b8a76 0x10262048d6c9453 0x20da56ac71915a9) (w 0x1c8c48848378e42 0x34163918d049223 0x26ba14ac5630529 0x6846c149af832a))))) (q (q (q (q (w 0x2fde2968bf69adb 0x37d26a1c1951a85 0x1c643374d838e46 0x37d63968e3a8cdf) (w 0x16662cc84070b39 0x167630886950c29 0x330a308c48f1a49 0x104c67d46158a5a)) (q (w 0x250403089b49987 0x140068d5099f7 0x145429083fc9a4b 0x4fc0658ca89aa3) (w 0x32a600a8d388197 0x39418d8c3315ad 0x382c24f4d398aa2 0x1e0c60787bc9c53))) (q (q (w 0x1bf4114824305a6 0x215c3cf86e31446 0x8f451d87c30f1e 0x3fc0568a270fb6) (w 0x4fc24080bb0506 0x90c1698782815b 0x1b8c51186fd0452 0x8f451d88570f3e)) (q (w 0xeac08284bf0fb6 0x2ec3ad875d0e76 0xb4c68e475d827e 0x1e7c3718a230452) (w 0x1f6c11e8a3b10ae 0x8a43c147bd827e 0x21444208cdb0dc6 0xb4c19787c3104e)))) (q (q (q (w 0x1eea68ec13f0566 0xa441fe80d9028e 0x215c51d87c30f3e 0x1f0468e870110a2) (w 0x1ef425d83a50752 0x3ec3a187490e96 0x4fc3ae80bb020a 0x1d1c40b8638828f)) (q (w 0x288c11482d3065e 0x28ec42b879f0dc6 0x51c51387db047a 0xe141c18481015a) (w 0x209a056c13f06fe 0x3fc159874b0f82 0x12f451183ab0752 0x2ec51a8a510976))) (q (q (w 0x2b424e4147827e 0x51c42087cd0dce 0x2b62408383070a 0xcbc11487871a19) (w 0x1b9c1d283a905a6 0x288c37e8cdb0dc6 0x28d452888490976 0x2b424c87cd0faa)) (q (w 0xe32056c13f0902 0xd0c63f4147827e 0x265c46986a91a22 0x23ec2ac85630aca) (w 0x3ec60143439322 0x2b5a1c6c9631116 0x1494458875d9bce 0x26241a1838d0a26))))))) (q (q (q (q (q (q (w 0x29ac274898709e2 0x2b5a3cfc6b5079e 0x2f1a3ddc6d30a7e 0x1c9c3ae47bd8d26) (w 0x3041a1838c8ebb 0x1af435685ab130e 0x26244c2831b0e4e 0x1d74289854b0aa2)) (q (w 0x1d7621386f8871b 0x31744c547c1873e 0x82c10681e703ae 0x2e063268b809a23) (w 0x172c30d8b9307b6 0x361406f88611316 0x21a413b8d1100a2 0x1d9c3db88111c86))) (q (q (w 0xea426087e30fbe 0x1a643558983131a 0x3ec49686bd1b3e 0x2d8c4c489870686) (w 0x222c393896311e2 0x2a540dc8c068687 0xea42408c090fb6 0x1e7c4c689871306)) (q (w 0x1b0c34a86ab0d5a 0x33439389630d7a 0xe344588343130a 0x2f921a1c92d1116) (w 0x298c2f385e9084a 0x3c425f438d8c7a 0x13da3cfc3a90912 0x17162e185c508f2)))) (q (q (q (w 0x18025f2c0fb1731 0x34462e58c078752 0x12ec1ea847f1301 0x20e43dc8831146a) (w 0x191418c86f89303 0x11e427585be8633 0x3c41d68b3c9a3b 0x2cf609f8a270976)) (q (w 0x15de3c087eb0aed 0x341a3f5c3a9097d 0xf7c2574d0781ce 0x13721efcd070966) (w 0x12626c2c6b10922 0x28ec54a852d0832 0x1b9c01087908833 0x28ec54a849d0932))) (q (q (w 0x1d6c06c4791827e 0x364a06cc13f0e76 0x1cee2958461032e 0x1d6e2b5856513dd) (w 0x1d6c46d856311d5 0x15d41988b108eb7 0xcc461e4b118206 0x65c4534e2d8aea)) (q (w 0x63442e485f90be 0x36242fc85f0312 0x38ee07d80ff020a 0x135271fc4df1c21) (w 0x1352721c049009a 0x2fea72cc03f0086 0x12f25fdc6b30776 0xeca733c0f50ade))))) (q (q (q (q (w 0x104c2d447af8f5e 0x1ab46e844138b5a 0xd1609f83449ba3 0x303a043c13f010d) (w 0x4fc0014c0f827e 0x1cfe09f873e8007 0x1d2a4d3c13f134d 0x4fc3a1474b827e)) (q (w 0x1d2609f87488e87 0x2223c2c13f0f09 0x4fc3c34089827e 0x1e0e09f87828f0f) (w 0x33223a3c13f0e8d 0x4fc55e4cc9827e 0x1d5e09f8756957b 0x22d204fc13f013d))) (q (q (w 0x4fc71848b5827e 0x32609f80c89c63 0x225209fc4530d05 0x25ca734c8a109c6) (w 0x39be3608e6b8d56 0x224a738c72713b9 0x18644b94e699cd2 0x1d243c24e7392e2)) (q (w 0x39a635a8e689ceb 0x39de4e6846110f1 0x19f273cc6690cf9 0x25f273dc2350456) (w 0x36a273ec6bd0d52 0x158c6484da989ce 0x156c28a8d629cff 0x2efe2e58bbe9d03)))) (q (q (q (w 0x3a0e35486ab1419 0x3a1632184710cf1 0xe43e1829101b1 0x840a585d50156) (w 0x1b9c37184bb144e 0x28ec597849d0932 0x24544288853152a 0x120405d86c71c96)) (q (w 0x1d2c1fe45d58ac6 0x2ac01c84331d0f 0x289c2d280210712 0x1fd424e84990976) (w 0x214c42b8a95165e 0x3a262b1848110a2 0x14fe2a9853f1085 0xa7461f82890ffd))) (q (q (w 0x30366028c0c8aa7 0x1a3414c85d70941 0x3a2e56488848943 0x1c64441889f1a0a) (w 0x62443f4e8d861e 0x11e431e86829d1f 0x1d76212875c9d23 0x1ffa47ac8f51b91)) (q (w 0x9c1034e9380ce 0x1a7c3784e958416 0x2e760e08b9c9d2f 0xf2426a4e998b3a) (w 0xe9425d4e9b9862 0x1cfc0834e9d8ae2 0x7dc1e28612820f 0x2ac06c473f8d66)))))) (q (q (q (q (q (w 0x15842ad82009d3f 0x3a8e1bf8e869d43 0xf1a49fc275127d 0x1ea41d943c78086) (w 0xf1457443b38402 0x2ba60818c3a8f53 0x2b20f8c24103e1 0x1bfa056c6c70ac6)) (q (w 0xb144bb4ea5981e 0x3a9e07d84c092ef 0xe723d7c74b0f5d 0x25dc5084ea98062) (w 0x28463578dc892ef 0x372601880b506ed 0x36428e852f0401 0x122c71f452f8e86))) (q (q (w 0x150c2458dae9c7f 0x89411485dc9d57 0x3ab6144829c844b 0x227a757c2431579) (w 0x24fe49f899116ba 0x28d45288a2b1439 0x2d761d48c109323 0x2d72608c6990539)) (q (w 0xf225aeca351016 0x1b1c3724eb1809a 0x18b449f867a9d67 0x832315c7350c56) (w 0x18ac5ec462d838e 0x1d243bd462b913e 0x1a2c603493f995e 0x214c597880f143a)))) (q (q (q (w 0x16925ecc563122a 0x2e941ea4eb58ac6 0x2dcc5b74ba58bb6 0x127a75cc6e31d6f) (w 0x18ac4bb4ebb8706 0x158c753462b913e 0x25de2918baa913f 0xf742ef80510c59)) (q (w 0x177c6c685da87bb 0x159c32786fc8c5b 0x160426f85c09b1b 0x146c68a4ea78a8a) (w 0x1d1c40b4d158706 0x3af61d78c5a902f 0x36b275fc4890e85 0x1d2a760cc3b022e))) (q (q (w 0x2c92761c0f101f2 0x148c6ca4b258a56 0x3b1e29085ae9d8b 0xf52764c7250e19) (w 0x7e2765c4350872 0x90c30141f981c6 0xa41ce423f847e 0x2a4e1c18a929d9b)) (q (w 0x12fa74fc0391d3d 0x3b3e761874b075e 0x106e1c4841b0931 0x18a41088759104d) (w 0x2cf41d68cca8423 0x332e21d8a9e8eb3 0x802768c5710976 0xc3a182110eb2))))) (q (q (q (q (w 0xe4058a350902 0x294225808b0799 0x18dc372421187de 0x1d661878e448897) (w 0x16aa722c2d70509 0x384c1524ed3861a 0x177c06080cd038e 0xdb41b9897f093e)) (q (w 0x17121b9ca2d152a 0x17160d787310a96 0x1b924bfc6c50df9 0x6bc46e46e58d96) (w 0xc9437f4e138346 0x25ec53f897c9dab 0xb4c12183349daf 0x3b6658d8a9f187a))) (q (q (w 0x31da142c7490509 0x112a63bcd090622 0x11e41f5444b85e6 0x3b6e2bd88429a13) (w 0x3b761c283a51d0d 0x3b7e187873106d1 0x221c4518e8d1149 0x1bd43c983629d1b)) (q (w 0x22bc38b8b008f27 0x209a38bc6d112de 0xff2580c6290c4e 0x1c0c380843b0d9a) (w 0x185e32d86169dc3 0x41a771c08b009d 0x2ec5eb80d30312 0x10ec3c64bd78156)))) (q (q (q (w 0x1a245e786fd1c8a 0xb4c380468999b6 0xc544b14e458d9e 0x146c1004ee5915e) (w 0x152c45b4ee78a5a 0x18f42f74ee99386 0x337666e895a9dd7 0x126425d80211d3d)) (q (w 0x20cc4188a95146a 0x2ec24086b71876 0x12ec01c8bd69d3f 0x20c441c8a350fea) (w 0x2f5e24086b71876 0x3a7a083c18f020d 0xeac76e4bd797ae 0x1cbc4c44edd86fe))) (q (q (w 0x1a6c2f34eed8e5a 0x8476e87ae9ddf 0xce631583389de3 0x23a10fc62b043d) (w 0x18ac532408f8c56 0x2b563158ad494cb 0x2dfa5b5c62b16d5 0x18ac1844b7f8c56)) (q (w 0xc5e31583168613 0x30123dfc62b0f7d 0x18ac5b34c058c56 0x307e3158c1e96cf) (w 0x452617c62b185d 0x18ac63541158c56 0x2d063158b4098d7 0x2e7a63fc62b18fd)))))))))) (q (q (q (q (q (w 0x18ac0054b9f8c56 0x2f6e3158bda8017 0x42525c62b1495 0x18ac00a40118c56) (w 0x335e3158cd6802b 0x345a698c62b1a61 0x18ac6b84d178c56 0x360e3158d829ae3)) (q (w 0x30b2337c62b0cdd 0x18ac1374c2d8c56 0x2446315891084df 0x317a682c62b1a09) (w 0x18ac5ee4c5f8c56 0x986315826097bb 0x2aca729c62b1ca5 0x18ac7284ab38c56))) (q (q (w 0x32a63158ca89ca3 0x3032484c62b1211 0x18ac74c4c0d8c56 0x2e763158b9c9d33) (w 0x209a315c62b11e9 0x21fa365c6cb0502 0x36b247ac8970352 0x2c40f4ef38a46)) (q (w 0x32563708c949deb 0x16fa17ec74705f9 0x543fd474788f2 0x543f44ef78016) (w 0x5400887fc9df3 0x3b3c1fe4efb8016 0x126465c80c50712 0x3bf62408d8f093a)))) (q (q (q (w 0x114c39183eb1305 0x1a6c3834eff8b5e 0x1abc32b8e2b1dfe 0x12fc1d1811d12e6) (w 0xdf41c483fd1d86 0x12745b784991dfa 0xdcc51a87f51b1e 0x20cc4188839152a)) (q (w 0x15842ac84810d6e 0x168427a88890ab6 0x25f424b86b5096e 0x3bfe32f87be9dfb) (w 0xcfc391870d1d16 0x220c44588a510fe 0x3bf62ac8efd058a 0x2f7a66fcc8f19bd))) (q (q (w 0x12641c485770872 0x2a541b98a35093a 0x120435b88331062 0x1dec10781ee86e7) (w 0x180c1d78749050a 0xa120f7c5cb14ce 0x73c10782411d7a 0x2bc767882303de)) (q (w 0x1f0c4058d8f093a 0x12044198831152a 0x1adc4188a350b96 0x1c9466f40af851e) (w 0x2bc4b7897312c6 0xdcc1fc83fb0a02 0x3bf4444897d0ab2 0xd8c17f8ab2815f))))) (q (q (q (w 0x23d419f872506ce 0x222c452887f112e 0x2bc16281ef9106 0x1d0a057c2131dfa) (w 0x12fc06980c7075e 0x185451a849d0402 0x12044198831152a 0x2c609280b086e7)) (q (w 0x2ec08183730d6d 0x11e43268680824b 0x2e0c36b884286e7 0x1abc32b84090e0e) (w 0x6bc43e81251136 0x228c2e982751222 0x84c44187251112 0x192a092c88b112e))) (w 0x1a0c1f78b0d084e 0x2ada1fcc27508f2 0x1fdc30d035e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1121527164602957921),(1,2531760464959142639275102505317450561347376994478089879556),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,38388006895679902000398401),(17,7674638256168252850309),(21,16711868629),(29,129659876868988179732037639),(37,9076798002144061571207),(47,972888033719361671),(50,62871559003799854209179781),(55,1031448573777313925),(61,435807185773826451725500874887),(65,887303695062114436),(67,38365811920806453636391324482660539411576364630033),(68,3189150858733424164177580376726053472253952017),(71,4422080338314117699579800034803847),(78,66497856775239681491239059),(79,14647012062339038109700),(86,314474552489432276285918879799),(87,2018388962886673176481464752811962093518979102),(88,1072080858845255452864521863187),(93,67),(94,8191327264457945768071),(100,15089819494550180372486),(101,14942159953224739758086),(107,15385147560759206117436),(108,163423802254450952530827460612),(119,9408979023552426025119),(123,8191327264457543114887),(131,16118228248874472792464082256707764228),(132,38388006895682650443800607),(136,14362591383),(137,29319919505397767626555414),(138,77379554359460933129224351),(141,257517825444211009154460098580),(146,104913571527316916358231427381679745176619738190670922274165743640),(147,62871263855894124295159943),(153,17114800353),(159,140753327489105),(160,972894631594926228),(163,247610980104290664207699984388),(164,16783410208714565355257269412828520470),(168,837758051981418645),(171,115457101809195093984813111),(172,12986944728738600050713),(186,1139528917520589001),(187,139103590695076),(219,1315079681447600132),(220,1139536614974202025),(221,12987070831176628568093),(222,12544348973408069525524),(231,1648386740299874350),(237,99517413433477),(238,125909249466541),(240,810742502202318980),(241,1026915284316102788),(242,1026919682631049348),(247,54710128904565217885929496),(248,1324119320187691014),(252,8449599696438547423365),(253,126455515504774),(255,129757741858885),(256,14610298737421724516418),(264,38219645829515324900525405569062936712),(265,168),(268,9445804942310728138925),(271,102266259734690),(274,13134550210374361653293),(286,3514711),(287,13208337187768711503919),(302,62870599741582824055120008),(304,9445602249538486378641),(310,869298093987987519),(311,106115355779234),(317,1153061706232570032),(322,163425616602537183589726994436),(326,77379554490087314904318097),(330,38388006895679902000275509),(359,136905708200137),(368,972891332455989384),(369,1616862093402554430),(370,1121518367436087446),(371,126034501659974905484714052),(372,75564874335441879278280861),(379,14020088513049064284205),(382,262462633392378466706752110620),(384,2089209),(388,1139514621251829917),(395,851279847053607069),(396,1153060607593193645),(398,38387896215219308503482400),(412,1148524020670759074),(416,77078245219249011094184093),(417,1139547607808778304),(418,7748194942241065255946334895611948),(419,139650863194270),(420,140204444491992),(423,1711437685778645084),(430,9408965514402811355326),(437,17114833145),(441,1153045213155295343),(442,887298196832829572),(443,896305396087570564),(444,950348591616016516),(445,124804368744580),(454,9335174023513498091720),(462,954875284611965060),(463,1026932878649892996),(464,1026937276964839556),(472,12027664488512367419398),(473,2150187984958800258232302042628102),(483,963883583378350217),(484,1035941177416278150),(485,1035945575462789254),(486,1035945575865442438),(494,59157298878584728873828728503410434116),(495,544758000333999643855835906182),(507,38386789365533937760411668),(508,42540407596906095561838325353852248200),(509,9445746381770468958365),(510,15053020595190753755202),(512,923326993851793540),(514,932334193106534532),(516,1148556458747240655),(517,986377388634980484),(518,119860593524899),(521,1585320401457225760),(524,15385147574503101579341),(525,881516070503235683983752314957),(526,126035128835749417312296977),(532,1026930679424852100),(535,1067447680156934276),(536,38388006895683748747452445),(547,4990042280206309504225034221305990),(549,14020088513049668362285),(558,1026930674324283446),(589,140753327743152),(592,51177813389013529809865595747207389204),(596,8449626718586067517589),(613,9187518998430524686487),(618,999917878962077846),(621,1013428127551529110),(639,12986944727088527310875),(641,810695765172363287),(642,126941712488478997090025498),(644,1153061707239112879),(645,103367843513969610435739721),(646,16980582615),(647,29319845718422571293335581),(663,144295177574126863061208438789530416365572),(671,1139532215585316888),(681,6936791013416493957144),(687,12986944727088862855199),(692,12986944721041146249247),(716,1144037465621446814),(717,1153060607593439420),(718,130857387475110),(721,215426352397781691466688806934),(725,135802303979668),(729,1121518367436087431),(734,1130525566757953671),(738,626472621581253276056335949981),(742,222108194734179),(744,15436906723),(746,2576175537922770207514964557209624),(771,15385134050509878386741),(772,141303954710553),(773,1121531559226081332),(776,8412688192242479177875),(778,15385147564608570695757),(779,9076838540037124907174),(789,77078356160925530878091426),(790,881501563393400308432514744324),(791,71637267500358471861739718),(792,1148555905367113890),(796,1639370194458083372),(797,1639378441399271468),(803,1026924081684324520),(805,1135037413527748780),(809,1648378493358686254),(810,1040442026653720711),(820,1144045712428351662),(823,9408979023550479843490),(836,519972560056396412634057443997034027048978),(840,1927607717301207090),(863,140754200223945),(869,15237573608719084118071),(877,103366241001619),(878,1157563659410440256),(882,1711436585125773371),(884,12581242475300793319484),(885,37782916796576829731733536),(902,1153061708313116862),(903,1035914782559625239),(905,954868679756406809),(907,9408978987809841266716),(910,1139541011276013700),(925,37783396443450691880722449),(926,138546787033113),(927,1040455773166313607),(928,38386973855493775927328800),(929,1787965337157812228),(930,140204712976574),(931,9445746397716005191881),(932,1823994134176776196),(933,1842008532686258180),(934,7748447747163028619411),(935,1878051627853185044),(936,1139547610896007344),(937,3547445),(938,1157564758922084416),(939,262462330902642123870004674578),(940,1139514621720789020),(941,1144031963700273247),(942,1153060606586691772),(943,1720513054888411198),(946,3514649),(947,3547417),(949,9298023808193663434908),(950,3547421),(952,3514655),(953,3547423),(954,3252517),(956,3252519),(958,3350823),(959,262470492148165809933201719312),(960,14499618272979467206722),(961,1783483730447679532),(962,1819512527466643500),(963,1842030525603495980),(965,14794766178158820032578),(966,14942340130748496445506),(967,126035018123768025208995866),(968,38091780385586974664184160368549709326000882597894),(969,7748514370367727743964418759712862),(971,12544222866021097578525),(972,3547447),(973,37480722203628425615786021),(974,3252537),(975,12618036865012607426579),(978,1026900988382969956),(980,74357461301979076927676551),(981,8412530547011919970436),(982,3252585),(983,252563344724350999821138575364),(986,3449161),(987,3481929),(988,3514697),(989,1153060607526084765),(990,16980599033),(991,869298644079460514),(992,633901773084911525537613578372),(993,1878068121400131634),(994,1896082519909613618),(995,900800198816596040),(996,1148557009711120606),(999,1139536614974136484),(1000,7121298999746992791697),(1002,3514709),(1004,13208364209916567396390),(1006,37783396443444095414935572),(1008,2109625640725028670359478737354774),(1010,954843394345042004),(1011,864771401797632064),(1012,1134987379439861884),(1013,12618036865013211799574),(1014,1143994578694602878),(1018,3514721),(1019,963850593599782998),(1021,80273342496822),(1022,1035908187637710950),(1023,80273342496792),(1025,17181909223),(1026,3449189),(1027,3481957),(1029,3383655),(1031,3449191),(1032,3481959),(1034,1008886589873487968),(1035,1643872141999194156),(1039,810728206269186100),(1042,16711950552),(1043,1860053722890649650),(1044,657604719426961424),(1045,9445872496856035664072),(1046,4464575988282216226838),(1047,31133566489239492302766102),(1050,4612231011163079073852),(1051,77078356066362584630313108),(1054,1031448024021803144),(1055,940903649198873063455611125820),(1057,119860593524760),(1058,1117012568181407864),(1062,138546787131417),(1063,99517749108884),(1066,1909596069181636702),(1071,711654512695975969),(1072,1031423831812767891),(1073,267426484283635822124312592404),(1077,1013428127148531847),(1078,12080586817),(1088,9445872513899069669533),(1094,37783396443450692686463044),(1095,8486403092793753395252),(1103,103367843486942513972305945),(1108,106115020120092),(1109,9445872506202488479932),(1114,465523892125557326400555437718122614956036),(1125,5192774758099788792620176973725712),(1126,1153051262080065712),(1130,8449478080004202143892),(1138,1153027620096704657),(1142,12986944727637813362705),(1144,139104932864213),(1146,869283245211238424),(1148,1108012515215138985),(1150,66498041337256560517398676),(1151,8412670170691841892436),(1152,9076798001593970114583),(1154,71939609680760917881831558),(1155,9445746397716005191887),(1156,77078319199902630703136940),(1158,1031430430090764457),(1160,1148524019999588512),(1162,14093884498193632993367),(1165,8412616116501197168692),(1166,609136323133382041686701817990),(1168,12986944727638752878617),(1170,9445746396616023679136),(1175,96768365985831),(1183,59485062437019034444379789088444694532),(1189,9445854485206171025608),(1190,9408970012502665863330),(1202,1153051260871901359),(1203,9445881489758954578080),(1211,54708505568571484302647369),(1215,1720513054888542302),(1216,62644331958884154706329068028169887814),(1224,124826276812127629019258942),(1228,792729753027149959),(1229,1720506457818873918),(1230,67405584369311056089612424),(1231,103366241173637),(1233,12544240884268099248148),(1234,7748752081750438496603893685411872),(1235,262468981064678267941168398340),(1236,4990042282019735149658621567631494),(1237,102762421323924269040902169),(1238,7563957791726800871560),(1239,3579051200253008257049),(1240,206716307021897),(1242,1116972980930379896),(1244,257520848017045989605989679112),(1246,7221379674952900441184299689615428),(1260,981901280825409620),(1268,981902380337037398),(1288,9408979019154983493822),(1294,12618036868861838114889),(1295,37783433305411993916112928),(1296,846776247090651269),(1297,1720444885033271358),(1298,14093884498192558907423),(1299,1540282755446382614),(1300,1878069770868924493),(1301,1720444882952806462),(1302,3416421),(1303,12618009843414641926169),(1304,869294245831483540),(1305,9408812373322977894598),(1306,3383639),(1307,12654934849062871531528),(1308,14093884498192760234015),(1309,3416445),(1310,255046176938135870873455444041),(1311,1589839396126687324),(1312,37783433354953239219109920),(1313,37783433323428041827393568),(1314,1153061708313116883),(1315,1032498818955718821412696924228),(1316,21103583736698346516996984514950627336),(1317,77380587498732848208527522),(1318,1153061709319676109),(1319,9445877009802451091630),(1320,3383679),(1321,3137917),(1322,1531305793096949842),(1323,12617964806318856790047),(1324,7969952822025367224453),(1325,7969952822025367494789),(1326,9261238419633185661061),(1327,1067452076055625780),(1328,1157564209166024768),(1329,139104932896988),(1330,869299742987010207),(1331,13208364209916567396422),(1332,8006697641899207491636),(1333,8006751685094735937600),(1334,977347095474798616),(1335,977347096280104984),(1336,25703686248),(1337,1148557007965921468),(1338,2810197),(1339,9150310206077084893214),(1340,12618144956902162473030),(1341,274854729019115366590001463342),(1342,1148557008301686972),(1343,1148557007965921461),(1344,8117382613242311344152),(1345,2190757759251544686369216355663892),(1346,38387896273767753061204000),(1347,1724931989905735712),(1348,1544781406935744532),(1349,1540285504695230534),(1350,1157494381789249600),(1351,2941271),(1352,17114800344),(1353,107598235323379625314820132),(1354,3416405),(1355,1589821251701587988),(1356,29319845709414273399390228),(1357,29319919527919614859722784),(1358,1589840494832894014),(1359,1720444885033402462),(1360,1927609368179343420),(1361,3449173),(1362,1711437685778513980),(1363,8302007727800893153481),(1364,1720444885033402430),(1365,1153061709319864508),(1366,12987070831176964505632),(1367,123151745196057),(1368,14093884498192558989367),(1369,869296994543542434),(1370,7969952819276588228756),(1371,1153027620096778400),(1372,1153060608197492924),(1373,1153060608666992819),(1374,262470492037476332793191841836),(1375,29319919527921814218211350),(1376,9445705853218019000392),(1377,4362510360),(1378,117110606307475),(1379,17046683713),(1380,1153027620231151785),(1381,7933005284632488460420),(1382,846776247359185044),(1383,9445872513898734166197),(1384,8412616123095850721344),(1385,1013430876867567764),(1386,77078355922228152618000549),(1387,9445872513898734067869),(1388,8117535783463566090397),(1389,972890232944377992),(1390,1153052360450580625),(1391,139101979811997),(1392,2924885),(1393,257522057164249056065618214932),(1394,7969952819276588228755),(1395,1153051260939149481),(1396,36573843389496063554936863),(1397,1134960438653132824),(1398,106114214822024),(1399,11342733448),(1400,3449209),(1401,4464580490782197825556),(1402,1720444883154198590),(1403,1139534415481462938),(1404,77380587521269540660576461),(1405,140204444418241),(1406,1148557008301629628),(1407,1040428282288341127),(1408,227056332455986),(1409,1144045712428294318),(1410,1071980420332527792),(1411,9224371956933029240979),(1412,9076798003793396162710),(1413,1720506457818644542),(1414,869294245496037512),(1415,1153060606787821737),(1416,14094852773211485429791),(1417,13023973324874504978454),(1418,38386973832971928157290518),(1419,1153052358101770376),(1420,106114214838408),(1421,4686036011203080978492),(1422,9076816019291618558130),(1423,16711999704),(1424,2924887),(1425,702614874425565238),(1426,12987070831177568067609),(1427,1031448573777617060),(1428,9076816018191502762162),(1429,136905708183753),(1430,136904701550793),(1431,3449175),(1432,4686035992510107934751),(1433,257520848090832965900827885576),(1434,257520848017045989606123896840),(1435,257520848090832965900962103304),(1436,9445881522749001547998),(1437,711616573571530775),(1438,31240779577655527425639675988981227375052806209540),(1439,1157561997727277081),(1440,1139514621721690274),(1441,1711498158918287420),(1442,37783433305410893599178784),(1443,1855551774141546556),(1444,12618144956902162448454),(1445,9187586557375355191496),(1446,1535780805556273184),(1447,314463067140644518311135330335),(1448,99517748903997),(1449,9482657902458339401864),(1450,105556807688216),(1451,117653515968537),(1452,1157562005511921688),(1453,1540282755446382662),(1454,124825428261900238379884582),(1455,140753461969069),(1456,1544788004811014176),(1457,140754200223957),(1458,116553870123033),(1459,9445868003702574022860),(1460,227806659927586938473215590408),(1461,9445602257235269116061),(1462,623989487689483388551901184148),(1463,12544240884268099321929),(1464,810733700538114069),(1465,3121493),(1466,567044848352607465658708041748),(1467,114860497212360430753120276),(1468,9445602264933595340957),(1469,1153027620096827559),(1470,140753462198353),(1471,9445868003702573760684),(1472,140749300424785),(1473,140753461944496),(1474,9076816018191838306482),(1475,7748766872050519959116362566647870),(1476,8412616116498780954676),(1477,103367843513964111937658905),(1478,711616573504430103),(1479,1026930671908069430),(1480,129754184147025),(1481,272378244514564324466885181462),(1482,810694665794953237),(1483,12886376473),(1484,31133234447846165530722324),(1485,124825649627337670324174870),(1486,1040433780048076967),(1487,77378373754332164943773841),(1488,1711436584052219964),(1489,29319587432472643843104788),(1490,267426484283635819374929559620),(1491,9261373529272213880982),(1492,7379400237759766667285),(1493,54708505568571483967103049),(1494,38388006841633956014825492),(1495,105565196288025),(1496,139646432878617),(1497,37783433354950489835978772),(1498,15200680126069894455316),(1499,109955995148313),(1500,139646432976921),(1501,940942028867007175288410374204),(1502,702608274738061333),(1503,257522661737839327822798422036),(1504,12886278169),(1505,864790088797052953),(1506,12544348967910376710169),(1507,16980582646),(1508,139104933036225),(1509,16980582631),(1510,864776896871931929),(1511,1720444882952634419),(1512,227806659411078104409348145160),(1513,16712122561),(1514,12544222866021097381908),(1515,164713947521305912312722709544278979444757),(1516,314474552969101674194794111049),(1517,77380661164111952100982929),(1518,65894390187793823386845316),(1520,1153060604975915181),(1521,10330847735215691055112),(1522,255043456596755788029891911700),(1523,12544348966810663755796),(1524,4612122917624860639254),(1525,314473646274691918429740843030),(1526,16712122593),(1527,16711999713),(1528,129757741736132),(1529,17282012679044234912215606724978196488),(1530,136904298913985),(1531,37782769240641937435402317),(1532,74357239914028594649227462),(1533,8523409192380991725769),(1534,881516070503235676836121051156),(1535,10330856742414945779720),(1536,74357239909522245437104278),(1537,3468402264857574031380),(1538,869298643609600157),(1539,108202919607636519910301769),(1540,12617964804669589348377),(1541,9224480049372071608498),(1542,77379554359460933263442077),(1543,314470321470415540720478142508),(1544,135802303979684),(1545,9445872482560035332256),(1546,1153060607928934576),(1547,77380587521266241387438240),(1548,1031442526463664276),(1549,12581165904211053658180),(1550,7221171720671603667255883295662148),(1551,9445602263832338890911),(1552,77379554463065167451390111),(1553,9445746394417134690464),(1554,77379554476576516559077533),(1555,954871433368084626),(1556,5940396584470502424668),(1557,9445602264932722991264),(1558,9445602259984048185489),(1559,9445602263832338882705),(1560,69823657410009289765077124),(1561,138001327235220),(1562,841876607301413200737071677508),(1563,23019331688),(1564,7932901679850289528979),(1565,4464580491881843695638),(1566,4686036011203080994878),(1567,103366240837765),(1568,1153060609606852796),(1569,968373436358566035),(1570,77380587377131808972079252),(1571,1535796200598241372),(1572,38387859353252509715259414),(1573,9445881518900173889726),(1574,124807187701924),(1575,124806717800596),(1576,77380661420849018577494191),(1577,1153052361591693488),(1578,1031423832416747653),(1579,1148548762367180966),(1580,8302021240249378193558),(1581,13208413748962578186278),(1582,13208332683068834390054),(1583,1148544911525945506),(1584,1013428676904665224),(1585,116558702747783),(1586,314470019275912684102266372134),(1587,9335065929974743187604),(1588,869283242392649744),(1589,1139516821281816738),(1590,12544348966810663952413),(1591,1108016365720871110),(1592,140754200305865),(1593,8523409190730717003911),(1594,1134992872366907446),(1595,5192928282311992302438308728004765),(1596,9298194926832661831741),(1597,1153027619627049120),(1598,1130533264211607716),(1599,633902378211913112409670434975),(1600,9298185943824139460677),(1601,14093884498192089202719),(1602,16711950537),(1603,38388006895683750760792096),(1604,4685909893919564873760),(1605,12987079838376621506589),(1606,12987079838376621940768),(1607,869299739899117598),(1608,314466089898014508338383159316),(1609,77078171589914098054824056),(1610,1022576255403432186992227033138),(1611,1153060607593251003),(1612,14093884489946423025695),(1613,990910679572709523),(1614,8117540287063797440669),(1615,9445872513899875115196),(1616,9408812373322977894601),(1617,9445602256685983105184),(1618,8117540287063797440645),(1619,9150589481488032718968),(1620,981897982156251301),(1621,62870636594536924620849285),(1622,9408979023552426025150),(1623,886453928013460644046087569414),(1624,9408708775685859303581),(1625,1711436584052031547),(1626,1711436584052023325),(1627,9150553421901131186296),(1628,186923151433795),(1629,1148557009039663292),(1630,1153051260939010159),(1631,37480722203628425615786028),(1632,1139542110049312935),(1633,15385052987366054699085),(1634,1711436584052072507),(1635,13208337187768711176199),(1636,6896281739058667973788143892611076),(1637,14093884498192559104071),(1638,886471457437845056170932953120),(1639,869298644079050780),(1640,1153061707843240112),(1641,13134568226422474448964),(1642,141295566192694),(1643,76471974551041019588370577),(1644,77380587498735597255950484),(1645,210015244607582),(1646,8117134914162153488436),(1648,1071983720075550921),(1649,13208337187768912502791),(1650,990910129817288852),(1651,905332389907144840),(1652,7221171720673890716718013046562884),(1653,9445872513899338145949),(1654,108312969494662),(1655,99135754568056224505602065),(1656,77380587620352029118341288),(1657,38388007003775639711367199),(1658,76170185763930494244798588),(1659,1153060608197230779),(1660,8117535783463230546077),(1661,9150490364358582894712),(1662,106114750791696),(1663,1603340298196131908),(1664,1720444884026376251),(1665,16711950551),(1666,9408978994413287415970),(1667,7859209291242790887558),(1668,1013428676904665284),(1669,269902968788186869195566759980),(1670,1837529677708247086),(1671,12064648055249806393410),(1672,108202919607636520111628361),(1673,9076798001594171441302),(1674,12544348975607361216585),(1675,9408947485158948569250),(1676,99135754586070623149162501),(1677,1153035865628205165),(1678,9445746397716005167305),(1679,1153027619290603581),(1680,1117012568382709880),(1681,68916741670855888258367620),(1682,995412076687171719),(1683,9445804952206936891567),(1684,114852565098905084663398469),(1685,7708157486397782161131526119137362),(1686,127008962543780),(1687,9445746397715736297617),(1688,77380587633839737786450082),(1689,74357129233564152391516306),(1690,38388006895683750760775712),(1691,38388006895682649101434911),(1692,1153060607123431581),(1693,1148554809681100897),(1694,633902378211913112959426248863),(1695,122408425186410819356295234),(1696,119688342092277903713206338),(1697,38386973864499874327928857),(1698,9335178524913699397813),(1699,1139547608681193629),(1700,12987070831177568526368),(1701,12986944723789791100945),(1702,1071983719337238694),(1703,12617949347),(1704,123314344747336099095494722),(1705,98967321239577),(1706,74357461301979076122427542),(1707,1134960438653132854),(1708,1032496701269499159556171407428),(1709,869294244891959444),(1710,968391031363379333),(1711,68916741666351189388239046),(1712,7969952822025031950483),(1713,29319919527918515347783700),(1714,65289669010057028514799751),(1715,13208945174268498190374),(1716,633901773896392567763537403958),(1717,1031427681311695017),(1718,4219216619733235869011128433573952),(1719,9445881521099733713071),(1720,7859128224801036189853),(1721,7895918079571503816727),(1722,12544348966810663755801),(1723,108202698242201286787850313),(1724,107599010100150317097787465),(1725,16711868617),(1726,1067478469435760772),(1727,1607835650211070020),(1728,13208337187768711651407),(1729,9408979023550479769762),(1730,9408839397120100843670),(1731,1765480330611507246),(1732,9076798003793396162695),(1733,1148538315999994054),(1734,14093884496543895789647),(1735,12544240884268098854917),(1736,28253823080),(1737,4464580493531446640672),(1738,4464580493531580956704),(1739,1076486768202145926),(1740,16711876801),(1741,136903493492929),(1742,140754200305877),(1743,140754200207561),(1744,12986944728737324990481),(1745,12986944728737324933137),(1746,106390158035979087915786269),(1747,77379554490087314904653984),(1748,1139547611433017559),(1749,1035950524204638342),(1750,4464580490782332067860),(1751,990910679573217413),(1752,76472859994752709356159124),(1753,314474552120465838824252162068),(1754,1139548160517742812),(1755,1139548160047980764),(1756,206716307038281),(1757,1153060609606852828),(1758,16980582616),(1759,9335178538107838931125),(1760,99135754586077220420763656),(1761,124825428261900238379860023),(1762,29319919527919614859411478),(1763,13135149190774271000644),(1764,7342691439533838475398),(1765,1121527164602982497),(1766,1139547611432943809),(1767,314474552489265612859512143894),(1768,139104932790487),(1769,8006846303024618815652),(1770,36573843403010710727557149),(1771,125359158239381),(1772,12617996332616766644255),(1773,1035937876733272169),(1774,37178048044889095121666070),(1775,309514329740872988338164072470),(1776,1031432078955413652),(1777,1148557008569901229),(1778,12986944727638283100185),(1779,17181925625),(1780,8154005873315648618528),(1781,129757876101284),(1782,17114800374),(1783,129757876101316),(1784,14020097521897586565149),(1785,9076770979996407218326),(1786,626466576952123676612821041328),(1787,1153052358302605393),(1788,16711868609),(1789,17114800359),(1790,1153027620231151791),(1791,8449559153044570308740),(1792,9445746397716005183689),(1793,17114800321),(1794,1013428676904648840),(1795,1139536614907412668),(1796,1648386740299874343),(1797,126035018141776923609833493),(1798,12544222866020157857817),(1799,887312492832915590),(1800,9335065929974743187652),(1801,869283249305419806),(1802,103367843513969610435764303),(1803,66498779337639292866560134),(1804,127005338443912),(1805,12544168821175361937417),(1806,8117540287063193264261),(1807,72241804197143180798927044),(1808,1148544913740783817),(1809,1031427680908943508),(1810,1153061709118496990),(1811,9445881514501254799550),(1812,8458606640825314068308624958464037),(1813,1148548762367180998),(1814,38388007003775639040221215),(1815,8523368657784919343254),(1816,2576128490155799620174094440783916),(1817,9445872506202152771741),(1818,9445872513898734166173),(1819,38388006945224996063715360),(1820,8449581680390569533588),(1821,215421516141055859897210675204),(1822,9445872513899807908013),(1823,1139534415213011140),(1824,887308094182588581),(1825,999917878961823879),(1826,1720444882952626235),(1827,9335178538108174377117),(1828,8006792257076216881216),(1829,38388006954232195318456352),(1830,532533),(1831,959366236768223379),(1832,1013429776953188487),(1833,77380587633858430155210914),(1834,792726454291046533),(1835,12986944728737324982289),(1836,999917878961578119),(1837,31133566520765789206003734),(1838,37783433305411992103944221),(1839,12987079838376688615455),(1840,116010624778388),(1841,1067469673342738564),(1842,1067469673342738569),(1843,12617982821817683009561),(1844,1121515609998917656),(1845,136905774383158),(1846,567044848352715553701045698645),(1847,136903694008374),(1848,1157562007659970644),(1849,1035953266741813302),(1850,262463237744553761983627837444),(1851,9298059812248247607377),(1852,76775497444674020832575662),(1853,130855843766437),(1854,140754199494710),(1855,314466089824205014045408100372),(1856,29319808824936074953621524),(1857,136905774579814),(1858,1153060608801349833),(1859,262470492037476332790507159556),(1860,63639366426696328461942222926344003650),(1861,1153027620231151640),(1862,869264005636980760),(1863,711622069653315608),(1864,9445872502354197684400),(1865,7416352306241809203224),(1866,96768366002309),(1867,1153060608667254963),(1868,8781690619463803961513),(1869,4503229787095005882048728666259588),(1870,12618144951404268740681),(1871,20106683039606168241013103835897593877),(1872,119687567288493311217205314),(1873,17614096571487847391846150224063021060),(1874,63473212966837899439544735333379162156),(1875,68010010412655666762342557),(1876,954875284611965077),(1877,9335065929974877429893),(1878,103366241058963),(1879,2251609936497372893390938420232236),(1880,1035941177416278183),(1881,1711437685778645052),(1882,12987079838376689066064),(1883,14056873898312282554441),(1884,309521886043794948981476966473),(1885,12544240880419607224340),(1887,14647106653327127003140),(1888,299612925046774271741704544281),(1889,15089828501747556081668),(1890,37783396443450693290467360),(1891,12986944723789992796192),(1892,9408911458013143376062),(1893,12101532538946816909380),(1894,954875284611965065),(1895,8296352310013454361379438493581316),(1896,115465033918169381509677135),(1897,1112495222980583572),(1898,14093884496544365289527),(1899,8117436686674544263222),(1900,520004296044201963825411204895224589893662),(1901,9408852910117402279960),(1902,2150158273491421285300415744196626),(1903,9335065917328211706016),(1904,8276168942867201469388755357417534),(1905,59847953106111429574983815),(1906,1139514613868970012),(1907,119688268305299409180672066),(1908,9335047906772287815708),(1909,139103590449316),(1910,141304223498304),(1911,138004548853956),(1912,1182078345683406502083690742530483288358928390),(1913,37783396443450692820705300),(1914,65894058146388948185825332),(1915,981897982155735094),(1916,76170370343991457789018236),(1917,1035947774888738918),(1919,9408915944018370011298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722820,get4 s2722820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c43381b11a5d 0xe8c1fc896909ee 0x1f340288a35097e 0x3340c2849d16d2) (w 0x25bc39183fb115e 0x1ad424084b7092e 0x84c09285d301ea 0x156409282c512c6)) (q (w 0x2bc2b785730aca 0x496162897c815f 0x2be05784f7914a 0x140616282bf110d) (w 0x15de4448b951b59 0x222a057c0af0a02 0x2292280c9490596 0x22223bdc9610596))) (q (q (w 0x337e4438bdf857e 0x2dba697c2bf12f5 0x31ec08a4ebd952a 0xd8277ec73904ea) (w 0x9d41034eff9dfe 0xce2780c1bf0382 0xd9c1b48f038616 0x1efc19c83629e0b)) (q (w 0x3c16782825b04ce 0x3782783ca750fd5 0x68c45f4de183ae 0x244c46f80cd1e0a) (w 0xdf43918de11132 0x15941098481111a 0x33466749138182 0x244c50188a31c46)))) (q (q (q (w 0x120457982130182 0xdf40608de09227 0x286c502888d1de6 0x84c05784811226) (w 0x22f40d488a6911b 0x235445e48a79c26 0x30444b80cd13e2 0xc2c34c8d1691ab)) (q (w 0x75c71182a11227 0x244a579c8831132 0x75c71182a11152 0xfec57980cd117e) (w 0x235406085590e4a 0xc3446448a98426 0x229450280cd1c46 0x84c05788a90182))) (q (q (w 0x15da446cdad111a 0x15de4468887057e 0x22a600a80111de9 0xd8c1b482670671) (w 0x15dc1628b9491ab 0x19042f44577911a 0x15dc6d6488d83a6 0x70c0df82a08aef)) (q (w 0x6fc0e082069227 0x75c65187be95e7 0x313c175883e9c27 0x258a41fc1d71c46) (w 0x3c264458ef5858a 0x12641be883f0a01 0x20cc51d8481152a 0x26544c580c10d6e))))) (q (q (q (q (w 0x36b40578577125a 0x23447728b78815f 0x1c6416288af191e 0x140636f8e8d019a) (w 0x140628080d117bd 0x36b22bbc2cb17bd 0x140605785650a02 0xb1406687171729)) (q (w 0x21f238bc6df1d1a 0x34406a88970b8a 0x1ad425b84970e2e 0x375c60e47178ab2) (w 0x16c4b483ed06fa 0x12fc5b483a300a2 0x16e443388d101ea 0x60c2db81b10352))) (q (q (w 0x3b5c1878d4f11aa 0x3a34162894712de 0x1c642e982130dbe 0x1f4c40387cd146a) (w 0x1c5c2bb8481093a 0xd7a280c0af0a02 0x68c38bca651566 0xa7c46481d1050e)) (q (w 0x249c06080cd054a 0x12dc3ad8dad107f 0x3342e288c8925b 0x27ec6d688a5092e) (w 0x22943bd830f125a 0x156435a84b70a02 0x3a32280c213015e 0xb144a345c597be)))) (q (q (q (w 0xce46088cac8ef7 0xc3c6f181d71a9e 0xb2c162894712e2 0x2bc36f85590b8a) (w 0x2be27b85010426 0xa7c56a82871565 0x14061878d4f054a 0xd9a2e2cd051591)) (q (w 0xc4c18183391566 0x1712496c71911aa 0x17161878d4f0e32 0x2222057c0af1e11) (w 0x222238cc94701a2 0x2de61618ad5859a 0x22225caccc7195d 0x2de40574cc78586))) (q (q (w 0x2c0088ef8815f 0xeae1d584be9bc7 0x82276bc5cb0bbd 0x3544434ef983e6) (w 0xeaa785cb7110fa 0xb1445143ab820a 0x222a787c97b1e1b 0x2de47844f11858a)) (q (w 0x144c7878a7f1e27 0x3c1278ac0af0a46 0x258c78bc725035e 0x84c4b788f716f2) (w 0x3c6e5bc888a9e33 0x1c9446a4f1d835e 0x220c161888b061a 0x3c6416288971e3a)))))) (q (q (q (q (q (w 0xb1443e48d58426 0x3c3a46ac8d5115e 0x235605788d50a62 0x235453f8b7912c5) (w 0x3c6a78cc0af0a26 0x29fc78c8f1d858a 0x3c54057851311aa 0x235613b820a815f)) (q (w 0x3c12696c1d71a59 0xb144434f058e4a 0xb344a44f15815e 0x2bc78a89469e33) (w 0x3c561658896815f 0x3c7e12f826b043d 0x2342790c2cb1111 0x3c840574f238352))) (q (q (w 0x258c496897a9e4b 0x3c92496c92b11ee 0x25f4057c0af057e 0x3c9416288a49e4b) (w 0x3a3444540af815e 0x3c9e07a8c3a9e4b 0x3bcc7628ec117ad 0x2f5c614892c97af)) (q (w 0xe47608106925b 0x32e425d85a90042 0x2a5451a87f50932 0x20cc41888390156) (w 0x24b435b8c3b1b5a 0x29fc4b141078902 0x251c291851312f6 0x3c840578ad5020e)))) (q (q (q (w 0x24b60c18910820f 0x220c4458f251d8a 0xb0c16282bf110e 0x2d02083c0af020e) (w 0x3a1437986830492 0x2222124c64308e2 0x2bc61d4bbd977a 0x3c1407a8f2297af)) (q (w 0x23dc4448963128e 0x84c0838bd712de 0x221c57481ee97af 0x2bc1098bd7058a) (w 0x1ffa057cb79020e 0x41e43e80db01c2 0xfba3c7c6c90f1d 0x9fc0584ae980c2))) (q (q (w 0xafc79080ae8163 0x4477b40af815e 0x2be05784f684ff 0x104c761843307f9) (w 0x45c06785ad191a 0x2c6a08bc36f0ac6 0x148c7628e9f0296 0x1cbc1b044138ac6)) (q (w 0xa1c0e88ab314ca 0x228c187829f054a 0x22246ec887f0826 0x45c44188871116) (w 0x158c61d82130182 0x28d45a488390fea 0x120405786b71062 0xa1c5ce86128827))))) (q (q (q (q (w 0x2cf414f89730d46 0x16ac4b881d10716 0x12046678e23054a 0xfc25ebc88912c6) (w 0x288406d87fb00c2 0x258c667837d115e 0x168427a8bd712d2 0xdbc24b86b5096e)) (q (w 0x28d45a480390746 0x3bcc2b18c3b1062 0x149428a849f082e 0x2a542408413093a) (w 0x84c05786b71066 0xe1445a888897af 0xdbc2b18bd71d3a 0x105c4188a351692))) (q (q (w 0x104c24e8515093e 0x1adc4198a950902 0x1e4a20bc947015e 0x21fc66781a30e5e) (w 0x221c44588a310fa 0x149420b82c51bb2 0x104c24e8ef30a26 0x20c454a8a3514a2)) (q (w 0x12042b186b71066 0x3bf44684413815e 0x2f1445388f712de 0x20cc54a82131112) (w 0x2bc2ba84130d6e 0x23d477e441792c6 0x145644b888310fe 0x15d42098213058a)))) (q (q (q (w 0x105c78880af082e 0x5f4022817a882f 0x4be0978716808b 0x1160978a650089) (w 0x221a0b0c12f02c1 0x5f620b817b8ef6 0x105e2f482eb1685 0xd7c21682730101)) (q (w 0x4bc532816102be 0x4be791896e8103 0x304a0afc8f5058a 0x225c45181618e62) (w 0x6fc6d8897a885b 0xc3c4bd4717854a 0x387c62947178e2e 0x5844bd479384ea))) (q (q (w 0x5f445ac15f12de 0x84c20980af0aea 0x5f40af842d058a 0x2bc10984130aea) (w 0x3b620afc17b1e12 0x33c3a187a11dce 0xe41b780ab0a2a 0x294437e843b1876)) (q (w 0x20c451a84bb0d8e 0x5f624080af0d6e 0x30ec0be80f51111 0xb146ec851482fb) (w 0x1adc4188a3502fa 0x25bc453871682fb 0x30444480cd1e4e 0x23d40818c488a2b))))))) (q (q (q (q (q (q (w 0x1454216c2c5085a 0x57c20980af02fa 0x17ec2e6417d8426 0x1b9416b8c95104e) (w 0x1b1c52886fd1c8a 0x209c2fd83b285af 0x3f434485159dba 0x1e8c1218039066a)) (q (w 0x1bf421d836d0f1a 0x120451a84bb14a2 0x3fc159851481fb 0x10ec3c682d701fa) (w 0x12ec37e836d0072 0x28ec51a8a51093e 0x20c4296851b152a 0x1adc6d68c3b1066))) (q (q (w 0x2bc24086c7187a 0x84c20988b481fb 0xace0af817d01fa 0xb5e1878c33159d) (w 0x2a0a28acf271111 0xaca2e6c5130c66 0x3f4216815f0a2a 0x104c10980af02fa)) (q (w 0x2be0bd8f0902be 0x83207ec73907f5 0x57e0eb890d1566 0x4520bec26714c9) (w 0xace18983031566 0x6da181c3851d45 0x33c3a543858c6e 0x313c20b43fb818a)))) (q (q (q (w 0x2b540574413854a 0x2daa057c0af0586 0x3bba20bc73904ea 0x2264216cdbb0c7a) (w 0x1de410045159146 0x1b9679080ae8d13 0x2ba38bc4670cd1 0xd92057c6e5057e)) (q (w 0x6a477e46e584de 0xc944fa898f0ef3 0x1bf437f88e30ac6 0x20c451a8a511622) (w 0x189431489190d6e 0x256c4ba80af127a 0x25d405747a1815e 0x3c5c4fa48b58586))) (q (q (w 0x1b8c29885231186 0x23d631489190c46 0x284c2898a550a01 0x22d44c788f519ba) (w 0x1adc4198a951476 0x28544ad893d0902 0x25d2280c0af0f42 0x1adc41987c304fa)) (q (w 0x140431384810c52 0xbe437440af815e 0x3172280cc6d0a62 0x184a374c7eb151e) (w 0x3344504613923a 0x33445247a1918a 0x33444b48b59192 0x45c25d48f5917a))))) (q (q (q (q (w 0x120411e87f5144e 0x247611482fc822f 0x1b8c1698a838486 0x148c5118a9f0dce) (w 0x149454b4ad58d8e 0x127a54bc4811b4a 0x97c74a4b438606 0x2206394888097af)) (q (w 0x2b525a1ca951685 0x1f343ea8a511092 0x1f3a609c523093a 0xb044504c2983a6) (w 0x2bc624c9791877 0x235603488d4992b 0x1b9c558814b15a9 0x1f6c11e8a3b10ae))) (q (q (w 0x148c6018a271b8a 0x2b5636384810ac6 0xc345108acd0101 0x2b3632d860e8103) (w 0x30ea29cc5391089 0x3ec4504cb9815e 0x36b64fb8ad519bb 0x264c6d6891f0ef1)) (q (w 0x25e459888e7192a 0x11d44224dad815e 0x18c41a0446b88d6 0x32544c94341843e) (w 0x247c6d68a191e2e 0x67c4764475815e 0x99c12d83408c63 0xc3419f81a306be)))) (q (q (q (w 0x36c612f899891db 0x15946e2818b1141 0x264c47688e70206 0x11d44fb8523192a) (w 0x286448f89790902 0xfe223ac0af1b5a 0x28d44e584bf0746 0x2da43e6805100b6)) (q (w 0x1e84450887717ce 0x60c53b81b10206 0x32e44c987251e0a 0x247c4bc84810b42) (w 0x36b450c86df0ba6 0x2bc23a88c50a62 0x23b648f892c87f3 0x1c8c13a8eff0e19))) (q (q (w 0x371470fc559125b 0x14c448f848111da 0xcfc05789f7118a 0x239a476c0af19ba) (w 0x32544c988ed0a1e 0x231429883f913ee 0x12046d68a1908ea 0x3b821fcc0af12f2)) (q (w 0x1d2c54a8a2d0836 0x1c0406987f10d0a 0x32242b18e890e82 0x12041928a971b4a) (w 0x231223ac1990a4a 0x23b6289852515ae 0x36b62408f0716dd 0x272c42b8b0b18a5)))))) (q (q (q (q (q (w 0x15d45138149047a 0x171413a8a190662 0x6bc46281830e62 0x58453b810302c2) (w 0x1d7a585c99313ee 0x371411e88ed10ae 0x158c1908183144e 0x1cbc50c8361156e)) (q (w 0xc3c24085c504ea 0x62c04088e68ebf 0x371406087a10306 0x228448f84811806) (w 0x2c2c3af899291db 0x325466e875f942e 0xfe6057897907f2 0x57a585c0411369))) (q (q (w 0x36c510891f19f6 0x3a160eb830d054a 0x309a03dc05d00f5 0x313414e85ed0512) (w 0x1b9c31982eb054a 0x57a2f6c4971766 0x3c140c18b6900a2 0x21242f686c71432)) (q (w 0x1e842988be70faa 0x247c24080fd118a 0x2bc4508a0103ae 0x239c19f892c984f) (w 0x23b450c85590aca 0x309c4fb852315aa 0x264c1fc891f12f2 0x25e466e80af192a)))) (q (q (q (w 0xb044c9492d815e 0x1a7c4508d45184f 0x32562a5831b053a 0x192472a824b043d) (w 0x1a7c14486f301d6 0x2acc152829d06c2 0x264c187890d0e62 0x25e424b8c951876)) (q (w 0x285c50081d7123e 0x17443b4c95815e 0x26d40f98da3040a 0x3a14510821f1396) (w 0x1fbc37b88c50c92 0x23b451a85130a4a 0x247c55988a1144e 0xa74144869f121a))) (q (q (w 0x239a476c1d7061e 0x158c2b28a1901de 0xc3c60888ed0ab2 0x32544fb8cb91326) (w 0x285c50081d712f2 0x1f3c10f40ef815e 0x24b466e80ee91db 0x3be057897907f2)) (q (w 0x23b21fcc4030b3d 0x9145a08d6b189a 0x3be2476c209041a 0xc41ba821f19f6) (w 0xa742f587cf0512 0x247c6b582a5189a 0x6ac1af47cf83ae 0x325675b86e6925b))))) (q (q (q (q (w 0x32e64be871b1cf9 0x273a056c5230159 0x1cd44014cdd8602 0x35ae1808a049a8b) (w 0x2f1a6d1c9f1015a 0x30d272ac2a10d32 0x14ba60ecc1d15c2 0xf645b78ecb0036)) (q (w 0x28d43dc87d516b6 0x3fc08288011012 0xea45df882f0bbe 0x6e1c184810b96) (w 0x23b2297cd7f0bbd 0x226a476c1d715de 0xb044c14b5b8582 0x3a165f680ee9aff))) (q (q (w 0x263274ec2c11315 0x16c43a4e9f8582 0x3ec0c181b10242 0x21d648b889b1e0a) (w 0x3442751c2c1132d 0x3ec56a4a8f951e 0x3a145a54eb79386 0x2d2e07784b7092e)) (q (w 0x34441ea864d16f9 0x8ec3294b7d8752 0x230441086ff062e 0x14c428d878d1c62) (w 0x1b1c6048c95074a 0x25cc74189171136 0x18cc31b863516fa 0x1aac05d84811776)))) (q (q (q (w 0x3022329c38305d6 0x228c50588218752 0x201c424865312f6 0x28d44058a510f6e) (w 0x127c3e687d30faa 0x194e35584810706 0xc2c10381c10229 0x235c160898304ea)) (q (w 0x22444e689cf1662 0x1aa4399865312d2 0x1a6415080c11822 0x2b42329c0ef1696) (w 0x22fc24f830d0582 0x2f943ed8531152a 0x22644fe80fb0fd6 0x12044e289711406))) (q (q (w 0x142c73749178182 0x27ca285c97d12de 0x2292410c8971042 0x2b42918e8317ca) (w 0xea453c4e6f8d52 0x20847378a1b1416 0x127c3e68a350a16 0x1aac35484810706)) (q (w 0x273475b89ce8a17 0x13cc28589691122 0xa8406089170ca6 0x1a6435486ab1822) (w 0x3bc25b84971696 0x194e00d889a8a17 0x2004296851b0005 0x14bc07c80ab019e)))))))) (q (q (q (q (q (q (q (w 0x172c4178bbf0bbe 0x2ec240888912e6 0xc3474f40038706 0x30406685ab1182) (w 0x1bfc0f882b89043 0x18d41fe8e310efa 0x178c1d2856d0c6e 0x201c1d58c09144e)) (q (w 0x1a343cc8a3514a2 0x2b8c3eb87cd0fa6 0x3a0c3638821093e 0xc32980fb105e) (w 0x1aac0e380bb0902 0x3ec41740038706 0xc4bd88a31416 0x35fa001c6ab038e))) (q (q (w 0x3342d588b7061a 0x3f445b41f18182 0x1f341608be71306 0xff47678283104e) (w 0x302451383ad0ada 0x178e36380fb0902 0x3f46078ed51305 0xa0445b851b0c6e)) (q (w 0x215c5f3849d0bba 0x8f454a8a2d0f86 0xe241c585e30fb6 0x1b1c2e581f115c6) (w 0x22444e689cf138e 0x2ec240800312d2 0x1aac354850b038e 0x3a720f8c0ef1d0a)))) (q (q (q (w 0x2a545e288bf01fa 0x27f407d87eb0fb6 0x27144b88a031132 0x120474286ab03e2) (w 0xc36041f181de 0x7c4279850b01de 0x35fa001c497096e 0x3ec56a89cf15f6)) (q (w 0x25a444889cd1386 0x7c427980ef0006 0x280a001c497096e 0xc4e289711b46) (w 0x46a001c0ef03e2 0x2f1c3498e47177a 0x25cc1d488890706 0x36f20f8c7291006))) (q (q (w 0x125c0f8850b89e6 0x6a40b041f1896e 0x2c4447082c1131a 0x178e3e68a3514a2) (w 0x33460e831b1181 0x21d474f46538182 0x1f5c3b385e3141a 0x120444d8653093e)) (q (w 0x178e39488030706 0x18ea329c0c11ca9 0x7420a87491032 0x1fac1ec83d501fe) (w 0x89c51a87b70756 0x127c43187cd0fa6 0x120400d81c70ca6 0xea42e583830dbe))))) (q (q (q (q (w 0x6e05d80ef0bc6 0x3043198e970541 0x2a54516849f0bb6 0x36b43ed81c70a26) (w 0x6c07d8c09105e 0x1ca42f185cb0752 0x142c1c180ef0902 0x3bc25b849703e2)) (q (w 0xc6c619401b8006 0x33445b81f19c8e 0x16dc6df42278182 0x1a4c160898302c2) (w 0x142c4b48825178e 0x12dc24b801b1122 0x22fa00dc00301de 0x7c606080cd03e2))) (q (q (w 0x144c3de8dbf1d39 0x1ca440189fd17ca 0x25c444c850b03e2 0x125c001801b138a) (w 0x17a2001c0ef096e 0x34b44018b531cca 0x2fb200dc1d70b9e 0x178e0eb82a10d32)) (q (w 0x17ac2f480311cc5 0x18ee16088908063 0x2fb2329c98312d2 0x75c2f180310d2a) (w 0xc415045e3892e 0x13ca346c6950d32 0x75c34686c10bc6 0x3bc25b84970006)))) (q (q (q (w 0x178e0e3892e8007 0x1ef61d781ed0fc1 0x1f860778c850005 0x21443d7838b1ab1) (w 0x148c00c8ab10876 0x1cd444548198ac6 0x226c40188191043 0x148c2ea810501fe)) (q (w 0x28ec66287909033 0x21d63638ab110a2 0x2dfc34083e91619 0x222c39a82750d86) (w 0x193440c865110ea 0x158c2ea80ff020a 0xf3c05d848115aa 0x226444480ef0006))) (q (q (w 0x1f8444b88a30a46 0x21d618088a49033 0x371240cc0ef1032 0x31c0cc8475020a) (w 0x4162b184810a4a 0xc6c23ac5ab178d 0x304082887d122f 0xee42338ae8820b)) (q (w 0x16ac1d08843020e 0x1c9c5e38d470f76 0x24be43e831b1442 0x125c0828ae9952e) (w 0x60c6484afb9132 0x3a2c55b85130642 0x1a4c2d586f50182 0x222c187872b0d7a)))))) (q (q (q (q (q (w 0x229257dc56315f6 0x225c40c8afb06d6 0x3bc00180bb1112 0xc9c51148198fc2) (w 0x3c41768a510f22 0x287c3f887ef01f2 0x12040ce8d491b8a 0x1e462b186c70a46)) (q (w 0x2bee0608ed31779 0x392c1218757104d 0x350c3e680f10c6e 0x12746018bb3032a) (w 0x25cc2e58afb1826 0x258c39a86bd1006 0x148c36385630f22 0x12044bd897112de))) (q (q (w 0x74410f4afb8176 0x2d2e14f82a5050e 0x229c0404bbf862e 0x243c06080cd11ea) (w 0x38c47524bed91ba 0x18dc31a8a510d96 0x2ecc3e685710ada 0x172c2988be71806)) (q (w 0x200c5b589f3117a 0x243c240873504ea 0x2fb459888dd0d8e 0x27e44f889891662) (w 0x2662365c2c101f6 0xa2412d87e900c2 0x231c14f8a21177e 0x3040668913199e)))) (q (q (q (w 0x79c6b38a0a9333 0x9d458c880316fe 0x1845868a030e6a 0x231c51086db0fd2) (w 0x26646018525199e 0x1f7c4088ad5132a 0xb043658563144e 0xc05d8afb01f6)) (q (w 0x1b2e40c87e101de 0x262203dc26900f5 0x27ec7018afb8582 0x1b2c65c4bed92de) (w 0x20641608c1381de 0x30ce3aa86bc983b 0x62c6e24cc59d06 0x20fc3ad88eb1a8f))) (q (q (w 0x12dc4648997061a 0xc0441fc0cd0902 0x26526acc0fb0a46 0x1124cccd591332) (w 0x1b6c3f68061161a 0x249c18681a31442 0x218c00e8384808b 0x8041be877515c6)) (q (w 0x1442298bf707de 0x23240ca8b690b5e 0x1d6c66285cb008a 0x156425b8a05132e) (w 0x3ec601855b0ac2 0x30241d18a950fe2 0x148c24e87cd146a 0x1f845f68c1d1332))))) (q (q (q (q (w 0x2ec07780030d96 0xc042408c131032 0x380c50d404581de 0x1b2c60e8045132a) (w 0xb044b7404581de 0x30448b8bbc870b 0x32ba48bc2c10d97 0x35441f7877d0746)) (q (w 0x16b4666837d08a6 0x2a5440887ef093e 0x26663ed87df146a 0x2b8c43181cb197d) (w 0x266470a8b3d0716 0x120474085630a42 0x25cc6b185cb033a 0x1fec01a80611796))) (q (q (w 0x22bc18d8a210db6 0x2ec2408971152e 0xb040ce85630dbe 0xdac5dc8917070a) (w 0x71c06085cc8397 0x16ac2e586f31b7e 0xc3c4f986931822 0x29844c488030d7a)) (q (w 0x1d6423a452193e2 0x39fa23ac0c1019a 0x144c1b081830642 0x1a4c37a8275156e) (w 0x258c187872b0d7a 0x1cac6f38dbe8b9b 0x300c2898343122f 0x158c23a85cd01f6)))) (q (q (q (w 0x1d6c532836088eb 0x20fc601827503a2 0x245c35e85131822 0x265c54680fb061e) (w 0x148423a897d124e 0x11436f836b0396 0x120425b87e11032 0x1160778003015e)) (q (w 0x28ec24e80c10825 0x158c5118851152a 0x148c24083250d8e 0x313c1f38b528397) (w 0x1af436081d71bc2 0x225c0e588748827 0x32140eb88891146 0xa8434c84128397))) (q (q (w 0x1e4465c441383ae 0x32141c280bb12f6 0x1486034887888eb 0x72e0e582c108e9) (w 0x1b1c42480db0bd9 0x19c45287d50ffe 0x57c701849d00c2 0x228c44b888b0a46)) (q (w 0x30464281d71106 0x6445b444758826 0x21cc06d88bd0a62 0x1840338069102a) (w 0x262407d815f00a2 0x12044fc896f121e 0x1843f445cd8182 0x231c0af8a210db6))))))) (q (q (q (q (q (q (w 0x14944918995199e 0x66c6a445ed8a46 0x2a5443385630fe2 0x380c24e806912fa) (w 0x23dc4bd896302be 0x17342f680c10902 0x14823c8cc850826 0x26546e2815f0336)) (q (w 0x120456a85631246 0x66c43d452181f6 0x57c028806916d2 0x14841808927132e) (w 0x17342f6879101f6 0x104c06081cb08ea 0x3bc0018481190a 0x1ca463841cb808a))) (q (q (w 0x222c54b88968827 0x218418780c1020e 0x75c45287ff0aa6 0xa741878afa88eb) (w 0x75c4b788150512 0x378443083748a43 0x36c45745cd9226 0x51a2f6c2c10ff6)) (q (w 0x53c251807500e2 0x1fc407c876d152a 0x158c6d28dc50ff2 0x2ec240897d10ce) (w 0xbac1608525033a 0x3ac0548289053a 0x30424b85ed0286 0x22c436d87e680eb)))) (q (q (q (w 0x144c29289170eb2 0x51e1878eac8153 0x20a22f6c9630ff6 0x66c3ac885d0db6) (w 0x51c3f64759832a 0x1d646e28563132e 0x1d405485ed01f6 0x104c23a85210b9a)) (q (w 0xdac030806700d2 0x174c0eb81cb11da 0x120400183cf008a 0xc044b0400381de) (w 0x4541188368808b 0x28dc3f540758352 0x2a64a78959111e 0x221a077c737172d))) (q (q (w 0x251c16081478006 0x105c45641cb8006 0x1fac3ed8a95178a 0x252439b880312b2) (w 0x258459888cf0396 0x257c47984810266 0x3ec057895d129e 0x72e0018947028e)) (q (w 0x2b436086a912c1 0x253c0e5895509e6 0x2bc4ae84b7092e 0x72e001895f128e) (w 0x31c2290cc1b0931 0x72c057895d01de 0x351a077c003110e 0x380c5cb41cb8aca))))) (q (q (q (q (w 0x3bc4aa8ad512c2 0x25744af888701f6 0x3be0018947015e 0x71c0f380510411) (w 0x2e2441786e90152 0x25644a7848112ae 0x3ec70d80a88413 0x221c60487db152a)) (q (w 0x179a054c481111e 0x2a42e9837d14be 0x3ec10486bd0d2a 0x104c3948803110e) (w 0x257407786df128e 0x2562054c0af0006 0x33a424c42099796 0x22b418a89488b9b))) (q (q (w 0x144c29286f50582 0x252413088648bdb 0x233c785819d0336 0x17b40e58c031b8a) (w 0x12043938bc70d26 0x158c057895d11e6 0x3bc1b5896101f6 0x2a44aa80af12ba)) (q (w 0xe0018947028e 0x12045b78a750755 0x3be3db83da8153 0x2e1a0a3cd3d18fd) (w 0x1f7c11e881110ae 0xeb42b8864f0976 0x75c34686bc84c3 0x2df431985208757)))) (q (q (q (w 0x1f3440583830b96 0x12045b787d30f6e 0x14e62a485388dd3 0x152631f83910bdd) (w 0x1d662bd85831089 0x1e467118c4d0061 0x23842ba83310291 0x60c0d781a91182)) (q (w 0x27f44c680fb02c2 0x30420a4c9c71136 0x30460147e183ae 0x1a467348198eb6) (w 0x299420381b5079a 0x19146928dd70aaa 0x16ac620815d0856 0xda41b086f31a9e))) (q (q (w 0x245c2798693061e 0x36f45e3834304ea 0x197c5bf48299006 0x2b32188cc050622) (w 0x1b5441fc21f173a 0xf942f348618d36 0x192453243e58d06 0x6a415986f306c6)) (q (w 0x1f6c54a8e288c93 0xe0c24087eb105e 0xa4c2ef48798b96 0x2a5451687c3093e) (w 0xfd422083cc8527 0xeb45c9499987e2 0x11bc4224a378ae2 0x29d63e1880c94c3)))))) (q (q (q (q (q (w 0x1f62546c6950bd5 0x393400142e385c6 0x2a3e5478a1c952f 0x25e251ec4811479) (w 0x2b8e4508ad5857a 0x2e5a57dc0af0006 0x2e5c4454b3d851e 0xc1478afb0e6e)) (q (w 0x2abc44b4b53952e 0x9b25a9c00316a6 0x205c31c426d85d6 0xc14a89628c73) (w 0x2d4c54b8995132e 0x245240bcafb0e36 0x6545a64b538c9a 0x205a5a6c7970a4a))) (q (q (w 0x176a40bcafb0e6a 0xe0c43c8dad0dc2 0x1fac3ed8a2d0b96 0x294c0ab45db8902) (w 0x11cc2e44157954a 0x16943268df690f3 0x1b1c2b189150dc6 0x2ee65aa88889713)) (q (w 0xc1478b970006 0x304e31788cc97db 0x172c5be863310c5 0x2e546bc86889837) (w 0x1d0a344c5610ab6 0x14bc07f8ea1039a 0x172c2ed8a3d1af2 0x1f4c40380a90706)))) (q (q (q (w 0x2a6240852316de 0x226a297c25316fd 0x14c443e4c1d9006 0x21fc374841718ff) (w 0x176c44188890206 0x1b0a374c897183a 0x1ba45378afb102e 0x2fb440b8003015e)) (q (w 0x37ec4be46e995f6 0x18cc09f4caf92e6 0x3a0c35e413f87ba 0x1f5442482751712) (w 0x1f345288a950fe2 0x205c240852316de 0xf763748afb17da 0xea42ed86891479))) (q (q (w 0x202c00185cb0152 0x2dbc3e988070f9a 0x2ec1ee85230902 0x148c2ea40a98dd2) (w 0x2dfc1f48b1687bb 0x1b241fe45d58d02 0x1f6c06486150f86 0x289c60187bd075a)) (q (w 0x159408183211726 0x2dac188887f06c2 0x148c05d85d30902 0xf7445288830b96) (w 0x178c3ec40c984fa 0x1f343a9880b0532 0x21f424e82f90fae 0x222413e80c91e16))))) (q (q (q (q (w 0x120413a85d50c9a 0x307429185d3051e 0xc37488910d86 0x2bec40b8bed0152) (w 0x1404250813e8153 0x1f5c3a9853105f2 0x127c3e988070f6e 0x85429740c98706)) (q (w 0x4fe0d78c0d06ce 0x1b1c06482bd115d 0x32613a80d10902 0x306c06482bd195d) (w 0x1b0c2798af3027e 0x174c25b849704ea 0x1edc3e6880b079e 0x12041c1849f0fa6))) (q (q (w 0x2bec5f6881701a2 0x25a2064c0030152 0x31c4557413f857a 0x2bec40b8311827e) (w 0x32606480030152 0x7941f482350d05 0x79c1038e950416 0x193465785cb0c06)) (q (w 0x1b0c15e84f30baa 0x12dc24b82751712 0x2bec5f68817051e 0x294440585a10ba6) (w 0x212454a87f10f9a 0x324291849d0faa 0xc24080a901a2 0x14422980ee8153)))) (q (q (q (w 0x32610586810fbe 0x21fc125825314ae 0x6bc20b8c0d06ce 0xa62077c27515e6) (w 0x1d4c2f483ad838e 0xbe428087d70c66 0x3bc785887d18da 0x222444d827d0752)) (q (w 0x1a54401828f0902 0x2bc53788970d7a 0x1b1c45240ef8d86 0x3be44c830101de) (w 0x3bc43a82951111 0x2bec5f688170006 0xaf44b840ef8152 0x94c0648b8a852b))) (q (q (w 0x30341b388d10496 0x9d457981af082e 0x1d446840c98752 0x2e6431980f50bd2) (w 0x32445785310a02 0x1b1c068848112e6 0xc15e827515e6 0x200c35e84f30d2a)) (q (w 0x125c1e782950d86 0x2bec5f68817096e 0x2a600180ef0152 0x3264b78c7112d1) (w 0x2bec40b80a90621 0x39f2054c00301de 0xc0548295857a 0x2a60778afb102e))))))))) (q (q (q (q (q (q (q (q (w 0x1f3452882751711 0x1f544248a950fe2 0x12040688523093a 0xc07780a9052a) (w 0x2a657d8bed102e 0x2a439e40ef9146 0x264a054c00301de 0x741ec40ef8e5e)) (q (w 0x7360e68e74803b 0x5da14ac2c71325 0x2bea188cdb70d36 0x842054c0a90e4e) (w 0x200c4b9421180d2 0x1286163888887bb 0x28b414986c50b99 0x164c13f4293952a))) (q (q (w 0x18cc5be45018b16 0xa4a297c7b3101a 0x5da149c5cb0706 0xf3c2854593837e) (w 0x173625b84970a17 0x29941b145d58b42 0x5dc17583ac8bb7 0x1d4c34a86931882)) (q (w 0x21f478587970fae 0x9f4147848119d6 0x94c63543ad8d26 0x114c1b483670d02) (w 0x9d46b185a50306 0x14943cb8a950fe2 0x2a4240887d1e16 0x158c4418003051e)))) (q (q (q (w 0xfbc0308e928bc7 0x5540ae8b03017e 0xda4340811104a6 0x9d42338b6b06c2) (w 0x1484088c37d1106 0x1bcc289853f0c66 0x172c2f183150dea 0x1a5c34c83ad1132)) (q (w 0xdac35e88a50d26 0x175444d888b1122 0x200c0018481096e 0x36f20aac8890152) (w 0x148635a83ad94de 0xe0c149852f10c5 0x2d0a297c4810b96 0x1f8c3ed851d0162))) (q (q (w 0x295c5cc87bd04c2 0x192443f81030662 0x14bc44c86bd0d26 0xa3c240887d1e16) (w 0xea444180bb0006 0x2c605488031136 0x22041b486d51565 0x2292130c315035e)) (q (w 0x225c13080b10266 0x55429088831116 0xd8a058c0a91112 0x68c5b5815582fa) (w 0x158c2408b4c82fb 0x234447b817c84c3 0x379c37a417d81ea 0x5f460185130a3b))))) (q (q (q (q (w 0x34413088af062a 0x5f615e89630ac6 0xda2130c2bd1cfa 0x5560d482b302aa) (w 0xace00182bd0161 0x25c2297c0a90191 0x2a5424e851314c6 0x12041d484bb0fb6)) (q (w 0x12ec3ed829301a2 0x552149c4810752 0xa4c2ba88d111ee 0x984159896f0a5e) (w 0x258c05480b10006 0xacc1ee8e7d0566 0x1a4c67540a98152 0x84a058c8990d7a))) (q (q (w 0x91c52540a98152 0x98618a888082ab 0x221c18785ab0d79 0xace67889288527) (w 0x3b7c1b18be114c9 0x215c4bf86f48a5f 0x289c601823d0a26 0xc0e1b683028bab)) (q (w 0xdb6395830f19e1 0x178e0548bc9131d 0x12f430182b70e09 0x180e3ed880d10a2) (w 0x2b3c2898a550b55 0x2a54303895b061e 0x18a424085630c06 0x1a4c39586270c4a)))) (q (q (q (w 0x1aac50386a9142a 0x6a42e1461592ea 0x2724471851309e2 0x301c2ac8575093a) (w 0x2c0440686030f9a 0x120413e860701aa 0x35631386250c52 0x2faa2edc1a90bb5)) (q (w 0x176c47185750662 0x1bcc11a889d01f6 0x3544ad830f1822 0x18544fa82611186) (w 0x1aac50a8a0712ea 0x1cac2f186930d52 0x24643148625131e 0x19642ce40a98152))) (q (q (w 0x9861d083ee81ab 0x258a2edc6450671 0x1a412e45e3857a 0x180e1a1894884bb) (w 0x18564b784f112d1 0x186c49b84f11261 0x18a6355889a8c4f 0x1262324c31303c9)) (q (w 0x1bd4289853f0222 0x12dc3cb887d062a 0x191453241118902 0x73229fc6f306c2) (w 0x31ac14c823b0392 0x2dac785853f05d6 0xebc08180ff10fe 0x209c5a484bd0d9e)))))) (q (q (q (q (q (w 0x1f5c3e68753146a 0x13cc2b182750222 0xa3c13e8883114a 0x1a4c24084b7092e) (w 0x1aac35486990d2e 0x22242e585a10176 0x1cac31486c3110a 0x20a444340ff978e)) (q (w 0x125c2d0888501fe 0x1b0a07fc72b096e 0x3fc44d861b14de 0x2f1c35580a90d6a) (w 0x9d41f240ff8e56 0x216a088c72b0c7a 0x60c0cb836704e6 0x1e5c06082928393))) (q (q (w 0x16a43f88a951ac6 0x143c43f8a650392 0x30a4058887d0a4a 0x222445288990ac6) (w 0x1aa434a84811106 0x3fc5e388850e56 0x29bc1e7838c8163 0x3fc05888990d86)) (q (w 0x2f1c34a86b5092e 0x20a41b640b18e56 0x125c2d082bd12b2 0x1aac4b9872b096e) (w 0x52415e895881ff 0x27cc36184f11276 0x1aac741897301fe 0x174c058872b178e)))) (q (q (q (w 0x24ac1b68d5281ff 0x1aa40be8bb08293 0xff4366870482fb 0x2143a883fb0c9a) (w 0x21941c4845308b2 0x6ac24c85a702da 0xda446785130642 0xc545b586f506c2)) (q (w 0x23cc395811d16e2 0x7242f68c028393 0x1dcc395848104ea 0x1fbc3ed8a950fc6) (w 0x289c11e8857146a 0x20a20e4c0fb0ac6 0x7244a341cd8e56 0x5240be81cd12c2))) (q (q (w 0x1a4c25b84970b42 0x174c39580bb0d52 0x253a0a4cbc70162 0x7320bec955190a) (w 0xc3c48b8ab70b6e 0x185415e817d0393 0x186c36181490c4e 0x2a425b849701fe)) (q (w 0xe3207fc0b10e56 0x44639586c30222 0x125c15e892b12e2 0x2f1c05880ff0d2a) (w 0x1b0c0e489568163 0x125c10981110e56 0x2c4088c695096e 0x222c058cbc701fe))))) (q (q (q (q (w 0x258c1a18bc281ff 0x256a058c0b101fe 0x24f42098829057a 0x227425b861b1392) (w 0x263c3958975092e 0x3fc15e811081ff 0x200c50386bd12ea 0x2c44c7872b113a)) (q (w 0x196434040a98152 0xe74189875c8163 0x179c2f480331c82 0x250207fc5cf0c7a) (w 0x44605480af15f6 0x195c3a285db0cf5 0x2a4450414998be 0xe5c0ef85ea82fb))) (q (q (w 0x7363ae839c8393 0x2f7c0be429383be 0x32a423386828533 0x179c369826f0722) (w 0x2acc10543438bd2 0x1a6c1a1436d95de 0xd0e31e8c4119ee 0x25121cec2bf12e5)) (q (w 0x199450843e58292 0x104e332860e87f7 0x322461a843b1de1 0x2ac54a8a510e06) (w 0x358c3f887ef0072 0x158c6e285a90e82 0x41c16b450f8902 0x2ec28785130a4a)))) (q (q (q (w 0x1b5429b8ace8bb7 0x196432d821f1086 0x11e460a8c53161e 0x224432a85db112e) (w 0xd841908ab70306 0x84c14c888704ea 0x176e109827515e6 0xa642ed830f110d)) (q (w 0x1b7c14c8f251136 0x179c18782928bb7 0x173c31e80ff0bd2 0x179a07fcddb1272) (w 0x5dc31e81d9039a 0x125c44c81cd8b9e 0xf3c30f80ff1136 0x18f444c4293892e))) (q (q (w 0x2bcc635865b0cf6 0xe744ac45ed84ea 0x3fc149830f0bda 0x125c2ed83cf0c3e) (w 0x2274397817d0222 0x22441a188988223 0xd0c49c42939106 0xa4a1cec93111de)) (q (w 0x5f405786190e5e 0xa6444345db8222 0x2ba14cc5db061e 0x44414c817d0c3a) (w 0x4440548ad48223 0xa6656a811082fb 0x44436f80fb0ebd 0x1f3c2edca010152))))))) (q (q (q (q (q (q (w 0x25744a080a912f2 0x5f605489cb02fa 0x31ac189833907f5 0xc3c56a895c87f7) (w 0x5f6054811102fa 0x25c214cc29912b9 0x17b647b89690686 0x1dea307ca650dc9)) (q (w 0x2c3c53246278596 0x25bc468836508f2 0x238a314c275025e 0x37142878a6501ea) (w 0xb5c152851303a2 0x289a287c3210902 0x2dec5978acd0e1e 0x2994380834b10a6))) (q (q (w 0x1a4c34d86c50daa 0x358c2898acf0632 0x1bec240850f0182 0xd841908ab70306) (w 0xb142f6450f84ea 0x84c28786190cab 0x27ca287c0bb015e 0x2dec1298acd18a6)) (q (w 0x7443518287043e 0x16ac152829f1dd2 0xd8406080cd05ae 0x3d4097466584ea) (w 0xdcc2ea412f81f6 0x1994162845d12de 0x4bc05785d30c32 0x84c32a8ab704ea)))) (q (q (q (w 0x23ba1b9c6270a1e 0xdce1b9850f9e02 0x24ea2eac2cb128d 0x23bc1ce83e50c32) (w 0x25640a4896087cb 0x25f40a489728ccb 0x186416586648293 0xd0c4e74665815e)) (q (w 0x199432a4689940a 0x19542e281248cab 0x2bc1f2827515e6 0x18a44b4437386e6) (w 0x158c2ba82c50426 0xb2c479437386e6 0xdce1b98d4f07cb 0x18a60be82c50221))) (q (q (w 0xdcc05786190292 0x17b232ac11102fa 0x5f41f286550c52 0xb140a445ed8222) (w 0x1a220a4c0af0c32 0x353c0a4839d0b8a 0x4440be83730bda 0x52418786268293)) (q (w 0x33520a4c11102fa 0x1cbc0a4417d858a 0xa6605482988293 0x73433d865b18d5) (w 0x246c4ac8a5f04ea 0x3fc16586df11e6 0xa64057861f0c3a 0x5241e78111092e))))) (q (q (q (q (w 0x7340be8298839b 0x9ba0bec1110dbe 0x75c3c841cd99ee 0x5f418785db0533) (w 0x25040a48497079e 0xdce05489790152 0xa641cec2c512e1 0xc3c1e7849701fe)) (q (w 0xdcc39780af0c3e 0x3fe0a4811102fa 0x104a06ac3b701a9 0x446357821f173a) (w 0x1a0a058c4670161 0x3c244c941498c86 0x1a0a054c0ff0152 0x193454240ff8c5e))) (q (q (w 0xa66322821e82fb 0x19e2122c2450cf5 0x93c12243738cc2 0x64e0c988bc848b) (w 0x1c0437e8323181d 0x104e22c85ac8647 0x2fea016c02d0105 0x161c6c2408389ca)) (q (w 0x176e3568da888b3 0x30522f6c4df1d55 0x69475346278e5a 0x164e0e28592834b) (w 0x269a314c72d1d21 0x121c733465586e2 0x36605d80d88ccb 0x1eba344c6b31aa9)))) (q (q (q (w 0xc5c1a046c986de 0x1b3e4898bbe8683 0x2d2a03ac1bf00e9 0xdbc1d946e59a9e) (w 0x7be0f7888486df 0x31da1d9c6291be9 0x336c1a246e9867e 0x2260c38088868b)) (q (w 0x36c20c3c31b0db5 0x12bc213839f07ce 0x78c6a78287043e 0x179470b8005046a) (w 0x1a7c37b86a50966 0x3941528551053e 0x186c68841e38636 0x1ee0d0807a87cf))) (q (q (w 0x1ba2040c1a30101 0x3d40e545e58e46 0x1ba616080a88397 0xe365e386950719) (w 0x144c2928ad710f9 0x1c3e3938e7c8dfb 0x1bd437c86d50531 0x1a02184c3090533)) (q (w 0x2a23a2c4670cc2 0x1ca40644753858e 0x1d4c4a3475f8b42 0xaec05447539112) (w 0x1d4c37488870ea6 0x1a4c6b48d628ea7 0x158c2408727178e 0x1c3c4b780a9033a)))))) (q (q (q (q (q (w 0x1c3e3a988890ebe 0xdac45280a90582 0x1dee24b8ae88ebf 0x23b4030806708e9) (w 0x2a42d0836b0ef6 0x1d7c37483ad1122 0xeb610987530e1e 0x13ca23accff152d)) (q (w 0xe344b846e98e52 0x186c39383dc8e1f 0xf3c24b870e8ea7 0x25d454b470f8ea6) (w 0x822387c0a90e1e 0x2a4387861b0576 0x3aec3e9880708ea 0x82605484810706))) (q (q (w 0x125c1c682bb12ad 0x82438783cf0152 0x1b02104c213075a 0x75c1d5868d0dd2) (w 0x1d4c30d8b5a8dd3 0x1f4c40384750152 0x2a424083831d76 0x25c4160889888eb)) (q (w 0x1734394880308ea 0xeb41e782090dd2 0x12dc24b80a90426 0x2a21d6c9790413) (w 0x82610483ad1876 0x21f21d6cc9f1555 0x226223ac199033a 0x2ea444841f183e2)))) (q (q (q (w 0x97623d825c8b9b 0xaec374c2c1110d 0x2a410487190e1f 0x1c6436582088e33) (w 0x17d474487028d97 0x210c0cc874109fa 0x24bc37e889b020a 0x1d142b18325113a)) (q (w 0x23d445a82c11132 0xc6c5a081d71e3e 0x16ac12482a1060e 0x2f1c5e586930d32) (w 0x244c24084970e4e 0x2a41b582090182 0x1b2c05d82130e32 0x142c05486cb0c76))) (q (q (w 0x1482082c497096e 0x31c42d08209044e 0x89e08287290e32 0x92644d80cd1181) (w 0x20bc54b80fb1139 0x71c12481f10c36 0x1a6472382a1177a 0x82406086bd0d26)) (q (w 0x31c424b83ab0152 0x1c6408287291006 0x25e2082c2270426 0x41462441f18582) (w 0x86408841058152 0x18644ac41119e3e 0x186444d420992ae 0x2de405442199132))))) (q (q (q (q (w 0x325c10f40a9820a 0x18644e341059682 0x18744fe42278c3e 0x315a113c227138a) (w 0x7040e289270cae 0x38641e38e988493 0xdea18dc21b0cb6 0xf1e00880150016)) (q (w 0x38ca285c69b0de9 0xfec53945218aa2 0x17d632d868087f7 0x1bc31dc02f0969) (w 0x98c1b246cb8736 0x16b2184c3150612 0x10ec3644365934a 0x10ee21d8eae8d93))) (q (q (w 0x1de03b80e302c9 0xda2071c5cf164d 0x7920aac36302aa 0x5961038e95046a) (w 0x1bf629d854d1089 0x200a381c247043d 0x2e5c4bc87198e56 0x8c6118821e8e53)) (q (w 0x15b424386cd0a09 0x15b620f839e8a0b 0xfec656854d0a01 0x23dc4be8c8f0d5e) (w 0x175439443fb91a2 0x175603187fe8a03 0xb14280c5011111 0x27606e809c8d9b)))) (q (q (q (w 0x2e5a394c2bd0a01 0x1b34394895d0e32 0x221c15f88a08d9b 0x221a394c5010d9a) (w 0x1c6428086cd16aa 0xffc1fc45018e52 0x4400a837487f3 0xe661cd8399081a)) (q (w 0x55214ac2cb0529 0x10441ec439b835e 0xc54398839a8d9b 0x1c6607d8b8c8737) (w 0x165e1ff84030b2d 0x183a394c7871a19 0x1bd437c86d50c8a 0x1d061cf8e108c1f))) (q (q (w 0x38e23a9c2bf12d5 0x1d7e31e839317e2 0x1dee29d848d0959 0x183e2a881a30c1d) (w 0x3c923c8c1030981 0xb147464797858a 0x41434986168f5f 0xc3c56783190a16)) (q (w 0x129625285e68c2f 0xa723dec6df0f2d 0x299434f87cf83a2 0xc3c13a8ac90a7e) (w 0x21dc02d89ca8a7f 0x205e021808e8fb3 0xd2e10a82170695 0x18ae18983390c55)))))))) (q (q (q (q (q (q (w 0x20a608180fb10fd 0x1bca417c69b1881 0x5941038e950c92 0x218e2a88e348c93) (w 0x21964be82bd1149 0x298a440c46110cd 0xe62252c63d094a 0x10b66dd842d0da6)) (q (w 0x3a2461c53b1085 0x12b2471c00b002a 0x15ec71248ed8d3a 0xa66635829891df) (w 0x30a478f8965043d 0x246631e869b0daa 0x246e13a896518d5 0x36d2497c33d1c4d))) (q (q (w 0x5962a186d302ca 0xa721f2c3e51105 0x24e60df81c3061e 0x238a49dc2cb1e31) (w 0x29f441b857b02b6 0xf2a0adc543149a 0x1d021e5c451102e 0xf2a228c5431b5e)) (q (w 0x25620383ff012a 0x1f821e5c9190859 0x199c497457b861e 0x1d062438e868ccf) (w 0x2b3c0eb869f0539 0x23402747e1861e 0x23605980e8809f 0x41240bc40d06f1)))) (q (q (q (w 0x1a4c32448378632 0x31aa324c275178e 0xc5430748e384c6 0x23040ca889a862b) (w 0x24840c4887c8c1f 0x65445749198b52 0x116c29485ae925f 0x1ef614787bc8a53)) (q (w 0x216a132c265043d 0x1bd249ec87d032e 0x28d41b248ed91da 0x193433e436594a2) (w 0x12f401c836e92cb 0x196c14c40398976 0x16a422985130d02 0xd9a1b7c72f0b5a))) (q (q (w 0x1cbc57344bd8306 0x18941f38a0692ff 0x1e041208d86934b 0x9064d283e718ba) (w 0x3a842d683d10981 0xafc3cb43d18a52 0x14a65bc86fb0dbe 0x2c4229fc72f0a7d)) (q (w 0x14fc43f8c3714e2 0x229415f88871106 0xb1429482131116 0x9746358cd68a53) (w 0x60c3978315127a 0x394040425d9106 0x249c4cb88c912c2 0x2de4294408191d6))))) (q (q (q (q (w 0xfba294c889062b 0xb2c29447978726 0x258a4d3c315128e 0x37a453f45c58b8a) (w 0xb344b149c7934e 0x14a418a89c713eb 0x9fc46a8094938f 0x1b4c5bd82530c86)) (q (w 0x2b3c14c83190df2 0xc3c564827511ee 0xc8458a84531bd2 0x2b242cc8719036a) (w 0xc3c29f8ab71a72 0x23dc4be896319aa 0x84c2d084b70dbe 0x17c44d38529062a))) (q (q (w 0x25629482cd138e 0x158c16685c512f9 0x84c18a89a7012a 0x9d41b740958a52) (w 0x84c35b88390fea 0x25418a897311ee 0x166618a852913ea 0x158c2b283fb13e9)) (q (w 0x14a418a89730b32 0x29941af4095812a 0x27413987fb00f6 0x2344433855100ee) (w 0x23dc4b188af1dca 0x6740c183150426 0x2540cd818b032a 0x91458c40778a52)))) (q (q (q (w 0x145423888c280f7 0x18f41c9897f1236 0x1cbc10c88910526 0x220c30c85f10dbe) (w 0x222c10980770c3a 0x276280889a812b 0x272122c2bf12b1 0x14ec4544095812a)) (q (w 0x25fc48d8471085a 0x82452f894f0686 0x187430c86df11e6 0x140410982cb0e5e) (w 0x25ca04ec09500ee 0x140404e8293858a 0x25604a893b012a 0x276211841f0bcd))) (q (q (w 0x171204ac86d0129 0xc5610986fb0f7a 0x6e4445830f1899 0x3baa0dcc89903ae) (w 0xfee0eb88910726 0x6e41fd82c312e1 0x1dc30e86190426 0x25a4187834287f7)) (q (w 0x23dc4b18e7319aa 0x18742f886df058a 0xfea211c3fb00ee 0xfee04a8423059a) (w 0x2944216cb111111 0x21fc1b787ef146a 0x3c9429f82750ac6 0x1b7c44d88831116)))))) (q (q (q (q (q (w 0xfec04a828f0426 0xdbc1908b128a2b 0x9d456485630e32 0x25f44b9830f0a7e) (w 0xb1447b896319aa 0x84c36f83150a2a 0xb0c04ac3fb012a 0x25604a82cd1112)) (q (w 0x82603b82bf0411 0x1dc18ac61d1121 0x148423d885e86df 0x222c12e872f12fe) (w 0x82431e824506de 0x1cbc29042458426 0xfee4c188b706df 0xdbe4c6836f0c1d))) (q (q (w 0x25fc290847b10b9 0x11ec10845158e5e 0x1454469886904ee 0xdbc30e83fb0726) (w 0x9140ca818b0336 0x84c25b82090c7a 0x226a104c18300ee 0x2541048423058a)) (q (w 0x2224290892e8413 0x258c66a8e730c7a 0x25403b86df0412 0x974747887c8413) (w 0x187c0f188911116 0x1dc10985010372 0x234203bc209012a 0xb1447b89630a7e)))) (q (q (q (w 0x82403b85010316 0x331a03bc0950426 0x1de04a8077033a 0x25641b825f0be9) (w 0x3a20dcc3151135 0x1d142cf4209816a 0x29fc13181a90da6 0x10c1f54211959e)) (q (w 0x1dc44b424587ea 0x2a04216887e84bb 0x28d45288cdf0ef2 0x150c36f86b71062) (w 0x84c10c888b1106 0xb144b7431584ba 0xfee03b831506df 0x251a211c93911e5))) (q (q (w 0x15d4416442d8b8a 0x1de438c88d112d2 0xb14216897d128e 0x84c18a82cb0846) (w 0x5942cf442d87f6 0xf9414c815b049e 0x84c13a8543096e 0x20da0adc44d0352)) (q (w 0x314c0ad89390422 0x10b42758d1d124a 0x3bb410984b704ea 0x56e1fd854300ee) (w 0x56e0ad8ef50629 0x56a0b2c07706dd 0x39c3ff42118586 0x8461088888862b))))) (w 0xf9623384710015 0x1fdc0591a31 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1121527164602957921),(1,6235476935654773530676),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,38388006895679902000398401),(13,75264155698213596261949609),(14,99135754459968184181366789),(17,7674638256168252850309),(21,16711868629),(22,108313439338637),(24,8449626715836416032917),(28,56826647007791321735487001621160362056),(29,129659876868988179732037639),(34,136901278285876),(37,9076798002144061571207),(39,59848285179029953738506375),(47,972888033719361671),(50,62871559003799854209179781),(55,1031448573777313925),(58,9445746381770133381279),(59,1139527811834060887),(61,9445795921365967380616),(64,628937921492434644307047333916),(65,1040455223679312073),(67,38365811920806453636391324482660539411576364630033),(68,389300641935232441916208542080267184160785),(70,810733704968315012),(71,4422080338314117699579800034803847),(74,633901773195591994376843501730),(78,125909249695949),(79,14647012062339038109700),(84,16979255381),(86,38388006895679902000422967),(87,66527433515093),(88,1153048512093036720),(93,67),(94,8191327264457945768071),(100,1153058400247545910),(101,14942159953224739758086),(106,127007486189734),(107,15385147560759206117436),(108,15717068780756244143063044),(113,1040457422299799716),(119,1157564209099112512),(123,8191327264457543114887),(126,1013416031178530973),(127,633894216855781051937538490544),(130,77380587498728999716487330),(131,815233455163146264),(132,38388006895682650443800607),(136,42540468468895521613713903614246068386),(137,29319919505397767626555414),(138,77379554359460933129224351),(139,8701468188776658409987367395074069),(141,257517825444211009154460098580),(146,139646433435673),(147,62871263855894124295159943),(151,7121168344774290382871),(153,17114800353),(159,109955995050009),(160,972894631594926228),(163,77380661402821424720396447),(164,1153060606788083888),(168,837758051981418645),(170,77380587498735597725696160),(171,314474552489432276284576596023),(172,12986944728738600050713),(173,626467181525704891136054321216),(175,8449478080004202184840),(176,9335065917328211648672),(178,9335061424719673352217),(186,1139528917520589001),(187,139103590695076),(189,12080586804),(190,72238003744461302576939040),(195,139100368904339),(201,8264843959344669401113),(210,8302003224201131188381),(219,1315079681447600132),(220,1035937873579024408),(221,12987070831176628568093),(222,12544348973408069525524),(228,1031448572972146821),(229,3579082729299630088217),(230,77380587539267994372153506),(231,1648386740299874350),(237,99517413433477),(238,125909249466541),(240,810742502202318980),(241,139102516584605),(242,1026919682631049348),(247,6678288861016759713816),(248,136347495440409),(252,8449599696438547423365),(253,126455515504774),(255,129757741858885),(256,14610298737421724516418),(260,810733705236750468),(264,626467181525704891136054321176),(265,168),(268,1035953266741813272),(271,102266259734690),(274,13134550210374361653293),(275,1035953272043544681),(280,851282595832701090),(286,3514711),(287,13208337187768711503919),(288,487322567291501352247799435107966036549698),(290,972891882211803271),(292,15503483006),(302,9335061424719673352216),(304,564564738657337360201624387716),(306,837766849014022289),(310,869291495843684413),(311,106115355779234),(317,1153061706232570032),(319,119860593524790),(322,163425616602537183589726994436),(326,77379554490087314904318097),(329,126451958202393),(330,136352327180313),(332,9445872497404247654562),(345,77380587620352029118234676),(359,136905708200137),(363,9445872497404247711892),(368,972891332455989384),(369,314473646274736963223181312038),(370,1121518367436087446),(371,126034501659974905484714052),(372,75564874335441879278280861),(379,14020088513049064284205),(382,262462633392378466706752110620),(384,2089209),(385,262470492295739760873408970758),(388,633901772789642017668414570653),(392,1139536614907412644),(394,7859128208856238309400),(395,851279847053607069),(396,1153060607593193645),(397,69823362217059868673933481),(398,38387896215219308503482400),(401,63473212966837899587181743815665393708),(412,1148524020670759074),(416,77075699505508196780597405),(417,77380587539272392754299042),(418,945824577910268267328631742508),(419,139650863194270),(420,140204444491992),(421,139650795937950),(423,1711437685778645084),(430,9408965514402811355326),(434,1022644862607760090003017424928),(437,17114833145),(438,869296994006646920),(439,123153423269913),(441,1153051260939264175),(442,887298196832829572),(443,896305396087570564),(444,950348591616016516),(445,124804368744580),(450,123151745294361),(454,1139547610292060360),(460,1031444175731146949),(461,9335065932172423872669),(462,125352446558233),(463,1026932878649892996),(464,1026937276964839556),(469,77380439965325850861543593),(470,9445881522749269713084),(472,12027664488512367419398),(473,76472860093848946206097584),(483,124809201172684),(484,1035941177416278150),(485,633901773933502296321089151138),(486,1035945575865442438),(488,4416026723708335058790433744596611189560229897),(494,140754199298102),(495,544758000333999643855835906182),(498,119860794826885),(499,13208364209366677250121),(507,38386789365533937760411668),(508,1144036915261579422),(509,99135754586070623149301765),(510,15053020595190753755202),(512,923326993851793540),(514,932334193106534532),(516,1148556458747240655),(517,986377388634980484),(518,119860593524899),(521,12986944728737727643665),(523,8301904120816986218653),(524,15385147574503101579341),(525,881516070503235683983752314957),(526,126035128835749417312296977),(529,139101174259764),(532,1026930679424852100),(535,1067447680156934276),(536,38388006895683748747452445),(541,2251609936497299083896645445173292),(547,4990042280206309504225034221305990),(549,14020088513049668362285),(552,626466576952128180762808254664),(556,1148538315932745878),(558,1026930674324283446),(565,9150598490336890331256),(570,85768417058849),(589,140753327743152),(592,4362518581),(594,9335174023513498132693),(596,8449626718586067517589),(606,1153027620231053345),(613,9187518998430524686487),(618,999917878962077846),(621,1013428127551529110),(635,17046683769),(639,12986944727088527310875),(640,16980435124),(641,810695765172363287),(642,15495837029652341907482),(644,1153061707239112879),(645,1153060608063275196),(646,16980582615),(647,1581219),(654,1153060609539670204),(663,5192923324203904674261184871137439),(668,9150598491985956544632),(671,9334921795542260662431),(676,125907840344228),(681,6936791013416493957144),(687,12986944727088862855199),(692,12986944721041146249247),(694,1026935627428962436),(699,991285),(701,9335165016312028504233),(713,16980418723),(715,1008928926440464542),(717,1153060607593439420),(718,130857387475110),(721,215426352397781691466688806934),(725,135802303979668),(729,1121518367436087431),(734,1130525566757953671),(742,900805693085909013),(744,15436906723),(746,6235657102183212564504),(749,139104932864215),(753,105557411667993),(754,77078097798422106008182941),(758,1139534415213011077),(769,1139547607807819828),(771,15385134050509878386741),(772,141303954710553),(773,1121531559226081332),(776,8412688192242479177875),(777,74357461319992925010313350),(778,1121515610669908022),(779,5192923326018289572905703567573154),(787,139103322087600),(788,1139536614907257008),(789,9408979023550479835298),(790,881501563393400308432514744324),(791,71637267500358471861739718),(792,12986944727637813633041),(796,32947139744644019507281964),(797,8117540287062857785477),(803,1026924081684324520),(804,633901773859710801581002006694),(805,1135037413527748780),(809,13423345736),(810,32039670540121858879045636),(818,1540281106178498585),(819,9445881507353221144751),(820,1144045712428351662),(823,9408979023550479843490),(836,8523395679381877997718),(838,9113723013288842141860),(840,1927607717301207090),(863,140754200223945),(868,33551454954395203388096516),(869,8449626720235536687237),(870,99135754496000829826842632),(871,815247201408360596),(877,103366241001619),(878,1157563659410440256),(882,846776247426293908),(884,98960409026612),(885,37782916796576829731733536),(894,9335169515514951745656),(897,860289795288826018),(902,1153061708313116862),(903,12080128055),(905,954868679756406809),(907,9372022476213258363054),(908,86867257270295),(910,1139541011276013700),(916,33551602663459632861003820),(925,37783396443450691880722449),(926,138546787033113),(927,1040455773166313607),(928,2150150844642001512495151921020932),(929,1787965337157812228),(931,9445746397716005191881),(932,1823994134176776196),(933,1842008532686258180),(934,7748447747163028619411),(935,1878051627853185044),(936,1139547610896007344),(937,116556353404981),(938,1157564758922084416),(939,262462330902642123870004674578),(940,9408956494009484279928),(941,1144031963700273247),(942,1153060606586691772),(943,9335083944373252595860),(946,3514649),(947,3547417),(949,9298023808193663434908),(950,3547421),(952,3514655),(953,3547423),(954,3252517),(956,8301904127414525771935),(957,1139531116745236676),(958,3350823),(959,262470492148165809933201719312),(960,14499618272979467206722),(961,1783483730447679532),(962,1819512527466643500),(963,1842030525603495980),(965,14794766178158820032578),(966,14942340130748496445506),(967,126035128804232467466305562),(968,12617996332615760011295),(969,42539961376464455385942970261061509289),(971,8449568166842304348296),(972,3547447),(973,37480722203628425615786021),(974,3252537),(975,12618036865012607426579),(976,1116978477548609557),(978,1026900988382969956),(980,74357461301979076927676551),(981,8412530547011919970436),(982,3252585),(983,7121010734182777151540),(986,3449161),(987,3481929),(988,3514697),(989,1153060607526084765),(991,869298644079460514),(992,633901773084911525537613578372),(993,1878068121400131634),(994,1896082519909613618),(995,900800198816596040),(996,1148557009711120606),(999,846776247694762153),(1000,7121298999746992791697),(1002,3514709),(1004,9150485859658302169097),(1006,37783396443444095414935572),(1008,77380587539282838114705577),(1010,954843394345042004),(1011,864771401797632064),(1012,1134987379439861884),(1013,12618036865013211799574),(1014,1143994578694602878),(1018,3514721),(1019,963850593599782998),(1021,80273342496822),(1022,1035908187637710950),(1023,80273342496792),(1025,17181909223),(1026,3449189),(1027,3481957),(1029,3383655),(1031,3449191),(1032,3481959),(1034,1008886589873487968),(1035,65894242622850078675615876),(1036,5152261925422405871851823728074774),(1039,810728206269186100),(1040,141303954800664),(1042,16711950552),(1043,1860053722890649650),(1044,86867257516055),(1045,9445872496856035664072),(1046,4464575988282216226838),(1047,1153060608197550268),(1050,4612231011163079073852),(1051,9445872497403442348194),(1054,1031448024021803144),(1055,74357461319977529968500898),(1057,119860593524760),(1058,1117012568181407864),(1062,138546787131417),(1063,99517749108884),(1066,1909596069181636702),(1072,76473819464162810965336226),(1073,9445872513898264404125),(1074,17046683701),(1077,1013428127148531847),(1082,16711139352),(1084,9445746396616225038496),(1088,648571678091714614),(1094,125909249401001),(1095,8486403092793753395252),(1103,103367843486942513972305945),(1107,869283245211238428),(1108,981897982156111924),(1109,9445872506202488479932),(1114,1144000075715485717),(1125,5192774758099788792620176973725712),(1126,1153051262080065712),(1137,1139516821281841314),(1138,1153027620096704657),(1142,77380587498748243787415740),(1143,9445881521098727366875),(1144,139104932864213),(1146,1008892084881104917),(1148,1108012515215138985),(1150,66498041337256560517398676),(1151,8412670170691841892436),(1152,9076798001593970114583),(1154,71939609680760917881831558),(1155,9445746397716005191887),(1156,77078319199902630703136940),(1158,1031430430090764457),(1160,1148524019999588512),(1161,12148039828),(1162,14093884498193632993367),(1163,1139547609687924917),(1164,106391227947139211830419487),(1166,269902967459890680502558244892),(1168,12986944727638752878617),(1170,9445746396616023679136),(1174,7121298999746992775313),(1180,139101174407331),(1182,702640713216827416),(1183,59485062437019034444379789088444694532),(1189,9445854485206171025608),(1190,9408970012502665863330),(1202,129756332163183),(1203,9445881489758954578080),(1211,54708505568571484302647369),(1216,62644331958884154706329068028169887814),(1224,124826276812127629019258942),(1228,69521204585161854402232454),(1229,1720506457818873918),(1230,67405584369311056089612424),(1231,103366241173637),(1233,12544240884268099248148),(1234,13208904643520984965193),(1236,4990042282019735149658621567631494),(1237,102762421323924269040902169),(1238,7563957791726800871560),(1239,3579051200253008257049),(1240,206716307021897),(1242,1116972980930379896),(1244,257520848017045989605989679112),(1246,7221379674952900441184299689615428),(1260,981901280825409620),(1268,981902380337037398),(1294,12618036868861838114889),(1295,37783433305411993916112928),(1296,846776247090651269),(1297,1720444885033271358),(1298,14093884498192558907423),(1299,1540282755446382614),(1300,1878069770868924493),(1301,1720444882952806462),(1302,3416421),(1303,12618009843414641926169),(1304,869294245831483540),(1305,9408812373322977894598),(1306,3383639),(1307,314470019275912684101796749334),(1308,14093884498192760234015),(1309,3416445),(1310,31133566520768538924982345),(1311,1589839396126687324),(1312,37783433354953239219109920),(1313,37783433323428041827393568),(1314,1153061708313116883),(1315,1032498818955718821412696924228),(1316,21103583736698346516996984514950627336),(1318,1153061709319676109),(1319,9445877009802451091630),(1320,3383679),(1321,3137917),(1324,7969952822025367224453),(1325,7969952822025367494789),(1326,9261238419633185661061),(1328,74961702832839809687953528),(1330,869299742987010207),(1331,13208364209916567396422),(1332,8006697641899207491636),(1333,8006751685094735937600),(1334,977347095474798616),(1335,977347096280104984),(1336,25703686248),(1338,1616859343012642866),(1339,9150310206077084893214),(1340,12618144956902162473030),(1341,274854729019115366590001463342),(1343,1148557007965921461),(1345,2251617368972795316747496375877660),(1346,38387896273767753061204000),(1347,1724931989905735712),(1348,1544781406935744532),(1349,1540285504695230534),(1350,135805055565988),(1351,272378244514577835265767391305),(1352,17114800344),(1353,107598235323379625314820132),(1354,3416405),(1356,29319845709414273399390228),(1357,29319919527919614859722784),(1358,1589840494832894014),(1359,1720444885033402462),(1360,1927609368179343420),(1361,3449173),(1362,1711437685778513980),(1363,8302007727800893153481),(1364,1720444885033402430),(1366,12987070831176964505632),(1368,14093884498192558989367),(1369,869296994543542434),(1370,7969952819276588228756),(1371,1153027620096778400),(1372,1153060608197492924),(1373,1153060608666992819),(1374,262470492037476332793191841836),(1375,29319919527921814218211350),(1376,9445705853218019000392),(1377,4362510360),(1378,117110606307475),(1379,17046683713),(1380,1153027620231151785),(1381,7933005284632488460420),(1382,1108012517094187174),(1383,9445872513898734166197),(1384,8412616123095850721344),(1385,1013430876867567764),(1386,136347495342105),(1388,8117535783463566090397),(1389,972890232944377992),(1390,1153052360450580625),(1391,139101979811997),(1392,2924885),(1393,16643981365),(1394,7969952819276588228755),(1397,1134960438653132824),(1398,106114214822024),(1400,3449209),(1402,1720444883154198590),(1403,1139534415481462938),(1404,77380587521269540660576461),(1406,1148557008301629628),(1407,1040428282288341127),(1409,1144045712428294318),(1410,1071980420332527792),(1411,9224371956933029240979),(1412,9076798003793396162710),(1413,9150337241971252297848),(1414,869294245496037512),(1419,1153052358101770376),(1420,106114214838408),(1421,4686036011203080978492),(1422,9076816019291618558130),(1423,16711999704),(1424,2924887),(1425,702614874425565238),(1426,12987070831177568067609),(1427,1031448573777617060),(1428,9076816018191502762162),(1429,136905708183753),(1430,136904701550793),(1431,3449175),(1432,4686035992510107934751),(1433,257520848090832965900827885576),(1434,257520848017045989606123896840),(1435,257520848090832965900962103304),(1436,9445881522749001547998),(1437,711616573571530775),(1438,12885336089),(1439,1157561997727277081),(1440,1139514621721690274),(1442,37783433305410893599178784),(1443,1855551774141546556),(1447,314463067140644518311135330335),(1448,99517748903997),(1449,14094388902452416749655),(1451,117653515968537),(1452,1157562005511921688),(1454,124825428261900238379884582),(1455,140753461969069),(1456,1544788004811014176),(1457,140754200223957),(1458,116553870123033),(1459,9445868003702574022860),(1460,227806659927586938473215590408),(1461,9445602257235269116061),(1462,623989487689483388551901184148),(1463,12544240884268099321929),(1465,3121493),(1466,567044848352607465658708041748),(1467,114860497212360430753120276),(1468,991297),(1469,1153027620096827559),(1471,9445868003702573760684),(1472,140749300424785),(1473,140753461944496),(1474,9076816018191838306482),(1475,7748766872050519959116362566647870),(1477,103367843513964111937658905),(1479,1026930671908069430),(1480,129754184147025),(1481,272378244514564324466885181462),(1482,886453928013460644046087569431),(1483,12886376473),(1484,31133234447846165530722324),(1485,124825649627337670324174870),(1486,1040433780048076967),(1487,77378373754332164943773841),(1488,1711436584052219964),(1489,29319587432472643843104788),(1490,267426484283635819374929559620),(1491,9261373529272213880982),(1493,54708505568571483967103049),(1494,38388006841633956014825492),(1495,105565196288025),(1496,139646432878617),(1497,37783433354950489835978772),(1498,15200680126069894455316),(1499,109955995148313),(1500,12885336088),(1501,940942028867007175288410374204),(1502,85767611662357),(1504,12886278169),(1506,12544348967910376710169),(1507,16980582646),(1509,16980582631),(1510,864776896871931929),(1511,1720444882952634419),(1512,227806659411078104409348145160),(1513,16712122561),(1514,12544222866021097381908),(1515,96218610188421),(1516,314474552969101674194794111049),(1517,77380661164111952100982929),(1518,65894390187793823386845316),(1521,10330847735215691055112),(1522,255043456596755788029891911700),(1523,12544348966810663755796),(1524,4612122917624860639254),(1525,314473646274691918429740843030),(1527,16711999713),(1529,17282012679044234912215606724978196488),(1530,136904298913985),(1531,37782769240641937435402317),(1532,74357239914028594649227462),(1534,881516070503235676836121051156),(1535,10330856742414945779720),(1536,74357239909522245437104278),(1537,3468402264857574031380),(1538,869298643609600157),(1540,12617964804669589348377),(1541,9224480049372071608498),(1542,77379554359460933263442077),(1543,314470321470415540720478142508),(1544,135802303979684),(1545,5192861427202789063576067635724464),(1547,77380587521266241387438240),(1548,1031442526463664276),(1551,9445602263832338890911),(1552,77379554463065167451390111),(1553,9445746394417134690464),(1554,77379554476576516559077533),(1555,1116998268757663769),(1557,9445602264932722991264),(1558,9445602259984048185489),(1559,9445602263832338882705),(1560,69823657410009289765077124),(1561,1144051211059576896),(1564,7932901679850289528979),(1566,4686036011203080994878),(1567,103366240837765),(1568,1153060609606852796),(1569,968373436358566035),(1570,77380587377131808972079252),(1571,1535796200598241372),(1573,9445881518900173889726),(1574,124807187701924),(1575,124806717800596),(1576,77380661420849018577494191),(1577,1153052361591693488),(1578,1031423832416747653),(1580,8302021240249378193558),(1581,13208413748962578186278),(1582,13208332683068834390054),(1583,1148544911525945506),(1584,1013428676904665224),(1585,116558702747783),(1586,314470019275912684102266372134),(1587,9335065929974743187604),(1588,869283242392649744),(1589,1139516821281816738),(1591,1108016365720871110),(1592,140754200305865),(1593,8523409190730717003911),(1594,1134992872366907446),(1596,9298194926832661831741),(1597,1153027619627049120),(1598,1130533264211607716),(1599,702630267588354072),(1600,9298185943824139460677),(1601,14093884498192089202719),(1602,16711950537),(1603,38388006895683750760792096),(1605,12987079838376621506589),(1606,12987079838376621940768),(1607,869299739899117598),(1608,314466089898014508338383159316),(1609,77078171589914098054824056),(1610,309521885785499995704404811836),(1612,14093884489946423025695),(1613,990910679572709523),(1614,8117540287063797440669),(1616,9408812373322977894601),(1617,9445602256685983105184),(1618,8117540287063797440645),(1619,9150589481488032718968),(1621,62870636594536924620849285),(1623,136897654210614),(1624,9408708775685859303581),(1625,1711436584052031547),(1626,1711436584052023325),(1627,9150553421901131186296),(1628,16711139382),(1629,1148557009039663292),(1630,1153051260939010159),(1632,1139542110049312935),(1633,15385052987366054699085),(1636,6896281739058667973788143892611076),(1637,14093884498192559104071),(1639,869298644079050780),(1640,1153061707843240112),(1641,13134568226422474448964),(1642,141295566192694),(1644,77380587498735597255950484),(1645,210015244607582),(1646,136902620463176),(1648,1071983720075550921),(1649,13208337187768912502791),(1650,990910129817288852),(1651,905332389907144840),(1654,108312969494662),(1655,99135754568056224505602065),(1657,38388007003775639711367199),(1658,76170185763930494244798588),(1660,8117535783463230546077),(1661,9150490364358582894712),(1662,106114750791696),(1663,1603340298196131908),(1664,1720444884026376251),(1665,16711950551),(1666,9408978994413287415970),(1667,7859209291242790887558),(1668,1013428676904665284),(1669,269902968788186869195566759980),(1671,12064648055249806393410),(1673,9076798001594171441302),(1674,12544348975607361216585),(1675,9408947485158948569250),(1677,1153035865628205165),(1678,9445746397716005167305),(1679,1153027619290603581),(1680,1117012568382709880),(1681,68916741670855888258367620),(1683,9445804952206936891567),(1684,114852565098905084663398469),(1685,7708157486397782161131526119137362),(1686,1040457421158785193),(1687,138546787590197),(1688,77380587633839737786450082),(1689,74357129233564152391516306),(1690,38388006895683750760775712),(1691,38388006895682649101434911),(1692,1153060607123431581),(1693,1148554809681100897),(1695,122408425186410819356295234),(1696,119688342092277903713206338),(1697,38386973864499874327928857),(1698,16711999681),(1700,12987070831177568526368),(1701,12986944723789791100945),(1702,1071983719337238694),(1703,12617949347),(1707,1134960438653132854),(1709,869294244891959444),(1710,968391031363379333),(1711,68916741666351189388239046),(1712,7969952822025031950483),(1713,29319919527918515347783700),(1714,65289669010057028514799751),(1717,136904499511396),(1718,4219216619733235869011128433573952),(1719,9445881521099733713071),(1720,7859128224801036189853),(1721,7895918079571503816727),(1722,12544348966810663755801),(1723,108202698242201286787850313),(1724,107599010100150317097787465),(1725,16711868617),(1726,1067478469435760772),(1728,13208337187768711651407),(1729,9408979023550479769762),(1732,9076798003793396162695),(1733,1148538315999994054),(1734,14093884496543895789647),(1735,12544240884268098854917),(1736,28253823080),(1737,4464580493531446640672),(1738,4464580493531580956704),(1739,1076486768202145926),(1740,16711876801),(1741,136903493492929),(1742,140754200305877),(1743,140754200207561),(1744,12986944728737324990481),(1747,77379554490087314904653984),(1749,1035950524204638342),(1750,31133566511758590756855830),(1751,990910679573217413),(1753,314474552120465838824252162068),(1755,1139548160047980764),(1756,206716307038281),(1757,1153060609606852828),(1758,16980582616),(1760,99135754586077220420763656),(1761,124825428261900238379860023),(1762,29319919527919614859411478),(1763,13135149190774271000644),(1764,7342691439533838475398),(1765,1121527164602982497),(1766,1139547611432943809),(1767,314474552489265612859512143894),(1768,139104932790487),(1769,8006846303024618815652),(1770,36573843403010710727557149),(1772,12617996332616766644255),(1774,37178048044889095121666070),(1775,309514329740872988338164072470),(1776,1031432078955454612),(1777,1135026966690889852),(1778,12986944727638283100185),(1781,129757876101284),(1782,17114800374),(1783,129757876101316),(1784,14020097521897586565149),(1785,9076770979996407218326),(1788,16711868609),(1789,17114800359),(1790,1153027620231151791),(1791,8449559153044570308740),(1792,9445746397716005183689),(1793,17114800321),(1794,1013428676904648840),(1795,1139536614907412668),(1796,1648386740299874343),(1797,126035018141776923609833493),(1798,12544222866020157857817),(1799,887312492832915590),(1801,633894518238582130567208517792),(1804,127005338443912),(1806,8117540287063193264261),(1807,77076142299428508119875679),(1808,1148544913740783817),(1809,1031427680908943508),(1810,1153061709118496990),(1813,1148548762367180998),(1814,38388007003775639040221215),(1815,8523368657784919343254),(1816,2576128490155799620174094440783916),(1819,38388006945224996063715360),(1820,8449581680390569533588),(1821,215421516141055859897210675204),(1822,9445872513899807908013),(1823,1139534415213011140),(1825,999917878961823879),(1826,1720444882952626235),(1828,8006792257076216881216),(1829,38388006954232195318456352),(1830,532533),(1831,959366236768223379),(1832,1013429776953188487),(1833,77380587633858430155210914),(1835,12986944728737324982289),(1836,999917878961578119),(1837,31133566520765789206003734),(1838,37783433305411992103944221),(1839,12987079838376688615455),(1840,116010624778388),(1844,1121515609998917656),(1845,136905774383158),(1846,567044848352715553701045698645),(1848,1157562007659970644),(1849,1035953266741813302),(1851,9298059812248247607377),(1852,76775497444674020832575662),(1853,130855843766437),(1854,140754199494710),(1866,96768366002309),(1869,4503229787095005882048728666259588),(1870,1026926274868076569),(1871,1035933474257035289),(1873,1144019866924539929),(1876,954875284611965077),(1880,1035941177416278183),(1881,1711437685778645052),(1882,12987079838376689066064),(1884,309521886043794948981476966473),(1885,12544240880419607224340),(1886,15385039471619370270793),(1887,14647106653327127003140),(1891,12986944723789992796192),(1892,9408911458013143376062),(1894,954875284611965065),(1895,8296352310013454361379438493581316),(1896,115465033918169381509677135),(1898,14093884496544365289527),(1899,13134550211474074664996),(1901,9408852910117402279960),(1905,59847953106111429574983815),(1909,139103590449316),(1914,105561236963353),(1917,1035947774888738918),(1920,12953395363),(1921,9408708777335999340706),(1922,77077322904560024413290656),(1924,12885893184),(1926,138546787590199),(1927,16912449657),(1929,1572985),(1930,123153423269941),(1931,77077322904560024413290653),(1933,12885893144),(1934,12885893175),(1936,8120614965),(1938,567521727064997912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10b61d4879f127d 0x56e0ad82cd0421 0x164c2a183cb1b6d 0x84c0ad825d0e5a) (w 0x251c39887e08423 0x5942a182c512c6 0x84c0ad82110596 0x226c0adc211059a)) (q (w 0x5940ad829282cb 0x59613987d082b7 0x1de03b836f04b9 0x20da108c50102b5) (w 0x1b212ec21d0436 0x185c0d88e950086 0x108c0b0827506da 0xc6412e8b9d1e12))) (q (q (w 0x1dc2a1815b0e5a 0xa4e1098211051e 0x2521b6c93911f5 0xdb41e5c72d08f2) (w 0x1dc2a1815b0526 0xc6a149c2130422 0x220c41b809508d2 0xb3439685430632)) (q (w 0x84403b815b096e 0xf2a04ac2930426 0x25416685431106 0x56c10882130526) (w 0x1c9c077407780ee 0x28d4405842c812b 0x15c02c87ef01df 0xea459b85ad02b7)))) (q (q (q (w 0xa4e47888a08423 0xc6624584df09a5 0x31ba1b6c38319fd 0xbe450f43cb8cb2) (w 0x14560ca842d8a56 0x2a2a290c73313f1 0x16b2294cd81086a 0x163c1e4419f833e)) (q (w 0xb8a2a8c4d709b2 0xba2171c32f03d6 0x3762174c6930d32 0xbfc13745998aea) (w 0x31ec60f81150b3f 0x17d61258c2a8b8b 0x2e416e81530275 0x185e37a860f82de))) (q (q (w 0x1d1a3a2c4791055 0x1d144ed47478a6e 0x172c3198ba48f7b 0x1bc450483830c36) (w 0x36dc35983a31402 0x5bc4e58b0909aa 0x2a44f58af70e8e 0x16fc22986d30f7a)) (q (w 0x1ef636185370b86 0x1dc44982cd1309 0xb3444a47d18152 0x87a415c9870fc3) (w 0x3ac41e48257001e 0x101c58484d50d66 0x1d1c33b866d1056 0x4e40b7817302e2))))) (q (q (q (q (w 0x170c0d487bd0fa2 0x1bc437a82370b7e 0x20aa09cc6d30a6e 0x1ef43e8813915ee) (w 0x4e629b85c30352 0x254a0b7c21d0275 0x15dc0bd41718596 0x54e0a986f482e7)) (q (w 0x4ec26a800d0791 0x4ee37a82dd0c1e 0x1b4c2e1815315ed 0x2a441541538a6e) (w 0x4e42e181b302a6 0x87629b85bf08fa 0x2c2402580b9021d 0x124457b813b0d66))) (q (q (w 0x4e420388950173 0x6bc36987470152 0x183e29b85c3043a 0x4e436984070171) (w 0x5c429b85c3035e 0x1b4c10e8acf0c1e 0x2e63a380a90a6e 0x4ec35986171611)) (q (w 0x14dc2e186d3080e 0x4ee0a98af70272 0x261c0a9c2c112d9 0x4ec36189ea82e3) (w 0x16fc23c80b90152 0xb0c4b540b98a6e 0x261416b8950843b 0x48416682cb0182)))) (q (q (q (w 0x23fc35b883b0ece 0x26fc6db80f500b6 0x2364449886f13a2 0x183e29b86d30e8a) (w 0x185e4c28077130d 0x254c288830702a1 0x1b4c03b848d18ce 0x1b4c37a821d0a6e)) (q (w 0x4e430781b10c2e 0x14dc2e185bf0306 0x144210ec0b90276 0x12346338daf0412) (w 0x6b410e828f0ea6 0x60c2df86d30c1e 0x2e409c85370b86 0xb740a841ad8276))) (q (q (w 0x1b4c2468c670a22 0x28ac26141518a6e 0x1dbc3b88b2f10ae 0x15d408183a902d6) (w 0x25ac4eb81230662 0x1aa4355851113be 0x26fc4ed86bb0d2e 0x1bd40a888d913a2)) (q (w 0x60c369813b035a 0x2e409c85370b86 0x2e629b85bf08f2 0x5ba09cc2cd1de9) (w 0xc4c37c413b8026 0x2a44a941518c8a 0x23c4449416f92a2 0xed426941ad9142)))))) (q (q (q (q (q (w 0x3a54036820a8413 0xb761c18cd2843b 0x8262be84e50411 0xc1e272857d1b4d) (w 0x2c1ba8bdd1a11 0x130e2728011002a 0x183e4f480a913b1 0x185e22080110791)) (q (w 0x2e2146c57d0519 0x160408740b98af2 0x1fec16287fe8b03 0x134c2c084d88d77) (w 0x101435d88450d5a 0x1cc427280b917ba 0x15f472c83f28e8b 0x1d143a3ce510022))) (q (q (w 0x1cc427280b917ba 0x136c0d4810e8e8b 0x1d4e007840d060e 0x2f743a2874706f1) (w 0x1cc427280b90ea6 0x81610282128e8b 0xc4c187835903ca 0x1241f6875d0722)) (q (w 0x1cc460b846f007e 0x2e9a3a3c3bd09ca 0x1d7637887538d26 0xfb43b7c0610425) (w 0x1cc42a3875d084e 0x1d1c1de846f09ca 0x336415e881e8e8f 0x10043ff87fb037e)))) (q (q (q (w 0x305c0d780eb0e8e 0x1cc43a2854702ea 0x54005874589ca 0x1d76002810e8e8f) (w 0x198e33183c11c55 0x28723b8c1b10149 0x1ef624082dd1642 0x29923e8c6b714d9)) (q (w 0x313c037481f8626 0x145c1fe406f83be 0x20ae0728ad283bf 0x20de34c86a509a5) (w 0x21761bb837909a5 0x217e4b680a912d5 0x21b60d78c0506c5 0x39e2461c1e71cb5))) (q (q (w 0x274a46ac3ff083e 0x1b9247fc0a900ee 0x192c33e46e58f7e 0x24be18680ea9237) (w 0x7140e0800f0c25 0x184e15b882c8383 0xe9e6c083a707a9 0x127249cc4391579)) (q (w 0x6fc593493b890a 0x65c6d041c5838a 0x24fe22083c8832f 0x1fea4bfca71153d) (w 0x2400989a78582 0xb144da400f801e 0x27661958d00938f 0x1fea4f4c2c51105))))) (q (q (q (q (w 0x343c1d849f5858a 0x284621188fa8763 0x31c2525c2bd0ff5 0x6a46104a558e6e) (w 0x15e429a85c294af 0x14c441a87dc94bf 0x15162a2882a8fbb 0x20ae2a085350819)) (q (w 0x33e06280cf0e91 0x26d241ac4e30961 0x137c2564a638596 0xd9c4a6836294e3) (w 0x292c3ff494d8e1a 0xd26276834894e7 0x12a53ec0fb0ff5 0x15e40254a818afa))) (q (q (w 0x1b640888e2a9517 0x389432b869b0dae 0xcf418f41118e42 0x3b6a18fc2d9042a) (w 0x2eaa221c44308e6 0xedc6af4a978a62 0x2a42918a1a9557 0x28b45498498955f)) (q (w 0x1cd47514a93952a 0xf42569c6c312fa 0x1fd409083fb0e86 0x26ec50a87650f72) (w 0x65407d83a90c36 0xe0412043d18f3e 0xf4440483818bbe 0x3024260843d090e)))) (q (q (q (w 0x26ec51a880b1736 0xea430d85cb0be2 0x5921e8c9ef01f6 0x1efc10f875b066e) (w 0x82c0f381f31cb6 0x14402d887b04e6 0x1d841608121132e 0x2814493803507a2)) (q (w 0x27bc07d84ef139e 0x13b44fd819509c6 0x874616875a82cb 0x2dfc326824f1726) (w 0x1b94187825b0e6a 0x281430d85cb124e 0x273c27189ef0752 0x3a8c27689fb09de))) (q (q (w 0x1fb406f8289053e 0x27bc45280fb02ca 0x10fc120416589c6 0x5ac0b683d309fe) (w 0xaac0908d790bbe 0x1dcc51688110fde 0x28d472d8b930ece 0x15943f187db0fbe)) (q (w 0xb04040818b145e 0x59446481e31436 0x13b44fd89611376 0x281430d85cb0be2) (w 0x3ec27789cf0752 0x20627189ef114a 0x30b4326875b1725 0x118443d87350d02))))))) (q (q (q (q (q (q (w 0x27bc1d4892708a6 0x35dc243838082cb 0x28d44058c090982 0xf6c3d987b1145a) (w 0x1b9412d8165023e 0x25844dd8927132e 0x172c2f884ed13f6 0x273c1d48a050c36)) (q (w 0x138c4f780fb09de 0x229404082c10182 0x15c077408193be 0x2044be40ef80b2) (w 0xb043aa8a188103 0x2bfa08fca191006 0x47c452416580ba 0x2b4c0408a0d12fa))) (q (q (w 0x71c0eb81d503a2 0x20650c88a512c2 0x47e22d85270b5d 0x293a0b5c3c10795) (w 0x87610a822b046a 0x18ea040c0811289 0xe4c6ff40338066 0x1154089422b9c72)) (q (w 0x122c41a42ab8ac2 0x2064328080866f 0x171c29a85410c2d 0x113426943818b86) (w 0x13521e5c6b30c1a 0x2a1e8c449089a 0x2fe21e9c54f0a7a 0x21e221fc6b30782)))) (q (q (q (w 0x123c6b044ff8a82 0x20609280808b87 0x16bc2d4843508c5 0xb6119802c88c7) (w 0x2c22040c0811149 0xeec68442338af2 0x1b9629e84ae8c77 0x12ba244c4890e81)) (q (w 0x37423a0c48f01be 0x2dc1bb475589d2 0x1c846684765805e 0xffc20385569013) (w 0x21e62b18d34906b 0x2a43dcddd1509 0x25a4a2cbdd076a 0xdac4af425584aa))) (q (q (w 0x26ee129821e86d7 0x251a502cb97110d 0x1ab46e646e98dd2 0x253c502895f09d2) (w 0x28164af849702de 0x1ad45028a691b79 0x230c3244a0592be 0x1a5407d84a512ae)) (q (w 0x25646de8bc7110e 0x25842b18a050a02 0x1cac25b816f06d6 0x257c4a386e91292) (w 0x11dc0a4436b8426 0x182e356860a8293 0x3a21b5c36b12a6 0x6ac4724649800a))))) (q (q (q (q (w 0x11a423988a88dd3 0x182c478816e8e57 0x5be1b5895512be 0xc0a1b5cb731355) (w 0x1b427e8283006a 0x11f43958b4f07ae 0x1442fb864f08a6 0x76410587050d02)) (q (w 0x17d4198857504a6 0x303446783671946 0x2f144568417035e 0x2a543db885704ea) (w 0x1f6c3ef823d12ae 0x12040018c090c36 0x1b0c4a384ed12a2 0x23cc52a894f111e))) (q (q (w 0x1b1c39b895912b6 0x2fd44a9888702de 0x8dc4dd43039252 0x105e16c86830d02) (w 0x4cc4b08bef0605 0x227c0ca8b608267 0x254c2b1888f110e 0x35144a386bd0d5a)) (q (w 0x4cc4aa83cf0a56 0x1e42181c73502de 0x214c4a98b2f111e 0x200c35e8a390d5a) (w 0x233c2b5816f128e 0x9d418188ad16d6 0x25541e788f30e6a 0x7ea099c95d0266)))) (q (q (q (w 0x4cc02243038082 0x300a022c92912ba 0x366c4a841338ac6 0x182e4ae8045129e) (w 0x4cc08ec11d1b89 0x182c099c5230902 0x29544aa888702de 0x182e4ae8045129e)) (q (w 0x1cae29184811ac5 0x140e44385030c15 0x140c4a984e91b31 0x140e4ae8045129e) (w 0x140c2b18d7b12a5 0x1144a78a5512aa 0x380c4b0404592ba 0x72a022c95d008a))) (q (q (w 0x20e5c4810a46 0xbf2281c6a91896 0x2dfa17ec32b065e 0x98c602460b8cb6) (w 0x2dac0d18791983e 0x98c63581cc911f 0x5ae359816a839b 0xf22454c63f1bdd)) (q (w 0x952456cd8b1b12 0x15c3a14255889e 0x1c8c712405780b2 0x230e5228a32889f) (w 0x230a17ec32505f9 0x2eba222c4450882 0x116443817b008a 0x1ab4271848b09a5)))))) (q (q (q (q (q (w 0x73639781cc82f7 0x1f22034c0690425 0x11ec56e47c98d62 0x230e3138944910f) (w 0x1f2632e858d0f91 0x1692467c61f1b29 0x2a7a472c56708aa 0x28ec52886e31506)) (q (w 0x2c6c419883105a6 0x23ce36386b7187a 0x345a494c0631955 0xf1471749478d62) (w 0x1841dc87969293 0x80675f82008f2f 0x253e2b1864f143a 0x16cc17280b306ed))) (q (q (w 0x4d461c417b82f6 0xb960ca88f2826b 0xb920acc56b02b1 0x20e43fa85a9033a) (w 0xbcc19a42e58d6e 0x2a7c1218e45157a 0x1e343d186c70e02 0xb9629582e4866b)) (q (w 0x14422d9c00d0c91 0x482324c4ad1b92 0x4dc61c47a39202 0x254638a8a4c9203) (w 0x1c2c72982531671 0x11542b449538da2 0x254e38a89528ad3 0x2eea216c6c70859)))) (q (q (q (w 0x14a24aaca2d1476 0x158c1b244338866 0xb64116870286cb 0x9062f88240845b) (w 0x246a294c1991cb9 0x23e418d83ff0882 0x43518d7104be 0xc6e3558b2d0056)) (q (w 0xe1c2438ce3129d 0x35e42ef8a1d0982 0x214c5168b2f101e 0xea42e5856310a2) (w 0x72220c61b17b2 0xdc243894f070e 0x28741f384c11af2 0xea4220861b18ba))) (q (q (w 0x2cbc4288a2d0ac6 0x172c429880f0f6a 0x17dc53c87d0803b 0xde5978af10bfe) (w 0x2ac16a82b50509 0x1f143738297003e 0x289c29183af093a 0x2ec3e886010902)) (q (w 0x28ec54a85630d8e 0x203c5978af110a2 0x29b200fc853006e 0xa5e30c85f914f2) (w 0xb5415a82910509 0x1f14373838b0156 0x148c1d785df093a 0x180400f8481144e))))) (q (q (q (q (w 0x2ec01b82970fa2 0x28b454a85630d8e 0x2cbc57888511476 0x7e2e58853101e) (w 0xa441c5814b01b1 0x1f1424c86e70156 0x289c29183af093a 0x1f4430284811a92)) (q (w 0x2bc44288a3b152a 0x1fd4429880f165e 0x34aa01bc5cb10ae 0x186453684810a46) (w 0x158c363801f006e 0x7e4288a3b152a 0x17c400f89a50039 0x76429880f0176))) (q (q (w 0x130425d868b1729 0x2c7200fc80b146a 0x12545944037892a 0x224c05488948157) (w 0x52e1cc85e681b3 0xa164ed80a913d5 0x12c4256853d0b65 0x146c3c74291891a)) (q (w 0x37c18a42978906 0xb56169891c856b 0x14ba146c1b10519 0xc560d4830f0e62) (w 0xebe19c89e911ed 0x110662d8e0914cd 0x12565118243153d 0x146e29a85411089)))) (q (q (q (w 0x1d92297c7250ccd 0xa2c09a45df837e 0x17e618587ce826b 0x2a9a037c0e700dd) (w 0x124454545ff89d6 0x1806272863a8923 0xd0a222c58d0889 0x1cbc14c43438e5e)) (q (w 0xe6e2a5839a8533 0x2182302c61f1b81 0xf041e5463b8d26 0x8b611684168783) (w 0x1ca216ac62305a9 0x193c51b43cb8c4a 0x171639c85c4882f 0x2352261c40d0985))) (q (q (w 0xffc5554667884e 0xaae1d282aa8e07 0xc221d2c3831525 0x159448c43098e5e) (w 0xcd666d83348e53 0x19341a78a53153d 0x15d44668c530c66 0x21f443f88910a62)) (q (w 0x1ce413a87790c3e 0x220c057889901fa 0x22423b2c0a91146 0x226c30e873918a6) (w 0xc2c3df8b9d049e 0x1f16441890d1566 0x8343e280410aa5 0x24340eb8ab3040e)))))))) (q (q (q (q (q (q (q (w 0x2bc441888b0eca 0x27d23b2cb790426 0xa9414e8c3f016e 0x1ce46298968816f) (w 0x2e7412789730c3a 0x10405b830b0f7e 0x24345598207041a 0x2de10981d7058a)) (q (w 0x2ef446887191b65 0x25ec07e8779115e 0xb1410980a91e02 0x3f63b281390eca) (w 0x20223b2c531115d 0x17e2221c1110886 0x30fc15280eb0512 0xce41aa81d1161a))) (q (q (w 0x3c0427b8f171e0a 0x125c5bc80fd1e12 0x387c60147798426 0x2acc3e282068f9f) (w 0x3c040eb890d1c46 0x317c22147c58426 0x1f3c06087c50432 0x222443e81030a62)) (q (w 0xa3c2d08f2503de 0x84c7808f170ef2 0x2de407e8f0909ee 0x11e440441ef815e) (w 0x2dc22e8e7304ea 0x3c0427b81ef058a 0x2bc5bc80fd1e12 0x25ca05bc1730426)))) (q (q (q (w 0x22a207ec9690c3a 0x1b5c47741738722 0x1c6451341ef8e42 0x13de30f8d908887) (w 0x5ac04183910985 0x8543b540838c02 0x180605489d48987 0x116c763476b93c6)) (q (w 0x8415d8e3a8ef3 0x37143f88a950932 0x148c2408d491ac6 0x88611085dc8043) (w 0x264c4c280b7130d 0x1f3e16289688f8b 0xf2a3e8c739156d 0x16946078243086e))) (q (q (w 0x17aa121cc3d153e 0x31f46204397872e 0x12a1e5c72f0c7a 0x22aa404c6b10afe) (w 0x266c33e48618e5a 0x235606e8c9a9153 0x16f4269846f0791 0x1a7434983ff0b7e)) (q (w 0x10e621c8cca8793 0x10d621b8435153d 0x10de2408a890fd5 0x228c52a884d1329) (w 0xeac15e895e88df 0x2734451861b1406 0x213415e8002909b 0x14845f7897b1416))))) (q (q (q (q (w 0x284c4ee88a308de 0x11be4f689430b42 0x11bc290c4ed1049 0x10946af446f9a06) (w 0x28b45fe484d87d6 0x2acc10348ef952a 0x285a486c1d7121a 0x25ea48cc46f016e)) (q (w 0x228c48dca17058a 0x1c6c32b8502923b 0x1cf639e88a28a07 0x60c0ca8ccf06d1) (w 0xdf423383ee929f 0x93c24f86691606 0x14458c815f16fe 0x127e13a89230242))) (q (q (w 0x3040668ccf053d 0x1d9c54a894f093e 0x13cc51387e30fb6 0x120424b84b701f6) (w 0x380c50d856312f6 0x1aac13a891913f2 0x1a642fc87350d86 0x1cf40b7894317a6)) (q (w 0x228a0b7c8a3123a 0x25ec0b789950582 0x1cf63918cd0893f 0x28b431b82251d65) (w 0x51447942259476 0x145c28285a91636 0x158c41c87f515e2 0x12562b184948a0b)))) (q (q (q (w 0x1e0402b86cd07b5 0x15e0e7881b103a 0x2ab20e7c7211a39 0x14b475c46cd833a) (w 0x9c4132452d8c6a 0x63c2b5831c84cb 0x9c593418f8652 0x1de2138c6a11bfe)) (q (w 0x2a6a194ca290fe2 0x303a40dc55b090e 0x1b9a40ec2ed05e6 0x23ce363834f05aa) (w 0x246639c81a91249 0x37921a2c44b0689 0x9dc109444b8a56 0x169420a86e2923b))) (q (q (w 0x3d426044158a4e 0x5160a282969247 0x29ea309c61316b9 0x8e421749258a2e) (w 0x10be20689448473 0x1cd41b1859f06cd 0x734323826e8b3f 0x2dfa323c275061e)) (q (w 0x250e18582751c26 0x1120e6c1cd0c51 0x1efc02246299222 0x1e4e23c8792929f) (w 0x3c324abc30f0089 0x33d24acc97b00ee 0x2a04008495b81be 0x173c0ee44918922)))))) (q (q (q (q (q (w 0x257626f8a5e83bb 0x12a662684a90549 0xc3c62284a702a9 0x22e42918cce82ab) (w 0x258629289dc92bf 0x2be24afc95f0a56 0x1dc300499b8e5a 0xb7e16f821e8c03)) (q (w 0x12bc25984ef073d 0x26962c68c92873f 0x2daa01cced10071 0x37e427947918f22) (w 0x2dfc12987be9377 0x24c413a83ab0fa2 0x26ec5fa89c10152 0x167c39a8c7b137e))) (q (q (w 0x22dc07288fc8fa3 0xc7409185130a56 0x27340c586c71b9e 0x138c0aa89c30eb6) (w 0x273c19087d109da 0x299446b80f31222 0x224439a8c7b0b3e 0x55639a89690d86)) (q (w 0x24dc3268943156d 0x289c11e88570e0a 0x274c08185750d8e 0x1f464f088dd13f2) (w 0x22e41868ab71265 0x1b1c18e852b0a46 0x127c4ee48fd8316 0x2cbc221493793da)))) (q (q (q (w 0x288c46d88d910a6 0x1f443ad893711fa 0xc3c32383688887 0x30451888b48fa3) (w 0x23ac08185651806 0x27bc4fd89df155e 0x299419089110886 0x1af434c8c7b0b3e)) (q (w 0x25aa081c7350fa2 0x25bc468896d0396 0x31ec2cf8a650206 0x40e39a87d1126e) (w 0x29b444a8b3110fd 0x24dc08188a51112 0x13c427484ef0fa2 0x244453281551b32))) (q (q (w 0x1cd463d86b50b3e 0x3664277892e8207 0x244818d4f1226 0x300a081c1030026) (w 0x5562b1811d823a 0x1272081c1030089 0x92c11844438a46 0x8b41f48b1915da)) (q (w 0x1b0c1b3836905b2 0x8c639a82751e02 0x40e081813f0426 0x40c44882311109) (w 0x8c60688c028207 0x1caa16cc24b03f5 0x3244b5856301a2 0x3260c18b57057a))))) (q (q (q (q (w 0x19ea24ec5630e55 0x192a278c6830e2e 0x11c41f4866d162e 0x1afc6cf80c88b3f) (w 0xaf442f40c98e6a 0x19b639a8d9f0d7e 0x1a0c27883e900f5 0x19b449b407b84ea)) (q (w 0x1afc6cf81030192 0xfba064c735027e 0xc045d8413f884e 0xc72064c0c907d3) (w 0x158c36388791a3e 0x127c2918301114a 0x225c449889501b2 0x295413a8d9f0d7e))) (q (q (w 0x224444287350306 0x2d42064c1030192 0x148c24e88790182 0x229434c849f084f) (w 0x225444980d914de 0x367c6cc8e030d7a 0x1cd435a88910d7e 0x23745328ac889e3)) (q (w 0x243c60185750426 0x1c5e3268b7e8cdb 0x215c13a81d70e0a 0xcc4513823d0426) (w 0x19b429888a70aea 0xa7c14e80c1043a 0x93c5bf466d8d8e 0x1441098b1902be)))) (q (q (q (w 0x23d445e853116d2 0xd64186830b0f7e 0x1854097890f0cda 0x60c2788481084e) (w 0x200c6cc8e03190a 0x367c49b86bd0d32 0x21e2097c4b70e6a 0x24dc175830d12be)) (q (w 0x2642d64359896e 0x1dcc3fa812102da 0x28e442c88570ece 0x6ac46c886f0662) (w 0x24ca04cc1830346 0x14ac520863300f6 0xa7c06080991172 0x274c07d856306b2))) (q (q (w 0x13c4363812f12d6 0x36647018c850306 0x24dc35e86991006 0x26625b87351b3e) (w 0x192c2cf83a3027d 0x57c586807b097e 0x1f340288213146a 0x232445a8be716d2)) (q (w 0x27ec2918481124e 0x206414f412f81f6 0x3ec097830d0346 0x277c4fd897d0a46) (w 0x60c27889370132 0x380c6428d9f096e 0x1af434c88031b32 0x1a1c18e40998e6a))))))) (q (q (q (q (q (q (w 0xc84097c5631b8a 0x144c07d89df13a6 0x2b3c42f80a906c2 0x264211830f0c8e) (w 0x321470186bd0d26 0x11427887351b3e 0x245a04cc4b70306 0xd84190812f0a26)) (q (w 0x4fe39a830f0c8e 0xc3407285ab17a5 0xbac564893082db 0x14ac18e8321143e) (w 0x2734363816d116e 0x240c0c180fb027e 0x13b44e185630e6a 0x14c41fb413f92d2))) (q (q (w 0x6a445b85cd11ae 0x13cc054849f035e 0x13c46cc813f137e 0x26466e84b70306) (w 0x26608180c9008a 0x2b045fa8b631375 0x4fe39a86b51382 0x19343b489d90255)) (q (w 0x1db4340878b029a 0x212c242845308be 0x15742b38b4514a2 0xbac5da86e31766) (w 0x33429286c71c6e 0x22ec49b88711592 0x68c29f8c2d14ca 0x279c485818302ce)))) (q (q (q (w 0x4ae13a89d11342 0x101c0a6c2530cd1 0x5740da8555110e 0x245c3218ac9053e) (w 0x1d6c71b8937061e 0x1ec2fc86330256 0x27bc4b68699126a 0x380c35e89d113c2)) (q (w 0x1afc6cf8d99190a 0x200c2788099027e 0x60c39a80c9008a 0x2c1c565407b8206) (w 0xfaa04cc6d70b0e 0x10ac32540c98772 0x22ec05b88b88207 0x4fe13c87708257))) (q (q (w 0x10541218169052d 0x15ac61e8e450b52 0x1fd44188a510d8e 0x28ec1a782291072) (w 0x57629186b71066 0x24da0b3cd310089 0x90a0b4c9ed12b2 0x28ec52887f5082a)) (q (w 0x20cc41888390a0a 0x2c6c35b82fb05e2 0x2c6a0b6c52b0d8e 0x22e2114cc3d04da) (w 0x1012121c5230a56 0x2b24109426d804a 0xa5e47f89e084f3 0x278a13cc72f04f1))))) (q (q (q (q (w 0x2fbc4b7430f8c02 0x75c250804486b3 0x1cd433589630bd2 0x200c2e783590002) (w 0x2ac00a43b99256 0x7660ec82128157 0x27821fbc46f13f1 0x2d8426044278152)) (q (w 0x1286086894888bf 0x22ea25fc2f30f0d 0x2492278c8b90152 0x12541b285a91486) (w 0x29443638563122a 0xd9642487f51082 0x9dc0d089290ff5 0x219c4688c43006a))) (q (q (w 0x23945de84530caa 0x2dbc6c7863102b2 0xe0c19484a30d9a 0x25b4015896b0a46) (w 0x212455187f506ca 0x6744ba80bb108e 0xd9665782c7008a 0x3040b288811531)) (q (w 0x1a8c2ce829f0ce2 0x1fec0fb873f078a 0xbac63a8a210db6 0x25ac29183830dce) (w 0x1b1c0ce86df0056 0x32bc16380450d7a 0x35144b183650d56 0xee44b8892b1112)))) (q (q (q (w 0xc6a0b2c5f106b2 0x1b3c10a831b8cb6 0x14a4457836581ca 0x5944b684f30ac6) (w 0x1b1c1638045163e 0x23dc2d085f1195e 0x24ac1e783b90dbe 0x35144b183591112)) (q (w 0x141629488ae82cb 0x11c413f453f81ba 0x2cb44b4455588ce 0x25b22e6c1650b3f) (w 0x5944b486ab059e 0x9fc1c7896a859f 0xfcc1d183b70032 0x3b441a2460187ea))) (q (q (w 0x1f5451a8a511092 0x148c24084990f9a 0x25aa1a2c5630d8e 0xfac1be83451656) (w 0xee44b886ab0be2 0xb3c69d897d0aaa 0x5944b4807b12c6 0x11d454d449986b2)) (q (w 0x12d455a847f0a26 0xdda32ac5630962 0x25ac32a80250a7e 0xedc1f0801904fe) (w 0x180424c83a30086 0x1b1c03d896311ee 0xb3c69d897d0ac6 0x5944b4855506b2)))))) (q (q (q (q (q (w 0x3c407c86c884ff 0x6746e2838b1c96 0x148c2408019068a 0x25a4277896b1112) (w 0x3c62b1807b12c6 0x1fbc51a8a510071 0xe246af84531d6a 0x120400c83450746)) (q (w 0x25c44ba896b0a46 0x167c01cc56312d2 0x3c413f84fd0806 0x25c42f88d3b12fa) (w 0x59403d89630772 0x165207cc2cf06b2 0x16841dc8a910e06 0xd042cb427f86b2))) (q (q (w 0x2d7c5b38bbd048e 0x140c39580450d02 0x674163871b0cae 0x9fc078888912fa) (w 0x23dc2d085f10aaa 0x25a436f83b912e2 0xd640b2807b12c6 0x3e42ac82cf096e)) (q (w 0x25f207cc5cd12d6 0x1aac2f880f11bda 0xd640b283b912e2 0xe44be40f1859e) (w 0x13f420180f11522 0x258c16785cd01f2 0xee42f8816500f6 0x2f1c4bd403986b2)))) (q (q (q (w 0x127a01cc6ab0072 0x2b32078c0a9037a 0x1aac61940f983ea 0x594160803882cb) (w 0x8dc3254165914a 0xa2406f82a2837b 0x91e33585e8846f 0x9fe02280e51ab5)) (q (w 0x6ea167cdfb02c9 0x12a20ddc87d08ea 0xd9443e434183ae 0x228c2b186c70a52) (w 0x222c38d8bc702ca 0x220c35585d31a8a 0x225c01588951006 0xd164498b1f09da))) (q (q (w 0x173c6e581d7048d 0x200c1a28899048f 0x224c58f84ed112e 0xd1601c880316b2) (w 0xb3a1accbef112d 0xd44010436582ae 0x148c05d856302ae 0x222c0a182cf0043)) (q (w 0x36445180391a8a 0x22541ac8345092e 0x21f417a836482af 0x2254451852302ae) (w 0x35141ac888b01b2 0x55e1a284970072 0x9dc2d786331721 0x216c1a88eb91daa))))) (q (q (q (q (w 0x5943188aa50d8e 0x37ec52887f11092 0x2dbc3e68a950faa 0x6c44c88910072) (w 0xd1429184971af6 0x55c58f84e7112e 0x4340fb868886b3 0x28842ac87ff078a)) (q (w 0xd4443e831d1886 0x63c43f82eb05ea 0x114c36781ba86a3 0x30413b867d0476) (w 0x268c42d864d14f6 0x2a8c47286311daa 0x35c42387f110a2 0x5941928351154a))) (q (q (w 0x17c431986351bf6 0xe0c44e80390176 0x224424b801b1132 0x139c44b85231af6) (w 0x120c3438157163e 0x8320ddc34506b2 0x9dc144873f0baa 0x71c42d82a1189e)) (q (w 0x268c2f086310182 0x212455188050fea 0x1a2c0dd86e3108e 0x22641c183590d0e) (w 0x35ec44884970036 0x139c44b83450a46 0x228a0abc157163e 0xe438781571796)))) (q (q (q (w 0x55c6a2888a82af 0x109c4e941578426 0xd164de80448377 0x15ac19881890639) (w 0x2f6c7818b9e86a3 0xd9624686e486b3 0x63a14fc29f0089 0xbac06b418f8d8e)) (q (w 0x2e8a1dcc523148e 0x13a406c43e18332 0x14c40668bb2884f 0x126607d8d728907) (w 0x234a27ec00b102d 0x6740c58bcd025a 0x14fe1e2859c825b 0x329407380331cc1))) (q (q (w 0x15565e081568067 0x165601c82c102ad 0xb044c345979312 0x165e5f785968b3f) (w 0x75c41f82db1ba5 0x173c0ee83411a5a 0x165e6a2859685b7 0x70410a82db0635)) (q (w 0x78c07286ab0d9e 0x165c2d084b709e6 0x7060228b1f079e 0xb6e6a281571782) (w 0x1bfa18dcd450aa9 0x1b9c326863705fa 0x2944424859d0dc6 0x1f343ea81f7078a))))))))) (q (q (q (q (q (q (q (q (w 0x38406d84a30fce 0x263c0a180450182 0x3cc6e742fd8d8e 0x1d344698123025a) (w 0x95c036837b0122 0x2f5c26584c5078a 0x3e412f865b1c32 0xbf436781f511f2)) (q (w 0x2614568898b0a46 0x261c4ca84e30036 0xf3c58f81570072 0x1aac5e382db1a8a) (w 0xc6c2818165008a 0x7dc29f40f98b2e 0x165a000c00106f6 0x1aac02286bd048e))) (q (q (w 0xe416080f8825b 0x2f5c00040f982ae 0xbf436781f504a6 0xd1c4ca8c430a46) (w 0x262c38d8bc702ca 0x138c4c2801b15a2 0x165c58f8039130e 0x70407c8d45079e)) (q (w 0xb0435580450d7a 0x13f2000c1570072 0x45e0401b8022 0x2afa000cd4502ae) (w 0x22a207cc55b0a32 0x9dc17d86331c62 0x21a464586e70dc6 0x115452887f11092)))) (q (q (q (w 0x2a543ea845308c2 0xca44d58a990f9a 0xf3c05d80cd15a2 0x14ac363898b131e) (w 0x290c17d8e308383 0x158c43c80f9025e 0x138c4c380fb0556 0x1b1c29581c1130a)) (q (w 0x2f1c4c58165132a 0x263c458812d1bf6 0x45e682c11782 0xe405d86ab1a8a) (w 0x62cb8b1f02ae 0x403d859514d5 0x2732096cb1f0d6a 0xb3a0b2c93709d2))) (q (q (w 0x2f2c0b2852302aa 0x39242cb812d092e 0x13a44c380fb0d6a 0x1ec2ca8b1f1306) (w 0x601c81570002 0x2732096ca9d0b51 0xb04535415589de 0x5560aa81648383)) (q (w 0x55c01c82bd0001 0xe614580aa8003 0x1e42055c07b1305 0x194a0abc1a30e6a) (w 0x8a0b2c07b190a 0xc34022402384ca 0x1ab42458208848f 0x3ec0ca887a84cb))))) (q (q (q (q (w 0x267c02242778ac6 0x9be1378cb08517 0x576291815d1635 0xaae1b388e306c5) (w 0xb3e5118e310669 0x11200fc3a9003d 0x39402242db8a8a 0xbf6239899a81cb)) (q (w 0xc3632f8d270e11 0x206a0a3c591028d 0x161c456431b8a2e 0xa240224335880e) (w 0x54639781508513 0xd1e3eb884b16ed 0x14c41a3876d029d 0x7460e88044829f))) (q (q (w 0x11214ec29d0089 0x76c02242a18542 0xbfe17f804483b7 0x112185c30b0089) (w 0xa9402242a38546 0x3a614780e8854b 0x112070c0e10089 0x37c02240db81b6)) (q (w 0x39e073804481bf 0x1120eac1d50089 0xc140224287850e 0x75e0eb8044860b) (w 0x7821a3ca5d0089 0xa3c0f241e1851e 0xa6e14d804483cb 0x11218bc3170089)))) (q (q (q (w 0x30fc022440798f6 0x132e4278044898b 0x112271cb410089 0x313402244fd98aa) (w 0x146662780448a07 0x11229fcc430089 0x33e40224545948e 0x165630880448aab)) (q (w 0x1122cbca5b0089 0x330402245cd94fe 0x17866b880448bab 0x112300cd830089) (w 0x232c0224611985a 0x195668280448ca7 0x112334cad90089 0x2b3c022466b9c1e))) (q (q (w 0x19c672780448cdb 0x112344c28f1bfd 0x16ac02246ab9aba 0xf7e1ef80448b57) (w 0x11235fc7bb0089 0x341c02246c99a72 0x154e2a980448d9b 0x112367cc110089)) (q (w 0x57c02246e592ee 0x41e083804482bf 0x112381cde10089 0x58402246db8db6) (w 0xb5e16b804482c3 0x112384c9170089 0xeac022468d8d1a 0x78e0f180448757)))))) (q (q (q (q (q (w 0x1120c3c1870089 0x15ec02241c98392 0x140614785008af7 0x112082c1050089) (w 0x97402245f98bf2 0x1be037804484bb 0x2322e2c5c50089 0x1d04022408d851e)) (q (w 0x1c6e3d580448e1f 0x1122e1c5c30089 0xc54022473f958a 0xa461478290862b) (w 0x16ca15ac2b50089 0xa3c13845b3851e 0x1d0654b804484e3 0x1123a6c7d10089))) (q (q (w 0x8dc02244a98952 0x1d6e4ad8044846f 0x112323c6470089 0xa3c11543418682) (w 0x7760ee80448457 0x112147c90d0089 0xee4022435986b2 0xce01980448773)) (q (w 0x275a022cc9d0089 0xe5a3b4c9db0002 0xb144b643978b9e 0xb1444a476d912a) (w 0x10d421c83da8ee3 0x1a0c20f85ee8f17 0x2b844d5441f8c7e 0x1bd4319851305ba)))) (q (q (q (w 0x59445047918de6 0x236405488da8f57 0x1efe0f889928f77 0x1a9e36c82870d4d) (w 0x14e46128a610b91 0x17aa29cc30709ca 0x1ac468947d18a32 0xbb617684be9007)) (q (w 0x12fe24584e11941 0x21f240bc6870a51 0x35946f948198596 0x17fe24585fe9037) (w 0x135400986490029 0x36bc04680e909b6 0x17fc24584e50d26 0x19262bb8ae2811b))) (q (q (w 0x340c48c81391369 0xef402f483f856a 0xb0c4c5405f89ca 0x8cc21784d88587) (w 0x13941048491021e 0x10342bc85108467 0x43c1ba84db0276 0x4209dc2330d26)) (q (w 0xef427284db18b2 0x1ce402f81b2885f 0x139423c8d1d0b82 0x12b409d842f09a2) (w 0x122c27282331b5e 0x234584405f8bfe 0x2cc26d80150af2 0x17fc272800d0e1e))))) (q (q (q (q (w 0x21ac355883e811b 0x4ec6d780e88277 0x122c272808d00be 0xb6c356864880bf) (w 0x11e40d2408d80be 0x17c06e808d0466 0x139425785ff0916 0x1ce4466405f8916)) (q (w 0x31844c981bd0406 0x84c160873f0542 0x192441b88a112f2 0x15f426d80b31832) (w 0x14d44a2801504ca 0x17c2a180130a82 0x6f4466408d89ca 0x3c7439f873904ea))) (q (q (w 0x9d4466413b8426 0x4ec04641a58e72 0x2cc60c82650c92 0x150429a801509b6) (w 0x19aa09dc05f0a86 0x69438d41b3801a 0x22240d981bd0272 0x150c324808d0276)) (q (w 0x306441b8265000e 0x4c4a2857d0962 0x5426d80b309ca 0x122c02f85410a6a) (w 0xfb472c826c8027 0xfc630408d8956 0xed426d8013021e 0x2964202413b89ca)))) (q (q (q (w 0x2361da848b011a 0x15f409d886b13d2 0x139402f801308f2 0x21ac04688f7123e) (w 0x4c02f84e50276 0x2362be8d0308f2 0x2c1bb837507d5 0x11e404680111056)) (q (w 0x17c29a85410026 0x151c4a2401389ca 0x1ce452b405f8a6e 0x224a046c4e508f2) (w 0x88c110413b858a 0x6f609d896a8367 0x1c42110c2c512d5 0x1c1a111c70706ae))) (q (q (w 0x8ce35886d70b0e 0x109434f8ea90545 0x2ae462083430796 0x38fa132c9570e5e) (w 0x4c43085ed0e3a 0xb6e03b885e84db 0x264a1abc0a9093d 0xfb600083cb9dea)) (q (w 0x2312212c6990541 0x62472f412b8256 0xe4431f85e6885f 0x127e0eb85ee8723) (w 0xfd2257c7231bf9 0x207c60f43e587ca 0xe82155c72f0556 0x380c4f544b18cce))))))) (q (q (q (q (q (q (w 0x1712268c9870eda 0xbe44bd44d98352 0x10842ab4511915e 0xf1c31e814a8b83) (w 0x24f4375414b8aae 0x206469782cb05f2 0x19cc6cf8ae31e2a 0x11e422985e70c66)) (q (w 0x2b8a1e3c39308f6 0xf1c34a85770d82 0x11e4233814b0a76 0x144c1c983eb0842) (w 0x171639c8792878f 0x6c471c802500d5 0x36ac2e285c704e2 0x1ce441e84790726))) (q (q (w 0x941388e388b8b 0x782138c39300ce 0x2d8c57141e18406 0xbc1fa85ef0ce6) (w 0x80e60c8393004a 0x714101817b15c5 0x35ec4bc417b9832 0x133436088a1057a)) (q (w 0x5ee2bb83c702f6 0x80e1ff81730799 0xf3441a85c50529 0x22840bd83c7052b) (w 0x1abc60543ff8aee 0x38e443c85df0102 0x27dc2468507032a 0xffc1db851b0296)))) (q (q (q (w 0x144c24b8a1705f2 0x231445083c70406 0x80e0bd857713d6 0x266473d81e10cf9) (w 0x1404690802f0892 0x1dec3af863d0dfa 0x15dc1e383930406 0x3bac14a402f82f6)) (q (w 0xe4c450802f01c6 0xbe0bd8577078e 0x20d431e87270cf1 0xf341f18449190a) (w 0x5ec01780011332 0x155a017c393078e 0x1a840308391107a 0xa4471c875f0456))) (q (q (w 0xe4c01780050b66 0x123c36580e8805f 0xbc25684b50d42 0xb84008402f8726) (w 0x1a241bc839100c2 0x7e446a86a1091a 0xbc1c981c5095a 0xde4233879681c7)) (q (w 0x714247801b0d12 0x119c064417b8726 0x367c53140c98022 0xdec1f585e70ce6) (w 0x38e406e83770ffe 0x14f406481c502f6 0xe4c01780e30a9e 0x37413883e481bb))))) (q (q (q (q (w 0xe4c01780e30a7a 0x3240e48404805f 0x38e41b286a10036 0x170c0e280e5156a) (w 0x52a00dc393005e 0xde41f584ad08f2 0x7141bb8401080a 0x6c1c9802f0b86)) (q (w 0x32423882448037 0x72435085968193 0xe4c064801a81bb 0x25b200dc02f01ba) (w 0x82a064c7190932 0x134109849f0cee 0x37420582450086 0xbc00d85c3038a))) (q (q (w 0x1dbc1f840e38726 0x37400d840b01c6 0xe4c01785c3038a 0x60c1b48bcc8037) (w 0x3760eb8212805f 0x1c0c0af80610569 0x7142bb82c51e3a 0x2cea071c2130726)) (q (w 0x7cc1bd414b8932 0xa3c59380df129e 0x1bc0eb87030682 0xe4c0e282130272) (w 0x15dc07188890036 0x5ee3918d6e81c7 0x7144a0806102bd 0x704071801b09de)))) (q (q (q (w 0x125c1e78a6d12f2 0x18600d84ef01c6 0x1a8c0afc0df0541 0x70403789b48383) (w 0x6c27780e300c2 0x75c4a04061964e 0x38c00d84ef00c2 0x70611c80a080c3)) (q (w 0x716376837309c5 0x84a0e4c6610cf9 0x2b5453641d784ea 0x38c0308497079e) (w 0x84a00dc01b09de 0x9cc109406180ce 0x38e2b1816c80cf 0xf520b6c461033d))) (q (q (w 0x185a0cfc37f08b6 0x1a7426985bf0792 0x86010835683c3 0x1b143428dc70ded) (w 0x80e054876c83f3 0x225406c80770f55 0x203c533422b879e 0x9d4461862e84e3)) (q (w 0x139405c8013034a 0x6960e684790e62 0x1a4c34e85b109a5 0x84a0e6c6f30df2) (w 0x6961158883034a 0x1cc427280b90e8d 0x9ce1a583608457 0x8ac23283b50c5d)))))) (q (q (q (q (q (w 0x1d72147c01309ca 0xaf42bd4007800e 0xa4403583f28523 0xa3c00684930412) (w 0xa3452b80070e8a 0x8ac1da846509b6 0x13940d287310c86 0x1ae15e8956801b)) (q (w 0x1cc41da8307039a 0x73600684e5034a 0x8ac2a3806b0df1 0x694398800d039a) (w 0x1ae16281a4801b 0x3403581650509 0x1134008400d879e 0x9d41ba8d1d18a6))) (q (q (w 0xd1c1c782131422 0x1c3c33688ed0da6 0x150c398834d12ae 0x69415e800d09d6) (w 0x1ae12d8212801b 0x3bea0b2c5db1401 0x22820d2c8450002 0xaf444a41cd857a)) (q (w 0x2a415e81ac8413 0x15e442241ad8412 0x6b468181cc8413 0x27241b689fe835b) (w 0x6b615f81ac839b 0xa1441285b70e11 0x6b41098161058a 0x4ec4ed422b9126)))) (q (q (q (w 0x84a09dc22b17ea 0x96e0d4822b82c2 0x1db44f5428f835a 0x1f645248a088523) (w 0x52c45088e71396 0x304040829100ee 0x60c0d882d7053a 0x84c50881610c76)) (q (w 0x190c703845109da 0x341a6826d02a2 0x1a744ab8afd1156 0x6b42a1866d0d3e) (w 0x4ee09d828f0e62 0x1a4c2be843f03c1 0x16043a9414b8d3a 0x54206837710ba))) (q (q (w 0x52c32184910016 0x19b437c86930d3a 0x2e40d68957001a 0x16c4115414b8e62) (w 0x3a6a0f0c14b035a 0x2c00a840d021e 0x6fc151410f8022 0x6fe20280eb0386)) (q (w 0xa240e1c957053d 0x1a4c62082b28457 0x1a02147c95709ae 0x2cc1e8828f04ea) (w 0x11a40d684930456 0x52c2a381e1021e 0x8ae398800d0172 0x6fc1e18837053d))))) (q (q (q (q (w 0x6b44ab822b01d6 0x43c2a5813b092e 0x2e40a5854703c2 0x1a020dfc00d0e62) (w 0x2400383d10c8e 0x7840878469037e 0x1cc405c81ad001a 0x6b412d814b0a8e)) (q (w 0x1b45bd820a821f 0x17e41458ab3020a 0x19b4631869f0daa 0x6bc0d885b705ae) (w 0x1cc41a68a1102c2 0x4ec0d6849712ae 0x43e109810f001a 0x3439883ab0425))) (q (q (w 0x125c0d68203050a 0x2fca0a5c10f0276 0x6c40e3887100b6 0x84c34f8161053a) (w 0x1dac1c1861b0f22 0x1eec06484f10296 0x44f283150736 0x80c4e0890b050a)) (q (w 0x125c054810f01b2 0x340d689570276 0x32678e800d8e62 0x324160829301b1) (w 0x2614478899281b3 0x3405480c901b2 0x261c16088948193 0x1daa064c00d0192)))) (q (q (q (w 0x75410940d991e2 0x2b60568356821f 0x84c031805d1369 0x52e0e982128277) (w 0x5862e7888d0425 0x6b644c861f1121 0x4462bf81110425 0x25aa0dfc61b05b9)) (q (w 0x258446341d39aae 0x2c8c4b541d58486 0x25ac05b896c83c3 0x342cf420392de) (w 0x1bd2115c96d112a 0x90e34985ab094e 0x14720a9c1531129 0x2d5c4ab425b8e4e))) (q (q (w 0x22540a9898704b6 0x129c15e81c284b7 0x36f44b6869909e6 0xf3c44a822b178e) (w 0x96c0a9898700f6 0x96e006896c8457 0x27ba0b8c1711129 0x834109427589a2)) (q (w 0x7460e88212841b 0x32ea0fbc1f70425 0xa3e4ab85cd0856 0xa7a149c5f90425) (w 0x98c1b442958d46 0xa2415042638e72 0xace397874c8547 0xaca16bcaed0425)))))))) (q (q (q (q (q (q (q (w 0x118454c42b38846 0x7d410942dd8706 0xb862b18c3c83eb 0xd8217cc69f053d) (w 0xc1e19c821f18a2 0xd4218ac1d1075d 0x25e447388c50a56 0x10d44c043418d8e)) (q (w 0xd1e4188a510ae2 0xd721b2c3cf00f5 0x23421aec71f129a 0x17cc5c3436d911e) (w 0x181c40888570bfa 0xdce3ed87df047a 0x113a1bfcb190425 0xe462c686630d36))) (q (q (w 0x27dc1cdc2c5112d 0xed64b780010757 0x38f21dbc65b1a99 0x3343ee43c38c8a) (w 0x14ac0ca8b44878f 0xf4600089e48793 0x64e23a8193112d 0x25b21d6c6d10759)) (q (w 0x2eb464742db85b6 0x14442988b9901ea 0x3440b78481115e 0x1cdc47b836c87ab) (w 0x215c6418e7c86db 0xdb407a87eb047a 0x25cc39b832107aa 0x25ac0b784810002)))) (q (q (q (w 0x13b4444896d10be 0x5be2d084e70c2a 0x5be0b7857712f1 0x23ea1b6c00d0ff5) (w 0xdd21eac883134e 0xdd61ba83d50a1e 0x84c780800f11f5 0x3c041ea400f9106)) (q (w 0x1aa433743d58426 0x1cbc36883c30672 0x19ba1f1c7e907aa 0x26d403b87f70d62) (w 0x1b441e1833907c6 0xf0e3f4872f07aa 0x1fa43978a4b0d91 0xea453e845e87c7))) (q (q (w 0x12cc3fb85130ac6 0x1fb41bc8375066e 0x211403d81a50786 0x1004202840b13ea) (w 0xf8c00b819507aa 0x5e3f4836d102a 0x255c5e982431b79 0x21141f1801701d2)) (q (w 0x1004205840513ea 0x210c3f4872f07aa 0xf54200840b080a 0x3a64d387e6802f) (w 0x183a00bc7ff002e 0x10043f4840b0a1a 0x5e00b83d5080a 0x2f2121c4ef084d))))) (q (q (q (q (w 0x2f141ab40bd8b1e 0x6600c8356866f 0xd0a1b6cb3106ad 0x12741ab43438b26) (w 0x4fe23e813e86f3 0xcd21e1c4230c8d 0xcf425743358d62 0x5ee19e817a87ab)) (q (w 0x1ef21f1c4230c01 0x1cac1ab43e58c36 0x72e0e5835687e3 0x8a0a3c6b1028d) (w 0x188c31c40098012 0xece00983b28047 0xb8a1f9c61b151d 0x189453d42e38ca2))) (q (q (w 0x10063118d0a87ff 0xb9208bc563022d 0x186422042e58596 0x71637781c4880b) (w 0x1a7c26582df05f1 0x6fc3708e0a85bf 0x84c00185cb1b5a 0x10dc1e785d3039a)) (q (w 0x1fac3ed8a2d1dae 0xe0c1ab861b0902 0x73613382128007 0x84a133c2690425) (w 0x7f4109426984d6 0x97e12f821283fb 0x84a031c0630425 0x7cc109405d80ba)))) (q (q (q (w 0x81e103821283e7 0xb3a105c20b0425 0x189402b421399b6 0x1ffc00b89c680af) (w 0x3742f540178ff6 0xb3e0348ce684d7 0x18320cfc19f0481 0xdec32b824906ee)) (q (w 0xa124c6af0fda 0x1e943fd82f981f6 0xdd464287c704d6 0x1ff453987ff06f6) (w 0x2b43f643778002 0xddc40a83010ff6 0xddc03d80e886ef 0x8d410343778ffe))) (q (q (w 0x19340f3867b16fe 0x186c5ec8e5b0817 0x1f9c0eb807b0e6a 0x1e943f682c10ac6) (w 0xdec1ba826b0602 0x1ff453980170dbe 0x5e3ff80fb0002 0x1f9400b85211029)) (q (w 0x5e4da87fb06ee 0x1ab43ff8bd301d1 0x1aec4da80170fee 0x3a612487ec802f) (w 0x10142438ecf1045 0x1e7c1d4880b0482 0x18c0534249946a 0x1d2203cc07904ce)))))) (q (q (q (q (q (w 0x226a067c0cf1276 0x97c10f42678002 0xea4491426b84d2 0x8221bac9cb13d6) (w 0x122c53842098afa 0x75c39c868286ef 0x193419c8ec886f7 0x248c5cd8a190ab2)) (q (w 0xea448f80f51716 0x18fc1bd4405946a 0xf4051437b88e6 0xb14101440d814e) (w 0x228c03b88928847 0x14d42a08842884f 0xf4e1e98e1c8857 0xf4c6c5853d0131))) (q (q (w 0x7dc2ce4099897e 0x247410643bf877e 0x122c2238df2886b 0xfc0218df2886f) (w 0x10fe134820c807f 0x10d21c2c385112d 0x1944554443580c6 0x8fc49c4441864e)) (q (w 0x303c37f8a67153e 0x18aa11fc6c70b96 0xdbc44b44478d62 0x138c210830c86df) (w 0x1b4432183ad0de2 0x190c2238cba861b 0x3b5c1d3879a875b 0xefa0dfc5cb037e)))) (q (q (q (w 0x74410643a78cae 0x10860f98041043e 0x378c13d84fb0889 0x195c39e82331706) (w 0x1a02223c93703ae 0xa4a222c65d088a 0x163411189470d3e 0xa4e31486b10cba)) (q (w 0x11361b083150549 0x7cc253803f0409 0xa1c00b86f502ce 0xa9414e80e70d3e) (w 0x75c4ab82370d9e 0x8de0fa8acc82cf 0x2c0088015002d 0x462a385370017))) (q (q (w 0x25aa00ac57d120d 0x19fa227c985001a 0x20bc0bb445184d6 0x3c06e81c502ef) (w 0x1904134868288cb 0x11ce06e85ee88e3 0x1ac42bf88091351 0xf6c2198248891b)) (q (w 0x3bc3dc8d7907f6 0x20e45168a351016 0x18741d488331062 0x18fc23940ef8b96) (w 0x9403642498732 0xd660d883588733 0xe0429782df0445 0x123440484490d9a))))) (q (q (q (q (w 0x1ac424584df0632 0x19c1b342238afe 0xc66210820685bf 0x1cf45c184690015) (w 0x7be32b81ef03ae 0x308c4ae84ff0015 0x107c005438189be 0x8dc2e78b7e8843)) (q (w 0x101c1b4894f0cb6 0x10c105443383ae 0x196c0fa89050b3a 0x10cc4a7822d0d2a) (w 0x10e0eb836706d2 0x8b611782350419 0x8be4b580af12d9 0x1a742de8d9709a5))) (q (q (w 0x8d6358870b0e1a 0x1f2419a830d0015 0xc3600787150d62 0x2a219c19d1111) (w 0xebc1b140938126 0xc344bd4449839a 0x8d2186c8890596 0x1eba239c33f0b22)) (q (w 0xc3618686fb057e 0x8d41d7847112e1 0x3524556855908a6 0x65432942358e46) (w 0x8d40c1819b0316 0x1b9441c87f51112 0x11cc79086fb1b72 0xafc11ac9730e46)))) (q (q (q (w 0x3c4c35a84fb061a 0xa4c06e842088e3 0x1c8c0eb88831132 0x11c437282c5066a) (w 0x1ad427d830d046a 0x1f3c44842359e26 0xda211ac36f046a 0x1c940d782470892)) (q (w 0xb641cc82048527 0xd641b0844d18c6 0x1c94149830b03a2 0x251c2bb8f1303ae) (w 0x3c4c11a857f001e 0xb1407e4235837a 0xd3426880af0372 0x3f60de8f13046a))) (q (q (w 0x110a11ac1d1087d 0x148c54a8a3b1742 0x23a40c588a28527 0xcd6033892c861b) (w 0xe6603380690419 0x6bc1b3806b10d9 0x81c3b781fa8843 0xc540eb83d5041a)) (q (w 0xc5639181d706c2 0x2c23d858b0369 0x14245c1868118a6 0x18a44a7831f0cbe) (w 0x91c4ab872304f6 0x15dc0eb831504f7 0x3f600780fd1e26 0x1c8c11983910015))))))) (q (q (q (q (w 0x1c940f742338cae 0x87c14382a0862b 0x77406e82370062 0xa7218fc00f0b9e) (w 0x7d41054391850e 0x1174117443f84be 0x87c01c80e88887 0x5cc1cb82371c42)) (q (w 0x1bec2e781dd01ba 0x8ca01cc3a70d5e 0x75c39186571706 0x3f40b9cf1301d3) (w 0x113406080f083bb 0x1bac3f882eb152a 0x114c31985230b5e 0x1cf433d8183088e))) (q (q (w 0xed431483e309a2 0x7740eb87230cae 0x3c35a8f13069a 0x3c62bb80fd0d5e) (w 0x7dc02e810d1dc5 0x1f843e241dd878a 0x3f400786b50222 0x3c418a80f1016e)) (q (w 0x2e12078c1bd01fa 0x121441340fd850e 0x15a43c641bd8506 0x32ca119c55f0ef2) (w 0x14ec005428385de 0x25443e4895305df 0x12426e43158d62 0x37410243979d62)))) (q (q (q (w 0x3c3928222874f 0xed616288ae8447 0x76603081d90419 0x2645658ae51289) (w 0x3c25f84e107a6 0xa2401b8b6c8133 0x2b2c366809907be 0x1aac02584d30ba2)) (q (w 0x122c35884e10036 0x81201bc00f062a 0x1c1c02e865d072e 0x6d4073869f002e) (w 0x1cfc226827f053a 0x345c18581d1080e 0x1ac478981d70e46 0x3c42bb80370916))) (q (q (w 0xc2c1b04037801e 0x75c3918d17067e 0x15dc35880371e26 0x111201bc173001e) (w 0x197438386d904d6 0x137c009848b091a 0x26600787210d62 0xdc04c800f0221)) (w 0xeb44bd403781e2 0x2c16482bf12c6 0x3c01b858d0b0e 0x133)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,3800484190580992712726),(3,10604437637),(4,7674683292164526555269),(5,14631420108),(6,139103321989175),(7,163),(8,139103322218702),(9,123709488275657),(10,9445746396616225120463),(11,9798992004),(12,4685909891720541683777),(13,15369674953),(14,7768700182563646550120300613918744),(15,1022627332334852472087108984886),(16,38386973832974677137874972),(17,4021840609816753848364),(21,16711868629),(22,108312969576589),(23,77378189223827284806606873),(24,8449626715836416032917),(25,990910679572586548),(27,140202632470649),(28,9408879935013365497908),(29,129659876868988179732037639),(31,9076770979996406718599),(33,633901470964047010479390064692),(34,8117540287063797243956),(37,9076798002144061571207),(39,59848285179029953738506375),(43,3657493733317098383164714666171748146913419282),(46,9731907719),(47,76472860120872193237770402),(48,13490004101),(49,9731907717),(50,62871559003799854209179781),(51,12953460881),(52,13490069641),(53,12953460911),(55,125908376657972),(58,9445746381770133381279),(59,139102516093015),(60,936843840987472005),(61,16711688264),(64,139649050722388),(65,1040457423105220809),(67,38365811920806453636391324482660539411576364630033),(68,389300641935232441916208542080267184160785),(70,1013428127148810399),(71,4422080338314117699579800034803847),(73,981896879624298639),(74,141304223694912),(76,1148536110801952821),(78,125909249695949),(79,14647012062339038109700),(84,16979255381),(85,136902620020800),(86,4685909891720541708343),(87,66527433515093),(88,1153048512093036720),(91,123703179010133),(92,9445872500154771898583),(93,67),(94,972895730904850567),(100,139103322161207),(101,14942159953224739758086),(103,1002834193910409017964586123268),(106,127007486189734),(107,15385147560759206117436),(108,9335174022963675185252),(109,86321663205428),(110,15369281588),(111,117107988783156),(112,86321663090740),(113,172884214037704915515739414656665107464221),(114,117108525670452),(115,117107988668468),(116,140203236450497),(119,513166747193309628407299497221132640501785),(120,17114497145),(123,8191327264457543114887),(124,3579078225696647258134),(126,9076816018191838306356),(127,633894216855781051937538490544),(129,1135037413527888044),(130,77380587498725151291490356),(131,671110015247155224),(132,38388006895682650443800607),(135,11074052148),(137,29319919505397767626555414),(138,77379554359460933129224351),(139,1062190941012775680964485652501),(141,257517825444211009154460098580),(142,240188780772717486580921737238),(143,12987070831176427577376),(146,139646433435673),(147,62871263855894124295159943),(149,9150598488138068492316),(150,38387453493361539474243616),(151,38386973855493774584840214),(153,314474552489441283485173227542),(154,968376734893375635),(156,12885893145),(157,1116972981668618360),(159,1013416028762390664),(160,972894631594926228),(162,1032479775164267866584403681309),(163,9445881501853313941663),(164,1153060606586519697),(165,15369347237),(166,1144045712428351679),(167,37782068079683264107937804),(168,139102986444973),(169,14362001473),(170,1135044009858662472),(171,1121502420960272541),(172,12987079838376688607257),(173,58654294939653462651035739978771669001),(174,314474553374930040517063884831),(175,959364588171845684),(176,15504023725),(178,9335079445721561104484),(179,633901772605264650573268140084),(180,138552827412601),(181,127008962699471),(182,12986944728737325260817),(183,8302012220404127940661),(184,14362869846),(186,1139528917520589001),(187,1153060608197230756),(189,1148555360443310255),(190,72238003744461302576939040),(195,139098758209588),(199,4686035998008135917599),(201,123155771826209),(203,12986944728737324965905),(207,267917366304858986892813368242517855957049888458981442),(210,981897982155620454),(214,1026930674324283416),(217,13134550210374361554989),(219,1315079681447600132),(220,1035937873579024408),(221,1139533865390080096),(222,15237560097920403300371),(223,32705069114395361789558216706421112410616195743810),(224,586846449257846766231025156228),(225,1139516820543406132),(226,76472712488368409553420340),(228,1062963875161702575),(229,436896998315253785),(230,12953460909),(231,9408852909568586064073),(232,11611185204),(233,1135023660840230966),(234,1135023664799686749),(235,1581233),(236,125907571703941),(237,95118292983860),(238,1040449722094067847),(239,1010196854899879905402200621122),(240,954848889419833398),(241,139102516387892),(242,1026915284114505781),(247,1153061707843379393),(248,136347495440409),(249,11745419399),(250,15503581351),(251,15503515783),(252,881489780646695517812570234948),(253,126455515504774),(254,11879637157),(255,129757741858885),(256,2150158273491347520844867620093956),(257,963886876610789430),(258,96768164659336),(259,11812520100),(260,9150598493086072537208),(261,11812520072),(262,11812503688),(264,1159778962943774404862602389654696778042441753),(265,519972560685161018099072178292426002497566),(268,1035953266741813272),(270,1153061158020030629),(271,102266259734690),(272,116556353404953),(273,631418941572175005576693555252),(274,126035202730826948493983789),(275,1035953272043544681),(276,3914940856760319666274954059169884),(277,139104932773974),(278,15906218120),(279,963886876610854966),(280,28413151353713248545480726),(281,8215247431306696700396243467370527),(282,11610947636),(283,135255434215599),(284,130302598029444),(286,3514711),(287,34897343597550057887119129673395410492580658888748),(288,59485508650031222213458178638443257922),(289,1139547609486663704),(290,972891882211803271),(291,106115556941876),(292,8449590687589555871796),(298,131402243891334),(301,1139534415145738326),(302,1153060607593242676),(303,1450159),(304,564564738657337360201624387716),(305,1013416031648342176),(306,76473007654280289156612148),(307,16710942744),(308,1450157),(309,12483698850),(310,1139534415213011132),(311,77076142290424057174417565),(312,15532653963203970900038),(313,77380624270623805621510302),(314,117656200593472),(315,314470019017608721424500105241),(316,139101174481084),(317,77076437460848884871086132),(319,959372834509135924),(321,1711436584052023349),(322,1139547059529613432),(323,12550823988),(324,12013690932),(325,103366039478324),(326,77379554463065167384551569),(327,1148557006959288372),(328,16644751446),(329,15385147560759206051860),(330,124807187431476),(331,1139533865389334624),(332,1139531664957227170),(333,103914923008052),(334,103366039732276),(335,103366039601204),(336,97867541938228),(337,90169886793780),(338,103365100077108),(341,1139516819469762719),(345,139101174235188),(346,959348643239198744),(353,1026926276277731383),(359,110514207752337),(362,32945590051500394952376348),(363,12953354376),(364,126456656355462),(365,139102583201846),(366,250093207781356225952315768849),(367,1153027620230922385),(368,38388007003775639711572030),(369,38387896246749454301323311),(370,2576175541247500710423878523133977),(371,126034501659974905484714052),(372,9113547359708362563741),(374,15089999660526313381934),(375,1139532216055480524),(379,14020088513049064284205),(380,31133566489239492302921753),(382,1139534415682797773),(383,106115557187636),(384,2089209),(385,126455515504777),(386,103916399468596),(387,5192928283521803565767378060279970),(388,76472675527316920062967965),(389,106115557072948),(390,1134993975838253089),(391,1139536064412590180),(392,1139536614907412644),(395,851275997957562420),(396,6862981519125196628020),(397,4612122917624860950560),(398,38387896215219308503482400),(399,9076838541687332077620),(401,63473212966837899587181743815665393708),(404,37782658542155949306093600),(410,869299194304897169),(411,1531271707766267929),(412,1148524020670759074),(416,74959230689865670297845857),(417,1139536613296578748),(418,7221379674950059629081201264328756),(419,513182367407179002306714962768497826406470),(420,140204444491989),(421,139650795937950),(423,1711437685778645084),(424,38387896215218206508572701),(427,8322211925),(428,77380661308229888955785268),(430,77078208478886550144565408),(434,16711753921),(437,115153910974974218081640473),(438,572004987136565279),(439,15033376864),(441,466888511384669673117611231649598252949543),(442,6937198167393267421107041014636569),(443,1013430876867567812),(444,4685909891720541372436),(445,125909182554305),(447,12953370760),(448,1153045214095122592),(450,15033172033),(454,1139547610292060360),(456,103366643712052),(460,110513871945873),(461,123153423269943),(462,125352446558233),(463,616563056453364185377967079556),(464,1026937276964839556),(466,126034354072506568654004260),(467,1031421082832273460),(469,136354475016247),(471,1148524020670759033),(472,2150158273188931589491075288940550),(473,9335065929424181969072),(474,85770027368473),(475,1040449724912885926),(476,1032479775533247790653549084724),(479,130857387499655),(480,8523413694331284504783),(481,139101174374452),(483,37783396443444093938540569),(484,37783433305404295186980889),(485,136352327270425),(486,1035945575865442438),(488,136903559790678),(490,140200686092463),(494,140754199298102),(496,29319587432472646057697300),(498,32644797613789417134792777),(499,13208364209366677250121),(500,136897653809177),(502,127006478434329),(504,3579091736499086163988),(505,33249260523596731722121289),(507,138555176222816),(508,1144036915261579422),(509,99135754586070623149301765),(510,15053020595190753755202),(511,33551455035463848864268334),(512,32946918338680239438708780),(514,4605441480993011562074790314869793722334437401),(515,1153027619090071604),(516,1148556458747240655),(517,9445867998201525428263),(518,7674638256168252833927),(521,12986944728737727643665),(522,114860939934234693262360653),(523,38387232159456451411697686),(524,15385147574503101579341),(525,881516070503235683983752314957),(526,126035128835749417312296977),(527,1153047412446986404),(528,9445746381771072880797),(529,963886876610789401),(530,135800693096500),(531,558512880086581272),(532,1026930679424852100),(533,1013431426489106456),(534,38388006895683748143300637),(535,12987079838376688607261),(536,38388006895683748747452445),(537,53330676465697),(538,11007041669),(539,609136020532996767301737037958),(540,1720444885033148487),(541,2251609936497299083896645445173292),(543,15503581320),(544,14093884498193162969135),(545,8412679184493468131382),(549,12987070831176628543513),(551,1139534415010627648),(552,9445804952206936850594),(556,1148538315932745878),(558,1026930674324283446),(559,29319919527919614054105110),(561,871611341004838065631303827472),(562,77380587539283388877365300),(565,9150598490336890331256),(567,138555177050236),(570,85768417058849),(577,37783433354946641343520793),(580,262469585527588075255755751428),(586,14093884498192760496175),(589,140753327743152),(592,8523368657784919023751),(594,9335174023513498132693),(596,8449586183988720205876),(600,628943061604271189872566714500),(606,1153027620231053345),(609,1135012671898640540),(610,103363288014900),(613,97868145918004),(618,999917878962077846),(620,1013416029903380532),(635,231455318646857),(638,1031422181135917108),(641,124807187562548),(642,47152719200481452363358262),(644,1153061707239112879),(645,1153060608063275196),(646,16980582615),(650,37783433305411991298613273),(652,124805576818740),(653,9150598491986426708088),(656,16711950549),(660,4612235510914549817373),(662,37783433323421443952320585),(668,633900261816934025358023565432),(671,968361341596360756),(674,1032498816114906718314271637556),(676,125907840344228),(680,4990042280206309504225031536951430),(681,6936714437379219685400),(682,8117535783463230349364),(694,1026935627428962436),(699,991285),(714,8412688192242478899252),(716,12618144951404469870623),(717,1153060607593439420),(718,130857387475110),(721,215426352397781691466688806934),(725,135802303709236),(736,9298167940976811319452),(737,972894630654926900),(744,15436906723),(746,1139542110049198132),(752,7859114711802325475380),(753,105557411667993),(754,77078097798422106008182941),(762,1153027619224346784),(769,1139547607807819828),(770,99136381775375726545518600),(772,141303954710553),(773,77380550654806286855954604),(776,9445602249538486280244),(777,8376934779233518709762481707278391),(778,1121515610669908022),(787,139103322087600),(788,1148524018724503604),(790,881501563393400308432514744324),(791,71637267500358471861739718),(792,12986944727637813633041),(805,1135037413527748780),(810,9408978994413287260212),(818,1540281106178498585),(819,9371981930071911170222),(820,8117535783463565893684),(822,9445872513898734166068),(824,959351393092788276),(838,9113723013288842002484),(840,1927607717301207090),(851,9408947487359112798260),(853,968391031362986036),(863,1153060607525888052),(871,135802303840308),(877,103364630306868),(878,1157563659410440256),(882,37783396429939893804277812),(884,1153027620096680081),(894,9335169515514951745656),(900,1139547609687924788),(903,990910679572701236),(905,954868679756406809),(907,9445867998201525928047),(908,86867257270295),(916,12987210442765882810399),(925,37783396443450691880722449),(927,117110606028852),(928,37783396429933295929032733),(929,1787965337157812228),(932,1823994134176776196),(933,1842008532686258180),(935,1878051627853185044),(936,1139547610896007344),(937,1130522268155822230),(938,139104932782281),(939,262462330902642123870004674578),(940,9408956494009484279928),(941,9298118361792853803060),(946,702630267588354102),(947,3547417),(948,116556286443604),(951,13490004103),(952,117655865049143),(953,3547423),(954,3252517),(958,3350823),(959,262470492148165809933201719312),(960,14499618272979467206722),(961,1783483730447679532),(962,1819512527466643500),(963,1842030525603495980),(965,945885326617274931470811078664),(967,126035128804232467466305562),(972,3547447),(974,3252537),(975,12618036865012607426579),(976,1116978477548609557),(977,46527969874944918816594907785074999304),(980,74357461301979076927676551),(982,3252585),(986,3449161),(987,3481929),(988,3514697),(991,136352327729177),(992,633901773084911525537613578372),(993,1878068121400131634),(994,9150598488138068787264),(996,140204712845519),(999,109959283539993),(1000,1031432077814431796),(1002,3514709),(1004,9150485859658302169097),(1013,12618036865013211799574),(1018,3514721),(1025,9408839394920943370390),(1026,3449189),(1027,3481957),(1029,3383655),(1032,3481959),(1035,4612122919273859915805),(1037,4990007617582904262690735348285575),(1038,2576175538225075417860921795027005),(1040,141303954800664),(1044,86867257516055),(1046,4464575988282216226838),(1051,999917878962077875),(1057,119860593524760),(1062,68916926151808524284928198),(1066,1909596069181636702),(1071,139102583947318),(1073,9445872513898264404125),(1074,17046683701),(1082,16711139352),(1084,38388006895682650913603616),(1103,103367843486942513972305945),(1126,1153051262080065712),(1127,36573732722546268940345376),(1142,77380587498748243787415740),(1143,126034354072502719557697556),(1144,139104932864213),(1145,7707630123939939599821518391328796),(1151,1139533859148005463),(1152,8080642276071874658451),(1156,77078319199902630703136940),(1162,14093884498193632993367),(1165,138555109113881),(1166,1450129),(1168,12986944727638752878617),(1179,138552828133500),(1182,702640713216827416),(1183,1035942826683719814),(1186,8043748802220925706402),(1187,9408839394919600980130),(1189,9445854485206171025608),(1191,869298643609600052),(1192,140204712829133),(1193,9408979023552426246306),(1194,126035128867289459990233148),(1195,139101174472756),(1198,9445746396066402181280),(1202,129756332163183),(1203,9445881489758954578080),(1215,4686036011203483730014),(1224,124826276812127629019258942),(1230,67405584369311056089612424),(1233,12544240884268099248148),(1234,9408956492909435781240),(1237,102762421323924269040902169),(1238,7563957791726800871560),(1239,3579051200253008257049),(1240,206716307021897),(1244,257520848017045989605989679112),(1295,37783433305411993916112928),(1297,1720444885033271358),(1298,14093884498192558907423),(1299,1540282755446382614),(1300,1878069770868924493),(1301,1720444882952806462),(1302,3416421),(1303,12618009843414641926169),(1306,3383639),(1308,14093884498192760234015),(1309,3416445),(1310,31133566520768538924982345),(1311,1589839396126687324),(1312,37783433354953239219109920),(1313,37783433323428041827393568),(1320,3383679),(1321,3137917),(1330,869299742987010207),(1334,977347095474798616),(1338,1616859343012642866),(1339,9150310206077084893214),(1340,12618144956902162473030),(1346,38387896273767753061204000),(1347,1724931989905735712),(1350,135805055565988),(1354,3416405),(1357,29319919527919614859722784),(1360,1927609368179343420),(1361,3449173),(1362,1711437685778513980),(1364,1720444885033402430),(1366,12987070831176964505632),(1368,14093884498192558989367),(1373,1153060608666992819),(1374,262470492037476332793191841836),(1377,4362510360),(1379,17046683713),(1381,7933005284632488460420),(1382,1108012517094187174),(1384,8412616123095850721344),(1389,972890232944377992),(1391,139101979811997),(1393,16643981365),(1397,1134960438653132824),(1402,1720444883154198590),(1409,1144045712428294318),(1410,1071980420332527792),(1413,9150337241971252297848),(1421,4686036011203080978492),(1426,12987070831177568067609),(1429,136905708183753),(1433,257520848090832965900827885576),(1434,257520848017045989606123896840),(1435,257520848090832965900962103304),(1438,12885336089),(1439,1157561997727277081),(1442,37783433305410893599178784),(1443,1855551774141546556),(1449,14094388902452416749655),(1451,117653515968537),(1454,124825428261900238379884582),(1458,116553870123033),(1460,227806659927586938473215590408),(1462,623989487689483388551901184148),(1463,12544240884268099321929),(1466,567044848352607465658708041748),(1468,991297),(1469,1153027620096827559),(1471,9445868003702573760684),(1472,140749300424785),(1477,103367843513964111937658905),(1479,1026930671908069430),(1481,272378244514564324466885181462),(1484,31133234447846165530722324),(1485,124825649627337670324174870),(1499,109955995148313),(1500,12885336088),(1502,85767611662357),(1507,16980582646),(1510,864776896871931929),(1511,1720444882952634419),(1512,227806659411078104409348145160),(1513,16712122561),(1514,12544222866021097381908),(1516,314474552969101674194794111049),(1521,10330847735215691055112),(1522,255043456596755788029891911700),(1524,4612122917624860639254),(1525,314473646274691918429740843030),(1530,136904298913985),(1531,37782769240641937435402317),(1535,10330856742414945779720),(1536,74357239909522245437104278),(1537,3468402264857574031380),(1542,77379554359460933263442077),(1543,314470321470415540720478142508),(1545,5192861427202789063576067635724464),(1555,1116998268757663769),(1559,9445602263832338882705),(1560,69823657410009289765077124),(1564,7932901679850289528979),(1566,4686036011203080994878),(1571,1535796200598241372),(1577,1153052361591693488),(1581,13208413748962578186278),(1582,13208332683068834390054),(1586,314470019275912684102266372134),(1588,869283242392649744),(1589,1139516821281816738),(1592,140754200305865),(1593,8523409190730717003911),(1596,9298194926832661831741),(1599,702630267588354072),(1600,9298185943824139460677),(1602,16711950537),(1603,38388006895683750760792096),(1605,12987079838376621506589),(1606,12987079838376621940768),(1608,314466089898014508338383159316),(1610,309521885785499995704404811836),(1612,14093884489946423025695),(1619,9150589481488032718968),(1626,1711436584052023325),(1627,9150553421901131186296),(1628,16711139382),(1630,1153051260939010159),(1633,15385052987366054699085),(1636,6896281739058667973788143892611076),(1642,141295566192694),(1648,1071983720075550921),(1650,990910129817288852),(1654,108312969494662),(1655,99135754568056224505602065),(1657,38388007003775639711367199),(1661,9150490364358582894712),(1662,106114750791696),(1664,1720444884026376251),(1665,16711950551),(1674,12544348975607361216585),(1677,1153035865628205165),(1678,9445746397716005167305),(1681,68916741670855888258367620),(1684,114852565098905084663398469),(1689,74357129233564152391516306),(1691,38388006895682649101434911),(1695,122408425186410819356295234),(1696,119688342092277903713206338),(1697,38386973864499874327928857),(1700,12987070831177568526368),(1701,12986944723789791100945),(1713,29319919527918515347783700),(1717,136904499511396),(1718,4219216619733235869011128433573952),(1722,12544348966810663755801),(1724,107599010100150317097787465),(1725,16711868617),(1726,1067478469435760772),(1728,13208337187768711651407),(1734,14093884496543895789647),(1735,12544240884268098854917),(1737,4464580493531446640672),(1740,16711876801),(1742,140754200305877),(1743,140754200207561),(1753,314474552120465838824252162068),(1757,1153060609606852828),(1758,16980582616),(1761,124825428261900238379860023),(1762,29319919527919614859411478),(1767,314474552489265612859512143894),(1770,36573843403010710727557149),(1775,309514329740872988338164072470),(1781,129757876101284),(1784,14020097521897586565149),(1785,9076770979996407218326),(1788,16711868609),(1792,9445746397716005183689),(1794,1013428676904648840),(1798,12544222866020157857817),(1814,38388007003775639040221215),(1816,2576128490155799620174094440783916),(1819,38388006945224996063715360),(1825,999917878961823879),(1829,38388006954232195318456352),(1830,532533),(1835,12986944728737324982289),(1836,999917878961578119),(1837,31133566520765789206003734),(1844,1121515609998917656),(1845,136905774383158),(1846,567044848352715553701045698645),(1848,1157562007659970644),(1849,1035953266741813302),(1851,9298059812248247607377),(1870,1026926274868076569),(1871,1035933474257035289),(1881,1711437685778645052),(1885,12544240880419607224340),(1886,15385039471619370270793),(1894,954875284611965065),(1927,16912449657),(1929,1572985),(1933,12885893144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722820 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161c005828f1e25 0x26478780370b1a 0x28c4b380968133 0x11dc03e81ab081a) (w 0x75c43f8e5710b6 0x31a4162887d0e46 0x16b42d484610a56 0x60c35b88390fea)) (q (w 0x9240748629044e 0x2641e785910ab2 0xdc2c685870016 0x3c2bb8f1301e2) (w 0xdc2bf836e80fb 0x170440d407d80fa 0x12b407282b51596 0x5d41c781410b86))) (q (q (w 0x15dc44884e10d56 0x15fc078848b0d62 0xdc2c685870016 0xb2c04bc00f00fa) (w 0x1f43e780968133 0x2b2c40d801680fb 0x12b42e180e50b82 0x1aac0ba838f0282)) (q (w 0x1ac404c807d09c2 0x2c2bf80f10916 0x3c01b858d0b0e 0x26b404980a4806f) (w 0x11b4005407d8342 0x1f648e89ad00fa 0x1f2049c00f0555 0x274005407d8342)))) (q (q (q (w 0x1a0c33d869b0cc2 0x254c4a889a4812f 0x5a04cc00f0d62 0x2944554409d80ba) (w 0x2e400a800a8147 0x2652052c72d05fa 0x2614088c9890a46 0x36ec31e80968283)) (q (w 0x68c5328308812f 0x224a0a8c00f02a2 0x1b4c04b417395d6 0x25414c81d71b76) (w 0x2a1c6c64097801e 0x1acc3d4417588aa 0x92600689788357 0x1372147cc7f1125))) (q (q (w 0x1bf2155c4930216 0x75c04b863d0936 0x2a04ac34d012a 0x262164c54f0a7a) (w 0x100204cc7c90dfa 0x16bc64684110ace 0x1fe425186e31a92 0x1d8c3b38a951476)) (q (w 0x11ac2e442fd8d8e 0x137c146895d0a36 0x3c19c428d8362 0x87e007821e8613) (w 0xc5a18ac00f14c9 0x3c4a74317801e 0xe5e0078c2e8673 0x31aa08ac00f0229))))) (q (q (q (q (w 0x3c2f043ad801e 0xf7e007862887a7 0x25121f1c00f0ca9 0x3c6184401801e) (w 0x10460078c0c881b 0x412222c00f0bc9 0x3c14c4105801e 0x111e00789468533)) (q (w 0x55a0a3c00f028d 0x3c3084157801e 0x9be007826e8893 0x992226c00f09b1) (w 0x3c02f4265801e 0x71600781c480bf 0xd72235c00f1595 0x3c183435d801e))) (q (q (w 0x10860078420860f 0x10a13dc00f04f5 0x3c1354043801e 0xc66007831884d7) (w 0x59a228c00f08a1 0x3c1ac4167801e 0x3e007803886b3 0x1841068ced1c09)) (q (w 0x6bc29c4039802e 0x189c20083b288e3 0x2e6272872d0172 0x22202fc05f1099) (w 0x150400543b3855e 0x1d0c0de87cc88e7 0x3b32067c0bb019e 0x52c10685ef0cce)))) (q (q (q (w 0x52e10a82690c82 0x222c3568bd30bc5 0x6f657186ad17a6 0x9a610383030419) (w 0x2ee20dece4d0379 0x644090430380f6 0x5a242c8770fb2 0x8b433d448d80c6)) (q (w 0x1c8c0eb86571212 0xd9c03583ac845b 0xba4222436386c6 0x1594473833f04de) (w 0x205c54d426f8ab2 0xc22174c1990a56 0x4a43c74367839a 0x9244c941298ade))) (q (q (w 0x9340c043ad942e 0x123e1c28988888b 0xd8c1cb83130629 0xd8e0de8b568627) (w 0x27b21cbc8f1089d 0x1dbc00b44918456 0x116c59a406180c2 0x1cdc21044998a4e)) (q (w 0xcf40e684108937 0xcf639b849b0612 0x9a224ec56702e9 0x1d603a8115042a) (w 0x1b72189c1a70625 0x13cc6cc449f8e4e 0x7fa25ac985095f 0x1ed44b883d70c7a)))))) (q (q (q (q (q (w 0x65c59b87f30c36 0x7fe0ca805b08c2 0x25c32683e712e1 0x114c28988110ea2) (w 0x2e2c089845f0fbe 0x219c18988d10e32 0x218c457819503fe 0x1a4c34a85630752)) (q (w 0x75c4bd896f12e6 0x459e82bd0d7a 0x25e571849f06c6 0x12d404b830110c9) (w 0x25e57181bd079e 0x1ec4c18d9f1309 0x2b8c24f809707af 0x25c1cb846e812f))) (q (q (w 0xc8425e409795c6 0x215c5a98680872f 0x2e2c089823d08a6 0x55c46887190316) (w 0x158c1d48515115e 0xaf40eb896f12e6 0x2b8c1b18001167a 0x25c57183d70d8e)) (q (w 0x25c1f48ae2812f 0x18e031809c812f 0x25e5718609012d 0x2b8c6cc84ed16c9) (w 0x2746ce8984813b 0x25e57180970e66 0x5bc118849b0ec9 0x1d446887190aea)))) (q (q (q (w 0x366427983570002 0x1ec1e781bd092e 0xd8c0eb8ae3057a 0xaf45cc8972813b) (w 0x34606883570a62 0xaf44be833d115d 0x403a871901a2 0x75c1e784f3013a)) (q (w 0x2b8c0de807b1b32 0x25c2f18363092e 0x25e1638ae3167e 0xd5c1fb88f112d5) (w 0x11dc005409d92de 0x2a422781ba81a3 0x2b8c04b826682df 0x1a5425286c28377))) (q (q (w 0xe5c21842318d7a 0x8c445182bd885a 0x222c0eb815710fa 0x25c44a856315c6) (w 0x208457142c7837a 0xadc5ae433d812e 0x65c08987ef1322 0xc4c0c1885b08c2)) (q (w 0x21f42b183a90126 0xaf444488a302ae 0x186c0eb815710fa 0xcf416388991116) (w 0x2b8c44988a50ac6 0x6f404b88950376 0x87401381e48127 0x228c103820b0462))))) (q (q (q (q (w 0x215c15c8a3903ce 0x13043f1823d0f32 0x222413e88290662 0x4445873503ae) (w 0x2b8c452856310fe 0xea40de8097112a 0x225444982670126 0x9e57181bd012e)) (q (w 0xc0401380971585 0x1584120402795c6 0x25c44540938ab6 0x9c15d8ae300f6) (w 0x225a013c0971112 0x9c57180970a42 0x67a013c0971126 0x156c2b0880b0f6e))) (q (q (w 0x2dbc51e87cd0fa6 0x99c44c83a90c36 0xd5c29184810176 0x1b8c24a802282af) (w 0x106442b828305ee 0x1b1c3ed823d1476 0x2b8c18088a514f2 0x22541ab85230902)) (q (w 0x8e01381bd012e 0x174c51e856302ad 0x2b8c13383a90046 0x25c44a83570a46) (w 0x168a011c027037a 0x15d4198859906e6 0x1b1c43f882904fa 0x52c45281151112)))) (q (q (q (w 0x12041ab84970602 0xea439983cf004e 0x75c44a80011136 0x6f401188971116) (w 0x20a208ac09715c6 0xc444807580ea 0x222c0eb81151132 0x226c3998027112a)) (q (w 0x40de8023112e 0x222415d809715c6 0x2b8c04b8303012e 0xfac12283cc8047) (w 0x25e15f8022804f 0x25c44482cb0045 0x25e35989728047 0x277208ac25b130d))) (q (q (w 0x4544f6414b889e 0x137c2a180a4822b 0x55e47f89f8814b 0xbba0cbc2db12f5) (w 0x4544f0419f8a9a 0x2dc03b814a822b 0x277a08ac297022a 0x149c0ef414b81e2)) (q (w 0x6f60eb8b048377 0x25aa0efc3ed1319 0x304a0f2c96d0026 0x14d4239421d8776) (w 0x6e00d81cf0812 0x38146398395002d 0x109a0e7c4eb00c2 0x29443c5424586ae))))))) (q (q (q (q (q (q (w 0x96e41c87b91062 0x5a07ec02301f9 0x1043ad827d8546 0x75c0378207041a) (w 0x59a141c02301ba 0x1741d341678e5e 0xa5e011825f03e6 0x3740b3c02302cd)) (q (w 0xa8e7878f1b0046 0xa8c06e81670271 0x65a151c0231e1e 0x1dc1518895058a) (w 0x37418841979e1e 0x1c9c11842a38046 0xe4c5468b2a8463 0x264a15bc02301ba))) (q (q (w 0x285c45081f1012a 0xa0c4ca4095832e 0x65e451897b0582 0x252141c2c11329) (w 0xd1a04ac1970462 0xffc4188a510872 0x23cc07285130a2e 0x125448a841510fa)) (q (w 0x1b1c2b182e101c6 0x29444198a3b113a 0x8c41c87f51062 0x8c615a827c832f) (w 0x1b3c102806b0671 0x8c0258e591c86 0x83402082308097 0x3740eb806f040e)))) (q (q (q (w 0x8c64508f130046 0x4a6243851f0251 0x9fa0afc28902bd 0x8c0af427d8046) (w 0x834585820682bf 0x3740af81d700de 0x1c941ac427f8046 0x9fc4c942bb8046)) (q (w 0x9fe11882c50582 0x81c0378041002d 0x69c46842bd841a 0x25f4490886707be) (w 0x2ec071852b0e76 0x1adc41c87f512ea 0x75c15e42bf8046 0xaf601180dd02be))) (q (q (w 0x25e2118c2310272 0x84a118c23104fe 0x3d450f8a5105f6 0x1264592845f0fde) (w 0x1b1c2b1849d0636 0x84e29581950752 0x394261867504d1 0x1b0c34a84250bd2)) (q (w 0x1b7c06e86c10d9e 0x8c1188001012a 0xd6c17f831884ff 0x8c36086c30d9e) (w 0xce40358318858f 0xb1c25482cb85fe 0x57c4c3806f002e 0x8c11880dd0056))))) (q (q (q (q (w 0xc1412f831885b7 0x22bc170c023062e 0xbbe1d4856305d2 0x9fa17bc2bd1115) (w 0x3740af8017058e 0x9fe011823100de 0x13b400b82cb1311 0x9fc0af84a900de)) (q (w 0xb1e011823101ba 0x54e118802b02a5 0x158c17482e110f9 0x226c44888750752) (w 0x54c15b8001012a 0x12a4037815f002e 0x8c118827f01ba 0x25a41778cb88597))) (q (q (w 0x5c16582c112e6 0x9fc0af84a900de 0x54c04a80dd056e 0x54e01182310002) (w 0x54c17b42cb85b6 0xba6295845e85b7 0x22c41d480fb0ac6 0x258c4c68997179a)) (q (w 0xaf418082e10156 0xb6c0a98001012a 0x9fc25482b70596 0x1bc06e815f002e) (w 0xba2037c0230462 0x13b41c24095832a 0xb1c037823104fe 0x2de4450406f80de)))) (q (q (q (w 0x8c6132888a82a7 0x9fe01180dd00de 0x21fc0c0c5590301 0x2d40598351143e) (w 0x21f449e824b049a 0xbac12383390542 0x1dbc03085530512 0x75c1cc820d040e)) (q (w 0x228c36381731116 0x374444806f04fe 0x1042a9427f8046 0x2c6c106820705d6) (w 0x5cc44581b903ae 0x374346831f1146 0x9fc118802300de 0x229401180dd00de))) (q (q (w 0xd0a118c06f01e2 0x54c118427f92ae 0x66464342319142 0x148c2b183250042) (w 0xb14118402186ae 0x1b6c2628016856f 0x234215ec023048e 0x1b1c69b8a1f0302)) (q (w 0x93405a80b3032a 0xb64175802501d6 0x173c281851904d2 0xaf44578bbd16ea) (w 0x75c103820d0082 0x74c4b5823101ba 0x8c4bd86c700de 0x2de44b180f112fa)))))) (q (q (q (q (q (w 0x992059c06f056e 0x258c059818181ba 0x8c5bc806f056e 0xa942818e6c8167) (w 0xaf43b78030849b 0x75c1528503041a 0x8c06e806f048e 0x932132cc270063)) (q (w 0x994118424d8046 0x9fa132c0b312f2 0x2d4222427f8046 0x18416c81fb196e) (w 0x329c2e785190ede 0x2dd4106820703b2 0x276c06e81d70a92 0x8c13f8a1700de))) (q (q (w 0xbf417d8292816b 0x7660ca85250ec6 0x285c1a086c70169 0xb044c9852504fe) (w 0x6541bc89eb12f2 0x8c413287a1118a 0x2d6059806f13b6 0x606011806f0301)) (q (w 0x1440208bff0aa1 0x81c34686a10b9e 0x3740eb8b75041a 0x1b1c0ec802300de) (w 0x13ec0c08a170682 0x174c1bc89eb016a 0x264c0ca85250b42 0x1bc4ed87a10582)))) (q (q (q (w 0x8c44bc8265118a 0xf5205ac0b30176 0x3c0eb826904f6 0xb044c9802301ba) (w 0x2d450c823112f2 0x26944f5400f8166 0x9a416c8be50a12 0x1a34020831f1412)) (q (w 0x75c20f820d040e 0x276c391897901ba 0x3c01189cb00de 0x264c29280b51432) (w 0x1bc4ed87a10582 0x8c44bc8265118a 0x4d400b400f8166 0x1b0c0548e708167))) (q (q (w 0x1bc6bd82430922 0x228c037838d1146 0x1bc44940a9801e 0x22940108888816b) (w 0x35ec18088951116 0x2d41e7807b001e 0x14fc00b4135801e 0x10d413484c3052e)) (q (w 0x1fd4318885b123a 0x9341758aa51092 0x63c43f86c701ba 0x22543568bd31116) (w 0x44498889015a 0x1b7c0378173001e 0x2a409a88910046 0x1c4a054c00f10ea))))) (q (q (q (q (w 0xf3c03d80ad80de 0xd5c6bd8490826b 0x1d5442f4135826a 0x3c037813512f6) (w 0xe344ee41358152 0xc141c8418180de 0xa43e841d98046 0xc64106801701c2)) (q (w 0x37429f81d904d6 0x180c4ca40298046 0x12443568bd30582 0x606011818106ae) (w 0x4d40c0838d12f5 0x4d600780a900de 0x300c17581171541 0x1b1c2b180fb049a))) (q (q (w 0xc046bd8997130e 0x8c4c7852301ba 0xf3c03d80ad0582 0x21e4175824c815b) (w 0x35ec4be896d0d8e 0x74c00780dd0602 0x8c037896b0dbe 0xc9c3ab86908303)) (q (w 0x31408b82f30bf6 0x21e400c8c871c96 0x674363856306f2 0x60200cc0230902) (w 0x1ec0568963033a 0x4d400780a9079e 0x1cd4356894a815b 0x247443440c597a6)))) (q (q (q (w 0x130c5a2826908c2 0x28e44698029179a 0xbac373884114a2 0x265c27986c7049a) (w 0x374180868d0d82 0x261436f81410002 0x1bc2d0800f018a 0x4d416080ab0046)) (q (w 0x45e00780a9015a 0x1184134891d10cd 0xbac0148b450986 0x1b1c0c7824d11a2) (w 0x1a34360897d09e6 0x25a400080dd0602 0x258c4b586df03a6 0x1bc2d0800f018a))) (q (q (w 0x45c4b1819d0046 0x1bc09a80ad018a 0x3e054800f0b42 0x1192014c3570921) (w 0x1cb4151801108d2 0x2a6011800f112e 0xa82056c0230539 0x8c0ed41178046)) (q (w 0x606011829e826b 0xc2a0ecc02305fd 0x8c15241db8046 0x39601180e483f7) (w 0x39a06fc02301bd 0x8c14440e78046 0x6de01181b68463 0xa1a121c02305a1)))))))) (q (q (q (q (q (q (q (w 0x8c14d424d8046 0x9fe011895684cb 0x101a143c0230671 0x8c26542898046) (w 0xa6e01184fc852f 0x14fa14ec0230a31 0x8c1a2429f8046 0xa9601185448543)) (q (w 0x165215bc0230aa9 0x8c2ea42bd8046 0xb2e01183d2858f 0xa2a168c02307bd) (w 0x8c1f1428b8046 0xb6e011866885b3 0x19c2170c0230cd9 0x8c35542e98046))) (q (q (w 0xbce01185aa85df 0x180a17bc0230d7d 0x8c2a942fd8046 0xc0e01186ce85ff) (w 0x41a182c0230dc9 0x8c36d41078046 0xc4601187088617 0x61a189c0230d19)) (q (w 0x8c08241878046 0x976011825c820b 0x1c3a0f1c02303c5 0x8c39f43178046) (w 0xb5601182d4864f 0xad219cc0230c59 0x8c3a042b58046 0xace01182b2867b)))) (q (q (q (w 0x38a1a1c0230785 0x8c02240e38046 0x36e01180da808b 0x11221a2c0230771) (w 0x8c01943478046 0x91e01182468067 0x1132070c02301c1 0x8c35343598046)) (q (w 0x71601181c486b7 0x3721b1c0230849 0x8c0e140dd8046 0xa5601182948387) (w 0x742087c023021d 0x8c13d41d18046 0x8d6011823484f7 0xc62021c0230085))) (q (q (w 0x8c11143198046 0x8e011831e8447 0x54a054c0a91145 0xc7e00788971a06) (w 0x314c17581b91635 0x9a4147824f16f6 0x1ce40eb8031040e 0x3c4452831f1116)) (q (w 0x17c40378d031142 0x3c054889701ba 0x1af463883128153 0x225405b88a10e66) (w 0x1bc06e88970152 0x225a054c0b5001e 0x1bc01141b9801e 0x2dc44a80830d66))))) (q (q (q (q (w 0x2d444d80011142 0xb14041c1b90152 0x2d600783848153 0x262403d83cf0189) (w 0x1bc05489f7016a 0x11a40e240b5801e 0x1cb415181770022 0x3f40d2417781ba)) (q (w 0x8dc6f5821f0c7e 0x173c0b0816b0d66 0x20a07ec0dd1412 0x38400b41618582) (w 0x1ccc18986bc81c3 0x81a0b5c0dd00de 0x75c0de8269049e 0x20dc012829a834b))) (q (q (w 0x11f449f806d0b76 0x69402085f508f2 0x81c10682690412 0x1ce40eb837b0be2) (w 0x374054899301fa 0x2a605a8d0302c2 0x1f1407ecc8502d5 0x6145b4416b80de)) (q (w 0x6e647380510a62 0x83409587a10902 0x27ac4ed835900ea 0x37407e81d70062) (w 0x1bc00689370e72 0xb142f8816b00eb 0x20c05a81610152 0x263400087c482d7)))) (q (q (q (w 0x4ac3d081b8838b 0x75c0188359041a 0x27ac240806f01ba 0xf3c03d89eb01f6) (w 0x1da40e2800d126e 0x8a0dcc2c500de 0x1bc06e80750626 0x1bc0b581c50372)) (q (w 0x2d40b080a9058a 0x4e404140238106 0x25bc6818979069a 0x1b203ac023001e) (w 0x694012847908fa 0x14c45ba85cf053a 0x22bc5de86c70082 0xc44bd820d040e))) (q (q (w 0x258c06e817703ae 0x25ac007896f00ea 0x602012c06f0046 0x3f44bc4031848e) (w 0x1bc01282030083 0x96007802312de 0x944be80f10081 0x3c037802312de)) (q (w 0x8e1fb8a16801f 0x964c28bf513b5 0x1064c68bf51411 0x1b649b80290509) (w 0x276a037c3d113d5 0xd9c1b440758296 0x1c9412381af0842 0xcfc0d4835c8107)))))) (q (q (q (q (q (w 0x3c6c45040a98b0a 0x28423680d0816b 0xf2c5bc81f08143 0x3dc00b40d1816a) (w 0x1f206ec2ef09c2 0x22c02e81790262 0x7c203ec1a1021a 0x5a045c0b50272)) (q (w 0x45a07ec0df01ce 0xce2086c0e7021e 0x159c20941178eee 0x1fc43438ebc8263) (w 0x45a0a5c31d0b52 0xe9417387490bae 0x34c0638055145a 0x18c416e89b90fe2))) (q (q (w 0xe0c0cc852508c2 0x31e2918c8680ab 0x91c0d1831506bd 0x30f4566821881a7) (w 0x34c43f856b0662 0x93410f806b03e6 0xbcc14a88a3002e 0x74408783270302)) (q (w 0x9f412381e31112 0xb82035c00f01ca 0x26740cf41178e5e 0x1d4c17981170956) (w 0x11ac0308df309aa 0x45e177827f064e 0x5860e681d10409 0x5c08b804906fd)))) (q (q (q (w 0xc9c17784e100c2 0x144c170411784fe 0x1cbc380842f0d8a 0x20c441c8a510fea) (w 0xcc408b81ad0d6e 0x1ac43e887f0ad6 0x9e20b5c00f1112 0x74418a417784fe)) (q (w 0x7ea0b3c16702ee 0xad400b8179821e 0x59c0b54199864e 0x2b6c005416b9146) (w 0x11ac06e80bd0b12 0xbbc193819900c2 0x1dbc0f9837e817b 0x2db411889008343))) (q (q (w 0x68e24582b5002e 0xbac25082191635 0xbbc27080bd0346 0x21f429586df0916) (w 0x157411f40bd801e 0x1b8c114889b0c6a 0x6640d3806703ba 0x216c51d880b14a2)) (q (w 0x20c417582fb05e2 0x1adc58d873b1066 0x21fc05e81ad1122 0x1b1c295888906a2) (w 0x2274035887d02d6 0x3c05d88931132 0x1c0436282e080cf 0x5dc0ac83210a26))))) (q (q (q (q (w 0x20e466a8a510fea 0x25a42b589b11062 0x45c162897111a2 0x1ae007834d1236) (w 0x30e405ec13716d9 0x34a08bc23101be 0x9a209bc1d103ae 0xcec18a815983a2)) (q (w 0x5c073817882d7 0x344162806682f3 0x68c0b3897a8347 0x884068806700d6) (w 0x5a035c0d100ce 0x87c185810f0342 0x604126827d03a2 0x219a0b3c24701ca))) (q (q (w 0xc843fa83351cae 0x11744d88cf31072 0x15ac123816712d2 0xb144b888d1115e) (w 0xefc00b41a3801e 0x1174326832705de 0xb9454282eb1ce6 0x25d4468856b1a6e)) (q (w 0x68c0ca852b058a 0x9f20d1c00f0d8e 0x68c1da8137826e 0x156473982e48353) (w 0x3c4ba80f70942 0x3dc08b801681ef 0x122c36f82ef09c2 0x6ac03c801681ef)))) (q (q (q (w 0x8fc1af8973062a 0x202c52881a7064e 0xbec178845308b6 0x219c2ac855d05d6) (w 0x2c6c6c9883119fa 0x11744d8873b05ca 0x25c44ba80f712d2 0x6a40ca852b058a)) (q (w 0x122c05d81a3026e 0x19c0358221001e 0x394018406781a2 0x1ae19381788063) (w 0x316a033c06706dd 0xa5207bc64f0762 0x226c0fb8ce1020e 0x79c15c810101ee))) (q (q (w 0x1934342841b06fe 0x2bd43808bcf1456 0x28b44058a511932 0x20cc4188799152a) (w 0x226405d86b71076 0xf3c198856b113a 0x3de007887d048e 0x2b7c05882f71085)) (q (w 0x3dc10c81d70e5e 0x3c43e818700c2 0xb3c4d683a08163 0xeec42d806500d2) (w 0x60c0c6845303ae 0x57464381090432 0x21f405888a302e6 0xcc42b580bb092e))))))) (q (q (q (q (q (q (w 0x1a8c6704065801e 0x304451864d0386 0x3244643812d0432 0x19429281891baa) (w 0x19600783310ad6 0x1c04152851303f1 0x228c5168a5104fe 0x5741c188331062)) (q (w 0x1940d688910d6e 0x226405d856b0662 0x8d40694065801e 0x2c614f806103ae) (w 0x3de646855d0289 0x38c422989651551 0x216c49e81311b26 0x8fc44d83bb059e))) (q (q (w 0xdf40eb863301ee 0x202c52887f50dc6 0xbc451d8a29068a 0x20cc418883905f6) (w 0x226405d86b71636 0x3c43e86c7113a 0x1dbc0fb837e81ef 0x8dc059821e8203)) (q (w 0x7ec14a81d1021e 0x7d41db40b38d66 0x1fc42ec874e820f 0x128a084c5a91482) (w 0x45e54a8a3b1a52 0xa2c26e810b01d5 0x53a075c6a30d42 0x38c4039c2fb00e6)))) (q (q (q (w 0xd7c0d3885b1a96 0x2aa444e80bb0642 0x159c0758ce10c9a 0x125c08485590aba) (w 0x8641dd86b310fa 0x30408b88510fe2 0x42e00788990d8e 0xd7c03482350629)) (q (w 0x2cc0858183127a 0x75c0808107050e 0x5cc05880f70432 0x3de00784971146) (w 0x41e0eb816b02ed 0x8d2085c06510fe 0x40418a81d105fe 0x21fc085827f02ee))) (q (q (w 0x19443f80f700ca 0x21f207bc0d100ce 0xa84289852502a2 0x228c54a8a2d04fe) (w 0x1adc1c183051066 0x21fc07b81ad1122 0x344033889900ca 0x2aec0564065801e)) (q (w 0x5dc18a81d10c8a 0x192056c27f0e5e 0xccc16a4065858a 0x15ac18e8d371482) (w 0x74c46886c70316 0x3de1a6814312f6 0x5740c5856b0211 0x2ef44bd88d10d8e))))) (q (q (q (q (w 0x125c0ea80bb12e2 0x222424b80f7001e 0x38606d80e081ef 0x2c087846704c1) (w 0x2b7c17b820d0802 0x61c03081d70e5e 0x7e4380410b801e 0x144c1908a2d14a2)) (q (w 0x233c0bb88331062 0x25a45c7845d1362 0x4c6007897104fe 0x2ef4648832102ed) (w 0x15ac098810b03c2 0x125c07b88d10316 0x14c3d140f79112 0x25c664847f0776))) (q (q (w 0x8fc6c78bd512e6 0x1d9c54a880b14a2 0xbec1788cc30efe 0x20c42ac855d0ace) (w 0xf1c6c9883b1066 0x25c405d86b71baa 0x4c6007819512d2 0x18400b810f0419)) (q (w 0xeec08085590556 0x4c473981090d66 0xc144b486c703ae 0x3c444819512e2) (w 0x25a40588bbd115e 0x125c4bd81d3060a 0x3dc056800f12e2 0x344033806512ea)))) (q (q (q (w 0x1944b7839b00cb 0x1944b6877100cb 0x11ac56d8ca680cb 0x19e1778cfb01ba) (w 0x19c06f80bd05d1 0x43c2144067996e 0x9f416d82b702c6 0x144c29189db01ca)) (q (w 0xcc46e78c870246 0x22840c5856b01e6 0x5a058c00f048e 0x85c0e881350632) (w 0x2c447380d3053e 0x2c60eb8a1713ee 0x122c17784e100cd 0xbec178878680cf))) (q (q (w 0x18d451f811e817b 0x32c156848481bb 0x1d9c1af8785034e 0xc84195832f0c6e) (w 0x2c946438a410ff2 0x28043638a0f1366 0xd429588a1032a 0x4ec09340cb801e)) (q (w 0x3de229846110ee 0x15740d5823f1411 0x283c4d980cb0ab2 0x65429589cb01ba) (w 0x3c50086c71142 0x15640be859c8197 0x28241e281ab03ee 0x202c52880cb0c36)))))) (q (q (q (q (q (w 0xf243f782fb05e2 0xc9c03580f70896 0x22840ca8a010d8e 0x3c4e5848b0a56) (w 0x2465b817e8197 0x156443b81a70122 0x287c19d845308c2 0xbac14381d90792)) (q (w 0x1b1c03389cb0196 0x22840ca834103ae 0x27dc05888c50a56 0x14c0904009942e) (w 0x11ec067809f10ee 0x19f43c287831b1e 0xcac1978767152a 0x18cc31b864d0d16))) (q (q (w 0x358c64387f90fe2 0x26cc5928e371c96 0x65450086c7141e 0xfba029c00f0a56) (w 0xef408081a10962 0x3c0eb80050ede 0x2fdc345848280cf 0x3ac05940918c6a)) (q (w 0x282435983bb19c2 0x2af455486510c9a 0x2ce50789b31c62 0x201431981b70bb9) (w 0x211c33e85cb00e2 0x32d432683ff029e 0x2cc554820f05e2 0x1dfc3ba80731c62)))) (q (q (q (w 0x114c03380911a82 0x1b1c50789b30df6 0x14ac0ca83411402 0x159c2ae8559079e) (w 0x23144ed87a100a6 0x24600788a103ae 0x2a5405980351991 0xe2c3f882fb05e2)) (q (w 0x26bc55683c90712 0x28043638a0f0122 0x156429581950682 0x1e8402985670aba) (w 0x22840eb88c513b6 0x7a415c4035801e 0x27c3478abd1c62 0x332465a8d4105f6))) (q (q (w 0x28a41498d8f1aea 0x21443cc8a951476 0x159c2ae852b10b2 0x18d46238e0c8123) (w 0x27a065c52b0712 0x17dc0a782b900e2 0x2cc554828105e2 0x114c03980671c62)) (q (w 0x1e543f8844b08c6 0x1bec01a81170c42 0xf3c29581950682 0x35043d680910ab2) (w 0x1b1c06587810f96 0x14c2b3855d1402 0x75c46289db0f42 0x3c4d98a0f1142))))) (q (q (q (q (w 0x1d8c04f8120806b 0xa4c3bf809b00e2 0xd417583c9029e 0x14c2ae85671a82) (w 0x75c50789b3079e 0x276c06587a1032a 0x280445086c7118a 0x32dc2064035801e)) (q (w 0xc5460780791412 0xbac718835f1552 0x1b8c37385590c6e 0x21245928c8b196a) (w 0x11540d38a510fe2 0x1f3454a87d508a6 0xb744d589af10ee 0xd44e584fb0706))) (q (q (w 0x244ed87a10196 0x23141a081950a56 0x283c4d981d70162 0x285c50086c71142) (w 0x27ac4bc800f13ee 0x2822004c0d100ca 0x186c285859b0782 0x52c2308b330a26)) (q (w 0x21dc3ec856b0706 0x272c27d81830016 0xbdc374832111ce 0x2b7c056810b0566) (w 0x27dc500872f02ee 0x78c4ed827f1142 0x34403289eb001e 0x186c0df400b8012)))) (q (q (q (w 0x414289812c806b 0x82c340824b0c9a 0x1bec034847b0696 0xc84056872f03ae) (w 0x11b4047405382ee 0x1c60cf854d0a76 0x94436982390141 0x1c414c82e10df2)) (q (w 0x1ac1a5800500ba 0x5dc39781d704fe 0x350c4ed4071815a 0x239c0da856b00e2) (w 0x5dc05682b30642 0x231445089f70df6 0x1ce060848480e3 0x2c06880710011))) (q (q (w 0x9540e0400980ca 0x1a040338683021e 0x75c034847b0732 0x5c08784348017) (w 0x216c2ac806580fa 0x214444486311562 0x21fc1a2829f0fe2 0x22440c7861b0706)) (q (w 0x226444d88a302e6 0xac0008e691116 0x3c35686c109d2 0x1e60078e9c80e3) (w 0x502047c2c10155 0x23c048c14b0582 0x240c583310e26 0xb04469409b80f2))))))))) (q (q (q (q (q (q (q (q (w 0xc94063409b8136 0x2754501819d0163 0x552059c00f1316 0x2ca058c0ab0162) (w 0xd143f840918122 0x2654063c61b0b52 0x244192898d0222 0x438980b10706)) (q (w 0x35b2048c0b30012 0x1fc42d2845300c6 0x21a430d891d068a 0x26140a080ab15a2) (w 0x6740cd898d132a 0x26c14f80b30122 0x1b04274802b0002 0x3c00480710d5a))) (q (q (w 0x26e007897080c7 0x25a45c7819d018d 0x74c4bd896b12e6 0x4031809b12c6) (w 0x1ab436084e90056 0x18e007800900e2 0x1ab436084e9011d 0x2c6160849e811f)) (q (w 0x247403e848d1ad9 0xb044698869053e 0x1fc46778aad08a6 0xe0c05883450f66) (w 0x1c43898079011e 0x1f601586ad0d7a 0x23c03e861b1d3d 0x18c2b580790ab2)))) (q (q (q (w 0x1e6004800100e2 0x234c434829f00c9 0x219a03ec19d0336 0xd143d98cef00ca) (w 0x2e3c468861b053e 0x25ec4b5897312d2 0x15ac03e80790136 0x13a403880630ab2)) (q (w 0x4356802b0d82 0x18e0b8800f0012 0x962032c0b11145 0x211c1a988050366) (w 0x34fc55287a70f12 0xbd406b82e300aa 0x172c1c1861b0652 0x226444d889110fa))) (q (q (w 0x2ec0008e69113a 0x11d41928c870d8e 0x1b9a02ac2c1001e 0xb8c1fe8849017a) (w 0xca424e855d0faa 0x2f3404889ab0c36 0x261444580ab1162 0x1544c5898f131a)) (q (w 0x405d80650d8e 0x1af4031802b03aa 0x2435686c109d2 0x322c01a4055801e) (w 0x202c3db88070fe2 0x1f343e98a9508b6 0x2f340668e0d07c2 0x27344db8a0b118e))))) (q (q (q (q (w 0x39c424f8c811406 0xd600780011146 0x14a46a0879d0485 0x2264448887d0652) (w 0x13a435a80bb1cd2 0x3c21986c712ea 0xe0c30d834480cb 0x22e445b88c10fe2)) (q (w 0xce2038c5290b52 0x211c55188051b1e 0xff43ba82ed154a 0x1e62b3855d1a82) (w 0xdc445982f51929 0x1e4428844080fb 0xe0c2e5861b068a 0x23041b58aa480f3))) (q (q (w 0xca403e807918f2 0x26c038896b12d2 0x754000843300ca 0x258c363897509d2) (w 0x1b042748055006a 0x24356802b0d7a 0xae247817100c6 0x24015850d0455)) (q (w 0xac6fc80088057 0x1e0c04f8be2806b 0xbc41c3876705e6 0x26e43fc82eb05f6) (w 0x118402d85af0792 0xd4446d834710e2 0xb8c45d852b032a 0x13cc34c896d0062)))) (q (q (q (w 0x186c39a8d9917a6 0xac44a807b079e 0x279c35a806f1342 0x2424889e10d8e) (w 0x26007803513c6 0x158c64382ad1b89 0xb1c13282068057 0x24740a48751073e)) (q (w 0x144c229885b0dea 0x1fbc2d485ad02da 0x43444d81931322 0x1a5c34c832514da) (w 0x1c9c17e8dbd0d26 0x1ad40008563178e 0x228c00781e30012 0x2425b80d10052))) (q (q (w 0xa0c16082fc806b 0x224a01ac0d1006a 0xa401a89850582 0xd600484b701a2) (w 0xfcc408868710a9 0x24743a8864d07ce 0x8440ff845310ce 0x172c5db861b0752)) (q (w 0x367c05d8971115e 0x1c9c17e8bcd1cd6 0x158c4bd81e3178e 0x3c00480010ba2) (w 0x25ac06880351112 0x2425b8029006a 0x119c0e4403581a2 0x348c12f82c90206)))))) (q (q (q (q (q (w 0x3941658045052e 0x21f2022c00f021a 0x37c443e40558a56 0x158c55888511476) (w 0x1a6402280550012 0x15636086970dbe 0x15444c801d1135 0x400485631562)) (q (w 0xd4068888b001e 0xbec3278e30803b 0x14ac43c8277025e 0x2f344588be91486) (w 0x3ec05d86c70ac6 0x3c160898b131e 0x1a5c34c804480ab 0x1a42031c4ef1656))) (q (q (w 0xfec51182b10912 0x28b43db88571af2 0x7b43ed87df047a 0xea472d8417113e) (w 0x15403189830c36 0x262c4c7898d0b96 0x158c00e80fb0582 0x1b7c06880010012)) (q (w 0x3c05d80350d8e 0x222c0108892803b 0x120408e40218012 0x3ec16089850282) (w 0x8436f80090ac6 0x141200ec035003a 0x2f62010c6df00c6 0x1ae412f861b0e2e)))) (q (q (q (w 0xb2c14b897112d2 0x1a5c34c8e6b008a 0x11600780e50dbe 0x19f400f8633168d) (w 0x6ec229864d0efa 0x186c0ba821117b2 0x25d44b989690b96 0x21e436385630176)) (q (w 0x60412f82eb003f 0x15604d80e50596 0x7c5ec831b1039 0x25a4135861b0752) (w 0x15412680bb12e6 0x674000809b1486 0x14142b186c70042 0x258c44486c70ac6))) (q (q (w 0x7401a80d10012 0x25cc0e98018803f 0x436f897512d6 0x7c4b180091112) (w 0x660688035003a 0x764c980771329 0x6d200fc2451141 0x158c08382b300a6)) (q (w 0x5a450b40218012 0xbc0808020806b 0xd413f872f00d6 0x7c25b816703ae) (w 0x23b2010c0190012 0x3d409785130f82 0x2b40ca832111ce 0x2314002872f02ee))))) (q (q (q (q (w 0x9fc03b81e300d6 0x3c00f84b7006a 0x6425b802109f2 0x1a449e40218012) (w 0xbac1438879087e 0x38c10c81010332 0xd340b3887d0a56 0x20c2017c00f113a)) (q (w 0x26c40cb8c3d0c26 0x22640178891035a 0x2ec1a685631142 0xbec21d402f801e) (w 0x321c542845f05a6 0x14ac07c8ddf1486 0x14e3638563032a 0x13e402ac6a51a45))) (q (q (w 0x3940b38031021e 0x280402988c504fa 0xbc07d82c5141e 0x8400484b70176) (w 0x1aa017c00f0032 0x21e473982eb0202 0x22bc0ca852b01c6 0x59c1a680bb12ea)) (q (w 0x18e4448979001e 0x394018810f00a9 0xafa02ac00f04fa 0xd344b488af08ba) (w 0x640048065801e 0x18c27c805512f2 0x6425b802f1112 0x276a010c0210012)))) (q (q (q (w 0x241ab801f0442 0x7440fd401f8042 0xbe12380e101a6 0xe64053802d07e9) (w 0xbc49e806908f6 0xdb4015887f0306 0x6b40eb81011112 0x5cc24080af0432)) (q (w 0x3c36f88a11126 0xb1409989da8057 0xfc2016c56301f6 0xbc4578bbd032a) (w 0x39cc46881d70202 0x12dc4b5822f0396 0x158c25b8443001e 0xac0168979001e))) (q (q (w 0x12dc01084f5003e 0xc4200fc0190012 0x26443f785a90a26 0xd0c0c183610642) (w 0x99c2b1827f0566 0x8540ac40218e6a 0x2f6432681d716fe 0x186c00080211146)) (q (w 0x3c39a889904ce 0x129c179402180f6 0x2f4c6cc827f0622 0xb60078a030057) (w 0x186c0898b811725 0x282c18683a90b96 0xc4425381c2805f 0xd1c73b811280c7))))))) (q (q (q (q (q (q (w 0x231c01783a9032a 0x1a6401880631416 0x1cd45e98d9903ae 0x158c01683cf0002) (w 0xb601080fb00f6 0x24da017c40b1725 0x12dc01684f31b7a 0x7c03d8009079e)) (q (w 0xea404a402d8032 0x1a600789fd117e 0x172c30d802f1cb5 0x2302017c00f0752) (w 0x1a40178a0700a6 0x2f4c0eb86990062 0x1b7c00085630e6a 0x2ec01080fb00f6))) (q (q (w 0xf3c25b802d095e 0x2400c801f00f6 0x1a64031897a805b 0xa44b58bd31b32) (w 0x2400c801f096e 0x56c1094029805a 0x172c30d88af164a 0x39ac02280bb12e2)) (q (w 0x3c1e7856317a6 0x12ba010c02100f6 0x8425b807b079e 0x6400f802d0052) (w 0xc3c50140198012 0xe1200fc00f1402 0xac4c440218032 0x55c4fb89f90042)))) (q (q (q (w 0x123a010c0190012 0x641d540298032 0x3172015c01912de 0xea44058b9b0816) (w 0x12ca016c00f0c36 0xdf414b86830206 0xf6c1ec80c108a6 0xb43b087b10242)) (q (w 0xd1c439819100b6 0xc42ba88bd11ba 0x75c34b8699005e 0x1b7c44b80fb17a6) (w 0x241d487350042 0x27c400089f30c36 0xa4015807b0032 0x8600c896f001e))) (q (q (w 0x123a014c0190735 0x44f9800300f6 0x225c07d802913ee 0x6401089d313e2) (w 0x644b7800f0012 0x11e402f8e008013 0x3c052872d09ca 0x2400682c28033)) (q (w 0x4412e4021801e 0x2e400c826b0afa 0x278c01081648023 0x280c4b8800f0012) (w 0x36400f4019801e 0x245018019096e 0x3c44c4019801e 0x2802010c2c5003f))))) (q (q (q (q (w 0x278c00480211a06 0x860078971001e 0x7e007839d003d 0x19340d7828916fd) (w 0xcc419b8705117e 0x237c54a88570aea 0xd640eb87db047a 0x3ec240898b0fd6)) (q (w 0x13b44b889d50582 0x321436189c51132 0x2804000873313fa 0x1b7c3638021003e) (w 0x6600780090032 0x9ca010c4790379 0xaf4699402983b6 0x42015c00f0916))) (q (q (w 0x9fc13640118e5a 0x1042016c96312f6 0x1ce40d7824704c6 0x8ac4f5404583ae) (w 0x2824138808680a7 0x103c1d183bb0ab2 0x40c325862f1c02 0xa4466864d10ee)) (q (w 0x1bec0eb80210016 0x139450780bb0dbe 0x11c4462853108f2 0xcc400989db0e72) (w 0x3c004808d11ce 0x1bfc68d86e28017 0x114045405f8d8e 0x11405a83cb0012)))) (q (q (q (w 0x3444540638012 0x19fa006c0091146 0x542b68d7d029a 0x4c26f86fb06ee) (w 0x214a00ac00f0012 0x19fc32686ff09ee 0x17c400a81030b72 0x2439c838103ae)) (q (w 0x82a034c00f000a 0xfe35981f7007e 0x6641b080691136 0x137c78d81d70e72) (w 0x1be00480131122 0x1dcc11283b318c9 0x2164428840f0c9a 0xf4512884304ae))) (q (q (w 0x8142ac857d0af2 0x5c13281f30096 0xcc444e80bb1a46 0x4c26f82bd0916) (w 0x3c2e582870012 0x39c1b18436802f 0x5c0028007021e 0x4c26f887f0be2)) (q (w 0x182c44d40078012 0x1bc1438355000e 0x1b7c1c081b110b6 0xa443f83310d8e) (w 0x3c6c004873903ae 0xd3a003c00f0df6 0x193431986ff14a6 0x224423c80210d06)))))) (q (q (q (q (q (w 0x1c449828f067a 0x21f439c81d70662 0x343638f1b10fe 0x54c45088890012) (w 0x3002003c01900c6 0x3b423f83030746 0x48475d81c70c0a 0x1d9c54a88ef0f72)) (q (w 0x20ec419883900b6 0x6c406686b710ce 0x25a413f82b312d6 0x644bd802d0022) (w 0x4e416282cd0012 0x156404b8d32801b 0xd841908c3d00d2 0x1ce40eb802900d6))) (q (q (w 0x122c36386df0df6 0x3402008c00909be 0x2af42b6832d197a 0x18cc31b83770066) (w 0x3acc11d85130a3e 0x4417582871636 0x28ec20e8a5104b6 0x219c419883100b6)) (q (w 0xaf41c081b10d6e 0x7944b5896909be 0x1ce405d89750032 0x34004813903ae) (w 0x3c16288d1030a 0xd84190805e8023 0xbac23c8a3b14a2 0xf1c4b488331062)))) (q (q (q (w 0x44298833d0d6e 0x1ce40eb8185001a 0x2409c88af11a2 0x1212006c2c50032) (w 0x193455488590ece 0x5408185b90cfe 0x3cc03188c50be2 0x1bec01488e70662)) (q (w 0xa341c08249142e 0x264c39c81d706c2 0x348c06089790582 0x122c26f806b000a) (w 0x1600780090026 0x1ac002803f0081 0x25e4160899303ae 0x222002c00909be))) (q (q (w 0x21443b989550c6e 0x19342ac86ff10b2 0x15b46be867f0b7e 0x14cc1bb803306fa) (w 0x4c26f86c70a26 0x2aa2008c00f0012 0x1b9c4208a510e2e 0xbac00786c70022)) (q (w 0x283c1468877000a 0x3cc03188c51366 0x92450b88e70662 0x2439c81d70052) (w 0x1bec4bc82c11326 0x4fc1288286800b 0x6c416f805106d2 0x1f5c3b384850242))))) (q (q (q (q (w 0x14c400589cb1356 0x285c00280250f42 0x264c124873903ae 0x244bc82c101e6) (w 0x239c03188c5030a 0x640318007001a 0x241ac8f12800b 0x1c3df88a0800f)) (q (w 0xa44004800506b2 0x193405187cc800b 0x14c41988b7f0946 0x22ec46d8029019a) (w 0x261c022835903ae 0x25b44e882c10706 0x1b0c24889c109da 0x340c642889500a6))) (q (q (w 0x1bec00286b50e66 0x1600780090032 0x1ce40eb83bb01fd 0x86400984e508f2) (w 0x2400788911e36 0x87473940078c3e 0x11e40ef873903ae 0xb144b4801309ca)) (q (w 0x186430f8007059a 0x3c00280090032 0x2402287be800f 0xd8413280be8017) (w 0x69410d8253027a 0x100c1dd8b03099e 0x40c325862f1c02 0xe446682310926)))) (q (q (q (w 0x4c272847900ce 0x1bec39c802916fe 0x36007800903ae 0x16d41bb8d7d0d05) (w 0x3c015851b021a 0x14c41c18bd08023 0x5646289db0f42 0x1f6400a84df0021)) (q (w 0x10c10f81b1049a 0x10435986590cb6 0x2dfc00689cb0c36 0x1ce40eb8a170052) (w 0xb0407989930492 0x61400486fb12f2 0x3c00588c511ce 0x2c1ac87be8017))) (q (q (w 0x2400c80071142 0x1e0048d03000a 0x32144f2861b1381 0x1400382910002) (w 0x19f2002c0090032 0x40c32c80d503fa 0xc5c0af82970856 0x13ac0e7823101be)) (q (w 0x6b410c86df08f2 0x3c05b82451126 0x168408a8034800f 0xfe468e400b896e) (w 0x11e434181030c96 0x3600780090df6 0x168404e80c908dd 0xc4b44011896e)))))))) (q (q (q (q (q (w 0xba00bc3dd12d6 0x863b4898503ae 0x9646c800311c1 0x2a5442b8d150645) (w 0x12ec31b87db047a 0xea41f284810a5a 0xb041ee896b12d2 0x1b1c05d80050032)) (q (w 0xaa453a8c5c8057 0x12042e58003055e 0xbe1a6808a805b 0x222444d802d1125) (w 0x186c08d40339122 0x25cc1c181190972 0xac30a801712d6 0x1b1c27680330582))) (q (q (w 0x1ccc64280110d86 0x642d0802f0002 0x32015c009000a 0x1ce41ac81d70052) (w 0x21fa006c0090df6 0x3c4c00383591c5a 0x228400588890012 0x92401140078012)) (q (w 0x2e2d0800b003a 0x11742ba871712fd 0x75c00688d10052 0xb1409c873906b2) (w 0x1b7c00484b70df6 0x8043e1401d801e 0x7b409483fb1af2 0x1f6c3d88801054e)))) (q (q (q (w 0xdd42028e5b082e 0x242e5861b0752 0x283c00c86c7096e 0x142ba89cb01f6) (w 0x1d9c03981808047 0xa1c10f8859049a 0x6c4326865b0e0a 0x8c504804316fe)) (q (w 0x239c01485750662 0xd640eb800d118a 0x264c07d8739008a 0x1b7c363801d12f2) (w 0x2425b86fb0016 0x1401580070176 0x1e846d9400b801e 0x1c6421189db11ce))) (q (q (w 0x24dc02283590256 0x1c005816f0f8a 0x2400284b70b42 0xb44c240078056) (w 0x2e25b81c512c6 0xcc43268beb0041 0x5c0128b7f0aea 0xd640eb87190052)) (q (w 0x1b1c27680330016 0x4436180ab0dbe 0x435a8733190a 0x2437d802b000e) (w 0x1600780050032 0x2b1a003c38f004d 0x260178301000a 0x2e002800f1ad5))))) (w 0x27ec68182f913dd 0xc040028001141a 0x2e0028cb90016 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,3800484190580992712726),(2,127),(3,569517707961699961060384678089),(4,65),(5,1121449089478238233),(7,229),(9,123709488275657),(10,337595335691824675477282652186038709174280),(13,9408974508407926726857),(15,991332),(24,117110941827229),(27,17114521721),(29,129659876868988179732037639),(34,15101075613),(39,59848285179029953738506375),(42,972894630923739293),(43,3657493733317098383164714666171748146913419282),(46,9731907719),(48,13490077833),(50,4056959812738217437553413585289241),(53,14295728262),(54,963886876812312661),(58,136353669955668),(59,139102516093015),(61,16711688264),(64,139649050722388),(65,140202833617053),(73,59485508650031222471748629415198269506),(76,9408979024651468054648),(80,8043573129395905331336),(84,1148554809278210207),(93,67),(98,1121519466746282177),(109,10537312403),(116,140203236450497),(119,513166747193309628407299497221132640501785),(120,17114497145),(126,14295408774),(129,1135037413527888044),(134,14295646341),(146,139646433435673),(148,15385147557460805148701),(163,1153061706769203359),(176,106114483273864),(179,117111478821021),(180,138552827412601),(187,16980123838),(189,1148555360443310255),(204,117110605922328),(210,1035951623313563812),(232,1417381),(235,1581233),(237,12953559213),(247,1153061707843379393),(249,11745419399),(253,12617810068),(259,11812520100),(271,12483674284),(273,77077507516134644235436225),(275,1035953272043544681),(278,9408974511706864099464),(281,8215247431306696700396243467370527),(282,1417352),(288,59485508650031222213458178638443257922),(291,12953559197),(307,16710942744),(308,126455649779876),(311,5172628525528268986031590219702359),(314,117656200593472),(317,1148528418851627184),(318,117110941712541),(322,1139547059529613432),(323,12953559214),(338,126037453139026699012972612),(349,140202833617041),(360,17114341536),(363,12953354376),(364,140204712665279),(384,2089209),(387,633902378359595161836838142124),(388,140200686117036),(396,102266393886855),(412,107605171312670936087953412),(420,140204444491989),(428,15101075615),(429,1148553160078016699),(433,16577233044),(434,16711753921),(439,15033376864),(460,110513871945873),(470,1117016410968490048),(471,1148524020670759033),(490,140200686092463),(499,13208364209366677250121),(509,99135754586070623149301765),(510,15053020595190753755202),(526,126035128835749417312296977),(547,1148539965200146604),(552,1153052362329948346),(556,1148538315932745878),(578,5679688767733557450794167292837908),(744,15436906723),(818,1540281106178498585),(884,1153027620096680081),(916,12987210442765882810399),(925,37783396443450691880722449),(933,1842008532686258180),(940,9408956494009484279928),(951,13490004103),(975,12618036865012607426579),(976,1116978477548609557),(999,109959283539993),(1004,9150485859658302169097),(1018,3514721),(1025,9408839394920943370390),(1027,3481957),(1029,3383655),(1032,3481959),(1044,86867257516055),(1046,4464575988282216226838),(1156,77078319199902630703136940),(1233,12544240884268099248148),(1234,9408956492909435781240),(1240,206716307021897),(1299,1540282755446382614),(1302,3416421),(1303,12618009843414641926169),(1306,3383639),(1339,9150310206077084893214),(1354,3416405),(1463,12544240884268099321929),(1485,124825649627337670324174870),(1513,16712122561),(1530,136904298913985),(1582,13208332683068834390054),(1650,990910129817288852),(1655,99135754568056224505602065),(1724,107599010100150317097787465),(1726,1067478469435760772),(1728,13208337187768711651407),(1761,124825428261900238379860023),(1929,1572985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722820 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2862006c06105ad 0x4600288a5024a 0xd843b78235075d 0x224413d8199002f) (w 0x15200cc1d70e46 0x1aa00ec16709f2 0x75c391827b002e 0x4478980190f9e)) (q (w 0xc2200bc00500ea 0x1ac1b0876f046a 0x272c39181d704f6 0x4400480171326) (w 0x21fa00cc00500ea 0x1cec394885b034e 0x9d443e82d10a56 0x192010c005006e))) (q (q (w 0x20e43fa8021058a 0x15400f861f1362 0x1dc789816909f2 0x44004803704ea) (w 0x8600283cf0b42 0x9f434f81d1060d 0xd82011c031048e 0x1c8c19f814703b6)) (q (w 0x1fc4d2402583ae 0x11c22c88030142 0x87c0b0804d0092 0x75c03583d500ba) (w 0x264c07485d106b6 0x122c00886b10012 0x7cc0274027801e 0x3f426384c900ba)))) (q (q (q (w 0x35f40818ce5095a 0x2694086847708a2 0x197c0bd84470d3e 0x6d4013828703b6) (w 0x17441ad8023004a 0x122c04c80e90d62 0x264c00882d10e46 0x5da011c00f0012)) (q (w 0x24c6e1402785b2 0x1ecc3d8841d1016 0x21dc3ec846107b6 0xea4500861b079e) (w 0x902014c00f000a 0x1fbc6bc85a708aa 0x28d451681291022 0x159451787db0fbe))) (q (q (w 0xea401481a711ce 0x60c50085cb0c36 0xa600780050a56 0x76c0e8831900d5) (w 0xa45048909042e 0x744628027142e 0xb440eb802313d6 0x84450899312f2)) (q (w 0x168405d80110012 0x1d400c800f079e 0x15cc4164019800a 0x20c00e40218482) (w 0x1074010401d8022 0x216c44d88290252 0x2264444887d10fe 0x8600780050176))))) (q (q (q (q (w 0x7c16280ef12e5 0x20cc418880b0042 0xd640f782270d6e 0xf3c05d836f0576) (w 0x1c8c004803704ea 0x7400780050022 0x1dc00b8f1302d2 0x44004803704ea)) (q (w 0x5e002801900ea 0x11e43ac8583000d 0x9c27580130036 0x1e00880091326) (w 0x2e6c6e1843d0481 0x141d4861b1016 0x7b4042803a8027 0x9041fe88130e96))) (q (q (w 0xfec1ed80c308ae 0x4c3b087b1090a 0x21dc5078129083a 0x280430d87d901e6) (w 0x3c00289cb0752 0x36040f580568027 0x19943cf8c5d07ce 0x1ecc3ed880d07b6)) (q (w 0x186c4f583a90026 0x1c4e587d90446 0x29dc4628a090b96 0xaec1d6804503de) (w 0x25e44fb872305a2 0x5c50088a11326 0x2ec03a80110012 0x1e00780050032)))) (q (q (q (w 0x9a4009c1d10611 0x3a413d83d506c2 0x3c44c981d70e46 0x240088007092e) (w 0x21dc3d98cee802f 0x27dc12386e9054a 0x660078a010706 0x1fc419c82330eed)) (q (w 0x1643e98a95100e 0x643d080151346 0x148c2e5861b01e6 0x285c0c18a0911ce) (w 0xb4439180e9004a 0x264c4d98a0f004e 0xe0c00488a113ee 0x4424b80f11402))) (q (q (w 0x5c4e5800f000e 0x4424b80f112f2 0x36c0da4017800e 0x744006839903f6) (w 0x9ec1b08309067e 0x264c39181d705a2 0x24003849701e2 0x9bc00a400d8022)) (q (w 0x28d402881db144e 0x28243e6822d1212 0x344e5800316de 0x280416881d70306) (w 0x120400488a11326 0x125c07889f70a46 0x3ec00780070022 0x5c4f5806d050a)))))) (q (q (q (w 0x125c07889791142 0xd82006c011000e 0x11e413d81a50026 0x3439281ef03ae) (w 0x1c24b80f11326 0x52009c0110012 0x3cc00989cb0fb2 0x25e450082d114ee)) (q (w 0x21dc0c883ad0b42 0x20c46288a10576 0x3c40048993001a 0x3c0088007092e) (w 0x1c1808996800f 0xd94004c0050012 0x7cc07e400d800e 0x75c1b18269040e))) (q (q (w 0x24003800117a6 0x600289df0102 0x3400480c5000d 0x1c1808001092e) (w 0x461808006801b 0x4e003807b0011 0x222441480031125 0x225413380a90692)) (q (w 0x345fa88a51132 0x3c00980070012 0x440004003800a 0x342d0800a8003) (w 0x40018013000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h76 h91 h116 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722820 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3775,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1021,Z4145,Z1021,Z1021⟩,(R u101 Z1890 101),(R Z2615 u59 59)⟩,⟨⟨(R Z296 u69 69),(R Z3920 u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1248 57),(R u57 Z2067 57),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z529,Z3993,Z529,Z529⟩,Z1529,(R u37 Z2290 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z776,Z4066,Z776,Z776⟩,Z1724,Z2415,Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1077 21),(R u101 Z1933 101),(R (R Z2672 u20 20) u56 56)⟩,⟨⟨Z402,(R Z3937 u76 76),Z402,Z402⟩,(R (R Z1338 u92 92) u122 122),(R Z2142 u58 58),(R u121 Z2942 121)⟩,⟨⟨(R Z587 u44 44),Z4013,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1553,Z2340,(R u120 Z3298 120)⟩,⟨⟨Z805,Z4083,Z805,Z805⟩,Z1763,Z2435,Z3609⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1142 21),(R u101 Z1985 101),(R u120 Z2792 120)⟩,⟨⟨Z459,Z3954,Z459,Z459⟩,(R u28 Z1400 28),(R (R Z2195 u44 44) u59 59),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z670 u69 69),(R Z4031 u20 20),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1595,Z2366,Z3320⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4104,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1808,Z2483,Z3666⟩⟩,⟨⟨⟨Z177,Z3899,Z177,Z177⟩,Z1216,Z2029,(R u120 Z2842 120)⟩,⟨⟨Z502,Z3974,Z502,Z502⟩,(R u85 Z1487 85),Z2251,Z3166⟩,⟨⟨Z720,Z4049,Z720,Z720⟩,(R Z1654 u92 92),Z2387,Z3432⟩,⟨⟨Z930,Z4124,Z930,Z930⟩,Z1848,(R Z2566 u58 58),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1039 u92 92) u116 116),Z4151,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,(R u101 Z1896 101),Z2636⟩,⟨⟨Z309,(R (R Z3924 u76 76) u91 91),Z309,Z309⟩,(R u121 Z1271 121),(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨⟨Z534,Z3997,Z534,Z534⟩,Z1536,(R u101 Z2311 101),Z3259⟩,⟨⟨Z781,Z4070,Z781,Z781⟩,Z1729,Z2421,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),(R u101 Z1938 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z406,Z3942,Z406,Z406⟩,(R u28 Z1344 28),Z2158,(R u121 Z3026 121)⟩,⟨⟨Z622,(R Z4017 u20 20),Z622,Z622⟩,Z1563,Z2344,Z3302⟩,⟨⟨Z813,Z4087,Z813,Z813⟩,Z1773,(R (R Z2458 u44 44) u64 64),Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1159 85),(R u101 Z1996 101),Z2797⟩,⟨⟨Z469,Z3960,Z469,Z469⟩,(R u28 Z1407 28),Z2203,(R u57 Z3111 57)⟩,⟨⟨Z678,Z4035,Z678,Z678⟩,(R Z1604 u91 91),Z2370,Z3325⟩,⟨⟨Z901,Z4108,Z901,Z901⟩,Z1814,Z2487,Z3689⟩⟩,⟨⟨⟨Z186,Z3903,Z186,Z186⟩,Z1220,(R u120 Z2045 120),Z2858⟩,⟨⟨(R Z506 u76 76),Z3979,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1496,Z2257,(R Z3183 u58 58)⟩,⟨⟨Z727,(R Z4053 u91 91),Z727,Z727⟩,(R Z1658 u92 92),Z2391,Z3446⟩,⟨⟨Z953,Z4128,Z953,Z953⟩,Z1862,(R (R Z2589 u116 116) u122 122),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1057 21),Z4157,(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R u37 Z1906 37),(R Z2643 u116 116)⟩,⟨⟨Z334,(R Z3928 u76 76),Z334,Z334⟩,Z1294,(R u121 Z2102 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z4001,(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,Z1540,Z2325,Z3263⟩,⟨⟨Z788,Z4074,Z788,Z788⟩,Z1750,Z2427,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1107 85),Z1958,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z429,Z3946,Z429,Z429⟩,Z1352,(R Z2167 u122 122),(R u121 Z3037 121)⟩,⟨⟨Z648,(R Z4022 u20 20),Z648,Z648⟩,Z1572,Z2348,Z3306⟩,⟨⟨Z823,Z4092,Z823,Z823⟩,Z1787,Z2465,Z3652⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,(R u85 Z1169 85),Z2009,Z2824⟩,⟨⟨Z475,(R Z3965 u91 91),Z475,Z475⟩,(R u28 (R Z1418 u20 20) 28),Z2215,(R u121 Z3132 121)⟩,⟨⟨Z698,Z4039,Z698,Z698⟩,(R u28 Z1618 28),Z2374,Z3333⟩,⟨⟨Z920,Z4114,Z920,Z920⟩,Z1825,Z2537,Z3710⟩⟩,⟨⟨⟨Z258,Z3908,Z258,Z258⟩,(R u120 Z1224 120),(R u120 Z2049 120),(R u120 Z2894 120)⟩,⟨⟨Z516,Z3983,Z516,Z516⟩,Z1510,Z2266,(R Z3205 u122 122)⟩,⟨⟨Z752,(R Z4057 u91 91),Z752,Z752⟩,(R u37 (R u1 Z1677 1) 37),Z2399,Z3465⟩,⟨⟨(R Z959 u20 20),Z4133,(R Z959 u20 20),(R Z959 u20 20)⟩,(R Z1868 u116 116),Z2594,Z3759⟩⟩⟩,⟨⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨(R u85 Z1064 85),Z4166,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u37 Z1911 37),Z2649⟩,⟨⟨Z360,(R Z3932 u76 76),Z360,Z360⟩,(R Z1313 u58 58),(R (R Z2138 u44 44) u58 58),(R u121 Z2938 121)⟩,⟨⟨(R u28 Z568 28),Z4007,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1544,Z2333,Z3294⟩,⟨⟨Z793,Z4079,Z793,Z793⟩,Z1755,Z2431,Z3579⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3863,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1112 85),(R u37 Z1969 37),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z443 65),Z3950,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1367 u59 59),Z2188,Z3084⟩,⟨⟨Z660,(R Z4026 u20 20),Z660,Z660⟩,Z1583,Z2359,(R u120 Z3310 120)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4100,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1798,Z2476,Z3658⟩⟩,⟨⟨⟨Z156,Z3886,Z156,Z156⟩,(R (R Z1205 u20 20) u56 56),Z2020,(R u120 Z2838 120)⟩,⟨⟨Z480,Z3970,Z480,Z480⟩,(R u85 Z1475 85),Z2220,(R u121 Z3144 121)⟩,⟨⟨Z707,Z4043,Z707,Z707⟩,Z1646,Z2382,Z3410⟩,⟨⟨Z925,Z4119,Z925,Z925⟩,(R Z1842 u44 44),Z2553,Z3716⟩⟩,⟨⟨⟨Z285,Z3916,Z285,Z285⟩,(R u120 Z1228 120),(R u120 Z2054 120),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z521,Z3987,Z521,Z521⟩,Z1519,(R Z2274 u76 76),(R Z3210 u122 122)⟩,⟨⟨Z772,(R Z4062 u91 91),Z772,Z772⟩,(R u101 (R u65 Z1703 65) 101),Z2409,Z3501⟩,⟨⟨(R Z983 u91 91),Z4139,(R Z983 u91 91),(R Z983 u91 91)⟩,(R u37 Z1879 37),Z2604,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3776,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1027,Z4146,Z1027,Z1027⟩,(R u101 Z1891 101),(R Z2616 u59 59)⟩,⟨⟨(R Z298 u69 69),(R Z3921 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1251 57),(R u57 Z2070 57),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z531,Z3994,Z531,Z531⟩,Z1530,(R u37 Z2291 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z777,Z4067,Z777,Z777⟩,Z1726,Z2416,Z3521⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1080 21),(R u101 Z1934 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z403,(R Z3938 u76 76),Z403,Z403⟩,(R Z1339 u122 122),(R (R Z2143 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z618,Z4014,Z618,Z618⟩,Z1557,Z2341,(R u120 Z3299 120)⟩,⟨⟨Z806,Z4084,Z806,Z806⟩,Z1765,Z2444,Z3611⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1144 21),(R u101 Z1986 101),(R u120 Z2793 120)⟩,⟨⟨Z460,Z3955,Z460,Z460⟩,(R u28 Z1401 28),(R Z2196 u59 59),(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨⟨Z671,(R Z4032 u20 20),Z671,Z671⟩,Z1599,Z2367,Z3321⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4105,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1809,Z2484,Z3668⟩⟩,⟨⟨⟨Z179,(R Z3900 u20 20),Z179,Z179⟩,(R u120 Z1217 120),(R Z2034 u56 56),Z2849⟩,⟨⟨Z503,Z3975,Z503,Z503⟩,(R u85 Z1488 85),Z2252,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z722,(R Z4050 u91 91),Z722,Z722⟩,(R Z1655 u92 92),Z2388,Z3433⟩,⟨⟨Z932,Z4125,Z932,Z932⟩,Z1851,(R Z2567 u58 58),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1040 u92 92) u116 116),Z4152,(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,(R u101 Z1898 101),Z2639⟩,⟨⟨Z331,(R Z3925 u76 76),Z331,Z331⟩,(R u121 Z1280 121),(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨⟨Z551,Z3998,Z551,Z551⟩,Z1537,(R u101 Z2317 101),Z3260⟩,⟨⟨Z784,Z4071,Z784,Z784⟩,Z1732,Z2424,Z3557⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),(R u101 Z1939 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z408 1),(R Z3943 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u28 Z1346 28),Z2161,(R u121 Z3027 121)⟩,⟨⟨(R Z644 u5 5),(R (R Z4018 u20 20) u91 91),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1566,Z2345,Z3303⟩,⟨⟨Z817,Z4088,Z817,Z817⟩,Z1774,(R Z2459 u64 64),Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1166 85),(R u101 Z1997 101),Z2804⟩,⟨⟨Z470,Z3962,Z470,Z470⟩,(R u28 Z1410 28),Z2205,(R u57 Z3112 57)⟩,⟨⟨Z683,Z4036,Z683,Z683⟩,(R Z1605 u91 91),Z2371,Z3327⟩,⟨⟨Z902,Z4111,Z902,Z902⟩,Z1815,(R u57 Z2490 57),Z3690⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3904,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u120 Z1221 120),Z2046,(R u120 Z2887 120)⟩,⟨⟨(R Z507 u76 76),Z3980,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1500,Z2260,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z747,(R Z4054 u91 91),Z747,Z747⟩,Z1659,Z2392,Z3454⟩,⟨⟨Z954,Z4130,Z954,Z954⟩,(R Z1865 u116 116),(R (R Z2591 u116 116) u122 122),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3791,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4158,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 Z1907 37),(R Z2644 u116 116)⟩,⟨⟨Z335,(R Z3929 u76 76),Z335,Z335⟩,Z1296,(R u121 Z2106 121),(R u121 Z2935 121)⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4002,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,Z1541,Z2329,Z3291⟩,⟨⟨Z789,Z4076,Z789,Z789⟩,Z1752,Z2428,Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),(R u37 Z1959 37),Z2753⟩,⟨⟨(R u65 Z434 65),Z3947,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1353,(R Z2168 u122 122),(R u121 Z3039 121)⟩,⟨⟨Z651,(R Z4023 u20 20),Z651,Z651⟩,Z1573,Z2349,(R u120 Z3307 120)⟩,⟨⟨(R Z824 u76 76),Z4097,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1788,Z2468,Z3653⟩⟩,⟨⟨⟨Z146,Z3883,Z146,Z146⟩,(R u85 Z1170 85),Z2011,(R Z2829 u56 56)⟩,⟨⟨Z477,Z3966,Z477,Z477⟩,(R u21 Z1449 21),Z2217,(R u121 Z3137 121)⟩,⟨⟨Z700,Z4040,Z700,Z700⟩,(R Z1630 u64 64),Z2375,Z3339⟩,⟨⟨Z922,Z4115,Z922,Z922⟩,Z1831,Z2541,Z3712⟩⟩,⟨⟨⟨Z261,Z3909,Z261,Z261⟩,Z1225,(R u120 Z2051 120),(R u120 Z2899 120)⟩,⟨⟨Z518,Z3984,Z518,Z518⟩,Z1515,(R Z2271 u76 76),(R Z3206 u122 122)⟩,⟨⟨Z753,(R Z4058 u91 91),Z753,Z753⟩,(R u37 (R u1 Z1678 1) 37),Z2400,Z3467⟩,⟨⟨Z968,Z4134,Z968,Z968⟩,(R Z1869 u116 116),Z2598,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3820,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1066 85),Z4167,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1913 37),Z2650⟩,⟨⟨Z366,(R Z3933 u76 76),Z366,Z366⟩,Z1331,(R Z2139 u44 44),(R u121 Z2939 121)⟩,⟨⟨(R u28 Z573 28),Z4008,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1545,Z2335,(R u120 Z3295 120)⟩,⟨⟨Z795,Z4080,Z795,Z795⟩,Z1758,Z2432,Z3582⟩⟩,⟨⟨⟨Z113,Z3864,Z113,Z113⟩,Z1129,(R u37 Z1970 37),(R Z2777 u56 56)⟩,⟨⟨(R u65 Z449 65),Z3951,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u28 Z1395 28),(R (R Z2191 u44 44) u59 59),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R Z665 u69 69),(R Z4027 u20 20),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1587,Z2361,Z3317⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4101,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1799,Z2479,Z3661⟩⟩,⟨⟨⟨Z159,(R Z3895 u76 76),Z159,Z159⟩,Z1213,Z2022,(R u120 Z2839 120)⟩,⟨⟨Z491,Z3971,Z491,Z491⟩,(R u85 Z1478 85),Z2221,(R u121 Z3150 121)⟩,⟨⟨Z709,Z4044,Z709,Z709⟩,Z1647,Z2383,Z3412⟩,⟨⟨Z926,Z4121,Z926,Z926⟩,(R Z1843 u44 44),(R Z2562 u58 58),Z3718⟩⟩,⟨⟨⟨Z287,Z3917,Z287,Z287⟩,Z1235,(R u120 Z2056 120),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z522,Z3988,Z522,Z522⟩,Z1520,(R Z2275 u76 76),Z3211⟩,⟨⟨Z773,(R Z4063 u91 91),Z773,Z773⟩,(R u101 (R u65 Z1704 65) 101),Z2411,Z3505⟩,⟨⟨(R Z988 u91 91),Z4140,(R Z988 u91 91),(R Z988 u91 91)⟩,(R u37 Z1882 37),Z2606,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1036 u92 92),Z4147,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 Z1894 101),(R Z2618 u59 59)⟩,⟨⟨Z305,(R (R Z3922 u20 20) u76 76),Z305,Z305⟩,Z1256,(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨⟨Z532,Z3995,Z532,Z532⟩,Z1532,Z2299,(R Z3237 u59 59)⟩,⟨⟨Z778,Z4068,Z778,Z778⟩,Z1727,Z2418,Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1081 21),(R u101 Z1936 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z404,(R Z3939 u76 76),Z404,Z404⟩,(R (R Z1340 u92 92) u122 122),Z2154,(R u121 Z2944 121)⟩,⟨⟨Z619,Z4015,Z619,Z619⟩,Z1560,Z2342,Z3300⟩,⟨⟨Z807,Z4085,Z807,Z807⟩,Z1770,(R (R Z2456 u44 44) u64 64),Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1156 85),(R u101 Z1987 101),(R u120 Z2794 120)⟩,⟨⟨Z463,Z3958,Z463,Z463⟩,(R u28 Z1404 28),Z2198,Z3105⟩,⟨⟨Z674,(R Z4033 u20 20),Z674,Z674⟩,(R Z1601 u91 91),Z2368,Z3322⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4106,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1811,Z2485,Z3670⟩⟩,⟨⟨⟨Z180,Z3901,Z180,Z180⟩,(R u120 Z1218 120),Z2042,Z2850⟩,⟨⟨Z504,Z3976,Z504,Z504⟩,(R u85 Z1490 85),Z2254,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z723,(R Z4051 u91 91),Z723,Z723⟩,Z1656,Z2389,Z3437⟩,⟨⟨Z934,Z4126,Z934,Z934⟩,Z1855,Z2586,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1041 u92 92) u116 116),Z4153,(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,(R u101 (R Z1904 u69 69) 101),(R Z2641 u116 116)⟩,⟨⟨Z332,(R Z3926 u76 76),Z332,Z332⟩,(R Z1282 u91 91),(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨⟨Z556,Z3999,Z556,Z556⟩,Z1538,(R u101 Z2320 101),Z3261⟩,⟨⟨Z786,Z4072,Z786,Z786⟩,Z1735,Z2425,Z3559⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),(R u101 Z1940 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z411 1),Z3944,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u28 Z1347 28),(R Z2164 u122 122),(R u121 Z3028 121)⟩,⟨⟨Z645,(R Z4019 u20 20),Z645,Z645⟩,Z1569,Z2346,(R u120 Z3304 120)⟩,⟨⟨Z818,Z4089,Z818,Z818⟩,Z1782,(R (R Z2460 u44 44) u64 64),Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1167 85),(R u101 Z1998 101),Z2806⟩,⟨⟨Z472,(R Z3963 u20 20),Z472,Z472⟩,(R u28 Z1413 28),Z2213,(R u57 Z3117 57)⟩,⟨⟨Z694,Z4037,Z694,Z694⟩,Z1606,Z2372,Z3328⟩,⟨⟨Z903,Z4112,Z903,Z903⟩,Z1817,Z2511,Z3707⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3905,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1222,(R u120 Z2047 120),(R u120 Z2888 120)⟩,⟨⟨Z512,(R Z3981 u20 20),Z512,Z512⟩,Z1504,Z2261,Z3200⟩,⟨⟨Z749,(R Z4055 u91 91),Z749,Z749⟩,(R u37 (R u1 Z1666 1) 37),Z2394,Z3458⟩,⟨⟨Z956,Z4131,Z956,Z956⟩,Z1866,(R Z2592 u122 122),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1060 85),Z4160,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1908 37),(R Z2645 u116 116)⟩,⟨⟨Z336,(R Z3930 u76 76),Z336,Z336⟩,(R u28 Z1300 28),(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z4003,(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,Z1542,Z2330,(R u120 Z3292 120)⟩,⟨⟨Z790,Z4077,Z790,Z790⟩,Z1753,Z2429,Z3574⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,(R u85 Z1109 85),(R u37 Z1960 37),Z2770⟩,⟨⟨(R u65 Z437 65),Z3948,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1355,(R Z2169 u122 122),Z3052⟩,⟨⟨Z656,(R Z4024 u20 20),Z656,Z656⟩,Z1574,Z2356,(R u120 Z3308 120)⟩,⟨⟨(R Z825 u76 76),Z4098,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1796,Z2470,Z3654⟩⟩,⟨⟨⟨Z148,Z3884,Z148,Z148⟩,(R u85 Z1171 85),Z2016,(R Z2830 u56 56)⟩,⟨⟨Z478,Z3967,Z478,Z478⟩,(R u21 Z1452 21),Z2218,(R u121 Z3138 121)⟩,⟨⟨Z701,Z4041,Z701,Z701⟩,Z1635,Z2377,Z3341⟩,⟨⟨Z923,Z4116,Z923,Z923⟩,(R Z1839 u44 44),Z2547,Z3713⟩⟩,⟨⟨⟨Z262,Z3911,Z262,Z262⟩,(R u120 Z1226 120),Z2052,(R u120 Z2900 120)⟩,⟨⟨Z519,(R Z3985 u91 91),Z519,Z519⟩,Z1516,(R Z2272 u76 76),(R Z3207 u122 122)⟩,⟨⟨Z763,(R Z4059 u91 91),Z763,Z763⟩,(R u101 (R u65 Z1692 65) 101),Z2401,Z3491⟩,⟨⟨Z969,Z4135,Z969,Z969⟩,(R Z1870 u116 116),Z2600,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3821,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1069 85),Z1931,Z2655⟩,⟨⟨Z383,(R Z3934 u76 76),Z383,Z383⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2140 u44 44) u58 58),(R u121 Z2940 121)⟩,⟨⟨(R u28 Z577 28),Z4011,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1546,Z2336,Z3296⟩,⟨⟨Z796,Z4081,Z796,Z796⟩,Z1760,Z2433,Z3583⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1133 21),(R u37 Z1972 37),(R u120 Z2790 120)⟩,⟨⟨(R u65 Z450 65),Z3952,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u28 Z1397 28),(R (R Z2193 u44 44) u59 59),(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z668 u69 69),(R Z4028 u20 20),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1588,Z2362,Z3318⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4102,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1800,Z2480,Z3663⟩⟩,⟨⟨⟨Z173,Z3896,Z173,Z173⟩,Z1214,Z2024,(R u120 Z2840 120)⟩,⟨⟨Z492,Z3972,Z492,Z492⟩,(R u85 Z1481 85),Z2222,Z3155⟩,⟨⟨Z710,Z4047,Z710,Z710⟩,Z1648,Z2385,Z3415⟩,⟨⟨Z927,Z4122,Z927,Z927⟩,(R Z1844 u44 44),(R Z2563 u58 58),Z3719⟩⟩,⟨⟨⟨Z288,(R Z3918 u76 76),Z288,Z288⟩,(R u57 Z1239 57),(R u120 Z2057 120),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z525,Z3991,Z525,Z525⟩,Z1521,Z2276,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z774,(R Z4064 u91 91),Z774,Z774⟩,Z1712,Z2413,Z3506⟩,⟨⟨Z1016,Z4141,Z1016,Z1016⟩,(R u37 (R Z1888 u5 5) 37),Z2607,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1037 u92 92) u116 116),Z4148,(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,(R u101 Z1895 101),(R Z2620 u59 59)⟩,⟨⟨Z308,(R Z3923 u76 76),Z308,Z308⟩,(R u121 Z1268 121),(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨Z533,Z3996,Z533,Z533⟩,Z1533,(R u101 Z2310 101),Z3258⟩,⟨⟨Z779,Z4069,Z779,Z779⟩,Z1728,Z2420,Z3525⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z405,Z3940,Z405,Z405⟩,(R u28 Z1343 28),Z2156,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z621,Z4016,Z621,Z621⟩,Z1562,Z2343,(R u120 Z3301 120)⟩,⟨⟨Z811,Z4086,Z811,Z811⟩,Z1771,(R Z2457 u44 44),Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),(R u101 Z1995 101),(R u120 Z2795 120)⟩,⟨⟨Z466,Z3959,Z466,Z466⟩,(R u28 Z1406 28),Z2201,(R u57 Z3106 57)⟩,⟨⟨Z677,(R Z4034 u91 91),Z677,Z677⟩,(R Z1602 u91 91),Z2369,Z3323⟩,⟨⟨Z883,Z4107,Z883,Z883⟩,Z1813,Z2486,Z3672⟩⟩,⟨⟨⟨Z183,(R Z3902 u91 91),Z183,Z183⟩,Z1219,(R u120 Z2043 120),Z2852⟩,⟨⟨Z505,Z3978,Z505,Z505⟩,(R u85 Z1493 85),Z2255,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z724,(R Z4052 u91 91),Z724,Z724⟩,(R Z1657 u92 92),Z2390,Z3439⟩,⟨⟨Z936,Z4127,Z936,Z936⟩,Z1859,(R (R Z2588 u116 116) u122 122),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1050 21),Z4156,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1905,(R Z2642 u116 116)⟩,⟨⟨Z333,(R Z3927 u76 76),Z333,Z333⟩,Z1288,(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4000,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,Z1539,(R u101 Z2322 101),Z3262⟩,⟨⟨Z787,Z4073,Z787,Z787⟩,Z1749,Z2426,Z3560⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),(R u101 Z1941 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z414 1),(R Z3945 u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u28 Z1349 28),(R Z2166 u122 122),(R u121 Z3036 121)⟩,⟨⟨Z647,(R Z4020 u20 20),Z647,Z647⟩,Z1571,Z2347,(R u120 Z3305 120)⟩,⟨⟨Z819,Z4090,Z819,Z819⟩,Z1785,(R (R Z2461 u44 44) u64 64),Z3651⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,(R u85 Z1168 85),(R u101 Z2000 101),Z2823⟩,⟨⟨Z474,Z3964,Z474,Z474⟩,(R u28 (R Z1416 u20 20) 28),Z2214,(R u57 Z3118 57)⟩,⟨⟨Z697,Z4038,Z697,Z697⟩,Z1609,Z2373,Z3331⟩,⟨⟨(R Z904 u20 20),Z4113,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1818,(R u121 Z2516 121),Z3708⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3907,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u120 Z1223 120),Z2048,(R u120 Z2889 120)⟩,⟨⟨Z515,(R Z3982 u20 20),Z515,Z515⟩,Z1507,Z2263,Z3204⟩,⟨⟨Z751,(R Z4056 u91 91),Z751,Z751⟩,(R u37 (R u1 Z1672 1) 37),Z2395,Z3463⟩,⟨⟨(R Z957 u20 20),Z4132,(R Z957 u20 20),(R Z957 u20 20)⟩,(R Z1867 u116 116),(R (R Z2593 u116 116) u122 122),Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3810,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1062 85),Z4165,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1910 37),Z2646⟩,⟨⟨(R Z352 u69 69),(R Z3931 u76 76),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1305,Z2117,(R u121 Z2937 121)⟩,⟨⟨Z566,Z4004,Z566,Z566⟩,Z1543,Z2332,Z3293⟩,⟨⟨Z792,Z4078,Z792,Z792⟩,Z1754,Z2430,Z3578⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),(R u37 Z1961 37),Z2771⟩,⟨⟨(R u65 Z440 65),Z3949,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1358,Z2170,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z657,(R Z4025 u20 20),Z657,Z657⟩,Z1582,Z2358,Z3309⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4099,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1797,Z2474,Z3656⟩⟩,⟨⟨⟨Z150,Z3885,Z150,Z150⟩,Z1180,Z2018,(R u120 Z2837 120)⟩,⟨⟨Z479,Z3969,Z479,Z479⟩,(R u21 Z1458 21),Z2219,(R u121 Z3143 121)⟩,⟨⟨Z704,Z4042,Z704,Z704⟩,Z1642,Z2379,Z3347⟩,⟨⟨Z924,Z4117,Z924,Z924⟩,(R Z1840 u44 44),Z2548,Z3715⟩⟩,⟨⟨⟨Z284,Z3915,Z284,Z284⟩,(R u120 Z1227 120),(R u120 Z2053 120),(R u120 Z2901 120)⟩,⟨⟨Z520,(R Z3986 u91 91),Z520,Z520⟩,Z1518,(R Z2273 u76 76),(R Z3209 u122 122)⟩,⟨⟨Z765,(R Z4060 u91 91),Z765,Z765⟩,(R u101 (R u65 Z1698 65) 101),Z2406,Z3495⟩,⟨⟨Z972,Z4138,Z972,Z972⟩,(R u37 Z1873 37),Z2601,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),Z2661⟩,⟨⟨Z400,(R Z3935 u76 76),Z400,Z400⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2141 u44 44) u58 58),(R u121 Z2941 121)⟩,⟨⟨(R u28 Z579 28),Z4012,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1550,Z2339,Z3297⟩,⟨⟨Z797,Z4082,Z797,Z797⟩,Z1761,Z2434,Z3598⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1140 21),(R u37 Z1974 37),(R u120 Z2791 120)⟩,⟨⟨Z455,Z3953,Z455,Z455⟩,(R u28 Z1398 28),(R (R Z2194 u44 44) u59 59),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨(R Z669 u69 69),(R Z4029 u20 20),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1589,Z2365,Z3319⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4103,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1801,Z2482,Z3665⟩⟩,⟨⟨⟨Z174,Z3897,Z174,Z174⟩,(R u120 Z1215 120),Z2026,(R u120 Z2841 120)⟩,⟨⟨Z495,Z3973,Z495,Z495⟩,(R u85 Z1482 85),Z2250,Z3158⟩,⟨⟨Z718,Z4048,Z718,Z718⟩,(R Z1653 u92 92),Z2386,Z3424⟩,⟨⟨Z929,Z4123,Z929,Z929⟩,Z1846,(R Z2565 u58 58),Z3721⟩⟩,⟨⟨⟨Z289,(R Z3919 u76 76),Z289,Z289⟩,(R u57 Z1245 57),Z2064,(R u120 Z2909 120)⟩,⟨⟨Z528,Z3992,Z528,Z528⟩,Z1527,(R u37 Z2285 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z775,Z4065,Z775,Z775⟩,Z1723,Z2414,Z3517⟩,⟨⟨Z1018,Z4142,Z1018,Z1018⟩,(R u101 Z1889 101),Z2613,Z3774⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
