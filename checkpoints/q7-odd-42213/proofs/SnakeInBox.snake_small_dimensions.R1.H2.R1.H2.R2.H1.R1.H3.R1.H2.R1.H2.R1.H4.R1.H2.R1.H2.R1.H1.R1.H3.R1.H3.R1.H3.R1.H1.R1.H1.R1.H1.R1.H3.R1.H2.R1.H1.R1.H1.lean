import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2721270 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 57349) (lf 57349)) (node (lf 105014032031895) (lf 16107044931) (lf 105014032031895) (lf 105014032031895)) (lf 12953575583) (lf 53332690034719)) (node (node (lf 92919001325701) (lf 3342663) (lf 92919001325701) (lf 92919001325701)) (lf 125905424130181) (lf 113812943986823) (lf 1044962122311188646)) (node (node (lf 46732801122323) (lf 3383707) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 5436465167) (lf 8855504637150434525356)) (node (node (lf 88520954929289) (lf 16643981347) (lf 88520954929289) (lf 88520954929289)) (lf 66524279119897) (lf 120960574963860) (lf 2056379))) (node (node (node (lf 2483200005) (lf 3293467) (lf 2483200005) (lf 2483200005)) (node (lf 53328528793625) (lf 123159530176596) (lf 53328528793625) (lf 53328528793625)) (lf 106115691323553) (lf 14967070879)) (node (node (lf 95118293082253) (lf 3490133) (lf 95118293082253) (lf 95118293082253)) (lf 97318121824421) (lf 99135754491495030974873608) (lf 128108608659657)) (node (node (lf 117110136283283) (lf 86871619387416) (lf 117110136283283) (lf 117110136283283)) (lf 11216124826914795126800) (lf 62127843434569) (lf 131407143362735)) (node (node (lf 102814874558611) (lf 16912810108) (lf 102814874558611) (lf 102814874558611)) (lf 9224227824150620029082) (lf 14967087323) (lf 1139548160517701820))) (node (node (node (lf 2617319431) (lf 3260715) (lf 2617319431) (lf 2617319431)) (node (lf 106113677910173) (lf 126458870415456) (lf 106113677910173) (lf 106113677910173)) (lf 1728707) (lf 1153045214564942032)) (node (node (lf 96217938911367) (lf 3391845) (lf 96217938911367) (lf 96217938911367)) (lf 1925293) (lf 1695949) (lf 132506789159081)) (node (node (lf 30238247673875) (lf 138548666662936) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607889) (lf 132505178595473) (lf 132507057660081)) (node (node (lf 88521223397525) (lf 15301640246) (lf 88521223397525) (lf 88521223397525)) (lf 106115557187741) (lf 53332555767837) (lf 17249018097))) (node (node (node (lf 13745036271623) (lf 3244349) (lf 13745036271623) (lf 13745036271623)) (node (lf 123708011454609) (lf 16643981419) (lf 123708011454609) (lf 123708011454609)) (lf 125908377247941) (lf 13134568226422339960868)) (node (node (lf 1543675923) (lf 3539313) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 7315496973) (lf 68727060930605)) (node (node (lf 118208171532423) (lf 10603642910) (lf 118208171532423) (lf 118208171532423)) (lf 99517816152213) (lf 14430150867) (lf 991319)) (node (node (lf 1302559) (lf 15772155968) (lf 1302559) (lf 1302559)) (lf 9298023808194401697964) (lf 123709890928797) (lf 9482761497348356702400)))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 1597573) (lf 1597573)) (node (lf 8191075032088930599054) (lf 16912449603) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1581121) (lf 12913148743045081579550)) (node (node (lf 110511187435657) (lf 3490121) (lf 110511187435657) (lf 110511187435657)) (lf 810742502202318980) (lf 127008023109831) (lf 62129454243941)) (node (node (lf 29138736029701) (lf 11275468816) (lf 29138736029701) (lf 29138736029701)) (lf 16040452263) (lf 14027448519) (lf 62129856897103)) (node (node (lf 87971199107220) (lf 1376323) (lf 87971199107220) (lf 87971199107220)) (lf 4094124059) (lf 1761367) (lf 208915598770268))) (node (node (node (lf 10000343173) (lf 3359007) (lf 10000343173) (lf 10000343173)) (node (lf 18143888220177) (lf 131955623329876) (lf 18143888220177) (lf 18143888220177)) (lf 141300197728433) (lf 14966972575)) (node (node (lf 112710479093893) (lf 3277149) (lf 112710479093893) (lf 112710479093893)) (lf 97318121808009) (lf 114912455614601) (lf 132506789404841)) (node (node (lf 99516071190661) (lf 105563317338136) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783057) (lf 62127843418185) (lf 62129722695761)) (node (node (lf 120409073901723) (lf 117659824472116) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311931) (lf 16846151899) (lf 17248936159))) (node (node (node (lf 9597689991) (lf 3211569) (lf 9597689991) (lf 9597689991)) (node (lf 123705863954585) (lf 138553498501216) (lf 123705863954585) (lf 123705863954585)) (lf 55530505183301) (lf 1153045214564843680)) (node (node (lf 1187857) (lf 3539301) (lf 1187857) (lf 1187857)) (lf 3288703013) (lf 1794255) (lf 9150634525732254580904)) (node (node (lf 47830836387863) (lf 105563585773596) (lf 47830836387863) (lf 47830836387863)) (lf 12550824083) (lf 132506252353741) (lf 8892402629997261095088)) (node (node (lf 121508719730843) (lf 16107044918) (lf 121508719730843) (lf 121508719730843)) (lf 139100906021021) (lf 68725718556749) (lf 17248952513))) (node (node (node (lf 40133852274697) (lf 3375425) (lf 40133852274697) (lf 40133852274697)) (node (lf 303139) (lf 138554572243056) (lf 303139) (lf 303139)) (lf 8412670172896167502018) (lf 130307497435301)) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (lf 15906349229) (lf 15906513101) (lf 110016824868412175078228012)) (node (node (lf 963857191810515078) (lf 116558836432926) (lf 963857191810515078) (lf 963857191810515078)) (lf 846776247694688404) (lf 14430134419) (lf 712759)) (node (node (lf 86440483642843358226989070) (lf 13422362691) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 1564735) (lf 139103053717709) (lf 3227907)))) (node (node (node (node (lf 106662426886276) (lf 3375385) (lf 106662426886276) (lf 106662426886276)) (node (lf 8191210140077751713934) (lf 123158724870216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 96716463925156082222497824) (lf 123710025162959)) (node (node (lf 7379382255801213173892) (lf 3260747) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 56628540137479) (lf 8486430125394151096454) (lf 62129454243913)) (node (node (lf 46732801122309) (lf 109960827043856) (lf 46732801122309) (lf 46732801122309)) (lf 8781505959783715618958) (lf 14966972615) (lf 16175194343)) (node (node (lf 1269787) (lf 14362673238) (lf 1269787) (lf 1269787)) (lf 12685107379) (lf 122060220809414) (lf 1711436585126035516))) (node (node (node (lf 11074117765) (lf 3227941) (lf 11074117765) (lf 11074117765)) (node (lf 53328528777233) (lf 125358687682646) (lf 53328528777233) (lf 53328528777233)) (lf 1153027620231151776) (lf 12986944728738600452128)) (node (node (lf 918828892453707908) (lf 3318163) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560081976655523119240) (lf 936859236700815496) (lf 136905372803301)) (node (node (lf 117108525670533) (lf 117657945423896) (lf 117108525670533) (lf 117108525670533)) (lf 97318390276241) (lf 62127843385361) (lf 13577312605488510795824)) (node (node (lf 981886983818403986) (lf 136351522422836) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723839311925) (lf 9224371956933029675162) (lf 140754267521214))) (node (node (node (lf 10134610055) (lf 3506485) (lf 10134610055) (lf 10134610055)) (node (lf 106113677893785) (lf 136354743648356) (lf 106113677893785) (lf 106113677893785)) (lf 55531042021381) (lf 1876069)) (node (node (lf 114910844690577) (lf 3285391) (lf 114910844690577) (lf 114910844690577)) (lf 4094009381) (lf 1679437) (lf 1958123)) (node (node (lf 47832447049751) (lf 117658213859356) (lf 47832447049751) (lf 47832447049751)) (lf 33538930286613) (lf 123709085524113) (lf 2056419)) (node (node (lf 121508719763613) (lf 13087801408) (lf 121508719763613) (lf 121508719763613)) (lf 106115557073053) (lf 123709890978005) (lf 141304224751809))) (node (node (node (lf 92918464454791) (lf 3506497) (lf 92918464454791) (lf 92918464454791)) (lf 55528894275589) (lf 8412670172895966150788) (lf 1062975421309026468)) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (lf 3288719399) (lf 13758931085) (lf 139104396091597)) (node (node (lf 84626873552489231146975240) (lf 126454441230366) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35737953558581) (lf 51132995510293) (lf 17181909224)) (node (node (lf 86441664369572614550765582) (lf 14362001475) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738356211743) (lf 9298167940976811344076) (lf 3326211)))) (node (node (node (node (lf 2483101701) (lf 3490073) (lf 2483101701) (lf 2483101701)) (node (lf 35736342749213) (lf 131954818023496) (lf 35736342749213) (lf 35736342749213)) (lf 11806208975238511067168) (lf 123710025097375)) (node (node (lf 9887797121270329483268) (lf 3342673) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127004935774343) (lf 44535120437257) (lf 66527500738633)) (node (node (lf 99516071190675) (lf 131951059927056) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605713) (lf 16040714383) (lf 16175194287)) (node (node (lf 10404369013426501148690) (lf 1376363) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819325083) (lf 999917328870719638) (lf 141304224522429))) (node (node (node (lf 13221798021) (lf 3309863) (lf 13221798021) (lf 13221798021)) (node (lf 53330676293657) (lf 131955757547606) (lf 53330676293657) (lf 53330676293657)) (lf 565315) (lf 1585320401323032608)) (node (node (lf 87420906365063) (lf 3473761) (lf 87420906365063) (lf 87420906365063)) (lf 483373) (lf 1044949476249731208) (lf 136904835899561)) (node (node (lf 7822122132367603810436) (lf 10201423896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030833297) (lf 132505178595529) (lf 132507192107185)) (node (node (lf 51129505521685) (lf 13422362678) (lf 51129505521685) (lf 51129505521685)) (lf 68723570810925) (lf 53332555816989) (lf 17249050873))) (node (node (node (lf 13355901063) (lf 3506487) (lf 13355901063) (lf 13355901063)) (node (lf 123708011454621) (lf 136354877866086) (lf 123708011454621) (lf 123708011454621)) (lf 125907840344261) (lf 1603340847951945796)) (node (node (lf 7674638256168252850316) (lf 3441009) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686309) (lf 6241755205) (lf 68727060930661)) (node (node (lf 87421443301511) (lf 131951865233436) (lf 87421443301511) (lf 87421443301511)) (lf 1387139475112755220) (lf 8855378520966094717072) (lf 1859763)) (node (node (lf 8117414157133615939732) (lf 123158187999296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905971885) (lf 121510733455517) (lf 141303956250849))) (node (node (node (lf 110512261111943) (lf 3227973) (lf 110512261111943) (lf 110512261111943)) (lf 95119098552453) (lf 56630687899719) (lf 128108608413863)) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 8707854109071898083468) (lf 139104127590573)) (node (node (lf 10330428900450345598984) (lf 138549069316126) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524816023607) (lf 1531274456545656852) (lf 2072827)) (node (node (lf 122606352326811) (lf 15301640259) (lf 122606352326811) (lf 122606352326811)) (lf 106115691405471) (lf 9298154428528259072156) (lf 3514795))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3293453) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 122608365592731) (lf 16107724912) (lf 122608365592731) (lf 122608365592731)) (lf 12819325087) (lf 53332690001999)) (node (node (lf 110511187370117) (lf 3408201) (lf 110511187370117) (lf 110511187370117)) (lf 99517413499013) (lf 127008023060679) (lf 1071984270166769830)) (node (node (lf 15944596496389) (lf 83572547584016) (lf 15944596496389) (lf 15944596496389)) (lf 16040468655) (lf 6375989319) (lf 9298240007368015970476)) (node (node (lf 88520954912905) (lf 12080971828) (lf 88520954912905) (lf 88520954912905)) (lf 66524816023577) (lf 117112082825364) (lf 16846119099))) (node (node (node (lf 4630683653) (lf 3440925) (lf 4630683653) (lf 4630683653)) (node (lf 35736342749201) (lf 125358553464916) (lf 35736342749201) (lf 35736342749201)) (lf 141300197744817) (lf 14967038159)) (node (node (lf 112710479126669) (lf 3539285) (lf 112710479126669) (lf 112710479126669)) (lf 92919941079177) (lf 12101532526851584983048) (lf 128108608659625)) (node (node (lf 86321931657349) (lf 11275534360) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783081) (lf 62128917192783) (lf 16040714415)) (node (node (lf 120407060603027) (lf 12080037940) (lf 120407060603027) (lf 120407060603027)) (lf 1548349) (lf 16846135515) (lf 1153060608667254972))) (node (node (node (lf 4764803079) (lf 3309867) (lf 4764803079) (lf 4764803079)) (node (lf 123705863954589) (lf 15772418144) (lf 123705863954589) (lf 123705863954589)) (lf 1859779) (lf 1013431976714698912)) (node (node (lf 113810124955783) (lf 3424613) (lf 113810124955783) (lf 113810124955783)) (lf 1532079) (lf 1679555) (lf 136904835670185)) (node (node (lf 47830433718291) (lf 86871887822876) (lf 47830433718291) (lf 47830433718291)) (lf 8855301943827497320616) (lf 123709085556937) (lf 141303419314385)) (node (node (lf 103914654638235) (lf 15435874358) (lf 103914654638235) (lf 103914654638235)) (lf 139101174472891) (lf 68725987057741) (lf 17249018081))) (node (node (node (lf 40133852209159) (lf 3277117) (lf 40133852209159) (lf 40133852209159)) (node (lf 7084274890716363292816) (lf 16644923512) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 117111747289221) (lf 130307497681093)) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (lf 11611185293) (lf 100344827939109294114897932) (lf 68726792429645)) (node (node (lf 711652314142883974) (lf 105563719991326) (lf 711652314142883974) (lf 711652314142883974)) (lf 103366241173668) (lf 14698586323) (lf 991287)) (node (node (lf 52231030448159) (lf 131954281152576) (lf 52231030448159) (lf 52231030448159)) (lf 9298023808194401697948) (lf 139103322218701) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843104918) (lf 16913031292) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356260913) (lf 123710025195735)) (node (node (lf 110512261177481) (lf 3162443) (lf 110512261177481) (lf 110512261177481)) (lf 1026915284316102788) (lf 118211393151111) (lf 66527500755045)) (node (node (lf 46730922074117) (lf 9664118800) (lf 46730922074117) (lf 46730922074117)) (lf 12819226767) (lf 14966989007) (lf 62129856897071)) (node (node (lf 84122707067016) (lf 1597608) (lf 84122707067016) (lf 84122707067016)) (lf 4228341787) (lf 1540282755446259734) (lf 208915598770236))) (node (node (node (lf 11074084997) (lf 3490079) (lf 11074084997) (lf 11074084997)) (node (lf 35736342732825) (lf 136353669906516) (lf 35736342732825) (lf 35736342732825)) (lf 141300197728417) (lf 8265145767599913156766)) (node (node (lf 112711552966797) (lf 3293533) (lf 112711552966797) (lf 112711552966797)) (lf 128104447385737) (lf 128107132035269) (lf 136904835915977)) (node (node (lf 117108257235077) (lf 13087473688) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607919) (lf 62128917192781) (lf 13577312605488510992464)) (node (node (lf 837756402579759250) (lf 125356405981236) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860085) (lf 14967070875) (lf 17248936127))) (node (node (node (lf 10134560903) (lf 3391797) (lf 10134560903) (lf 10134560903)) (node (lf 106113677910161) (lf 126459138850916) (lf 106113677910161) (lf 106113677910161)) (lf 55531042054213) (lf 1153045214430625952)) (node (node (lf 26939175837705) (lf 3309933) (lf 26939175837705) (lf 26939175837705)) (lf 4094042157) (lf 1794243) (lf 893035)) (node (node (lf 30238247673863) (lf 13087506460) (lf 30238247673863) (lf 30238247673863)) (lf 102266662445202) (lf 123709085556881) (lf 9445818464107209818288)) (node (node (lf 103914654638229) (lf 16643981366) (lf 103914654638229) (lf 103914654638229)) (lf 106115557138605) (lf 68725718556701) (lf 17248821441))) (node (node (node (lf 9739988966106397196292) (lf 3408193) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 319523) (lf 138555109113976) (lf 319523) (lf 319523)) (lf 7822338331541218279556) (lf 1062977070778040516)) (node (node (lf 12013707411) (lf 3473785) (lf 12013707411) (lf 12013707411)) (lf 15906218125) (lf 14027432077) (lf 139104396091621)) (node (node (lf 1253401) (lf 117658348077086) (lf 1253401) (lf 1253401)) (lf 103366241058964) (lf 14698569875) (lf 2039929)) (node (node (lf 86441664234464075638292494) (lf 13423370312) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 35738356244535) (lf 121510330736797) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 3408153) (lf 1089541) (lf 1089541)) (node (lf 1318945) (lf 125357748158536) (lf 1318945) (lf 1318945)) (lf 11806208975238779568176) (lf 15101321431)) (node (node (lf 15944059559941) (lf 3293515) (lf 15944059559941) (lf 15944059559941)) (lf 10847144907794593103878) (lf 8486466154191170060422) (lf 66527500755017)) (node (node (lf 83418980732527781374738436) (lf 116557896908816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1450033) (lf 16040714439) (lf 132507192058063)) (node (node (lf 32437673631771) (lf 15033761888) (lf 32437673631771) (lf 32437673631771)) (lf 12685107355) (lf 122060220809366) (lf 139105067180221))) (node (node (node (lf 13221601413) (lf 3309861) (lf 13221601413) (lf 13221601413)) (node (lf 53330676293661) (lf 126458199326806) (lf 53330676293661) (lf 53330676293661)) (lf 9445602264933595480224) (lf 1585320401457348640)) (node (node (lf 1171471) (lf 3375457) (lf 1171471) (lf 1171471)) (lf 1044928033423917192) (lf 8560226109437932765320) (lf 132506789388489)) (node (node (lf 117110136348821) (lf 123155503644696) (lf 117110136348821) (lf 117110136348821)) (lf 132503030833321) (lf 62128917192721) (lf 13577312605488242360368)) (node (node (lf 981886983952621714) (lf 12885426230) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738221912093) (lf 1810525) (lf 140754267390142))) (node (node (node (lf 11208351879) (lf 3522869) (lf 11208351879) (lf 11208351879)) (node (lf 123705863938201) (lf 138553766936676) (lf 123705863938201) (lf 123705863938201)) (lf 97926681079912863791333380) (lf 59930430971973)) (node (node (lf 6493974569610265067656) (lf 3309935) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315234853) (lf 6241787981) (lf 1925347)) (node (node (lf 84023517546408279781031942) (lf 123155772080156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 33538661720085) (lf 132505178546321) (lf 2056403)) (node (node (lf 121506572181645) (lf 109964048269376) (lf 121506572181645) (lf 121506572181645)) (lf 139101174472877) (lf 139103322218715) (lf 141304224686305))) (node (node (node (lf 110510650499207) (lf 3522881) (lf 110510650499207) (lf 110510650499207)) (lf 10773132750418740527108) (lf 1630279) (lf 1062977070777794724)) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (lf 4228259887) (lf 15906611405) (lf 139104396091565)) (node (node (lf 10330320810210796666888) (lf 10604077086) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 31339772813337) (lf 186923151433796) (lf 2097401)) (node (node (lf 88521357615255) (lf 14362894422) (lf 88521357615255) (lf 88521357615255)) (lf 35738356146207) (lf 8265136760400524181660) (lf 3350935)))) (node (node (node (node (lf 4630585349) (lf 3522841) (lf 4630585349) (lf 4630585349)) (node (lf 53328528793629) (lf 136352864600136) (lf 53328528793629) (lf 53328528793629)) (lf 11806208974138999439392) (lf 15101321375)) (node (node (lf 9887797121271134789636) (lf 3391829) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 127005338427527) (lf 57729259970569) (lf 66528037642313)) (node (node (lf 117108257235091) (lf 136349106503696) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446957) (lf 8781650092566125265038) (lf 132507191861423)) (node (node (lf 87421711769747) (lf 1925288) (lf 87421711769747) (lf 87421711769747)) (lf 16845889723) (lf 1794139) (lf 1153060609606910172))) (node (node (node (lf 7231862348606289805445) (lf 3162411) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53330676293649) (lf 136353804124246) (lf 53330676293649) (lf 53330676293649)) (lf 581699) (lf 123710025212065)) (node (node (lf 113809185431687) (lf 3490145) (lf 113809185431687) (lf 113809185431687)) (lf 10994736881380318609442) (lf 647245) (lf 128108474212521)) (node (node (lf 7822230218758660702340) (lf 15771828248) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106114751733905) (lf 114912858284177) (lf 132507192074417)) (node (node (lf 51131384569877) (lf 14227767350) (lf 51131384569877) (lf 51131384569877)) (lf 68723570810909) (lf 68725718605909) (lf 17249050865))) (node (node (node (lf 13356032135) (lf 3522871) (lf 13356032135) (lf 13356032135)) (node (lf 106113677861009) (lf 138553901154406) (lf 106113677861009) (lf 106113677861009)) (lf 125908377215173) (lf 1603340847951945764)) (node (node (lf 7674638256168252850312) (lf 3457393) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685025453) (lf 7315497029) (lf 62129722662989)) (node (node (lf 118208171548823) (lf 136349911810076) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674136010772) (lf 8855446076609906966672) (lf 1728691)) (node (node (lf 8117414157133615939724) (lf 125357211287616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905971869) (lf 139103053766813) (lf 141303956250817))) (node (node (node (lf 84122371432581) (lf 3293509) (lf 84122371432581) (lf 84122371432581)) (lf 125905692598437) (lf 98531217821735768159698950) (lf 131407143297191)) (node (node (lf 15944596496403) (lf 3473789) (lf 15944596496403) (lf 15944596496403)) (lf 3154436111) (lf 1695823) (lf 130307497500845)) (node (node (lf 10330428900450345582600) (lf 1376291) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279136281) (lf 1531274456545656852) (lf 16980599003)) (node (node (lf 88521357582479) (lf 15302418532) (lf 88521357582479) (lf 88521357582479)) (lf 12953575611) (lf 9298167940976408625308) (lf 3547567))))) (node (node (node (node (node (lf 1106053) (lf 3326221) (lf 1106053) (lf 1106053)) (node (lf 105014031999119) (lf 16643981379) (lf 105014031999119) (lf 105014031999119)) (lf 12819226783) (lf 53332690001951)) (node (node (lf 110512261111941) (lf 3424585) (lf 110512261111941) (lf 110512261111941)) (lf 125906229502117) (lf 118210990497927) (lf 1071983720075411622)) (node (node (lf 29139004497941) (lf 85771570872336) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 7449731143) (lf 9298226494919463764140)) (node (node (lf 720660063086346376) (lf 1376310) (lf 720660063086346376) (lf 720660063086346376)) (lf 11511308765289750364184) (lf 990909030104334484) (lf 2072701))) (node (node (node (lf 4630814725) (lf 3490077) (lf 4630814725) (lf 4630814725)) (node (lf 53328528793617) (lf 126458065109076) (lf 53328528793617) (lf 53328528793617)) (lf 141300197744801) (lf 122609976598687)) (node (node (lf 112711552868493) (lf 3359063) (lf 112711552868493) (lf 112711552868493)) (lf 128104447402149) (lf 12101532530700077023240) (lf 136905372803303)) (node (node (lf 99516339658901) (lf 98966247473176) (lf 99516339658901) (lf 99516339658901)) (lf 97318524493969) (lf 53331750412305) (lf 8855513644349823500462)) (node (node (lf 120409073885339) (lf 105565196386356) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026805) (lf 14832853147) (lf 17249034479))) (node (node (node (lf 2617368583) (lf 3326251) (lf 2617368583) (lf 2617368583)) (node (lf 88521357598865) (lf 131956428636256) (lf 88521357598865) (lf 88521357598865)) (lf 1613893) (lf 1153045214564941984)) (node (node (lf 927837190414786694) (lf 3457381) (lf 927837190414786694) (lf 927837190414786694)) (lf 128655344124076) (lf 1794253) (lf 9150666052579048063176)) (node (node (lf 17044108140551) (lf 11275567132) (lf 17044108140551) (lf 17044108140551)) (lf 12550840499) (lf 132505178579145) (lf 9445818464107210014928)) (node (node (lf 86322065875085) (lf 876598) (lf 86322065875085) (lf 86322065875085)) (lf 103916399665309) (lf 53332555702301) (lf 17249018049))) (node (node (node (lf 13745036271621) (lf 3277119) (lf 13745036271621) (lf 13745036271621)) (node (lf 8264866511433774596240) (lf 16912449643) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 125907840311429) (lf 130307766132933)) (node (node (lf 1812127763) (lf 3408249) (lf 1812127763) (lf 1812127763)) (lf 15906218149) (lf 14027432133) (lf 68726792429613)) (node (node (lf 963857191877664914) (lf 13087522846) (lf 963857191877664914) (lf 963857191877664914)) (lf 103366241173652) (lf 14295916691) (lf 843863)) (node (node (lf 34636696870935) (lf 136352327729216) (lf 34636696870935) (lf 34636696870935)) (lf 9298023808194401632412) (lf 123709890863261) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 1597575) (lf 1597575)) (node (lf 8191210140627843104910) (lf 116561655005256) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738222010417) (lf 15101321435)) (node (node (lf 110512261243017) (lf 3195211) (lf 110512261243017) (lf 110512261243017)) (lf 1368103) (lf 127007486173319) (lf 57731273498697)) (node (node (lf 46732801155093) (lf 105562780467216) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 16040730831) (lf 62129856700463)) (node (node (lf 87971199107208) (lf 13423149128) (lf 87971199107208) (lf 87971199107208)) (lf 1414164371881811994) (lf 118211661586583) (lf 208915598639164))) (node (node (node (lf 13221568645) (lf 3522847) (lf 13221568645) (lf 13221568645)) (node (lf 53328528777241) (lf 138552693194836) (lf 53328528777241) (lf 53328528777241)) (lf 869299194305052832) (lf 1843297)) (node (node (lf 774704907479523460) (lf 3211615) (lf 774704907479523460) (lf 774704907479523460)) (lf 792726454291169416) (lf 128106595131529) (lf 136904835915945)) (node (node (lf 117110136316053) (lf 109961363914776) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849681) (lf 62128917192777) (lf 13577312605488510992432)) (node (node (lf 981871590655615122) (lf 126455917625396) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738221977645) (lf 14698569883) (lf 16040845503))) (node (node (node (lf 11208302727) (lf 3424565) (lf 11208302727) (lf 11208302727)) (node (lf 123708011454623) (lf 15301697636) (lf 123708011454623) (lf 123708011454623)) (lf 46734143692805) (lf 15504023779)) (node (node (lf 82209907356971112272592904) (lf 3342701) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3288702989) (lf 1925339) (lf 909419)) (node (node (lf 47830433718279) (lf 109961632350236) (lf 47830433718279) (lf 47830433718279)) (lf 1482805) (lf 132505178579089) (lf 9445818464106941382832)) (node (node (lf 121506840682645) (lf 16912449590) (lf 121506840682645) (lf 121506840682645)) (lf 106115557138589) (lf 105181121531399715726917660) (lf 141304224751857))) (node (node (node (lf 9740205138888510980100) (lf 3440961) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1351717) (lf 8412634141899923931268) (lf 1062977070778040484)) (node (node (lf 14161191059) (lf 3506553) (lf 14161191059) (lf 14161191059)) (lf 8707709976289488437388) (lf 14832738501) (lf 132507057823949)) (node (node (lf 31338296188949) (lf 123155906297886) (lf 31338296188949) (lf 31338296188949)) (lf 4228309015) (lf 8043744303020015894674) (lf 206716307046456)) (node (node (lf 86441664369572614550798358) (lf 14227767363) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356244511) (lf 139103053717661) (lf 3260675)))) (node (node (node (node (lf 872488965) (lf 3424537) (lf 872488965) (lf 872488965)) (node (lf 18144022470681) (lf 126457259802696) (lf 18144022470681) (lf 18144022470681)) (lf 11806208975238779568160) (lf 123710025162911)) (node (node (lf 24740957921293) (lf 3342667) (lf 24740957921293) (lf 24740957921293)) (lf 96218610196615) (lf 8486466157489704943750) (lf 66528037642341)) (node (node (lf 83418980840616371454885892) (lf 117657408552976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737416622097) (lf 13893165199) (lf 132507192058031)) (node (node (lf 50029859676187) (lf 15302197348) (lf 50029859676187) (lf 50029859676187)) (lf 16845873339) (lf 118211594469526) (lf 141304224653533))) (node (node (node (lf 11074183301) (lf 3326245) (lf 11074183301) (lf 11074183301)) (node (lf 35736342700049) (lf 14362173526) (lf 35736342700049) (lf 35736342700049)) (lf 1153027620231053472) (lf 12986944728738600452128)) (node (node (lf 17043571204103) (lf 3408225) (lf 17043571204103) (lf 17043571204103)) (lf 1044931881915957384) (lf 1044945627757707400) (lf 132506789388457)) (node (node (lf 117110136283269) (lf 125354526933016) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766673) (lf 101553901283135817486237712) (lf 13577312604388730732592)) (node (node (lf 1286173) (lf 548918) (lf 1286173) (lf 1286173)) (lf 68723839311917) (lf 53332555817045) (lf 140753462083774))) (node (node (node (lf 13355835527) (lf 3359031) (lf 13355835527) (lf 13355835527)) (node (lf 106113677893777) (lf 15772467302) (lf 106113677893777) (lf 106113677893777)) (lf 97926681115943859833552900) (lf 59930430971941)) (node (node (lf 7674566190327676371080) (lf 3342703) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315365933) (lf 7315529805) (lf 2056427)) (node (node (lf 87421443301523) (lf 125354795368476) (lf 87421443301523) (lf 87421443301523)) (lf 1387141674337476644) (lf 132506252353681) (lf 2056371)) (node (node (lf 6936696433977169445004) (lf 116561118134336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472861) (lf 123709890977949) (lf 141304224686273))) (node (node (node (lf 92919001325703) (lf 3547567) (lf 92919001325703) (lf 92919001325703)) (lf 10773348923200854310916) (lf 56630151028807) (lf 1892455)) (node (node (lf 14161240211) (lf 3391869) (lf 14161240211) (lf 14161240211)) (lf 3288719375) (lf 14832738445) (lf 132507057627309)) (node (node (lf 10330428900450345598996) (lf 131951999451166) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279136309) (lf 186923151433748) (lf 2040040)) (node (node (lf 88521357615247) (lf 15033172035) (lf 88521357615247) (lf 88521357615247)) (lf 34638307647519) (lf 9298167940976811344028) (lf 3416479)))) (node (node (node (node (lf 2483134469) (lf 3244315) (lf 2483134469) (lf 2483134469)) (node (lf 18144022437905) (lf 138551887888456) (lf 18144022437905) (lf 18144022437905)) (lf 106115691421857) (lf 14967070935)) (node (node (lf 86321394720901) (lf 3424597) (lf 86321394720901) (lf 86321394720901)) (lf 95668787273862) (lf 12101532530700077023300) (lf 132506789404901)) (node (node (lf 99516339626131) (lf 138548129792016) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446929) (lf 1712209) (lf 16040911055)) (node (node (lf 102815008792731) (lf 16107503728) (lf 102815008792731) (lf 102815008792731)) (lf 12550824091) (lf 6376104027) (lf 1153060609606910140))) (node (node (node (lf 1105927) (lf 3195179) (lf 1105927) (lf 1105927)) (node (lf 88521357631641) (lf 138552827412566) (lf 88521357631641) (lf 88521357631641)) (lf 1614019) (lf 123709890896033)) (node (node (lf 96217938927759) (lf 3514795) (lf 96217938927759) (lf 96217938927759)) (lf 1433773) (lf 745551) (lf 136905372803273)) (node (node (lf 1237015) (lf 131951596797976) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 132506252353743) (lf 132507057856721)) (node (node (lf 85837127663781805736280084) (lf 14362001462) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 95509714816837451367415836) (lf 53332555767885) (lf 17249050849))) (node (node (node (lf 7305658333200028598407) (lf 3326265) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 123705863905425) (lf 16107044971) (lf 123705863905425) (lf 123705863905425)) (lf 117111478853765) (lf 13134568226422339960868)) (node (node (lf 7674638256168252833928) (lf 3482023) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686285) (lf 5167947789) (lf 62129722662957)) (node (node (lf 118207768879239) (lf 138548935098396) (lf 118207768879239) (lf 118207768879239)) (lf 11363464596172608667668) (lf 8855446076609906933904) (lf 137454121795762)) (node (node (lf 8117414155484147122316) (lf 126456722931776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905906333) (lf 123709890928845) (lf 141303956119745))) (node (node (node (lf 92918464454789) (lf 3211591) (lf 92918464454789) (lf 92918464454789)) (lf 99517145063557) (lf 118211393167559) (lf 1071984270166999238)) (node (node (lf 29138736029715) (lf 3506557) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 5436465223) (lf 139104127393965)) (node (node (lf 88520954929301) (lf 442403) (lf 88520954929301) (lf 88520954929301)) (lf 35737953542169) (lf 121510330671253) (lf 16980598971)) (node (node (lf 105014166282391) (lf 15435874371) (lf 105014166282391) (lf 105014166282391)) (lf 106115691307167) (lf 1826911) (lf 3178761))))) (node (node (node (node (node (lf 1204357) (lf 3326223) (lf 1204357) (lf 1204357)) (node (lf 7010483411371519295630) (lf 16644595832) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 864796144299262110) (lf 53332689936415)) (node (node (lf 92919001391241) (lf 3457353) (lf 92919001391241) (lf 92919001391241)) (lf 125906229436549) (lf 127007083520135) (lf 1908841)) (node (node (lf 46731190542357) (lf 86871082516496) (lf 46731190542357) (lf 46731190542357)) (lf 11745419407) (lf 7449862223) (lf 1957999)) (node (node (lf 720660063086346376) (lf 12886278208) (lf 720660063086346376) (lf 720660063086346376)) (lf 1531963) (lf 120960574849172) (lf 68726792364093))) (node (node (node (lf 9463472261) (lf 3522845) (lf 9463472261) (lf 9463472261)) (node (lf 53330676293663) (lf 14227955796) (lf 53330676293663) (lf 53330676293663)) (lf 106115557105825) (lf 14967038111)) (node (node (lf 95118293049477) (lf 3244381) (lf 95118293049477) (lf 95118293049477)) (lf 97318121824393) (lf 12101532530700077006856) (lf 132506789404873)) (node (node (lf 117108525703317) (lf 10200989720) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 53331750395977) (lf 1974385)) (node (node (lf 102815008776339) (lf 13087703092) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026781) (lf 14967070931) (lf 17249034463))) (node (node (node (lf 2617434119) (lf 3178801) (lf 2617434119) (lf 2617434119)) (node (lf 106113677910169) (lf 136354475212896) (lf 106113677910169) (lf 106113677910169)) (lf 46734412161093) (lf 9445746397716005126304)) (node (node (lf 927837191354310790) (lf 3506533) (lf 927837191354310790) (lf 927837191354310790)) (lf 1417261) (lf 1695939) (lf 9150666052579048063144)) (node (node (lf 30238650343447) (lf 10469425180) (lf 30238650343447) (lf 30238650343447)) (lf 12148170899) (lf 114912724066449) (lf 9445818464107210014896)) (node (node (lf 103914386186381) (lf 1925174) (lf 103914386186381) (lf 103914386186381)) (lf 139100906021045) (lf 68725987057693) (lf 17248952545))) (node (node (node (lf 40133852209157) (lf 3350935) (lf 40133852209157) (lf 40133852209157)) (node (lf 8265006124671624773776) (lf 136355548954736) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 125908377182341) (lf 128108474179749)) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (lf 12684992653) (lf 14832771277) (lf 110016382146554406048989228)) (node (node (lf 963857191877664902) (lf 109961766567966) (lf 963857191877664902) (lf 963857191877664902)) (lf 99517749035156) (lf 14698602707) (lf 843831)) (node (node (lf 52231030431767) (lf 138551351017536) (lf 52231030431767) (lf 52231030431767)) (lf 9298023808193998979228) (lf 139103322218653) (lf 3195139)))) (node (node (node (node (lf 1597587) (lf 3277079) (lf 1597587) (lf 1597587)) (node (lf 8191210140627843072142) (lf 117661166649416) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738222010401) (lf 123710025195679)) (node (node (lf 6198790635083801870468) (lf 3244363) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 56628540203047) (lf 127008023044231) (lf 66528037642343)) (node (node (lf 46732801187861) (lf 13087408144) (lf 46732801187861) (lf 46732801187861)) (lf 16040452239) (lf 14027448463) (lf 13503516619794991923246)) (node (node (lf 87971199090824) (lf 14228455508) (lf 87971199090824) (lf 87971199090824)) (lf 12819341499) (lf 122609976533143) (lf 1711436585126035516))) (node (node (node (lf 10000375941) (lf 3178789) (lf 10000375941) (lf 10000375941)) (node (lf 35736342732817) (lf 123159664394326) (lf 35736342732817) (lf 35736342732817)) (lf 1153027620231151792) (lf 1585320401457348688)) (node (node (lf 918828891648401540) (lf 3277151) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044931881915957412) (lf 1044949476249747652) (lf 128108608430249)) (node (node (lf 99516339626117) (lf 116558433779736) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766697) (lf 53331750363153) (lf 111225344864161882050265136)) (node (node (lf 981886983952629915) (lf 12080472116) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738221977629) (lf 16846119067) (lf 140754267521246))) (node (node (node (lf 13355786375) (lf 3473717) (lf 13355786375) (lf 13355786375)) (node (lf 88521223381137) (lf 131956697071716) (lf 88521223381137) (lf 88521223381137)) (lf 55531042086981) (lf 1053968771944571074)) (node (node (lf 82209907429036952849072136) (lf 3260783) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7315267629) (lf 1053962173398220994) (lf 1941739)) (node (node (lf 47832447000599) (lf 116558702215196) (lf 47832447000599) (lf 47832447000599)) (lf 33538930286629) (lf 132506252353737) (lf 9445818463007429755056)) (node (node (lf 103914654638221) (lf 12885450816) (lf 103914654638221) (lf 103914654638221)) (lf 139101174472885) (lf 105181121517887267174711324) (lf 141304224751841))) (node (node (node (lf 84122371432583) (lf 3473729) (lf 84122371432583) (lf 84122371432583)) (lf 55528894341157) (lf 8412670170696942895236) (lf 1044961022799544484)) (node (node (lf 10403111059) (lf 3539321) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 15906480325) (lf 132507057823917)) (node (node (lf 31337759285257) (lf 125354929586206) (lf 31337759285257) (lf 31337759285257)) (lf 11437260579666835849238) (lf 1744981) (lf 17181909224)) (node (node (lf 86441664369572614550798350) (lf 14228676692) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35738356211759) (lf 139103053652125) (lf 3293443)))) (node (node (node (node (lf 1409359877) (lf 3473689) (lf 1409359877) (lf 1409359877)) (node (lf 18144022470673) (lf 13422649416) (lf 18144022470673) (lf 18144022470673)) (lf 11806208975238779502624) (lf 15101321423)) (node (node (lf 42333143965709) (lf 3490125) (lf 42333143965709) (lf 42333143965709)) (lf 127005338443943) (lf 1646665) (lf 62129454227529)) (node (node (lf 86321931657363) (lf 123154966773776) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446959) (lf 16040845519) (lf 16175194319)) (node (node (lf 10404369013426366930962) (lf 15436415078) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12819325107) (lf 122060220711062) (lf 141304224653501))) (node (node (node (lf 13221666949) (lf 3211559) (lf 13221666949) (lf 13221666949)) (node (lf 53328528744465) (lf 15772336214) (lf 53328528744465) (lf 53328528744465)) (lf 1153027620096835744) (lf 1585320401457250336)) (node (node (lf 9961593105863934074886) (lf 3440993) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1044931881915941000) (lf 1044949476249747592) (lf 136904835899593)) (node (node (lf 6641530511650192507012) (lf 126454038577176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132504104607917) (lf 123709085573321) (lf 132507192107217)) (node (node (lf 51131384569883) (lf 1597494) (lf 51131384569883) (lf 51131384569883)) (lf 68723839311901) (lf 68725987057755) (lf 137454927200446))) (node (node (node (lf 11208417415) (lf 3408183) (lf 11208417415) (lf 11208417415)) (node (lf 123705863938193) (lf 131956831289446) (lf 123705863938193) (lf 123705863938193)) (lf 117111747322053) (lf 59930162274341)) (node (node (lf 7674638247921714299016) (lf 3408241) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315234829) (lf 5436448781) (lf 1941613)) (node (node (lf 118207768879251) (lf 126454307012636) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674337476628) (lf 8855446076609906966728) (lf 1859795)) (node (node (lf 8117288054694580748428) (lf 117660629778496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103915996946589) (lf 139103053766869) (lf 141304224555201))) (node (node (node (lf 110511187370119) (lf 3178821) (lf 110511187370119) (lf 110511187370119)) (lf 99517413531813) (lf 43435608825863) (lf 131407277777095)) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449485359) (lf 15906480269) (lf 139104127590605)) (node (node (lf 10330428896601853558792) (lf 136350046027806) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 35737953558553) (lf 186922681532436) (lf 17181909224)) (node (node (lf 105014166282395) (lf 15033983072) (lf 105014166282395) (lf 105014166282395)) (lf 11732412989545260630046) (lf 9298167940976811278492) (lf 3449251)))) (node (node (node (node (lf 4630618117) (lf 3277083) (lf 4630618117) (lf 4630618117)) (node (lf 35736342749209) (lf 117661971955796) (lf 35736342749209) (lf 35736342749209)) (lf 141300197744829) (lf 122610245099679)) (node (node (lf 95117487743109) (lf 3473749) (lf 95117487743109) (lf 95117487743109)) (lf 126455515504774) (lf 12101424440460528091144) (lf 136904835916005)) (node (node (lf 117108525670547) (lf 85772107743256) (lf 117108525670547) (lf 117108525670547)) (lf 11215908654132681342992) (lf 53331750412361) (lf 16040911023)) (node (node (lf 120407194837147) (lf 16644374648) (lf 120407194837147) (lf 120407194837147)) (lf 16845856923) (lf 6376087579) (lf 1153060609606779068))) (node (node (node (lf 1543577607) (lf 3244331) (lf 1543577607) (lf 1543577607)) (node (lf 88521357631633) (lf 125359358771296) (lf 88521357631633) (lf 88521357631633)) (lf 1630403) (lf 141302345474209)) (node (node (lf 113810124972175) (lf 3539297) (lf 113810124972175) (lf 113810124972175)) (lf 1532077) (lf 12175328519692063703106) (lf 136905372803241)) (node (node (lf 17044108140563) (lf 136349643374616) (lf 17044108140563) (lf 17044108140563)) (lf 132503030800529) (lf 123709085573265) (lf 141303419347153)) (node (node (lf 85837127663781805736230924) (lf 15033172022) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115557187765) (lf 68725987057749) (lf 17249050817))) (node (node (node (lf 1122313) (lf 3522875) (lf 1122313) (lf 1122313)) (node (lf 123708011454617) (lf 16108052592) (lf 123708011454617) (lf 123708011454617)) (lf 125907571875973) (lf 1603338648727093284)) (node (node (lf 1204243) (lf 3506545) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 7315628109) (lf 68727060930637)) (node (node (lf 118208171532435) (lf 11275583518) (lf 118208171532435) (lf 118208171532435)) (lf 103915996995749) (lf 8855446076609772716176) (lf 991335)) (node (node (lf 8117414157133615890572) (lf 12885778496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7084401006900703232156) (lf 139103322218709) (lf 141303419248833))) (node (node (node (lf 110510650499205) (lf 3227975) (lf 110510650499205) (lf 110510650499205)) (lf 125906229469349) (lf 127007486189767) (lf 1071984270166999206)) (node (node (lf 46730922074131) (lf 3539325) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 6376005711) (lf 9298240007368016167084)) (node (node (lf 84122774184073) (lf 15435874339) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023605) (lf 120960574963908) (lf 2056411)) (node (node (lf 87421577519247) (lf 15436636262) (lf 87421577519247) (lf 87421577519247)) (lf 12953575599) (lf 53332690034775) (lf 3211529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x29b610c83f10829 0x2722537c3791309 0x256a538c9c30d1e 0xe8c1d787a10bda) (w 0x205447488b694e7 0xa0c1eb836a94eb 0x23e43c44a77825e 0x19844618a798fee)) (q (w 0x29ee36c844b0d2e 0x29f61fd83ff0589 0x235c53fc8f71181 0x2be27880ae9503) (w 0xd92541c10d06ad 0x188c2c84a85879a 0x21564808854950f 0x23dc47a4a899022))) (q (q (w 0x1e24546c8b51517 0x9d2548c633151f 0xc3f187e5105e 0x2a563a987ae9527) (w 0x1604375803708d9 0x158c3bd879b0afe 0x70407481aa952f 0x77c1c981b29533)) (q (w 0x1de43cd4a9b83ae 0x2a7e0ad8592953b 0x2a860aa81590021 0x2a8e308847d0b2d) (w 0x2a9609a845d0b05 0x1cac3c48a8b11ad 0x2aa60828356954f 0xb12555c7b91539)))) (q (q (q (w 0x6321fcc3f907fa 0x1efc3cf4aad848e 0x4b42c04aaf8ef2 0x25dc12689e49563) (w 0x23a44114ab3948e 0x23dc4354823909a 0x1f143dc89e6956b 0x2236479888c956f)) (q (w 0x2aba55cc7790f3d 0x24044594abb879e 0x2af63e586449167 0x213255fc7b90edd) (w 0x22d431a4ac191d2 0x1fe445d86369587 0x172563c871158b 0x10043d94ac9890a))) (q (q (w 0x1efc4f24acb8c4e 0x1ec2566cab714d6 0x1f043b94acf8e22 0x2b4e361877695a3) (w 0x22d456ac8f71135 0x2b6635d866a95af 0x18e2452c8b31149 0x2b6e3fa88b3916a)) (q (w 0x226a56ec37506b1 0x208c1ad4adb95b6 0x120c340435b837e 0x22ee45e88ba95bf) (w 0x2b1c20b4ae190e2 0x2b9655a884a95c7 0x212c1ac44118822 0x120c2ca4ae78fea))))) (q (q (q (q (w 0x2bae474889c95d3 0x1e72576c4570afd 0x12142cb4aef8ef2 0x2ae2579c62715e3) (w 0x1af43bb4af58f7a 0x2be613b82c495ef 0xb1257dc23d0309 0x115c2c34afd865e)) (q (w 0x2c0619e843695ff 0x1062581c23d0411 0x4b44c14b0587d2 0x4b44dd4b07931e) (w 0x1b0c3ba4b099346 0x2c3637587a29617 0x224a3fcc7f91049 0xaec25f88431162))) (q (q (w 0x2c3e1a38364904b 0xcf42174b118242 0x2c5624280109627 0x10d258bc3cf0f3d) (w 0x211258cc2470802 0x1602422c2bb0fe6 0x29f42174b1b8ac2 0x2c7e1e78277163b)) (q (w 0xb12590c3db0f3d 0x189c54f4b238efa 0x2c962f68580953f 0x2c9e25a84e5096d) (w 0x42594c8f71095 0x1bc43d14a07940e 0x22f44284b2b8bde 0xd64597c8a1165b)))) (q (q (q (w 0x2cce1b88b318aee 0x2cd646288dd113d 0x17ac59bc11f0b0d 0x226c2bb4b3988ae) (w 0x2b9420d4b3b8fea 0x2cfe56d857a967b 0x2502450c8bd1141 0x10fc58a4b418b7e)) (q (w 0x2d0e19e82b6962b 0x21b4473c8e911cd 0x2d1e30a8596968b 0x19025a4c77b0b61) (w 0x210c15d4b4b8bc6 0x2d362ef8af49087 0x133a5a7c7df0e99 0x192c28885a109da))) (q (q (w 0x68c2d84b518c92 0x9dc15b41a38ad6 0xc8c15a4b53865e 0xd140b482c500ae) (w 0x63a5aacb5301e2 0x425abc251024a 0x5740ab896592ca 0x2a844b54b5982b6)) (q (w 0x6fa5accb5913e6 0x2a844b44b5b8b8e 0xcf415a4aa193de 0xf5421b4b5d8d82) (w 0x2b0447c4b5f84a2 0x1e345b0c3571583 0x4142e383bb16c7 0x2d9e47488f896cb)))))) (q (q (q (q (q (w 0xd745b4cac10f19 0x2db62f58afe96d7 0x18d25b7cae506ad 0x2240c64b718462) (w 0x2dd63e289d496e7 0x105455acab511e9 0x2de6091818e96ef 0x19ba5bdcb6f0835)) (q (w 0x1e0c3ae4b7d88b6 0x2e06108892096ff 0x248233cc6790ee9 0x23a44424b83844e) (w 0x12945c3c8b7170b 0x1de43d74b898c6e 0x19bc17287029717 0xb9415b4b8d8cd6))) (q (q (w 0xb125c7c70305be 0x1e325c8c3c707b2 0x1e325c9c7f511ea 0x2e5e31c8b95951a) (w 0x2e3257ccaf906cd 0x23d43c54b9988ce 0x238c44748f58fea 0x1fd446086589737)) (q (w 0x2e7624e88831183 0x23dc4414b9f8db2 0x2b5c2b94ba19136 0xada5d2c6391747) (w 0x176c2d84ba780fa 0x1bdc3354ba9833e 0x2eb637b866c9757 0x2ebe1a4877d0eb9)))) (q (q (q (w 0xf261e483dd0589 0x3da3f8c7f30fe1 0x23c444547f3868e 0x15ca400c4bf1002) (w 0x2c3a5d8c7f51136 0x1dec3ae4b0f823a 0x170408785749767 0x2ede5468638976b)) (q (w 0x23e43fb889d0ae5 0x2b8420a47f78f1a 0x27225ddc6331773 0x1e325dec9c10db2) (w 0x2b9420a4b7796ee 0x18e25dfc35715cb 0x1bd42674bc18a5a 0x10fc3a687470a12))) (q (q (w 0x2f165ca86329787 0x2f1e3a682df0e89 0x1e2a5e4c7810589 0xec420d8bcb956a) (w 0x222645e8888979b 0xfe240dc7fb1035 0x90421b843507a2 0x2f462998636979f)) (q (w 0x18e25e9c44b0ae5 0x2bac47c4bd58a3a 0x11145ebc7890af6 0x2f66336866f0dae) (w 0x2f6e1d88b691505 0x2f7647e88a10ae9 0x16fc1d88bdf8f1a 0x1fa40014be1821a))))) (q (q (q (q (w 0x13a438247e98fd6 0x1e223f5c7470e9a 0x6741054be38dae 0x284c36c8a1897cb) (w 0x2fa62b38b7e97cf 0x5d25f5c3b116c5 0x112c4dc4bed827a 0xc4c20c4bef9382)) (q (w 0x2fce07c857a97e3 0x268a42dc7fb10b5 0xa5c1624bf586ee 0x2fe60ce81da97ef) (w 0x2fee086837306b1 0x18e23fdc7fb10a5 0x11143374bfd970e 0x1fd444d857497ff))) (q (q (w 0x300631c88b51137 0xaea601c52d0939 0x14b4600483f907e 0x227653c889c9803) (w 0x16fc53ccbdd0f11 0x223e44784be97bb 0xb12602c3bf0589 0x1e42603c3d7078a)) (q (w 0xe5457c4c09956a 0x236a57cc6d50eaa 0x302e45c88db91ba 0x1272606c6390e6a) (w 0x304631c8c0f970e 0x304e296844b0d2e 0x305622586970939 0x1dfc310819f0b61)))) (q (q (q (w 0x306602f817a982f 0x19b260dc44b0aed 0x170459f4c1d8df6 0x30862968b3e983f) (w 0x23de42588f71025 0xd92611c1071299 0xdf45fa42e185c2 0x26cc1b989a497eb)) (q (w 0x4341ac49a597ea 0x30963e6877097eb 0x205c443c8dd110d 0x3ce079834a984f) (w 0x30a629685331221 0x1062615c09d03bd 0x1a44844c2d90da 0x30c653a8638985f))) (q (q (w 0x1be43364c3382f6 0x30de2228576986b 0x30e611c822d1291 0x15dc61dcad51025) (w 0x30fe2de8572987b 0x1f8e3f287e30005 0x27323f2c19b0415 0x310e51e8c418ed2)) (q (w 0x2f22622c22d0c65 0x30ec0ba46d58daa 0x311e09e8bc98aea 0x261a624cc3b0ae9) (w 0x2052625c98506ee 0x3136436881591d2 0x314620c8c4f82ea 0x1ec2629c7691309))))))) (q (q (q (q (q (q (w 0xfa45724c558ef2 0x17044a34c579506 0x316e0a4896098b3 0x164a62ec06702f5) (w 0x212c1ab4c5f8ac2 0x314c4c847f58fea 0x31863b489909097 0x5e2631c4670cdd)) (q (w 0x2e5a632c41b189a 0x4240bd4c678a5a 0x31ae1d8878a98d3 0x362636c19b03b1) (w 0x2cb41ab4c6f8142 0x18da596c1751032 0x5e22c5c58b114a 0x119c2c348a5984e))) (q (q (w 0x31ce136835498e3 0x1e4263ac4030f6d 0xd5a63bc6d9076e 0x28c2ab4c7990a2) (w 0x31ee12780d301b6 0x162a63ecae10c71 0x1ec06a4c7f8a5a 0x34c27585569903)) (q (w 0x2b6c5da4c8381b6 0xeec0878b62990b 0x32260748208990f 0x15d2645c769143d) (w 0x164c4c84c8d81f2 0x2b965728354991f 0x1d72648c6d90f11 0x1e2a1cfc39f073a)))) (q (q (q (w 0x22b2649c6e10772 0x223630484bf111a 0x3202456c30701a5 0xe4c1f04c81813a) (w 0x31d63c08c74992b 0x63a062c3070189 0xeec4a44c97811a 0x30161e58c049933)) (q (w 0xf8e1f182bf07cd 0xf9e5178769137d 0x1e2a64dc6150c85 0x327642688e911f2) (w 0x327264fc4ef0cd9 0x14243214c9d8762 0x328e2b085829943 0x32961db822b0835))) (q (q (w 0x15ca643c5cb190d 0x1b64225889d913a 0x1b642258bd6994f 0x1e2a5ebc1070b96) (w 0x230c32c4ca98db2 0x32b647c8cab91d2 0x2d9c3c84caf8f16 0x214c1ac484d909a)) (q (w 0x172c5ef485390ea 0x1d1a5efc3bb021e 0x31a658c74d09d2 0xca46024307860e) (w 0x251a659c4350862 0x172c2ba4cb5820e 0x29f265cc107196f 0x32ee2188437066a))))) (q (q (q (q (w 0x1e743aa82d906c5 0x14c42524cbd85be 0x330605e80da997f 0x64e0c981951049) (w 0x12c425a854f0d8d 0x330e61d81728d8f 0x77a662c7d90ee1 0x1c7c1624cc78142)) (q (w 0x2e865d084a69993 0x8540838cc30aed 0x33363ee87729997 0x1e2c461cb671185) (w 0x333e308859096cf 0x33462b3860b0b21 0xf061e083d10589 0x1dd2669c61b0f65))) (q (q (w 0xa2c1b14cd58d6e 0x5ca66bc2bf068a 0x33662528173984e 0x190266dc26d06d5) (w 0x1aac3ba4cdd8bf2 0x23a647488d899bf 0xd9a670c04d0319 0x338e094818f0056)) (q (w 0x192a672c32b0869 0x1962673c5e30a86 0x18543244ce9966a 0x14f4308864899d7) (w 0x182c2ea864499db 0x231646e88c499df 0x33c60c680290311 0x1dda679c69f0ee9)))) (q (q (q (w 0x33de3ec8cf58d4a 0x221267cc12506d5 0xbfc21a488591d2 0x23a61e58c0507f2) (w 0x10c421b833507f1 0xca405e831099f7 0xf2c60288e907f2 0xb7c21b48e999f6)) (q (w 0x33fe0ce83a099fb 0x3406014802b06d5 0x340e18280570539 0x256a682c6eb0f39) (w 0x341e07c8125196e 0x160a684c04f0d01 0x10a46604d0b825a 0x343e3a887b09a1b))) (q (q (w 0x1d641b14d118d0a 0x345629884a69a27 0x342a68bc75906cd 0xc0c3d84d198ac2) (w 0x3476274864a9a37 0x347e359854f0e99 0x64a3f8c7f10005 0x85c0de81bf012a)) (q (w 0x348e30985969a43 0xf92692c0b901b5 0x172c3c84d278586 0xb8617083669a53) (w 0x5a2695c6130b25 0x336a696c007000a 0x1c1c3db4cdb8746 0x21ce43a88729a5f)))))) (q (q (q (q (q (w 0x372698c5310e69 0x1b543d84d338aaa 0x160c22d828a9a6b 0x330c2bd4d3786ce) (w 0x32e66618cb89a73 0x5960b3800b02c9 0x59e12683f90869 0x330e00580050271)) (q (w 0x1b5269dc5df0b01 0xf0c1624d3d8606 0x111401d4d3f87a6 0x350e0878cb69a83) (w 0x160a6a2c64d0cf9 0x302420b4d47805a 0x21d441644178db2 0x27341db8946905b))) (q (q (w 0x1ecc38c86d49a93 0xedc4a64d4b8f6a 0x2e6c43c4d4d943a 0x10da43cc453097e) (w 0x1eca5cdc3cb066e 0x353e36a82c50806 0x354650e844b14a5 0xa2a0b4c34702d1)) (q (w 0x2ba6a9c03105c6 0x14c18340af8066 0x31602980c4860f 0x1c9224ac43f0929) (w 0x10fc24847258da2 0x193e221864e8923 0x15b2234c43d08d1 0x10f4238456d8882)))) (q (q (q (w 0x11ae21e846a88e3 0x11ba236c43d08d9 0x10fc249446f887a 0x1c0636787008927) (w 0x1bfa381c6cf0e05 0x1b3c38246ff8d9e 0x3ce1ce80f28e0b 0x1ba21cec1251509)) (q (w 0x1b2c37346e98d96 0x9ae13582928dcf 0x114a149c43908a9 0x10ec23d44538872) (w 0x9ce134827288ab 0x9d223dc6cd0e1d 0xdcc541427584d2 0x2a160b08af28e1f))) (q (q (w 0x32f2579c24f1901 0x10f45a84c8187b2 0xb061608bc296a3 0x33ea367c6cf171d) (w 0x132c54b4b8f8496 0x23a612588e8952f 0xa134c2691525 0x1f9c00147ef8fde)) (q (w 0xe3f680028fcf 0xaea3f6c83b0575 0x210415d483b907a 0xe3642f838c8577) (w 0x12fa41ec88b097d 0x224c25f48419122 0x12fe44a84be90bf 0x20a2271c89709c5))))) (q (q (q (q (w 0x237440448299202 0x206645e88189013 0x138a415c8bd1055 0x21d441344e3917a) (w 0xe3643a838c904f 0x20f23f6c8f10fd9 0x23cc3f3483d91e2 0x20ee479883a8fcf)) (q (w 0x21fa418c8e31061 0x2344467487591c6 0xe468800290ff 0x210215dc8d10575) (w 0x22c4401484191a2 0x208645888209007 0x22aa43dc8b110f5 0x22c43f7488b9162))) (q (q (w 0x217e458885e8fdf 0x20d2403c867100d 0x219c402483590ce 0x2176433885c900b) (w 0x42263c4c70021 0x10f400844418882 0x10fe21f8010887b 0x42221c4430021)) (q (w 0x132c00844c38986 0x219e4c580108997 0x42448c9fb0021 0x27bc008489393d6) (w 0x225e4e88010912b 0x42455ca0b0021 0x27cc00848b19406 0x233e4db8010917b)))) (q (q (q (w 0x42468c9ff0021 0x27dc00848dd9256 0x23c64d3801091c7 0x42479c90f0021) (w 0x3c26740119296 0x2600484ce801f 0x2a5a006c00d099d 0xec44ae44cf898a)) (q (w 0x116c25c4901875e 0xa2a487c54f0d66 0x24ae1b382e10056 0x24006800f140d) (w 0xebc5bd494b94c6 0x34b40c5498b821e 0x1bbc1f249a7805a 0xdac1b3866d068a))) (q (q (w 0x26de35a827f1a2e 0x274630686170019 0x27ae38082e90f3d 0x1e0417083e506c9) (w 0xd1c1b349ef8eaa 0x2d1420a49f384fe 0xc7436c8d3093ef 0x153c36084b693f7)) (q (w 0x1aa4388874693ff 0x1ecc18684069407 0xd9a505c7791716 0x1a544e44a9384fa) (w 0x1a6c5094a979382 0x1a644dc4b7b8d2a 0x1a645064bc39382 0x1a5452b4cbd9446)))))))) (q (q (q (q (q (q (q (w 0x27ac3cd46958d16 0x33ee29e864093d7 0x159421e4d318c2e 0x26e26aac5871562) (w 0x27aa6abc96707e2 0x1de46acc57f09de 0x28726adc5df153a 0x32a26aeca530d32)) (q (w 0x27ec46b8d5f9516 0x1bbc14b86d49ac3 0x1c4450187b10cfe 0x34f26b1c6b50c9a) (w 0x10c43d987b505b6 0x34f63138401086a 0xd526b2c3ff0869 0x8e45e04b3d967a))) (q (q (w 0xc0418580d29acf 0x35ae01a83629ad3 0x196a66bccd7068a 0x41c2bd4d6d94fe) (w 0x35c629684a69adf 0x5ec61dcc3b0af5 0x129a6b9c5c1020e 0xb943804bfd97fa)) (q (w 0xb7c5914d7589e6 0x1eca591c7a30f3e 0x335c1b24d778ef2 0xca41624cd7868a) (w 0x5043f44d79866a 0x148c29584be9af7 0x35fe3a985949afb 0x33fa6c0c6010c65)))) (q (q (q (w 0x13cc2f94d83868a 0x187c2b38ba89b0b 0x57c07b4ba98ef6 0x66c1a38d878ad2) (w 0x35e448d4d89823a 0x41c2ba4d8b94c6 0xc4074d8d8b82 0x232c374415382a6)) (q (w 0x16d42b946e990be 0x363e3138d76901f 0x36026c8c40112c1 0x4fc0ba4d938b6a) (w 0x13cc3804d9581fe 0x366630e894a9b2f 0x366e62a8d770a2e 0x218a6cec1471791))) (q (q (w 0x83a431c3bd0576 0x10046bb4d9f8172 0x20326d0c7bf0c4e 0x13c4058480d8006) (w 0x243411f89489b47 0x369e31385909b4b 0x16026d4c4810961 0x36b62f68dab8266)) (q (w 0x366c6d7c4f30f3d 0x2a1a6cdc77915de 0x175c4a54db188fa 0x1de4577879f09e6) (w 0x36d62f48aec9b67 0x164407481351629 0x175c30e85b10b02 0x15846d88db51296))))) (q (q (q (q (w 0x22142534db78ef2 0x36ee09a85809b73 0x36f6312861f1295 0x225a6dfc0fb0fdd) (w 0x3706004800d001e 0x3726e1c09d01b9 0x35da6e2c09d00fe 0x1cc6924dc78f7e)) (q (w 0x367e0b08d9e9a4b 0x2e46e4c0a101a5 0x373629586389b97 0x241a6bdc14b1af5) (w 0x2bc26e7c2550482 0x20b40f64dd182c2 0x282436c86589ba7 0x18e24fcc43913f2))) (q (q (w 0x1b646b64dd58b7e 0x376631285969baf 0x34966e28d25140d 0x376e0af8161140d) (w 0x5ea6eec7bf15dd 0x120c2c84ddf81f2 0x26ec0a389689bc3 0x37963dd8b8a9bc7)) (q (w 0x2e426f3c7bb1aed 0xdba6f4c6d10612 0x1e226f5c2f305e2 0xb2c3c84ded8d96) (w 0x2ec26f8c6e51bdf 0xea43c64df3889e 0x37de37187889beb 0x258a08ac80d0229)))) (q (q (q (w 0x42c0bd480d8c4e 0x37ee40d88ee9bf3 0x1d326fec62712f1 0xf3c5774dff8e22) (w 0x3fc07d85ce9c03 0x223c42087e91152 0xbcc17a81f09c07 0x381e6fd876c9c0b)) (q (w 0x1a9c704c4830cf9 0x189c4ba4e0b8e22 0x383e2b085849c1b 0x1e2a708c62712c1) (w 0x36aa372c6e50596 0xe421e4dab8ac2 0x38563c386609c27 0x385e1d483ed0829))) (q (q (w 0xbd617982f503d1 0x37ba70cc52f094d 0x1c443f04def859e 0x383a70dc7b30f6e) (w 0x15845744e1d888a 0x388609a88aa9c3f 0x1a0a711c88911d9 0x9040d94e258e22)) (q (w 0x158409985849c4f 0x38ae09e85969c53 0x106c5a2cb450ed9 0x27864f08dc09c5b) (w 0x22626e0c3f30831 0x135c04c8535100a 0x226636586588a6b 0x38be2c184ed0bed)))))) (q (q (q (q (q (w 0x38c61ec86f315dd 0x38ce06b84c1018d 0x38d605f854101b1 0x10fa71bc7bb1571) (w 0xcdc2194e39801e 0x1f2420082411a96 0x2400688bc9c77 0x129a45eca37001e)) (q (w 0x349251bc637170e 0x21941fb4b87847e 0x21963a887b687ef 0xd1c09082e11a6d) (w 0x115c2584d25954a 0x1874025894b0a8a 0x15846d885910b2a 0x15842cc4d37890a))) (q (q (w 0x206c6ef8e0e9c7b 0x18dc51b88bf088a 0x205443684149bbf 0x3136626817a9c7f) (w 0x39062f785db1295 0x352a721c77d0f41 0x129a722c7c914fa 0x34d2723c817110e)) (q (w 0x1f2419b832b14fa 0x392620087b49a6b 0x3782725ca950b21 0x7ec06b4de18ac2) (w 0x36744bb41fb81ba 0x14e42a2894a9c9b 0x160c276846c9c9f 0x1c0908e518b02)))) (q (q (q (w 0x39563be879c9ca7 0x2a2c2b986530f11 0x1640b14e5795aa 0x11b272cc5930b22) (w 0x160c2768e5b8012 0x1d4433f4e5d8b02 0x1a943e087110f5e 0x1ebc3a8867c9cbf)) (q (w 0x1a9472f87110cf2 0x10146a54e5f8f82 0x171c1db8b769cc3 0x39965e584149cc7) (w 0x5e4544ca8906dd 0x18262ce86089ccf 0x25a2733c1471ccd 0x189c4b34e698c4e))) (q (q (w 0x399e1f88e669cd7 0x2ec2736c7b915dd 0x39be3bc879f0b66 0x155a738c6d90e69) (w 0x41c6ce4e738a12 0x32cc1868c049ceb 0x23a61258b8f11d2 0x18ca5c7c5bf0c65)) (q (w 0xcac1624e778b8e 0x38c453e4337866e 0x39e63aa83669c63 0x1ed273dc1cd0271) (w 0xf2c6028a7d0e3e 0x39d62e08e749cfb 0x39fe09e84730b31 0x3a060bd8a750c6d))))) (q (q (q (q (w 0x3a0e2cc87570d01 0x1652742c5bf1399 0x16fc5d84e87891e 0x4cc09a80109d13) (w 0x3a361e6836a9d17 0x38e21a0c341086d 0x22c271cc47d090a 0x3a3e52f800f001a)) (q (w 0x18d2748c121087d 0x2a92749c7351816 0x302420d4e958ac2 0x1642370c3b50dc2) (w 0x12d2604c47d0c4a 0x18e274bcb2708e2 0x4847454e99917e 0x19f4184829c9d17))) (q (q (w 0x20546164e9b8d02 0x1cc2a984b6985b 0x12dc593855a9d3b 0x193e369864e9d3f) (w 0x3a8625b802d095d 0x3a4a751c1210b05 0x35ac1b24e938a66 0x3a9618687249ad7)) (q (w 0x39b2753cd771716 0x12c2584ea99b5e 0x3ab62b484409d57 0x2a72757c7190f61) (w 0x362758c6f10bd2 0x2e40694eb3817a 0x3ade3e0876e9d6b 0x29ea75cc14712d5)))) (q (q (q (w 0x220422a4a7b8b7e 0x38660348e189103 0x147c24e85030c6d 0x370618a8dc09d77) (w 0x3af622486e30cb1 0x232a75fc4ef08d9 0x114e373845310f6 0x37e243dca8b1bed)) (q (w 0x27444b406580ca 0x232e06d80dd0172 0x10ec21c849d13d1 0x36c01380d89bef) (w 0x3b0638887489bf3 0x18da18cc3190835 0x204c0ba4ec38c0e 0x3b1e30e85909d8b))) (q (q (w 0x1db2764c2d304e5 0x21b4473c8e71cae 0x239c45b4e5790d6 0xfc41b748e7916a) (w 0x42c2bd4ecb828e 0x19e433f4ecd88a2 0x144c24846798cfa 0x2421f4ecf8cee)) (q (w 0x160c2ee85d101ce 0x6ca768c0590afe 0x13142fa4ed381de 0x22ec47645f58bf6) (w 0x8dc29786368bf7 0x3b5e29b86489dab 0x1dca3e7c7cf0ee5 0x74c0584ed98f86))))))) (q (q (q (q (q (q (w 0x36c16e802f09ea 0x144424a402f81aa 0x20c094818e83a7 0x3b6e3b1898489eb) (w 0x1d844c84edd933e 0x3b863b0899e9dbf 0x1e6a771c5df0b0d 0x29bc4cf4ee58dd6)) (q (w 0x261a774ced91dcf 0x33cc4ca4eeb94de 0x3bbe01c828a9ddb 0x260c583892b031d) (w 0x14c46dc89fa960f 0x3bc63b289969b73 0x261a779c8a10af1 0x3ba676e8ee9199a))) (q (q (w 0x1e3a77ac7111a69 0x3b7c4cf46e38dc6 0x128e22584a28f1f 0x342276fc6d70ce5) (w 0x14347254d09809a 0x1f143b94e4b8a12 0x261c77cc99f1def 0x3bf61b883751df7)) (q (w 0x267277fc775133d 0x32b43c84f018f82 0xec4781c6d9195b 0x3bc66798ef09e0b) (w 0x1dca783c7b90ee5 0x3c1c4d047d18fa2 0x171c1dd8bc49e13 0x3c362fd86369e17)))) (q (q (q (w 0x34fc21787391bb9 0x3152787cc550e32 0x2b545da4f118f7e 0x1ec0c74bb5916a) (w 0x3c5605e82069e27 0x1dca78bc6a50ee9 0x1af475b4f198f9a 0x144c33b87249e37)) (q (w 0x3c7e29987349e3b 0x11024cbc767132d 0x3bf44c24f2180ee 0x219c1a3839c9dfb) (w 0xf340c4804b1a02 0xe76092825116ae 0x219c22580771319 0xe8c45a8d011762))) (q (q (w 0x3c8e2df8bc50c66 0x323e2fe8605191d 0x1dc4c6844b146d 0x34044ce88670a66) (w 0x3c8c4d083db1e32 0x267c3ba8687191e 0x24243ad834714de 0x93c02f892b12be)) (q (w 0x6240c58213047a 0x261c0928ee91326 0x265477e8983073a 0x14cc6064c8f931e) (w 0x3c8e36c8c0d863a 0x2634225852f1749 0x16fc791899d0d7a 0xd1c4334ba58d0e))))) (q (q (q (q (w 0x63c025892b00f6 0x1dd2791c125049e 0xe744c3823b174a 0x3b9c4c1898f1e12) (w 0x26546478f231212 0xe744c38ee91326 0x162a647cefd1306 0x162e296860508f2)) (q (w 0x2614784ccf3132d 0x261c537899f1e47 0x323c77e8983073a 0x164c2888490873b) (w 0x3c962b48595191f 0x5540ac807b10cd 0x3c9e1228189031e 0x1bc12281590319))) (q (q (w 0x18e42968f009e53 0x263c4c6844b1746 0x1ee463b89a09747 0xe3263bc8b51516) (w 0xc6c47f88450326 0x1b6420b8791062e 0xe144d083f1076e 0x14ac6be885d0f72)) (q (w 0x18cc31c8d930c0e 0x5ac4cc898912f6 0x3ba44c982330b82 0x1af44ce8c770ed6) (w 0x17043b987751746 0x251479189950466 0x3ba44c98efd073a 0x4644334193931e)))) (q (q (q (w 0x257c7948f270252 0x3bf44c189090326 0x1ccc60586388327 0x26545d289a0870b) (w 0xe364c786b11e32 0x1e3242ecadb196d 0x2a2c3dc89a1076e 0x14cc1198639116a)) (q (w 0x1dd43b9838d133a 0x8cc4c785c10326 0xe744a28ee91326 0x29f421841939dce) (w 0x17f45e2438d9736 0x2e8e5458788873b 0x64e0c98edb1df5 0x1dcc4cf83cf1dd5))) (q (q (w 0x3bba5d2cefd1306 0x1e7468582e50cd2 0xd941b587550eb6 0x260c0c9812d174a) (w 0x1f447704ba59dfa 0x99c29d80d698ef 0x574028899118ee 0x1dc0c5818f02b2)) (q (w 0x354c145846d05b2 0x1d8c4cf4c778072 0x31dc33387751dc3 0x384c2eb85e9001a) (w 0x342c5588dad130a 0xd941b5875b068e 0x64c0968ee91336 0x3bfa63bcefd1306)))))) (q (q (q (q (q (w 0xe4145866714de 0x2ac42c3875b06ce 0xf3c3cc83d9130e 0x64c0968ba518ee) (w 0xa2a3cccefd1306 0x3c025d2c0390cce 0x1aac24a4c779ac2 0x242463b898d0962)) (q (w 0x17dc79384c109ce 0x7440c580051a5a 0x2654583892b0516 0xe8c34389a10ade) (w 0x2e942c385610ac6 0x4b43ad836705c2 0x15844c88ef11306 0x35c3a18556960f))) (q (q (w 0xaf416d84c9018e 0xd1413383e50bee 0x63c1b3815b03a2 0xb401c80330316) (w 0x1d0e276846d000a 0x12b4433815d0315 0x4b43a18aa51a4a 0x1e42256cab11a16)) (q (w 0x3c0c4ce47439186 0x2422461c6870d7a 0x11b44d38f2718ee 0x265425688c3131a) (w 0x11142d984ed1e12 0xe8c5838d0b1562 0x3bf44c1812d1dd2 0x1a1c4c287991342)))) (q (q (q (w 0x261c537899f0eea 0x3a4c48444ad8326 0x257c4c880d70c0a 0x5640ae80510db2) (w 0x62c4ce840f081a 0xb6435e84ab1186 0x26546a9846d00ee 0x384c5d285b309da)) (q (w 0x2ac478484450072 0xdac3ad83471a16 0x1dd434384ad06ca 0x264c4c28a6f133e) (w 0x260c0c9812d1dd2 0x261c3cc89a11dfa 0x624025818e8327 0x64c76d8ef8881b))) (q (q (w 0x64c3b98edc8327 0x103e5db87908327 0x372145c2e10515 0xa1433642e18142) (w 0x1a6c4ce44ab8dde 0x1e662258bb0895b 0x159c3ce8d850f3d 0x193433648c38ea6)) (q (w 0x227c462865e934f 0x48c03d818494df 0x1a7c326866a960f 0x2ede2b08594974b) (w 0x35ba63bce311e1d 0xdec4c24d538896 0x35be3e287709ac3 0x2a3a6b0cd61133d))))) (q (q (q (q (w 0x17b45574d858db2 0xc4c3964dad87aa 0x193433c4e938e0e 0x1a7c3b84edb8d3e) (w 0x3b9e26085f29dbb 0xf02774c5610afd 0x100421887b50606 0x12ca5e7cbcf0482)) (q (w 0x312c4914bd597aa 0x5bc59f4eeb8326 0x1b64553416f97fa 0x2ff677b8eea954f) (w 0x3582775c7c50f65 0x64e0c9892317fa 0x34525fec45b0afd 0x177c3d14d6180d2))) (q (q (w 0x3bc62a7874e9ddf 0x196a77cc44b0af5 0x2a343c8465b8d12 0x37be6f7841a9df7) (w 0x153c3244efd876a 0x3c062ce85749dff 0x1602781c64d0eb9 0x35ca784c57f006e)) (q (w 0x30ec0ba4d73845a 0x3c9e11686389e47 0x3ca636186ad0921 0xdac1b283471c25) (w 0x3cb608281749e57 0x3cbe1bb823902e9 0x4cc1e68f2b0b09 0xfc41bb84189e63)))) (q (q (q (w 0x41c2e0857a9e67 0x3bce7798c789e6b 0x1ed279bcb2f06ad 0x153c3204f398e32) (w 0x4c422e85869e77 0x10ec34d8c029e7b 0x15543234f3f8872 0x1d8c5024f418fa6)) (q (w 0x1c7423f867c9e87 0x3d1e13f836a9e8b 0x26d27a4c7110f5d 0x158454f4f4b8ec6) (w 0x32863088ca09e9b 0x1ed27a7c0a91535 0x2ec44724f518c2e 0x3d5622f84b09ea7))) (q (q (w 0xa227abc10f06ad 0xf543d14f5985ca 0x3d7612381889eb7 0x1db27afc08d0315) (w 0x116c2c14e239c46 0x3d8e2f687a09ec3 0x1de47b2c3d30f39 0x14fc3244f678df2)) (q (w 0x164c28885949ed3 0xd5c41181bc9ed7 0x160427685829047 0x38be71785809edb) (w 0x26227b7c8ff0f19 0x12245434f718d86 0x3dd63e187769ee7 0x161a7bbc2590c8d))))))))) (q (q (q (q (q (q (q (q (w 0x1ae44c44f798bba 0x1d9c4da49f993f2 0x27f64c486ad13fa 0x3dee2c880590b25) (w 0x165a7bec4ef0e01 0x3e060b08f7f8916 0x3e0e1f882270831 0x1c3a7c2c5611ef5)) (q (w 0xa643404f878762 0x142c2b3800c9f13 0x12dc59385950b2e 0x16627c5c04d00ae) (w 0x1bac3364f8d82c2 0x3e4602b85949f1f 0x2a0632c8a810e55 0x11b27c9c2430c89))) (q (q (w 0x5e27cac6eb0de2 0x3a943d94f9780d2 0xdc41ab4f998f5e 0x3e7603a82b49f37) (w 0x388a7cfc3af06ad 0x36d2711cf3f0d36 0x8dc5e84f3f8ac2 0x3e86245859897a3)) (q (w 0x15847d1c1271649 0x3e9e1dd83569f4b 0x12d27d4c5390971 0x19347c44fab890e) (w 0x1d4c7bd4f89890e 0x347668e87a29f5b 0x3e9a7d7c6151ba1 0x150c3214fa786ea)))) (q (q (q (w 0xfc410f84149f63 0x3ed622d85869f67 0x15a407b4fb7825a 0x3ee60ab8119068e) (w 0x16027ddc6130c81 0x1bac72a4fbd8aca 0x3efe180874a9cab 0x1c0a7bfc15d1efd)) (q (w 0x15947b04fc185d6 0x3f16326866e9f87 0x16c27e3c60b1691 0x1e6a7e4c60d0efe) (w 0x13a42bf8fcb8ea6 0x120c3414fcd89ca 0x3d2c4fe8a049f9f 0x3d2c50289fd8eee))) (q (q (w 0x3f4e17487029fa3 0x3d2c50287c31fa1 0x3f462b38f7a9e97 0x27e27eac6ad0ee9) (w 0x1a1c6fb888314fe 0x1dd24fcc7850eea 0x27e64fc8df79ee2 0x27e42968df713d1)) (q (w 0x2ba24f4cf4b13ea 0x3e2c34049f58ad2 0x1aae35584831d36 0x27f44f487b91411) (w 0x27e60938b1a93d3 0x27f62a680a301b9 0x28044c486bf1d6d 0x14e43a6498993d2))))) (q (q (q (q (w 0x1acc22d84ae93d3 0x19ca504c47d0a72 0x1c6c3a34df784da 0x3ade11984148e37) (w 0x165c03b850b0961 0x12442c84f4b82ba 0x17dc26485a11ee3 0x4b458d4f8b9eda)) (q (w 0x3f6622d8ee89faf 0x26264da89891e85 0x164a4dac5670b25 0x19aa7a1c5670c3a) (w 0x4644f94fdb8eae 0x19bc7ac866a9fbb 0x3f0a7efc7571eb3 0x1dc0c64fe18236))) (q (q (w 0x1bac3dd879a9fc7 0x177c2bf4fe58ef2 0x3fa609683669fcf 0x3fae01680370315) (w 0x10527f6c2e30511 0x1fc2584fef8762 0x3fce3b28a4a9fe3 0x301c6c1c4031b05)) (q (w 0xce419682c50daa 0x46409488948673 0x164c2478eac9feb 0xd141b14ff78b2e) (w 0xc8c57e4ff984fe 0xa5c19382b495fb 0x144c02784949ff7 0x2a427fec4af0972)))) (q (q (q (w 0xe41444fff8b7e 0x8ec1138906a003 0x2e0e11c8b82a007 0x40163e5824d1a79) (w 0x390e16283c91c85 0x401e08081110fe1 0x1a6c804c37f0ed9 0x3400788dca017)) (q (w 0x322249dc93b0012 0x159c7e34c8981ce 0xe640d84fc78ba6 0x1d4c3de8cd2a01b) (w 0x14dc2a1800ca01f 0x1a4c34d8a56a023 0x40561c782c4a027 0x405e3cf879b05d2))) (q (q (w 0x297e52f80091d1d 0x3b1a747c2151e59 0x56457d4ec78ace 0x406680682089e5b) (w 0x406e29782250c6d 0x1e4280ec5dd15d9 0x1464392501f85a6 0x407c1aa5021861e)) (q (w 0x407e5458b290772 0x408e15e82c307c1 0x2a4a71fce3f02e9 0x395c20a4a93826a) (w 0x172c1c1822b076e 0x409610c84149caf 0xd9a813c64d1c15 0x1c043ce50298eb6)))))) (q (q (q (q (q (w 0x1d8c4c0502b8bc6 0x40b62b08f609303 0x1e82817c71118a9 0x38b42d986d70746) (w 0x14cc11d86390e6a 0x3f544bf5031863a 0x25ee4bd897d0ece 0x16624bfc4ef08d5)) (q (w 0x15d2819c7b70ea6 0x14bc31c50358b7e 0x34962b28d24a06f 0x40e63e487110fd5) (w 0x5ea81dc3bf1ff1 0x29f4672503d8452 0xe361c68b9b180a 0x25ee4be897b1301))) (q (q (w 0x27a24bec45b0b09 0x1c4433c49818e2e 0x2e6e3fd835493d3 0x339627b82eb0e01) (w 0x2f4a81fc5bd1b99 0x1d4c2c24b35966a 0x410e38c8d3ea083 0x1c02822c50b0c95)) (q (w 0x1a944f4504785be 0x1f6c35f877093d3 0x412e2df8b62a093 0x27d2826c081031d) (w 0x1a6c3b649f582ae 0x414601c846aa09f 0x414e37885490e9d 0x34ea68ec5e31a39)))) (q (q (q (w 0x4ac71750558ac2 0x3f0627b8fc0a0af 0x40ba7b3c7bf1ecd 0x4b47fa502f8f76) (w 0x34c63e38d309feb 0x3daa765c3771d95 0x139c7e650598ac2 0x3fee3548ffa9f9b)) (q (w 0x27ea267c5d7099d 0x1de44f749fb8d2e 0x21ee2e4887a93df 0x3aa2792c00b1e49) (w 0x88c6e04ea98ef2 0x3ece1bb8fb29b83 0x356a58fc7bf163d 0x4b46aa4d5b8f7a))) (q (q (w 0x1ba636586e89aab 0xe32731c2331cc5 0x1f24718438d8f92 0x1b8618d86e09c63) (w 0x232a6dcc6971b71 0x1f2463b48cb847e 0x3c3e3df8f0e98ef 0x1572737c7b91cdd)) (q (w 0x394a2aec55f0982 0x1ee4754455f8aca 0x267c045891a9ca7 0x267c03c8a069d53) (w 0x140058e7aa0b7 0x16d42de84be9cf7 0x25ec0818dbea0bb 0x9c613883589b7f))))) (q (q (q (q (w 0x309282fc7bd1715 0x13b482850618d7e 0xe4333846ca0c7 0x4b46858f6d0ccf) (w 0x14b436c840ea0cb 0x24ac03a8440a0cf 0x2962834c75b0056 0x41b63b0906b8eca)) (q (w 0x1b645e08d6d1169 0x41be36d86589adb 0x1662748c1351d21 0x16ec2b950718ace) (w 0x3c4e0948f12a0e7 0x41d60ab81190311 0xf2c6028a7d1e71 0x4b41458fe8a0ef))) (q (q (w 0x41e63b38a408517 0x3e2a83dc25f031d 0x34b41568c05052e 0x38bc1238427099a) (w 0x140c78f090316 0xdac1e683cf0102 0x1d6c552812d04fa 0x1d9452d4a939526)) (q (w 0x3e2e18482ac9a5b 0x132c21e85f70b09 0x171c207507d8986 0x42063b189cca0ff) (w 0x2dec52786991431 0x4b4834907c96f7 0x1e963d2875ca0d3 0x420e296852f1231)))) (q (q (q (w 0x42163b087631379 0x28ea843c71f0f6d 0x4214844c9cb0ed2 0x158c391862aa117) (w 0x18ae3ae87b10f66 0x28ba846c2950559 0x3f742af508f8ec2 0x4b42068c9711c6)) (q (w 0x1b643a18660a123 0x41dc73e8a450d2a 0x29247178a470b42 0xf3c215844515a6) (w 0x157c2d9826d0746 0x3fa41b28583147e 0xd1c2b28fdd1aaa 0x944521812d0016))) (q (q (w 0xf9a569ca932122 0x4b403a818b02ba 0xf9e5498ad311c6 0x2b32569c42b0ee5) (w 0x22d453f865d0db2 0x2c7410984090c6a 0x1a1c3028a670a66 0x246c4bb8a3b16ba)) (q (w 0x57402b8b5515fa 0x298c528825b048e 0x2345858c970316 0x11b4222843d0b66) (w 0x9dc7b685831562 0x1d6c1a3834504da 0x4b47a3836506d6 0x1d0e3a1865a8cbb))))))) (q (q (q (q (q (q (w 0x1abc5338a590db2 0x15843154b1d8d82 0x2c7483287530eae 0x29ac4ad82c50b8e) (w 0x10ac5698a6314a2 0xaac0c78247083a 0xf3c1e583a3025a 0xd7c13683cd077e)) (q (w 0x9fc54983e70cba 0xad47ce906886bf 0x9fc1e683cf1526 0x109c154818e8c57) (w 0x18ac046855e95a7 0x4b4569827f056a 0x2c7624a8e9e8c57 0xa5c71787eb0992))) (q (q (w 0x15942af81570612 0x1ddc5318a07058a 0x62c12d842b00ae 0x2b4c31582a3031e) (w 0xf2c096827f06be 0x19741e683bf079e 0xb121afca9307ce 0x133403a8afd211a)) (q (w 0x1d6c1a38e2f20fa 0xf341af83670eef 0x19741e583cf077e 0xd7e1f38a93025a) (w 0xf3c1df83cd0eed 0x4b41b583670796 0x110483e43e79526 0xa5c3f58b1c8cbb)))) (q (q (q (w 0x133426482c50612 0x15942af81571c5e 0xf3c1df842b0cba 0xa8413b827f1526) (w 0x63c12d8b57054a 0xf9c151818b00ae 0x34640b442a1825a 0x15c15083651e56)) (q (w 0xa8c0c7818b048e 0x422a0b4c3e7025a 0x1d40c582a182ba 0x1d6c1a38583087a) (w 0x1dac549812d06ca 0x1dac15044cd86be 0x18ac155818b06be 0x4b41f38169099a))) (q (q (w 0x19740ab90848543 0x18ac155818b0542 0x5a426683cf079a 0x4b4549835f07ce) (w 0x241c118894282d3 0x86c11289048543 0x1b4466442a18542 0x14bc50c435f8d0a)) (q (w 0x411432243e78a66 0x15242f28646899b 0xc6611a83188c57 0x76418582e72029) (w 0xb9e1058b0303ae 0x197609089f30abd 0x1dde02b805b0b2d 0x2a4e025804f0b2d))))) (q (q (q (q (w 0x3fc2569c48319a1 0x14fc0044b1d88ba 0x1d5c2c24b558a96 0x355610f81789993) (w 0x39f631b84d30c65 0x1f8a690c97b1a41 0x25ec00147e392f6 0x1f9e4bd87e68007)) (q (w 0x1fa23f8c97b0fe1 0x25ec3f747e992f6 0x210e4bd88428fdf 0x20fa422c97b1089) (w 0x25ec3f6483f92f6 0x20ee4bd883a8fdb 0x54a15dc97b0575 0x25ec412415392f6))) (q (q (w 0x218e4bd8862904b 0x452701c97b1c05 0x25ec6bd411592f6 0x25ee4bd90069af7) (w 0x1dd274fc51f1049 0x1ae45254f9d8d72 0x48c5034fdd8d5a 0x20e41354ff1822e)) (q (w 0x210445448398fde 0x401e3f788429153 0x38607080e303d9 0x40561be810d177d) (w 0x411617282d90e91 0x1b603687e30ff9 0x1cca3fec7ef1065 0x3447150658a5a)))) (q (q (q (w 0x290e521800f0012 0x39da834c7f1097d 0x1d8c4934e778466 0x41dc3b9893ea0ef) (w 0x41dc49f507d8f7e 0x410e8218f10a11b 0x424610e82291285 0xbae17582e903bd)) (q (w 0x6c607a85ad0361 0x424e0ae8a93030d 0x5743bb8a931591 0x3fdc24885969593) (w 0xd5c0108268a12b 0x27c069426986aa 0xf7a84bc07b1af2 0x1a02161c2bd0586))) (q (q (w 0x223a84cc299091e 0x3d5a2ffc6030bfe 0xebc7ab46039652 0x117409585869eaf) (w 0x161c01484b0a137 0x4d42c2509d88ba 0x214e42988eea13f 0x19fa850d0510cd9)) (q (w 0x1a8c33650a38d3a 0x19fc02d867ca14b 0x42a62478f8ca14f 0x271a855c21d02f5) (w 0x3dc252aca550ece 0x1dba856cf850ac2 0x4ac83d50af8d6e 0x214440c8e8ea0f7)))))) (q (q (q (q (q (w 0x42c6136866c9d1f 0x400633690010cd5 0x62a670c05719c1 0x10fa859c1570236) (w 0x10fa85ac03701d2 0x93c0c38123022e 0x298c3568678a16f 0x266c36986d10ec6)) (q (w 0x1b4e2b08fe68da3 0x266e2ef85611e11 0x9ca368c6d1138d 0xeb442249c78042) (w 0xed44124a63874a 0x42ee11c8418a173 0x3e4285ec5bb0f11 0x211446a4f9180b6))) (q (q (w 0x42fe385882491ab 0x22d2368c6d114a9 0x11b42bf4a559d12 0x112c52a862ea183) (w 0x430e08687f494ab 0x49c0c450c586fa 0x3136626841aa18f 0x9240ad8cf11fed)) (q (w 0x432e02a8490a193 0x1962866c14102e9 0x326a764c65f1d92 0x1f9c42450cf8bc2) (w 0x2126190806700c6 0x1e22868c5510c85 0xeac3c550d38b3a 0x435e18d8412a1ab)))) (q (q (q (w 0x8e47f750d9876a 0x31162e38c449fdf 0x18e286dc4df0e55 0x141c44650dd8b7a) (w 0x20da870c72b21bf 0x140c24e48379076 0x438e222883b89fe 0x3d6a135c83704d5)) (q (w 0x31c241bc7d70bce 0x27dc3b64f5b8262 0x4396095818a93ef 0x431a16ac2d50e69) (w 0x16cc31c50c784a2 0x43a608887e8a1cf 0x1732875c7bd1aed 0x1cac52e45cd897a))) (q (q (w 0x43be55d89cca1db 0x352a878c31d0e69 0x12ba6a5ce3b07a2 0x22aa71dc6a70a9e) (w 0xea43c550f380ee 0xf3c3eb8436a1eb 0x41f683e8940a1ef 0x141627e85050e55)) (q (w 0x19ca87cc0b900b9 0x20fa87dc6eb0d66 0x173287ec3ed07e6 0xc47f645cd8976) (w 0x193438890a28063 0x428e87789a29fdb 0x417a877c7510cd5 0x1a7433550ff8e3e))))) (q (q (q (q (w 0x440e37c8288a203 0x6e60dd81b90829 0x29f20ddc64d2201 0x1b441624a7d8da2) (w 0x2d463688b50858b 0x2c7a1fcc6d107f1 0x1b445cc4b1f8da2 0x1fae36887ea9733)) (q (w 0x301a1e4c6d10791 0x1b445c64c078da2 0x30163688c04971b 0x59a1e0c6d10781) (w 0x1b4469f41678da2 0x2e463688b909a7f 0x32ca6a7c6d11a9d 0x1b440044cb38da2))) (q (q (w 0x32ee3688cba8013 0x35e2591c6d11645 0x1b440064d798da2 0x3e368800e801b) (w 0x34d24e8c6d113a1 0x1b4472e4d358da2 0x39163688e449cbb 0x31da72dc6d11cb5)) (q (w 0x1b447874c778da2 0x23a636888e89e1f 0x3b4219bc6d1066d 0x1b441c64ed18da2) (w 0x38c63688e30871b 0x38e277ac6d11de9 0x1b445e74e398da2 0x405e3689016979f)))) (q (q (q (w 0x2bf2355c6d10d55 0x1b4419c4afd8da2 0x404636890108673 0x2d52721c6d11c85) (w 0x1b441734b558da2 0x40e6368903885cf 0x2fda84bc6d1212d 0x1b448214bf78da2)) (q (w 0x410e1f788428da3 0x1c0266dccdb0f21 0x38dc3d084f705d6 0x3c4674e3783be) (w 0x3c45551018012 0xf6c3bc8e36a20b 0x3c00688d09c6f 0x1d443d751078012))) (q (q (w 0x92c1208904a213 0xf2c53e4da59b4a 0x443621a84372217 0x3014887ca7d0861) (w 0x44368868323065e 0x10c421b832f14f9 0x9ec377866ca223 0xd1457e51138d6a)) (q (w 0xf3c1b58365163e 0x38c67188b12963f 0x4456004800f10cd 0xf0c53e8afd0869) (w 0x445e3df911107a6 0x38c61e787bf1c61 0x40aa88cc25f222d 0x2bf4591903b0efa)))))))) (q (q (q (q (q (q (q (w 0x43dc58083231902 0x10141624b01879e 0x30c80c820ea057 0x434493501982b2) (w 0xea88ec9a32237 0xec43c8511f813a 0x3f163518fc4a243 0x4416004800d2209)) (q (w 0x448e1d283ad1085 0x35da4ffc08d13fd 0x10148435125880a 0x8f41228904a10f) (w 0x250c1278906a24f 0xde44935127a24e 0x2a488051298706 0xe8c4fb512b919e))) (q (q (w 0x11462288576a25b 0x2e72897c27f1f89 0xc94069513188f2 0x77c0ff83c92267) (w 0x34a89ac09d03ae 0xf2455c5137817a 0x1840bc51398f7a 0xc9c19982c480c3)) (q (w 0x2840ce82c4a277 0x44f61e481df03b2 0x1eba89fc3f31049 0x125428891418a26) (w 0x3c0068010a287 0xb3404d51458012 0x249a04dc0cd019e 0x66c17340cd996a)))) (q (q (q (w 0xb9e27484b2819f 0x247c08e812f11b9 0x2c161898b04996b 0x451e2a786c10e99) (w 0x44528a4c6fd0f41 0x348805115801a 0x2a60548008a203 0x451a580c7d71601)) (q (w 0x3ff619e86c11ffa 0x40ec35d8afd056d 0x554067514784fe 0x452e19783f8819f) (w 0xf4c1e18afd02cd 0x3fc08587f082cf 0x453629e86468787 0x3b9435a86eb21dd))) (q (q (w 0x453e3af8936a1df 0x1272168c2d104e9 0x41c49f44d389a6 0x3f0401d515192b6) (w 0x24828aac67322a7 0x36e28abc943020e 0x34ba8acc44b00d2 0x4084106515b8bfa)) (q (w 0x457e05381d4a2bb 0x1dc255cc7b91571 0x9ec61a51618d5a 0x459638a867ea2c7) (w 0x252a8b3c5d51295 0x360a8b4c53f0a96 0x40da6c1c2c50daa 0x18644a550378476))))) (q (q (q (q (w 0x45b61158bc8a2d7 0x2b6e5e9852d15b5 0x3b926e5c0711b95 0x1ad4336516f8fa6) (w 0xf6c67c51718dd6 0x45ce61a82c499f3 0x105a8bac5892115 0x344c8b95177863a)) (q (w 0xadc17f8b911ff2 0x44945c84ff98566 0x954216512586d6 0x5560aa88cea2e7) (w 0x45e6356871f0cf1 0x45ee04080751155 0x19b28bec7651385 0x301c1b5517f92fe))) (q (q (w 0x8cc56d5181824a 0x44945054adb8b82 0x44961b583c7079e 0x39b28c1c87311c1) (w 0x2f4a736ce530e02 0x9fc7fc4ad795ae 0x3dd4356917c97a7 0x44c27fcd1750ed2)) (q (w 0x2ef44e489c30a5a 0x27344dc8bef137e 0x45f62968b9ea263 0x44c28c2c76514ad) (w 0x1d947ee51318ed2 0x1dd435f86ad2262 0x26e27eed1751ff2 0x3c1c8ba4ff98ed2)))) (q (q (q (w 0xdc4bf4fdd9fba 0x270a4bfc66f0cda 0x3f72898c7650ed2 0x372a7eed1751f3a) (w 0x16fc5e44dcb8662 0x45d45858fdca30f 0x233c08e89469fbb 0x1a45c28d14a313)) (q (w 0x17940074d1591b2 0x33a42b9518b8baa 0x460c20c4ce98db2 0x3bae2008eeaa31b) (w 0x5e28c7c01b0aed 0x4646034831d185a 0x1eda8c9c3170831 0x391c0bc51958e46))) (q (q (w 0x465e2358b8c9c8f 0x12928ccc28108d5 0x8d48c8519b910e 0x39867308d4ea323) (w 0x417a3b8c6b90ee1 0x17948b3519d8e3a 0x1bb422c8672a2cf 0x46861a282c4a33f)) (q (w 0x25fa8d1c5a10be5 0x29128d2cf471a26 0x1a466551a79db2 0xb145fb91649997) (w 0x5da8d4c7510efa 0x142424a51ab80c6 0x1eda8d6c4b50972 0x19ca8d7c20f2042)))))) (q (q (q (q (q (w 0x454c35d828108be 0x5528a9c28108be 0x1d94520415582b2 0x303611d8c0ca363) (w 0x46ce31c8ae10835 0xa7a8dacb2f1ead 0x2b0489051b785fe 0x20928dcc5cb1eae)) (q (w 0x33a22ddc5c90b76 0x14cc31c4ce98896 0x100c5f251bb846e 0x46f63f490fc97cb) (w 0x8d4034831d1899 0x46fe2a4864a989b 0x228c3fd870f1395 0x350e4ad8d430776))) (q (q (w 0x272a8e0c60d1295 0x53c5e451c386e6 0x3e4e30d8f92a38b 0x44428e3c19f03ad) (w 0xf0421b51c98782 0x9448e451cb84a2 0xffc1918434a393 0x1cca8e4c2512392)) (q (w 0xc7420c51cd8a66 0x1aec7c451cf8476 0x2216442872a9f13 0x474619883250589) (w 0x14cc11d8ac7239d 0x174c2f1894a958f 0x291c6738a1aa3a7 0x3c7e18e8f1ea3ab)))) (q (q (q (w 0x44e2821c3eb2085 0x1be457751398bce 0x476604582b6a3af 0x21c0aa81232269) (w 0x1cac605863682ab 0x10dc8a584309817 0x2c8a0b3c24d02ce 0x3d9c53e4b238602)) (q (w 0x2aba89ac7b31ecf 0x1cec69a514b87aa 0x1ec428b8d768e77 0x32041fc4d358ef2) (w 0x440287bd0f70862 0x475c6a751db8b42 0x475e6bb84051722 0x2bbc21882df14f9))) (q (q (w 0x2d7e1ea825116be 0xb128eec6f314f9 0x17044ad51df8182 0x19ac881866ea3c3) (w 0x40bc8ee8746a207 0x299a77acef50e22 0x19ba8eeca510d2e 0x1a028f1c45f050e)) (q (w 0x1f5477a51e580ae 0x479e38f8f109deb 0x3f128f4c71f0cfd 0x34828f5c45f0502) (w 0x479a04bc1bf012e 0x348669f83d314fa 0xb465fd82d10e1d 0x1ecc69a84f323b5))))) (q (q (q (q (w 0x1de47b38aaf15de 0x20bc16851db952e 0x293c3478a4a85a3 0x395672a8336a3cf) (w 0x47a28d2c27f2349 0x2eaa8f4c2c517ee 0xcb46604bab88b2 0x33061158952865b)) (q (w 0xb6680082d90cd9 0x2e72815c4032055 0x47b628e86d708e6 0x269a57ac5e715e9) (w 0x1c9462a51ef8d3a 0x1bdc2f7879a8e4b 0x47ce27489eaa3e3 0xf7a392cd350e49))) (q (q (w 0x47cc3cd43df871e 0xb1437e87a2a3e7 0xc5c89151f58792 0x1c2638490bea3ef) (w 0x17bc2a380a309f1 0x191285fc6f708b2 0x48c61551c1a382 0x47e638e8a949857)) (q (w 0x15b28fdc5ab0365 0x104a07ac0f50b5a 0xcc6d1456d96de 0x368e30e90708b5b) (w 0x414a838c6b3233d 0x90c86750538fa6 0x360e6038d82a19f 0x21e28a9c08522a5)))) (q (q (q (w 0x185486444398872 0x3fbe1be8fee90f3 0x2d7a80cc00b2031 0x1b343844b5f8f7e) (w 0x352e2008d4a8e13 0x5526b6c6971ad9 0xf6c5874155847e 0x372e11f8dcaa193)) (q (w 0x180a84bc25b212d 0x132480c46038776 0x33e08b80cea033 0x352a0b3c7d702cd) (w 0x186c8eb4d4b8f92 0x475e127818ea33f 0x3f728fec6ad157d 0x3f766298abf0d0e))) (q (q (w 0x47fe11a806902f5 0x411e3ce9047086d 0x45aa900c6530aed 0x3f748ba516b8c1e) (w 0x480e3a887a09fbb 0x48162a185370011 0x5d26d7cdaf15dd 0x235423d52078456)) (q (w 0x48260cf820a91ab 0x3b5a8e0c4cd2381 0x47548e091d30c2e 0x470652387bd1436) (w 0x47561198239123d 0x8ec2998c7d239d 0x18a4202919498fb 0x1a7c38e8678a417))))))) (q (q (q (q (q (q (w 0x308c496520d8c9a 0x483e08789469847 0x26ae4d5810f12a9 0xb0c392838f080d) (w 0x24ae495818aa423 0x2962909c687157d 0xc5c42252158ece 0x1a644ca52178636)) (q (w 0x12b44c65219931a 0x486e243843e895b 0xb0689d82c123d1 0x24920d4c1a90b61) (w 0x37ec0ba49258706 0x487e3458954a43b 0x488634c868b1429 0x488450986931495))) (q (q (w 0x3c0048442a443 0x1a548f35223801a 0x479e3a8879e8d2b 0x9a2492c37f1249) (w 0x2852134c2b9074a 0x190a15cca190d1e 0x159459252258a7e 0x29d40ba4b25823e)) (q (w 0x524914c637244f 0x200c42141498c0a 0x2abe6908aae9007 0x318c915c0350b0d) (w 0x45ac322522d88ce 0x1f5c559897719ce 0x246a673c9e5148e 0x339c325821d0aa2)))) (q (q (q (w 0x279452387d70bbe 0x381c0bd4ce78426 0x48c63f88d7ca45f 0x47de20a91f70831) (w 0x48ce04e813103bd 0x67c0ff8b5501a9 0x19343508b7c83ff 0x10c45918436a46b)) (q (w 0xaee15d83f69647 0xfde2eb85e91295 0x272a180c3010589 0x205a8fec98523fa) (w 0x47fc03485312336 0x19341408c62a337 0x27412181fea46f 0x48e6891835683ff))) (q (q (w 0x48ee1d383b31085 0x1b6c224852909c5 0x138e272846c8893 0x47f2294c3152175) (w 0x31b28fec7690ec2 0x47c5034c6d823e 0xd74164841aa47b 0x95c7a042c9875a)) (q (w 0x34007843c9e83 0x161291fc46708c2 0x2472d800f0882 0xdf44f25241801a) (w 0x8e44fb52438702 0x2c8e12c8b22a48b 0x3c36827852d1e19 0x2c8e1ea87d71645))))) (q (q (q (q (w 0x3a923c2351f2d 0x53c62d52498346 0x492e37e82c498b7 0x17ec6b34cff99fe) (w 0xb406a524da09e 0x44a927c46d0066 0x44e4c487e31016 0x2092405c23f2279)) (q (w 0xc74484513d8b8a 0x1a1428c805ca4a3 0x2e406a5253891a 0x1394286800ca4ab) (w 0x49667ea8992a4af 0x116c3598fdb1ec1 0x158c2bf4fdb8dd6 0x7413a525b8bae))) (q (q (w 0x2d760468b5ca4bb 0x286a92fc7631391 0x35a930c91b00d2 0x29f4368526380be) (w 0x1da446746d187a6 0xaf415f8406a4cb 0x110409b8584a4cf 0x48fc0078009001a)) (q (w 0x101480b52698dee 0x2294252526b8ef2 0x43bc3bd923e914b 0x18347a4526d9dca) (w 0x44ec38d82c4a4df 0x1bac3a8877d22c6 0xffc7a8471b8d6a 0x1c6e38d926c8efb)))) (q (q (q (w 0x1a123bec7230ef9 0xa6e390829b091a 0x190215cd0130571 0x39c09b47218a6e) (w 0x44ee286867ca027 0x3f9a713ce2703b9 0x177c91f92691f96 0x47c400684409f97)) (q (w 0x3f9c5928f5b0ea6 0x2c962ef923f1f96 0x278c4e9869113b9 0x467630b919c9f97) (w 0x18e2934c055041d 0x4002936c5270b8a 0x2c343a883d3079e 0xd0a800c6eb1dca))) (q (q (w 0xc6c821434385b6 0x38da938c41b082a 0x173a71bc5ed0266 0x1bc0c248a99152) (w 0x19c63ab8670a4e7 0x49c491d83ef2325 0x12e293bc85f24eb 0x49e622d808d0d76)) (q (w 0x43b636586cd21d9 0x392291dd23b24e1 0x17ec3b64e498f7e 0x49ee3ab8baa8bf7) (w 0x49f642f912324e1 0x1fc293fc3af13ed 0x4a0e084928181fa 0x4a1635d845b0965)))))) (q (q (q (q (q (w 0x2df25e9c6bb17a5 0x6c33052878d76 0x486c25a52898032 0x48dc0468fe108b6) (w 0x272434d89b8a437 0x13a4272866aa517 0x36d2947c557251b 0x142424a800d24f6)) (q (w 0x23493c925b096a 0x1a3c4ac4db588b6 0x1a6c4ac527b92ae 0x242205291929a) (w 0x24dc349892ca527 0x4a5e0748136a52b 0x403a94cc12b1fbd 0x305a807c7bd24d6))) (q (q (w 0x13c2574c178ac6 0xebc812526b8972 0x237609a88dca04b 0x4a6e29c85450011) (w 0x49fe1c1822b24fd 0x8ac9038dbf2475 0x434612b90d0a53b 0x1f4c2ef871b22dd)) (q (w 0x36fc62e87ee8e37 0x4a7e03a88e298bb 0x211a950c3030561 0x2412951c3210fda) (w 0x3a22482c2330476 0x22b415652a58896 0x27413e9181064a 0x17c2456c087049e)))) (q (q (q (w 0x184c2c852a78b4a 0x297429690eca553 0x439604190e4a1db 0x277a955c5610b21) (w 0x22624d7c9af18d6 0x1c4c6a248998896 0x78c0f381749a8b 0x79e750843c83c7)) (q (w 0xcda956c10d02e9 0x15fa957c42f0742 0x489294cc5872532 0xfc473146198c32) (w 0x13862708098a44b 0x18da373c4db0dcd 0x171c83352b18476 0x172c4268356a567))) (q (q (w 0x3a9a426c3bb021e 0x70c0d552b58f7a 0x1e7c0f980ef0726 0x132426785588357) (w 0x2ff48f952b7898a 0x174c3bd92b70a9e 0x3f1c0d589b4a56f 0x4ade2b192b68357)) (q (w 0x1cf461252b99456 0x460c3984c258ab2 0x153c85791f2a577 0x1e6c26284c9184a) (w 0x334a612c77b0ba6 0x1dec2e9864503ee 0x334c80785b099a7 0x6aa669c5d30ef6))))) (q (q (q (q (w 0x403e2e986450ef6 0x4af61c08375124d 0x421295fc75f1465 0x174c322877b0356) (w 0x30962aa8c248357 0x30943808edd1f31 0x28ec3cf879b05d2 0x1dec26284c9201e)) (q (w 0x6ac7ee85d30c82 0x1c063b08a1e8357 0x191412e8c25a56e 0x403c0d585d30c82) (w 0x4b0e3b089d6a583 0x26a42d883c71531 0x1dec3b085631a76 0xfa46bb49a98ba6))) (q (q (w 0x28a41c1869b13ee 0xe8c4d4892f141a 0x4b0c2aa877b0f3e 0x334c9608c2504c2) (w 0x174c32286410426 0x16c22aac1ab201e 0x158c69d8f09252e 0x95c2aa834d0e02)) (q (w 0x19043bd92c1184a 0x403c0d585d30c8a 0x16c41c98a988aab 0x174c3bd85631a76) (w 0x47cc35c898e8e03 0x1e6c320876f0e7a 0x15543cf87011456 0x334c2e986450ef6)))) (q (q (q (w 0x42bc95c45558356 0x1dec2e991f30aa2 0x1d8c4dd47018a9e 0x154495b87010e7b) (w 0x174c32085550356 0x5e473f84a48357 0x23bc476881b1112 0x4fc0a287f08aab)) (q (w 0x2cbc60d4701897e 0x26640180989353 0x200e1c1837b1365 0x1bcc54cc3d30f45) (w 0x244c0348a0c965f 0x334e23e8590984b 0x1962390c6110e41 0x144c3a54e7f8896))) (q (q (w 0x42be7ee8990a01f 0x1dca669c61119a5 0x30bc4c651f38fae 0x3b5e3088ed6a52f) (w 0x441c21e8e391c75 0x34007800914be 0x42be857898e94bf 0x4ade2c887570d09)) (q (w 0x4ae6284800d0921 0x26143eb87731dc1 0x3da63088f68a583 0x6aa88cd1192581) (w 0x48544e552c18c16 0x4b1630a8162a587 0x15ea963c00502c5 0x206c085817b0036)))))))))) (q (q (q (q (q (q (q (w 0x4b2645a8ad5117e 0x19ca60bc5d9182d 0x44ea965c45b0d76 0x44ee27285571ce6) (w 0x4b3638e84890cf9 0x5e0bc801702e9 0x20fa020c04120d1 0x2902834cefd1bea)) (q (w 0x184c87552cf8ebe 0x4b463bc87a0a1d7 0x16428d4c6a92351 0x11042c852d38eb6) (w 0x38a400852d5887e 0x16cc2df85c7112a 0x26f47ee89baa5af 0x1f663ec8772a5b3))) (q (q (w 0x77a96dc69f0cdd 0x14bc5c452dd8782 0x31fe23c8c7ea5bf 0x10c2384c7090e55) (w 0x1b3a218c2590782 0x20494f52e1805a 0x2bf481d86c4a53f 0x4b8e15682b3067a)) (q (w 0x27d42578f9103cd 0x1ac47ac41e78906 0x2f2e36c8bca9eb3 0x233a972c6eb23dd) (w 0x136426952e78ec6 0x4ba611389f689a7 0x3c3282fc61320bd 0x3db423652eb844e)))) (q (q (q (w 0x1de43dd8d04a5db 0x3ec62f28fb09a0b 0x40ca977c3f1177d 0x40ce10785150a32) (w 0x1242874c10121d1 0x181c31752f18a12 0x1f2c3098648a5e7 0x49161c19244a5eb)) (q (w 0x1eda8c6d18d20c9 0x4bde3da87e10ef2 0x295629685bf14a9 0x1e2297cc237167d) (w 0x1b5c3c552fb8b6e 0x487690e876ca5fb 0x33aa97fc61318bd 0x16440b192f1049a))) (q (q (w 0x139c32253018b26 0x4c163b388cea607 0x4c1e30585d10c89 0x4c2618e82350835) (w 0x2342985c5e11b55 0x184c98048d18ebe 0x56c5a353018f96 0x4c369738a06968f)) (q (w 0x1662987c61325a9 0x2d64220843f0c4e 0x8e4113893b12ca 0x131c265930f1486) (w 0x410a5acc5890986 0x4c32988d271076a 0x16fc089530d9e0e 0x840708e630f1a))))) (q (q (q (q (w 0xd540b58bbf008a 0x2154467816306de 0x7c44358a8b1652 0xec420a88691052) (w 0x762070c13d12ca 0x7b4092824f0322 0x346441691450be2 0x58c45f83a3076e)) (q (w 0x4f43198bbb12ca 0x16442ca85fd0c4e 0x23cc4558a4325ae 0x10fc21e92d718fa) (w 0x4c3c5218b590882 0x132c263930d1156 0x189c07041138986 0x23c42c885950bfa))) (q (q (w 0x2d64220843f0226 0x4c34455930f1486 0x38626184cb098e 0x2242089c371119d) (w 0x225444985fd14aa 0x346458585910d72 0xddc49d88670eea 0x38408988f1119e)) (q (w 0x4c3445592e71296 0x290c220843f087a 0x132c26184c7261e 0x44e31392d481c3) (w 0x233c07083f112ca 0x3fc08587ee81c3 0x7b605e83c083b3 0x252a448c5bf0c5d)))) (q (q (q (w 0x3844f092e71dee 0x224e26184cb098e 0x58a43fc87f115d 0x2840ea48959b42) (w 0x23c62f0857e915f 0x132c44992651179 0x1612449c4c3098e 0x23ce2d985c71d16)) (q (w 0x3dea4b2c6b91719 0x182c7bd49e18c22 0x295612f8abc9487 0x1dfc3c082c10cf9) (w 0x3d2438886a90ea2 0x43459642c18f8e 0xaf41ff83e4957b 0x1ef40d54b59871e))) (q (q (w 0xa2401584b28357 0x2e3433582e509d2 0x4b5e0958582a4cb 0xd541ab811104e9) (w 0x4b41b2530d874a 0x4c4e07e87e6a61f 0x49527c9c7c31f25 0x199c2c1525580e6)) (q (w 0x4c561b586679eda 0x4c5e3ba82ab0315 0x48ea976d2ed1a15 0x4c660a0923b98ba) (w 0x18e2632c37718c9 0x351298dc5270b86 0xe49154d458912 0x4c7622d8fdea457)))))) (q (q (q (q (q (w 0x4c7e06e850f01a5 0x23dc0bc532184aa 0x3d82991c14f06aa 0xec4572531da63a) (w 0x4c8e1b99322a64b 0x1b6432d8b9b1191 0x232656288c68cb7 0xe0456e81471d1d)) (q (w 0x144491f4ac5820a 0x15847fb85950b42 0x19f428b859095bb 0x144c28b85969737) (w 0x2e8e5d188e48a2f 0x11e031804702f1 0x22747d1e51d35 0x333a74dc5eb0bb2))) (q (q (w 0x17748df4ccf8912 0x4141dd835ca37f 0x3a8e2b28ea286bb 0x33a2d6c2e30b59) (w 0x32540ef40cf847a 0x8bc20d4c9583ae 0x46640dd51e5876e 0x182c4da5199a5ca)) (q (w 0x4b6e32692daa64f 0x1fba994c61f247d 0xcf4157532b81fa 0x4b5e22e92d6a65b) (w 0x190a997c5d90b01 0x4842c053318bc2 0xf3c7e953338aca 0xd4075843ea66b)))) (q (q (q (w 0x4ce630a9094a66f 0x63a99dcfd51341 0x1f1c6ff533da2f6 0x1bb435a874ea67f) (w 0x4d0e0ab8594a683 0x4d1626084c90bed 0x229a3c50b0ab5 0x3de271cce3908fa)) (q (w 0x17947a74f7988c2 0xc3c0634f4f898a 0x47e63e191f8a693 0x1922884d1090d09) (w 0x1d9c4d6534b83fa 0x14b44648e7e935b 0x38e42ca48c98d12 0x205c443849ea69b))) (q (q (w 0x14bc61891fea69f 0x5840af92d49863 0x1409b53519fee 0x4d568098e50a6a7) (w 0x391a1a0c2550681 0x329a9abc531043a 0xcec5d353598b7e 0x19bc27792e0974f)) (q (w 0x1962970c2810cda 0x19e232cc6d90d12 0x3d41cf535b9a1e 0x352e3138d4a81eb) (w 0x35961288d652395 0x1d4c3b78f1d0b21 0x22d45e04f1d8f66 0x1f6c67a51cba54a))))) (q (q (q (q (w 0xcac69f8e5499eb 0x3de1a480f69cab 0x3ac2c985a90eb9 0x3c43ae45a981ce) (w 0x16042c185a315ba 0x16a632685610b52 0x48fc56ec6ed0375 0x4d7e3b189a2a6bb)) (q (w 0x12429b0c0070b51 0x4d227e8cec71fa2 0x18c3f453498a32 0x18e29b2c06726c7) (w 0x7b410645fb8bf6 0x2a2c64841ed885a 0x4da63e48f48a6cf 0x2a1a8aed15d0f6d))) (q (q (w 0x56c4da4a95952a 0x132495585f0a6d7 0x4db627385571ce6 0x26c25b8c53316e1) (w 0x1f5472a535fa6be 0x4dbe7b38d349cab 0x4dba89ac7bf2269 0x216c76553718f7e)) (q (w 0x4ad630992b4a6e7 0x3792790c0831e41 0x30fa9bac7170c46 0x1a746a24447888e) (w 0x1eb63d6874a987f 0x1274253804308a9 0x370e03e8dc29a8b 0x4dde32686a32131)))) (q (q (q (w 0x4a1603c84812509 0x351a59bc45b166d 0x13c2ca4d478256 0x17f45c453798ac2) (w 0x2e262ca859308e6 0x27ec36c88c111ad 0x1804412537b8d1a 0x317c073843ea6fb)) (q (w 0x361a9bfd2ab1f0a 0x2c9a941a7834e 0x15fc85a85b09b0f 0x471e2ec91c6a16b) (w 0x3e5a9a9d363111d 0xf045fc4f97846e 0x3e62194c3291af2 0x119c7074bf98efe))) (q (q (w 0x14062808824a6c7 0x42ec20d83f32171 0x3ac285cc2391c2e 0xc345c54eb18f76) (w 0x405e3bc87b3202e 0x1584784937f1635 0x4e0e28f8ec2a703 0x31a9c2c7bb202d)) (q (w 0x2a345e0430b8616 0x4e1e1cc8300951b 0x1a5c39588f511ad 0x48c7a748f58db2) (w 0x458a7a7c253000e 0x11aa9c4c64d0d46 0x306a278c03309e2 0x1abc74b538b95aa))))))) (q (q (q (q (q (q (w 0x4c4a9c6c08d0906 0xb6c18053138212 0x15a40b14301871e 0x4e3e30985911a46) (w 0x5da92ac54724a9 0x4144a85297a52e 0x5148de53919262 0x5143f451bd827e)) (q (w 0x1d8451e5393827e 0x15ae2b58b7ea72b 0x2dfe3378c630879 0xa1c458c8931161) (w 0x159c5d94b7f96fe 0x4e5e097803a9767 0x4e6608e812f1161 0x4e6e4978fdd1261))) (q (q (w 0x4e7648b822312d9 0x267a9cfd23f0cd5 0x321c4ad44ad895a 0x26c651589b114d6) (w 0x4e865158fdd1475 0x361a9d1c0d704cd 0x158c2c1857f0bb2 0x112c7a9876ca74b)) (q (w 0x17442ee91149ea7 0x4ea61d88caea74f 0x12d246ec12111b9 0x10fc21e88b10d4e) (w 0x115c2a284b8a757 0xbcc26a8824a75b 0x37d420d84150f22 0x9847b444d59dfa)))) (q (q (q (w 0xf3c3eb90f6a75f 0x41481e50f7849a 0x2a6637e8a98a07b 0x1bac0dd906325c9) (w 0x19fc14b8c06a0c7 0x9fc4bf8f47136e 0x49ca972c6a90c9a 0xd1c449527382b2)) (q (w 0x4ec61b5828706ca 0x18cc31b85b71d3d 0x4c6c4124e7d9cfa 0x20cc0ec8c1a9d3f) (w 0x1ef480b53b380c6 0x252a9dbc5e7276b 0x8329dcc5d10bba 0xca406e53bb833a))) (q (q (w 0x48de3519236a77b 0x13823bec7cb0ef9 0x18340d542d785ae 0x138630f936a8357) (w 0x23720d3c349034d 0xafc84b48dd825a 0x30ae1278c2aa12f 0x486a7a0c5e71e81)) (q (w 0x97c97a521b8d76 0x290e2b38a42a5eb 0x47e29a1c5692685 0x188c72551f98c2e) (w 0x47d62f791f49c97 0x128a591c5e71645 0x18a481944a38d32 0x2e6e2448b9a8c53))))) (q (q (q (q (w 0x36d254ac6231529 0x1f548004db5a436 0x40ce09692eca003 0xca28ccc6eb2331) (w 0x8840a4432984aa 0x30c611b8c308293 0x4d5a5cfc69b173d 0x48441f1521b80d2)) (q (w 0x25e10b809687c7 0x124a10bcded20d1 0xdc493e4493a602 0x2cee0868b3aa0d3) (w 0x1352908c3772539 0x1a4c52d44d59bda 0x1a2c5294ded943a 0x1a4c4e1468b94b6))) (q (q (w 0x1a3c52d527d9372 0xec42b88b928d1f 0x3f041758c94a53b 0x1a3e3478a6885d7) (w 0x9fc81d8bf72659 0x26ba976c64d0956 0x116456e46cb8d96 0x1f1c3bf926e935f)) (q (w 0xc661da8318a4df 0x1d4436a82ff0cfd 0x3dde3e58f7685ff 0x4c064b3869b12e9) (w 0x66c996c0091161 0x9fc8bf5357833e 0xada8bfc64d225e 0x4b94336802d0e72)))) (q (q (q (w 0x1934897827f22fe 0xcf490c4739a5da 0xaf4693517f96f6 0x48662ce878c9a4f) (w 0x288a972c6132769 0xf0a976ca311fba 0x4dae0bd81790296 0x3cba293c52721b9)) (q (w 0x19c0318d7b1c06 0x8e444784bf26d6 0x43762de85b50b7e 0x18c3f883c32199) (w 0xd5a866d36b00ce 0xeec55453b586e6 0x1a8422f866e9553 0x19343508adea77f))) (q (q (w 0x4f06094836a95bf 0x191292ac0a324a9 0x3dea9e1c6130f7a 0x1f4c77753c58c26) (w 0x3ef608f8fbc9ddf 0x33aa358c6b11989 0x4ce2675c6152606 0x924678818d009e)) (q (w 0x20fa981c15b168e 0x18443215339a6ca 0x150c24853c78a7e 0x13043208fad0b22) (w 0x33243374fad8ea6 0x3d8a9e4c28108ce 0xdfc64353cb8792 0x1f6e3ed8af6a79b)))))) (q (q (q (q (q (w 0x33128ecc33b23b1 0x1d9c52d46bd8d7a 0x26a64d4870ea79f 0x392c32453d1821a) (w 0x4f5693383e4a7a7 0x2efa0b9c1731ac1 0x9b45fd53d786e2 0x4f6e5499094a7b3)) (q (w 0x38e29eec5e11e79 0x17542d84fb19f62 0x17445fe53df833e 0x2bf415753e18ac6) (w 0x4e529f1c27f2076 0x4f960c0917b20ea 0x280c6b186ef14f9 0x4572377c33d0f92))) (q (q (w 0x43ca501c77f033e 0x1c449ad4d638106 0x9ec64a47c18f82 0xbac5d2866d09e2) (w 0x1f246ff42eb8c9a 0x48d422d92649bff 0x88490e50f38c9a 0x1164173866aa2bb)) (q (w 0x5740ab88aa85cf 0x40cc3ad828aa4cb 0x2ac2145ccdf19e6 0x310a558c5630ba2) (w 0x4d6e2ee90339fae 0x349c57c9141150d 0x28f4308825f0c7e 0x4f940c7463f9882)))) (q (q (q (w 0x3dfc795863f0312 0x28f468c85610c22 0x40cc2f089a11882 0x2ac4535935b220a) (w 0x18fe0968a491db2 0x325c0c7865d22f5 0x358a57cc9a1025a 0x4b40c58f5f1a4a)) (q (w 0x19748bd818a992f 0x197664b89a1025a 0x4b4c06b8f171ce5 0x31c2d082db215a) (w 0x349c9a28e2f07ca 0xd9c0e8834504ce 0x13b401c80331e56 0x15840ae926508ba))) (q (q (w 0x18b40968fd71a32 0x2be432e81810c7e 0x119c6ae912c8073 0x574932845d1e56) (w 0xde49ca812d1a32 0xfc457c865d0426 0x18b44d0816913ce 0xde64e689790c7e)) (q (w 0xde453580391885 0x18fc31689a102d2 0xe40ad8c428073 0x351c015902886f3) (w 0x3fac9ed465d825a 0x34641bc818b192e 0x158471785a1268a 0x8f4096863f0c5a))))) (q (q (q (w 0x28f47eb8af90072 0x1d7c52d40399882 0x18fe122927286f3 0x29aa57cc27d24c9) (w 0x325e4e68b0b0ec6 0x6ba692d08114d5 0x70c2c981f90b56 0x62c8bd87f30726)) (q (w 0x40a41b58c41147a 0x474414f82ac8387 0x16420fcc2671a4e 0x2b8c26085fd1e52) (w 0x24749cb831d08d2 0xfc40fc88ad039e 0x574932818112f2 0x27341d18a9f068a))) (q (w 0xdac81483670386 0x29a429686b91faa 0x3b6452487750d7e 0x1dcc5668c97143a) (w 0xe46208a3d1dee 0x70e109908114d6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(11,10330428900450345598981),(23,66800826099900788803485832),(24,98967322140813),(28,1135024216233681020),(32,2150158270771006118231380328521732),(35,84627500849881825581146119),(48,84626873552489231146950663),(50,84627943571735745849860101),(54,21763099804354644795244548),(75,386578382959305066761281567924922548912145),(76,262466260059102798556430442500),(77,45199187740554295383354310704821764100),(84,981897979001675909),(87,108313439240333),(98,113260906021007),(102,702645110458204181),(103,8191345248066774179987),(112,7932757550916841644097),(121,12081062043),(122,1017931177758515355),(123,7748474768760792842387),(137,968361340858056836),(138,207993875794555023565875363844),(164,29319661219442341544402964),(169,212945636025492529259076435972),(170,5131994374424140835062396730089526),(178,117658348617879),(179,1139534413736255647),(180,8265100717857529208985),(183,17281931566742120413765248071967703065),(185,18777454991820515133793556875901542408),(201,1376313),(209,9224371956933029240979),(211,968376734893375635),(212,75566055071195379099197599),(213,16980386011),(216,116010960257179),(220,96717496956336108350971925),(221,1085497268072390852),(225,623976489928907396292986175612),(233,1035950524204638342),(236,14942245541958624911366),(241,84628312538155611974737940),(243,574474001627545014367587459225),(246,4503172834296305397174594499199121),(253,62870636590030026458628232),(255,557121078272726585324201902213),(267,8032775134194596046447699812532256),(308,6247229765882245932744864742653958),(309,32040297616812779986280454),(312,11363649243757330726917),(313,1315079681447600132),(314,1315106069726666756),(325,75264155626138957646078084),(329,11953940565911115702276),(333,1040455772629491847),(336,711654512695975969),(348,1080990367828877417),(349,32038858770779428822024222),(352,1085494518890610857),(353,864795044384989340),(354,12483674284),(356,792374714829082662683344633876),(360,960734561463297070718536327172),(362,111225344837124888237309997),(363,1207024624592855044),(364,71335183677961894102442152),(368,62870636653085369849487496),(371,70126147164360480325681288),(373,1544941851038667772241983729060698915061015881085256704148),(378,86440004095051986280595478),(383,9261337509272361509036),(384,12819341489),(387,113260906135695),(389,927846537203146886),(396,96718677547953526489161745),(404,66498041319241612252029068),(406,72845455265533977341075592),(411,132504104681649),(412,8892145892378008592529),(416,9445818439364976550033),(417,8855301950424768430248),(429,227799103071321209012989624332),(430,93091900048575592447320089),(431,8523413684433733386406),(444,138553901154425),(450,279807698175895011507852148768),(454,132504104640672),(462,8227810860160369786912),(463,124258908332187),(480,106115557081245),(481,15089819494548301324294),(484,139100905914525),(495,7084410015749225414812),(497,633897844149658647449612566684),(499,1080973868241920017),(507,9335169515514951745656),(508,106115691282591),(518,87971199090823),(519,37782916796576829731733536),(520,93391917921215851992055840),(523,2535581005434108737882547498123296),(536,9445746381771072979101),(540,262473514794756239832910438404),(542,108311694327940),(543,109411205955716),(544,116008275722372),(545,124804368744580),(547,1531277205324800073),(548,129661463572743782413180940),(552,1531279404347588613),(553,277331515718200808123054522372),(554,12027736550504854511622),(565,954875284611965060),(566,1026932878649892996),(567,1026937276696404100),(568,1026937276964839556),(573,1648378493358686254),(584,1035941177416278150),(585,4665511345333547742351526814957702),(586,1035945575865442438),(593,99136381775375726545518600),(597,8892375604550803300525),(598,1117024662406365289),(607,15053020595190753755202),(609,112709740839044),(611,113809252466820),(613,120406322233476),(614,1153045214430617760),(615,9445872508950864896200),(617,12101532537847171063878),(618,4237577169921530836801556756306684348327198752),(624,120410952949913),(625,1026935627428962436),(632,116561655931021),(634,905323041642455173),(640,2150158271677700482952799449350159),(642,13577312604388730724423),(651,131406069620886),(659,12986944723789791436832),(660,792310943992125014241544708113),(666,277323052425788736680382013444),(682,513182699754896265354874107342859243036680),(686,1080987069898621072),(687,1026937826452086931),(693,1017933924859789459),(694,19647332235249631598346260),(709,279805582297411222430007156758),(724,69823915677937124003438724),(726,108312969576589),(733,2535563671855448907461402672087084),(742,12839492374438441771036),(762,1135030266232471708),(765,36573843403009610880581664),(767,119687567288493311217205314),(769,15385147554160190070813),(772,12913148744694349021214),(780,8302025738897511932049),(788,7933032301282316247190),(789,77380144799411770892746909),(799,716156463324733575),(807,15436906723),(812,13134644792563942072388),(813,309519165776233357734605922340),(814,959366236701008005),(819,8597142120531425009812),(824,1062975420302393508),(828,1121527164670107874),(837,9298194966416557285481),(839,9298240003512342618217),(842,1080990369707925609),(853,9187519004480523280552),(856,136905372770529),(862,136905372737737),(867,5030607103040759198264794079887496),(869,1711473423597674603),(871,76171182140357687318487176),(872,139104395731133),(873,1139534415213011140),(874,16845750444),(880,37783101241484723672686624),(881,14020088501504192389180),(882,1711436584655921197),(883,13429734148748914237484),(884,307042076661112988414421516332),(887,1085494519158808745),(895,1135039063399366828),(896,2150158270771006118226982751887364),(897,1135039063399170220),(898,1135037413527748780),(900,500914421643819640010504582637496452988972),(903,11363577188362450542617),(909,9335137994716412027049),(912,9445746396616157946057),(914,9445872508401847091374),(924,5111763977345377464978630971400361),(925,132506789093553),(926,14228070484),(929,309519165960709828213360525348),(952,140754200338601),(955,122060220457095),(958,123708951240879),(967,16644751528),(972,1878056576125411401),(978,1157556511042060466),(982,77380144848951916751216816),(992,1121528813937549502),(999,16980582625),(1000,16980582593),(1004,16712081633),(1005,136905372541121),(1009,1751936540138848260),(1010,67102393472023290916814995),(1011,1769950938648330244),(1012,1787965337157812228),(1013,633901471333153050184327233708),(1014,1751958533056086060),(1015,1823994134176776196),(1016,1842008532686258180),(1018,1878034033720860692),(1019,563000536661000252),(1020,3514653),(1021,3547445),(1022,1319590975911280644),(1024,9924825742699498405954),(1025,105561236906009),(1026,3350797),(1027,3350799),(1028,3481873),(1029,76472675441731484377055377),(1030,1004420927289032734),(1031,1531277205727518788),(1034,3449113),(1036,3514649),(1037,3547417),(1040,3318043),(1041,227799103182078234648912281620),(1042,262470492037476332793191841836),(1043,3547421),(1044,3383583),(1045,3514655),(1046,3547423),(1048,3252517),(1050,3350821),(1051,1139540463197888669),(1052,30830043577577798159613956),(1053,12101532538946816909380),(1054,14352044320389790793794),(1055,1783483730447679532),(1056,14794766178158820032578),(1057,1819512527466643500),(1058,1842030525603495980),(1060,18610672720312785016853349397329739785),(1061,1753256),(1062,4612172453920146628637),(1065,1697887849401319444),(1066,3383607),(1069,3547447),(1070,309514329667054482995764502548),(1071,14942340130748496445506),(1073,307041168527758110209454997532),(1074,130857119236286),(1075,92368775725188),(1081,3547457),(1082,3252551),(1084,1040455223410417817),(1085,1878069770868924493),(1087,3006815),(1088,15053002578593220976646),(1090,12138466567739165966416),(1091,3481929),(1092,3514697),(1093,3318109),(1094,262472003637517751443241058334),(1095,14610298737421724516418),(1096,12987070831177568526416),(1097,80273342496881),(1098,76472491059855291508211846),(1099,864771401797632064),(1100,13134563722822712729673),(1101,229254349103124),(1102,563009333223923780),(1104,3514709),(1106,2109568691251538389290972765929480),(1108,2515281262251981731506388558430236),(1109,1134987379439861884),(1111,56825896815999337094086801),(1112,131951194325124),(1113,1873550777474744352),(1117,3514721),(1118,981902380337037398),(1120,1878060425221546052),(1121,633901772937315061547809603740),(1122,3481957),(1124,2292179711394690934325854790557728),(1125,4219216619733235869011128433573952),(1127,80273342496822),(1128,1035908187637710969),(1130,33551602663459632861003820),(1133,3481969),(1134,959366236432547864),(1137,1008886589873487968),(1139,106692315812000538479468600),(1140,1153027619626934417),(1144,1013427028241186973),(1145,527425932573040667241065750621),(1146,37783101322569309785497660),(1147,2531609),(1152,1134992872366907445),(1154,702640713217089569),(1159,8892362091552025682056),(1170,810731503931105337),(1173,68915450241121648733503636),(1181,981897982155882520),(1189,1117012568181407864),(1202,623997044287571273169042440361),(1213,15089819494550180372486),(1214,8449599694789079015572),(1215,70126147164364328548991125),(1216,9445818460806728720560),(1220,67),(1221,25692071995771171616587805),(1227,15436415031),(1229,1139534415213011077),(1234,105565196328985),(1235,1062977070912282788),(1236,250089580302808507378949103636),(1237,8412526031313100775445),(1238,126455917240372),(1239,1085494519158907081),(1240,76171477175644285463101496),(1242,122060489285782),(1243,623994626029937016361509421204),(1251,1315079681447600149),(1256,123710025072775),(1264,1013428127752904839),(1268,136905372786914),(1269,77380587633869427754893516),(1271,1130509071734243476),(1273,1031423831812767891),(1274,1040449724912705683),(1275,36573843258877928788131872),(1276,990910129816969369),(1277,111225787599526599590420497),(1278,72845344589573134576918664),(1279,8892344063958369771673),(1281,594280740282951134638903648413),(1283,1116972980930379896),(1284,8892362086054467592393),(1285,9445872498503692271774),(1307,257520848090832965900827885576),(1313,123709756727431),(1322,1013431976714576025),(1327,557138912068617926376648736870),(1329,15089914069593136472110),(1334,96716463916146683877253149),(1335,1535784654316535844),(1336,1080990362527146038),(1337,5132068674705623946038599567777845),(1338,2892057),(1339,99517413433477),(1340,563009333223923732),(1341,37783101282034714451451940),(1342,12953575596),(1343,3416421),(1344,34156213174255431426113604),(1345,11363577188362517651481),(1346,118210990170247),(1347,118211594543302),(1348,10367349423391681855510),(1349,3416445),(1350,14056927944257059758112),(1351,194072191795292),(1352,4612172460519766851616),(1353,122060220211335),(1354,1153052360920654022),(1355,1080989263015518262),(1356,9445872497405053116589),(1357,544759509646406076895413289100),(1358,140754468831452),(1359,118211594150041),(1360,7822108621017824526366),(1361,1013428127551529110),(1362,959382182841196677),(1363,37783101322570960462381136),(1364,11363757330148387692569),(1365,139104932954332),(1366,869282149525799048),(1367,139103724863681),(1368,1013430326977274009),(1369,9150310206077084893214),(1370,3121473),(1371,141303955292224),(1372,139104932823228),(1373,139102986444981),(1374,25691887528330433447272470),(1375,16980582632),(1376,3121461),(1377,15348127970173423058976),(1378,36572035423901214126088217),(1379,34155733495837677100400657),(1380,8191322753158112985223),(1381,1153058957990305951),(1382,141295566651456),(1383,1153058959735447742),(1384,2040049),(1385,1040455223679312073),(1386,3416405),(1387,1589826199973699657),(1388,8707894651363880632489),(1389,34155881083312061513474077),(1390,1085494519158907076),(1391,1040457422434017446),(1392,2892097),(1394,19647332235249631598247968),(1395,1878031834496139284),(1396,1040449725517078678),(1397,3449173),(1398,990909030104408265),(1399,140754468831420),(1400,999917328266346631),(1401,7674552683927042113669),(1402,139103321948317),(1403,140754200436937),(1404,623986766241118498607160549500),(1405,5866771764703841648776),(1406,106115355779241),(1407,990909029768831124),(1408,9335065917328211648672),(1409,67101249760377172994998414),(1410,11806776492014082392096),(1411,5903665252851260727429),(1412,689132662241542196),(1413,16711753897),(1414,9445872508951536042172),(1415,103366241001619),(1416,117110606307475),(1417,9445818439365111021737),(1418,968384434159108228),(1419,9445872513898734166197),(1420,1153027619291390105),(1421,120960709206164),(1422,7859249834636969386117),(1423,1139516820744904852),(1424,9445872513898734067869),(1425,139103321989277),(1426,5192923325414011220622115417260184),(1427,1044947826982305928),(1428,3416373),(1429,9445872508949925167261),(1430,18135953568264067204956180),(1431,9445872508950931841197),(1432,3136252768095167610900),(1433,25692182716769110367436820),(1434,1607840598483181641),(1435,8449599694788474675347),(1436,959379434061930643),(1437,1878047778421514265),(1438,19647258430257288647573536),(1439,29319845709414273399390228),(1440,9297843613625530097688),(1441,8892375584755768656008),(1442,176479737282616),(1443,1013428126947205273),(1444,9335052421375286984858),(1445,9445872500154973159629),(1446,139103322153148),(1447,72846562326919316090921136),(1448,9445746390018014355616),(1449,8560158544446727987336),(1450,1013429776952729733),(1451,869294244422164616),(1452,1135012122142826652),(1453,703187724824897537175839735820),(1454,8892235973167320187033),(1455,139101174210713),(1456,1715904447135522836),(1457,4612100382582213353492),(1458,4612122898381125427225),(1459,196271215050812),(1460,169882935853116),(1461,37782326334113491791937556),(1462,959379434061930644),(1463,1445688469493293076),(1464,106389641527148872808505361),(1465,905311496300576913),(1466,1157562007659642944),(1467,37782326356634788933599264),(1468,720662262310830213),(1469,1080989268317249641),(1470,8560320698775009566884),(1471,594281345004146896828609216646),(1472,549702807101422341259813699608),(1473,711652310518341665),(1474,3449161),(1475,5030552625516973389041000359534712),(1476,4361238044940164596073191516143624),(1477,140754468847838),(1478,76171182117838041390874820),(1479,12987070831177568526368),(1480,139100905971886),(1481,229256563753020),(1482,194072191664188),(1483,4612122918174146920480),(1484,623994323909329235074650570885),(1485,8560329705974398599375),(1486,32644834507269867032854596),(1487,309521583996807479463403634756),(1488,12581147876616525348872),(1489,207266331328604),(1490,1121526065091354820),(1491,8560158537849054044293),(1492,1139531116677685405),(1493,9335097462319832735945),(1494,9335097462319832735908),(1495,1139534964633067667),(1496,229254349103172),(1497,1139534965237276850),(1498,1589824000480419869),(1499,118211795796118),(1500,13023694084103609974816),(1501,240188780772618394743259725856),(1502,1080989263283986486),(1503,19647332235249631598215188),(1504,12987016787981905764384),(1505,1026930674324283446),(1506,4612122919274463854624),(1507,9445818464106941382829),(1508,27808430049848174638710804),(1509,1445724207446794300),(1510,37782916652441848634540064),(1511,1153043563350843549),(1512,12987016787982039588881),(1513,9335083936124767641736),(1514,7139982645419444634745590923362336),(1515,37783101282028116576018457),(1516,574473397570256365454703108116),(1517,37782326446708430479990809),(1518,563009333559468052),(1519,68725181423645),(1520,4612122914324849532953),(1521,208923115102300),(1522,8191196629828961018006),(1523,8855464086055177527368),(1524,1017933926738911410),(1525,4612100385330992422932),(1526,10330856755609555116052),(1527,1026930671908069430),(1528,11806713380046446723104),(1529,1531305793096949828),(1530,11363577186163292930073),(1531,1040433780048076967),(1532,9445813956108596502734),(1533,11363577185613537116185),(1534,1031445275242807497),(1535,1044961022799282245),(1536,34155733486841473699938324),(1537,99136086640987943144570948),(1538,106115557138606),(1539,103915996954781),(1540,968389382498754719),(1541,279807698323500492044639010848),(1542,34156139369260889183625233),(1543,13023869734385554604100),(1544,257520848017045989606124191776),(1545,279804977834523939713378205728),(1546,99136086627470547662479430),(1547,120410818732189),(1548,10330793705214771929108),(1549,1531279404348022804),(1550,8560320698774472466596),(1551,29319587432472643843104788),(1552,279803768724205352552310767636),(1553,7379400274594278998037),(1554,7822320286348798533641),(1555,2695449),(1556,900799097895395409),(1557,8117414155484079988869),(1558,10367362937489166041120),(1559,756683907134595081),(1560,240188175608732309326825422865),(1561,240188175866946180767973277704),(1562,9335097462319832473764),(1563,186930197864468),(1564,864776896871931929),(1565,1265562078530797588),(1566,154487088513044),(1567,1085494519158989007),(1568,16912449623),(1569,16913186940),(1570,12987070831177568067609),(1571,45640344274198570702413844),(1572,154487558414356),(1573,105564391022617),(1574,279796514173050885457527865361),(1575,11843061914494528831508),(1576,160950945523554989120541605908),(1577,1376343),(1578,140754468847806),(1579,472918787079029052231194509337),(1580,702614874425565238),(1581,86867257270295),(1582,67297846542059583611342566561849425926),(1583,122060220833942),(1584,14362673207),(1585,8560320698775009263749),(1586,160950341023751693658535149576),(1587,37783101264017566357487648),(1588,84626873647068671813681157),(1589,1711436585125814325),(1590,66498779238544706425299091),(1591,62870636653085369849487502),(1592,1031445275242299525),(1593,1387199398966394933),(1594,130856783405215),(1595,139104395731125),(1596,1927573629621936148),(1597,39881383643390443131807643919503704200),(1598,34155733486830477845659665),(1599,279805582297442755326731616278),(1600,1153060604975915181),(1601,4868332964281059952614886513688712),(1602,29319845709414272392757277),(1603,562996686424023069),(1604,8191075032088595030158),(1605,117661971939383),(1606,186926976696405),(1607,69521167673658758919274630),(1608,1711436585461653596),(1609,1711436585461260333),(1610,5111711971772587458231506138464396),(1611,138551955366012),(1612,7084252354570109820981),(1613,8302025743298779676831),(1614,1391681011582509109),(1615,8560320698774472663204),(1616,8302025743298712887456),(1617,118211795779732),(1618,96718677547953526690521113),(1619,4612194980716792684617),(1620,1711436585461653564),(1621,1896074823731028036),(1622,37782916828106975731023932),(1623,4612172464368527114300),(1624,9445818464106941358256),(1625,9445602264933125587089),(1626,6678405983748827086872),(1627,1531292598487195668),(1628,309510700675734118446720516104),(1629,1153027620096704657),(1630,8412670170691841892436),(1631,99136086640974748803276808),(1632,8264843959344669401113),(1633,954848893111279751),(1634,136905372795105),(1635,66497856833787026402869393),(1636,1022438075987951764),(1637,210471872083619435272833515537),(1638,16711950529),(1639,1040455223410835663),(1640,123709756727494),(1641,1013428127752904905),(1642,16711983305),(1643,1026924081684324520),(1644,2109568691251538281200733216997384),(1645,114854631251345926030852133),(1646,5192920848324896149781944565596316),(1647,16711999689),(1648,91819959591047),(1649,815249399827603589),(1650,131957302001805),(1651,5132063712366074191956375471661081),(1652,37783101295547712826679369),(1653,9445746393866707402911),(1654,9445818456958974943392),(1655,9445746396066401747101),(1656,87971199107205),(1657,16711999717),(1658,136905372786881),(1659,136905372786913),(1660,1139510222534189209),(1661,9445818456959444811983),(1662,9445800424966467199136),(1663,42041906555944420478323907749364359325),(1664,103366240837765),(1665,105014636109975),(1666,139104396026044),(1667,841874186793285181288087486549),(1668,1044962122310688903),(1669,959382182505652377),(1670,5213094309532466471032427897823368),(1671,140753462124734),(1672,9445804949457486725286),(1673,124807187701924),(1674,111527576292024697709862929),(1675,124806717800596),(1676,968391031027835033),(1677,1153058956312453295),(1678,9445872500153832145056),(1679,77380144857962415681773744),(1680,139103724642493),(1681,123709488152726),(1682,16913465468),(1683,1135012671898640540),(1684,14020088505352013185053),(1685,123709488251030),(1686,138553901154391),(1687,137453853196399),(1688,132506252443855),(1689,72846082459336082153635976),(1690,140754468593854),(1691,74962293115141568198664312),(1692,227806659411078104409348145160),(1693,1139534415078768788),(1694,1153039715060154527),(1695,139101174472878),(1696,6051198665896525602885),(1697,74959156763273936035553305),(1698,6653437518339196800118881595760708),(1699,959382179619610757),(1700,1134992872366907446),(1701,1085485720649588893),(1702,9298059818841827450941),(1703,1153043562075881631),(1704,9298185943824139460677),(1705,102762421323924269040902169),(1706,84627205701972247712022536),(1707,900806791725064255),(1708,5192923331761425261497770068058322),(1709,9335133490567028842706),(1711,1878069771674361916),(1712,99136086640974748669124625),(1714,1153027619291373721),(1715,106389641527147772022104089),(1716,7047444454062500708488),(1717,103366241173637),(1718,309519165702428384634584989728),(1719,16712007873),(1720,99136086640987943144554504),(1721,29319587378422851043532808),(1722,1080994217999442085),(1723,140754468716734),(1724,106115355779217),(1725,14647012062339038109700),(1726,123314603042287727034376258),(1727,138003139313814),(1728,12986944727639021322271),(1729,815247201609703581),(1730,1589839395522650204),(1731,810733705035423879),(1732,968373436358566035),(1733,9150454357554480742416),(1734,1531277205324406809),(1735,1153060607257723039),(1736,106115690315806),(1737,12986944727088862855199),(1738,84627943571735746252578835),(1739,1080994217999442092),(1740,9150589481488167305336),(1741,77380587624848482054406264),(1742,227806658968459833280643145748),(1743,67103315944335515105501319),(1744,139102650900639),(1745,120410953269398),(1746,725166955476254736),(1747,118211594469535),(1748,7674777890300112208007),(1749,990910129817165981),(1750,139102516682909),(1751,1153060609606656188),(1752,118211594543305),(1753,77380587624847383616520312),(1754,626467786025512740781800366233),(1755,76473708644076886601146488),(1756,309519165702320285048851537928),(1757,990909030104211589),(1758,9150589481488032718968),(1759,14942159953224739758086),(1760,11806208971939372064785),(1761,62870636635070971340005509),(1762,62871559003799854209179781),(1763,139103120662718),(1764,53199119357155448965939336),(1765,6383334645262242160775),(1766,12987016787981905797152),(1767,869283249304879120),(1768,999917328266420359),(1769,130869688240410236721250326),(1770,12987070831176964505632),(1771,15385147569556574478372),(1772,968387732626989206),(1773,9150553421901131186296),(1774,139104060186812),(1775,2453374650066725551208452731874227051252883464),(1776,1040453574143418569),(1777,954849988058488855),(1778,139104396099806),(1779,139104395968702),(1780,1139542110049312935),(1781,11437233557518913232918),(1782,9298194951023394496617),(1783,7708107968795103761109580081635360),(1784,14020088501504192159789),(1785,1878056576125411405),(1786,1711436584052072507),(1787,1062977070777794597),(1788,7674638256168252850309),(1789,3088665),(1790,1135029716073283614),(1791,8892375605649107067056),(1792,1153060608667033781),(1793,168797668150216573936684183442075429158916),(1794,86441664311034065799340054),(1795,154489504727096),(1796,8781695141208057897161),(1797,1085494518957662409),(1798,1080986520544739358),(1799,990910129817288852),(1800,122609975345182),(1801,108312969494662),(1802,881451090740431394915691765796),(1803,96718677547955176494858271),(1804,99135754568056224505602065),(1805,623997346814183088106639982782),(1806,990910129816895557),(1807,1040449725718405270),(1808,76170185763930494244798588),(1809,4464621025926817800248),(1810,1085495069048881318),(1811,36558191927280464109599749622318907532),(1812,8117535783463230546077),(1813,122060220710935),(1814,36573843258876829008003104),(1815,76170591758968490734878868),(1816,1139543209829376169),(1817,4219248806174810695723536633364614),(1818,72845418376549429549342860),(1819,9335079439122209964189),(1820,981902929958609095),(1821,8892371098750475092164),(1822,999917329072046230),(1823,160950945671164970507236982804),(1824,9335169515514481582200),(1825,9335115471767049961629),(1826,132506050896044),(1827,2109568691251464602314677927723016),(1828,1139541562508189855),(1829,140751918473423),(1830,41209272787183186882486129329675902996),(1831,9150670547930928717944),(1832,8412674679794329354372),(1833,139104932700348),(1834,1139543212245393585),(1835,309521583554013555853260726297),(1836,8191322758106250936466),(1837,8412697195593711812805),(1838,68916815457832183499653268),(1839,136905372786910),(1840,1153054010657570975),(1841,4612122903329531953181),(1842,37782916652445147639250976),(1843,160949132097887043033489416200),(1844,1004420928631373854),(1845,1004420927825969182),(1846,9335174029560946065580),(1847,15385724105081305604164),(1848,111225787599528250737033264),(1850,240186059361313636029634420761),(1851,12987070831177568362525),(1852,138000857333908),(1853,8154415732221512163463),(1854,479138343962291102634094280808997119688736),(1855,13134568226422340100169),(1856,240188780329855988082560630792),(1857,70126220933327874010955926),(1858,1134960438653132854),(1859,1040449725516660871),(1860,1878069770600489028),(1861,959366236432547868),(1862,869294244891959444),(1863,8560329705973257404567),(1864,959376134184804486),(1865,13577880095875534782568),(1866,968391031363379333),(1867,70126110207819738898301060),(1868,1945608371512672288),(1869,995412629462950021),(1870,8892375589155761168519),(1871,3925101313739088702876491449669232917922283552),(1872,1044949476249747589),(1873,117111143178387),(1874,1080995317645164735),(1875,9445872508401847353550),(1876,1117003217701371920),(1877,7674750867053080666247),(1878,118211661054084),(1879,1153058959735111855),(1880,139104395894989),(1881,62870636662092569238446220),(1882,53198639737299335484866695),(1883,96717644530288698296041501),(1884,7895918079571503816727),(1885,871608923411475773052359835680),(1886,13134644787616005333065),(1887,1067478469435760772),(1888,8892393620598915989680),(1889,12986944721041146249247),(1890,15347943288499343638548),(1891,14698602694),(1892,107605171312670934074556420),(1893,11437274089914821238809),(1894,12544240884268098854917),(1895,1076488417469587590),(1896,68009936612167476147945623),(1897,981886983952621719),(1898,12986944728737324933137),(1899,9445746393866841956512),(1900,2040033),(1901,136905171460325),(1902,140754200355045),(1903,1044961020786016365),(1904,16644374583),(1905,1139534415078654100),(1906,9445872513900143747292),(1907,8265136760400524206236),(1908,120960709206212),(1909,1126036810940031135),(1910,136904701182052),(1911,9335137998564702724284),(1912,77380144848956865694474416),(1913,27808430103906765410574356),(1914,1139543212447031489),(1915,2040001),(1916,12544240884268099248148),(1917,1589839395187032124),(1918,940931148534558564588303261728),(1919,9445818456959444656288),(1920,1531276106215890964),(1921,1126026915805282482),(1922,309519165813126863475016474677),(1923,2072825),(1924,120960574963845),(1925,4612122919271846379549),(1926,36574175444404036694376480),(1927,139104395731134),(1928,139104194404542),(1929,815239503753126021),(1930,57430433512784046031290513),(1931,16712081639),(1932,16980582641),(1933,16712081609),(1934,633900564601899349166224031918),(1935,111225344855152483302383633),(1936,950370032562618505),(1937,227806659411186194648897077268),(1938,1035946125218201747),(1939,12986944727638283100185),(1941,887312492832915590),(1942,5866771764703707332743),(1943,84628386334138555909193748),(1944,66498779337642041645703302),(1945,96716463893624286150385689),(1946,12544222866020157857817),(1947,1535760462040702996),(1948,1153054010657718447),(1949,9445818456959444811977),(1950,990909029500035205),(1951,1139528917520589001),(1952,9335137992517186986129),(1953,14698602646),(1954,1044962122311262409),(1955,1031427680908943508),(1956,1153058959735447774),(1957,64987400661665223802036359),(1958,118211795476633),(1959,8301958157964865118341),(1960,1153052361591742654),(1961,36573843421024009725747256),(1962,8449545644995674964101),(1963,11363577191111296720925),(1964,616566985794377865346520776836),(1965,1031445275242373253),(1966,869282149525799060),(1967,905316444102901908),(1968,1031441426750709908),(1969,9335178530960543547549),(1970,9445872513899807908013),(1971,139103590424767),(1972,9445746393866841620625),(1973,118211594543254),(1974,117112082899092),(1975,237502900961340),(1976,69521425950599287018160262),(1977,127008023134415),(1978,16712007905),(1979,8302034753246813757597),(1980,1031448024021835924),(1981,122060220809351),(1982,1080994217999245484),(1984,999917328669073543),(1985,96717644530285399425548319),(1986,122060220833927),(1987,93091900179186579986096153),(1988,1040457421494231175),(1989,8818336396986193051784),(1990,8191322758108935348359),(1991,9335137996365948010660),(1992,118211594215559),(1993,1121520017038631069),(1994,9335137999112780685444),(1995,84628386370167902683971601),(1996,9445858997602965242062),(1997,11363487116369903132692),(1998,16711983273),(1999,11363487114170745462804),(2000,8191322758109539254407),(2001,1139527817807241369),(2002,1139528917520195737),(2003,93091900341310668878880788),(2004,8892375592454497796232),(2005,8560329692229227577479),(2006,633901168695811224612172914893),(2007,1013428127148531847),(2008,557140121105158536195325821085),(2009,11806208974138932191257),(2010,1031445275242733716),(2011,8449599694788474871961),(2012,968373436022988947),(2013,1153045214430683344),(2014,120960574529683),(2015,77380144857966262831538351),(2016,138554573168781),(2017,1031441426146295955),(2018,1040457421158686884),(2019,1139534415481462938),(2020,1013430877135978650),(2021,8855473093258928529472),(2022,1153060607123661005),(2023,8781695141207319584934),(2024,8486502193434623328456),(2025,1135039063399170237),(2026,16711999657),(2027,990910129817165977),(2028,1031445275377049801),(2029,9335137994715606622356),(2030,16979255381),(2031,70126147096801536703266948),(2032,1031441426146336915),(2033,905311496300576903),(2034,139104396026076),(2035,1139534415078768836),(2036,959366238378950809),(2038,132506655170726),(2039,96718677692073663508422681),(2040,9150292209824074612856),(2041,126459138834519),(2042,815235655193903188),(2043,1040453574142902404),(2044,13422485576),(2045,1085494515534733448),(2046,42540184495352216030265569345459986601),(2047,4612172460519766794272),(2048,76473450466229845700911272),(2049,711647912471830561),(2050,123709488111775),(2051,262463237744553761983627837444),(2052,1693419987324641333),(2053,13872496541111801094197),(2054,981889732597473426),(2055,77380144848943670346965168),(2056,1013429776953188487),(2057,6641530511650326749316),(2058,25692072022796618007052313),(2059,140754468716764),(2060,67103020661321796974485639),(2061,12986944728737324982289),(2062,1013427028241260745),(2063,15385147558008480768045),(2064,131957436235919),(2065,1135012671898681519),(2066,96716463925153882997776413),(2067,1085494519158989001),(2068,116010624778388),(2069,12819202207),(2070,1031442526463664276),(2071,139104396042430),(2072,500954135271504590834185972977202096439313),(2074,1531292599292960788),(2075,12986944727637813633041),(2076,623994626140793147029368209580),(2077,1031430430090764457),(2078,84626873647067022546313224),(2079,12987016787981436035104),(2080,1130524467044843668),(2081,14905446628856175190060),(2082,8892402627796626940069),(2083,5192923331761425220952177470046368),(2084,136905372475561),(2085,37782510914146418796437524),(2086,761196308224704645),(2087,1693419987928686648),(2088,954875284611965093),(2089,9335137996365679403184),(2090,1139534415213011092),(2091,623989487689469876100127727749),(2092,118211795869846),(2093,9150490364358582894712),(2094,123314344747336099095494722),(2095,139104194666711),(2096,139104932995241),(2097,76473450461726246140805320),(2098,111225344864159682557190192),(2099,309519165702428384634585186336),(2100,3568273057008844520987282489614878585668354080),(2101,136354877866071),(2102,16644882519),(2103,13134590744420476887108),(2104,1085493418036633764),(2105,1531292598890307652),(2106,968373436425642131),(2107,10201538584),(2108,126458870366263),(2109,8301994206003068993669),(2110,106113073643544),(2111,37782916796570231319560221),(2112,16912449657),(2113,1080943081916342345),(2114,1753209),(2115,1126026915335233695),(2116,16644751480),(2117,2031830),(2118,16644243480),(2119,123159664599136),(2120,711654505246302225),(2121,8191322730618124664967),(2122,67103316016415098771914884),(2123,7121222419309793493125),(2124,8560329705974398263431),(2125,990909029500002437),(2126,8117526773515532419205),(2127,8117526774614708363397),(2128,584377824689863854081204355269),(2129,990898029215531060),(2130,8707903660214080315556),(2131,1071984270166999175),(2132,8523395679382683246727),(2133,84626873547985631385362440),(2135,139102583947432),(2136,1062977070778040357),(2137,968391028141875336),(2138,5071152112789361026919940131823750),(2139,60149852492600162332508294),(2140,29231426687488808817556849196952186265974580961305),(2141,96717644530288698027540505),(2142,1711436585126027349),(2143,9335083938325132976273),(2144,68916889244808478203641988),(2145,15384967396431199903769),(2146,15384967399180247408665),(2147,959372834039341206),(2148,139100368904339),(2149,1035941177416278159),(2150,8296198800007900205062366265868313),(2151,8302003224201131188381),(2152,8302034753246343700625),(2153,1711436585126060123),(2154,1711436585125765173),(2155,96718234826099057001693229),(2156,96718677764131257546375213),(2157,111225344864159682288812109),(2158,3122248623636637641182137018831449457473019929),(2159,274854728760860953956114251806),(2160,4103490942106211058262652449132422841909133342),(2161,12101951378661038481481),(2162,959377231817392261),(2163,1585388571379499040),(2164,14647097636781151133702),(2165,139103322169534),(2166,13577884560991651110985),(2167,77380587593330983257538729),(2168,111225344855152482161532945),(2169,41875550220003728541439025120984596648),(2170,1711436585125814331),(2171,1139534413736353951),(2172,59847953106111429574983815),(2173,9335137994714801275044),(2174,14610298723676822274079),(2175,1139537714419056815),(2176,119860593524790),(2177,626467786025566774630070681732),(2179,1035947774888738918),(2180,9445804949459097403558),(2181,106115691421877),(2182,1153027619627016352),(2183,1153027620096802976),(2184,1153027620096778400),(2185,1085493419445690537),(2186,119860593524904),(2187,139101174309024),(2188,139103321989273),(2189,684593876228808725),(2190,810731501515096085),(2191,59243416400319521383055493),(2192,14020088505352482988085),(2193,14905446628856040955950),(2194,9445872498502953894036),(2195,725163654659670032),(2196,83571004416057),(2197,65894057934701073666195510),(2199,1040457421158785193),(2200,1884247),(2201,52896740328292604724740232),(2202,1139548160047956161),(2203,53199193144132843315757192),(2204,139103321833629),(2205,594281345077933879172640866501),(2206,17614238568165740544017971682778382365),(2207,17614096554156082120668585983861948447),(2208,1153058958460182727),(2209,9445858992104333172870),(2210,981897982155915292),(2211,8449514115399096279176),(2212,9335178522163913654445),(2213,139102986444957),(2214,77380144799411771899764896),(2215,126454038732824),(2216,9150287705672744869909),(2217,76171182104311845520310405),(2218,5111761501465224958596606862622853),(2219,5829873772402676318229),(2220,309519165702374330993159118865),(2221,137451705065567),(2222,299612925157292575807024316436),(2223,56825896815999337094086789),(2224,140754200354985),(2225,9335097462319832473769),(2226,8892375605650314879142),(2227,9150598491985956544632),(2228,9150598490336890331256),(2229,9150598493085333971064),(2230,227806659300505728557372325908),(2231,9335178533710396661980),(2232,9335137994716478775460),(2233,7121298999746992775313),(2234,2031703),(2235,2535581005434108737882547497992209),(2236,1121523315976298665),(2237,9297920205609078169724),(2238,309519165813126866224131129412),(2239,8412616123651780976745),(2240,815247201072816281),(2241,3023169),(2242,131956831289431),(2243,309514329408669435185888149524),(2244,6678392464703473762332),(2245,1013431426018943123),(2246,18777576763039185704515063686598361120),(2247,1531270603892400133),(2248,279796514173059892656782622737),(2249,96718234826099056733184032),(2250,1126021966526398639),(2251,5111761501465225093730987721425028),(2252,626470506182461403437137985705),(2253,2292169798806289161905283971317777),(2254,139103724904655),(2255,9445872502354197520543),(2256,99517816225964),(2257,8265145769249046364316),(2258,70126147101307335890870441),(2259,136905304703072),(2260,9335183037310157815977),(2261,84627500849874128328622087),(2262,70126184003803232857030790),(2263,619042563678369192688057835670),(2264,126458870366295),(2265,240188175866986728559863005216),(2266,12581062299976127127581),(2267,126455716831366),(2268,37782916742518789185642525),(2269,12987016787981905371153),(2270,2150098845719631791801134525636612),(2271,9445818456958840709280),(2272,9335169481973605072968),(2273,1116958682111189017),(2274,227807264501285313114462691348),(2275,66196547657539709675143308),(2276,1153027618821611673),(2277,309519165702428384635390599200),(2278,111225344864159682556985361),(2279,96718234970215894479208465),(2280,102266461036689),(2281,9335169517714511872120),(2282,702645111263600673),(2283,707149264069992584),(2284,8560194579840548241553),(2285,633901773527511779514533093430),(2286,9150666049822886010953),(2287,837764099362381959),(2288,9150287688079015387221),(2289,8560320698774204096645),(2290,96718677547953526690521105),(2291,1153060608063275196),(2292,8560329705972452130985),(2293,1040457421494231173),(2294,71636566447463096423882820),(2295,1085497268072390820),(2296,9445872513899338244253),(2297,139104932864193),(2298,9445872489157440684189),(2299,8194885795656482901275589967519776),(2300,1121523315909484751),(2301,1004404982089474194),(2302,16980435031),(2303,84627500890423567606513681),(2304,12544276920213017632788),(2305,1139540463332327612),(2306,1013429776953188485),(2307,84627205701971148200394772),(2308,67103463518288104782012566),(2309,137452846440607),(2310,136904701681871),(2311,702608274738290709),(2312,3568500366793346693032449944603238202729480198),(2313,16980582505),(2314,136354877866039),(2315,15089945617330784911409),(2316,1711436584253612092),(2317,2292169798806215334382848591446033),(2318,36573843218329037118291988),(2319,8412417925680926089244),(2320,1035953272043544681),(2321,124809201172684),(2322,37782510824072227158482973),(2323,13023653535211940134932),(2324,240188780329855988082560647188),(2325,120960574595205),(2326,8560320698775479427205),(2327,36573843218329037118275592),(2328,2292174757820739162940198124306436),(2329,66498779238544706290983045),(2330,1040457422299799716),(2331,1040457422299537541),(2332,1000348642941700096957031497748),(2333,1961803823506102849459480448224586518935529353112981749766),(2334,74961259836229473207877752),(2335,1031444175731146949),(2336,564567156877952006079993413780),(2337,1116998264529788953),(2338,36573843402994766265679897),(2339,84627500890423567606530065),(2340,75566055071188231870718099),(2341,1139541011611467950),(2342,299615645240548861401681559577),(2343,564563529583925776382690467982),(2344,756683909819277361),(2345,69823804943402543954854023),(2346,61964864567030738534408327),(2347,1076480171736342663),(2348,136904701640800),(2349,139102919499972),(2350,1315106069726666765),(2351,16107118704),(2352,9150485859658302169097),(2353,7674638247921714298889),(2354,9298127371192272715900),(2355,105565935476894),(2356,67102725648525156399890567),(2357,1044949476249731207),(2358,12986944719391476154397),(2359,132506655138011),(2360,8194885795656482901274490455908384),(2362,8194885795656482901272291365355549),(2363,3568273057008844520987282489614879135558271005),(2364,8449568166842304110745),(2365,8855473069064907989020),(2366,1035937873579024438),(2367,36573843258877928318148633),(2368,123615100264518088329838596),(2369,15089733919008555704326),(2370,69218862422775455957721223),(2371,8449626716386238996644),(2372,13134568226422339477509),(2373,1080973869852729398),(2374,1044961022799651021),(2375,594281345004146902877802709192),(2376,8855337961076086874140),(2377,8043730788922128744582),(2378,8486403077402872586264),(2379,693306874489548243302999048212),(2380,574473397349116151990498689177),(2381,1085487370991116421),(2382,126035128763687424691183637),(2383,8264902537481343279200),(2384,72241877799447149084442760),(2385,33853833920188962826453008),(2386,15385147562959034818633),(2387,9298167940976408625307),(2388,123709488251078),(2389,122060220833990),(2390,84627943571747291191779350),(2391,633900866870040557794079686810),(2392,12986944728737795022865),(2393,309519165702428374188352077853),(2394,9335133491666540486862),(2395,8781690632659889864870),(2396,8486484173537817460935),(2397,11843318662559812943920),(2398,83571004350517),(2399,126458199482454),(2400,1153060607929049303),(2401,16644882552),(2402,68010305569537258440245382),(2403,711652314142883973),(2404,106691098164737344025075717),(2405,8707894644217054830756),(2406,1044962122311327951),(2407,126458870571104),(2408,139104060407996),(2409,122060220711091),(2410,999917324575228036),(2411,959382182840967301),(2412,139102583947318),(2413,1121523316177797284),(2414,66498041305731363125756044),(2415,257520848090801439051752808456),(2416,76171182117838041390588037),(2417,5030607094577097779253734966329480),(2418,139103322210519),(2419,80273342496889),(2420,299612925157333125248449970207),(2421,299615645240557868600936300575),(2422,1139536064413335652),(2423,160950341060676718548687773716),(2424,1035942826683719814),(2425,12986944727638283509791),(2426,1013428127618572441),(2427,74962256325242260932788414),(2428,240188176051521727687334985745),(2429,1711436585126076507),(2430,208923115102268),(2431,123709488275606),(2432,8855337962175598501918),(2433,8302003220352303620249),(2434,80273342496871),(2435,9445746396066402181280),(2436,96718234826097957221376017),(2437,1013428127954018461),(2438,6247705145133938882280969606701100),(2439,959370086871089305),(2440,67132504467730586002929613904114278432),(2441,14499438108649850052614),(2442,70427788251393435224154260),(2443,9187239747764360495252),(2444,1961803823506102849459480448224586518935529353112981790726),(2445,12987070831176427577376),(2446,574473397090807682966138028164),(2447,7637744768020833730696),(2448,62569032400989367489888392),(2449,215419702752330945951726510088),(2450,37781330218940710730891296),(2451,123709756727446),(2452,69219231389185426411004063),(2453,122406174444903459155132420),(2454,8855419053362740609158),(2455,986405430476644500),(2456,8302034749398522790045),(2457,120960574726291),(2458,8855504620655411175605),(2459,896314743211597958),(2460,2150116177182228783602249391816713),(2461,138555177099388),(2462,76168562355878614787047548),(2463,8892375605650248040624),(2464,77380144817418472820965545),(2465,118210788794515),(2466,1135030266232430748),(2467,8855446084306689687696),(2468,131402243891334),(2469,77379554490082915784056983),(2470,8043748805519661932694),(2471,10367430497531830239240),(2472,1040453574142976132),(2473,17614096554156082378927485722017472516),(2474,4624916815565301466788300848291972),(2475,72543150154257864512987270),(2476,4612194980717128228937),(2478,72846304058987637320040653),(2479,16644472884),(2480,8523427206779434082451),(2481,8449599695888791535749),(2482,14647043593583743614985),(2483,1878069771674361948),(2484,1126032413497737409),(2485,8296198800007641905608786759065608),(2486,623994323614149801949261340872),(2487,1153060608197386433),(2488,139103590539457),(2489,15975173132047370936345),(2490,139104395911375),(2491,1040457422433755271),(2492,968391027940466823),(2493,309519165776233364882236907537),(2494,17614238573113873849913672600012554271),(2495,999917329071644804),(2496,122060556394709),(2497,12986944720490987782175),(2498,139104395968732),(2499,105015240130715),(2500,1139537714687090857),(2501,1878056575655550996),(2502,571997214854618546194724626564),(2503,8302003215951438479494),(2504,7895909108658213396501),(2505,14647012049144898576388),(2507,59244043621148172366184581),(2508,1080963426908545158),(2509,1139528367697231896),(2510,8264852992934283845665),(2511,71335183677961896652873934),(2512,1139547059529613432),(2513,37222603098597377750967094208105644168),(2514,8080633278769633886343),(2515,1013431426489106600),(2516,37782916828106974120386613),(2517,8523301065852391047300),(2518,8892375595753301155976),(2519,9445746393866841890961),(2520,8449455562004655816817),(2521,841887784256970507512711421961),(2522,11363464595622852763668),(2523,139103322226845),(2524,9150598491986426708088),(2525,67102393593621030745907342),(2526,4462645154196284682130860201312392),(2527,8523427210626784854149),(2528,846776246755074181),(2529,1139534415548571808),(2530,123709488251015),(2531,8302025743298712567953),(2532,70126147137343278460076165),(2533,9335178530960543432861),(2534,4612231000715906424861),(2535,138553901154359),(2536,30528513220557679123406873),(2537,9445746397715669573792),(2538,76169411045737387634442396),(2539,19647332235249081842401300),(2540,11363937490076535529497),(2542,1013427027636887685),(2543,75566165760667020611018909),(2544,1031448024424554697),(2545,8560320680630919962790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721270,get4 s2721270 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721270 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x310451e8af9262d 0x4cf20fcd08114d6 0x7e41b381c3068e 0x29a46a88c208387) (w 0x292435f86b90b82 0xe45168ed90eea 0x257407c8c97143a 0x84c69281c3024a)) (q (w 0x464932917b031a 0x310451e81c30252 0x70e0ae8fe28073 0x7e60ab85691a55) (w 0x38a201cc0391341 0x120425b43938bda 0xe8c136874288d3 0x1b641b283670b57))) (q (q (w 0x1d0e1e188808d7f 0x1fce29982250c71 0x22ec317915b0e65 0x18be47588db11da) (w 0x3752440c25b16e5 0x118c2c348ad8472 0x2be60ec857495c7 0x12e25b9c1d91085)) (q (w 0x89c7ff4c97810a 0x3c5c2488ec69abb 0x2ffc2b94d638992 0x85c98891929ce7) (w 0x3fc03193650fde 0x206c5458f2f02f2 0x2f0445f88b510e6 0x4dfc7284f2986ee)))) (q (q (q (w 0x3f544d64f7f8ac2 0x22485b49a39346 0x268c4c14089890a 0x3f7c0158b7c9307) (w 0xedc95949a38eae 0x171c8d949ad8466 0x149a7f1c233076e 0xfbc85d4feb916a)) (q (w 0x3ca46bd883f062e 0x22fc43986e12592 0x2f0445a8a8b1bea 0x21ec7f54df58472) (w 0x147c23a8c109e53 0x413c6fd924688eb 0x171c7934c11924a 0x1eda793c52d1bf7))) (q (q (w 0xf0a33dc5990cf6 0x4d940bd8179028a 0x4e0c6ca84bf111e 0x18e21e1cd930a4e) (w 0x15944be4feb89aa 0x3ffe1f787ec92fb 0x4372819c6a121e5 0x1f248e450ad9d76)) (q (w 0xf0e11083c2a16f 0x43760ad84010c51 0x4d02879c04d053d 0x52c8d551058a92) (w 0x186c1219330a25b 0x2fe62648bf88c37 0x432a4c1c98326bd 0x343460250cb8a2a))))) (q (q (q (q (w 0x155c28590189a1b 0x1bc06d80d309d6 0x4641b244eb8172 0x335c19b450b868e) (w 0xcde19e83cf1caa 0x45321c6c38d1305 0x43c7d34cd78c2e 0x301660289829f4f)) (q (w 0x40662e9877b22dd 0x3ff281dd03b1305 0x10441ab4ffd8a9e 0x260a208c10f075e) (w 0x185c45e514d879e 0x484710515b8c1a 0x290c4f0800c9c43 0x45be247835e93c3))) (q (q (w 0x12ae326869d0955 0x28b234ec77f0f65 0x1f4c5a5517b8b82 0x433c60b8b549697) (w 0xf04194913696ab 0x71c78a83c08653 0x2ee46b34f15847e 0xf025dcc3770472)) (q (w 0xfe49dd43fd87fa 0x413a6bccd79066a 0x188c6cc51938706 0x266c08d88b09b33) (w 0x2b8a8d5c5611a76 0x57474351b38bba 0x27be4f78982a393 0x268429686d90e5d)))) (q (q (q (w 0x3212397c99d132a 0x41244c652658b7e 0x4ace30e8bf8a4e7 0x4c46098811f1161) (w 0x412a98bc33b056d 0x189c775504b821a 0x4cc61108d9c9dd7 0x40f299ec37316c5)) (q (w 0xa7a81ecaa911ee 0x4348c34305860a 0x1f6e3ed9272a683 0x28644ce86c31add) (w 0x183c9ef47db8fb6 0x35be0af8c5e8c1f 0x22c479e8c091d35 0x30262b08dd11ade))) (q (q (w 0x1dfc30e81a31629 0x9642f086449adf 0x1f6c3b18a669ba3 0x114e26d84528fb7) (w 0x3e9c1dd85cb16d1 0x2bfe2ee8afe89b7 0x13d483a81c31161 0x3e9e20688b089eb)) (q (w 0x328a240c481095d 0x55c7af52739e56 0x35d41b5535b8232 0xf3e1e78ddd1576) (w 0x27226bacf431c5d 0x13cc38247db8fb6 0x1c8495585f88e0b 0x1b5c53c45f98c22)))))) (q (q (q (q (q (w 0x132423e85f88e43 0x1d8495f45f98982 0x38ee23f8e3aa57f 0x4d7e32485a10c95) (w 0x37da429c10d10a5 0x12fa6fbc6d7088a 0xe045b253958c02 0x4f6e01c8940a777)) (q (w 0x253a9e0c2832781 0x28c29efc5bf0b8e 0x3a3c74353e58ec2 0x2f844d953e7891e) (w 0x4fae32689e8a7d3 0x1dc29f6cbe1124d 0x4aec20d53ef8f8a 0x2a0e1d28a82a577))) (q (q (w 0x2e922b5c56b001d 0x48b45cc846709e6 0x28a25ccc69f0c9a 0x155a9f8ca6917c2) (w 0x4fc449e53f38a1a 0x48263109208a7e3 0x2922232c4650011 0x313c85d4a499db2)) (q (w 0x31b44494c4f86fa 0x8e483353f5a466 0x1f148b053f78762 0x111446088b4a7f3) (w 0x15842fe857f0c6e 0x206c5f653fba702 0x44745f7857697db 0x3cf47de8892a23b)))) (q (q (q (w 0x1c742448a94a7fb 0x50062a5864aa7ff 0x3a1a61ecc3d02f5 0x3f544c2540382c2) (w 0x228447e878aa80b 0xed442254079836 0x501e36c9406908b 0x50264a78fdd12a1)) (q (w 0x502e24486250b31 0x472aa06c9ad1289 0x4d644c651cb8b7e 0xcc96e540f99be) (w 0x27a43888d0ea5bb 0x504674d8f089a1f 0x1c4e38984890d05 0x4582a09c7692809))) (q (q (w 0x4a9c0ea51618fba 0x4341d89406a54f 0x2e1445d90aca80f 0x238446c88df1036) (w 0x4ce246cc2391312 0x3cbc0bd83ef0282 0xeb4439881b0832 0x1cc495d88e1074a)) (q (w 0x237e11c852d1312 0x1a5c59f88d90e55 0x42b611c852d0896 0x11143fd93d925b5) (w 0x486a99ccb3f117e 0x4841b453d9828e 0x1bc2205415868e 0xabaa0bc187160e))))) (q (q (q (q (w 0x3972a0cc2970646 0x4cc746541b999e 0x50447284e8d9306 0x2474d8ae2a83b) (w 0x77c0fb81dc95c7 0x37ba055c5eb0156 0x204c40c8a8b10e2 0x495c25b41f7876a)) (q (w 0x4d426f7c4b50d06 0x193497052578c4e 0x2b5e56b9036a6a3 0x19faa0fc6ad1ee9) (w 0x4a865fb82c52542 0x5012a10c15d1161 0x3f54491542398c2 0x3d4638e8f50a84b))) (q (q (w 0x1d6c7fb81291255 0x1c7428491089257 0x509ea108ff6a213 0x10f2a14ced924b1) (w 0x3ba4784811b2392 0x260aa15c5611636 0x4e8c0c75273a4e6 0x1401980c70aae)) (q (w 0x50746a38d270686 0xa2c7a684ed1ee6 0x50ac2b0812d262a 0x33cca14862d1faa) (w 0x55c7fb428b8eea 0x3f544c34343a84e 0x37660ad8dd89a8f 0xf3483a8d011f4d)))) (q (q (q (w 0x2d5e1288b57024a 0x32ca7d3cfd51321 0x3f544ce4cb3a216 0x32ce6598cbaa217) (w 0x4c526a3cef71a8d 0xf3409983650eb6 0x122431292aaa62b 0x389e71381dea747)) (q (w 0xb62997c563265d 0x46843d242d985be 0x327c96d51a18e3e 0xd961b28982993f) (w 0x21ac3368b2918e5 0x30a4398841b0dae 0x508a639c19324a2 0x336c6eb54279faa))) (q (q (w 0x336e2df86d91516 0x494789840d01c1 0x3f544af440da0ea 0x50be92b9426a85b) (w 0x84c7ea8b071289 0x2424a148d470466 0x509c7ea815b285e 0x248c6a394290476)) (q (w 0x1d5c6d354319faa 0x509c7ea86ab0906 0x369ea18942c8d57 0x33cc54f86271255) (w 0x24aea13815b1faa 0x2efc20b89ab1445 0x1edc92893df07d2 0x33c433b8245047a))))))) (q (q (q (q (q (q (w 0x50a47ea81930eea 0x3d344c18d470762 0x189c2cb8a9f0ea6 0x31ca20bd42702b6) (w 0x61c427824511b6 0x9b401a802b06aa 0x3b6c232870725b6 0x165c24484170d3e)) (q (w 0x64c54f86270eae 0x56c27094291faa 0x260c6a383b1284e 0x1aac495910b285e) (w 0xa2e1458d18882f 0x248c6d384172859 0x50ac51144179faa 0x1e3465485b30b7e))) (q (q (w 0x21ac545942519e6 0x64c4c183b1082a 0x50141f894271faa 0x50a46a38417044e) (w 0x509c66f828a882f 0x263c3c28d470812 0x3f5449184171faa 0x105e7ea8eec8517)) (q (w 0x105ca148fd5281d 0x3c5c7ea899d0516 0x2a6a145cf072676 0x1ee480b44178bde) (w 0x93c206898289c3 0x19de1198c1e881b 0x83605e84050419 0x8346c18c07115d)))) (q (q (q (w 0x360a355c11d0336 0x75610681d50142 0x3ae2427d2051d41 0x15c6f748af829e) (w 0x3f54433492b8096 0x4d4915902890cf 0x219e99988671b76 0x26344ca940d1339)) (q (w 0x26ae4c989871342 0x4aac7c887a90d09 0x219c3b994270ac2 0x26ae78389aa9537) (w 0x4cc3528fd50f8a 0x1454d87571ca2 0x1dd43b9869f10ce 0x219c2478c609537))) (q (q (w 0x219ea028fd51536 0x219c54dc69f1ee9 0x31862478682983f 0x13048fc8f092181) (w 0x3dfa639cc1f10ce 0x219c60f8fa70c26 0x396a6a3d4050ed2 0x4d42b185872366)) (q (w 0x219c6398d471b76 0x219e4c18cdf183e 0x146c05d80c304c5 0xb7405840c38c92) (w 0x101a058c0db01aa 0x143c14d80570412 0x40343a8863d2212 0x3d443d780c30736))))) (q (q (q (q (w 0xa2c0b5848d13a2 0x2ddc4c340c38e3a 0x44243428b510426 0xda41d18d27053a) (w 0x199c1f487510eaa 0x47e47a887af0b06 0x1dbc3168a490326 0x22c409a8fd50e3a)) (q (w 0x185c67b8edd0abe 0x17742e885b30186 0x3b742af85df0bc2 0x3499640c38f86) (w 0x3b742af80c304c7 0x17742e88cf70f86 0x3f544c980c3999a 0x32441168a8c8537))) (q (q (w 0x26344ca899d128a 0x33cc3ba93150536 0xa2c67a87d11342 0x26aa14dc5b31faa) (w 0x219c14d80c31faa 0x1dd43528cf319be 0x483491f40c39306 0xa6e326869f171a)) (q (w 0x4aac7288625258d 0x508c2b084891ed6 0x3c5c14d855f04c6 0x17b409985d90bd6) (w 0xa2c0b588670186 0x30e66f89831faa 0x26544d093591339 0x264c14dc98d131e)))) (q (q (q (w 0x3c1c14d429d9faa 0x3f540618cdf1326 0x1c7c78e42dd8d3e 0x1754131439b8f6a) (w 0x98a246c5e52316 0x95ca004263801e 0x33bc7b482628c2f 0xb7231ec2570c2e)) (q (w 0x141424e42dd9db2 0x1a1646b88830a42 0x264c352c5bf1be9 0x267485789a11eea) (w 0x26644c3898d131e 0x50141458c4b1312 0xb747ea80c319be 0x26667ea898c90cf))) (q (q (w 0x4b6a4d5ce8f0b2d 0x3d0c7fb828708ca 0x420c24f49d1a41a 0x8e40bc8817110e) (w 0x7ec4c38c2f1326 0x3f0416f8445005a 0x19b496d92d502c6 0x46843d28285068e)) (q (w 0x11cc247813d0b1a 0x4a3c3d489ab13a2 0x5ac3e1920d0cf2 0x1dbc7ea828b1896) (w 0x26520fdc64d1332 0x264a2c6c99d0d2e 0x219c0fd829b1eea 0x3f5466f80c305ba)))))) (q (q (q (q (q (w 0x7ee16e8abf1306 0x1f7467987d10539 0x30c66f81fb0ee6 0x51c6aa40c39e2e) (w 0x1a7c3268c9e83f7 0xa769c58ec48537 0x2e2a16ed41f1321 0x24623e8c71d0c46)) (q (w 0x262435243e787ce 0x110c14c8c608d4b 0x4a4a433c6ad0cf2 0x3e453c4999801a) (w 0xbc417e918c9357 0x27469fc899085fb 0x1a7c32690a11749 0x176c2f78262951b))) (q (q (w 0x43429692f8957f 0x2d464ea89e3121a 0x19c63488f704e1 0x4341d289a8983f) (w 0x307e0848c1e9353 0x98a625c3a5177d 0x2abc630c5d70bd2 0x327e2fe8c5e98e7)) (q (w 0x4a5a67bcc2502f1 0x98a6a3c5b31892 0xd242b54d559d8e 0x150e2a182628ad7) (w 0x2d92371c5c30dc5 0x30ca028da786e6 0x126431c4dbb8516 0x228445d817b0af6)))) (q (q (q (w 0x501406183731032 0x3c1c66f8a1d0516 0x247435693168933 0xa2c02f80691342) (w 0x37be7838cdf143a 0x35cc22292db1aa1 0x2fec4f3826d1bde 0x170424c88511eae)) (q (w 0xdcc1168dbb145a 0x41466f8f07280a 0x321a24cc0c30516 0xa2ca0280c306e6) (w 0x2884a0f898e9bdf 0x3c1c24c8a491bde 0x37be8b0898e8933 0x17442ee923f1cb5))) (q (q (w 0x4aac62f93811da2 0x184c2b08ccf19be 0x3a3e24c82dd1beb 0x1fec47f83bb1951) (w 0xdcc7838a491552 0x3a8614594050186 0x1f144b68a6d13b1 0x28fc5cc8edd24ae)) (q (w 0xeec78b8a451d42 0x29245548b2910d6 0x501406183731e0e 0x12647478a2f0516) (w 0x317c07880e08933 0x1e943d48ab71f0a 0x19345cc8edb1dba 0x38639385611e0e))))) (q (q (q (q (w 0x12647838dbb2675 0x394408f88668933 0x58a433c56119be 0x14a088f6b2746) (w 0x1584145816b000e 0x219c3d4876e956f 0x3dfc4d088678d5a 0x2e6655b8f0719be)) (q (w 0x2e6478b80e114d1 0xd243d240e19e0e 0xa721a4cedb0c9a 0xc5c4d4883f1af6) (w 0x2cfc36e88d920ca 0x29a42968697215a 0x31d48e882b6853b 0x51c48e89791bfa))) (q (q (w 0x5ec0ba91ff00be 0x2ccc451826d1036 0x1ab46a8810d1836 0x337c50e8a531342) (w 0xa2ca0280c306e6 0x1b7614582391e0e 0x1b7438387110539 0x26244f38239183e)) (q (w 0x2874532940506e6 0x294c061828b021a 0xa7666f8f071aa2 0x1b7678393f91341) (w 0x3847838a2d053a 0xf0416c8432853b 0x1c7c31384011a9e 0xc5c46f42d98f8a)))) (q (q (q (w 0xdcc4c488250dd2 0xb1246cc3ad074a 0x9ec2b48d4f0692 0x1a7c5d2866d1c26) (w 0xd26326917926ee 0x370c16286fb232d 0xc7448e823f17ca 0xd2436b88df0626)) (q (w 0x4f40a389791bfa 0x4a3c4d09179021a 0x50140618373241a 0x3b6c3838a690516) (w 0x193450e8a65145a 0x1b744f393eb19be 0xa7434f80e11e0e 0x4d5c4bc43498c5a))) (q (q (w 0x2364278938303ba 0x16d44bf92db0536 0x40fc13683a30b66 0x22fc5fd870f1ace) (w 0x5d4409881b1652 0x26849bb920d0692 0x279c11c93eb14d2 0x1a7c76d87070dba)) (q (w 0x43414e86510c9a 0x29944ae80e1145a 0x50140618373143a 0x38666f8f070516) (w 0xb416f88cb16a1 0x2a343818445000e 0x30c1458965232e 0x193466f89d31e0e)))))))) (q (q (q (q (q (q (q (w 0x57c5f2429d8d3e 0x4d0445882c50426 0xa7414d828104f6 0x15bca02837326ee) (w 0x4a3c76d871f0b7e 0x1a7c66f864d241a 0x2f8440689630c5a 0x37521a4c0c30516)) (q (w 0x8841a446dda44e 0x50141b989870dba 0x274c2968727021a 0x337c061828b17c2) (w 0x47a43138be48693 0x4a3c14e829b04f6 0x193476d82130e3a 0x261c316869f19be))) (q (q (w 0x375214ec7270ade 0x51c4b1829d2672 0x50142968349027a 0x337c4e985bf021a) (w 0xa76061828b17c2 0x193414e89e913c5 0xa76061828b17c2 0x26241e1880d1cbd)) (q (w 0x22d440d89df06e6 0x274c77c88a315aa 0x16fc0868cdf17c2 0xd2606194050516) (w 0x276c1a4935913c5 0x2f844e98949053a 0x38466f80c30516 0x3dfc4338986853b)))) (q (q (q (w 0x25246798cdf156e 0x3a1a4c29d13aa 0x219e2d48fbd0bd6 0x232e43387111161) (w 0x45149cf84f31dd1 0x232c00885a9247e 0x19342b092371736 0xd522d4d3770d3e)) (q (w 0x237e1d888d9993a 0x25960bc80fd26c9 0x32a447f881b1e5e 0x237c137883f1af6) (w 0xfbc3e08a290db2 0xec44c483e907d6 0x28341b98239183e 0xa2c0618cdf144e))) (q (q (w 0x11c1b747c1a80a 0x12fc44787f11af6 0x1e3432b85b71d76 0x289c4c48e650dc6) (w 0x4c9466f8a0d183e 0xec41b98bbf01fa 0x21a442a94050472 0x20545c2886b1516)) (q (w 0x3fbc43888bb10da 0x3992371c0c30516 0xdcc99286e30caa 0xec41458239280a) (w 0x1ab43e046e38186 0x1ab6511898f0dc6 0x25d4371cab724ad 0x4fea3e0cf1712b2))))) (q (q (q (q (w 0x1a5c36c93f70b66 0x14b414580c30472 0x25bc3718954930f 0x25343718d569343) (w 0xfc43e089a1130e 0x1b8e0708cdf280a 0x38bc36c8d6312b1 0x1455b879112aa)) (q (w 0x2a2c58d8e510b66 0x3fbc5df886b01f2 0x33cc35685610dc6 0xa741a482390762) (w 0x3c1c145940506e6 0x1264070862d19be 0x33d44ce429d8186 0x88491443499faa))) (q (q (w 0x4f44c6852d12be 0x1ab61b994031d0e 0x1ab4458811f1289 0x3dfc72885fd01f2) (w 0x30c66f828b280a 0x2adc4a246ad8ac2 0x3f5467a83490d5a 0xd243e28edc8693)) (q (w 0x1ab69fc89948693 0x1a46e78da51285 0x84c0ba817b028e 0x1f1488846e38812) (w 0xc4c383872e8f83 0x343c21987b50b1a 0x1f1478384010c4e 0x884791472f8f82)))) (q (q (q (w 0x1f04397895f028e 0x236c9da83a30dc6 0x228c44f881b0ff6 0x4342df844b1df2) (w 0x384a0280c306e6 0x263a356c6ad0516 0x1ab61a486ad27f2 0x1ab4371d3f91319)) (q (w 0xd3416c46ad99be 0x90434f864d0186 0x51c11086dc85b3 0x267416c852d12be) (w 0x50141b993f9128a 0x4343568edb01c2 0x1dc2070c0c30516 0x1024070898f16ea))) (q (q (w 0x19344f486ad0692 0x337c14e86e30d5a 0x45844c640e18932 0x133214eccdf1422) (w 0x391a16cd3af1a8e 0x15240a3821d0b1a 0x257c61789090a3a 0x179467586170c96)) (q (w 0xd264ca844b06e6 0x18442448e2b05b1 0x9646778349222a 0x43466f940506e6) (w 0x25143ee828b0186 0xa769fc829d1326 0x3b7216cd3f91325 0xa7416c83498fba)))))) (q (q (q (q (q (w 0x2e6c43388e2853b 0x158455b8fd527ce 0x1a7c1a48a2112a6 0x192a16cc29d0c9a) (w 0x17844788ab709c6 0x9646f78cdf0ac2 0x37d44a743498fba 0xa7416c92590692)) (q (w 0x501c78b8958853b 0x25244aa8df5129e 0x30c66f828b129a 0x244c46d89fa85b3) (w 0x21bc5068a231452 0xd261d88415202a 0x2434225869727b1 0x276c4ea89e312c6))) (q (q (w 0xfa4109834913a6 0xe6c7c986450c7a 0x184c9ff8f17091a 0x501406183730f86) (w 0xa7416c8cdf0516 0xb666fa8f071492 0x284414593d12809 0x30c1d88a3f19be)) (q (w 0x4bba1a4cf071492 0x495c07c896d043e 0x28842b08ab71ca2 0x254c4ec83b10692) (w 0xa2ca02837305b2 0x30c7838a4919be 0x4f9c46542d9853a 0x19342b08ab70b52)))) (q (q (q (w 0xa044bf43498d3e 0x3c1c061834d05d6 0xe6e34f864d19be 0x3ac13d87a51a9d) (w 0xe6c458897f01da 0x189c4c9937705d6 0x16cc7d9896d047e 0x31345b1886b122e)) (q (w 0x2884086870f1652 0x19e4522871f0692 0xdcc1a6920d13d2 0x1a7c326828b280a) (w 0x254c66f8a1105b2 0x30c14e89d90762 0xb6454d8f071492 0xb74070c49901c2))) (q (q (w 0x4c9436b90b081db 0x236214ec3b11cca 0x4e7c14d86d704da 0xfc44b58c17117a) (w 0x12644a88373053a 0xec411c869f0c9a 0x28bc9068be1143e 0x3c1c0708a3d01da)) (q (w 0xa6ea02828b0186 0xa6c16cc9d113ad 0x2b049da429b81c2 0x8e416c42dd8f16) (w 0x38414580ed145e 0x20fc9b2817881db 0xfac1b680fd1036 0xb7413788ff07de))))) (q (q (q (q (w 0xec446f8c6b1cca 0x3b44c893f913ae 0x28c478b8a390db2 0x283c51e8a350536) (w 0x30c1b9898901c2 0x337c783828b280a 0x38602388388187 0x4ed2061d4130185)) (q (w 0x3b61b9817511ee 0x2892145c7671465 0x45047cc429b8ece 0x392c9a5851685b3) (w 0xb7630992b520be 0x3372175c7671371 0x3e643d784c10a1a 0x1a24782434997f2))) (q (q (w 0x12662f08fbc8737 0x2aa2271c26d17b1 0x16362e583bb16d2 0x11a6131901108d1) (w 0x16a654585bb1921 0x160230bc3eb1ffd 0x18f63bd85d7216a 0x6a62b3861f0351)) (q (w 0x260a33cc0c3132d 0x19e44c243cd879a 0x43c1dd8ef28cf3 0x1ab691f857e8d3f) (w 0x334a371d1432139 0x18345fc472f8ac2 0x84c5cb460d8186 0x95465d478b8746)))) (q (q (q (w 0x1f0656a90348f4b 0x2e2a3eed2270c71 0x219e3118a870a26 0x3d72465c77f1c5d) (w 0x49c5b648d982b6 0x189c0af87e491bf 0x383a3f2c2410802 0x260a478c13108c6)) (q (w 0x19e477048f391e6 0x242609181888cf3 0x26124a2cd6b1305 0x4240bb46798cf2) (w 0x32cc4c1495f80ce 0xa3c1488b72930f 0xa4623e8dd8851f 0x3d2a353c6a71f9d))) (q (q (w 0x471c920498d88fa 0x274707936308c6 0x13524c7c23f1d36 0x116c94c44d5a432) (w 0x265e9858982932b 0x260a4cec5bf1b39 0x15245a541338266 0x1c647df87b09343)) (q (w 0x27463138e609353 0x31a235fc6bf1305 0x543f449e9a6ca 0x2d6c0a681430bfe) (w 0x1fe40ba817b188a 0x1fd463c8813116a 0x4944c14143820a 0x8440e0820e824b))))))) (q (q (q (q (q (q (w 0x14ac36f840e829b 0x132430e8fd08383 0x17fe2968c0e8a57 0x2f121a3c3471305) (w 0x4ac8d946df8b6e 0x27ee3ea8b2e8fd3 0x287e4c183db15e9 0x392a519c6a32349)) (q (w 0x1fba529d2f50f96 0x6fc0a58141002a 0x209c938817502f6 0x2a3611588731036) (w 0xaea54dc6bb133d 0x481c18b838b03ca 0x1b845468ca5082a 0x209c0de881b10e6))) (q (q (w 0x6fa0f2c3b70456 0x2a362e58f6f104e 0x260a1ebc3d71305 0x9dc4c142838506) (w 0xd2e1a6834a84ef 0x260a1b1c3631305 0x29dc4c1436786ce 0xefe1df898294ef)) (q (w 0x260a1e5c3cb1305 0xda44c1412d825a 0xdae1b5898286d3 0x4ea09bc34d026d) (w 0x4bc4c1413b869a 0x47608e8982825f 0x260a08cc1191305 0x4a44c141218242)))) (q (q (q (w 0x4d609a89828253 0x260a13ec27d1305 0xd144c1436186c2 0xf161e28982868b) (w 0x260a1e3c3c71305 0xa144c1427f84fe 0xa1e1438982850b 0xf82144c34d0511)) (q (w 0xf6c4c143e1869a 0xf661ec898287b7 0x260a55bcb211305 0xd344d24ac196a6) (w 0x2bd66038982934b 0x260a079c34d01e5 0x342c4c14b219a02 0x2cce68c8982965f))) (q (q (w 0x260a5a8cc811305 0x341c4c14b539722 0x2da6671898296b7 0x260a5b9cd131305) (w 0x36244c14b919a2e 0x27ce4f989829733 0x260a4dbc9b71305 0x38a44c14b9b9b6e)) (q (w 0x157e2af8982974b 0x260a552caa51305 0x37a44c14abb9576 0x303e7458982980f) (w 0x260a617cc771305 0x36ac4c148e991d2 0x32067db898298ef 0x260a648cf471305))))) (q (q (q (q (w 0x2c5c4c14c9d9e56 0x32ce7dc8982962f 0x260a66ecf311305 0x3fa44c14cdf9fea) (w 0x33ae1a6902299c7 0x260a677c34d1fbd 0x3f5c4c14cf39d2a 0xce619c898299eb)) (q (w 0x260a0b4c1691305 0x3c4c4c14d01a0ea 0x342e74889829a0f 0xb0a687d09f1305) (w 0x451c4c142c3869a 0x32d665a89829a27 0x260a68bd12f1305 0x2c3c4c14d199b06))) (q (q (w 0x351e8868982961f 0x260a580cb011305 0x38c44c14b1f963e 0x358e8c089829aaf) (w 0x260a6b5d1251305 0x46244c14cf999f2 0x36268cf89829b07 0x260a6d2c34d2205)) (q (w 0x43244c14daba34a 0x36ee8f189829b6f 0x24921f1c34d07c5 0xd341ef4925869a) (w 0x2f4e5e9898287bf 0x260a592c34d1649 0x4b8c4c14dcf9c6e 0x37661a68f589bab)))) (q (q (q (w 0x260a6f4c34d2025 0xd3464a4defa61e 0x37d699a8982992b 0x260a714cea31305) (w 0xd340184b119622 0x38ae1a693548063 0x260a4d8c34d1361 0xd343654e31a1ee)) (q (w 0x38de9cb89828d97 0x260a5bfcb7f1305 0xd349d247398e72 0x237646e89829cbf) (w 0x361a730d3991305 0x4ec44c14d87869a 0x2ac655889829d17 0x260a608c34d1821))) (q (q (w 0xe44c14e8fa7c6 0x39e673c89828073 0x260a748c34d2065 0xd344d143938726) (w 0x3a5681489829347 0x260a32ec65d1305 0x4f6c4c144f589ea 0x3a8e1a6911c9d43)) (q (w 0x260a686cd0d1305 0x4f044c14eb9a82a 0x388671089829d8b 0x260a19bc3371305) (w 0x142c4c14e019c02 0x3b461a6931c8a17 0x260a76dd35b1305 0xf3c4c144ab8956)))))) (q (q (q (q (q (w 0x2d5e5ab8982879f 0x260a66dccdb1305 0x7544c146ab8d56 0xd361a6899483ab) (w 0x28924c1ca331305 0xc2a4caca2b0186 0x19349df430b840a 0x17642f582629467)) (q (w 0x6cc8fd8bf89dbb 0x1d3c27286728367 0x16fc27144e58dda 0xa2a271c10d17f6) (w 0x4fbc4c8428b8186 0x5043f74a319462 0x347426682629dc3 0x3b6449f44cd8fae))) (q (q (w 0x25a47ee896a9a3b 0x2bbc1f18b529ddb 0x12c4238866526de 0x4e3c0028a9308d2) (w 0x130416e92c10c26 0x44e495a85130a6e 0x43ac82f830d0f7a 0x1cc58e8a0685bb)) (q (w 0x11a654d8b8c87c7 0xd92577c3771395 0xd143ae4b1d8eb6 0x14dc2a14ef38f02) (w 0x150e136836a8a6f 0x331e57a8cc71a31 0xf161a283c506d1 0x2fe2782c5a5035d)))) (q (q (q (w 0x192477f853715a6 0x15843564eff8c26 0x19c67e086708d5b 0xa1c09a803b0b06) (w 0x19ba143ce29140e 0x3dec96a4f139722 0x15844cd8d3b01ce 0x211269dd2ff0c26)) (q (w 0x34843d148458752 0x3c5e2048a6b159a 0x1abc95b8d030f6d 0x1d4c2cb8f450e3a) (w 0x340e24185910eae 0x7560ea820d15e9 0x9be1dc826f0cb5 0x12c232dc5c30381))) (q (q (w 0x33cc503848520b6 0x139c5358da70242 0x15f451d8a1b1e7e 0x36622beca3b1b32) (w 0x28ec2b0857d1eda 0x139c4a54da792b6 0x3cf491e4f1d8b42 0x158478e857e9e47)) (q (w 0x36c278ec4b508fa 0x4ac6384f2b8ac2 0x117622e8c9698e3 0x325e79e811f0985) (w 0x98a798c56115d9 0x4e0252fca5f0e4e 0x2bb43978a5f0c16 0x3aac5db4a5f8ac2))))) (q (q (q (q (w 0x426c08d843e95db 0x3d1e7848de89d57 0x27840b193272699 0x3d4679885611e97) (w 0x39c5519327001d 0x33cc9824aa39e62 0x4da7accfaf14be 0x2a8c7a88f591e12)) (q (w 0x5fc3634aa38ac2 0x10f45db89ff0d7a 0x15844f08eab1162 0x426c79886751fb2) (w 0x433a0bfca5f0236 0x27847a588b10a9e 0x5fc5518f3d023e 0x15842c08f310ac2))) (q (q (w 0x1584669800e82ff 0x1b1e0bf85dd0ba2 0x17442b08cd304c5 0x4e9a4ffc17f0bba) (w 0x10fc21e84af0d82 0x153c397800d0012 0x17442ee86c713fe 0x178c71c417f82fe)) (q (w 0x90c31546c78ba6 0x1cbe32690a48c57 0x10963d784250f6d 0x1eba4ffc25b0719) (w 0x1b4a52fc77f0c3a 0x5fc777899b1f2a 0x31067ee8c409547 0x2794669c7631365)))) (q (q (q (w 0x9746834eab8186 0x341e30993d284bb 0xafc48d8d8b1b91 0x372619e91049b17) (w 0x184c97a84e714a9 0x29fc70a879894ab 0x56c76947998896 0x19aa1cfc39f0b32)) (q (w 0x385622c86ed0d66 0x3b4e09181170985 0x19ca5b0cb612241 0x10ba777c6bb04fe) (w 0x12e2195c7c90656 0x26f2798c6b32536 0x1a44674428b8516 0xc7411d918c99d3))) (q (q (w 0x3d462df8ce89e97 0x28ea5cbc3b1172d 0x8c4932428b8516 0x315418087469eb3) (w 0x2fac94e8e889ebb 0x111488f4f698b7e 0xf6c09283649eff 0x3e4e3b1828a9f0b)) (q (w 0xa2a1afc34506bd 0x4940c74f95a10a 0x28ec82489909f4f 0x3ebe51c89d7210a) (w 0x1e3a7dbc1271ec1 0x49e422d84b90d6e 0x3ee62b08fe11e42 0x27327dfd2bf133d))))))))) (q (q (q (q (q (q (q (q (w 0x17da7e7c9470776 0x1adc4cf4fd189ce 0x393c27487029fab 0x4a1c5858ad904f6) (w 0x3ee42b1875708b6 0x3f5c66a899e9faf 0x3f7e28480089faf 0x14e42848e91257d)) (q (w 0x3f842b184e71332 0x3a467eb85611f72 0x44f27f4c3bb0fe9 0x1a8495f4ff58b72) (w 0x3f5c2b08e91069a 0x13a42848998869b 0x116c35d8ad9096a 0x3f8479085630eae))) (q (q (w 0x2eac7ef4e919f72 0x3f5e3ab84b519de 0x3f5c35b85610f1d 0x3ee4790845b069a) (w 0xd367488fe10ac6 0x142425a86a11f7d 0x32042738cd51332 0x3c847dc8e91069a)) (q (w 0x3f8422d85630ac2 0x40446d48262869b 0x2ff422d93e10bba 0x4b5c7f088b100ee) (w 0x1a847d546b7869a 0x31842d08fd08f1f 0x12144c685970962 0x4afc4c6c07702ba)))) (q (q (q (w 0x22c435b80770f1e 0x3edc5fe92d71fc2 0x2fe2640c45b069a 0x22045858da98fc2) (w 0x3f4402c855b0b42 0x49e425a934509ce 0x1dc3c786bb1b6a 0x3f8445886b7131a)) (q (w 0xd347db8bfd25ae 0x1814561498d88b6 0x29ac4bb8fe90436 0x36a2561ca4712b6) (w 0x98c2d08cd51102 0x142402c8c610ab6 0x22c435b80770f1e 0x139c22d92d71fc2))) (q (q (w 0x12d235bc34d17fa 0x320403b86b71faa 0xd3496b8fe11162 0x12e235bc98d08b6) (w 0x32044c686b71faa 0x116c7f088b100ee 0x10fa35bc34d25ae 0x263625c84af00ee)) (q (w 0x110c25a808d1bb1 0x2cbc7f0843f140e 0x1acc1a692d708b6 0x1acc3ba4c818d6e) (w 0x8426dac6b71b53 0xdc47318ac307d2 0x267c5ae89cb13ca 0x36d4523895b14d6))))) (q (q (q (q (w 0x16402d80550516 0x16842d285d7090a 0x320403b800d096a 0x3d8407c8fb7165e) (w 0x2ff4273851d0b66 0x1acc4c685390a9e 0x116c7f0834d25ae 0x121495f40558d6e)) (q (w 0x1e3c35b86b3096a 0x15602a845b00ee 0x12d42fb808d1b49 0x15421f84cb0886) (w 0x1acc4c684e70a9e 0x3edc5fe92d70d6e 0x116c7f0834d165e 0x488c375939e80ab))) (q (q (w 0x4eec49840598bee 0x1eba1a6c951147a 0x4c8a35bc7370e7e 0x256c4e5822d0776) (w 0x9b466a893f14d6 0x17c02a86b72596 0x1e3e3ba8a3a8d6f 0x1e3c35b8b0b148d)) (q (w 0x193495f854f0d66 0x37a407585970eba 0x3d840148137011e 0x158c2d085d70b46) (w 0x153c2a9853900b2 0x116c25a84af09ce 0x3c0a075c6b300aa 0x158c2d18f61266e)))) (q (q (q (w 0x48d44d785f70b47 0x255a35bd345092a 0x4eec8a749318ebe 0x496c02c498d80aa) (w 0x2824359845b1e7e 0x120c498898d06f2 0x6ec95f43798c5a 0x1d841bc834d0dd6)) (q (w 0x6ee075805508b6 0x3aa1a6c5df211d 0xde60dd834d0d6e 0xfa48de821112d5) (w 0x1ade4f88a35082a 0x275c498c7df1ff9 0x6fc04a80930d6e 0x3a4073822902e2))) (q (q (w 0x22c21f89151f86 0x1fe4435899108ba 0x145463c87f51032 0x22f41dd8e3b0a22) (w 0x116c9c88951147a 0x4f842a786b300aa 0x24e1c0890f00be 0x9847b08029011d)) (q (w 0x74c49886491346 0x153c359805508b6 0x24a04ac7df121e 0x6ec1a685b30ec2) (w 0x24e07583790bba 0x21401489a31ec1 0xfa45c0417188b6 0x8bc18a8415012e)))))) (q (q (q (q (q (w 0x248c045890323ca 0x31e43fa87f910d6 0xeec04a8929124a 0x13ec71d85110a2a) (w 0x250449c891f01f2 0x3a4073800f1312 0x5c421f80931f86 0xde448793e10bba)) (q (w 0x1acc02a845b069a 0x24e0dd80eb0b66 0x4b3a04bc2a90511 0x24c0bf80eb0906) (w 0x1cfc52f40938376 0x3cc425c86730e6e 0x1acc22d8029006a 0x6ee816937f205a))) (q (q (w 0x125c78d8da71395 0x36a449f8a470b12 0x24c02a817f0376 0x13044d784948377) (w 0x23fc36b912083a7 0xd7415487fb0e92 0x411492189e50512 0x5c49a28513012a)) (q (w 0x116c8d684950952 0x6ec07585b30d66 0x9b44ad8055127e 0x162117c09314d6) (w 0x8bc23f93b90b46 0x24c07581d30d66 0x25c3a441d38376 0xd428991ad208a)))) (q (q (q (w 0x1bac1fb91fd1c9e 0x116c0e9925b1fb6 0x24c51d80eb0d66 0xc4c5e640978376) (w 0x8ac3e3874d0dae 0x144c04a924313ca 0x125453584a9268a 0x48d487d8673235a)) (q (w 0x116c49f895b012e 0x24c07586b300aa 0x1f343a240938376 0x144c35e93450dd6) (w 0x30c8d684950952 0x116c07581bb0126 0x243c2fb40938d66 0x3b443ab80791c2a))) (q (q (w 0x361c72f8f611fb6 0x15422d8093000a 0x48b409b40938d66 0x15fc2c387570aca) (w 0x1acc02a845b0126 0x1e47d4800c8127 0x158c67784411c2a 0x15fc7ad8fbd0eae)) (q (w 0x25604986b308b6 0x33bc22085392509 0x1acc22d85651332 0x3429c8480812f) (w 0x1a0c4688a0681d7 0x1cfc04782a315ee 0x2df433585530e6e 0x10fc22184b5095e))))) (q (q (q (q (w 0x15404b8f61023e 0x2542f585d901d6 0x23e22d86b30126 0x176404781711e61) (w 0x1acc22d8093012a 0x3ac6dd84c6811f 0x3d8499787571332 0x38a4359813316da)) (q (w 0x162049c45b011e 0x1104257857f0a9e 0x1acc21f84c3098e 0x24c22d808f1c52) (w 0x3ac2a2926a80b3 0x36ec3ab8aa4812b 0x116c04a8058812f 0x166359808f012e))) (q (q (w 0x25c2658f7b1095 0x15fc2d08e290d66 0x1642b1845b011e 0x316c45789bc812b) (w 0x3bbc3a082b481d7 0x49ac027805b012a 0x16471480970996 0x25622d86b3011e)) (q (w 0x82484882a1122d 0x3a644c941718426 0x248c0b8817b1036 0x12c02481930a3a) (w 0x25425a805f00f2 0x3e49f0809300aa 0x16942d085b31ec2 0x49ac2a985630afe)))) (q (q (q (w 0x38a404b80590996 0x16622d86b3011e 0x23e3e48a7d1625 0x24e2b285631331) (w 0x26f204ac7611f5d 0x1f2475740978ec2 0x6ee03c8d1282e3 0x1f5487741d3933e)) (q (w 0x14dc30d4209a002 0x291c4ad897727c2 0x279411c822b043e 0x8be02a893f00b2) (w 0x12645038a9b24d5 0x4f8429b845b27ba 0x281a144c059148e 0x74e02a813703a6))) (q (q (w 0x48b484e86a10929 0x1d5c2b281d3000a 0x116c2bf85870c32 0x4f8429b817f0426) (w 0x25dc1178059148e 0x256c114891b042a 0x74e02a893f0512 0xcec7b080310ce1)) (q (w 0x37e4143802f01aa 0x84c22d800500fe 0x14dc117840919ce 0x4ee405f805927c2) (w 0x8a448d8a4703a6 0xa244ad821512ee 0x3f0a017c055127e 0x2c403988b11912))))))) (q (q (q (q (q (q (w 0x4ee48b580bf005e 0x25dc48d81d30bba 0xa244ad82150452 0x16452393e10a6e) (w 0xbe1098055127e 0x12c2018c11f1f85 0x2e1c6bc851107c6 0x24a039c53b017e)) (q (w 0x3b742bf93fd24aa 0x299c22d803100e6 0x246c117821300b2 0x256c1108977046e) (w 0x15449f802f045a 0x1ce326906c805f 0x1cc2344093971a 0x116c039d02d1476))) (q (q (w 0x416a058c0590bda 0xc405881d38262 0x14cc0a440318982 0xc459b81d28163) (w 0xc622d80310b0e 0x1640188edd1f69 0xc476e8b3703a6 0x2c4754403180b2)) (q (w 0x3d9c81082108163 0x3aa45e885fd1c92 0x37a407480b112ee 0x206c45f8029026e) (w 0x204c7f48a6b23fa 0x41402f802f02f6 0x164533803112b6 0x25f2058c055127e)))) (q (q (q (w 0x2148dd88b10b66 0x24fc33c8ea900f2 0x2c402c8a6700aa 0xbc0bd881b117e) (w 0xc44ad810500be 0x3aa2058c055127e 0x2c44f283af2612 0x4140bd881910e2)) (q (w 0xc44ad805f005e 0x1645338055127e 0xe8c0a78c648163 0xc7482d8eb91396) (w 0x267c754808504fe 0x15449f805914ce 0x2c44f2805f005e 0x281c0908f1281d3))) (q (q (w 0x1aec0dd808504fe 0x116c05880e90cf2 0xfdc5b28a6a8163 0x125c2be859708fa) (w 0x38a407389cb1476 0x15449f845b20b6 0xa47ec803112b6 0x2c60588a3b205a)) (q (w 0x1ca014c02920b5 0x116c0148f791dc6 0xa60588a4700b2 0x15449f805f2079) (w 0x256c2b28fe714d6 0x116c0148e290062 0xa675480b1148e 0x24fa018c0850325))))) (q (q (q (q (w 0x1ce01480552386 0x1cc09089f3133d 0xa6014803120b6 0x12d2018cfd92111) (w 0x13cc36740739536 0x267c35d8eef17a6 0xa402c845b0062 0x14dc54d84b88063)) (q (w 0x16422d8a4727c2 0x3b1c7e840b18052 0xa048ec40e98962 0x156c5fc8de90fc2) (w 0x3c742738fd118be 0x116c81684830972 0xc4014805900aa 0x1aec058862d268a))) (q (q (w 0x50e0e08142826f 0x50c51d813701d1 0x164533845b133e 0x298402a893f140a) (w 0x18b40188029005e 0x6d42d98a6b0162 0xc402a893f2386 0x116c35d809281d3)) (q (w 0x3cac51d899f00b2 0x24e4ad8edd0bd6 0x24a074c05901d2 0x29ac02c80e90776) (w 0x64c0a140938062 0x3744ad833b0776 0x24fc502824b277a 0x1c7c6a740e994c2)))) (q (q (q (w 0x246c07487e125ee 0x1e2447e88bb2376 0x17f430289772056 0x29ac533862d1522) (w 0x4f244cf40e9927e 0x256c59b88b10262 0x1b5c24380e90b8e 0xb9417384f709d2)) (q (w 0x1a8491a8b8d0cd6 0xa4017845b0c9a 0x28ec0188a6b00b2 0x15405880931fb2) (w 0x24c7ec8a3b20da 0xbc8fe906c805f 0xfdc23e80728063 0xbc014845b1fb2))) (q (q (w 0xa40188a3a8053 0xc629d82628053 0x1561eb828306d1 0x31aa039c52f2561) (w 0x24e1d8841b059e 0x1612058c1611f41 0xc4c06b40e9a1c6 0x50e29b8640826f)) (q (w 0x43120a4c10d23fd 0x14b444841bb8762 0x159c0d28b488383 0x3344521849083a7) (w 0x19047d692b8842b 0x852117c7530b22 0x3dba10ac0c30992 0x13b495341e583ca)))))) (q (q (q (q (q (w 0x379a141c5f509e2 0xec426a428787d2 0x2fcc1b4428989fe 0xb3e4d483c88547) (w 0xd362a286f11656 0xd7671c87171529 0x1ffc41d807300d5 0x40487487e7111e)) (q (w 0x203c9c5810d00d7 0x10c36d8ad50d2e 0x40634b852d093a 0x1aa1bcc11104e1) (w 0x35c42de849d0086 0x22ca035c52d101e 0x128a1f1ce6f0b66 0x191222dc4a709fa))) (q (q (w 0x117612986130f8e 0x172c083822b2389 0x3b9c27044699882 0x30c3dc92b31d4e) (w 0x17041198c2088ff 0x1ef40d581428903 0x1c7413141438c26 0x50c82f82dd0bc6)) (q (w 0x2496a42dd82fe 0x4dd45a5800f001a 0x1f5c960854f0c26 0x5ac3eb92c105ba) (w 0x15943718440892b 0x3f3457f901d1b0e 0x34fc0d5877d1296 0x2d346d68abb155e)))) (q (q (q (w 0x1de43eb93a10bbe 0x12543b1816b1db2 0x4dd45a5893a8357 0x184c96082dd0a9e) (w 0x347216ec7d72232 0x3b648e04495a10a 0xb74842849504be 0x6ae0d584970c5a)) (q (w 0x2cb216ec007258d 0x19e224ac3730746 0x1f3c49f43238646 0x1f3c8ce92148933) (w 0x1d8c50d44a38ec6 0x414a253c1ab1db2 0x2eca254cb7b22fe 0x4c0226acfc701e6))) (q (q (w 0x9b40b39291158a 0x98c37b8bad106e 0x2dec15c864d09aa 0x19e434384a30356) (w 0x59c3438ef482cf 0x488480c91068573 0x59c19e90530572 0x1a4c34384a30356)) (q (w 0x46620b3c4a70cf2 0x24dc49a893d1b92 0x6ac88c81670fae 0x19e434d86990d26) (w 0x28e20b3d085094e 0xae63b093e50e36 0x4b0459284a91cb5 0x59c15c91190da6))))) (q (q (q (q (w 0x1f5c34c869b0cf2 0x129c34384a30356 0x29648d4867882cf 0x1a5c346879b14ce) (w 0x252c5288ebf1532 0x266c3b792c1164a 0x1a1c3eb85df0da6 0x30c88342b9a232)) (q (w 0x3d2452c44a99296 0x12a430582150ef6 0x129c0b387d70d1a 0xcf482981ab0946) (w 0x331452844d58d0e 0x13b426a867889db 0x11aa26ac1670d0e 0x8243bd905308ca))) (q (q (w 0x1bac8e9879b1caa 0x1a1c3eb84d50d62 0x128c25381670572 0x2abc52c42098356) (w 0x59c8e98a670d22 0x47cc10484a3094e 0x129c3e791dc8413 0x1da451842b982ce)) (q (w 0xae615c86510412 0x28ec34891fd14b1 0x82425382b914ce 0x11ae83082b982ce) (w 0x11ac9d084cf1295 0x1a1c3eb833d20a6 0x128c0b382090572 0x28ea0b3c6790356)))) (q (q (q (w 0x8263b4867920c2 0x35da15cc60b1295 0x11ae3eb861314fa 0x82425191d313f6) (w 0x226452642098fb2 0x1d8c10444a7942e 0x133e3e78a3a8413 0x1d8c26791fd20d5)) (q (w 0x2c946ad44cf8f9e 0x1f5c26785612582 0x11aa267c2090946 0x13563eb85e31532) (w 0x44d490d844b14a1 0x246c5598a2b028e 0x8543bd8a1b14ce 0x98426a82630c16))) (q (q (w 0x128c0d584090c5a 0x59e1b9820902ce 0x5d410ac8c11025 0x348467e44d586e6) (w 0x1e1495a846b1e2e 0x474c0b382090fae 0x12648f984cf0946 0x3f747c941678ec6)) (q (w 0x59c2678c8b02ce 0x36ac65e4167a232 0x33da104c6790d0e 0x19e4580821304c2) (w 0x24bc1bd8e07125e 0x333451582092232 0x8260d58167229a 0x25a2235cb010cf1)))))))) (q (q (q (q (q (q (q (w 0x24bc10481471c62 0x38c2104d11902ce 0x45345a6449982ce 0x8ba104c20902ce) (w 0x128e3a98611199e 0x112c0a391dd02e5 0x299c48d926122a2 0x294449f89771436)) (q (w 0x98c37b876302e7 0x84c12c8261049a 0x6ac88c8209099a 0x59c8a687d70f46) (w 0x4b549628d7e849b 0x2784004800f087e 0x1d4c251824d0de2 0x45340d58b170f46))) (q (q (w 0x4b040b38ccd2232 0x18ec235424d8fae 0x4252235c24d02ce 0x34004800f02c6) (w 0xd1c8a683648947 0x13340738592899b 0x133623581670ad2 0x131c24592d306c9)) (q (w 0x59c8a684cd0272 0x128c2f382090ade 0x4b0412685e308d6 0x4e60d591190fae) (w 0x3752245c27d06d5 0x2c4c13e8b21060a 0x1d343a586eb0d92 0x165c28b8489066e)))) (q (q (q (w 0x14f409c800505ba 0x45340d5846b0946 0x4b040b38ccd2232 0x38c412685e30fae) (w 0x11cc969413982ce 0x9fc343836319b2 0x5cc0a385311b56 0x299c48d926122a2)) (q (w 0x15bc49f89771436 0x19e458082130ec6 0x98c30893af0932 0x9342f385e30272) (w 0x33348a687d72582 0x6ac88c820902ce 0x5ce37b82628273 0x1f5c126c7710cf1))) (q (q (w 0x8242b790852742 0x332c48a43378272 0x112c33c8b0104c2 0x3aca04833725da) (w 0x283c7188b231dda 0x15bc7ee81392736 0x6ac0b391190412 0x4e60a08c5c81d7)) (q (w 0x1e7a0b3c7691f25 0x6ae3bc87250586 0x3be4225868d14dd 0x5745788a1a8413) (w 0xcde84c86788587 0x11ae3ce8d970f3d 0x19e403e8071140d 0x128e18980d30933))))) (q (q (q (q (w 0x4222266c131131d 0x44a449444cf82b6 0x9ee13d867889db 0x13c632691130cf1) (w 0x24b227bc6b50cf1 0x4df227ec9350d32 0x19e2288ce7d2706 0x39fa160c6130582)) (q (w 0x1b5431745158d1a 0x19cc07c87208ab7 0x1fe22f807f223e 0x3a3a2b1c617105d) (w 0x15f6351903b17ee 0x1f8a2d0c0c32119 0x15f22d1c1410296 0x26ea2d2c6a31582))) (q (q (w 0x30c69246059d0a 0x185e140864d22e2 0x18661b887631361 0x48dc3518dbb0e71) (w 0x186e140864d22e2 0x45c491b80c30c31 0x186630d82810c9a 0x27944ea84db1291)) (q (w 0x2d0c91b80c30c32 0x185c35182810102 0x1d8c4f244db8c36 0xa040408b430186) (w 0x3dfc48d46198d46 0x22d457590370ae6 0x286c3c68f6911f2 0x26543b4828b1c16)))) (q (q (q (w 0x18641b883b10ec6 0x19d406184db0246 0xa04040864d246e 0x242a26dc61b0c2e) (w 0x2bac81b85731efe 0x1e3470588f91372 0x251c84588b501f2 0xec46438f6917d6)) (q (w 0x272c4d989bb06fe 0x48dc32680c309b6 0x1a8c14080811686 0x265226dc61b0c2e) (w 0x19d40618a6b0b7e 0x4f7c8bd895c8c2f 0x506496e91548c33 0xa0435182511686))) (q (q (w 0x181230dc1230102 0x18be91b86170ec6 0x19348b183452541 0xa047e2802d0d46) (w 0xda41e392a08c77 0x1a8c4bf91630c76 0xb491b864d23d6 0x119231dc2811f8a)) (q (w 0x31546bb871d0b4e 0x192662c89ba8b4f 0x1d72338d1e11329 0x4a841c8838f0b4e) (w 0x19b48b187970f26 0x3f14016864d0d46 0x19c22d3c2810c5e 0x19c63b186750186)))))) (q (q (q (q (q (w 0x69407a92cd04c5 0x45c433880f583ba 0x48dc8f5897f175a 0x1a8c8b192a10066) (w 0xa047e2802d0c9a 0x19c631785a70b66 0x4a8433880f50c91 0x2eb48b891630b66)) (q (w 0x19348f586a312fe 0x3f14019802d246e 0x3d62d3862f0502 0x35da2d3c0c32115) (w 0x3cc1cb8b490f2a 0x11945d985670c3a 0x19b42d3864d259a 0xa047e2802d2542))) (q (q (w 0xe5e351864d22c6 0x4d422d3d3f113c5 0x18be39383970d46 0x136c37793e90b41) (w 0x27344dd862f1392 0x18be1cb80f5246e 0x25dc05e83311a9d 0x84c1138af31b86)) (q (w 0x70431c891b0bfa 0x286c89d852d206e 0x3fc445a915322aa 0xa0400289b11ed2) (w 0x1a8c1b8864d0102 0x136c3f08a670c5e 0x26545358be1127e 0xe5c07a92370cea)))) (q (q (q (w 0x19c6061862d0812 0xf048a9828322a9 0x256c7f8861b04a2 0x2e9c48d85331eb2) (w 0x20426d8a672832 0x18b414080050d46 0x26541cb8a6b01ea 0x19c44f292370cea)) (q (w 0x1fec16840f58186 0x18e436e88bf0b46 0xa0e08683731312 0x1a8c32687fb09c5) (w 0x18bc061839714d6 0x19d44ca80f50b42 0x228c81a42d1a46e 0x30c1cb8a6b05a2))) (q (q (w 0x265407a85a1021a 0x18e207ad2370cea 0x3d2168c5330462 0x26da07ac62f0ec6) (w 0x32749708ffb15ea 0x36ec4bf863b000a 0x48dc32682810d46 0x3d468b802d0b4a)) (q (w 0xe5e24192a881eb 0x101a0ddc1bb11c9 0x97c82644db8e3e 0x1686043867889c7) (w 0x132626084c90be5 0x302a2d1c89b10d5 0x14c487845a58dae 0x18be05e91328c37))))) (q (q (q (q (w 0x19e231dc6a90cf1 0x21cc7f546718d82 0x22ec4728a8b11de 0x3c14659469391da) (w 0x327421e83cd077e 0x4b446c8b3319ea 0x5749bc818a8d43 0x9f433c46b5825a)) (q (w 0xf3e61783ce8d6f 0x10ac3d8871f259d 0xdac73c8c05083a 0x63c77b8a470d6e) (w 0xadc33c46bd8252 0x1af494f8678856f 0x122c33c46bd800e 0x1af427186788d93))) (q (q (w 0xe3445844e38252 0xdaa35ec25f1a02 0x1d8c4df46cf879a 0x3e5427186bd0da7) (w 0x1b7613b86788db7 0x1dcc285842b1a01 0x1af447186db148e 0x19e2271cf9509c6)) (q (w 0x1b6e0c686bd80ea 0x19e235cc6b90cf1 0x13cc6ee42998532 0x12c2371d14d1576) (w 0x172377c4ef09d2 0x10743d88309061e 0xd8c0c18c050856 0x291a02ec75b1d2a)))) (q (q (q (w 0x1c8677b871b8da6 0xd9213fc27f0cf1 0x97c36d47258eb2 0x3e54271815d0e42) (w 0x1a8632e86a089c7 0x1c86128838d16ad 0x46ba367c1250d9d 0xd1c1b34737a10e)) (q (w 0xf2c76247398232 0x1d7c81a8a248e7f 0x270a3a0c8b515aa 0x1dbe3b187458ebe) (w 0x2e42758423041d 0xf9e61483e68847 0xb12211c25b0845 0x1ad493944eb9ad2))) (q (q (w 0x468c4da46b5825a 0x2d7c0be84c904c6 0x2c7c88b8abb0dc6 0x3bca10477182d2) (w 0xd143c083a1030a 0x29f42168afd0552 0x944367848b04ee 0x22c2077c125079a)) (q (w 0xe860ab815d209a 0x166438f87230921 0xa845e246cf8f6e 0x98a3bdc5fd0c4e) (w 0x1b3c2d781af21ba 0x2b437f84f90ef6 0xf2c1df8c05083e 0x18b42ae80390746))))))) (q (q (q (q (w 0x13d44588cb30ad2 0xaa453e842c815b 0x11bc056836b04ee 0x20404388b113e6) (w 0x17d41d0818500ea 0x1dc401c80ef27be 0x18b40b484f51a8e 0x57403a818c815b)) (q (w 0x2b409481191162 0x1d8c2ba89ba815b 0x22d4154cad5030b 0x18ca1d0c3e70c72) (w 0x4e342cb85fd0e82 0x18b40b48b151a26 0x2ef220fc18b01f2 0x1e2c6488a8f0ec6))) (q (q (w 0xf9c31c83a101f2 0x5f420f43a18426 0x9dc39f836b02fb 0x3b6c1098a7d083a) (w 0x2b412d83a1011a 0x1dc401c80ef27be 0x5f220ec62d02d2 0x23476d82130252)) (q (w 0x109c7c587b082fb 0x122c73c8c050856 0x3d7c0ae88b104fa 0x3b6c046841d02fa) (w 0x4f7c056825b0742 0x5a43b8803901de 0x2c5474b40ad8c5a 0x1b045a18d1304fa)))) (q (w 0x1dea077cedb011a 0x5f672293df0746 0x9dc4ff90b7011e 0x5a40568d570072) (w 0x8f8c5a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(11,10330428900450345598981),(20,1117018615965098104),(23,9298276031765579112568),(24,8855419055012008501393),(28,138548733771828),(32,2150158270771006118231380328521732),(35,84627500849881825581146119),(42,6567820099297731452980),(44,132506520821961),(46,41542654946987583809767638060961423412),(48,84626873552489231146950663),(50,84627943571735745849860101),(53,144821476771705099419698638410232651765491291969990057899044544516),(54,21763099804354644795244548),(57,12986944728737325260817),(63,38552257047263264090995293190965919829),(68,64987179291706597158600849),(71,532372553799252599037408059444),(73,940931148534436962450360606752),(74,117655865262144),(75,14362288182),(76,262466260059102798556430442500),(77,45199187740554295383354310704821764100),(84,981897979001675909),(85,527424421231330254857652379796),(86,594276205740991223179393114164),(87,108313439240333),(88,8191322758109539328135),(97,2040039),(98,113260906021007),(102,702645110458204181),(103,8191345248066774179987),(112,381133200089176662834775445725604055498756),(116,6653175107998081659955541432721481),(117,139103321989175),(118,18135916674775919785852948),(119,596752086520682395711684419636),(121,12013756469),(122,1040457419346452577),(123,7748474768760792842387),(128,20942569388420568237319833868713322500815064796835905299095556),(137,968361340858056836),(138,207993875794555023565875363844),(140,84122639949876),(142,86321663205428),(144,117107988783156),(146,86321931657268),(148,84122639835188),(150,117108257234996),(151,86321663090740),(153,117108525670452),(154,117107988668468),(155,7674498634683864121393),(156,551303958872552108944966869015059511828486),(157,7822104116319625445429),(161,9335133488917425873097),(164,693272114366997164340728242193),(166,67102393467518591308046478),(169,212945636025492529259076435972),(170,5131994374424140835062396730089526),(178,117658348617879),(179,1753143),(180,8265100717856723771444),(183,17281931566742120413765248071967703065),(184,1126032410947338415),(185,9335133495515099644110),(190,40047354616030290081809943534570020961),(191,123709488275657),(194,1531340429659439124),(201,1376313),(209,9224371956933029240979),(211,968376734893375635),(212,9224362949183750496415),(213,5192923328738741700998736051929141),(216,116010960257179),(217,77380107928421827247038610),(220,96717496956336108350971925),(221,13909408028264029921305),(224,106390084321065885277790281),(225,968384431541919879),(233,76472749435906351315771549),(234,549693740342265192475662622772),(236,14942245541958624911366),(241,84628312538155611974737940),(242,170159960956072912572372015517330179301396),(243,574474001627545014367587459225),(246,4503172834296305397174594499199121),(251,84931650928313030515466272),(252,123709487784083),(253,84627205701985442254233608),(255,557121078272726585324201902213),(260,31133566511757490439618580),(262,8191142586633432547473),(266,1265570875899158596),(267,8032775134194596046447699812532256),(279,5192918373956085552022920720212168),(294,17181909221),(302,1013394038529761332),(305,131956026753228),(308,6247229765882245932744864742653958),(309,32040297616812779986280454),(311,37783101291044110783127597),(312,11363649243757330726917),(313,1315079681447600132),(314,1315106069726666756),(315,95119098552372),(317,15369347237),(319,15369281588),(321,170157800778038081394164535987384625602564),(322,125905692565556),(323,139104395968575),(324,517282369375194297971451101774061398040608),(325,14362280022),(327,17614360242809067532637432951517421589),(328,968387732828315801),(329,11953940565911115702276),(332,15503515783),(333,126458064961591),(334,4706086072894101029534706254127136),(336,711654512695975969),(337,841856052795360005665344487476),(340,1878117600966967316),(347,127555161325704),(348,74961702855361106359713912),(349,32038858770779428822024222),(352,132506655138007),(353,74961592138833777457561672),(354,12483674284),(356,792374714829082662683344633876),(359,633901773896662860164956135581),(360,12987016787981905403921),(362,111225344837124888237309997),(363,1207024624592855044),(364,9445858997602965242055),(366,86871620378757),(368,62870636653085369849487496),(371,70126147164360480325681288),(373,13422616648),(378,86440004095051986280595478),(382,18777455051243149394418089102080794656),(383,9261337509272361509036),(384,12819341489),(386,126456656355462),(387,113260906135695),(389,927846536733384838),(396,96718677547953526489161745),(401,12953460911),(404,4462608014786180301107984052879496),(405,1085473625820594351),(406,72845455265533977341075592),(411,1044962122311327879),(412,8892127868083760144436),(416,9445818439364976550033),(417,8855477608954727702660),(418,12550823988),(419,12013690932),(420,5192920855881346659210373744984220),(421,102266595065909),(422,77380587633869975967047837),(429,227799103071321209012989624332),(430,77380144767882725345034441),(431,69823804902877295610740788),(432,98417364869172),(433,103366039732276),(434,103366039601204),(435,97867541938228),(436,846774597487591476),(437,103365100077108),(444,11363649259700450926597),(450,279807698175895011507852148768),(454,132504104468532),(457,9335020892328060756020),(459,1040455223410835657),(461,309519165776233375327597371445),(462,8227810860160369786912),(463,559616001183729301692859244697),(479,106115557187636),(480,106115557081245),(481,58491711151697928791387780509860093977),(482,842263300809064500),(483,139100906020916),(484,139100905914525),(485,106115557072948),(486,106115556941876),(487,1139536063003525172),(491,103915459944500),(492,139100905906228),(493,139100905775156),(495,7084410015748688412725),(496,9298023808194401632309),(497,5132066190663524683011429501534240),(499,1080973871396167761),(507,9335169515514951745656),(508,106115691282591),(510,869299744127836317),(518,64985555771055928104198196),(519,37782916796576829731733536),(520,210469454010731880316336865309),(523,5131989433544352968066905574359180),(529,2865972466306316246756272001514939850180141191),(530,1126030763626078369),(536,9445746381771072979101),(540,262473514794756239832910438404),(542,108311694327940),(543,109411205955716),(544,116008275722372),(545,124804368744580),(547,1531277205324800073),(548,129661463572743782413180940),(552,1531279404347588613),(553,33853944789817235360546820),(554,12027736550504854511622),(557,6652929962923052896213875816955912),(558,8892344074404870987929),(562,1031444175261311109),(564,26297272815875480969519129),(565,77380587633869427754631340),(566,1026932878649892996),(568,1026937276964839556),(570,257522661590296898781246423072),(573,1648378493358686254),(575,626472924366119513522418909340),(576,279803768465896889575868178452),(581,846769648611401780),(582,1080987620459790493),(584,1035941177416278150),(585,4665511345333547742351526814957702),(586,57123774357347710670127124),(588,1116972981668618360),(593,614066621905435571060833452081),(595,13135108711154585501781),(596,981897982155620454),(597,1085494519158644788),(598,1117024662406365289),(607,15053020595190753755202),(609,112709740839044),(611,113809252466820),(612,1008927826794635420),(613,120406322233476),(614,532378599793567362925697572997),(615,1116980129031184504),(617,12101532537847171063878),(618,17946687563779585761886306535676755988),(621,8818584104313023840414),(624,139104932839644),(625,869278847165186100),(626,77380144830940816575168676),(629,57733070850101069615300744),(630,864774699459485720),(632,132506655170733),(634,8855405539812126695476),(635,16175145189),(638,8412616101108034379800),(640,2150158271677700482952799449350159),(642,13577312604388730724423),(645,103364361871412),(648,3925101313739088668212658934113614508121653279),(650,13134568225872584286281),(651,131406069620886),(659,12986944723789791436832),(660,792310943992125014241544708113),(661,126458535796936),(666,277323052425788736680382013444),(667,1080987620258488521),(673,103364025548837),(682,513182699754896265354874107342859243036680),(685,62643723390043975978960810764956991536),(686,1080987069898621072),(687,1026937826451808308),(689,10810269444492654731308),(693,1017926779175133331),(694,19647332235249631598346260),(702,8523427192482896879668),(709,279805582297411222430007156758),(710,4612068855185596981273),(720,10268844169),(721,176477790969876),(722,586817734834426487486341054496),(723,623994323171292798251346698293),(724,567611759503734255396903468784800263159852),(725,467991207652127831931147296860),(726,108312969576589),(733,2535563671855448907461402672087084),(742,12839492374438441771036),(762,1135030266232471708),(764,77380550627777544346738844),(765,36573843403009610880581664),(767,106691873013579375486484548),(769,15385147554160190070813),(770,1135023660840230966),(772,12913148744694349021214),(774,1153058409912475867),(775,9224385467181551575197),(779,9298199461219823001693),(780,1135023664799686749),(781,111225344855152481691770897),(788,7933032301282316247190),(789,77380144799411770892738717),(791,52896740328300301507461256),(797,16175145191),(798,76472749431399452818071686),(799,716156463324733575),(804,954848889419833398),(807,15436906723),(812,13134644792563942072388),(813,4612194978516762591264),(814,959350842464444468),(819,8597142120531425009812),(824,16175145161),(827,29319587432472646057697300),(828,168),(829,619039843300095640392799936662),(834,125732454690528032190963780),(837,9298194966416557285481),(839,9298240003512342618217),(841,513166580471830881938432501763856839147552),(842,1080990369707925609),(846,140752388317374),(847,37782326446710079747432477),(848,64987621986540568326488116),(850,20771479608897131068781455433684934681),(851,8892402627247341117606),(853,67101286662874168533590068),(854,8449599697538193727694),(856,136905372770529),(858,968391030490734644),(859,11074052148),(860,16712016101),(862,10268778631),(863,440751388853116100960460701748),(867,9335065932723656401095),(868,103364026212404),(869,1711473419906539573),(872,139104395731133),(873,15033376864),(874,16845750444),(877,87971199107207),(878,11611185204),(879,4612122919274396745760),(880,37783101241484723672686624),(881,139101979811892),(882,1711436584655921197),(883,13429734148748914237484),(884,307042076661112988414421516332),(887,1067465825119158408),(896,2150158270771006118226982751887364),(897,1135039063399170220),(898,1135037413527888044),(900,500914421643819640010504582637496452988972),(903,11363577188362450542617),(905,8892375605649576943782),(909,16644833376),(912,968380033294082100),(914,124807187431476),(919,1062976521021759652),(923,619042563383077164074291945622),(924,90170222338100),(925,132506789093553),(926,14228070484),(927,869289846107054132),(929,2069018730951779147328130038013958),(930,15436030006),(951,1884281),(955,122060220457095),(967,127557711102038),(972,1032479775533247784055673954340),(978,1153027620096680081),(982,77380144848951916751216816),(992,1878069770600488980),(1000,1153060608331669711),(1004,16712081633),(1005,131954348261448),(1006,240188175866946180767973294100),(1010,968380033428332691),(1011,1769950938648330244),(1012,1013427027905290373),(1013,633901471333153050184327233708),(1014,1751958533056086060),(1015,1823994134176776196),(1016,1842008532686258180),(1017,12987016787981905420305),(1018,1878034033720860692),(1019,563000536661000252),(1020,3514653),(1021,3547445),(1022,1319590975911280644),(1024,9924825742699498405954),(1025,105561236906009),(1026,3350797),(1027,3350799),(1028,3481873),(1029,76472675441731484377055377),(1030,1004420927289032734),(1031,1531277205727518788),(1034,3449113),(1036,3514649),(1037,3547417),(1040,3318043),(1041,227799103182078234648912281620),(1042,262470492037476332793191841836),(1043,3547421),(1044,3383583),(1045,3514655),(1046,3547423),(1048,3252517),(1050,3350821),(1052,30830043577577798159613956),(1053,12101532538946816909380),(1054,14352044320389790793794),(1055,1783483730447679532),(1056,14794766178158820032578),(1057,1819512527466643500),(1058,15089999660526313381934),(1060,18610672720312785016853349397329739785),(1062,4612172453920146628637),(1063,8560302679977648242821),(1065,13909227868335211053081),(1066,3383607),(1069,3547447),(1070,309514329667054482995764502548),(1071,14942340130748496445506),(1073,307041168527758110209454997532),(1074,130857119236286),(1075,1153060607257886927),(1081,3547457),(1082,3252551),(1084,1040455223410417817),(1085,1878069770868924493),(1087,3006815),(1088,905329638242435217),(1090,12138466567739165966416),(1091,3481929),(1092,3514697),(1093,3318109),(1094,262472003637517751443241058334),(1095,14610298737421724516418),(1097,80273342496881),(1098,76472491059855291508211846),(1099,864771401797632064),(1101,229254349103124),(1102,563009333223923780),(1104,3514709),(1106,2109568691251538389290972765929480),(1108,2515281262251981731506388558430236),(1109,1134987379439861884),(1110,106390084249001693230407705),(1112,131951194325124),(1113,1873550777474744352),(1117,3514721),(1120,1878060425221546052),(1121,633901772937315061547809603740),(1122,3481957),(1124,2292179711394690934325854790557728),(1125,76171587910170068814889108),(1127,80273342496822),(1130,33551602663459632861003820),(1132,968380033428299924),(1133,3481969),(1134,959348643239198744),(1135,959379434061930649),(1139,106692315812000538479468600),(1140,1153027618150424628),(1144,8117535783463834329221),(1145,527425932572828993108897931316),(1146,37783101322569309785497660),(1147,2531609),(1152,1134992872366907445),(1154,702640713217089569),(1156,720662262310944901),(1173,70126220915305778919956615),(1186,103366039478324),(1189,1117012568181407864),(1199,84627500849889521692753925),(1202,65968618546274667738533336743011336213),(1213,15089819494550180372486),(1215,70126147164364328548991125),(1216,9445818460806728720560),(1217,69823915646403678597095476),(1219,1153027618217533492),(1220,67),(1221,25692071995771171616587805),(1226,116556286443604),(1227,1013428127953821748),(1228,981900731069595794),(1229,1139534415213011077),(1230,2535541386515820116629436045139988),(1232,1139543211977195725),(1234,105556941905945),(1235,1062977070912282788),(1236,9445858998153123594415),(1237,671105071203450965),(1238,37783101282034713646080029),(1239,1085494519158907081),(1240,76171477175631088907124789),(1251,1315079681447600149),(1256,1153054010187808927),(1268,65968618546274667738533336743011303429),(1269,77380587633869427754893516),(1271,1130509070056456244),(1274,1040449724912705683),(1275,36573843258877928788131872),(1276,990910129816969369),(1278,72845344589573134576918664),(1279,1085473623337214004),(1281,594280740282951134638903648413),(1283,1116972980930379896),(1285,9445872498503692271774),(1295,139103321694260),(1305,1040457421494190213),(1307,257520848090832965900827885576),(1313,123709756727431),(1316,138555176222816),(1321,1013428127551463577),(1322,1013428127417245849),(1327,140753462059223),(1329,15089914069593136472110),(1334,96716463916146683877253149),(1336,1080990362527146038),(1337,5132068674705623946038599567777845),(1338,2892057),(1339,95118292983860),(1340,563009333223923732),(1341,37783101282034714451451940),(1342,12953575596),(1343,3416421),(1344,34156213174255431426113604),(1345,93090424349585392206782489),(1346,118210990170247),(1347,118211594543302),(1348,10367349423391681855510),(1349,3416445),(1350,37782068079683264107937804),(1351,194072191795292),(1353,122060220211335),(1355,1080989263015518262),(1358,140754468831452),(1359,118211594150041),(1360,7822108621017824526366),(1361,9335137992516717682876),(1363,37783101322570960462381136),(1364,11363757330148387692569),(1365,139104932954332),(1366,869282149525799048),(1367,139103724863681),(1368,1013430326977044532),(1369,9150310206077084893214),(1370,3121473),(1371,9445872513898733871156),(1372,139104932823228),(1373,139102986444852),(1374,25691887528330433447272470),(1375,1139542661952815261),(1379,34155733495837677100400657),(1380,8191322753158112985223),(1381,1153058957990305951),(1382,141295566651456),(1383,1153058959735447742),(1384,2040049),(1385,1040455223679312073),(1386,3416405),(1387,30528956027997586176090129),(1388,8707894651363880632489),(1389,34155881083312061513474077),(1390,1085494519158907076),(1391,1040457422434017446),(1392,2892097),(1393,8043739796118229385349),(1394,19647332235249631598247968),(1395,1878031834496139284),(1396,1040449725517078678),(1397,3449173),(1398,64987622054120955110260871),(1399,1116958682648092697),(1402,103915527053364),(1404,122416283436329225825755142),(1405,5866771764703841648776),(1406,106115355779241),(1409,67101249760377172994998414),(1410,11806776492014082392096),(1411,5903665252851260727429),(1412,689132662241542196),(1413,16711753897),(1414,9445872508951536042172),(1415,103364630306868),(1416,117110606028852),(1418,968384434159108228),(1420,1153027619291390105),(1421,120960709206164),(1422,116011094409268),(1424,103363288014900),(1427,1044947826982305928),(1428,3416373),(1429,9445872508949925167261),(1430,18135953568264067204956180),(1432,3136252768095167610900),(1433,968391031027605556),(1434,1607840598483181641),(1436,959379434061930643),(1437,1878047778421514265),(1438,19647258430257288647573536),(1439,29319845709414273399390228),(1440,9297843613625530097688),(1441,8892375584755768656008),(1442,176479737282616),(1443,1013428126947205273),(1444,9335052421375286984858),(1447,72846562326919316090921136),(1448,1153060604707446836),(1449,139100905914420),(1450,68010010412628728526020741),(1452,1135012122142826652),(1453,841874185760249485567367749684),(1455,139101174210713),(1456,309517654212968340239942066196),(1457,4612100382582213353492),(1459,196271215050812),(1460,801728704870916148),(1461,37782326334113491791937556),(1462,959379434061930644),(1463,1445688469493293076),(1464,106389641527148872808505361),(1465,124807187562548),(1466,1157562007659642944),(1467,37782326356634788933599264),(1468,720662262310830213),(1469,1080989268317249641),(1471,594281345004146896826260308020),(1473,711652310518341665),(1474,3449161),(1476,4361238044940164596073191516143624),(1477,140754468847838),(1479,12987070831177568526368),(1480,124805576818740),(1481,229256563753020),(1482,194072191664188),(1483,37782510945682611908288544),(1484,968361341596360756),(1485,76473708644076886600646708),(1486,32644834507269867032854596),(1487,309521583996807479463403634756),(1488,12581147876616525348872),(1489,207266331328604),(1490,8117535783463230349364),(1492,1139531116677685405),(1493,9335097462319832735945),(1494,9335097462319832735908),(1495,1139534964633067667),(1496,229254349103172),(1498,1589824000480419869),(1499,118211795796118),(1500,2292152473388247490218667104722969),(1501,240188780772618394743259725856),(1502,1080989263283986486),(1503,19647332235249631598215188),(1504,12987016787981905764384),(1505,1026930674324283446),(1507,9445818464106941382829),(1508,27808430049848174638710804),(1509,1445724207446794300),(1511,1153043563350843549),(1514,7139982645419444634745590923362336),(1515,37783101282028116576018457),(1516,574473397570256365454703108116),(1517,37782326446708430479990809),(1518,563009333559468052),(1519,68725181423645),(1520,4612122914324849532953),(1521,208923115102300),(1522,8191196629828961018006),(1523,8855464086055177527368),(1524,1017933926738911410),(1526,15975560442164677910548),(1527,1026930671908069430),(1528,11806713380046446723104),(1530,11363577186163292930073),(1533,11363577185613537116185),(1535,1044961022799282245),(1536,34155733486841473699938324),(1537,99136086640987943144570948),(1538,106115557081140),(1539,1139542110049198132),(1540,72543740499637508886487197),(1541,279807698323500492044639010848),(1542,34156139369260889183625233),(1543,959348643239198748),(1544,3083225875399408887977658078642193),(1545,279804977834523939713378205728),(1546,99136086627470547662479430),(1547,120410818732189),(1548,10330793705214771929108),(1549,1531279404348022804),(1550,8560320698774472466596),(1551,30528070422134866594439173),(1553,7379400274594278998037),(1554,7822320286348798533641),(1555,2695449),(1557,8117414155484079988869),(1558,10367362937489166041120),(1559,139104395730996),(1560,240188175608732309326825422865),(1561,240188175866946180767973277704),(1562,9335097462319832473764),(1563,186930197864468),(1564,864776896871931929),(1565,1265562078530797588),(1566,25692182676224067458203656),(1567,1085494519158989007),(1568,8322211925),(1569,16913186940),(1570,12987070831177568067609),(1571,45640344274198570702413844),(1572,154487558414356),(1573,19647332230746031970844692),(1574,279796514173050885457527865361),(1575,1967554682499624905647561659039764),(1576,160950945523554989120541605908),(1577,1376343),(1579,472918787079029052231194509337),(1583,122060220833942),(1584,1139542661952872654),(1585,8560320698775009263749),(1587,37783101264017566357487648),(1588,84626873647068671813681157),(1590,66498779238544706425299091),(1591,62870636653085369849487502),(1592,1031445275242340485),(1593,9335133492215490920641),(1594,130856783405215),(1595,990910129816969268),(1596,1927573629621936148),(1597,39881383643390443131807643919503704200),(1598,34155733486830477845659665),(1599,279805582297442755326731616278),(1601,4868332964281059952614886513688712),(1602,29319845709414272392757277),(1603,562996686424023069),(1606,186926976696405),(1607,69521167673658758919274630),(1608,1031427680103465012),(1609,1711436585461260333),(1610,5111711971772292256281481385705525),(1611,66498779315128439944683654),(1612,7084252354570109820981),(1613,8302025743298779676831),(1614,887312490618208308),(1615,118211795402847),(1616,8302025743298712887456),(1617,118211795779732),(1618,96718677547953526690521113),(1619,4612194980716792684617),(1620,1711436585461653564),(1621,1896074823731028036),(1622,37782916828106975731023932),(1623,4612172464368527114300),(1624,9445818464106941358256),(1625,968358592548855860),(1626,5608481308422950846488),(1627,1531292598487195668),(1628,309510700675734118446720516104),(1629,1153027620096704657),(1631,99136086640974748803276808),(1632,8264843959344669401113),(1633,954848893111279751),(1635,544746211462394819574118883380),(1636,1022438075987951764),(1639,1040455223410835663),(1641,12885893184),(1643,9445818456959310487712),(1645,8458131272757476334895087089262644),(1646,66498779337642040034902068),(1647,689132665597231156),(1648,91819959591047),(1649,959364588171894836),(1650,131957302001805),(1652,37783101291044113199308873),(1653,1135012671898640437),(1654,9445818456958974943392),(1656,87971199107205),(1657,968391031362986036),(1658,990910129816936500),(1660,1139500876215558196),(1661,9445818456959444811983),(1663,42041906555944420478323907749364359325),(1664,968361891083739188),(1665,1040453574143369417),(1666,139104396026044),(1667,1153045214095073440),(1668,1044962122310688903),(1669,959376132037197876),(1670,5213094309532466403477882791854132),(1671,8117526774614707970100),(1672,9445804949457486725286),(1674,111527576292024697709862929),(1676,783720903834050612),(1677,1153058956312453295),(1679,77380144857962415681773744),(1680,139103724642493),(1681,123709488152726),(1683,1135012671898640540),(1684,14020088505352013185053),(1685,123709488251030),(1686,138553901154391),(1687,137453853196399),(1688,132506252443855),(1689,72846082459336082153635976),(1690,140754468593854),(1691,74962293115141568198664312),(1692,227806659411078104409348145160),(1693,139103322169557),(1694,1153039715060154527),(1696,6051198665896525602885),(1697,74959156763273936035553305),(1698,6653437518339196800118881595760708),(1700,1134992872366907446),(1701,1085485720649588893),(1702,9298059818841827450941),(1704,9298185943824139460677),(1705,102762421323924269040902169),(1706,1080982121895002310),(1707,1139543209829277748),(1708,5192923331761425261497770068058322),(1710,37782916796577929578946591),(1711,1878069771674361916),(1712,99136086640974748669124625),(1713,783716505653289012),(1714,1153027619291373721),(1715,106389641527147772022104089),(1716,7047444454062500708488),(1717,9445872498501812912180),(1718,309519165702428384634584989728),(1719,66499000721093323551645828),(1720,99136086640987943144554504),(1721,29319587378422851043532808),(1722,623989487578789411657870393492),(1725,14647012062339038109700),(1726,123314603042287727034376258),(1728,12986944727639021322271),(1729,5497733288886905765916),(1730,1589839395522650204),(1732,9445872502354197340212),(1733,5030515478852723785504544193970192),(1734,1531277205324406809),(1735,1153060607257723039),(1736,106115690315806),(1737,12986944727088862855199),(1738,84627943571735746252578835),(1740,1117015317564457080),(1741,77380587624848482054406264),(1742,227806658968459833280643145748),(1743,67103315944335515105501319),(1744,139102650900639),(1745,120410953269398),(1750,139102516682909),(1751,1153060609606656188),(1752,118211594543305),(1753,77380587624847383616520312),(1755,139098758209588),(1756,309519165702320285048851537928),(1757,8560320698774203703348),(1758,9150589481488032718968),(1759,14942159953224739758086),(1760,11806208971939372064785),(1762,62871559003799854209179781),(1763,139103120662718),(1765,6383334645262242160775),(1766,12987016787981905797152),(1767,9335079439120800653364),(1768,9445746397715535241373),(1769,130869688240410236721250326),(1770,5030607094577097725208890035994676),(1771,15385147569556574478372),(1773,9150553421901131186296),(1774,139104060186812),(1775,2453374650066725551208452731874227051252883464),(1776,1040453574143418569),(1777,954849988058488855),(1778,139104396099806),(1780,5756068781163868618805),(1781,11437233557518913232918),(1782,9298194951023394496617),(1783,959370086669557812),(1784,14020088501504192159789),(1785,1878056576125411405),(1786,8855504620655411175476),(1787,1044961014946766885),(1789,12987070831176628543513),(1790,1135029716073283614),(1791,8892375605649107067056),(1792,1153060608667033652),(1793,168797668150216573936684183442075429158916),(1794,86441664311034065799340054),(1796,8781695141208057897161),(1797,1085494518957662409),(1798,1080986520544739358),(1799,990910129817288852),(1800,122609975345182),(1801,108312969494662),(1803,96718677547955176494858271),(1804,99135754568056224505602065),(1805,623997346814183088106639982782),(1806,990910129816895557),(1807,1040449725718405270),(1808,9298118361792853803060),(1809,4464621025926817800248),(1810,1085495069048881318),(1811,4462669912998103529001676059066508),(1812,117111142899764),(1813,4624916815565301358699710700879925),(1814,36573843258876829008003104),(1815,76170591758968490734878868),(1817,4219248806174810695723536633364614),(1818,72845418376549429549342860),(1819,59243416400315122732539956),(1820,981902929958609095),(1822,999917329072046230),(1823,160950945671164970507236982804),(1824,9335169515514481582200),(1825,9335115471767049961629),(1826,132506050896044),(1827,2109568691251464602314677927723016),(1829,140751918473423),(1830,41209272787183186882486129329675902996),(1831,9150670547930928717944),(1832,8412674679794329354372),(1833,139104932700348),(1835,309521583554013555853260726297),(1836,8191322758106250936466),(1838,68916815457832183499653268),(1840,1080950232232017972),(1842,37782916652445147639250976),(1843,160949132097887043033489416200),(1844,1004420928631373854),(1845,1004420927825969182),(1846,9335174029560946065580),(1848,111225787599528250737033264),(1849,102767254987942251570364501),(1850,240186059361313636029634420761),(1851,12987070831177568362525),(1852,137999716352052),(1853,8154415732221512163463),(1856,240188780329855988082560630792),(1857,70126220933327874010955926),(1859,1040449725516660871),(1860,1878069770600489028),(1861,8449455543861774262324),(1862,959372834509135924),(1865,13577880095875534782568),(1869,995412629462950021),(1870,8892375589155761168519),(1871,3925101313739088702876491449669232917922283552),(1872,138546787024920),(1873,102767107283344585468067893),(1874,1080995317645164735),(1875,9445872508401847353550),(1876,1117003217701371920),(1877,15503720512),(1878,118211661054084),(1880,139104395894989),(1881,62870636662092569238446220),(1882,53198639737299335484866695),(1883,96717644530288698296041501),(1884,959370085729984564),(1885,871608923411475773052359835680),(1886,13134644787616005333065),(1887,1067478469435760772),(1888,8892393620598915989680),(1889,12986944721041146249247),(1891,14698602694),(1892,107605171312670934074556420),(1893,11437274089914821238809),(1894,12544240884268098854917),(1895,1076488417469587590),(1897,923324245542609030),(1898,12986944728737324933137),(1899,9445746393866841956512),(1900,2040033),(1902,1080985420899664029),(1903,1044961020786016365),(1904,122406174453910658544091140),(1906,9445872513900143747292),(1908,120960709206212),(1909,1126036810470269087),(1912,77380144848956865694474416),(1913,124258908332084),(1915,2040001),(1916,12544240884268099248148),(1917,1589839395187032124),(1918,940931148534558564588303261728),(1919,1153045214095024288),(1920,1531276106215890964),(1921,1126026915805282482),(1923,2072825),(1924,120960574963845),(1925,4612122919271846379549),(1926,36574175444404036694376480),(1927,139104395731134),(1928,139104194404542),(1930,477902286114173899521553211533),(1932,16980582641),(1935,111225344855152483302383633),(1936,950370032562618505),(1937,614084758264845706201608011896),(1938,1035946125218201747),(1939,106390084321065883868045337),(1940,37782658542155949306093600),(1941,118211795869897),(1942,5866771764703707332743),(1943,84628386334138555909193748),(1945,96716463893624286150385689),(1946,12544222866020157857817),(1947,1535760462040702996),(1948,1153054010657718447),(1949,9445818456959444811977),(1950,990909029500035205),(1951,1139528917520589001),(1952,9335137992517186986129),(1953,14698602646),(1954,1044962122311262409),(1955,544758000333796956032067608629),(1956,1153058959735447774),(1957,2292184663456931848695686485180433),(1958,118211795476633),(1959,8301958157964865118341),(1960,37783101291044113534853193),(1961,36573843421024009725747256),(1962,8449545644995674964101),(1963,11363577191111296720925),(1966,77380587593335932133900477),(1969,9335178530960543547549),(1970,9445872513899807908013),(1971,139103590424767),(1972,126035128817739416312676405),(1973,118211594543254),(1974,117112082899092),(1975,237502900961340),(1976,69521425950599287018160262),(1977,127008023134415),(1978,16712007905),(1979,8302034753246813757597),(1981,122060220809351),(1982,1080994217999245484),(1984,999917328669073543),(1985,96717644530285399425548319),(1986,1139508572796952628),(1987,93091900179186579986096153),(1988,1040457421494231175),(1990,8191322758108935348359),(1991,9335137996365948010660),(1992,118211594215559),(1994,1753174),(1995,84628386370167902683971601),(1996,9445858997602965242062),(1997,11363487116369903132692),(1998,16711983273),(1999,11363487114170745462804),(2001,1139527817807241369),(2002,1139528917520195737),(2003,720662262310830132),(2008,557140121105158536195325821085),(2009,11806208974138932191257),(2013,1153045214430683344),(2014,120960574529683),(2016,138554573168781),(2018,1040457421158686884),(2020,1013430877135978650),(2021,8855473093258928529472),(2023,1134992872098414645),(2024,9298167940976811319452),(2025,1135039063399170237),(2028,1031445275377049801),(2033,37782510891631169438613533),(2034,139104396026076),(2036,15385147538217069944852),(2038,132506655170726),(2039,96718677692073663508422681),(2040,9150292209824074612856),(2041,126459138834519),(2042,2150175606465101724096830399414301),(2044,13422485576),(2049,711647912471830561),(2050,123709488111775),(2051,262463237744553761983627837444),(2052,1693419987324641333),(2053,13872496541111801094197),(2055,77380144848943670346965168),(2058,25692072022796618007052313),(2059,140754468716764),(2061,12986944728737324982289),(2063,15385147558008480768045),(2064,131957436235919),(2066,96716463925153882997776413),(2067,1085494519158989001),(2069,12819202207),(2071,139104396042430),(2072,500954135271504590834185972977202096439313),(2075,12986944727637813633041),(2076,623994626140793147029368209580),(2079,12987016787981436035104),(2080,1130524467044843668),(2081,14905446628856175190060),(2083,5192923331761425220952177470046368),(2085,37782510914146418796437529),(2087,1693419987928686648),(2088,954875284611965093),(2089,9335137996365679403184),(2090,1139534415213011092),(2091,623989487689469876100127727749),(2092,118211795869846),(2093,9150490364358582894712),(2094,123314344747336099095494722),(2095,139104194666711),(2097,76473450461726246140805320),(2098,111225344864159682557190192),(2099,309519165702428384634585186336),(2100,3568273057008844520987282489614878585668354080),(2103,13134590744420476887108),(2104,1085493418036633764),(2105,1531292598890307652),(2107,10201538584),(2108,126458870366263),(2109,8301994206003068993669),(2110,106113073643544),(2111,37782916796570231319560221),(2112,16912449657),(2114,1753209),(2115,1126026915335233695),(2117,2031830),(2118,16644243480),(2121,8191322730618124664967),(2122,67103316016415098771914884),(2123,7121222419309793493125),(2125,990909029500002437),(2129,990898029215531060),(2131,1071984270166999175),(2132,8523395679382683246727),(2133,84626873547985631385362440),(2137,968391028141875336),(2139,1085473624411054233),(2140,29231426687488808817556849196952186265974580961305),(2141,96717644530288698027540505),(2142,1711436585126027349),(2143,9335083938325132976273),(2145,15384967396431199903769),(2147,959372834039341206),(2149,126457260597391),(2150,8296198800007900205062366265868313),(2152,8302034753246343700625),(2153,1711436585126060123),(2154,1711436585125765173),(2155,96718234826099057001693229),(2156,96718677764131257546375213),(2157,111225344864159682288812109),(2159,274854728760860953956114251806),(2160,4103490942106211058262652449132422841909133342),(2161,12101951378661038481481),(2162,959377231817392261),(2163,1585388571379499040),(2165,139103322169534),(2166,13577884560991651110985),(2169,126455515504777),(2170,1711436585125814331),(2172,59847953106111429574983815),(2174,14610298723676822274079),(2175,1139537714419056815),(2176,119860593524790),(2183,1153027620096802976),(2188,139103321989273),(2189,684593876228808725),(2192,14020088505352482988085),(2193,14905446628856040955950),(2195,725163654659670032),(2196,83571004416057),(2197,65894057934701073666195510),(2198,84627500849890621204365319),(2200,1884247),(2202,1139548160047956161),(2203,53199193144132843315757192),(2207,17614096554156082120668585983861948447),(2212,9335178522163913654445),(2213,139102986444957),(2214,139101174472756),(2215,126454038732824),(2216,9150287705672744869909),(2218,5111761501465224958596606862622853),(2219,5829873772402676318229),(2220,309519165702374330993159118865),(2221,1013432526067826774),(2222,299612925157292575807024316436),(2223,56825896815999337094086789),(2226,8892375605650314879142),(2227,9150598491985956544632),(2228,9150598490336890331256),(2230,227806659300505728557372325908),(2231,69823804979442337566736519),(2233,7121298999746992775313),(2234,2031703),(2235,2535581005434108737882547497992209),(2238,309519165813126866224131129412),(2241,3023169),(2242,131956831289431),(2243,309514329408669435185888149524),(2246,18777576763039185704515063686598361120),(2247,1531270603892400133),(2248,279796514173059892656782622737),(2249,13872496541111801094169),(2250,1126021966526398639),(2251,5111761501465225093730987721425028),(2253,2292169798806289161905283971317777),(2254,139103724904655),(2257,8265145769249046364316),(2259,136905304703072),(2261,76473413541208803838730374),(2263,619042563678369192688057835670),(2264,126458870366295),(2266,12581062299976127127581),(2267,126455716831366),(2268,37782916742518789185642525),(2269,12987016787981905371153),(2270,2150098845719631791801134525636612),(2271,9445818456958840709280),(2273,1116958682111189017),(2276,1040449725516685447),(2277,37783101282034714451451936),(2278,111225344864159682556985361),(2279,96718234970215894479208465),(2280,102266461036689),(2281,9335169517714511872120),(2282,702645111263600673),(2283,707149264069992584),(2285,633901773527511779514533093430),(2286,9150666049822886010953),(2287,837764099362381959),(2291,1153060608063275196),(2292,8560329705972452130985),(2294,71636566447463096423882820),(2295,1085497268072390820),(2296,9445872513899338244253),(2298,9445872489157440684189),(2299,8194885795656482901275589967519776),(2303,84627500890423567606513681),(2304,12544276920213017632788),(2305,1139540463332327612),(2307,84627205701971148200394772),(2308,8080529676185585819798),(2309,137452846440607),(2311,702608274738290709),(2312,3568500366793346693032449944603238202729480198),(2313,16980582505),(2314,136354877866039),(2315,15089945617330784911409),(2316,1711436584253612092),(2317,2292169798806215334382848591446033),(2318,36573843218329037118291988),(2319,8412417925680926089244),(2322,37782510824072227158482973),(2326,8560320698775479427205),(2327,36573843218329037118275592),(2328,2292174757820739162940198124306436),(2329,66498779238544706290983045),(2332,1000348642941700096957031497748),(2333,1961803823506102849459480448224586518935529353112981749766),(2335,1031444175731146949),(2337,1116998264529788953),(2338,36573843402994766265679897),(2339,84627500890423567606530065),(2340,75566055071188231870718099),(2341,1139541011611467950),(2342,299615645240548861401681559577),(2343,564563529583925776382690467982),(2345,69823804943402543954854023),(2347,127008022716548),(2350,1315106069726666765),(2351,16107118704),(2352,9150485859658302169097),(2353,7674638247921714298889),(2355,105565935476894),(2356,67102725648525156399890567),(2357,1044949476249731207),(2358,12986944719391476154397),(2359,132506655138011),(2360,8194885795656482901274490455908384),(2362,8194885795656482901272291365355549),(2363,3568273057008844520987282489614879135558271005),(2365,8855473069064907989020),(2366,1035937873579024438),(2367,36573843258877928318148633),(2368,123615100264518088329838596),(2369,15089733919008555704326),(2372,13134568226422339477509),(2373,1080973869852729398),(2374,1044961022799651021),(2375,594281345004146902877802709192),(2378,8486403077402872586264),(2381,1085487370991116421),(2385,33853833920188962826453008),(2386,15385147562959034818633),(2389,122060220833990),(2390,84627943571747291191779350),(2391,633900866870040557794079686810),(2393,1153053461439013079),(2394,9335133491666540486862),(2397,2292184664665230442980263334379552),(2398,83571004350517),(2400,1153060607929049303),(2401,16644882552),(2404,106691098164737344025075717),(2406,1044962122311327951),(2408,139104060407996),(2409,122060220711091),(2412,139102583947318),(2415,257520848090801439051752808456),(2418,139103322210519),(2419,80273342496889),(2420,299612925157333125248449970207),(2421,299615645240557868600936300575),(2424,1035942826683719814),(2425,12986944727638283509791),(2426,1013428127618572441),(2427,74962256325242260932788414),(2429,1711436585126076507),(2430,208923115102268),(2431,123709488275606),(2433,8302003220352303620249),(2435,9445746396066402181280),(2436,96718234826097957221376017),(2438,6247705145133938882280969606701100),(2440,1080981019094589574),(2441,14499438108649850052614),(2444,1961803823506102849459480448224586518935529353112981790726),(2445,12987070831176427577376),(2447,7637744768020833730696),(2448,62569032400989367489888392),(2450,37781330218940710730891296),(2451,123709756727446),(2452,69219231389185426411004063),(2453,122406174444903459155132420),(2455,120410818715796),(2456,240188176051413634149855207444),(2462,37782326334112942036033556),(2463,8892375605650248040624),(2465,118210788794515),(2467,8855446084306689687696),(2468,131402243891334),(2471,10367430497531830239240),(2473,17614096554156082378927485722017472516),(2475,72543150154257864512987270),(2476,4612194980717128228937),(2478,72846304058987637320040653),(2479,1153045214363517088),(2480,8523427206779434082451),(2481,8449599695888791535749),(2482,14647043593583743614985),(2483,1878069771674361948),(2484,1126032413497737409),(2485,8296198800007641905608786759065608),(2486,623994323614149801949261340872),(2488,139103590539457),(2489,15975173132047370936345),(2490,139104395911375),(2492,968391027940466823),(2493,309519165776233364882236907537),(2495,999917329071644804),(2496,122060556394709),(2497,12986944720490987782175),(2498,139104395968732),(2499,105015240130715),(2500,1139537714687090857),(2501,1878056575655550996),(2505,14647012049144898576388),(2506,1010191112170186327141122588703),(2510,8264852992934283845665),(2511,71335183677961896652873934),(2512,1139547059529613432),(2516,37782916828106974120386613),(2517,8523301065852391047300),(2518,8892375595753301155976),(2519,9445746393866841890961),(2521,841887784256970507512711421961),(2522,11363464595622852763668),(2523,139103322226845),(2524,9150598491986426708088),(2525,4612231007312170688537),(2529,1139534415548571808),(2530,123709488251015),(2531,8302025743298712567953),(2533,9335178530960543432861),(2534,4612231000715906424861),(2535,138553901154359),(2538,76169411045737387634442396),(2539,19647332235249081842401300),(2540,2292169798806215334396043133657105),(2543,954848891298914397),(2550,45943793268270233488375861),(2553,8855513638850856059080),(2554,4462657532085520261415322724122737),(2559,140752992264399),(2563,309519165702374330993159348249),(2564,1139528367697264668),(2565,8523364151436311257238),(2571,522459059404181833535510954129),(2573,4685801187111571103467229456957588),(2574,68916630976878448095764628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721270 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c5a186a90edd 0x138c33c8f95015a 0xfec3c08ace811f 0x3d0c7b581af0922) (w 0x15a465990b72686 0x23c03a92e702ae 0x3bc3e4833d1632 0x138c3168169015a)) (q (w 0x5f203acf950cf2 0x1cfc24589ff216e 0x355c01c80750252 0x19e40b48f95015a) (w 0x23a203ac4e30c5a 0x3404503408f8846 0x2c542ca40ad8386 0x3be503815d1436))) (q (q (w 0x5a60ab815d140d 0x63467080490621 0x5f6214842b0f52 0x19e20e1cef72585) (w 0xa5c33c427d855a 0x63c2158d11052f 0x70c38f83cb14fa 0x13e2156c129180a)) (q (w 0x14bc2ae840f0dae 0x246c2fa8a1b071a 0x20c01680270302 0x163c156807b0d42) (w 0xe42e383a30c5a 0x25dc10d8d99229a 0x3bdc1e6895b0c4e 0x39e43d84027800a)))) (q (q (q (w 0x33c40c5842b0056 0xf2c53e8129004e 0x9e60281c30e3e 0x3a1c0be87530f61) (w 0x32cc01381690986 0x189c30e8d99035e 0xf2c53e83bf079a 0x3bdc60281c30e3e)) (q (w 0x1d542158b68804f 0x39141a187b70f6a 0x30140e1871f004e 0x3e5427183cb14fa) (w 0x23c48d402780ea 0x17f410d823112ee 0x23e56a8b5a8057 0x18b40e0802b0c71))) (q (q (w 0xae4ad8a670a5a 0x22d20bec9830cf1 0x2aec01c4181811e 0xd0a0d7c5b30b7e) (w 0x366453e8ea70e7e 0x1b8c6178d9b0992 0x102401c8acd1576 0x70639086b51dee)) (q (w 0x29442228ad90cf1 0x22d456a8dd70af2 0x1a1c13680f916e2 0x1d5c02e818b1236) (w 0x2c543778b270ea6 0x3bc05680771102 0x18b40e0895b1436 0x6bc390850b0bfa))))) (q (q (q (q (w 0x138c01386b51456 0x1477b80751b32 0x2e2202ecf9502ba 0xd9402f84ad0eb6) (w 0x22d4047818b1922 0x14b49ac802b14a2 0x299c0ae805d092e 0x25dc10d862d0382)) (q (w 0x6bc390895b0c4e 0x138c01386b51456 0x17603a8f951dee 0x130c03bc1290d91) (w 0x1d477b8d9900ba 0x176013850b1f2a 0x2c5401581810315 0x281c2cb82c31526))) (q (q (w 0x5a4390850b00ba 0x6bc31681c100ee 0x138c01386b51456 0xae7ca80751dee) (w 0x1b2477b850b140d 0x4a408c8a0680bb 0x1eb202ecef700ba 0x12dc95786ef0e76)) (q (w 0x2c5472787531b32 0x1f2450d80ef0586 0x5747a180050016 0x17f40c08630811f) (w 0x1b5495740ad8b2e 0x29441428a7d0656 0x2b42478a590412 0x9b41b0808f0a5e)))) (q (q (q (w 0x84c3e4862d0382 0x3d0c0d689ff1236 0x174005872102ba 0x9c35a8a2b035e) (w 0x60c07c824709c6 0x3e5477b802b071a 0x375433c418180ea 0x14bc056848f00b6)) (q (w 0x23a056c15d092e 0x60405680ef0eb6 0x84c31681c10306 0x6b400289ff1236) (w 0x2c390815d1e86 0x1ad451581af00ba 0xe3412384e3004e 0x1d47ca8ef70056))) (q (q (w 0x13c58e85948057 0x574015804f8316 0x3e5403a802700ba 0xa2c0ae804e804f) (w 0x16d42de90de8057 0x13e7a58c7d158e 0xcb419c82e11a31 0x1d66cc8de480bb)) (q (w 0x10ba047c75506c9 0x2b653e82c51a36 0x26fc4b087f31215 0x6067ce867881df) (w 0x19e20c1d175004d 0xa452841ad95fa 0x7060619130835f 0x31a013c0270306)))))) (q (q (q (q (q (w 0xcd484b80dd0a1e 0x1ee03d825b057a 0x60e06181571e49 0x1e6a0e1cb0b0cf1) (w 0x1d9c4dd42319ab2 0xa1677d8634848f 0x1e42156c6c30cf1 0x272a15ec3bb0b8e)) (q (w 0x233c8e48ef70e8a 0xacc33c42c3a166 0xb0c77b92148567 0xb8616187632392) (w 0x10f421f86710969 0xcb685982e11162 0x4da219ac9f52755 0xce631192cd0ea2))) (q (q (w 0x1c6a1d0c12f06d1 0x2c1465843bf8186 0x1c54353440f8f62 0x1de431387ae883b) (w 0x3cfc31e8e38883f 0x1052211c4850ac2 0x10ca213c3b106e2 0x3d92214c7c914fa)) (q (w 0x1a6c52c443d8de6 0x87c499446f8d22 0x250a245cb8312da 0x24ca248c233044e) (w 0x4e72256d1d51982 0x8e448b44e3a006 0x8ec499450b9206 0x87c49f4235846a)))) (q (q (q (w 0x8ac49f450f92ee 0x15ac467422b92b6 0x3e245d58f4523d2 0x2a5c4c2864d2712) (w 0x36ba2bcc68714e2 0x3d42bc45958ef2 0x29c454b89852516 0x1874311826281eb)) (q (w 0x20946be8ec28af3 0x16be11383ad14c6 0x1cba31ed1292499 0x1b5c4e1857d04ee) (w 0x1d7c95e81931382 0x2f042fd91cb151e 0x26cc34d89bb0a5a 0x1e14302816b0c7a))) (q (q (w 0x125c1e6817c84ef 0x1db415488e482fb 0x27040be92bd021a 0x26cc4dd869b26b2) (w 0x1e14302816b0c7a 0x5f613b822d128e 0x64c0b7898317dd 0x258411085fb257a)) (q (w 0x5f44e68da11a42 0x18f44d9875f1386 0x1d844de852d092e 0x5be0b589bb0d36) (w 0x22ec46d83c321c1 0x23bc47688eb1036 0x8e48c98f0d0dae 0xf6c4d9880325a2))))) (q (q (q (q (w 0x14b44e289892146 0x5f64e5869b0ec2 0x9b42228fc50cf1 0x2b545fa8ea30aee) (w 0x1db447788e50ff6 0x270c0be92bd021a 0x272c34d84970ebe 0x16f42da860502d6)) (q (w 0x5bc2d986490b7e 0x48e20b7c9bb1396 0x141482e885f12f6 0x16f46b8849d0086) (w 0x1cd439582f70b6a 0x20d498640438a5a 0x16d42de905d104a 0x3b4c0378d6882fb))) (q (q (w 0x80c0ed81d70792 0x19e20c9c0a3049e 0x34c103819d23a2 0x56c127806f0172) (w 0x189488081930146 0x93c58341939752 0x233a103c15b0407 0x3b4c0eb82070336)) (q (w 0x4404051824f0326 0x13aa0c9cba90c4a 0x83c6e5819d038a 0x4b640c986791606) (w 0x1bc0ac824f024e 0x1be0378f2d0172 0x3ef4a0b815518a5 0x26f496c81271f46)))) (q (q (q (w 0x18bc40540b9849e 0x233c0438123013a 0x2e40c980cf0cf2 0x105a037c24f00de) (w 0x176c8804087898a 0x1f1c7dd40b98bde 0x566158867882ab 0x3c3a0c9d2190dbd)) (q (w 0x1f543bc843d14fa 0x81e2258b3a838b 0x4b9c4a58f191161 0x131c26188ab0996) (w 0x146028830a84ef 0x14da154c00f1331 0x9c83e42b18a9e 0x105e309915a8617))) (q (q (w 0x6a221ec7bf1c01 0x1f0c30641a98f06 0x130e3128f80893b 0x335a11ac2350a15) (w 0x4c457144cb8f8e 0x142e260935c89d7 0x340a29bc3711ead 0xffc195457d8c46)) (q (w 0x5c61ff81708657 0x44d22f7c0c31f31 0xddc0fd460d8ef2 0x18be36688d483f7) (w 0x3cca31ec37f1f3d 0xddc23446a1843e 0x1ee002807a88d3 0x3622354c0c31c35))))))) (q (q (q (q (q (q (w 0x1a647a946b58f7a 0x10ee21d87428d83 0x3c52361c23f27e9 0x5ac60843fd87fa) (w 0x1b3606192f68d93 0x1a72367c3b10fe9 0x188450146df94fa 0x1bce34b917c8ddf)) (q (w 0xca2215c42b1a19 0xdc420843298496 0xbe617c82fc8823 0x331a0eac23f03a9) (w 0x1eec7ae42fd847e 0x116e34c845a8dff 0x313a0f6c24b03d9 0x42c8c747218472))) (q (q (w 0xcbe19786788e5f 0x19e2198c3310cf1 0x9e433c43338666 0xcee19d867884f3) (w 0x19e219ec33d0cf1 0x1aec33c46a38d46 0x1abe35786788d77 0x19e219fc33f0cf1)) (q (w 0xc9433c4327864e 0xa9e1538678864b 0x19e2045c08b0cf1 0x20433c408d811a) (w 0x1f603e86788103 0x19e2038c0710cf1 0xa5433c407980f2 0xa061408678852b)))) (q (q (q (w 0x19e2042c0850cf1 0xa9433c42ab8556 0xabe1578678854b 0x360215ac2b50cf1) (w 0x9fc33746798b6e 0x1cfe09f93648e77 0x35923a0c08d0969 0x443a1c7c9067a)) (q (w 0x9dc1d883bb112e 0x2cd432f40119162 0x1cea13bc44b0d32 0x2b44503465f89ee) (w 0x19f23afc8b125ce 0x110c4588711087e 0x110e56888b0887f 0x10fe458863b087d))) (q (q (w 0x158430984932555 0x110c503449382fe 0x1dc61bb90cc8887 0x239454592190d25) (w 0x23b445d863909fe 0x1dee12b8d328d27 0x1df61c182391c59 0x3723bdc33f0ef5)) (q (w 0x1e0e04f833100fa 0x45443c5c3b703c9 0x1e5649f8a6112b6 0x1563aa812f00a9) (w 0x1e76202871f0d99 0x40ac10083d722bd 0x3462100c12f03fa 0x4bc53b8e792416))))) (q (q (q (q (w 0xfbc616936a8f5b 0x13dc3a447b186ee 0x21ac56a8d8c8e93 0x6641c584150f9b) (w 0x13fc26b8841103e 0x170431986390b3e 0xb3401f90068333 0x106c0bd838b05e6)) (q (w 0x4b24439881b082a 0x17040838199117e 0x281453089e501ca 0x6400a835a820f) (w 0xccc19382c48333 0xb14815873686b7 0x8f44a58be50dfa 0x181c4bb8ba902b6))) (q (q (w 0x135e2fe877909f6 0x1d443a990cb073d 0x48248d7820f0416 0xe7e11e815b0c4e) (w 0x44a2cfc3b11f35 0x4e8454f8a850ad2 0x49c2089ca6b0ade 0x2bea39bc37116de)) (q (w 0x256c091808302b6 0x15bc2e081132742 0x117c8aa408394d6 0x19c425b41138502) (w 0x112c65647cf811a 0x184415c47d58b96 0x18dc70285008573 0x14060f88d9318a2)))) (q (q (q (w 0x18dc2808523227d 0x22fc6c988111052 0x140611081751036 0x130472088f11455) (w 0x28142e587948983 0xddc5e4479592b6 0x1f5e0b591510456 0x1e3a022c045016d)) (q (w 0x1a6c50740b78d0e 0x1104376926b1472 0x1594335922d251a 0x1a1c230857f0eae) (w 0x17742308ee9016e 0x246c9308cbe816f 0xc9475945659436 0x37402480d88bbb))) (q (q (w 0x1934351866c8093 0x1f8e040818e8f1f 0x1d7a3ffc08120f5 0x8413a48358d7a) (w 0x21062e88262906f 0x435a170c6bd05c1 0x9ec721484b875a 0x1d7a440c6f7175a)) (q (w 0x3f41ac48918236 0x226674d8f3c912f 0x226476385d91add 0x68407b48ab9e56) (w 0x6866a0937a81ef 0x4dfa457c3f127ad 0x1d9c4df48bd8262 0x234606188cf9482)))))) (q (q (q (q (q (w 0x145451f48d5948e 0x145615686b91422 0x121e24382990d05 0x2eda471c33f056d) (w 0xa0463148e9991e 0x12c2478c6a30c9a 0x1584170490f9fa2 0xcfc27142e1800a)) (q (w 0x245613f836689c7 0x4de2474c56111d1 0xd1c48a404b8096 0x30c8d849158abe) (w 0xadc8db82b29247 0xcce19982b6924b 0x66c0ce91df0885 0x1ea105c20b041e))) (q (q (w 0x1ce43af407b813e 0xaae35e80810556 0x238a498c0711d69 0x3f41ab48e380fa) (w 0x1426284900e9273 0x1e6c5a984e71351 0x1e6e3bc86f10b2a 0x176e30e85db202d)) (q (w 0x1b4637886d11bb9 0x24ee3388711090d 0x13416286dd056d 0x392c3a64951852a) (w 0x1b741b1496b8e2e 0x109472287550796 0x25b61c687170c46 0x1a2e34580591bd9)))) (q (q (q (w 0x25ee31d829722c9 0x318430e81731539 0x31ca0b9d3710c1a 0xe3c235497d8fa2) (w 0x1d7a203c40724ce 0x15a45648f211eaa 0x34007875e9307 0x178c2e980098012)) (q (w 0x249c5f78b3a801b 0x3e3c8299050801f 0xe543a8835b0cd6 0x13dc3758b0d1dca) (w 0x174e3088cfa872b 0x1a0c3a391ed0e99 0x18ec14b8715064e 0x19ae00690168bc7))) (q (q (w 0x101a3a3c6130fa2 0xc343bc8a531306 0x3428c88671c96 0x348c0fe861320be) (w 0x3bfc87581430d8e 0x101e1ad874a861b 0x65400e880105ad 0x19ca00ec1bd037e)) (q (w 0x3dc20cac4f704fe 0x65216bc613278a 0xbfa28cd23f0dda 0xbfe388933f178e) (w 0x98c2ac807b0dbd 0x4bd452a88790686 0x261a03dc61314a6 0x9ec60e426184c2))))) (q (q (q (q (w 0x1e04131871f058a 0x19343d9869d0f6a 0x24413d827c8d8f 0x1ed428982d68123) (w 0x1b7e30985612556 0x21023a5c25f086d 0x200668585811eda 0x2954529852b0011)) (q (w 0x21e64a882ae9083 0x37fc658853d0011 0x1c44937863b067a 0x4c1c8df800892a3) (w 0x13cc004498399da 0x13ce76b935f0c96 0x9ec050833105d9 0x1be413d866c8c97))) (q (q (w 0x261e040875e930b 0xb9415b498d8d7a 0xc1c06942e585be 0xadc15a82e3263e) (w 0x249a171c5a10662 0x26fc4dc89c902de 0x11cc269498f8ed6 0x264e8768a169323)) (q (w 0x12fa4ccc38309d9 0x268e85c899fa42e 0xb52035c57100d5 0xcc413e42d58596) (w 0x26a65c988d68ae3 0x242c4b080b900dd 0x8ec9ba806f928e 0x25e04b82270466)))) (q (q (q (w 0x26d631492090011 0x249a365c6cb14c9 0x111474449b78472 0x21e44c382b693af) (w 0x4946b183c5064e 0x278613f873909ee 0x15ea4f8c51f25e5 0x214e4298bdd1bee)) (q (w 0x1ef49db91f1082d 0x251c00784178ef2 0x249c87583e924fe 0x191a007c761139a) (w 0x4ad482f85e70a1a 0x15d24f9c6130f7a 0x1d6c1b440cd819a 0x424c4c3818e93eb))) (q (q (w 0x98a4c3c12504a6 0x12406d80a30176 0x2ee19282c48093 0x183a4fdc0bf0011) (w 0x443a307c77f0ace 0xc8c2ad49ff865e 0x156e2168313065e 0x23bc40d83810785)) (q (w 0x2482501c8ed1176 0x3462504c9411b42 0x904216832f0646 0x1d8c4dc4a0f8802) (w 0xf344ff84369463 0x6b251ac7cb04b2 0x6b63d984330f02 0xc8c83286d51a5d)))))))) (q (q (q (q (q (q (q (w 0x10ce2168313065e 0x24c4194807d0ebd 0x10b40f681c9038e 0x1c220e3c2550676) (w 0x7262db85c30f0e 0x220f6c25116f1 0x1eec9ba85db069a 0x148c761434d8ef2)) (q (w 0x16bc4cf841a947b 0x217c8fb83f307da 0x23bc439903f147a 0x23b445d8d931312) (w 0x295618e91cc94a7 0x4e4c0368dc1107d 0x26243978d95028a 0x1b608682c91506))) (q (q (w 0x326a0a2c7bd0619 0x18040cb430d8562 0x294a537c1f103d2 0x1be43254a53844e) (w 0x44e35d81128c97 0x332190c8470641 0x1b7419940cd8c92 0x29c637e80088667)) (q (w 0x251a227c44f20dd 0x3ec253bcd491a52 0x434412b84b70baa 0xa8a541c5510116) (w 0x19cc33684450eb2 0x17541ae80088547 0x184c3e38f3b0bca 0x17561298fa686bb)))) (q (q (q (w 0x58466189f50b31 0x55c3af4485890a 0xacc02d89248bcb 0x2734302885293eb) (w 0x452a429c8e515aa 0x249c42993710172 0x1d7a05cd2bd2236 0x12619d8dc50092)) (q (w 0x4dc495985950011 0x364c38048538f7e 0x206c11092ad147a 0x1c0647688bb11de) (w 0x36844e68bbd17b9 0xde4227870112c2 0x26fc88d89c1124e 0x23bc3fd8989138a))) (q (q (w 0x4af43b688e514fe 0x1242a38030889f 0x12619d91728063 0x1c0619d808b056d) (w 0x1e22507c3cd141d 0x2a162df8a8b177a 0x96421a83230861 0x154c31082648863)) (q (w 0x32c43a68d1f0012 0x2d6438c8f390fd6 0x1f244c0838d180a 0xf2c1e6914d004e) (w 0x40402186c0886b 0x22ec46d83791ae2 0x23b447587fb1112 0xdfc80588ef11ca))))) (q (q (q (q (w 0x27244df89c117de 0x26244dc89c51366 0xbb427485568087 0x40605080dd263e) (w 0x1a1c35187630085 0x1de4818806e89d3 0x22ec46d8f57139a 0x294c96687fb1ed2)) (q (w 0x23bc47288ed11d6 0x10c1bf900b0c9a 0x27244df89272516 0x10e4dc89c51366) (w 0x19fc340848f2691 0x1d8c021406f860e 0x263a021c76f09d2 0x10c0b583078ec6))) (q (q (w 0x402021c76b2116 0x1ef43a344e98662 0x251c1298b788aa7 0x7e44c689cd279a) (w 0x1dbc2a986130686 0x1d1e02190770ec6 0x223a6c7632515 0x3a201c40323ea)) (q (w 0x1d8c472816b0376 0x1d1c3a6837f0eda 0x1dac8458cd30086 0x1d0422f8334801f) (w 0xa6424186af011a 0xa04519404395be 0xb142b38baf087e 0x1abc5d589850012)))) (q (q (q (w 0x2b7c14b82990c9a 0x42045f086d28377 0x10c83b81bb0e83 0x1d1e357864d1e8a) (w 0x15f43f5cb2704c5 0x120c357808d1d8e 0x1e843d58cfe8afb 0x1a04341875923ce)) (q (w 0x41da341c3c90ef2 0x195c74949818afa 0x9b42bb8e09056e 0x54c2cc88970eae) (w 0x487402f803f027a 0x8e41bc8e11245e 0x27244df89c114a6 0x120c2c486af138a))) (q (q (w 0x23bc3fd810d1312 0x23ac46d88e515aa 0xde63b1837f0eda 0x26041bc8763152d) (w 0x1dbc0078cd30e8e 0x24ac2204379a10a 0xe5c691884f0ad2 0x42141cbcad30906)) (q (w 0xde43b7800f0d5e 0xde68318fe4801f 0xd542b9826d17fd 0x23fc47c87fb15d6) (w 0xdfc4df86050f1a 0x18ec84087630762 0x1dbc00783790c9a 0x21cc20780088883)))))) (q (q (q (q (q (w 0x4dd43dd88ef14be 0x27343b680970ef2 0x18ec3888bc3137e 0x138c20740978ede) (w 0x297c20f80091962 0x103e3bc93750f76 0x25e1bf8763012d 0x250434c8b45081d)) (q (w 0x1c4404b892d126a 0x25e1bf876f0c76 0x26fc5f786050fed 0xec43b1841f8f0a) (w 0x25e0078441012e 0xde63b783790e81 0x2e2c3b68a031c21 0x2f0c4dc89bf0f76))) (q (q (w 0x1c444e28989139a 0xefa220c37f0ec6 0x25c1bc844117c2 0x25e669876f001e) (w 0x103c90786490b45 0x1d8c4e689bf069a 0x3c38880970c76 0x4a6a1bcc37f0ede)) (q (w 0x2340f383351d8e 0x1c44353893b0c76 0x79e70587570906 0xde43b193ed137d) (w 0x1dbc007809703ce 0x22ba04bd08519a6 0x15240044335844e 0x3d243a882ff259a)))) (q (q (q (w 0xbfe93787c70c26 0x3c31d8097210a 0x86c59f400f8ede 0x483c4a3864912c2) (w 0x27342968b5f1b42 0x27244dc8bef124e 0x27244dc816f001e 0x86c1c240978ed6)) (q (w 0x19244b087070626 0x3484788842f128e 0x1efc5af8da11ece 0x263c4e680970a5a) (w 0x1dbc4e489b92516 0x29ea04bc9bf001e 0x270420f86c1069e 0x5be4dc89c90b7e))) (q (q (w 0x26a456a83510309 0x1ea43d5843311ae 0xd3c4ff8d64869f 0x9443b7871f0782) (w 0x1edc2c7818c869f 0x10b419782a70daa 0x2a3c4eb8ede854f 0x9ec17180ef116a)) (q (w 0x9442df8a7d0802 0xa9a077c76f0d46 0x19fc33e82970782 0x156c3b642a784a2) (w 0xa9c38f834f0782 0x5bc32686a301de 0x14b45ef894704a2 0x27244dc928b131e))))) (q (q (q (q (w 0x25c2df800f0ede 0x24f49ac8934812f 0x25c4df40ef925a 0x2afc2f940978ec6) (w 0x183455785950c3a 0x5be3df87d11a42 0x2a5c22742a7939a 0x125c3ed857d054e)) (q (w 0x1d8c3b7800f012e 0x25843f2843e854f 0x9b4485822100fe 0x22d41ac91bb0c72) (w 0x1ca44518ad50ff6 0x2e414c876d030a 0x251c5ee8bbd15be 0x125c3ed911b124e))) (q (q (w 0x3c35792bd190e 0x1d8c2df876f0afa 0x42143698097054e 0x297c19c800880ff) (w 0x25204bc7110f92 0x32c404b87270812 0xcf431d87110f92 0x1fe007876f00fe)) (q (w 0x1f2c4a8857d00f5 0x1b5c46088e480f7 0x50c3d18bef0eda 0x3430689c123b6) (w 0x184c3e5919d1a42 0x1dfc0d1813a801b 0x34c13181df00fa 0x256246854b0142)))) (q (q (q (w 0x25448580692155 0x364419783d100de 0x1b1c7bb8a7d0802 0x193435192cd091a) (w 0x239440d938b1382 0x4a2c4dc876d11de 0x321c4a382591dfe 0x446c493800d139a)) (q (w 0x4af430987cb12a2 0x3c03f908500f6 0x1abc1cb400d8ede 0x363b1800c801f) (w 0x1b74152916f087d 0x33e403b8725068a 0xf6c0928f851b6e 0x1fc56d894680ff))) (q (q (w 0x26cc3b786a31382 0x1fe00689b9137e 0x429a04ac79706d5 0x10fc16280b98e3e) (w 0x1dc39283450dba 0x4947c28db719f2 0x9fc739413b87b6 0x22d44e08ad50c9a)) (q (w 0x1924119863915b6 0x14b403f813b128e 0xe44d989bf1372 0x263c00689c90ede) (w 0x19347a281ba8073 0x147409b407f8d5e 0xbf4395872d00de 0x4b4473086d719ca))))))) (q (q (q (q (q (q (w 0x1c1c38f8abf0532 0x1abc7048f450d02 0x1fc04583db0906 0x36549449230826f) (w 0x17f470886d70c6e 0x16cc2da859925a2 0x48bc2ba813d007e 0x8e44c489c5243a)) (q (w 0x23bc40d89bf1366 0x22ec4728a7f15aa 0x1c9209dc76d11da 0x4dc3ab813b01f2) (w 0x242c1ed807f1382 0x22ec46d9031019a 0x239447688eb15aa 0x249c4cc80f50eda))) (q (q (w 0x27243bc89b3137e 0xe42be8483001a 0x227201cc9cd0ede 0x26fc5de8bef0c0a) (w 0x3f4c1b540cd8f0a 0x19b4337897f09de 0x3d632686a304fe 0x276a066c785019a)) (q (w 0x1dba09bc9d326b2 0x33601c800d019a 0x19bc36b84451139 0x4ee326827f0cda) (w 0x2a5c5de8ba30ed9 0x26fc4cc86050276 0x1abc2be87851366 0x343b78039019a)))) (q (q (q (w 0x1e6c52f80088073 0xd9a066d3750f76 0x25ec4bf82c5068a 0x18ec32684ab04fe) (w 0x9dc0928542830b 0x107c4e083a31a92 0x26fc4dc8605030a 0x3344e681e71366)) (q (w 0x1dbc00680390e22 0x1db474488e48347 0x181409d8bc317de 0x4ee4d989bf1332) (w 0x2bd41b289451b05 0x1aa41f48e57128e 0x27044738b8f0bfa 0x409c14b87510eb2))) (q (q (w 0x181449d86a71c16 0x249c09d89990472 0x27340d189b3137e 0xe4388863b019a) (w 0xd8a01cc00d0ede 0x21421f413b868a 0xcc406e41a380f2 0x10fa0ddc23f0142)) (q (w 0x9de56f8a330532 0xa964bd8751210d 0x18ec19382970569 0x42143b18038854f) (w 0xb142b5843e8073 0x26bc519897b1e8a 0x18ec32684ab04fe 0x37d41b542e39276))))) (q (q (q (q (w 0x19b4337897f09de 0xbf632686a304fe 0x3401c8027060d 0x1dbc0b79080860f) (w 0x39c44a43398072 0x1f440048e7b1b46 0x1b8c8a683cf208e 0x273485187bf0ef2)) (q (w 0x3419c8763004e 0xe4183876f0906 0x3d142778d548673 0x193413f866d0cde) (w 0x2f521a7c4830d5e 0x29e40b6808b088a 0x46ec3b6890b113a 0x2ef45428a8f11ca))) (q (q (w 0x1d8c2df8927152e 0x120c3ed8339069e 0x9c18384970d5e 0x5b63b7800d0072) (w 0x1c4431d8cb1012d 0x1b4a04bc33d0f92 0x1dbc01c809702da 0x1ef43354039a10a)) (q (w 0x58487c416d8c26 0xc1e247829900e2 0x1dbc01c85532101 0x154c00780f48673) (w 0xd3e3b7800d0072 0xd4630981f9130d 0x20bc9d9845b1079 0x4e2c444802104e6)))) (q (q (q (w 0x23b41da879915aa 0x249c3b68caf11ca 0x1e242e483511332 0x32ac47c90bd14ee) (w 0x2fbc4dc8bbd1382 0x2dec4e289891366 0x341a7800f0aa6 0x1d8c19c876f0072)) (q (w 0xbfc8454021a10a 0x1dbc3b580210c76 0xdec9ec40218072 0x25e448e8a1d1aa2) (w 0x2dec1858a69139a 0x251c5eb89c085ff 0x1d8c4e489271372 0x3c2a982fd05fe))) (q (q (w 0x42144a8900504c2 0x8401387cb146a 0x363b7800d0072 0x167430385c3133d) (w 0x3c342fd8e2d07da 0x89c296869b25d2 0xe608082c48043 0x20da006c00d0e79)) (q (w 0x20c41aa83571952 0x87c04989f721fa 0x1fec439869b0762 0x413c4728a8b11de) (w 0x21fc30441018702 0xc4210fc50708f6 0xa5c20280bd064a 0x9741a142ff8e3e)))))) (q (q (q (q (q (w 0xc2e2778fd284bb 0x49246d1848f0ebd 0xc46131877f04c6 0xb1219cd24b0f41) (w 0x2c547c6434f9de6 0x88449443519162 0x3dec4584355901a 0x1aa426d87ae86af)) (q (w 0x3a2a1bcc755068a 0xd145f443859cc2 0xe161e68384872f 0x37321dfd31b0a21) (w 0x145c0b643d18b86 0x5bc429440fa0be 0x18840cf81d4883f 0x149c9c1885e833f))) (q (q (w 0x9c49341d59b26 0x1b9c3c844339366 0x11062df8a8b1d12 0x3a243c8802308a5) (w 0x8e2df8a8b0f82 0x2d4a227c3ab0f19 0x114e68280cd0e32 0x1fbc0ec81411e5d)) (q (w 0x2b7400441d99312 0x108c955445b8efe 0x1b0a211cf3f0af2 0x158490583c90162) (w 0x436a246c5ed0ef2 0x78c3db8e030e0e 0x16743bc878507d2 0x264444741e38bfa)))) (q (q (q (w 0x136e09e93930b32 0x2dfc0ac80571c79 0x19a406f84730cc6 0x4542698f7d0cca) (w 0x3e40dc8e031c1e 0x1edc93384db02ea 0x4b4436b872b0e0e 0x491485d83a30626)) (q (w 0x15bc4b0938303c6 0x27143bc87851312 0x206c439859d0b66 0x23b445d888911de) (w 0x18c02f88eb11b6 0x3c342fe855500ce 0x26cc8c9800d0ac2 0x6e64df89c90a5a))) (q (q (w 0x2e92269c0691091 0x31ba271cebb088a 0x2fc286902b0662 0x14367cc87b30f5e) (w 0x145e038807d1161 0x171c44684e31285 0x22242c489792636 0x138e2ce85b31176)) (q (w 0x40ac57a86dd09d1 0x236c0e44405880a 0x47dc99581748393 0x18c03381e309b6) (w 0x2f04296859d0aaa 0x342b08e231e1a 0x2224477881b10e6 0x8e451e88eb11b6))))) (q (q (q (q (w 0x78e3b688ed1176 0x49ea274ce171345 0x1a549dd8fd91dba 0x175c00445438d1e) (w 0x156e7589375270a 0x1f40eb819b0ebd 0x27f42f580a300e2 0x171c349456b867e)) (q (w 0x23b445d83b71cee 0x155449c84d28ae7 0x15de28f88ef0ff6 0x4c7a2cac7bf1d4d) (w 0x4f3c4e645a3813a 0x295c3b389c88b93 0x12fc940915c8baf 0x2f041e8867909b6))) (q (q (w 0x88451e84a50036 0x26fc4b0852d1806 0x22240068561138a 0xe043b688ed1176) (w 0x95464145f39312 0x26fc9dd89468c13 0xf4407e93528c1b 0x457433c8a3d02f2)) (q (w 0x257c47688bb0442 0xe043b688ef1036 0x145c89583288c43 0x57c0b08c170d86) (w 0x3e5c485862112c2 0x23bc40d89c5137e 0x4f44c483810eda 0xd2a324c00d1dba)))) (q (q (q (w 0x144c3ae859901e2 0x371c5c5864f07f6 0x15843bc93710f7e 0xcec28b85a281e3) (w 0x155403384da87f7 0x88431086791782 0x22ec444800d0ac2 0x14b41c0876d11da)) (q (w 0x3e5c1fd890a89b7 0x1f9431488b1027a 0x25846c880b10482 0x27144df860d09b6) (w 0x23bc40d800d0ac2 0x13ec4c483810eda 0x136e53e87b687f7 0x11cc6858e1d1805))) (q (q (w 0x3dcc6308f088a27 0x26ca2d1c5610686 0x1d8c0f1c96103c6 0x123c2cc81611462) (w 0x5860068de10ac2 0x421c48583c90d85 0x1de44d981e32062 0x236c47688bb001a)) (q (w 0x18f20f1c76d11d6 0x18864a389b3020a 0x1db447787fb0ec6 0x26e40b081e28c7b) (w 0x18f42f687631392 0x1db447588db1326 0x37842d19077257a 0x586369876f001a))))))))) (q (q (q (q (q (q (q (q (w 0x25841bf83b10041 0x26244e289cd1366 0x1b4c518925f0ec6 0x343b78de11e9a) (w 0x8cc2b9402182c2 0x24e4654826883c7 0x155418b80630576 0xec411c877d0126)) (q (w 0x26cc29681011fde 0x15844e489b9139a 0x23bc3fd88731312 0x1dbc0068de120ee) (w 0x1db44728a8b0d96 0x1d8c0b08021257a 0x1bdc9cf40218da6 0x3cc5a4816184c6))) (q (q (w 0x19343bc8c611e06 0x37843a6802081e7 0x25f2010c00d0ede 0x3f3c83f42698f7e) (w 0x1d8c4e68bbd128e 0x23c41348de107ce 0x63c12d821303da 0x1dbc1a1812b0102)) (q (w 0x96e01086d3001a 0x17cc17f83c10d85 0x129403480631216 0x3b742cc8473091e) (w 0x14b41fd860d0c92 0x27244dc8927139a 0x841348de10ac2 0x23b4444800d0ede)))) (q (q (q (w 0x1d8c12d92bd0eda 0x1dbc6f0874d0da6 0x4ea44e04021801a 0x1d8c4e689b3177a) (w 0x98c2e88587088a 0xd0c3f4812b11e2 0x333c9e2807b2356 0x34010876f0ac2)) (q (w 0x495c5aa862084b7 0x1b24080890b12c2 0x271497f813d1d56 0x1584667816d139a) (w 0x2aa44a34101801a 0x1fec08087cb1ba2 0x249c4e6904f11de 0x5b46f089c91372))) (q (q (w 0x843b78561199e 0x1d8c12d92bd001a 0x98c9b0875e8203 0x4045bd80b711e2) (w 0x162401093c5199e 0x343b78de10ac2 0x24e04983be8043 0xd0c1bc86b719c5)) (q (w 0x41dc2d187e11e9a 0x34010876f0ed6 0x10243b18432816f 0x2de01080b70203) (w 0x846b387630371 0x200c3b688ed1176 0x28c405b816b0916 0x343b78de10da6))))) (q (q (q (q (w 0xc5c10f416da4be 0x3c3429687350e56 0xb120dcc2391ace 0x4840d38eb90dba) (w 0x1e0c0fa80d6834f 0x40c40dc891083eb 0x23ac46d88ed1176 0x186c48b421f8eda)) (q (w 0x23ac46d821f1422 0x386450c421f8eda 0x7d410f8919148a 0x98c2ab82df0b62) (w 0xcc01684451efa 0x10fc4788d0f08c6 0x2d4c96886d7034e 0x5b40f0879d2152))) (q (q (w 0x378433a85610b12 0x23b444480210ede 0x1de405b88030eda 0x69e669800d18c2) (w 0x28f44e683d109d1 0x3c342ce84e30ec6 0x21cc4c4800d1ace 0x1db447688bb11de)) (q (w 0x1b4c4c98a3124be 0x23ac46d816b0916 0x343c21f421f8eda 0x166441d815f088a) (w 0x167426f8513111a 0x359c78681b90b66 0x222401086750b12 0x42a40f088ed1176)))) (q (q (q (w 0x23ac46d89930ac2 0x343b78de10eda 0x118c13141b98472 0x305c76e8ba5087e) (w 0x78c4a6425b9732 0x1dbc6f081b9143a 0x48420dcc76d001a 0x6e436942bba632)) (q (w 0x3784010821f1312 0x6e605b800d0ede 0x256452281e314d1 0x87c854825b0372) (w 0x843b78de10ac2 0x3405b876d1312 0x2dc40181a719a6 0x34e19880d2834f))) (q (q (w 0x10fc2ae807d013e 0x814815815f0a36 0x166438e80b103fa 0x5b410f41b98912) (w 0x6e405b88030042 0x37840d3871d0d9a 0x334c00685610ede 0x11145cf89c082db)) (q (w 0x3a345d2845504fe 0x171c447894710ea 0x28f45e083d10b66 0x16244e289890cf2) (w 0xd7a0d3c2210a5a 0x4cc36e83650e4a 0x269a102ce8d079a 0x270436b86a304fe)))))) (q (q (q (q (q (w 0x171c10fcd85151e 0x123c0d38205128e 0x3433a803d0532 0x69e10f8638807b) (w 0x16cc2e38cdd128d 0x14b4110803d034e 0x26e44df89cd12c2 0xd7a01ec00d0ac2)) (q (w 0xd943928299091e 0x4cc76e8cdd0dba 0x8162b08e8d079a 0x1b74047871d09b5) (w 0x3a341e68133040a 0x816010876f001a 0x2dc6f087630079 0x343b782690042))) (q (q (w 0x223210fd25f02da 0x17144448e0f21c6 0x17ec476859d0b66 0xdec116876d1e1a) (w 0x2734532895d1c42 0x14b44c4800d0b12 0x171c11681a684b7 0x14b412d8763128e)) (q (w 0x78410282690042 0x342b0876f2152 0x1dbc0068de11462 0x5b410f80b70da6) (w 0x333c40040b7a4be 0x5b62b093c52556 0x3c0c1a38337087d 0x4b34337923f0efe)))) (q (q (q (w 0x2dec478827f0c9a 0x840b680b70d0e 0x342b0876f1bc2 0x2c5459c8e388043) (w 0x2de79588991156 0x21cc54588bb0125 0x239447683ed07e6 0x89c80492e911de)) (q (w 0x26cc4b0837f0762 0x24e4c489c51372 0x25c2ad90810ec6 0x1b4c0068de10042) (w 0x156c84041a78ede 0xc8210fc00d040b 0x15dc446883d00e6 0x1df40c9931b05e6))) (q (q (w 0x249c1d882391fde 0x15842c489b91366 0x23bc43989890e4e 0x2a2c36588ed1176) (w 0x156c95e876d11ca 0x87c3b1800d0042 0x3d340f08de1012e 0x31d416282c7001a)) (q (w 0x840d382a50e22 0x82039c6d30ede 0x63a0d3c00d040a 0x4cbc04088e304ce) (w 0x2454004875f1c26 0x2ccc0968f731eda 0x25c31d85612392 0x21944bd86d4840b))))) (q (q (q (q (w 0xd9210fc7110d52 0x211417782c5068a 0x87c1f484150746 0x96e09980970ab6) (w 0xf5c1b487550d51 0x12fc12d86dd24ce 0x4e0c33c931b0266 0x78c43988bb128e)) (q (w 0x26643b688ef11da 0x26e44d98961136e 0x25c8408989138a 0x8403982050ab6) (w 0x1d8c006876f1bc2 0x2ac00442058da6 0x1543ac86a9259a 0x305c57a875f06d2))) (q (q (w 0x78c4a38c0f1732 0x26244d989990eda 0x347a685612152 0xb1436e90810ec6) (w 0x814152871118ea 0x1cc3b7863b012e 0x1b4c00680210ab6 0x4eec90f895680e7)) (q (w 0x1d8c5e140ab816e 0x55c3af88f1040b 0x37842b091c90b26 0x48fc22d425b801a) (w 0xa741f486a90efe 0x156c5e1864d187e 0x8404b80730d0e 0xdfc006876f1bc2)))) (q (q (q (w 0x69c12d848b0ec6 0x25c66980730ede 0x8120d3c76f0042 0x1c4463a82c509e2) (w 0x1cc01081a7054a 0x69e006876f1bc2 0x19342558297069d 0x37840d382051fda)) (q (w 0x842b080730ede 0x4c49b14073801a 0x96e1a9817a834f 0x499c3a582dd1c55) (w 0x142427b870505d2 0x17843c0835b12d6 0x1c5c69881fd0f5e 0x156c2b082d70dbe))) (q (q (w 0x260c95592ff02fe 0x27ba0fec2c10f8e 0x17840fe896d1a16 0xb5c38b8d310f5e) (w 0x5fc9e292ab0582 0x158401080730f8e 0x3c42ca4021801a 0x3c63e58dd080e7)) (q (w 0x3184118c1730461 0x27343df86d10ef2 0x15841bf83751366 0x188c30e8009001a) (w 0x3c344e4429d8042 0x26cc758822705af 0x344df89cd1c22 0x187400486130bfa))))))) (q (q (q (q (q (q (w 0xba63b180210c46 0x3ac42f487bf0461 0x1d7a118c5610ef2 0xbce859818f0256) (w 0x3417482312101 0x84311861d0012 0x88416b429d853a 0x24a4975893c85af)) (q (w 0x383a190c9331242 0x200c2764337a47e 0x17a467a82e9069f 0x188c30e80090dc6) (w 0xa74840800d0042 0x26fc9458092853b 0x125c14e82e98ec6 0xd7e01086130c4e))) (q (q (w 0x24c5e1850b24f9 0xd7c049c763137e 0x243138613001a 0x125c01086230c3a) (w 0x13ac2f2435f853a 0x3c2c4a38375a18e 0x26fc30e86230bfa 0xde600680210c26)) (q (w 0x251c2d084eb0585 0xde4112821b1216 0x26fc708892705c2 0x188c309800d0ac2) (w 0xd7c14e80210c3a 0xa842d082f28587 0x1d8c16142a18426 0x26fc16b8e108587)))) (q (q (q (w 0x1d8c01086130bfa 0xb0e161838105af 0xb0c179c0970edd 0x142c27e42c386be) (w 0x4b47b6435fa52a 0xb5c19043798ac2 0x189c30985fd069e 0x187400482c306f2)) (q (w 0xb5e00680210c46 0x453c190c63b1d81 0x1474707833f09de 0x18dc09985eb1206) (w 0x78c45d891f2036 0xd7c113876d11da 0x262427689291242 0xa7424b86270bfa))) (q (q (w 0x2416182d706f2 0x3401086230c3a 0x13bc190874483c7 0x242c4a3833f174a) (w 0x188c30e80090ec6 0x18dc28e8c45001a 0x23b445d86330b66 0x842fe82210eda)) (q (w 0x1db447688bb1daa 0xd3c16b829d0bfa 0x187400482c306f2 0x78c00680210c46) (w 0x2428c820483c7 0x3401086230c3a 0x78c3b18e10840b 0xb0c16b8497040a))))) (q (q (q (q (w 0x8430986d30042 0x78c161810083c7 0x272401e876e8203 0x125c01086270c26) (w 0x78c161829d0f0a 0x78c17987630202 0x40611c8354807b 0x24b20f1c48b1251)) (q (w 0x2872102c9411e7e 0x28c214ecfa511be 0x8142be82c3807a 0x188c30e8009001a) (w 0xba216bc03d0042 0x184c3b782d70c4e 0xb5e3b789810042 0xba6338808d2759))) (q (q (w 0x24a179c205143a 0x2417486270c26 0x3401086230c3a 0x12bc241914e8127) (w 0x24b433884570a8a 0xb5c75882f30126 0x188c30e8009001a 0x243a049c03d0042)) (q (w 0xb5e872909b0b1e 0x287422b808d065a 0x1584102829d0462 0x18740048613001a) (w 0x81601e80210c46 0xdd44a685fd1e15 0x84311861d05c2 0x1d7a14ec03d001a)))) (q (q (q (w 0x115c04690b305ae 0x341708375053a 0x188c30e80090c26 0x81483b87850042) (w 0xec464c40938126 0x252410d8962840b 0x89c4e9429d8922 0x237c0f142d79cd6)) (q (w 0xa820f1c29d05ae 0x12c216bc2e106ea 0xba60458547016e 0x86c22b8903123e) (w 0xb5c490892d044a 0x3404981e30012 0x187400486270c26 0x24e01e80210c46))) (q (q (w 0x237458a8fd115d9 0x3db4714857f0266 0x24b46798f3f08ae 0x342b0809306f2) (w 0x188c30e80090c26 0x1dba049c03d0042 0x3e490e813d1c3e 0x22ec31985b30b0e)) (q (w 0x24c2fe876d11da 0x188c30e800908ae 0x37a20f1c00d0042 0x2142738581192e) (w 0x387c25a84af1256 0xb5e22b85610906 0x16434580ab095d 0x1a1c16b85430a8a)))))) (q (q (q (q (q (w 0xb0c79f845703c6 0x188c30e8009001a 0x24c1c0816b0042 0x241c22b82e880b3) (w 0x8dc1108e6b1286 0x18740048627045a 0x2bb43af40ab8c46 0x38a40998fd1162a)) (q (w 0x3cfc22b8f6d0afe 0x2ac02c82c319e6 0x184c00685610126 0x84311861d0012) (w 0x1abc16b403d807a 0x184c01e86d280b3 0x3940cb40218042 0xf605981f103de))) (q (q (w 0x8fc4fe89fb01b5 0x24c2a080088127 0x3e3a055c33f13fa 0xa0433940dba406) (w 0x3a0439f850083c7 0xc5c4cf883f0c0e 0x8e429685bd0b6a 0x205445d83c283df)) (q (w 0x7ba0f8c86d10e2 0x312c0f884191096 0xce20f7c10d0472 0x23244e042818792) (w 0x15e470891f1044e 0x1de44e186d70bfa 0x30c55584e10f72 0x27342d989cb1392)))) (q (q (q (w 0x460c52a42c38b7e 0x1b495642e9a39e 0x21cc40d87fb15aa 0x18dc74088bf116a) (w 0x2ae2036c239021a 0x8e41b88bbf0746 0x764164904285e7 0xc86439881b0ff6)) (q (w 0x3a0445f806300ce 0x8e408683710c6e 0xcb42fe84e0865b 0xce608682f30a5a) (w 0xce44b987b91b1d 0x43417983e907e2 0x206c0ec91f685e7 0x18c033833990e6))) (q (q (w 0x14b431b8e81117e 0xd3e11c810d06e2 0x128c01a80bd0071 0x66c0ce84430a2e) (w 0xc4c0ef81db1262 0x141c4a5918d0146 0x8fc1a7888d09f6 0x13c4bb891b1752)) (q (w 0x16245df81ef0746 0x8e408683710c5a 0x125c16182f314c2 0x16cc2da85bd1312) (w 0x35ec0099094806b 0x24c441f8b2d027a 0xdc4189831b0816 0x76201cc3eb07de))))) (q (q (q (q (w 0x44b40bd912300ce 0x2384439881b0836 0x28c11f803920ca 0x141c8cd894b1236) (w 0x22342818ba909f6 0xfc419689770bfa 0xbcc530803507de 0x16cc2c4810d0472)) (q (w 0x14b44c485bd0b6a 0xd624b82c306e2 0x24c405e8ff11015 0x4e1a01cc3130946) (w 0xc1c498839f0662 0xe8c61581db0022 0x15b4008c627019e 0x77e31380cf0072))) (q (q (w 0x274050902b0415 0x2e1445d806a8417 0x21ac436887115aa 0x77c209806b8222) (w 0x33c10580390022 0x246c893862702b6 0x16cc2c4804f12ee 0x24fc5308371036a)) (q (w 0x262424b82c31e0e 0x20b401e4011806a 0x168445f882118f6 0x16bc42184fb0c0e) (w 0xc7418b899f1236 0x29840da862d0626 0x1ba201cc3ad044e 0x22ec39a8a3d1836)))) (q (q (q (w 0x21bc4388ad511b6 0xeb401c8f8310d6 0x14b424b8c4b177e 0xe201ec22706e2) (w 0x106420a8039874a 0x44113803d00d6 0xdc42de85b50f0a 0xb0c783893f14c2)) (q (w 0x4601a8989092e 0x421c5f282811369 0x189c11e815b073e 0x441f483f112ee) (w 0xd4783893f0ef2 0x4624b85b30586 0x30c01ac76714ad 0x13e4e48a67007b))) (q (q (w 0x3c1c4e540118022 0x21cc5f880dc80d7 0x22fc11f85470146 0x2b1c31b8ea91236) (w 0x3740ce80ba819f 0x151c05181bb03b6 0xba4754891b047e 0x148c4a580cf0a0e)) (q (w 0x2b5439740bb89f6 0x1c843d8886b1af6 0x223c4cf882523ee 0x16f42da905d10be) (w 0x40541d6810d1896 0x2ea405d40cf8472 0x1b6303806c8177 0x33c29180bb12ee)))))))) (q (q (q (q (q (q (w 0x8e42d990150746 0x35ea05dca1b14c2 0x2b540bd92ad0e5e 0x1ccc47088d71036) (w 0x4341d6840b107e 0x4461f583ef0472 0x5ec00d80191661 0x5040a588190fde)) (q (w 0x1c3c55e873710a2 0x6611c810d0222 0x6e42f8a630e6d 0x1c1c00c85231afa) (w 0xfc44bb86270f6e 0x1de405d83e907de 0x43411c8f0714c2 0x16f42da8409134a))) (q (q (w 0x485200cc06b1312 0x286c49f80bb8afa 0x4403580191e0e 0x1fec1644011809e) (w 0x8fc055401990e6 0x178c90a404f80be 0x252c2258b2b0792 0xd342ed8a511436)) (q (w 0x272c7f287bb26ea 0x462d980111e32 0x47fc0bd804f1235 0x1bfc38a8a58809f) (w 0x1bc4595868d0792 0x4dd42ed8a511296 0x443438fe50f76 0xd3450d406b8b66)))) (q (q (q (w 0xb4c95d406b80d6 0x11ec594817d0636 0x298c469886b15ca 0x16d482e885f20d2) (w 0x40ac4da40ab8b7a 0x30ac4bb86f702d2 0x10641d1803925a2 0x22fc1278873082a)) (q (w 0x281456386371236 0xe65338a1b0a5a 0x135c4bb90871c85 0x1de401c85fd0c0e) (w 0x421c440894a8073 0x17f44bb81119752 0xe449f834f03de 0x16f42da85b30156))) (q (q (w 0x1a5c3488a0514c2 0x4b343bc89850a5a 0x286c23791dd0c9a 0x44343806b14ce) (w 0x1de431381108073 0x272a055c64d259a 0x272c1b883f10072 0x1a1c2d980ab12ee)) (q (w 0x4450d846f23ba 0x98a01cc06b14ce 0xb146cc92cd03a6 0x2ae32689851102) (w 0x246c49f85a11905 0x8e42448303061e 0x1a0433f82130476 0x2ac17782970072))))) (q (q (q (q (w 0x286c8ee846f0c9a 0x44343862d0b66 0x3cba01cc06b14ce 0x4c75640ab9512) (w 0x2ac09e8d7b0b32 0x252c341828d0532 0x25dc3138ba90f3a 0x148c1d6883f00da)) (q (w 0x33c80a8c4b09f6 0x15f4241893f021a 0x16cc1b8876714b2 0x44343862d0812) (w 0x1ac5338a0514c2 0x1b64e58039092e 0x16f42da801b20b9 0xe8c1368b3c8037))) (q (q (w 0x246c9688673063a 0x294485f86f708b2 0x11443f7411194ce 0x21440a0814b1142) (w 0xdc43878abd0e6e 0x9c46bd417d821a 0x43440d87fb255a 0x23849008730833b)) (q (w 0x102c41f819d1146 0x252c088817d075a 0x1c1c00d84fb0a46 0x2ea449f87b7021a) (w 0xfac4bb80830c4e 0x1e142d9837107e2 0x299c5028a610d0e 0x1b44e583e90ef2)))) (q (q (q (w 0x6e01c806b0022 0x1954291870d0e61 0x24fc5288bfb019e 0x15f403f8b2911b6) (w 0x106452c886b10de 0x441b883ef0ece 0xc5c01c8a0514c2 0x272c0358a670036)) (q (w 0x2ea414887ea8037 0x24fc4bb84cf0112 0x8e41138ea91236 0x1ac01c801b0476) (w 0x4490980110d0e 0x4e147588d988023 0x49842978dde8037 0x6a01cca1b1236))) (q (q (w 0x1ae0088a2b0b66 0xfc451e8ae123ed 0x1bdc75f8e0e80db 0x98c9e593110982) (w 0x189c60b879d2152 0x102490a806d12ee 0x8e42b08a610c5a 0x108c3bc8a6706fa)) (q (w 0x13ec5158fa5127e 0x22a42e789cb1116 0x29840da87850b66 0x1b6008806b140a) (w 0x135422a931310f9 0x4b340794083973a 0x294435180898c9a 0x18c3b38a590106)))))) (w 0x28142c481471c8e 0x108c50d837d0ac2 0x107 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805979735667294212),(4,14631420108),(6,1736825),(7,127008694264009),(8,5131981991395531406129043448799285),(11,10330428900450345598981),(12,130868618302243909614698516),(13,76473708761174326143262840),(14,212523987742980980700956184073507477238047535863595024),(16,1761401),(17,8458074323586180646774985300869164),(19,12953264180),(20,1117018615965098104),(21,56825158892181096273461300),(23,9298276031765579112568),(24,4868318107489172927057026083856520),(26,131956831289399),(28,22655728753279063904936019532990826794405930991641),(30,136905304703031),(32,2150158270771006118231380328521732),(33,1040457422434017433),(34,9961593105865477586959),(35,84627500849881825581146119),(36,869299194304897169),(37,118211795296391),(39,25579044273763845265795729161249824199755123859476),(40,113262516691087),(42,1130498624762978356),(44,571994192540074015422585962549),(46,596749968981847515467665702964),(48,84626873552489231146950663),(50,84627943571735745849860101),(53,42041866001031754586023740451842433077),(54,344406965752965871645793546968218835886133),(55,70126220951342273057243279),(56,9731907719),(57,626470203914081488084904976437),(58,76473708761184221747839096),(59,103364361756724),(60,13490004103),(61,1040455223410696345),(62,9731907717),(63,1139537714687434953),(64,10268778629),(65,852710346684589247165231752211744337398090574960082451750157684039705),(66,13490004101),(67,626459623230327427493937692812),(68,42041703719476843025592541097754247221),(69,13490069641),(70,13490135177),(71,138001326964788),(72,4645167028451066063368178078105732),(73,596752993067360545410701729928),(74,9482765994895569223732),(75,132506655056065),(76,262466260059102798556430442500),(77,45199187740554295383354310704821764100),(84,981897979001675909),(85,1967554682499735617640499842826260),(86,9445858971761623122092),(87,108313439240333),(88,8191322758109539328135),(91,968391031363526813),(92,1044962122311000199),(93,74962256221646820488446007),(97,2040039),(98,113260906021007),(102,1139543212849553460),(105,6383294105168007757960),(109,626470506366942364320038092964),(112,381133200089176662834775445725604055498756),(116,6653175107998081659955541432721481),(117,139103321989175),(118,18135916674775919785852948),(119,594280135008082811167705833496),(120,1013431976244813981),(122,76171182113334440823947316),(123,7748474770410060284051),(128,67405547408241969445740569),(131,185593171259553455371316780602849397089811107699417101),(137,76171182104311844110925957),(138,207993875794555023565875363844),(140,84122639949876),(142,86321663205428),(144,117107988783156),(146,86321931657268),(148,84122639835188),(150,117108257234996),(151,86321663090740),(153,117108525670452),(154,117107988668468),(155,564561111289226873199542313024),(156,551303958872552108944966869015059511828486),(157,103366643712052),(161,9335133488917425873097),(162,9335133488917090214041),(164,693272114366997164340728242193),(166,67102393467518591308046478),(169,212945636025492529259076435972),(170,1085491220020125904),(172,1044931881714614408),(176,626470203987899995624784437454),(178,117658348617879),(179,1753143),(180,9150553418602596302968),(182,72544072586071780674412596),(183,626470203951006506377652371649),(184,137455128289455),(185,77380587588827383294763201),(191,123709488275657),(192,2040037),(193,1121514518138265747),(194,8892371100950236561460),(201,14020088499305101885472),(202,1085497267937902644),(204,227799103071303192964608630789),(207,8080390062947131596852),(208,1828862576704976956448257170321242866443624465),(209,127007083085961),(211,8449599695888791609477),(212,990912328974688415),(213,5192923328738741700998736051929141),(214,9445732870972190982304),(215,1117009819066105956),(216,116010960257179),(217,77380107928421827247038610),(220,39881525664830160638866940127193063583),(221,7674624744820420255880),(224,2039895),(225,2040009),(226,16980517057),(227,67102504287595721995206801),(228,4739078514648672952913756274100571299570466860),(234,8215247431306696700396243467370527),(236,8215069165220513699564082417418244),(241,1062977070777794693),(242,170159960956072912572372015517330179301396),(243,1085494518219350169),(246,869281050014056581),(248,6510915955380102107651694827659289),(250,4219177004745284363123610434470021),(251,84931650928313030515466272),(252,123709487784083),(253,10330469445491778330632),(254,8892344075504383074357),(255,557121078272726585324201902213),(256,7047372394819597934644),(257,707149264204210309),(258,864776898751209525),(259,15385039467770274029593),(260,31133566511757490439618580),(261,549693740342265190276438007928),(262,8191142586633432547473),(266,1265570875899158596),(267,8032775134194596046447699812532256),(271,623994626103868130385955635372),(277,9150287705672744706081),(279,5192918373956085552022920720212168),(280,1139528917520588993),(282,1008889889078911009),(291,14227923028),(294,17181909221),(301,693264860184836124417257054216),(302,594281042625100027280762216500),(304,1153045212618170420),(305,131956026753228),(308,9335133492215625195713),(309,32040297616812779986280454),(311,37783101291044110783127597),(313,1315079681447600132),(314,1315106069726666756),(315,8523427204579470901394),(316,11611185285),(317,15369347237),(318,96768164659336),(319,15369281588),(321,170157800778038081394164535987384625602564),(322,309517654397566402960028041248),(323,139104395968575),(324,517282369375194297971451101774061398040608),(325,14362280022),(327,17614360242809067532637432951517421589),(329,11953940565911115702276),(330,11745419399),(331,15503581351),(332,15503515783),(333,126458064961591),(334,864778000343506977),(336,532378598022481770165897535521),(337,6896603643066257636832965005320244),(338,1085494518688899231),(339,132506654728328),(340,119860929085644),(341,128103373414452),(342,16712016073),(343,127555161342116),(344,123709689569481),(345,127554490237064),(346,127555161342088),(347,127555161325704),(348,9150598493086072537208),(349,239478005799084820490659234402415346549747235487424518),(350,14020088505352818434077),(352,132506655138007),(353,39881200980361704985540437460145152054),(354,12483674284),(359,633901773896662860164956135581),(360,12987016787981905403921),(362,13577312602188096708653),(363,4706091022239727612371184884318261),(364,9445858997602965242055),(366,86871620378757),(368,968391030826279047),(369,1085494519158874164),(370,130307698565256),(371,70126147164360480325681288),(373,13422616648),(378,86440004095051986280595478),(380,2292169806059954760057502753415200),(382,72544072604080680618958900),(383,127005338362001),(384,12819341489),(386,126456656355462),(387,1040449722094067847),(389,1135039063399112893),(390,68010194902618253036880031),(392,39881525659877796018797595662346272900),(396,96718677547953526489161745),(400,324018750519761019520660949751326317352052903821492228),(401,12953460911),(402,11879702673),(403,16174686383),(404,544751954929949145337651363976),(405,132504104698031),(407,12953460909),(408,11879686289),(409,1085495065156059188),(410,29318849472630557497352212),(411,69219120722232883017269396),(412,324019390027097042060798242183677367295336591868870660),(413,12953460881),(414,16174817457),(415,16174686353),(416,9445818439364976550033),(417,8855477608954727702660),(418,12550823988),(419,12013690932),(420,5192920855881346659210373744984220),(421,102266595065909),(422,1139543211305935005),(424,594278322173016961999220916356),(427,8855437072709455069316),(429,16174760113),(430,1085491219684466845),(432,98417364869172),(433,103366039732276),(434,103366039601204),(435,97867541938228),(436,846774597487591476),(437,103365100077108),(444,968391031631585332),(450,72543998654944558195810356),(454,132504104468532),(457,9335020892328060756020),(458,633901773564567417596147302600),(459,1017933926738911284),(461,309519165776233375327597371445),(462,8227810860160369786912),(464,6936777502618954014772),(479,479138343962291096286975437379767795712031),(481,58491711151697928791387780509860093977),(482,842263300809064500),(483,139100906020916),(485,106115557072948),(486,106115556941876),(487,1139536063003525172),(492,139100905906228),(493,139100905775156),(495,7084410015748688412725),(496,9298023808194401632309),(497,5132066190663524683011429501534240),(507,9335169515514951745656),(508,106115691282591),(510,58337644381824382372290701),(513,633901772715913588719293292701),(514,39881383628532441987002146744643420212),(515,9445818464107209818298),(518,64985555771055928104198196),(519,139103322169494),(520,210469454010727376716709494813),(523,1139536614906896470),(526,8892371093252916764838),(527,626470203877197007136673505468),(529,1139542661550219465),(530,1126030763626078369),(531,96718677547956825695363104),(532,8892199941621991964832),(533,636364051456599902217600827444),(536,1153045212618539165),(538,72846340826361249666564148),(540,262473514794756239832910438404),(541,252565763055637102942576877574),(542,139104060186676),(544,8458666062854410707669097753575468),(545,80273342496888),(547,1531277205324800073),(548,129661463572743782413180940),(551,1711436584052023349),(553,1139543212245573684),(554,12027736550504854511622),(558,8892344074404870987929),(562,1031444175261311109),(564,3210116310531607601177),(565,77380587633869427754631340),(566,1026932878649892996),(567,1117019159009239113),(568,1026937276964839556),(570,257522661590296898781246423072),(575,626472924366119513522418909340),(576,279803768465896889575868178452),(578,302206469128548619865072564063342731255860),(579,1071984270166794375),(581,1008893188150665249),(582,5131999340088937375694972773343345),(585,569520428081687573873485299846),(586,57123774357347710670127124),(588,1116972981668618360),(590,136905305628891),(595,13135108711154585501781),(596,981897982155620454),(597,1085494519158644788),(598,1008892088639037473),(607,15053020595190753755202),(609,118211392823431),(611,113809252466820),(612,1008927826794635420),(613,1085491220020060320),(614,532378599793567362925697572997),(617,2271810634803806764752606127603721),(624,139104932839644),(626,77380144830940816575168676),(632,132506655170733),(633,77379997225455333127299232),(634,8855405539812126695476),(635,16175145189),(642,13577312604388730724423),(646,5192915901098505997706691645513873),(647,9150296712871999447073),(648,3925101313739088668212658934113614508121653279),(650,881488572200653370440024850517),(651,131951194415241),(659,12986944723789791436832),(660,792310943992125014241544708113),(661,126458535796936),(666,277323052425788736680382013444),(667,11363577191111229612061),(681,139103724904663),(685,1139543211775811797),(687,1026937826451808308),(689,10810269444492654731308),(690,6653244428708837631189820144926745),(693,596751481799333505087938134161),(696,779214006007242888),(700,131956362371276),(702,1080990918591979673),(709,279805582297411222430007156758),(710,4612068855185596981273),(719,11363757335096324431892),(720,10268844169),(722,586817734834426487486341054496),(723,623994323171292798251346698293),(724,567611759503734255396903468784800263159852),(725,467991207652127831931147296860),(726,108312969576589),(733,2535563671855448907461402672087084),(740,16913318012),(742,12839492374438441771036),(745,9445818456959310553295),(746,1013396238089912372),(747,16108011632),(749,1153060607526363293),(750,7674633752569565028492),(759,9445859002551438655694),(762,1135030266232471708),(764,77380550627777544346738844),(767,106691873013579375486484548),(769,15385147554160190070813),(770,1135023660840230966),(772,39881383643390443759082513017571754120),(775,1013430327111311517),(779,9298199461219823001693),(780,1135023664799686749),(781,111225344855152481691770897),(788,7933032301282316247190),(789,77380144799411770892738717),(791,4095636594410358423596),(797,16175145191),(799,716156463324733575),(805,9335083928977405091985),(807,15436906723),(812,13134644792563942072388),(813,4612194978516762591264),(814,959350842464444468),(815,1085493419445878836),(819,8597142120531425009812),(824,16175145161),(827,29319587432472646057697300),(829,619039843300095640392799936662),(834,125732454690528032190963780),(846,140752388317374),(847,37782326446710079747432477),(848,11806208971389683359769),(849,15638257893),(850,20771479608897131068781455433684934681),(852,76171551048213166906933438),(853,67101286662874168533590068),(854,8449599697538193727694),(855,15638257865),(856,136905372770529),(858,1139536614906912820),(859,11074052148),(860,16712016101),(861,15638241481),(862,10268778631),(863,440751388853116100960460701748),(869,1711506409751666741),(871,15385147543165073793044),(877,87971199107207),(878,11611185204),(879,77379738971038301529112766),(880,37783101241484723672686624),(881,139101979811892),(882,1711436584655921197),(887,72544035665544439613612189),(889,37783101282034713646121028),(896,1044945627421900945),(897,1135039063399170220),(898,1135037413527888044),(900,500914421643819640010504582637496452988972),(905,8892375605649576943782),(909,16644833376),(914,124807187431476),(923,8194373286363085913980289862074388),(924,90170222338100),(925,1044961022799544372),(929,132504104444057),(932,8892402629997059768496),(943,9798992004),(951,1884281),(952,8296198800007900205067314068193305),(955,122060220457095),(957,8892344039765556953224),(961,936843840987472005),(965,20771479608895619210494628599620116500),(967,129757876101284),(970,5030423864941664675653106268643384),(972,1032479775533247784055673954340),(974,72544072581568179503227039),(978,1153027620096680081),(982,7637690724276354719796),(992,1878069770600488980),(998,1445708812404367385),(999,1085481872896082073),(1002,309517654655852341340592898077),(1003,5030423855269040475974830789959702),(1004,16712081633),(1006,240188175866946180767973294100),(1009,87971199090821),(1010,968380033428332691),(1011,1769950938648330244),(1014,1751958533056086060),(1015,1823994134176776196),(1016,1842008532686258180),(1017,12987016787981905420305),(1018,1878034033720860692),(1020,3514653),(1021,3547445),(1022,1319590975911280644),(1023,1013427027099984005),(1026,3350797),(1027,3350799),(1028,3481873),(1029,76472675441731484377055377),(1030,1004420927289032734),(1031,1531277205727518788),(1034,3449113),(1036,3514649),(1037,3547417),(1041,227799103182078234648912281620),(1042,262470492037476332793191841836),(1043,3547421),(1044,3383583),(1045,3514655),(1046,3547423),(1048,3252517),(1050,84122438541444),(1052,30830043577577798159613956),(1054,14352044320389790793794),(1055,1783483730447679532),(1056,8486515702033475444889),(1057,1819512527466643500),(1061,96718234826099056733233197),(1062,4612172453920146628637),(1066,3383607),(1069,3547447),(1070,309514329667054482995764502548),(1071,14942340130748496445506),(1073,307041168527758110209454997532),(1075,1153060607257886927),(1081,3547457),(1082,3252551),(1084,8560127016499953066036),(1085,1878069770868924493),(1090,12138466567739165966416),(1091,3481929),(1094,262472003637517751443241058334),(1095,14610298737421724516418),(1096,959350843269759108),(1097,80273342496881),(1101,229254349103124),(1104,3514709),(1106,2109568691251538389290972765929480),(1109,986406530189959325),(1110,106390084249001693230407705),(1111,19647258425753687946420244),(1113,1873550777474744352),(1117,3514721),(1118,999917329071710357),(1121,633901772937315061547809603740),(1122,3481957),(1125,76171587910170068814889108),(1127,15436873824),(1128,16711942240),(1130,15033368672),(1132,968380033428299924),(1133,3481969),(1137,1085495064552153221),(1140,8486470664937689759878),(1144,127008962683013),(1145,527425932572828993108897931316),(1146,37783101322569309785497660),(1147,2531609),(1152,1134992872366907445),(1154,702640713217089569),(1156,720662262310944901),(1162,959376681726009396),(1169,136904230830167),(1170,1044961568394117254),(1173,70126220915305778919956615),(1181,132506654941319),(1189,1117012568181407864),(1192,1153054011261984961),(1199,84627500849889521692753925),(1202,65968618546274667738533336743011336213),(1213,132506655146159),(1215,70126147164364328548991125),(1217,9445818456958974992544),(1218,1139538264443338925),(1220,67),(1221,25692071995771171616587805),(1222,10268852361),(1226,116556286443604),(1227,1013428127953821748),(1229,1139534415213011077),(1230,2535541386515820116629436045139988),(1231,2292174755704676234238833057022001),(1232,1139543211977195725),(1234,105556941905945),(1237,671105071203450965),(1238,37783101282034713646080029),(1240,76171477175631088907124789),(1251,1315079681447600149),(1256,1153054010187808927),(1264,1085493414815014964),(1268,65968618546274667738533336743011303429),(1269,77380587633869427754893516),(1271,1130509070056456244),(1272,12986944727638216351775),(1273,76473413563732299667996829),(1274,1044961570743156872),(1276,990910129816969369),(1278,72845344589573134576918664),(1283,1116972980930379896),(1284,7932969229994395156504),(1285,9445872498503692271774),(1287,106113543675956),(1295,139103321694260),(1307,257520848090832965900827885576),(1310,12987016787981033013279),(1313,123709756727431),(1316,138555176222816),(1334,96716463916146683877253149),(1335,389329885011952274136308944037612114558990),(1336,1139541012484047021),(1337,5132068674705623946038599567777845),(1338,2892057),(1342,12953575596),(1343,3416421),(1344,34156213174255431426113604),(1345,70125999572398989697589393),(1347,118211594543302),(1349,3416445),(1350,37782068079683264107937804),(1360,7822108621017824526366),(1361,9335137992516717682876),(1363,37783101322570960462381136),(1365,139104932954332),(1366,869282149525799048),(1368,1013430326977044532),(1369,9150310206077084893214),(1370,3121473),(1371,9445872513898733871156),(1372,139104932823228),(1373,139102986444852),(1374,25691887528330433447272470),(1375,1139542661952815261),(1381,1153058957990305951),(1382,141295566651456),(1384,2040049),(1386,3416405),(1387,30528956027997586176090129),(1389,34155881083312061513474077),(1392,2892097),(1395,1878031834496139284),(1396,1040449725517078678),(1399,1116958682648092697),(1402,103915527053364),(1404,122416283436329225825755142),(1405,5866771764703841648776),(1412,689132662241542196),(1415,103364630306868),(1416,117110606028852),(1418,968384434159108228),(1421,120960709206164),(1424,103363288014900),(1427,1044947826982305928),(1428,3416373),(1429,9445872508949925167261),(1433,968391031027605556),(1436,959379434061930643),(1439,29319845709414273399390228),(1440,9297843613625530097688),(1443,1013428126947205273),(1444,9335052421375286984858),(1447,72846562326919316090921136),(1448,1153060604707446836),(1449,139100905914420),(1456,309517654212968340239942066196),(1457,4612100382582213353492),(1459,196271215050812),(1461,37782326334113491791937556),(1462,959379434061930644),(1465,124807187562548),(1466,1157562007659642944),(1467,37782326356634788933599264),(1468,720662262310830213),(1473,711652310518341665),(1474,3449161),(1477,140754468847838),(1480,124805576818740),(1482,194072191664188),(1483,37782510945682611908288544),(1484,968361341596360756),(1485,76473708644076886600646708),(1488,12581147876616525348872),(1490,8117535783463230349364),(1492,1139531116677685405),(1494,9335097462319832735908),(1496,229254349103172),(1498,1589824000480419869),(1499,118211795796118),(1500,2292152473388247490218667104722969),(1501,240188780772618394743259725856),(1502,1080989263283986486),(1503,19647332235249631598215188),(1504,12987016787981905764384),(1508,27808430049848174638710804),(1509,1445724207446794300),(1511,1153043563350843549),(1515,37783101282028116576018457),(1516,574473397570256365454703108116),(1517,37782326446708430479990809),(1519,68725181423645),(1520,4612122914324849532953),(1521,208923115102300),(1522,8191196629828961018006),(1523,8855464086055177527368),(1526,15975560442164677910548),(1536,34155733486841473699938324),(1537,99136086640987943144570948),(1538,106115557081140),(1539,1139542110049198132),(1540,72543740499637508886487197),(1541,279807698323500492044639010848),(1542,34156139369260889183625233),(1545,279804977834523939713378205728),(1546,99136086627470547662479430),(1547,120410818732189),(1548,10330793705214771929108),(1551,30528070422134866594439173),(1553,7379400274594278998037),(1554,7822320286348798533641),(1555,2695449),(1557,8117414155484079988869),(1560,240188175608732309326825422865),(1561,240188175866946180767973277704),(1562,9335097462319832473764),(1563,186930197864468),(1564,864776896871931929),(1565,1265562078530797588),(1566,25692182676224067458203656),(1567,1085494519158989007),(1568,8322211925),(1569,16913186940),(1571,45640344274198570702413844),(1572,154487558414356),(1574,279796514173050885457527865361),(1576,160950945523554989120541605908),(1579,472918787079029052231194509337),(1583,122060220833942),(1584,1139542661952872654),(1587,37783101264017566357487648),(1588,84626873647068671813681157),(1590,66498779238544706425299091),(1592,1031445275242340485),(1594,130856783405215),(1595,990910129816969268),(1596,1927573629621936148),(1598,34155733486830477845659665),(1599,279805582297442755326731616278),(1601,4868332964281059952614886513688712),(1602,29319845709414272392757277),(1606,186926976696405),(1609,1711436585461260333),(1610,5111711971772292256281481385705525),(1614,887312490618208308),(1615,118211795402847),(1616,8302025743298712887456),(1617,118211795779732),(1618,96718677547953526690521113),(1619,4612194980716792684617),(1620,1711436585461653564),(1624,9445818464106941358256),(1625,968358592548855860),(1626,5608481308422950846488),(1627,1531292598487195668),(1628,309510700675734118446720516104),(1629,1153027620096704657),(1636,1022438075987951764),(1645,8458131272757476334895087089262644),(1647,689132665597231156),(1648,91819959591047),(1650,131957302001805),(1652,37783101291044113199308873),(1653,1135012671898640437),(1656,87971199107205),(1658,990910129816936500),(1664,968361891083739188),(1667,1153045214095073440),(1668,1044962122310688903),(1674,111527576292024697709862929),(1676,783720903834050612),(1683,1135012671898640540),(1685,123709488251030),(1686,138553901154391),(1688,132506252443855),(1690,140754468593854),(1691,74962293115141568198664312),(1692,227806659411078104409348145160),(1693,139103322169557),(1694,1153039715060154527),(1697,74959156763273936035553305),(1698,6653437518339196800118881595760708),(1701,1085485720649588893),(1702,9298059818841827450941),(1705,102762421323924269040902169),(1710,37782916796577929578946591),(1711,1878069771674361916),(1712,99136086640974748669124625),(1715,106389641527147772022104089),(1717,9445872498501812912180),(1718,309519165702428384634584989728),(1720,99136086640987943144554504),(1721,29319587378422851043532808),(1722,623989487578789411657870393492),(1725,14647012062339038109700),(1730,1589839395522650204),(1733,5030515478852723785504544193970192),(1737,12986944727088862855199),(1738,84627943571735746252578835),(1740,1117015317564457080),(1741,77380587624848482054406264),(1742,227806658968459833280643145748),(1743,67103315944335515105501319),(1744,139102650900639),(1745,120410953269398),(1750,139102516682909),(1752,118211594543305),(1753,77380587624847383616520312),(1755,139098758209588),(1756,309519165702320285048851537928),(1757,8560320698774203703348),(1758,9150589481488032718968),(1759,14942159953224739758086),(1760,11806208971939372064785),(1763,139103120662718),(1767,9335079439120800653364),(1769,130869688240410236721250326),(1773,9150553421901131186296),(1776,1040453574143418569),(1777,954849988058488855),(1780,5756068781163868618805),(1781,11437233557518913232918),(1783,959370086669557812),(1784,14020088501504192159789),(1785,1878056576125411405),(1789,12987070831176628543513),(1790,1135029716073283614),(1793,168797668150216573936684183442075429158916),(1796,8781695141208057897161),(1797,1085494518957662409),(1798,1080986520544739358),(1799,990910129817288852),(1801,108312969494662),(1803,96718677547955176494858271),(1804,99135754568056224505602065),(1810,1085495069048881318),(1811,4462669912998103529001676059066508),(1813,4624916815565301358699710700879925),(1815,76170591758968490734878868),(1817,4219248806174810695723536633364614),(1818,72845418376549429549342860),(1819,59243416400315122732539956),(1822,999917329072046230),(1823,160950945671164970507236982804),(1826,132506050896044),(1827,2109568691251464602314677927723016),(1829,140751918473423),(1830,41209272787183186882486129329675902996),(1832,8412674679794329354372),(1833,139104932700348),(1836,8191322758106250936466),(1838,68916815457832183499653268),(1840,1080950232232017972),(1842,37782916652445147639250976),(1843,160949132097887043033489416200),(1844,1004420928631373854),(1845,1004420927825969182),(1846,9335174029560946065580),(1848,111225787599528250737033264),(1850,240186059361313636029634420761),(1851,12987070831177568362525),(1853,8154415732221512163463),(1856,240188780329855988082560630792),(1857,70126220933327874010955926),(1860,1878069770600489028),(1862,959372834509135924),(1870,8892375589155761168519),(1871,3925101313739088702876491449669232917922283552),(1872,138546787024920),(1874,1080995317645164735),(1876,1117003217701371920),(1878,118211661054084),(1883,96717644530288698296041501),(1884,959370085729984564),(1885,871608923411475773052359835680),(1886,13134644787616005333065),(1887,1067478469435760772),(1891,14698602694),(1892,107605171312670934074556420),(1893,11437274089914821238809),(1894,12544240884268098854917),(1895,1076488417469587590),(1898,12986944728737324933137),(1900,2040033),(1902,1080985420899664029),(1904,122406174453910658544091140),(1908,120960709206212),(1909,1126036810470269087),(1912,77380144848956865694474416),(1913,124258908332084),(1915,2040001),(1916,12544240884268099248148),(1918,940931148534558564588303261728),(1919,1153045214095024288),(1920,1531276106215890964),(1921,1126026915805282482),(1923,2072825),(1924,120960574963845),(1932,16980582641),(1935,111225344855152483302383633),(1937,614084758264845706201608011896),(1939,106390084321065883868045337),(1940,37782658542155949306093600),(1941,118211795869897),(1943,84628386334138555909193748),(1946,12544222866020157857817),(1947,1535760462040702996),(1948,1153054010657718447),(1950,990909029500035205),(1952,9335137992517186986129),(1953,14698602646),(1955,544758000333796956032067608629),(1958,118211795476633),(1959,8301958157964865118341),(1960,37783101291044113534853193),(1969,9335178530960543547549),(1973,118211594543254),(1975,237502900961340),(1977,127008023134415),(1978,16712007905),(1981,122060220809351),(1982,1080994217999245484),(1985,96717644530285399425548319),(1987,93091900179186579986096153),(1991,9335137996365948010660),(1992,118211594215559),(1994,1753174),(1995,84628386370167902683971601),(1996,9445858997602965242062),(2002,1139528917520195737),(2009,11806208974138932191257),(2016,138554573168781),(2020,1013430877135978650),(2021,8855473093258928529472),(2025,1135039063399170237),(2028,1031445275377049801),(2033,37782510891631169438613533),(2036,15385147538217069944852),(2039,96718677692073663508422681),(2040,9150292209824074612856),(2041,126459138834519),(2042,2150175606465101724096830399414301),(2044,13422485576),(2050,123709488111775),(2058,25692072022796618007052313),(2059,140754468716764),(2063,15385147558008480768045),(2064,131957436235919),(2066,96716463925153882997776413),(2067,1085494519158989001),(2069,12819202207),(2071,139104396042430),(2075,12986944727637813633041),(2076,623994626140793147029368209580),(2079,12987016787981436035104),(2080,1130524467044843668),(2081,14905446628856175190060),(2083,5192923331761425220952177470046368),(2085,37782510914146418796437529),(2090,1139534415213011092),(2091,623989487689469876100127727749),(2092,118211795869846),(2093,9150490364358582894712),(2094,123314344747336099095494722),(2099,309519165702428384634585186336),(2104,1085493418036633764),(2105,1531292598890307652),(2108,126458870366263),(2114,1753209),(2117,2031830),(2118,16644243480),(2121,8191322730618124664967),(2132,8523395679382683246727),(2133,84626873547985631385362440),(2141,96717644530288698027540505),(2145,15384967396431199903769),(2149,126457260597391),(2150,8296198800007900205062366265868313),(2152,8302034753246343700625),(2153,1711436585126060123),(2154,1711436585125765173),(2156,96718677764131257546375213),(2163,1585388571379499040),(2165,139103322169534),(2169,126455515504777),(2170,1711436585125814331),(2175,1139537714419056815),(2188,139103321989273),(2192,14020088505352482988085),(2198,84627500849890621204365319),(2200,1884247),(2203,53199193144132843315757192),(2212,9335178522163913654445),(2213,139102986444957),(2214,139101174472756),(2216,9150287705672744869909),(2219,5829873772402676318229),(2220,309519165702374330993159118865),(2227,9150598491985956544632),(2228,9150598490336890331256),(2230,227806659300505728557372325908),(2234,2031703),(2235,2535581005434108737882547497992209),(2242,131956831289431),(2243,309514329408669435185888149524),(2248,279796514173059892656782622737),(2250,1126021966526398639),(2251,5111761501465225093730987721425028),(2254,139103724904655),(2257,8265145769249046364316),(2259,136905304703072),(2266,12581062299976127127581),(2268,37782916742518789185642525),(2269,12987016787981905371153),(2270,2150098845719631791801134525636612),(2273,1116958682111189017),(2276,1040449725516685447),(2277,37783101282034714451451936),(2279,96718234970215894479208465),(2281,9335169517714511872120),(2283,707149264069992584),(2286,9150666049822886010953),(2295,1085497268072390820),(2299,8194885795656482901275589967519776),(2307,84627205701971148200394772),(2314,136354877866039),(2317,2292169798806215334382848591446033),(2322,37782510824072227158482973),(2329,66498779238544706290983045),(2333,1961803823506102849459480448224586518935529353112981749766),(2335,1031444175731146949),(2337,1116998264529788953),(2339,84627500890423567606530065),(2340,75566055071188231870718099),(2343,564563529583925776382690467982),(2345,69823804943402543954854023),(2347,127008022716548),(2350,1315106069726666765),(2352,9150485859658302169097),(2353,7674638247921714298889),(2355,105565935476894),(2356,67102725648525156399890567),(2358,12986944719391476154397),(2359,132506655138011),(2360,8194885795656482901274490455908384),(2362,8194885795656482901272291365355549),(2363,3568273057008844520987282489614879135558271005),(2369,15089733919008555704326),(2375,594281345004146902877802709192),(2385,33853833920188962826453008),(2386,15385147562959034818633),(2389,122060220833990),(2390,84627943571747291191779350),(2393,1153053461439013079),(2400,1153060607929049303),(2401,16644882552),(2404,106691098164737344025075717),(2406,1044962122311327951),(2408,139104060407996),(2409,122060220711091),(2415,257520848090801439051752808456),(2418,139103322210519),(2424,1035942826683719814),(2429,1711436585126076507),(2430,208923115102268),(2431,123709488275606),(2433,8302003220352303620249),(2436,96718234826097957221376017),(2440,1080981019094589574),(2445,12987070831176427577376),(2447,7637744768020833730696),(2448,62569032400989367489888392),(2450,37781330218940710730891296),(2451,123709756727446),(2452,69219231389185426411004063),(2456,240188176051413634149855207444),(2462,37782326334112942036033556),(2467,8855446084306689687696),(2468,131402243891334),(2471,10367430497531830239240),(2475,72543150154257864512987270),(2476,4612194980717128228937),(2482,14647043593583743614985),(2483,1878069771674361948),(2486,623994323614149801949261340872),(2489,15975173132047370936345),(2490,139104395911375),(2495,999917329071644804),(2496,122060556394709),(2497,12986944720490987782175),(2501,1878056575655550996),(2505,14647012049144898576388),(2506,1010191112170186327141122588703),(2511,71335183677961896652873934),(2518,8892375595753301155976),(2519,9445746393866841890961),(2522,11363464595622852763668),(2524,9150598491986426708088),(2529,1139534415548571808),(2530,123709488251015),(2531,8302025743298712567953),(2535,138553901154359),(2538,76169411045737387634442396),(2543,954848891298914397),(2553,8855513638850856059080),(2559,140752992264399),(2563,309519165702374330993159348249),(2564,1139528367697264668),(2565,8523364151436311257238),(2573,4685801187111571103467229456957588),(2574,68916630976878448095764628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721270 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123448d8d150c35 0x20c4bb8c1704c6 0x286c5338fa5127e 0x11ba041cd990846) (w 0x20c34391dd0112 0x108c50d8a670ac2 0x136426f89cb1b32 0x8e403684bb09a2)) (q (w 0x286c2968fa5127e 0x299c0088a2b0846 0x1d9c4e5406d80d6 0xc5c31785a48107) (w 0x106442583a514e6 0x22fc4398779082a 0x4c4440540898c6e 0x158431382ff2152))) (q (q (w 0x3ce1f889ca819f 0x19d404480cf12ee 0xdf411c80392586 0x286c2968fa5127e) (w 0xe65338a2b0846 0x11bc32692cd02c1 0x167401c868723ba 0x286c03684bd0b36)) (q (w 0x4451585b30846 0x46783806b14ce 0xe629685ff0c6d 0x11cc45f8bed176d) (w 0xe629680390c6e 0x5d2035c6eb0e91 0x206c00c9025237a 0x25dc45f806710e6)))) (q (q (q (w 0x17f431386371d02 0x4141198a0514c2 0xebc457406d86fa 0xe441a54089820a) (w 0x13bc32792d10eba 0x110c4a5923f2392 0x5a408d8f431ed6 0x15fc2c08f090ef2)) (q (w 0x1b42c941118ac2 0x1604088893f1bd2 0x108c50d852d1e12 0x6c533856112b6) (w 0x6bc50d406d9456 0x58652c846f0d12 0x158408d91c90885 0x256c2e0806c82fb))) (q (q (w 0xf7a036c0110b66 0x1ee42bc81ab0dfa 0x30c55584e11572 0x4420485b31e32) (w 0x49c2c0401180da 0x15844ad806d927e 0x23dc027419d9456 0x38fa0d5c37d0b3e)) (q (w 0x4e4a0e9c37d12ca 0x223c0e9813f13d2 0x21c440a88bb2706 0x8e41d88fef10da) (w 0x2db44a541d386fa 0x34dc6d888ab1e46 0x3cc0e941db8ac2 0x286c079ca0514c2))))) (q (q (q (q (w 0x195432b8eba83bf 0xdbc6bd8e65111e 0x2e1445d82af051a 0x21b4438826d10aa) (w 0xec4213932510d2 0x7be11c837d183e 0x11dc222934f02f1 0x41046bd93650a3e)) (q (w 0x1aa441f88250fde 0xfa41f783eb2086 0x307c07c80fd03de 0x18b420489cb0356) (w 0x8e45358a0514c2 0x294460b863b06fa 0xd6c16282c709e2 0x25dc3138c75054a))) (q (q (w 0x286c961871103be 0x170c2d9819d03b6 0x256c2df8a2b0b6e 0x6760088a6b0b8e) (w 0x3cc036c56100d9 0x2942079ca2b1436 0x1c1c38e833711ea 0x141c4cf41ab8f6a)) (q (w 0x435473886370e56 0x2a2c46d88bb0db2 0x21bc4388a5123ba 0x6e4213833710d6) (w 0x42a498881ab07d2 0xec45028a610c5a 0x8e4533852d0ac2 0x189c60b8a1b00da)))) (q (q (q (w 0x25dc4e592151396 0x272a079ca2b01e6 0x2db407c81ab915e 0x89c6d888ab1296) (w 0x189c60441b98ac2 0x1f8407981b912ee 0x16dc515895b033a 0x16fc2e383b10b86)) (q (w 0x18b420485b314d6 0x1a2401c40f38022 0x27244e189b91382 0x30c2958623247e) (w 0x4e041be84450bfa 0x249c58d80f91dd2 0xe20cecb1b024e 0x25d44b889670d22))) (q (q (w 0x30c1b888af1242 0x674316848b0762 0x4e042fe862d0916 0x49c07c8ee9088a) (w 0x6769c086271636 0xa744a188af128d 0x4e040ce86270812 0x6761d88b1b01f2)) (q (w 0x6720dcc4570af1 0x4e0477481b90b8e 0xdf401c419d8b66 0x22bc4e640398472) (w 0x257448082331bfa 0x1a4401c8941024e 0x67450e8a5b14d2 0x17f422280f90372)))))) (q (q (q (q (q (w 0x16cc9c08ee91636 0x1d9c30240398186 0x3cc01c85bf132a 0x3b8439b419d8022) (w 0x6e60868371157a 0x186450e87670585 0x67451680c314b6 0x4600880f30072)) (q (w 0xdc455e814b0371 0x3cc0e180108073 0x4ca2008c0f315a2 0x189c3ce40f38c4a) (w 0x18fc101875e833b 0x392c11785ee8373 0x127430986410562 0xf7432541df8f86))) (q (q (w 0x40ac05e814c83df 0x8fc5f28c95058a 0x80e00888d0829b 0x8be29f854b0011) (w 0x77e3ec80c303bd 0x260a101c5b30406 0x415455187d30396 0x9c698885808397)) (q (w 0x158430993c503fa 0x4452385b31456 0x143c60c42818406 0xcfc30a82b913fa) (w 0x52448d8f4104ae 0xa4649f810d06fa 0xdf40a48c271ac1 0xae6038875e853b)))) (q (q (q (w 0x132c3e3862b0011 0x43fc20142c38486 0x27cc87587bd233a 0xb26121860f0c26) (w 0x376c23292fd09f1 0x30dc33942d38012 0xb4c0a6827b0df6 0x21443fd88a111fe)) (q (w 0x2405189cb1f0e 0x1a8c3269169259a 0x10249618c4d1236 0x29441d8810d06fa) (w 0x90c1868a1b280e 0xb0c1648a6b14ce 0x16cc49f86130c1e 0x441018a470502))) (q (q (w 0x9ee16092c2829b 0x173428e86751a89 0x229c32389f310fa 0x18c9b282570fce) (w 0x30f46ca891b00ce 0x112c4098883053a 0x286c52891dd040e 0x1e140a184170f7a)) (q (w 0xdf40da8a050b12 0x299c309893f021a 0x5344bb850f04f6 0x16cc0088a470502) (w 0xec40d542078406 0x25dc287820714d6 0x24fc140810d029a 0xac4981414d8406))))) (q (q (q (q (w 0x56c3218ca1264e 0x6ae1298615168e 0x44523845d0299 0x291a103c2030b66) (w 0x95e10180110c26 0x33ac1f080c701a5 0x6941a18c2b013a 0x159c7e4852b1486)) (q (w 0x190c86893c722d2 0x7e44c682532786 0x1934966855881a7 0x2964528800f0d46) (w 0x110c7a787671952 0x21ac07c8a8b2126 0x88c18e8419115e 0x29ac1d880d31236))) (q (q (w 0xdc41f881f92786 0x299c12b86431396 0x94c0d58977040e 0x291c20485b3029a) (w 0x22069c0110406 0x1f4c4d092c10ba6 0x6967a38580829b 0x34ec8758c571455)) (q (w 0x4bfa0d5c37d075e 0x172c5158561034a 0x8ac0d58a6b040f 0x4452385b3127e) (w 0x88e10180d312b6 0x14aa12bc3130821 0x153c2a4800924de 0x29420aac1551a62)))) (q (q (q (w 0xfc421382819796 0x25dc4e58c710432 0x28ac97f8f4d02d2 0x299c9728a6b0b96) (w 0x256c1d7822302aa 0x441018a4701a6 0x16fc4f340118b66 0x352069c9d513b2)) (q (w 0x44da06ad0cb25e2 0x16fc5144203864a 0x2d04497422394d2 0xac65668772853b) (w 0x852161c0110f0a 0x51c07681750f0e 0x274c34689a51366 0x48fc00489db08ae))) (q (q (w 0x1874311844501f2 0x3ba458d8101101a 0x279c4ee80d32702 0x205a10ac0c30b66) (w 0x3b40ba83ab0392 0x3bdc10a41c986e6 0x85477b8928842b 0x30c46780110586)) (q (w 0x960128292842b 0x5ce0b9823113d5 0x16cc56687790036 0x1e1410a801113ca) (w 0x17048a5895a8463 0x28ac2d989e50587 0x8540088a470462 0x42a4478875e8463))))))) (q (q (q (q (q (q (w 0x35ec0bc42c98ac2 0x1f419442d3a6ca 0xba61209233013a 0x66c63683fd03ad) (w 0x4b7a08fc241023e 0x66e50d891b24c2 0x140c8ee88850ac9 0xba44468a1b0a0e)) (q (w 0x29842c481e11812 0x17f40d38a67140a 0x95424a923283af 0x229403192612506) (w 0x272c16e8e3d08e6 0x470c24b893f140a 0xbce0d3893f23ba 0x1c1c22290410f6d))) (q (q (w 0x498411b8c0b146e 0x100417481d71236 0x299c29681310c4e 0x69c79e8a1b23ba) (w 0x223c9c982f28263 0x29842fe8607097e 0x286c2968013140a 0x25dc1108a671e7a)) (q (w 0x3240cd41d7927e 0x20944238505063e 0x39c417b86e50fda 0x22e454588db21aa) (w 0x75c6058637116a 0x279409889770442 0x24fc5028a610022 0x294436c85b70b86)))) (q (q (q (w 0x286c8ee8a670a5a 0x171c4ad81a71e7a 0x8c453585bf1456 0x3262d98215148e) (w 0x376c3af92691c79 0x189c20087e50482 0x9408483588263 0x2d404d40258526)) (q (w 0x127c34884550002 0x202444380251ae2 0x3e5c40988171652 0x125c110891b24c2) (w 0x2ca40124001828e 0x257c03388131c8e 0x204c13a8ae6804b 0x4a0c07681750772))) (q (q (w 0x941498e4700c6 0x4e7c3bf9248804b 0x36428b8fc10146 0x4b34037928f0c12) (w 0x9434381610c9a 0x51c00082550676 0x256c5358a050b12 0x291c4bb822114ce)) (q (w 0x28ac3288497100a 0x223c419887710ea 0x181c42f84bf107a 0x25dc5028a610bfa) (w 0x291c533852d06e6 0x2cc0c881ea8003 0x252c304877f0b62 0x12fc23084fb1b32))))) (q (q (q (q (w 0x3e419d92831c1e 0x5d448d805f00c6 0x206c4168f9702f2 0x29840008637117e) (w 0x28ac2b0895b140a 0x25dc0a383730442 0x291c533852d092e 0x1cac17b85108003)) (q (w 0x22fc64990d51ce2 0x205c40d8a8b11b6 0x9636c852d1026 0x2a2c0f590d5032d) (w 0x22fc45a80b3105a 0x13ec3038a3d0c12 0x4a0c00184bf103e 0x17c03180fd0676))) (q (q (w 0x3e5c0bc81751236 0x477436c8c1f004a 0x298424b800114a2 0x29ac533895b140a) (w 0x51c1b98a470442 0x14740e4400192ee 0x416c07c826f0962 0x2db422b8a5902c2)) (q (w 0x29444a580591672 0xbc05b8f2b1156 0x28142d980011436 0x88453385b70b86) (w 0x24fc4e5814706e6 0x256c064813112ee 0x29ac2df8a2b0b8e 0x444f28a470462)))) (q (q (q (w 0x25c9614001842a 0x444f280010007 0x3ac4e54001842a 0x182c30886ac804b) (w 0x16cc103895a805f 0x444f2802514d6 0x964322406f8002 0x16cc30987cb00de)) (q (w 0x77c000801113ca 0x2242000c5b30002 0x15842c08f0905c2 0x29ac161806f9456) (w 0x444f28a470b66 0x2040b4409b8002 0x6240ab898c8147 0x944059c001031e))) (q (q (w 0x171c515895b024e 0x4523809b0b7e 0x224204dc01113ca 0x1b6a05ac2e10ffe) (w 0x256c0918ff102d2 0x2cc05a8a2b0b96 0x26c88c8a6b04be 0x26e00889e50002)) (q (w 0x3bdc4ec85c70561 0x34a059c0110136 0x2cc4a489f91e0e 0x26c77b80110b66) (w 0x16cc0ef40018002 0x2942000c09b0002 0xaf450d86d91fb2 0x22d451588ff1782)))))) (q (q (q (q (q (w 0x467f4904b0ff6 0x28ac566877902e5 0x393204dc7850812 0xdcc04d80b39b42) (w 0x272c082822d0002 0x26e4ad8a47127e 0x41b980112769 0x461dd8105045a)) (q (w 0x272a05acc671435 0x26c5358a670022 0x4649f895b148e 0x1ce630862300e5) (w 0x8b400083730165 0x26e51589cb020a 0x256c523893f00e6 0x9a404d40738022))) (q (q (w 0x24fc4ad8a4700e6 0x1fec9da89ca80e7 0x1b6415e809b91fe 0x405a802914a2) (w 0x2ce1dd8105045a 0xaf450d86d9035d 0x1fec45a88ff1782 0x8b41b993b50fea)) (q (w 0x29aa05ac3bb020a 0x4403985f50166 0x299c523893f12b6 0x27403e93208023) (w 0x90405f820f1bb6 0x57c2cc40738676 0x4cc44bb40b38ad2 0x291c00083731b42)))) (q (q (q (w 0x446d68a2b021a 0xa0a05bc9cb127e 0x187c16b40c9a592 0x34e6f086af1b7a) (w 0xba46ed811f0ebd 0x376c03e8d8a81b3 0x2fc039859907f2 0x17ac76e8dbd0912)) (q (w 0x90448d830701b2 0x4bec38440738ac2 0x3260648bc0817f 0x419c6b6881b04b5) (w 0x1a48dd8a51117e 0x34c03982c91436 0x24fc00086270fca 0xbec537406994ce))) (q (q (w 0x207441f83f506de 0x407c0bc844f26ca 0x216c40d882d1516 0x1f7445f88b501fa) (w 0x51c1b9852d1782 0x22ac16b8d9880e7 0x1cc50d8de10d5e 0x2984000806912ee)) (q (w 0xdcc0da8a67140a 0x472c0644069927e 0x312039c3730a5a 0x18a41078e830062) (w 0x189c24186af1b46 0x311c12087e50802 0x393408687e50346 0x28ac08680731436))))) (q (q (q (q (w 0xdcc533800100d2 0x1f940e34031927e 0x25dc48d86270802 0x48540188221046e) (w 0x2dc5358011127e 0x35ca008c9cb148e 0x42018c44d00ce 0x176400440038006)) (q (w 0x14bc61940118bd6 0x1a650d891b24c2 0x3cac45585eb0011 0x206c91d407383b6) (w 0xfbc0a5814110e6 0x359c5dc87dd117e 0x31a205bc2390a5a 0x226c01c88130332))) (q (q (w 0x29aa062c105075e 0x31451580b50846 0xebc08280b71436 0x8e45028a610002) (w 0x47da05aca67127e 0x50403387ef2086 0x1f7400c817b225a 0x206c439852d0472)) (q (w 0x491a05bcd67117e 0x206c48d8c7d06da 0x299c50d8d67117e 0x4b0a062c9e52486) (w 0x382064c5ed019e 0x1a847658767062e 0x25dc06480c4819f 0x206c08480fd019e)))) (q (q (q (w 0x359c45f887310b6 0x2dc0868a2b0472 0x27949218a671436 0x45308a05148e) (w 0x29ac1d88c66818b 0x8e40008a1b018a 0x31652389e514ce 0x243b3805914b1)) (q (w 0xc8202ccf2b1156 0x1f7445f92c90296 0x8e463e85332376 0x177416240c9821a) (w 0x82c5f2851d0376 0x4c9648ddb0c72 0xce2067c23f0c4e 0x3c045e488a30296))) (q (q (w 0x18cc31c8523111a 0x34e0868239207e 0x47dc956814b03b1 0x34c45f88731036) (w 0x35ec5e440d38472 0xfac1f783ad107e 0x78406780d30072 0x43411c8a050b12)) (q (w 0x298453380c91236 0x3247548e4d0002 0x31402c8a2b021a 0x298400080b512b6) (w 0x299c49f82392486 0x272c523800313ca 0x156c99e8a6a8073 0x404489770c4e)))))))) (q (q (q (q (q (q (q (w 0x4144f283af0472 0x6a02cc93f12b6 0x6fa044d37507ee 0x21443fc81bd020e) (w 0x28ac3eb8537028e 0x8e4921800100b2 0x256c08289e5075e 0x3944114059927e)) (q (w 0x17f42ad40b582a6 0x3fa445f8a6b0c66 0x31600088131036 0x281400085890169) (w 0x49b44f89394816b 0x46f475b40c98c66 0x32445f88730032 0x19c05a813f0fe2))) (q (q (w 0x314903817b007e 0x8e45028a610002 0x490c4f28105075e 0x40542fe82868033) (w 0x2ed411c80010c66 0x28ac5f08a6b075e 0x27944ad80590032 0xe4523893f0006)) (q (w 0x17b400d40199436 0x25dc60b804e8037 0xec43fa88af1026 0x18cc1448638807f) (w 0x206c5458871117e 0x38d2027c8131032 0x1f40048ddb0416 0x305c11f80930ad6)))) (q (q (q (w 0x18040e94059867e 0x147402c897707e2 0x18e498d891b0bfa 0x298400090370c66) (w 0x6c5358239140a 0xec401f80f9172a 0x490c000801b14d6 0x6e52389e50472)) (q (w 0x1bc4595854d059d 0x4dd43bc85db1296 0x2f840348a6b0f76 0x400d8a2b021a) (w 0x291c4f282392486 0xe400c89cb1436 0x366200cc93f0006 0x4f402f8c5f275a))) (q (q (w 0x490c062920702f6 0x6e08289e50472 0x6c5158f370ae9 0x27941d792430002) (w 0x256a00dc671020a 0x29aa01fc01b00e6 0xfc5158be1069a 0x6400d895b13ca)) (q (w 0xc523893f0072 0xc1400380908007 0x1b7c249842114fa 0x4ee49ff8d07275e) (w 0x1f2c97f93c5034a 0x1e4200cc0030ac2 0x6452886d90136 0x24fc0828a670002))))) (q (q (q (q (w 0x94535895b0776 0x350c53540198006 0x645158003004a 0x184c0784019927e) (w 0x42aa00dc0190006 0xc4201cc91b24c2 0x459c06392b3000a 0x4c848b4854b00a2)) (q (w 0x5dc02f80dd1b16 0x87448d80a11892 0xcbc4bb81471b3a 0x6b453e83ff0802) (w 0x272c1b98b630746 0x28ac08686130f96 0x29ac49f80010036 0x279400c8259004a))) (q (q (w 0x43462440198006 0xfe99e89ca8037 0x3bfc12c895b0776 0x9453580010f96) (w 0xc0bf8a2b021a 0x2140894051927e 0x6402889e480b3 0x4141dd933c8033)) (q (w 0x94535800112b6 0x14649f800313ca 0x2840bb805f0ef5 0x6c4bb8039028e) (w 0x2d8c1d18d4b0852 0x9644c18a2b021a 0x94535800100a2 0x6419e80030fbe)))) (q (q (q (w 0x272c49f837313ca 0x272c1b9884c8037 0x28ac0128a6b127e 0x9644ad86d702fe) (w 0xcf43388ef109e6 0x6400d854f0fbe 0xa00cc00313ca 0x256c49f822b0356)) (q (w 0x49745b5401b8032 0xc5c1c5883f1062 0x6f40df8ca5082a 0x1fd437087f910d6) (w 0x194400d8a6b18f2 0x299c1be8a610002 0xebc49f81050456 0x34aa01cc01912b6))) (q (q (w 0x28ac2b0899b1c56 0x3cdc6a940518006 0x286c1be800100a2 0x256c1d7893f020a) (w 0x2d82028ca510032 0x29440288a6b0db2 0x256c08283af0072 0x24fc00c837d0002)) (q (w 0x179c972403994ce 0x28aa028c0390006 0xfa034c37d17b6 0x24fc000858101f2) (w 0x17842b080190762 0x4f14138403f8006 0x29ac03485610bc2 0xc000803900a2)))))) (q (q (q (q (q (w 0x53201cc93f0032 0x246a017c5df005e 0x14f40a4874f067e 0xe5486191d31026) (w 0x1f4c375802f1456 0x24fc00c837d0006 0xbe01c84f71436 0x146001861303f9)) (q (w 0x40178a6b00d2 0x256c1d78039127e 0x46d46a9402f8032 0x1ce49f8a1b06fa) (w 0x294403980511455 0x64000895b005e 0x1f4c1ca402f8072 0x1a2028c5e70396))) (q (q (w 0x40288a6b007e 0xe449f80190006 0x30ec148403f805e 0x72c515810d0896) (w 0x64001893f0002 0xc2f0815480a3 0x29440288a6b00d2 0x401c802f007e)) (q (w 0xbe50d893f0032 0xe2c00f84dd0131 0x1fe420a81bd037e 0x31e418e831710d6) (w 0x1b844c5869f0c06 0x29ac1d78a6114ce 0x6c2c68a6a803f 0xc0bf8a2b12b6)))) (q (q (q (w 0xbc00c893f06fa 0xbc2f381428037 0xe6a01cc01b0006 0x11f452884b1088a) (w 0x2a0c52c91670d76 0x1544309800f21a2 0x21ac984891b1d52 0xe453583b10fea)) (q (w 0x641be800114ce 0xbc0bf8a2b021a 0xd7400d893f0006 0xe001802f0036) (w 0x15846308acd10cd 0x1e144f28a2b00de 0x5bc90a40198006 0x279400c89cb0ade))) (q (q (w 0xf4c46185908037 0x18c42fe8dc714fa 0x2b346d089770436 0x221c45a8c1508e6) (w 0x294477c889f15aa 0x642b7810f0036 0x14b44f2895b0002 0x1e145238a671436)) (q (w 0x236408d898c8033 0x5a200dc15b155a 0x1584474852b20ae 0x5a40be8d74805f) (w 0xbe2b0802f11e2 0x4ac0c788cb0849 0x164c0ab8169131a 0x1cac31a87070bfa))))) (q (q (q (q (w 0x23ec47e88db1176 0x29448ee86d9057a 0xb8400d82a1005e 0x256c00180010ac2) (w 0x291c5358a1b0a5a 0x2f7c535401b94ce 0x256c4f2801b1456 0x2ec00140198032)) (q (w 0xa00cc0191396 0x3dcc630401b8afa 0xc51585610222 0xfe1408a6c8073) (w 0x29ac8e48977005e 0x28ac01c85611e9a 0xc0008371190a 0x644ad83af0466))) (q (q (w 0x291c5338a1b0a5a 0x4482017c9cb2586 0x25dc36c8a6d156a 0x29442118f4d14d6) (w 0xebc53380010052 0x842014c3710006 0x1edc0de90210322 0xfa43fc815b0c4e)) (q (w 0x2efc42889770ef2 0x43c29b88af003e 0x41b880291456 0x272c1d782330006) (w 0x256c5238019005e 0xa00cc02f0036 0x1ec001401f9082 0x25da00fc9e5003e)))) (q (q (q (w 0xa67a688f1007e 0x1b5c52886a303c5 0x1a7c8dc84450896 0xd0c53580291456) (w 0x299c00086130aa6 0xdc41d78a1b0006 0x64961801f1396 0x1f2c77f401f92b6)) (q (w 0xa600189e504be 0xdc400181451361 0x6400f802902fe 0x279404b80199396) (w 0xdc44d8401fa586 0xfa412b8cb08053 0x1c448178a2b00ea 0x4b0c00c87bb0112))) (q (q (w 0x7c4ad8a470466 0x3d349128976805f 0x291c53583710006 0x7c017802912b6) (w 0x4b0c00c863b1396 0x263200cc01904f6 0x7e0c68189022e 0x55c0b4898d03d9)) (q (w 0xc00c8251003e 0x643a180028053 0x56c00f402f93ca 0x7e00c8003047a) (w 0x1f3a014c02913c9 0x494a01cc53908fa 0xdc47c1403f8532 0x8f4484925680a3))))))) (q (q (q (q (q (q (w 0x21cc02889ca80d3 0x89c0008639117e 0x3dcc76e806c80a3 0xc0b58a2b0ac2) (w 0x61a036d2c30032 0x2b542d0824f191a 0x18e418e88b51236 0x25dc113806d00a2)) (q (w 0x64001800100d2 0x286c533852d2586 0x155a028ca470052 0x29ac06e931f010e) (w 0x2747c184270626 0x22fc48d8873049e 0xdc41f8863918fa 0x26344e58ff1044e))) (q (q (w 0x55c0ae816912ee 0x14b4014805102b6 0x64001800114ce 0x32c2014ca471436) (w 0x1eec03a8b2b0602 0x2dda028c711205e 0x25dc1d8822707e2 0x4028801f14d6)) (q (w 0xbc1b8863b0032 0x4b0c01489cb148e 0x26345bc8342803f 0x94c96181f90c26) (w 0x9ec00f80030032 0x4b0c00d8019803e 0xc00c92c303ce 0x665d0857a8007)))) (q (q (q (w 0x6e3bc8eeb1bc5 0x6c4ea80b71375 0x14b451389ed0fba 0x2b2c4ea401b9452) (w 0x6c110823912d2 0x26ea00dc7790f72 0x6e00d801f86e6 0xec44ea8b750f49)) (q (w 0x3fa43fa894f0746 0x2f0461988b5184a 0x2dd45e740298a5a 0x25a4734894f13aa) (w 0xa4110822d0472 0x28a400d8a2d003e 0x30c2eb401b9802 0x27743b389b2803f))) (q (q (w 0xbe1258d3c8053 0x14606182471449 0x1a66b6835320cd 0x2752036c7c50499) (w 0x1a4511806d172e 0x32ea034c52d021a 0x86c481891f07aa 0x1e141098a09044a)) (q (w 0x189c286406d8f72 0x24a42568b83046a 0x30c3bc87b900da 0x1d9c50a406d8426) (w 0x1ce3dc824c80df 0x273203acf070005 0x22d44c480b70d9e 0x11cc543407b9ace))))) (q (q (q (q (w 0x60400140879806 0x24e77b80028123 0x2a2c46d8ebd017d 0x22e41d583b914fe) (w 0x14b45e09067116a 0x493c2c140998db2 0x22f42f5936d2196 0x40448693812556)) (q (w 0x26410982371872 0x27744f38fcb13b6 0x158431680c3139e 0x1ee1be807a8133) (w 0x26e34886971495 0x160c72e8445010d 0x2e14365807b01f2 0x359c45a88b71516))) (q (q (w 0x26c29585610132 0x4dc4ea407b8186 0x1a4516408793ce 0x21c11c801b021a) (w 0x4048809300f6 0x18ca00dc0750006 0x5d445a813d193e 0x8fc16e40698fea)) (q (w 0x4f4923891901aa 0xcc0028a871ed6 0x39447178e5d005a 0x13c03480f90b06) (w 0x15841be82390762 0x60477b85a713c6 0x1d400d8a0114d2 0x30c295862d0002)))) (q (q (q (w 0x167c493401b8006 0x23fc2c187fb01f2 0x24a41cd9121088a 0x1b6449785611dee) (w 0x2504048893501de 0x6c49b893d00ea 0x6e00180c30002 0x26e2019c4c3098d)) (q (w 0xc027c0c300de 0x3b6446a401b8036 0xa1200dc0030036 0x84c09385fd040a) (w 0x3bdc0c6818b18be 0x32c224882480d3 0x39c422792fb1be2 0x220c46b88fb0942))) (q (q (w 0x11cc46388c50e16 0x19645539367121a 0x111412784fb150e 0x160c717818f283a) (w 0x1a40ae88930256 0x27744ef89e70db2 0x6044c48ef713b6 0x30c2958183131a)) (q (w 0x1dd434385611e0e 0xfc4213406f8a5a 0x1e4447f88731386 0x25c41d886d9044e) (w 0x1d60618a5b1496 0x224a03dc1810ece 0x11140ae85830256 0x27045de839b00d2)))))) (q (q (q (q (q (w 0x15844c68181139a 0x14b4037807500f6 0x3d3478381830302 0x292a034c0c30bae) (w 0x1be52d8a2526b2 0x27044dd93591399 0x604061806f0ece 0x1a6034801f1e0e)) (q (w 0x1fec07c859f137d 0x111451088ff1946 0x1b641cd8ce92242 0x29144ec8a3f1492) (w 0x478380691482 0xc0c08ef70186 0x1a60018ed90036 0x259c4dc80f90669))) (q (q (w 0x3bdc4e98f4d1946 0x253407c91d680df 0x28344dc85370b3e 0x236c78f891100de) (w 0x23fc47d8a110ff6 0xe6c8908ed9088a 0x3c1c50e8be70762 0x28644e98a130d12)) (q (w 0x6044c68069142a 0x60c77b80c30002 0xa000c01b0006 0x2672000c0010386) (w 0x30c2e4401b8442 0x292c3b389c080d3 0xabc87982b680df 0x397416e905880eb)))) (q (q (q (w 0x30c29585611ca2 0xc568800080f7 0x3b52001d08b0003 0x182043cf9714ea) (w 0x118c2ab4061846e 0x27c13c931f0076 0x29f201dc3310f06 0x944f24091865e)) (q (w 0xcbc381409394d6 0x3e5204cc2b70cda 0xc06180012262 0xe29d80088003) (w 0x27e04280790ebd 0xae205ad3591429 0x4c3af407d80fa 0x2ee2a68008816f))) (q (q (w 0x405fc0212109 0x316010908a8003 0x26f2063d0a90ebd 0x8451740c98042) (w 0x860108a38819f 0x2d3a001c5470005 0x122415440d3867a 0x41ed8f6281ab)) (q (w 0x396000839681b3 0x25ec32f923f058a 0x432684ab187e 0x2c44684875e81db) (w 0x1cec2778fd30132 0x1934351878f11e2 0x3c0a04cc00104fe 0x41a38eb90f26))))) (q (q (q (q (w 0x3c619182c481df 0x158423380f3018d 0x2fc0c08a6a818f 0x2fc0c092c281e7) (w 0xb1405c8a0681fb 0x23c47798c3501de 0x3f432686a30f1e 0x9fc0798561017e)) (q (w 0x422c05cc0010302 0x3e540618d2c817f 0x2fc03980bf0172 0x2e65b9866c80e7) (w 0x1a8c3c7830b0cdd 0x413f80730f0a 0x3be113858a817f 0x474640f382a2))) (q (q (w 0x1d8c076921481fb 0x4063b180ed94ce 0x1a72082c7632429 0x15e438180c724ce) (w 0x1cec2778eb9247e 0x1a8c3c792cd017e 0x9fc03987850c9a 0x10243f081050002)) (q (w 0x40403987270f0a 0x279404c9214817f 0x1e140808727017e 0x28ea039c76300e6) (w 0x485204cc76301da 0x28ec039861302da 0x404c87270ec6 0x439c5d240738ed2)))) (q (q (q (w 0x391c40d8445117e 0x40a3822102f2 0x43e582608133 0x1d8403980c8817f) (w 0x31c03989ca818f 0x3f4c33640738302 0x32d428e8676818f 0x301c08c806b125e)) (q (w 0xc9c43c82af0ebe 0x2d4c1e380f9006e 0x6545b98b91088a 0x9fc03986eb1f1e) (w 0x99a01bc00109ee 0x3a741ad8ce10352 0xadc15989250012 0x10c046907113ea))) (q (q (w 0x278427b827f0072 0xe742cc406b8002 0xd9c1d1897f0eae 0xd6c482834506c6) (w 0x57415b89f5067e 0x9fc0c293df0d7a 0x27842fa806b09ee 0x4039862d0812)) (q (w 0x1d7c04089248193 0x1ac0c280c901db 0x1cc4f087390bea 0x18b420484f704fe) (w 0xdc750908d0002 0x4d1a01bc0011f2a 0x4ec162406b81a2 0xacc5a8829516a6))))))))) (q (q (q (q (q (q (q (q (w 0x32600086bd056e 0x1dc159829716a5 0x3243af80ed0102 0x1aa040c0010e72) (w 0x27d43bb84b7164e 0x13d407682b70566 0x1ce402186bb011a 0x4852021c00104fe)) (q (w 0x1cc006806b81ea 0x254040408d8002 0x1934351878f12fe 0x344e5808d2586) (w 0x9fc31680730086 0xde0008f95006e 0x1cc01b800d127d 0x10e039800c806f))) (q (q (w 0x10c49f802713c9 0xde8ba8001006e 0xadc16d82e50171 0x1d7a040c00104fe) (w 0x41e68b0f1642 0xadc04080f0811b 0xe141b18079068a 0x435d827f079a)) (q (w 0x1bac1ed80da8103 0x28ac2d985bf14d6 0x427b827f00e6 0x2a2c5f182a2812b) (w 0x485205cc00115aa 0x45338a1b05c6 0x411f805c8193 0x21546f5882480bb)))) (q (q (q (w 0x106440881f71c2e 0xfc41e181f11b26 0x22b427f8377028e 0x34611c931b0c66) (w 0x17411f86ab0931 0x40dc48d80d112ee 0x18cc28e85fd0192 0x29840398a2b115a)) (q (w 0x411c8a67012a 0x2e61d180b880bb 0x13dc13f86510046 0x40398a2b14ce) (w 0x233405c84408047 0x2a2c77e80230ee2 0x22fc45a88731036 0x194411c837700ba))) (q (q (w 0x299c04a84f704fe 0x8e00080731456 0xadc046807912fd 0xf3419e836b16e6) (w 0x427b827f00e6 0x29ac2298a3a80bb 0x279401180799882 0x299c0398a2b00ba)) (q (w 0x272c01b89890002 0x409c90a40238086 0x1cc51584691476 0x1cc03c8a2a80bb) (w 0x50426940798002 0x5d40bd83ef059a 0x21ac4098eb7194a 0x1e41db87c1151a))))) (q (q (q (q (w 0x1cc515805d1436 0x1761bb822d14ce 0xcf403a84350655 0x4359827f05c6) (w 0x5ac8a8805d13ca 0xdc4e5802312b6 0x10c5158a671312 0x366451d407980e6)) (q (w 0x1d418287651e72 0xabc026818514b2 0x13dc19e84e5056e 0x403987c904fe) (w 0x1744f28a6700f2 0x5ac0398a2b22a2 0xdc4e5802312b6 0xd5a011c0431312))) (q (q (w 0x2e643ac87570742 0x1e44535404d8002 0x2dcc36b83a3229a 0x3cd4222873b0ce6) (w 0x46ec45a8ad51516 0x256c38085c11236 0x1c9c0398a2b0102 0x17600086bb04fe)) (q (w 0xc741468ea902b1 0xfc462880ab0626 0x1e61bb8239028e 0x40ac68c91950011) (w 0x23600087791752 0x29ac51d807f2429 0x1cc51585bf1882 0x2eb44c2808c80ff)))) (q (q (q (w 0x28ec1ed8627009a 0x1cc5158c4114d6 0x1662026c00104fe 0x2f643a8875705b2) (w 0x312413b8f2f027a 0x9fc39386271732 0x461a04ac0010d76 0x1f8404a8a3b029e)) (q (w 0x1e44bb804d0f0a 0x1c9c0398a2b0c5a 0xddc11c86bb04fe 0x403f805d13ca) (w 0xc9414a8158812b 0x27c48d875f058a 0xd1c63e8dbb130a 0x25dc1b483f10eb2))) (q (q (w 0x1c9c535804d07b6 0x413f83c50d76 0x6cc2f881dc8173 0x9dc22c8fc12566) (w 0x1d641a3866f0cda 0xf1435d807306d2 0x3a22064c00104fe 0x21ac30386010872)) (q (w 0xe8c20a8bbb0cb6 0x1da41f88a3b0192 0x2984316865112ee 0x28ac3c284970e4e) (w 0x31c1b440c980e6 0x2c543ad875705ce 0x189c5cc8357013e 0x402c86bb04fe)))))) (q (q (q (q (q (w 0x1e143f080c92116 0x25407c810b0172 0x1cc515862d00fe 0x27941bb82390e4e) (w 0xdc4e5802300ba 0x1d6c2c940598086 0x36ec756875c80ff 0x1d5c2c940958002)) (q (w 0x1de435d807f012a 0x310451d862714d6 0x12e203fc0731456 0x1f74042845f0a3a) (w 0x21635d813d1bb6 0x6c481580c10421 0xd441ec8b53078e 0x1fc0058005090a))) (q (q (w 0x29ac51d8627010a 0x5ac8a8827f1882 0x1cc515895b0b82 0x1e44bb878b0002) (w 0x1644ad91510b82 0x1744f2823906ee 0x5ac4c4827f0d76 0x29840398a2b006e)) (q (w 0x8c39380431396 0x201c82e400b8002 0x22fc0f48a3d008a 0x2ac408881b1052) (w 0xfc40a3823902ea 0x1d6c1a38e58808b 0x15e402280f906d2 0x1c9c2d992d10dee)))) (q (q (q (w 0x51c8c88a6b02d6 0x7c47c1831707e2 0x25dc4f28a611312 0x8c0058a1b1396) (w 0x28ac6208a3b006e 0x166000804300e6 0x206c765876701c1 0x22fc96480ff10b6)) (q (w 0xe2402c8d670fba 0x3e0c18d831710c6 0x25dc0a381f11f66 0x29840398a2b1312) (w 0x2c50d852d1396 0x279411c827f0046 0x29ac1ed81b5006e 0x23202cc0010086))) (q (q (w 0x4b4437c86f70c4e 0x28ac6208a3b0b66 0x453583db00e6 0x320c04e803280bb) (w 0xc4c16280bd0406 0x410c1de8419070e 0x8fc430927105aa 0x5046bd87ef03de)) (q (w 0x15ec48d805f0936 0x30c46198175225a 0x14b4316872714c2 0x28ec5cc81b514d6) (w 0x8e451592c91882 0x22fc40d887300e6 0x22e446d88b515aa 0xce0008a1b1ace))))) (q (q (q (q (w 0x3dec76782010f6d 0x1342c992d306ae 0xda43aa875b0c4e 0x2e6402e803301f2) (w 0x272c4c483db00b2 0xdc011800b0e4e 0x28ac6208a3b14d6 0x10c4f2827f00e6)) (q (w 0x21cc93a40338002 0x18c0a088bf0fde 0xc461987dd1ace 0xcc4ad91510b82) (w 0x5ac4c489e50472 0x29840398a2b006e 0x2c50d852d1396 0x107a018c0230086))) (q (q (w 0x1c9c0188033a29a 0x28ec53580230c5a 0x10c0398a2b1882 0xcc4f240318002) (w 0xdc316803106ee 0x29ac01187271396 0x1cc5158c411476 0x32da018c0010086)) (q (w 0x1e14035403395aa 0x8c393800b0062 0x403980431396 0x8e898828a8017) (w 0x3e52005c1810015 0x7c47d940319882 0x41b1403786ee 0x1660008366809b)))) (q (q (q (w 0xf2a02ec00106c9 0x41b4406b8002 0x1fe000836a80f3 0x462042c0010265) (w 0x4090408d8002 0x27e0008128812b 0xd1a05cc0010269 0x413940bd8002)) (q (w 0x31e00083608183 0x4532064c0010689 0x41ed40db8002 0x3b60008b0881c3) (w 0x2bd2078c001156d 0x460241018002 0x41e0008b32820b 0x2dca084c00116a5))) (q (q (w 0x45cc410d8002 0x44600089ee821f 0x2e92089c0011735 0x42af41178002) (w 0x46e00088628233 0x45208fc0011575 0x41c641158002 0x48e0008c768243)) (q (w 0x32ca093c0011939 0x467a41298002 0x4c60008d008257 0x35aa099c0011a31) (w 0x435a41358002 0x4ee0008db6826f 0x265a09fc0011b9d 0x46f741418002))))))) (q (q (q (q (q (q (w 0x51600088f28287 0x38da0a4c0011621 0x4764414d8002 0x54600086be829f) (w 0x19720a9c0010725 0x475041558002 0x586000842a82bf 0x336a0b7c0010879)) (q (w 0x455841738002 0x476000811c82eb 0x10320bbc00119bd 0x4092417d8002) (w 0x4b6000812c824b 0x39820c2c0010799 0x409741878002 0x6460008ef2825f))) (q (q (w 0x9a0cac00104fd 0x41e740278002 0x66600086e2832f 0x23a0cdc0010e49) (w 0x435b408f8002 0xae000802a8347 0xaaa0d2c0010db9 0x403b41a78002)) (q (w 0x6a600085d480ef 0x10d20d5c001141d 0x419941ad8002 0x6c60008878835f) (w 0x24520d9c001138d 0x43d641bd8002 0x71e0008200837f 0x3d202ac00100a9)))) (q (q (q (w 0x417e40f58002 0x72e00084048393 0x5b2066c0010199 0x412e416d8002) (w 0x67e000819e83a7 0x287a0ebc00106f1 0x3452340018002 0x2c0398a410186)) (q (w 0x1cc07a41db8ece 0x1bb407284a881eb 0x30fc4bd91ef058a 0x65452c864d09e2) (w 0x1ac40398767001a 0x4bc3af40e583b6 0x25dc2878e66825f 0x59a0efc37702d6))) (q (q (w 0xc2415740e581ca 0x34e19e80d300ea 0x1624010818114cd 0x172010c16701ca) (w 0x1ac44e540e5830a 0x844e489bf001a 0x29aa010c00b00e6 0x3451541e39492)) (q (w 0x33e0678a4683d3 0x10c50d800f2429 0x28ea0f5c00b019e 0x1da403981eb001a) (w 0x274101810083d7 0x6a40518188813b 0x5a2051c12504a6 0x1ef42078135013e))))) (q (q (q (q (w 0x3d490a41898c26 0x84393893f0312 0x33c0f58497032a 0x3d60218a3b0016) (w 0x82c0dd82030265 0x6261218517045e 0x376c09981ff0419 0x145c11781890376)) (q (w 0x183c121810f0c26 0x58c33d81588313 0x159c3bf82df24ce 0x1c002802d0c1e) (w 0x13bc8cb82630e06 0x1a8c336866f259a 0x1c9c20492150c9a 0x184c24b81950042))) (q (q (w 0x7ac07a816b1476 0x10c067800100e6 0x24421b40078016 0x1f2c0c282590862) (w 0x33c00389e50123 0x45b2003c0430016 0x405c4bb85b3028e 0x1e2a09bc7bd026e)) (q (w 0x262409b81e30b96 0x256c53080210016 0x5ac03981e922a2 0x27940e49214826f) (w 0x184c07a8007026e 0x2c06780431476 0x125c03980210e4e 0x19ba003c76903d6)))) (q (q (q (w 0xd24131875108b2 0x1aec04085f92566 0x6543938073001e 0x32e2021c7cb0c26) (w 0x4984048895b22a2 0x246c0a3821d0086 0x401405f81e312ee 0x5ac1bb89e501d6)) (q (w 0x3e54067800d01ea 0x1cc0f480210016 0x76a003c769000e 0x1e00386b91eea) (w 0x1cc0c0800d1395 0x150405d4007800e 0x7440c7400b81ae 0xe4728815500ee))) (q (q (w 0x4ac008812d0ac2 0x2e43af4021800e 0x68c02c4039812a 0x7443f140438172) (w 0x5740ab81270ebe 0x4b42b080111ed6 0x6e2039c1070256 0x25dc48d815b021e)) (q (w 0x20609282270476 0xb1204ac5c115ad 0x4a403f8399034a 0x23603b875f011a) (w 0x2ee19781a504f9 0x1d7c06bc1a300fd 0x1d7c05c80d681d7 0x3ae0c380ea81af)))))) (q (q (q (q (q (w 0x35a072c08501c9 0xa5c20e40d78292 0x47608e812e81eb 0x288c50986a5149d) (w 0x49e0038377149a 0x68c094c75b1ca1 0x1c07e808501ca 0x4de19282b4825f)) (q (w 0x5fc09681752835 0x20d20a4c0070ac2 0x4c40aac18d19e2 0x39620abc24902b6) (w 0x5d600385610232 0x45442e5844b1a71 0x6064ad816b1456 0x24fa0c3c38315dd))) (q (q (w 0x1ba013c9e5004e 0x27c3f1406f800e 0x4c6098815502d2 0x1dba0c6d12d0575) (w 0x1dc09441958cea 0x3aa094c0070286 0x494070813b0056 0x18dc2da888c8287)) (q (w 0x14b411c8d670a4e 0x111c40784be8353 0x22d440d8ad5219a 0x8e422581a9117e) (w 0x20e0ca80828353 0x1cc095852b0bed 0x44091419583ae 0xea41f584148247)))) (q (q (q (w 0x41cc32990d28373 0x21ec5458ad5111a 0x7461f785288393 0x18cc45685250391) (w 0x35ec030881b117e 0x16fc56a8ecd15f2 0x6e40e8883f1086 0x1820e4c3190472)) (q (w 0x204c03281d91af6 0x744421883f0392 0x18611c83190372 0xc5c76585a910ad) (w 0x3574350828f0c0e 0x16fc37086d90036 0x14d2032c2390372 0xb34065801509fe))) (q (q (w 0x32940bd8dfb0c66 0x1f343ca8813116a 0x454411587c1151a 0x256c2e583b702d6) (w 0x1c8c099401583d2 0x1ed43af84cd0076 0x145c11f81cb1b3e 0xee0878627010a)) (q (w 0xc17f81bb0265 0x3dc16240038116 0x1d7c0d2897b0ad2 0x1dc03f819b02d2) (w 0x24fc0928a3b0056 0x168481b891a8057 0x4045d882a7116a 0x265430b844b0056))))) (q (q (q (q (w 0x79c50d8a510042 0x1c6c38880cd127e 0x20c52c8a3b0582 0x238c1334021800e) (w 0x39448e481311c26 0x1584083812d037a 0x79c160863b1e9a 0xae003893f1476)) (q (w 0x87c14c838f0119 0xa9c0d782b5058a 0x246c2fe85a1067e 0x2ec445a90370c66) (w 0x171c01589950896 0x29ac010895b0466 0x1c4438d8a1b019a 0x102431d82c103ce))) (q (q (w 0x28ec0418a5914a2 0x4f52010c007127e 0x10c1fb86a90192 0x39447b98d990222) (w 0x75c095812d0252 0x28ec7a680730ac2 0x22ca015c007127e 0x2045358617254a)) (q (w 0x299c2968a510286 0x842be8a1b132a 0x24fc51d808314b2 0x2b6c4ad4073800e) (w 0x18b4015899500e6 0x286c5338a510812 0x28ec0418a590afa 0x1c0628021127e)))) (q (q (q (w 0x8641db91768057 0x29ac2e5891b07e2 0x26544ad81d312ee 0x28c30981570aa6) (w 0x299c01580cf0292 0x272c528893f0042 0x31451d808314b2 0x3cac0914021800e)) (q (w 0x6e418c8e9e8057 0x206c43888bf1b82 0x491c30086071032 0x1ce0a38239010e) (w 0x18c17a80e30229 0x77c055882b00ce 0x4a8c6f582f110b2 0x10540dc86a1076a))) (q (q (w 0x1cc1f881470472 0x29844e5818712ee 0x384a040c989018a 0x44664848f01be) (w 0x19fc7128159022a 0xa34023805f0e26 0xdbc79781fb002e 0x21a44368855102a)) (q (w 0x1cc48d833f0102 0x26244bb814707e2 0x1c9c0c389cb14c2 0x33453582390c76) (w 0x2140da856f0e22 0xb04067802b1436 0x20c0628a591476 0x4b3400440118042)))))))) (q (q (q (q (w 0x1e417687590dea 0x4041ad81a3014e 0xa9463a875f0266 0x189c60b810f2152) (w 0x1c4431d80850022 0x28ec2b0808314b2 0xe47174011818a 0x3342418d371d8e)) (q (w 0x85a02fc5610e22 0x21cc40d8a8b05a6 0x3ec45f88b5062a 0x30c481b8fe30206) (w 0x1e62e382390a5e 0x6e420d83ef2545 0x2232040c3b71d6e 0x39dc93686390a3e))) (q (q (w 0x21c454588bb0326 0xb1c03c808110d6 0x189c1528c75058a 0x17c50d922512ee) (w 0x444ad85c7076e 0x61c4e58a611312 0x29ac01082390e4e 0xb040678711019a)) (q (w 0x20c0628a591476 0x17608e805c8023 0x3d449d87590202 0x37ac951405f9c16) (w 0xed445f86a110b6 0x3440f880730752 0x352039c147006e 0x1bd42cb85931e86)))) (q (q (q (w 0x29c35482ed038e 0x404099835b00aa 0x495c1528c750346 0x286c03989770c4e) (w 0x29844c4840900be 0x29ac39381871396 0x4430b8021132a 0x1c4406682c1019e)) (q (w 0x31451d808314b2 0x106c166808080ab 0xedc3e68079151a 0x1544ad801522a2) (w 0x8e45358011132a 0xb0438880cf019a 0x272c53089890e4e 0x31451d808314b2))) (q (q (w 0x46010818702d6 0x499c3db87071501 0x1c3bc8a510812 0x7cca05935680ab) (w 0x7740028d9900aa 0x33947be8ebf09de 0x36407084450dae 0x1de409f85ed02a6)) (w 0x2142b0808314b2 0x299c0a080cf0a5a 0x28ec0158a1b23ba 0x1600380c50022))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980385949),(1,8523377657284169801873),(2,9335169511113146155073),(3,229),(4,14631420108),(5,72845824204910803681378440),(6,1736825),(7,127008694264009),(8,136355615785025),(10,41210368126443441830704965057128103961),(11,10330428900450345598981),(12,257519336601517054287587475464),(13,309514329408669447830674546708),(14,212523987742980980700956184073507477238047535863595024),(15,16712073328),(16,136345213739032),(17,15436791928),(18,1139547060267655288),(19,136347495432216),(20,15436611648),(21,118211795820701),(23,1153039715060146321),(24,14362312789),(25,1878069769794723860),(26,131956831289399),(27,17614238548353561537992164841858785305),(28,14295408774),(29,5192891137461463568810059263877265),(30,136905304703031),(31,8523413689379119497351),(32,2150158270771006118231380328521732),(33,14295646341),(34,692767311949633763418452424820694918034479669696828440592),(35,84627500849881825581146119),(36,869299194304897169),(37,118211795296391),(38,12617924772),(39,16711745608),(40,16711843924),(44,11946721428),(46,103366039675014),(48,1961687838096746190415798791401759253658756872295436984337),(50,239463847501973182353954083972088371782603813962375193),(52,16913473660),(53,12953559213),(54,5132066196407251023215815978917912),(55,1884260),(56,9731907719),(58,1044961569199734948),(59,12617719941),(61,616563056268896739140226449556),(62,9799082121),(63,12617810068),(65,2031719),(66,14295474325),(68,9335169526510202298488),(69,13490069641),(71,16845865108),(72,15101075613),(73,1117016410968490048),(74,30528955996465791177564177),(75,132506655056065),(76,2397620055506867655348263120169467293846413320),(77,1035953266204942409),(78,57127648651053477707972741),(79,10268876933),(84,981897979001675909),(86,9445858971761623122092),(87,108313439240333),(88,8191322758109539328135),(89,999917328065093779),(90,569512868974450639179485028437),(91,9798991877),(92,14295408773),(93,106114483273864),(94,1466515),(95,15101075601),(96,160531650748420),(97,2040039),(98,2031737),(99,12013838485),(100,1532083),(103,136354475016278),(105,72846340956983232321560740),(107,14295728262),(109,16980123837),(112,16980091037),(114,117110941827229),(116,6653175107998081659955541432721481),(117,1080967275199217798),(118,84122639433782),(119,279805582297411222432221749270),(120,1153060609606779037),(121,279805582297411222432221945887),(126,117110941712541),(130,12953559214),(132,16980091054),(134,15235252388),(135,118208171581587),(137,9335169512216416821368),(139,990910129817288861),(140,125358621393043),(141,37480611392548597035008028),(142,10537312390),(143,16980345025),(144,16174817440),(146,10537345173),(147,4868303251903961020147077074051097),(150,14295441557),(151,117111411712157),(153,95669055643805),(154,1153060607727272084),(155,1044931331958644872),(156,551303958872552108944966869015059511828486),(157,16979828883),(160,123709488275613),(162,64383048409769164197863517),(166,7231862353554092130437),(167,13135396888753776132100),(168,53802659772108899043024988),(170,87971199107218),(172,1044931881714614408),(175,16912449560),(176,77681158625073230251171976),(178,117658348617879),(179,1753143),(182,8855477610604465414357),(183,16980476097),(184,137455128289455),(185,1032486727631527872911997935701),(186,8191322759758336999576),(187,84122639843412),(190,7932807100958975598657),(191,123709488275657),(192,337595335691824675477282652186038709174280),(193,1121514518138265747),(194,12953559197),(195,136343804387353),(196,614090803336728688611342557304),(198,239478005799084820490659234402415346549747235487424532),(200,15168323771),(202,76170813146920072727036057),(203,139103523315860),(204,16980222145),(206,72544072581564331212529823),(207,986375740105851025),(208,1828862576704976956448257170321242866443624465),(209,1351813),(210,1417381),(211,15637618825),(212,84566322304083712842512434509895063568878412409061401),(213,12953313437),(214,8892375589155425984688),(216,1044937379943841927),(217,160531650748437),(220,96718677547955176495046688),(223,932335293490765957),(224,2039895),(225,2040009),(226,16980517057),(227,860274950539501701),(229,4868332962467339109741472991289480),(234,8215247431306696700396243467370527),(236,8215069165220513699564082417418244),(242,170159960956072912572372015517330179301396),(244,16644735060),(248,6510915955380102107651694827659289),(250,4219177004745284363123610434470021),(253,10330469445491778330632),(260,31133566511757490439618580),(273,9298239993615932465245),(277,9150287705672744706081),(309,32040297616812779986280454),(318,96768164659336),(325,14362280022),(330,11745419399),(331,15503581351),(332,15503515783),(333,126458064961591),(334,9298113859840010592280),(342,16712016073),(345,127554490237064),(346,127555161342088),(347,127555161325704),(354,12483674284),(360,12987016787981905403921),(361,65968618546274667738542343942266044420),(373,13422616648),(380,2292169806059954760057502753415200),(387,1040449722094067847),(405,132504104698031),(407,12953460909),(413,12953460881),(414,16174817457),(416,9445818439364976550033),(479,479138343962291096286975437379767795712031),(497,5132066190663524683011429501534240),(515,9445818464107209818298),(529,1139542661550219465),(530,1126030763626078369),(541,252565763055637102942576877574),(565,77380587633869427754631340),(566,1026932878649892996),(568,1026937276964839556),(570,257522661590296898781246423072),(575,626472924366119513522418909340),(576,279803768465896889575868178452),(579,1071984270166794375),(588,1116972981668618360),(595,13135108711154585501781),(612,1008927826794635420),(647,9150296712871999447073),(650,881488572200653370440024850517),(661,126458535796936),(681,139103724904663),(689,10810269444492654731308),(696,779214006007242888),(700,131956362371276),(725,467991207652127831931147296860),(726,108312969576589),(733,2535563671855448907461402672087084),(759,9445859002551438655694),(764,77380550627777544346738844),(797,16175145191),(807,15436906723),(819,8597142120531425009812),(824,16175145161),(834,125732454690528032190963780),(848,11806208971389683359769),(855,15638257865),(887,72544035665544439613612189),(889,37783101282034713646121028),(896,1044945627421900945),(898,1135037413527888044),(943,9798992004),(972,1032479775533247784055673954340),(998,1445708812404367385),(1002,309517654655852341340592898077),(1006,240188175866946180767973294100),(1017,12987016787981905420305),(1022,1319590975911280644),(1034,3449113),(1037,3547417),(1043,3547421),(1052,30830043577577798159613956),(1055,1783483730447679532),(1066,3383607),(1070,309514329667054482995764502548),(1075,1153060607257886927),(1081,3547457),(1085,1878069770868924493),(1094,262472003637517751443241058334),(1117,3514721),(1122,3481957),(1128,16711942240),(1133,3481969),(1169,136904230830167),(1170,1044961568394117254),(1173,70126220915305778919956615),(1192,1153054011261984961),(1220,67),(1226,116556286443604),(1231,2292174755704676234238833057022001),(1237,671105071203450965),(1238,37783101282034713646080029),(1256,1153054010187808927),(1285,9445872498503692271774),(1310,12987016787981033013279),(1334,96716463916146683877253149),(1336,1139541012484047021),(1342,12953575596),(1343,3416421),(1349,3416445),(1360,7822108621017824526366),(1369,9150310206077084893214),(1375,1139542661952815261),(1382,141295566651456),(1384,2040049),(1386,3416405),(1389,34155881083312061513474077),(1392,2892097),(1396,1040449725517078678),(1405,5866771764703841648776),(1439,29319845709414273399390228),(1444,9335052421375286984858),(1459,196271215050812),(1474,3449161),(1477,140754468847838),(1492,1139531116677685405),(1496,229254349103172),(1502,1080989263283986486),(1504,12987016787981905764384),(1515,37783101282028116576018457),(1523,8855464086055177527368),(1542,34156139369260889183625233),(1545,279804977834523939713378205728),(1553,7379400274594278998037),(1568,8322211925),(1569,16913186940),(1572,154487558414356),(1599,279805582297442755326731616278),(1619,4612194980716792684617),(1650,131957302001805),(1683,1135012671898640540),(1685,123709488251030),(1690,140754468593854),(1693,139103322169557),(1702,9298059818841827450941),(1710,37782916796577929578946591),(1711,1878069771674361916),(1715,106389641527147772022104089),(1718,309519165702428384634584989728),(1730,1589839395522650204),(1737,12986944727088862855199),(1738,84627943571735746252578835),(1740,1117015317564457080),(1741,77380587624848482054406264),(1743,67103315944335515105501319),(1744,139102650900639),(1745,120410953269398),(1750,139102516682909),(1753,77380587624847383616520312),(1756,309519165702320285048851537928),(1759,14942159953224739758086),(1769,130869688240410236721250326),(1776,1040453574143418569),(1785,1878056576125411405),(1789,12987070831176628543513),(1793,168797668150216573936684183442075429158916),(1796,8781695141208057897161),(1798,1080986520544739358),(1804,99135754568056224505602065),(1811,4462669912998103529001676059066508),(1815,76170591758968490734878868),(1817,4219248806174810695723536633364614),(1822,999917329072046230),(1826,132506050896044),(1827,2109568691251464602314677927723016),(1832,8412674679794329354372),(1833,139104932700348),(1836,8191322758106250936466),(1838,68916815457832183499653268),(1845,1004420927825969182),(1846,9335174029560946065580),(1848,111225787599528250737033264),(1850,240186059361313636029634420761),(1853,8154415732221512163463),(1857,70126220933327874010955926),(1874,1080995317645164735),(1876,1117003217701371920),(1887,1067478469435760772),(1891,14698602694),(1893,11437274089914821238809),(1900,2040033),(1915,2040001),(1916,12544240884268099248148),(1923,2072825),(1939,106390084321065883868045337),(1940,37782658542155949306093600),(1943,84628386334138555909193748),(1960,37783101291044113534853193),(1975,237502900961340),(1982,1080994217999245484),(1992,118211594215559),(1996,9445858997602965242062),(2009,11806208974138932191257),(2041,126459138834519),(2042,2150175606465101724096830399414301),(2044,13422485576),(2050,123709488111775),(2076,623994626140793147029368209580),(2079,12987016787981436035104),(2083,5192923331761425220952177470046368),(2108,126458870366263),(2117,2031830),(2132,8523395679382683246727),(2141,96717644530288698027540505),(2156,96718677764131257546375213),(2170,1711436585125814331),(2212,9335178522163913654445),(2216,9150287705672744869909),(2219,5829873772402676318229),(2220,309519165702374330993159118865),(2242,131956831289431),(2257,8265145769249046364316),(2259,136905304703072),(2269,12987016787981905371153),(2277,37783101282034714451451936),(2279,96718234970215894479208465),(2286,9150666049822886010953),(2307,84627205701971148200394772),(2314,136354877866039),(2317,2292169798806215334382848591446033),(2322,37782510824072227158482973),(2340,75566055071188231870718099),(2352,9150485859658302169097),(2353,7674638247921714298889),(2358,12986944719391476154397),(2362,8194885795656482901272291365355549),(2363,3568273057008844520987282489614879135558271005),(2429,1711436585126076507),(2445,12987070831176427577376),(2468,131402243891334),(2476,4612194980717128228937),(2482,14647043593583743614985),(2483,1878069771674361948),(2489,15975173132047370936345),(2495,999917329071644804),(2497,12986944720490987782175),(2501,1878056575655550996),(2535,138553901154359),(2553,8855513638850856059080),(2564,1139528367697264668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2721270 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xefc1359373117d 0x6e435090d9062e 0x267a02ac3f10472 0x4bec738931b2706) (w 0x2a2c46d88bb21ea 0x154435886f10e2 0x14b411c809900c6 0x11140a240558db2)) (q (w 0x246c9308c0d1b72 0x25dc31390a90076 0x29ac3f086d900aa 0x33c50d91dd000a) (w 0x10242b081410056 0x272c5288a611312 0x61c51d808314b2 0x3140088a670042))) (q (q (w 0x1d6402e4005800e 0xee3578e09090e 0x2414c81631b45 0x69437e81592492) (w 0x3aa408d8387058a 0x473c1658313062e 0x5ac53084150d42 0x8411c81b5030e)) (q (w 0x1c7c357848314ce 0x2afc07887a90f42 0xec3bc80110e3a 0x296451d8a6b01c2) (w 0x272c4bb83f10106 0x40fc0204055818a 0x365400b8d93147a 0x205445d8ecb03f6)))) (q (q (q (w 0x21a4436887110aa 0x26244bb814700aa 0x26540c389cb14c2 0x4453382390106) (w 0x1060108005018a 0x1040998ba914e1 0x1c7438f8abf0f42 0x29ac3bc80e10076)) (q (w 0x31451d808314b2 0x21ec45a403b8022 0x267c3504041a07e 0x21aa02ac2390372) (w 0x1804303805526ce 0x1562df86d91aba 0x16fc36c80611819 0xc1c08e819e80bb))) (q (q (w 0x2b8402e40038006 0x25dc001891b2376 0xec2df804100aa 0x272c5288a611312) (w 0x26540c38a3b14b2 0x4453382390106 0x1c0108005018a 0x40fc6f988b48007)) (q (w 0x374c45f403b8b7a 0x112020ca3d0c0e 0xfc402085b51c06 0x2cfa022c239028e) (w 0x1040228c130876 0x18c18b811b0712 0x391c85d82cb00ce 0xfc401b81f12436))))) (q (q (q (q (w 0x14b422591cb028e 0x452201bc2390076 0x13ec0998009157e 0x25dc0d4819d1752) (w 0x29ac3bc80e1006e 0xc50d91dd2396 0x2624204862d0472 0x29644e58a5114c2)) (q (w 0x299c01081871476 0x144ca81b50022 0xe0038083018a 0xde18b85bb194d) (w 0x391c9c580ff26c9 0x20fc01b85210d0a 0x6e435090d9062e 0xfc40a3844b0db2))) (q (q (w 0x6cc02387fc806f 0x3b2c1da810b01fe 0x357c9c58799102a 0x21a4435886d10aa) (w 0x6244bb850f006e 0x286c8ee91591236 0x33c000800f14d6 0x262400289950006)) (q (w 0x29644e58a5114c2 0x61c0b58a3b0106 0x3140088a670042 0xa6405b4001800e) (w 0x4f40a58e8303b2 0x312431380b3240e 0x1f3493a8e7512ee 0x265406791510b82)))) (q (q (q (w 0x120c211800f0d5e 0x20c52c89cb14c2 0x4453381871476 0x314000822b12b6) (w 0x102001c02102d6 0xb4a002cff5036e 0x22fc08180fb1036 0x20fc0028bc10fba)) (q (w 0x1a841d983a7062e 0xfc40a3852d14da 0xbe407d8838800b 0x3b2c9038017008e) (w 0x21a44368855102a 0x473a002c147000a 0x198448d80c10ac6 0x155c53f8b4903ea))) (q (q (w 0xb7c009802d0012 0x13bc27d8685058e 0x33942228f7d1d7e 0x1e842c292770dae) (w 0x29442d985c50b72 0x10240ce81090ef2 0x189c2b090a90072 0x34ec067800512ee)) (q (w 0x29ac0018a1b23ba 0x44ad816b0456 0x840c3801114ce 0x29644c48a611396) (w 0x1c0628a3b0106 0x5e40318dbe8013 0x52c09c40138fba 0x2f0445f881b0026)))))) (q (q (q (q (q (w 0x29844c492750012 0x8ac4ad81871396 0x14b4010816b0002 0x286c51d8d3b019e) (w 0x445338a6b0006 0x3a44464009818a 0x359c31b85b30b72 0x21c45c288bb24da)) (q (w 0x42a401c800910da 0x14b400289770c4e 0x26242b08d3b019e 0x20c52c89cb14c2) (w 0x8ac4ad8a67030e 0x448ee816b0002 0x8453580031436 0x1600380c51476))) (q (q (w 0x112c2408553019d 0x286c002899522a2 0x29645288a6b0006 0x840b58a3b0106) (w 0x44ad801114ce 0x52001c007018a 0x22ec6b38a1b1bc2 0x1e444bb88fd0c4e)) (q (w 0x294436c85c7244a 0x16003895b076e 0x5b450d8bd71329 0x140678613001e) (w 0x299c000895b0006 0x28ec01081870022 0x31452c89cb14a2 0x272c3b480070106)))) (q (q (q (w 0x49457d4001818a 0x161db87d48007 0x62c0ca829b01d9 0x30c1458f070386) (w 0x260008ed90ed6 0x17ba008c12d0315 0x1e7c72984c92346 0x310a009c7b90ef2)) (q (w 0xc4a789ad1e0e 0x288c50680f312d2 0x444dd8a251452 0x16244918775055a) (w 0x3b6456880c30012 0xa2a001c0070002 0x3b643b580c3032a 0x40e08f070386))) (q (q (w 0x73c0d089128013 0x288c0618a2502fa 0xa7c2b84011800e 0x44693826707ca) (w 0x68c0c780590192 0x28343af817700ee 0x60c0ae815b02be 0x10241458f070386)) (q (w 0x28a476c876b0186 0x456880030012 0x14b42df885c8023 0x284c5278a3f12aa) (w 0x70c1754015800e 0x744ba40178002 0x3dbc48c8827048a 0x11d410483b70faa))))) (q (q (q (q (w 0x88c4ac8f29012a 0x84c00091a714ba 0x144a9401d8896 0x5c00e86d926b2) (w 0x543ba86871312 0x57c10980f9024a 0x2b4476c81c31e0e 0x2d452040058002)) (q (w 0x49400a800514ae 0x5540c5821301f2 0xa2c783818302be 0x3b64568876b0186) (w 0xc00480010386 0x560038ff2800b 0x547fc93592309 0xc00289231882))) (q (q (w 0x70c76c8ad10186 0x17f463f40038002 0x50243dc81350466 0x2a2002c58901c2) (w 0x71c11e86ef037e 0x26b4222894f029a 0x68c002815f0de6 0x25a4550809f00ee)) (q (w 0x288c506847901de 0x445128a291442 0x70c76c8ad10186 0xc09e80090002) (w 0x13c0004005800e 0x4600f80008013 0x1b645208b670a29 0x24008806f26b2)))) (q (q (q (w 0x57c3af80770746 0x1dd4783818302ba 0x70c76c8ad10186 0x8c00280030002) (w 0xe000876b0186 0x400181a70ee9 0x1678380008007 0x394471781bf1cb9)) (q (w 0x1dd4295807b0cce 0x30c14580098ac2 0x1d94003892f0ed6 0x70c00280c3126e) (w 0x247a008c0010006 0x24cc0088085135a 0x140af81c3125a 0x4568893d125e))) (q (q (w 0x3b640038003126a 0xf8c07840058002 0x1b456d891f01c2 0x24b4499844b0a5a) (w 0x70c76c87790f72 0x2b4449e803102be 0x4600389350002 0xb143af8295026d)) (q (w 0x32405e81a50346 0xa5416d82c4802b 0x1fc49282b3056e 0x30c0a880c9002a) (w 0x240c00ac08b1356 0xab4499829d181a 0x30c49b86891db2 0x4436c87850ade))))))) (q (q (q (q (q (q (w 0x4568893d000a 0x5e0038003126a 0x24b47a88ed91265 0x24f40028011002e) (w 0x2b440018937126a 0xe00380010186 0x1600380c30011 0x478380690001)) (q (w 0x40e1804e8013 0x51c738896e8023 0x236c13e8f2f0626 0x22fc45c80c71036) (w 0x189c3d386370eba 0x4dfc7c8804b0bfa 0x1407c80390172 0x5ac32785610ee6))) (q (q (w 0x8e431684970f0a 0xf429680c30136 0x40018ad10012 0x5e0b380070022) (w 0x21400287651379 0x270c4e489ad128e 0x30c31680171382 0x4568800302d6)) (q (w 0x4424b80090f0a 0x3b6483c4005800e 0x3b6446840098186 0x40288001000a) (w 0x1343ad80b0800b 0xafc0d285791416 0x39b472980eb157e 0x1024070813b01e2)))) (q (q (q (w 0x43dc877915a2 0x39d47354011800e 0xddc008894d08fe 0x15bc50e89b915a2) (w 0x70c00182390c5a 0x5e00080050062 0x256423f8e751c19 0x18b42b78a690022)) (q (w 0x2b4400280310472 0x7600183770002 0x129c4a191570319 0x21cc40d8a7f1f66) (w 0xbbc31b88bf116a 0xe8c08485fd0c4e 0x4f3c008801308fe 0xddc00e809b0a5a))) (q (q (w 0x15bc0b589890186 0x70c00182390c5a 0x2b4400b80050062 0x251a009c0070002) (w 0x27244e68adb0022 0x5c56880131382 0x1c00280010062 0x4568803c8023)) (q (w 0x3e40b9886a8027 0x1a241bb801b00ca 0x1d7c04e80ea802f 0x8fc03e81cb1b3e) (w 0x5c4b38e6b021e 0x2f9c3448c0d1222 0x70c5098a15142e 0xc31689890186))))) (q (q (q (q (w 0x2b4400280110b7e 0x59c00380130002 0x353461181e4802f 0x1e140b58a17129a) (w 0xddc00980170386 0x16fc00189890002 0x242a009c011000a 0x1a241568c0d002a)) (q (w 0x270c4e489b9177a 0x16fc06180131382 0x45688011000a 0x472c01a4013800e) (w 0x125c11c856f024e 0x27048e589c8802b 0x445688013002a 0xc00080c30472))) (q (q (w 0x24001c007000a 0x3b644df40058002 0x60008003000a 0x3b1c717892b0071) (w 0x15843578ae90906 0x18b408992150056 0x160b0842c8007 0x272c50d80032115)) (q (w 0x2b2001c1e9018a 0x61407e8755034a 0x1ac217400981ca 0xcf43e4840113a2) (w 0x2c0528d988023 0x15c0298da31c7a 0x1c416280bb00b6 0x64419e80d70656)))) (q (q (q (w 0x44f280970c9e 0x15fa005c0070ac2 0x15342038ebf0e0a 0x39143aa8d990086) (w 0x414035871902e2 0x2400882650016 0x22404b864f0322 0x1f24013816b0ac2)) (q (w 0x1c00089e50242 0x6940d880d68013 0x18ec81c82bf00d6 0x28ec0e2876514b2) (w 0x2794533833d0012 0x125c3168001018a 0x13147134009800e 0x12408b846d015e))) (q (q (w 0x8846b68a7d0b66 0x32413681a50346 0x2145358977017a 0x6ac072818501fa) (w 0x9c52884971b5a 0x2e003800113ca 0x29ac06d88671b65 0x4e2b089e5159a)) (q (w 0x5679385c71b09 0x2944005895b0026 0x2e0038001004e 0x9943628499007d) (w 0x100408681b102ca 0x34d415f832f034a 0x36cc06b846b208e 0x29ac06d87790332)))))) (q (q (q (q (q (w 0x4644f2812f159a 0x1c000802702d6 0x2c097895b002a 0x314528802713ca) (w 0xc24b80090e4e 0x1c0f480010c5a 0x286c0bf908a8007 0x3140018a4703d2)) (q (w 0x184c80281748013 0x5ac00484972116 0x31401389e5148e 0xe0f480010006) (w 0x132438086af1d49 0x7340d28b8b04ca 0x65c23590471b32 0x7140cc811f1b36))) (q (q (w 0x29ac6d080db0ef2 0x2794013816b159a 0x4001856f001a 0x69453e4009800e) (w 0xcac21780750017 0x1f2404b8671035a 0x15bc00689e5067a 0x2942009c0010006)) (q (w 0x2453385bf26ce 0xc2b7800d148e 0x28453e4015800e 0xcec12a804901ba) (w 0x18e448d8ea90a3a 0x88400a88b50fe6 0x27940d5818512ee 0x299c2df8001004e)))) (q (q (q (w 0x15bc0068a470012 0x38cc23840158006 0x68c2d68299052e 0x1abc38082b50966) (w 0x344f2833b0906 0x1c00080030ade 0x37ec28e81e1242a 0x22d41688ea91236)) (q (w 0x16fc0b591510066 0x291c0048001004e 0xc2b7800d12b6 0xbc1258004802f) (w 0xcec00b89770802 0xb4428e891b1d52 0x256c01988b51bf6 0x4c533801522a2))) (q (q (w 0x27940b580090b7e 0x340138a471396 0x1600180010ade 0x2ec448d88831c31) (w 0x112c52381850682 0x20ca004c00714a2 0x231445a814f03aa 0x3be4033889f15aa)) (q (w 0x51c00491510302 0x29644bb85bf0d1a 0x25c0088a6b0426 0x29840e281210f92) (w 0x291c4f2816b140a 0x29442258001004e 0x1c001856f001a 0x4fcc9a492628013))))) (q (q (q (q (w 0xcbc212801904ca 0x16cc73d80f9039a 0x11ac67290471b32 0x5bc0cc811f032e) (w 0x29ac6d080db0ef2 0x47742969359159a 0x286c225800914ce 0x27940b58a51000a)) (q (w 0x340138a471396 0x1c00180010ade 0x2c2174005a116 0x19c42a781ad01a6) (w 0x143e58951067a 0xc2b7800d13ca 0x49840c040098002 0x2acc0a380091436))) (q (q (w 0x18b44e58a510242 0x2fc48d82290126 0x14048895b004e 0x15bc006800113ca) (w 0x162004c0070006 0x3964073808f0b56 0x29643a987551a56 0x40142fc800f1f32)) (q (w 0x1f2c013816b0c26 0x2444ad85cb004a 0x2453386d913ca 0x34002809314a2) (w 0x1c00080030ade 0x14c400c400ba116 0x286c930844b23ba 0x172c0048a670016)))) (q (w 0x24448d915112b6 0x294400280bf0126 0x344f2802702d6 0x1c00080030ade) (w 0xc06180288007 0x3bdc00140018002 0x2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h58 h59 h64 h81 h91 h92 h108 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721270 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z762,Z4095,Z762,Z762⟩,(R u127 Z1589 127),Z2386⟩,⟨⟨Z181,Z3651,Z181,Z181⟩,Z925,Z1798,(R Z2644 u123 123)⟩,⟨⟨Z469,Z3881,Z469,Z469⟩,(R u85 Z1157 85),(R u37 Z1962 37),Z2802⟩,⟨⟨Z596,Z4011,Z596,Z596⟩,Z1410,(R (R Z2166 u108 108) u122 122),(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3447,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z784,Z4115,Z784,Z784⟩,Z1640,(R u127 Z2424 127)⟩,⟨⟨Z287,Z3713,Z287,Z287⟩,Z1016,Z1841,Z2676⟩,⟨⟨Z495,Z3919,Z495,Z495⟩,(R Z1205 u20 20),Z2017,Z2851⟩,⟨⟨Z650,(R Z4032 u20 20),Z650,Z650⟩,Z1496,(R u101 Z2304 101),(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3522,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z806,Z4134,Z806,Z806⟩,(R u101 (R u65 Z1703 65) 101),(R Z2482 u108 108)⟩,⟨⟨Z343,Z3776,Z343,Z343⟩,(R u85 Z1064 85),(R u101 Z1889 101),Z2692⟩,⟨⟨Z515,Z3938,Z515,Z515⟩,Z1228,Z2047,Z2901⟩,⟨⟨Z698,(R Z4057 u91 91),Z698,Z698⟩,Z1529,Z2342,(R u127 Z3295 127)⟩⟩,⟨⟨⟨Z146,Z3601,Z146,Z146⟩,⟨Z823,Z4156,Z823,Z823⟩,Z1755,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z408 1),Z3832,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1107 85),(R u37 Z1915 37),Z2768⟩,⟨⟨Z556,(R Z3965 u91 91),Z556,Z556⟩,Z1322,(R u121 Z2093 121),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z724,Z4074,Z724,Z724⟩,Z1548,Z2368,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z772,Z4099,Z772,Z772⟩,Z1606,(R Z2408 u63 63)⟩,⟨⟨Z185,Z3658,Z185,Z185⟩,(R Z930 u81 81),Z1808,Z2648⟩,⟨⟨Z473,(R Z3900 u20 20),Z473,Z473⟩,(R u85 Z1168 85),(R u101 Z1985 101),Z2812⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4020 u20 20),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R u21 Z1455 21),Z2170,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z788,Z4120,Z788,Z788⟩,Z1647,(R u127 Z2428 127)⟩,⟨⟨Z291,Z3746,Z291,Z291⟩,Z1027,Z1851,Z2680⟩,⟨⟨Z499,Z3925,Z499,Z499⟩,Z1216,Z2023,Z2871⟩,⟨⟨Z660,Z4040,Z660,Z660⟩,Z1504,(R u101 Z2316 101),(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3546,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z810,Z4139,Z810,Z810⟩,Z1724,(R Z2486 u108 108)⟩,⟨⟨Z353,Z3783,Z353,Z353⟩,(R u21 Z1077 21),(R u101 Z1895 101),Z2697⟩,⟨⟨Z519,Z3946,Z519,Z519⟩,(R u121 Z1280 121),Z2051,Z2908⟩,⟨⟨Z707,(R Z4061 u91 91),Z707,Z707⟩,Z1536,Z2346,(R u127 Z3299 127)⟩⟩,⟨⟨⟨Z159,Z3614,Z159,Z159⟩,⟨(R u21 (R u1 Z836 1) 21),Z4163,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1759,Z2586⟩,⟨⟨(R u65 Z437 65),Z3861,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1111 85),(R u101 Z1934 101),Z2778⟩,⟨⟨(R Z564 u91 91),Z3970,(R Z564 u91 91),(R Z564 u91 91)⟩,(R Z1339 u122 122),(R u121 Z2106 121),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z745,Z4079,Z745,Z745⟩,Z1553,Z2372,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3432,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z776,Z4105,Z776,Z776⟩,Z1627,Z2413⟩,⟨⟨Z189,Z3666,Z189,Z189⟩,Z956,Z1814,Z2653⟩,⟨⟨Z479,Z3906,Z479,Z479⟩,Z1180,(R u101 Z1995 101),(R u127 Z2837 127)⟩,⟨⟨Z618,(R Z4024 u20 20),Z618,Z618⟩,(R u85 Z1478 85),(R (R Z2217 u108 108) u123 123),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z792,Z4125,Z792,Z792⟩,(R Z1655 u92 92),(R Z2457 u44 44)⟩,⟨⟨(R Z298 u69 69),Z3756,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1038,(R Z1866 u108 108),Z2684⟩,⟨⟨Z503,Z3930,Z503,Z503⟩,Z1220,Z2030,(R Z2883 u64 64)⟩,⟨⟨(R Z669 u69 69),Z4047,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1513,Z2325,(R u127 (R Z3259 u123 123) 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z815,Z4145,Z815,Z815⟩,Z1732,Z2541⟩,⟨⟨Z399,Z3823,Z399,Z399⟩,(R u21 Z1081 21),Z1905,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z531,Z3951,Z531,Z531⟩,Z1300,Z2055,(R u121 Z2939 121)⟩,⟨⟨Z713,Z4066,Z713,Z713⟩,Z1540,Z2356,Z3303⟩⟩,⟨⟨⟨Z173,Z3618,Z173,Z173⟩,Z903,Z1763,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1130 21),(R u101 Z1938 101),Z2793⟩,⟨⟨Z586,Z3974,Z586,Z586⟩,Z1395,Z2135,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z749,Z4083,Z749,Z749⟩,Z1559,Z2376,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3437,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z780,Z4110,Z780,Z780⟩,(R Z1631 u64 64),Z2417⟩,⟨⟨(R Z270 u5 5),Z3696,(R Z270 u5 5),(R Z270 u5 5)⟩,Z972,Z1831,Z2661⟩,⟨⟨Z488,Z3914,Z488,Z488⟩,Z1196,(R u101 Z2000 101),(R u127 Z2841 127)⟩,⟨⟨(R Z644 u5 5),(R Z4028 u20 20),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1487 85),(R Z2222 u123 123),Z3200⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z796,Z4129,Z796,Z796⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z331,Z3761,Z331,Z331⟩,(R u21 Z1046 21),(R Z1870 u108 108),Z2688⟩,⟨⟨Z507,Z3934,Z507,Z507⟩,Z1224,Z2043,Z2889⟩,⟨⟨Z684,(R Z4053 u91 91),Z684,Z684⟩,Z1518,Z2333,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z819,Z4151,Z819,Z819⟩,Z1750,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z403,Z3828,Z403,Z403⟩,(R u85 Z1103 85),(R u37 Z1910 37),Z2764⟩,⟨⟨Z543,Z3957,Z543,Z543⟩,(R (R Z1312 u25 25) u58 58),Z2060,(R u121 Z2943 121)⟩,⟨⟨Z720,Z4070,Z720,Z720⟩,Z1544,Z2362,Z3307⟩⟩,⟨⟨⟨Z177,Z3635,Z177,Z177⟩,Z921,Z1773,Z2630⟩,⟨⟨Z459,Z3876,Z459,Z459⟩,(R u21 Z1140 21),Z1957,Z2797⟩,⟨⟨(R Z590 u44 44),Z3979,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1401,(R (R Z2142 u41 41) u58 58),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z754,Z4087,Z754,Z754⟩,Z1582,Z2380,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3378,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z766,Z4096,Z766,Z766⟩,(R u127 Z1595 127),Z2387⟩,⟨⟨Z182,Z3653,Z182,Z182⟩,Z926,Z1799,(R Z2645 u123 123)⟩,⟨⟨Z470,Z3895,Z470,Z470⟩,(R u85 Z1159 85),(R u37 Z1969 37),Z2803⟩,⟨⟨Z602,(R Z4017 u20 20),Z602,Z602⟩,Z1413,(R (R Z2167 u108 108) u122 122),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3454,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z785,Z4116,Z785,Z785⟩,Z1641,(R u127 Z2425 127)⟩,⟨⟨Z288,Z3715,Z288,Z288⟩,Z1018,(R Z1842 u44 44),Z2677⟩,⟨⟨Z496,(R Z3922 u20 20),Z496,Z496⟩,Z1213,Z2019,(R u127 Z2852 127)⟩,⟨⟨Z651,(R Z4034 u91 91),Z651,Z651⟩,Z1500,(R u101 Z2310 101),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z807,Z4136,Z807,Z807⟩,(R u101 (R u65 Z1704 65) 101),(R Z2483 u108 108)⟩,⟨⟨Z344,Z3778,Z344,Z344⟩,(R u85 Z1066 85),(R u101 Z1890 101),Z2693⟩,⟨⟨Z516,Z3940,Z516,Z516⟩,Z1230,Z2048,Z2902⟩,⟨⟨Z700,(R Z4058 u91 91),Z700,Z700⟩,Z1530,Z2343,(R u127 Z3296 127)⟩⟩,⟨⟨⟨Z150,Z3602,Z150,Z150⟩,⟨Z824,Z4157,Z824,Z824⟩,Z1756,Z2573⟩,⟨⟨(R u1 Z411 1),Z3854,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1108 85),Z1931,Z2770⟩,⟨⟨(R Z559 u91 91),Z3966,(R Z559 u91 91),(R Z559 u91 91)⟩,(R (R Z1336 u92 92) u122 122),(R u121 Z2096 121),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z734,Z4075,Z734,Z734⟩,Z1549,Z2369,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z773,Z4100,Z773,Z773⟩,Z1608,Z2409⟩,⟨⟨Z186,Z3661,Z186,Z186⟩,(R Z932 u81 81),Z1809,Z2649⟩,⟨⟨Z474,(R Z3902 u91 91),Z474,Z474⟩,(R u85 Z1169 85),(R u101 Z1986 101),Z2813⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4021 u20 20),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R u21 Z1461 21),(R (R Z2192 u41 41) u44 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3465,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z789,Z4121,Z789,Z789⟩,Z1648,Z2430⟩,⟨⟨Z293,Z3747,Z293,Z293⟩,Z1031,Z1856,Z2681⟩,⟨⟨Z500,Z3927,Z500,Z500⟩,Z1217,Z2025,(R Z2880 u64 64)⟩,⟨⟨(R Z665 u69 69),Z4042,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1507,(R u101 Z2317 101),(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z811,Z4141,Z811,Z811⟩,Z1726,(R Z2487 u108 108)⟩,⟨⟨Z365,Z3816,Z365,Z365⟩,(R u21 Z1078 21),(R u101 Z1898 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z520,Z3948,Z520,Z520⟩,(R (R Z1282 u81 81) u91 91),Z2052,Z2909⟩,⟨⟨Z709,(R Z4062 u91 91),Z709,Z709⟩,Z1537,Z2348,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3615,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4165,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1760,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z440 65),Z3862,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1112 85),(R u101 Z1935 101),Z2790⟩,⟨⟨Z565,Z3971,Z565,Z565⟩,(R (R Z1340 u92 92) u122 122),(R u121 Z2109 121),Z3052⟩,⟨⟨Z746,Z4080,Z746,Z746⟩,Z1554,Z2373,Z3322⟩⟩⟩,⟨⟨⟨⟨Z35,Z3433,Z35,Z35⟩,⟨Z777,Z4106,Z777,Z777⟩,(R Z1628 u64 64),(R u127 Z2414 127)⟩,⟨⟨Z258,Z3668,Z258,Z258⟩,(R Z959 u20 20),Z1815,Z2655⟩,⟨⟨Z481,Z3907,Z481,Z481⟩,Z1182,(R u101 Z1996 101),Z2838⟩,⟨⟨Z621,(R Z4025 u20 20),Z621,Z621⟩,(R u85 Z1481 85),(R (R Z2219 u108 108) u123 123),Z3193⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z793,Z4126,Z793,Z793⟩,Z1656,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z300,Z3758,Z300,Z300⟩,(R Z1039 u92 92),Z1867,Z2685⟩,⟨⟨Z504,Z3931,Z504,Z504⟩,Z1221,Z2031,(R Z2884 u64 64)⟩,⟨⟨(R Z670 u69 69),(R Z4050 u91 91),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1514,Z2329,(R u127 (R Z3260 u123 123) 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3570,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z816,Z4146,Z816,Z816⟩,Z1735,Z2553⟩,⟨⟨Z400,Z3824,Z400,Z400⟩,(R u21 Z1083 21),(R u37 Z1907 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z538,Z3952,Z538,Z538⟩,Z1305,Z2056,(R u121 Z2940 121)⟩,⟨⟨Z715,Z4067,Z715,Z715⟩,Z1541,Z2358,Z3304⟩⟩,⟨⟨⟨Z174,Z3619,Z174,Z174⟩,(R Z904 u20 20),Z1765,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z449 65),Z3868,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1131 21),(R u101 Z1939 101),Z2794⟩,⟨⟨(R Z587 u44 44),Z3975,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1397,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z751,Z4084,Z751,Z751⟩,Z1561,Z2377,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3439,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z781,Z4111,Z781,Z781⟩,(R Z1632 u64 64),(R u127 Z2418 127)⟩,⟨⟨(R Z272 u5 5),Z3708,(R Z272 u5 5),(R Z272 u5 5)⟩,Z981,Z1834,Z2664⟩,⟨⟨Z489,Z3915,Z489,Z489⟩,Z1197,Z2009,Z2842⟩,⟨⟨Z645,(R Z4029 u20 20),Z645,Z645⟩,(R u85 Z1488 85),Z2276,(R Z3205 u122 122)⟩⟩,⟨⟨⟨Z87,Z3517,Z87,Z87⟩,⟨Z797,Z4130,Z797,Z797⟩,(R u37 (R u1 Z1672 1) 37),Z2465⟩,⟨⟨Z333,Z3762,Z333,Z333⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1873 37),Z2689⟩,⟨⟨Z509,Z3935,Z509,Z509⟩,Z1225,Z2044,Z2892⟩,⟨⟨Z690,(R Z4054 u91 91),Z690,Z690⟩,Z1519,Z2335,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z820,Z4152,Z820,Z820⟩,Z1752,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z404,Z3829,Z404,Z404⟩,(R u85 Z1104 85),(R u37 Z1911 37),Z2765⟩,⟨⟨Z545,Z3958,Z545,Z545⟩,(R (R Z1313 u25 25) u58 58),Z2061,(R u121 Z2944 121)⟩,⟨⟨Z721,Z4071,Z721,Z721⟩,Z1545,Z2365,Z3308⟩⟩,⟨⟨⟨Z178,Z3639,Z178,Z178⟩,Z922,Z1791,Z2639⟩,⟨⟨Z460,Z3877,Z460,Z460⟩,(R u21 Z1141 21),Z1958,Z2798⟩,⟨⟨(R Z591 u44 44),(R Z3981 u20 20),(R Z591 u44 44),(R Z591 u44 44)⟩,Z1404,(R (R Z2143 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨Z755,Z4088,Z755,Z755⟩,(R u127 Z1583 127),Z2381,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3380,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z767,Z4097,Z767,Z767⟩,(R u127 Z1599 127),Z2389⟩,⟨⟨Z183,Z3654,Z183,Z183⟩,Z927,Z1800,(R Z2646 u123 123)⟩,⟨⟨Z471,Z3896,Z471,Z471⟩,(R u85 Z1166 85),(R u37 Z1970 37),Z2804⟩,⟨⟨(R Z612 u92 92),(R (R Z4018 u20 20) u91 91),(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z1418 u20 20),(R Z2168 u122 122),Z3158⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z786,Z4117,Z786,Z786⟩,Z1642,Z2426⟩,⟨⟨Z289,Z3716,Z289,Z289⟩,Z1019,(R Z1843 u44 44),Z2678⟩,⟨⟨Z497,Z3923,Z497,Z497⟩,Z1214,Z2020,Z2855⟩,⟨⟨Z654,Z4035,Z654,Z654⟩,Z1501,(R u101 Z2311 101),(R u127 Z3239 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3525,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z808,Z4137,Z808,Z808⟩,Z1712,(R Z2484 u108 108)⟩,⟨⟨(R Z349 u69 69),Z3780,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1891 101),Z2694⟩,⟨⟨Z517,(R Z3943 u20 20),Z517,Z517⟩,(R u121 Z1268 121),Z2049,Z2906⟩,⟨⟨Z702,(R Z4059 u91 91),Z702,Z702⟩,Z1532,Z2344,(R u127 Z3297 127)⟩⟩,⟨⟨⟨Z152,Z3610,Z152,Z152⟩,⟨Z825,Z4158,Z825,Z825⟩,Z1757,Z2579⟩,⟨⟨(R u1 Z417 1),Z3859,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1109 85),(R u101 Z1932 101),Z2771⟩,⟨⟨(R Z561 u91 91),Z3968,(R Z561 u91 91),(R Z561 u91 91)⟩,(R (R Z1337 u92 92) u122 122),(R u121 Z2100 121),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z736,Z4076,Z736,Z736⟩,Z1550,Z2370,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z774,Z4103,Z774,Z774⟩,Z1617,(R u127 Z2411 127)⟩,⟨⟨Z187,Z3663,Z187,Z187⟩,Z936,Z1810,Z2650⟩,⟨⟨Z475,Z3903,Z475,Z475⟩,(R u85 Z1170 85),(R u101 Z1987 101),Z2816⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4022 u20 20),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R (R Z1470 u25 25) u61 61),Z2211,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3467,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z790,Z4122,Z790,Z790⟩,(R Z1653 u92 92),Z2435⟩,⟨⟨(R Z294 u69 69),Z3752,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1036 u92 92),Z1860,Z2682⟩,⟨⟨Z501,Z3928,Z501,Z501⟩,Z1218,Z2028,(R Z2881 u64 64)⟩,⟨⟨(R Z666 u69 69),Z4043,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1511,(R u101 Z2320 101),(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z813,Z4142,Z813,Z813⟩,Z1727,(R u121 Z2516 121)⟩,⟨⟨Z375,Z3817,Z375,Z375⟩,(R u21 Z1079 21),(R u101 Z1901 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z521,Z3949,Z521,Z521⟩,Z1288,Z2053,Z2910⟩,⟨⟨Z710,(R Z4063 u91 91),Z710,Z710⟩,Z1538,Z2353,Z3301⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3616,(R Z164 u20 20),(R Z164 u20 20)⟩,Z883,Z1761,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z441 65),Z3863,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1128,(R u101 Z1936 101),Z2791⟩,⟨⟨Z577,Z3972,Z577,Z577⟩,(R u59 Z1360 59),Z2112,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z747,Z4081,Z747,Z747⟩,Z1556,Z2374,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3434,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z778,Z4107,Z778,Z778⟩,(R Z1629 u64 64),Z2415⟩,⟨⟨Z261,Z3670,Z261,Z261⟩,Z968,Z1817,Z2658⟩,⟨⟨Z484,Z3908,Z484,Z484⟩,Z1190,(R u101 Z1997 101),Z2839⟩,⟨⟨Z622,(R Z4026 u20 20),Z622,Z622⟩,(R u85 Z1482 85),(R (R Z2220 u108 108) u123 123),Z3198⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z794,Z4127,Z794,Z794⟩,(R Z1657 u92 92),(R Z2459 u64 64)⟩,⟨⟨Z305,Z3759,Z305,Z305⟩,(R Z1040 u92 92),(R Z1868 u108 108),Z2686⟩,⟨⟨Z505,Z3932,Z505,Z505⟩,Z1222,Z2034,(R Z2885 u64 64)⟩,⟨⟨Z671,(R Z4051 u91 91),Z671,Z671⟩,Z1515,Z2330,(R u127 (R Z3262 u123 123) 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z817,Z4149,Z817,Z817⟩,Z1737,Z2554⟩,⟨⟨Z401,Z3825,Z401,Z401⟩,(R u21 Z1085 21),(R u37 Z1908 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z539,Z3953,Z539,Z539⟩,(R (R Z1310 u25 25) u58 58),Z2057,(R u121 Z2941 121)⟩,⟨⟨Z718,Z4068,Z718,Z718⟩,Z1542,Z2359,Z3305⟩⟩,⟨⟨⟨Z175,Z3620,Z175,Z175⟩,(R Z906 u20 20),Z1771,Z2594⟩,⟨⟨(R u65 Z450 65),Z3874,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1132 21),(R u101 Z1940 101),Z2795⟩,⟨⟨(R Z588 u44 44),Z3977,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1398,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z752,Z4085,Z752,Z752⟩,Z1570,Z2378,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3445,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z782,Z4112,Z782,Z782⟩,Z1635,(R u127 Z2420 127)⟩,⟨⟨Z284,Z3710,Z284,Z284⟩,(R (R Z983 u81 81) u91 91),(R Z1839 u44 44),Z2674⟩,⟨⟨Z491,Z3916,Z491,Z491⟩,Z1202,Z2011,(R u127 Z2849 127)⟩,⟨⟨Z647,(R Z4030 u20 20),Z647,Z647⟩,(R u85 Z1490 85),(R u37 Z2278 37),(R Z3206 u122 122)⟩⟩,⟨⟨⟨Z88,Z3519,Z88,Z88⟩,⟨Z804,Z4131,Z804,Z804⟩,(R u101 (R u65 Z1692 65) 101),Z2476⟩,⟨⟨Z334,Z3763,Z334,Z334⟩,(R u85 Z1060 85),(R u37 Z1879 37),Z2690⟩,⟨⟨Z512,Z3936,Z512,Z512⟩,Z1226,Z2045,Z2897⟩,⟨⟨Z694,(R Z4055 u91 91),Z694,Z694⟩,Z1525,Z2340,(R u127 Z3293 127)⟩⟩,⟨⟨⟨Z139,Z3587,Z139,Z139⟩,⟨Z821,Z4154,Z821,Z821⟩,Z1753,(R Z2564 u49 49)⟩,⟨⟨Z405,Z3830,Z405,Z405⟩,(R u85 Z1105 85),(R u37 Z1912 37),Z2766⟩,⟨⟨Z547,Z3959,Z547,Z547⟩,(R Z1314 u58 58),Z2062,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z722,Z4072,Z722,Z722⟩,Z1546,Z2366,Z3309⟩⟩,⟨⟨⟨Z179,Z3644,Z179,Z179⟩,Z923,Z1796,(R Z2641 u123 123)⟩,⟨⟨Z462,Z3878,Z462,Z462⟩,(R u21 Z1142 21),(R u37 Z1959 37),Z2799⟩,⟨⟨Z592,(R Z3985 u91 91),Z592,Z592⟩,Z1406,Z2161,(R u121 Z3138 121)⟩,⟨⟨Z756,Z4089,Z756,Z756⟩,Z1587,Z2382,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z771,Z4098,Z771,Z771⟩,(R Z1600 u91 91),Z2391⟩,⟨⟨Z184,Z3656,Z184,Z184⟩,Z929,Z1801,Z2647⟩,⟨⟨Z472,Z3897,Z472,Z472⟩,(R u85 Z1167 85),(R u37 Z1972 37),Z2806⟩,⟨⟨(R Z613 u108 108),(R Z4019 u20 20),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1447,(R (R Z2169 u108 108) u122 122),Z3178⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3458,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z787,Z4118,Z787,Z787⟩,Z1646,(R u127 Z2427 127)⟩,⟨⟨Z290,Z3745,Z290,Z290⟩,Z1021,(R Z1844 u44 44),Z2679⟩,⟨⟨Z498,(R Z3924 u91 91),Z498,Z498⟩,Z1215,Z2022,Z2859⟩,⟨⟨Z656,Z4037,Z656,Z656⟩,Z1503,(R u101 Z2313 101),(R u127 Z3240 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3545,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z809,Z4138,Z809,Z809⟩,Z1723,Z2485⟩,⟨⟨(R Z352 u69 69),Z3782,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1076,(R u101 Z1894 101),Z2695⟩,⟨⟨Z518,(R Z3945 u91 91),Z518,Z518⟩,(R u121 Z1271 121),Z2050,Z2907⟩,⟨⟨Z705,(R Z4060 u91 91),Z705,Z705⟩,Z1533,Z2345,(R u127 Z3298 127)⟩⟩,⟨⟨⟨Z156,Z3613,Z156,Z156⟩,⟨Z827,Z4162,Z827,Z827⟩,Z1758,Z2583⟩,⟨⟨(R u65 Z434 65),Z3860,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1110 85),(R u101 Z1933 101),Z2776⟩,⟨⟨(R Z563 u91 91),Z3969,(R Z563 u91 91),(R Z563 u91 91)⟩,(R (R Z1338 u92 92) u122 122),(R u121 Z2102 121),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z743,Z4077,Z743,Z743⟩,Z1552,Z2371,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3427,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z775,Z4104,Z775,Z775⟩,Z1618,Z2412⟩,⟨⟨Z188,Z3665,Z188,Z188⟩,Z954,Z1811,Z2652⟩,⟨⟨Z478,Z3905,Z478,Z478⟩,(R u85 Z1171 85),(R u101 Z1988 101),(R Z2832 u63 63)⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4023 u20 20),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R u85 Z1475 85),Z2214,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3488,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z791,Z4124,Z791,Z791⟩,(R Z1654 u92 92),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z296 u69 69),Z3754,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1037 u92 92),(R Z1865 u108 108),Z2683⟩,⟨⟨Z502,Z3929,Z502,Z502⟩,Z1219,Z2029,Z2882⟩,⟨⟨(R Z668 u69 69),Z4044,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1512,(R u101 Z2322 101),(R u127 (R Z3258 u123 123) 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3568,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z814,Z4144,Z814,Z814⟩,Z1729,(R Z2537 u81 81)⟩,⟨⟨Z378,Z3822,Z378,Z378⟩,(R u21 Z1080 21),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z522,Z3950,Z522,Z522⟩,Z1299,Z2054,Z2911⟩,⟨⟨Z711,Z4065,Z711,Z711⟩,Z1539,Z2354,Z3302⟩⟩,⟨⟨⟨Z172,Z3617,Z172,Z172⟩,Z901,Z1762,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z443 65),Z3864,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1129,(R u101 Z1937 101),Z2792⟩,⟨⟨Z579,Z3973,Z579,Z579⟩,(R Z1362 u25 25),Z2117,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z748,Z4082,Z748,Z748⟩,Z1558,Z2375,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3436,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z779,Z4108,Z779,Z779⟩,(R Z1630 u64 64),(R u127 Z2416 127)⟩,⟨⟨Z262,Z3677,Z262,Z262⟩,Z969,Z1818,Z2659⟩,⟨⟨Z486,Z3909,Z486,Z486⟩,Z1191,(R u101 Z1998 101),(R u127 Z2840 127)⟩,⟨⟨(R Z643 u5 5),(R Z4027 u20 20),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1484 85),(R (R Z2221 u108 108) u123 123),Z3199⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z795,Z4128,Z795,Z795⟩,(R Z1658 u92 92),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z323 u5 5),Z3760,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1041 u92 92),(R Z1869 u108 108),Z2687⟩,⟨⟨Z506,Z3933,Z506,Z506⟩,Z1223,Z2042,Z2888⟩,⟨⟨Z681,(R Z4052 u91 91),Z681,Z681⟩,Z1516,Z2332,(R u127 (R Z3263 u123 123) 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z818,Z4150,Z818,Z818⟩,Z1749,Z2560⟩,⟨⟨Z402,Z3827,Z402,Z402⟩,(R u21 Z1086 21),(R u37 Z1909 37),Z2753⟩,⟨⟨Z542,Z3954,Z542,Z542⟩,(R (R Z1311 u25 25) u58 58),Z2058,(R u121 Z2942 121)⟩,⟨⟨Z719,Z4069,Z719,Z719⟩,Z1543,Z2361,Z3306⟩⟩,⟨⟨⟨Z176,Z3632,Z176,Z176⟩,Z920,Z1772,Z2626⟩,⟨⟨Z455,Z3875,Z455,Z455⟩,(R u21 Z1133 21),(R u101 Z1941 101),Z2796⟩,⟨⟨(R Z589 u44 44),Z3978,(R Z589 u44 44),(R Z589 u44 44)⟩,Z1400,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨Z753,Z4086,Z753,Z753⟩,(R Z1579 u63 63),Z2379,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3446,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z783,Z4114,Z783,Z783⟩,Z1636,Z2421⟩,⟨⟨Z285,Z3712,Z285,Z285⟩,(R (R Z988 u81 81) u91 91),(R Z1840 u44 44),Z2675⟩,⟨⟨Z492,Z3918,Z492,Z492⟩,(R Z1203 u20 20),Z2016,(R u127 Z2850 127)⟩,⟨⟨Z648,(R Z4031 u20 20),Z648,Z648⟩,(R u85 Z1493 85),(R u37 Z2291 37),(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3521,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z805,Z4133,Z805,Z805⟩,(R u101 (R u65 Z1698 65) 101),Z2477⟩,⟨⟨Z335,Z3764,Z335,Z335⟩,(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),Z2691⟩,⟨⟨Z513,Z3937,Z513,Z513⟩,Z1227,Z2046,Z2899⟩,⟨⟨Z697,(R Z4056 u91 91),Z697,Z697⟩,Z1527,Z2341,(R u127 Z3294 127)⟩⟩,⟨⟨⟨Z141,Z3596,Z141,Z141⟩,⟨Z822,Z4155,Z822,Z822⟩,Z1754,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z406,Z3831,Z406,Z406⟩,(R u85 Z1106 85),(R u37 Z1913 37),Z2767⟩,⟨⟨Z551,(R Z3963 u20 20),Z551,Z551⟩,Z1319,Z2063,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z723,Z4073,Z723,Z723⟩,Z1547,Z2367,Z3310⟩⟩,⟨⟨⟨Z180,Z3645,Z180,Z180⟩,Z924,Z1797,(R Z2642 u123 123)⟩,⟨⟨Z463,Z3879,Z463,Z463⟩,(R u85 Z1156 85),(R u37 Z1960 37),Z2801⟩,⟨⟨Z593,Z4003,Z593,Z593⟩,Z1407,(R (R Z2164 u108 108) u122 122),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z761,Z4090,Z761,Z761⟩,(R u127 Z1588 127),Z2383,Z3352⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
