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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 53328528744465) (lf 125359358771296) (lf 53328528744465) (lf 53328528744465)) (lf 125908377247941) (lf 130307497681093)) (node (node (lf 9887797121270329483268) (lf 3219847) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128655344124076) (lf 14832738501) (lf 68726792429645)) (node (node (lf 83418980840616371454885892) (lf 13087522846) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12550840499) (lf 1531274456545656852) (lf 206716307046456)) (node (node (lf 120409073885339) (lf 15435874358) (lf 120409073885339) (lf 120409073885339)) (lf 106115557138589) (lf 123709890977949) (lf 3326211))) (node (node (node (lf 4630683653) (lf 3293515) (lf 4630683653) (lf 4630683653)) (node (lf 106113677861009) (lf 138553901154406) (lf 106113677861009) (lf 106113677861009)) (lf 98531217821735768159698950) (lf 1044962122311188646)) (node (node (lf 87420906365063) (lf 116557896908816) (lf 87420906365063) (lf 87420906365063)) (lf 12684992653) (lf 14027448463) (lf 8855504637150434525356)) (node (node (lf 7822230218758660702340) (lf 13422362659) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 99517749035156) (lf 15101255893) (lf 139105067180253)) (node (node (lf 103914386186381) (lf 131954281152576) (lf 103914386186381) (lf 103914386186381)) (lf 35738356211743) (lf 9298167940976408625308) (lf 3375385))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (lf 125905424130181) (lf 12101424440460528091144) (lf 136904835916005)) (node (node (lf 7674566190327676371080) (lf 13087473688) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745419407) (lf 62127843385361) (lf 8855513644349823500462)) (node (node (lf 118207768879239) (lf 14362673238) (lf 118207768879239) (lf 118207768879239)) (lf 4094124059) (lf 15101141145) (lf 140754267521214)) (node (node (lf 86441664369572614550798350) (lf 16107724912) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 11806208975238779568160) (lf 14967070935) (lf 3227941))) (node (node (node (lf 40133852274697) (lf 3309935) (lf 40133852274697) (lf 40133852274697)) (lf 92919941079177) (lf 1695939) (lf 136905372803241)) (node (node (lf 7748434236364146507923) (lf 105563585773596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849705) (lf 8855446076609906966728) (lf 9445818464106941382832)) (node (node (lf 10268893333) (lf 123157382692916) (lf 10268893333) (lf 10268893333)) (lf 35738221977645) (lf 1810525) (lf 141304224686305)) (node (node (lf 1318945) (lf 123159530176596) (lf 1318945) (lf 1318945)) (lf 581699) (lf 15101321377) (lf 3506485)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 88521357631633) (lf 136354475212896) (lf 88521357631633) (lf 88521357631633)) (lf 8412670172896167502018) (lf 1062977070778040484)) (node (node (lf 95118293082253) (lf 3506557) (lf 95118293082253) (lf 95118293082253)) (lf 3288702989) (lf 15906480269) (lf 110016824868412175078228012)) (node (node (lf 117108525670547) (lf 123155906297886) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 14832804037) (lf 16980599003)) (node (node (lf 981886983818403986) (lf 16643981366) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472861) (lf 139103322218709) (lf 3482023))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 303139) (lf 16644923512) (lf 303139) (lf 303139)) (lf 118210990497927) (lf 62129454243941)) (node (node (lf 113810124972175) (lf 126453501706256) (lf 113810124972175) (lf 113810124972175)) (lf 1433647) (lf 16040845519) (lf 62129856700463)) (node (node (lf 47830433718291) (lf 15301640227) (lf 47830433718291) (lf 47830433718291)) (lf 11437260579666835849238) (lf 15101255881) (lf 139104127525053)) (node (node (lf 8117288054694580748428) (lf 13423370312) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115691405471) (lf 53332690001999) (lf 3490073))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (lf 810742502202318980) (lf 13490512069) (lf 132506789404873)) (node (node (lf 7674638256168252833928) (lf 123155503644696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452239) (lf 114912858284177) (lf 13577312605488510992432)) (node (node (lf 963857191877664914) (lf 1376363) (lf 963857191877664914) (lf 963857191877664914)) (lf 12685107355) (lf 1117015867253129368) (lf 17249050873)) (node (node (lf 105014166282395) (lf 16913031292) (lf 105014166282395) (lf 105014166282395)) (lf 141300197744817) (lf 122609976598687) (lf 3309863))) (node (node (node (lf 92918464454791) (lf 3457393) (lf 92918464454791) (lf 92918464454791)) (lf 792726454291169416) (lf 1053962173398220994) (lf 893035)) (node (node (lf 46730922074131) (lf 117658213859356) (lf 46730922074131) (lf 46730922074131)) (lf 106114751766697) (lf 14430150867) (lf 2056371)) (node (node (lf 10268876937) (lf 15772057652) (lf 10268876937) (lf 10268876937)) (lf 68723839311917) (lf 68725718605909) (lf 141303956250817)) (node (node (lf 18144022437905) (lf 15772319828) (lf 18144022437905) (lf 18144022437905)) (lf 1859779) (lf 17248821409) (lf 3506487)))) (node (node (node (node (lf 106662426886276) (lf 3408201) (lf 106662426886276) (lf 106662426886276)) (node (lf 106113677910169) (lf 15772450916) (lf 106113677910169) (lf 106113677910169)) (lf 8412670172895966150788) (lf 131407277777095)) (node (node (lf 112710479093893) (lf 85771570872336) (lf 112710479093893) (lf 112710479093893)) (lf 7315365933) (lf 6376005711) (lf 139104396091597)) (node (node (lf 117108525703317) (lf 15771877406) (lf 117108525703317) (lf 117108525703317)) (lf 1387141674337476644) (lf 1761367) (lf 16846119099)) (node (node (lf 51129505521685) (lf 109964048269376) (lf 51129505521685) (lf 51129505521685)) (lf 139100905906333) (lf 139103053717709) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275589) (lf 138554572243056) (lf 55528894275589) (lf 55528894275589)) (lf 127008023044231) (lf 62129454243913)) (node (node (lf 927837191354310790) (lf 85772107743256) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449485359) (lf 53331750412361) (lf 132507192058031)) (node (node (lf 30238247673863) (lf 16912449571) (lf 30238247673863) (lf 30238247673863)) (lf 35737953558553) (lf 14430052505) (lf 1139548160517701820)) (node (node (lf 8117414157133615890572) (lf 14362894422) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12953575583) (lf 123710025195735) (lf 3293467))) (node (node (node (lf 13355901063) (lf 3457381) (lf 13355901063) (lf 13355901063)) (lf 56628540137479) (lf 8560226109437932765320) (lf 128108608430249)) (node (node (lf 10134659219) (lf 15771828248) (lf 10134659219) (lf 10134659219)) (lf 62126769446959) (lf 132505178579145) (lf 13577312604388730732592)) (node (node (lf 31338296188949) (lf 16912810108) (lf 31338296188949) (lf 31338296188949)) (lf 12550824091) (lf 6376087579) (lf 17249018097)) (node (node (lf 122608365592731) (lf 125357748158536) (lf 122608365592731) (lf 122608365592731)) (lf 869299194305052832) (lf 1843297) (lf 3260715))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 92918464454789) (lf 92918464454789)) (lf 1044931881915957384) (lf 5436448781) (lf 1925347)) (node (node (lf 29139004497941) (lf 10469859356) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607917) (lf 14430134419) (lf 137454121795762)) (node (node (lf 50029859676187) (lf 12885426230) (lf 50029859676187) (lf 50029859676187)) (lf 95509714816837451367415836) (lf 68725987057741) (lf 3162371)) (node (node (lf 53328528793617) (lf 123159664394326) (lf 53328528793617) (lf 53328528793617)) (lf 46734143692805) (lf 1876069) (lf 3277119)))) (node (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 106113677893785) (lf 15435915366) (lf 106113677893785) (lf 106113677893785)) (lf 43435608825863) (lf 127008828350631)) (node (node (lf 918828892453707908) (lf 9664118800) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906250925) (lf 7449862223) (lf 139104127590573)) (node (node (lf 117108525670533) (lf 1376291) (lf 117108525670533) (lf 117108525670533)) (lf 11363464596172608667668) (lf 14967038151) (lf 208915598770236)) (node (node (lf 88521223397525) (lf 125357211287616) (lf 88521223397525) (lf 88521223397525)) (lf 1564735) (lf 9298167940976811344076) (lf 3326223))) (node (node (node (lf 2617319431) (lf 3211615) (lf 2617319431) (lf 2617319431)) (lf 95119098552453) (lf 44535120437257) (lf 66527500738633)) (node (node (lf 82209907429036952849072136) (lf 98966247473176) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702695) (lf 53331750395977) (lf 16040911055)) (node (node (lf 87421443301523) (lf 1376323) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023605) (lf 15101239449) (lf 17248936127)) (node (node (lf 52231030431767) (lf 15435874371) (lf 52231030431767) (lf 52231030431767)) (lf 1581121) (lf 15101321431) (lf 3359007))) (node (node (node (lf 13745036271623) (lf 3309933) (lf 13745036271623) (lf 13745036271623)) (lf 127004935774343) (lf 1695949) (lf 136904835899593)) (node (node (lf 12013723795) (lf 86871887822876) (lf 12013723795) (lf 12013723795)) (lf 11215908654132681342992) (lf 132505178579089) (lf 9445818464107210014928)) (node (node (lf 10330428900450345598996) (lf 13087703092) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35738222026805) (lf 14967070875) (lf 17248952513)) (node (node (lf 8191210140627843104918) (lf 131954818023496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1153027620231053472) (lf 1585320401457348640) (lf 3211569))) (node (node (node (lf 92919001391241) (lf 3473785) (lf 92919001391241) (lf 92919001391241)) (lf 1433773) (lf 14027432133) (lf 62129722662989)) (node (node (lf 46732801155093) (lf 11275583518) (lf 46732801155093) (lf 46732801155093)) (lf 132503030800529) (lf 51132995510293) (lf 843863)) (node (node (lf 102815008792731) (lf 14227767350) (lf 102815008792731) (lf 102815008792731)) (lf 103916399665309) (lf 68725718556701) (lf 3252619)) (node (node (lf 53328528777241) (lf 15772336214) (lf 53328528777241) (lf 53328528777241)) (lf 97926681079912863791333380) (lf 1603340847951945796) (lf 3408193))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53330676293657) (lf 126458870415456) (lf 53330676293657) (lf 53330676293657)) (lf 117111747289221) (lf 130307766132933)) (node (node (lf 9887797121271134789636) (lf 3391869) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1417261) (lf 15906480325) (lf 68726792429613)) (node (node (lf 86321931657363) (lf 109961766567966) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 1531274456545656852) (lf 17249018089)) (node (node (lf 102815008776339) (lf 876598) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472885) (lf 139103053766869) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3342667) (lf 4630814725) (lf 4630814725)) (node (lf 123708011454617) (lf 16107044971) (lf 123708011454617) (lf 123708011454617)) (lf 118211393167559) (lf 1071984270166769830)) (node (node (lf 96216999387271) (lf 117657408552976) (lf 96216999387271) (lf 96216999387271)) (lf 15906349229) (lf 14966972615) (lf 9298240007368015970476)) (node (node (lf 1237015) (lf 14227767331) (lf 1237015) (lf 1237015)) (lf 846776247694688404) (lf 14430150857) (lf 139105067180221)) (node (node (lf 121508719730843) (lf 136352327729216) (lf 121508719730843) (lf 121508719730843)) (lf 35738356146207) (lf 1826911) (lf 3408153))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (lf 99517413499013) (lf 12101532526851584983048) (lf 128108608659657)) (node (node (lf 7674638247921714299016) (lf 109961363914776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 62128917192721) (lf 1974385)) (node (node (lf 118208171532435) (lf 15033761888) (lf 118208171532435) (lf 118208171532435)) (lf 4228341787) (lf 16711950489) (lf 140754267390142)) (node (node (lf 86441664369572614550765582) (lf 16643981379) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 11806208975238511067168) (lf 122610245099679) (lf 3309861))) (node (node (node (lf 9739988966106397196292) (lf 3342703) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 128104447402149) (lf 1794255) (lf 132506789159081)) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (lf 106114751783057) (lf 8855378520966094717072) (lf 9445818463007429755056)) (node (node (lf 10805780631) (lf 125356405981236) (lf 10805780631) (lf 10805780631)) (lf 35738221977629) (lf 53332555817045) (lf 141304224686273)) (node (node (lf 18144022470681) (lf 125358553464916) (lf 18144022470681) (lf 18144022470681)) (lf 1614019) (lf 15101305041) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 106113677910173) (lf 138553498501216) (lf 106113677910173) (lf 106113677910173)) (lf 7822338331541218279556) (lf 1044961022799544484)) (node (node (lf 112710479126669) (lf 3539325) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 8707854109071898083468) (lf 139104396091621)) (node (node (lf 117110136283283) (lf 125354929586206) (lf 117110136283283) (lf 117110136283283)) (lf 33538930286629) (lf 14832803989) (lf 16980598971)) (node (node (lf 981886983952621714) (lf 16912449590) (lf 981886983952621714) (lf 981886983952621714)) (lf 103915996946589) (lf 139103322218701) (lf 3514795))) (node (node (node (lf 13221601413) (lf 3473749) (lf 13221601413) (lf 13221601413)) (node (lf 319523) (lf 16912449643) (lf 319523) (lf 319523)) (lf 127007083520135) (lf 66527500755045)) (node (node (lf 96217938911367) (lf 131951059927056) (lf 96217938911367) (lf 96217938911367)) (lf 3288719399) (lf 16040714383) (lf 13503516619794991923246)) (node (node (lf 17044108140551) (lf 15435874339) (lf 17044108140551) (lf 17044108140551)) (lf 35737953558581) (lf 16711950551) (lf 1153060609606910172)) (node (node (lf 8117414157133615939732) (lf 14227767363) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953575611) (lf 53332690001951) (lf 3522841))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (lf 1026915284316102788) (lf 13490512009) (lf 132506789404841)) (node (node (lf 1204243) (lf 125354526933016) (lf 1204243) (lf 1204243)) (lf 8781505959783715618958) (lf 132506252353743) (lf 111225344864161882050265136)) (node (node (lf 963853893275631750) (lf 1925288) (lf 963853893275631750) (lf 963853893275631750)) (lf 16845873339) (lf 1117015867118911640) (lf 17249050865)) (node (node (lf 105014166282391) (lf 116561655005256) (lf 105014166282391) (lf 105014166282391)) (lf 141300197744801) (lf 14967038111) (lf 3162411))) (node (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (lf 1044931881915957412) (lf 1679437) (lf 909419)) (node (node (lf 46731190509587) (lf 123155772080156) (lf 46731190509587) (lf 46731190509587)) (lf 97318390276241) (lf 14698586323) (lf 1859795)) (node (node (lf 10805780617) (lf 131953475846196) (lf 10805780617) (lf 10805780617)) (lf 68723839311901) (lf 53332555767885) (lf 141303956119745)) (node (node (lf 35736342749209) (lf 131955623329876) (lf 35736342749209) (lf 35736342749209)) (lf 1613893) (lf 9445746397716005126304) (lf 3522871)))) (node (node (node (node (lf 1089541) (lf 3424585) (lf 1089541) (lf 1089541)) (node (lf 106113677910161) (lf 131956697071716) (lf 106113677910161) (lf 106113677910161)) (lf 1630279) (lf 128108608413863)) (node (node (lf 112711552966797) (lf 86871082516496) (lf 112711552966797) (lf 112711552966797)) (lf 11879686309) (lf 5436465167) (lf 139104396091565)) (node (node (lf 99516071190661) (lf 131951999451166) (lf 99516071190661) (lf 99516071190661)) (lf 1387141674337476628) (lf 1540282755446259734) (lf 2072701)) (node (node (lf 51131384569877) (lf 116561118134336) (lf 51131384569877) (lf 51131384569877)) (lf 7084401006900703232156) (lf 121510330736797) (lf 3211529))) (node (node (node (lf 7231862348606289805445) (lf 3244381) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773132750418740527108) (lf 138555109113976) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 7896134315035445444742) (lf 66527500755017)) (node (node (lf 1187857) (lf 86871619387416) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 62127843434569) (lf 16175194319)) (node (node (lf 47830433718279) (lf 12080971828) (lf 47830433718279) (lf 47830433718279)) (lf 66524816023607) (lf 16711868569) (lf 1153060608667254972)) (node (node (lf 1302559) (lf 15033172035) (lf 1302559) (lf 1302559)) (lf 12819325087) (lf 15101321435) (lf 3440925))) (node (node (node (lf 13356032135) (lf 3506533) (lf 13356032135) (lf 13356032135)) (lf 10847144907794593103878) (lf 647245) (lf 136905372803301)) (node (node (lf 12013707411) (lf 131951596797976) (lf 12013707411) (lf 12013707411)) (lf 35737416605713) (lf 114912724066449) (lf 141303419363565)) (node (node (lf 31337759285257) (lf 12080037940) (lf 31337759285257) (lf 31337759285257)) (lf 16845856923) (lf 14967087323) (lf 17249018081)) (node (node (lf 105014031999119) (lf 126457259802696) (lf 105014031999119) (lf 105014031999119)) (lf 1153027620231151792) (lf 53332690051153) (lf 3309867))) (node (node (node (lf 110510650499205) (lf 3408249) (lf 110510650499205) (lf 110510650499205)) (lf 1044931881915941000) (lf 6241755205) (lf 2056427)) (node (node (lf 46731190542357) (lf 131951865233436) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833297) (lf 14698569875) (lf 991335)) (node (node (lf 10404369013426366930962) (lf 548918) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115557187765) (lf 53332555702301) (lf 3187075)) (node (node (lf 53330676293663) (lf 125358687682646) (lf 53330676293663) (lf 53330676293663)) (lf 55530236715013) (lf 59930430971973) (lf 3326271)))) (node (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 106113677893777) (lf 15772467302) (lf 106113677893777) (lf 106113677893777)) (lf 56630687899719) (lf 131407143297191)) (node (node (lf 1171471) (lf 105562780467216) (lf 1171471) (lf 1171471)) (lf 12684992677) (lf 14027448519) (lf 130307497500845)) (node (node (lf 117110136348821) (lf 12080021539) (lf 117110136348821) (lf 117110136348821)) (lf 103915996881045) (lf 14967038103) (lf 208915598639164)) (node (node (lf 86322065875085) (lf 126456722931776) (lf 86322065875085) (lf 86322065875085)) (lf 35738356244535) (lf 8265136760400524181660) (lf 3457297))) (node (node (node (lf 4764803079) (lf 3277151) (lf 4764803079) (lf 4764803079)) (lf 125905692598437) (lf 57729259970569) (lf 66528037642313)) (node (node (lf 97317584773263) (lf 10200989720) (lf 97317584773263) (lf 97317584773263)) (lf 12819243183) (lf 62128917192781) (lf 16040911023)) (node (node (lf 118207768879251) (lf 1597608) (lf 118207768879251) (lf 118207768879251)) (lf 66524279119897) (lf 16711852233) (lf 17248805055)) (node (node (lf 86440483642843358226989070) (lf 15436636262) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 35738356260913) (lf 123710025162911) (lf 3490079))) (node (node (node (lf 40133852209159) (lf 3342701) (lf 40133852209159) (lf 40133852209159)) (lf 95668787273862) (lf 1679555) (lf 136904835899561)) (node (node (lf 14161207443) (lf 11275567132) (lf 14161207443) (lf 14161207443)) (lf 11216124826914795126800) (lf 132506252353737) (lf 9445818464107210014896)) (node (node (lf 10330428896601853558792) (lf 109963242962996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 35738222026781) (lf 14698569883) (lf 17248821441)) (node (node (lf 8191210140627843104910) (lf 136352864600136) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1153027620096835744) (lf 12986944728738600452128) (lf 3391797))) (node (node (node (lf 110512261177481) (lf 3506553) (lf 110512261177481) (lf 110512261177481)) (lf 1532077) (lf 14832771277) (lf 62129722662957)) (node (node (lf 46731190509573) (lf 98966650126366) (lf 46731190509573) (lf 46731190509573)) (lf 132504104607889) (lf 186923151433796) (lf 843831)) (node (node (lf 120407194837147) (lf 14362001462) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021045) (lf 105181121531399715726917660) (lf 3260675)) (node (node (lf 53328528777233) (lf 131955757547606) (lf 53328528777233) (lf 53328528777233)) (lf 97926681115943859833552900) (lf 1603340847951945764) (lf 3440961))))) (node (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 53330676293649) (lf 15772418144) (lf 53330676293649) (lf 53330676293649)) (lf 125907840311429) (lf 130307497435301)) (node (node (lf 86321394720901) (lf 3416479) (lf 86321394720901) (lf 86321394720901)) (lf 3288703013) (lf 13758931085) (lf 110016382146554406048989228)) (node (node (lf 99516071190675) (lf 116558836432926) (lf 99516071190675) (lf 99516071190675)) (lf 12550824083) (lf 14295916741) (lf 17181909224)) (node (node (lf 981871590655615122) (lf 1925174) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557073053) (lf 121510733455517) (lf 3416479))) (node (node (node (lf 10000343173) (lf 3342673) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454609) (lf 16108052592) (lf 123708011454609) (lf 123708011454609)) (lf 127007486189767) (lf 1071983720075411622)) (node (node (lf 113809185431687) (lf 123154966773776) (lf 113809185431687) (lf 113809185431687)) (lf 15906218125) (lf 16040714439) (lf 9298226494919463764140)) (node (node (lf 17044108140563) (lf 14362001443) (lf 17044108140563) (lf 17044108140563)) (lf 103366241058964) (lf 16711868629) (lf 141304224653533)) (node (node (lf 121506840682645) (lf 138551351017536) (lf 121506840682645) (lf 121506840682645)) (lf 34638307647519) (lf 53332690034775) (lf 3424537))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (lf 125906229502117) (lf 12101532530700077023240) (lf 128108608659625)) (node (node (lf 7674638256168252850316) (lf 116558433779736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226767) (lf 101553901283135817486237712) (lf 62129722695761)) (node (node (lf 118208171532423) (lf 15302197348) (lf 118208171532423) (lf 118208171532423)) (lf 12819341499) (lf 16711753881) (lf 140753462083774)) (node (node (lf 88521357615255) (lf 16644595832) (lf 88521357615255) (lf 88521357615255)) (lf 11806208974138999439392) (lf 14967070879) (lf 3326245))) (node (node (node (lf 9740205138888510980100) (lf 3408241) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 97318121808009) (lf 1925327) (lf 136904835670185)) (node (node (lf 15944596496403) (lf 109961632350236) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607919) (lf 8855446076609906933904) (lf 2056419)) (node (node (lf 10268893321) (lf 126455917625396) (lf 10268893321) (lf 10268893321)) (lf 68723839311925) (lf 68725987057755) (lf 141304224555201)) (node (node (lf 35736342749213) (lf 126458065109076) (lf 35736342749213) (lf 35736342749213)) (lf 1630403) (lf 17248821469) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 123705863954589) (lf 126459138850916) (lf 123705863954589) (lf 123705863954589)) (lf 8412634141899923931268) (lf 1062977070777794724)) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (lf 4094009381) (lf 1695823) (lf 132507057823949)) (node (node (lf 86321931657349) (lf 126454441230366) (lf 86321931657349) (lf 86321931657349)) (lf 33538930286613) (lf 14295802005) (lf 2056411)) (node (node (lf 1286173) (lf 12885450816) (lf 1286173) (lf 1286173)) (lf 139100905971885) (lf 123709890863261) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 16913358972) (lf 1351717) (lf 1351717)) (lf 127008023109831) (lf 57731273498697)) (node (node (lf 113810124955783) (lf 136349106503696) (lf 113810124955783) (lf 113810124955783)) (lf 4228259887) (lf 8781650092566125265038) (lf 16175194343)) (node (node (lf 30238650343447) (lf 16107044899) (lf 30238650343447) (lf 30238650343447)) (lf 31339772813337) (lf 15101255833) (lf 1153060609606910140)) (node (node (lf 8117414157133615939724) (lf 14228676692) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115691307167) (lf 53332689936415) (lf 3244315))) (node (node (node (lf 13355835527) (lf 3391845) (lf 13355835527) (lf 13355835527)) (lf 1368103) (lf 13490495625) (lf 136904835915977)) (node (node (lf 1812111379) (lf 126454038577176) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 123709085573265) (lf 13577312605488510795824)) (node (node (lf 963857191877664902) (lf 16107503728) (lf 963857191877664902) (lf 963857191877664902)) (lf 12819325107) (lf 1794139) (lf 17249050849)) (node (node (lf 87421577519247) (lf 117661166649416) (lf 87421577519247) (lf 87421577519247)) (lf 141300197728433) (lf 14966972575) (lf 3195179))) (node (node (node (lf 110512261111943) (lf 3506545) (lf 110512261111943) (lf 110512261111943)) (lf 8560081976655523119240) (lf 6241787981) (lf 1941739)) (node (node (lf 46732801122323) (lf 125354795368476) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833321) (lf 14295916691) (lf 1859763)) (node (node (lf 720660063086346376) (lf 136351522422836) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570810925) (lf 68725987057749) (lf 141303419248833)) (node (node (lf 53328528793625) (lf 136353669906516) (lf 53328528793625) (lf 53328528793625)) (lf 46734412161093) (lf 15504023779) (lf 3277117)))) (node (node (node (node (lf 872488965) (lf 3457353) (lf 872488965) (lf 872488965)) (node (lf 123708011454623) (lf 136354743648356) (lf 123708011454623) (lf 123708011454623)) (lf 47834058006599) (lf 131407143526599)) (node (node (lf 774704907479523460) (lf 11275468816) (lf 774704907479523460) (lf 774704907479523460)) (lf 12685025453) (lf 6375989319) (lf 132507057627309)) (node (node (lf 117110136316053) (lf 136350046027806) (lf 117110136316053) (lf 117110136316053)) (lf 1387139475112755220) (lf 14967038163) (lf 68726792364093)) (node (node (lf 85837127663781805736280084) (lf 117660629778496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298023808194401697964) (lf 139103053717661) (lf 3244301))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (lf 10773348923200854310916) (lf 8486430125394151096454) (lf 66528037642341)) (node (node (lf 26939175837705) (lf 10200834072) (lf 26939175837705) (lf 26939175837705)) (lf 3154436111) (lf 62128917192783) (lf 16175194287)) (node (node (lf 47832447000599) (lf 1376310) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136281) (lf 15101239497) (lf 17249034479)) (node (node (lf 52231030448159) (lf 15033983072) (lf 52231030448159) (lf 52231030448159)) (lf 12819226783) (lf 123710025195679) (lf 3490077))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218610196615) (lf 745551) (lf 132506789388489)) (node (node (lf 14161191059) (lf 136349643374616) (lf 14161191059) (lf 14161191059)) (lf 62126769446957) (lf 132506252353741) (lf 132507192107185)) (node (node (lf 31338296188937) (lf 105565196386356) (lf 31338296188937) (lf 31338296188937)) (lf 9224227824150620029082) (lf 14832853147) (lf 17249018049)) (node (node (lf 7010483411371519295630) (lf 13422649416) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1153027620231151776) (lf 1585320401457348688) (lf 3326251))) (node (node (node (lf 92919001325701) (lf 3424633) (lf 92919001325701) (lf 92919001325701)) (lf 483373) (lf 7315497029) (lf 1941613)) (node (node (lf 29138736029701) (lf 136349911810076) (lf 29138736029701) (lf 29138736029701)) (lf 106114751733905) (lf 8043744303020015894674) (lf 991319)) (node (node (lf 10404369013426501148690) (lf 1597494) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557187741) (lf 68725987057693) (lf 3195139)) (node (node (lf 18143888220177) (lf 126458199326806) (lf 18143888220177) (lf 18143888220177)) (lf 55531042086981) (lf 59930430971941) (lf 3350935)))) (node (node (node (node (lf 2483134469) (lf 3244363) (lf 2483134469) (lf 2483134469)) (node (lf 123705863938193) (lf 131956831289446) (lf 123705863938193) (lf 123705863938193)) (lf 47833655336967) (lf 1071984270166999238)) (node (node (lf 17043571204103) (lf 13087408144) (lf 17043571204103) (lf 17043571204103)) (lf 11611185293) (lf 14966989007) (lf 139104127393965)) (node (node (lf 117110136283269) (lf 442403) (lf 117110136283269) (lf 117110136283269)) (lf 103366241173668) (lf 14430036119) (lf 1711436585126035516)) (node (node (lf 103914386186389) (lf 12885778496) (lf 103914386186389) (lf 103914386186389)) (lf 35738356244511) (lf 9298167940976811344028) (lf 3277077))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (lf 99517145063557) (lf 57729796874249) (lf 13282196226605860044900)) (node (node (lf 97316510998665) (lf 105563317338136) (lf 97316510998665) (lf 97316510998665)) (lf 16040468655) (lf 62128917192777) (lf 131407143362735)) (node (node (lf 87421443301511) (lf 13423149128) (lf 87421443301511) (lf 87421443301511)) (lf 66524816023577) (lf 16711852185) (lf 16040845503)) (node (node (lf 86441664234464075638292494) (lf 1597547) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 96716463925156082222497824) (lf 15101321423) (lf 3522847))) (node (node (node (lf 13745036271621) (lf 3260783) (lf 13745036271621) (lf 13745036271621)) (lf 126455515504774) (lf 1794253) (lf 128108474212521)) (node (node (lf 12013756563) (lf 98966515908636) (lf 12013756563) (lf 12013756563)) (lf 106114751783081) (lf 132505178546321) (lf 8892402629997261095088)) (node (node (lf 10330428900450345598984) (lf 116560312827956) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68723839311931) (lf 16846119067) (lf 141304224751857)) (node (node (lf 8191210140627843072142) (lf 138551887888456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1597507) (lf 1585320401457250336) (lf 3424565))) (node (node (node (lf 7379454317793297612932) (lf 3539321) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1925293) (lf 15906513101) (lf 68727060930637)) (node (node (lf 46732801187861) (lf 10603642910) (lf 46732801187861) (lf 46732801187861)) (lf 8855234388183685070992) (lf 186923151433748) (lf 712759)) (node (node (lf 102814874558611) (lf 15033172022) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021021) (lf 105181121517887267174711324) (lf 3293443)) (node (node (lf 53330676293661) (lf 136353804124246) (lf 53330676293661) (lf 53330676293661)) (lf 125907840344261) (lf 1603338648727093284) (lf 3473729))))) (node (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 88521357631641) (lf 131956428636256) (lf 88521357631641) (lf 88521357631641)) (lf 125908377182341) (lf 1062977070778040516)) (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (lf 4094042157) (lf 15906611405) (lf 110016824881924623630434348)) (node (node (lf 99516339626131) (lf 117658348077086) (lf 99516339626131) (lf 99516339626131)) (lf 102266662445202) (lf 14295916693) (lf 2072827)) (node (node (lf 981886983952629915) (lf 16107044918) (lf 981886983952629915) (lf 981886983952629915)) (lf 139101174472877) (lf 139103053766813) (lf 3449251))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 8264866511433774596240) (lf 16643981419) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 127008023060679) (lf 1908841)) (node (node (lf 96217938927759) (lf 125353990062096) (lf 96217938927759) (lf 96217938927759)) (lf 8707709976289488437388) (lf 13893165199) (lf 1957999)) (node (node (lf 30238247673875) (lf 15033172003) (lf 30238247673875) (lf 30238247673875)) (lf 4228309015) (lf 14430150809) (lf 141304224653501)) (node (node (lf 6936696433977169445004) (lf 13422362691) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11732412989545260630046) (lf 53332690034719) (lf 3473689))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (lf 125906229436549) (lf 12101532530700077006856) (lf 136905372803303)) (node (node (lf 7674638256168252850312) (lf 117657945423896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040583343) (lf 132505178595529) (lf 13577312605488510992464)) (node (node (lf 711652314142883974) (lf 15436415078) (lf 711652314142883974) (lf 711652314142883974)) (lf 12685107379) (lf 1008923978503880856) (lf 137454927200446)) (node (node (lf 88521357615247) (lf 16912449603) (lf 88521357615247) (lf 88521357615247)) (lf 141300197744829) (lf 14967038159) (lf 3211559))) (node (node (node (lf 84122371432583) (lf 3441009) (lf 84122371432583) (lf 84122371432583)) (lf 128104984289445) (lf 1794243) (lf 9150666052579048063176)) (node (node (lf 29138736029715) (lf 116558702215196) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849681) (lf 8855446076609772716176) (lf 2056403)) (node (node (lf 10805780629) (lf 12080472116) (lf 10805780629) (lf 10805780629)) (lf 35738221912093) (lf 53332555816989) (lf 141303956250849)) (node (node (lf 53328528793629) (lf 14227955796) (lf 53328528793629) (lf 53328528793629)) (lf 1728707) (lf 15101304993) (lf 3408183)))) (node (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 88521357598865) (lf 15301697636) (lf 88521357598865) (lf 88521357598865)) (lf 8412670170696942895236) (lf 1892455)) (node (node (lf 95118293049477) (lf 83572547584016) (lf 95118293049477) (lf 95118293049477)) (lf 7315234853) (lf 5436465223) (lf 132507057823917)) (node (node (lf 99516339658901) (lf 10604077086) (lf 99516339658901) (lf 99516339658901)) (lf 33538661720085) (lf 990909030104334484) (lf 2056379)) (node (node (lf 51131384569883) (lf 13087801408) (lf 51131384569883) (lf 51131384569883)) (lf 139100905971869) (lf 139103322218653) (lf 3383707))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 136355548954736) (lf 55528894341157) (lf 55528894341157)) (lf 118211393151111) (lf 66528037642343)) (node (node (lf 927837190414786694) (lf 138548129792016) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719375) (lf 1712209) (lf 132507192058063)) (node (node (lf 47830836387863) (lf 16643981347) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136309) (lf 16711868617) (lf 1153060609606779068)) (node (node (lf 8117414155484147122316) (lf 14362001475) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12953575599) (lf 12913148743045081579550) (lf 3277083))) (node (node (node (lf 11208417415) (lf 3424613) (lf 11208417415) (lf 11208417415)) (lf 56628540203047) (lf 15638077641) (lf 136904835915945)) (node (node (lf 1812127763) (lf 10201423896) (lf 1812127763) (lf 1812127763)) (lf 35737416622097) (lf 132505178595473) (lf 13577312605488242360368)) (node (node (lf 1253401) (lf 16644374648) (lf 1253401) (lf 1253401)) (lf 12819325083) (lf 6376104027) (lf 17249050817)) (node (node (lf 105014032031887) (lf 123158724870216) (lf 105014032031887) (lf 105014032031887)) (lf 141300197728417) (lf 8265145767599913156766) (lf 3244331))) (node (node (node (lf 84122371432581) (lf 3539313) (lf 84122371432581) (lf 84122371432581)) (lf 1044928033423917192) (lf 7315529805) (lf 1958123)) (node (node (lf 15944596496389) (lf 126454307012636) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766673) (lf 14698602707) (lf 1728691)) (node (node (lf 1269787) (lf 138550545711156) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 53332555767837) (lf 9482761497348356702400)) (node (node (lf 35736342749201) (lf 138552693194836) (lf 35736342749201) (lf 35736342749201)) (lf 55531042054213) (lf 1053968771944571074) (lf 3211583)))) (node (node (node (node (lf 1409359877) (lf 3490121) (lf 1409359877) (lf 1409359877)) (node (lf 88521223381137) (lf 138553766936676) (lf 88521223381137) (lf 88521223381137)) (lf 56630151028807) (lf 131407143526567)) (node (node (lf 918828891648401540) (lf 98965710602256) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686285) (lf 7449731143) (lf 139104127590605)) (node (node (lf 99516339626117) (lf 138549069316126) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674136010772) (lf 14430134471) (lf 208915598770268)) (node (node (lf 85837127663781805736230924) (lf 123158187999296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9298023808194401632412) (lf 139103053652125) (lf 3326221))) (node (node (node (lf 1543577607) (lf 3293533) (lf 1543577607) (lf 1543577607)) (lf 99517413531813) (lf 1646665) (lf 62129454227529)) (node (node (lf 82209907356971112272592904) (lf 11275534360) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7449468967) (lf 53331750412305) (lf 132507191861423)) (node (node (lf 84023517546408279781031942) (lf 12886278208) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737953542169) (lf 16711950549) (lf 17248936159)) (node (node (lf 34636696870935) (lf 15302418532) (lf 34636696870935) (lf 34636696870935)) (lf 864796144299262110) (lf 123710025162959) (lf 3522845))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (lf 127005338443943) (lf 12175328519692063703106) (lf 132506789388457)) (node (node (lf 10403111059) (lf 138548666662936) (lf 10403111059) (lf 10403111059)) (lf 62126769446929) (lf 123709085556881) (lf 141303419347121)) (node (node (lf 10330320810210796666888) (lf 12080144436) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1548349) (lf 14967070931) (lf 17248952545)) (node (node (lf 8191075032088930599054) (lf 15772221512) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9445602264933595480224) (lf 12986944728738600452128) (lf 3178801))) (node (node (node (lf 110512261111941) (lf 3449251) (lf 110512261111941) (lf 110512261111941)) (lf 10994736881380318609442) (lf 7315628109) (lf 68727060930661)) (node (node (lf 46730922074117) (lf 138548935098396) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607913) (lf 1744981) (lf 991287)) (node (node (lf 87421711769747) (lf 13422362678) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472891) (lf 68725718556749) (lf 3227907)) (node (node (lf 35736342732825) (lf 14362173526) (lf 35736342732825) (lf 35736342732825)) (lf 55531042021381) (lf 59930162274341) (lf 3375425)))) (node (node (node (node (lf 2483200005) (lf 3260747) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454621) (lf 136354877866086) (lf 123708011454621) (lf 123708011454621)) (lf 56629748359175) (lf 1071984270166999206)) (node (node (lf 9961593105863934074886) (lf 109960827043856) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906218149) (lf 16040730831) (lf 9298240007368016167084)) (node (node (lf 7822122132367603810436) (lf 12885426211) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103366241173652) (lf 999917328870719638) (lf 1711436585126035516)) (node (node (lf 121506572230805) (lf 15772155968) (lf 121506572230805) (lf 121506572230805)) (lf 35738356211759) (lf 9298167940976811278492) (lf 3277079))) (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (lf 125906229469349) (lf 12101532530700077023300) (lf 132506789404901)) (node (node (lf 6493974569610265067656) (lf 10201096216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226791) (lf 53331750363153) (lf 16040714415)) (node (node (lf 118208171548823) (lf 14228455508) (lf 118208171548823) (lf 118208171548823)) (lf 1531963) (lf 16711950537) (lf 140754267521246)) (node (node (lf 86441664369572614550798358) (lf 16107044931) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11806208975238779568176) (lf 15101321375) (lf 3178789))) (node (node (node (lf 40133852209157) (lf 3285391) (lf 40133852209157) (lf 40133852209157)) (lf 97318121824421) (lf 1925325) (lf 136905372803273)) (node (node (lf 14161240211) (lf 10469425180) (lf 14161240211) (lf 14161240211)) (lf 97318524493969) (lf 132506252353681) (lf 9445818464107209818288)) (node (node (lf 10330428900450345582600) (lf 117659824472116) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 68723570860085) (lf 9224371956933029675162) (lf 141304224751809)) (node (node (lf 8191210140077751713934) (lf 117661971955796) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 565315) (lf 1585320401323032608) (lf 3473717))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (lf 1532079) (lf 14027432077) (lf 68727060930605)) (node (node (lf 46732801122309) (lf 105563719991326) (lf 46732801122309) (lf 46732801122309)) (lf 8855301943827497320592) (lf 186922681532436) (lf 2039929)) (node (node (lf 120407060603027) (lf 15301640246) (lf 120407060603027) (lf 120407060603027)) (lf 106115557138605) (lf 139103322218715) (lf 3318163)) (node (node (lf 35736342700049) (lf 138552827412566) (lf 35736342700049) (lf 35736342700049)) (lf 125907571875973) (lf 13134568226422339960868) (lf 3506497))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf02227c44f09c1 0x261a51ac1e50742 0x23d251bc9810c5e 0xd5c1b187310b2a) (w 0x1e9443b88429473 0x15b40ac85d91477 0x8f41924a3d81f2 0x221c38b4a3f822e)) (q (w 0x17fc4278a418f0e 0x290e33b83ef0c6e 0x29161d583af0501 0x2194523c8851099) (w 0x1e3c41885129493 0x25a525c15d0f42 0x16ac2894097890a 0x293e07c8312949b))) (q (q (w 0x1f92528c88d1061 0x294e3d087e5911a 0x210452ac8851105 0x176452cc71714af) (w 0x1dcc3df823494b7 0x62a52ec0030ee2 0x297e0d481b10692 0x42530c7070e55)) (q (w 0x42531c1050226 0x2192532c139027a 0x299e363871714aa 0x2982526c12f1499) (w 0xeb41404a698e92 0x150c4e743a98752 0x15044ed4a6b8a8a 0x1cba2a0ca6b1412)))) (q (q (q (w 0x268a535c7070e9e 0x29b65048915042a 0x29be3ee88770f65 0x2692538c8850ff1) (w 0x206a539c7550e92 0x1c1c397481b9102 0x29de1c18a6a94eb 0x1f7253cc88d107d)) (q (w 0x22043e64a7b90ee 0x1e1442085da94fb 0x1e2c42385dc8bb7 0x1d0a540c7ff14ff) (w 0x268a541c5cb0762 0x2a165398a330e9e 0x2104543c885104d 0x29e653c88309513))) (q (q (w 0x1e14545c8410bbd 0x2a3e1978314951b 0xc5a546ca8d104d 0x1882548c19714de) (w 0x21244234a93884e 0x1f6a54bc7ff152b 0xef61de8a9994e2 0xc522edc5db104d)) (q (w 0x20a254dc7850fb6 0x14043d98a9d90ee 0x22144204a9f832e 0x2a8e383872c9543) (w 0x29d2552c25900a9 0x1f943fb4aa78e9a 0x2aae11b82809553 0x2912556c2e90501))))) (q (q (q (q (w 0xbdc1ed4aaf93d2 0x2ace10381d69563 0x277255ac3990785 0x1a2c3994ab78e92) (w 0x1ed63c587b49573 0x115c3e9883d1041 0xc0c18f4abb84ee 0x4255fc10b157b)) (q (w 0xbdc1e94ac18216 0x2b1621480109587 0x1f52563c3830e5d 0xf4a3eac2770f06) (w 0x2b261c18237148a 0xa02565c38f0e5d 0xa4c1404acd8e16 0x2b4644287da959f))) (q (q (w 0x1cca4e2c9c50021 0x1f82569c5970d22 0x2b5e4168ad59092 0xcac56cc4ff062a) (w 0x14c42a289fc95b7 0x276c29989cc95bb 0x21ac4154adf95ba 0x209c27f4ae190a2)) (q (w 0x2a641e24ae38f0a 0x2b9e546850295cb 0x1c12574c8491059 0x15b446b4aeb8e92) (w 0x2b161f28ac495db 0x21d2577c2f704e5 0x2bc63fd887590ee 0x9da579c7090abd)))) (q (q (q (w 0xa0c3bf87d38fa6 0x2bd62c48aa68eff 0x194457bc25904e1 0x2bee3b686e095f3) (w 0x5fe279817f0abd 0x2bf6174823704e5 0x4ec480c9010021 0x241a57fc13f0282)) (q (w 0x2bfe57f89b114ca 0x2c0610c838907b5 0x2c0e21684251399 0xc4c582ca7b110d) (w 0x15d41b78b078e36 0x21dc4434b0981e2 0x2c36582871a9617 0x4745604b0f8632))) (q (q (w 0x2c4633b871e9583 0x27ca589ca990625 0x2aa41944b158c12 0x43408180109553) (w 0x2c663aa8992962f 0xf04538ca711105 0x1a8a58ec71f1637 0x1c443784b1f8906)) (q (w 0x2c8637e88ba8e23 0x231a591c1f31165 0x21dc4094b259642 0x1114594c843164f) (w 0x1cfa596c5dd1657 0xa7c3514b2f8e0e 0x9ca598c6070c16 0x2cce3518299053e)))))) (q (q (q (q (q (w 0xa0259ac17d035d 0x1d1a59bc37b071a 0x220c38d4b398dd2 0x1c6a59ec7851677) (w 0x2d062ef8b3f94ae 0x2cc2555caab0641 0x220c38c4b43880e 0x21c440e4b458f0a)) (q (w 0x1e1442685f8968f 0x2d2e21f88111693 0x14945924b4d8cee 0x209c4428810969f) (w 0x2d4e27d843f16a3 0x2d3c2e885110a8d 0x1c41394b55886e 0x5ec2c3855e96af))) (q (q (w 0x2d6e180828096b3 0x18225aec6970c0d 0x1c2c3784b5f8d2e 0xe441404b61860a) (w 0x1e0c3c0439186fa 0xa6436b8b1e8f03 0x8fc30482730c16 0xc1438786f08f07)) (q (w 0x2d8e0088517163f 0x120c140860b0482 0x14c1f28b330d36 0x9045b1828096cb) (w 0x2d943048b638476 0x234402983e50ea2 0x2da63a888d296cf 0x2d9e5b388cb0c6e)))) (q (q (q (w 0x2dae3c2882709f5 0x2d9c02b84411022 0x231446b856d0826 0x232c5b1860a96cf) (w 0x2d9c5b1c3eb07de 0x2314468805307ca 0x14c1f28b6296cf 0x15b42098b5311a2)) (q (w 0x2d4e5b388c511ae 0x95c5a984bd16d1 0x2d3c46386190c26 0x2d3e5aa8749116e) (w 0x2d3c46184271649 0x2af60838abc964b 0x1bc25a7ca3f0022 0x3f427e4b538e12))) (q (q (w 0x2a843ed4b558ade 0x177a550c3130bbe 0x20a427d4a5794ae 0x2d9e4438b638f0e) (w 0x1bf44634b698e36 0x2dbe309870496db 0x2a5c1e04b25964a 0x257a5b9c5d916e3)) (q (w 0x26425bac9530dfa 0x25c25bbc99907de 0x19dc4c34b798dfa 0x2c6c38d4b7b92fe) (w 0x2a6654c83c09637 0x3e427e4b7d8626 0x221c3c3882916ff 0x2e0e25e85de9703))))) (q (q (q (q (w 0x1b6c24d869508d1 0x254a5c2c3e50dc2 0x2cfc2ec4b878dfa 0x1b8414c86d89713) (w 0x2e2e53c85d88db3 0x2c5633a86771629 0xa025c6c6fd12f1 0x29c438c4b8f8e1e)) (q (w 0x2e4e1b283c51723 0x205a5cac2571281 0x1e343d548179092 0xf641c283a88f57) (w 0x13ea5cbc20b07b6 0x3cc46e4b9987de 0x2e7625785de9737 0x2a744434b9f9082))) (q (q (w 0x2e8e38b85031743 0x1824305867507d6 0xd945868a4e974b 0x222457484fc974f) (w 0xd945d5c71b1753 0xa5d6c0f90ada 0x1c5a5d7c7790eee 0x2d442204b819702)) (q (w 0x181c4f94bb18a06 0x177a5d9c6750cee 0x11f43524bb58402 0x1c5a5dbc6db0dc2) (w 0x2eee3048bb98cea 0x27ea5dec17903b1 0x19dc4ec4bb39766 0x13bc3884bbf93a2)))) (q (q (q (w 0x256c1f789629783 0x2f161b28b069787 0x2f1e4bf83ef12ed 0x24d25e4c2cd0785) (w 0x38c2814bcb847e 0x2f3e19b8bc4979b 0x1e343f54bd181f2 0x2f4e5e889328fd7)) (q (w 0x11025eac33112a5 0x425ebc5df1652 0xc7c51f8bd98606 0x2f7612b828097b7) (w 0x24da5efc38b06f2 0x5e40d64be18ed2 0x3e4196831497c7 0x1e363c687e297cb))) (q (q (w 0x182c01484830815 0x2f9e11f87830c12 0x2f5a5f4cb290bbd 0x253444a84bd00c2) (w 0x30c49b8203127a 0x1d4414082c10572 0x1214378870f0eaa 0x13c4181845f08f2)) (q (w 0x914008840b00fa 0x18241f58031047e 0x14c20983e50c0e 0x24f425e894c88bf) (w 0x2fae1018bd78bbe 0x268444d84bd1769 0xae40618beb1322 0xa04244847d0582))))))) (q (q (q (q (q (q (w 0x1d543a8870f0d46 0x220c3c288410cda 0x13c418186f10e2e 0x914123801100fa) (w 0x19d4389805307ca 0x9e43a886a280fb 0x1f4305848304b6 0xf9422f866d17ce)) (q (w 0x182a03ec71300a6 0x2f4c49b445f87d6 0x26425dac56d0eaa 0x2d925e7c0f9179e) (w 0x182c1f58bb100ae 0x2c7a5b2c4130c12 0x8ec008828109e2 0x12f45b28bb18482))) (q (q (w 0x267c02983e51342 0x3e45e78bd10ea2 0x13f25b2c56d0e26 0x21045e7c785104e) (w 0x2fae2b68bd38bbe 0xa0400883571669 0x90424384890e3e 0x182c5988675053e)) (q (w 0x13ea59ac7130c0e 0x3cc46e8b3507d6 0x209c4418beb01c6 0x12f42ef88410f0a) (w 0x2554101875112d6 0xf945b2895b12d2 0x1d545da856d00a6 0x184c03e8bb504ae)))) (q (q (q (w 0x109c27b8b250c32 0x10fa03ecb6f0ada 0x264431b8969897a 0x140c4158789102a) (w 0x1d544cc8b771342 0x3e45e88b358ea2 0x15b42138b250826 0x9da5b2c07d16de)) (q (w 0x12f45e947cf8f9e 0x2f4e101856d176b 0x17f25f5c331130d 0x1c5c38d82910466) (w 0xc3b887730f7e 0x16c21e8987024e 0x2fac0af815900be 0x1e243d1888710a2))) (q (q (w 0x20a441587850f0e 0xfbc2818ae7104e 0x2f4c50989bf125a 0x20a2148c2030ada) (w 0x2ea438b443d9482 0x19dc5d4c56d1483 0x109c14889d913a2 0x109c2098b350ea2)) (q (w 0x207422b42918ada 0x2f4e1b98280966b 0x1f45b782911649 0x2954408429196ca) (w 0x19dc1f7843f0e2e 0x23cc4728637097a 0xa025f5c56d11da 0x2f6c5f6c38b06f2))))) (q (q (q (q (w 0x2f625f7c25717b7 0x2f66192831f047a 0x2fc64cf8bed11c1 0x2c72538ca710e3d) (w 0x1d1c51283990cee 0x261450883310ea2 0x2fb43a88bea963b 0x80c1ab856d163a)) (q (w 0x1ba41a58aaa963b 0x1d545f84aab8ce6 0x14645ec8aab163a 0x14c20983e504ae) (w 0x24da58ec4270c36 0x104c5f08beb0702 0x21045eb4be181e6 0x2f8444182030f0a))) (q (q (w 0x15b41ab87510e36 0x21a6435886897af 0x177c3688be1908a 0x1ba415f874697d7) (w 0x172c116832304b6 0x26644d088ff1486 0x2fc62b6820303da 0x18dc2ef8b29087d)) (q (w 0x2fd625e83ef17e7 0x24f45f8894d128a 0x2f5c2b687550ea2 0x186c0298413163a) (w 0x2c7607980e3084e 0x25ac10184bd17e5 0x2f0c3aa875112aa 0xa4458e895b12c6)))) (q (q (q (w 0x2dbc2b6807d16ca 0x1f62138b250826 0xa461f78637087d 0x28c258ec749142d) (w 0x2ada5b2c7490ea2 0x80c58e8b6517ea 0x2f5e209870514e6 0x1c342e2817b0abd)) (q (w 0x2fce02b815e97e3 0x6c40e780e3017e 0x22bc1048089035a 0xa0416682d706ae) (w 0xafc1d983c30782 0x204c3c387fb0732 0x28b440a87890f4e 0x2fde1f784fe839f))) (q (q (w 0x25bc18f8bdf12a1 0x1ba45fb80e301f2 0x4b448b81cf0e8e 0x20443c288270662) (w 0x1e1c42185dd0b46 0x12f410182911026 0x2f6c4b741cf945a 0x73c0ac80e301f2)) (q (w 0x254412b898b0662 0x14c1f28a2d11ee 0x20543c487a70c36 0x2d9425e82030522) (w 0x2adc3a4841314e6 0x15842b78b6f163a 0x73e213861317ae 0x2cca3c4c69b0c11)))))) (q (q (q (q (q (w 0x182c241840b0052 0x2c7c1404ab78c12 0x2adc120823b0022 0x254412b8b1d8a2e) (w 0xf9451687050ea2 0x109c30c861300a6 0x2c7e2b78ae6945b 0x13dc0e787491459)) (q (w 0x28b625e8ae6839f 0x2f5e3ed88850f45 0x73e30981cf0e09 0x23925efca471021) (w 0xa6c18f4bf981e6 0x1e1442685fc97f7 0x2f52426c2911022 0xcb44aa4bfd866e))) (q (q (w 0x73a5ffcbfd12e2 0xc5203ecb2500fa 0x1d7438241cf81f2 0x300e3af87049803) (w 0x1e9c40ac86b1029 0x77c05d81d8980b 0x2e6e07c8b9a8177 0x227a06ec0dd060d)) (q (w 0x6c2603c4bd0986 0x1fec1e14c09810a 0x303603088949817 0x57c607ca3b0bbd) (w 0x304e34c86089823 0x238260ac3eb09fd 0x1e8a60bc20303f2 0x306e27f8c19950e)))) (q (q (q (w 0xa60ec56b09f5 0x7623b8c7730ee2 0x1bf44c5477382ee 0x308606d86f0983f) (w 0x1f4611cc1f13fd 0x309e0fc85d8984b 0x1bf4614c75512e1 0x30b62b68bd11857)) (q (w 0x19d45bd8bcb0c11 0x237c5f789349797 0x20a427e80e301e6 0x1c5c4c288870f0e) (w 0x14c1f289531796 0x1bf42b686190c26 0x19cc5c74bcb8ea2 0x2e3e59e87f88ce7))) (q (q (w 0x2fbe27e8c1902b1 0x306427e4c2f8246 0x30ce11481ce9863 0x30d638685c50e8d) (w 0x2e025e5cc2d1795 0x1da42a384491766 0x184c2e88bd1132a 0x2f2c2b684f70c32)) (q (w 0x2e06592807d16de 0x15b43a88bb31481 0x184c2e885470892 0x2dbc5e584f70c32) (w 0x2ece592807d184a 0x2e545edcbdb04b5 0x2ecc07180f311d2 0x2f2c4fc8b8112be))))) (q (q (q (q (w 0x1f4592805307ca 0x24da03ecc2516de 0x1e925c0c9350662 0x2ece3fd8b9590ee) (w 0x30961e18bcb82b2 0x1f2616c6fd1269 0x1c1c3a0407d8e92 0x293c1cc8a98986f)) (q (w 0x184c03e87049873 0x30ee2b788de80fb 0x10ca61ec12f11f9 0xf944ef8c3f8a76) (w 0x310e02f815e9883 0x14ec4ef4c4581ea 0x1d245b74c47884e 0x312e25e89fa9893))) (q (q (w 0x31363c287db0625 0xc0c28780290021 0xa5419082730dde 0x313e5608bd9046e) (w 0x1bc411e84ed0021 0x313c5ad8ac10642 0x118c2328bdb0b3e 0x149429d843308b2)) (q (w 0x184c12b8bd91556 0xf940298ac10c32 0x2b0661689408b3f 0x17442cf8b5b8a4a) (w 0x1bf44a04bdb9892 0x3146203860a989f 0x572629cb39063d 0x2d0262ac3c51766)))) (q (q (q (w 0x311c4e58c57897a 0x25e43a889eb0dfa 0x27bc5b7857506d6 0x80c624807d17b6) (w 0x2fb45a74c47964a 0x239c49f8b4f84ae 0x27a402983e5188e 0x24fa623c07d17b6)) (q (w 0x311c58c4c5984ae 0x2f6e03e8bdb16de 0x2e32623c0f502bd 0xf9458e4b8d80fa) (w 0x2c763a889e900a6 0x20e262dc3650e31 0x12642d7827714fa 0x1b1c1d0839b0a9e))) (q (q (w 0x21941e085dd0bbe 0x220c3c287f91082 0x2e4c38c82d505a2 0x248c58c820306ca) (w 0x1d444f5832d13ce 0x2c744f186770c6e 0x25e43a889eb097a 0x109c4e5893f04ae)) (q (w 0x25745b78b8d13be 0x2c9430c861313de 0x29f65ed8c4900fa 0x2c5258ec0531881) (w 0x2c561888719045a 0x30fa5c6c1770355 0x226261fc05307ca 0xe6416b81dd0412)))))))) (q (q (q (q (q (q (q (w 0x1e2c3ff83c1078a 0x177428988470246 0xb5c5bd8b929883 0x82400888991686) (w 0x262c0ef81dd02ee 0xa5a1c987130a 0x20743bc8777188a 0x211c2ef857108ae)) (q (w 0x1ffc3c3878b0f4a 0x2d0c1cc83c10ff6 0x25cc09181290266 0xd941018983123a) (w 0x1dde4c384bd1316 0x82404482eb0191 0x57402b80611132 0xa043fd87870f4a))) (q (q (w 0x26141cc83b30782 0x18416b8c548ef3 0x35c0ed82091132 0x1ddc3bc8b430296) (w 0x293447e8c410b4a 0xd94101841307ca 0x261c25e897b1316 0x1de604480c48eef)) (q (w 0x226447e86730412 0xb3416b85ab0e8e 0xf041e285dd0732 0x20c43c787f7107e) (w 0x262c1b282030eee 0x1dde4c384bd12f6 0x237c07885751541 0x12f449a82570eee)))) (q (q (q (w 0x10b421284a312ee 0x116424684a70936 0x186430d861300a6 0x25c41b28203130e) (w 0x149461f47779316 0x1d543a887770f0f 0x1dde53e8c49164a 0x1e2e1f285250865)) (q (w 0x1bf458e478f80a6 0x27ea3c7c78f084e 0x1f6c44186fd162a 0xd941e087f90f0a) (w 0x10b46258b028f4b 0x1e1442085df0dfa 0x19ca3c2c71b1106 0x115c12b88210efe))) (q (q (w 0x26bc49289f71282 0x1e142b885650dfa 0xe641cf839b0e8e 0x186c30987510f4a) (w 0xd9459282030c32 0x1e3c251842d091a 0x1f63bb8a7d00fa 0x1dfe3d48ad50625)) (q (w 0x149453e478582b2 0x1e3c37e89fe8f1f 0x1f63bb8c4900fa 0x1f437e85251329) (w 0x1f63aa877714fa 0x1dde2898a790bb9 0x1d1a3c7cc0502b9 0x19cc14087a58766))))) (q (q (q (q (w 0x2f6c03e8b748fb7 0x1d544aa407d885a 0x1f45ed8b2517aa 0xcb419b8c28903b) (w 0x1c14592807d103a 0x14c53e878b0c26 0x1e2e3f0831280fb 0x1f653e853b00f9)) (q (w 0x2fc063808b09c1 0x2a5c2ef481d842e 0x20fe299807c9063 0x1382441c06f0181) (w 0x29f606380bf08fe 0x2a86624883f1845 0x15bc56aca8d16a9 0xdbc07e8b069607))) (q (q (w 0x2c7637e89de962b 0xd94592c1f31711 0x2a6654c83109687 0x1c5a18bcb0d062d) (w 0xd443784b938cee 0xdb438c435386a6 0x16ac5a14bd58cfe 0x2a842b6875516f2)) (q (w 0x177c25e8ade9687 0x2cec442884117b7 0x27ec4ca836503e6 0x1d4403e86ff1686) (w 0x2d0e550856d0eaa 0x16bc22b881b1071 0x15b437f8bda9037 0x2f6e37f8ade9073)))) (q (q (q (w 0x102c441c0851105 0x126c25389f31662 0x12f4219829108b2 0x23a44518bdb086e) (w 0x20e40f081fd040a 0x2cec44288111082 0x27e44fd899506ca 0x1c4c02983e50826)) (q (w 0xe5241cc56d09ee 0x6a414a8b3b8692 0x30825edc0c50362 0xa04339816d060a) (w 0x96a05ec2b9017a 0x5dc47c4c2184fe 0x1e461083950356 0x2f6c04480bd018e))) (q (q (w 0x1c4c58b88830022 0x236a05ec7550612 0xa5c3ed439580f2 0xe5406380c10572) (w 0x78405e829791b2 0x1c3c3d2439583fa 0x1f6e03a80108f4b 0x16641ca86fd1131)) (q (w 0x118c251849b094e 0x10dc219846508b2 0x1c4c2e8805307ca 0x1d443aa883909ee) (w 0xb040574395840a 0x1f42a2889e815f 0x151403e4b17840a 0x29940bb81d697b7)))))) (q (q (q (q (q (w 0x126c25388830022 0x10cc48188e50946 0xf941ca8b1717b6 0x1f45a1861b00a6) (w 0x78455086130c32 0x12f4581439583fa 0x85c489890311b2 0x1e44a64a65841e)) (q (w 0x1fc4bb80c1097a 0x1ecc3c581970656 0x20a441688771092 0x15b45aa80fd1606) (w 0xf9405e47b386ca 0x129c24d846500a6 0x166453287b3052e 0x118c251849b094e))) (q (q (w 0x2f6c219846508b2 0x174430d805307ca 0x1d445a184f70e26 0xe54550861900fa) (w 0xa5e2b68c56817b 0x1ffc1e2832b12ed 0x130c2ef88471092 0x15b414b889f05ae)) (q (w 0x284a14bcaa106ca 0x19d41f583ef0c0e 0x2224413871f09f6 0x211c4208849110a) (w 0x22ac4ec84bf0bbe 0x15b430c8613052e 0x2f42a28aa106ca 0x2f603e8751072a)))) (q (q (q (w 0x1f45508b791071 0x1d5405e86130c32 0x14f44bc40bd8ea2 0xa5e05e86fd00fa) (w 0x1f414b853d13bd 0x2f603e8533017a 0x2f605e883f16e9 0x1f6a14bc37f17a5)) (q (w 0xe5619082730606 0x20fc3aa8b791329 0x222458889e28f67 0x211c12d884917ce) (w 0xd5c30c84bd0bbe 0x2fb447381fd0aea 0x2a8438989cb18b2 0xf942a2843308ca))) (q (q (w 0x14f405e8053107e 0x1ece3d9861300fa 0x14f43d9875113d5 0xafc62947b380fa) (w 0x27ca3edcbd904b6 0x209e56f89fb1486 0x209c27d86fd178d 0x1c6c44388771052)) (q (w 0x1bfc00882470ea2 0xc84116856d0a8a 0x1d44598482794c6 0x209c003840b0496) (w 0xafc12b8b390642 0xd5c29e861904f2 0x116425187db0f66 0x20fc2a2843308ca))))) (q (q (q (q (w 0x1c4c05e807d14c6 0xf9402986130c36 0xa541ca47b39542 0x1d1c1a282810536) (w 0x1f6c3d9825b1556 0x151421984650946 0xf9441f80bd14c6 0x1f430d861300a6)) (q (w 0x1bf44f8407d96de 0x96e37e897e817b 0x25f21cacaa90785 0x1ece4f884658dfa) (w 0x1f7443b88870e31 0x209e24186088fb7 0x1c7a3edc3650fb5 0x19dc1f7882996ce))) (q (q (w 0xd5c5f385791402 0x2f642a2854111d6 0x14f45318b4f13c2 0xcc419588c912c2) (w 0x14c1f286ff12fa 0x1d4450386190c26 0x265c3a48a0b140a 0x2dbc3a9807d0eaa)) (q (w 0x2dbc3a9807d1286 0x3e43c389e08a83 0x2f2c1e2478780fa 0xdac0fb83c4905b) (w 0x20fe2bc8b149073 0xfbc21ec43d09f5 0x1d4c3d948478cee 0x2e8a3d9c07d16de)))) (q (q (q (w 0x3cc2bc867707de 0x27844758a01110b 0xf942cf8b4f17ce 0x281c30c861300a6) (w 0x1d245058a050ea2 0x1ecc21389cf1286 0x167e03e8b6f0ea6 0x2ada531c6770e31)) (q (w 0x281c5318a011762 0x1d245058a050ea2 0x14c1f285250ea6 0xc4c3ee8877110e) (w 0x167c4b083650f0e 0x1d2450586190c26 0x95c2a08755132e 0x1ecc213842d1286))) (q (q (w 0x150603e8b6f0ea6 0x1ecc2a085331191 0x15065b7875300fa 0x167e43b884f0bf1) (w 0x186638c8613910e 0x1e1e40187e30629 0xdbc07e85791755 0x1b8423e86da8f67)) (q (w 0xb0616080b08fbb 0xf641ea82e3052d 0x299607988de8fc7 0x3cc550c57909f9) (w 0xf6c1778a449553 0x2ade1c08aab87aa 0x1ba4588c2930639 0x111258ac2990e5a))))))) (q (q (q (q (q (q (w 0x29c0634b178982 0x2d0e60c81569673 0x18823b3c7670e09 0x2240d84b4f8bda) (w 0x2dbe35d828096cf 0x13fa5a8cb51088d 0x2de60f180f31686 0xa02427cb0b109d)) (q (w 0xc72585c375070a 0x2e8e13d83010496 0x110a5d5c22d0649 0x21dc4334bb197be) (w 0x2f4e17283d890ef 0x17e25eccba10e39 0x21ac4284bdb95c2 0x2f9e087832490a3))) (q (q (w 0xf62409c8771025 0xdfc14b83a90572 0xf6c17783a890ef 0x29c1654c2187aa) (w 0xa5c43b83a905c6 0xf6a43bcc2106fe 0x179c3508c298532 0x30fe396872f090e)) (q (w 0xc92620c17906a9 0x1cb2012c025004e 0xaec56740278d16 0x43c55088f4959f) (w 0x11c3104c4581c6 0xc941808ace9893 0x2ce2625c3db063e 0x1b943a04c53879a)))) (q (q (q (w 0x3166376831c98ab 0xc8262ec4c1088d 0xaf43a04c5f8dda 0x195426d86e098c3) (w 0x1e063c0800298c7 0xc82632c0a703b9 0xd5c5d54bfb97f6 0x319e35387469757)) (q (w 0x1b42400c8031001 0x137c0644c698982 0x31b6339874098d7 0x2aa2637cb430a05) (w 0x2c0a44b439686 0xea41ec4149829a 0x1408f414d842a 0xaf43394c718016))) (q (q (w 0xe1c1bb828098e7 0x31de07e8aa098eb 0x1ef263cc5ed0c39 0xdac46f47bd9006) (w 0x1ad43394c7b9316 0x239263ec7450e86 0x201a63fc9dd06d6 0x201e1fc8457168e)) (q (w 0x2d1e1bf82f107b5 0x19cc14083b30e85 0x1ba4336872c9903 0xe0c1ea831f1896) (w 0x27741f78a169897 0x25e01580969907 0x2ba160c04b0581 0x19bc36040af8096))))) (q (q (q (q (w 0x10d61f284348d83 0x10ca2f7c3e90bdd 0xf8c204443387ca 0x13d61f384f48813) (w 0x102a208c3e30821 0xf8c206440b87c6 0x103e1f1840e881b 0x1a8a350c66d0d41)) (q (w 0x19b434f46a38cda 0x1a9633686a48d3f 0x1a2206ec35101b9 0x19a434343518cd2) (w 0x1a1633486848d0f 0xfea115c22b04a5 0xf7c1fc425387be 0xfee1f0842087f3))) (q (q (w 0x1aaa119c2290465 0x8a411a44218cd6 0x1a261968a4e846b 0x220a355c06d15f1) (w 0xe3458a4883842e 0x9f613e8b8495f3 0x3082336c66d1665 0x84c43b4b158426)) (q (w 0x2cce3b28c3e90ef 0xa52ec22914b9 0x1dd4001477d8efa 0xe3bd80028eeb) (w 0x9da3bdc7cb04ed 0x1f4413b47cb8f9a 0x1f3640c845684ef 0x115a3e8c81f08ad)))) (q (q (q (w 0x208c22b48199042 0x1ee644687b888af 0x1ea23cdc86b0f35 0x21243dd47a99092) (w 0x1ede40187b68f77 0x1f323bdc87f0ef5 0x22043ba47cd90fe 0x1f2e44087ca8eeb)) (q (w 0x20323e0c8710f81 0x217c42e480390e2 0xe42f8002901b 0x1f4213bc85f04ed) (w 0x20f43d847d190be 0x202641e88088f63 0x1df240fc83d106d 0x20f440c477d907a))) (q (q (w 0x1fce3fa87f29033 0x1f123ccc7f50f31 0x1fd43cb47c58fea 0x118623080108f2f) (w 0x421f3c3e70021 0x26f400843e387c6 0xf761ee80108feb 0x421f2c3e50021)) (q (w 0x116c00843e987d2 0x119e233801088b7 0x42410c93b0021 0x26a40084823936e) (w 0x20f64d68010906f 0x42424c98f0021 0x2704008485d9392 0x21ae4d8801090bf)))))) (q (q (q (q (q (w 0x42438c9750021 0x2304008487f9376 0x22364da80109103 0x42460c9590021) (w 0x238c008489d913a 0x3e00784688023 0x11a2004c00908d1 0x196c3c1400d801a)) (q (w 0x3400789c488d3 0xe5a3c1ca290012 0xc8430483010d1e 0x195c11f8c5f064a) (w 0x1a84151872e91c7 0x8fc18183209277 0x25d657883c092b3 0x263e16b867718d1))) (q (q (w 0x26a632586ad0db5 0x2cbc3a182c7076d 0x18d44c349ad8e0e 0x18ec4e849b192fe) (w 0x18e44bb49b58c6a 0x18e44e549b792fe 0x24ec39549bb93c6 0x240c1d089769277)) (q (w 0x270652a8a62937b 0x187c34782570ce5 0x17b435689a90e82 0xa5463949c98cae) (w 0xf543a18745170b 0x30862e583b107b2 0xc4261fc3af07b1 0x80c5c14ae595ca)))) (q (q (q (w 0xaec16280be98d3 0x3216016831c98e7 0xa045d1cba30602 0xf6c1ea8af90576) (w 0x291c2fd4c879896 0x322e07985029913 0x2b9a646c4bd088d 0x140a647c56f01e6)) (q (w 0x32460af8c199832 0x111a649c56f01e6 0xa7c3504be997d2 0x168c28f4c95890e) (w 0x1cbc14c8acc992f 0x1c1c3a14acd8e66 0x321e1c18c869933 0xc7c016829f0495))) (q (q (w 0x1ccc39786e9063a 0xc045d1831e805b 0xbbc17182808497 0x2e8e0938bae85df) (w 0x326e25a84bb08ad 0x310264ec5a70bb1 0x121c2cd4c9f8602 0x170c2778b589943)) (q (w 0x50c0704b598e12 0x5dc1818ca389e2 0xbbc4564ca5820e 0x3cc27e4ca79452) (w 0xc3cf4ca98ade 0x21641a84137826e 0x158c27d43519032 0x32ae2e58c988f3f))))) (q (q (q (q (w 0x3272656c3b111f9 0x4940ac4caf8ac6 0x121c3504cb181d2 0x32d62e087829967) (w 0x32de61b8c990952 0x1fb265cc12d17dd 0x7721b8c37104ee 0xec464c47ed8142)) (q (w 0x1e7265dc74f0b96 0x121404c479d8006 0x226c10488e0997b 0x3306243872e997f) (w 0x32de3838aa3196e 0x1e0a661c813088d 0x1df2662c5c90b86 0x3c4244cc781ca))) (q (q (w 0x322664c009001a 0x1cc0644ccb810a 0x1d3c64c4ccd810a 0x334633a86c6999f) (w 0x2fa3f6c1450fd9 0x33560508cd38112 0x2e8a66bc4bb0bbd 0x82c4494ba38262)) (q (w 0x1ef40df4cd98436 0x336e2b685de837f 0x271266ec6771911 0x13ea66fc143028a) (w 0x1d3c5514ce187be 0x3396071815e99c7 0x1a1a673c6931489 0x1a1e33487cd10ae)))) (q (q (q (w 0x215e4bc812d1209 0x3262674c74b165d 0xb0c59b4ceb8e96 0xaac1944ced8cde) (w 0x19a438b4cef855a 0x33ce143871e99e3 0x1c6a67ac3f516d5 0x1a0438b4cf786ba)) (q (w 0x4063ce810099f3 0x57a3cec5cb11fd 0x1eac43e4cfb81ee 0x33fe2e5874299fb) (w 0x1b82680c5cb122d 0xe0c5514d038d5a 0x3a4072857c9a0b 0x2cd43e88baf106a))) (q (q (w 0xab415781c29a0f 0x342e67e87009a13 0x1924686c4270c39 0x172c4894d0f8d5a) (w 0x344e274850e9a23 0x1c6268ac5cb11f9 0xf8a341c683050e 0x1c542ff4d178062)) (q (w 0xd741ce83c09a33 0xab415781ba9a37 0x347625f8446855f 0x24007800d1045) (w 0x33ce1458cf29a3f 0x1d0c3a386ad0edd 0x348e1f58d129a43 0x21ea692c11d10b9))))))))) (q (q (q (q (q (q (q (q (w 0x1ab43114d27902e 0x34ae105818a9a53 0x34b6274811b0a1d 0xf14578caf10e01) (w 0x267e4cf8cc89a5f 0x2092664c3a30785 0x11c404084c50f2e 0x209633485f8898b)) (q (w 0x34c61c686931545 0x34ce06184590161 0x34d605484cf0189 0xf9269bc74b14e9) (w 0xbc41eb4d39801e 0x1d641d8820b18fa 0x24006886a9a77 0x30a4fcc9f9001e))) (q (q (w 0x2ca42234d3d8162 0x1fc41d34b298bba 0x34fe37287468fe3 0x177a6a0c4e90a3d) (w 0x33946894b2b9656 0x2ca442583eb0f56 0x1fec1e04ce58bba 0x2ecc0af4d43972a)) (q (w 0x165c2c387829767 0x351e38587309a8b 0x3526223812d0f1d 0x352e3ac8a4518f9) (w 0x35363d38815088d 0xbc41728a4518d9 0x32e448a4c6d8eb2 0x3546385872c9a9f)))) (q (q (q (w 0x295427d85f30e2d 0x15d45c44d53950e 0x355e004840c9aab 0x1cfc6acc6e50c3d) (w 0x356e32387510d5a 0x1f439f86e50c39 0x1d443238d5b0d5a 0x35761da8c7c9ab7)) (q (w 0x2c6e2ba836b1635 0xca25c8cb910781 0x357e0ae8a5394a6 0x357a2d7c54f0b5d) (w 0x172c4824d5f825a 0x358e2e589029ac3 0x2a8a6afc3a11abd 0x1d2464c4d658e92))) (q (q (w 0x1cbc2b08b6a9acf 0x19dc3684d698e0e 0x35b625287469ad7 0x32e26b7c49b09c1) (w 0xb1c14b4d7181e6 0x84c58a88770fc6 0x35ce2b685d890ef 0xa026bac5750bb1)) (q (w 0x2912178c2f105ca 0x1ba41904d319a62 0x35e60d2811e9aef 0xa5c52286bb0e89) (w 0x15bc6b84d7b86fe 0x1ba458882809ae3 0x1d143a183d30d76 0x104c28f4b119af6))))) (q (q (q (q (w 0x28ec2ee4d7b8246 0x1bac3104d7d82be 0x15b44c54d7f8a3e 0x360e2b68b6a9b03) (w 0x361608d811d0021 0x227a6c3c3810649 0x275e4eb890310ee 0x244446c8ab71125)) (q (w 0xbee17d83da9223 0x289651288771155 0x2ade21184291a71 0xf1269cc10b07c9) (w 0x19fe1b4867f14e2 0x302a538c10b1b09 0x19c42f74c0b972a 0x3216642831e8bdf))) (q (q (w 0x2cbc6c2c2c70d81 0x33046b24d899932 0x363627883e69b17 0x29826c7c6b50e81) (w 0x3126c8c6910b22 0x2fb418f4d93814e 0x28405f4d958236 0x366609689069b2f)) (q (w 0xfea6cdc56d1485 0x18468e4d9d901e 0x10fc24a85dc9a3b 0xb3c6644d9f8962) (w 0x368611985fc9993 0xfea6d1c4830819 0x3696223843f00b6 0x1a141fc880910b1)))) (q (q (q (w 0x202652a8cf887f3 0x212202ec05d19f5 0x31c06480a1010a 0x33e635686dc90b3) (w 0x1772169c2d30789 0x1e8c0ac4cfb8b5a 0x36a614782329b4f 0x21d643a8d530e01)) (q (w 0x210a6a9c7f90ff6 0xca243ac84110ea 0x140a6d5c12d0742 0x187a6d6c3f701ee) (w 0x10d22a0c61d0a82 0x62a308c611094a 0x11742ce4daf81ae 0x2a5443d459d8b42))) (q (q (w 0x80425f85dc8b43 0x36ce087831e9b63 0x312a6dac6fb1269 0x1a2c3954c4b8eca) (w 0x36e61f78b689b6f 0x263a6ddc41b128d 0x14024c7c4c11986 0x1ab4636450195d2)) (q (w 0x1a06340871c98db 0x1832221c3ef0885 0x114624471d8cea 0x330e309871e9893) (w 0x338a6dec5a10bb9 0x1ad463a83d30daa 0x1d3c61b4dbf986e 0x21045438b549b83)))))) (q (q (q (q (q (w 0x370e05381d496ab 0x191c6e2c6fb128d 0xb5c2618bea9b8f 0x1b3c5f085de97d7) (w 0x2d1c52283d49b93 0x37362d18b889b97 0x253a6e7ca550e2d 0x213c38f4dd18dee)) (q (w 0x295e52b871e909f 0x1e926e9c0890191 0x14cc6e84dd58d4e 0x376649a8ac11baf) (w 0x376e34782450c11 0xec444a81f111f1 0x7844a583d51556 0x377e1f78b6a9bbb))) (q (q (w 0x1cba6f0c6470e09 0x1b9c277872d1942 0x2c0e0fe8b029943 0x378e30e807d0c3d) (w 0x17f26f2c5ed0c11 0x1c126f3c82b10a2 0x37ae3a88de98ca6 0x37b6086806f02d9)) (q (w 0x37be32085ed0c0d 0x2e026f8c7510e09 0x37ce6ec88b70772 0x37a26fac52f1279) (w 0xbbc17e4de98eba 0x37041e982bd0532 0x113c69e42fd9296 0x47c2318005004a)))) (q (q (q (w 0x142c0d2859b044e 0x2be41528325190e 0xec4522829f0d32 0xc0418182fd075e) (w 0x29dc1c18dd91296 0xbf66988dbe823f 0x24d2227c3ef1915 0x376445b8c8b866a)) (q (w 0x34f45ad894e9a7b 0x24d25adc56d127e 0x1c1269ec933065a 0x34f445b4df78eaa) (w 0x371c4a64df99bb2 0x210452a89351726 0x37e41c08ddd0bb2 0x37cc49b87551bee))) (q (q (w 0x322c4a74df996b6 0x376445b8df91917 0x253c6e387049bf3 0x376445b8935066a) (w 0x37ee33b8a589b8f 0x29546e38b931299 0x236c0fc85d91082 0x2d6c6ec88b71bf2)) (q (w 0x1d646fd894c9b8f 0x236c0fc85d91b8e 0x2d6c6ec88b71bf2 0x251a5adcdf3126e) (w 0x1d5438286411b6a 0x2d6c4a28df3126e 0xdd41778b9696b7 0x23e444a88db06eb))))) (q (q (q (q (w 0x7b410081f91bba 0x36d66ec88b71296 0x376445b8b5b1915 0xe242ca8a6a96b7) (w 0x22dc1c18d3c9b8f 0xb343644ddd9bb2 0x37041e98df98d4e 0x47c18e4dfd8e9e)) (q (w 0x24d414f832d1266 0x252c4a68dfd148a 0x189c3a78dd9116e 0x339c6df411f8cea) (w 0x17644228869023e 0x35945358d8b0ac2 0x17444a587051bba 0x25443a78db50e0e))) (q (q (w 0x322c6f9893716b6 0x378a08fcdd9116e 0x1c125adc6410bda 0xa3c3434ce78c82) (w 0x86c17783da8d0f 0x37ce22c859a9bbb 0x2c2a1bac3751629 0xec41ea8745057a)) (q (w 0x114258acb970416 0x2f6427e4b9d973a 0x37645c088b697b3 0x37fe20f8bae9bfb) (w 0x359c46d8aa912a1 0x22dc4a583b1162a 0x1d5408f85a31bb2 0x4940ab4e019bfa)))) (q (q (q (w 0x169c59a8baf01d2 0x125420f8e0111f2 0x347459583f107da 0x252449c891900c2) (w 0x36d408f8dd9116e 0x2caa1f8cdfd0eaa 0x54c07b80e91bfe 0x24e448c8b3509fa)) (q (w 0x36d46ec88b71292 0x47c2d685a71bfa 0x140c0a98be8883f 0x21dc47c841f07da) (w 0x189c4a583f1112a 0x1eac25e8641128e 0x2c9c4208a871096 0x37ac4a68b831086))) (q (q (w 0x24f46ec88b71b6a 0x37f43aa87050cb2 0x2cac43b8c0c87e3 0x25042d5841b11f2) (w 0x12f41f8893f0a4a 0x19644a68947127a 0x22dc4a58deb0c82 0x189c6da811f1bb2)) (q (w 0xfc66fe87550e0a 0x236c44a84bf191d 0x22dc4a58b1510ee 0x36d408f85a31bb2) (w 0x21446d0441f9bfa 0x113c0ab882b00be 0x2dac46d87a301e6 0xa0c1bf812d1bba))))))) (q (q (q (q (q (q (w 0x352c3df893504f6 0x12e444a894d0f9a 0x24e44a584bf097a 0x168c6ec88b71292) (w 0x1c143138db50612 0x107c47c85ad0b4e 0x1d541f8894507de 0x2b9a20fc11f1bfa)) (q (w 0x107c421cbe902a6 0x36d46ec88b707de 0x37f43aa87050c4e 0x299a20fc3f1128a) (w 0x1a9c4a884c30cee 0x21dc3a28c99112a 0x25342d588f90762 0x24f4297865f1282))) (q (q (w 0x15d46dd8b2a928f 0x254425f80611622 0x326446d88950e1e 0xec458a88770e86) (w 0x250449e85ab11f2 0x22dc4a585250a76 0x36d408f85a31bb2 0x37f43aa87050c4e)) (q (w 0x107c4a3894494cf 0x47c2d1894b07e2 0x37f43aa87050c4e 0x254208fca67127e) (w 0x47c2b0856d14ee 0x47e6fe8a67127e 0x34f21f8c7550e85 0x322c6ec88b7023e)))) (q (q (q (w 0x317208fcdd9116e 0x14ac560441f80c2 0x22dc49a8335129e 0x47e08f89431bb2) (w 0x140a4a3c537127d 0x18a42fd4a6787de 0x2b0667983c48bf7 0x153c27e4b1186d2)) (q (w 0x2fa62f686f09657 0x562645c1f91925 0x7e42b78c939832 0x7e42ef4cf381e6) (w 0x36863d581589a7b 0x15b46348a8919c1 0xc7c1818d1699c3 0x3c40ac4db5864a))) (q (q (w 0xcc410181589b77 0xe046da850e9bb3 0xcc41e14dfd8236 0x15bc2814dff8742) (w 0x1bf44d74e0181e6 0x1406280878a9c07 0x1d12702cad70625 0x18ec4b44e078d6a)) (q (w 0x17aa704c3df07c2 0x270a26fc76109be 0x109430e4e0b8dee 0x8fc19244258d72) (w 0x383e356873e9c1b 0x21ca708c6f712e5 0x3f41894e1396d6 0x385e1c487329c2b))))) (q (q (q (q (w 0x1cc2693cd270e01 0xe1c3964e198b2a 0x387634c87071c37 0x380270fc7c10469) (w 0x29bc0ca4e219512 0x222c38d4a6f8626 0x38960f985d89c47 0x380a713c21f0bd5)) (q (w 0x1bec4b94e038a56 0x26e649c864f1372 0xf0a714c4830d41 0x1a22715c3a103e6) (w 0x9643104e2d86ca 0x38c60a2851e9c5f 0x182a719c68b0c11 0x1b1a71acb5f0816))) (q (q (w 0x572524c5f91492 0x36143a14e3780c2 0xcac1894e398e7e 0x38f603582709c77) (w 0x349a71fc3630625 0x147a693ce090c76 0xdbc189442f885e 0x10ac2f68e2e9c13)) (q (w 0x38261978e089c83 0x390e1d081eb0781 0x41418184f101c1 0x1a2c6a84e458276) (w 0x391e15d86de9aa3 0x182a724c2a50d45 0x16c45794e4b8bda 0x393e21386229c9b)))) (q (q (q (w 0x25ca728c2a30d45 0x380e70889c31c06 0x1c12708c6fd12e5 0xd9418849b99372) (w 0x26ac67088be9ca7 0x380c4d985250a66 0x22fe4d38e11135e 0x26e445f87551319)) (q (w 0x22fe70889af0a5e 0x102c393802f0649 0x1494305860916be 0x1d244e3498d847e) (w 0x32245fc9b9117e 0x37c24d3c4d90116 0x26fc49c89af8cc2 0x131c37048bf917e))) (q (q (w 0x24e6116860c898f 0xf0235bc6b70db5 0x16ac2ec49b383fa 0x26fe12c826e9373) (w 0x22fe4b988bf1c15 0x1caa4b9c10512b1 0x271e383868b0e96 0x3002670c6471be1)) (q (w 0x14343054df18c8e 0x382e1b283c09c07 0x38464f986f91419 0x34004800f1079) (w 0xecc64f49e993d2 0xa043398bed193f 0x2a9272ac2f305ce 0xc72552c4310142)))))) (q (q (q (q (q (w 0x2ab272bc23f0602 0xb841384aad85ba 0x15b452d4e5984ae 0x92601882489cb7) (w 0x224a72ec38f11c1 0x2c8a72fc20503e6 0x8546104b238406 0xe446a34e618eb6)) (q (w 0x3fc3c04d478502 0x1d2467f4e6381da 0x1c0267fc707076a 0x399e31d8e658672) (w 0x24006800f1101 0x13bc7264e6991a2 0xd3c0c44e4d8afe 0x18cc31d8a1c9cd7))) (q (q (w 0x39be1a282809cdb 0x39c6397872b0546 0x39ce19281a507b5 0x75a6ddc1e31b75) (w 0x7c42ee4e6b9cd6 0x387c3e74e75897e 0x39de147871e9c3f 0x39e616484ab0d81)) (q (w 0x2b441b68e770621 0x8a47294e7794aa 0x39ee37e891c9ca7 0x14cc48e86fd1249) (w 0x350e6a181589cfb 0x8a473fc3ef0bf9 0xdac6a983c09d03 0x354e2bc833d03ee)))) (q (q (q (w 0x343a0f2c1e50781 0x1bdc48e4e838bda 0x3a1e37783209d0b 0x3a262c586a10e59) (w 0x24aa745c6f7125d 0x3a3637d87050c9e 0x7842ef4e8f923a 0x3a3e74789189d23)) (q (w 0x3a2a749c6ad186d 0x1cc2747c91d1d1e 0x34bc2b0867506ae 0x130c10285df0da2) (w 0x1a45524e9585ae 0x1bc430a851e954b 0x1bdc3a4892e9d2f 0x2eea747c91d1d1e))) (q (q (w 0x17b411f8bbb94aa 0x290c63489291082 0x14cc49188b50ada 0x193c29785251242) (w 0x249474789310452 0x249c37d892b0dfa 0x247c3a8892d0ea6 0x8a648c891d0eaa)) (q (w 0x24741148e8d1231 0x24ae241840a8453 0x290e3a386e70a3d 0x13f2746c7530e09) (w 0x12fc2ef4e8f8ada 0x182c241866c9d33 0x1ab45db4e9b8c12 0xdcc72b4e9d8eb2))))) (q (q (q (q (w 0xa5c5228bd29d3f 0x3a2a5a3cdcb168e 0x10ca114c91d0452 0x394a48ec61f094a) (w 0x2f4e114891b066e 0x131a4dcc1ed1371 0x1ab42a044c78d66 0x122415286a09b97)) (q (w 0x3a2e2b58cd69ca7 0x3a064908e811251 0x143a750cae11731 0x1ad463a4ea38dce) (w 0x3a9e16f8b389d4b 0x372a754c2990d41 0x14cc45a4dcb8c8e 0x222c3c68bd31d57))) (q (q (w 0x24c41b2856d0e36 0x249c114891b0eba 0x1c1473d89250a56 0x248a3aec9190cc2) (w 0x39ec492875d0a4a 0x1da433087048ebb 0x24643ae891f17a7 0x39ec29289248ebb)) (q (w 0x3abe2b68b069d5b 0x189c32d86651d01 0x24c2740cead1246 0x2484634856d15d6) (w 0x14cc2978927116a 0x24b473d89250a56 0x2a5475689230eba 0x214448c8e810fc2)))) (q (q (q (w 0x2dfc45a475d8fbe 0x24c4493856d0a66 0x3a04382875f0ed6 0x3ab44918e7b124a) (w 0x1f7c42882291236 0x1d7448f87e115d2 0xcdc619475d9232 0x3ab449182291236)) (q (w 0x2ba45fb475d8eba 0x199442989291242 0x3e448c8e810cb6 0x3ab44918e7d116a) (w 0x8a66fb82291236 0x8a448f875d1d55 0x1c02114ce7b124a 0xc4205475d8c76))) (q (q (w 0x1a4426a86e28063 0x8a4742892e8fbf 0x22d62448e488453 0x3a4a48cc74f1c39) (w 0xcc46d5491b8e96 0x24860a28aa4923f 0x2022491c64b1cb1 0x1c1c6c548098aee)) (q (w 0x249e0f78cc8924b 0x2b22494c3311c85 0x19a41a8492d8e9e 0x24be0fe8b1a86a3) (w 0x34c2498c759168d 0xe047394aa58eb2 0x2c6e0fc8c8e9593 0x263a33fc2d50cfd)))))))) (q (q (q (q (q (q (q (w 0x82442c498f8c6e 0x263632d898c90b3 0x36fa17ec75905f9 0x1d246b44b478e9e) (w 0x139c22c84e496ff 0x139e3a4892489cb 0x24964a7807b1159 0x253e002800b1af1)) (q (w 0x30ce2b1856b08ad 0x323e11480ef198d 0x2cba118c2310629 0x2b5c18c4cc78e9a) (w 0x1c242c38aca9993 0x35a63308c009a63 0x295a6bcc4810061 0x287a6c5c4bd0cee))) (q (q (w 0x284468f4dab8df2 0x2e0c64488409423 0x19e42fc4c898cee 0x34e608e8d389a3f) (w 0x13ea6dfc4ef0a3d 0x1bec5014e1d8ad2 0x392637c8a209c87 0xb0c1344e5993fe)) (q (w 0x39ee37b898a9ce7 0x26d4509863913b1 0x39f635d8622936b 0x25ea740c7350de1) (w 0x1d1a742c6f50dee 0x1bf44fe4e938d76 0x3a14756c9891d57 0x29e653c85129d63)))) (q (q (q (w 0x3ace29e85271d61 0x17ea75ac6771509 0x7ec46c45fb909e 0x7c4448484f9126) (w 0x2dba427c84f03ce 0x18963128b6f8cde 0x3ade26184bf13b1 0x147a75cc749165d)) (q (w 0x16342f54ebb8b72 0x7fc1694ebd89aa 0xb141508e6e85a7 0x76455981a90356) (w 0x135c26680088543 0x3afe375850e9cdf 0x1762760c1eb02b9 0x1dc2761c5dd08da))) (q (q (w 0x8a400147718452 0x1dd611487748007 0x2eba3c0c2290f01 0x8a43be4baf8452) (w 0x1f4e11487d28efb 0x1f3a3eac2290fa9 0x8a43bd47cf8452 0x1f2e11487ca8ef7)) (q (w 0x4da13bc22904ed 0x8a455d41378452 0xdc611483709577 0x402683c2291a0d) (w 0x8a45d141018452 0x398e1148e629747 0x1b8a114c2291c3d 0x12c455d4e1f895e))))) (q (q (q (q (w 0x235429389fc9d8b 0x149429e88c69d8f 0x14cc4624ec79d8e 0x4344e24ec993be) (w 0x1f241154ecb8206 0x1f4441a47c98efa 0x3b363be87d2906b 0x3b22767c7bf0469)) (q (w 0x2df2764c6ff1d8e 0x1e42768c33701f2 0x1f0a032c0650ee2 0x3ae44c547918efa) (w 0x3b5625e86ce9da7 0x3c004800d1119 0x1e0422b4a05940a 0x165c2c38e689daf))) (q (q (w 0x35d60fe8d749db3 0x39a276dcac3116d 0x3b6a76ec5530952 0xe0c3a788d1154a) (w 0x370476e8c989db7 0x338c53b84870e9e 0x1bdc45d4edd8706 0x3b86285859a9dbf)) (q (w 0xf6c56483250bc2 0x3b7c46a8eb90aa6 0xa6453b84870e9e 0x234476e8a45053e) (w 0x3b822f0c38319c6 0xe0c56483251666 0x51c3088dbe9593 0xc741928303129e)))) (q (q (q (w 0x2b24292852f07b6 0x121c383874f1bee 0x18461c18ce314ee 0x1844564cedf11a9) (w 0x178439e8b21118e 0xe0c6718299053e 0x291448c8edb0762 0x37022f0c8d11dba)) (q (w 0x1ba439546119d4a 0x234607888e68e7b 0xa8c0d84b3381f2 0x2f7431142a5854a) (w 0x2ec65d885f89d4b 0x62606f855b0311 0xc44189801f14b9 0x9e413f839294bb))) (q (q (w 0x96421886209db7 0x38561b18e149dbb 0x143a770c56d1c49 0x1e1c43e4ee3823a) (w 0x3b9601886088f0f 0x1822773c63f0c3d 0x14c30e4ee98c8a 0x10c47184eeb8c3e)) (q (w 0x3bbe0f4815e9ddb 0x286e50d86fb1309 0x3bc63f087a91b75 0x181a779c22d0c11) (w 0x1502124c6090492 0x19bc37b8a290c9e 0x19be4c2894b0ce2 0x5b2338c01f0465)))))) (q (q (q (q (q (w 0xd843ea494b827e 0x8f4137498586b2 0xda455d4a2980ea 0x3bde10183c29deb) (w 0x218a77cc5690e2d 0x19bc50d48638faa 0x17546c188408cdf 0x3e46264a1b87de)) (q (w 0x31a277ec3371df7 0x2ecc1e24eff9082 0x3c0602684349767 0x562781c0f917ed) (w 0x36a42fc4f05824e 0x1dd43ec4da98bfa 0x1f6616d805f00b6 0x326a783c54f0e2d))) (q (q (w 0x3c262ec85dd0aca 0x3c2e09481330f01 0xefa786c35f0e31 0x3c461b48f0f85aa) (w 0x309a705c2031c15 0x11dc3634c278aea 0x3c5620e8bae9e27 0x206a78bc56b0bbd)) (q (w 0x3c6e3638f198932 0xf023e3c7cb0f8d 0x125421f47cb8732 0x3c7e1f58f1d8922) (w 0x385a115c7c70455 0x1c023e3c7650b1e 0x15842ef497592ea 0x3c863c68e149c2f)))) (q (q (q (w 0x3262791c0ff175d 0x11542bd4f258e9a 0x39761c18e5c8af7 0x262a793c6c71445) (w 0xb5c3684f2994ee 0x34ec1c28c7c9e57 0x34ee1ae871898fb 0x3cb61c1876507b5)) (q (w 0x178645c85e111ad 0x125e24784970d8d 0x152797c2231e59 0x1ab463c4f318142) (w 0xe8c3e74f338c7e 0x114c2bd4f35873a 0x3cde04981b08af7 0x3b9e2f686ad1dcd))) (q (q (w 0x181a794cf2912a5 0x1aec6634f398dca 0x3cf631f86069e77 0x6460c981910781) (w 0x29120c9c5ed1e79 0x19bc1404a458cde 0xea633783a88503 0x2e5a496c66f1259)) (q (w 0x19bc2344b978cde 0x2ede3378bb688d3 0x2fb21c8c66f0721 0x19bc5984bed8cde) (w 0xa5e33782969663 0x2b3a585c66f1615 0x19bc0a64acf8cde 0x31d63378c74829b))))) (q (q (q (q (w 0x320259bc66f166d 0x19bc3f14c818cde 0x2633780088fc7 0x2aaa643c66f190d) (w 0x19bc5664aab8cde 0xbbe33782ee959b 0x3a006c66f0019 0x19bc6a5400f8cde)) (q (w 0x355e3378d569a97 0xbf26cac66f1b29 0x19bc5a342fd8cde 0x21de3378876968f) (w 0x24c2178c66f05e1 0x19bc55249318cde 0x31b63378c6c954b 0xdd255bc66f156d))) (q (q (w 0x19bc58a43758cde 0x37763378ddc962b 0x2ab2738c66f1ce1 0x19bc72a4aad8cde) (w 0x351e3378d469cab 0xa82737c66f1cdd 0x19bc74e42a18cde 0x3a963378ea49d3b)) (q (w 0x18425eec66f17b9 0x2446046118cde 0x3cf61cf87d28cdf 0x1a825d5cbab0e3d) (w 0x34dc3988489054a 0x3c4384f3f8362 0x1c1c79f4f418012 0x3443f4f3f871e)))) (q (q (q (w 0x22427a1c009001e 0x32fe65f82130416 0xf6c7a2c37f1489 0x29141ea4f4787b2) (w 0xb7417482971e93 0x343374f479e8e 0xba4522466f801e 0x18227a5c3d507b6)) (q (w 0x3d3632b823b0d1e 0xc7c49683011559 0x2b0a496c383064a 0x3c4104aa5954a) (w 0x2ab41ec4f4f8012 0x3d2c1c38377148a 0x1d3c5524f518e9e 0x88c7a84aa58706))) (q (q (w 0x3a7c3858e889ea7 0xb7457c8aad159a 0x2ac61c18f2d1562 0x772744c3b50501) (w 0x39ae09e80ad1cd6 0x254c7aac0f91175 0x3d6604280329eaf 0x1e027adc3650e3d)) (q (w 0x191472540eb81d6 0xd641b087d29ebb 0x232407c89609ebf 0x22c407e88b89ec3) (w 0xed47494f639736 0x81c10788909d27 0x236410b88929ecb 0x161c5024f659eca))))))) (q (q (q (q (q (q (w 0xcf419988ba9ecf 0x21c40488f409ed3 0xfde1fb84fe8123 0x2fa7b5c23f1eb9) (w 0x29c05f4f6d85be 0x16602c815c9edf 0x3dc617082ed0501 0x2247b9c1790501)) (q (w 0x3dd61c881b10356 0x22f27bbc3a31575 0x129439f4f798bc2 0x3df62c3899e9ef7) (w 0x3dfe12a80ab00a9 0x24007800d0021 0x2e414480829f03 0x299445d4083816e))) (q (q (w 0x2e60bb82a0816f 0x2202150c47d08a1 0x29964588107022e 0x2ad27c1c4af088d) (w 0x1a743984ab5859a 0x3d3e0068f4e9f0b 0x2ac27a0c00d1e81 0xd541404ab18eca)) (q (w 0x2e609c80b89f0f 0xc7c11e83031091 0x19d42ff4f89864a 0x3e3617483a89f17) (w 0xe1c1bb8aad0299 0x9540358268829b 0x3a407b87809f1f 0x964322826e9f23)))) (q (q (q (w 0x392e11f8e4a9f27 0x3ce27cac4cb0bd5 0x3ce66db86570d16 0x8d27cbc6f31199) (w 0x11b421f428d851a 0x3e6637c896488db 0x2476327891d0c41 0x3e6e47a80f311a9)) (q (w 0x3e627cec6f910fd 0x3e7e7468f998c9e 0xca7d0c65b1d19 0x3e963068fa3916a) (w 0x3e9e47580f31191 0x22ca7d4cce112d5 0x24527d5c8d901e6 0x1844c74fad83ce))) (q (q (w 0x168c6334faf87de 0x3ece33287049f63 0x29d27cccf990e09 0x193c3824a758e92) (w 0x3ede11d8c129f6b 0x1e0a7dcc6b10c3d 0x135c3c14fbb8b02 0x19cc64f4fbd899a)) (q (w 0x1aec6ac4c9f8502 0x356612b86511d26 0x2fba74cc2051d31 0x12f45464fbf83ee) (w 0x1a466a4a8d9732 0x3f063b08db699ab 0x3f0e34586570c11 0xa025f3c38f17cd))))) (q (q (q (q (w 0x14447584fc59826 0x26fe32889be9f8f 0x2cdc72b8c591f89 0x395e13782730572) (w 0x21c27e2c21b07a1 0x150c7e341398272 0x26bc5c989869f93 0x15b45cc8ae91112)) (q (w 0x3f1c4c5897712fa 0x1aec2a04fc99f92 0xb7c1384fcb8c9e 0x3f2637e8fc89f9b) (w 0x2fb414083011b65 0xfac33a88289f9f 0x25f430586090ada 0x38342a18c5f06ae))) (q (q (w 0x43c4bf865b047e 0x20a67e48fc70dfa 0x1c141cb87690d45 0x182418082a30906) (w 0x383462f83210c16 0x26027e8c23f0cb6 0x1ac7c98fd38df2 0x25cc7e8811310e2)) (q (w 0x18227c9c97f047e 0x1bf47c94fd19256 0x20a67e38fc91052 0x3e4e0878bed0649) (w 0x3f1c2a28829183d 0x15bc0fe8a8c9053 0x25f44b88987151b 0x1bf47e4c97711be)))) (q (q (q (w 0xe0c5f386611fab 0x3f527ebc543064a 0xe0c2a18fd71802 0xf6a7ebcbe7064a) (w 0xc740b38301155a 0x35a47ea83830ebe 0x3f567eb854317ce 0x96a7ebc80110dd)) (q (w 0x106c4264fd59faa 0x247415e8e3c8837 0x36cc12b86ed0c3e 0x1d7c7e4838f1f9e) (w 0x106c4c0864f0e0a 0x2f1c4be8987097a 0x35a42a1851112ee 0x139c3508d648837))) (q (q (w 0x24765448b988d43 0x8dc11686fd0835 0x96c7e388291faa 0x106e11f8e5684b7) (w 0x1d403583e91c69 0x196c11f89730836 0x20a47e384f704b6 0x9aa12dcfc70a8a)) (q (w 0x3f4a20dc25705be 0x3f1c37e8e8d0c9e 0x25ce25e8b4c9053 0x144427b88290a8d) (w 0x3ed47e94a8984b6 0x1824017892a9b67 0x1bf44c0492b8c16 0x1b44df4e358df2)))))) (q (q (q (q (q (w 0x38f612d8b20937f 0xc9418082370501 0x3f265f68e57863e 0x3f4a66ac2eb19a9) (w 0x3f2416f827104ae 0x1ec52080e3016e 0x25c41018beb1132 0x1d443aa898716f6)) (q (w 0x19944c587050ada 0x2a244148e3d08ca 0x2fba12dcfc704b6 0x1bf412d48298ada) (w 0x3f1c544866515d6 0x38f6226846884b7 0x3f4c33285ed1c96 0x2a2437e86650e0a))) (q (q (w 0x237a12dc25b1f8e 0x96a725c871020e 0x3f1c544866515d6 0x1845938c5c84b7) (w 0x16340074a8990ce 0x2f6c27d4c5d8b02 0x3f5c1e14fcf8cee 0x3f561d883f09fa7)) (q (w 0x1a9c6684fd991f6 0x2552668cb5b1bde 0x2e1a7edc8dd0712 0x6c27f4b8784b6) (w 0x3f7e16883c29fbb 0x5727f0c6bf0e8d 0x102c5984d4d9a9a 0x3f96120840a9fc7)))) (q (q (q (w 0x1c126aecd5d1901 0x1ae46634fe78cb6 0x3eee2c68fba9fd3 0x166a7f5c3010501) (w 0x31644954fed8aa6 0x1845bc4fef9c1a 0x24b40b38f4a9fe3 0x1ad45db492d8706)) (q (w 0x3f627f9cb0b070a 0x56a7ecc5a30b56 0x39e43a34ff580b6 0xffc3064ff783ba) (w 0x219a7fcc65d0482 0x3e8c7fc4a7b94f6 0x3f1a7d1c24107fe 0x4f409c4ff98ea6))) (q (q (w 0x2c962d58b248273 0x25fc6dc854512ed 0x3fe4232856d0dfa 0x3fee5c383651f8e) (w 0xa42712c5ab1c49 0x8145f54ffd9022 0x177c54b83c497d7 0x222c5318a069fff)) (q (w 0xcdc189878d0ea2 0xc247b08a011192 0x2e1c1b28fc71ff2 0x2eb459050019ff6) (w 0x3fee5c38ffb2002 0x307a800cad71c29 0x3fe42324ffb9ff6 0x3fe615c825c88cb))))) (q (q (q (q (w 0x17b403a82411d35 0x23f44c081390ea2 0x2c9437c86fd1176 0xd947e38ffb0cb6) (w 0x2e1c2328bad0ada 0x5dc27a8be8964b 0x81c0ec80dd02f6 0x1ce446f8e2511fa)) (q (w 0x1ecc54a87370e6a 0x1c6c4c0888916b6 0x144427b86f90dfa 0x15b45c383650612) (w 0x11945d68b251642 0x307c7fd8fc7170e 0x15dc2b48aba88cb 0x2c861f78fce8ad3))) (q (q (w 0x2c9610084c30bbd 0x11962328c2b1f8d 0x3cd25dec3b31779 0xb5c5d94c2b975e) (w 0x26225d9c1ff00c2 0xdbc417878d0d12 0x262263bc8f518ee 0x7ac0ac4e9b865a)) (q (w 0x3fee09a8bee9f9f 0x36e2801c17b0351 0x3ed471a4db986ca 0x3d2a232cfc708ca) (w 0x33844c050059616 0x86458583daa00f 0x387e33a8e1ea013 0xf62802c2192009)))) (q (q (q (w 0x86480283af05ba 0x402e26186cea00b 0x403610282d70785 0x1b1a720c65d1c81) (w 0xb7c14048139026 0x2a04806500f85d6 0x1e0a808c4c3040a 0x3cf2809c57f0b16)) (q (w 0xed461b4f3d8736 0x1a6455150158d76 0x406603d8272a02f 0x119623287491f8d) (w 0x11962328db31f8d 0x36ce2e285cd1e81 0x1cba526c4131499 0x1ae475c501b8722))) (q (q (w 0x1b1c5f085dca03b 0x119637e846497c3 0xf527bec5971ef9 0x8540a683db1f1a) (w 0x2b3615d8acc829b 0x29127c6c91d0ba9 0x407e3a189199232 0x3262810c38914d5)) (q (w 0x12a638387410952 0xe0c64385e70059 0xf5457c83a8990f 0xdd44764f2d9e5a) (w 0x3d021bac8a71216 0x405c64050238aa6 0x405e64c83b5166e 0x2a8c1ea82991489)))))))))) (q (q (q (q (q (q (w 0xe2410c8b019602 0x409e3498a44a04b 0x40a64be853f12ed 0x40ae48d90271545) (w 0x23d2816c0ab0501 0x409c36d502f8ade 0x409e63686ad1236 0x28ba818c22d1eb9)) (q (w 0x182a819ca150c6e 0x409a81ac3ff048e 0x1aec6e050278ec6 0x40e635d861ea06f) (w 0x40ee1ff82411eb9 0x31d41c38a45206d 0x240068836a06f 0xa34344503d801e))) (q (q (w 0x121c811428d97ca 0x29ac55187430952 0x408e4d887071232 0xbc2146c7bf0519) (w 0x8fc7f742f19aa2 0xa045ee90389aa3 0x2d761fe8b5c9fdf 0x1e0a59cc2e71671)) (q (w 0x6ac0d8817b0126 0x40fe0fb88eaa073 0x410612482930c11 0x2d2a744c3b31d11) (w 0x410e25786750826 0x3792553c58f154d 0x1b0461b50458c7e 0x1a5c2cb872aa08f)))) (q (q (q (w 0x411e2549046a093 0x1cca1c9c3450725 0x412e1c882810d3a 0x122a826c2d11ebd) (w 0xff42cb84d30116 0x434604504f8d2e 0x15662ac818a9813 0x37e06f855b09e9)) (q (w 0x32f227acb13077d 0x17046df455b8056 0x1f7e3b087de997b 0x3e8a64fcbed193d) (w 0xf7c4034dbf80ee 0x201e19b8e0a87bf 0x4092705c00b1cd5 0xec463e4e6b8e9e))) (q (q (w 0x321e3b28c8698fb 0x3fca644c6371911 0xe3c55e4fa38eb2 0x33561048cd49fe7) (w 0x2e2705c4631c15 0x1d940a640b98206 0x31f63ac8c7c829b 0x3e8a496c74f1259)) (q (w 0x3cec7384fa38712 0x16fc80b50259932 0x41463278aeaa02f 0x30b4575862708c9) (w 0x7fc030815e985b 0x1cb475483daa0a7 0x41562f984fe9d53 0x1cc2616cc2d1f8d))))) (q (q (q (q (w 0x330455150578dca 0x41660fb81589983 0x762431c8630841 0x80c458505b82f6) (w 0x20c4806505d83fa 0x3f82418c2050986 0x150282fc5cd076a 0x41862f686410d72)) (q (w 0x237a5fccbf91185 0x189c575506381fa 0x419e37d8a1ea0cb 0x41a616a82d10fa9) (w 0x9f67b8827d1fdd 0x274a67eccfd02b1 0x2832315c6390c56 0x18ae31589d10c66))) (q (q (w 0x34007800907d1 0x41b6372872ea0d7 0x9d613a835914b9 0x29764ec862f13a5) (w 0x1774837ca3b02b1 0x29aa838c5ab025e 0x342c0af5073a06e 0x41de3c08c9aa0eb)) (q (w 0x41361e0904d0785 0x41e604281190361 0x5ec0e68e6f0181 0x39be05481dc839b) (w 0x2b361ea8acd07b5 0x1e0a13bc2770fe1 0xa023f8c5830b22 0x1ae47a0507b8576)))) (q (q (q (w 0x1cbc6d985831da6 0x41f6383871309ce 0x39c42c185911e81 0x1c4c7698c990d72) (w 0x29ec3634ed38e0e 0x1a9c25e83130c6e 0x1a5c61b898712fe 0x1cac73886750d22)) (q (w 0xd5c7698db30b22 0x23f483e8707202a 0x25dc5ff8953025e 0x29ee61689790a76) (w 0x15844c38e711235 0x168c2ee85d9097a 0x23f2769ced30e0e 0x95c80a8e7d149a))) (q (q (w 0x1eac528884b1da6 0x25dc53d81590f42 0x2ffc61689790a76 0x1d244b882030c9e) (w 0x293649a898912fa 0x29344c4853712f1 0x1d7c7da4a4d985a 0x24d4526898914a3)) (q (w 0x17b41208c50949b 0x21410681cc94f7 0x3b4e7af8312839b 0x41f61ad83670fa5) (w 0x1c1c3a685bf2049 0x41fe1678ef6a04b 0x2352526c6f51499 0x24d452686f520a2)))))) (q (q (q (q (w 0x4245c64a4d8dfa 0xc6414283c4971b 0x165480d428586c2 0x137e10e84de8633) (w 0x1004006800f07c5 0xf9c287501b880e 0x340048d57001e 0xcec19b89a29aaf)) (q (w 0x420e1018974a103 0x292a842c05b0ef9 0x2b3220ec05b083a 0x5dc41e4a4b843e) (w 0x6ae0d581b1010a 0x2b363ae84bd1b79 0x10726dec6f512d9 0x1d94525441d8266))) (q (q (w 0x7fc71b4a4b8712 0x1c1c80a8318a10f 0x42260bf800e8633 0xa0261ec1351879) (w 0x3106620908b8d3a 0x237a846c5cd1d71 0xc64078908f8dfa 0x11742e750918e92)) (q (w 0x1d2467345cf88b2 0x42566f8893aa127 0xdf44d685cf2126 0x423c2ca8dc70e5e) (w 0x14dc38387492122 0x3f1c52680f10a22 0x1d247da893e86fb 0xdf61be8c2d1f8e)))) (q (q (q (w 0x29363ae85a118d1 0x24ca6dec37d1b79 0x36f43a4908f9f6a 0x8247ba4dbd86fa) (w 0x42462b98aba9eeb 0x425e6de86f511a9 0x425c3a48fb5116d 0x7411a4dbd9b7a)) (q (w 0x40ae81b902a803b 0x276a84bc6f7130d 0x30a84cc8ad00c2 0x2914308509b80ae) (w 0x1a4c6b24611870e 0x21c284ec611148a 0x3f9c499509f8dfa 0x9e413d83b6a143))) (q (w 0x428e3598eb8876f 0xc1a846c6b32119 0x4296378850f01a6 0x1112853cbd71bb1) (w 0x1dfc6ec478f8f1e 0x406a3bfc36301e2 0x42a66db8f390e12 0x855c5b31c1d))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(14,1315106069726666765),(18,103366240837765),(19,9445872513900143747260),(22,77380587534779238151790760),(24,954875284611965093),(44,84626873552489231146950663),(46,84627943571735745849860101),(50,21763099804354644795244548),(62,1121523314164293729),(65,45199187740554295383354310704821764100),(72,65894057934701073666195510),(75,108313439240333),(87,113260906021007),(91,702645110458204181),(92,67103500276667713489936531),(93,67102393548584484380786833),(94,123159664394295),(110,12081062043),(111,117661972979867),(117,123615801299341883471872004),(128,207993875794555023565875363844),(143,1376313),(155,212945636025492529259076435972),(156,716156463525953590),(164,117658348617879),(166,1139534413736255647),(191,9224371956933029240979),(196,116010960257179),(200,96717496956336108350971925),(201,1085497268072390852),(213,36558070220434978329843901458767986772),(223,130869688240410236721250326),(230,557121078272726585324201902213),(231,11363577186163292930073),(242,96716463925156082222358557),(276,32040223829836485148057604),(277,32040297616812779986280454),(280,11363649243757330726917),(281,1315079681447600132),(282,1315106069726666756),(292,71335183677961894102401192),(293,1026924081684324520),(297,11953940565911115702276),(301,815244448266641493),(314,6247229765882245932744864742653958),(315,32038858770779428822024222),(318,42540184515161372906286351990369239209),(320,12483674284),(322,792374714829082662683344633876),(326,960734561463297070718536327172),(328,99136086627470547662479430),(331,106115557138606),(336,71637415024765417651994760),(338,8744747577974843482260),(343,86440004095051986280595478),(352,113260906135695),(361,96716463916146683206115345),(375,106115355779217),(376,77380587593330981445533873),(381,9445818439364976574609),(382,139104395731125),(395,4612100382582011887636),(396,9445872503452903661725),(424,307042076661112988414421516332),(425,124258908332187),(440,307041168527758110209454997532),(442,77379665039883584414122000),(446,76473081297118850762317849),(456,139100905914525),(457,7084410015749225414812),(458,160950945523586523114898718742),(468,106115691282591),(475,105565935476894),(478,93391917921215851992055840),(494,80273342496835),(495,262473514794756239832910438404),(497,108311694327940),(498,109411205955716),(499,116008275722372),(500,124804368744580),(504,1126036810940031166),(507,1531279404347588613),(508,277331515718200808123054522372),(509,12027736550504854511622),(516,1026937276964864197),(517,954875284611965060),(518,1026932878649892996),(519,1026937276696404100),(520,1026937276964839556),(525,8560329677933764706449),(526,28412966823206172338888711),(527,99136086640974748669124625),(528,1648378493358686254),(530,1044962122311262409),(535,8191322758109539254407),(537,963883583378350214),(538,1035941177416278150),(542,563009333223923780),(545,99135754586077220420763656),(551,102762421323924269040902169),(555,15053020595190753755202),(557,112709740839044),(559,1044961022799282245),(560,113809252466820),(562,92915712581717),(563,120406322233476),(564,636377351706831180215142916232),(566,99135754550044025355288644),(587,13577312604388730724423),(596,140754468593854),(610,277323052425788736680382013444),(611,9445818460806728720560),(623,76473450434700800018325649),(626,1080987069898621072),(627,139104932700348),(634,19647332235249631598346260),(640,27808430103906765410574356),(672,1121527164670107874),(684,1004404982089474194),(685,108313439338637),(692,2535563671855448907461402672087084),(701,12839492374438441771036),(718,1135030266232471708),(719,1896074823731028036),(720,3088737),(727,12913148744694349021214),(743,1008928926440464542),(749,12581116359116990316576),(752,869278299288141848),(759,15436906723),(765,309519165960709828213360525348),(776,139104395731133),(777,1715930838636208196),(780,4612172464368527114300),(786,8523413684433733386406),(789,1035953272043544681),(822,76171182140357687318487176),(823,981897982156111924),(824,1315079681447600149),(825,16845750444),(831,37783101241484723672686624),(832,14020088501504192389180),(833,1711436584655921197),(834,13429734148748914294828),(835,307042983687519092713074475045),(836,11363577188362450542617),(847,1135039063399366828),(848,9335174029560946065580),(849,1135039063399170220),(850,1135037413527748780),(853,1040442026653720711),(859,77380144848956864486310063),(864,1080995317645164718),(876,9445818464106941382829),(904,1017933926403367090),(910,1044961020786016365),(926,1153060608667254963),(942,1693419987928686648),(947,136905372795105),(952,1751936540138848260),(953,67102393472023290916814995),(954,1769950938648330244),(955,29319919505397767626555414),(956,62870636653085369849487502),(957,1751958533056086060),(958,1823994134176776196),(959,240180014732215574428498731030),(960,1842008532686258180),(961,1117012568181407864),(962,18135953568264067204956180),(963,1697887849401319444),(964,8560320698774472466596),(965,1927573629621936148),(966,3547445),(967,2109568691251538389290972765929480),(968,1319590975911280644),(971,3350797),(972,3350799),(973,3481873),(974,1004420927289032734),(975,1531277205727518788),(978,130856783405215),(980,3514649),(981,3547417),(984,3318043),(985,68725181423645),(986,3514653),(987,3547421),(988,3383583),(989,3514655),(990,3547423),(992,3252517),(994,3350821),(995,1139540463197888669),(996,30830043577577798159613956),(997,11806776430441095692320),(998,14352044320389790793794),(999,1783483730447679532),(1000,14794766178158820032578),(1001,1819512527466643500),(1002,1842030525603495980),(1004,18610672720312785016853349397329739785),(1005,1391681011582509109),(1006,9445818464106941358256),(1007,9335137996365679403184),(1009,9445602264933125587089),(1010,3383607),(1013,3547447),(1014,67103315944335515105501319),(1016,9335169515514951745656),(1017,3350847),(1018,80273342496875),(1024,3547457),(1025,3252551),(1027,96718677692073663508422681),(1028,1878069770868924493),(1030,3285359),(1033,12138466567739165966416),(1034,3481929),(1035,3514697),(1036,14942340130748496445506),(1037,262472003637517751443241058334),(1038,39881383643390443131807643919503704200),(1039,3318109),(1040,92368775725188),(1041,1026900988382969956),(1042,1603340298196131908),(1043,8560320698774472663204),(1044,309514329408669435185888149524),(1046,160950341060645181805954252820),(1048,34155733486830477845659665),(1050,12876304794493026664514),(1051,900800198816596040),(1052,96718677547953526690521113),(1054,954843394345042004),(1055,562996686424023069),(1057,17281931566742120413765248071967703065),(1059,4612194980716792684617),(1060,864771401797632064),(1062,2292169807269323369093242760495140),(1063,711654512695975969),(1064,3481957),(1067,954849988058488855),(1068,4219216619733235869011128433573952),(1070,1134987379439861884),(1071,1080944183911415920),(1073,33551602663459632861003820),(1076,3481969),(1077,963850593599782998),(1080,80273342496822),(1082,106692315812000538479468600),(1083,1153027619626934417),(1087,1035908187637710950),(1088,684627416702812184),(1089,7674552683927042113669),(1090,37783101282028116576018457),(1094,1008886589873487968),(1102,657604719426961424),(1114,138554573168781),(1119,67),(1120,810728206269186100),(1128,7822122094977765023765),(1137,623994626029937016361509421204),(1152,711649014467035166),(1160,633883637463353124092700229648),(1164,139103590424767),(1165,139104396042430),(1166,1589826199973699657),(1167,11437274089914821238809),(1168,8523364128893101547655),(1169,1085494515534733448),(1170,1117003217701371920),(1171,11806208971939372064785),(1172,11806208974138932191257),(1173,70126147164364328548991125),(1174,1139516820744904857),(1175,4612122903329531953181),(1176,132504104640672),(1180,1062977070777794597),(1181,77380587633869427754893516),(1187,136904298528852),(1189,7932820615056929751176),(1191,8154415732221512163463),(1196,1031423831812767891),(1204,99136086640987943144570948),(1209,309519165813126866224131129412),(1210,36573843258877928788131872),(1218,15089914069593136472110),(1222,5213205741062439599101694346436777),(1223,309519165702320285048851537928),(1231,981897982156210240),(1235,72845344589573134576918664),(1236,9445818463007362384041),(1238,9445872498503692271774),(1239,16712081577),(1240,1080989263015518262),(1241,96717644530288698296041501),(1242,1080989268317249641),(1243,1026930674324283446),(1244,12986944727638752878617),(1245,8412670170691841892436),(1246,900806791725064255),(1247,1040442026183917703),(1248,1878069771674361916),(1250,1116972980930379896),(1251,139104396026076),(1252,77380144826437215941165225),(1259,77378632022259989718745104),(1268,981901280825409620),(1276,981902380337037398),(1282,1008926177124515936),(1288,1026940575633997924),(1293,309515538777382077359308013641),(1298,77380107761785892322017296),(1300,8560104494653659881605),(1302,279803768724205352552310767636),(1306,96716463916146683877253149),(1307,1080990362527146038),(1308,5132068674705623946038599567777845),(1309,2892057),(1310,2535541389236973126433771408793622),(1311,846776247090651269),(1312,563009333223923732),(1313,8781650096413811916950),(1314,12953575596),(1315,3416421),(1316,34156213174255431426113604),(1317,1139534415548391581),(1318,299615645240548861401681559577),(1319,11363577188362517651481),(1320,1139547610426122409),(1321,10367349423391681855510),(1322,3416445),(1323,37782916796576829731733536),(1324,194072191795292),(1325,4612172460519766851616),(1326,8855473093254163800136),(1327,544759509646406076895413289100),(1328,140754468831452),(1329,1711436585461653564),(1330,6678405983748827086872),(1331,12544240884268099248148),(1332,139104932954332),(1333,139102986444988),(1334,9150310206077084893214),(1335,227799103182078234648912281620),(1336,959366236432547868),(1337,141303955292224),(1338,139104932823228),(1339,139102986444981),(1340,1589822351347335190),(1341,8560329707623531487365),(1342,4868332964281059952614886513688712),(1343,1932097572764778528),(1344,1445708813008764960),(1345,1153058957990305951),(1346,141295566651456),(1347,3416405),(1348,111527576292024697709862929),(1349,1873550777474744352),(1350,34155881083312061513474077),(1351,11363739315200122454036),(1352,227799103071321209012989624332),(1353,8560329705974398525606),(1354,3514721),(1355,2892097),(1356,19647332235249631598247968),(1357,1878031834496139284),(1358,3449173),(1359,227806659411204209047674978316),(1360,1531292598487195668),(1361,140754468831420),(1362,1139543209829376169),(1363,139103321948317),(1364,1531292598487195673),(1365,1153027620096704657),(1366,106115355779241),(1367,954869236693827668),(1368,9335065917328211648672),(1369,67101249760377172994998414),(1370,11806776492014082392096),(1371,8043748802220925706372),(1372,9445872508951536042172),(1373,262470492037476332793191841836),(1374,103366241001619),(1375,117110606307475),(1376,7708107968795103761109580081635360),(1377,9445818439365111021737),(1378,968384434159108228),(1379,9445872513898734166197),(1380,16644243480),(1381,9445872513898734067869),(1382,36574175444404036694376480),(1383,105015844151461),(1384,3416373),(1385,9445872508949925167261),(1386,29319845709414272392757277),(1387,2793781),(1388,3136252768095167610900),(1389,25692182716769110367436820),(1390,110511187230806),(1391,84120693293128),(1392,2924885),(1393,229253879201812),(1394,19647258430257288647573536),(1395,29319845709414273399390228),(1396,3514709),(1397,16980582632),(1398,9297843613625530097688),(1399,8892375584755768656008),(1400,176479737282616),(1401,9335052421375286984858),(1402,139103322153148),(1403,8560329678483520290951),(1404,1153060604975915181),(1405,72846562326919316090921136),(1406,8560158544446727987336),(1407,689133764974657566),(1408,77380587377135657128534169),(1409,3579051200252807127069),(1410,3121461),(1411,4612100382582213353492),(1412,4612122898381125427225),(1413,106115557081245),(1414,169882935853116),(1415,37782326334113491791937556),(1416,940931148534558564588303261728),(1417,1445688469493293076),(1418,1153043563350843549),(1419,99136086640974748803276808),(1420,1157562007659642944),(1421,3579051200253008257049),(1422,117661971939383),(1423,29319587432472643843104788),(1424,37783101295547712826679369),(1425,711652310518341665),(1426,12987016787981905371153),(1427,3449161),(1428,257520848090832965900827885576),(1429,1531276106215890964),(1430,257520848090832965900962103304),(1431,140754468847838),(1432,76171182117838041390874820),(1433,954848886466486293),(1434,14610298737421724516418),(1435,139100905971886),(1436,72845455265533977341075592),(1437,9298023808193998979227),(1438,229256563753020),(1439,194072191664188),(1440,4612122918174146920480),(1441,309510700675734118446720516104),(1442,229256563884092),(1443,139104395731134),(1444,1878060425221546052),(1445,32644834507269867032854596),(1446,309519165813126856878282293316),(1447,1044962122512515238),(1448,12581147876616525348872),(1449,1139534965237235890),(1450,1589824000480419869),(1451,8560081976655388745861),(1452,1139531116677685405),(1453,1121527164602982497),(1454,9335097462319832735945),(1455,9335097462319832735908),(1456,1139534964633067667),(1457,231453372358724),(1458,141303955292272),(1459,66497856833787026402869393),(1460,563000536661000252),(1461,229254349103172),(1462,117657945169944),(1463,131407143190700),(1464,13023694084103609974816),(1465,240188780772618394743259725856),(1466,14362771508),(1467,8412616123095850721344),(1468,25692182563632427506515976),(1469,1080989263283986486),(1470,19647332235249631598215188),(1471,15385724105081305604164),(1472,105564391022617),(1473,12987016787981905764384),(1474,138004749852849),(1475,761165517469425716),(1476,4612122919274463854624),(1477,1544788004811014176),(1478,66498779238544706425299091),(1479,176480005619772),(1480,37782916652445147639250976),(1481,1711436585461653596),(1482,3449113),(1483,1153027619291390109),(1484,1531279404817883209),(1485,810733700538114069),(1486,7139982645419444634745590923362336),(1487,1873612350461542432),(1488,3121493),(1489,14647012062339038109700),(1490,574473397570256365454703108116),(1491,37782326446708430479990809),(1492,563009333559468052),(1493,114854631251345926030852133),(1494,4612122914324849532953),(1495,1787965337157812228),(1496,32644834507266018540814344),(1497,279796514173050885457527865361),(1498,34155733486841473699938324),(1499,633901471333153050184327233708),(1500,208923115102300),(1501,126039077015523863183728732),(1502,8191196629828961018006),(1503,8855464086055177527368),(1504,1017933926738911410),(1505,8412616116498780954676),(1506,4612100385330992422932),(1507,1026930671908069430),(1508,11806713380046446723104),(1509,11843061914494528831508),(1510,1531305793096949828),(1511,229254349103124),(1512,4612100396326712680473),(1513,136905372475561),(1514,1711436585461260333),(1515,2531609),(1516,4612172457770383540244),(1517,1535786853541388356),(1518,1040433780048076967),(1519,2924873),(1520,279807698323500492044639010848),(1521,66497856896837421320347788),(1522,11363577185613537116185),(1523,1139510222534189209),(1524,1126026915805282482),(1525,34156139369260889183625233),(1526,103915996954781),(1527,27808430049848174638710804),(1528,990912328638914717),(1529,10330793705214771929108),(1530,279804977834523939713378205728),(1531,1531279404348022804),(1532,7379400274594278998037),(1533,99517749108884),(1534,98960409042969),(1535,105565196328985),(1536,139104932995304),(1537,139104932921537),(1538,2695449),(1539,900799097895395409),(1540,66497856775238581711151237),(1541,10367362937489166041120),(1542,756683907134595081),(1543,1265564827779727392),(1544,240188175866946180767973277704),(1545,9335097462319832473764),(1546,186930197864468),(1547,864776896871931929),(1548,1265562078530797588),(1549,154487088513044),(1550,1531277205324800068),(1551,16912449623),(1552,1153039715060154527),(1553,16913186940),(1554,160950945523554989120541605908),(1555,12987070831177568067609),(1556,9445800424966467199136),(1557,2150098845719631791801134055735300),(1558,16979255381),(1559,45640344274198570702413844),(1560,154487558414356),(1561,123314344747336099095494722),(1562,130856582103199),(1563,140754468847806),(1564,472918787079029052231194509337),(1565,702614874425565238),(1566,86867257270295),(1567,1153027619291521184),(1568,42041906555944420478323907749364359325),(1569,84627500849877976820645893),(1570,841874186793285181288087486549),(1571,84626873647068671813681157),(1572,1044962122310688903),(1573,9335065917328211574932),(1574,1878034033720860692),(1575,14362673207),(1576,8560320698775009263749),(1577,5213094309532466471032427897823368),(1578,140753462124734),(1579,37783101264017566357487648),(1580,124807187701924),(1581,1711436585125814325),(1582,1013431426018943123),(1583,124806717800596),(1584,1153058956312453295),(1585,77380144857962415681773744),(1586,67102393539577835217404049),(1587,137453853196399),(1588,106389641527147772022104089),(1589,72846082459336082153635976),(1590,132506654875825),(1591,227806659411078104409348145160),(1592,954848893111279751),(1593,7047444454062500708488),(1594,139101174472878),(1595,74959156763273936035553305),(1596,1071984270167023814),(1597,1134992872366907446),(1598,1085489568940286109),(1599,9298059818841827450941),(1600,1153043562075881631),(1601,9298185943824139460677),(1602,103366241173637),(1603,9335079445720085209256),(1604,309519165702428384634584989728),(1605,29319587378422851043532808),(1606,99136086640987943144554504),(1607,14942159953224739758086),(1608,227806659411186194648897060872),(1609,227806659411186194648897077268),(1610,1080994217999442085),(1611,968389381894357087),(1612,140754468716734),(1613,123314603042287727034376258),(1614,12986944727639021322271),(1615,815247201609703581),(1616,633901772937315061547809603740),(1617,7932901679850289528979),(1618,968373436358566035),(1619,9150454357554480742416),(1620,1531277205324406809),(1621,1153060607257723039),(1622,106115690315806),(1623,12986944727088862855199),(1624,84627943571735746252578835),(1625,1080994217999442092),(1626,9150589481488167305336),(1627,77380587624848482054406264),(1628,227806658968459833280643145748),(1629,139102650900639),(1630,120410953269398),(1631,725166955476254736),(1632,1153060609606656188),(1633,37782916828106975731023932),(1634,9150589481488032718968),(1635,139104194666718),(1636,12580949705037439074324),(1637,62870636594536924620849285),(1638,62871559003799854209179781),(1639,139103120662718),(1640,7464543298107294409687738402742352),(1641,53199119357155448965939336),(1642,6383334645262242160775),(1643,12987016787981905797152),(1644,869283249304879120),(1645,12987070831176964505632),(1646,15385147569556574478372),(1647,9150553421901131186296),(1648,16712081639),(1649,139104060186812),(1650,2453374650066725551208452731874227051252883464),(1651,140754200355045),(1652,139104396099806),(1653,139104395968702),(1654,1139542110049312935),(1655,11437233557518913232918),(1656,208915598762076),(1657,29319587378422851043532822),(1658,1878056576125411405),(1659,1711436584052072507),(1660,8892393620598915989680),(1661,12986944721041146249247),(1662,13909097250749998612500),(1663,1139547609352233119),(1664,1135029716073283614),(1665,9445818460808339390640),(1666,1153060608667033781),(1667,168797668150216573936684183442075429158916),(1668,86441664311034065799340054),(1669,154489504727096),(1670,8781695141208057897161),(1671,1085494518957662409),(1672,1080986520544739358),(1673,990910129817288852),(1674,122609975345182),(1675,108312969494662),(1676,881451090740431394915691765796),(1677,96718677547955176494858271),(1678,99135754568056224505602065),(1679,13134590744420476887108),(1680,623997346814183088106639982782),(1681,990910129816895557),(1682,76170185763930494244798588),(1683,4464621025926817800248),(1684,1085495069048881318),(1685,65893578449967793822720146),(1686,8117535783463230546077),(1687,36573843258876829008003104),(1688,1153060607526084765),(1689,4219248806174810695723536633364614),(1690,72845418376549429549342860),(1691,139104395952316),(1692,959376134184804486),(1693,1711436585125814331),(1694,12986944727638283100185),(1695,130857119236286),(1696,999917329072046230),(1697,160950945671164970507236982804),(1698,9335169515514481582200),(1699,9335115471767049961629),(1700,17281586718731998022265428224231284744),(1701,132506050896044),(1702,2109568691251464602314677927723016),(1703,41209272787183186882486129329675902996),(1704,70126147101307335890870441),(1705,309521583554013555853260726297),(1706,4612122919272316141597),(1707,564567156877952006079993413780),(1708,8523395671683753123999),(1709,1121528813870366817),(1710,1153054010657570975),(1711,160949132097887043033489416200),(1712,1004420928631373854),(1713,1004420927825969182),(1714,139104932954300),(1715,139104932839614),(1716,139104932995241),(1717,111225787599528250737033264),(1718,1126021966526472382),(1719,8855446076609772716231),(1720,240186059361313636029634420761),(1721,12987070831177568526368),(1722,12987070831177568362525),(1723,138000857333908),(1724,995412079304810661),(1725,999917328869679127),(1726,240188780329855988082560630792),(1727,70126220933327874010955926),(1728,1134960438653132854),(1729,1878069770600489028),(1730,1080995317645164735),(1731,869294244891959444),(1732,9445872508401847353550),(1733,309519165702428384634585186336),(1734,118211661054084),(1735,1153058959735111855),(1736,1153060609002741965),(1737,62870636662092569238446220),(1738,959366238379032733),(1739,53198639737299335484866695),(1740,7895918079571503816727),(1741,37783101282034714451451940),(1742,15053002578593220976646),(1743,871608923411475773052359835680),(1744,15975132587005468393492),(1745,1067478469435760772),(1746,54504960150234700186573878032471719961),(1747,15347943288499343638548),(1748,107605171312670934074556420),(1749,136354877866071),(1750,12544240884268098854917),(1751,981886983952621719),(1752,12986944728737324933137),(1753,122609238007862),(1754,887312492832915590),(1755,9445872513900143747292),(1756,37782658519637950900740149),(1757,84626873647068122326442006),(1758,1139537711398584407),(1759,76171182104311845520310405),(1760,139104194404542),(1761,57430433512784046031290513),(1762,15436415031),(1763,139102516682909),(1764,279807698175895011507852148768),(1765,136905372786914),(1766,8227810860160369786912),(1767,229256563884124),(1768,16644374583),(1769,62870636653085369849487496),(1770,122058341343343),(1771,118208775528503),(1772,84628386334138555909193748),(1773,8892375604550803300525),(1774,9445602263833949479057),(1775,1878056576125411401),(1776,140754200436967),(1777,9187550532977523703905),(1778,1062977070912282788),(1779,1535784654316535844),(1780,139104932995301),(1781,16712081637),(1782,5903665252851260727429),(1783,1121526065091354820),(1784,139104932995303),(1785,8265136760400524206236),(1786,136903627440200),(1787,16712007873),(1788,13577880095875534782568),(1789,1589839395522650204),(1790,66498779337642041645703302),(1791,96716463893624286150385689),(1792,12544222866020157857817),(1793,8560320698775009263765),(1794,1535760462040702996),(1795,1153054010657718447),(1796,93091900341310668878880788),(1797,67103020661321796974485639),(1798,1031427680908943508),(1799,1153058959735447774),(1800,126459139768420),(1801,207264116547652),(1802,11363577191111296720925),(1803,1585388571379499040),(1804,9335178530960543547549),(1805,9445872513899807908013),(1806,1531292598890307652),(1807,9445818460804647592017),(1808,13023838211936606199833),(1809,237502900961340),(1810,12986944727638753157151),(1811,77379554490089513994952861),(1812,1080994217999245484),(1813,96717644530285399425548319),(1814,93091900179186579986096153),(1815,8560329705973257412743),(1816,8191322758108935348359),(1817,9335137996365948010660),(1818,1884247),(1819,84627500849877976820662289),(1820,9445858997602965242062),(1821,11363487116369903132692),(1822,5213203265182361028333447765467305),(1823,11363487114170745462804),(1824,1040457421494231175),(1825,126458870366263),(1826,968373436022988947),(1827,77380144857966262831538351),(1828,138553901154391),(1829,6678392464703473762332),(1830,1139534415481462938),(1831,8781695141207319584934),(1832,1135039063399170237),(1833,131957302001805),(1834,8892145892378008592529),(1835,846776247426293908),(1836,138553901891708),(1837,4612172460519766794272),(1838,1139514621720789020),(1839,711647912471830561),(1840,123709488111775),(1841,15089819494550180372486),(1842,1693419987324641333),(1843,13872496541111801094197),(1844,981897982155882520),(1845,139101174210713),(1846,1080990362527146057),(1847,67103020796430335752716433),(1848,9445872513898734149806),(1849,8818336396986193051784),(1850,12986944728737324982289),(1851,15385147558008480768045),(1852,131957436235919),(1853,16912449657),(1854,1044962120431952038),(1855,13134550210373489336356),(1856,1157556511042060466),(1857,1085494519158989001),(1858,1753209),(1859,116010624778388),(1860,12819202207),(1861,12987016787981436035104),(1862,16712007905),(1863,1531292599292960788),(1864,1585355586030764112),(1865,1126026915335233695),(1866,500954135271504590834185972977202096439313),(1867,619042261483807790925434208406),(1868,12986944727637813633041),(1869,1116958682111189017),(1870,623994626140793147029368209580),(1871,1031430430090764457),(1872,1607840598483181641),(1873,1130524467044843668),(1874,71939646596761015184359593),(1875,62870599741582824055120008),(1876,5192923331761425220952177470046368),(1877,136353804124215),(1878,16644751480),(1879,37782510914146418796437524),(1880,2031830),(1881,1745049),(1882,9482166947971716653120),(1883,1080973868241920017),(1884,139104932970718),(1885,1013428127752831126),(1886,77380144799411770892746909),(1887,1022438075987951764),(1888,84627205701972247712022536),(1889,1585320401457225760),(1890,17614238560735380151456110419145769004),(1891,117106042126360),(1892,136894969708568),(1893,9150292209824074612856),(1894,262463237744553761983627837444),(1895,1747451633954234372),(1896,25692072022796618007052313),(1897,1000348642941700096957031497748),(1898,111225344864159682557190192),(1899,262470492037476332790507159556),(1900,9335047910074916995096),(1901,864795044384989340),(1902,8560329705974398263431),(1903,10201538584),(1904,106390084249006641368277023),(1905,8117526774614708363397),(1906,584377824689863854081204355269),(1907,132506655170726),(1908,8707903660214080315556),(1909,1071984270166999175),(1910,8523395679382683246727),(1911,84626873547985631385362440),(1912,93391585839274183843061782),(1913,1062977070778040357),(1914,20771337592410081520240230993746149422),(1915,96717644530288698027540505),(1916,1711436585126027349),(1917,15384967396431199903769),(1918,15384967399180247408665),(1919,125732454640981838817402905),(1920,1035941177416278159),(1921,12544240880419003080729),(1922,84626873656075871068520467),(1923,1711436585126060123),(1924,8276094665860639745236720700375072),(1925,15089828501747556081668),(1926,1711436585125765173),(1927,96718234826099057001693229),(1928,96718677764131257546375213),(1929,111225344864159682288812109),(1930,119989097659022580941733892),(1931,12986944723789992796192),(1932,274854728760860953956114251806),(1933,4103490942106211058262652449132422841909133342),(1934,12101532538946816909380),(1935,12101951378661038481481),(1936,15975263209538684624925),(1937,119989023840511190087385094),(1938,139103322226878),(1939,111230030337156604477898832),(1940,990898029215531060),(1941,111225344855152482161532945),(1942,633901772974109457307273527455),(1943,9335065917328211706009),(1944,59847953106111429574983815),(1945,132506655170758),(1946,14610298723676822274079),(1947,66498484090646673965162644),(1948,77380587593330983257538729),(1949,1139537714419056815),(1950,14905446628856175190060),(1951,76472970796814341418229908),(1952,119860593524790),(1953,1035947774888738918),(1954,106115691421877),(1955,1153027619627016352),(1956,1153027620096802976),(1957,1153027620096778400),(1958,1085493419445690537),(1959,119860593524904),(1960,139101174309024),(1961,1139534413736255641),(1962,684593876228808725),(1963,810731501515096085),(1964,59243416400319521383055493),(1965,14020088505352482988085),(1966,1040457421158686884),(1967,14905446628856040955950),(1968,8264952076524132671509),(1969,810733705034899477),(1970,725163654659670032),(1971,76472823227379098217324640),(1972,83571004416057),(1973,1040457421158785193),(1974,52896740328292604724740232),(1975,53199193144132843315757192),(1976,132503634845865),(1977,783720903834050715),(1978,76472675441731484377055377),(1979,17614096554156082120668585983861948447),(1980,684615317376630808),(1981,1153058958460182727),(1982,9335047910077265846336),(1983,59848285192545700758487175),(1984,981897982155915292),(1985,12102005421855090442248),(1986,9335178522163913654445),(1987,75564874335436931207626906),(1988,58035376132518366397120576),(1989,13135149190774270754852),(1990,30528956037008634526957641),(1991,6494042136800291659911),(1992,15089819494548301324294),(1993,815247201072816281),(1994,77380144799411771899764896),(1995,126454038732824),(1996,9445854461013894291508),(1997,9150287705672744869909),(1998,1035908187637710935),(1999,9187491957590903676980),(2000,136904567431337),(2001,72846340947958439605567645),(2002,5111761501465224958596606862622853),(2003,8264843990133075779605),(2004,1121523312888774708),(2005,5829873772402676318229),(2006,9150296695278269636637),(2007,309519165702374330993159118865),(2008,137451705065567),(2009,140754200109225),(2010,140754200354985),(2011,9335097462319832473769),(2012,8892375605650314879142),(2013,9150598491985956544632),(2014,9150598490336890331256),(2015,227806659300505728557372325908),(2016,9335178533710396661980),(2017,9335137994716478775460),(2018,7121298999746992775313),(2019,2031703),(2020,815247201408360596),(2021,1121523315976298665),(2022,8560077473055895593096),(2023,84627205701972247712022548),(2024,574473397570472579475550011524),(2025,13613989894462047125536),(2026,1126036810940031135),(2027,3023169),(2028,619045282396215061833191186484),(2029,9334903780586948034588),(2030,1531270603892400133),(2031,96718234826099056733184032),(2032,1126021966526398639),(2033,5111761501465225093730987721425028),(2034,69218825511269061470003365),(2035,140754200338601),(2036,1139537714419056847),(2037,99517816225964),(2038,8265145769249046364316),(2039,8560329705972452130985),(2040,210471872083619435272833515537),(2041,139100368904339),(2042,84627500849874128328622087),(2043,619042563678369192688057835670),(2044,126455716831366),(2045,227807264501285313114462691348),(2046,125732454658992389506015302),(2047,240188175866986728559863005216),(2048,12581062299976127127581),(2049,66499000473372251483439244),(2050,1153027618821611673),(2051,136905371729974),(2052,9445602257236074406041),(2053,111225344864159682556985361),(2054,96718234970215894479208465),(2055,102266461036689),(2056,34155733495837677100400657),(2057,9335169517714511872120),(2058,1153060608331341983),(2059,9445872502354197520543),(2060,8560194570494699405457),(2061,1031444175731146949),(2062,1139547610426360015),(2063,9445872513899338383553),(2064,139102986444957),(2065,633901773527511779514533093430),(2066,1139537714419040415),(2067,1139543212447031489),(2068,136895640698934),(2069,1153060609002889409),(2070,837764099362381959),(2071,9150287688079015387221),(2072,1040457421158686757),(2073,9150666049822886010953),(2074,8560320698774204096645),(2075,139103724642493),(2076,41210530509533317509903960959219826808),(2077,1040457421494231173),(2078,981897982156275784),(2079,8264843959344669401113),(2080,71335183677961894102442152),(2081,71636566447463096423882820),(2082,1085497268072390820),(2083,9445872508401847091374),(2084,9445872513899338244253),(2085,77380587498742194661343389),(2086,8194885795656482901275589967519776),(2087,9335083938325132976273),(2088,139104932913321),(2089,84627500890423567606513681),(2090,12544276920213017632788),(2091,1139540463332327612),(2092,84627205701971148200394772),(2093,67103463518288104782012566),(2094,702645111263600673),(2095,137452846440607),(2096,136904701681871),(2097,702608274738290709),(2098,16980582505),(2099,136354877866039),(2100,15089945617330784911409),(2101,124809201172684),(2102,1153060608063275196),(2103,13023653535211940134932),(2104,240186664709671662481907589140),(2105,139103724863681),(2106,36573843218329037118275592),(2107,2292174757820739162940198124306436),(2108,66498779238544706290983045),(2109,105015844151468),(2110,14905446628856040898589),(2111,792310943992125014241544708113),(2112,1116998264529788953),(2113,299612925157333125248449970201),(2114,122406432757867286043369476),(2115,84627500890423567606530065),(2116,75566055071188231870718099),(2117,1139541011611467950),(2118,1139547611097325727),(2119,1153058409308127284),(2120,17614238568165740544017971682778382365),(2121,139104932913381),(2122,633901773896698886214538461388),(2123,16107118704),(2124,9150485859658302169097),(2125,7674638247921714298889),(2126,1139547611097211071),(2127,80273342496855),(2128,1153058409173909556),(2129,1139547611097448655),(2130,619038332069025138612641415348),(2131,93393098526344617425813524),(2132,633901773564567414846898421929),(2133,9445858998152788189403)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3edc7b886b70501 0x195c34586e50e16 0x1c2e0fa8e368d6f 0x297235bc6b72151) (w 0x1ba418e4a5d9cda 0x2b1e1c18ac7047e 0x1872051c0a300a9 0x184449d4e6d893e)) (q (w 0x6ba535c70714d6 0x16f47f44d2b9a56 0x3fa602681dc9ee3 0x42b625c85730bbd) (w 0x752016c3830059 0xe0c12443498692 0x36dc55c86e5070e 0xb9c14042498d16))) (q (q (w 0x397672e8fda85cf 0xf141e082d51e79 0x165408d8f3e9fb7 0x20d641a857c9e7f) (w 0xa02857c06702d9 0x19d434c86c71baa 0x3f7a6eac7071d26 0x42c67ed907d073e)) (q (w 0x19ac79350b39032 0x41f47ed4f278cd2 0x16862d08700a0fb 0x3d7e40c8f5f1fb5) (w 0x1e0285ac36312e9 0x42e607a90b781ce 0x42ee00c801b0bfd 0x42f64c3863b12ed)))) (q (q (q (w 0x138423e84790c0d 0x239431d88f2a17f 0x233431988c2a183 0x13ae2758bf0a187) (w 0x42d20f2c36303c9 0x41f25f8c33d03ee 0x42d60fb9059191e 0x1d842c486b71f81)) (q (w 0x323c621877c8d6f 0x4316200850e9887 0x1f5a863c2bd04d9 0x2242864c2db0ef6) (w 0x360a448c1fd040a 0x15542cc50cb87de 0x69c23d85e30aab 0x3c9a2f1c0c90362))) (q (q (w 0x2fda793ca23097a 0x316c4ce4bdb97b6 0xfbc41250cd92ce 0x31e63578c78904b) (w 0x6d60da81b902b1 0x5620dcc0e31751 0xe8449750cf81f2 0x1a1623a8684925f)) (q (w 0x1772868c6f913bd 0x43444f250d3840a 0x43562ba8d8aa1a3 0x19dc2ee8b451081) (w 0x43663a68d88a1af 0x22ea86dcfd70d99 0x25e2197c33b065e 0x35ec22250dd8dee))))) (q (q (q (q (w 0x21ec3d5881702ba 0x4ac3c04d7b90fa 0x2fda86fc457024a 0xcd44b84ad795ae) (w 0xe1c39950e1867a 0x257a872c69321c7 0x272a873c95d185a 0x17e2874c8a100c2)) (q (w 0x303449e50eb87de 0x126c0068434981b 0x3d4c6eb89348937 0x3d4e83389889baf) (w 0x140a876c005028d 0x1eac07b815f0036 0x43be4208a871096 0x39b2275c58509d5))) (q (q (w 0x35be23c84e11ade 0x39b635c842d0c39 0x5e0ae801702b1 0x1f3a01cc0391dad) (w 0x3c9276bcb1119ee 0x1c1c3984f258b72 0x20f46968010a1e3 0x43ce2b0856d0aea)) (q (w 0x43d64bd8c2d12f1 0x6c287bc6410c15 0x12fc59650f99616 0x87c58583d4965b) (w 0x43f6014866ca1f7 0x19ba87fc66115dd 0x2082880c5c70b82 0x1a2c82251038cb6)))) (q (q (q (w 0x441e37b8870a20b 0x25d2236c47308d9 0x16e4663510983e6 0x442e0f98acc998f) (w 0x9e383874b004d 0x77425384ab1485 0x3c8e0768f229487 0x420a886c5ad0ba9)) (q (w 0x3f4c76a5083867a 0x1dbc38387469fa7 0x15b450d510f8e8a 0x1bdc4e24a1b897a) (w 0x444e1008ae6a223 0x1c5a88ac6f51389 0x19d438c51178aca 0x33f667e8700a233))) (q (q (w 0x271288dcad10461 0x447e295911da20e 0xf94890c5cb0a3d 0x39a44808aff07ce) (w 0x447c502820303e6 0x144422d846108ce 0x240457f9120a23f 0x3f6c1b48f3c95ff)) (q (w 0x3c9442e88712243 0x1df440087f50732 0x21f43d5815d00b6 0x33f407480f70eba) (w 0x18ec75d8123067a 0x14ac4e28529106e 0x14b4440911f07ce 0xf741f28521107a)))))) (q (q (q (q (q (w 0x2a9c1ae885ca247 0xb5416883570f9e 0x2ebc89183c30782 0x20043d5815d00b6) (w 0x3a407b887d1f02 0xcf467e875d01e6 0x20f4296863b1102 0x14840918837138a)) (q (w 0x1fd475d85290a56 0x11841f2846707ba 0x3aee88f83e708b6 0x448e21b86ff0a95) (w 0x291c7f390eb1045 0x1cbc2b08c691082 0x1e0c6b287490cea 0x13dc383814f2246))) (q (q (w 0x116c2308ebb140a 0x14cc88e512388ce 0x44948918880a24b 0x447c41083c106ae) (w 0x40f4297911ca247 0x119c22d84612246 0x2b340918c96a247 0x148c071883719fa)) (q (w 0xf9c1f283e31a26 0x31a4291903c992f 0x2a5488f8c970ac2 0x3aec502870110f6) (w 0x449e233845b08c2 0x220489385250f05 0x1184891883d0a4e 0x1e0a891c46708b6)))) (q (q (q (w 0x448c313910715d6 0x448e233845b08c2 0x168c7e58e711acd 0x177443f85611042) (w 0x20dc25e863118d2 0xfa4299852f1102 0x118475d8a05223e 0x1d24383846708b6)) (q (w 0x38e46ea8146a24f 0x168c39e893b0a3e 0x12f463485dd0ac2 0x14cc2978881106e) (w 0x3aec502911f07ca 0x1b0c233845b08c2 0x1bc43a487fd10d2 0x449c38383e907ce))) (q (q (w 0x447489187ff152a 0x220419888708e7b 0xccc4384dd58a66 0xcce39e8dd5138a) (w 0x432c50891031661 0x20dc41e8b831082 0x447c1f4852f0a4a 0x1b0c233845b08c2)) (q (w 0x281442e83e321e6 0x441c3c183331d76 0x1cf622d846708c2 0x14944408bad1079) (w 0x1cf44608dd58a66 0xccc42e8ebb140a 0x119c23091070f06 0x14cc734433388b6))))) (q (q (q (q (w 0x57407490848e7b 0x19fc3d58f3d1bb2 0x20f45c190ef1096 0x1fd42978525106e) (w 0x3aec502911f07ba 0x48c233845b08c2 0x147c09f88810662 0x24041f383e50b96)) (q (w 0x43cc88883330742 0x118475d8a0507c6 0x325a1eec46708b6 0x20dc526863b0ac2) (w 0x359c88847f58a46 0x24042e583dd10ba 0x21c419983990742 0x21c46ea911087bb))) (q (q (w 0x116c2308ebb140a 0x325e1ee88c108ce 0x3aec502911f0fe9 0xcdc233845b08c2) (w 0x359c4e283dd1182 0xccc1cc8c9710ba 0x21fc8188a108feb 0x18bc31a81cf1042)) (q (w 0x3e43d18cfd15a2 0xf8c3fa883d219e 0x119c22d8461223e 0x27141ee88c1066e) (w 0xe6464b885d1ace 0x172c0a343dd8666 0xf760a7812307ba 0x172c48083a110e1)))) (q (q (q (w 0xf9c1f283dd0a3e 0xe8457f43dd8666 0x14441f383e510e2 0xf7444043338666) (w 0x3dc3be43338666 0x1d7c59843dd81d2 0x2c2a317cfe70cb6 0xe047c04635814e)) (q (w 0x1fd607180f3063e 0x175257fc1ed219d 0xcd44384c978ada 0x18be31788209bab) (w 0xfa43618dd50f06 0x1184199899f07c6 0x4494440845b08ce 0x32340aa85de9043))) (q (q (w 0x15b486588111082 0x39a61f78637097a 0x7b442185610e5d 0x1d3c65d83891202) (w 0x2c6c42e8f810e0e 0xccc4cf83ef1cd2 0x220422d846708c2 0x208c31b84bd224a)) (q (w 0x37544e248219042 0x1e0a75dc5251cd3 0x208481e8dd50a5e 0x44944408ebb107a) (w 0x208622d846708c2 0x22726eac52b1cd1 0x3aa4408821b083e 0x2812734c38916fe))))))) (q (q (q (q (q (q (w 0x44944408dd51042 0x208622d846708c2 0x1b0c5358e690b35 0x17c4382862709ee) (w 0x1d54297883707de 0x119c2308333133e 0x2c540a34a6b88b6 0x2c6c2d18f810a3e)) (q (w 0xfbc535885d1436 0x17440a783e707ca 0x1d542978837097a 0x119c2308333133e) (w 0x18bc5084a6b88b6 0x267c1f186c314d6 0x116c23384610666 0x18be292883d07d2))) (q (q (w 0x24040f6812d1479 0x1c2a51ec5a30b96 0x2e0c44e884b0f56 0x2c540f082130022) (w 0x147c09181471842 0xccc4cf83e707ca 0x208422d846708c2 0x1fd46d043e7829e)) (q (w 0x230442581ed025a 0x172c51e85d51202 0x267c43883e70b46 0x116c23384610666) (w 0x20dc25e856d1042 0x1ba4383885d0a5e 0x149441e87550c5e 0x119c2308333133e)))) (q (q (q (w 0x14ac502873d08b6 0x447422d846708c2 0xf9e406883a8667 0xf52317ccbb028d) (w 0x1c2e3a283d9170a 0x27e239ec089034d 0x11842338333213e 0x29c4287433388b6)) (q (w 0x2cc23fac5610aea 0x432c7fe480d8cb6 0x14f46de4821897a 0x1c3c13e861c906f) (w 0x1ab432586e50e1a 0x1e1213ec7571c1e 0xebc1cb483b81f2 0x372244ec34504f2))) (q (q (w 0x8d2460c7050c4e 0xd64188831301fe 0x267e07387749203 0x41f2502c2ad074d) (w 0x29ae0938a3d9886 0x177a57bc06915ed 0x368625c8b858ae2 0x2fa63cc42d18f1)) (q (w 0x86c6eac0c90942 0x3aee1b28a989cd3 0x3e062d484b10eed 0x3bc253fca7f10a5) (w 0x3c419d8a8f025a 0x373e6e78872951f 0xfe02d803f02b9 0x3bc62c985850011))))) (q (q (q (q (w 0x2e27fec29d0ab5 0x2cec0d840b9840e 0x3f940c94b3b8352 0x17b487b4fe5a20a) (w 0x170e2e1901aa063 0x9aa83ec0e70ef9 0xe0c728508585ee 0x3c86790884aa13f)) (q (w 0xcac0fb80f116f9 0x43de3ab8d02a1e7 0x2642ad84890c19 0x1a3432b86e28133) (w 0x2adc21180088913 0x2ade16480b08ab7 0x2572881c6651265 0x20dc4b25111970e))) (q (q (w 0x14944af896f0df2 0x25bc3a490a0a23f 0x448e2958960a143 0x25bc88f852b21cd) (w 0x15845bf8efea24b 0x1d243838e710722 0x168c54083c09dff 0x33fc35089ad06ae)) (q (w 0x237477f827904fe 0x19844b584bd1636 0x2f0c4ad83990e92 0x80c29790a112ba) (w 0x2ffc892896112aa 0x447c87385331172 0x1bec4b24a8192de 0x26b428c8ea5224f)))) (q (q (q (w 0x9e413f8cff058e 0x2a0488f90e712a6 0x2372540c96f0e92 0x25ac25e8eff1636) (w 0x256c29988b912aa 0x14bc850895d1786 0x258488f896f21ce 0x428c3374cffa24a)) (q (w 0x19be2cb85872202 0x8cc4b2862d1cfd 0x32043e18d5b0506 0x23ec428877d0b96) (w 0x20ac01b812700be 0x113c6798c8b1972 0x33fc33788dd1ec6 0x2ffc5408e710ac2))) (q (q (w 0x1d24383895712a6 0x25745e1895b12c6 0x22e4101852f2142 0x25bc88f90e70a66) (w 0x24cc892896112aa 0x107c10d88968cdf 0x2dac23188110b36 0x256c5e18e390c6e)) (q (w 0x24cc2978fb51ea2 0x42844b1895d0ba2 0x42744b585331172 0x1c1c1d78e710ac2) (w 0x447c87384e72202 0x1d243378a45070e 0x447c873912312de 0x176c227466f92de)))))) (q (q (q (q (q (w 0x78c297895b097a 0x397445c896b0ade 0x25741dc85330c22 0x23ec2d190a112c6) (w 0x3c944b087491956 0x19bc6b3910109ce 0x176e4b7911f21ce 0x12f42ee8a971251)) (q (w 0x7cc35a896b12a6 0x1a1c73f461192aa 0x175c0b884b121d6 0x2144420819518d2) (w 0x20bc4158a870f6e 0x23747b1856f089e 0x22e431386110722 0x14bc2998aeb12b6))) (q (q (w 0x2574850896312ae 0xd5c23585a3186e 0x7cc6b3910109ce 0x32ac47d85db12aa) (w 0x19bc79289610e92 0x5c64b7911f21ce 0x18a425e8a7f21d5 0x1e9c40a84408bb7)) (q (w 0x12fc60790528c23 0x10ee21d8cd08cdf 0x254a17dc21b05f5 0x7a46a64687a24e) (w 0x44444af496f8982 0x259253fc52b0a6e 0x189c7464a819f6a 0x211a53fc11f14fe)))) (q (q (q (w 0xbd45ab4c0f8ada 0x182c24190fc96af 0x257a668c2410c12 0x286c4ae85251f32) (w 0x3f9c4b18a7f12c2 0x25aa679c1710eaa 0x33ce6798cff935e 0x3f9c5e18d8302e1)) (q (w 0x39fa77fc4370eaa 0x39fe87f8851045a 0x2e0c533896b1056 0x111c02b815502a6) (w 0x18b477f88111082 0x25840b8856d12c6 0x1d547f38bc314fe 0x14cc45c4153886e))) (q (q (w 0x2e1c4af815302ab 0x1d547f389630c5a 0x7841ab90d482a7 0x2c541ec83d311ba) (w 0x1c3c47d8aad0762 0x26bc7ec85ab12d6 0x258c0b8852512be 0x2e1e2d187551fce)) (q (w 0x2e1c4ae81531501 0x1d5453f896119e6 0x54c25e8cfe82a7 0x24cc4b68a7f12c2) (w 0x19dc31485f882a7 0x1d5488187048bf3 0x54e4b6815312b6 0x29fe37c908f12c9))))) (q (q (q (q (w 0x24ca540c96d0eaa 0x2a044af4b8785ba 0x33ce62a8de29503 0x31f206fc0df06a5) (w 0x1f748804c7d8b96 0x1ab46ad8c6d0c8e 0x31b629589610eaa 0x254c03084bf1a91)) (q (w 0x2f0c17d862d112e 0x3e8c4b1895d12b6 0x3f9c33085250a5e 0x54c0f6893305ee) (w 0x23ec29589610eaa 0x2a04636896518fa 0x30fc8044cff92da 0x25b467f8154987f))) (q (q (w 0x86461f4cff9502 0x2a04299896c987f 0x3bfe55689329a93 0x230435387410e1e) (w 0x78410d88970986 0x25ac3aa8b0b07aa 0x5c42b682cd19fe 0x14ac4b0852512ba)) (q (w 0x225e5c3896d1502 0x225e44b83ab1dfd 0x230686588411705 0x15b40f6852f12b6) (w 0x2e5c4b1895d11f6 0x225c4998fe70a4a 0x33fc4b58d491172 0x5c4540852b12c2)))) (q (q (q (w 0x55244bc96d0eaa 0x2f0c4ad84bd1636 0x39fa0aacfe70a5e 0x113c645882b00ae) (w 0x2594299862d1172 0x2f0c0aa896b18da 0x3f9c297896312b6 0x25842ba875502a6)) (q (w 0x257444b88dd0a56 0x24cc4b681710a4a 0x1d5453f895e82a7 0xbc20a9c96d02a6) (w 0x3820aac2e518ea 0x1a340c940e1860a 0x254a44bd01b05e3 0x3742af48dd8dee))) (q (q (w 0x12ae2558ab691f7 0x17c4b2c05b175d 0x16862d085de94ff 0x18d61e8863503b5) (w 0x383a540ca551725 0x23744b64ab78eb2 0x5563b1815491bb 0x407a254c9190951)) (q (w 0x1d3c2544b878e9e 0x2e5e3f5891e8953 0x33a25e1c5b921b1 0x3072359c6b30b8e) (w 0x18fc63c43ed87da 0x58e0b1851e983b 0x10fc223803b07f5 0x31d60388cca98db)))))))) (q (q (q (q (q (q (q (w 0x31e62f686451db9 0x2aea665c7590dc5 0x60c6514cff8b4e 0x3dfc7b981d68307) (w 0x8240a280a119aa 0x328e2c2900283af 0x38da4b2c9651669 0x2c2c5f14d498402)) (q (w 0x38e2171c2e305de 0x101c68942ef8e1a 0x124e2498aba97c7 0x254c37b852512d9) (w 0xf141d18ef49c6f 0x39fe1018d1b1dee 0x2cba6c8c74b1b21 0x1c1c3a18e71058e))) (q (q (w 0x3bd62588cfa858f 0x2c277fc74b058d 0xd3c83d42c5858a 0x3d8e28c87469ea3) (w 0x18dc3638b4510c9 0x19147db4b458cee 0x12142054f738bda 0x2a1c5fb44858056)) (q (w 0x267e07a899e9eff 0x3e661a2829520f5 0x23a2606cc0d02b5 0x3e8e4af88c701e2) (w 0x10ce21984a31ad9 0x128e092812b1855 0x2ebe092812b175d 0xf8a279c4f30e21)))) (q (q (q (w 0x217a1f1c60b18a2 0xf8c12387118666 0x217e2778b5287c7 0x2d4e08381170e21) (w 0x30ae4628c2d118d 0x7be45281ef1211 0x23a26b6d01b0c0d 0x277c4af89ff107e)) (q (w 0x28cc41f88f49fb3 0x27f24b6c9ed12da 0x1c02801c9ed185a 0x2aea709c3ef1c26) (w 0xf0438f82ad08de 0x11be5888cf7078a 0x8541c187651e59 0x402634e90e29e5b))) (q (q (w 0x1a2c0c98d792209 0x187c12b8bec8327 0x8fc4958e0d11c6 0x3fba6bcc64b0bda) (w 0x42ba80fc6e50e1e 0xc0c199507b827a 0x423e1928247063e 0x17642ee85651d89)) (q (w 0x368455d4ec39d86 0x1f0c1ee8bf69d8b 0x1d34163509d80b6 0x13fa851c58f2143) (w 0x191453d4cc99992 0x60e182818294f7 0x137a604c2171811 0x1d3c81544df8b1e))))) (q (q (q (q (w 0x412e2cb904aa057 0x110a525c58f1495 0x173452144438c72 0x9263b182489487) (w 0x3e027f2c68b1fc9 0x86c1714415882a 0x3e060f6907085c7 0x1dfa0d5c2090355)) (q (w 0x804337477f866e 0x2d3631d8b4c8cdf 0x3b5a4b7c06112dd 0xcac7af4ed799e2) (w 0x2b8e07c8ae29ebf 0x11ba838c3312169 0x18cc4c0446f99e2 0x13e459e4cf192ee))) (q (q (w 0xa9459d50af86ca 0x2f7484250b5916a 0x17b46ed823f1d3e 0x19a633490cca10b) (w 0x42aa866c3fd05e1 0xb4a855c7570e1a 0xae430f42d386d2 0x389a86cc6e50ce6)) (q (w 0x18ec4894e278eb6 0x2438850e39206 0x43f60bd817721cf 0x17b47b5823f1fa1) (w 0xa436a82729fa3 0x8fc7e88d790c12 0x1b5684285ed1ed6 0x42826bcc54f0e35)))) (q (q (q (w 0x30b44f150858b72 0x4c47c850a193e6 0x3c5a87fc15f02ba 0x341c6ec44b98972) (w 0x43fc02f805b1746 0x15b41018b3508ae 0x3c1278bc56b0ac6 0x17c02d87811f22)) (q (w 0xa6c0194f05a1fe 0x11ec23c8b3b0362 0x440e1968312a203 0x441632183ff0c15) (w 0x190e2f686431525 0xf52549c1130649 0x1f3a888c3810ed6 0xe4470c511f94fe))) (q (q (w 0x1da432f8704a247 0x406617a90188cbf 0x44962e2820720b5 0x1a22893c6fb1441) (w 0x44a607c8ad795ae 0x18420f8c0502b5 0x44b61958b7ca257 0x3962897c22d17c9)) (q (w 0x14ac3a989511f6a 0x92c56783248ea7 0x157a567d11107b6 0x9aa72cc17b0b02) (w 0x444611f8e9f155a 0x26a44e4868f1489 0x33ca347c2f70eb2 0x2cea4e4c7510d5a)))))) (q (q (q (q (q (w 0x37bc30484850476 0x340a679c5ed216a 0x7b467e4d038eb2 0xff41508606a16b) (w 0x41ee107907a8543 0x28ca898ce7b1465 0x307c4ff8e7b0a66 0x44d62ca8d2ca267)) (q (w 0xc841ab822d0bf5 0x2b3a2fdc677063e 0x2b3e10f83810ed6 0x2e126cecf911b39) (w 0x16a42d284571936 0x7c42ef45a59e12 0x1b3a5c2c4c30b53 0x21ec54a85d51f62))) (q (q (w 0x336a2eac87910d2 0x38dc4ae4f098406 0xf7427e4e378ada 0xb9e17982e69f63) (w 0x257a179cf9f1265 0x1f4a179c2f30a56 0x11f4306493387ba 0x396e0f98e5a92bf)) (q (w 0x3f7a7cfc45f09f5 0x29fc3be8ed72242 0x37640ae80e900b6 0x210440087ab14aa) (w 0x3f7e1988b831096 0xbcc4b08e3702e1 0x247648e8ee09c6f 0x43560fe836b21a9)))) (q (q (q (w 0x7f41b585751ffd 0x16ac53c8e249fff 0x44862998b749c4b 0x3bda89bc8410971) (w 0x2e8c3e782d1073e 0x200433f90ef1fbe 0x210452a8cf71096 0x2ff467bc2031706)) (q (w 0x25746e5896b12a6 0x259c5ba85251c6e 0x22e44ad817112ae 0x54c4aa82f312c2) (w 0x23044ae49538dfe 0x80c0b885251c6e 0x54c4aa82f312c2 0x22e44ad8b750dfe))) (q (q (w 0x44844a985ed12c6 0x5c63a88fb482a7 0x44da0a9c1531f51 0x174c3c742f39012) (w 0x3c2c3c08a7f083a 0x54e0a98686883b 0x54e0a9852f16e9 0x34f22e9c5a31ab5)) (q (w 0x22e625e86878aea 0x186e28f861b0e8d 0x57c0ae812b1f21 0x32c422b8b3514fe) (w 0x254e65784b91dea 0x1dea237c46f0bbd 0x367c78b4955873e 0x256e3ac900492af))))) (q (q (q (q (w 0x43c24a9c1ed12a5 0xec4521495d8d3a 0x11412e4961827e 0x122626a848892c7) (w 0xbba4b3c1311fe9 0x54c46e42ef88c6 0x129e2538f0082a7 0x237647980f311a5)) (q (w 0x382a4b5cc53052d 0x2fc23f84e1093a 0x11fe0508067018e 0x12761818105063d) (w 0x3e52498c93102a5 0x3f47044b758b7a 0xa5e14b815298a7 0x34f62bf87091f81))) (q (q (w 0xc4a704ce9f02a5 0xef607e8363077a 0x382e2bf858b13f1 0x27e271bc38302a5) (w 0x34922d9c5b30b7a 0x10c431245bd8216 0x17b431f8dda9a4b 0x376e38687428c7f)) (q (w 0x380e62c8e030649 0x3dba74fc56f13dd 0x2c2a171cb0b05c6 0x370e10481a11b86) (w 0xcc41018b7118d1 0xeb61d68b0a96e3 0x32d2780c33d0eb9 0x19dc3654cb58b8e)))) (q (q (q (w 0x25344a28951097a 0x2b562b68ad48d97 0xbba78bcbd31279 0x4243884f918b82) (w 0xbd41394f958232 0x3abe07c8eae9f53 0x32e27e0c5cb1fa9 0xcb45834fd583da)) (q (w 0x97615f825c9fbf 0x3c5a15fc0f91051 0x19946fb465f8cbe 0x197e32f89d9129a) (w 0x28ba2dac5b51cb1 0xfe272cc65f0dee 0x15e458643f988ea 0xc9223acc5306de))) (q (q (w 0xe0c6718a77192a 0x2c3672c89868707 0x2902352c4870d49 0x2e6c4684c538cea) (w 0x3e43c348d182a6 0x19d41f589388f0f 0x2e6e2d384569273 0x235a64ac33b1611)) (q (w 0x90c5494e59a266 0x15b42ba88e69e2f 0x448637a89f29feb 0x25fc673875517fd) (w 0x1d5467351378612 0x9cc36b866ca273 0x120c49590f5089a 0x193c81886090a1a))))))) (q (q (q (q (q (q (w 0x401a336cce70bda 0x150c45d46d78c1e 0x33242b6833712fa 0xfac2868979062e) (w 0x25f2286c36501c6 0x25e418b856d1f42 0x6b218bc15301c6 0x15d41a388df0412)) (q (w 0x2264740835311fa 0x378c7f78f8118ae 0x44dc1018bb3097a 0x141c45d897712fa) (w 0xc5c29e853b0a6e 0x37bc59888b5090e 0xd9436b89870a1a 0x17b432780e31316))) (q (q (w 0x44e44b88ce712f6 0x54c11d822d0be2 0x43d218bc66d047e 0x19b411f8317106e) (w 0x1004351431792f6 0x19042f690310c12 0x33cc41f88de8a0f 0x25c47e8815317fa)) (q (w 0x17a42f28cd1062e 0x262c32085ed0ed6 0x25e4295853f2126 0x25f42a188bb0a6e) (w 0x17b46e58ce7126a 0x17965d689708a1b 0x33ca2f4c5ed1b95 0x360c24088411d22)))) (q (q (q (w 0x3f442b683eb0816 0x784679466d8c82 0x2cc433a848714ae 0xd9446f866d1bde) (w 0x3f4425e81531606 0x14cc2a2831712ee 0x3344286898b0ada 0x261c32085ed2126)) (q (w 0x1b5e4b889790bd2 0x17b47b58e3d1fa1 0x2eb445d48378c82 0x262c4b886d71607) (w 0x334441b81530a1a 0x339c32085ed0bd2 0x339c3aa909312f2 0x2cc63aa8fe68daf))) (q (q (w 0x42225fed0db0789 0x2bdc43884ed218a 0x2ff416682d71132 0x295c2b0857511be) (w 0x23ec74044ed94f6 0x181c6b685090a0a 0x2ffc1b284ed0cea 0x1a9c849898b02a6)) (q (w 0x22ec59889710406 0x418429283170a7a 0x17b46f187350e6e 0x33844c384bd0c82) (w 0x1b5c29d89770a1a 0x1824151850689db 0x3f2c276823f1cae 0x19042f6831719c2))))) (q (q (q (q (w 0x339c36b85252126 0x13b62b68978862f 0x293a18bc3171269 0x13cc007450586b2) (w 0x141e2438dee89e7 0x14265188bad13d5 0x234a286c49f09c1 0x171482d45098a12)) (q (w 0x1cd629589428daf 0x282a202c4050011 0x2f2c77b47538ea6 0x14f427648fb866e) (w 0x25ec47e81491c4a 0x4e651481388293 0x25e42d18a791ae5 0x10cc30a853b0e8e))) (q (q (w 0x2fec80f8e890de2 0x80c18180db01a2 0x52409c88bb0296 0x104c028851d12f6) (w 0x1c143aa897100fa 0x2e2c28940518c9e 0xbfc06f80ba81b7 0x1d1c6ac86150502)) (q (w 0x407c74480db0b46 0x112c138826f0526 0x104c4bc85470ada 0x25f445d820312f6) (w 0x407c74940bb92e2 0x168c08d8fc904f2 0x12f486a877711be 0x80c05d853b12ee)))) (q (q (q (w 0x104c18b897f1176 0x1c143aa897100fa 0x262c4c380510c9e 0x25e2028c97b12fa) (w 0x151405dc9771042 0x36e18b897f0a7a 0x2ee29785250175 0x104c05d80db00a1)) (q (w 0x25fc4c3897d1316 0x14ec4bb4051862e 0x15b43bb8979097a 0x23f471285ab03e6) (w 0x1c143aa897100a2 0x104c05d897b0c9e 0x25fc4c3897d1316 0x95c73e4051862e))) (q (q (w 0x3f240dc897881b7 0x38ba09cc97d1b2a 0x4e451f8e4b0dda 0x36c0c68bed1f92) (w 0x22ec0798e8e8293 0x14ec2a28a9d12f2 0x435438f8977110e 0x52463d88df0aea)) (q (w 0x262c18b897f0cee 0x1d544b8898712fa 0x1440a4c64f0e0a 0x41e45c6833280a3) (w 0x15147ab8a408297 0x6e633b884712ee 0xa4e1b282031b15 0x25c4219c7551f69)))))) (q (q (q (q (q (w 0x14ec45d89770526 0x25fc0dc89790a7a 0xe9a0dcc153062e 0x3e044168d4305a2) (w 0x3c5420e42938406 0x34ea1d3c0f501ce 0x56414987a314aa 0x2cd422b87f3074e)) (q (w 0x2ffc1b28203082a 0x18dc25e843312e2 0x14ec45d897b12ee 0x15c44bc853d0a4a) (w 0x54c0dc856d0aca 0x19dc4c188bf00a2 0x25f44c5831712fe 0x20446464051930e))) (q (q (w 0x17c1f980f52236 0x34ec50241b98c6e 0x200452a8807078a 0x1fbc2d2884b1082) (w 0x4bc0dc87751e16 0x14944bd81290266 0x2eb45ff820312f2 0xd9433b8983117e)) (q (w 0x25ea094c97102a6 0x14f4299897908ca 0xfac2c98ebe825f 0x407c3a389731b66) (w 0x9e47e586bb076a 0x151c61e811b1f92 0x52420980bb12f6 0x237c09788bb0252)))) (q (q (q (w 0x193c21b863721aa 0x25f44c3831712fe 0x2ee4b880511316 0x2dc38f8ba11d1d) (w 0x168c6ac813918f6 0x8f41f2830314b6 0x1f4215844b04de 0x30f410181530292)) (q (w 0x25ec45d856d175a 0x14ec297854512f2 0x19dc32780bb12ee 0x25f44c5831712fe) (w 0x37dc4b88051130e 0x2f6a028d0510c9e 0x96c60f8f570cee 0x25ec87a863707de))) (q (q (w 0x150c295902912f2 0x25fc02885d10a6e 0x13fa028c987062e 0x57a03ecf57178e) (w 0x14449a40bb9836 0x2ba4444871880a3 0xda43ea412997ee 0x4a633b8128825f)) (q (w 0x4ce4738c2d11d1 0x4e621685c90a3d 0x43e20a4c56d1181 0x14bc4e741b98056) (w 0x146670805084b7 0x9e66e586ad18a9 0x27a2149c7691bc1 0x273218bc5870b2e))))) (q (q (q (q (w 0x188a1d3c9dd1b7a 0x24fa1f9c6af085a 0x1bf402844158a4a 0x11962aa81a6883b) (w 0x4a607c83650251 0x1eac5938a9512ad 0x22fc437886710da 0x49c88f44ed8406)) (q (w 0xf0c6ec815f073e 0xd641b088010f56 0x22fc3668bfd10de 0x1b1a289c203097a) (w 0xfbc31b8ae709da 0x40c22aac203097a 0x212c1f5878d225e 0x4b44b745a595ce))) (q (q (w 0x263401484688b57 0x17b43828fd11ed6 0x42c19144698c82 0xb7413546158606) (w 0x46c6c346af84ae 0x3944701477782a6 0x17b430490310802 0x6c40e481ae8fab)) (q (w 0x2b02049c5930126 0x1e8c3d48a550ffe 0x334441b41c986d2 0x3b223f7c64f0bda) (w 0x27c23f9c0510dfa 0x150c4634821883a 0x20b602888210dfa 0x33841e282d713f5)))) (q (q (q (w 0x81474c884b1002 0x20de1b280510656 0x27cc433c5ed19a1 0x21b638986c3108e) (w 0x3f8c679866d0a0d 0x211c43689f30bda 0x1c4c27b8fd90c9e 0x1441958b0701c6)) (q (w 0x15b44ca815306ca 0x338410b89fb097a 0xcac7ec88371146 0x1c4c27b805102a6) (w 0x3e4a283c9950ada 0x8b447488a30836 0x18dc6cd90d517d6 0x27ec3f789f30cee))) (q (q (w 0x2b7c2b6871309ee 0x338432787050dfe 0x10744ca8adf0a0e 0x20b421987f30dfe) (w 0x414461145078a8a 0x141e0288b6d0a0e 0x230c4238ce111a5 0x13dc29784691196)) (q (w 0x14ac46487f30ada 0x235a2a2c5070a66 0x193c299854515d6 0x36c1c845458a0e) (w 0x1c1c163872f0a32 0x22c4336c64f0e92 0x1fcc2b688d70ade 0x2322416c5070ac2))))))))) (q (q (q (q (q (q (q (q (w 0x20b6283882d0a56 0x230a41bc52b0a0d 0x232c423886d8a5e 0x234c27d83eb2062) (w 0x2c8c11685cb1ab6 0x1e3454e83c10622 0x232444588871002 0x20b41958365106e)) (q (w 0x1fcc283854502a6 0x20b41b2871b00a2 0x388a460c54502a6 0x379446548c786ca) (w 0x21b24abc6750cee 0x13ec28387f307de 0x255c7ad8887153a 0x231c3c68311045a))) (q (q (w 0x23041cc89c911a6 0x1443f9832b06ca 0x20b432788371192 0x8a2436c54502a6) (w 0x182424186a30506 0x21b446585ed2062 0x231c3c68311045a 0xe641cf839b1392)) (q (w 0x3fc41b88c91182 0x193c3898365160e 0x15140a9832b0fe6 0x8a641688cf00a2) (w 0x2f7414090c70c3d 0x417479085de906f 0x171c80e486d9162 0x12f4436866d1db2)))) (q (q (q (w 0xcac3f9852f1186 0x20b4028854502a6 0x8a446b852b1192 0x300446945458a0e) (w 0x193c11488d70a8a 0x22f2114c5070a66 0x141c29982290866 0x141e0a087108453)) (q (w 0x22da2a2cc4f00a1 0x3d143f147f38452 0x1d7c01647e39556 0x20b669581b0805b) (w 0x3a02436c2992081 0x40c245bc6bb1fd6 0xc7c0a94827904e 0x8a611485449183))) (q (q (w 0x19dc52a8bab19b9 0x14cc3f948c78ada 0x165c52f42298452 0x233e3a482c68fe7) (w 0x76a4abc1fd163d 0x1cf20edc0a7076a 0x5dc0ed8c9f17da 0x22464f473d820e)) (q (w 0x36620d3c1db034e 0x10c43114973826a 0x26541b588e8931b 0x281600690e693d3) (w 0x16062c68c5d0b02 0x2e4a2c6c00f1409 0x10fa309c6770c26 0x219440884b3092e))))) (q (q (q (q (w 0x28a62b68cf6940b 0x293e4a686371289 0x209a52dc12d1d81 0x151a413c6410bda) (w 0x1904114814f1d1a 0x297c29f80bc94bf 0x11a44a14a5f80a2 0x54c52f852b0a5e)) (q (w 0x29e6828873494bf 0x1c447e4823d0835 0x106e652892116a6 0x9c420980571761) (w 0x193c12b80db05be 0x2bde7bf8da69583 0x7ac5608fc901c6 0x193c20d8909025a))) (q (q (w 0x14419883ef02a6 0x3ebc45286770c6e 0x8a429789cf140e 0x221447589430a56) (w 0x29e43a98ce1140e 0x273c4f089971402 0x297c114852b0a5e 0x3a32410c8210837)) (q (w 0x107452fc9410c9e 0x9e220dc41b1042 0x14ac4ca48218732 0x171c5974a79932e) (w 0x149405e4ac18d72 0x2f620d853700a2 0x3a1c1c588b70a81 0x106e382832518be)))) (q (q (q (w 0x250a45bcdf70179 0x251245bc8b70c9e 0x2c7e3b58ce71f6a 0x38c6ee912b1129) (w 0x236c1c08acf0496 0x189c08f83ef129a 0xa4c7da8b1f0e0a 0x2f445b876b19ce)) (q (w 0x144114813502a6 0x14fc3b58fb5127a 0x14dc49f80bd116e 0x22dc05e876b1f6a) (w 0x1dac7da89468497 0x23e244ac8b7017a 0x78c3d58c0d10ee 0x15e45548bef105e))) (q (q (w 0x4d4125889501e6 0x47c29f822900a2 0x339c7da8c870ea6 0x22dc0a980bd0ed6) (w 0x1dac2958fb51282 0x184a05ec0bd116e 0x1c143af89510ada 0xfbc149894d017a)) (q (w 0x38c7ea88f883c7 0xb41c18cbb0ac2 0xa4c05e822900a2 0x149449f811f02a6) (w 0x236c58a8910805b 0x168c0f081ed0402 0x254450d81491636 0xfbc0f18703005a)))))) (q (q (q (q (q (w 0x44e449f8945149e 0x25044a68525097a 0x54c14980bd0452 0xb602886fd0866) (w 0x28a20f1ceb71155 0x139c7a7424b917e 0x1d24560838f1a62 0x149449f824b12a2)) (q (w 0x54c4a08949129a 0xb41148b81017a 0x24dc20e829380a2 0x191c4e44613805a) (w 0x2722309c0bd0c26 0x1c0e05e86130c9e 0x378c1f482591319 0x3b742a3475f8c9e))) (q (q (w 0x54a3b5c11b16a6 0x1aec7e4441b8836 0x244a45bc76b112b 0x241448b890f0496) (w 0x9c41668c250742 0x3a5c09181450086 0x151c3a482030e6e 0x2254071811b16a6)) (q (w 0x1b9437686eb0c2e 0x17440a78051116e 0x193c0a98705086e 0x8a405e87030c26) (w 0x41c3af85468087 0x8a40a7811b022e 0x185e05e85d102a6 0x27cc2d184bd21ad)))) (q (q (q (w 0x3d8c3a389fb13fe 0x9fc7528357071e 0x185c7e48bfb063e 0x10c6f186e50dda) (w 0x10dc05e82290406 0x184c3278153083a 0x1bb476e40438e06 0x26941c78f89063e)) (q (w 0x2f420d822d1b36 0x2684309864f02a6 0x265429289930e06 0x292213fc02d083a) (w 0x9fc30b86a71d6a 0x12f431b899316ee 0x26544d089990a4a 0x10dc05e86ff0086))) (q (q (w 0x193c382841d005a 0x2d6a021c7030c26 0x8a40a785ed116e 0x54c21b80bd0ba2) (w 0x225638186130c9e 0x67c11b86bd1f0d 0xe3c398831d1efa 0x292433a8677134a)) (q (w 0x2ddc37286ed0d4e 0x9fc4c9876b0c2e 0x266429284bd0c6e 0x10c19889951342) (w 0x184c3278703112a 0x8a40a78051083a 0x10dc05e85d102a6 0x366c4d24043805a))))) (q (q (q (q (w 0x106c18f822d1cba 0x2f437687390c2e 0x193c3828043031a 0x149423489991326) (w 0x10744ca843702a6 0x378a0cfc02d1342 0x8a40a7819f116e 0x54c21b80bd0ba2)) (q (w 0x193c38287510c9e 0x242c4e08912833f 0xed45ca8a5b122e 0xf0402b87f90ff6) (w 0xaec1ab838f04e2 0x1bb47e4831f04ae 0x1ce45ad8de30c2e 0x67c198820302e2))) (q (q (w 0x8a4028864f0e0a 0xe6421b80bd02a6 0xa4c49b41718086 0x17440a785470a22) (w 0x8a40b88437017a 0x1494627419f805a 0x67e0288171033e 0x1f7409682cd0729)) (q (w 0x34a47a788f9049a 0x14642e085c70b96 0x24dc10186fd1282 0x5c45c080430732) (w 0x191c028802d0452 0x2f46ad86ad0ea2 0x174c2ec4043833e 0x25142278a871082)))) (q (q (q (w 0x8a40168c170bd2 0x2f402188db0ade 0x5c62a28525127e 0x140c4a283eb0875) (w 0x2a1c434815f14ce 0x212c42088450f56 0x5c44a684bd1706 0x2f42b7802d182e)) (q (w 0x8a402188db01e6 0x5c62a28525127e 0x1c1411f87d50fdd 0x27ca0cfc64f02a6) (w 0x23a44ca89fb21aa 0x320c58d427f93fe 0x12f421b90d513de 0x285c12589e28527))) (q (q (w 0x2a7a149c293141e 0x1e544448b110102 0x17c53f8ae90ff2 0x19bc5338d83024e) (w 0xdac1798c931922 0x2d9446e856f07de 0x22fc1498a1313d6 0x1c1460b814f00a2)) (q (w 0x10740cf827f0a4a 0x5c43278aeb0452 0x2f4016804319c2 0x23cc478824a8103) (w 0x14404088e711ee 0x10740cf827f0a4a 0x5c43278aeb0452 0x2f4016804319c2))))))) (q (q (q (q (q (q (w 0x29cc44289a08103 0x20447089991326 0x10740cf827f0a4a 0x193c3828ce115d6) (w 0xb405e822902e2 0x22144c940818086 0x107413f89990a4a 0x238405e8713033e)) (q (w 0x2045c080430662 0x1b0c028802d0452 0x1c1437f8331150a 0x8a40408b810c9e) (w 0x2682021c051005a 0x204198804319c2 0xb61148051005a 0xb4021cdf51281))) (q (q (w 0x276429789fa8103 0x308c29789dc82e3 0x1074670817084ff 0x14944e64293805a) (w 0x38c52042bb8a76 0x1d7c35d8e5705e7 0x53c2a38a3f157a 0x1c4c0cf8bbf0ba2)) (q (w 0x8a40a982930d86 0x107415d89cb0ada 0x1f2a18fc0bd005a 0x407c4458f631002) (w 0xe2c38f86bb01b6 0x15b418f835717da 0x2efc4e583310406 0x53c02885471322)))) (q (q (q (w 0xaec05e85d10452 0x67c327802d083a 0x10cc14986c30e26 0x3f34451431f82a6) (w 0x95c06d84c30896 0x36e1ab8bed14ae 0x395c48380e31971 0x188c11b82bd193e)) (q (w 0x9644df86ab0856 0x36c51f8abd0e22 0x15b419882030cee 0x14bc4ef899513e6) (w 0x2f41148051063e 0xb420e82bb0c9e 0xa4c3618713033e 0x2f6206dc1530866))) (q (q (w 0x23a44f480f30cee 0xc7e7fa89df13e6 0x272c63f80f317b1 0x14bc4c888e5177e) (w 0x10cc06d8ff5063e 0x1c4c3618229033e 0x107415d80bd0526 0x2f620e8081005a)) (q (w 0xaec4e5852f13bd 0x2f4575827e81b7 0x193c040419f805a 0x2f413f8c2d033e) (w 0x107406d4081805a 0x10a016c02d0102 0x53c016830906fa 0x161c2c640438452))))) (q (q (q (q (w 0xd5c1b184e70266 0x359c16383991da2 0x2063a4802d0452 0x139c39785530b19) (w 0x176205ec7070e92 0xe44099856f1e42 0x1ae404085a3017a 0x144016832d0d76)) (q (w 0xeda040c2290406 0xd5c05e86a10b9a 0x30dc75c83991da2 0x2654101808116b6) (w 0x53c016830906fa 0x20636187490452 0x2f44de83571da1 0x2b0401682290b96))) (q (q (w 0x161c81e40bd8e92 0xd5c1b184e711ca 0x359c16383991da2 0x2b044c88203017a) (w 0x10c52880810a5e 0xdf406d82bb0d86 0x8a40a7802d0612 0x37c40b840438e92)) (q (w 0x53c184837d0086 0x27c2021c02d0452 0xdf438983a70a7e 0x8a40a7802d0612) (w 0x204295825a8103 0x29444a040438086 0x53c016830906fa 0xd8c87940818452)))) (q (q (q (w 0xaac15b8fd2817b 0x14dc78189de81b7 0xdf44f9804313e2 0x8a40a7802d0612) (w 0x10cc4a04171950e 0x27e484689fa833f 0x15842c1859118d2 0x27247ed89fa84b7)) (q (w 0x2504327825b1ce2 0x1ea454a87f91886 0xc4c80a87e115a2 0xd8c093813112e6) (w 0x22fc7d188e90efe 0x27dc0218051065a 0x27c410187070e92 0xdf404089950a6e))) (q (q (w 0x8a40a7802d0612 0xb1c2e7909484b7 0x14dc12d83190b2a 0x3f3a12dc7070e92) (w 0x1e8c812890712e6 0x17447b881711c16 0x96c4ef854701f2 0x1441968081132a)) (q (w 0xc241be8043086e 0x206114814f005a 0x19042f68ee51bdd 0x206849808082e3) (w 0x96e2c385970b19 0x226c07c84bd2225 0x8c2149c9931342 0xade02f8c4717ae)))))) (q (q (q (q (q (w 0xaee07c835915ad 0x139c3978f6711d5 0x1c1c3a4835706c6 0x250c528899715ae) (w 0x14ac02180511402 0x2043a48ac12126 0xc66016822901f2 0x172c47c866d11b1)) (q (w 0x38045338561058e 0x1f846ec8ae9025a 0x20477d86890f46 0xcb418c80f90e92) (w 0xfbc1148051005a 0x41ac6e5431f8086 0x2b0446c89130b0e 0x23ca1cac0810e92))) (q (q (w 0xe542e58d5b04b6 0x2a1c096884118d2 0x1cbc2b08a671926 0xc7c1ab836309ce) (w 0x1c1c028832d0406 0x3e404087491582 0xfbc18c802d0452 0x12542eb431f8086)) (q (w 0x18dc4078da50522 0x305c4d08f05097a 0x32ec2e58f7d1ab6 0x14419688bf0c1e) (w 0x2b040a7830906fa 0xc7c1f780810e92 0x20ac40a882f0f56 0x15845338a871082)))) (q (q (q (w 0xb411480f90632 0x4b46dd437d8086 0xedc21988f911b6 0x3fb46ad8d670d42) (w 0x424c04085250a56 0x1eac2738051065a 0xc642b08a67105e 0x10c016822901f2)) (q (w 0x1d24383872f06fa 0x3df4815825a86fb 0x2b04383872f06fa 0xdf618f80810e92) (w 0x299c47085610cd9 0x24dc3f08ae91c02 0xdf41ab90370d12 0x10c02883ef063e))) (q (q (w 0xb411480f90102 0x4b4853431f8632 0x172c1ab890b0d12 0x41cc163872f1332) (w 0x26a21bec0f90e0e 0x229c509894505f2 0x1ea454a905318d2 0x1ca434489990fc2)) (q (w 0x3e41968357206e 0x2f44cc43958ac2 0xe6465c890b1976 0x17044768d6703f2) (w 0xe542738a110b0e 0xc6418f837d0ac2 0x144016832d01f2 0x2b0484980430452))))) (q (q (q (q (w 0x27aa05ec0810e92 0x358454a8d5b18d2 0x1dfc189812d0fc2 0x24fc528899306c6) (w 0x158418b88d111ce 0x8a4028832d0612 0x27843a48ac10086 0x20429280bd0a56)) (q (w 0x19b449f4043805a 0x3584096877f11ce 0x10c83982c71326 0x14943a480bd13c2) (w 0x14401680810a56 0x3d415b40438452 0x2f61ac8b7c8103 0xade2c185910b19))) (q (q (w 0x43a40ae4317a0e6 0xc7e18284f28633 0x228a1bec5710d01 0x2f94592822d2032) (w 0x2a1c32f878d1082 0x3e47478995105e 0x277c4a0856d175a 0x1934114805113e2)) (q (w 0x9fc297853b0a7e 0x1bf401684370086 0xcb4584427f80a2 0xe56114802d00a2) (w 0x57c28184390bbd 0xcb43d48ae9152a 0x27741148051005a 0x3ea21d3c04304fe)))) (q (q (q (w 0x1844a888af0c9e 0x9fc4ee822900ae 0x40c4641441b8086 0x8b420d8c8b07d6) (w 0x1f8470a8be5134a 0xe544f7856f074e 0x10c028832d03f2 0xb411480f104fe)) (q (w 0xb4196883e874f 0x277a20dc22900a2 0x1d4c20d89e10a56 0x27c21d3c043074e) (w 0x106e1d385370a4a 0x106c021839513fd 0x3a021cac3a70a4a 0x2d6c2f683a7860a))) (q (q (w 0x1f3c5d18af68837 0x13b476a82d10576 0x18dc2aa8ae70cf6 0x9ca15dca31097a) (w 0x245c68087a5201e 0x414c02b812d115e 0x8b43d5815f02b2 0x3e45fb8adb105e)) (q (w 0x285c4a8864f1906 0xb4196827f13ba 0x80c021822900a2 0x1ab415d44398452) (w 0x80c04084390d4e 0x14419688bf134a 0x8a407c89dd1456 0x10c6418a17005a)))))))) (q (q (q (q (q (q (w 0x10cc4a842bb84fe 0x27bc15d84398086 0xf5a15dc5250086 0xec46408b0b10da) (w 0x10ee3aa86bb0b96 0x2aec1a882d10a25 0xd841ac832d117e 0x320420d828088d3)) (q (w 0x182468b823b09e2 0x3f2c63c86411bde 0x1a6c7f1441b8bda 0x8245de8c750502) (w 0x144c16682d7115e 0x245c680841b0cea 0x3f2c07c8123025a 0xcb483090bf12a2))) (q (q (w 0x28c41148051005a 0x28ac4f78b5b0d4e 0x17a413f85ed13ba 0x14940218439134a) (w 0x106e2e882bb0c82 0x3bd40d790fd122d 0x40c44138469090a 0xd5c2b085631256)) (q (w 0x1a246348e8b045a 0x1eac568884b17ca 0x418420d81590f46 0x17a4518895118f2) (w 0x1a9c21c89a50406 0x17c42f6864116b6 0x14944f780f90576 0xcb44ee8a2b11ee)))) (q (q (q (w 0x10c1148051005a 0x216414942bb84fe 0xfac00380290532 0x20347f181710d46) (w 0x2644021802d0452 0x5c632085ed04fe 0xa040f081431779 0x90411d82bf0e22)) (q (w 0xcb463c8171104e 0x1aec2b684f700a2 0x17b483090bf16b6 0x23fc2e8864104fe) (w 0xb41148bad0f3a 0xafe8378cda8527 0x24dc15f81ed0525 0x1b0c07c8051065a))) (q (q (w 0x8a45d68991097a 0x2ef2149c27f005a 0x209c11d8fef0b96 0x78435c90bf02e2) (w 0x190413f85ed16b6 0x1b0c27b89370ba2 0x5c42d28cda82e3 0xa4c091812d11fe)) (q (w 0x15b407c8051097a 0x8a45d6827f1322 0x372c4d04171805a 0x8a45d685ed02e2) (w 0x1e746ad4171805a 0x267419688bf12a6 0x20bc54388410f56 0x9fc5d6899114ce))))) (q (q (q (q (w 0x144114856d01f2 0x303c4d04293805a 0x23840b889990526 0xb41148bad1322) (w 0x264a0b8c2bb04fe 0x3fba149c1710a4a 0x3f8c34d8e81060a 0xa02182c5ed0da6)) (q (w 0xc14304823b074e 0x31e413f883d09e2 0x10c2f686410d76 0x18243698cd0860b) (w 0x12ac06143a78482 0xb5c2b088a10356 0x12f45fe829914ae 0x27ac28686a31ca2))) (q (q (w 0x19d44e586a70ba2 0x6ac4108b908357 0x12140148675074e 0x24ac81888270c12) (w 0x10c028832d0482 0x17b401683650406 0x8a413f8b5b0c82 0x6ac1828ce68357)) (q (w 0x5c463c852511ce 0x10545ad82bb0526 0xc420d5c39502e2 0xe9e1b283058fb6) (w 0x10560ae80e714fd 0x298c44587ab1bb2 0xe9c11787cf1746 0xe7c4e489eb0cee)))) (q (q (q (w 0xd9445f83990736 0x272c19682030102 0x8a4016827f13ce 0xfc194441b80a2) (w 0x115c59a87811746 0x1c6c2fb85651b3e 0x279c45f8b9106fa 0x3aec13f89cb0102)) (q (w 0xd941968b7d01ce 0x1fdc3f280510406 0x2e5459387f914aa 0x201c3ff8a950ff6) (w 0x2e421bec02d0452 0xcb475d837d0bea 0xd94114820300a2 0x193c20d437d805a))) (q (q (w 0x14944f1893f06fa 0xaec0b882930356 0x10cc4a24171872a 0x336465f88d88357) (w 0x5640af812d00c2 0x3d2a149c3b903c2 0x1a9c365437d8eaa 0xf5c3a28a4f059a)) (q (w 0x10c1d885cb04f2 0x324a13cc37d0eaa 0x9e447c812d03da 0x440c1ab829306fa) (w 0x20ac3d5878d10d2 0x15b41f78a67105e 0x144016832d01f2 0x6ae0d582290576)))))) (q (q (q (q (w 0x14940d58433127d 0x9e6219893c8357 0x10ea0d5c27f0356 0x19042f6802d0612) (w 0x7b415f42938416 0xa4c25e88f9025a 0xcb421988db129a 0x6ac5ad82bb00a2)) (q (w 0xa4e016822901f2 0xa4c49f8b191fcd 0x372c0d585250772 0x5c413c81ab0bda) (w 0x1cd20b8c39504fe 0x14944f041ab8866 0x8a4894805084f3 0xd94500827f139e))) (q (q (w 0x9e40218753005a 0x9e60d5852b132e 0xc2467982411255 0x17b413f8043005a) (w 0x3a0464042938c82 0x24ac06a80d30476 0x31e467982930e22 0x242410485cb1286)) (q (w 0x1fe445285611252 0x1a245688bb3160e 0x1aec29289e101f2 0xc246e58541140e) (w 0x17b41148051065a 0x9fc4e782790c82 0x6ac4cb836511d6 0x14ac0218753005a)))) (q (q (q (w 0x297c069c39502e2 0x3aec33a8ef281ab 0xc120b8c3651722 0x35b44138675045a) (w 0xe8448384eb13f2 0xe54474832d02e2 0xd9410186410bda 0x27c48308bad13be)) (q (w 0x10c06989ff01aa 0x6ae0288229005a 0x6ac0cfc19f1329 0x2c1488141ab81a6) (w 0x80c0cf42798e32 0x34c11480d513e2 0x1f3c53f815c81ab 0xe6c19380e70f56))) (q (w 0x9e4117888b073e 0xd941d38c5b1722 0x3544a08433132a 0x27cc67089fb0cee) (w 0x27344ff89f70356 0xb419688bf01a6 0x9fc021822900a2 0x5b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(11,10330428900450345598981),(14,1315106069726666765),(18,103366240837765),(19,139104396026044),(22,16711999574),(24,954875284611965093),(28,2150158270771006118231380328521732),(31,84627500849881825581146119),(44,84626873552489231146950663),(46,84627943571735745849860101),(50,21763099804354644795244548),(62,102767107283359983127404598),(64,30528070422134866594439173),(65,45199187740554295383354310704821764100),(72,65894057934701073666195510),(73,527424421231330254857652379796),(75,108313439240333),(76,70126146921143557438939268),(81,59848285179029953738506375),(87,113260906021007),(91,702645110458204181),(92,8191345248066774179987),(93,25692182676224067458203656),(94,19647332230746031970844692),(109,18777455051243149394418089102080794656),(110,12081062043),(111,1017931177758515355),(112,7748474768760792842387),(117,123615801299341883471872004),(128,207993875794555023565875363844),(143,1376313),(148,309519165702374330993159348249),(151,123617277219031559224901678),(153,1139528367697264668),(155,212945636025492529259076435972),(156,8523364151436311257238),(164,37783101282034714451451936),(165,4462657532085520261415322724122737),(166,1139534413736255647),(169,1474612),(170,1139543212245393585),(177,8191322758108935364761),(184,4706086072894101029534706254127136),(191,9224371956933029240979),(193,968376734893375635),(196,116010960257179),(200,96717496956336108350971925),(201,76473450461726246140805320),(211,4503160452175239148923871818842257),(218,84628312538155611974737940),(220,544753164003410268200985854085),(223,130869688240410236721250326),(228,84931650928313030515466272),(230,557121078272726585324201902213),(231,11363577186163292930073),(235,4503227306075627334214216531902599),(237,8191142586633432547473),(241,8855337954478413062225),(242,96716463925153882997776413),(247,8264852992934283845665),(277,32040297616812779986280454),(280,11363649243757330726917),(281,1315079681447600132),(282,1315106069726666756),(292,76473450466229845700911272),(293,20771479608897131068781455433684934681),(297,11953940565911115702276),(301,1139542661952815261),(302,126456656355462),(314,6247229765882245932744864742653958),(315,32038858770779428822024222),(318,1085494518890610857),(320,12483674284),(322,792374714829082662683344633876),(326,960734561463297070718536327172),(328,99136086627470547662479430),(331,106115557081140),(336,70126147164360480325681288),(338,8744747577974843482260),(343,86440004095051986280595478),(347,1139542661952872654),(351,2535541386516705564848573328310292),(352,113260906135695),(354,927846537203146886),(355,140754468716764),(361,96718677547953526489161745),(369,4462608014786180301107984052879496),(371,132503634845841),(375,1153053461439037659),(376,1085494519158907076),(377,671105071203450965),(381,9445818439364976550033),(382,139104395731125),(395,9335133492215490920641),(396,5679599636050728741299631847317526),(399,1017926779175133331),(407,83571004350517),(409,80273342496881),(420,57430950143215849929097358),(424,307042076661112988414421516332),(425,124258908332187),(440,307041168527758110209454997532),(442,77379665039883584414122000),(449,9335133490564881096852),(456,139100905914525),(457,7084410015749225414812),(468,106115691282591),(470,869299744127836317),(475,105565935476894),(478,210469454010731880316336865309),(494,14942245541958624911366),(495,262473514794756239832910438404),(497,594281345004146896828609216646),(498,109411205955716),(499,3006815),(500,124804368744580),(502,1531277205324800073),(504,1126036810940031166),(505,8892375605649576943782),(507,1531279404347588613),(508,33853944789817235360546820),(509,12027736550504854511622),(514,1031444175261311109),(516,1026937276964864197),(517,954875284611965060),(518,1026932878649892996),(519,1026937276696404100),(520,1026937276964839556),(522,65968618546274667738533336743011336213),(526,16711999575),(527,99136086640974748669124625),(528,1648378493358686254),(530,1044962122311262409),(535,8191322758109539254407),(538,1035941177416278150),(542,563009333223923780),(545,99136381775375726545518600),(551,102762421323924269040902169),(555,15053020595190753755202),(557,112709740839044),(559,1044961022799282245),(560,113809252466820),(562,41875225674209645930340890209701494924),(563,120406322233476),(566,12101532537847171063878),(567,34714589253346086510867337332210799097867137384480),(570,4612231000715235336221),(575,39881383628527908515178591336019402887),(578,116561655931021),(580,77380144817427818669801641),(585,2150158271677700482952799449350159),(587,13577312604388730724423),(589,8486484173537817460935),(590,103366240968851),(593,2150098845719631791801134525636612),(595,126457260597391),(596,139103590539457),(597,131402243891334),(604,12986944723789791436832),(610,277323052425788736680382013444),(611,9445818460806728720560),(623,9335137992517186986129),(626,1080987069898621072),(627,139104932700348),(629,120410818732189),(634,19647332235249631598346260),(640,27808430103906765410574356),(642,93090424349585392206782489),(643,8855405513423243591812),(644,623994323171112632275012427829),(646,8855513638850856059080),(684,1004404982089474194),(685,981902929958609095),(692,2535563671855448907461402672087084),(701,12839492374438441771036),(704,1080987620459790493),(710,131956026753228),(718,1135030266232471708),(719,1896074823731028036),(720,36573843403009610880581664),(724,12986944727638283116561),(725,2292169798806215334396043133657105),(727,12913148744694349021214),(729,1013432526067826774),(730,9224385467181551575197),(734,9298118379386046562428),(737,69219231389185426411004063),(746,7647087448024468304248801189298224),(749,2292179711394690934325854790557728),(752,869278299288141848),(753,41874982203579477561631076364007342216),(754,58033051464416524497231897),(759,15436906723),(764,13134644792563942072388),(765,448188096881079768412525994076),(776,10367430497531830239240),(778,959370086870974611),(780,4612172464368527114300),(781,619039843300095640392799936662),(786,8523413684433733386406),(789,1035953272043544681),(791,76472491059855291508211846),(794,4503172834296305397174594499199121),(799,1085494519158710445),(801,1040457422434017446),(815,136902150586440),(820,1711473423597674603),(823,240188175608732309326825422865),(824,1315079681447600149),(825,16845750444),(831,37783101241484723672686624),(833,1711436584655921197),(834,13429734148748914237484),(835,12987070831176628543513),(836,11363577188362450542617),(839,1085494519158808745),(847,1135039063399366828),(848,9335174029560946065580),(849,1135039063399170220),(850,1135037413527888044),(855,8560329687829772050596),(857,139104395911375),(859,9335137994716412027049),(864,1080995317645164718),(874,5111763977345377464978630971400361),(875,8080529676185585819798),(876,9445818464106941382829),(901,9445863491304504672416),(904,131951194325124),(910,1044961020786016365),(926,67102061430629964144861329),(937,138555176222816),(942,1693419987928686648),(947,136905372795105),(952,1751936540138848260),(953,67102393472023290916814995),(954,1769950938648330244),(955,959372834509135924),(956,62870636653085369849487502),(957,1751958533056086060),(958,1823994134176776196),(959,29318849450111458238210070),(960,1842008532686258180),(961,1117012568181407864),(962,18135953568264067204956180),(963,13909227868335211053081),(964,8560320698774472466596),(965,1927573629621936148),(966,3547445),(967,2109568691251538389290972765929480),(968,1319590975911280644),(971,3350797),(972,3350799),(973,3481873),(974,1004420927289032734),(975,1531277205727518788),(978,130856783405215),(980,3514649),(981,3547417),(984,3318043),(985,68725181423645),(986,3514653),(987,3547421),(988,3383583),(989,3514655),(990,3547423),(992,3252517),(994,3350821),(995,1139540463197888669),(996,30830043577577798159613956),(998,14352044320389790793794),(999,1783483730447679532),(1000,14794766178158820032578),(1001,1819512527466643500),(1004,18610672720312785016853349397329739785),(1006,9445818464106941358256),(1007,9335137996365679403184),(1009,1153027619626942609),(1010,3383607),(1013,3547447),(1014,67103315944335515105501319),(1016,9335169515514951745656),(1017,5131989433544352968066905574359180),(1018,527425932573040667241065750621),(1024,3547457),(1025,3252551),(1027,96718677692073663508422681),(1028,1878069770868924493),(1033,12138466567739165966416),(1034,3481929),(1035,3514697),(1036,14942340130748496445506),(1037,262472003637517751443241058334),(1038,39881383643390443131807643919503704200),(1039,3318109),(1041,1026900988382969956),(1042,13134563722822712729673),(1044,309514329408669435185888149524),(1046,4462669912998103529001676059066508),(1048,34155733486830477845659665),(1050,2515281262251981731506388558430236),(1051,574474002033265277804783894664),(1052,96718677547953526690521113),(1053,25691887528330433447272470),(1054,954843394345042004),(1055,562996686424023069),(1057,17281931566742120413765248071967703065),(1059,4612194980716792684617),(1060,864771401797632064),(1062,2292169807269323369093242760495140),(1063,711654512695975969),(1064,3481957),(1067,954849988058488855),(1070,1134987379439861884),(1071,1139534965237276850),(1073,33551602663459632861003820),(1075,76171182117839141103542405),(1076,3481969),(1077,963850593599782998),(1080,80273342496822),(1082,106692315812000538479468600),(1083,1153027619626934417),(1087,1035908187637710950),(1088,684627416702812184),(1089,7674552683927042113669),(1090,37783101282028116576018457),(1094,1008886589873487968),(1096,702640713217089569),(1099,72846304058987637320040653),(1102,1135012122142826652),(1114,138554573168781),(1116,106390084321065883868045337),(1119,67),(1120,103366039601204),(1123,8458212983751835395169163397570645),(1127,139104932839644),(1134,8855139800492855173141),(1137,623994626029937016361509421204),(1149,1967554682499624905647561659039764),(1152,6247705145133938882280969606701100),(1164,139103590424767),(1165,139104396042430),(1166,2535551293664313977727450777919519),(1167,11437274089914821238809),(1168,8523364128893101547655),(1169,1085494515534733448),(1170,1117003217701371920),(1171,11806208971939372064785),(1172,11806208974138932191257),(1173,70126147164364328548991125),(1174,1139516820744904857),(1175,37782510824072227158482973),(1176,132504104468532),(1177,2150145887743171632728846970822662),(1180,1044961014946766885),(1181,77380587633869427754893516),(1189,7932820615056929751176),(1191,8154415732221512163463),(1193,58491711151697928791387780509860093977),(1194,117571946960034927953240108),(1195,29319587432472646057697300),(1196,1031423831812767891),(1197,1085473624411054233),(1198,1139531665762648237),(1199,8560320689428623818916),(1200,7933032302931583688857),(1201,126455515504777),(1202,17614096554156082378927485722017472516),(1203,84627500849890621204365319),(1204,99136086640987943144570948),(1205,5213094309532466498054025662046344),(1206,76171477175644285463101496),(1207,2292169798806215334382848591446033),(1209,963857185367072791),(1210,36573843258877928788131872),(1218,15089914069593136472110),(1223,309519165702320285048851537928),(1231,14499438108649850052614),(1235,72845344589573134576918664),(1238,9445872498503692271774),(1239,16712081577),(1240,1080989263015518262),(1241,96717644530288698296041501),(1242,1080989268317249641),(1243,1026930674324283446),(1244,12986944727638752878617),(1245,8412670170691841892436),(1248,1878069771674361916),(1250,1116972980930379896),(1251,139104396026076),(1259,77378632022259989718745104),(1282,125732454690528032190963780),(1293,37783101282034715055530057),(1298,77380107761785892322017296),(1302,279803768724205352552310767636),(1306,96716463916146683877253149),(1307,1080990362527146038),(1308,5132068674705623946038599567777845),(1309,2892057),(1310,1961803823506102849459480448224586518935529353112981749766),(1312,563009333223923732),(1313,7933032301282316247190),(1314,12953575596),(1315,3416421),(1316,34156213174255431426113604),(1317,139103321989277),(1318,299615645240548861401681559577),(1321,10367349423391681855510),(1322,3416445),(1323,37782916796576829731733536),(1324,194072191795292),(1325,84627205701985442254233608),(1326,1080990367828877417),(1328,140754468831452),(1329,1711436585461653564),(1330,6678405983748827086872),(1331,12544240884268099248148),(1332,139104932954332),(1333,1961803823506102849459480448224586518935529353112981790726),(1334,9150310206077084893214),(1335,227799103182078234648912281620),(1336,959366236432547868),(1338,139104932823228),(1339,139102986444981),(1340,1121501866774675520),(1341,1040457422299537541),(1342,4868332964281059952614886513688712),(1343,14647043593583743614985),(1344,1878069771674361948),(1345,1153058957990305951),(1346,141295566651456),(1347,3416405),(1348,111527576292024697709862929),(1349,1873550777474744352),(1350,34155881083312061513474077),(1351,36572035423901214126088217),(1352,227799103071321209012989624332),(1353,846776246755074181),(1354,3514721),(1355,2892097),(1356,19647332235249631598247968),(1357,1878031834496139284),(1358,3449173),(1360,1531292598487195668),(1361,140754468831420),(1362,1139543209829376169),(1363,139103321948317),(1365,1153027620096704657),(1366,106115355779241),(1367,954869236693827668),(1368,9335065917328211648672),(1369,67101249760377172994998414),(1370,11806776492014082392096),(1371,1126032413497737409),(1372,9445872508951536042172),(1373,262470492037476332793191841836),(1374,103366241001619),(1375,117110606307475),(1376,1153060608331669711),(1377,9445818439365111021737),(1378,968384434159108228),(1379,77380587539282838114705577),(1380,16644243480),(1381,9445872513898734067869),(1382,36574175444404036694376480),(1384,3416373),(1385,9445872508949925167261),(1386,37782510914157413711216669),(1388,3136252768095167610900),(1390,110511187230806),(1391,84120693293128),(1392,2924885),(1393,1878047778421514265),(1394,19647258430257288647573536),(1395,29319845709414273399390228),(1396,3514709),(1397,16980582632),(1398,9297843613625530097688),(1399,8892375584755768656008),(1400,176479737282616),(1401,9335052421375286984858),(1402,139103322153148),(1404,1153060604975915181),(1405,72846562326919316090921136),(1406,8560158544446727987336),(1407,693275741587137331949891428374),(1408,77380587377135657128534169),(1409,45943793268270233488375861),(1411,4612100382582213353492),(1413,106115557081245),(1414,131954348261448),(1415,37782326334113491791937556),(1416,940931148534558564588303261728),(1417,1445688469493293076),(1418,1153043563350843549),(1419,99136086640974748803276808),(1420,1157562007659642944),(1422,117661971939383),(1424,37783101295547712826679369),(1425,711652310518341665),(1426,12987016787981905371153),(1427,3449161),(1428,257520848090832965900827885576),(1429,1531276106215890964),(1430,257520848090801439051752808456),(1431,140754468847838),(1432,136904567169193),(1433,954848886466486293),(1434,14610298737421724516418),(1435,139100905971886),(1436,72845455265533977341075592),(1437,5111711971772587458231506138464396),(1438,229256563753020),(1439,194072191664188),(1440,4612122918174146920480),(1441,309510700675734118446720516104),(1442,37783101322569309785497660),(1443,139104395731134),(1444,1878060425221546052),(1445,32644834507269867032854596),(1446,309521583996807479463403634756),(1447,1044962122512515238),(1448,12581147876616525348872),(1449,1080963426908545158),(1450,1589824000480419869),(1451,8560158537849054044293),(1452,1139531116677685405),(1454,9335097462319832735945),(1455,9335097462319832735908),(1456,1139534964633067667),(1457,231453372358724),(1459,66497856833787026402869393),(1460,563000536661000252),(1461,229254349103172),(1463,131407143190700),(1464,2292152473388247490218667104722969),(1465,240188780772618394743259725856),(1466,9445818456959310487712),(1468,25692182563632427506515976),(1469,1080989263283986486),(1470,19647332235249631598215188),(1471,15385724105081305604164),(1473,12987016787981905764384),(1474,12987016787981905420305),(1475,1139548160047956161),(1476,4612122919274463854624),(1478,66498779238544706425299091),(1479,176480005619772),(1480,37782916652445147639250976),(1481,1711436585461653596),(1482,3449113),(1483,15975173132047370936345),(1484,1531279404817883209),(1485,1010191112170186327141122588703),(1486,7139982645419444634745590923362336),(1487,1873612350461542432),(1489,14647012062339038109700),(1490,574473397570256365454703108116),(1491,37782326446708430479990809),(1492,563009333559468052),(1494,4612122914324849532953),(1495,14647012049144898576388),(1497,279796514173050885457527865361),(1498,34155733486841473699938324),(1499,633901471333153050184327233708),(1500,208923115102300),(1501,126039077015523863183728732),(1502,8191196629828961018006),(1503,8855464086055177527368),(1504,1017933926738911410),(1505,9335133491666540486862),(1506,4612100385330992422932),(1507,1026930671908069430),(1508,11806713380046446723104),(1510,1531305793096949828),(1511,229254349103124),(1512,4612100396326712680473),(1513,136905372475561),(1514,1711436585461260333),(1515,2531609),(1518,1040433780048076967),(1519,2924873),(1520,279807698323500492044639010848),(1521,8449599695888791535749),(1522,11363577185613537116185),(1523,1139510222534189209),(1524,1126026915805282482),(1525,34156139369260889183625233),(1526,103915996954781),(1527,27808430049848174638710804),(1528,36573843258877928318148633),(1529,10330793705214771929108),(1530,279804977834523939713378205728),(1531,1531279404348022804),(1532,7379400274594278998037),(1534,2292184664665230442980263334379552),(1535,105565196328985),(1537,139104932921537),(1538,2695449),(1539,900799097895395409),(1540,8117414155484079988869),(1541,10367362937489166041120),(1543,4612194980717128228937),(1544,240188175866946180767973277704),(1545,9335097462319832473764),(1546,186930197864468),(1547,864776896871931929),(1548,1265562078530797588),(1550,1085494519158989007),(1551,16912449623),(1552,1153039715060154527),(1553,16913186940),(1554,160950945523554989120541605908),(1555,12987070831177568067609),(1556,9445800424966467199136),(1557,1139528367697231896),(1558,16979255381),(1559,45640344274198570702413844),(1560,154487558414356),(1561,123314344747336099095494722),(1562,130856582103199),(1563,140754468847806),(1564,472918787079029052231194509337),(1565,702614874425565238),(1566,86867257270295),(1567,1153027619291373721),(1568,42041906555944420478323907749364359325),(1569,67297846542059583611342566561849425926),(1570,841874186793285181288087486549),(1571,84626873647068671813681157),(1572,1044962122310688903),(1573,9335065917328211574932),(1574,1878034033720860692),(1576,8560320698775009263749),(1577,1067421837338255380),(1579,37783101264017566357487648),(1580,124807187701924),(1581,1711436585125814325),(1583,124806717800596),(1584,1153058956312453295),(1585,77380144857962415681773744),(1586,67102393539577835217404049),(1587,137453853196399),(1588,106389641527147772022104089),(1589,72846082459336082153635976),(1590,6653437518339196800118881595760708),(1591,227806659411078104409348145160),(1592,954848893111279751),(1593,7047444454062500708488),(1594,62870636635070971340005509),(1595,74959156763273936035553305),(1597,1134992872366907446),(1598,1085485720649588893),(1599,9298059818841827450941),(1600,1153043562075881631),(1601,9298185943824139460677),(1602,103366241173637),(1604,309519165702428384634584989728),(1606,99136086640987943144554504),(1607,14942159953224739758086),(1610,4612231007312170688537),(1611,12987070831177568526416),(1612,140754468716734),(1613,123314603042287727034376258),(1614,12986944727639021322271),(1615,815247201609703581),(1616,633901772937315061547809603740),(1617,66196547657539709675143308),(1618,968373436358566035),(1619,9150454357554480742416),(1620,1531277205324406809),(1621,1153060607257723039),(1622,106115690315806),(1623,12986944727088862855199),(1624,84627943571735746252578835),(1625,1080994217999442092),(1626,1117015317564457080),(1627,77380587624848482054406264),(1628,227806658968459833280643145748),(1629,139102650900639),(1630,120410953269398),(1632,1153060609606656188),(1633,37782916828106975731023932),(1634,9150589481488032718968),(1635,139104194666711),(1637,8892393620597372362928),(1638,62871559003799854209179781),(1639,139103120662718),(1640,76171182117838041390588037),(1641,53199119357155448965939336),(1642,6383334645262242160775),(1643,12987016787981905797152),(1647,9150553421901131186296),(1649,139104060186812),(1650,2453374650066725551208452731874227051252883464),(1652,139104396099806),(1653,139104395968702),(1654,1139542110049312935),(1655,11437233557518913232918),(1656,1035937873579024438),(1658,1878056576125411405),(1660,8892393620598915989680),(1661,12986944721041146249247),(1662,36573843218329037118291988),(1663,17614238573113873849913672600012554271),(1665,8892375605649107067056),(1666,1153060608667033781),(1667,168797668150216573936684183442075429158916),(1668,86441664311034065799340054),(1669,154489504727096),(1670,8781695141208057897161),(1671,1085494518957662409),(1672,1080986520544739358),(1673,990910129817288852),(1674,122609975345182),(1675,108312969494662),(1676,881451090740431394915691765796),(1677,96718677547955176494858271),(1678,99135754568056224505602065),(1679,13134590744420476887108),(1680,623997346814183088106639982782),(1681,990910129816895557),(1682,69823804979442337566736519),(1683,4464621025926817800248),(1684,1085495069048881318),(1686,8117535783463230546077),(1687,36573843258876829008003104),(1689,4219248806174810695723536633364614),(1690,72845418376549429549342860),(1691,139104395952316),(1692,959376134184804486),(1693,1711436585125814331),(1694,1139543212245655771),(1695,130857119236286),(1696,999917329072046230),(1697,160950945671164970507236982804),(1698,9335169515514481582200),(1699,9335115471767049961629),(1700,84628386370167902683971601),(1701,132506050896044),(1702,2109568691251464602314677927723016),(1703,41209272787183186882486129329675902996),(1704,70126147101307335890870441),(1705,309521583554013555853260726297),(1706,4612122919272316141597),(1707,564567156877952006079993413780),(1710,1153054010657570975),(1711,160949132097887043033489416200),(1712,1004420928631373854),(1713,1004420927825969182),(1714,139104932954300),(1716,139104932995241),(1717,111225787599528250737033264),(1718,71335183677961896652873934),(1719,594281345077933879172640866501),(1720,240186059361313636029634420761),(1721,12987070831177568526368),(1722,12987070831177568362525),(1723,138000857333908),(1724,1711436584253612092),(1725,513182699754896265354874107342859243036680),(1726,240188780329855988082560630792),(1727,70126220933327874010955926),(1728,1134960438653132854),(1729,1878069770600489028),(1730,1080995317645164735),(1732,9445872508401847353550),(1733,309519165702428384634585186336),(1734,118211661054084),(1735,1153058959735111855),(1736,139104395894989),(1737,62870636662092569238446220),(1739,53198639737299335484866695),(1741,37783101282034714451451940),(1742,2069018730951779147328130038013958),(1743,871608923411475773052359835680),(1744,12987070831176427577376),(1745,1067478469435760772),(1748,107605171312670934074556420),(1749,136354877866071),(1750,12544240884268098854917),(1751,981886983952621719),(1752,12986944728737324933137),(1754,887312492832915590),(1755,9445872513900143747292),(1756,37782658519637950900740149),(1758,1139537711398584407),(1759,76171182104311845520310405),(1760,139104194404542),(1761,477902286114173899521553211533),(1762,15436415031),(1763,139102516682909),(1764,279807698175895011507852148768),(1766,8227810860160369786912),(1767,207266331328604),(1768,16644374583),(1769,62870636653085369849487496),(1770,7637744768020833730696),(1771,1139534415212847257),(1772,84628386334138555909193748),(1773,140752388317374),(1775,1878056576125411401),(1778,1062977070912282788),(1779,1535784654316535844),(1780,139104932995301),(1781,16712081637),(1782,5903665252851260727429),(1785,8265136760400524206236),(1787,16712007873),(1788,13577880095875534782568),(1789,1589839395522650204),(1790,66498779337642041645703302),(1791,96716463893624286150385689),(1792,12544222866020157857817),(1794,1535760462040702996),(1795,1153054010657718447),(1796,1031430430090666036),(1798,1031427680908943508),(1799,1153058959735447774),(1800,126459139768420),(1801,36573843421024009725747256),(1802,11363577191111296720925),(1803,1585388571379499040),(1804,9335178530960543547549),(1805,9445872513899807908013),(1806,1531292598890307652),(1807,9445818460804647592017),(1808,13023838211936606199833),(1809,237502900961340),(1811,8302034753246813757597),(1812,1080994217999245484),(1813,96717644530285399425548319),(1814,93091900179186579986096153),(1816,8191322758108935348359),(1817,9335137996365948010660),(1818,1884247),(1819,139101174472756),(1820,9445858997602965242062),(1821,11363487116369903132692),(1823,11363487114170745462804),(1824,1040457421494231175),(1825,126458870366263),(1826,968373436022988947),(1827,77380144857966262831538351),(1828,138553901154391),(1829,6678392464703473762332),(1830,1139534415481462938),(1831,8781695141207319584934),(1832,1135039063399170237),(1833,131957302001805),(1834,8892145892378008592529),(1836,16912449560),(1837,37782916796577929578946591),(1839,711647912471830561),(1840,123709488111775),(1841,15089819494550180372486),(1842,1693419987324641333),(1843,13872496541111801094197),(1844,62569032400989367489888392),(1845,139101174210713),(1846,1044962122311327951),(1847,67103020796430335752716433),(1849,8818336396986193051784),(1850,12986944728737324982289),(1851,15385147558008480768045),(1852,131957436235919),(1853,16912449657),(1855,29231426687488808817556849196952186265974580961305),(1857,1085494519158989001),(1858,1753209),(1860,12819202207),(1861,12987016787981436035104),(1862,16712007905),(1863,1531292599292960788),(1865,1126026915335233695),(1866,500954135271504590834185972977202096439313),(1867,619042261483807790925434208406),(1868,12986944727637813633041),(1869,1116958682111189017),(1870,623994626140793147029368209580),(1871,9298113844446847803421),(1872,1607840598483181641),(1873,1130524467044843668),(1875,62870599741582824055120008),(1876,5192923331761425220952177470046368),(1877,136353804124215),(1878,16644751480),(1879,37782510914146418796437529),(1880,2031830),(1881,1745049),(1885,37781330218940710730891296),(1886,77380144799411770892746909),(1887,1022438075987951764),(1889,479138343962291102634094280808997119688736),(1890,3925101313739088702876491449669232917922283552),(1891,117106042126360),(1892,136894969708568),(1893,9150292209824074612856),(1894,262463237744553761983627837444),(1895,1747451633954234372),(1896,25692072022796618007052313),(1897,1000348642941700096957031497748),(1898,111225344864159682557190192),(1899,8032775134194596046447699812532256),(1901,864795044384989340),(1902,8560329705974398263431),(1903,10201538584),(1904,106390084249006641368277023),(1905,8117526774614708363397),(1907,132506655170726),(1908,8707903660214080315556),(1909,1071984270166999175),(1910,8523395679382683246727),(1911,84626873547985631385362440),(1912,995412629462950021),(1914,12986944720490987782175),(1915,96717644530288698027540505),(1916,1711436585126027349),(1917,15384967396431199903769),(1918,15384967399180247408665),(1919,139104395968732),(1920,13872496541111801094169),(1922,8296198800007900205062366265868313),(1923,1711436585126060123),(1924,106390084249001693230407705),(1926,1711436585125765173),(1927,96718234826099057001693229),(1928,96718677764131257546375213),(1929,111225344864159682288812109),(1931,846776247359053957),(1932,274854728760860953956114251806),(1933,4103490942106211058262652449132422841909133342),(1934,12101532538946816909380),(1935,12101951378661038481481),(1937,14647097636781151133702),(1938,139103322169534),(1939,13577884560991651110985),(1940,990898029215531060),(1941,111225344855152482161532945),(1942,1139534413736353951),(1943,9335065917328211706009),(1944,59847953106111429574983815),(1945,132506655170758),(1946,14610298723676822274079),(1947,66498484090646673965162644),(1948,77380587593330983257538729),(1949,1139537714419056815),(1950,14905446628856175190060),(1951,9335079439122209964189),(1952,119860593524790),(1953,1035947774888738918),(1955,1153027619627016352),(1956,1153027620096802976),(1958,1085493419445690537),(1960,105015240130715),(1961,16644882552),(1962,684593876228808725),(1964,59243416400319521383055493),(1966,1040457421158686884),(1967,3568273057008844520987282489614878585668354080),(1968,8264952076524132671509),(1969,1126030763156365502),(1970,725163654659670032),(1972,83571004416057),(1973,1040457421158785193),(1974,52896740328292604724740232),(1975,53199193144132843315757192),(1976,139103724904655),(1977,1139537714687090857),(1978,76472675441731484377055377),(1979,17614096554156082120668585983861948447),(1980,684615317376630808),(1981,1153058958460182727),(1983,1878056575655550996),(1985,12102005421855090442248),(1986,9335178522163913654445),(1989,13135149190774270754852),(1990,30528956037008634526957641),(1991,6494042136800291659911),(1992,1153053461439013079),(1993,815247201072816281),(1994,1080981019094589574),(1995,126454038732824),(1996,12819341489),(1997,9150287705672744869909),(1998,1035908187637710935),(1999,102767254987942251570364501),(2002,5111761501465224958596606862622853),(2003,8264843990133075779605),(2005,5829873772402676318229),(2006,9150296695278269636637),(2007,309519165702374330993159118865),(2008,122416283436329225825755142),(2009,140754200109225),(2011,9335097462319832473769),(2012,8892375605650314879142),(2013,9150598491985956544632),(2014,9150598490336890331256),(2015,227806659300505728557372325908),(2016,1126036810470269087),(2017,9335137994716478775460),(2018,7121298999746992775313),(2019,2031703),(2025,18777576763039185704515063686598361120),(2026,240188176051413634149855207444),(2027,3023169),(2029,8194885795656482901274490455908384),(2030,1531270603892400133),(2031,37782326334112942036033556),(2032,1126021966526398639),(2033,5111761501465225093730987721425028),(2034,626470506182461403437137985705),(2035,140754200338601),(2036,67102725648525156399890567),(2038,8265145769249046364316),(2039,8560329705972452130985),(2040,210471872083619435272833515537),(2041,139100368904339),(2042,954848891298914397),(2043,619042563678369192688057835670),(2044,126455716831366),(2045,227807264501285313114462691348),(2046,108312969576589),(2047,37782510891631169438613533),(2048,12581062299976127127581),(2049,1139547059529613432),(2050,1153027618821611673),(2052,9445872497405053116589),(2053,111225344864159682556985361),(2054,96718234970215894479208465),(2055,102266461036689),(2056,34155733495837677100400657),(2057,9335169517714511872120),(2059,9445872502354197520543),(2061,1031444175731146949),(2064,139102986444957),(2065,633901773527511779514533093430),(2067,1139543212447031489),(2070,837764099362381959),(2071,9150287688079015387221),(2073,9150666049822886010953),(2074,8560320698774204096645),(2075,139103724642493),(2076,41210530509533317509903960959219826808),(2077,1040457421494231173),(2079,8264843959344669401113),(2081,71636566447463096423882820),(2082,1085497268072390820),(2083,9445872508401847091374),(2084,9445872513899338244253),(2085,9445872489157440684189),(2086,8194885795656482901275589967519776),(2087,9335083938325132976273),(2089,84627500890423567606513681),(2090,12544276920213017632788),(2091,1139540463332327612),(2092,84627205701971148200394772),(2094,702645111263600673),(2095,137452846440607),(2097,702608274738290709),(2098,16980582505),(2099,136354877866039),(2100,15089945617330784911409),(2102,1153060608063275196),(2103,13023653535211940134932),(2104,3568500366793346693032449944603238202729480198),(2105,139103724863681),(2106,36573843218329037118275592),(2107,2292174757820739162940198124306436),(2108,66498779238544706290983045),(2109,716156463324733575),(2110,122406174444903459155132420),(2111,792310943992125014241544708113),(2112,1116998264529788953),(2113,36573843402994766265679897),(2114,139103322210519),(2115,84627500890423567606530065),(2116,75566055071188231870718099),(2117,1139541011611467950),(2119,8449455562004655816817),(2120,17614238568165740544017971682778382365),(2123,16107118704),(2124,9150485859658302169097),(2125,7674638247921714298889),(2126,841887784256970507512711421961),(2127,8855504620655411175605),(2128,1139536064413335652),(2129,139103322226845),(2130,619038332069025138612641415348),(2132,633901773564567414846898421929),(2133,132506655138011),(2134,12986944719391476154397),(2135,126035128763687424691183637),(2136,8194885795656482901272291365355549),(2137,3568273057008844520987282489614879135558271005),(2138,299612925157292575807024316436),(2139,123615100264518088329838596),(2140,15089733919008555704326),(2141,13134568226422339477509),(2142,1080973869852729398),(2143,594281345004146902877802709192),(2144,8855337961076086874140),(2145,8486403077402872586264),(2148,33853833920188962826453008),(2149,15385147562959034818633),(2150,1085494519158907081),(2151,84627943571747291191779350),(2152,126458200227924),(2153,12986944728737795022865),(2156,9261337509272361509036),(2158,14228070484),(2159,2150158270771006118226982751887364),(2160,105561236906009),(2161,8855337962175598501918),(2162,9445872508950931841197),(2164,7822320286348798533641),(2165,13134568226422340100169),(2166,711652314142883973),(2167,106691098164737344025075717),(2168,139104060407996),(2170,139102583947318),(2171,8892375605650248040624),(2173,9445746381771072979101),(2174,72543150154257864512987270),(2175,8296198800007641905608786759065608),(2176,343039356096065244229504787093834630758533),(2177,11363464595622852763668),(2178,8523427210626784854149),(2179,80273342496889),(2180,299612925157333125248449970207),(2181,299615645240557868600936300575),(2182,12986944727638283509791),(2183,74962256325242260932788414),(2184,8560320680630919962790),(2186,1116972980930379863),(2187,1711436585126076507),(2188,208923115102268),(2190,136349240836228),(2192,125358687854692),(2193,9335178530960543432861),(2194,8080529675635695755414),(2195,138553901154359),(2198,19647332235249081842401300),(2200,16913465468),(2201,16912687228),(2202,9335020892328060952733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2021c03f0f91 0x2f5c881402d883a 0x27d2028c32d02b2 0x3dec71c40d38df6) (w 0x67e1168ba481ab 0x6ae52a85691725 0x3712114c39b12a9 0xe040a9422f805a)) (q (w 0x8be117893484f3 0x9fe122837f0639 0xa4e1ab81e11681 0x3a3a15dc21b1555) (w 0x1d545554305950e 0xe0683785de86fb 0x1dca1cac4bf0b51 0x82c1d885cb0286))) (q (q (w 0x4642018d12874f 0x10763fa81528837 0x54a117c22f1ba1 0x17347374433990a) (w 0x8be11789348873 0x10ee02f80f502b5 0x24ca234c7e302a5 0x393a127c24f04a2)) (q (w 0x328c6ab42518c92 0x2146898be30806 0x32e2276c2091de2 0x46c0a944f38ada) (w 0x1ad472387408237 0x14ee2e58d5c8a27 0x311a2a0c5fb02a5 0x43c0a9454594fe)))) (q (q (q (w 0x154e18287a2821f 0x6660ef819903b9 0x12ee25d867d14ad 0x2e22181c30302a5) (w 0x1d8c87245558aca 0x54c1c78aa68b4b 0x17363228d508b53 0x4c409380150ef9)) (q (w 0x3f6c0ac815f032e 0x7dc40087ab0f6e 0xd0c0db82768b9f 0x20e41e0905905a2) (w 0x1eac400867f0b9e 0xdac0fb87b7032a 0x388c3db8196836f 0xe2c0a945cf8af2))) (q (q (w 0x90e12181528717 0xc1a11bc23702a5 0xc740a943078612 0xc861908152863b) (w 0x54a1b9c37302a5 0x4540a9437f86fe 0xc8e1918152822b 0x482192c32502a5)) (q (w 0x45c0a941218612 0x41e0838152822f 0x54a082c10502a5 0x44c0a9410b8216) (w 0x47608e81528227 0x54a11ec23d02a5 0xde40a943018602 0xdee1bd815286f3))))) (q (q (q (q (w 0x54a11fc23f02a5 0x91c0a94245848a 0xc6e18d8152848f 0x54a1c7c38f02a5) (w 0x2b2c0a9438d871a 0x17a657e81528ba7 0x54a2fdc30917fd 0xc2406e461397da)) (q (w 0x96012815281bb 0x54a30bcaf902a5 0x31140a94641966e 0x192662c81528c8f) (w 0x54a326cc5f02a5 0x25640a9464f994a 0x19ee47181528cdb 0x54a33ecd2d02a5))) (q (q (w 0x33b40a9468194ee 0x1af653881528d57 0x54a17ec2fd02a5 0x275c0a946cb90ee) (w 0x1c0e51281528da7 0x54a38cce0d02a5 0x39140a947299b6a 0x1d466fe81528e6b)) (q (w 0x54a3afce5502a5 0x3b8c0a9476b9a72 0x1e561848eda8ee7 0x3d823dbcf2f02a5) (w 0x29940a947cb8612 0x1f6e7b581528fab 0x54a3f1cc9f02a5 0x3d1c0a947ef957a)))) (q (q (q (w 0x203655881528feb 0x54a407cc4b02a5 0x24b40a94821954a 0x21667c98152904f) (w 0x54a436cbe702a5 0x405c0a948779c96 0x22866a88152912b 0x54a453cff302a5)) (q (w 0x2b1c0a948b7a06a 0x236e18490a491a3 0x54a1c9c3090725 0xc246de48e39e7e) (w 0x242e1848b3a91f3 0x54a488d09f02a5 0xc244b6492d957e 0x24de79681529267))) (q (q (w 0x54a334c3090cd1 0x1b540a943e387c6 0x24f618491008dab 0x54a49fcb5302a5) (w 0x44440a94943a11e 0x251e6bb8152928b 0x54a4a4d13502a5 0xc2403e494d9526)) (q (w 0xc264b5815280fb 0x54a30ac61502a5 0x16f40a949519e2e 0x255668281528b7b) (w 0x54a24ec49d02a5 0xe0c0a9463f8c7e 0x231e46381528707 0x54a39ec73d02a5)))))) (q (q (q (q (q (w 0x9fc0a941a7834e 0x54e2e6815284ff 0x17364f6802d13c9 0x4412162c1d30589) (w 0x164c2c649598bda 0x1564177496b8b0a 0x11e4306418b8316 0x67a177c68d0dc6)) (q (w 0x67e07c8be50ada 0x2502069c02d01a5 0x1df22acc9f31662 0x30b4483496d824e) (w 0xcc44c44907920a 0x1c3c18086f0931b 0x265e11683249323 0x26763098b670fc5))) (q (q (w 0x269618083790645 0x4ba4d4c64d0c15 0x40dc399412f86ba 0x26f61dc8a33150a) (w 0x69e0d381db0c25 0x400a25dc5710975 0x162680985890d66 0x3ba24dfc20d1d79)) (q (w 0xf2c3a349c98bda 0x88449843cb8e7e 0x1c342e0873e93af 0x27a637d85cc93bf) (w 0x25c24f9cc2d183d 0x329c66949f58dee 0x12224fbc27b115a 0x34646ef448985ee)))) (q (q (q (w 0x36ba4fcc3ef148e 0xd4e1a9851f027e 0x40e086810308b5 0xb963ac82e507a5) (w 0x27f24ffc0d312f5 0x18c45904a118a86 0x28961148ece942f 0x28a616b82051fa5)) (q (w 0x2d0250bc56d142d 0x27fc4fe4a3f86ca 0x293e0fd8ad493ff 0x294661b8f990db5) (w 0x15b45e290af1b05 0x297e1f58f5894af 0x29961c7810f1181 0x1892538c6f713fd))) (q (q (w 0x3a144ff46258602 0x27f45e9894094e7 0x25064fd89951d0a 0x42424cac36f1899) (w 0x25cc4bd4a778ace 0x29145614973987a 0x1bd44a04a938eb2 0x2a7e37a897a9283)) (q (w 0x3ce2552c7591b1d 0x3ab2553c2490ec6 0x13242c64aa98a46 0xe2c12183229563) (w 0x2af625f90d28487 0x24f6045806f1279 0xd941e2828b18b5 0x10be0a2842e8517))))) (q (q (q (q (w 0x30a55fcf1f0a1d 0x3e48294ac3859a 0x2b2e1b28efc958f 0x2bca567c4bd192d) (w 0x388a56ac4ef0302 0x194c3b341b7836e 0x121424084648ca7 0xe6467544658b3a)) (q (w 0x1d9e5e683228903 0x2b4c56bc5130721 0x18a268c4d10d22 0x2cd43c98f1d157a) (w 0x18e0768f230eea 0x18dc3cf8f7f01f2 0x10fc01d8679150e 0x8c2076c637097a))) (q (q (w 0xec031467981fe 0x1e7c646856b087e 0x15845454063897a 0x38c573479396fe) (w 0x111c247844295b7 0x123e38a85028887 0x15e407981f71ff5 0x37cc467471593e6)) (q (w 0xb43a48f911b12 0x15bc0fe8a2c95ef 0x14fc29a9002945b 0x284229ac5290dee) (w 0x43b2508cc2d1d0a 0xd5c3c24af9800e 0xb741174afd865a 0x148429b8eb085bb)))) (q (q (q (w 0x2c266eb8e84960b 0x419a58dc52b11a9 0x14ac0694b1f9ee2 0x14ac58e40d3985a) (w 0x1bdc58f8b0501a6 0x14ac37b89da960b 0x2c7e29a8c2d139a 0x2c8637a85211399)) (q (w 0x2c86590853713b5 0x14d45908b1f1395 0x393406e885e963f 0x430454790e29643) (w 0x2d7c3e3822d029a 0x17b4590858d0d2e 0x2c1429a89b514ba 0x409a0a6c22f0c4e))) (q (q (w 0x3d0a3e3c14d0c4e 0x1f7c3e3862b1a7a 0x2c1429a814d05ee 0x2c7c11786330c4e) (w 0x234c2448fe4829b 0x5343b288cd1196 0x18e431985351bae 0x3a1458f822f0c76)) (q (w 0x448435b89fa829b 0x8bc0a685210dea 0x53658f86390c76 0x12263c1802d1e85) (w 0x14ac3848e0f143d 0x1d9431684890b62 0x1f7c5828b1f029a 0x2852315c62705ee))))))) (q (q (q (q (q (q (w 0x18ac11746338a56 0x102a315c14d0c66 0x2a9c38487df080a 0x1a2c809872b02aa) (w 0x189c3b2862b0a56 0x14d4582814d0a42 0x18c48398a1e82ab 0x2c7c0a69013145e)) (q (w 0x5562958155160a 0x428431b80d313d5 0x53458f90330a6e 0x1bf42ac40d382aa) (w 0x34e06985f102aa 0x102e50f853911f1 0x400c51789fd0c62 0x5340aa8b1f01a6))) (q (q (w 0x404c854824881a7 0x189c6f487652006 0x15666b480d28493 0x27f450a862d0815) (w 0x34c12485592006 0x2c1458f814d02aa 0x35a44fe40d3845e 0x1e0a0a6c6fd045e)) (q (w 0x291464c41558b62 0x1694124c7650b72 0x14ac0a68b052026 0x2094507414d829a) (w 0x1bdc0a6440b93aa 0x156629b89fc829b 0x1bdc2ac88f91b55 0x9222acc5210a6e)))) (q (q (q (w 0x16963b2858b2012 0x2e1c4b783ef1429 0x22b453689ed025a 0x14ac38489db145e) (w 0x8942d2858d0b62 0x2c1429a83b90ba2 0x34e196814d01a6 0xcb40ac8b490f45)) (q (w 0x26f481b8c288b4b 0x1d943898bc30492 0x2c1480980d3029a 0x1bdc58d852b0ab2) (w 0x34c6168a7081a7 0x34e0698559163a 0x150c801414d9612 0x14e40698dd7029a))) (q (q (w 0x45455740d381a6 0x1edc40783d50c2e 0x1d946eb82231422 0x26ea08ac0d31c6e) (w 0x53611786271142 0x20340f082250631 0xcd468588c5045e 0x27b40a68115118a)) (q (w 0x34c71b8b1d0a56 0x24dc482414d8a6a 0x34c462814d025a 0x38dc57a414d822a) (w 0xc920a6c14d01a6 0xfbc5bc4223847a 0x276c84c8a15025a 0x1bdc46a88f5122a))))) (q (q (q (q (w 0x89410a85e711a2 0x14ac3b2880d043e 0x14d408a814d01a6 0xc6634b858c8493) (w 0x8ba124c249045d 0x400c3b283d59fce 0x9240a684f71d0a 0x8947f888a28a73)) (q (w 0x42841f7822f101a 0x241c4b981330a72 0x30ac4e689371496 0x53427b8c2d0492) (w 0x34e29a80d3022a 0x29c208ac1271885 0x2e44e241338dfa 0x411c3ca872e829b))) (q (q (w 0x1acc75542498e0e 0x17bc1a6885e8a6b 0x33ac29d8e0f135a 0x1fc43c190031fda) (w 0x1c942c485351a8a 0x1a4c34584870e42 0x18b46f345358772 0x8ba29cca6707de)) (q (w 0x32cc39745439dba 0x1a44e245598e5a 0x2fc2c4c22f00e2 0x46427645b1859a) (w 0x179e7b488bc89db 0x8ba11dc23b045d 0x3d34117462b9ad2 0x195c11746338bda)))) (q (q (q (w 0x232c31c88c28caf 0x3b0c77a8cfe8d6f 0x16e413e822e8e13 0x1c8631690ea84fb) (w 0x314a2eac6730ba9 0x1cc7ac860d01c6 0x15bc458407387fe 0x8a611487be8e5b)) (q (w 0x19147048bdd1289 0x1e560168ac88ecb 0x1dc609381310ee1 0x1ede32285e90ec9) (w 0x44c23e3cd8112f1 0x9042f68fc3005a 0xcac37b8932901b 0x191445b86d4901f))) (q (q (w 0x9042f68fc314f6 0x29ec016880e8dab 0x1b5412085ed1f86 0x264c23a88e0901f) (w 0x29ec016880f1346 0x1914120807515de 0x268a23ac6d5101a 0x1d4577802d0dee)) (q (w 0x2152407c6450482 0x297c45648259cc6 0x210454e8e9909f6 0x276c38d8a57110e) (w 0x173437e89ff1a1e 0x203c19583650dee 0x183c0168475021a 0x90403a85ed14f6)))))) (q (q (q (q (q (w 0x226223ac6d5101a 0x2a7474c84fb14be 0x1c6c687888712ee 0x237c758884101c6) (w 0xd9441f8a57178a 0x26244b889790672 0x29ec2f6802d08ea 0x1914120807515de)) (q (w 0x173223ac6d5101a 0x183c0168a330ada 0x3fd474f88f68dab 0x1abc0dc8fa4901b) (w 0x904322821915de 0x1f1a0dcc10d00ea 0x203e53d86d50dee 0x17b47db8301106d))) (q (q (w 0x9047ae80290c8a 0xc8c1bd883690ab 0x19144958fb710aa 0xa453d85ed2076) (w 0x101242ac2411eba 0x30dc64c86b90aae 0x228661d89788aaf 0x1bc2468d02f0b99)) (q (w 0x20dc1a383450aae 0x18247db87270e46 0x3d7401485ed0c8a 0x23421a3c241101e) (w 0x23ca2abc60f005a 0x155a468c9eb0ade 0x39b42c645578dee 0x37e0d7818101be)))) (q (q (q (w 0x24ac5af8fc30aae 0x20dc0158a7b2076 0xa42f686451f6e 0xd1c2b082411eba) (w 0x37c4504181901e 0x3edc2b088370302 0x19144958b5f1f86 0xa453d85ed2076)) (q (w 0x203c1208f5d0056 0xb475840df868e 0x2bcc3928c988303 0x13bc2e080dd069a) (w 0x17b4736840510be 0xa441b86090302 0x17b47db82411eba 0x14244d041818c8a))) (q (q (w 0x6043228866868f 0x17943ca434d8d86 0xd344c384750d1e 0x37c53d898b12f2) (w 0xbac640434d8302 0x220c63a8915014e 0x22b42d181e103e6 0x12f474c8acf0bbe)) (q (w 0x36fc7d289db1ade 0x24cc52b8ecb1082 0x17b403a8241000a 0x28bc1a686450656) (w 0x2eb446a84750ede 0x29ec30785cd1466 0x17441dc818101be 0x11947d24509805a))))) (q (q (q (q (w 0x6e410c8b0b1b7e 0x130c52788f51d96 0x28bc3578b57115a 0x14322807508ea) (w 0x28cc06f85d10482 0x29ec30785cd0302 0x37e01685091346 0x212c3b8878d0519)) (q (w 0xcb445f85df057e 0x1e340cf41b981f2 0x60451986450bda 0x37c3ca834d005a) (w 0x67e53d860f0b9a 0x28cc0cf882f1d1d 0x1e5407c802d0302 0x29ec30785cd01be))) (q (q (w 0x60623281b081bf 0x67e26181fb0bbd 0x37e1a686f701bd 0x334449186130cf5) (w 0x24ac42a80050e52 0x17b41208645116e 0x1f6c01487b714f6 0x2b2c43940df81be)) (q (w 0xafe03c822e851b 0xd3622c84630b35 0x8ba231cbcf0ff1 0x19d45f044659f66) (w 0x14262608f2a88eb 0x8ba2abc0a71ed9 0x198c11745e58c96 0x21f4400846e8cc7)))) (q (q (q (w 0x21ec54a887314aa 0x19ee11e822e88df 0x8ba347c2fd0705 0x88c117427384e6) (w 0x1c9613c83248d5f 0x14b4394c6f712f9 0x8dc117477194e6 0x1dc42998a088f2b)) (q (w 0x8ba3b8ca730a5a 0x196c11747b780d6 0x1f6e12c822e8cb7 0x38dc340848719c5) (w 0x20de3948a08901f 0x230211fc23f045d 0x43c39248558dda 0x217e7498ff68e4b))) (q (q (w 0x219e08283030641 0x2602441c37f12a1 0x241e37b88f98de6 0x28423f83c903b9) (w 0x78e60381e288ff 0x11fa108c2111295 0x91c4a6447f8442 0x248e6398280848f)) (q (w 0xd540b680d70a0d 0x2ab413283010e1e 0x88c11b8a4507a2 0x43c13c82190e4a) (w 0xf34739874681af 0x29144a3851b052e 0x220c11e80750446 0x1fd409d81410e22)))))))) (q (q (q (q (q (q (q (w 0x1aec35f84348447 0x2e2211ec7470a3e 0x10d62d185cb109e 0x15740c389610b19) (w 0x1a7c2458435047a 0xdcc14b83c7012a 0x1394899835706fe 0x1c4439a84f10ba2)) (q (w 0x29141e840958a62 0x254192823704ca 0x1e4388866d081e 0x88c0b6806b00ea) (w 0x44cc06b8ff50b3a 0x3acc29887f5104e 0x3a5c2f740958ba2 0x61e38783011322))) (q (q (w 0x145c76e8e7900a9 0x1c3c3a381870dd6 0x172c2e08184830f 0x97c1338186830b) (w 0xd540c28301063a 0x2ab470483010e1e 0x1bbc13f418587a2 0x96402986670a3e)) (q (w 0xf2411b85e904d2 0x61e37f8a450e76 0xa5c18d83cd1f1d 0x5040358187030a) (w 0x25408981050e22 0x1ae06b85310fea 0x25637b84fd12f1 0x177c4208185950e)))) (q (q (q (w 0x1bdc5bd418783c6 0x38c149871914b2 0x7840f185df030e 0x3fd403582210a62) (w 0x3acc413913301ae 0x3fd41ab843480d7 0x275c4ad8a931a96 0x1ac4109133046e)) (q (w 0x192c48340d79d66 0x29cc03580d715de 0x24c206bc771045e 0x1dc403580d702d6) (w 0x2392035ca73045e 0x285206bc9cb0ade 0x11fc365416b908e 0x7ec25f8b40830f))) (q (q (w 0x15d4108806f115a 0x4ec0a089c480df 0x88e134822e8443 0x3eb211ec257045d) (w 0x12f42ba8b4100de 0x14cc51788f50226 0x245463288ac80df 0x2d040f081e703f6)) (q (w 0x28bc25e806f0442 0x291414b83571a96 0x9e447a857506fe 0x1be71b91330a66) (w 0x24540f385a31aa9 0x23d456f806f0b96 0xd5c71b82792266 0x1ac53985330ee2))))) (q (q (q (q (w 0x2914172828080df 0x377c50a82451322 0x168c28a85d71082 0xc9425f885503c2) (w 0x22b417e91330ada 0x27b4498816713ae 0x352a122c5330a4e 0x59c19282450f2a)) (q (w 0xa7c2ac42459262 0x44cc542870719c6 0x95e1dc822d1b36 0x2a14383880f1d51) (w 0x59c5c983b92266 0x2d8c4438257064a 0x95e5178a1507de 0x7ec48a81871159))) (q (q (w 0x191a0c3c5a303ce 0x61c2ef41fb950e 0x28bc25e85d1159e 0x54c117418791ea) (w 0x61c0fd884084b3 0x91c24e89c5021e 0x1c64117418793da 0x91c1108531030e)) (q (w 0x27b456f824504ae 0x1ac53985330a4e 0x32da0c3c06f0ee2 0x61c8998a851232) (w 0x149c4f683b904ae 0x1bc56f82450a66 0x1be539877100d6 0x15842b686812265)))) (q (q (q (w 0x44e08986ae830f 0x149c4f6818700dd 0x29cc3b8806b0a66 0x34dc29a8aa280d7) (w 0x3e2a037d1330e96 0x15843838731148e 0x17747c691331082 0x28bc81984bd1436)) (q (w 0x24720c3ca1507de 0x8b40c3806f0ada 0x1c641928a151312 0x172c48a81f3045e) (w 0x28520c3c9a30b46 0x210411787191bbe 0x268c2b68ee103f7 0x1be0378988848b))) (q (q (w 0x1fc2e780fb01d5 0xb9c47a80c306d6 0x115c25788ad042e 0x22fc25c85df1d32) (w 0x5b40fd856d144e 0xc0428f8047009a 0x50401a88c10dde 0x9142d685a70ada)) (q (w 0x11e4d1806f03e6 0x41ec45681fb1d31 0x1bc2b68047122a 0x149c4f681871346) (w 0x27fc56f852d1412 0x15ac78c404780d6 0x28a441890110ac6 0x147c209884c809b)))))) (q (q (q (q (q (w 0x40cc11686ef07de 0x1c6419288c1142a 0x12f41178a2f0282 0x27b40c38047145e) (w 0x14b42938adf1412 0x1f8a023c06b13fe 0x1be59c875f1ba6 0x230203fccb519d1)) (q (w 0x31841e940eb8dd2 0x8ba07dca450502 0x2e1444c4187935e 0x1aa0fdc97d11fa) (w 0x2ab411742459f8e 0x95e0168e34848f 0x1ecc035c06b048a 0x23bc802822e848b))) (q (q (w 0x9160168755048a 0x97e3aa870b07e1 0x27fa122c6f90489 0x1bfc12282658a66) (w 0x9144f98264848b 0x1bec4bc42458dfe 0x1bfc12285cd04cb 0x99e332822e848b)) (q (w 0x8ba122c53d0489 0x1b9455b426984de 0xc8a137c5c71cda 0xb441b427f822e) (w 0x1d0455a87dc8527 0xbf6358825085cf 0xc6e38385cb0e7d 0xd941aac32b0781)))) (q (q (q (w 0x1d6452283d686e7 0xf263498e1a878f 0xf362ba81f91681 0xfc6318863b143d) (w 0x2c8c48481eb1191 0x7f40f988d8881f 0x417481f88c8886b 0x7be72f81ee88ff)) (q (w 0x127644782031149 0x7fe0ff82051191 0x141e48a81eb11a9 0x7de47a81f711a9) (w 0x10947f7831f10e1 0x17b47b98e4116ba 0x189c51b89b1126a 0x145e3838cc08a2b))) (q (q (w 0x24d485e80df0a29 0x163206fca371362 0x33ea28ac5c10b8e 0xd844c28abb1936) (w 0x3da4526453583e6 0x1d9411b89c88abb 0x47c4bf86751302 0x52452c86f3065e)) (q (w 0x25e425e8b830b42 0x53c2ae89710c76 0x96211bc7130f8e 0x21ca12cc43704f2) (w 0xcbc07c8701030a 0x18ec607897f04b2 0x53c2ae897112f2 0x7e446f87130f8e))))) (q (q (q (q (w 0x54c5e34185846e 0x1684197811f1086 0x32ec81b88fd03da 0x1bcc4c081851316) (w 0x12f421b855d12e2 0x25e431d86f512f6 0x254c78d411f829e 0x21e43d58a9510d2)) (q (w 0x2b3433a887d10f6 0x438487882031e02 0x22fc794838f12e2 0x18ec37a84bd1306) (w 0x3d7411741539312 0x1f427f822d07d6 0x21cc3c68a87039e 0xcbc07c870110fa))) (q (q (w 0x10dc379898102a6 0x1f1c0a789890c76 0x22842b6856b0ac6 0x25e44c4811f0ac2) (w 0x20647318ed280fb 0x10fc01d84971866 0xac42b1856b191a 0xee25e86d10d8e)) (q (w 0x30cc55d87c51201 0x31ca08fc5630ad6 0x6a41c8810300ce 0x22c10b81d1035a) (w 0x5e4807822e82a7 0x19c05080bf03aa 0x54c045813f042e 0x54e5ac85c91e82)))) (q (q (q (w 0x4fc0c2c2171bd9 0x73c0bb8870839f 0x85c0a981030352 0x2d642e48f410116) (w 0x5e40cd89228207 0x8bc55981dd19aa 0x85c08890f50206 0x2860508067027a)) (q (w 0x155c753808b0935 0x14c4117892103ae 0x19c10b8b590206 0x2622033c0a11eea) (w 0x28687a8a9f0a7a 0x155c7ba406780ce 0x21c403c810d010a 0x28408180b9045e))) (q (q (w 0x1fca033c21700ce 0x161c7a0407988ba 0x9b411740a18b2e 0x4466bc85548207) (w 0x21aa09ec661045d 0x29145a341538df2 0x66e3b187070792 0x1c420e7c3ef15c5)) (q (w 0x119c88387830c56 0x746230845b10ba 0x1782024c0490589 0x16e42d941d580d6) (w 0x8de3a7895483af 0x2dd20ffc1ff0939 0x116444b42598eae 0xb161958e1484db))))))) (q (q (q (q (q (q (w 0x2a92172c3af05c9 0xb471c43c9875e 0x11863838b8688b7 0x218a233c33114b5) (w 0xce471f449b8cd6 0x14f60f58dfe893b 0x34822aac3310e29 0x1d3444a4557805a)) (q (w 0x16ce31c8e128abb 0x52a1f0c3e11b39 0xeb46e1414b8412 0x1786016910e875b) (w 0xc222f4ca451bb5 0x84c1714309879e 0xef619583bc85c7 0x69a06dc2b301b5))) (q (q (w 0x8244ce41a78412 0xf3e3a58a508567 0x18d2221c6390885 0x80c47d46358426) (w 0x192e07b8fdc8c8f 0x8ba174c2e9045d 0xbb411742eb85d6 0x8e611c822e85db)) (q (w 0x8ba17ac2f5045d 0x191411742f785ee 0x197632e822e8c8b 0x8ba328c651045d) (w 0xb8411742f985f2 0xb7e16f822e85c3 0x8ba03dc07b045d 0x1c4117407580ea)))) (q (q (q (w 0x1a6034822e80e3 0x8ba036c06d045d 0x904117425584aa 0x1de03b822e8483) (w 0x8ba130c261045d 0x9ac117426384c6 0x8be138822e84d7 0x182a138c5651939)) (q (w 0x3ccc43f4661847e 0x199637983e50e22 0x2712333c12514fd 0x199633287111bd6) (w 0x19ae3ac82f7187d 0xd941b788490022 0x17f2008c71103a2 0x17f61f786391d42))) (q (q (w 0x54a336c6570cc1 0x2714016887f0a66 0xf9430e4153a20e 0xf961f487110d5a) (w 0xfbc390848f1df5 0xfa65238a8701f2 0x15c33a8f831995 0x20ac1398cc3102a)) (q (w 0x14e4533822d0616 0x18b41f7888d0ada 0x212417b865f0a56 0x3e40e88333066e) (w 0x199441181531102 0xb443f8711027a 0x111a247d107138a 0x214402b87211c3e))))) (q (q (q (q (w 0x2044116882b04e6 0xfbc1f4853914ce 0xbdc32f87690c5a 0xccc5d6856d1092) (w 0x54c44080f903a2 0xb443f8711027a 0x4f4295888c827b 0x27143328823091e)) (q (w 0x149441e413da20e 0x17941f24153827a 0x54c88e41d18e22 0x21ac0168f9c82a7) (w 0x54c435911502a6 0x27140c387108667 0xfa61988f0487cb 0x11ba223d10707c9))) (q (q (w 0x12444398a551af2 0x11be43d8a950bbe 0x34ba247c21d18d5 0x123a29cc33d0406) (w 0x1c4064448f85f2 0x6da332c08705d6 0x23d47cd869386d6 0x90a34fc8d5144e)) (q (w 0x1782121c6e9022e 0x43fa357c3b50d76 0x1b2e198839f1816 0x3314224c4490a3d) (w 0xffc66f860d07fa 0x195c36e46f38c1a 0x1fe45438ca88dbb 0x5d41a183c10e17)))) (q (q (q (w 0x124423887d10f5e 0x15bc2ec85df0aa2 0xa2401b8ecc82eb 0xf140af8343055a) (w 0x43bc40087ab0782 0x15bc07981751096 0x270c51389a3019e 0x6400a8a9081e7)) (q (w 0x289c0168a1882eb 0x2334122899a88e3 0xb841404245805a 0x3a2442f455185da) (w 0x1e0c5de869d0502 0x24545ac813f040e 0x168c383848d0b5a 0x1b9c25383528e2b))) (q (q (w 0x3fdc0ee81d90dca 0x81c09f85cb0dae 0x129e1b28e3a86a7 0x3f6a373c9f315b9) (w 0x3e9238cc32b1626 0x552392c24107fe 0x342424941558b6e 0x70c6578c250bba)) (q (w 0x124c25a8f768927 0x32bc3d087b90bba 0x7b40ac87ab1096 0x351420d89ec8927) (w 0x15e434f441b88b2 0x2fba22cc8f51386 0x53c7cd81f70662 0xf601e809e8b6f)))))) (q (q (q (q (q (w 0x276c4569099162d 0x1a7e16f8d92813f 0x10606480410189 0x1cee2f686450c11) (w 0x3c3a3a0c01f0469 0x8ec6a3475f86c2 0xc523b1c69716be 0x5f4070476581ce)) (q (w 0x5f61d0912c81c3 0x1da650186fb12f9 0x1c845004771805a 0x1f16133865b139e) (w 0x10ae21587db0c45 0x31423e8c6f913e1 0x1fce32285ed0482 0x269a0f7c2f903dd))) (q (q (w 0x3fe413447f585f2 0xbb4139482184e6 0x5e481683e485db 0xf960ec81dd02ee) (w 0x365a411c645169d 0x39c189482780d2 0x190423d8512907b 0x1c1c34885170e56)) (q (w 0x17042c382c68a27 0x198c356842a8b0f 0xa043ca82728e57 0x3ee2421c255008a) (w 0x2982424c5e5047a 0x118415b85c10632 0xddc46d43198952 0x24ec530872f0906)))) (q (q (q (w 0xc5a1bbc7070d02 0x3c22343179582 0x15fc004c009001a 0x2f1c571400f8b16) (w 0x1f7c018457f9176 0x1b942a886071c66 0x1a2c55c8db70696 0x410c37040318cae)) (q (w 0x1ac417086230db6 0xb1a1a5c5e5047a 0x162e2dc8ac1001e 0x1832303c5510dbd) (w 0x1a3436dc657047e 0x1b6486c46dfa036 0x11a236cc6ad21ee 0x8ec3c44225844a))) (q (q (w 0x1c3c2c686bb0502 0x17b43a18ddb0e8a 0x1f7e421826a8f13 0x340c3ee84cb0011) (w 0x1ab485585e505ee 0x1a6411d86089087 0x1edc03a8332909b 0xa6414f8272909f)) (q (w 0x375416080be853f 0xbac139822f053a 0x1f445d429d857e 0x1bfc4be8977130e) (w 0x217e209846c90bb 0x179a431cf2713a9 0x41a422b486b867a 0x18a43fce7f10e3))))) (q (q (q (q (w 0x2cf4432406389f2 0x23f4050806689f3 0x1acc033c8df1132 0x2a7c0f981fd040a) (w 0x290c36b80089103 0x19a63348a2a8daf 0x360a441c2031175 0x1d4223488d87d6)) (q (w 0x269417087df04e6 0x219c32b810f10b2 0x12c48864895847e 0x2ea449c8502912f) (w 0x41240eb47878f0e 0x75e383874d2146 0xe645f888df0afe 0x1bd44c588bb1e4a))) (q (q (w 0x163c24f85ea8aff 0x16e43a68bc3198e 0x23ee05b84fc91b7 0x1632480c6ef0645) (w 0x104063808b014a 0x29616f82808083 0x16d2484c0a90011 0x3d222dac70d09de)) (q (w 0xb742ea491d85d2 0x17561e882cd05d2 0x21f43d5833b12a5 0x22ca490c87b152a) (w 0x1f8a491c8d71976 0x82c1e882e905ba 0x1bdc4bb49358762 0x9e448e83da926f)))) (q (q (q (w 0x91a49cc75b043e 0x91e3a183d70e1e 0xb7476a867318cd 0xf5e1e882cd05d2) (w 0x209c171807102a5 0xf4431a81a30342 0x220a9c21b05ea 0x1d2c359858709a2)) (q (w 0x12d467d41a18e0e 0x14d443883c48347 0x206482683a3073a 0x21f44008e8b0346) (w 0x21ec54a8caf117e 0x18d616b900a89a3 0x2ebc03289270f9d 0x22fc3258cb10256))) (q (q (w 0x19607c82850a0a 0x70c0dd85a702e5 0x13460f984d08257 0x83c89284390011) (w 0x10e632e8724841f 0x23ea16dc7d705b5 0x1e5417645059142 0x1c3e34e800885db)) (q (w 0x1d9a1fac3f51a3d 0x183430483eb0dda 0x113414f86a28e4b 0x1974330860907fa) (w 0x240428f4767847e 0x10a6214814518e2 0x23ee13480531041 0x2a1c4c587c70f0d))))))))) (q (q (q (q (q (q (q (q (w 0x284810478790e6 0x3d5445d87870952 0x7b446b40a1865e 0x10409e4787922e) (w 0x437a020c2f5199a 0x7b486781a3195e 0x21ec54a887d0f56 0x262c5bd8ba8827b)) (q (w 0xfd409e88fd1976 0x3d544bf88bb0cf2 0x1e3445f898312fa 0x1c044398a4710fa) (w 0x134c558413d865e 0xbd47e240418082 0xbd403d827287eb 0x24d613c89349203))) (q (q (w 0x15b452a8b7b0e2d 0xf6416e90fa928b 0x4b457f43d9843e 0x13742e28226928f) (w 0x1f743708c630012 0x227435a8e07176e 0x1d642638931052e 0xdfc13c8e3700d6)) (q (w 0x3b401d85b2898f 0x2a544348679191a 0x21ec43c878d102e 0xce4733887d10e6) (w 0x261c4be897f178e 0x22fc4bb898312e2 0xa9c23e84e08077 0x3b604480c91baa)))) (q (q (q (w 0x189c32286f70075 0x1c1c74a806688fb 0x2a544348e151316 0x1344736878d14ae) (w 0x21f4439887b10f2 0xec19c8e670bda 0x261c4be88bb217a 0xee4bb898312e2)) (q (w 0x187c31084310955 0x1bdc01d40678582 0x217201dc90708fa 0xec0a782c18dee) (w 0x3b201dc6ff1d62 0x1d342c540ed85d6 0xec2968ede88fb 0x162e37b90bc89bb))) (q (q (w 0xece1d9904b0011 0x21cc0a7828d0afd 0x162c19c87010dee 0x3ac44fa803b09ba) (w 0x9044ac403b8dfe 0xa042778b6103a2 0x19445ae884d0012 0x190c11e87db0bda)) (q (w 0x39ec5d68728851b 0x14c476f828d09bb 0x15fe32885ed084a 0x41b439887391881) (w 0x1c1c31086230dda 0x14c476f46238722 0x9cc2fb8df88dc3 0x1bac11684ff1a1a))))) (q (q (q (q (w 0x48c09b851f0eca 0x41d467e8057006e 0x134410186791a2a 0x260c4c3897d12fe) (w 0x22fc21385110ca2 0x2a1c43e878d01f2 0x1c0443c886910e6 0x26c2268c6f70672)) (q (w 0x15fc37084d10dee 0x3a14483803b13ea 0xec2948e8489a3 0x64c4e3403b89a2) (w 0x13ec116845e8327 0x221c3c68a9d0622 0x25f43e3871b1116 0x39ec37b83650672))) (q (q (w 0xec0c985ed0bca 0xb9c004445f920e 0x1d2c43e89df1002 0x1c0444087070d66) (w 0x1ab44db897d1316 0xb9a268c9070bca 0xc6c00487dd03de 0x1c1c359874b13be)) (q (w 0xce437b84d083df 0x18e457881ee85cf 0xb9c46188cb11ae 0xce448385e50d5a) (w 0x2f1c3e38b6885cf 0x1bdc18dc71312fa 0xec22f82e706ca 0x241c0c984dc85cf)))) (q (q (q (w 0x1c044908d148327 0x25dc4be874b165e 0x260c45f898b136e 0x117e19c86f70d5a) (w 0x64c22f8bad0525 0x27d4483803b05ce 0x418c45084628327 0x262c4be81a103de)) (q (w 0x1ab40c985e50dee 0x7be19c89070076 0x1bdc149cb0312f9 0x27d40c9853103de) (w 0x135400441939d0a 0x383c37286d91cda 0x7be85587570b72 0xec2f281931d0a))) (q (q (w 0x79c573403b920e 0x418c46f88a111fa 0x262c25e8e6b1976 0x261c4bb8bc71176) (w 0x261c4bb807d0076 0x79c6e4407d8dfe 0x228447e86a7059a 0x40dc6e083d311be)) (q (w 0x1d3c7358cbb1232 0x21744c5807d097a 0x241c4c38977217a 0x366a03ec97d0076) (w 0x25fc18d85b30616 0x64e4bb89870ada 0x13e4543830d0129 0x1cdc39c83d710ca)))))) (q (q (q (q (q (w 0xb9c48e8c3e85cf 0x86448386bb1616 0xba43398f6285cf 0x223438e430b87a2) (w 0xa740fd884114b2 0x15b452283b10476 0x7ee48386450432 0x187411e8b0b0615)) (q (w 0x1c0214ec2190c3e 0x1aec1738b0b0baa 0x17b432281fb053a 0x1ecc46f82190326) (w 0x25dc85e885d097a 0x15b401d8907130e 0x1f637b897d00fa 0x145c2e0825b0b35))) (q (q (w 0x2b0481b846120e6 0x7ee4c581938e9e 0x14c40fd89b10279 0xec03e8437161a) (w 0x74209ec6f7120e 0x7b403988fd074e 0x2c942ef822d1132 0x2a1c3c68841062a)) (q (w 0x1c0404a86c5105e 0x2dec32180a10fb6 0x3d5445d88df1752 0xcbc41f8437161a) (w 0x241c298803b0ca2 0x1f409e86f70ada 0x22039ce850e52 0x1ab43ac89df04de)))) (q (q (q (w 0x1b0c1dc894080fb 0x1ab43ac87dd00fa 0x241c03982f70bca 0x2d2443940738076) (w 0x1ccc5e387010cea 0x11844bf90230a52 0x1d6c7b89037001e 0x5fc090400f8b72)) (q (w 0x16340d880710e1a 0x160426b8089017e 0x22640308eee812b 0xba41c28067012a) (w 0x389c52283b1195a 0x191473685810f12 0x1eac7bf897f0bda 0x25dc380887d10e6))) (q (q (w 0x237c10f8529217a 0x22ec007898b107e 0x16e43ad88431eaa 0x1cc742852d065e) (w 0x3e37b89070076 0x1e541318d2503a1 0x21b408988550602 0xe3c0878a65114e)) (q (w 0xec54688de8077 0x25c4483864512fe 0xee007897712fa 0x3baa039c7270649) (w 0x74414080a18d76 0x44c42a83010f2a 0x43c53288a710da 0x8fc7cf4121871e))))) (q (q (q (q (w 0x21044bf8a870bda 0x22840fe85df151a 0x12f401d812111be 0x44cc4b8897d12ee) (w 0x21740078987120e 0x17b4212828c8077 0x12bc56141218ca2 0xacc36386c900ce)) (q (w 0x43c449f86751ca6 0x1a9c35d825b0fb6 0x194468684250c42 0x48403d838f084e) (w 0x32c485d9076827b 0x168c68a86750bba 0x15842b1851f21e2 0x41d427e8123006e))) (q (q (w 0x80c45f898319fa 0x21f43d5897d12e2 0x2a544398a47150e 0x21520bfc70110f6) (w 0x4f4375817f01c6 0x22641c7812112fe 0x2a544348e950a0a 0x21cc43d8879150e)) (q (w 0x22ec43580df0e02 0x261c383897112fa 0xec2988427001e 0x10f201dc98b120e) (w 0x25f45bd8bc70f8e 0x394419240df8e26 0x1824305892b0906 0x4f62f68645047e)))) (q (q (q (w 0x3c483871301be 0xfac21e40df8076 0x8fc304860b0cea 0x373c380417f8bda) (w 0x1f1c0bf89b116f6 0x1c4c4b8897d10d6 0xec06f86510a62 0x2201dc00f120e)) (q (w 0x1acc3a5851313be 0xa04180832081bf 0x18fc11f88491256 0x265a0d8c5e50bda) (w 0xd5c63d85fd021e 0x1f1c0d8831b12fe 0x14c44b8897d12ee 0xec35680df1316))) (q (q (w 0x21ca0fdc907001e 0x26dc5e387011b06 0x25f443587c702fe 0x10cc43b417f92e2) (w 0x354c46f86131182 0x35cc2d185570732 0x1b94376897f10ea 0x9446878e83047a)) (q (w 0x21ac10187c70e56 0x25c44be88bb02fe 0x179406f898b03f6 0x3c483803b0d5a) (w 0x5fe180831c8077 0x7ee036807703a1 0x82404482eb0191 0x25643ed81d084a3))))))) (q (q (q (q (q (q (w 0x1b9474942638c86 0x8f4117426f9092 0xea146c5e505c2 0x74201dce850dee) (w 0x21242128281063e 0x18fc11f90cd12b2 0xa7639585e50bda 0x24ac24189110649)) (q (w 0x191411f86090c16 0x1ac16042b38bda 0x39ea160c00f0076 0xb9e01d89070326) (w 0x253c65e80d10c5d 0x1a3c7548ac10012 0x1d3c383880f1c6e 0x1bdc035898b1e52))) (q (q (w 0x241c213800f05ce 0x1d9a068c03b0582 0xfac5ce42e78bda 0x10f4520815100f6) (w 0x21cc59287011132 0x26c45bd894514b2 0xb9c37b856d1176 0x109c58680d10e26)) (q (w 0x1ac16084370ca2 0x346483800f0076 0x1ab42f287dd00f9 0x1ca203ec2f70eb2) (w 0x241c01d807d01a2 0x514798403b9d0a 0x34621887db00d2 0x241c01d847d1cf5)))) (q (q (q (w 0x11f4294813c82a3 0xb06483800f0076 0x1efc84e84430f99 0x3dfc40b801f0466) (w 0x21ec1b489f9150e 0x22ec380861910e6 0x1c5c2bb852d10d6 0x25fc2cf88871df2)) (q (w 0x25c45e3897716f6 0x14a44da8983117e 0x54401d800f0582 0x3ac200fce850dee) (w 0x1bfc00f85e503de 0x16aa00fc03b120e 0x22bc4ee8c83066a 0x754518898b122e))) (q (q (w 0x22144bf4151936a 0x261c45d897711be 0x11f415981510dee 0x210c73082250a52) (w 0x1ac3ad89391d0a 0x241c007803b003e 0x298c3a0400fa1ba 0x3cd43e083110626)) (q (w 0xd940f5828b12ea 0x21f43c688010c76 0xcec3ae887314aa 0x10841f385ae803f) (w 0xb7c165403b8932 0x1aec11e83b5014e 0x7562418e5082a3 0x422465e8431088d))))) (q (q (q (q (w 0x7ae2c6870d0b1a 0xa020f7d08b0e61 0x2b1471842c19322 0x7b445e42cb8e22) (w 0xb2c2a542e78f3a 0xc36324892a8617 0x2f02188c93f1285 0x9e418843138602)) (q (w 0xc6e6d087088623 0x69a18fc57119ad 0x20620bdc5c502f6 0x69e65784b91dea) (w 0xf5e4b8806b1175 0x29546c186850e3d 0x841fc43e78ada 0x29541828d830e3e))) (q (q (w 0x1ac46540218ada 0xd7e1af871a87f3 0x9c06f86b50c81 0xf740938dd8804f) (w 0x221eec8bf0efa 0x2662178c70d05e2 0x10bc0a543f987f2 0x1c1c274905f0722)) (q (w 0x1a9c78944258b2a 0xe640da87471a0e 0x168c2a787070e26 0x147c42f8b34836b) (w 0x3502219c123175e 0x18041f18103009e 0x180c30280cb0826 0x344c080846d1c52)))) (q (q (q (w 0x56407181911a0e 0x1a9c3a383b70866 0xb3487886750d8e 0x6d48418ef706ae) (w 0x22fc27b88fd1dea 0x15844c187070e26 0x21f43d588010a9e 0x21a443d8a95102e)) (q (w 0x17c02d805710f2 0x13a456685a31af6 0x12f44b88f01001e 0x1f620c8c97d130e) (w 0xfac33e43e380c2 0xbac3bc443d9b3e 0x1cfc054849f1d12 0x1c42221ce390e86))) (q (q (w 0x236222fc06900e2 0x36842ba881b087a 0x2a5440b8511122e 0x3b221ec54f0ac2) (w 0xed474486130f2a 0x413483e815881db 0x16c02f81b50866 0x2e0c25e854f1af6)) (q (w 0x3c2748d27159a 0x205c43e87ab1002 0x80c0d1887910d2 0x6d6380887b152a) (w 0x221dacd1b10fd 0x36443598eff0b06 0x6a40bb833288c3 0x164c045806900e2)))))) (q (q (q (q (q (w 0x11ba199c2f9134e 0x2a541b58d750aea 0x20f41f1446390f6 0x12c443e878d1af6) (w 0x11be3a78d8888db 0x261a24fc0851ba9 0x42d2268ca1d0df6 0x9c42198457216e)) (q (w 0x111400d8b83063e 0x12f44b481ed0346 0x13a44c1897d11fa 0x21ec54a8817001e) (w 0x135645f833b0e02 0x237a26ec21b14f9 0x259227cc97d192a 0x68c0ae831f01ce))) (q (q (w 0x2a540f690b504e2 0x21f43d5843b10f6 0xb8a27dc33b0e02 0x13ac0a5845f0122) (w 0x13ec47e8143028a 0x260c4be8d491132 0xcec380887d0f56 0x3c4b58123117e)) (q (w 0x147c06c83068123 0x17bc1d584a50de2 0x12a43a78ccf165e 0x127a06cc4e90e0e) (w 0x10ca183c2f508be 0x9c45c18d7b00be 0x3c27481ed09f6 0x1c0443d8a95102e)))) (q (q (q (w 0x22621d5c4bd0676 0x1c440918d49060e 0x10bc10583a71486 0x13e41d588fd195a) (w 0x3c274898312fa 0xcec380887d0f56 0x1d1a183c48d117e 0x348c4b443ab948a)) (q (w 0x25c2219c4130ed6 0x1bdc0dac8fd036a 0x10c428f8145126e 0x516007852309d2) (w 0x3a4c44c83910295 0x1c1c4b881b51d2a 0x21a443d8a95001e 0x12720dac70110f2))) (q (q (w 0x1bdc46f897101e2 0x1276380887d0f1a 0x261c4bb81450369 0x218c24e85950dee) (w 0xcbc380887910d2 0x3c29185271dbe 0x3a0a2c729120e 0x7f423141b58a4e)) (q (w 0x20f4531827488c7 0x35ec168805b04ee 0xd9410185390516 0x25c425e801f100e) (w 0x13a44c389771316 0x21f43c68801117e 0x19a400785231dbe 0xcbc380887314aa))))) (q (q (q (q (w 0x1ca437b8145036a 0x163434b8d6c803f 0x2fa406e8af3028b 0x3762f68707056e) (w 0x3c291858b003d 0x9d63a78316803f 0x13540a88b0b0295 0x1114030805b1132)) (q (w 0x25ac28f84130862 0x12f418384f90122 0x261c4bb88bb1316 0x7c13a852309d2) (w 0x21ec40b800f120e 0x1bdc0da832f0e02 0x3c291858b0e52 0xc6a00fc00f0a42))) (q (q (w 0x149c76f40918516 0x1bdc1eb414b801e 0x1bdc0c842778772 0x21ec54a801f18d2) (w 0x53c20790e10e02 0x148c39489370296 0xea0c8d097001e 0x12f436886c705a2)) (q (w 0xee1018c69159a 0x60c30a87950501 0x71c06141838216 0xec44f41c78cca) (w 0x21a443d8a951d2a 0x2292145c70110f2 0x21a414589cf0a12 0x2762145c70110f2)))) (q (q (q (w 0xa2c4558a071a3a 0x138414c855f038e 0xa41f58e290b1a 0x1fcc3b984030056) (w 0x43c433a818303a2 0x6cc3578eed0c82 0x183c27485110322 0x205c00f89070a46)) (q (w 0x52c870870110f6 0x27d400782b70e0e 0x262c18f83b48057 0x153c21e86f70346) (w 0x22fc0078c69159a 0x21ec54a887d1002 0x218c49b90970e02 0x21a40a7840f0e52))) (q (q (w 0x7420c1c70110f2 0x3c740a183eb0ee6 0x11dc219881b0a3e 0x2b3401d85610a9e) (w 0x7c307851118d2 0x6cc43d8a95102e 0x21a443184e91dda 0x241c291870110f2)) (q (w 0x163201dc203001e 0x25ac33e81d10806 0x2392145c64f09d6 0x148c01d89dd08c6) (w 0x41c201dc701001e 0xec394430794d6 0x148c00f8183117e 0x28c201dc14b001e)))))))) (q (q (q (q (q (q (q (w 0xec4798a0708c6 0x13a40c18eed0516 0x22fc00f89070a46 0x27d4007814b0e02) (w 0xae0a590e10056 0x1c404382eb017d 0x50c25681d109ca 0x10bc0e581d31d12)) (q (w 0xee216851f0d72 0x438400f81910305 0x1ae42f0803b0296 0x13a448385230056) (w 0x25fa015c9f5001e 0xfec11f83eb169a 0x237c40187770cfa 0xc7c2b08575166a))) (q (q (w 0x22fc13881a31706 0x7b425e85111306 0x230442a86248307 0x1ddc13c811b0f2a) (w 0x191411f8de48323 0x37ec52c897f0cea 0x64446f85750397 0xd43ed84310306)) (q (w 0x177a01ac00f0c1e 0x1d4446f41838396 0xd40c185610aea 0x262c47e84bd03da) (w 0x3c274897712fa 0x1f6c2188624806b 0x1d443ca88c110aa 0x1ddc13c811b12d6)))) (q (q (q (w 0x1ae41d5419189d2 0x46c0c8879501d6 0x241c007877704f2 0x1bdc01a40eb803e) (w 0x9d400f814b0a46 0x425c015800f120e 0x344c78f881a8323 0x153c2b08573102e)) (q (w 0x1c0456685a110f6 0x23dc2de833503f2 0x3c288898b1456 0x60a0e5c4bd117e) (w 0x1bdc46f857503f2 0x9d400f84bd0396 0x241c77681b301d6 0x148c49b800f09d2))) (q (q (w 0x6440a58729001e 0x742015d0970056 0x1c345f483030a86 0x17b4736860b2036) (w 0x189c4da87f3047e 0x148c00f85210056 0x7e00784e9120e 0x200452a8a950121)) (q (w 0x21cc43d839d0746 0x7cc732910910fa 0x25c447e833906ca 0xae45f898312ee) (w 0x1f42308e7b0dee 0x1ca40078523003e 0x118473d4091920e 0xb6a0c1c00f01d7))))) (q (q (q (q (w 0x11b440d87cd157a 0x14e40888da1055a 0x22ec1b28203100e 0x13a4288897712e2) (w 0x21f440088bf0d86 0x2954334887b152a 0x1184197870110e6 0x60c37b800f003e)) (q (w 0x149c0d9852300fa 0x1e941408283001e 0x7c048826f0d5a 0x7a048c729120e) (w 0x19ca075c00f01d6 0x1ab42ab8d3f1092 0xa0418088c08307 0xf041ab812f0552))) (q (q (w 0x1f423081830732 0x1ba42ab412f8236 0x1e541db838b0646 0x368408d8457025e) (w 0x2a5446f8ef504e2 0x21f443d84631002 0x23f4441886b0e02 0x22fc4c1897712e2)) (q (w 0x149c230807d1cf6 0x241c291801f0122 0x4be39486f7001e 0x155c73680930011) (w 0x111c19182430dda 0x1af432784eb0c26 0x21ac380846311be 0x13a477688bf12e2)))) (q (q (q (w 0x39ec37b800f0a4e 0x1ab43d282810f2a 0x179403e812f04de 0x7c2308091120e) (w 0x26da048c729001e 0x406c17840938dee 0x5c41cc85570e1a 0x11844db85ed183a)) (q (w 0x7c03e80910c4e 0xce400789070a46 0x3ac0da840f0dee 0x241c00f807d13ea) (w 0xa04319809281d7 0x3ac13786ad0f4a 0x241c2918091003e 0x8f416040eb801e))) (q (q (w 0x24c77385ed0c7e 0x244483852301d6 0x7e007801f09d2 0x57a048c11917c5) (w 0x148400f40eb861e 0x364237401f801e 0x3c293832e81b3 0x5c65668986825f)) (q (w 0x34544b88d9103e6 0x168c007897d1316 0x171c2e080090b72 0x5c20c8c6f7003e) (w 0x34546c8817183da 0x168c007897d1316 0x171c2e080090b72 0x17bc1bb41b5803e)))))) (q (q (q (q (q (w 0x16443a782750632 0x6d20e5c4e91b22 0x4be097814b0dee 0x22cc45e910b11a5) (w 0x406c68941b59192 0x74e87085e683a3 0x2440785270322 0x3c00f85c70b82)) (q (w 0xaa097c12f1cf6 0x4bc37b897d217a 0x7c2dc85cb086e 0x26dc1368cf08323) (w 0x64437b897d0056 0x242e585b9001e 0x10dc00f85c70b82 0x5c468a402b825e))) (q (q (w 0x7c2dc85a312fa 0x52c19d81718dee 0x64603e89068297 0x1ada015c02b0296) (w 0x6d20a5d0c304da 0x16e42d181d302e2 0x3c00f85270b96 0x6d62f28cf882e3)) (q (w 0x344c17c84831f2e 0x46c2c9888f095e 0x2a544588e750bba 0x7cc380887b08c6) (w 0x179c45e88b30296 0x10dc2e585a3117e 0xac0b88527025e 0x7c2e385c10012)))) (q (q (q (w 0x6d447c414b801e 0x237c17c867d0906 0x170400486f71132 0x12bc613800f0b8e) (w 0x2a542ec85610bba 0x168c0f6870110f6 0x21ec54a8db1003e 0x5c409785a30e02)) (q (w 0x7c015852703a6 0x24a0a5c14b001e 0x171c2e080090dbe 0x3452049c00f003e) (w 0x10dc049814b0dee 0x1ca400f802b02e2 0x9da049c01f0b72 0x241a0a5c0930056))) (q (q (w 0x172c2dc8987006a 0x4bc3898437003e 0x1bdc0a580930056 0xb9a00fc0930322) (w 0x7c49b402b8406 0x23840f388fe803f 0x148c00f4035886a 0x33c0b9401f801e)) (q (w 0x24e04d81c30382 0x31a097c72d1189 0x31e10489a71212 0x269c06384cf0011) (w 0x415c719414b85f2 0x64610c83d082e3 0x16b46be86670925 0x158c16888710f9e))))) (q (q (q (q (w 0x6d610184bd0ad6 0x1ffc5ca8a9512a5 0x1d7c0da41c18ff6 0x80c05e81c10786) (w 0xe440f741b581f2 0x7cc2ed897e8387 0x168c28a8d152092 0x1d2438389810cea)) (q (w 0x261c0168a69119e 0x15b44c585611312 0x40347eb863483a7 0x2a1c03290ce83df) (w 0x210440087ab0f1a 0x3e42ee8d7d1096 0xd5c53a40658406 0x80c1958b7d0487))) (q (q (w 0xf741428f3c84db 0x9c640087ab0f1a 0x35f4425805b00be 0x80c07c832b0bba) (w 0xa2e2d188ce84ef 0x3e413684bd04ee 0x243c3a48caa84ef 0x9b41cc83a104ee)) (q (w 0xf74826426d81f2 0x17c13bc8010f56 0x17746be884b00b6 0x80c07c832b097a) (w 0x53c136854a855b 0x74c27b85d10ac2 0x14cc459426d886e 0xf02160c8cf0b96)))) (q (q (q (w 0xcac42588010486 0xb6c14585dc85b7 0x12f42b082c103e6 0xa2c1d082c08517) (w 0x3b2c7ba428b8ac2 0xb342d88827014e 0xd4c1758f508583 0x6b400880d1104e)) (q (w 0x172c05c83571812 0x2e416084f50023 0x3a241f242db8b96 0x18a178c0850112) (w 0x1ffc5438b27152a 0x18e07f87f90ff6 0xb0400882db077e 0x172c09f80b905e2))) (q (q (w 0x13448a88ad1eca 0xcac0c685610a22 0x74c14588d5144e 0x4613688bf086e) (w 0x1ec440e87bd0125 0x12342d682bf1096 0x21c445685350fa6 0x174416682d705a2)) (q (w 0xd840f98a27031a 0x68c5fb8350809b 0x2a1c4348a950da2 0x38ac3fc87fd0ffe) (w 0x2f45be8361009a 0x7cc19584bd086e 0x1361ac804c8127 0x24c03183c30782))))))) (w 0x158c389801103e6 0x2354513832b0ad6 0x22fc21b81d30516 0x1184da))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805979735667294212),(4,14631420108),(6,119860593524871),(7,1736825),(8,189339001015399630065386017413170681319619424149815349),(11,10330428900450345598981),(14,1315106069726666765),(15,1761401),(16,8458074323586180646774985300869164),(18,103363288014900),(19,1139543212245573684),(21,67405547408241969445740569),(22,2040039),(24,633901773564567417596147302600),(26,864778000343506977),(28,2150158270771006118231380328521732),(29,39881525664830160638866940127193063583),(30,9961593105865477586959),(31,84627500849881825581146119),(32,2676386185774709464267592315297127717306802229),(33,381133200089176662834775445725604055498756),(35,614075084644440797446239076404),(36,113262516691087),(38,102033335815360645057948553533522352779646063427170724334105141279),(40,18135916674775919785852948),(44,84626873552489231146950663),(46,84627943571735745849860101),(50,144295842370683777344538342913413424078873),(51,70126220951342273057243279),(52,9731907719),(53,12953264180),(54,13490004103),(55,596749968981847515467665702964),(56,9731907717),(57,9482765994895569223732),(58,10268778629),(59,13490004101),(60,626459623230327427493937692812),(61,13490069641),(62,132506655056065),(63,76473708761184221747839096),(64,30528070422134866594439173),(65,45199187740554295383354310704821764100),(72,8449599695888791609477),(74,1471364104500573205507802627010985283549483533392059416629),(75,108313439240333),(76,70126146921143557438939268),(79,6653244428708837631189820144926745),(80,1044962122311000199),(81,59848285179029953738506375),(82,102266461061265),(87,113260906021007),(91,702645110458204181),(93,25692182676224067458203656),(94,19647332230746031970844692),(99,596752993067360545410701729928),(104,1040449722094067847),(105,139103321989175),(106,9445858997602965242055),(107,7822320292946741272648),(108,626470203914081488084904976437),(109,2292169806059954760057502753415200),(110,42041703719476843025592539998041260085),(111,1139543212849553460),(112,7748474770410060284051),(117,693264860184836124417257054216),(118,39881383628532441987002146744643420212),(121,185593171259553455371316780602849397089811107699417101),(125,9445858971761623122092),(128,207993875794555023565875363844),(129,1044931881714614408),(130,84122639949876),(131,86321663205428),(133,117107988783156),(135,86321931657268),(136,14020088499305101885472),(137,103364361756724),(138,551303958872552108944966869015059511828486),(139,86321663090740),(141,117108525670452),(142,117107988668468),(143,28135088594244468842746278435938309666441152282668),(144,1139537714687434953),(148,309519165702374330993159348249),(149,389329885011952274136308944037612114558990),(151,7822122132364113715224),(153,1753143),(155,212945636025492529259076435972),(156,8523364151436311257238),(158,76171182113334440823947316),(162,626470203987899995624784437454),(164,37783101282034714451451936),(165,72845824132860907231518856),(166,5030587293579843824550280906702968),(168,127005338362001),(169,4503227304565244822947025931870261),(170,9150598493086072537208),(177,8191322758108935364761),(181,614087172869493162724177911881),(184,626470506366942364320038092964),(186,227799103071303192964608630789),(189,8080390062947131596852),(190,19647258425753687946420244),(191,103366643712052),(192,41875225651923098187490784342059417740),(193,623994626103868130385955635372),(194,707149264204210309),(195,2040049),(196,116010960257179),(197,77380107928421827247038610),(200,7121298999746992775321),(201,626470203951006506377652371649),(204,67102393467518591308046478),(205,16980517057),(207,12987016787981905403921),(208,1139543211305935005),(209,12987016787981033013279),(211,8215247431306696700396243467370527),(213,567611759503734255396903468784800263159852),(216,8892371100950236561460),(218,10323037385190036347800724500741084810663700979737),(219,170159960956072912572372015517330179301396),(220,170157800778038081394164535987384625602564),(223,130869688240410236721250326),(224,6510915955380102107651694827659289),(225,76473782453566780523004061),(227,4219177004745284363123610434470021),(228,84931650928313030515466272),(229,1139528917520588993),(230,557121078272726585324201902213),(231,15385039467770274029593),(232,69219120722232883017269396),(233,39881200980361704985540437460145152054),(234,1135039063399112893),(235,1139536614906896470),(237,8191142586633432547473),(241,1080973871396167761),(242,96716463925153882997776413),(245,39881525659877796018797595662346272900),(247,279807698175894996663237279761),(251,9150287705672744706081),(253,127007083085961),(255,1008889889078911009),(263,61662227279252760223203473),(264,7932969233844632977544),(272,9150553418602596302968),(273,96768164659336),(274,1153045212618170420),(276,10810269444492654731308),(277,32040297616812779986280454),(279,127555161342088),(280,11363649243757330726917),(281,1315079681447600132),(282,1315106069726666756),(283,139104060186676),(284,11611185285),(285,15369347237),(286,15503581351),(287,15369281588),(288,15369281669),(289,139104932823101),(290,136896043286552),(291,9445732870972190982304),(292,5192923328738741700998736051929141),(293,20771479608897131068781455433684934681),(295,17614360242809067532637432951517421589),(296,7674624744820420255880),(297,11953940565911115702276),(298,11745419399),(299,2039895),(300,1085491220020060320),(301,1139542661952815261),(302,126456656355462),(303,1121518365959504032),(304,11208532105),(305,8523427204579470901394),(306,14227923028),(307,16712016073),(308,127554490237064),(309,127555161342116),(310,23112671022387650154466064462988392370938497638425),(311,1085494518688899231),(312,324018750519761019520660949751326317352052903821492228),(313,127555161325704),(314,9335133492215625195713),(315,324019390027097042060798242183677367295336591868870660),(316,106115556941876),(318,132506655138007),(319,6936777502618954014772),(320,12483674284),(322,792374714829082662683344633876),(325,344407131906356399085349419657464964882456),(326,132506654728328),(328,99136086627470547662479430),(329,67705454271614328515248181),(331,106115557081140),(334,1085494519158874164),(335,130307698565256),(336,70126147164360480325681288),(338,8744747577974843482260),(342,153825244086834825594726164830968244248601),(343,86440004095051986280595478),(345,72544072604080680618958900),(347,1139542661952872654),(349,1153027620096680081),(351,10268844169),(354,11363577191111229612061),(355,140754468716764),(357,594278322173016961999220916356),(361,96718677547953526489161745),(366,12953460911),(367,11879702673),(368,16174686383),(369,544751954929949145337651363976),(370,132504104698031),(371,67405547408241969445994529),(372,12953460909),(373,11879686289),(374,1085495065156059188),(375,77380144830940816575168676),(376,549693740342265190276438007928),(377,671105071203450965),(378,12953460881),(379,16174817457),(380,16174686353),(381,9445818439364976550033),(382,8892371093252916764838),(384,12550823988),(385,12013690932),(386,1878069770600488980),(387,239478005799084820490659234402415346549747235487424518),(388,636364051456599902217600827444),(389,337599989369253964814856778207276089622660),(390,574473397053909695616869638196),(392,72543998654944558195810356),(393,1017933926738911284),(396,77380587588827383294763201),(397,479138343962291096286975437379767795712031),(398,103366039732276),(400,97867541938228),(401,846774597487591476),(402,103365100077108),(409,4888588138900140073680389195046965),(419,623994323171292798251346698293),(420,57430950143215849929097358),(421,633898146417930431326113570884),(422,1008927826794635420),(425,594280740024611149213982761113),(426,96716463925156082155429920),(431,1711436584052023349),(440,307041168527758110209454997532),(441,96718677547956825695363104),(442,77379665039883584414122000),(444,103916399468596),(445,139100906020916),(446,1121502422705111185),(447,106115557072948),(448,240188175866946180767973294100),(449,9335133490564880826420),(454,139100905906228),(455,139100905775156),(456,139100905914525),(457,7084410015748688412725),(458,12986944727637813354513),(467,968380033428332691),(468,106115691282591),(470,58337644381824382372290701),(473,633901772715913588719293292701),(475,105565935476894),(478,210469454010727376716709494813),(483,8892199941621991964832),(484,137455128289455),(485,1126030763626078369),(486,4612122911575734722585),(487,9335137999664952705213),(490,17181909221),(491,35187996393496),(492,1153045212618539165),(494,8215069165220513699564082417418244),(495,262473514794756239832910438404),(496,252565763055637102942576877574),(497,2271810634803806764752606127603721),(498,4503165401215313196312055503683704),(499,8458666062854410707669097753575468),(500,8296198800007900205067314068193305),(502,1531277205324800073),(504,1117019159009239113),(505,8892375605649576943782),(506,869299194304897169),(507,1531279404347588613),(508,1026875694917255192),(509,12027736550504854511622),(514,1031444175261311109),(516,1026937276964864197),(517,13135108711154585501781),(518,1026932878649892996),(519,1008893188150665249),(520,1026937276964839556),(522,65968618546274667738533336743011336213),(525,626472621212241802047096029268),(526,527425932572828993108897931316),(527,99136086640974748669124625),(528,1648378493358686254),(530,5131999340088937375694972773343345),(532,302206469128548619865072564063342731255860),(533,1071984270166794375),(535,8191322758109539328135),(540,76171182104311844110925957),(541,84627500849889521692753925),(545,5192915901098505997706691645513873),(547,9798992004),(548,8191322758109136986262),(551,102762421323924269040902169),(555,15053020595190753755202),(556,5030423864941664675653106268643384),(557,9445859002551438655694),(559,131951194415241),(560,1139543211775811797),(562,17181909193),(563,10330469445491778330632),(564,1153027618217533492),(568,8053940326),(570,586817734834426487486341054496),(574,139103724904663),(575,1008892088639037473),(576,139104395968575),(578,116561655931021),(580,981897982155620454),(583,8892344039765556953224),(587,13577312604388730724423),(589,4095636594410358423596),(593,2150098845719631791801134525636612),(595,11363757335096324431892),(597,131402243891334),(604,12986944723789791436832),(605,4612194978516762591264),(610,277323052425788736680382013444),(611,72846340826361249666564148),(616,16108011632),(622,39881383643390443759082513017571754120),(623,9335137992517186986129),(627,139104932700348),(629,120410818732189),(630,532378599793567362925697572997),(633,2535541386515820116629436045139988),(640,27808430103906765410574356),(643,9150296712871999447073),(644,111225344855152481691770897),(646,8855513638850856059080),(650,131956362371276),(669,1153054010187808927),(670,11806208971389683359769),(672,440751388853116100960460701748),(674,65968618546274667738533336743011303429),(680,16174760113),(681,1265580221278101524),(682,3210116310531607601177),(683,76171551048213166906933438),(684,77380587633869427754631340),(685,981902929958609095),(686,1139536614906912820),(692,2535563671855448907461402672087084),(701,12839492374438441771036),(707,1153060607526363293),(708,1116972981668618360),(710,131956026753228),(718,1135030266232471708),(722,17946687563779585761886306535676755988),(724,139103321694260),(730,1013430327111311517),(731,5030423855269040475974830789959702),(737,69219231389185426411004063),(742,116556286443604),(743,37782068079683264107937804),(745,9445872513898733871156),(753,41874982203579477561631076364007342216),(754,16175145191),(756,1153043565095952556),(759,15436906723),(764,13134644792563942072388),(765,105556941905945),(771,9445818464107209818298),(776,10367430497531830239240),(777,103915527053364),(778,959370085729984564),(779,1153060604707446836),(781,619039843300095640392799936662),(785,42041541457720808302102624267456995485),(789,16980582641),(793,132506655170733),(799,1085494519158644788),(800,139100905914420),(802,15638257893),(803,240180014953567493364711079956),(804,124807187562548),(805,1531270604227944453),(806,124805576818740),(807,968361341596360756),(808,15638257865),(809,136905372770529),(811,16175145189),(813,16712016101),(814,15638241481),(815,136902150586440),(816,1044961022799544372),(817,16175145161),(818,936843840987472005),(821,132504104444057),(822,1085493419445878836),(823,240188175608732309326825422865),(824,1315079681447600149),(829,11074052148),(830,8117535783463230349364),(831,37783101241484723672686624),(832,139102986444852),(833,1711436584655921197),(835,12987070831176628543513),(836,11363577188362450542617),(839,1139536063003525172),(841,20771479608895619210494628599620116500),(847,7674633752569565028492),(848,9335174029560946065580),(849,1135039063399170220),(850,1135037413527888044),(853,1139542110049198132),(855,72544072581568179503227039),(857,139104395911375),(864,1080995317645164718),(869,67958505452747866653790152214800703496),(873,77378632022200064992854032),(874,9298199461219823001693),(875,64987289931640292439728278),(877,1085497267937902644),(878,8892402629997059768496),(883,905307646063476821),(889,41210855092472251018873273622220497016),(897,77380107761773794539503632),(900,3925101313739088668212658934113614508121653279),(901,1445708812404367385),(903,1139541012484047021),(906,344406966260224210857573063779643749556303),(908,8194373286363085913980289862074388),(912,13134568225872584286281),(914,6896603643066257636832965005320244),(917,132506654941319),(922,968358592548855860),(925,129757876101284),(926,67101286662874168533590068),(937,138555176222816),(943,96718234826099056733233197),(945,626467786025566787825887985821),(948,15436873824),(952,16711942240),(954,1769950938648330244),(955,959372834509135924),(957,1751958533056086060),(958,1823994134176776196),(959,29318849450111458238210070),(960,1842008532686258180),(961,1117012568181407864),(962,18135953568264067204956180),(963,9297870665461944557601),(964,633897844223621286122969743550),(965,1927573629621936148),(966,3547445),(967,2109568691251538389290972765929480),(968,1319590975911280644),(969,5132066190663524683011429501534240),(970,11611185204),(971,3350797),(972,3350799),(973,3481873),(974,1004420927289032734),(975,1531277205727518788),(978,130856783405215),(980,3514649),(981,3547417),(985,68725181423645),(986,3514653),(987,10268778631),(988,3383583),(989,3514655),(990,3547423),(992,3252517),(994,881488572200653370440024850517),(995,1135023660840230966),(996,30830043577577798159613956),(997,8264825944947502260245),(998,14352044320389790793794),(999,1783483730447679532),(1000,123159664451680),(1001,1819512527466643500),(1002,5608481308422950846488),(1005,15503515783),(1006,9445818464106941358256),(1007,8560127016499953066036),(1009,783720903834050612),(1010,3383607),(1013,3547447),(1014,67103315944335515105501319),(1015,103364630306868),(1016,9335169515514951745656),(1017,127008962683013),(1018,8892253969423082332296),(1024,3547457),(1025,3252551),(1027,96718677692073663508422681),(1028,1878069770868924493),(1030,1135023664799686749),(1031,139101979811892),(1033,12138466567739165966416),(1034,3481929),(1035,3514697),(1036,14942340130748496445506),(1037,262472003637517751443241058334),(1039,3318109),(1040,1044961568394117254),(1041,127008962560166),(1042,13318932063474063417350),(1044,309514329408669435185888149524),(1046,4462669912998103529001676059066508),(1048,34155733486830477845659665),(1050,2515281262251981731506388558430236),(1051,16644833376),(1052,96718677547953526690521113),(1053,25691887528330433447272470),(1057,1153054011261984961),(1059,4612194980716792684617),(1060,132506655146159),(1062,1139538264443338925),(1063,84122438541365),(1064,3481957),(1066,124807187431476),(1067,954849988058488855),(1068,783716505653289012),(1075,90170222338100),(1076,3481969),(1080,2292174755704676234238833057022001),(1090,37783101282028116576018457),(1094,1878109354898235477),(1096,702640713217089569),(1098,1085493414815014964),(1099,12986944727638216351775),(1104,954848889419833398),(1107,139098758209588),(1114,138554573168781),(1115,8560320698774203703348),(1116,106390084321065883868045337),(1119,67),(1120,103366039601204),(1123,8458131272757476334895087089262644),(1127,139104932839644),(1128,8855392004271011274845),(1133,76473413563732299667996829),(1134,8855139800492855173141),(1137,9335079439120800653364),(1149,1044961570743156872),(1152,1044945627421900945),(1155,1884281),(1157,5111711971772292256281481385705525),(1165,139104396042430),(1167,11437274089914821238809),(1169,7932969229994395156504),(1170,1117003217701371920),(1171,11806208971939372064785),(1172,11806208974138932191257),(1173,70126147164364328548991125),(1174,117110606028852),(1175,37782510824072227158482973),(1176,132504104468532),(1177,76171477175631088907124789),(1178,106113543675956),(1181,77380587633869427754893516),(1182,343039356096065238184764990541848325955637),(1183,1080950232232017972),(1187,693275741587137333050879500313),(1188,9335020892328060756020),(1191,8154415732221512163463),(1193,58491711151697928791387780509860093977),(1195,29319587432472646057697300),(1198,1139531665762648237),(1199,8560320689428623818916),(1201,126455515504777),(1203,84627500849890621204365319),(1205,1080985420899664029),(1206,122406174453910658544091140),(1207,2292169798806215334382848591446033),(1209,117658347577367),(1218,15089914069593136472110),(1222,1116958682648092697),(1223,309519165702320285048851537928),(1224,124258908332084),(1226,15385147538217069944852),(1231,14499438108649850052614),(1234,842263300809064500),(1235,72845344589573134576918664),(1236,8560320682279046381620),(1238,9445872498503692271774),(1241,96717644530288698296041501),(1244,12986944727638752878617),(1247,77380144799411770892738717),(1248,1878069771674361916),(1250,1116972980930379896),(1251,139104396026076),(1268,116556286296119),(1273,8322211925),(1275,5030515478852723785504544193970192),(1276,1032479775533247784055673954340),(1279,14362280022),(1282,125732454690528032190963780),(1291,37783101291044113534853193),(1293,37783101282034715055530057),(1298,262473513872351470606270898180),(1302,279803768465896889575868178452),(1306,96716463916146683877253149),(1308,5132068674705623946038599567777845),(1309,2892057),(1310,1961803823506102849459480448224586518935529353112981749766),(1311,37782510945682611908288544),(1313,7933032301282316247190),(1314,12953575596),(1315,3416421),(1316,34156213174255431426113604),(1321,10367349423391681855510),(1322,3416445),(1323,126035128817739416312676405),(1331,12544240884268099248148),(1332,139104932954332),(1334,9150310206077084893214),(1335,227799103182078234648912281620),(1337,1753174),(1338,139104932823228),(1339,2150175606465101724096830399414301),(1340,1121501866774675520),(1342,4868332964281059952614886513688712),(1343,14647043593583743614985),(1344,1878069771674361948),(1345,1153058957990305951),(1346,141295566651456),(1347,3416405),(1348,111527576292024697709862929),(1349,1873550777474744352),(1350,34155881083312061513474077),(1354,3514721),(1355,2892097),(1356,19647332235249631598247968),(1357,1878031834496139284),(1359,14362288182),(1360,1531292598487195668),(1364,136353737678968),(1365,1153027620096704657),(1373,262470492037476332793191841836),(1375,6653175107998081659955541432721481),(1378,968384434159108228),(1379,693272114366997164340728242193),(1380,16644243480),(1384,3416373),(1385,9445872508949925167261),(1386,76472749435906351315771549),(1387,633901773896662860164956135581),(1388,3136252768095167610900),(1389,45036065863373136742350880),(1392,2924885),(1394,19647258430257288647573536),(1395,29319845709414273399390228),(1396,3514709),(1397,16980582632),(1398,9297843613625530097688),(1401,9335052421375286984858),(1403,626472924366119513522418909340),(1404,86871620378757),(1405,72846562326919316090921136),(1406,57123774357347710670127124),(1408,77380587377135657128534169),(1411,4612100382582213353492),(1413,106115557081245),(1415,37782326334113491791937556),(1416,940931148534558564588303261728),(1418,1153043563350843549),(1420,1157562007659642944),(1422,117661971939383),(1425,711652310518341665),(1426,12987016787981905371153),(1427,3449161),(1428,257520848090832965900827885576),(1429,1531276106215890964),(1430,257520848090801439051752808456),(1431,140754468847838),(1433,954848886466486293),(1434,14610298737421724516418),(1439,194072191664188),(1440,4612122918174146920480),(1441,309510700675734118446720516104),(1442,37783101322569309785497660),(1445,32644834507269867032854596),(1448,12581147876616525348872),(1450,1589824000480419869),(1452,1139531116677685405),(1455,9335097462319832735908),(1461,229254349103172),(1463,131407143190700),(1464,2292152473388247490218667104722969),(1465,240188780772618394743259725856),(1469,1080989263283986486),(1473,12987016787981905764384),(1474,12987016787981905420305),(1478,66498779238544706425299091),(1479,176480005619772),(1480,37782916652445147639250976),(1482,3449113),(1483,15975173132047370936345),(1484,1531279404817883209),(1485,1010191112170186327141122588703),(1487,1873612350461542432),(1489,14647012062339038109700),(1490,574473397570256365454703108116),(1491,37782326446708430479990809),(1494,4612122914324849532953),(1495,14647012049144898576388),(1497,279796514173050885457527865361),(1498,34155733486841473699938324),(1500,208923115102300),(1501,126039077015523863183728732),(1502,8191196629828961018006),(1503,8855464086055177527368),(1506,4612100385330992422932),(1508,11806713380046446723104),(1511,229254349103124),(1512,4612100396326712680473),(1514,1711436585461260333),(1515,2531609),(1519,2924873),(1520,279807698323500492044639010848),(1522,11363577185613537116185),(1524,1126026915805282482),(1525,34156139369260889183625233),(1527,27808430049848174638710804),(1529,10330793705214771929108),(1530,279804977834523939713378205728),(1532,7379400274594278998037),(1534,2292184664665230442980263334379552),(1537,139104932921537),(1538,2695449),(1540,8117414155484079988869),(1543,4612194980717128228937),(1544,240188175866946180767973277704),(1545,9335097462319832473764),(1546,186930197864468),(1547,864776896871931929),(1548,1265562078530797588),(1550,1085494519158989007),(1552,1153039715060154527),(1553,16913186940),(1554,160950945523554989120541605908),(1559,45640344274198570702413844),(1560,154487558414356),(1561,123314344747336099095494722),(1562,130856582103199),(1563,140754468847806),(1564,472918787079029052231194509337),(1571,84626873647068671813681157),(1572,1044962122310688903),(1574,1878034033720860692),(1579,37783101264017566357487648),(1588,106389641527147772022104089),(1590,6653437518339196800118881595760708),(1591,227806659411078104409348145160),(1592,954848893111279751),(1595,74959156763273936035553305),(1598,1085485720649588893),(1599,9298059818841827450941),(1600,1153043562075881631),(1604,309519165702428384634584989728),(1606,99136086640987943144554504),(1607,14942159953224739758086),(1613,123314603042287727034376258),(1616,633901772937315061547809603740),(1623,12986944727088862855199),(1624,84627943571735746252578835),(1626,1117015317564457080),(1627,77380587624848482054406264),(1628,227806658968459833280643145748),(1629,139102650900639),(1630,120410953269398),(1634,9150589481488032718968),(1639,139103120662718),(1647,9150553421901131186296),(1650,2453374650066725551208452731874227051252883464),(1652,139104396099806),(1655,11437233557518913232918),(1658,1878056576125411405),(1667,168797668150216573936684183442075429158916),(1670,8781695141208057897161),(1671,1085494518957662409),(1672,1080986520544739358),(1673,990910129817288852),(1675,108312969494662),(1677,96718677547955176494858271),(1678,99135754568056224505602065),(1684,1085495069048881318),(1689,4219248806174810695723536633364614),(1690,72845418376549429549342860),(1693,1711436585125814331),(1696,999917329072046230),(1697,160950945671164970507236982804),(1699,9335115471767049961629),(1700,84628386370167902683971601),(1701,132506050896044),(1702,2109568691251464602314677927723016),(1703,41209272787183186882486129329675902996),(1711,160949132097887043033489416200),(1712,1004420928631373854),(1713,1004420927825969182),(1714,139104932954300),(1717,111225787599528250737033264),(1718,71335183677961896652873934),(1720,240186059361313636029634420761),(1722,12987070831177568362525),(1726,240188780329855988082560630792),(1727,70126220933327874010955926),(1729,1878069770600489028),(1730,1080995317645164735),(1733,309519165702428384634585186336),(1734,118211661054084),(1736,139104395894989),(1743,871608923411475773052359835680),(1744,12987070831176427577376),(1745,1067478469435760772),(1748,107605171312670934074556420),(1750,12544240884268098854917),(1752,12986944728737324933137),(1756,37782658519637950900740149),(1763,139102516682909),(1766,8227810860160369786912),(1770,7637744768020833730696),(1772,84628386334138555909193748),(1773,140752388317374),(1781,16712081637),(1787,16712007873),(1789,1589839395522650204),(1792,12544222866020157857817),(1794,1535760462040702996),(1795,1153054010657718447),(1800,126459139768420),(1803,1585388571379499040),(1804,9335178530960543547549),(1806,1531292598890307652),(1808,13023838211936606199833),(1811,8302034753246813757597),(1812,1080994217999245484),(1813,96717644530285399425548319),(1814,93091900179186579986096153),(1817,9335137996365948010660),(1818,1884247),(1819,139101174472756),(1825,126458870366263),(1828,138553901154391),(1832,1135039063399170237),(1833,131957302001805),(1836,16912449560),(1837,37782916796577929578946591),(1840,123709488111775),(1844,62569032400989367489888392),(1846,1044962122311327951),(1851,15385147558008480768045),(1857,1085494519158989001),(1858,1753209),(1860,12819202207),(1861,12987016787981436035104),(1862,16712007905),(1865,1126026915335233695),(1868,12986944727637813633041),(1869,1116958682111189017),(1870,623994626140793147029368209580),(1873,1130524467044843668),(1876,5192923331761425220952177470046368),(1879,37782510914146418796437529),(1880,2031830),(1885,37781330218940710730891296),(1887,1022438075987951764),(1890,3925101313739088702876491449669232917922283552),(1891,117106042126360),(1892,136894969708568),(1893,9150292209824074612856),(1896,25692072022796618007052313),(1899,8032775134194596046447699812532256),(1907,132506655170726),(1910,8523395679382683246727),(1911,84626873547985631385362440),(1914,12986944720490987782175),(1915,96717644530288698027540505),(1917,15384967396431199903769),(1919,139104395968732),(1922,8296198800007900205062366265868313),(1923,1711436585126060123),(1924,106390084249001693230407705),(1926,1711436585125765173),(1928,96718677764131257546375213),(1938,139103322169534),(1947,66498484090646673965162644),(1949,1139537714419056815),(1950,14905446628856175190060),(1961,16644882552),(1967,3568273057008844520987282489614878585668354080),(1975,53199193144132843315757192),(1976,139103724904655),(1978,76472675441731484377055377),(1980,684615317376630808),(1983,1878056575655550996),(1986,9335178522163913654445),(1992,1153053461439013079),(1994,1080981019094589574),(1996,12819341489),(1997,9150287705672744869909),(2002,5111761501465224958596606862622853),(2003,8264843990133075779605),(2005,5829873772402676318229),(2007,309519165702374330993159118865),(2008,122416283436329225825755142),(2013,9150598491985956544632),(2014,9150598490336890331256),(2015,227806659300505728557372325908),(2016,1126036810470269087),(2019,2031703),(2026,240188176051413634149855207444),(2031,37782326334112942036033556),(2032,1126021966526398639),(2033,5111761501465225093730987721425028),(2036,67102725648525156399890567),(2038,8265145769249046364316),(2040,210471872083619435272833515537),(2042,954848891298914397),(2046,108312969576589),(2047,37782510891631169438613533),(2048,12581062299976127127581),(2054,96718234970215894479208465),(2056,34155733495837677100400657),(2057,9335169517714511872120),(2061,1031444175731146949),(2064,139102986444957),(2073,9150666049822886010953),(2076,41210530509533317509903960959219826808),(2082,1085497268072390820),(2086,8194885795656482901275589967519776),(2087,9335083938325132976273),(2089,84627500890423567606513681),(2090,12544276920213017632788),(2092,84627205701971148200394772),(2094,702645111263600673),(2098,16980582505),(2099,136354877866039),(2108,66498779238544706290983045),(2109,716156463324733575),(2111,792310943992125014241544708113),(2112,1116998264529788953),(2114,139103322210519),(2115,84627500890423567606530065),(2116,75566055071188231870718099),(2124,9150485859658302169097),(2125,7674638247921714298889),(2134,12986944719391476154397),(2136,8194885795656482901272291365355549),(2137,3568273057008844520987282489614879135558271005),(2140,15089733919008555704326),(2143,594281345004146902877802709192),(2148,33853833920188962826453008),(2149,15385147562959034818633),(2151,84627943571747291191779350),(2152,126458200227924),(2164,7822320286348798533641),(2167,106691098164737344025075717),(2168,139104060407996),(2170,139102583947318),(2174,72543150154257864512987270),(2187,1711436585126076507),(2188,208923115102268),(2193,9335178530960543432861),(2195,138553901154359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a4c5de81c30dad 0x172c103813f06a6 0x441cc83a1122a 0x9b414588d50e0e) (w 0x4621b856103a6 0xb4031c6fb1439 0x2e64c38a2f0127 0x14bc4bb40118022)) (q (w 0x90c76841c39312 0x358c46742438406 0x90e12183a10a5e 0x22c4008bc90191) (w 0x22b4425820909a6 0x9b680885dd124a 0x6b406481790149 0x824269808b04a2))) (q (q (w 0x12640f78925115a 0x123425a878304da 0x2e8c543864a814b 0x413432386cb0ff2) (w 0x206459a88711576 0x2f42b585631866 0x80c768836101f2 0x2965ac80a482f3)) (q (w 0x2454032c5ad00c9 0xd5c0bc84b5014a 0x289c10185611da2 0x192c5d140a593b6) (w 0x1eac543815f219e 0x1f3c367886f10ca 0x80c07c83610776 0x2b620d6c39b073e)))) (q (q (q (w 0x1df40af801b0032 0x1f8409381310f52 0x6b4344883b0e32 0x1c6200cc20301f2) (w 0x326c00dc819130a 0x1d1c3538019096a 0xe7c1d089150b96 0x289c38380a50732)) (q (w 0x17ec07c82030486 0x15ac2b183b90ac2 0x230a00cc1c3117e 0x2352052c52f0a66) (w 0x2944ed81ad8a62 0x4605c80110032 0x66400878d0509 0x29602b82090295))) (q (q (w 0x2b4c1c8834b20cd 0x28544ed878307de 0x1d2c35981a10b0e 0x443158989138e) (w 0x29445640118ac2 0x287a052d05302be 0x18b41c883cf0d62 0x28543c1869115a6)) (q (w 0x271c3a586b30b0e 0x2e62b080110c4e 0x2e605c81a113b5 0x47c16a828f17f9) (w 0x1fe454c842115a2 0x20647af898510c2 0x47e2b585631866 0x1a5c1108e890dad))))) (q (q (q (q (w 0x1348788c09122a 0x20041e083c306ae 0x1774456884b042e 0x276c25e89c32022) (w 0x3a4c6a3404d945e 0x168c2d68715122a 0x1e0a026c707009a 0x7be5ac8e930ec6)) (q (w 0xab40da85a3122a 0x158408f804d11aa 0x270c513856b0ac6 0x213425e86370c62) (w 0x40cc2f68e6d0e0e 0x2e451789db07e2 0x7ba026c0110c4e 0x17b473687070b96))) (q (q (w 0xe840268988823f 0x47c48a89890656 0xfc481986270ac2 0x2e4517801113b6) (w 0x39b456a858c809b 0x21343b18281196a 0xafc53e411f8bda 0xaf416488ad11aa)) (q (w 0x7841028203085a 0x8f402686210c3e 0xfc42f6811f0552 0x17442b089db2066) (w 0x2e451780110c4e 0x47e5298dd8809b 0x2e8c28f80131b19 0x9343ed811f0246)))) (q (q (q (w 0x2d6435787830c46 0x1f3c03289150b96 0x2f424684b506c2 0x235407c81791da2) (w 0x1bec50f8531084e 0x17441dc85610656 0x270c51380110c4e 0x13421b80b9145e)) (q (w 0x6c61940659312 0x2b9200dc56b0ac6 0x183416b8357045a 0x1a5c1fe88ad21e2) (w 0x2f65178a15209e 0x4c457483f70ef9 0x20ec38c87e1024e 0x6d607c832b0d12))) (q (q (w 0x1e3486782311745 0x1b320f7c0f90f56 0x7bc417886f20aa 0x6d41b083bb0f9e) (w 0x123425a8783017a 0x1d1c07c86a70036 0x1b9c2e58b5911aa 0xcac1d0839b122a)) (q (w 0x289c31387130ac2 0xe643838a2f1386 0x2e400880651312 0x1aa4366401b809a) (w 0x2f940bc85f5096a 0x2b4443488d5142a 0x1fe43fe85310242 0xe7c37d83c3143e)))))) (q (q (q (q (q (w 0x270c51380110656 0x28bc00d82d1009a 0x6b200dc9890172 0x4194026801b0406) (w 0x364465a40118022 0x12fc672401b9dfe 0x1364ed88ad2132 0x444f685610035)) (q (w 0x68c54b904c80cb 0x368c68940b98742 0x448c7ca841b0d2e 0x13ac3578eed0b1a) (w 0x419c05c89150b96 0x13a451385d10772 0x1c1c51783370406 0x27b429388d50a46))) (q (q (w 0x15f44c4881f091a 0x6343898561106a 0x4403289c3144e 0xfec4cf880a8173) (w 0x37205ecb4b0b4a 0x191406ec5ed1cda 0x287c05e8a1502f3 0x4b46a6805b0df6)) (q (w 0xcdc27489c30a22 0x142205ec52313b6 0x163421288ad1512 0x235405e891509d6) (w 0x148c4ed8a2f0a4e 0x3741f840bd996a 0x13a405e86272066 0x32d429189db145e)))) (q (q (q (w 0x11ac23984771312 0x235410180b908a6 0x148c4ed84bd0a4e 0x194517801113da) (w 0x2f637d89888173 0x28e4168849b08e9 0xf041e1875f06b2 0x177442588010e0e)) (q (w 0x3bb47ca8f7481bb 0x6b627485cb02a2 0x24540dac3a11311 0x3d4c30780dd035a) (w 0x235419b8203009a 0x148c4ed84bd0a4e 0x512026ca2f13da 0x40cc1f885ed1cda))) (q (q (w 0x15342a7804d0c4e 0x148c4ed80b908aa 0x28bc00889ed0ac2 0x196315804d80ca) (w 0x20041cc835512f1 0x1774353884b186e 0x27ac4e584bd17c2 0xd5c0f9852f0e92)) (q (w 0x29d433a85a31ac2 0x1942b08a69119e 0x1342928011009a 0x18c429789ca8173) (w 0x2e429285cd13d6 0x46008804d00ca 0x562026c68b0db9 0x1eac00c81e50946))))) (q (q (q (q (w 0x2454425805f1002 0x168c2e585dd1afa 0x3c40fe89c3144e 0xd8c0be4065866e) (w 0x4c43be40b981e2 0x1dfc38c8081024e 0xcdc07881fd06c6 0x270c5138a151312)) (q (w 0x37647a89db145e 0x12f403281791ea5 0x23d451789db01ba 0x6c29185111d8e) (w 0x276a032c9ed09d2 0x5161f880dd9552 0x158447a856f00c9 0x1a741c940658022))) (q (q (w 0x29d43a485150492 0x18ac0168a69119e 0x19400883b90ac2 0x1962888ec68023) (w 0x2f5c052417993da 0x350a0f2c337094e 0x2eba0f7c337082a 0x2cd40f781250a8a)) (q (w 0x1ffc5ca8a951dea 0x80c1b288070ff6 0x289c0da81ef866e 0x90e4ed82319386) (w 0x2cd42fa85f71b3d 0x9341948ba31722 0x1f945938a9504d6 0x1fdc3fd87ff045a)))) (q (q (q (w 0x2041b283731d76 0x572124c203066e 0x12c420c83eb0c22 0x1df47518ba314fe) (w 0x3cf42ab87cf1576 0x9241cc839f0736 0x79404080e301ce 0x289c2e883b91312)) (q (w 0xcdc1018a331386 0x18cc50a84eb0bca 0x9bc2a882810506 0x90c48a85cb0f4a) (w 0x148c4ed8f530d5a 0x15942b8856102f2 0x15d447a856d13da 0x1920f2c0111466))) (q (q (w 0x8c64f689db0462 0x1ae40e88b451429 0x21c2121c7450d4e 0x35ac2ee86c70932) (w 0x21a454a86771e1a 0x1ffc50a903314aa 0xdcc0e887f90ffa 0x3e5412183990076)) (q (w 0x270c51385d11dda 0x28bc25e84e906ca 0x13ac4ed80650406 0x262483389890b96) (w 0xee4f68231122a 0xea0e8c17d1311 0x23d40f2876f0a46 0x15d42b8856513da))))))) (q (q (q (q (q (q (w 0xee42b08a330ada 0x1f1a01dc0110ba2 0x15b42e681e58df6 0x8c6008803b0a4a) (w 0x1c62121c02d224d 0x3e4195883b12da 0x277437d81d28493 0x27bc0168a21101a)) (q (w 0x4401d85250462 0x20ec09882488023 0x14bc00841d38656 0x4601d81870076) (w 0x10fc53f84171669 0x1e8c4088cb102be 0x8c62e485c28077 0x111a124c5cb0d5d))) (q (q (w 0x6620c2d07b030a 0x242c1408e89014e 0x1dc2053c209177a 0x135c00441998022) (w 0x14ac0cc426d899a 0xa1629089ec8333 0xa2e0cc80111412 0x5544d3850717e5)) (q (w 0x137c10e82f90b76 0x3e419b8ac7115a 0x301420f415591aa 0x111a147c337158e) (w 0x26fc00442ad80d2 0x96610682590eae 0x1d347b88f3b0765 0x16d42dc88db1e4a)))) (q (q (q (w 0x446424542c1841a 0xb260048cdf080a 0x8ec34d8c150c19 0x2ba444582c9014e) (w 0x262471687e10f1a 0x3ef473680090116 0x2ecc45686450bda 0x3e419b83b91ea6)) (q (w 0x276c0948a1506ca 0xb045198a2f0a52 0x23542dc85b504b2 0x664504828b0ac2) (w 0x9f47a940a78022 0x12bc3078c6c8253 0x17ac46d880b0af6 0x29fc10e87751066))) (q (q (w 0x32c4456805f00b6 0x1e8c408828f0176 0x285481981cf07de 0x14a40eb874d13b6) (w 0x6344e185110e26 0x16e446a80f9066e 0x24542838129145e 0x44504828b014e)) (q (w 0x74205dc1990ac2 0x141c05d8a3306ca 0xa2c07c80a7122a 0x1fd2053c19911aa) (w 0x14b405340bb857e 0x29e00881991412 0x14847928c3913d9 0xa120e7c33706c6))))) (q (q (q (q (w 0x73c51981d18af2 0x4450488d503ee 0x29e0cc80a711ea 0x29a0ebc2cd0779) (w 0x440cc8a090a5a 0x29e16f8f6e8023 0x666518856d13d5 0x876510856d13c9)) (q (w 0x234212ccaed1189 0xa2e2b090210a4a 0x23b2147d02111bd 0x4b441d42c1a042) (w 0xd5c4c985fb12e2 0x29d4292802b0f3a 0x4b43c2402b919e 0x239c482835703f2))) (q (q (w 0x32ec53a832d1666 0xea164c9792042 0x23641ab81ed1df6 0x32ec53a84bd07de) (w 0x408447788f101ae 0x3e4160828f065a 0xb242b1856b0ade 0x14bc313865b117e)) (q (w 0xac14585250e0a 0x2a1401685610c56 0x4ba015c0110e26 0xac45e90210a4a) (w 0x872015c0110ac2 0xac016852503ca 0x94a015c02d0ed2 0x72c49d40238046)))) (q (q (q (w 0x1c1c00d803b8632 0x444d18561150a 0x23d206bc7130056 0x268c097c56f2042) (w 0x282406b89ed0ac2 0x111a06bc02b0022 0x72e2748eed0fe6 0x79653f8ba302b9)) (q (w 0x41e4042807105c5 0xeb40d4421d8416 0x82c0848177171a 0x22b484c8b2c8213) (w 0x204c04f417793b6 0x276c24c84952066 0x6cc291821d1036 0x28bc4e18a270a22))) (q (q (w 0x2bf483c409f8122 0x16c84c90b90436 0x2be46a084130f1e 0x10dc46a89c31312) (w 0x24446a90331d36 0xfac75187468353 0x8045f08b290d4e 0x87404f88ad2132)) (q (w 0x12f408c85cb0762 0x148c4ed9033145e 0x2ebc0d4409f8122 0x168c2d68457166a) (w 0x12f400989c3144e 0x7b4517852313b6 0x5da08cc8d5122a 0x1f5c24b82d90166)))))) (q (q (q (q (q (w 0xac4341877b1576 0x29544348f0d1ad6 0x2f842ee8841108a 0x27c48a81ed0232) (w 0x270c51380111346 0x19dc2b2857111aa 0x40cc51784bd142a 0x23d4048852313b6)) (q (w 0x28cc2b689ed0aea 0x15840158a0901ae 0x111c7f48d408123 0xec41d3820b19be) (w 0x3d418a409f8b96 0x20a011c2530046 0x18c41fd8001013a 0x20540118c8d0882))) (q (q (w 0x1e8c3d38ad10f36 0x7b445690991a92 0x8a000c12d086e 0x17c3d18d4d15a2) (w 0x8d454d40238876 0x1440ac836d0f46 0x94c6a6805b2172 0x1c3484440238046)) (q (w 0x117c45a808b1ada 0x19c85f84dd018a 0x189c0a285ed1cda 0x410d82f50046) (w 0x28cc4e18511025a 0x24540f68a2f11ea 0x17c421b87971412 0x1f0c402880313da)))) (q (q (q (w 0x206422b87cd166a 0x270c51385a30b5a 0x28bc25e832d122a 0x5bc0de40019412) (w 0x1374386855f0136 0x10042468cb50f06 0xbd485c8d1308ae 0x22b402b805b01c6)) (q (w 0x1ef46a4815d02b2 0x42ee884b0f56 0x13a447a89c3144e 0x4b419681ed13da) (w 0x28bc25e8437122a 0xac438440019412 0x2f547868d6b0d8e 0x1eac52a88691096))) (q (q (w 0x19dc25e87a30f4e 0x6f478681728047 0x210404d87bd14aa 0x16b40d184dd1096) (w 0xc22b87af091a 0x16c07382f52172 0x5740ac88ad00ae 0x19dc04080231a92)) (q (w 0x10dc0008a152066 0x28bc47a89c3144e 0xcb450481ed1466 0x276a000c915025a) (w 0x158400080038a46 0x23544c485650ae2 0x15d447a8091013e 0x35c519856d13da))))) (q (q (q (q (w 0xac00889a31412 0x8e03e8f528003 0xac00889a30002 0xae06989888003) (w 0xac51981d111e9 0x14600080111346 0x254271847912bd 0xba41c2823b00ce)) (q (w 0x39b43c48a450762 0x16e483385ed0c8a 0x26243ad821f0a52 0x1241c2809480cf) (w 0x13346ed8cbd0bd2 0x22b420982f51f7a 0x3dfc408841f087e 0x19c50a903307de))) (q (q (w 0x276c29089ed01f2 0x87c7138529095e 0x15842dc875b00a2 0x400889a311aa) (w 0x210c7a94051945e 0x444d180010eda 0x6000852b00a2 0x5e2028cec713d9)) (q (w 0x28cc0978067829e 0x444d18a090ac2 0x2a1458040118002 0x268c10c8a330712) (w 0x442b680508103 0x40a785111412 0x429980010a5a 0x27b45c180028003)))) (q (q (q (w 0x464ca8eaf1082 0x27b454287070075 0x353a01dc7130772 0xcb401d80519976) (w 0x262407881f90002 0xee47a8a0911aa 0x7e4000832d0021 0x276a008c36f01e2)) (q (w 0x444c4408398ae 0x282401d8a33145e 0x362008c8d511ea 0x14201dc2b70b8e) (w 0x3c40fc8001065a 0xec028c9ed1312 0x4447a8a0911aa 0xec13a80508077))) (q (q (w 0xee46a88f51412 0x7e40008aa90105 0xec2ce8a3306de 0x282446a88f50022) (w 0x1c47344011945e 0x2a40ee8cdf010a 0x147a01dc2f50416 0x2452028c4f10286)) (q (w 0x41968cbb1faa 0x371c4f680f91412 0x20e4c488d50022 0x111a045d0ef0371) (w 0x24610e8cdf0212 0xea466f807113ed 0x10b4054803b0a3e 0x2442c9896b198a)))))))) (q (q (q (q (q (q (q (w 0x13a410588ad01a2 0x22e0458b828077 0x362c64487ab01d5 0x1845928a151096) (w 0x148c01d81cb13b6 0x235400085cb074e 0xad4095403b945e 0x1eb43e783a50652)) (q (w 0x39dc0ae835f14fe 0x1fac3d587bd14aa 0xe04425884101ce 0x4b419684bd1706) (w 0x401d89150006 0x63451789c3144e 0x22a001c8d5065a 0xee19684bd0292))) (q (q (w 0x7746bf8041015d 0x109c3288cbd1486 0x82c1d383b10b96 0x3e41d381fb185e) (w 0x3e401d89db1a9e 0x28bc000800313da 0x54a001c8d5065a 0x22b42e583b1074e)) (q (w 0xc0f68201122a 0x28cc00888d520ce 0x8c4c48a090106 0x164c2c280088007) (w 0x426425f8c108023 0x28f2011c9db115a 0x4c409388010f56 0x2dc41c0884b073e)))) (q (q (q (w 0xee10184bd18d2 0x74c3d18175188d 0x1060788363179e 0x276c020852313d9) (w 0x41b180f10076 0x235410189c3144e 0x3cf4826403b945e 0x259c093805f0efa)) (q (w 0x80c1c0801902be 0x212c3d58801097a 0xc9c843404198d2 0x212c3d588ad1062) (w 0x420451789db18d2 0x6b47a940839346 0xb44021408b8b2a 0x10e29e891f0df6))) (q (q (w 0x10c48a808b0105 0x1fac3d580f501ce 0x80c634884b1002 0x276c02080f913da) (w 0x28244d19081145e 0x10e0008a271386 0x10c519836518ad 0x28bc101800113b6)) (q (w 0x9c2021ca091346 0xe0442590ef0262 0x80c41884c3164a 0x1a7c140408381f2) (w 0xbc45de84af04a2 0x4c8778cdf0bbe 0x9da045c2090b96 0x2cac5f7882f0262))))) (q (q (q (q (w 0x17642ef84b51036 0x24607c82031d16 0x4134867813107b9 0x24442588010f56) (w 0x2e8c5f740918406 0xe6c1cf83610f9e 0x6cc045809103a6 0x3e410189c30a22)) (q (w 0x289c5178083115a 0x20c4928d4f0002 0x10c29189ed01f2 0x289c000803b11ea) (w 0x28bc46a82032102 0x262450480031346 0x11847ef8a328077 0x405c89150b96))) (q (q (w 0x3c44d183630406 0x6a021c8d511ea 0x65a041c6b30fe2 0x1f843da819501e6) (w 0x27b42db82c5025a 0x80c84080010086 0x23d407889a306c6 0x33c537404391aa)) (q (w 0x168c230408b826e 0x26544258a330bb2 0x24600087a30f56 0x270c00085110115) (w 0x42b444b8b9a8117 0x128c4d940958bb2 0x25442588010032 0x17c04581250f02)))) (q (q (q (w 0x24482c815f006e 0x80c4e18a270002 0x42044d180f106c6 0x3b442d184808033) (w 0x2d5410180010bb2 0x27b45d68a3306c6 0x268c47a80430032 0xec50488d50006)) (q (w 0x165400d401993b6 0x245427580a48037 0xd94626817d0f46 0x337c1788d348087) (w 0x31c19980710012 0x22e17c84eb0412 0x24541d085a703dd 0x22b42d184af0116))) (q (q (w 0x3a642ec85df1b42 0x80c4e18a270002 0x38c59f801b1466 0x6c51983650086) (w 0x268c10190810002 0x136456b401b9412 0x161c3c1869115a6 0x28cc3a586b30e0e)) (q (w 0x27b407c8bad0046 0x80c84080010036 0x26244ed8a091346 0x2354001803b0032) (w 0x27b470284fc8033 0xd8c84080010a46 0x28ca00dc0f11346 0x148c4f68bad0342)))))) (q (q (q (q (q (w 0x6400d88f51346 0xc50488d50076 0x28ca00cc5210007 0x27b4001802b18ee) (w 0x3bba00dc8d50032 0x7aa011c8ad2132 0x3eec0588f91000a 0x39a47de84d70092)) (q (w 0x56c02b80c913ee 0x7a445680891862 0xba448a812d1972 0x91c52283af0762) (w 0x26241968b0706ae 0x27b407c85b90eb6 0x28cc46a80010032 0x268c00d821f0056))) (q (q (w 0x3e4618401b8006 0x10e29480028077 0x3f7a024c0770871 0x447a80f106de) (w 0xc4d1802b1466 0x15c247408b91aa 0x8c096808902b6 0x31f41e3803b122a)) (q (w 0x27b407c8b0706ae 0x4045821f0a42 0xbdc001802b1466 0x235419689a30036) (w 0x6e00185291312 0x23540fb81cf0005 0x2c3a011c01b11ea 0xd0c3e787c1003a)))) (q (q (q (w 0x65c41c83c105a2 0x19fc3da87f9032a 0x8c519878b189a 0xcdc51380010be2) (w 0x235407881f7145e 0x7600d88f506c6 0x113a011c2850005 0xcdc00080231c0a)) (q (w 0xd8c46a80f113b6 0x7450a801b11ea 0xc2c79084803b 0x2e9c4f6401d803a) (w 0x28cc290803b866e 0x6c0018001003a 0xbe4456401d91aa 0x1e8c2658ac70dc6))) (q (q (w 0x27b40188efb2026 0xc3b0868b0a42 0x276c46a801b066e 0xea045c01d0cae) (w 0x22c00cca330032 0x23d41b188d50002 0x4004227403b8036 0x8c46a89db066e)) (q (w 0x447a803b142a 0x1d8401840238036 0x400c858f0a42 0x7446a801b0006) (w 0x30640aa40318046 0x14844f680f907de 0x6c00188d50002 0x8c0188a150032))))) (q (q (q (q (w 0x235400d8001003a 0x19c001c04313b6 0x13dc0c990668033 0x6e4d180191312) (w 0xe1c1ed8ca102c5 0x168c6678a4505d2 0x32ec48a81e70bae 0x21041488413150a)) (q (w 0x299c4158a87102a 0x13dc07e801b142a 0x23d400180010032 0x28bc4ed84bd1346) (w 0x19200cc7131412 0x28ca00dc003029e 0x23d400d89ed0f66 0x14c400140198032))) (q (q (w 0x27b200cc019003b 0x144476385df16aa 0x7f4001814f0002 0x276c25e801911ea) (w 0x6600e8a09145e 0x64011c52d0005 0x3d4c4d1807d0033 0xee19589328063)) (q (w 0x1fc1cc81d70fb9 0x20c356891b13da 0x7f47a980190e96 0x10e01888f51412) (w 0xc4021801b0075 0x3d4c00c85e51312 0xa00cc0190252 0x6e4d180190cd6)))) (q (q (q (w 0xc625f82051681 0x6741f282e90321 0x7644278211021a 0x8642e583b1074e) (w 0x285201dc0030032 0x10c46bf8645181e 0x208c50a40438fb6 0x10c2d18a1b00cb)) (q (w 0x1832021c4310fb6 0x8f41308281054a 0x3cdc14040678c8a 0x19c30f86bb1616) (w 0x187a033c6450bda 0x1834130823b16de 0x19147f18067090e 0x432c4468a150bda))) (q (q (w 0x38445683951082 0x213c03a82bf09e2 0x24540218ecb02da 0x8647a980010076) (w 0x1c4c29389ed1346 0xc00c89db0102 0x60201dca2f1412 0x3e9435d84851616)) (q (w 0x17b432282410c3a 0x594110851d02d6 0x204389803b02c2 0x268c10c852713da) (w 0x3d4c00c80030002 0x3201dca2f13b6 0xe44140825b12ba 0x9242e58bbd015a))))))) (q (q (q (q (q (q (w 0x192006c431197a 0x24540f98ae707de 0x10c43ed8055001a 0x38c0b48ecb02ce) (w 0x28241dc8a2f097a 0x2622006c52713da 0x85c45688310656 0x6d400080190006)) (q (w 0x640018207122a 0x2fc250825a80ab 0xbc47ba825105d6 0x40e2032cbbd0502) (w 0x19e36b8a430b2e 0x20c445682bf00c9 0x19c1cc89890656 0x172c5de83910502))) (q (q (w 0x6400180010492 0xee45178a091ea6 0x3d4c006816c80cb 0xec02a80030032) (w 0x44ed8a09145e 0xb5c1958e2a80cf 0x19c15f88ad1312 0x7cc2ef884b1002)) (q (w 0x40068065122a 0xc25e8f530032 0x2824517803b00aa 0x11ec0a6400d93b6) (w 0x9446ea84e1127a 0x19676582eb05e2 0x20c46c58a2515c9 0xcac1b2820505ae)))) (q (q (q (w 0x22b415f806480cf 0xcac5e280ff00ce 0x172c64089890506 0x6451380010492) (w 0xec1dc876f00aa 0x27b40068a330086 0x282451780030a4e 0x2d02021cf5313b6)) (q (w 0xd94021891503e6 0x12f4000800d1466 0x282401d89db145e 0x375403c84e0801b) (w 0xdcc1668a330192 0x200410b80851c56 0x177c418884b115a 0x3b2c0f9832b0742))) (q (q (w 0x88448a884f1312 0x3409f813b0282 0x451784bd0076 0x28244ed80190006) (w 0xc61b28030801b 0x110431e80371049 0x1f9c4088329087e 0xfac204888d0be2)) (q (w 0x3b9c3068413049a 0x32f4151829b095e 0x52c2f18251142a 0x83c1cc8db9057e) (w 0xc445680bb05e2 0xa045198bc501c6 0x2ef41378ce90aa2 0x410386ad0b96))))) (q (q (q (q (w 0x1b0c30780191386 0x282400d832b0bca 0x3d4c006898913b6 0xc6001852713da) (w 0x1fc5698f990fb9 0xde356891b0e96 0x28cc52b87f906e5 0x24540f983a1006e)) (q (w 0x6429389ed0062 0x282400d832b0bca 0x3d4c001800d1312 0xd945c783728063) (w 0x7cc1d080371466 0x6c018813f122a 0x400685e51312 0x28247a980190006))) (q (q (w 0x140a001c01d0046 0x3f0442b400d96a2 0x1044bc40198e0e 0x26ac1c080191326) (w 0x664f584bd13ce 0x80c4828a831325 0x1c1c3a4801903da 0x6e19689788033)) (q (w 0x2c6415d40198032 0x239c1ab83651326 0x21048748995189a 0x7625e8b831822) (w 0x239c4c98b191629 0x7e410189051ac2 0x27bc00d801d03da 0xdf200cc9eb0032)))) (q (q (q (w 0x32ec44988d90712 0x226c2218c168037 0x80c00d82e711fe 0x7840f681f90402) (w 0x6e3a48707005a 0xc0008bb50031 0x8e01684d0803b 0x8a018c32d130d)) (q (w 0xc292801b003a 0x1e1c50b890c8037 0x1d5461083d506ea 0x25c200ec1e1005a) (w 0x7401bc99b0df6 0x7b40fc82010406 0x149400c802d176a 0x7600d80010006))) (q (q (w 0x261a01dc2131841 0xec4898031128e 0x1eac40a8d1d1156 0x18b4533882f1056) (w 0x1d541ea8a1307de 0x6c00e8a1d068e 0x149401680010032 0x9944f240198006)) (q (w 0xf5200ec02d0037 0x3e400e40318eaa 0x6600185250032 0x223c45883891555) (w 0x78449181f103ce 0x110a020c7490e26 0x11fc59181ff0b96 0x1c1c3a48041117a)))))) (q (q (q (q (q (w 0x232a020c1e1005a 0x2e64001874907aa 0x42ef8841150e 0x22f2021c8d3097a) (w 0x285c4658031147e 0x2334000804311ae 0x234c25e8003005a 0x22f437d82928087)) (q (w 0x235c50b88cb0062 0x234c76480430082 0xb42888019119a 0x70a00cc0030a56) (w 0xc01689d30df6 0x15637d89d28087 0x25f200cc0190085 0x19d46b283570d12))) (q (q (w 0x20ac3c688510f8a 0x28041f78503105e 0x280c4f0803115d6 0x1d241ea4043805a) (w 0xcdc1f7850080cb 0x1c8433a8d6506ae 0xfbc281882b10a2 0x10c53c80651402)) (q (w 0xb450188c90a22 0x14ac29289e10f96 0x140c57085f88087 0x2f4453c406787de) (w 0x282c0338a010062 0x280c50387cb0086 0x6446489cf13c2 0x149401680010a22)))) (q (q (q (w 0x2832000c0030a56 0x25da00cc6310c6e 0xa021c02d00aa 0xa000c0010a66) (w 0x13ca000c0010a5e 0x1bec4bf405583da 0x258c1394079941a 0x61c000407f84d6)) (q (w 0xe75880018006 0x2066a48a3b1b61 0x138202cc20100b1 0x8e46ea80330806) (w 0xce1758665010e 0x268a043c2e91489 0x1a8a015ca330056 0x22e139860905d2))) (q (q (w 0x29ca048c7d11405 0xc01680011c6a 0xe12b8a728003 0x91204ac75508c9) (w 0x1324004409b8df2 0x1dc0368446813b 0x29637c89fe813f 0xab2054c65b1d19)) (q (w 0x4c223407180e2 0x2be26c8008815b 0x3a12058c6fd13fd 0x600080b3803e) (w 0x111a05cc01f1d61 0x7c4bd40bb9dda 0x31600f89f0817f 0x27200fc01f13f5))))) (q (q (q (q (w 0xbdc57d409d89a6 0x41c78e18818f 0x35e0008312819f 0x2124336901b0502) (w 0x42f6863f183a 0x24b4624844681b3 0x19842418e510116 0x17b4322873b0fe6)) (q (w 0x2fa2045c001047e 0x418186150e46 0x3ae16e828081cf 0x13a420382310175) (w 0x2cc2928a328177 0x2cc2928f5281e3 0xa0405089c481e7 0x1fcc4c88c1301ce))) (q (q (w 0x3cc2f686450e76 0x8fc07884e90166 0x3ac4050c0010a4a 0x29cc0168e488167) (w 0x19405980a101cf 0x192430440a18166 0x1cec0ea860a8167 0x8fc05087130c8a)) (q (w 0x43bb40f18002 0x1bdc06c906681e7 0x419a06cc6f7145e 0xedc6ed40f58dee) (w 0x406c28a86a30176 0x3c433084830c2a 0x17b4322873b1cda 0x411f80a10e26)))) (q (q (q (w 0x1c4c1dc876f01ea 0x2ee06c80a10d86 0x2ec4d1808b20cd 0x28438980d90d86) (w 0x1bdc4fe85210dee 0x385c33e408b8dfa 0x35343d583eb1096 0x409681ed02ba)) (q (w 0x43ad82248143 0x1bd404580be8177 0x2fc0458988817f 0x182205fc5250117) (w 0x2fc53940d99ca2 0x22e045802d1c6a 0x255a018c03112e1 0x13446287d5095e))) (q (q (w 0x9ac22386ab020a 0x38c01782e10fbe 0x19341f5864106f6 0x1a2c71986db0c92) (w 0x432b823f0116 0x1bac6e6851e805f 0xc7419083571256 0xbe42a888910602)) (q (w 0x1edc0a0827311f6 0x195c11f81b11fea 0x404588950a62 0x111c03a8820809b) (w 0x14c40d8804d017f 0x195c11f808b10ce 0xbc72c8ac90002 0x5fc140402f94e6))))))))) (q (q (q (q (q (q (q (q (w 0x9a430b82550c82 0x13600087b704e6 0x44c134823d0c81 0x13422380bf00ea) (w 0x419a026c00110ce 0x4045800f027a 0x24ac039804c80eb 0x3d4c2f686450e76)) (q (w 0x14c4007898900ea 0x29cc017823f0116 0x3c46a402f8002 0x3a017c08b005e) (w 0x1ac4d1404d8116 0x4017804d11aa 0xa7c059402f9f8e 0x411f8273052a))) (q (q (w 0x1fbc012844680e7 0x3aa012c00104f2 0x1b4180827300e6 0x8fc13c8311063a) (w 0x5c203ac0010cba 0x15b4519868b071e 0x8fc04589ed0ac2 0x1c92059c0010cae)) (q (w 0x45438a551772 0x276c14e906681d7 0x1ba078c001145e 0x2aea037c0010412) (w 0x72468d87e519de 0x70465783c30f42 0xcc409683a112a6 0x36842ec8f090922)))) (q (q (q (w 0x1cf42c440f58406 0x3d448a806f0412 0x168c0788e99115a 0x27b478485d9095e) (w 0x28bc0598a270116 0x3aa037c0010406 0x17c401080eb86ae 0x27b45178657047e)) (q (w 0xf9a010c0010116 0x841f4885b01d6 0x20043d58a551622 0xcc4037884b1082) (w 0x195c11f85f10406 0x22c4f68a2f0166 0x1b449540218002 0xc943248273004a))) (q (q (w 0x8fc045827905ee 0x27f2012c0010cae 0x9e4f98a33004e 0x27b401289a30042) (w 0x22fc0008a2f0116 0x860268989005e 0x15544fe8e8320cd 0x27b2012c08b13da)) (q (w 0x9e000808b004e 0xe7c144812707c5 0x26cc41c815902be 0xc142e787f90f46) (w 0x944ed802706d6 0x7e4517808b13da 0x131c17240258662 0x8fc14e82f700fe))))) (q (q (q (q (w 0x944d180010caa 0x8447a814f1f36 0x28bc45f802f1312 0x9e045804d13da) (w 0x1be47038cb513f9 0x6c450f807f04ba 0xbbc139826b008a 0x1d6411f865705ee)) (q (w 0x28bc01380010116 0x27b47cd80251346 0x8447a814f0116 0x13445f802f1312) (w 0x1bac13f830a8043 0x4327808b0dda 0x38dc38f8a32804b 0x1834324867506ae))) (q (q (w 0x295470083eb0cc2 0x22b45928841150e 0x1d447a89010ade 0x8fc361808b13da) (w 0x40a013c0010cba 0xb3416b824d124a 0x4b41d08c25023e 0x22022c3310406)) (q (w 0x2d6474487e31fc2 0x419a037c0010e0e 0x27cc51989fd0242 0x1d604589ed0ada) (w 0x945af884d00dd 0x28cc4fe838f0b96 0x8fc04589ed13e6 0x35428f40258002)))) (q (q (q (w 0x48c5d286e50dd6 0x193c61882631bb2 0x197411f86c30b96 0x4d4414406f8002) (w 0x1c4c3b7806f13fa 0x17440228915004a 0x1b0c04589ed029e 0xcc4101865d047e)) (q (w 0x403a80271346 0xb7c12a810280df 0x27c45684470502 0xc0c41888b7109a) (w 0x245419183a10dda 0x17445198025071e 0x8fc4d2865d0d86 0x16640d740258002))) (q (q (w 0xff445a8f910316 0xc0c305860904c6 0x197404583230dda 0x2ce000823f134a) (w 0x16b42d383df1b05 0xf045b984bb0ff2 0xe844fe80b306ae 0x17442f889150dfa)) (q (w 0x1c4c21b86c3144e 0xc8a059c08b13da 0x1bbc37582a101b2 0x193c185809f158a) (w 0x197411f808b0b96 0x2cc75880010092 0x3dc01287130ede 0x174403a806f01c6)))))) (q (q (q (q (q (w 0x1b0c04589ed029e 0x9c4d183310406 0x13401789890042 0x1bbc224860a804b) (w 0x432e823f0dda 0x22dc6c686f08093 0x112c081406f8002 0x30d436082c3057a)) (q (w 0x1a5c211855b1d12 0x1bac379851f0d32 0x197411f804900de 0x172c51981210e0e) (w 0x22c4f689f313fa 0x147422840498002 0xe0403b83ff095e 0x1be32e812319be))) (q (q (w 0x62474480ab03bd 0xb2c1c6864106f6 0x12400580050852 0x28cc4fe85cb00de) (w 0x53c7cd823f13e6 0x22c4f688f50ade 0x11448a86930002 0x9447a8f9b0ade)) (q (w 0x9c4d182030662 0x53c45f823f0cba 0x289c04589ed005e 0x84361804d1312) (w 0x1e64619400b8002 0x212c0dd81a3007a 0x47c3d087ab0f72 0xe84096820302b2)))) (q (q (q (w 0x53c005854a8043 0x2e04585d1005e 0x2a82012c3310495 0x38d44ff4027950e) (w 0xf66f5800a805f 0xf44c380930015 0x41bc817e807b 0x1261868324808b)) (q (w 0x22c00586ff13d1 0x4045804880df 0xfac2b78ada8093 0x182430688b10c9a) (w 0x12f40248727071e 0x196c29983d51186 0x27cc4ff8e59047e 0xf429780010dfe))) (q (q (w 0x1bfc03789f313fe 0x24fc4d440758016 0x411f806d089a 0x113414f839680db) (w 0x19344d483010c12 0x411f8321064a 0x1bfc29780b080ef 0x302055c00b013f)) (q (w 0x38c0b38305173e 0xbfc04c83010642 0xae402588590502 0x1edc139807304d2) (w 0xb443380bf000a 0x15b401e83b90d86 0x4005865b047e 0xc14071864c8133))))) (q (q (q (q (w 0x12f42ef88411776 0x196c04c88c30163 0x15b401e800b047e 0x1bc03a80ab0002) (w 0x1d6299800a80df 0x411f865b0091 0xa041a480348093 0xae4025804f10b2)) (q (w 0x9cc03982691f32 0x12443380bf0f6e 0x784016823f0cb6 0x1bc1dc80010016) (w 0x117c13940358156 0x184c2a382df0c9e 0x22c11f865b0092 0x103c82e81ff0002))) (q (q (w 0x174403780ab006a 0xd601e86c30016 0x1be000821b08d1 0x2c01a86fb0489) (w 0xd403a88ba806b 0x2c37f802d005e 0x14bc0458b1c806b 0xae414040758016)) (q (w 0x1b4139807304d2 0x116000823f008a 0x208402b855302bd 0x11403b80e318e2) (w 0x8fc03a8aeb1846 0x53c361802d0116 0x196419882030772 0x2c01e80350a5e)))) (q (q (q (w 0x27cc539406d8002 0x11632c804480e7 0x1d619881c11251 0x274c01280651441) (w 0x22c4f286ff08e2 0x2c03686fb005a 0x2262012c03d006a 0x21044108b2500f6)) (q (w 0x2dc03b830518e2 0x43d403987c7008a 0x53c361823f0a5e 0x25e4016803d0772) (w 0x196401a808b004a 0x3882022c0010016 0x22843068b8307d6 0xf41c7872711be))) (q (q (w 0x25dc4bc80350406 0x8fc3828049004a 0x2c32d808b008a 0x1f1c05840658002) (w 0x8fc32d80651316 0x25e401e82030016 0x1144bb80350116 0x23ba012c001004a)) (q (w 0x9e425e8a21079a 0x1bec4cd89d31806 0x196c055804906ae 0x2c01e8025005a) (w 0x940188001006a 0x418e400b8016 0xc60008320804b 0xdfa01ac0011181))))))) (q (q (q (q (q (q (w 0x4191403d8002 0x1260008324808b 0x412032c0010235 0x4085406d8002) (w 0x266000811c80ef 0x8ca055c0010605 0x418040b18002 0x2de0008e368167)) (q (w 0x174a05fc001071d 0x430940c18002 0x366000829681ab 0x193a075c0010c81) (w 0x433e40f18002 0x3e6000837081eb 0x40207ec0010d01 0x436940ff8002))) (q (q (w 0x41600087028203 0x1cd2084c0011261 0x47bc410b8002 0x46600087e2821b) (w 0x229a08dc0010ab9 0x4471411d8002 0x496000841c8243 0x36a2093c0011259)) (q (w 0x42a041298002 0x4be00089488257 0x8da09ac0010611 0x41c141378002) (w 0x4f600088c68277 0x43a083c001020d 0x413c410f8002 0x50e00084688283)))) (q (q (q (w 0x45a0a2c001127d 0x44c841178002 0x536000823e8297 0x1a3a035c00100d5) (w 0x440741538002 0x566000885482ab 0x11a0adc0010cf5 0x43ca40478002)) (q (w 0x44e000811282c3 0x131a0b1c0011269 0x417641658002 0x5a600087de82cf) (w 0xaca0b5c0010ce1 0x41fc416d8002 0x3b600080ec82df 0xf5a06fc00101bd))) (q (q (w 0x40bd41718002 0x600085a882e7 0x280c016800f1411 0x5d637d800b0116) (w 0xa0434680d70911 0x18cc60e8849208a 0x3c0a68a1f0bda 0x5d4295808b0df6)) (q (w 0x45e08b844681af 0x53c48a85071abd 0x35c09941778662 0x1fc161826a81af) (w 0x28ba063c2f7018e 0x5d4288801f0a56 0xd200fc13301ae 0x194c4c440d78282))))) (q (q (q (q (w 0x7c4c3897d001e 0x28ca00fc00b0116 0x3c4f641798ea6 0x3160628a0882f7) (w 0x314026852913b5 0x3c4fe417d8016 0x5f637e808b02fa 0x21604280a701a9)) (q (w 0x2c062852d11a9 0x4620bfc04d13fa 0x9b41788251014e 0x76a053c20d08be) (w 0x94466f8119039a 0x16e422f826d014e 0x29e2da820d01e2 0xedc0a3861b0205))) (q (q (w 0x16d4277870d0532 0x1a8c00380050052 0x39b42418fe30b1a 0x17b432286090c16) (w 0x7c36183b920ce 0x27f42dc8437029a 0x22c0be817f029e 0x2c02680c50002)) (q (w 0xf6404383da800f 0x21e3ad8141043e 0x2c06280071346 0x4b47df4007809a) (w 0x46c16389150ac2 0x15e4349411b8e9a 0x2c45f811b02f2 0x3e6c47a8a27003e)))) (q (q (q (w 0x46e0a7808b02f6 0x46c4d1816d20cd 0x27f42dc817f000e 0x1b0c00580c5009a) (w 0x5f421b808b003e 0x3e6c5a140078dfa 0x14a484c808711ea 0x2454456812d03d2)) (q (w 0x34c73080bb02f2 0x5fc0a783311346 0x2c53980c5001e 0x1bf4003808b02f6) (w 0x196c7468174800f 0x85412f4007800e 0x262200fc5bf0762 0x25f4045852b001e))) (q (q (w 0x25f2026c00b000e 0x13454f89890152 0x2ba003c0070016 0x111a005c0c3099e) (w 0xc2026c0770132 0x612018c09902b6 0x2454456813f01e2 0x1de08781f3040a)) (q (w 0x1241a781610501 0x44c223806d0216 0xba40b0822280db 0x2a60ad80488117) (w 0x26405440af888e 0x5140574099888e 0x2be03280d68153 0xbf204cc1270131)))))) (q (q (q (q (q (w 0x41c08b40c3847a 0x27441258a1281a7 0x1c1988a0f13c6 0x41e5ef841e81af) (w 0x31ba085c2df045d 0x27b47cd857907de 0x263208bc8f5029e 0x1ac46a411b867a)) (q (w 0x259c18341279346 0x5163078906827f 0x2fc08e80470151 0x158c40d414d821e) (w 0x80c63484b90bba 0x1e7c22b416d897a 0x1eac5438f0507da 0xfbc0b6884b1082))) (q (q (w 0x51405e416d8406 0xd741cd83c0817b 0x38742f98f06828b 0x202452a8a871036) (w 0x5f61cf907e82eb 0x176478484b702e9 0x2e8c02c87ab1096 0x15b45438dad1f62)) (q (w 0x5140be87cf0fa6 0x1620bac2d30406 0x1e8c02e83dd1746 0x5f43e987cf02ea) (w 0x16610182d3028a 0xb4448f81ab0fcd 0x396c29e824f0b5a 0x15b433f867700aa)))) (q (q (q (w 0x131202ec203028a 0xa2405a80150922 0x20e40af86870bb2 0x1c2c22c87a31082) (w 0x3e6c0fb83050b9e 0x23d42bc836b029e 0x1afc08c401582f6 0x1d1422384ed0066)) (q (w 0x117c10480ed0fda 0xce07885cb00ca 0x2740a882510231 0x384140409d80f6) (w 0x111c0b0884909e2 0x44c02481590442 0x235408789fd008e 0xafc74c88ac808f))) (q (q (w 0x3545b5828d1082 0x173436a83ef008e 0x14c44ed8a150a4e 0x20dc35680df11aa) (w 0x2f450f89fd04fa 0xd140364047800e 0x8bc14081830fb6 0xafc17c828d02ce)) (q (w 0x3a642ec88ad0b46 0x17341f78b6b1082 0x23d40fe85751d8e 0x276c06f8a33008e) (w 0x9f429886ad106e 0x287c50a83b90bca 0x1c46a89fd017a 0x1b548658a8a808f))))) (q (q (q (q (w 0x28540a680771466 0x276c2e68a2f097a 0x2f450f80470a62 0x1b600388d513fa) (w 0x17340368a8d11e9 0x276c5178a151d8e 0x23544fe80bd0a62 0x11e00380b9008e)) (q (w 0x2354023852d0189 0x3b12023c0b913fa 0x212c493814505a6 0x16b43d487ab0ffe) (w 0x80c04090870b4e 0x33407f406d825a 0x1eec02f805b055e 0xaac3f48177023e))) (q (q (w 0x14f41b490c919de 0x4b410183c1028a 0x46c48a806d0742 0x22fc05c8a271312) (w 0x10c40658d1680ef 0x40c07f80111d7e 0x15c1f9861f1a52 0x119c00b824d007e)) (q (w 0x1f945ca83291bb2 0xbe403b87f70ff6 0x4b41d0806d115a 0x262451388bf122a) (w 0x80c2f286c30236 0x13dc35680df1466 0x148c4ed8065031a 0x287c4fe827d018a)))) (q (q (q (w 0x4602380bd0172 0x1bb434a8e6d0011 0x56c0478045054e 0x111c08c80d50aa2) (w 0x3c4776826f0f4a 0x19400885cb09d6 0x2f450f86ad0bca 0x4605c89fd09d2)) (q (w 0x1eac52a81e51dad 0x212c42082cf1002 0x3a647ff80ef01ca 0x15d410184bf0cde) (w 0xf141cf90c8808b 0x15e1b589b3028a 0x42b42ef84b11035 0x295454a81111aea))) (q (q (w 0x11402b87f90ffe 0x9bc3d282810506 0x276c49789150b96 0x23d42ba836b0a46) (w 0x262451388bf0022 0x11c10186c30236 0x31435680df1466 0x2e450f89fd04fa)) (q (w 0x34c01a4011817a 0x1cac37680d5006b 0x53c2a58d0f0186 0x287c13e8011008e) (w 0x1b605c89fd017a 0x173c1e2828900ad 0x3e6c1b5870b008a 0x173403688f5002a)))))))) (q (q (q (q (w 0x37c1018a330022 0x1b0c13e86ad018a 0x287c4c48a27117e 0x53c05c89fd017a) (w 0x2922008c0470236 0xee41db87470d4e 0x1160038707142a 0x1140e2813921f9)) (q (w 0x120c0d78005196a 0x19d47298e291b46 0x4bc06780bf07d6 0x287c38381210b2a) (w 0x12f403284e9017a 0x40cc5178521018a 0x444fe852313b6 0x212a002c0070172))) (q (q (w 0xb4418d822b172e 0x80c0a2853d1e22 0x3bd443840458742 0x34ec88b8d6b1b42) (w 0x1ffc52a8869152a 0x16c02287f90ffa 0x19dc25e82030142 0x263c1f58124808b)) (q (w 0xcc456909917d6 0x11448a85cb1dda 0x14519876f0cee 0x148c06289db2066) (w 0x22fc1dc84e90a42 0x287c4c48a15144e 0x11c08d89fd017a 0x1c05c8011145e)))) (q (q (w 0x10ac3768034800b 0x32f2019c6511a1a 0x422400487db028e 0xa040b0869d0206) (w 0xb4449280f9067e 0x14f48068287059a 0x46c0a78a270782 0x28bc0238203031a)) (q (w 0x1cc435d8651084e 0x1ae412d80c10e6e 0x2fc01987070022 0x2f450f89fd1466) (w 0x2e44c489150742 0x6b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980385949),(1,2040022),(2,1117009816113037377),(3,229),(4,14631420108),(5,72845824204910803681378440),(6,257519336601517054287587475464),(7,1736825),(8,136355615785025),(10,41210368126443441830704965057128103961),(11,10330428900450345598981),(12,1035953266204942409),(13,15436775508),(14,16711843924),(15,136904298733727),(16,692767311949633763418452424820694918034479669696828440592),(17,16712073328),(18,12617924772),(19,1878069769794723860),(21,1117016410968490048),(22,2040039),(23,15436791928),(24,14295646341),(25,8781690628810659561629),(26,6490985152182372398175196352790593),(27,15436611648),(28,2150158270771006118231380328521732),(29,1153039715060146321),(30,12953559213),(31,84627500849881825581146119),(32,5132066196407251023215815978917912),(33,16711745608),(35,136345213739032),(36,12617810068),(38,14295408774),(40,999917328065093779),(42,309514329408669447830674546708),(44,1961687838096746190415798791401759253658756872295436984337),(46,239463847501973182353954083972088371782603813962375193),(49,131956831289399),(50,14295474325),(51,309519165776233375328738287636),(52,9731907719),(53,1581209),(55,140750441652369),(56,9799082121),(57,14362312789),(58,17614238548353561537992164841858785305),(60,15436906596),(61,13490069641),(62,132506655056065),(63,1044961569199734948),(65,9335169526510202298488),(66,57127648651053477707972741),(67,15101075613),(69,106114483273864),(72,126458871332960),(73,136905304703031),(74,16711753921),(75,108313439240333),(76,14295728262),(77,136895036653592),(78,8523377657284169801873),(79,16711753783),(81,59848285179029953738506375),(82,14362280039),(83,614090803336728688611342557304),(84,1080967275199217798),(85,1466515),(86,9798991877),(87,117110941827229),(88,160531650748420),(89,1532083),(91,16980123837),(92,2031737),(93,15101075601),(94,2031719),(95,16980091037),(96,1153060609606779037),(98,136354475016278),(99,72846340956983232321560740),(104,1040449722094067847),(105,10537312390),(107,4868303251903961020147077074051097),(108,12953559214),(109,2292169806059954760057502753415200),(110,136353737015368),(115,138555176960124),(117,16980091054),(118,4868332962467339109741472991289480),(120,118208171581587),(121,117110941712541),(122,990910129817288861),(124,37480611392548597035008028),(125,9445858971761623122092),(126,16980345025),(128,9445633791772468690960),(130,9445813935763402653712),(131,107900798833180810185744401),(132,16174817440),(133,1044931331958644872),(134,83571205734424),(138,551303958872552108944966869015059511828486),(139,337595335691824675477282652186038709174280),(140,95669055643805),(141,136343804387353),(142,16979828883),(147,136347495432216),(148,13135396888753776132100),(149,53802659772108899043024988),(153,1753143),(154,77681158625073230251171976),(155,16980476097),(157,1139542662422470804),(158,1032486727631527872911997935701),(159,239478005799084820490659234402415346549747235487424532),(160,12953559197),(161,140750441676945),(162,96718677547955176495046688),(164,37783101282034714451451936),(165,15168323771),(169,139103523315860),(170,16980222145),(173,1351813),(176,1417381),(177,12953313437),(178,8892375589155425984688),(180,1044937379943841927),(181,160531650748437),(182,84566322304083712842512434509895063568878412409061401),(183,125351036977176),(184,4295409688),(185,986375740105851025),(188,138546787582048),(189,16644735060),(195,2040049),(204,9298239993615932465245),(205,16980517057),(207,12987016787981905403921),(209,12987016787981033013279),(211,8215247431306696700396243467370527),(219,170159960956072912572372015517330179301396),(223,130869688240410236721250326),(224,6510915955380102107651694827659289),(227,4219177004745284363123610434470021),(241,1080973871396167761),(242,65968618546274667738542343942266044420),(251,9150287705672744706081),(276,10810269444492654731308),(279,127555161342088),(286,15503581351),(289,138555176222775),(290,136896043286552),(292,72544072581564331212529823),(298,11745419399),(300,9298113859840010592280),(301,1139542661952815261),(307,16712016073),(308,127554490237064),(313,127555161325704),(320,12483674284),(370,132504104698031),(372,12953460909),(377,671105071203450965),(378,12953460881),(379,16174817457),(381,9445818439364976550033),(422,1008927826794635420),(448,240188175866946180767973294100),(484,137455128289455),(485,1126030763626078369),(494,8215069165220513699564082417418244),(496,252565763055637102942576877574),(506,869299194304897169),(517,13135108711154585501781),(518,1026932878649892996),(520,1026937276964839556),(527,99136086640974748669124625),(535,8191322758109539328135),(547,9798992004),(551,102762421323924269040902169),(557,9445859002551438655694),(563,10330469445491778330632),(574,139103724904663),(597,131402243891334),(627,139104932700348),(643,9150296712871999447073),(646,8855513638850856059080),(650,131956362371276),(669,1153054010187808927),(670,11806208971389683359769),(684,77380587633869427754631340),(692,2535563671855448907461402672087084),(742,116556286443604),(754,16175145191),(759,15436906723),(764,13134644792563942072388),(771,9445818464107209818298),(808,15638257865),(815,136902150586440),(817,16175145161),(835,12987070831176628543513),(848,9335174029560946065580),(850,1135037413527888044),(901,1445708812404367385),(903,1139541012484047021),(968,1319590975911280644),(969,5132066190663524683011429501534240),(981,3547417),(996,30830043577577798159613956),(999,1783483730447679532),(1005,15503515783),(1010,3383607),(1014,67103315944335515105501319),(1024,3547457),(1028,1878069770868924493),(1035,3514697),(1037,262472003637517751443241058334),(1040,1044961568394117254),(1046,4462669912998103529001676059066508),(1057,1153054011261984961),(1059,4612194980716792684617),(1064,3481957),(1080,2292174755704676234238833057022001),(1090,37783101282028116576018457),(1116,106390084321065883868045337),(1119,67),(1134,8855139800492855173141),(1152,1044945627421900945),(1167,11437274089914821238809),(1170,1117003217701371920),(1172,11806208974138932191257),(1191,8154415732221512163463),(1207,2292169798806215334382848591446033),(1209,117658347577367),(1238,9445872498503692271774),(1244,12986944727638752878617),(1248,1878069771674361916),(1276,1032479775533247784055673954340),(1282,125732454690528032190963780),(1291,37783101291044113534853193),(1302,279803768465896889575868178452),(1306,96716463916146683877253149),(1314,12953575596),(1315,3416421),(1331,12544240884268099248148),(1334,9150310206077084893214),(1337,1753174),(1339,2150175606465101724096830399414301),(1343,14647043593583743614985),(1344,1878069771674361948),(1346,141295566651456),(1347,3416405),(1350,34155881083312061513474077),(1354,3514721),(1355,2892097),(1375,6653175107998081659955541432721481),(1395,29319845709414273399390228),(1401,9335052421375286984858),(1403,626472924366119513522418909340),(1426,12987016787981905371153),(1427,3449161),(1431,140754468847838),(1452,1139531116677685405),(1461,229254349103172),(1469,1080989263283986486),(1473,12987016787981905764384),(1474,12987016787981905420305),(1482,3449113),(1503,8855464086055177527368),(1525,34156139369260889183625233),(1530,279804977834523939713378205728),(1532,7379400274594278998037),(1543,4612194980717128228937),(1552,1153039715060154527),(1560,154487558414356),(1588,106389641527147772022104089),(1599,9298059818841827450941),(1604,309519165702428384634584989728),(1607,14942159953224739758086),(1623,12986944727088862855199),(1624,84627943571735746252578835),(1626,1117015317564457080),(1627,77380587624848482054406264),(1629,139102650900639),(1630,120410953269398),(1658,1878056576125411405),(1667,168797668150216573936684183442075429158916),(1672,1080986520544739358),(1673,990910129817288852),(1678,99135754568056224505602065),(1689,4219248806174810695723536633364614),(1696,999917329072046230),(1701,132506050896044),(1702,2109568691251464602314677927723016),(1713,1004420927825969182),(1720,240186059361313636029634420761),(1727,70126220933327874010955926),(1730,1080995317645164735),(1745,1067478469435760772),(1763,139102516682909),(1787,16712007873),(1789,1589839395522650204),(1800,126459139768420),(1812,1080994217999245484),(1825,126458870366263),(1833,131957302001805),(1836,16912449560),(1837,37782916796577929578946591),(1861,12987016787981436035104),(1870,623994626140793147029368209580),(1876,5192923331761425220952177470046368),(1880,2031830),(1892,136894969708568),(1910,8523395679382683246727),(1915,96717644530288698027540505),(1928,96718677764131257546375213),(1983,1878056575655550996),(1986,9335178522163913654445),(1997,9150287705672744869909),(2003,8264843990133075779605),(2005,5829873772402676318229),(2007,309519165702374330993159118865),(2038,8265145769249046364316),(2040,210471872083619435272833515537),(2046,108312969576589),(2054,96718234970215894479208465),(2073,9150666049822886010953),(2092,84627205701971148200394772),(2099,136354877866039),(2124,9150485859658302169097),(2125,7674638247921714298889),(2134,12986944719391476154397),(2136,8194885795656482901272291365355549),(2137,3568273057008844520987282489614879135558271005),(2152,126458200227924),(2195,138553901154359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x32bc0d18e8b0071 0x247c2338cb1002e 0x1ffc3f28b95152a 0x4b401a87f70ff6) (w 0x262451388bf122a 0x80c05e85cd0236 0x1405c8011145e 0x2d643874035808e)) (q (w 0x96c39880350232 0x2fc01986b90d76 0x2f450f8a330e0e 0xce00880b913fa) (w 0xd674588091081 0x80c0a288710a79 0xe454087f88073 0x19dc72d85a70b5a))) (q (q (w 0x1645f540398ada 0x5ca022c56d0cee 0x15e04e80d101a6 0x22b45928a970089) (w 0xd401c891500ae 0x289c45f80330ada 0x27f450f8989142a 0x80c05e85cd0236)) (q (w 0x1405c8011145e 0x2102019c007008e 0xd62b58e8b19ea 0x68c2d681bf1095) (w 0x158c68380208073 0x80c09683a10072 0x2fd41f08ae68043 0x3e41a080390042)))) (q (q (q (w 0xa1c02f805b05a2 0x7044b78d4d1dee 0x52409683a100ea 0x80c01a84bd07de) (w 0x2412d8f848043 0x9245ac848d0232 0x2fc010891502da 0x40cc0a48a330e0e)) (q (w 0x1744101803313b6 0x285451388bf0772 0x46c4fe8a1f1312 0x6340088a2f008e) (w 0x2f405c80050b9a 0x15a44234021800e 0x3a453f403385a2 0x12cc5028d4d1efe))) (q (q (w 0x3c4416887cf0066 0xfbc33b81450a7a 0x1e42019c3a1025a 0x3dc074816b007e) (w 0x27e45ca891f06d2 0x1fec3f289c11efe 0x141c01987f70ff2 0x3ebc45680a7122a)) (q (w 0x14a451989db2066 0x173401080c50002 0x285451388bf000a 0x53c4fe80bd1312) (w 0x4451780470236 0x2b2000c0070172 0x4c46bf83dd0fb6 0x172c02890590246))))) (q (q (q (q (w 0x42c46b889151862 0x3147cd856f0e16 0x148c29486510b9a 0x287c4c48a27084e) (w 0x28bc08d89fd017a 0x40fb88f50022 0x16023814f0172 0x8653b818f0071)) (q (w 0x3bc07287ab03c9 0x845c183811096 0xd9c1ad82d10f9e 0x4b425e8a350a7a) (w 0x3943e440218742 0x416400b803f01b6 0x1fec3f28b95123e 0x5e09680210fee))) (q (q (w 0x22b405882292019 0x291c57981c70bfe 0x4c014800909c2 0x123450282830532) (w 0xfac7148da30906 0x143c85986751ca6 0x15842b985670e62 0x9240758707142a)) (q (w 0x13a4776804d0772 0x31400b89150b96 0x144ed90330a42 0x23d40a781f71466) (w 0x46c0088a2f0002 0x22fc5138989008e 0x2e44fe80bd143e 0x16c6474009800e)))) (q (q (q (w 0x452009c38102ba 0x212c3d580130262 0x22fc85880091706 0x23d408d8989144e) (w 0x11c0a7800103ee 0x27f429080c5097a 0x44517800513b6 0x2afc40d40098172)) (q (w 0x31a42ee85610ace 0x1ffc5938a95215a 0x3bb402680090ff6 0x12f400b89150b96) (w 0x22fc2748521018a 0x2f450f8989144e 0x7dc47a8a2f0236 0x44819814f0002))) (q (q (w 0x27f4023800513b6 0x312004c0070172 0x3e6c1f78a2d08fa 0x144ed80090b9a) (w 0x2f450f8a151466 0x28bc023814f13fa 0x2e400088f50022 0x148c00a4005800e)) (q (w 0x222454a8c6913b6 0x285433b85750e3e 0x2600388f506d6 0x14844ed88850b99) (w 0x1400480c50a52 0x44517800111ea 0x28544fe80470236 0x1bf400380bd0172)))))) (q (q (q (q (q (w 0x116a000c0b91312 0x1cbc273834d1fda 0x2002c7490e0e 0x1bfc016802f0a66) (w 0x1be476440098002 0x4004802d119a 0x2fc3c980c08023 0x12f40208a8d1162)) (q (w 0x1d2446188c907de 0x3964297852b0e0e 0x40c388d300e6 0x42a009c0071196) (w 0x56c140844704aa 0x5605980ab02c2 0x9cc12a82950501 0x54024882104d2))) (q (q (w 0xbcc016812b0166 0x2fac447801580f6 0x14fc13388c904b2 0x13dc01688cd0c52) (w 0x4400986770e26 0x232c000818711a6 0x29200bc0070012 0x230c50b88c90a56)) (q (w 0x234c0088013002e 0x61c00488cd1196 0x1c00086ff005a 0x429280028013) (w 0xc00e80008007 0x4637c897a8007 0x26b401286ef085d 0x96c13d81610a2a)))) (q (q (q (w 0x30435084e70152 0x61c1dc80bf023a 0x1c00087490e0e 0x2bdc6b88d628027) (w 0x61c198801311ca 0x174427b89dd12ee 0x1cc29780090406 0x344200bc0010006)) (q (w 0x4c4798af71ae2 0x80c2e884f71462 0x40c3800300e6 0x4fa00ec0090662) (w 0x24a420588d91f56 0x210440087ab148e 0x172c15485dd1096 0x2bdc1ab80eb0b46))) (q (q (w 0x12f48938013000a 0xb4198801d0032 0x174427b814f117e 0x1cc29780090406) (w 0x40c380170006 0x4c46f401d800e 0x25fc4c3898b151a 0x1cc00b8187003a)) (q (w 0x4e00380030002 0x5e00081870125 0x174071813d0ff1 0x76314833100aa) (w 0x1fb422380850151 0x3c4104807101da 0x227c00e89031ac6 0x27545df862917d6))))) (q (q (q (q (w 0xb429789d113a6 0x15b400485d1117e 0x40c380030026 0x760998007002e) (w 0x239463f8bf9036d 0x27c389814f13aa 0x41988017003a 0xc2b68009117e)) (q (w 0x5444c40178026 0x2dec314826717d6 0x25fc4c0898712ee 0xc2b6802d002e) (w 0x1c00081870026 0x35c0a48062802b 0x5e21b820309ee 0x5c4bf8149130d))) (q (q (w 0x80c0098187002a 0xc0048001005a 0x61c5094003800e 0x14ac7214009800e) (w 0x4cc0008003005a 0x25f429580108027 0xb400180131302 0xb470840018002)) (q (w 0x462ba8a808007 0x372009c13507a1 0x3ea00ac17b0172 0x50407986e902c2) (w 0xf41e94017815e 0xbdc3ac83b10a76 0x2c0468cb4803b 0x13c0258cbd1a82)))) (q (q (q (w 0x1a4140808b00a6 0x52c17b809905ca 0x44d1807d0bde 0x28a005c00709d2) (w 0x146428d806904aa 0x368c3528d13009a 0x32d401884d90c0e 0x1ad41e48d4b0dd2)) (q (w 0x89c00580d9007a 0x17bc0a58017003a 0x53c274808300fa 0x268c0848759024e) (w 0x262005c0070002 0x9ec01e816102d2 0x1be450f85e51d3a 0xbdc00589fd0336))) (q (q (w 0x405c89a3145e 0x2e00384370ba2 0x103404b845d1059 0x29142b083f501ea) (w 0x5840ad81ed1912 0x245405580b3045a 0x50407980651466 0x10dc6e38163015e)) (q (w 0x44d18127142a 0x142c07e4021800e 0x1c4d18a330276 0x22e42ba8dfa804b) (w 0x8447a80250053 0x409386c3142a 0x49c0a78549000e 0x5421b800b0172))))))) (q (q (q (q (q (q (w 0x2e0bd80010ba2 0x2e450485211d61 0x3612005c17b0016 0x89c1a689010ca2) (w 0x32d40d28161165e 0x32dc0a985591d52 0x1c1c0cd815501fa 0x2a145198cbb016e)) (q (w 0x3c4d18127029e 0x1c000800b09ee 0x860b08a44802b 0x59417283d300fe) (w 0xbdc3ac807d0cc6 0x2c27b800f1346 0x2a0450a40258002 0x282400a8a2f0ada))) (q (q (w 0x1c00584f7001e 0x3240448a44805f 0x12bc17a821b07ea 0x2e142ef88ad124a) (w 0x24540f6802f1082 0x49c4d181630282 0x54517856d0002 0x2c27b800f1412)) (q (w 0x8f46998410805f 0x11440ad8ffd0fb6 0x109c3288901045e 0x13dc00789a305ea) (w 0x419c00380010016 0x22b434384af0366 0x9c420819f124a 0x49c2b6814f1f36)))) (q (q (q (w 0x23d450480150002 0xc600584f7001e 0xec401d82130025 0x249417a8031122a) (w 0x1a1c0cf84af115a 0x3e6c47a80271082 0x15b40128a2f005e 0x26244d1814f002a)) (q (w 0x13dc00781271412 0x3472009c00b0002 0x2dac45680159022 0xfbc504814105f6) (w 0x1f0a012c007142a 0x2104013c129034e 0x17c4158a8710a2 0x947cd811714ce))) (q (q (w 0x24542b6862d025a 0x7451981e1143e 0x66c084875900fa 0x268c0a789c3144e) (w 0xfbc00081271412 0x2c27b800f142a 0x12ac84d401d800e 0xf2c00682270a1a)) (q (w 0x253c07181a505d2 0x394c7548cb50ac2 0x55407e81530ab2 0x32ec05b8707026e) (w 0x12f46078a851466 0xfbc00e8a2f2066 0x53c50a801313b6 0x49c50489891346))))) (q (q (q (q (w 0x2c00084f7001e 0xf4a009ceb1000e 0x136c0b280c70042 0x1d6c42182f70cc6) (w 0x13dc00789a30026 0x45a00ec0010016 0x4b400e89db2132 0x262450a810914da)) (q (w 0x22b40fa802b0ba2 0x21c47a81270176 0x3c00089a30026 0x76003800b09ee) (w 0x8675885290025 0xfbc81984c10019 0x28bc01089db2132 0x3e6c47a8579003a))) (q (q (w 0x2ec0158087115a 0x49c0a78a150026 0x2c27b800f1346 0xda005c0070002) (w 0x3e000800b005a 0x4e00780950015 0x3c07e850b02a5 0x2cc00b401d800e)) (q (w 0x2c0078755015e 0x2c0c38022802f 0x2c29280028043 0x2c940804003800e) (w 0x15d400888411372 0x273c4e689dd11ca 0x1d54009806b1186 0x74005800f0a4a)))) (q (q (q (w 0x4ca008c003002e 0x40b8800b0a4a 0x2c29280e68047 0xa4474401d803a) (w 0x5c00585250df2 0xa447740258046 0xb4011801d004a 0x4400180170016)) (q (w 0x2c01685250122 0x140d28ea88007 0x1c1c0aa80fd02a6 0x3c3aa8187016e) (w 0x6a002c0070016 0x2c01680210006 0x78c030800c8007 0x58c01d810511ba))) (q (q (w 0x151c6fb86270eaa 0x66403588d30026 0x13dc0c38a07000a 0x24007865f07de) (w 0x22aa006c0030016 0x1d540378b6b002a 0x1ac4698df70c4e 0x61c50380050332)) (q (w 0x3c32f83ef09ee 0x46001800b0012 0x21040ab805f004d 0x20ac54387ab10a2) (w 0x23cc46e844f105e 0x244c0f6812d0022 0x288c0cc83ef001a 0x244c388d3140e)))))) (q (q (q (q (w 0x189c0c3806b0cbe 0x22fc007800b1bee 0x2600184f7000a 0x3600580130085) (w 0x4340b78a170489 0x3c035800b0002 0x1c00680090006 0x2c01680788023)) (q (w 0x90c0054015800e 0x5e00184f7000a 0x80461081431125 0x151c3aa81e103da) (w 0x1ac005800309ee 0x460088013001e 0x440a480171315 0xc27b8005002a))) (q (q (w 0x19a008c00d0012 0x1bc7d388eb0af2 0x214c40b841f114a 0x23240bc83ef0bf2) (w 0x340088a011406 0xc27b80050012 0xb46fb87550c4e 0x3c035800b0dfe)) (q (w 0x26c5394003800e 0x2c001852b0002 0xb429b90d08003 0x1600580030a56) (w 0x1be42fc81071145 0xb4010801900e6 0x3c001852b0176 0x541f780010016)))) (q (q (w 0x1e0038005001a 0x22a44868ff111dd 0x25cc00a83ef000e 0x1405d801f010e) (w 0xc295800d0002 0x5802d001e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h20 h44 h58 h59 h64 h81 h91 h92 h108 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z795,Z4133,Z795,Z795⟩,Z1755,Z2573⟩,⟨⟨(R Z270 u5 5),Z3868,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1936 101),Z2770⟩,⟨⟨Z484,Z3968,Z484,Z484⟩,(R u121 Z1268 121),(R (R Z2142 u41 41) u58 58),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z654,(R Z4058 u91 91),Z654,Z654⟩,Z1538,Z2359,Z3327⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z820,Z4152,Z820,Z820⟩,Z1791,(R Z2644 u123 123)⟩,⟨⟨Z331,Z3907,Z331,Z331⟩,(R u85 Z1110 85),(R u101 Z1988 101),Z2802⟩,⟨⟨Z509,Z3993,Z509,Z509⟩,(R (R Z1338 u92 92) u122 122),(R u108 Z2250 108),Z3192⟩,⟨⟨Z705,Z4075,Z705,Z705⟩,Z1559,Z2381,Z3432⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,Z925,(R Z1840 u44 44),Z2675⟩,⟨⟨Z401,Z3927,Z401,Z401⟩,(R u85 Z1167 85),Z2030,Z2855⟩,⟨⟨Z547,(R Z4024 u20 20),Z547,Z547⟩,(R u21 Z1455 21),(R u108 Z2267 108),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z748,Z4096,Z748,Z748⟩,(R Z1629 u64 64),(R u127 Z2420 127),Z3491⟩⟩,⟨⟨⟨Z159,Z3824,Z159,Z159⟩,Z1018,(R u101 Z1894 101),Z2691⟩,⟨⟨Z455,Z3946,Z455,Z455⟩,Z1215,Z2058,Z2910⟩,⟨⟨(R u108 Z595 108),Z4041,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1511,Z2329,Z3304⟩,⟨⟨Z777,Z4115,Z777,Z777⟩,(R u37 (R u1 Z1672 1) 37),(R u108 Z2468 108),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z805,Z4138,Z805,Z805⟩,Z1759,(R Z2589 u122 122)⟩,⟨⟨Z287,Z3878,Z287,Z287⟩,(R u21 Z1079 21),(R u101 Z1941 101),Z2778⟩,⟨⟨Z492,Z3972,Z492,Z492⟩,Z1288,(R u108 Z2154 108),(R u121 Z3137 121)⟩,⟨⟨(R Z669 u69 69),(R Z4062 u91 91),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1542,Z2367,Z3335⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4157,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1800,Z2648⟩,⟨⟨Z335,Z3911,Z335,Z335⟩,Z1129,(R u101 Z1998 101),Z2816⟩,⟨⟨Z516,Z4001,Z516,Z516⟩,(R Z1362 u25 25),(R u108 Z2254 108),Z3204⟩,⟨⟨Z719,Z4080,Z719,Z719⟩,Z1582,Z2387,Z3437⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z930 u81 81),(R u108 Z1846 108),Z2679⟩,⟨⟨Z405,Z3931,Z405,Z405⟩,(R u85 Z1171 85),Z2044,(R Z2881 u64 64)⟩,⟨⟨(R Z561 u91 91),(R Z4028 u20 20),(R Z561 u91 91),(R Z561 u91 91)⟩,(R u85 Z1481 85),(R u108 Z2274 108),(R u127 Z3291 127)⟩,⟨⟨Z753,Z4100,Z753,Z753⟩,Z1641,Z2426,Z3505⟩⟩,⟨⟨⟨Z173,Z3829,Z173,Z173⟩,(R Z1036 u92 92),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z463,Z3951,Z463,Z463⟩,Z1219,(R u121 Z2093 121),(R u121 Z2941 121)⟩,⟨⟨(R u108 Z606 108),Z4045,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1515,Z2335,Z3308⟩,⟨⟨Z782,Z4119,Z782,Z782⟩,(R u101 (R u65 Z1704 65) 101),(R u108 Z2480 108),Z3578⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3653,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z809,Z4143,Z809,Z809⟩,Z1763,Z2626⟩,⟨⟨Z291,Z3896,Z291,Z291⟩,(R u21 Z1085 21),(R u37 Z1960 37),Z2793⟩,⟨⟨Z498,Z3976,Z498,Z498⟩,(R (R Z1310 u25 25) u58 58),Z2170,(R u121 Z3150 121)⟩,⟨⟨Z684,Z4067,Z684,Z684⟩,Z1546,Z2372,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z903,Z4163,Z903,Z903⟩,Z1811,Z2653⟩,⟨⟨(R Z352 u69 69),Z3918,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1133 21),Z2016,Z2839⟩,⟨⟨Z520,Z4013,Z520,Z520⟩,Z1400,(R u108 Z2258 108),(R Z3209 u122 122)⟩,⟨⟨Z723,Z4084,Z723,Z723⟩,(R u127 Z1589 127),Z2409,Z3447⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3780,(R u65 Z129 65),(R u65 Z129 65)⟩,Z956,Z1867,Z2683⟩,⟨⟨(R u65 Z434 65),Z3935,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1191,Z2049,(R Z2885 u64 64)⟩,⟨⟨Z577,(R Z4032 u20 20),Z577,Z577⟩,(R u85 Z1490 85),(R u37 Z2291 37),(R u127 Z3295 127)⟩,⟨⟨Z766,Z4106,Z766,Z766⟩,(R Z1653 u92 92),Z2435,Z3522⟩⟩,⟨⟨⟨Z179,Z3854,Z179,Z179⟩,(R Z1040 u92 92),(R u37 Z1909 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z471,Z3955,Z471,Z471⟩,Z1223,(R u121 Z2106 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z622,(R Z4050 u91 91),Z622,Z622⟩,Z1525,Z2343,Z3317⟩,⟨⟨Z786,Z4124,Z786,Z786⟩,Z1727,Z2541,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z815,Z4148,Z815,Z815⟩,Z1772,Z2636⟩,⟨⟨(R Z298 u69 69),(R Z3902 u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1106 85),(R u37 Z1972 37),Z2797⟩,⟨⟨Z503,(R Z3981 u20 20),Z503,Z503⟩,(R Z1314 u58 58),(R u108 Z2201 108),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z698,Z4071,Z698,Z698⟩,Z1553,Z2376,Z3390⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3752,(R u1 Z91 1),(R u1 Z91 1)⟩,Z921,Z1831,Z2661⟩,⟨⟨Z378,Z3923,Z378,Z378⟩,(R u85 Z1156 85),Z2022,(R u127 Z2849 127)⟩,⟨⟨Z539,(R Z4020 u20 20),Z539,Z539⟩,Z1407,(R u108 Z2262 108),(R u127 Z3246 127)⟩,⟨⟨Z743,Z4089,Z743,Z743⟩,Z1606,(R u127 Z2414 127),Z3460⟩⟩,⟨⟨⟨Z146,Z3816,Z146,Z146⟩,Z972,(R u101 Z1889 101),Z2687⟩,⟨⟨(R u65 Z446 65),Z3940,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1203 u20 20),Z2053,Z2906⟩,⟨⟨(R Z588 u44 44),Z4037,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1501,(R u101 Z2317 101),(R u127 Z3299 127)⟩,⟨⟨Z773,Z4110,Z773,Z773⟩,(R Z1657 u92 92),(R (R Z2458 u44 44) u64 64),Z3546⟩⟩,⟨⟨⟨Z184,Z3862,Z184,Z184⟩,(R u85 Z1060 85),(R u101 Z1932 101),Z2765⟩,⟨⟨Z475,(R Z3963 u20 20),Z475,Z475⟩,Z1227,Z2135,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z647,(R Z4054 u91 91),Z647,Z647⟩,Z1532,Z2348,Z3322⟩,⟨⟨Z790,Z4128,Z790,Z790⟩,Z1735,(R (R Z2562 u49 49) u58 58),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3620,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z796,Z4134,Z796,Z796⟩,Z1756,Z2579⟩,⟨⟨(R Z272 u5 5),Z3874,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1076,(R u101 Z1937 101),Z2771⟩,⟨⟨Z486,Z3969,Z486,Z486⟩,(R u121 Z1271 121),(R (R Z2143 u44 44) u58 58),(R u108 Z3095 108)⟩,⟨⟨Z656,(R Z4059 u91 91),Z656,Z656⟩,Z1539,Z2361,Z3328⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z822,Z4154,Z822,Z822⟩,Z1796,(R Z2645 u123 123)⟩,⟨⟨Z332,Z3908,Z332,Z332⟩,(R u85 Z1111 85),(R u101 Z1995 101),Z2803⟩,⟨⟨Z512,Z3995,Z512,Z512⟩,(R Z1339 u122 122),(R u108 Z2251 108),Z3193⟩,⟨⟨Z707,Z4076,Z707,Z707⟩,Z1561,Z2382,Z3433⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,Z926,(R Z1842 u44 44),Z2676⟩,⟨⟨Z402,Z3928,Z402,Z402⟩,(R u85 Z1168 85),Z2031,Z2859⟩,⟨⟨Z551,(R Z4025 u20 20),Z551,Z551⟩,(R u21 Z1461 21),(R u108 Z2268 108),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z749,Z4097,Z749,Z749⟩,(R Z1631 u64 64),Z2421,Z3495⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3825,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1019,(R u101 Z1895 101),Z2692⟩,⟨⟨Z459,Z3948,Z459,Z459⟩,Z1216,Z2060,Z2911⟩,⟨⟨(R u108 Z598 108),Z4042,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1512,Z2330,Z3305⟩,⟨⟨Z778,Z4116,Z778,Z778⟩,(R u101 (R u65 Z1692 65) 101),(R u108 Z2472 108),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z806,Z4139,Z806,Z806⟩,Z1760,(R Z2591 u122 122)⟩,⟨⟨Z288,Z3879,Z288,Z288⟩,(R u21 Z1080 21),Z1957,Z2790⟩,⟨⟨Z495,Z3973,Z495,Z495⟩,Z1299,(R u108 Z2156 108),(R u121 Z3138 121)⟩,⟨⟨(R Z670 u69 69),(R Z4063 u91 91),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1543,Z2369,Z3337⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4158,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1801,Z2649⟩,⟨⟨Z343,Z3914,Z343,Z343⟩,(R u21 Z1130 21),(R u101 Z2000 101),(R Z2832 u63 63)⟩,⟨⟨Z517,Z4003,Z517,Z517⟩,Z1395,(R u108 Z2255 108),(R Z3205 u122 122)⟩,⟨⟨Z720,Z4081,Z720,Z720⟩,(R u127 Z1583 127),Z2389,Z3439⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z932 u81 81),(R u108 Z1853 108),Z2680⟩,⟨⟨Z406,Z3932,Z406,Z406⟩,Z1180,Z2045,Z2882⟩,⟨⟨(R Z562 u91 91),(R Z4029 u20 20),(R Z562 u91 91),(R Z562 u91 91)⟩,(R u85 Z1482 85),(R u108 Z2275 108),(R u127 Z3292 127)⟩,⟨⟨Z756,Z4103,Z756,Z756⟩,Z1642,(R u127 Z2427 127),Z3517⟩⟩,⟨⟨⟨Z175,Z3830,Z175,Z175⟩,(R Z1037 u92 92),Z1905,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z466,Z3952,Z466,Z466⟩,Z1220,(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨⟨(R u108 Z609 108),Z4046,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1516,Z2340,Z3309⟩,⟨⟨Z783,Z4120,Z783,Z783⟩,Z1712,Z2485,Z3579⟩⟩⟩,⟨⟨⟨⟨Z35,Z3654,Z35,Z35⟩,⟨Z811,Z4144,Z811,Z811⟩,Z1765,Z2630⟩,⟨⟨Z293,Z3897,Z293,Z293⟩,(R u85 Z1103 85),(R u37 Z1962 37),Z2794⟩,⟨⟨Z499,Z3977,Z499,Z499⟩,(R (R Z1311 u25 25) u58 58),(R (R Z2192 u41 41) u44 44),Z3158⟩,⟨⟨Z690,Z4068,Z690,Z690⟩,Z1547,Z2373,Z3352⟩⟩,⟨⟨⟨Z87,Z3745,Z87,Z87⟩,⟨(R Z904 u20 20),Z4165,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1813,Z2655⟩,⟨⟨Z353,Z3919,Z353,Z353⟩,(R u21 Z1140 21),Z2017,(R u127 Z2840 127)⟩,⟨⟨Z521,(R Z4017 u20 20),Z521,Z521⟩,Z1401,(R u108 Z2259 108),(R Z3210 u122 122)⟩,⟨⟨Z724,Z4085,Z724,Z724⟩,(R u127 Z1595 127),(R u127 Z2411 127),Z3454⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3782,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z959 u20 20),(R u37 Z1873 37),Z2684⟩,⟨⟨(R u65 Z440 65),Z3936,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1196,Z2050,Z2887⟩,⟨⟨Z579,(R Z4034 u91 91),Z579,Z579⟩,(R u85 Z1493 85),(R u101 Z2304 101),(R u127 Z3296 127)⟩,⟨⟨Z767,Z4107,Z767,Z767⟩,(R Z1654 u92 92),Z2437,Z3524⟩⟩,⟨⟨⟨Z180,Z3859,Z180,Z180⟩,(R Z1041 u92 92),(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z472,Z3957,Z472,Z472⟩,Z1224,(R u121 Z2109 121),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R Z643 u5 5),(R Z4051 u91 91),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1527,Z2344,Z3318⟩,⟨⟨Z787,Z4125,Z787,Z787⟩,Z1728,Z2553,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z817,Z4149,Z817,Z817⟩,Z1773,Z2639⟩,⟨⟨Z300,Z3903,Z300,Z300⟩,(R u85 Z1107 85),(R u101 Z1985 101),Z2798⟩,⟨⟨Z504,Z3983,Z504,Z504⟩,Z1331,(R u108 Z2203 108),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z702,Z4072,Z702,Z702⟩,Z1554,Z2377,Z3395⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3754,(R u1 Z92 1),(R u1 Z92 1)⟩,Z922,Z1834,Z2664⟩,⟨⟨Z387,(R Z3924 u91 91),Z387,Z387⟩,(R u85 Z1157 85),Z2025,(R u127 Z2850 127)⟩,⟨⟨Z542,(R Z4021 u20 20),Z542,Z542⟩,Z1410,(R u108 Z2263 108),(R u127 Z3247 127)⟩,⟨⟨Z745,Z4090,Z745,Z745⟩,Z1608,Z2415,Z3465⟩⟩,⟨⟨⟨Z150,Z3817,Z150,Z150⟩,(R (R Z983 u81 81) u91 91),(R u101 Z1890 101),Z2688⟩,⟨⟨(R u65 Z447 65),(R Z3943 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1205 u20 20),Z2054,Z2907⟩,⟨⟨(R Z589 u44 44),Z4038,(R Z589 u44 44),(R Z589 u44 44)⟩,Z1503,(R u101 Z2320 101),(R u127 Z3300 127)⟩,⟨⟨Z774,Z4111,Z774,Z774⟩,(R Z1658 u92 92),(R Z2459 u64 64),Z3564⟩⟩,⟨⟨⟨Z186,Z3863,Z186,Z186⟩,(R u85 Z1062 85),(R u101 Z1933 101),Z2766⟩,⟨⟨Z477,Z3964,Z477,Z477⟩,Z1228,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z648,(R Z4055 u91 91),Z648,Z648⟩,Z1533,Z2353,Z3323⟩,⟨⟨Z792,Z4129,Z792,Z792⟩,Z1737,(R (R Z2563 u49 49) u58 58),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z797,Z4136,Z797,Z797⟩,Z1757,Z2586⟩,⟨⟨Z284,Z3875,Z284,Z284⟩,(R u21 Z1077 21),(R u101 Z1938 101),Z2776⟩,⟨⟨Z488,Z3970,Z488,Z488⟩,(R u121 Z1280 121),(R u108 Z2145 108),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z666 u69 69),(R Z4060 u91 91),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1540,Z2362,Z3331⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z823,Z4155,Z823,Z823⟩,Z1797,(R Z2646 u123 123)⟩,⟨⟨Z333,Z3909,Z333,Z333⟩,(R u85 Z1112 85),(R u101 Z1996 101),Z2804⟩,⟨⟨Z513,Z3997,Z513,Z513⟩,(R (R Z1340 u92 92) u122 122),(R u108 Z2252 108),Z3198⟩,⟨⟨Z710,Z4077,Z710,Z710⟩,Z1570,Z2383,Z3434⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,Z927,(R Z1843 u44 44),Z2677⟩,⟨⟨Z403,Z3929,Z403,Z403⟩,(R u85 Z1169 85),Z2034,Z2871⟩,⟨⟨Z556,(R Z4026 u20 20),Z556,Z556⟩,(R u85 Z1475 85),(R u108 Z2269 108),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z751,Z4098,Z751,Z751⟩,(R Z1632 u64 64),(R u127 Z2424 127),Z3496⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3827,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1027,(R u101 Z1896 101),Z2693⟩,⟨⟨Z460,Z3949,Z460,Z460⟩,Z1217,Z2062,(R u121 Z2939 121)⟩,⟨⟨(R u108 Z600 108),Z4043,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1513,Z2332,Z3306⟩,⟨⟨Z780,Z4117,Z780,Z780⟩,(R u101 (R u65 Z1698 65) 101),(R u108 Z2473 108),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z807,Z4141,Z807,Z807⟩,Z1761,(R Z2593 u122 122)⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,(R u21 Z1081 21),Z1958,Z2791⟩,⟨⟨Z496,Z3974,Z496,Z496⟩,Z1300,(R u108 Z2158 108),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z671,Z4065,Z671,Z671⟩,Z1544,Z2370,Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,Z4159,Z883,Z883⟩,Z1808,Z2650⟩,⟨⟨Z344,Z3915,Z344,Z344⟩,(R u21 Z1131 21),Z2009,(R u127 Z2837 127)⟩,⟨⟨Z518,Z4009,Z518,Z518⟩,Z1397,(R u108 Z2256 108),(R Z3206 u122 122)⟩,⟨⟨Z721,Z4082,Z721,Z721⟩,Z1587,Z2391,Z3445⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3776,(R u65 Z127 65),(R u65 Z127 65)⟩,Z936,(R u108 Z1859 108),Z2681⟩,⟨⟨(R u1 Z411 1),Z3933,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1182,Z2046,(R Z2883 u64 64)⟩,⟨⟨(R Z563 u91 91),(R Z4030 u20 20),(R Z563 u91 91),(R Z563 u91 91)⟩,(R u85 Z1484 85),Z2276,(R u127 Z3293 127)⟩,⟨⟨Z761,Z4104,Z761,Z761⟩,Z1647,(R u127 Z2428 127),Z3519⟩⟩,⟨⟨⟨Z177,Z3831,Z177,Z177⟩,Z1038,(R u37 Z1907 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z469,Z3953,Z469,Z469⟩,Z1221,(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨⟨(R Z612 u92 92),Z4047,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1518,Z2341,Z3310⟩,⟨⟨Z784,Z4121,Z784,Z784⟩,Z1723,(R u121 Z2516 121),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3656,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z813,Z4145,Z813,Z813⟩,Z1770,Z2632⟩,⟨⟨(R Z294 u69 69),(R Z3900 u20 20),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1104 85),(R u37 Z1969 37),Z2795⟩,⟨⟨Z501,Z3978,Z501,Z501⟩,(R (R Z1312 u25 25) u58 58),(R u108 Z2197 108),Z3178⟩,⟨⟨Z694,Z4069,Z694,Z694⟩,Z1548,Z2374,Z3375⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,(R Z906 u20 20),Z1814,Z2658⟩,⟨⟨Z365,Z3920,Z365,Z365⟩,(R u21 Z1141 21),Z2019,(R u127 Z2841 127)⟩,⟨⟨Z522,(R (R Z4018 u20 20) u91 91),Z522,Z522⟩,Z1404,(R u108 Z2260 108),(R u127 Z3239 127)⟩,⟨⟨Z734,Z4086,Z734,Z734⟩,(R u127 Z1599 127),Z2412,Z3456⟩⟩,⟨⟨⟨Z139,Z3800,Z139,Z139⟩,Z968,(R u37 Z1879 37),Z2685⟩,⟨⟨(R u65 Z441 65),Z3937,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1197,Z2051,Z2889⟩,⟨⟨Z582,Z4035,Z582,Z582⟩,Z1496,(R u101 Z2311 101),(R u127 Z3297 127)⟩,⟨⟨Z771,Z4108,Z771,Z771⟩,(R Z1655 u92 92),(R (R Z2456 u44 44) u64 64),Z3525⟩⟩,⟨⟨⟨Z181,Z3860,Z181,Z181⟩,(R u21 Z1046 21),(R u37 Z1911 37),Z2753⟩,⟨⟨Z473,Z3958,Z473,Z473⟩,Z1225,Z2112,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R Z644 u5 5),(R Z4052 u91 91),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1529,Z2345,Z3319⟩,⟨⟨Z788,Z4126,Z788,Z788⟩,Z1729,Z2554,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3665,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z818,Z4150,Z818,Z818⟩,Z1774,(R Z2641 u123 123)⟩,⟨⟨Z305,Z3905,Z305,Z305⟩,(R u85 Z1108 85),(R u101 Z1986 101),Z2799⟩,⟨⟨Z505,(R Z3985 u91 91),Z505,Z505⟩,(R (R Z1336 u92 92) u122 122),(R u108 Z2205 108),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z703,Z4073,Z703,Z703⟩,Z1556,Z2378,Z3417⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,Z923,Z1837,(R Z2669 u20 20)⟩,⟨⟨Z391,Z3925,Z391,Z391⟩,(R u85 Z1159 85),Z2028,Z2851⟩,⟨⟨Z543,(R Z4022 u20 20),Z543,Z543⟩,Z1413,(R u108 Z2265 108),(R u127 Z3257 127)⟩,⟨⟨Z746,Z4093,Z746,Z746⟩,Z1627,(R u127 Z2416 127),Z3467⟩⟩,⟨⟨⟨Z152,Z3822,Z152,Z152⟩,(R (R Z988 u81 81) u91 91),(R u101 Z1891 101),Z2689⟩,⟨⟨(R u65 Z449 65),Z3944,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1213,Z2056,Z2908⟩,⟨⟨(R Z590 u44 44),Z4039,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1504,(R u101 Z2322 101),Z3301⟩,⟨⟨Z775,Z4112,Z775,Z775⟩,Z1659,(R (R Z2460 u44 44) u64 64),Z3566⟩⟩,⟨⟨⟨Z191,Z3864,Z191,Z191⟩,(R u85 Z1064 85),(R u101 Z1934 101),Z2767⟩,⟨⟨Z478,(R Z3965 u91 91),Z478,Z478⟩,Z1231,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z650,(R Z4056 u91 91),Z650,Z650⟩,Z1536,Z2354,Z3325⟩,⟨⟨Z793,Z4130,Z793,Z793⟩,Z1750,(R (R Z2565 u49 49) u58 58),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z804,Z4137,Z804,Z804⟩,Z1758,(R Z2588 u122 122)⟩,⟨⟨Z285,Z3876,Z285,Z285⟩,(R u21 Z1078 21),(R u101 Z1939 101),Z2777⟩,⟨⟨Z491,Z3971,Z491,Z491⟩,(R (R Z1282 u81 81) u91 91),(R u108 Z2147 108),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R Z668 u69 69),(R Z4061 u91 91),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1541,Z2365,Z3333⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z825,Z4156,Z825,Z825⟩,Z1799,Z2647⟩,⟨⟨Z334,Z3910,Z334,Z334⟩,Z1128,(R u101 Z1997 101),Z2806⟩,⟨⟨Z515,Z3999,Z515,Z515⟩,(R u59 Z1360 59),(R u108 Z2253 108),Z3199⟩,⟨⟨Z718,Z4079,Z718,Z718⟩,(R Z1579 u63 63),Z2386,Z3436⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,Z929,(R Z1844 u44 44),Z2678⟩,⟨⟨Z404,Z3930,Z404,Z404⟩,(R u85 Z1170 85),Z2043,(R Z2880 u64 64)⟩,⟨⟨(R Z559 u91 91),(R Z4027 u20 20),(R Z559 u91 91),(R Z559 u91 91)⟩,(R u85 Z1478 85),(R u108 Z2271 108),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z752,Z4099,Z752,Z752⟩,Z1636,(R u127 Z2425 127),Z3500⟩⟩,⟨⟨⟨Z172,Z3828,Z172,Z172⟩,Z1028,(R u101 Z1898 101),Z2694⟩,⟨⟨Z462,Z3950,Z462,Z462⟩,Z1218,Z2063,(R u121 Z2940 121)⟩,⟨⟨(R u108 Z604 108),Z4044,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1514,Z2333,Z3307⟩,⟨⟨Z781,Z4118,Z781,Z781⟩,(R u101 (R u65 Z1703 65) 101),(R u108 Z2474 108),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,Z4142,Z808,Z808⟩,Z1762,Z2594⟩,⟨⟨Z290,Z3895,Z290,Z290⟩,(R u21 Z1083 21),(R u37 Z1959 37),Z2792⟩,⟨⟨Z497,Z3975,Z497,Z497⟩,Z1305,(R Z2168 u122 122),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z681,Z4066,Z681,Z681⟩,Z1545,Z2371,Z3341⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z901,Z4162,Z901,Z901⟩,Z1809,Z2652⟩,⟨⟨(R Z349 u69 69),Z3916,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1132 21),Z2011,Z2838⟩,⟨⟨Z519,Z4011,Z519,Z519⟩,Z1398,(R u108 Z2257 108),(R Z3207 u122 122)⟩,⟨⟨Z722,Z4083,Z722,Z722⟩,(R u127 Z1588 127),(R Z2408 u63 63),Z3446⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3778,(R u65 Z128 65),(R u65 Z128 65)⟩,Z954,(R u108 Z1861 108),Z2682⟩,⟨⟨(R u1 Z417 1),Z3934,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1190,Z2047,(R Z2884 u64 64)⟩,⟨⟨Z565,(R Z4031 u20 20),Z565,Z565⟩,(R u85 Z1487 85),(R u37 Z2278 37),(R u127 Z3294 127)⟩,⟨⟨Z764,Z4105,Z764,Z764⟩,Z1648,Z2430,Z3521⟩⟩,⟨⟨⟨Z178,Z3832,Z178,Z178⟩,(R Z1039 u92 92),(R u37 Z1908 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z470,Z3954,Z470,Z470⟩,Z1222,(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨⟨Z618,Z4048,Z618,Z618⟩,Z1519,Z2342,Z3316⟩,⟨⟨Z785,Z4122,Z785,Z785⟩,Z1726,(R Z2537 u81 81),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3658,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z814,Z4146,Z814,Z814⟩,Z1771,Z2633⟩,⟨⟨(R Z296 u69 69),Z3901,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1105 85),(R u37 Z1970 37),Z2796⟩,⟨⟨Z502,Z3979,Z502,Z502⟩,(R (R Z1313 u25 25) u58 58),(R u108 Z2198 108),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z697,Z4070,Z697,Z697⟩,Z1550,Z2375,Z3380⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3747,(R u1 Z90 1),(R u1 Z90 1)⟩,Z920,Z1818,Z2659⟩,⟨⟨Z375,(R Z3922 u20 20),Z375,Z375⟩,(R u21 Z1142 21),Z2020,Z2842⟩,⟨⟨Z538,(R Z4019 u20 20),Z538,Z538⟩,Z1406,(R u108 Z2261 108),(R u127 Z3245 127)⟩,⟨⟨Z736,Z4088,Z736,Z736⟩,(R Z1600 u91 91),Z2413,Z3458⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,Z969,(R u37 (R Z1888 u5 5) 37),Z2686⟩,⟨⟨(R u65 Z443 65),Z3938,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1202,Z2052,Z2900⟩,⟨⟨(R Z587 u44 44),Z4036,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1500,(R u101 Z2313 101),(R u127 Z3298 127)⟩,⟨⟨Z772,Z4109,Z772,Z772⟩,Z1656,(R Z2457 u44 44),Z3545⟩⟩,⟨⟨⟨Z183,Z3861,Z183,Z183⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1913 37),Z2764⟩,⟨⟨Z474,Z3959,Z474,Z474⟩,Z1226,Z2117,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z645,(R Z4053 u91 91),Z645,Z645⟩,Z1530,Z2346,Z3321⟩,⟨⟨Z789,Z4127,Z789,Z789⟩,Z1732,Z2560,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3666,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z819,Z4151,Z819,Z819⟩,Z1775,(R Z2642 u123 123)⟩,⟨⟨(R Z323 u5 5),Z3906,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1109 85),(R u101 Z1987 101),Z2801⟩,⟨⟨Z507,Z3987,Z507,Z507⟩,(R (R Z1337 u92 92) u122 122),(R Z2222 u123 123),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z704,Z4074,Z704,Z704⟩,Z1558,Z2379,Z3427⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,Z924,(R Z1839 u44 44),Z2674⟩,⟨⟨Z400,Z3926,Z400,Z400⟩,(R u85 Z1166 85),Z2029,(R u127 Z2852 127)⟩,⟨⟨Z545,(R Z4023 u20 20),Z545,Z545⟩,Z1447,(R u108 Z2266 108),(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z747,Z4095,Z747,Z747⟩,(R Z1628 u64 64),(R u127 Z2418 127),Z3488⟩⟩,⟨⟨⟨Z156,Z3823,Z156,Z156⟩,Z1016,(R u101 Z1892 101),Z2690⟩,⟨⟨(R u65 Z450 65),(R Z3945 u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1214,Z2057,Z2909⟩,⟨⟨(R Z591 u44 44),Z4040,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1507,Z2325,Z3303⟩,⟨⟨Z776,Z4114,Z776,Z776⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2461 u44 44) u64 64),Z3568⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,(R u85 Z1066 85),(R u101 Z1935 101),Z2768⟩,⟨⟨Z479,Z3966,Z479,Z479⟩,Z1232,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3052⟩,⟨⟨Z651,(R Z4057 u91 91),Z651,Z651⟩,Z1537,Z2358,Z3326⟩,⟨⟨Z794,Z4131,Z794,Z794⟩,Z1754,(R Z2567 u58 58),Z3618⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
