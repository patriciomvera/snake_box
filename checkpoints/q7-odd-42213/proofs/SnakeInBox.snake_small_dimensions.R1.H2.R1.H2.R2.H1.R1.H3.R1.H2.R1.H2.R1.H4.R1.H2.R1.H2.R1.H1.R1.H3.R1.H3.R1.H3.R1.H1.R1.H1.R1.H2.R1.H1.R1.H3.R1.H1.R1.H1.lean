import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2721374 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 123158724870216) (lf 286727) (lf 286727)) (lf 7449600047) (lf 8855446076609906966728) (lf 3424537)) (node (lf 918828892453707908) (lf 35737953542169) (lf 1585320401457250336) (lf 3506533)) (node (lf 819738705199775878) (lf 1144019871287656622) (lf 62129856897071) (lf 139648178307096)) (node (lf 864779649611399312) (lf 647245) (lf 1711436585126035516) (lf 1925288))) (node (node (node (lf 13221601413) (lf 138552827412566) (lf 13221601413) (lf 13221601413)) (lf 106114751783081) (lf 188022797295638) (lf 3326257)) (node (lf 10134659219) (lf 35738221977629) (lf 1612345848116068390) (lf 3424633)) (node (lf 87971199107208) (lf 1153027620231053472) (lf 9372026984762365821102) (lf 138548935098396)) (node (lf 100617059377319) (lf 15906513101) (lf 1153061709118554302) (lf 136351522422836))) (node (node (node (lf 11208351879) (lf 17046683748) (lf 11208351879) (lf 11208351879)) (lf 12282405043) (lf 53332555702301) (lf 3342663)) (node (lf 10537312403) (lf 139101174472877) (lf 66527500738633) (lf 83572547584016)) (node (lf 88521223397525) (lf 1630279) (lf 9445818464107210014896) (lf 16107044894)) (node (lf 792726454291169416) (lf 16040714439) (lf 141304224686305) (lf 12885450816))) (node (node (node (lf 110512261111943) (lf 138554572243056) (lf 110512261111943) (lf 110512261111943)) (lf 34638441930791) (lf 105785658223678075989245982) (lf 3473751)) (node (lf 17044108140551) (lf 69823350956079) (lf 1941739) (lf 10200793112)) (node (lf 35736342732825) (lf 118211393151111) (lf 1024053) (lf 1925155)) (node (lf 7315267629) (lf 101553901283135817486237712) (lf 3293443) (lf 14362894422)))) (node (node (node (node (lf 1204357) (lf 15772221512) (lf 1204357) (lf 1204357)) (lf 12819226791) (lf 1728659) (lf 3277083)) (node (lf 113809185431687) (lf 4228358203) (lf 140752589668560) (lf 3506535)) (node (lf 963870385950048390) (lf 35738356162593) (lf 110620845065368920025317422) (lf 100066027552796)) (node (lf 319523) (lf 1794253) (lf 140754468946108) (lf 17047027838))) (node (node (node (lf 1105927) (lf 15033262176) (lf 1105927) (lf 1105927)) (lf 132504104607919) (lf 122060220809414) (lf 3424567)) (node (lf 12013723795) (lf 68723839311901) (lf 1044962122311188646) (lf 3539321)) (node (lf 50029859676187) (lf 581699) (lf 62129454063665) (lf 12080021534)) (node (lf 127005875314855) (lf 1695823) (lf 141304359002361) (lf 12214362166))) (node (node (node (lf 13356032135) (lf 136354877866086) (lf 13356032135) (lf 13356032135)) (lf 12282388627) (lf 53332690034775) (lf 3490121)) (node (lf 99516071190661) (lf 139100905971869) (lf 132506789404841) (lf 100065222246416)) (node (lf 846764701413179532) (lf 47833655336967) (lf 9445818463007429755056) (lf 1376291)) (node (lf 1044931881915941000) (lf 1712209) (lf 141303956250817) (lf 123158187999296))) (node (node (node (lf 110511187370117) (lf 139654889193596) (lf 110511187370117) (lf 110511187370117)) (lf 11437260579666835849238) (lf 140202833862871) (lf 3277149)) (node (lf 47830433718279) (lf 69823216672815) (lf 1941613) (lf 105563317338136)) (node (lf 35736342700049) (lf 8486466154191170060422) (lf 17181909224) (lf 17046683683)) (node (lf 15906250925) (lf 123709085573265) (lf 3449251) (lf 1597540)))) (node (node (node (node (lf 1597587) (lf 139651399532616) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 14161584277) (lf 3211559)) (node (lf 44533509398537) (lf 16845889723) (lf 1153045214564843680) (lf 3342703)) (node (lf 10330428896601853558792) (lf 11806208974138999439392) (lf 132507192058031) (lf 109961632350236)) (node (lf 94569275629700) (lf 1794243) (lf 210015244632158) (lf 13087703092))) (node (node (node (lf 2617434119) (lf 138553498501216) (lf 2617434119) (lf 2617434119)) (lf 106114751766673) (lf 999917328870719638) (lf 3277117)) (node (lf 15944596496389) (lf 139101174472891) (lf 62129454243941) (lf 3416479)) (node (lf 119859250946194) (lf 1859779) (lf 13577312605488242360368) (lf 1597470)) (node (lf 819750800968704134) (lf 6375989319) (lf 141304358969585) (lf 123157516910646))) (node (node (node (lf 13745036271621) (lf 16108052592) (lf 13745036271621) (lf 13745036271621)) (lf 99517816152213) (lf 69825498701911) (lf 3260747)) (node (lf 10537312389) (lf 1564735) (lf 136905372803273) (lf 123154966773776)) (node (lf 86441664369572614550765582) (lf 98530627489893313900199942) (lf 1859795) (lf 548899)) (node (lf 10994736881380318609442) (lf 53331750395977) (lf 9482770504547611443392) (lf 15772155968))) (node (node (lf 110512261177481) (lf 100617260679318) (lf 1008928926708973774) (lf 3318163)) (node (lf 47832446984199) (lf 106115691372719) (lf 139104396091597) (lf 117657945423896)) (node (lf 88521223381137) (lf 57729796874249) (lf 17181909224) (lf 1376323)) (node (lf 15906218125) (lf 114912724066449) (lf 3178761) (lf 16107724912)))) (node (node (node (node (lf 78582687194285503361908741) (lf 14362173526) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 35737416605713) (lf 14094467220) (lf 3244331)) (node (lf 7674638256168252850312) (lf 35738222026805) (lf 1892455) (lf 3506545)) (node (lf 720660063086346376) (lf 141300197728433) (lf 140203773452495) (lf 126454307012636)) (node (lf 56628540203047) (lf 6241755205) (lf 141304358985951) (lf 12080414772))) (node (node (node (lf 10134560903) (lf 1925220) (lf 10134560903) (lf 10134560903)) (lf 132504104607913) (lf 1126021967331868826) (lf 3506497)) (node (lf 86321931657363) (lf 106115557138605) (lf 62129454243913) (lf 3441023)) (node (lf 51129505521685) (lf 13758963909) (lf 141303419347177) (lf 819230)) (node (lf 128104447402149) (lf 14027448519) (lf 141304358904001) (lf 131953610063926))) (node (node (node (lf 84122371432583) (lf 16913358972) (lf 84122371432583) (lf 84122371432583)) (lf 99517749035156) (lf 69825498701855) (lf 3359055)) (node (lf 1237015) (lf 35738356211759) (lf 1117024664621465800) (lf 136349106503696)) (node (lf 35736342749209) (lf 113812943986823) (lf 1024121) (lf 15033172003)) (node (lf 128655344124076) (lf 62128917192777) (lf 3195139) (lf 139650862661696))) (node (node (lf 86321394720901) (lf 31339772813337) (lf 1144036915530088654) (lf 3490145)) (node (lf 118207768879239) (lf 140200551833775) (lf 1135037413930401964) (lf 10201423896)) (node (lf 123708011454621) (lf 936859236700815496) (lf 17114816731) (lf 15033761888)) (node (lf 7449485359) (lf 132506252353737) (lf 3326223) (lf 16913031292))))) (node (node (node (node (node (lf 286739) (lf 13422592072) (lf 286739) (lf 286739)) (lf 11879702695) (lf 8855378520966094717072) (lf 3473689)) (node (lf 1171471) (lf 66524816023605) (lf 1585320401323032608) (lf 3359079)) (node (lf 963853893275631750) (lf 1144019321196298414) (lf 69826572574799) (lf 10469228572)) (node (lf 1008894837687255184) (lf 12175328519692063703106) (lf 141304224653501) (lf 16107503728))) (node (node (node (lf 11074183301) (lf 139652339056726) (lf 11074183301) (lf 11074183301)) (lf 97318524493969) (lf 188022327394326) (lf 3391797)) (node (lf 10403094675) (lf 68723839311925) (lf 1612349146650951718) (lf 3449251)) (node (lf 87971199090824) (lf 1153027620096835744) (lf 1974385) (lf 139648446742556)) (node (lf 96218610196615) (lf 15906480325) (lf 1153061709118423230) (lf 138550545711156))) (node (node (node (lf 13355835527) (lf 15435915366) (lf 13355835527) (lf 13355835527)) (lf 12550840499) (lf 68725987057693) (lf 3375433)) (node (lf 12147925139) (lf 139101174472861) (lf 66528037642313) (lf 85771570872336)) (node (lf 103914654638235) (lf 47834058006599) (lf 8892402629997261095088) (lf 16643981342)) (node (lf 1044931881915957412) (lf 13893165199) (lf 141304224686273) (lf 13087801408))) (node (node (node (lf 84122371432581) (lf 139654083887216) (lf 84122371432581) (lf 84122371432581)) (lf 1396149973103861798) (lf 123710025195735) (lf 3490135)) (node (lf 30238650343447) (lf 69823350956063) (lf 1958123) (lf 11275534360)) (node (lf 53328528777241) (lf 127008023044231) (lf 827445) (lf 16107044899)) (node (lf 7315365933) (lf 123709085573321) (lf 3326211) (lf 15033172035)))) (node (node (node (node (lf 1597573) (lf 131954818023496) (lf 1597573) (lf 1597573)) (lf 11745419407) (lf 14698602707) (lf 3522845)) (node (lf 113811198713999) (lf 12819341499) (lf 123709957996704) (lf 3539303)) (node (lf 1253401) (lf 11806208975238779568160) (lf 110621361578709332567638062) (lf 105563585773596)) (node (lf 1351717) (lf 1695939) (lf 139105000063164) (lf 100067638165556))) (node (node (node (lf 1006706695) (lf 15772418144) (lf 1006706695) (lf 1006706695)) (lf 106114751766697) (lf 122060220809366) (lf 3473719)) (node (lf 1220629) (lf 95509714816837451367415836) (lf 1071984270166769830) (lf 3187075)) (node (lf 10404369013426366930962) (lf 1614019) (lf 13577312605488510992464) (lf 12214255646)) (node (lf 127004935774343) (lf 5436465223) (lf 141304359002353) (lf 13087719478))) (node (node (node (lf 7305658333200028598407) (lf 138553901154406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12550824083) (lf 69825498701915) (lf 3162443)) (node (lf 10268876933) (lf 139100905906333) (lf 136904835915977) (lf 13087408144)) (node (lf 52231030448159) (lf 56629748359175) (lf 2056419) (lf 12080021539)) (node (lf 385069) (lf 53331750412361) (lf 141303956119745) (lf 12885721152))) (node (node (lf 110512261111941) (lf 105015642742935) (lf 140202833862863) (lf 3211615)) (node (lf 47832447000599) (lf 69823216672799) (lf 68727060930661) (lf 10201096216)) (node (lf 53328528744465) (lf 8486466157489704943750) (lf 17181909224) (lf 12080971828)) (node (lf 12684992677) (lf 132505178595473) (lf 3514795) (lf 15435874371)))) (node (node (node (node (lf 106662426886276) (lf 123159664394326) (lf 106662426886276) (lf 106662426886276)) (lf 8781505959783715618958) (lf 1720516) (lf 3227943)) (node (lf 6493974569610265067656) (lf 16845856923) (lf 140752589553824) (lf 3375473)) (node (lf 10330428900450345598984) (lf 106115691421873) (lf 140203907735759) (lf 117658213859356)) (node (lf 98967322140804) (lf 1053962173398220994) (lf 210015244632126) (lf 109963242962996))) (node (node (node (lf 4764917767) (lf 139653010145376) (lf 4764917767) (lf 4764917767)) (lf 132504104607917) (lf 6376104027) (lf 3350935)) (node (lf 29139004497941) (lf 103916399665309) (lf 66527500755045) (lf 3359103)) (node (lf 1286173) (lf 1613893) (lf 13577312604388730732592) (lf 13422362654)) (node (lf 1035923583082487942) (lf 7449731143) (lf 141304358969569) (lf 12214632502))) (node (node (node (lf 40133852209157) (lf 16643981419) (lf 40133852209157) (lf 40133852209157)) (lf 103915996881045) (lf 53332690001951) (lf 3293515)) (node (lf 12147990677) (lf 35738356244535) (lf 136905372803241) (lf 9664495632)) (node (lf 1318945) (lf 98531217785703672605851654) (lf 1859763) (lf 1597475)) (node (lf 1433773) (lf 62127843418185) (lf 9482761497348356702400) (lf 131954281152576))) (node (node (lf 110512261243017) (lf 104465886920854) (lf 1144037465621479638) (lf 3375457)) (node (lf 100615582834835) (lf 140200686117047) (lf 139104396091565) (lf 123155503644696)) (node (lf 123705863938201) (lf 12101532530700077023300) (lf 17114833147) (lf 1597608)) (node (lf 1433647) (lf 132506252353741) (lf 3211529) (lf 16643981379)))) (node (node (node (node (lf 10000343173) (lf 15772336214) (lf 10000343173) (lf 10000343173)) (lf 62126769446957) (lf 1605780) (lf 3260715)) (node (lf 7674638256168252833928) (lf 35738222026781) (lf 61029808136231) (lf 3539313)) (node (lf 720660063086346376) (lf 141300197728417) (lf 140203773452463) (lf 10469859356)) (node (lf 56628540137479) (lf 7315628109) (lf 141304358887647) (lf 126455917625396))) (node (node (node (lf 11208302727) (lf 16107044964) (lf 11208302727) (lf 11208302727)) (lf 132503030800529) (lf 68725987057755) (lf 3522881)) (node (lf 99516071190675) (lf 106115557138589) (lf 66527500755017) (lf 3473791)) (node (lf 33537050976269) (lf 13490495621) (lf 141303419347121) (lf 15435874334)) (node (lf 97318121808009) (lf 14966989007) (lf 141304224751857) (lf 136351656640566))) (node (node (node (lf 92918464454791) (lf 17046683755) (lf 92918464454791) (lf 92918464454791)) (lf 846776247694688404) (lf 69825364451415) (lf 3178833)) (node (lf 17044108140563) (lf 35738356211743) (lf 1080992019110232232) (lf 138548129792016)) (node (lf 53328528793625) (lf 127008023060679) (lf 991333) (lf 819235)) (node (lf 1417261) (lf 53331750363153) (lf 3227907) (lf 13422362691))) (node (node (lf 95118293082253) (lf 35737953558553) (lf 1843297) (lf 3514795)) (node (lf 118209782161559) (lf 864796144299327662) (lf 1957999) (lf 131951596797976)) (node (lf 123705863905425) (lf 1044945627757707400) (lf 17114816699) (lf 1376356)) (node (lf 4228243495) (lf 123709085524113) (lf 3277077) (lf 17046683715))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126457259802696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 1761491) (lf 3490073)) (node (lf 9961593105863934074886) (lf 66524279119897) (lf 123710025113761) (lf 3424615)) (node (lf 963870386017198226) (lf 1581121) (lf 69826572574767) (lf 11275567132)) (node (lf 1008911880453062808) (lf 1695949) (lf 140754468946156) (lf 16644374648))) (node (node (node (lf 13221666949) (lf 15033204832) (lf 13221666949) (lf 13221666949)) (lf 132503030849705) (lf 1540282755446259734) (lf 3522869)) (node (lf 14161191059) (lf 35738221912093) (lf 1071984270166999238) (lf 3473785)) (node (lf 17044376608787) (lf 1597507) (lf 62129856913489) (lf 286750)) (node (lf 127005338443943) (lf 13758931085) (lf 1153061708313116862) (lf 139650057355316))) (node (node (node (lf 11208417415) (lf 15772467302) (lf 11208417415) (lf 11208417415)) (lf 12148170899) (lf 12839492372788972978204) (lf 3424585)) (node (lf 99516339658901) (lf 103915996946589) (lf 136905372803303) (lf 9663922192)) (node (lf 103914654638229) (lf 56630151028807) (lf 9445818464107209818288) (lf 16912449566)) (node (lf 1044928033423917192) (lf 16040845519) (lf 141304224555201) (lf 109964048269376))) (node (node (node (lf 92918464454789) (lf 138555109113976) (lf 92918464454789) (lf 92918464454789)) (lf 1396149973103861782) (lf 140202833862875) (lf 3539287)) (node (lf 47830836387863) (lf 69823216705591) (lf 1925347) (lf 98966247473176)) (node (lf 35736342732817) (lf 7896134315035445444742) (lf 2039929) (lf 16643981347)) (node (lf 11879686309) (lf 114912858284177) (lf 3350935) (lf 15033983072)))) (node (node (node (node (lf 1204359) (lf 136352864600136) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 14430134419) (lf 3490079)) (node (lf 113261375774854) (lf 12685107379) (lf 140752589668512) (lf 3211631)) (node (lf 10330320810210796666888) (lf 11806208975238779502624) (lf 140203907735783) (lf 10469531676)) (node (lf 99517413531813) (lf 1794255) (lf 140754468831420) (lf 105565196386356))) (node (node (node (lf 2617319431) (lf 131956428636256) (lf 2617319431) (lf 2617319431)) (lf 97318390276241) (lf 118211594469526) (lf 3506487)) (node (lf 15944596496403) (lf 106115557187765) (lf 1071983720075411622) (lf 3219847)) (node (lf 120407060603027) (lf 1630403) (lf 13577312605488510992432) (lf 12885426206)) (node (lf 127005875364007) (lf 7449747535) (lf 141304359002337) (lf 109963377180726))) (node (node (node (lf 1122313) (lf 139653412798566) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 53332690034719) (lf 3195211)) (node (lf 12147957909) (lf 7084401006900703232156) (lf 136904835915945) (lf 109960827043856)) (node (lf 52231030431767) (lf 56630687948871) (lf 2056403) (lf 12214255651)) (node (lf 385059) (lf 62127843434569) (lf 9482770506747171700928) (lf 126456722931776))) (node (node (lf 92919001391241) (lf 104465887019174) (lf 140202699612375) (lf 3244383)) (node (lf 47832446984211) (lf 106115691405495) (lf 62129722662989) (lf 13087473688)) (node (lf 53330676293657) (lf 1646665) (lf 2097401) (lf 12215189558)) (node (lf 15906218149) (lf 123709085556937) (lf 3547567) (lf 15436636262)))) (node (node (node (node (lf 1409359877) (lf 14362116182) (lf 1409359877) (lf 1409359877)) (lf 1450033) (lf 1720468) (lf 3309863)) (node (lf 7674638247921714299016) (lf 9224227824150620029082) (lf 128658297348290) (lf 3457393)) (node (lf 10330428900450345582600) (lf 106115691421857) (lf 140203907735727) (lf 123155772080156)) (node (lf 98967590576260) (lf 1679437) (lf 210015244501054) (lf 117659824472116))) (node (node (node (lf 4765048839) (lf 15435874404) (lf 4765048839) (lf 4765048839)) (lf 132503030833297) (lf 6241869851) (lf 3375425)) (node (lf 29138736029701) (lf 139100906021045) (lf 57731273498697) (lf 3383707)) (node (lf 51129237069837) (lf 55530505183301) (lf 132507192107185) (lf 14362001438)) (node (lf 1035927981531652230) (lf 5302181903) (lf 141304358969537) (lf 126456051843126))) (node (node (node (lf 40133852274697) (lf 16644923512) (lf 40133852274697) (lf 40133852274697)) (lf 103366241173668) (lf 69825498701903) (lf 3342667)) (node (lf 12147925125) (lf 35738356244511) (lf 132506789159081) (lf 126453501706256)) (node (lf 35736342749213) (lf 118211393167559) (lf 1728691) (lf 13422362659)) (node (lf 1532077) (lf 62128917192781) (lf 3162371) (lf 136352327729216))) (node (node (lf 7379382255801213173892) (lf 855784546461073558) (lf 1144037465621479630) (lf 3440993)) (node (lf 118207768879251) (lf 140200686117039) (lf 139104127393965) (lf 10201366552)) (node (lf 106113677893777) (lf 12101532526851584983048) (lf 16980599003) (lf 13423149128)) (node (lf 3288719399) (lf 123709085556881) (lf 3293453) (lf 16644595832)))) (node (node (node (node (lf 11074084997) (lf 131955757547606) (lf 11074084997) (lf 11074084997)) (lf 62126769446929) (lf 1761367) (lf 3309867)) (node (lf 1812111379) (lf 68723839311931) (lf 1612349146718330950) (lf 3252619)) (node (lf 87971199107220) (lf 1153027620231151792) (lf 9372026984762366017742) (lf 131951865233436)) (node (lf 10846928735012479320070) (lf 100344827939109294114897932) (lf 141304358756543) (lf 12080472116))) (node (node (node (lf 13355786375) (lf 16643981412) (lf 13355786375) (lf 13355786375)) (lf 8855301943827497320616) (lf 53332555816989) (lf 3547567)) (node (lf 10268876947) (lf 139101174472885) (lf 66528037642341) (lf 3506559)) (node (lf 51131384569877) (lf 13758931077) (lf 141303419314385) (lf 876574)) (node (lf 128104984289445) (lf 16040730831) (lf 141304224751841) (lf 138550679928886))) (node (node (node (lf 92919001325703) (lf 17047576702) (lf 92919001325703) (lf 92919001325703)) (lf 103366241058964) (lf 69825364418639) (lf 3359063)) (node (lf 30238247673875) (lf 69823350956087) (lf 893035) (lf 139647641436176)) (node (lf 35736342749201) (lf 118210990497927) (lf 991285) (lf 15435874339)) (node (lf 3288703013) (lf 62127843385361) (lf 3252619) (lf 13423370312))) (node (node (lf 112710479126669) (lf 66524816023607) (lf 53332690051153) (lf 3539297)) (node (lf 118209782145171) (lf 1144019871287689398) (lf 69826572574823) (lf 136349643374616)) (node (lf 123708011454617) (lf 1044949476249747592) (lf 2072701) (lf 15436415078)) (node (lf 3154436111) (lf 132505178546321) (lf 3375385) (lf 17047249022))))) (node (node (node (node (node (lf 1106053) (lf 13422649416) (lf 1106053) (lf 1106053)) (lf 16040468655) (lf 1794259) (lf 3522841)) (node (lf 96216999387271) (lf 66524816023577) (lf 141302345490593) (lf 3457383)) (node (lf 963870386017198214) (lf 35738356228145) (lf 69826438291535) (lf 98966515908636)) (node (lf 1008911880453062800) (lf 1679555) (lf 1153060609606910140) (lf 16912810108))) (node (node (node (lf 13221798021) (lf 126458870415456) (lf 13221798021) (lf 13221798021)) (lf 106114751783057) (lf 1540282755446259734) (lf 3359031)) (node (lf 10403111059) (lf 68723839311917) (lf 1071984270166999206) (lf 3506553)) (node (lf 32437673631771) (lf 565315) (lf 62129856716849) (lf 1376286)) (node (lf 100616656707719) (lf 15906480269) (lf 1148555359906676926) (lf 105565330604086))) (node (node (node (lf 13355901063) (lf 131956831289446) (lf 13355901063) (lf 13355901063)) (lf 12550856883) (lf 1826911) (lf 3457353)) (node (lf 10537345173) (lf 139100905971885) (lf 132506789404873) (lf 11275468816)) (node (lf 846763051944411276) (lf 56630687899719) (lf 9445818464106941382832) (lf 17046683678)) (node (lf 1044931881915957384) (lf 8781650092566125265038) (lf 141303956250849) (lf 117660629778496))) (node (node (node (lf 92919001325701) (lf 139654620758136) (lf 92919001325701) (lf 92919001325701)) (lf 1396146674501730326) (lf 123710025162959) (lf 3244381)) (node (lf 30238247673863) (lf 69823216705567) (lf 2056427) (lf 100065759117336)) (node (lf 53330676293661) (lf 8486430125394151096454) (lf 206716307046456) (lf 16912449571)) (node (lf 12685025453) (lf 132506252353743) (lf 3375365) (lf 819267)))) (node (node (node (node (lf 1597575) (lf 138551887888456) (lf 1597575) (lf 1597575)) (lf 12819226767) (lf 14698569875) (lf 3522847)) (node (lf 44533509398543) (lf 12685107355) (lf 1153045214564843680) (lf 3285391)) (node (lf 10330428900450345598996) (lf 11806208975238511067168) (lf 132507192058063) (lf 13087506460)) (node (lf 99517145063557) (lf 1925327) (lf 2089087) (lf 12080144436))) (node (node (node (lf 2617368583) (lf 136354475212896) (lf 2617368583) (lf 2617368583)) (lf 132503030833321) (lf 122060220711062) (lf 3522871)) (node (lf 29138736029715) (lf 106115557187741) (lf 1908841) (lf 3391869)) (node (lf 102265051635858) (lf 1728707) (lf 13577312605488510795824) (lf 548894)) (node (lf 127005875298439) (lf 5436465167) (lf 141304359002305) (lf 117659958689846))) (node (node (node (lf 40133852209159) (lf 16107044971) (lf 40133852209159) (lf 40133852209159)) (lf 11363464596172608667668) (lf 53332690001999) (lf 3244363)) (node (lf 99516339626117) (lf 9298023808194401632412) (lf 128108608430249) (lf 117657408552976)) (node (lf 86441664369572614550798358) (lf 56630687883271) (lf 2056371) (lf 12885426211)) (node (lf 483363) (lf 62128917192783) (lf 9482770506746634698944) (lf 12885778496))) (node (node (lf 110511187435657) (lf 104465887019158) (lf 140202699579599) (lf 3293535)) (node (lf 47832447049751) (lf 140200686117051) (lf 62129722662957) (lf 109961363914776)) (node (lf 53330676293649) (lf 44535120453641) (lf 2040040) (lf 12886278208)) (node (lf 15906349229) (lf 132505178579145) (lf 3383707) (lf 16107044931)))) (node (node (node (node (lf 2483101701) (lf 126458199326806) (lf 2483101701) (lf 2483101701)) (lf 62126769446959) (lf 14094467220) (lf 3326247)) (node (lf 7674638256168252850316) (lf 1548349) (lf 13134568226422339960868) (lf 3482023)) (node (lf 88520954929289) (lf 106115557105825) (lf 132507191861423) (lf 10469802012)) (node (lf 1368103) (lf 6241787981) (lf 1720444884026638398) (lf 123157382692916))) (node (node (node (lf 9597689991) (lf 876644) (lf 9597689991) (lf 9597689991)) (lf 106114751733905) (lf 16846119067) (lf 3440961)) (node (lf 10182836931262867980292) (lf 139100906021021) (lf 66528037642343) (lf 3408255)) (node (lf 51131384569883) (lf 55530236715013) (lf 141303419363505) (lf 15033171998)) (node (lf 92919941079177) (lf 100949364644900102929432590) (lf 141304358904033) (lf 12214689846))) (node (node (node (lf 9740205138888510980100) (lf 16912449643) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 103366241173652) (lf 53332689936415) (lf 3490125)) (node (lf 6641530511650192507012) (lf 69823350956091) (lf 136904835670185) (lf 131951059927056)) (node (lf 53328528793629) (lf 127007486189767) (lf 137454121795762) (lf 14362001443)) (node (lf 1532079) (lf 53331750395921) (lf 3187075) (lf 138551351017536))) (node (node (lf 9887797121270329483268) (lf 35737953558581) (lf 1144037465621446862) (lf 3473761)) (node (lf 100615582834823) (lf 140200551866551) (lf 1080994218401956012) (lf 126454038577176)) (node (lf 123705863938193) (lf 12101532530700077023240) (lf 16980598971) (lf 14362673238)) (node (lf 4228259887) (lf 132505178579089) (lf 3211535) (lf 16912449603)))) (node (node (node (node (lf 13221568645) (lf 136353804124246) (lf 13221568645) (lf 13221568645)) (lf 11216124826914795126800) (lf 188022797295686) (lf 3326251)) (node (lf 1812127763) (lf 35738221977645) (lf 1612349146718330918) (lf 3375481)) (node (lf 84122707067016) (lf 1153027620231151776) (lf 8855513644349823500462) (lf 136349911810076)) (node (lf 10847144907794593103878) (lf 14027432133) (lf 1153061709118554334) (lf 131953475846196))) (node (node (node (lf 10134610055) (lf 16912449636) (lf 10134610055) (lf 10134610055)) (lf 8855301943827497320592) (lf 68725987057741) (lf 3293511)) (node (lf 99516339626131) (lf 106115557073053) (lf 62129454227529) (lf 3539327)) (node (lf 85835946946058649289785356) (lf 918844288368394372) (lf 9445818464107210014928) (lf 1925150)) (node (lf 128104447385737) (lf 14966972615) (lf 141304224751809) (lf 139650191573046))) (node (node (node (lf 110511187370119) (lf 136355548954736) (lf 110511187370119) (lf 110511187370119)) (lf 1499191) (lf 69825364418591) (lf 3424599)) (node (lf 47830433718291) (lf 35738356146207) (lf 909419) (lf 85772107743256)) (node (lf 53330676293663) (lf 127007083520135) (lf 1024101) (lf 876579)) (node (lf 4094042157) (lf 62128917192721) (lf 3260675) (lf 14362001475))) (node (node (lf 918828891648401540) (lf 66524279136281) (lf 1585320401457348640) (lf 3375461)) (node (lf 118209782145159) (lf 1144019871287689390) (lf 62129856897103) (lf 138548666662936)) (node (lf 123708011454609) (lf 1044949476249731208) (lf 68726792364093) (lf 1376363)) (node (lf 7449468967) (lf 132506252353681) (lf 3408153) (lf 117661166649416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ae0aa82db0615 0x107a436c347083d 0x162a437c34d089e 0x1a8c33a4871852e) (w 0x90413748738c02 0x33c0c7825c90eb 0x21e6175859490ef 0xbbe17782f503b1)) (q (w 0x17f42f7865d0849 0x114c212487b8226 0x21fe237842890fb 0x190c440c6b50cb9) (w 0x221635a86269107 0x43c443c2650bfa 0x1abe35886ae9113 0x43a445c553094d))) (q (q (w 0x13f42c9488d81d6 0x96c0c684f6911f 0x10462aa84110746 0xe4c04080890129) (w 0x22462a6859e8113 0x104c20a8025067d 0x28c0974893880e 0x22042fe41418282)) (q (w 0x165244bc421112b 0x17a632f85e90d72 0x22662c2854d0829 0x161244dc0ef04c9) (w 0x1ad4359489d8ae6 0x22862f48420913f 0x10ba451c0ef08be 0x105a452c46706aa)))) (q (q (q (w 0x1534453c0d50676 0x21f6072887c9153 0x1f22455c5a91139 0x1f5a456c5bf0b7a) (w 0x22b645688310b96 0x22be2b985af0b11 0x15c2458c0cd0829 0x16a43eb48b389ae)) (q (w 0x16fc3ec48b58b6a 0x193245bc8b510d2 0xe0c2fb88b98d5a 0x22ee0be87368bef) (w 0x22ba45ec5730b11 0x1bfc38088bf857a 0x19ca461c6e91183 0x231e35988c58d6a))) (q (q (w 0xb1c2c448c98902 0x15a2465c5ad0ae6 0x19cc24048cd8b52 0x17ac33c8480919f) (w 0x1a5c33048d18c72 0x231432e48d38d0e 0x23560d484a8918b 0x18e433cc67b0cf1)) (q (w 0x2346468830c91af 0x1af21adc35b0859 0x23242ca45eb8bd6 0x236e19c841291b3) (w 0x165246ec5730b0d 0x9f413148df85ba 0x238e35a863491c3 0x15c2472c5ad1179))))) (q (q (q (q (w 0x33438344d189a2 0x23a611581d891cf 0xc8a475c3390835 0xe9c2c548ed8472) (w 0x23c61fc849291df 0x1daa479c4e90b15 0x3343c948f5819a 0x23e635a869291ef)) (q (w 0x15ba47dc0cd0f15 0x3343d048fd89ae 0x240606687a291ff 0x1e7a481c0cd0f49) (w 0x19c43294905819a 0x241e0e883830c3a 0x95a484c1a704e1 0x107a485c0c3048a))) (q (q (w 0x8e418e490d876a 0x24461ae8012921f 0x1622489c18d04b9 0xa5c2c44915857a) (w 0x7442f2861e922f 0x246620284148c3f 0x9ca48dc0490389 0xbbc18e491d834e)) (q (w 0x162248fc2bd031a 0x15dc0ec49218592 0x239e06388e69247 0xdf2492c24104ad) (w 0x762493c37b073e 0x1ac4311492983ca 0x1ac63fa80128c47 0x106a3fac4f10b19)))) (q (q (q (w 0x1bd2495c3390182 0x95a496c6fb097a 0x9ca497c0d30592 0xbdc0ec49318342) (w 0x238e47186b285ef 0xcb44884933861e 0x24d624385889223 0x1a8631b86a30d41)) (q (w 0x9c2341c6b50d05 0x18740e849378aaa 0x1ace47c86b28c3b 0x23e626781ab038d) (w 0x4b6207812d0871 0x103e279822f0a91 0x108249cc8e3111d 0x19cc32ec5ef0cba))) (q (q (w 0x4a49ec4811277 0x3cc00947318e62 0x114449e493f81ee 0x135411c81c69283) (w 0x1ff449f87be9287 0x25162af8802927f 0x98a4a3c5631005 0x57c370494985ba)) (q (w 0x197e351865e9297 0x253e20f894d8d72 0x25460af82e3061d 0xddc33a86a30c89) (w 0x15cc2cf46458902 0x1ae435186288ceb 0x254e2ca82630c53 0x7624aac0ef0dc1)))))) (q (q (q (q (q (w 0x95c4abc2b5058e 0x256e120825892b3 0x107a4aec55f0de9 0x15dc2ab495f88a2) (w 0xb2c0ec424b8496 0x231c2ca42b7856e 0xb8c22c88d88597 0x178e2f285e291b3)) (q (w 0x16522f2c67b0cc5 0x91c0ec496185a2 0x11fc46b830a92c7 0x25961ec848291af) (w 0x13e42a381e90a7d 0x15ec0ec44f98a7e 0x192633d86488a7f 0x44a303c5ed0c0d))) (q (q (w 0xf7c240496781b2 0x17742ed800492d3 0x824101831c8bb7 0x25ae06c810e8bbb) (w 0x18ba4b6c24104a9 0x6940ec462f8bda 0x17b62f6862492df 0x742312c3d90f05)) (q (w 0x193c1c146198c32 0xab615681d88c9f 0xace16282b303b1 0x19dc34ac6970d29) (w 0x16a42d8886092e3 0x21a42dd886292e7 0x8c12b497592e6 0x25e60f5825692ef)))) (q (q (q (w 0x191a4bdc5bb0ad5 0x180e30186478d2e 0x25f61ec83df0d99 0x1c2a4bfc0550d8d) (w 0x124c0c16d02c6 0x16422eac5d70baa 0x11fa2ebc6630bd6 0x139c29f45eb82c6)) (q (w 0x1db413d876e8a7f 0x180635186008cc7 0x261608789838c6e 0x1682134c2db04d1) (w 0x39439549878ae6 0x262e02981149313 0x25624c6c5270901 0x1dea0d8c1b10482))) (q (q (w 0x189c13349598abe 0x231424045ef8bde 0x180c0894627884a 0x1ddc2288788918b) (w 0x10241248556931f 0x264e1ec86269323 0x228a4cac06d0131 0x101421548a385d6)) (q (w 0xe0c45c866a932f 0xae4156466b88c2 0xae611d8994855b 0x106a45cc56110d1) (w 0x261418849958666 0x26662028416930b 0x16524cdc1530615 0x2324cec45f05c6))))) (q (q (q (q (w 0x117c212408d8416 0x79412a499f868e 0x26860f485870a9e 0x241a4d1c4fd0b21) (w 0x14c2093c1270252 0x1a8c35c49a58d66 0xbfc0ea823c934f 0x75417f423d840a)) (q (w 0x1c08149a983a6 0x90408249ab8012 0x6440f58257048a 0x5220c9c9ab0326) (w 0x172c2b641eb80f6 0x9044bb896c935b 0x3f4206842c92ef 0x26c607e86b0935f))) (q (q (w 0xabe15782bf03b1 0x754121819104a9 0xddc301810c857f 0x11c02482708c07) (w 0x26d601381909367 0x9624dbc4cb0add 0x26e60648123003a 0xc8419182f1055d)) (q (w 0x26f61f684929377 0x1a1a4d3c9a70d09 0x119c24846878d2e 0x3dc0d9449187ce) (w 0x1a5e136826f0406 0x26fe27d83410959 0x2084434845f0e89 0x270e2a782569383)))) (q (q (q (w 0xbb4178823303b1 0x9b24e2c31f0646 0x220434f49c7835a 0xbb40ec49c98842) (w 0x27364a684209397 0x202a4e7c2f304d9 0x24a24e8c81d068e 0x9741218929840a)) (q (w 0x105a4e9c32304ae 0xe842494417819a 0x275e1d3808093ab 0x10ba2f1c5e30009) (w 0x6bc13849d988c6 0x277614582fe93b7 0x9b217bc2f905ed 0xbe42d089df841a))) (q (q (w 0x82413849e18ae6 0x165a4f1c24110ea 0x13f418689e591c6 0x15dc4f181d893cf) (w 0x21d44f189dc93d3 0x25e64bc825893bb 0x27ae00480070211 0x4824f6c2d104e5)) (q (w 0x18f431d49ef890e 0x27c635f830d0c77 0x9ca4f9c2e30619 0xbdc43a49f58406) (w 0x27e61a384a093ef 0x27ee22f89cd1339 0x27f612089dd04ad 0x21d24ffc1ed0b19))))))) (q (q (q (q (q (q (w 0x27844ab4a0185e6 0x14fc2d049e18482 0xfe4263837c9407 0x2960528556940b) (w 0x416083800d0209 0x1a12083c04504d9 0xac40ec46858d46 0x81c4c346a38582)) (q (w 0x27d41904a078d46 0x27c44ce49f585e2 0x18f43074a0985c6 0x28161af8a048c1f) (w 0x13cc505c9b504b1 0x283620d88990aaa 0x24ce4ce82e31265 0x274c2a784e10b0d))) (q (q (w 0x274e15e831f04ae 0x1472020c0410119 0xcb41b5408d89c6 0x1476271851e86d7) (w 0x12521b3c32d06cd 0xcb41b244958662 0xcfe195833e86cb 0x14821b4c32d06d1)) (q (w 0x138427b451f89c6 0x6760c4819c89ef 0xd420cfc189033d 0xca41a943518652) (w 0x142e26f850a86a7 0x23e2284c4df0a11 0x12d44fc452180c2 0x267e072899e91f3)))) (q (q (q (w 0x26824fcc0ef04d1 0xe4444949a1858e 0x104627084109127 0x281a486c45d1219) (w 0x3c04443198632 0x17862f080048113 0x122ecc5d90009 0x179c00c40058bbe)) (q (w 0x74630d81d08033 0xe0a2efc64b0705 0x19441c145e78c9a 0x192e32983828c37) (w 0xe721c1c6550705 0x19641db439d8cae 0x19ec30243b78d6a 0x183633d860c8c0b))) (q (q (w 0x182a1cec67b0739 0x1aac2ef460b8c7a 0x176635685d88bbf 0x184a2f3c6ad0bcd) (w 0x1a3c00246138d3a 0x74634781d0800b 0x17d230dc68f0c35 0x19c431f45f58ce2)) (q (w 0x18fe338866e8c7b 0x192a2f0c6710bc1 0x18cc2fc464b8ce2 0x185e31986168bf3) (w 0x4a310c6330c41 0xcbc009438b8716 0xcae1958012865f 0x4a319c7530025))))) (q (q (q (q (w 0xcb40094325864a 0xcc61988012865b 0x4a1c3c3870025 0x1dcc00943918722) (w 0x19463f480128c9b 0x4a329c7dd0025 0x1fe400946558f86 0x19663fe80128caf)) (q (w 0x4a337c7f10025 0x1eac00946718fc2 0x1a3e3f680128cf7 0x4a34ec6ed0025) (w 0x1e4400946ab8fca 0x1ad636580128d5b 0xe4a009c70f0025 0x2c1c940118022))) (q (q (w 0x3e00783928017 0x23621c9c3891125 0xc4c18c46cb82be 0x22600380888627) (w 0xc66007800b065d 0x1bb620488910a26 0x13c4376846b0631 0x2264204840709c2)) (q (w 0xcec1974319882a 0x1bb620a841b0812 0x9644bc801d0321 0x3c00886b08e1f) (w 0xcaa3a9c8550016 0x226a3b9c0f701e6 0x18bc132479185b6 0x11ac00747ab8d7e)))) (q (q (q (w 0x7bc2c447c388ca 0x15343f0c4f70fbb 0x226420a841b0746 0x8fe102823e8fcb) (w 0x14840e281e50329 0x95a0f2c1ab099e 0x153c2bd8979059e 0x15ee1228258859f)) (q (w 0xc2a3f4c2f704dd 0x32c32647ed8d42 0x13541be47f1817a 0x84417d47f987f2) (w 0x1ff62b986750b46 0x22463cf84fd0f35 0x904449c18f04b1 0x1e7c25e879891b3))) (q (q (w 0x210425e8862940f 0x1ecc25e87b8941f 0x204426088409423 0x1ce426087329427) (w 0x12f42618802942b 0x1ecc26087ac942f 0x12cc25e88469433 0x24dc0d3832e9437)) (q (w 0x1f863f08584943b 0x156450fc55b107d 0x288e1f384889443 0x22c4512c4090655) (w 0x15743cc4a278836 0xe8c3f04a298ab6 0x22742b98a2b8826 0xc4c17a8320945b)))))) (q (q (q (q (q (w 0x13a443843138d46 0x89c11889ca945f 0xc824e5c323063e 0x1a8c1138a3185e2) (w 0xc4c18f49cb9396 0x28ce0b689648627 0x90c51ac02304a9 0x7a449142bf857e)) (q (w 0x168a0f4c58d0b12 0x7b40c849238ae6 0x153c12a82570046 0x95a51bc58d0b12) (w 0x76215fc243057e 0x176a113c231044e 0x112c2ca423181ba 0xf3c1ea83829473))) (q (q (w 0x28f6276852a9477 0x14ca51fc0b10229 0x113423f48f391e6 0x2906463847e889b) (w 0x11fa521c0dd04c9 0x11b43a94a458896 0x29262bb8588948f 0x74615581d10c61)) (q (w 0x2912002c0050bf5 0xe9404042ab887a 0x18c606984148bf7 0xd5443f4a45880a) (w 0x28c06a891090ff 0x11b421c84150852 0x101443f88db0ea6 0x35420a4a4b8ae6)))) (q (q (q (w 0x293e05685e0949b 0x1952528c4fd0939 0x294e005800f0022 0x120a52ac5af1245) (w 0xb9c2ca4a5787aa 0x137426f852a85cf 0x8c6073823094b3 0x17f252dc0ab0831)) (q (w 0x53a52ec595113e 0x227c2ca4a5f8c1e 0x26c607f89b094c3 0x298e0fb81f90b25) (w 0x29960fb81f90b2d 0xf861f085df0cb5 0x255a2efc5ab0ce9 0x195a271c4e3041a))) (q (q (w 0xe0a32dc0ff01fa 0x1405b46218c42 0xce01984a0800b 0x2de0fc81f5093d) (w 0xca533c2bd1249 0x181c35440338062 0x29ae286854694d3 0x25b2536c3cb0c9d)) (q (w 0x170c3dc4a6f857a 0x1112538c7bd0f4e 0x186c2ed8669015a 0x153c2c44a738c9e) (w 0x164212dc2bd04b6 0xb5c2ca4a7589be 0x16ac2d787d294ef 0x1f642e1886294f3))))) (q (q (q (q (w 0x16e44344a7994f2 0x29e653c88610fae 0x115424083ad0b21 0xa7416a830a94f7) (w 0x44007865094fb 0x10141ad4a7f8016 0x2a0606a865686b7 0x2a0e20280d30831)) (q (w 0x1a8618886a10acd 0x19d2529c7d114a5 0x13cc46e4a858a26 0xafc0ec48dd858e) (w 0x2a262d588bc950f 0x1422545c0110659 0xf241be45098d22 0x14440d684a68d23))) (q (q (w 0x23762d588dc951b 0x44005800f0ce1 0xbc418e4a8f9036 0xd7407f842c9523) (w 0x2a1e4ab8a869527 0x2a5630086370615 0xc3a54bc9830229 0x221413249e593ca)) (q (w 0x8a41778a029533 0xdd2501c5b90466 0x17e40424337866e 0xd04217437582a2) (w 0x14d629a85869537 0x165254ec0c30829 0x25dc0c84a419482 0x11c080419192da)))) (q (q (q (w 0x15b254fc42b0852 0x26a40c84aa18b62 0xcfa4eec87513ba 0x152c2524aa38016) (w 0x112c3254aa58b3e 0x112c3274aa788aa 0x10cc2304aa988aa 0x2aae0f6896c88c3)) (q (w 0x14ca556c5a91245 0xee42004aaf89d6 0x8cc11481d88803 0x3641a084308453) (w 0x45443984808467 0x2ace15d825c9563 0x2a2e1aa835d1515 0xcb255aca990c69))) (q (q (w 0x10144534ab78186 0x2a6616e8a98914f 0x125255cc3bb06f9 0x18d4187449589ca) (w 0x95a272c2dd1532 0x84428e4a35946a 0x2af601c83789577 0x2afe23f88c70b21)) (q (w 0x227227cc51309f1 0x27840c84ac189e2 0x34c15982569587 0x2b0c5558586958b) (w 0x161e2d4857313c2 0x147a555c0e30e69 0xec42404ac3877a 0xc3a563c3cb06e6)))))))) (q (q (q (q (q (q (q (w 0xb6c1324ac9816e 0xe8c19f4acb81c6 0xd4601a8350959b 0x2b3e07182db02a1) (w 0x2b4616c819904c5 0x1f6a569c68d0a15 0xc9e194832706e6 0x120256ac2190621)) (q (w 0x6841364ad788ae 0x2b6e236842895b3 0x1a9a134c0e304d1 0xf6c2404add8cf2) (w 0x158c3bd4adf82d6 0x2b8e2de856c95c3 0x2b8c572c9590f0d 0xf0e1e1836a95cf))) (q (q (w 0xbf617e81d70601 0x1daa180c5b30ad9 0x1e1a574c77b0ac6 0xefc1b54aeb8abe) (w 0x2bb62ad877a86d7 0x15643c34aef8f0a 0x274e2e289d295e3 0x223a579c5590f09)) (q (w 0x2b8c3c34af5913e 0x2be62e0848895ef 0x108257dc5c10b09 0x9041384afd88be) (w 0xc4e179831295ff 0xac435182291461 0x1a1c24e49c5938a 0x2b8c3c24b018cc2)))) (q (q (q (w 0x2c162b687849607 0x26e400f8555082d 0xee61dc83649373 0x23d2501c50d1405) (w 0x16d42b64b078ac2 0x2c262df856c8b6b 0x106a585c4c10ef5 0x12bc2b74b0d803e)) (q (w 0x9c401d811e961f 0x24f61ec893c9623 0x1002589c93b08fd 0x20410280950a7a) (w 0x26a40c382ff0712 0x91c139859d08ea 0x26cc1b080490086 0x1006216842b1526))) (q (q (w 0x1ae429ec685093d 0x100258ac5971367 0x2c243b74401880a 0x2c6656e8480962f) (w 0x2c6e3bd84bd0f05 0x2712189c5af0625 0x18c09149c58b86 0x2c7e440886c963b)) (q (w 0x10b2590c5bb0ad9 0xcba591c0fb126e 0xd1c3134b2580be 0x2ca61ec8453164f) (w 0x10ac595c3bf06cd 0x1272596c40d085a 0x165a1a2c4ff068a 0xb8c22c8b2f89fa))))) (q (q (q (q (w 0x95c2aa88b09663 0x2b843b58b33819a 0x106c2aa8a0a966b 0x33459a82c71162) (w 0x2cd6570876b1417 0x9644bc89b50835 0x1dac0668555136b 0x2b84458876a966f)) (q (w 0x2b865708b37966e 0x2ce608e80390245 0x2bc259dc55d0ed5 0x13142b54b3d857a) (w 0x57c2298480898b 0x2d0606c8420967f 0x10b24efc21113bd 0xa1c5824b43880a))) (q (q (w 0x278c48c8192968b 0x1e044ad825712ae 0x1dac18286630482 0x1e1c57086e30502) (w 0x30c326419392b2 0x1dac0c98b4781aa 0x64e57086e30502 0x41e120810710e9)) (q (w 0x1e040c885871351 0x1b1a0c8c107060a 0x2d2e1ed8b498132 0x2d261e483df1691) (w 0x15cc2d489e10b11 0x148c11e8b48969b 0x1dd41028b4a847b 0x1e0c2dd84d1150e)))) (q (q (q (w 0x26a436583c9047a 0xfc01c8727030a 0x64c083847b0f02 0x1e1c49782870f0a) (w 0xc14331824112b2 0x2b8437182810ed6 0x255c0c8423d8f12 0x1e045a6823d13c6)) (q (w 0x1e140c989590f0e 0x198c140876b050e 0x64657086e3060a 0x22ba0c9c3470849) (w 0x114326423d8586 0x198e137826d0142 0x2baa457c5c90ad9 0x6443b7856d0b7e))) (q (q (w 0x15b4577419195de 0x37c07485e2925f 0xeda543c3830842 0x22042818343121a) (w 0x140e5808424876f 0xc8a0c8c1910ef5 0x2b92113c175044e 0x1282486c92f0b7e)) (q (w 0x1acc295492f91a6 0x2d2620284129603 0x14fa5a2cb450edd 0xbdc2d285a313be) (w 0x28d433189248a7f 0x220421146638482 0x2d3e1a384229697 0x2cf45a8c9ad0f09)))))) (q (q (q (q (q (w 0x197259ec1910ef2 0x80c0d94b5388be 0x2d5e35e859496ab 0x1b8c3b6827f1609) (w 0x16345784b5995c2 0x7640f689ad0f0a 0x2d644b682f105da 0x6443bc8b3d0f02)) (q (w 0x9fc331876c96b3 0x1b8c5ac856d0f0a 0x2bc2331cb3d15c2 0x198c2e587850b8a) (w 0x268a331c1910ef2 0x269c2c9494d929a 0x272e0bf89ca967b 0x198c3b5828516a1))) (q (q (w 0x6443bc8ae10dc6 0x2b843718b45050b 0x2d1607f8b428cc7 0x1e1433185bd15c9) (w 0x1de4142876f050e 0x64657086e30322 0x108a142c18904c5 0x9420a466381d6)) (q (w 0x2cc0874ae18826 0x9ec0b6810e96a3 0x2d6e2af87e696b3 0xb6c5aec27b061d) (w 0x114416e85e896bf 0x1fbc269877096c3 0x34419d841a96c7 0x2d9e2ad87e696cb)))) (q (q (q (w 0x167a5b4c3570949 0xb0c2c64b6b8a1a 0x2dbe039811e96db 0x12725b8c2c30b11) (w 0x2b825b9c4fd167a 0x23f43b84b75880a 0x149e293859696ef 0x10b244ac895021d)) (q (w 0x29025bcc42b077e 0x109a5bdc16d05b6 0x9e41324895912a 0x2d6c3fb4b7d81c6) (w 0x2ad655a830a96ff 0x2dca5c0c63510d5 0x13343b84b738652 0x109e07584269707))) (q (q (w 0x223a5bec2eb16f9 0x157c3fb4b8585ba 0x2e262d9856a970f 0x2e2e21480470855) (w 0x10ba5c6c3a309ed 0x10145c5436186c2 0x2e3e306862c885f 0x38c56582db029e)) (q (w 0x1142164b9184f6 0x2e0e5c1856e9727 0x168a5cac4f1067d 0x2dca55dc59f1576) (w 0x1740e34b73961e 0x2e665b387f2972f 0x25a25cdc40511b5 0x18345ab4b9d82d6))))) (q (q (q (q (w 0x31c20a460d829e 0x2e7e20288b096af 0x1f7a5d0c69f0acd 0x15345c54ba39692) (w 0x2e460ac8b90974b 0xc2a4eac9d50b19 0x5641854ba782c2 0x10525d5c2db1753)) (q (w 0x3e41b04bad8812 0x171448a436188ce 0x11942bc8438975f 0x104c2a685849763) (w 0x1fca5d9c39f0742 0x9925dacb670ada 0x2dcc3f74bb785ba 0x2dcc5c187ea96e7))) (q (q (w 0x172c3fd87c105ba 0x1ea45da85b30b8e 0xc923d4cb670fe6 0x134c2b44b73817a) (w 0x15ba5c1c5c70ad3 0x19241934bb5899a 0x2ee625c849d0d12 0x12e4193c883064d)) (q (w 0x220e3ed83d910da 0x1f6c19484fd1771 0x2eee16e85929773 0xf645dc8bb50fd5) (w 0x16a43fd8b770fb6 0x1f8c2b68b5b0fee 0x165a3d4c7710f52 0x32c5b94bb99192)))) (q (q (q (w 0x2ef6039870e96e7 0x1ea62b787a916c5 0x12025b1c4d30add 0x1ea45cc4bbf888e) (w 0x2e662ad87f28f53 0xc2a5e0c35706f9 0x114c23f4bc382ce 0xd9e1b38428978b)) (q (w 0x10aa5e3c1ab0389 0xfe41bf4bc98816 0x3dc02f81209797 0x1fec2288882979b) (w 0x2f3e57185a90fc6 0x15b2588c0f71621 0x2f4e5bf8bd18b52 0x1fec2288b771105))) (q (q (w 0xc9c20f488397a6 0x1fac26587db07b2 0x2f4c3fd84511106 0x2e64194856f095e) (w 0x16ec5c343278fce 0x1fbc2ad87f30ada 0xc9e5d187e7064e 0xc9c3f18ae316fd)) (q (w 0x132e0248b72864f 0x9c2441c5ad1139 0xc9c5cc4b778352 0x33412c43278fce) (w 0x7c012811e970f 0xec01e8b229733 0x2e8e1c484749647 0x6bc1928b731759))))))) (q (q (q (q (q (q (w 0xca40cb84a10fd6 0x198434384af0f52 0x6be2b7832912be 0x101421684cb1231) (w 0xc9c5cc81af0fbe 0x2f443fd8ae30fc6 0x2d9c3f98b5b0fee 0x2c8c2008120835f)) (q (w 0xc342938b3e8803 0x179431d86730d7a 0x1f7c4af86651102 0x59c39784590802) (w 0x1c343c783250542 0x2d5c16882410492 0x6bc49b827304e2 0x1f8c3fd87c10fde))) (q (q (w 0x2c242b68b211732 0x1fcc2b78ae317a2 0xc9c3d4832916ce 0x2dfa0d7cb5b0fee) (w 0x13343f787eb179e 0xcec07d87df16c6 0x15b419381af0ee6 0x2d9c3f987a90ade)) (q (w 0x2ef408f41af8ee2 0xc9e2358a84864b 0x16dc1c283e709f1 0x132e103851e8803) (w 0x71a27cc22111d1 0xe0a28fc1a5044a 0x12aa293c39b0866 0x7fc0ce470d8a1a)))) (q (q (q (w 0xd12250c49d0942 0x5b44a543458972 0xf8c1f6800e8e5f 0x12ec26188468f1f) (w 0x1f8e17b89868f83 0x2214474c0eb04c9 0x7bc14581d89297 0x702542c5890b0a)) (q (w 0x2b6a5abc0230036 0x1cc0914adb8816 0x2dce228842096b7 0x1d9e3b3855f0eb5) (w 0x2dfe2f286bd1339 0xd1c47c88d30849 0x7b454881d891a7 0x163451b81bd0aee))) (q (q (w 0xaf42b58a6f0b12 0x18ca548c7610b7e 0x255c4bb82570142 0x21d4083826d0342) (w 0xc325ccc2410ec2 0x2140958137011e 0x11444b08b98811f 0x18242fc808e8257)) (q (w 0xebc21a861b0706 0x4240847f072e 0x1d440e781cd0006 0x19e40a8814f0ebe) (w 0x1afc35e863b0c1e 0x2362000c45902be 0x234c3ae400396ae 0x117c3ad808f8eaa))))) (q (q (q (q (w 0x71c3ab84d7099a 0x3640c4803901fe 0x135c266808e839b 0x4095408f8312) (w 0x23c2b585bd0eb2 0x1d5c3ad800188be 0xc0e6863301fa 0x1c943b4874901b2)) (q (w 0x82410282f90e9e 0xe16882f113c6 0xc1417f8001057d 0x1c9406c875b05a2) (w 0x28431980ff0eae 0x255c4bb824104ae 0x62c787610006 0x60008a910e9d))) (q (q (w 0x95417b818d0b0d 0x9043b0800312ae 0x125414880a4811f 0x69c0d481d90c66) (w 0x1d241208761031a 0x23c3b4800104e2 0x255c12a825712ee 0x612087610006)) (q (w 0x60008b990e91 0x1d9a001ca95021d 0xbc456c40018002 0x29606a8892811f) (w 0x1d6a095c0ff1211 0x73e3b281cd8ab6 0x32446c40018002 0xbfe07289fa8523)))) (q (q (q (w 0x2621d7c1550615 0x9622c3c3ff02f6 0x18ce20a86098aaa 0x1d464a488851741) (w 0x7360e6856d0ec9 0x1c923aac50d130d 0x1aa4317828505b6 0x14cc51786a0850b)) (q (w 0x1c9610e83df02de 0x13f43b285bb0ec5 0x1a1c34f849f0ace 0x6244a4862b110a) (w 0x7342df81ce8eaf 0x1d3414285668eb3 0xa163ac874f0002 0x1d5c3ae8bb50e91))) (q (q (w 0xa143b285a90ed2 0x1d3c0e680010e9a 0x13f44d942858eb2 0x1d7e0c48757911e) (w 0xb743af8bb50eb9 0x1d943a485a90ed2 0x43a6828504fa 0xa163ac874f039a)) (q (w 0x1d3c3b4827d0ea1 0x16ec2e185ab0eca 0x1d340c482850ec6 0x73c58781cd0002) (w 0x62631485928003 0x1642000c0010ecd 0x56c5e241cd88a2 0x6ac1af84a8839f)))))) (q (q (q (q (q (w 0xe9c0f884f6850b 0x1d362de85708e93 0x3ac3a7cb6116e5 0x1d2c2b1875a8ea3) (w 0xeec24940018002 0x1d66171830a8e97 0x1d6e27883f30a91 0x1baa3aec9a71345)) (q (w 0x16ac3aa41af835e 0x9a613d82688dd7 0x149a28fc4c90a3d 0x12c4528452789ba) (w 0xb3e2b982ce8eab 0x2b3a3afc27b1595 0x34596476182b2 0x1d9613d8baa8ec7))) (q (q (w 0x247a200c38f0801 0x16dc18c47678b5e 0x79600381e48633 0x289a3b4c5ad1459) (w 0x17144e54893819a 0xede22e83b6923f 0x11ce239838d08ed 0x22f223bc4091539)) (q (w 0x1840f249778b52 0xede1e683b683cb 0x26ce3c280710db1 0x272e36984b30da9) (w 0x289e3c280610d61 0x28764d78a1d0859 0x293a516c18d14dd 0x2482517c0010162)))) (q (q (q (w 0x293e06982c91386 0x8d627982350a91 0x1dba4bdc4d312f5 0x12542ab4a5189a6) (w 0x2a461d1858c94df 0x29442b54a95867e 0x37c2114a518b76 0x225c0874a9d868e)) (q (w 0x98e1448262912f 0x74387805d065d 0xd1c24e470f8aaa 0x2b3e22f87389597) (w 0x29fa561c2071585 0x15cc2ab4a7f9072 0x13cc163858c961f 0x2d5e1fc8488965b))) (q (q (w 0x21025ccc0df0841 0x35455b4bab8ab6 0x2c725dec415156f 0x3644694b1d8192) (w 0x2942aa8ae0978b 0x2f4e2af8834979f 0x10625eac32b0831 0x157c42c4bd7867e)) (q (w 0x208a5ecc83910b3 0x1d1a5edc45908a6 0x2f6e5ed873508a2 0x21945eec55f1079) (w 0x20ec260880a97bf 0xaf45104be1942e 0x3343878bd497c7 0x21562ad88548e1f))))) (q (q (q (q (w 0x2bf25eac55b1049 0x2f544174afd81de 0x2f9e2ac883097cb 0x21925f4c31b0ad9) (w 0x2fa45ef4beb8abe 0xaf406681bf0246 0x2e5c3874be99666 0x48a387cbcf038e)) (q (w 0x1c3a5cbc3170376 0x1c3e0668b9708ee 0x1142b884770d61 0x6dc091811f0636) (w 0x2ccc0668be90e1e 0x155420a431b979e 0x33418d86328e1f 0x18ce27d82128637))) (q (q (w 0xc6e5998be30635 0x2e5e1ef83db1015 0x14c23a5c74b0919 0x268a5e7c1f503fe) (w 0x5a456a48c99192 0x26964d2859695ab 0x159a1a9c64106a5 0x56408946418986)) (q (w 0x11fa5f4c0e517c7 0x49a5f6c481072e 0x42ea41278002 0x176600085d88bab) (w 0x176a2f1c0010bc5 0x42f045db8002 0x1876000861c8bc3 0x186230fc0010c3d)))) (q (q (q (w 0x448346198002 0x74600081d0920f 0x12539c00114e5 0x411840058002) (w 0x60008a868463 0x1932543c2e31751 0x11642ca4ba98182 0x18540cf4bef85c6)) (q (w 0x12cc3da4bf18bc2 0x186c3344bf38f66 0x178430a819c8c37 0x8644834669805e) (w 0x158c41d4bf587c2 0x19e422c848107b2 0xc2c0c884d30d7a 0xb8c5f786bf0c76))) (q (q (w 0x64426b894702be 0x2fbc35f863b0616 0x2fde2b7815f05c6 0x1b6e40783db0db5) (w 0x2fdc5fcc5631079 0x1afc31d830b0506 0x2fbe0af82e317de 0x2fde27e84b11629)) (q (w 0x175602b85d50be1 0x1aaa2f8c3d90a61 0x20ac008800b001e 0x2ff62ad86f497f7) (w 0x1b825ffc55b0df9 0x3f42154c0182ae 0x740e1442b881a 0x153c2c24c03838e))))))))) (q (q (q (q (q (q (q (q (w 0x7c40f78148980b 0x30264b784aa980f 0x225a605c0fb132d 0x75c1664c0d81ca) (w 0x11243274c0f83a6 0x6844b14c11889e 0x304e139826f12c7 0x258e13989630fd1)) (q (w 0x106a60ac2f70b4d 0xd9260bc33b0196 0x2840914c19807a 0x10141b34c1b8242) (w 0x13842c24367885e 0x139e2df84e189ce 0xdca60ec55f14fd 0x178c1a94c1f868e))) (q (q (w 0x29fe2ad8a7e86a7 0xcb2076c0ed0841 0x28c1964c21817a 0x3ac27240a3804a) (w 0x2d8421244e582da 0x298431a4b6188a2 0x1682611c30f14c3 0x9041364c2585a2)) (q (w 0x30a61538906984f 0x3c61a780f10845 0x1cfa615c16d061d 0x16a45ec4c2d82be) (w 0x30be1208b8697b3 0x2e4a39fc2e30e7d 0x140448340498092 0x3ac4e681cc9727)))) (q (q (q (w 0x95a4e6c4fd08a2 0xf644644c31819a 0x1eac2cb4c3388a2 0x30d622880eb05ba) (w 0x18525a7c881169d 0x254a61bc4a10bc2 0x30d42288b610936 0x2d8607582dd04f6)) (q (w 0x216261cc3d9119d 0x21b2273c83909ce 0x11440e686b90cbe 0x11640ad88c8839b) (w 0x20e427088589877 0x165a5eccbd909c3 0x1204339889f0e7e 0x1cfc22383668e7f))) (q (q (w 0x206c1ec84fd071e 0x139c3e88c2d1866 0x2f6442e85bd1056 0x2024269885109c2) (w 0x1e04266884509ae 0xd9e41c88590ade 0xe3e27784ed120d 0x1386187898317d1)) (q (w 0x268a273ca970621 0x109a277c347129e 0xd9c42a442788a2 0xfec24543679072) (w 0x37c07485e28e7f 0x14c40f0852a8f03 0x20264e485668fa3 0x17aa40dc89f1345))))) (q (q (q (q (w 0xe6c29545eb8886 0x3ac01682669057 0x2116168830a9073 0x214617082d70c39) (w 0x8060fd8201093d 0x14ca3f6c7ed0acd 0xa9442841e383c6 0x178c1a7842290ab)) (q (w 0xecc2c848598f02 0x171451b43b3883e 0x14ac4274591857a 0x253e0bc873690bb) (w 0x1b7c37f82c911c9 0x260e37286f30e02 0x272615e85c50645 0x27a2460c8c10dc9))) (q (q (w 0x258413749e986ce 0xbb417881d892c3 0x12b251bc36704de 0xd9c3f14a978a22) (w 0xbde1b382f68fc7 0x20cc3cb88bf1061 0x17042e187c897b3 0x29561798a5497d3)) (q (w 0x4fa616c2f30b45 0x4e4185407780ee 0xd9c1774139827a 0x7661b381d8827f) (w 0x1d9a044c3670111 0xd9c15b42ef86ce 0xace1b382b2856f 0xaba156c3670559)))) (q (q (q (w 0xd9c0d842af86ce 0x1d9e1b389ba8363 0x1a8a494c3671251 0xd9c4ab46a386ce) (w 0x26ee1b389e092af 0x1fa24f0c36713ed 0xd9c00547e986ce 0x7a61b381e88017)) (q (w 0x42007c367001d 0xd9c3e1401186ce 0x27de1b38aa28f87 0x8a2551c3671589) (w 0xd9c5a6422986ce 0x280e1b38a02958b 0xc4a4e2c3671389 0xd9c545431386ce))) (q (q (w 0x14fe1b3853e9517 0x89a48fc367123d 0xd9c542422786ce 0x13e61b384f8950b) (w 0x304a3c7c3670f1d 0xd9c60a4b4d86ce 0x30261b38c089827 0x258a4b7c36712dd)) (q (w 0x22ec370436786ce 0x258e16c861c9177 0x1f22609c9df1825 0x301c27b4bd997b2) (w 0x524544858b074e 0x2c008867a874f 0x30560088656980f 0xe9e1648573074d)))))) (q (q (q (q (q (w 0xc7c191822b027d 0xbbc12184f8987b 0xbbe15e825d04ae 0x30fe00580110c99) (w 0xac409f84f90641 0x4fe2d78c3d0582 0x2724190c22103d1 0xbb427c49c9857a)) (q (w 0x28c261ec323063e 0x30f415886a309f2 0x28c64dd89248563 0x3052019c0330941) (w 0x187260ac00b001e 0x1c1214cc299053e 0x1cc3fc4c418552 0xc2618485328ff3))) (q (q (w 0x13da299c5731825 0x5242c5807b00fa 0x1c0c0b886c480f7 0x1b4091407d87be) (w 0xa1c13e86e69827 0x8ec26a81c69887 0x311e17b8ad8988b 0xbe417b82b31225)) (q (w 0x312617c8a849227 0x76248ec0f71239 0x1dd2625c225045e 0x1ea626c6c70e7e) (w 0x1ee16482570a9e 0x11c2460c8c10dd1 0x313e4918987078a 0x25b21b3c2f706cd)))) (q (q (q (w 0x5bc4b44c51831a 0x314e28d898692d3 0x1a7262ac9570b11 0x315e36f80bf019e) (w 0x1b4a62cc2411211 0x13542a34c5b80da 0x1a8c18e4c5d87f2 0x31861248b7698bf)) (q (w 0x1324286822f0a81 0x30fe0078c3e8a83 0x762603c00f180d 0x9045bb42ed85da) (w 0x2ddc2a988d498c7 0x67e0fd819e98cb 0x63403f854f11dd 0x9740a4825700f6))) (q (q (w 0x17144e4407b90ee 0xaf44e1891480ff 0xbb617882ec8293 0x702178c1950381) (w 0x255a477c957040a 0xf9c24749c39262 0x1324632448f8b82 0x300c0ca81c29393)) (q (w 0xe5e1cb837298cb 0x65c0d4849f1085 0x8841574c6789be 0x14c2157cc3d0ece) (w 0x28dc4fe476792e2 0xab24b8c24112f2 0x94c477408f811e 0x23e120808e855b))))) (q (q (q (q (w 0x13ba477cc19038d 0x13f458a4acf959e 0x30f60388c44962b 0x71a497c92f0cc5) (w 0x151a622c2250346 0x135448d43b98772 0x2f1a48dc0730ff2 0x3bc4fd4bc7899e)) (q (w 0x19c02e865693f7 0x1a6e31d869a98d3 0x732635c2dd0595 0x9ec5db41cd89fa) (w 0x1aec4474c6d81d6 0x2f1e0308bc698df 0x974121818d03b1 0x157c3e54c7184ae))) (q (q (w 0x14040cc849e98e7 0x31d634d830e8a03 0x13da63bc217061d 0x5e41574c79870e) (w 0x2d3e5a785fc855f 0x14540e382090b49 0x22f415a89571896 0xf0462588ee917b)) (q (w 0x2ddc4e482471116 0x13c08843c18352 0x222e27d84aa8223 0x1d4a477c3470ea9) (w 0x6d24e4c3e307da 0x85429841b58406 0x8742734b778792 0x3062273c16900aa)))) (q (q (q (w 0xfcc2494c7b87ce 0x31fe0ac810e98fb 0x14c2445c3411115 0x9dc5db453187be) (w 0x258e1698962976f 0x279a640c2e3165d 0x295443349e7843a 0x25a2641c44708be)) (q (w 0x1d9e1ef821d0ece 0x16224b4c0e518fd 0x8140f44c7f856e 0x16841e28922990b) (w 0x135c3bf49238ae6 0x20f425f885e990f 0x322e27c81c69913 0x12aa253c51b094d))) (q (q (w 0xbb41364c8d86ae 0x9040d48a2d191f 0x324e51682ec9923 0x194a64ac03900e9) (w 0x194e008800b001e 0x31924c4c0eb1311 0x12dc41a4c658342 0x13cc2a04c979076)) (q (w 0x7644b784a68a83 0x13ce27981d8894f 0x1c52287c50f16d1 0x2a340ec471582c2) (w 0x261a546c54b0aee 0xe843f0451d8a3a 0x1476491851c8743 0x16125b4c28b0599))))))) (q (q (q (q (q (q (w 0x5c408c43a18742 0x326610b82988233 0x2e4a64dc94b0bf9 0x842fd4b9389fe) (w 0x17ee12080a48043 0x1d6a193c5ad064d 0x131c287475b8b82 0xd4e19483528a1f)) (q (w 0x14ca272c27b09c9 0x13741c7453383a6 0x2e4e26f8b92871f 0x258261ac27b1869) (w 0xb2403d49618a9e 0xf0626483c080f7 0xb24069870f04ad 0x327e25a8aca993b))) (q (q (w 0x162a650c3fb06f9 0xfa461f4ca392ae 0x16342bb84f2994b 0x197c4af44f38b12) (w 0x2e243c44ca78d72 0x32a622f8c809713 0xb7413b889b0c52 0x17e02f837c8c53)) (q (w 0x314244dc161021d 0x17bc2fe4c5192ae 0x59c0b686de8bdf 0x141628289e49957) (w 0x32b6615894b0c69 0x1804657c8390225 0x32c631a8637110a 0x255c62581a1038d)))) (q (q (q (w 0x187a625c925056a 0x31c2659c21b042e 0x3646314c7192ae 0x2c2e5858774996b) (w 0xbda65bc2dd0ed9 0x15062d586eb0a82 0x32e642084b31099 0x15743cc84b30f35)) (q (w 0x9d416885969977 0x12a4255855309f6 0x257c210834101b2 0x9d62288881113e) (w 0x24fa254ca69021d 0x1bda148c25f0522 0x31c249fc6f50966 0x762534c0730a3e))) (q (q (w 0x2012524c9571492 0x20d265ec4c10966 0x32f665e88030976 0x144428f8c191811) (w 0x286c64b4c0983ae 0x30662a585889437 0x1c721a9c45d06a5 0x129a22ec717097a)) (q (w 0xbdc1368553048e 0x1cc40544a78352 0x12dc4024c978df6 0x16ec3c244b79016) (w 0x2144282861c997f 0x330606f88968a0b 0x2eb2011c0230835 0xbcc4914cc38182))))) (q (q (q (q (w 0x331e5718796998b 0x151a439c873021d 0x11444b04cc98a22 0x15cc3ee889c9997) (w 0x30362298c0c8fbb 0xc3a666c36f12bd 0x3266428830b1932 0xc8a667c0d70829)) (q (w 0x2c4a18fc31f190a 0x2ed441e4c8588a2 0x762668cae90ac6 0x2ed43d04cd3840a) (w 0x1d4a574cae919a2 0x33462a6857511b6 0x2b841bf84071391 0x21424e4c33b00d6))) (q (q (w 0xcb446a4cd58436 0x28a457448d58662 0x15545158c0495d3 0xa9430e4a2b8a9e) (w 0x33541884c058536 0xf4c1ce4cd58616 0x2dca19ac4ed066a 0xe7c19f439d9102)) (q (w 0x236c2a68afa873f 0x72c14c43d389e2 0x252a0e5cc9919aa 0x3ac32e429984fe) (w 0x2dce0ad872c89db 0xa7c12781dd0621 0x326622884ec83bb 0x197266bc7910e85)))) (q (q (q (w 0xcbc20c4cd981b2 0x3c00589f70022 0x9d60d4827493ef 0x9d266dc16d0fd9) (w 0xca420f4cdd8992 0x13c1a4887a99bf 0x33860bc831e8693 0x2c6632083d91631)) (q (w 0x1d0a1a4c0e90691 0x17146704ce3933a 0x23f43b54ce18586 0x16b43f24ce58f26) (w 0x114c49d8b3e99cf 0xe141c4847099d3 0x190456e8a3299d7 0xe3e1c7852c99db))) (q (q (w 0x9d2296c45b0841 0xaac5364275899e 0x257a536cbed0902 0x25242cb81971116) (w 0x11444428881113e 0x1104483488b85ba 0x257e2ae8bf89293 0x1b1a20fc9bf083d)) (q (w 0x3cc63049bf843a 0x107e20f859698c3 0x165e17580ef1141 0x2286197832b0825) (w 0x3c677c00b0022 0x1d2c1c983f319e3 0x33ce2e088f10926 0x104a284c61f0a11)))))) (q (q (q (q (q (w 0x33ac3f04cf5867e 0x33de203841299d7 0x1f74570877306cd 0x250a1b3c40719ee) (w 0x2cc44b4cf780e6 0x9b267dc0e519f3 0x156c3d94cfd8aaa 0x306454b8a4899ff)) (q (w 0x1f2a54bc2bd165a 0x63412a4d018ab6 0x1e4644287909a07 0x341636c80551019) (w 0xc0a683c03d0111 0x155a181c1d303aa 0x1f7424a82cd051a 0x15cc3758c4f080e))) (q (q (w 0xb360048acc851b 0x14542c48c7f0519 0x2e42146c573130e 0x75417d409d813a) (w 0x65c5e241d583a6 0xdda17dc26d04de 0xe8c20d48c5918a 0x22762b9889d0fc2)) (q (w 0xa324c3c54d0825 0x11945b5428d85ee 0x2836506841496d7 0xbc2279c6a309e5) (w 0x13545c8c9ab192a 0xbb463281a11262 0x2f160e98239123e 0xe4c44c84f113ed)))) (q (q (q (w 0xc643e18c2093ef 0x240618bd69843 0x29fc2038bb1025e 0x29240eb8a4f1582) (w 0x3344fb4a7f965a 0x29fe53f8baa93ef 0x29fc62e85151755 0x29fe5968a49044a)) (q (w 0x105405e891b0659 0x305c23c8195080e 0x29419f41958ff2 0x22c4066841b0aaa) (w 0xf1c6838368814b 0x123c0c0820f06d3 0xe341c2846b0b4a 0x2cb4524851707ce))) (q (q (w 0x145c2a384c91756 0xf9c20e8a49044a 0x28a452780a5165a 0xadc0c043c7870a) (w 0x1fe4112823b03d2 0x2d5c1e283bf18ba 0x33d20f4c3c711e2 0x22c1b442b795c2)) (q (w 0x28a21b4c38d070a 0x33444e43c7917e 0x145e45f8b3a891f 0x122225bc7c1096d) (w 0xd5c1f184a5078a 0x1f062478a28894b 0x35a478c55b1075 0x1024513491b8142))))) (q (q (q (q (w 0x203446d837f1392 0x20f41d184bf0f0a 0x12bc42f87e10742 0x340c27b858c9393) (w 0x289e3f0854f057a 0x12962a584a519a1 0x212425289c90b09 0x12bc42f883d0962)) (q (w 0x4c60988146894b 0xcba2a5c54d056d 0x326c4b44585801e 0x12e43be49c985b6) (w 0x147259dc7830eea 0x1f740a28b69181e 0x5f44e2414591ca 0x2da65968a48938b))) (q (q (w 0x59c3f682971511 0x1bac52782d10e06 0x2ec639d8729142a 0x2f5e38c81630ded) (w 0x120a607c1f31809 0x31961e88c4f8882 0x2c9264acc050d41 0x46e20a811b0812)) (q (w 0x46a64dc8bf1a01 0xa343c5411b982e 0x241c1528ad4851b 0x1ce21f0ca7b07c2) (w 0x1e445c04ad582be 0x1f8c3d987391703 0x2a245b482970a2a 0xaac1f047e391ba)))) (q (q (q (w 0x18ec33c848117da 0x227c53b86a90d4e 0x2c453943e188a2 0x22360b1888c99eb) (w 0x248a681c0eb0f59 0x1bc1bf4d0785ee 0x261e4c385889a13 0xc44185821b12c5)) (q (w 0x301410b88f28437 0x23ce325821b052e 0x59c35088551855 0x333451f800090ab) (w 0x28fe1ea8c4e8003 0x11121d3c0d3074d 0x2d0408d461b8c36 0x13fc1a6849c8237))) (q (q (w 0x1a7c44f8a7a999b 0x216a685c6a70cf2 0xeac6534d0d94ea 0x29ee228848114f6) (w 0x19cc440889f0765 0x106a1d9c45114f6 0x31c08d4a7b818e 0x329e01984248237)) (q (w 0x343e224843d08fd 0xf242a3851109e5 0x28ea688c5c30902 0x28ee240847f087a) (w 0x344e576831b1451 0x33763d98cdd1069 0x1d1a68ac7911a01 0x157468a872d1762)))))))) (q (q (q (q (q (q (q (w 0x344c34f836d163e 0x31144494bb18ace 0x2da403984d5182e 0x157468a87290e66) (w 0x344c34f8aed1762 0x16ac5d54bb18ace 0x293c3814bb19762 0x3116396872902ce)) (q (w 0x227c68988df0e59 0x2ec42b385970d3e 0x2ec66898d0091bf 0x1ed268ac86d1099) (w 0xc2c16886eb10da 0x162414682971376 0x345e20e85730fba 0x1e941488c631a29))) (q (q (w 0x345623d8d170f7e 0x31c414b88451261 0x1e9448189250522 0x57c68a85ab0f7e) (w 0x34564408d14908b 0x211468a85ab0e8d 0x16ac6224d159102 0x15744228d150e8e)) (q (w 0x1aa431d8aed1762 0x344c2b3869f1102 0x156c66e484591be 0x21142b3869f163e) (w 0x1e32422c8df15da 0x294c2ae8d0711ba 0x29e43d38ac106ce 0x148c576857d0fb2)))) (q (q (q (w 0x16ac3ee828c86cf 0x13543d6428d8f4a 0x16ac28a8a310a8e 0xa4419248dd844a) (w 0x23743df88110482 0xf2414680cd18e2 0x19e423d841d0902 0x2d6c399428d8d4e)) (q (w 0x54c0af816711ce 0x2bb41b3855d051a 0x211446f8d130ace 0xa460668c4a851b) (w 0x1e9c3c6807309aa 0x29945fa43258f8a 0xb9c17189511472 0xd0465342e794ea))) (q (q (w 0x135413a837d0f36 0x22043c9878b00e6 0x2fd464a42758d06 0x9d40668c7103e6) (w 0xaac327864b0c26 0x29d4291810b035e 0x12041e48bed1a16 0xc9453b86a70cf2)) (q (w 0x344c46f88450aba 0x159c34f889f15da 0x3644984275851a 0x31c421082d10e12) (w 0x186c3948a39193a 0xc94173827511ce 0x120423f8bed0aba 0x6bc576857d1a16))))) (q (q (q (q (w 0x2204354863b0216 0x148c68986a70cf2 0xa3453a884511be 0x9d62b3869f113e) (w 0x2f3460d80cb0ca9 0x1f143d3807316b6 0x1ccc08d8702851b 0xa340af81670237)) (q (w 0x237c422827502a6 0x159c34f888115da 0x1e443a042759a26 0x344c34f8b190fa6) (w 0x46a146c56704ea 0x86a03ec74100fa 0x3343258c71181e 0x1d0439e8729079e))) (q (q (w 0x31da08dc10b035e 0xb9e10d8c0505b2 0x343c08d43258c96 0x1f45f6848115da) (w 0xa345d887910aba 0x1a7c44086a90c76 0x1a9c33c848104ea 0x2c64478407d8ace)) (q (w 0x3dc08f411b84ea 0x1e7c4828c171126 0x42c3dc8c971016 0xd9e2ad8802851b) (w 0xd9c0398b41023d 0x2bb408d869f1102 0x2dc60243678ace 0xb443cd87ed061e)))) (q (q (q (w 0x1ab4325891d03ca 0x2f447d88f70f3a 0xf3c1b380cd0196 0x6bc687855d051a) (w 0x1a0c354863b0216 0x46c6808bed0d3e 0x1a9c33c848100fa 0x2bb42b38d1304ea)) (q (w 0x106c3b9811e816f 0x1c7460b80c7051b 0x42c3dc8c971016 0x1c44036811886cf) (w 0x108406c8b6f0d9a 0x4642ae88e68233 0x1a7c440836707be 0x159c35386790902))) (q (q (w 0x2bb403e811b016e 0x57c680407d84ea 0x1cb205bc07d1a26 0x1ec381411982ce) (w 0x4640a9855d0e52 0x2bb46898275016e 0x334514407b80fa 0x1574394407b80f6)) (q (w 0x2de18d872880fb 0x156c08cc31b0f95 0x1ec576827d1452 0x2b2c4ce850a8237) (w 0x19842f286870d7a 0x147c346883510da 0x20dc62d81f30bce 0x28a42ad80cd18e2)))))) (q (q (q (q (q (w 0x2ec408581af15da 0xf6c1e583d917da 0x327438b42758902 0x28a41efc55b06cf) (w 0x9d623f8275087a 0x9d42f2c55b0e71 0x9d624083d911e2 0x1ecc06c8c631069)) (q (w 0x28a42ad842110da 0x46c13a86731102 0x3274394427595da 0x57c0b382830e06) (w 0x1ee03d82751762 0x9d63c9831b0f89 0x3340398c170519 0x156c51488030f66))) (q (q (w 0x1ee08d807b15da 0x46e26f8c9f1085 0xa0e26e84df10b9 0xa3639480cd18e1) (w 0xc2c16885a50a2a 0x13762d58a89052e 0x23e42f381ff15a5 0x1b7208dc11b193e)) (q (w 0x213410c851f00da 0x1a841858c9f12c6 0x192c3468c050a16 0x1c8c0f98c650bce) (w 0x240c4208c9d18e2 0x148c26e885b0f4a 0x111c08581af15da 0x114c224844f08a2)))) (q (q (q (w 0x1a0c354863b00f6 0x159c35386790d3e 0x13762ae8bb104fa 0x192c10dcc050435) (w 0x23ca28acc650a17 0x20ec1b383d918ca 0x15cc2ad88370f32 0x1124227810b035e)) (q (w 0x19e4354863b00f6 0x159c35286950d4e 0x13742ae8bb104fa 0x1c8c0f9851486cf) (w 0x240c4318c9d18e2 0x13741b3885b0f4a 0x1a9c31d86790aba 0x2ec413e85670d52))) (q (q (w 0x114408581af15da 0xd9e03d8449089e 0x1cb226ecadd0acd 0x14ca28ac72b14aa) (w 0x1cac394828d0482 0x114c1b3851f8aba 0x2eac576807b088e 0x2bb21b3c07b08a2)) (q (w 0x1ec22984470a3e 0x14ce09f872c8a3f 0x59c346cc9d0e05 0x15740a985330e52) (w 0x1ec1b3845315da 0x32740b387228a67 0x157405b87a50fb2 0x114c2288aed0a66))))) (q (q (q (q (w 0x2f0205bc36700f6 0x135445e436787ca 0x16ac399872900e6 0x1c0c51f850a8a67) (w 0xa343a08c9d03e6 0x42c0d7873d0e52 0x113c2238aed0a66 0x2dc03d84530892)) (q (w 0x1a9c33c86a90c76 0x15745d8827d0ace 0x1e4c64e8710851b 0x59c4738b5b0a17) (w 0x2ec42ae828d02a6 0x10745ed80b715da 0x1ec5ed851f00f6 0x8f4381407b883a))) (q (q (w 0x2de370872d02c6 0x1092146c0eb16a1 0x1e721b7c48106de 0xdba28fc7cf05de) (w 0x29ca1b7cc651822 0x2fb421283ab087a 0x313a1d5c48108fe 0x15c1d58c1107ae)) (q (w 0x176c2ec85f306de 0x1c1a02bc015015a 0x114c39682ef047a 0x147c02b800501da) (w 0x44c05580151072 0x97c3d4857d021e 0x104420d40ed81d6 0x2da177c0d30c62)))) (q (q (q (w 0x220433c80ed02b6 0x1a7c353862f0c0e 0x230413f85670d52 0x1ec576857d0aba) (w 0xbbc2c540b78b1e 0x1e4437040ed8592 0x2dc62185670d3e 0x20da177c07b04be)) (q (w 0x15f402b836f8ab6 0x1a9c33c869f1102 0x159c35486070226 0x1c0c2d58a4e8757) (w 0x1ea41d587290e82 0x1a7c31788390f22 0x1aa43038b590226 0x157417780eb0ace))) (q (q (w 0x2dc03d825f1886 0x17541ec8a588757 0x1a7c44080ad00ae 0x1a9434a86a70cf2) (w 0x3b43814057802a 0x1c9402b85230e52 0x2d6408988390756 0x2bb42be82ef01d6)) (q (w 0x181c31785730f52 0x1a5434f87910d52 0x2dc62185670d4a 0x15e2ae807b04be) (w 0x59c37283a70dbd 0x157402b815302da 0x1b8202bc07b016e 0x15c38084510b2e))))))) (q (q (q (q (q (q (w 0x2f6c21040b780f6 0x3ac2b3869f1102 0x15c20e80b704fe 0x2de60086de80af) (w 0x255a076c07b17f9 0xbbe12082c7188e 0x21521d3c00b0b09 0x343c1f0864b14ca)) (q (w 0x337c44f86a90c76 0x19e45f6869f1102 0xa1c1d985670d4e 0x22044c484208757) (w 0x340414385670d3e 0x27821ebc0ed078e 0x3641eb89e318a2 0x159c34f88810842))) (q (q (w 0x28a41e38d01050e 0xda21ebc0ed15da 0x8442788c07187a 0x2cb42c685750bba) (w 0x243c11c891509e6 0x60c4a083c9057a 0x23b452784731312 0x1e9c3dc8a71057a)) (q (w 0x11ec20e857d0f7e 0x3b402b807b15da 0x170c487407b9452 0x34041b4c2bd1926) (w 0x1ec4788aed1452 0x15c67f407b8932 0x10844a6884087c3 0x69c63c44118ab6)))) (q (q (q (w 0x3644f482730b16 0x28b464980c30822 0x148c1eb82bd14ce 0x34045768a290bf6) (w 0x1ee1f083d700f6 0xa5c66d82d11385 0x69c3284411850e 0x14e429d855b038e)) (q (w 0x16242c5804d0ba2 0x30c0c689e9022a 0x1044492896d0156 0xc1423d85650bf6) (w 0xa1c2b386a90c0e 0xa1c40480d907c2 0x3b457683d700f6 0x14545ed404d9452))) (q (q (w 0x114c395407b888e 0x1fa21ebc057009a 0x25b4055818d12d6 0x145612082ef124a) (w 0x159c354860707ae 0x134229807b050e 0x107457680571452 0x10740268bdb01da)) (q (w 0x343c00083aa809b 0x220435486070766 0x19e45f684810d3e 0x614385670d4e) (w 0x1341d5c55b1069 0xecc6488d008767 0x20221d9ca2915da 0xf5e4238c6301b2))))) (q (q (q (q (w 0x213228fc2ef1511 0x36463187190002 0xf5c28f8d0d1012 0xa1c2b3869f113e) (w 0x1aa430385148003 0x16221ebc2870ace 0x318c208884d1996 0xf5c2e8880901b2)) (q (w 0x1a7c44f80010a46 0xecc18282870ace 0x134076847b0aca 0x2bb451483e1193a) (w 0x1ec1eb8bda8003 0x10741f0800108a6 0x28a4076805715da 0x56c03e400196ce))) (q (q (w 0x56c34680ed0002 0x6076800102c6 0x1bda026c5970e71 0x12f43e5405795d2) (w 0x45748cba80f7 0x3b62ae8a0680fb 0x1c5a08cc1190de9 0x12cc08c83b38fc6)) (q (w 0x16ac5278aed0002 0x2104228804c87af 0x1ecc13e83d7009b 0x42598aed0232) (w 0x326c0268bf287af 0xf8600084b30932 0x16ac52782870765 0xf841eb80010966)))) (q (q (q (w 0x12cc3a788408767 0xf5c1f0800101d6 0x12645f9807d0766 0xc6c3e643b38002) (w 0x9d437743d78dee 0x10460668a6884eb 0x19cc4408afd0dcd 0x8e422886e11a22)) (q (w 0x9d420886e91182 0x15f408c84c107ae 0x93400084af15da 0x1cea1ebc3b300fa) (w 0x145642684510b2e 0x3442026c55b0099 0x8e422889891276 0x1343d387bf0f6a))) (q (q (w 0x12bc5768c9b07ae 0x1361d9807d0002 0xf5e31a89170615 0x1e4437084111429) (w 0xeac37582d107ae 0x457685730b56 0xf6c62d453384fa 0x19cc0cb8481038e)) (q (w 0x1bd4401888b12a6 0xb7461182150ab6 0x9f42578a1308a2 0x14e42088bfc8a73) (w 0x14cc1d5800115da 0x14ce02683b300fa 0x1b9c3da84111431 0x1f40008aed0a66)))))) (q (q (q (q (q (w 0x252c1eb45338766 0x15cc2d586eb05a2 0x1d445d543d7850e 0x14cc67f83ab07ae) (w 0x1f4a026c3b3009a 0x24b418d807b80f6 0x108429285d68767 0x19cc240855b1076)) (q (w 0x326c50784511932 0x2bb400083b301d6 0x13403e80011422 0x71c11181868767) (w 0x2d6c64e8c71034a 0x1ce21ebc0cd00e6 0x12042948cad05b6 0x12f413e84ed0ce6))) (q (q (w 0x114c39c44ed8002 0x24b447884bd09da 0x11ec50d8be107ae 0xc1400084af15da) (w 0x1f402683b31422 0x12cc3e5404d8002 0x32ec000407d8f9a 0x326c1f085148767)) (q (w 0xece0008bf30766 0xf863e584c10f89 0x327413a8411016d 0x2ba412681190982) (w 0xecc5768001009a 0x2dc0ad85e4816f 0x10c1e140b7809a 0x1cc1fe82b906fa)))) (q (q (q (w 0x12bc65e893f1396 0x54c0008aed083a 0x13405b816f02da 0x142c26087168087) (w 0x2ff41268411193a 0x5b40b380431452 0x1340008aed016e 0x2de50d80008087)) (q (w 0x58c1ef41198086 0x45d88ae9125a 0x46608c8043009a 0x57c56a84bd0e81) (w 0x4021804d0232 0x1f41b48a288087 0x136021800115da 0x2354601823907c1))) (q (q (w 0x6a425783c101ee 0x305c32a407d98c2 0x1f42088cf703ca 0x332203ec1a918c2) (w 0x40a08ccb69044a 0x796631852108ee 0x794112853b1945 0xda42a089a9151a)) (q (w 0x4640d4824104da 0x13044a087c50792 0x1f643e580d902c6 0xda4631870b0dd2) (w 0x107403e8ae9193a 0x1342a08001095e 0x28a2026caed0086 0x12bc57680730522))))) (q (q (q (q (w 0x1f60008cbd0086 0x32e40f2c2ff0bc9 0x1f449f8a290a3e 0x134021800115da) (w 0x14d213acae900fb 0x312c1568a8d0a6e 0xe44d484ab038e 0x318c2a088d5008e)) (q (w 0x11dc0d4824104da 0x425782750bf6 0x10c03e804d060a 0x1f605b804d95da) (w 0x2bb45748c9100f5 0x134000807d0086 0x11ec1eb80ec816f 0x2f8403e84af15da))) (q (q (w 0x2dc182804d0002 0x70c102895681db 0x14a43a041c392da 0x2f6c4a082ff1846) (w 0x70c0c684a7141e 0x5b413680d905a2 0x24b41208c63050e 0x107405b80ed15d2)) (q (w 0x6a40268001095e 0x6576804300fa 0x101c02f835908f1 0x33445886ed0632) (w 0x10e2e08b5707f2 0x3012026c1530fd9 0x28bc602405f8bc2 0xe840a2849280fb)))) (q (q (q (w 0x15cc2d6889d091e 0x3b64b48726816f 0x2b620a2c9030e01 0x70e2aa86a3062a) (w 0x27da13ac00117a9 0x2fa451480a5070a 0x30840ca42918002 0x305c021840f077e)) (q (w 0xfe41e98b570ff2 0x2fa420e829109aa 0x70c4c342918002 0xab6158802515c2) (w 0x289c15e8339130d 0x1ecc45188408573 0x1e641b488bf0e72 0x3404576855d0ab6))) (q (q (w 0x9fc5a58ba08633 0x2b3c42043a181d6 0xf1c2ad883b1006 0x3ac13f810e8767) (w 0xae62e282b8877f 0x2bb41d982751452 0xeba18ccd010632 0x29fc3cc43af8542)) (q (w 0x27ec16d83af03d2 0x33cc0b987170e72 0xebe13e83050b82 0x2dc41d8b851081) (w 0xc14576855b075e 0x227c354863b04ea 0xc6413e85670d3e 0x17040f48a7e816f)))))))))) (q (q (q (q (q (q (w 0x2de05b8bfc83d3 0x1a720f4c1e91451 0xdac3fc43af81aa 0x2c44449436b96ae) (w 0x1ecc06682410bf6 0xece576855b1452 0x103c1ac80430329 0xfe45ab87f906d6)) (q (w 0x2ff2021c5c109aa 0xdaa05bc0b70766 0xf4c5ab80430f86 0x286c65e893f0b82) (w 0x2bb420e8275016e 0x9d418281e88087 0xcda05bcaed0632 0x79405b419580a6))) (q (q (w 0x109205bc3190086 0x86a19bc0e9069e 0xdae0b0889b145e 0x30da078c0eb01e2) (w 0x1cfa1d9c347153a 0x58438143c182ee 0xf1e3f681590787 0x1c5c0f980f10f65)) (q (w 0x1e645278a491376 0x16b447281ef0aba 0x20dc41d88411106 0x42ad88250fce) (w 0x220435486070c76 0x2dc50d85670d3e 0x79418c8043050e 0x1b82021c3190086)))) (q (q (q (w 0x1904354863b10d6 0x260c47282970df6 0x9f4000857d0e02 0x3c62d687c0816f) (w 0xcd2021c0430755 0x3354327813d0276 0x10842f085db08b6 0x44c00a80ad009e)) (q (w 0x108209dc1611136 0x1bb4014842306a6 0x44c0558015015a 0xdaa09ec1611136) (w 0xa6c3f641e5995e 0xb7414c41ef85ae 0x163c0f480f08533 0x133c14240f184ea))) (q (q (w 0x2a4420c41e98aa2 0x16340f6854d09ee 0x171415e825b175e 0x96e4ff8a4883db) (w 0x96a142c7650e4d 0x262c2f0425b92ae 0x17045064319945e 0x3ac44d8702866b)) (q (w 0x7b4680435392d2 0x9d4066829103db 0x1b9a148caed1452 0x324403f88bb1146) (w 0x15f414888c30dd2 0x28a413a80430002 0x75c5b4400195da 0x300c01e80748523))))) (q (q (q (q (w 0x8e46458a9702fe 0xa444b78d0100fe 0x10c26485c1165a 0x42c5768a2904ea) (w 0x7b413a40758002 0x180a0f6c0751452 0x1ee4364805507ba 0x12b41a083a10f5a)) (q (w 0x13e4524831d0422 0x26242bb84f512de 0x163460c815302fe 0xaf403f8baf144e) (w 0x9d402185c51922 0x2ac6808aed1452 0x6000807503da 0x133c2e083f90231))) (q (q (w 0x15415c8d0080ab 0x28a413a80430002 0xf9c604400195da 0x2cb42648b690232) (w 0x9d4021841d0b82 0x46657680759452 0x2dc47282ef0dcd 0x2de12686ef0e02)) (q (w 0x9d405b80f11755 0x41828aed1452 0xa5c02640b78232 0xcf419582571672) (w 0x29423b841b0aaa 0x9f416e8bfd1162 0x28a45768001016e 0x3c60668bfc809b)))) (q (q (q (w 0x2692026ca29009a 0x117c10e83dd09f6 0x1cac36484ad05c6 0x5ec3d687b9008e) (w 0x17459c8b11023e 0x154419e8387034a 0x11dc20d8c710aaa 0x10c5fe88b1014a)) (q (w 0x45768a2904ea 0x3c402680b70232 0x30943f640479452 0x16b44ab81610a36) (w 0xa1c3a387030ae6 0xa5c3b282c9052e 0xa1c2b386a90c76 0x1344728baa809b))) (q (q (w 0x451482750086 0x159c34f8299008e 0x1360238001050e 0x309c3df85ad18a5) (w 0xb1c15a896f12ae 0x29416883c6814b 0x29614382970592 0x29447289250f7d)) (q (w 0x3c606f8318816f 0x58409d8cd501d2 0x1ecc3dc8709076e 0x22043d487ad0f6e) (w 0xb441e187ec8277 0xb244b7813b184e 0x1a7c14b82c7056a 0x1aa4303863b0d4e)))))) (q (w 0x7b617f82870ace 0x2dc0f6892519fd 0x28a413a8043009a 0x11c000811915da) (w 0x9b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139477233158250560),(1,160950945671164970507236982804),(2,19949194611137382822494212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(12,124521868339641412000743429),(16,108313439338637),(17,13154689157),(25,108209708009455643145977879),(32,13825794191),(33,139103656943703),(35,9334953287749940731928),(36,118211594215559),(38,9334953302594488696919),(42,76473450461724045775118505),(43,98966247882776),(47,2150098845719558013830938960642052),(58,9335137978769734574167),(59,386605299501656585157741767432309592686596),(61,1080969471806218304),(62,2150098845719558013830939430526982),(63,9335065917328211648672),(68,4422080338314117699579800034803847),(70,1144046262788341966),(71,869298644213735593),(78,28412155085388391460806675),(81,896324638145159302),(82,2821358725909529979595733597067861190011961369),(118,84631005870881714106212372),(120,551303959156523177578991692798889973440518),(130,117659959230615),(131,104465887043719),(136,84627500849874128328622087),(140,1139543210298646615),(141,3992146471252161624255490651304732565120294978),(147,2150128559605231334346751075393563),(149,968374537145360519),(150,1126021967331434643),(152,65893393982524857099894924),(156,96717496956336108350971925),(157,2630071420649243902000554464063800433443864977707754766361),(158,3813808578599117520963426680453292730574118934),(159,1148557006153785504),(160,102265387180181),(162,1143996227424518168),(164,1153060605781254292),(196,170982581846078),(200,1376313),(201,12618036868861838041110),(202,99135754586070623149301765),(206,1324087980348203014),(207,1324114369768120326),(215,548888),(216,76471236595698683505442950),(218,1035927981732978822),(225,76472343485923044944584865),(229,8194885799887981708993058002346016),(230,4685981958111478079561),(231,12986944727638752878617),(232,307041168527758110209454997532),(234,105565935550637),(236,12483674284),(238,792374714829082662683344633876),(241,111225344837124888237309997),(242,1961826287425753689298559800113078265787056847611368775702),(244,1040447525889581191),(245,6936754982421794029713),(247,314473343821745466103629611037),(256,1612345848116011055),(269,67132504438017907927222610865932206109),(275,9445602263833949479057),(276,132504104681649),(280,14647012062339038109700),(281,999917328869679127),(282,77380587593332631719485585),(286,140204712665245),(287,8855301951524280041616),(293,1139534964633067667),(301,1153060604975890597),(305,11437256077716543168550),(308,11437274089914821238809),(314,139103254290519),(321,1657456611449176144),(322,11806672847649666162713),(326,693272718202672635502240440345),(332,124826276893188572544688153),(341,12987079838376621506589),(342,77380587377132908953378949),(343,9445746381770603176093),(344,9445872482560169549984),(345,103915996954781),(347,14094532808),(348,76473413541201105915388073),(351,103366643851432),(357,194072325898302),(358,130305551278227),(359,9408969986663605567636),(371,8194885795656482901272291365355549),(374,106115691372716),(375,9408978992213727289513),(376,54408155911284314405404804),(379,140200551833772),(381,470472529852196690280275697737),(382,139650863194294),(383,572004985794191385),(384,17114800353),(385,139650796011693),(388,911158025053409133867278262305),(393,1148557006153900192),(396,67297846542059583611342566561849425926),(397,106115020169369),(399,1153060605781311648),(400,9445872482560505159849),(402,3568273057008844520987282489614879135558271005),(403,1148557009375469775),(405,108311694327940),(406,109411205955716),(407,116008275722372),(408,124804368744580),(410,9335137992514435612820),(411,12618036868861837647879),(415,112163609419908),(418,1612350795918467145),(420,28412966823206172338888711),(424,12027664488512367419431),(425,693293573316804158072580939796),(429,127008023060630),(432,1013428127551135879),(434,963883583378350214),(435,8560329695528098078856),(436,9335137974922383892649),(437,29233155004771096109321830248753300217136857399302),(439,991339),(442,556749474090244277097970156648469169831942),(449,15053020595190753755202),(451,112709740839044),(453,113809252466820),(455,500914421684384458613345004665379018375214),(456,120406322233476),(457,1794248),(459,99135754550044025355288644),(462,1860056471602651158),(463,114912388489348),(467,981900731069595794),(471,6678405983749633261592),(473,487341176037229325557815686541472459440132),(476,5192893617573409702023919610232966),(479,84629271876933286239608852),(480,1013431975439212689),(512,9408974517204690936015),(523,115461875736729),(527,7748727289405614060789395989651518),(531,103367843486942513972305945),(533,122060220588179),(535,14899929223),(550,12986944727639021322271),(558,1080949680596918300),(560,105785658223679725256687646),(569,139653010940118),(571,1482899),(584,9445818456958974943392),(586,1884387),(592,108209708009455643145977862),(594,633901773822871374222706278505),(596,13909097250749998612500),(603,1080990367828877417),(610,140754200436967),(613,1144046262788145329),(616,140754200436937),(622,194071923327032),(624,1764730586463218881872531806167048),(625,1139542110049312935),(626,38386973832963681350451225),(627,279796514173050885457527865361),(631,4685981958111276752969),(633,1153060609002578094),(635,131957301805228),(636,106115355779241),(640,13208377720715449131055),(641,33249297426092078395867158),(642,549917408730844399409418070984073171796000),(644,277332120402588641210264829996),(647,1085494518957596873),(651,1148557006153777273),(654,77380661434356521609183406),(656,1040442026653720711),(659,15053034108739421585474),(662,1540300897656692758),(664,111225344864159682556985361),(670,1896075923242672166),(671,9445881505702342967468),(677,16845996232),(692,140754200436905),(701,99516809379987),(707,72846082459332233862955144),(712,1139534413736353960),(730,17114800321),(748,1769950938648330244),(749,1787965337157812228),(751,1148557009375576286),(752,1823994134176776196),(753,1842008532686258180),(754,991262),(755,14499618272979467206722),(756,188574767759422),(757,12987070831177568067609),(758,3547445),(759,1265542285307985942),(760,111225344864159682557190192),(762,3318029),(763,9998612718994336612418),(764,3350799),(768,3449113),(770,3514649),(771,3547417),(772,116010624778388),(773,3547421),(774,38386863039891104856227862),(775,3547423),(777,3252519),(779,3350823),(780,1783483730447679532),(781,307041169708493860410606764060),(782,1819512527466643500),(783,1842030525603495980),(784,11252991316006586122306),(785,3416373),(786,1080956276055875657),(787,29319919505397767626555414),(788,314470925933311831188131192863),(791,3547447),(793,7010555477762455486575),(797,3547457),(798,3318087),(799,3318111),(800,1693419987928686648),(802,257520848090832965900962103304),(803,3481929),(804,3514697),(805,14942340130748496445506),(806,92368775725188),(807,14610298737421724516418),(808,80273342496868),(809,981897982156275784),(811,1134987379439861884),(812,1143994578694602878),(813,9298127387684947132540),(814,227055460081686),(815,3449175),(817,1540278906014588953),(820,19949268479188366558093316),(821,2555846082063747991168796903096350),(823,1080944183911415920),(824,963850593599782998),(826,1153061709319880926),(828,3514721),(829,819735405523927094),(833,3383655),(834,3449191),(835,3481959),(839,1035908187637710950),(840,1044945627757215825),(842,3481969),(843,69520245214845787398537369),(845,3023169),(846,684627416702812184),(848,36573843258876829008003104),(849,139101174472878),(853,1008886589873487968),(854,810728206269186100),(855,3416445),(856,1116972980930379896),(857,3137905),(858,657604719426961424),(869,572010484359241759),(877,9298059812248247607377),(886,13490094214),(902,9408924972660920205478),(903,1466516),(906,8264843959344669401113),(919,83569393803297),(920,80273342496798),(932,16108069005),(933,140752589545632),(934,139104932921569),(936,4685909891719199383577),(937,1117012568181407864),(938,13208440776058035019846),(939,4685981958661636341798),(940,96718751334932021088878623),(941,9335137996365679403184),(942,1616862092798517342),(943,1396151622303997977),(944,86441664383096057816621070),(945,1035946125218201747),(946,11806208974138932191257),(947,34156213156237184156049425),(948,1148557009308360914),(953,887309742174822532),(960,15089828501747556081668),(967,1013429776953188487),(968,15237402453789557317663),(980,1491011),(981,1724912745901907990),(1000,13577312605488242360365),(1006,140754603188397),(1008,1153060609606942924),(1010,140754468864148),(1012,1148518522240204950),(1014,36573843258877928788131872),(1016,92369245610118),(1018,1153060609002676412),(1022,77380661434346623454363830),(1037,1860056472676524126),(1045,111225344864159682288812109),(1064,14905541226988472623148),(1068,1012738319093439244299231444996),(1077,96716463916146683877253149),(1078,1540287703718486089),(1079,1540287703919812687),(1080,139105000063037),(1081,13023653535211940134932),(1082,104465887043734),(1083,846776247090651269),(1084,1720444882952577055),(1085,232759024105024499357919133704),(1086,12618009843414641926169),(1087,1148536116574019785),(1088,3383639),(1090,3383607),(1091,1265545583910117398),(1092,18740416487078581047050260),(1094,693275741660924309344107044884),(1095,1720444884228038718),(1096,8855473082259450224692),(1098,232759024105024499357919133716),(1099,28412966746631784064270356),(1100,140754468831380),(1101,84627205701971148200394772),(1103,3383679),(1104,9798992004),(1106,1013428127551529110),(1107,118210990350469),(1108,138002199650437),(1109,140204713124076),(1110,1157562001754161216),(1111,16712081601),(1112,14094344345),(1113,140754200109225),(1114,1157565308677881920),(1115,1157562001888608320),(1116,139654889193525),(1119,140204712665269),(1122,2109568691251538389290972765929480),(1123,3137889),(1124,38387564200849228897583136),(1125,1148557008301367469),(1126,140204713124072),(1127,1855536379099480096),(1128,240188780329896536974230421536),(1129,31133566520765789206003734),(1130,70126220757662196286144644),(1131,240188780772618394743259725856),(1132,824258248953725061),(1133,14094541001),(1136,11437526296993122934822),(1137,3137857),(1138,140204712927420),(1139,84122639171612),(1140,11437373172956122243097),(1141,13758963860),(1143,108203546837467422882717769),(1144,16107118704),(1146,92369245610036),(1150,16711753897),(1151,1116976830227611700),(1152,1134991228737126452),(1153,1143998427991883828),(1154,1080948033208582196),(1155,262470492037476332793191841836),(1156,824256599686299783),(1157,12617949331),(1158,16711688360),(1159,9445818439365111021737),(1160,968384434159108228),(1161,77076068480927015890034836),(1162,1153060609606557877),(1164,1761428),(1165,6641530511650326749316),(1167,1139534413736370321),(1168,1153060609606459549),(1169,1153061709319626942),(1171,1044947826982305928),(1172,105015844151461),(1173,112713432014995),(1175,31435871731111196889497625),(1176,855784546259771542),(1177,38386604798998067085049887),(1178,9335178524913900683425),(1179,116010759012502),(1180,1445725306958438462),(1181,194070111248406),(1182,34155733495849772466307094),(1185,8892235973167320187016),(1186,13422796872),(1187,13422362677),(1188,17614238568165740544017971682778382365),(1189,15237402452140289875993),(1190,1544804498760589406),(1191,869283249305419806),(1194,684594975807307799),(1195,139100905971886),(1196,1376381),(1197,100617461989524),(1198,10201571352),(1199,2031669),(1200,14094442976435948740702),(1202,12987016787981905764384),(1203,10330856755609555116040),(1204,84628017399257631876653076),(1206,103366375415972),(1208,1144014922813980820),(1209,1157565308677881968),(1210,1157562001888608368),(1211,140204713124028),(1212,99517749108884),(1213,139104932995241),(1214,900799097895395409),(1215,756683907134595081),(1216,864776896871931929),(1218,160950341060645181805954252820),(1219,140754468503740),(1220,100061396803607),(1222,106389641590200916993515552),(1223,1144031964371361887),(1224,137454121574547),(1225,279803768798001336046537932822),(1226,1212485),(1227,14899929238),(1228,14430011540),(1229,11806641322452408827960),(1230,1720444882482896927),(1231,103367843513964111937658905),(1232,1153060604975915181),(1233,1720444884228038750),(1235,3137895),(1237,117657945956485),(1238,16711950529),(1239,118210789040275),(1240,9150553435095270719608),(1241,1117003217701371920),(1242,99517749067924),(1243,16711999689),(1244,815239503753060485),(1246,1153045213423935648),(1247,756683909819277361),(1248,1144052858179518559),(1250,9335137992515241042073),(1251,1040435979809603759),(1252,26296534905579584574660628),(1254,38387564200849228427616281),(1255,1148524020133937318),(1256,8855401035659521876039),(1257,9335065917328211574932),(1258,9445872500153832145056),(1259,1067447680156934276),(1260,1013430327111630998),(1261,1040432131183132807),(1262,9371810781190369378454),(1263,131403921899695),(1264,1148518522441531542),(1265,100617462079638),(1266,314470018906806646048475709472),(1267,2576145825245948775514051426123793),(1268,9335183005420965167254),(1269,117659959222405),(1270,100616455241791),(1271,9482639886408683274376),(1272,14130498728526183006240),(1273,96718751334932020552007711),(1274,9445602261084432236694),(1276,93694961046367352297668639),(1278,9371810781190369230996),(1280,1148524020133961878),(1281,1148550411634352305),(1282,8892371098750474584199),(1284,38386604799000266108305439),(1285,139100368994457),(1287,1144046255204147305),(1288,1080963974248079414),(1291,109959283875945),(1294,7932991765037983121540),(1295,16912449657),(1296,2064505),(1297,1153054010859307215),(1298,116011698274436),(1299,77380587588813637922758825),(1300,1474681),(1301,140754468864179),(1303,14942159953224739758086),(1305,106389641527147772022104089),(1306,103366241173637),(1307,869295345343234198),(1309,8276094662233603991441753449431069),(1310,111225344864159682825683021),(1311,12987016787980898795549),(1312,4685909895569302077472),(1313,11437260579666835742739),(1314,14429888669),(1315,77078171589914098054824056),(1316,1153060604975890604),(1317,77078356169944825498869880),(1318,14094344325),(1319,140754468380829),(1320,1139547611097202752),(1323,12987016787981905797152),(1324,1657386792460812368),(1325,14094467093),(1326,154489907298366),(1327,130869688240410236721250326),(1328,176480139853886),(1329,210015244132399),(1333,77380661380308928101482672),(1334,65803925514002631188525785215066701853),(1335,137454390231218),(1337,168797668150216573936684183442075429158916),(1341,13154623641),(1342,96718677547955176494858271),(1344,9297974246605583335548),(1345,118210654806173),(1346,1153060609606541486),(1347,96718751334932021088870425),(1349,8043748802220925706372),(1351,981902380337037398),(1352,1153060606586691772),(1353,968389382095954055),(1354,9445872486409399926916),(1356,15237582597774652137494),(1357,122060220317767),(1359,8191322758107861549202),(1360,17114800369),(1361,99517749117085),(1362,77380661366798129219485894),(1363,122408425186410819356295234),(1364,119688342092277903713206338),(1365,963817602948472855),(1366,1148557009912316094),(1367,111225787599528250737033264),(1368,240188780329855988082560630792),(1369,869294244891959444),(1370,19647332235249631732432918),(1371,109413554888838),(1372,8560293666731079549064),(1373,77380661420845722727334094),(1374,7674750867053080666247),(1375,4685968444013859799072),(1376,1153061709319905485),(1377,1144046262788169905),(1378,1148557009911996597),(1379,871608923411475773052359835680),(1380,7261894951168312287176658507915296),(1382,130305551278212),(1383,4685981958111679406153),(1384,11437445232199427612719),(1387,12986944721041146249247),(1389,140202431144134),(1391,12986944728737324933137),(1392,1720453),(1393,16980582625),(1394,2064552),(1395,16711950504),(1396,1892532),(1397,16912810085),(1398,1376377),(1399,2031784),(1400,16912810105),(1401,16644374653),(1402,1860056472676524094),(1403,136904298528892),(1404,1139543211977195728),(1405,1139548160853377249),(1406,1540300897387995167),(1407,100617462005910),(1408,14130714927699797540944),(1409,139103321784440),(1410,17181245560),(1411,92369245610109),(1412,16980582593),(1413,109962438058089),(1414,9933234309),(1415,1148557008368713906),(1416,824256598612541575),(1417,3579091739247999451158),(1418,38387564205356127059689510),(1419,139104932397120),(1420,36574175444404036694376480),(1421,131952670613609),(1422,815239503753126021),(1423,1860043277261791305),(1424,16980582641),(1425,968374535467376775),(1426,7785431306752970793092),(1427,255044968012293734397047472150),(1428,279805582297411222430007156758),(1429,1035950523265114246),(1430,1153060609002479789),(1431,14093884491596093440062),(1432,115457101755155197662339103),(1433,12617949337),(1434,16979919001),(1435,11275542580),(1436,87971199090823),(1437,1080990367829262441),(1438,197370860912702),(1439,12986944724889504325663),(1441,14430027926),(1442,118210789040263),(1443,99517077823622),(1444,1761476),(1445,227054990180374),(1446,855784546058444950),(1447,1265568125979009046),(1449,1860056470931103766),(1450,1035925232349929606),(1451,1153054010859307209),(1452,84628386334138555909193748),(1454,96716463925153332906426393),(1455,96716463893624286150385689),(1456,38387195238940657437827097),(1457,16712081577),(1458,13490167941),(1460,1153060609002479790),(1461,77380661420846272550281435),(1462,1153060608667033757),(1463,905316444102901908),(1464,1153060609606557853),(1465,864744459064320025),(1466,1761413),(1467,13577744987886713684072),(1468,118211594543254),(1469,314466089898014497342797111321),(1470,11437553313092724842521),(1471,1544804497015447583),(1472,26296534923594534450618397),(1473,136905372737705),(1475,99517749035161),(1476,1121523865664946302),(1477,122060220809351),(1478,131957301747884),(1479,2547999),(1480,35560905814878843159502731922906472592),(1481,279808000370424893023302664236),(1482,9335137999112780685444),(1483,1080973868241920017),(1484,1540282755445891091),(1485,14430085321),(1486,12987016787982039588881),(1487,14429888665),(1489,1144037465621381325),(1490,138003609215111),(1491,96716463925156082222342169),(1492,756691059061342340),(1493,17046683769),(1494,1212563),(1495,1139548159779283125),(1497,140754468610253),(1498,16711999657),(1499,11437553318590417379350),(1500,38387453493361538668937248),(1501,1720444884026400823),(1502,115462077063302),(1503,1585389670891126816),(1504,8560329696078257004680),(1505,96717644530288698296041501),(1506,42041723984550146864193046085866168472),(1507,1040442026183917703),(1508,122060489285782),(1509,8892375602350102446216),(1510,905324141154082951),(1511,13577312602188096593959),(1512,17114833145),(1513,15436062822),(1514,15033376864),(1515,8486204919017993150497),(1516,8264708866751091703860),(1517,139652338819167),(1518,16644022392),(1519,16913465464),(1520,131954818097257),(1521,84627205701972247712022536),(1522,16644833376),(1523,138553498476640),(1525,138555109081189),(1526,1585320401457225760),(1527,4685909879624235917343),(1528,30830043577577798159613956),(1531,38387564200851427920691238),(1532,16643981365),(1533,1008926177124515936),(1534,10201538584),(1535,136349643218968),(1538,14905446628856040898589),(1541,122060220588185),(1542,29319661111342756347977748),(1545,761196308224704657),(1546,1135026966690889852),(1547,13490135173),(1550,119860593524861),(1551,99135754595085519656919108),(1555,104465887043750),(1556,20771337592410081520240230993746149422),(1557,96717644530288698027540505),(1558,9445881521098123124919),(1559,100617461989529),(1560,103366241173657),(1561,38387564200849228427763744),(1562,38387453493357689371549721),(1564,15200626076827186176032),(1565,38387564200849227957657625),(1567,119860593524904),(1568,756690507694350397),(1569,819738703185846329),(1572,9445881522749269598391),(1574,8302034724656289218576),(1578,1153060609606459566),(1579,6678405983748827086872),(1580,824258248953741447),(1582,77380144857960215047700649),(1583,9445872482560639369390),(1585,1040432131384615062),(1586,12986944719391476154397),(1587,13208693008427788361832),(1588,9297920205609078169724),(1589,1589840493758914615),(1590,11437553330685716389913),(1591,1909596068577599550),(1592,1139510223205376148),(1593,12885925952),(1594,13613989894462047125536),(1597,72846082630499809720066185),(1598,1153054010859167904),(1599,1153060609606402205),(1600,115457101755155197461012511),(1601,626472620400485963268558086175),(1602,4685909894469454659606),(1603,136904835670123),(1604,1117024657037140041),(1606,8781695141206782714022),(1607,869295345343234214),(1609,9334921801040758481065),(1612,15237582615368918556697),(1614,16980025501),(1616,8560302670631597645960),(1618,8302016732800721682577),(1620,115457101755155196991250463),(1621,702645111263600673),(1624,794783801424073806498626715655),(1625,15089945617330784911409),(1626,1040432131384614935),(1627,819747499681521727),(1630,126457259958377),(1631,1157564208629743736),(1632,28412966746631784064253971),(1633,1286291),(1634,9445881522746383933623),(1635,1139547607002775604),(1638,13208377720715449393231),(1639,7748443244663047078020),(1640,9335183041156771029112),(1641,105015844151468),(1642,8194885799887981708993058270806048),(1643,93700901145674109380132919),(1644,227059285344343),(1645,299612925157333125248449970201),(1648,139103321989277),(1649,14094429434848727457857),(1650,136901277843508),(1651,1148557009308360852),(1652,3579060207452061687830),(1653,77380587633869427486482646),(1654,299615645240548861401681559577),(1655,119860593524870),(1656,14631420108),(1658,168797668150216573936684183444274720972806),(1660,232759023588502154495438037014),(1661,232759023588502154495572287513),(1662,116011228913830),(1663,12214804534),(1665,7379517332449589927959),(1666,9150485859658302169097),(1668,8560226109437798195345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721374,get4 s2721374 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721374 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac44d855b0e2d 0xa1c2b386a90c0e 0x226c65a87be816f 0x25a4052870311ca) (w 0xa1c2b386a90c0e 0x7b60d48c26814b 0x58444d80f11809 0x19ec384813b0052)) (q (w 0x7b43d487ad0f6e 0x1872078c2d105c2 0x1ea43d687b70632 0x37c152821718c6) (w 0x1fb418780d901d2 0x18ec0b0889b03de 0xa1c2b386a90c0e 0x29407887410e06))) (q (q (w 0x3540698969016e 0x181c02680ab0186 0x1aa434f86a70c76 0x46402382870ace) (w 0x2bb451482750086 0x7a437640478002 0x132c290404d882a 0xdf425583e30ed2)) (q (w 0xd7c0d5806103d2 0x30c06a869d00aa 0x2de267804d019a 0x13405589690e55) (w 0x1c0a078c2870086 0x3c463180d9027a 0x34c4b48353014a 0x181c440804d0156)))) (q (q (q (w 0xa1c2b386a90d3e 0x4023836d016e 0x10c24c8a2915da 0x1d45f0400184ea) (w 0x2ada023c0011616 0x151c10184ab06be 0xfe45b48511066a 0x1d62578b1b0b82)) (q (w 0x11c0008a2900aa 0x283a02ac04304ea 0x194414c81e90ed2 0x2ac1df855b0bfa) (w 0x1ec0b080d50186 0x34c02a845d0572 0x403a80b7009a 0x10c13a8a29008e))) (q (q (w 0x634650823e80f7 0x2f1c290835f00c2 0x1ec50881ed11aa 0x30c06a80550572) (w 0x11c5148075009a 0x10c13a8001095e 0x10e17f87328003 0x1e12023c4ef0fa5)) (q (w 0x11c3e2404d8002 0x1e22023c4510f9a 0x1df44c7878309de 0xeca02ac41d0ef2) (w 0x14c33988810d06 0xd1c3228481009e 0x1562d4805480eb 0x17f203dc0011609))))) (q (q (q (q (w 0x32fc03d40a5963e 0x15402640b78002 0xc9202ac07b016e 0x259c4b840b78c72) (w 0x2ac433e80ab0c0e 0x1543ba40f18902 0x154571804c80ab 0x466602830a80ab)) (q (w 0x16ec09dc4c500a9 0x31ac240413d809a 0x6b45a381b083d3 0x2ba4120810704da) (w 0x6c665b8788835b 0x6b602a82d1035a 0x263c3b68c99119d 0x107437186250f12))) (q (q (w 0x17a0f6c7751956 0xc3c1858b99042e 0x19f4339863b1102 0x3c4240804f00a6) (w 0x1c14371898f07b2 0x1dd43bf87710f06 0x6440f68cab083a 0x1545748c9d035a)) (q (w 0x4f43bc8b350b52 0x13202ac04d00f6 0x1365718055162e 0x165202ac0010f0a) (w 0xf64141405f85ca 0x15743ce407b909e 0x4f647e877e81e3 0x216c5e8856110ad)))) (q (q (q (w 0x110c522871a835b 0x296434c867912ca 0x213c09e880707b2 0x15b442b84af0b62) (w 0x1cf40ad8bd10ade 0x20a40d6879d1032 0x216c1b788530602 0x101421441ad8df2)) (q (w 0x2f441b7885283db 0x167443a41ef90b6 0x3ec2b0856d0f3a 0x215c1b788531816) (w 0x1edc42d81ad03de 0x6a43bf41ad9032 0x3ec43a80f083df 0x2874012837a8407))) (q (q (w 0x1dfc4038b6f00e6 0x127c1a084af0976 0x9607d84df0946 0x3c6138824101e1) (w 0x9607d8025032e 0x9442181ef01e1 0xb442c986b90d0a 0x1edc07d84df0406)) (q (w 0x1ec6438806804b 0x319c4f640f1895e 0x12bc2668843111e 0x1a4c341889f0efe) (w 0x20a42b7884f01e2 0x3c607d8ae31642 0x7be42b855f106d 0x9442940f181e2)))))) (q (q (q (q (q (w 0x43a012c7b701e2 0x214a078c14b029a 0x52e0f7836f15c6 0x213c1ec8c3b0e79) (w 0x1dfc5da884316c6 0xdbc429813d100e 0x940a586f91052 0x2182012c819035a)) (q (w 0x233a09ec8310b8e 0x564270414b963e 0x50c097414d85b6 0x14ba097c0a7051e) (w 0xe243f041438d36 0x43e341ad8aea 0x10e4147814083df 0x16242ba8407082a))) (q (q (w 0xdda0a0c48d0aea 0x181c32481130466 0x2052101c6a90d4e 0x9fc3d342338ab6) (w 0x4bc498423f850e 0x4be2c483150d46 0x171413ac4630281 0x15d42e2812e8507)) (q (w 0x70c2c4412f8322 0x70c49a84388387 0x4bc2ba85c50322 0x6845c88930825f) (w 0xb0418a83170d46 0x17142ba8915025e 0x6440be817f0506 0xbc40308102825f)))) (q (q (q (w 0x24c413689ab0492 0xc5418b86a30342 0x4bc48a85890582 0xa0c2e285750322) (w 0x1194616412f82fa 0x1574571881e8387 0x15d414189150f2a 0x2b8c682428f8b8a)) (q (w 0xa66571871e8523 0x1bf215acae30e85 0x331c3d042e195c6 0xad422f82e119f6) (w 0x15d448a847b0532 0x4bc0be81530b8a 0x2b8c433412f851e 0x70c1478001025e))) (q (q (w 0x1dda097c5c50aea 0x4bc14185c50562 0x2b8c15887848387 0x409782838b8a) (w 0x17142ba8b710386 0x331c00087a0825f 0xa0e00082828387 0x17141b48bc509e5)) (q (w 0xa44052810c851f 0xa465718001101a 0x9c435c81970a79 0x1f84433896109fa) (w 0x102405088db0ed2 0x217c3f282ad01ae 0x171414784a51456 0x2cc148878515c6))))) (q (q (q (q (w 0x107457481c31092 0x39464181790e3e 0x5fc37e847b0e86 0x2b8c000828302a6) (w 0x15dc27c831c81af 0x2ebc2c882bd1926 0x2b3206bc5c501ae 0x6cc5a4858d06b6)) (q (w 0x28dc13881d30582 0x3400485c501fa 0x3606b87770492 0x5e62028b75199d) (w 0x35c0068ce10eee 0x156c40f400d8b22 0x70e40a8ae30367 0x2a4451340d781ae))) (q (q (w 0xa0e2e282bd06d2 0x119c18a8a910021 0x92407e842b04de 0xa0c15782b102f2) (w 0x4bc2e280d71692 0x1d2c677400d801a 0x4bc2e28bcd137a 0x11e206bc00d02fa)) (q (w 0x275435189f501f6 0x12343a584930806 0x5f4189812f0b8a 0x3448f89c501ae) (w 0x35e1958b48801b 0x307a097c0070201 0x3f419541798972 0x54087428381fe)))) (q (q (q (w 0xd3c49740158226 0xb7455a428f8336 0x1d845c789f88523 0x1742015c02b005a) (w 0xb62c6858b0ae6 0x10a2156c1f511c1 0x28f2157c32d065e 0xa845f742b187aa)) (q (w 0xb961ed86448583 0x264a189cb1f0ce5 0x2e4c2954315868e 0x1a243248194862f) (w 0xd1c25a87810066 0x2d3c44d40338c2e 0x1ab219ac2810166 0x158c328433d8ac6))) (q (q (w 0xd4e2d4851c869f 0x1fb21adc399072d 0x57c58c436982be 0x302c595842c86df) (w 0x19421bbc40501f6 0xa1c66d437b8abe 0xe6633c8bbe872f 0x17c21d0c2dd18dd)) (q (w 0x2a9c42843ab98ea 0x127c1a8849c876f 0xefe254856686a3 0x12321e1c469132d) (w 0x156432b43c788c6 0xf5e143826487a7 0x194a1efc7ab165d 0xe1c1c5839111fa))))))) (q (q (q (q (q (q (w 0x1ac400083d287c3 0x35c54783e107a7 0x19341c3838b0722 0xdee1bd865687c3) (w 0x15cc2d484471575 0x7340b18659062a 0x2b8c64e8bfb0026 0x1a3c29180eb06f6)) (q (w 0xcbc20b869d176a 0x35c54783e10656 0x100e1c883870716 0x19645878c1d0cad) (w 0x2ed43478331039a 0x35c54783e1065e 0x9041c883870716 0xdea197c4030cf6))) (q (q (w 0xe2c1978bfb15c6 0x1934197c391070e 0x2a3c1e98651067a 0xe441c5838701ae) (w 0xcf62338b8a8663 0x7021bdc4631715 0x1144e74391834e 0x19c21e9c2411402)) (q (w 0x31621f0c0bb0192 0x3dc338440381ee 0x164338440f81e6 0x19c338405980c6) (w 0x2bc2ec406780ba 0x8061008ac8815f 0x364208cbdb0629 0x59c4268811023e)))) (q (q (q (w 0x20cc5da84d7037e 0x219c57189750ade 0x15f45cf88230002 0xb2439182bd0fb2) (w 0x105e5058b330ada 0x105c434855f1081 0xeca20bc7a51206 0x1a0c3248663032a)) (q (w 0xd1c33f86811102 0x10864ca84968767 0x21bc51980330a4d 0x19dc331842310da) (w 0x5e432186471102 0x20cc20d83d90666 0x13ac43488b715c6 0x208c1a383b30842))) (q (q (w 0x10542b687fb080a 0x204423b86590052 0x12bc26984d710c6 0x15bc5da884d1082) (w 0x15c42af89748067 0x2ed442684af0962 0x37418c821a82f3 0x1a0c1008b5901bb)) (q (w 0x19f4339863b0c0e 0x2232100c27b02c2 0x10bc41180eb169e 0x9ec1008481088e) (w 0x58401487fb10b6 0x1044411420187b2 0x1efc138812b01b2 0x2b8c0b088330402))))) (q (q (q (q (w 0x20442af8869116e 0x134c26b81b910c6 0x5e45da884d0ade 0x94439186590ada) (w 0xcc05580d30186 0x1e94420818f0316 0xce43384170e02 0x5e61e8843f0905)) (q (w 0x8a019c0330f11 0x158c4204023804e 0x113c1e58626804f 0x66c2f781128403) (w 0x9c01943b3809e 0x13c01881128067 0xce5d580328063 0x20c2208c4631791))) (q (q (w 0x21a220bcbd10602 0x108620b883315c6 0x108e5718bb50f0d 0x1ae434288ef107d) (w 0x4f4211884b165e 0x117c171880f0ada 0x27ba09ecae30842 0x15b2211c9971646)) (q (w 0x158c41f442b915a 0x1176571890108b7 0x2b8c4308b830f0d 0x11e4314874488f3) (w 0x2ed4425847b0842 0x2464410442195c6 0x108622e8ae30842 0x48c20a801f1449)))) (q (q (q (w 0x7e0b98a7b1672 0x108657184210f0d 0x208407d842306ed 0x2bdc5da88fd027a) (w 0x10843de856d0e8a 0x2082210cae308f6 0x23f43a28919027a 0x2b8c210890108f6)) (q (w 0x11ec2158ae30f0e 0x10862db8a6a827b 0xd5654583550015 0x1ab2211c55f0279) (w 0x2fda215c0f901ea 0x19cc0e7445d85ba 0x2f443d141cf9296 0x123e16e8b3c88f3))) (q (q (w 0x1e6a24bc5bb09a1 0x25ec5da879f039a 0xdb423c87a5009a 0x1ca2026c7a319ca) (w 0x5b45dc84a388b2 0x33941ec84790f4a 0x10b4570842a894b 0x1ae434287550682)) (q (w 0x1b943cc84a3165e 0x1e944488405094a 0x25ec3cf849908f2 0x1343ca8b090f1a) (w 0xb8c394404d8f46 0x1e8c584878d009a 0x1e6a026c4790f4a 0x98a026c04d176a)))))) (q (q (q (q (q (w 0x1343b5442b97e2 0x1e5c57187a2809b 0x1e642af804d809a 0x128e2e4856888f3) (w 0x165223cc4790f41 0x27c42ca44a58f56 0x14c02785da894f 0x12ce26e84828953)) (q (w 0x12ee22c815b0901 0x2e8a034c0691649 0x170c27944c5870a 0x144c23785de899b) (w 0x11e6514847889bb 0x92612480fd04e1 0x15b2065c0cb1619 0x28419644e18b9e))) (q (q (w 0xcb60f6842f132e 0x10e2217c4c5067d 0xc3a051c4130146 0x2aa4536443983be) (w 0x13ce2bc8aba89db 0x30ac18882df1851 0x2b0216fc16d14fa 0x84433a44f58b56)) (q (w 0x142e2b985a3150a 0x1014570832d1231 0x14561e58ad68a27 0x20228dc5ab0a15) (w 0x20604a809902e2 0x1d5228ec2dd16b9 0x2ba28fcc81134e 0x238c18540af816a)))) (q (q (q (w 0xa2c0f38cd2816b 0x1c4a145c1c103cf 0x14863ca86f10166 0x176a08dc4990235) (w 0x19ba06dc0db01c2 0x15643eb40e18662 0x149e2ac88608a4b 0x1c0a294c45f13c9)) (q (w 0x3dc4ed452f82b2 0x25e43f489fc8a67 0x158441045358482 0x14e612389288a6f) (w 0xdfa1d7c0c3075d 0x99a1bfc33907de 0x33120cfc265033e 0x3ec20742678b5e))) (q (q (w 0xebe06683ae87df 0x14221bdc40b06f5 0x9ec4e4440b89be 0xa3613c828c881f) (w 0x532100c3430401 0xba4156414d84f6 0xba607383b2855b 0x10821a1c27b06d5)) (q (w 0x156437f436b87f2 0x16dc2bc8b6a8767 0x108650184208a13 0x992005c00b01c1) (w 0x17042c642898512 0xb7405a8bba8a7b 0x157c3d9454182c2 0x14a617185288ad3))))) (q (q (q (q (w 0x49a2c2cb7d0e89 0x6640a782a5068a 0x5543b280e3072a 0x203c3a28c15162a) (w 0x118c23384af0e42 0x215c2b78a4511fa 0x1a14307863b0fee 0x18bc2c2804d0d72)) (q (w 0x2ed44258b2f0d7e 0x111c5c1886105ba 0x1344748820809b 0x212c59786bf0c5e) (w 0x9ec5c18bb510c2 0x13ba026c44705ba 0x105c43488211382 0x203a093cbb51096))) (q (q (w 0x2e0c430812711fa 0x1bfa093c78708f6 0x123c24e413d827a 0x13f402684290682) (w 0x2e0c430830110d2 0xa0c216404d880a 0x111c28f84130682 0x1d145ba8415065a)) (q (w 0x21a4202804d0f7a 0x22b45c188610602 0x212c257847b0ada 0x49c2b7883f176a) (w 0x5ec609404d8f0e 0x136026813c824f 0x4f60b4821d0a39 0x203a0b4c47718d1)))) (q (q (q (w 0x1d12141c84b039a 0x47c06c84299652 0x23f4407847718d2 0x212c0b38b6310c2) (w 0x20c418d8bb50fae 0x21922c2c721009a 0x1e1c2c28591943e 0x168e20388b08b2f)) (q (w 0x2084066801f0b2d 0x48a2cbc831173e 0x5a63c380cd02d2 0x33423b8c69023d) (w 0x1b6c59345af8f0e 0x16140b888fd101e 0x2e7c425882108a6 0x1e1c5108865176a))) (q (q (w 0x3343a285af01b2 0x5a60b481530b2e 0x32c22c2c35906f9 0xf74462459781d6) (w 0x16be1e5848087bb 0x275a2d8c0e50849 0x39c08841f183e2 0xe361c684f28223)) (q (w 0x13ce12280bb04ad 0x8e415e82bf0451 0xfe426384208453 0x108615e8478857f) (w 0xd040e38b7706f9 0x1a5424f8755032e 0x1cc26b83a10d0e 0xe8625884fd0eee)))))))) (q (q (q (q (q (q (q (w 0x2a022e7c0011441 0xcf400745d58186 0x5b455a433d86f6 0x158423c437b84f6) (w 0x176614386408baf 0x11e22edc46f148d 0x45c4dc42cf859e 0x17762af883a822f)) (q (w 0xc8a251c4a30ee9 0x1e0a114c2bd0452 0xe3215ec80b11fa 0x1344251432388da) (w 0x244215ec2bd0b92 0x4b62bc846d025a 0x1292251c46d1791 0x38c13f82eb08b2))) (q (q (w 0xaf4478885e894b 0x17be00088608bbf 0x17c607f80fd01c1 0xee01d803904e5) (w 0x3f44d7841106a9 0x17ee2ac880e8be7 0xa4c20c82cd0261 0x4c60a3854d086e)) (q (w 0x1bfa0a3c5cf1041 0x280c5aa416982d2 0x204a149c31d121e 0x440a42cd8002) (w 0x50e0a183108833 0x158421bc04d1061 0x2d9466183308c07 0x189617c89c68663)))) (q (q (q (w 0x2dc45b687490261 0x208429085bf0586 0x2aca098c0ab0f8e 0x226a290c47901a6) (w 0xc42314c0eb04f6 0x1abc31c858103c2 0x78615385ff0c0a 0x16063c88673167d)) (q (w 0x2ad20f4c3d903d1 0x257437f463185b6 0xbac0ab8a408c8b 0x2b84217415788b2) (w 0x1052328cb490a26 0x95c23c4653880e 0x1956063870484af 0x142a2c0c3d90b01))) (q (q (w 0x1543bb46578b52 0x198e165898c8cb3 0x1e1a337c0eb1555 0x2ed432646719882) (w 0x35401186088ceb 0x11dc33a867b949a 0x196632c8ae48ceb 0x12b419f859b0989)) (q (w 0x10140f680491692 0x2ed432c44ad800e 0x19d42b684ad0b37 0x13145e88ae4895b) (w 0xcfc5da859b03da 0x1c25685510826 0xd8c2cd44ad8cea 0x1dba1b1c4ad0cea))))) (q (q (q (q (w 0x2b9c1b144ad8ce2 0xd8e4db8479176a 0x17f2005c00f0015 0x5b4642459b9532) (w 0x44005465981d6 0x19c60718be28017 0x209233ac2971569 0x157c40a467f8abe)) (q (w 0x1a265cb86d68d03 0x11e2346cc9d08f1 0x10f4589468f81a6 0x4e408744498892) (w 0x18d434dc5fd0d33 0x301407383188d47 0x7d40ff83aa81cf 0x1ab62b1881483eb))) (q (q (w 0xbac357c2cb0975 0x1b261ec872708b2 0x209236dc2791111 0x2ba2372c56d0b7a) (w 0x2a1b1c363049a 0xa8c14843ed87da 0x150613d85408dd7 0x13237cc27b174d)) (q (w 0x1c1e47e8ae3128a 0x502385c21d13e5 0x157c02641418b7a 0x15ee061857a8e37) (w 0x1c961718939150d 0x1616005878f0b09 0x267a394cb890ef1 0x1dd41b1877d16fe)))) (q (q (q (w 0x15d405184148e7b 0xaee15d84788147 0x120a39fc46d187d 0x145c3c2448390e6) (w 0x1b8a28bcaf1121a 0x64405588f5111a 0x1d2e4868af28e93 0x11e23a7c8bf08f1)) (q (w 0x145c3c24761946a 0x2bba28bc789121a 0x2e7c514476b921a 0x3460688ba88f03) (w 0x137428d84f50e7d 0x1e2e3298ca48e7f 0x30fa1b5c4c706d5 0x2b6c202887f11b6))) (q (q (w 0x101457085f0898f 0xf7a3c6c5231686 0x1e243c6876d0362 0x2d0c22380d9098e) (w 0x1e141b181ed0efa 0x1dbc1a0819115da 0x12b400141b18ed6 0x38c375847901a6)) (q (w 0xbac055857d0322 0x2c1c37143df860a 0x1b8a1efc3df0dd7 0xf7c0ac81550caa) (w 0x1956522847887bf 0xf7e1ef874b0edd 0x1e242ac83010f09 0xa8c347474b87be)))))) (q (q (q (q (q (w 0xa8e3b7857d095a 0x2ac0c880e30005 0x1d2c3bc815f05b6 0xf7c28b82a30ede) (w 0x2de461f40038dd6 0xd8c3be43df8946 0x1e243c185cd09fa 0x145e1f98af88947)) (q (w 0xe1423d84750a25 0x10521c4caa10712 0x17363c38405160e 0xb4408382850ed9) (w 0x24343b781910616 0x1dd41ae84c6850b 0x19e44d189650f12 0xa1431a8639113e))) (q (q (w 0xcb438284470886 0x11e406a80d3168e 0x1734371816d0ac2 0x1e0c20284150546) (w 0xd8c3be87870712 0x3b2142c90d0ede 0x1dbc0c886370c02 0x17aa076c777121a)) (q (w 0x784483867d089e 0xb4c3a484490c0e 0x7dc083876d01d6 0x3b4185831105a2) (w 0x1b8c3828cab0886 0xa8c47a80d3168e 0x1dfc0c887710156 0x11e43bb890d0ede)))) (q (q (q (w 0x11e438789b481a7 0xe5414280d301db 0x34e3c385610f0e 0x1e1a062c0c508f1) (w 0x116453041e1960e 0x6443938a8705c6 0x7de48682a30ede 0x1db407f8b470bad)) (q (w 0xf7c3c387270006 0x1e1c20281f70f12 0xe0f086e301a6 0x3032069c87508f1) (w 0x1ddc3b7816d0322 0xc393890d0156 0x2464001c1e10dc6 0x7de122847883c3))) (q (q (w 0xc3c3856101d9 0x58405981dc8007 0x916162847881db 0x11e20c6c18d08f1) (w 0x96423c425584aa 0x336066847884b3 0x11e212ec25d08f1 0x33c23c428590ee)) (q (w 0x2fe05f8478819f 0x11e205dc0bb08f1 0x32423c40c38186 0x35606a84788193) (w 0x11e20c7c18f08f1 0x94423c42418482 0x90e121847884a3 0x11e2162c8a908f1))))) (q (q (q (q (w 0xb2423c425384a6 0xb1e16384788593 0x11e2188c8b108f1 0x25b423c43899196) (w 0xace1598478872b 0x11e21efc95b08f1 0x25e423c45cd9342 0x17ae4ab84788baf)) (q (w 0x11e2375c9e108f1 0x236423c470f93c6 0x1d2e52584788e93 0x11e23b5ca8308f1) (w 0x138c23c447788ee 0x1e365a3847889c7 0x11e23c7caa308f1 0x41c23c47939242))) (q (q (w 0x1e564ee8478820f 0x11e23cbcac508f1 0x2e7c23c4799922a 0x1e765c384788f37) (w 0x11e23cfc8a708f1 0x2ef423c47a1965a 0xc6e18d84788f47 0x11e23d2cb1d08f1)) (q (w 0x27a423c47ab949e 0x1f0657f84788f6f 0x11e23e1c97108f1 0x315c23c408f811e) (w 0x1f8e63184788fc3 0x11e203fc07f08f1 0x244c23c47f793a6 0x5260a484788ff3)))) (q (q (q (w 0x11e23fdcc3108f1 0x31c423c48099492 0xbbe17784789053 0x11e202bc24d00ad) (w 0x2da423c425b84b6 0xae615c84789073 0xbc2422cc5508f1 0x93448d42f1849a)) (q (w 0xcbe197847890ab 0x11e2201c40308f1 0xf4c23c48579216 0x14d629a847887a7) (w 0x11e21d7c3af08f1 0x182423c45a38b46 0x217661784788c13 0x11e2098c24d0261))) (q (q (w 0x8a423c416982d2 0x9361f084788453 0x11e208bc11708f1 0x13cc23c43e18baa) (w 0x175633d847889e7 0xd4223cc57b08f1 0xc14098435189fa 0x15ee571804c8263)) (q (w 0x19ee2bd8ce710c9 0x1c1c4ac486d97ba 0x19ee33d836d10da 0x129a1f1c3e307d9) (w 0x219a1f6c2e3043a 0x114c22f882f11ca 0x21b6228881a894f 0x10540508b8b055d))))))) (q (q (q (q (q (q (w 0xf0c234840516ea 0xf0e202887e855f 0x338a437c0ad1981 0x3041c34873913e) (w 0x2e6c2f940c196ca 0x2a4c5ba80d6870f 0x2d0a06bc387080a 0xd542164387957a)) (q (w 0x40619e81010822 0xd7445289d9001d 0x35c20281008be7 0x104400840d79736) (w 0x465cd80a1114a 0x35a050c55907c1 0x3e42f940118022 0x305c05e84130656))) (q (q (w 0x1bf205ecb9b080a 0x2f400840d797fa 0x1f4a008c405082a 0x11b42cf40bd8bbe) (w 0x114c46941018af2 0x2e545a4441181de 0x14f6008853d16ea 0x15e622c82eb17ed)) (q (w 0x47409080b900b1 0x2e622f84ee80b3 0xc2c5db828903a1 0x48616e863b0c5e) (w 0x2052144c27b0521 0x1d5a148c81f0846 0x5bc1d5442385ba 0x36402c43ab843a)))) (q (q (q (w 0xa7c389812102e2 0x2cc45f782c10d7e 0xeac367873502be 0x206413b84230332) (w 0x13f416e82911026 0x207425c8bd11046 0xd8c40b882112f6 0xe140444059903e)) (q (w 0x105404683bd080e 0x4240d180870426 0x19c08f81d30446 0xbf40c380cd08ee) (w 0x11dc41480670246 0xd8c02c868d019a 0x25ec12f87c70522 0x207c340882117a2))) (q (q (w 0x1ffc1d0881480b3 0x2f4440e882300b2 0x205c340882112f6 0x1663e3881f06c6) (w 0x32412683ef1211 0xfbc29a40678482 0x1ebc35680670e92 0x2c24410406780b2)) (q (w 0x1ddc40f80670d02 0x2362f5839480cf 0x1eba084c43d1291 0xe9a090c9890cde) (w 0x2f9a126c409080e 0x19bc4aa4291859a 0xb3617b85a0853f 0x31221d0c5f101a5))))) (q (q (q (q (w 0x2afa1d3c5730b3a 0x30fa1d5c4fd02ce 0x1d8a1dec49118fa 0x1e343f8864d10aa) (w 0xd8c20a8b7501a2 0x3465768785080a 0x131c2d481ad06a9 0x2bb43c288db092e)) (q (w 0x147c3bd43ef880a 0xfbc3c484590847 0x443c187790362 0xd8c3be80d1092e) (w 0x2bb43c2890d0ede 0x6c421140d18e4e 0x125c1f787830f12 0x24343b783630efa))) (q (q (w 0x3445c584470e4e 0x6c62028aed0f0a 0x3e43b686c90dc5 0xd043bc842d168a) (w 0x1dec26d851f0e9a 0x1dbc1b1877d0f06 0x2e2c2238727121a 0x1014576878501a2)) (q (w 0x1e1459081b10eea 0x136c46640d195da 0x6c406887890e7e 0x346576878506c6) (w 0x1de40d8c3010f11 0x2bb43c280d103c2 0x18ec4cd83bc87df 0x136c15186bf0b8e)))) (q (q (q (w 0xb8c23184150b2a 0x64428984470e4e 0x1e1c202890d0ede 0x3440f087790022) (w 0x2bb43c2836307de 0x34657687850ade 0x23120f0c5c70ad9 0x2cec1f4834712fe)) (q (w 0x2ecc1f18c3f0eea 0x16f40a084890792 0x1e141b1877d0322 0x3443bb80e515da) (w 0x25fc1ee41418e4e 0x6c21dec1910d8e 0xef40bb84ad0e4a 0x6443ba8b3b068e))) (q (q (w 0x24343b783630efa 0x3940a98aed0f0a 0x5de3c180d10eee 0x122439285b30f11) (w 0x6441e083fb095a 0x24343b783630efa 0xe341f184888363 0x26fc49987890b66)) (q (w 0x1e0c0a081770362 0x24343b783630322 0x2bb43c280d10eee 0x1ca20a0c1530e4e) (w 0x25fc39e88c5095e 0x1dd41e483ff068e 0x5042e38b570912 0xd8c3be819101ca)))))) (q (q (q (q (q (w 0x3443bb890d0ede 0x1c9c576878508f6 0x117c1f6414182a6 0x16cc2e387890f06) (w 0x1b1c38282a10ada 0x1b8c0bd8b3702e6 0x24343b781530282 0x2bb43c280d10eee)) (q (w 0xfd43c541418e4e 0x14a418589bf0546 0x1afc31d82e30322 0x1e1c0688777133a) (w 0x2bb43c2890d0ede 0x1dec4778c4c82e7 0x1ae4342817302ba 0x128c3c48783133a))) (q (q (w 0x12342de85b30b8e 0xd8c3be81410916 0x3443bb890d0ede 0x5063938aed0f0a) (w 0x2d64ce82e30169 0x5043bc86570005 0x4ea0b9caed0f0a 0x141209dc5bb092e)) (q (w 0xa9414d8c05042e 0x12041e7864b19aa 0x206c0b386350ce6 0x1e0c1d58441087a) (w 0x1dc40c8877f0276 0x3443bb83630efa 0x1e14486876f0006 0x1de4068898f15da)))) (q (q (q (w 0x4ee0b987890282 0x1c143bd85630d19 0x5043bc80030276 0x2c0a001caed0f0a) (w 0x163c239413b95da 0xe09d800301a2 0x1e140018bd10f11 0xe3bd8aeb15da)) (q (w 0x3461718a610eb1 0x1fb209dc3cd0a55 0x2409741418872 0x31741e2800e8013) (w 0xae411c832b16ae 0x15d416283390006 0x108423b8799130e 0x156c20c400f8b8a))) (q (q (w 0x1c1c4af800e825f 0xa007c00306da 0x5de10981738442 0x6464068193103d) (w 0x1d4a0c9cae31079 0x2b8c5fc41b188c6 0x1fda110c55d0427 0x5f6110817d019a)) (q (w 0x163400784f1056d 0x8843cc854d0842 0x129c52e42a38b8a 0x1bf43a18d05021a) (w 0xefa14fc001053e 0x1bc413f8be10242 0xcc168829f103e 0x52412a831d0156))))) (q (q (q (q (w 0x13e40a9817f15c6 0x5f4007825f00fe 0x15dc2a7842111ca 0xa8c2e282210f32) (w 0xcf4195400f8006 0x2d245ba8a9108ee 0x17143cc854d001e 0x1bf2007c2210842)) (q (w 0x153418886f10002 0x1f203fcae30b12 0x1be428e8a63009e 0x18d435f86290226) (w 0x18b4442862f0c0a 0x9ec075825f0f52 0x526132816105ba 0x219c38f827b05ba))) (q (q (w 0x407588530faa 0x6cc40a417d8f56 0x3c472817d02ff 0xc4203fc07f15c6) (w 0x1c7a0bec7fb0aaa 0x9ec16e868d0292 0x214c3ea886701d6 0x5f40bf80010dfa)) (q (w 0x3c03f85bd0b5a 0x5263b282b480ff 0x335a0becae310bd 0x18d413d8ae3110a) (w 0x417082970292 0x2b8c3ea414980fe 0x3c00081490443 0x156c02c41498386)))) (q (q (q (w 0x1660078149102a 0x2b8c36c88ff024d 0x70e0b28001024f 0x1fc14b8b810569) (w 0x219a097c12f00b2 0x2bf457180cd19ce 0xb6c18686351102 0x182420a427f84fa)) (q (w 0x5f410e827e853f 0x2b3444c417d84fa 0x63c0be85c10836 0xad41b68127053e) (w 0x70c097827d019a 0x1fc0a48059052e 0x4be0008298824f 0x4bc09381ef0441))) (q (q (w 0x3c03f82c900b2 0x1fe075889480b3 0x1642ae821300b1 0x1624548854a80b3) (w 0x117c28f4127930e 0x52602c8002825f 0x8c20d87730a69 0x1d520bec85d019a)) (q (w 0x1bc02a41c38eba 0x17c43f4405580da 0xbbc1ca8761031a 0x41d9406f8482) (w 0x9043fc826c8427 0x9fe2af86fe8443 0x2ffa145c28b04d9 0x1bd413f86f51612))))))))) (q (q (q (q (q (q (q (q (w 0xa660e686fa84ff 0xa14fc7e30005 0x1b400141a98352 0xad60a487fe8547) (w 0x3194029823109d9 0x181433c8115021e 0xb164bd87768573 0xb86007800d0f5d)) (q (w 0xbbe00184d71199 0xb1417081ad08e1 0xec178430b8b52 0x277c4d580a901c2) (w 0x1f1c16d87af169a 0x81c10687350616 0x248c2d08aad03a6 0x19c1b182d106a6))) (q (q (w 0x15cc00182c50aca 0x2b8c238403b8b52 0x16a45568923035a 0x19d44bb40a9858a) (w 0x1cd40ac82810076 0x159403386f10242 0x15cc0548c490f5e 0x19bc36d41d38b52)) (q (w 0xec37882670f5e 0xc098813f02a6 0x1f1c162856500ce 0xee177857d03a6) (w 0x1f1c01d830b1575 0x15cc162836303a6 0x33ac3fe403b8b52 0x2a442281d705ea)))) (q (q (q (w 0xec3cb87af00b2 0x15cc2d482ef0ffe 0x1f1a01dc003058a 0xa5c210819d0df2) (w 0x13a4327858d0c26 0x14ac158834b179e 0x1a1434a8755093e 0x1aec22584550c76)) (q (w 0x164c5dc86bf0d72 0x204c38983d902c6 0x1f7c40c8ae30d1a 0x13f42b280670de2) (w 0xb1440e803b1046 0x12bc1688363102e 0x15ac26b87ff102a 0x6e404640598006))) (q (q (w 0x15ac120826d0342 0x10842a087c6811b 0x2343d784fd052e 0x1c4c01d882300b2) (w 0x20741b188170d1a 0x19c3788003058a 0x2c042c940a98aca 0x208c27e858d09d2)) (q (w 0x2b8c40983d90076 0xc45987ff0972 0xb1440e8363102e 0xc8418e41318152) (w 0x2a409882dd0f8e 0x208c02c808d0f5e 0x1cd202cc0030076 0x28cc1a8408d85c6))))) (q (q (q (q (w 0x18542f3863d086a 0x7f41da819d0c22 0xac406c814f02a2 0x1a1434a867904e2) (w 0x1af40cb80350c1e 0x2fdc35f86b90d76 0x1cd45ed8b310a3e 0x1ebc12088150962)) (q (w 0x207427e87df1032 0x1bc40b68363102e 0x208c046856500ce 0x13f40c48264806b) (w 0x2341b18817103a 0x204c01a827b1046 0x1bc4162803b0b7a 0x16fc3e3856500ce))) (q (q (w 0xd412f812100b2 0xb142b280670de2 0x204c2df87c70076 0xa01ac0590b7a) (w 0x1ab401a403b91fa 0x2362648002806b 0xa054c4d50005 0xf45a141318636)) (q (w 0x4fe0c78002807b 0xa0c4c1c90005 0x17400141b9831a 0x6ae0d5800280bb) (w 0x72605d81f704b1 0x8a20e9c97d0d11 0x3e435841d78b86 0x90c14a40f581ea)))) (q (q (q (w 0x7060e0800281f3 0x95a0d2c1a50005 0x7407041f78a9e 0xa00ecb390246) (w 0x1584098408f811e 0x16d40268650840f 0x83601d8b09080a 0x734114c03b101d)) (q (w 0x19c2e4886104cf 0x10dc1b1884b0aca 0x15b410685b510d2 0xa103c2071612) (w 0x31c00f420d89ae 0x7160e28002803f 0x2d0a14ac9430005 0x28c1aa42c59222))) (q (q (w 0x28e1ae84051736 0xa2a177c4c11029 0x1d8400d85eb0342 0x63e0c782410e92) (w 0x90413681a10565 0x1e403180928517 0x3dc079820b0e62 0xbdc145869704da)) (q (w 0x95c2eb85350566 0x90438186c5018a 0x59c0af816f0e5e 0x7aa03cc30502a6) (w 0x29c07c4093848a 0xa140fb81d90d3a 0x34c14581a10126 0x1b7c3f087f90442)))))) (q (q (q (q (q (w 0x8b40c683908127 0x69c02d826d05ee 0x57436080030126 0x54c12086e102aa) (w 0x9040c6879c8127 0x8ec0208586814f 0x1b407086ab0716 0x1b606487488083)) (q (w 0x1bac13680f30082 0x1e412080a705ee 0x1cc2020c0930806 0x14d203cc6b502ba) (w 0x1b403c80f30176 0x24c0208403060a 0x1dcc53d40418006 0x45c07980f70026))) (q (q (w 0x1e6473812300db 0x1a3c3c781a10441 0x58438182410006 0x1e3a020c04102b2) (w 0x24e02082410c4a 0x29e0b081550dc1 0x29e053852f0dbd 0x29c0a9815500f1)) (q (w 0x1e9436240798126 0x54c381873102ca 0x14cc0798079014e 0x1041208093014e) (w 0x1cdc0ac86f280f3 0x57c38140938e5e 0x1c5437940bb82ce 0x1e414f40f99956)))) (q (q (q (w 0x18c36240418082 0x1e6381873102ca 0x57400980630d85 0x48c079807902aa) (w 0x3340a9811d1672 0x4c062811c8027 0x4c099806d02a6 0x54c00980c50246)) (q (w 0x18e09580028027 0x4c10986550de1 0x1a343a2406d82b2 0x18e120806280f3) (w 0x1b6036855900f1 0x1bf203cc0130125 0x95a062c74302b2 0x1ce208bc2410d1e))) (q (q (w 0xb2402681658abe 0x1e40628159022e 0x1bda08bc01300da 0x1d2205cc3630172) (w 0x1bc407f85f10fc2 0x1c1c5c186fb0172 0x45c37087010006 0x4cc0098041018a)) (q (w 0xa05cc07900da 0x69c00140c58e92 0x1f0c13887e101ff 0x4cc00980410482) (w 0x3fc07041178172 0x1e5205fc0bf019e 0x1f0c13880bf1706 0x1e402083050482))))) (q (q (q (q (w 0x45c0ac87430172 0x58437e404180da 0x104053406d8e3e 0x6e41ca40138026) (w 0x1e625e87388083 0xc0c785f10fc5 0x34c1688af4814f 0x1bc0c787470be2)) (q (w 0x29c39d80030a46 0xa1c03c85670d3e 0x17c43b1406f8a46 0x4ac0c7832f11fa) (w 0x1bc3a183630006 0x1be3a285230482 0x1cdc619803b0e65 0x1e5c571873b0e8e))) (q (q (w 0x1cd4000874306c6 0x1be3a2801300de 0x63424a824b03b1 0x1c3c3f185eb072a) (w 0x63c39880fd081a 0x439a80030256 0x1bc3a08b210e86 0x1fd2037c2410e8a)) (q (w 0x43d740798b82 0x11b4237800a814f 0x2fe6218cec8173 0xf8a067c4d30005) (w 0x12c466640d387f2 0x4ae0988534822f 0x19c2099c241191d 0x5645af416f84f6)))) (q (q (q (w 0x63616e837a82b3 0x5f20aec15d0e15 0x7ec0fa417d8262 0x69e1158002831f) (w 0xa0f5c22f0005 0x8e400141f5846e 0x82e267800283f7 0xa109c23b0005)) (q (w 0x88c0014221844a 0x6f60de80028447 0xa0ddc1bb0005 0x1cc001407180e2) (w 0x196032800280e7 0xa02dc05b0005 0x684001406180c2 0x68e0d180028343))) (q (q (w 0xa035c06b0005 0x6dc00141bf837e 0xe0e38002836f 0xa0e3c43b0899) (w 0x9043fd422583f6 0x8b6067856e8457 0x2dea117c6b101c2 0x81c3e6423788b2)) (q (w 0x76211cc3630dee 0xdf211dc1eb0442 0x16c2122c0730152 0x92e406881f068e) (w 0x2120d8c4670361 0x13fc09d402f805e 0x26c01b80968277 0x25e00086fe806f))))))) (q (q (q (q (q (q (w 0x9c41688553083d 0x6a432e80d904e6 0x2b6a04dc89f1102 0x2282096cb65025a) (w 0x15c2142c0f701e6 0x2c44117428b841a 0x12aa14fc5550812 0x2172159c35f0356)) (q (w 0xa8c0c342f1827e 0x105a17ac11f023a 0xc2e41788250abe 0x4ba186c2f30741) (w 0x4fc12e412f868e 0xa7c20a40c98192 0x84c04c429f819a 0xf601c803c8637))) (q (q (w 0x1cdc097830b1065 0x20942b780cf105a 0x1f241b188270aca 0x712067c801040e) (w 0xa097c189036a 0x6d613982710a72 0x9cc185c1a103b1 0xc863f482f7048e)) (q (w 0x33a0f5c1eb0311 0x3cc11740cf8076 0x107414840f381ee 0xa117c0cf105e) (w 0x2282148c1a9011a 0x17406581bf0392 0x13bc22f8736837f 0x195a197c8330657)))) (q (q (q (w 0xcf62b985a919d6 0x2004197841d1642 0x209c590803b105a 0x6d40e2432f86c6) (w 0xf4c149826c836b 0x288a149c2f30482 0xf9c67842f388ce 0xf1c63e8cf08697)) (q (w 0x119467843518922 0xd4e4de848d08d6 0xd3e02e80cb069d 0x201a1bdc34106b5) (w 0xb1c020407b80f6 0xe2e11788128083 0xe0a1c6c28717f9 0xb7e16f83919966))) (q (q (w 0xf5a0f1c1df03c5 0x12721d0c2db01c6 0x1f441cd89070762 0xb642d384fb0a56) (w 0x97c3d482d105a6 0x33c21d5c433088e 0x4c37343b19582 0x23c14943b582da)) (q (w 0x10fc2bf83168527 0x16e414943178876 0xef61e78ad68527 0x17aa1dfc21d0a61) (w 0x17c413687610342 0x90402087e905ee 0x7ae0dc81ea8783 0xc921e3c5730f25))))) (q (q (q (q (w 0x79c0e043cd84fa 0xe2c37941e784d6 0x2b040808cf084d7 0x952080c4dd0b56) (w 0x694001438b8486 0xec21e9c08d0442 0xe42193c5b7064e 0xb542198457087e)) (q (w 0xda458c84b30d42 0xb560af83d90986 0x1ba21b4c0931631 0xf1a1d8c72d02b6) (w 0x10fc52b43c78b5a 0x1f2c09886f487bb 0xf9e2ac816887c7 0x2e6c05c80a303d9))) (q (q (w 0x29cc27d882a8147 0x15f416880f10b4e 0x2e622384330ae6 0x36c218837b0c9d) (w 0x2e344cc40db81b2 0x75406d810f0156 0x13a429584fb0b4e 0x2e41cb8297005a)) (q (w 0x1ea42b2872b0a2a 0x10cc20e80250ae6 0x19e432486a90c0e 0x13c35286950d4e) (w 0x2c64223820300a6 0xf643d385d9080a 0x19aa06dc7b10f72 0x13ec295839b068a)))) (q (q (q (w 0xed406d80be81e3 0x1e9c3d686e7071a 0x12dc3c087b90f62 0x126c13140db8aba) (w 0x74630d81d106b6 0x14ac0e88a3f0799 0x85c01684e90276 0x1fb40a0830f052e)) (q (w 0x2c6425984330756 0x18ec2b9857d0aca 0x1a7c34186a90c5e 0x1a5435386790c92) (w 0xb61ec85670d4a 0xe3437d86f70126 0x184c118819e8277 0x169c27d87d10c32))) (q (q (w 0x67e16882d305b2 0x178410b842b0c39 0x290c1cb8c2b0282 0x80c0278053033e) (w 0x15cc20283d9005a 0x1a54354862f0c76 0x67e0b685670d4a 0x18bc0e8c75f0e81)) (q (w 0x67c25b85670d52 0x36c2ae87a90276 0x1a5403d85650ba6 0x1e041c685670d4a) (w 0xe84399413b896e 0x159c354862f03ab 0x7560ea86ee84c7 0x15942e980db0276)))))) (q (q (q (q (q (w 0xe342b386a90c5e 0x1bea09dc4b70f02 0xf640ea41d183a2 0x111c049848103a2) (w 0x15942e980db0276 0x1a9c33c86a90c5e 0x12dc3c0838d0ace 0x7563af87368277)) (q (w 0x18bc09d835b8de6 0x1e041c685670d52 0x15942e980db096e 0x290c63280048277) (w 0x145408780b914e6 0x10cc1ec857d01c6 0x13c029872d12ca 0x101458c84470406))) (q (q (w 0x174c06d855d0f52 0x1f141ec87cf0aca 0x181c31787c90fa6 0x1a5435386790d52) (w 0x1ba411f85670d4a 0x2dcc25b87810276 0x1e0409d87c90dd2 0x1eac655802c8173)) (q (w 0x1ec05c87a90aba 0xe342b386a50d2a 0x1b9c37b86fb096e 0xccc3b5402d8f02) (w 0x194070413b958e 0xb41d9406580b6 0x78c18b402d8f02 0x2b1c33582d514fa)))) (q (q (q (w 0x1c242ae876b0666 0x36c3de81790886 0x1ea420e858f0f6a 0x19e432486a90c76) (w 0x1a9434a807b0d4e 0xf6458c80bf0866 0x1e041c6856702da 0x1c0a06dc02d096e)) (q (w 0x5e4221866b0276 0x19e4324841d0e8a 0x3c42d240e18866 0x111c219858f05a2) (w 0xa741c0844481e3 0x19b430c821b08c2 0x12a42f082170cce 0x290c1cb8c2b0282))) (q (q (w 0x5b458c84330b1e 0x18ec3af8053009e 0x4ee2b386a90c5e 0x4ec07885591095) (w 0x36c3af855d033e 0xf6458c84470406 0x1ea4202841d017e 0x1a0c354862f0172)) (q (w 0x1a9434a807b0d3e 0x12dc3c0838d0ace 0x1ee2016c02d02da 0x18bc01680bf83a2) (w 0x1e041c685670d52 0x98c3d6402d896e 0xe3401686ef096e 0xd6c3d8402d8f02))))) (q (q (q (q (w 0x159c354862f005a 0xb625b8781071a 0x2c64223850b0a49 0x1f243e287d30172) (w 0x1e0401686e9047e 0xb43e486e916e6 0x71c16f402d8f02 0x2e6c00540b994fa)) (q (w 0x28c06dc5d30646 0xb62b2802d0786 0x1bba078c55d0781 0xc5a09dc6fb06d2) (w 0x1a94153829d0d2a 0x19041ec84b305aa 0x1bbc04986e10dfe 0x3c41c686fb0dee))) (q (q (w 0x107412f80251816 0x50601681af096e 0xf407f84d90369 0x5e62b2837701f6) (w 0x111c0bc838d0275 0x5e4379802d0282 0x3c4016413b805a 0x14fc05085d68283)) (q (w 0x174c2ae824100c6 0x28601685650282 0x203a0cfca7d05bd 0xf3c3ed87330172) (w 0x111c2408bed1632 0x284078852702da 0x18ec20e825f004a 0x159c35386790d52)))) (q (q (q (w 0x12dc0168179071a 0x3c45f340a18276 0x1492016c0a1005a 0x36a016c02d0282) (w 0xb405183c30aca 0x28606285f0805b 0xc3205cc55d07cd 0x316120808f0ec2)) (q (w 0x36e31781d50f61 0xef43de83dd033d 0x2c6421980e10742 0x18ec3d4858f1466) (w 0x1a9c33c86a90c5e 0x1ec2fd80bf0ace 0x18bc085809301b6 0x159c35286950d52))) (q (q (w 0x2fe06e834280f7 0x1f0445080d50141 0x2860d480630492 0xd5206dc7a303d9) (w 0x2d9409689111256 0x10145c580da81bb 0x4fc32d40db8aba 0x9041f0853504b2)) (q (w 0x2c643dc40e180c6 0x1cac3d384f502be 0x11a422387b10f7a 0x36c237846d19e2) (w 0x4b658c874081e3 0x1b84374836f0df5 0x8fc5fe413b8de6 0xe8c43887ec827f)))))))) (q (q (q (q (q (q (q (w 0x43c055899917c2 0x15cc07182db110e 0x11bc2368cf109ea 0x4b439b414181b6) (w 0x11a422380930282 0x11b467884f506da 0x2c62096c0db08de 0x4b45ec87d30762)) (q (w 0x1e6c09f80f10276 0x111c2c784f50e9e 0x11bc2368cf108d2 0x3c62ae8a2101b6) (w 0x11b467884f50781 0x312096c0db08de 0x3c409680e10526 0xb2062c5590aba))) (q (q (w 0xb606d84690142 0x286054807306fd 0x15743cd88db0ddd 0x11bc2368cf1080a) (w 0x17ea070c0c501b6 0xe1a078cbe109ea 0x37447580c107e2 0x1ccc38186c50672)) (q (w 0x33c40b1816b02b6 0x1eb2060c46f08da 0xb4143807b0282 0x3042ae84690f8a) (w 0x36c062873301c2 0xb43a785fa805b 0x2882016c0c50aba 0x11b4678802d09ea)))) (q (q (q (w 0x33c2016c0db08de 0x36c237846d01e2 0x101446d802d018a 0x36c237846d19e2) (w 0x3145cd8800805b 0xb4237846d19e2 0x92016c0db08d2 0xc2a012c4df1776)) (q (w 0x9bc13981db048e 0x18ec2f681dc80f7 0xf2c2838bb88183 0x13d42ed40c588aa) (w 0x22ac26240db8a36 0x2d2419f847b0746 0xec202851315c2 0x27c03b40dd97f2))) (q (q (w 0x72c08783190bea 0x18ec303860b0182 0x2ac433e804f00a6 0x2cc27381670902) (w 0x14e1ec82810542 0x1de42484b11079 0x18c204fc03b085d 0x158422d40c181c6)) (q (w 0x30614080c081c3 0x214206ec0dd01c1 0x1b9203dc2d100f6 0x37430180dd0ac6) (w 0x3c635b89a281bb 0x4b61f483f519e1 0x124c24683f30361 0xbcc678413b8b82))))) (q (q (q (q (w 0x4fe2e0851704ea 0x27a06ec0dd17f1 0x10142898b4915c2 0x8c4089409f8b1e) (w 0x341417241418952 0x1eea0adc80d0db2 0x317a0b5c00f001a 0x89411a81a105da)) (q (w 0x7ec05483fd00e2 0x11fc63283b682f3 0x18e433e80ed1786 0x17fc30286070c46) (w 0x20d2076c2a102da 0x1c620cfc4b9097e 0x70a0d7c73b0582 0x33e20dac451069a))) (q (q (w 0x1f920e3c16d0502 0x29b20e5c8970156 0x29408a84a90626 0x2cc0b6828108a2) (w 0x46a052c33501be 0x1984313868707a2 0x64410083470892 0x46e40f87f3101a)) (q (w 0xa0e8c1a703b1 0x32320eac37d1586 0x55405a41db8a32 0x21940b587d4816b) (w 0x1c8c0e6871083bb 0x1bba0f1c71d0e32 0x7b60e6839d1a06 0x1b7436881cd0d99)))) (q (q (q (w 0x80636786d70daa 0x80e37d81cd0ddd 0x86e072893b0975 0xd8c423873b07b2) (w 0x13c30984a0844b 0x1a1c339810d14da 0x199433088810c0e 0x213c3a0887d01ca)) (q (w 0x8940e683470fde 0x97c4a3804f8166 0x80e10186f6821b 0xc52086c363021a) (w 0x1ea118c74701ca 0x110407688d70632 0x1fac421884700a6 0x14e14082a106c6))) (q (q (w 0x7343f7884f0149 0x3a406f80d900a6 0x2162029c451038e 0x93c08a8a3b002e) (w 0x206c31185fd0ce6 0x2cc15080f1129a 0x11440e380df0502 0x1f6c40388051016)) (q (w 0x11c101836300a6 0xa0c430401786c6 0x14dc5fc83630ac2 0x6ba029c8b901ba) (w 0x89402b407b839a 0x37401a8451039a 0x9e403f405797f2 0x15ac257804e80ff)))))) (q (q (q (q (q (w 0x2943e985bf00fe 0x213c37d89d10166 0xd8c02b88470fde 0x2fe406e803508a2) (w 0x58c14c8bd6809f 0x37401a81e3009e 0xa32027cbf906c6 0x58c0f687ad0bfa)) (q (w 0x12bc08640578dde 0x58c22885bf0ad6 0x201440580570dde 0x58c02b801706c6) (w 0x13c402880b0dde 0xd8c06e803503c6 0x2f6c118401797f2 0x218c4088163009f))) (q (q (w 0x78c00b8701109a 0x2fe406e803506c6 0x20cc1958826802f 0xd400b882d1002) (w 0x5e5fc836301ba 0x2fe400b860300a6 0x2fe41b1807a802f 0xb043a080dd00ce)) (q (w 0x2fe41038363008e 0x78c01380dd00ce 0x3740338bf906c6 0x14e02387d8804f) (w 0x9c40882c10e65 0x19c0f1820700a6 0x8bc5fc836301ba 0x5e06e801700ce)))) (q (q (q (w 0x9e18a84470cad 0x38400b8bd117f1 0x1f641038700802f 0x1ee01d8bf880af) (w 0x15845fc857b002e 0x19e03386f0802f 0x1fe3e982070df5 0x2082052c5cb0515)) (q (w 0x86c39d4035806a 0xf6411e884d08a2 0x201442582390f9a 0x2ce01a8363104e) (w 0xc7c277845f129d 0x73421b88ad0586 0x74c46440df806a 0x16fc18f815302ea))) (q (q (w 0x200440784510586 0x13a06fc03501be 0x2044161831f02a6 0x20cc4348057116e) (w 0x15e059803501be 0xd8c02b80530f91 0x22d42b64053806a 0x3745fc801700a6)) (q (w 0x189a029cbf90076 0x1d040a981d301ca 0x16fc161831f044e 0x8f42bb886308a2) (w 0xdb41a385bf16e2 0x20b43e9807f10c2 0xd8c0298847017a 0x3745fc8035002e))))) (q (q (q (q (w 0x15e01d880480a7 0x20141ec86cb0e75 0x212c5e8884d0076 0x10a03fc363104e) (w 0x10e03f832f039a 0x1604059c0270e8d 0x5b4021828101d6 0x37401a805300fe)) (q (w 0x48401340bd97f2 0x10c03f80bd0f7e 0x5b406e8bf9006a 0x30439940bd80a6) (w 0x20443d68977052e 0x2fe401a8043017a 0x2f6029816d01ba 0x1fc0b68043009d))) (q (q (w 0x2fe406e803500a6 0x9c06c8320809f 0x1fc02785a90fba 0x14c0b680dd006a) (w 0x2042013cbf9017a 0x14c0218027067a 0xcbc5fc80dd006a 0x9e06e8bf9006a)) (q (w 0x10a2021c5810e89 0xd4029807f02da 0x9c21b880f01ba 0x3943a2404f97f2) (w 0x2fe406e8035009e 0xf946784027804e 0x9e03d8026809f 0xc2203dc6570e8d)))) (q (q (q (w 0x1a54455826509d2 0x199433087470c5e 0x1ec2238315084a 0x12e41a382770b02) (w 0x2ca05ec3d9039a 0x1caa059c1cd1652 0x1a4c29584fb059a 0x22ac5a587dd09d2)) (q (w 0x57c3a385730b52 0x7341ec80bd0166 0x32a2059c3470972 0x1ccc10083bf0d66) (w 0x15bc0b884fd095e 0xd3c5e881231022 0xd8c3778cc3018e 0x2fe400b803500fe))) (q (q (w 0x14c06e802704d6 0x24c063811c817b 0x111c229807a8127 0x3061ec814a80f7) (w 0x1ec06081530125 0x1ee0e680b301b2 0x1fc03d803b0179 0x9ac5fc8017006a)) (q (w 0x1ee02980dd004e 0x114c01d80c1101d 0x9ac03d874502be 0x2fe401a807f004e) (w 0x72a013c05301ba 0x218c4ba8657088e 0xd8c4238b6101d6 0x1ee0b6828110c2))))))) (q (q (q (q (w 0x2bc34386110941 0x10941a483710cc2 0x114444a887b0c4e 0x5b440582810fde) (w 0x225c67e8a5a80ff 0x111c1d38b8d0342 0x195c45587dd18fe 0x1fc43189750ae6)) (q (w 0x5b41408363108e 0x218403d87b90076 0x1ec072874080f7 0xd8c423803b13a2) (w 0xd4029882d002e 0x1ee5fc802701ba 0x1d040b881d30d95 0x31c1a7803b0246))) (q (q (w 0x31c66187e512ea 0x20b4430807b0df6 0x2fe400b8053004e 0x5c2bd8bf8802f) (w 0x1ac03088a0802f 0x5e2b08016804f 0x2fe2029c3f719e1 0x18ca00bc017045a)) (q (w 0xd1c4698503032e 0x1ee5d688a080d7 0xae203fc03b0ddd 0x157400b409382c6) (w 0x97c3d48092802f 0x2be17087c68127 0x2082059c1a104d9 0x5cc0e840af815e)))) (q (q (q (w 0x15242bb823a817b 0x2dd4566839f15f6 0xdb417785c11692 0xb441940c1895e) (w 0x12a453640c79026 0x37e1f9834a81bb 0x1ef2070c0011061 0x7bc3eb40a7814e)) (q (w 0x2a9c2d7864a81d3 0x3b60b38c650556 0x36412800d107d 0x2052057c0af1025) (w 0x13a016c841005a 0x4057404f87e2 0x3c62ad802c815f 0x2f2c502833b1141))) (w 0x602086c0a9004e 0x33c41a982131256 0xafc1b5810d0802 0x43605485090b6e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979533911),(1,127555161342088),(2,19949194611137382822494212),(4,100065759912069),(5,131956026753228),(6,869295341718765664),(7,139103321989175),(8,15101255881),(9,100609676443681),(10,10330428900450345598981),(11,53),(12,124521868339641412000743429),(14,8855180337290299998354),(15,15100780697),(16,108313439338637),(17,1351813),(18,1720444883825246273),(19,13490077833),(21,1906761923957203527807877240659975),(22,69277353541718),(23,9961593105865477586959),(24,84627500849881825581146119),(25,17047003262),(26,136903559970902),(27,7674638256168252833927),(29,2040009),(30,14429528199),(32,139100503253044),(33,5111474263405697185459760263528503),(35,594280739471172763566899650624),(36,118211594215559),(38,138555177050236),(39,119860794826897),(41,1085487370991157393),(42,1139494828096168023),(43,136904633532488),(44,9445872513348574822452),(45,9731907719),(46,10268778631),(47,1720444882952609847),(48,13490004103),(49,118209782014004),(50,131951194415241),(51,117655797940248),(52,950370032562618505),(53,258643845425593787427439751767098294607894),(54,9150287705672744706081),(55,6752066813069107642393),(56,13490069641),(57,13490135177),(58,141574580417182622171313540291119479521305),(59,1117019159479066729),(60,1139543211977056444),(61,9933209732),(62,2150098845719558013830939430526982),(63,136899398795288),(64,4219246330294658315468693994274948),(68,4422080338314117699579800034803847),(70,16175145191),(71,106115557154868),(73,71282427402458384919713634523791171604),(75,684615321202122776),(77,15238051037011849756759),(78,28412155085388391460806675),(79,136904231805055),(80,132504910110873),(81,1148557009308278985),(82,136904298799297),(83,963870384137904182),(84,16175145161),(87,9335016339795132284992),(89,104465887019183),(90,38386604799000266645168157),(91,4772513297729498170630211276337890656881213469),(92,16912424984),(93,85768417058849),(94,12953534641),(95,239478005799084820490659234402415346549747235487424518),(96,76473450434645266963021897),(97,10000425012),(98,38387195238936259928244256),(99,1008875593884500054),(100,103364361756724),(101,10268778629),(102,10268876852),(103,1121519462786007127),(104,38386863053417298578898975),(105,123709689569481),(106,10000310324),(107,16644243480),(109,9408979024653212901496),(110,3925104035998024080286208055267060921200164873),(111,132506252427473),(112,1008874494372872279),(115,209530557990172604677963060854804173387077892601733138),(116,963875881696043072),(118,8215247437653889348809568935223325),(120,8456708182),(121,824242854582845560),(122,9150553418602596302968),(124,1008892088639037473),(127,12282290311),(128,1148557009375576279),(130,117659959230615),(131,104465886666804),(132,2150175606465101724096830399414301),(134,77078319244940278391971992),(136,84627500849890621204365319),(139,13208377720165559361615),(140,8194885793539350070421846640295965),(141,22655661830612069320684124565222391421643264335894),(147,140754468536508),(149,824242854515867700),(150,123709689569425),(151,8560325178182092259462),(152,12953264180),(153,869295344940531764),(156,96717496956336108350971925),(157,76473708761177074921898104),(158,96718751551107551914565649),(159,1139543211977195735),(160,65968618546274667738542343942266044420),(161,2292184664665230442980263334379552),(162,1143996227424518168),(163,138552827412601),(164,1139534415144755255),(166,26296534901072136656592904),(171,4685909894467307167773),(172,11806208971389683359769),(173,41210124707816125320240434542322909209),(174,96718751551107552250159121),(178,1024030),(180,138546787024920),(181,1139547060267655288),(183,10330469445491778330632),(187,8781519478279179124878),(188,77380587593315588282704017),(190,12282175540),(191,16644751446),(196,127555161325704),(198,38386973733881740769042454),(199,2292169806059954760057502753415200),(200,846825948168123464490605592598),(201,139103321391204),(202,99135754586070623149301765),(206,1324087980348203014),(207,126451421356105),(208,12282355879),(209,11745419399),(210,15503581351),(211,12953460909),(212,15503646887),(213,15503515783),(214,140754468864219),(216,9150598493086072537208),(217,136353803968598),(218,38387564200851428122222671),(219,11208532105),(220,11611185204),(221,11879620745),(222,15637815461),(223,128103373414452),(224,96768164659336),(225,4685981958111746572358),(226,127554490237064),(228,90170222338100),(230,4685981958111478079561),(231,240188176125227632593824112665),(234,628946084324738670260160610440),(235,1139543209829204020),(236,12483674284),(237,9408884439712907468966),(238,1117016410968490048),(240,16712081633),(241,628946083992553136999522557980),(242,1961826287425753689298559800113078265787056847611368775702),(243,7047507517102942773384),(244,314470925711982431899725783072),(245,1085495065156059188),(248,130302598029444),(250,12953460881),(251,138001326964788),(253,16174817457),(261,15638257865),(262,16712016073),(265,16174686353),(272,16174686383),(273,11879702673),(276,138555176222792),(277,103366375186484),(278,2040049),(279,123155570753623),(281,14362288214),(283,38386973855481679487164441),(288,12282388532),(289,12550823988),(290,1085481872896082073),(292,118209782268051),(293,6937198167393267421107041014636569),(294,14161658060),(296,98417364869172),(297,103914923008052),(298,103366039732276),(299,103366039601204),(300,97867541938228),(301,1153060604506054708),(302,103365100077108),(307,623997040118134172420624097367),(308,11437274089914821238809),(314,1153060607929049303),(319,12953255960),(322,100615582834820),(324,38385793119740274898313238),(327,3837386685925652897799),(328,1085494516071661704),(330,1085478024068251784),(335,824242853307678772),(337,10268844169),(341,12987079838376621506589),(342,93696437038099775996960815),(343,17114603735),(344,111225344864159682825822285),(345,1071984270166794375),(346,9335065928874358128695),(347,14094532808),(349,106115556941876),(350,136902150586440),(354,968384430870773892),(355,139100905906228),(356,139100905775156),(357,194072325898302),(359,9408969986661927780404),(371,8194885795656482901272291365355549),(372,31132533331943280693420039),(374,106115691372716),(376,100615582687284),(378,8265006121922510110868),(379,140200551833772),(381,470472529852196690280275697737),(382,139650863194294),(383,572004985794191385),(384,17114800353),(385,139650796011693),(392,14094114868),(396,67297846542059583611342566561849425926),(397,8892267480221159112840),(402,3568273057008844520987282489614879135558271005),(403,1148557009375469786),(406,122060220309636),(407,1139547609955565655),(408,110511455780977),(411,12618036868861837647879),(415,112163609419908),(418,1612350795918467145),(420,28412966823206172338888711),(424,1153054010859249824),(425,1153061707440529568),(432,1013428127551135879),(433,2040039),(434,963883583378350214),(435,8560329695528098078856),(442,556749474090244277097970156648469169831942),(449,15053020595190753755202),(452,1148557008301301812),(453,103366643712052),(454,83571004416057),(455,500914421684384458613345004665379018375214),(456,2292174755704676234238833057022001),(457,1794248),(458,103366375276596),(460,1932166842198655008),(462,1860056471602651158),(463,114912388489348),(471,81922609283096),(476,5192893617573409702023919610232966),(478,12987016787981033013279),(479,111225344864159682557124625),(483,1148557008301170740),(489,132506654728328),(491,93696215424967663081955350),(495,100616321007668),(497,54979876782104),(517,33854018585804027250196524),(519,3210026233039891406868),(520,255046177048793809618980880415),(523,140204443664480),(524,139102583201892),(528,139101174472756),(531,103367843486942513972305945),(539,138555176222816),(548,3579078225696647258134),(558,314470925933374897526504087590),(560,105785658223679725256687646),(571,1204276),(572,11007057972),(577,240188175866946180767973294100),(583,1616862092596879415),(586,1884387),(592,108209708009455643145977862),(594,4686017983607143129113),(613,1144046262788145329),(614,139104395731118),(616,140754200436937),(624,9372081033455855206592),(625,1139542110049198132),(626,38386973832963681350451225),(630,65803925514002631188444720421774032925),(631,4685981958111276752969),(633,103364361871412),(635,131957301805228),(640,13208377720715449131055),(641,33249297426092078395867158),(644,1148550411634614491),(647,1085494518957596873),(649,1818839),(654,96718751334929271772938265),(656,106113879220276),(662,1540300897656692758),(666,864791743836618804),(670,1139543211977138364),(692,12214837302),(700,314470925933374899175100301343),(701,16711950460),(706,594281344856536910495453610119),(712,16913465468),(715,97019507009774634582351879),(717,10367642162315330510870),(721,14698094644),(730,17114800321),(742,1153060604707446836),(743,991319),(746,1089588),(750,16107151472),(751,131954348261448),(753,1842008532686258180),(754,991262),(756,188574767759422),(757,139100905914420),(759,1080932088410931287),(760,1080982120351064196),(763,9998612718994336612418),(764,3350799),(768,3449113),(770,3514649),(771,3547417),(772,116009483796532),(774,38386863039891104856227862),(775,3547423),(779,3350823),(780,1783483730447679532),(783,1842030525603495980),(784,11252991316006586122306),(791,3547447),(797,3547457),(799,3318111),(802,16912678936),(803,3481929),(805,14942340130748496445506),(809,1794196),(810,14429691956),(812,38386973855493774786355225),(814,227055460081686),(815,3449175),(817,314470926228504788307146055712),(820,19949268479188366558093316),(828,3514721),(829,9408920465210988462200),(831,15033409632),(832,14362320982),(834,3449191),(835,3481959),(838,16979828788),(839,10537312308),(840,1044945627757215825),(842,3481969),(844,53174799136362152023168940810149502998),(845,68461732384272830628379679893424906262),(849,8356583033199127512619436105474070),(855,38386973864497125548875801),(869,572010484359241759),(886,13490094214),(902,9408924972660920205478),(903,100617059221556),(909,138555177050213),(914,314470925933212749247616901145),(933,77078356169944825498370100),(935,140204712665140),(936,4685909891719199383577),(938,13208440776058035019846),(941,9335137996365679403184),(943,1396151622303997977),(944,103366039478324),(947,34156213156237184156049425),(948,1148557009308360914),(949,118210654609460),(967,97868213100596),(968,15237402453789557317663),(972,1153060609606557748),(973,14429659188),(975,118210989957172),(976,1153060609002414132),(980,1491011),(981,140754468184116),(987,9335183005420361007156),(993,1144014920733589556),(1014,36573843258877928788131872),(1021,103366039642164),(1028,1153060604506112052),(1037,1860056472676524126),(1052,1153060609002422324),(1067,12617670708),(1077,96716463916146683877253149),(1078,15237582624166085664855),(1079,28412966746631784332730387),(1081,15238127567418719658049),(1084,1720444882952577055),(1085,232759024105024499357919133704),(1088,3383639),(1090,3383607),(1094,693275741660924309344107044884),(1095,1720444884228038718),(1100,140754468831380),(1101,84627205701971148200394772),(1103,3383679),(1104,9798992004),(1111,16712081601),(1115,1157562001888608320),(1123,3137889),(1124,38387564200849228897583136),(1128,240188780329896536974230421536),(1129,31133566520765789206003734),(1138,140204712927420),(1141,13758963860),(1151,1116976830227611700),(1154,1080948033208582196),(1164,1761428),(1171,1044947826982305928),(1179,116010759012502),(1182,34155733495849772466307094),(1186,13422796872),(1189,15237402452140289875993),(1202,12987016787981905764384),(1209,1157565308677881968),(1216,864776896871931929),(1218,160950341060645181805954252820),(1219,140754468503740),(1224,137454121574547),(1237,117657945956485),(1238,16711950529),(1240,9150553435095270719608),(1241,1117003217701371920),(1254,38387564200849228427616281),(1256,8855401035659521876039),(1267,2576145825245948775514051426123793),(1269,117659959222405),(1284,38386604799000266108305439),(1291,109959283875945),(1295,16912449657),(1303,14942159953224739758086),(1305,106389641527147772022104089),(1309,8276094662233603991441753449431069),(1313,11437260579666835742739),(1320,1139547611097202752),(1327,130869688240410236721250326),(1335,137454390231218),(1347,96718751334932021088870425),(1354,9445872486409399926916),(1356,15237582597774652137494),(1357,122060220317767),(1359,8191322758107861549202),(1360,17114800369),(1362,77380661366798129219485894),(1367,111225787599528250737033264),(1372,8560293666731079549064),(1382,130305551278212),(1383,4685981958111679406153),(1384,11437445232199427612719),(1391,12986944728737324933137),(1393,16980582625),(1412,16980582593),(1424,16980582641),(1428,279805582297411222430007156758),(1431,14093884491596093440062),(1444,1761476),(1449,1860056470931103766),(1452,84628386334138555909193748),(1456,38387195238940657437827097),(1466,1761413),(1483,1080973868241920017),(1485,14430085321),(1486,12987016787982039588881),(1490,138003609215111),(1493,17046683769),(1500,38387453493361538668937248),(1504,8560329696078257004680),(1512,17114833145),(1513,15436062822),(1514,15033376864),(1515,8486204919017993150497),(1518,16644022392),(1519,16913465464),(1522,16644833376),(1525,138555109081189),(1526,1585320401457225760),(1528,30830043577577798159613956),(1531,38387564200851427920691238),(1538,14905446628856040898589),(1547,13490135173),(1562,38387453493357689371549721),(1564,15200626076827186176032),(1586,12986944719391476154397),(1590,11437553330685716389913),(1593,12885925952),(1597,72846082630499809720066185),(1602,4685909894469454659606),(1604,1117024657037140041),(1612,15237582615368918556697),(1630,126457259958377),(1633,1286291),(1640,9335183041156771029112),(1642,8194885799887981708993058270806048),(1644,227059285344343),(1651,1148557009308360852),(1652,3579060207452061687830),(1656,14631420108),(1658,168797668150216573936684183444274720972806),(1663,12214804534),(1666,9150485859658302169097),(1668,8560226109437798195345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721374 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1f0a08ac0170f35 0xb242c540fb81f6 0x290c073411d802e 0x181c28e82ad07ae) (w 0x1fb4354863b0c5e 0x39e16e81610ace 0x1c0a090c4a50e59 0x94073875f0caa)) (q (w 0x1aa434f862f113e 0x97c3d480010ace 0x4e45194025802e 0x181433c86351136) (w 0xb6c3af862d110a 0x326461c414b81c6 0x181422080b682a7 0x5b4075888d0906))) (q (q (w 0x21ec33980dc816f 0x1ee421380eb1102 0x1ea42778347109e 0x376228816310de) (w 0x3743da8153108d 0x163c22881e302c6 0x20045b087ac81bb 0x9ec3dd4153900a)) (q (w 0x11e02387c882c3 0x57e077815f1651 0x11e20b8c0170a41 0x33407d4173802e) (w 0x116406840fb802e 0x2284065812e81a3 0x17ac1c581d8825f 0x6240e285cd0346)))) (q (q (q (w 0x17aa0bac01700ba 0x32c06481c5034a 0x7240ba88a1025e 0x5c12a412f802e) (w 0x62600b825882eb 0x9720d7c01704ad 0x5c34741c5802e 0x30e00b80c2838f)) (q (w 0x90206ac01701a9 0x5c12841c9802e 0x74600b82428397 0x10820e9c01704a5) (w 0x5c16341e3802e 0x7be00b831083db 0x23fa100c0170711 0x5c4824203802e))) (q (q (w 0x86e00b8394840f 0x17aa112c01707bd 0x5c3874227802e 0x8d600b82ce8463) (w 0x11da11cc0170e95 0x5c3a7423b802e 0x1600b8004847b 0x1e3a11fc01709c5)) (q (w 0x5c0834241802e 0x90e00b8760820f 0x1e62123c0170ca9 0x5c3cf424f802e) (w 0x94e00b87a084a3 0x1eda12ac0170f55 0x5c3e14257802e 0x97600b880884b3))))) (q (q (q (q (w 0x51212dc01704b5 0x5c41c4145802e 0x99600b868c84c7 0x215a135c0170ff5) (w 0x5c29a426f802e 0x9e600b83ae84ef 0x1daa099c0170265 0x5c3044281802e)) (q (w 0x5a600b81688507 0x4aa0ebc01703ad 0x5c2d1412b802e 0x33600b80cc8517) (w 0xaea146c0170ba9 0x5c0984293802e 0x1be00b806e8263 0x16214cc01709e5))) (q (q (w 0x5c0fb4059802e 0x4e00b801283ef 0x6e20bec01702f9 0x5c14f41b9802e) (w 0x6fe00b81be853b 0x322115c0170455 0x5c02040c9802e 0x7ae00b81ea8083)) (q (w 0x23a031c01700c5 0x5c178408f802e 0xa8600b83e2853f 0x6ba00bc017078d) (w 0x10dc43241af8526 0x31e063882e854f 0x89a117c6f3045e 0x6c0f342ad8462)))) (q (q (q (w 0x684118826d0be2 0xfac029401b8392 0x45406b4053812a 0xae62878cf0812b) (w 0x25415dc23300cd 0x1ef42528864812b 0x15645ee42bf8e8a 0x17942528cfe8583)) (q (w 0x1e9c09087d48587 0x1c7c34c82368243 0xafc31a85fd04ca 0x9ec07182c11532) (w 0xb0c3dd874305ba 0x2f9404a812102da 0x2c40a084ec8243 0x24e33c809318ca))) (q (q (w 0x8de13782431141 0x8dc14b80d10bc9 0xe3400981c900c6 0x2282068c58f01f6) (w 0x62215fc0c301aa 0x9da163c0d50046 0xb1c4d888a10186 0x4840e480d100c6)) (q (w 0x3f413b40d182fe 0x18c16388a10186 0x34440980c38392 0x30c3e340d18242) (w 0x24a068c12101a2 0x18e444286011486 0x44a049c6350c6e 0x17f4240830f0122)))))) (q (q (q (q (q (w 0xb7454c82cb0c6a 0x17a048c16d04f6 0x13da02fc481118e 0x78c127858b0b86) (w 0x78c13782c48227 0xf140bb412184a2 0x15dc5d2847503b2 0x7020bbc1130aea)) (q (w 0x5da0bfc1a70372 0x484022817f007e 0x9bc01382511142 0x170c18e404583c6) (w 0x712090c1e303f6 0x69e45081778046 0xa52128c26f04f2 0x8da13bc0610346))) (q (q (w 0x8de0e48063011e 0x9e6182855b0541 0x5da14ac2370585 0x9e20bbc8a101aa) (w 0x69a13cc0d1052a 0x71c0d741a784de 0x5de1378176835f 0xda13cc27917a9)) (q (w 0x1c19f839f074a 0x8ce13c8232852b 0x6e40e8827703b1 0x5c414981af034e) (w 0x8cc5ef4171838e 0x6be0f1858a834f 0x97213bc265034d 0x1c418180030412)))) (q (q (q (w 0x7ec2c781790152 0x14a0bcc1210b86 0x1634107857503e2 0x1c02d84cd049e) (w 0x170c0fd81e302ee 0x4c40eb81830242 0x1b64028801880b7 0x2241c185e30666)) (q (w 0x49409a889f06f2 0xeec0c5843d0882 0x165405e83a90156 0x2e940ba81570c1a) (w 0x15d42bb8cd103ee 0xc0c27b81af0a9e 0x2e6c030835d008a 0x58c42987f30b1e))) (q (q (w 0x20bc22c805b0e3e 0x38c0f181770052 0x1eec17581310dfa 0x1aba00cc743046e) (w 0xbac00c880d07b2 0x4c437e82370f76 0x1d0c22c805b10be 0x3440d3881f105e)) (q (w 0xd200cc23304ee 0xafa022c8150abe 0x62028c27101fe 0x6600c8045013e) (w 0x20f4022c0010171 0x9341ac88a080b7 0x305c12281ef0476 0x183c1ba40898142))))) (q (q (q (q (w 0x140c0ff819b0706 0x104406283db0cca 0x20340c88347096a 0x110436583c90112) (w 0x1ea4228841d087a 0x1c7c0b3885304be 0x1d0c07787d505ba 0x1d0c0778c850032)) (q (w 0x99438f816700b6 0x1bf400c80010faa 0x157c00c81690002 0x217a04fc01900b6) (w 0x11600c809f008a 0x1f2c3ea855f01d1 0x6420e804516c2 0x7640e8826a808b))) (q (q (w 0x2341e981eb044e 0x102c1d48364813f 0x69428882190956 0x17c5dc88d103e6) (w 0x20341ed8297044e 0x17403986d904a2 0xb74046809f00aa 0x1c7c3ea884902ce)) (q (w 0x114420e82650002 0x437e8019008a 0x217a022c01902d2 0x640b480450002) (w 0x11600c805b0abe 0x15620e875101d1 0x2fb429683ad0c41 0xb2c2f48481043e)))) (q (q (q (w 0x63404881df03f2 0x139461a82dd02da 0x1ea422888530faa 0x15202fc0eb04be) (w 0x64022805f0ab2 0x1560008168808b 0x8ac02fc0f30559 0x15437e87bb053e)) (q (w 0xb04022801902d2 0x2460008a1e80ab 0x162c030853b0005 0x2a4113826302ee) (w 0x1842c181768143 0x84400185430a8e 0x2e605480a10442 0x840ad8213006d))) (q (q (w 0x104c1a384b51142 0x24dc05c880d0476 0xb1c132883d04e6 0x8602082570392) (w 0x68407f822702ed 0x1b2c1e48020806f 0x42c2288743030a 0xdc13287d502da)) (q (w 0x15dc05040218032 0x8ec01340a183b2 0x2a405082210006 0x1a1c01484a08143) (w 0x3b433081030c2a 0x64411d8347096a 0x21cc33980a1101a 0x42c228802101b2))))))) (q (q (q (q (q (q (w 0x1f5441e88530fe6 0xdc132871f0082 0x863dd8019083a 0x1b6401f80390635) (w 0x203411d8adf0206 0x61424083c90142 0x212404d82710ce6 0x72413280370042)) (q (w 0x21943dd816d0082 0x1074048885f0faa 0x154085804508a2 0x2f742ac80218032) (w 0xbf403540218042 0x89c08f80d9007e 0x17440584af037a 0x228401d856f04d6))) (q (q (w 0x8ec14685550506 0xd8c423883b03de 0x5a459086fb040e 0x6401084510b1e) (w 0x2d84425403f84be 0x24c34d40458fae 0x2a640a987191086 0x2d8432c82dd04f6)) (q (w 0xd8c2dd8a5109a2 0x64075825f0f52 0x1f4a02ac2651302 0x11402a884716c2) (w 0x841b18019007e 0x1565908168807f 0x1ee4035c29f0539 0x1562b280550df6)))) (q (q (q (w 0x1f5c3de82ff00dd 0x542048c0191642 0x183c017c5f9005e 0xf440ff86650706) (w 0x140c2128449172e 0x1d4062874111a6 0x9c425a82d101b2 0x1c7440589d104da)) (q (w 0x5b40e4803b006e 0x1f4c43087b904ca 0x1fbc427883b108e 0x1541b184510122) (w 0x64010841d007e 0x163c11684e0807f 0x8601f857d0042 0x154420383390571))) (q (q (w 0x1f5a01fc1ef0836 0x1bf202ac7d50002 0x5e40c14075812e 0x2192048c13103ae) (w 0x5c40488093828e 0x1eea048c019083a 0x2442ef4097814e 0x261a048c02106da)) (q (w 0x217c00385c3152a 0x24c0f1800102ee 0x17bc42f4007883a 0x840488006814f) (w 0x9fa003c2c10032 0x22bc41d40918262 0x109c13085e88153 0x37442389d111a6))))) (q (q (q (q (w 0x2a4457886104ca 0xdb41b18451083a 0x244075825f057a 0x24601080070032) (w 0x1c04888af0bb9 0x10409940918042 0x6e417640a9806e 0x72404782fb0436)) (q (w 0x22bc41d87b9108e 0x24415e836308a2 0x1e00c8021000e 0x53c04281290bed) (w 0xac41df874302a2 0x183c3428695022e 0x66435f86b90d76 0x13f45fb8b2f0336))) (q (q (w 0x97c3d484510962 0x860b3885305ba 0xd9c68483390015 0x21241058187009e) (w 0x48c08f80d90042 0x16c02a880d00e6 0x17440d68075019a 0x1c7c2c780070a46)) (q (w 0x640b4800104ca 0x99438f816703d2 0x1c22881690002 0x30d2005c01900aa) (w 0x11440b684e50cc6 0x8616e80070032 0x2e00c80550016 0x5a4115800100bd)))) (q (q (q (w 0x25c0e482c700ea 0x13e00c841d0016 0x16e41e8419107d 0x67435c865f066d) (w 0xe3a02fcbf7165e 0x335402f82d7060e 0x192c12e81f3180a 0x1a4c51d82ab0c2e)) (q (w 0x6d41ea86350ce6 0x232425884fd1036 0x216020801308a2 0x83c40689b30131) (w 0xf2412e820507b2 0x2e7424081850db2 0x212404d826d0ce6 0x1fcc429871f010a))) (q (q (w 0x412a80370082 0x1144027810b0b22 0x163c00385230ba2 0x154009805b0392) (w 0x6420e800b012e 0xec401400b8582 0x15e1b18056809f 0xd8c41a81cd009d)) (q (w 0x1ccc06c802e809f 0x6fc0b3811f1476 0xec2b788070e22 0x1a42017c265019a) (w 0x1b041068bb900e2 0xd0401786ef01f2 0x19cc30786850eaa 0x1d9c0cc86bf0d72)))))) (q (q (q (q (q (w 0x117459781b510da 0x11440e684b109fa 0x99412f87a90032 0x19ca017c2dd000e) (w 0x6fc240811f19b2 0x59c02b856f07b2 0xbc37b8719019a 0x9941b1801908a2)) (q (w 0xec023402f800e 0x5a4027802f00af 0xd8c00385230032 0x9c1be402f8016) (w 0xd04240823b0792 0x8344c085030ce6 0x99425884fd073a 0x1143e587cd008e))) (q (q (w 0x114401780eb0042 0xd8c00385230032 0x1ac3d640218016 0xbe2b2807f0076) (w 0x73437b806b0f69 0xbe2b28363005e 0x17c30781fd02a1 0x2cbc03786170d7e)) (q (w 0xb4406c8a3b17ee 0x206c13682710ce6 0x201c38881c9006e 0x734132803b0f5a) (w 0x114402781c30652 0xd8c02b8018808b 0xf64365806e808f 0xd8c3da803b100a)))) (q (q (q (w 0x9944c08047008a 0xbc291858f09c2 0x64003800b0042 0xbe08382be8043) (w 0x84022c55f009d 0x2e00580070032 0x2f41c285770225 0xacc001817f0996)) (q (w 0x6ac2c7820b00c2 0xc49e880c8007 0x114407589cd1092 0x58c0f181770a46) (w 0xe00082650e3e 0x24c00180a9012d 0x1c00c841d00ea 0x5a2001c00b0262))) (q (q (w 0x83c12d40219612 0xd040e0831d0096 0x7d40328105032e 0x200c36685790386) (w 0x5dc137803b0e66 0x2e7413381e30b7e 0x10740e6839d0ce6 0x97c098852308a2)) (q (w 0x2012023c02101d6 0x9945eb803b127a 0x114407580471096 0x8601083630262) (w 0x8a401d80a90f59 0x212c05487b4808f 0xd8c0108047039a 0x2c00380190006))))) (q (q (q (q (w 0xc02282c10007 0x20ba001c0070032 0x20c400c80e1065e 0x14412c40078006) (w 0x157c003400b8392 0x1ce2001c003104a 0x18bc08a86f50ebe 0x1f2c13e85670d52)) (q (w 0x1e40a8003001e 0xc00380111979 0xc0c98499102a 0x200c06080e6800f) (w 0x1f9c12a80110e2e 0x9f440a85c1106e 0x1bd4001800f0f96 0x20d41b1883d022a))) (q (q (w 0x1e40a883b000e 0x3440a80c30f65 0xc23d80070f66 0x2b8c02d4007907e) (w 0xc41f8007083a 0x111c43c40078ab2 0x20f40f080028033 0x156c003c83b000e)) (q (w 0x33c41b088a08043 0x9d403c80c90532 0x3d408f40458b82 0x8fc0e0802303a6) (w 0x13c43ad8545037e 0x4ec09f81b1090a 0x170402282270442 0xc0b48ae310be)))) (q (q (q (w 0x1bf2022c0070abe 0x19c02286fb03c2 0x2a7a022c0030042 0x29ba023c4050476) (w 0x3f412482570352 0x10412188a1081a 0x1bb2020c1c900c6 0xf4029404b857e)) (q (w 0xafc0c08221010e 0xadc1c98227074a 0x14f45a4891906a2 0x442e08405048e) (w 0x11ec153800f0216 0x1160018021008a 0x1eea027ca510fa9 0x11ec1538ae30186))) (q (q (w 0x5aa028c3050006 0x114028804f135a 0xc23d8021054e 0x11402c881e808b) (w 0xc23d82a70b82 0x157c00340458042 0x1c6a022c045009f 0x14e003805195c6)) (q (w 0x114001802110be 0x15e15480b4808b 0xa3456683f90111 0x3342e0841b1132) (w 0x16402b816880b3 0xc00f871f0e86 0x11437e81310faa 0x2bc04940578042)))))))) (q (q (q (q (q (q (q (w 0x28202fc41d08f6 0x94c131804b0346 0xc6408c40638b82 0x21bc1a486350bfa) (w 0x117c07282e30cba 0x1b4031880d0e86 0x98c12a81f30e3e 0xa9c2e0816b0faa)) (q (w 0x214c085800308f6 0x15c010804f0fe6 0x13e00181e1008a 0x5a202bc28702c1) (w 0xc00380590abe 0x784027805701ae 0x3dc09540658006 0xb1c06b80cd00f6))) (q (q (w 0x18c5f5406b8392 0x1940358287000e 0x19a2037c04f0006 0x183c0a78151024a) (w 0x92c46981950cca 0x1fcc20e84b5068e 0x12aa038c0e5101a 0xa44288854718f6)) (q (w 0x190c0388849011a 0x117c07282e316a6 0x1c7c3a181f30442 0x170412a803704c6) (w 0x4c12f841d000e 0x194035806f050e 0x2fac0228003009e 0x13c003806b050e)))) (q (q (q (w 0x4e00181e100ca 0x17c02a816b054d 0xc003855f08f6 0xc0f080450026) (w 0x1c010885e800f 0x1c0298002800f 0xc00882ba800f 0xc08a82b48027)) (q (w 0x156c3dd402181ae 0x5a400980210f66 0x163c07d40138582 0x4e00982bb01ae) (w 0x862b2811500cd 0x14437a40378026 0x4e0018013006e 0x200a008c0110005))) (q (q (w 0x20fc0088a17004a 0x4c2ad80070f66 0x162c2438ba4804b 0xafc5668127052a) (w 0x85448c8b751692 0xa9c0ac8a87052e 0x4f436c800308f6 0x2fa01bc0070f76)) (q (w 0xdc3a140458222 0x4601280130022 0x42c02380190e85 0x4431a889f0f76) (w 0x1564008c0250026 0x30a008c01117ba 0xa008c011060a 0xaa439240198af6))))) (q (q (q (q (w 0x157c0038717106a 0x4c00c8363048e 0x59400c40258022 0x6ca008c0250022) (w 0x157c0088815006a 0x622008c011102a 0x8c44d880230036 0x15c0e48041044e)) (q (w 0xa9c003852315c6 0x6e143800308f6 0xa1c00d8035103d 0x15a200dc0130022) (w 0x1a0413d83050186 0x4600980110036 0x1f2c006800f0f65 0x772006c47b107e))) (q (q (w 0x44001800d0ab6 0x1564006c0030af6 0x20f44d687ca801f 0x3c00180110abe) (w 0x156c02d400d801a 0x1594006841d001f 0xa8c04c40118ab2 0x1b4c041817b025a)) (q (w 0x28240ae8151042a 0xaa422f815501de 0x7c14587170e72 0x1afc307863b001a) (w 0xc571804d111e 0x4441e8363106a 0x1bd2009c00705ba 0x1afc317801318da)))) (q (q (q (w 0xd8c16e8835111e 0x34003883d0f66 0x279c42440138022 0xa5c0bd820b0db2) (w 0x554135801d0b0a 0xa0c034804b08be 0x23ac11d87430aaa 0x80c14581ef101a)) (q (w 0x1bf438f82dd0292 0x148c57182650f76 0x44006841d000e 0x166c087401b8006) (w 0x13f4247850100fa 0x1c7c07588530f52 0x42c003826500da 0x524406804b0052))) (q (q (w 0x44006841d0f76 0x3ac02b82890006 0x7600680110f76 0x6ac1af81d50565) (w 0x1c291858f0416 0x1dc00e401f80c2 0x2034025801f1092 0x9943dd806d0292)) (q (w 0xc00d810b15c6 0x44006841d000e 0xa9c2af80128037 0x44001847b0036) (w 0xa9c57181dc8027 0x6e008800308f6 0x6c00ec01117b9 0x31cc00d401f8026)))))) (q (q (q (q (q (w 0x2b3c40140238026 0x157c0068007004b 0xc00d8023014a 0x6c5e98013003e) (w 0x5f400f83630026 0x1d0c17f800c8027 0xc009807503ba 0xe00e800d0022)) (q (w 0x9441a40118032 0xc1b1800d000e 0x44001803b0abe 0x20f42e7802c8007) (w 0x36c43340078006 0x156c001806710be 0xff4044400d800e 0x46c0398123030e))) (q (q (w 0x8bc05d871f08a6 0x1d0c02c80ef04ca 0x405380970406 0xc14006841d00ea) (w 0x360018169000e 0x7ba008c55b000d 0x932009c26b0aaa 0x80c0f7841b0672)) (q (w 0xf9404580808033 0x7b41118019070a 0x61c4f58013044e 0x2034039812305ea) (w 0x1074182822f02be 0x25400087430406 0x219c673800304ca 0x1d400080970406)))) (q (q (q (w 0x342918095083a 0x2a6a000c00302d2 0x2b3422383730012 0xa0408e84810666) (w 0x18b438f86470cf2 0x1d0c3af814b0c56 0x15cc3dd80570216 0x5b411c880d07b2)) (q (w 0xc43380db10be 0x28cc23084808013 0xd1405f86070cfa 0xb9c31f83d90a02) (w 0x112006c00302da 0x1a2c317860715a2 0xba41738a2f001a 0x12c4004400d82da))) (q (q (w 0x36c157885f018e 0x207c4328001000e 0x26001801110ce 0x1e4420786350271) (w 0x20ba009c2db039e 0x1d0c38f801300c6 0xc43385ab04aa 0x27400a80048037)) (q (w 0x4c3c8840f0bfa 0x160b680eb08a6 0x12c414780138e86 0x2194003801b014e) (w 0x402b87bb0012 0x60200ec0110f52 0x1840d181c10446 0xd4c100825d03a6))))) (q (q (q (q (w 0x19ec2d6804b002e 0x6c00e882f11ca 0x402b810b060a 0x219400487bb10ce) (w 0x20ba00bc0030022 0x52425a828f0026 0x2420e8017101a 0x15c00887bb10ca)) (q (w 0x157c00387a90002 0x8d44c84001800e 0x30c00740079142 0x2ca004c001060a) (w 0x1a007c1c905f2 0x15640044007857e 0x6e40f3821a8013 0x9c4136803905ee))) (q (q (w 0xb1c120800701fe 0x219c003c00f0392 0xc1424c84950002 0x2eaa000c0030012) (w 0xc07840098006 0x33c40698bc0801f 0x3e2e7800e8027 0x23ac01385850661)) (q (w 0x5e0e38cc30ca6 0x20f4286810117d5 0x207c43380011092 0x207a00dc003001e) (w 0x19f200ec00f048e 0x7e1de845714be 0x6c40f80a310cd 0x7a011c003001e)))) (q (q (q (w 0x50200fc109026e 0x19f405880ad0c0e 0x186400f89650906 0x564152829b042e) (w 0xb6c07183d910d6 0x63c0568bf0803f 0x9a444d80150062 0x18d431b88850c02)) (q (w 0x31c3a180e3003e 0x1eec42987a9055e 0x1c7c42f80570002 0x3224085801d00da) (w 0x2194011880d0036 0x3c433881f012a 0x560078bdd0006 0x6e37e80cd007d))) (q (q (w 0x6dc0dd83b90e19 0x16ac04f812f00ba 0x6c5f5850d011a 0x44248867107a) (w 0x3c37e8015083a 0x2ae4552401b8006 0x174c678851906ae 0x7613288eb0ca6)) (q (w 0x740c383670031 0xc1410580730246 0x11ec000884910ce 0x3c00d86fd019a) (w 0x3bc67440198006 0x64406874307b2 0x543dd801b10be 0xac0b74019801e))))))) (q (q (q (q (q (w 0x114c00287910bfa 0x6402b8743000b 0x3c3d487bb002a 0x3ac4a586a28033) (w 0x18bc30381e48037 0x76075867d0c76 0x261400fc59719e9 0x187c1c88325054a)) (q (w 0x742408a3b079e 0x112400d82d905a6 0x6e220816d01d6 0x113c192801f016d) (w 0x1124220801b08fa 0x4a00dc16d01d6 0x334105807311d6 0x5245f540138516))) (q (q (w 0x1bf4009801f901a 0x442487bb107a 0x644178015083a 0x34140a64013801e) (w 0x151c08682150426 0x142406f83270e86 0x1eec046850d0b6e 0x5443380011092)) (q (w 0x42c0078019105e 0x50a011c0030026 0x219410e84eb0552 0xf241fd87690db2) (w 0x249c1be84fb049a 0xd7c03082b303b6 0x1c7c03682bf0356 0x20f410580170cf6)))) (q (q (q (w 0x20bc000884910ce 0x4c02b810b0032 0xc007802310be 0x20bc00a841d003e) (w 0x3c41e87bb0032 0x1254003884c801f 0xe415f40138006 0x6e40ba818903ce)) (q (w 0x9c4136800905ee 0x418280130352 0x322004c00f0392 0x4e14280cb03ce) (w 0x5d4450803903cd 0x26ac00ac1c902e6 0xbdc0dc80130186 0x21240d4827104da))) (q (q (w 0x3c0e4800910ce 0x600183050002 0xcc0a2828303dd 0x1ce2004c0030e02) (w 0x1ecc401883b02be 0x2f4c18080cf0abe 0xec5e881690042 0x40048aa106c6)) (q (w 0x19145e88000801f 0x28ca004c009001e 0x208c0f9801b003a 0x216c0e28919044e) (w 0x99407c872304f6 0x21a457188330216 0xe6431c400f8006 0x1ea4411800d0a26))))) (q (q (q (q (w 0x12d408580f910b6 0x1c8c0a583d91082 0x20cc1b1884d04ca 0x1efc13d800115c6) (w 0x120a006c0030012 0x3413d80eb0036 0x218c1ec800f0156 0x3e401d88111642)) (q (w 0x2b8c13288330e46 0x42c3d4800110d2 0xc42d87bf0012 0xc42080330abe) (w 0xec5e8880e801b 0x15b2007c001001a 0x52c3a2401392e6 0x9ec48c81c70e42))) (q (q (w 0x9ec02140178f7a 0x4c3de8017006a 0x345e880090002 0x3420b800f0002) (w 0xec4a2400f8002 0x1ce2009c00f0002 0x2d6410a80e3155e 0x72c30386950382)) (q (w 0x12042ab867d0cee 0x12401e84470b32 0x2ac15f80d5065a 0x1254202856d1232) (w 0xf641b1819f02da 0x34550800f0bba 0x4e00980010012 0x4e0098681001d)))) (q (q (q (w 0x4c3d4800502c9 0x15a4004800f04f6 0xc0433f4005801e 0x3c000800d000a) (w 0x89400a802e800b 0x724019800b058e 0xc140038003000a 0x140008363092a)) (q (w 0xc5d588668003 0x1411e8864800b 0x20f42af80010faa 0x22dc2b640058022) (w 0x157c0018001000a 0x93a003c0010f96 0x21a40f181750a9e 0x1c0028001116e))) (w 0x21042af80030066 0x16d400340018006 0x1000a 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h58 h64 h79 h81 h92 h106 h108 h110 h114 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721374 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4105,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1144 21),Z2058,Z3434⟩,⟨(R Z298 u69 69),Z1406,(R (R Z2460 u44 44) u64 64),Z3782⟩,⟨(R Z559 u79 79),(R Z1604 u79 79),Z2813,Z3939⟩,⟨(R Z824 u79 79),(R u37 Z1873 37),(R (R Z3182 u61 61) u64 64),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4131,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1213,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3551⟩,⟨(R u65 Z434 65),Z1512,(R (R Z2618 u49 49) u59 59),Z3860⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1657 u92 92),Z2856,Z3959⟩,⟨Z967,(R u101 Z1934 101),(R Z3259 u123 123),Z4047⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4147 u114 114),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1265 121),Z2344,Z3651⟩,⟨(R u106 Z492 106),Z1541,Z2661,Z3895⟩,⟨Z698,Z1765,Z2907,(R Z3977 u79 79)⟩,⟨(R Z1036 u92 92),(R u101 Z1996 101),Z3304,Z4065⟩⟩,⟨⟨⟨Z177,Z4163,Z177,Z177⟩,Z1346,Z2408,Z3721⟩,⟨Z517,Z1562,(R u101 (R u85 Z2736 85) 101),(R Z3919 u79 79)⟩,⟨Z789,Z1809,(R u58 (R u57 Z2953 57) 58),Z4006⟩,⟨(R u21 Z1080 21),Z2034,Z3325,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4109,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1166 85),(R u121 (R u106 Z2100 106) 121),Z3446⟩,⟨Z333,(R u21 Z1449 21),(R (R Z2482 u108 108) u110 110),Z3791⟩,⟨(R Z564 u79 79),Z1614,Z2829,Z3945⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),(R (R Z3207 u110 110) u122 122),(R Z4033 u20 20)⟩⟩,⟨⟨⟨Z88,Z4135,Z88,Z88⟩,Z1217,(R (R Z2217 u108 108) u123 123),Z3575⟩,⟨(R u65 Z446 65),Z1516,(R Z2644 u123 123),Z3864⟩,⟨Z622,(R u37 (R u1 Z1672 1) 37),Z2878,(R Z3964 u79 79)⟩,⟨Z971,Z1958,Z3291,Z4051⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4151,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1277 121),Z2383,Z3658⟩,⟨Z499,Z1545,Z2680,Z3902⟩,⟨(R Z723 u110 110),Z1774,Z2911,(R Z3981 u20 20)⟩,⟨(R Z1041 u92 92),Z2011,Z3308,Z4070⟩⟩,⟨⟨⟨Z182,Z4167,Z182,Z182⟩,(R Z1366 u59 59),Z2414,Z3746⟩,⟨Z521,Z1571,Z2753,Z3925⟩,⟨Z794,Z1815,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4015⟩,⟨(R u85 Z1106 85),Z2046,Z3333,(R Z4088 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4113,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1170 85),(R u106 Z2152 106),Z3500⟩,⟨Z372,(R u85 Z1488 85),(R Z2486 u108 108),Z3825⟩,⟨(R Z589 u44 44),(R Z1632 u64 64),Z2839,Z3949⟩,⟨(R (R Z932 u81 81) u114 114),(R u101 Z1898 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4037⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4139,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1222,(R Z2222 u123 123),Z3602⟩,⟨Z470,Z1530,Z2648,Z3875⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 (R u65 Z1704 65) 101),(R Z2884 u64 64),(R Z3968 u79 79)⟩,⟨(R Z983 u81 81),(R u37 Z1969 37),Z3295,Z4056⟩⟩,⟨⟨⟨Z152,Z4155,Z152,Z152⟩,Z1322,Z2388,Z3666⟩,⟨(R u106 Z503 106),Z1553,Z2690,Z3909⟩,⟨Z749,Z1787,(R u121 Z2942 121),Z3989⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2022,Z3315,Z4074⟩⟩,⟨⟨Z186,(R (R Z1391 u92 92) u123 123),(R Z2430 u79 79),Z3756⟩,⟨Z532,Z1584,Z2793,Z3930⟩,⟨Z814,Z1837,(R (R (R Z3104 u92 92) u108 108) u122 122),(R Z4020 u20 20)⟩,⟨(R u85 Z1112 85),Z2050,Z3351,Z4096⟩⟩⟩,⟨⟨⟨⟨Z61,Z4127,Z61,Z61⟩,Z1196,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3521⟩,⟨Z404,Z1501,Z2594,Z3831⟩,⟨(R Z612 u92 92),Z1647,Z2849,Z3954⟩,⟨Z954,(R u37 Z1910 37),Z3240,(R Z4042 u114 114)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4143 u114 114),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1226,(R Z2325 u110 110),Z3618⟩,⟨Z486,Z1537,Z2653,Z3883⟩,⟨Z684,(R u106 Z1749 106),Z2896,(R (R Z3973 u79 79) u114 114)⟩,⟨Z1019,(R u101 Z1985 101),Z3299,Z4061⟩⟩,⟨⟨⟨Z172,Z4159,Z172,Z172⟩,(R (R Z1338 u92 92) u122 122),Z2392,Z3680⟩,⟨Z512,Z1558,(R Z2694 u114 114),Z3915⟩,⟨Z783,Z1798,(R u58 (R u57 Z2947 57) 58),Z3999⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2028,Z3319,Z4078⟩⟩,⟨⟨Z284,Z1397,(R Z2434 u79 79),Z3762⟩,⟨Z547,Z1597,(R Z2804 u114 114),Z3934⟩,⟨Z819,(R Z1866 u108 108),(R u121 Z3143 121),(R Z4025 u20 20)⟩,⟨(R u21 Z1133 21),Z2054,Z3390,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4106 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1156 85),Z2060,Z3436⟩,⟨Z300,Z1407,(R (R Z2461 u44 44) u64 64),Z3784⟩,⟨(R Z560 u79 79),(R Z1605 u79 79),Z2814,(R Z3940 u79 79)⟩,⟨(R Z825 u79 79),(R u37 (R Z1888 u5 5) 37),Z3199,(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4132,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1214,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3564⟩,⟨(R u65 Z437 65),Z1513,(R (R Z2620 u49 49) u59 59),Z3861⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1658 u92 92),Z2859,Z3960⟩,⟨Z968,(R u101 Z1937 101),(R Z3260 u123 123),Z4048⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1268 121),Z2345,Z3652⟩,⟨(R u106 Z495 106),Z1542,Z2664,Z3896⟩,⟨Z700,Z1770,Z2908,(R Z3978 u79 79)⟩,⟨(R Z1037 u92 92),(R u101 Z1997 101),Z3305,Z4066⟩⟩,⟨⟨⟨Z178,Z4164,Z178,Z178⟩,(R (R Z1363 u25 25) u59 59),Z2409,Z3722⟩,⟨Z518,Z1563,(R u101 (R u85 Z2742 85) 101),(R Z3922 u20 20)⟩,⟨Z790,Z1811,(R u58 (R u57 Z2955 57) 58),Z4009⟩,⟨(R u21 Z1085 21),Z2042,Z3327,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4110,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1167 85),(R u121 Z2102 121),Z3458⟩,⟨Z336,(R u85 Z1475 85),(R (R Z2483 u108 108) u110 110),Z3792⟩,⟨Z565,(R Z1629 u64 64),Z2830,Z3946⟩,⟨Z883,(R u101 Z1894 101),(R (R Z3209 u110 110) u122 122),Z4034⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4136,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1219,(R (R Z2219 u108 108) u123 123),Z3577⟩,⟨Z459,Z1525,(R Z2645 u123 123),Z3866⟩,⟨(R Z643 u5 5),(R u101 (R u65 Z1692 65) 101),(R Z2880 u64 64),(R Z3965 u79 79)⟩,⟨Z972,(R u37 Z1959 37),Z3292,Z4052⟩⟩,⟨⟨⟨Z139,Z4152,Z139,Z139⟩,(R u121 Z1280 121),Z2385,Z3661⟩,⟨(R u106 Z500 106),Z1546,Z2681,Z3905⟩,⟨Z734,Z1775,(R u121 Z2939 121),Z3983⟩,⟨(R u21 Z1044 21),Z2016,Z3309,(R Z4071 u114 114)⟩⟩,⟨⟨Z183,Z1384,Z2416,Z3752⟩,⟨Z522,Z1572,Z2764,Z3926⟩,⟨Z795,Z1817,(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4017 u20 20)⟩,⟨(R u85 Z1107 85),Z2047,Z3337,Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4124,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1180,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3501⟩,⟨Z400,(R u85 Z1493 85),(R (R Z2487 u108 108) u110 110),Z3826⟩,⟨(R Z590 u44 44),Z1634,Z2840,Z3951⟩,⟨(R (R Z933 u81 81) u114 114),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4038⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4140,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1223,(R u37 Z2278 37),Z3613⟩,⟨Z471,Z1532,Z2649,Z3880⟩,⟨Z671,Z1712,(R Z2885 u64 64),(R Z3969 u79 79)⟩,⟨(R Z985 u81 81),(R u37 Z1970 37),Z3296,(R Z4057 u114 114)⟩⟩,⟨⟨⟨Z156,Z4156,Z156,Z156⟩,Z1331,Z2389,Z3668⟩,⟨(R u106 Z504 106),Z1554,Z2691,(R Z3910 u114 114)⟩,⟨Z777,Z1788,(R u121 Z2943 121),Z3990⟩,⟨(R u85 Z1060 85),Z2023,Z3316,Z4075⟩⟩,⟨⟨Z187,(R (R Z1392 u92 92) u123 123),(R Z2431 u79 79),Z3758⟩,⟨Z541,Z1586,Z2794,Z3931⟩,⟨Z816,(R Z1839 u44 44),(R u121 Z3132 121),(R Z4021 u20 20)⟩,⟨Z1129,Z2051,Z3352,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4128,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1197,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3522⟩,⟨Z405,Z1503,Z2613,Z3832⟩,⟨(R Z613 u108 108),Z1648,Z2850,Z3955⟩,⟨Z956,(R u37 Z1913 37),Z3245,Z4043⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4144 u114 114),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1227,Z2332,Z3619⟩,⟨Z488,Z1538,Z2655,Z3884⟩,⟨Z688,(R u106 Z1753 106),Z2900,(R Z3974 u79 79)⟩,⟨Z1027,(R u101 Z1986 101),Z3301,Z4062⟩⟩,⟨⟨⟨Z173,Z4160,Z173,Z173⟩,(R Z1339 u122 122),Z2394,Z3689⟩,⟨Z513,Z1559,(R Z2696 u114 114),Z3916⟩,⟨Z784,Z1799,(R u58 (R u57 Z2948 57) 58),(R Z4001 u114 114)⟩,⟨Z1076,Z2029,Z3321,Z4079⟩⟩,⟨⟨Z287,Z1400,Z2435,Z3763⟩,⟨Z548,(R Z1600 u79 79),Z2806,Z3936⟩,⟨Z821,(R Z1868 u108 108),(R u121 Z3144 121),(R (R Z4026 u20 20) u114 114)⟩,⟨(R u21 Z1140 21),Z2055,Z3417,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4107,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1157 85),(R u121 (R u106 Z2093 106) 121),Z3437⟩,⟨(R Z323 u5 5),Z1410,Z2470,Z3787⟩,⟨(R Z561 u79 79),Z1606,Z2815,(R Z3943 u20 20)⟩,⟨(R Z826 u79 79),(R u101 Z1889 101),(R (R Z3205 u110 110) u122 122),(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4133 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1215,(R (R Z2195 u44 44) u59 59),Z3570⟩,⟨(R u65 Z441 65),Z1514,(R Z2641 u123 123),Z3862⟩,⟨Z619,Z1659,Z2865,(R Z3961 u79 79)⟩,⟨Z969,(R u101 Z1938 101),(R Z3262 u123 123),Z4049⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1271 121),(R Z2354 u42 42),Z3654⟩,⟨Z497,Z1543,Z2678,(R Z3897 u79 79)⟩,⟨Z709,Z1771,Z2909,(R Z3979 u79 79)⟩,⟨(R Z1039 u92 92),(R u101 Z1998 101),Z3306,Z4067⟩⟩,⟨⟨⟨Z179,Z4165,Z179,Z179⟩,(R (R Z1364 u25 25) u59 59),Z2411,Z3724⟩,⟨Z519,Z1566,(R u101 (R u85 Z2745 85) 101),Z3923⟩,⟨Z791,Z1813,Z3052,Z4011⟩,⟨(R u85 Z1103 85),Z2044,Z3328,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4111,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1168 85),(R u121 Z2106 121),Z3465⟩,⟨(R (R Z352 u69 69) u79 79),(R u85 Z1478 85),(R (R Z2484 u108 108) u110 110),Z3820⟩,⟨(R Z587 u44 44),(R Z1630 u64 64),Z2837,Z3947⟩,⟨Z920,(R u101 Z1895 101),(R (R Z3210 u110 110) u122 122),Z4035⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4137,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1220,(R (R Z2220 u108 108) u123 123),Z3578⟩,⟨Z460,Z1527,(R Z2646 u123 123),Z3868⟩,⟨Z651,(R u101 (R u65 Z1698 65) 101),(R Z2881 u64 64),(R Z3966 u79 79)⟩,⟨Z980,(R u37 Z1961 37),Z3293,Z4053⟩⟩,⟨⟨⟨Z141,Z4153,Z141,Z141⟩,Z1288,Z2386,Z3663⟩,⟨(R u106 Z501 106),Z1547,Z2682,Z3906⟩,⟨Z743,Z1782,(R u121 Z2940 121),Z3985⟩,⟨(R u21 Z1049 21),Z2017,Z3312,Z4072⟩⟩,⟨⟨Z184,(R (R Z1389 u92 92) u123 123),Z2420,Z3753⟩,⟨Z528,Z1580,Z2765,Z3927⟩,⟨Z796,Z1818,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),(R Z4018 u20 20)⟩,⟨(R u85 Z1109 85),Z2048,Z3339,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4125 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1182,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3505⟩,⟨Z402,Z1496,(R (R Z2537 u81 81) u114 114),Z3829⟩,⟨(R Z591 u44 44),Z1635,Z2841,Z3952⟩,⟨(R (R Z934 u81 81) u114 114),Z1905,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4040⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4141 u114 114),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1224,(R u37 Z2285 37),Z3614⟩,⟨Z473,Z1533,Z2650,Z3881⟩,⟨Z680,Z1724,Z2889,(R Z3971 u79 79)⟩,⟨(R Z988 u81 81),(R u37 Z1971 37),Z3297,Z4058⟩⟩,⟨⟨⟨Z159,Z4157,Z159,Z159⟩,(R (R Z1336 u92 92) u122 122),Z2390,Z3670⟩,⟨(R u106 Z505 106),Z1556,Z2692,Z3911⟩,⟨Z780,Z1796,(R u121 Z2944 121),Z3993⟩,⟨(R u85 Z1062 85),Z2025,Z3317,Z4076⟩⟩,⟨⟨Z189,(R Z1393 u123 123),(R Z2432 u79 79),Z3760⟩,⟨Z542,Z1588,Z2799,(R Z3932 u114 114)⟩,⟨Z817,(R Z1842 u44 44),(R u121 Z3137 121),(R Z4022 u20 20)⟩,⟨(R u21 Z1130 21),Z2052,Z3378,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4129,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1202,Z2170,Z3524⟩,⟨(R u1 Z411 1),Z1504,(R (R Z2615 u49 49) u59 59),Z3854⟩,⟨(R (R Z614 u92 92) u108 108),(R Z1654 u92 92),Z2853,Z3957⟩,⟨(R Z957 u20 20),Z1931,Z3247,Z4044⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4145 u114 114),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1230,Z2333,Z3620⟩,⟨(R u106 Z489 106),Z1539,Z2658,Z3885⟩,⟨Z690,(R u106 Z1756 106),Z2902,(R Z3975 u79 79)⟩,⟨Z1028,(R u101 Z1987 101),Z3302,Z4063⟩⟩,⟨⟨⟨Z175,Z4161,Z175,Z175⟩,(R (R Z1340 u92 92) u122 122),Z2399,Z3716⟩,⟨Z515,Z1560,(R u37 (R u21 Z2710 21) 37),Z3917⟩,⟨Z785,Z1800,(R u58 (R u57 Z2950 57) 58),Z4003⟩,⟨(R u21 Z1077 21),Z2030,Z3322,Z4080⟩⟩,⟨⟨Z288,Z1401,Z2437,Z3764⟩,⟨Z554,(R Z1602 u79 79),Z2811,Z3937⟩,⟨Z822,(R Z1869 u108 108),Z3158,(R Z4027 u20 20)⟩,⟨(R u21 Z1141 21),Z2056,Z3432,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4108,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1159 85),(R u121 (R u106 Z2096 106) 121),Z3439⟩,⟨Z332,Z1413,Z2471,Z3789⟩,⟨(R Z563 u79 79),Z1611,Z2823,Z3944⟩,⟨(R Z827 u79 79),(R u101 Z1890 101),(R Z3206 u122 122),(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4134,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1216,(R (R Z2196 u41 41) u59 59),Z3572⟩,⟨(R u65 Z443 65),Z1515,(R Z2642 u123 123),Z3863⟩,⟨Z621,(R u37 (R u1 Z1666 1) 37),Z2869,(R (R Z3963 u20 20) u79 79)⟩,⟨Z970,(R u101 Z1941 101),(R Z3263 u123 123),Z4050⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4150,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1274 121),Z2382,Z3656⟩,⟨(R u106 Z498 106),Z1544,Z2679,(R Z3900 u20 20)⟩,⟨(R Z722 u110 110),Z1773,Z2910,(R Z3980 u79 79)⟩,⟨(R Z1040 u92 92),Z2009,Z3307,Z4069⟩⟩,⟨⟨⟨Z181,Z4166,Z181,Z181⟩,(R (R Z1365 u25 25) u59 59),Z2413,Z3745⟩,⟨Z520,Z1569,(R u101 (R u85 Z2746 85) 101),Z3924⟩,⟨Z793,Z1814,(R (R (R Z3077 u44 44) u59 59) u64 64),Z4013⟩,⟨(R u85 Z1104 85),Z2045,Z3329,(R Z4087 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4112,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1169 85),(R u121 Z2109 121),Z3467⟩,⟨Z363,(R u85 Z1481 85),(R Z2485 u110 110),Z3823⟩,⟨(R Z588 u44 44),(R Z1631 u64 64),Z2838,Z3948⟩,⟨Z923,(R u101 Z1896 101),Z3211,Z4036⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4138,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1221,(R (R Z2221 u108 108) u123 123),Z3579⟩,⟨Z462,Z1529,Z2647,Z3874⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 (R u65 Z1703 65) 101),(R Z2883 u64 64),(R Z3967 u79 79)⟩,⟨Z982,(R u37 Z1962 37),Z3294,Z4055⟩⟩,⟨⟨⟨Z150,Z4154,Z150,Z150⟩,(R Z1309 u25 25),Z2387,Z3665⟩,⟨Z502,Z1550,Z2683,Z3908⟩,⟨Z747,Z1785,(R u121 Z2941 121),Z3987⟩,⟨(R u21 Z1053 21),Z2019,Z3314,Z4073⟩⟩,⟨⟨Z185,(R (R Z1390 u92 92) u123 123),Z2425,Z3755⟩,⟨Z531,Z1583,Z2766,Z3928⟩,⟨Z797,Z1825,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),(R Z4019 u20 20)⟩,⟨(R u85 Z1111 85),Z2049,Z3341,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4126,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1191,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3506⟩,⟨Z403,Z1500,(R Z2564 u49 49),Z3830⟩,⟨Z596,Z1646,Z2842,(R Z3953 u114 114)⟩,⟨Z936,(R u37 Z1907 37),(R (R Z3236 u59 59) u64 64),Z4041⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4142 u114 114),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1225,(R u101 Z2322 101),Z3616⟩,⟨(R Z484 u42 42),Z1536,Z2652,Z3882⟩,⟨Z681,Z1728,Z2894,(R Z3972 u79 79)⟩,⟨Z1018,Z1983,Z3298,Z4059⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4158,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1337 u92 92) u122 122),Z2391,Z3677⟩,⟨Z506,Z1557,Z2693,Z3914⟩,⟨Z781,Z1797,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3997⟩,⟨(R u85 Z1066 85),Z2026,Z3318,Z4077⟩⟩,⟨⟨(R Z270 u5 5),Z1395,(R Z2433 u79 79),Z3761⟩,⟨Z546,Z1592,(R Z2802 u114 114),Z3933⟩,⟨Z818,(R Z1843 u44 44),(R u121 Z3138 121),(R Z4024 u20 20)⟩,⟨(R u21 Z1131 21),Z2053,Z3384,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4130,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1205 u20 20),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3525⟩,⟨(R u1 Z417 1),Z1511,(R (R Z2616 u49 49) u59 59),Z3858⟩,⟨(R (R Z615 u92 92) u108 108),(R Z1655 u92 92),Z2855,Z3958⟩,⟨(R Z959 u20 20),(R u101 Z1932 101),(R Z3258 u123 123),Z4046⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4146 u114 114),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1232,Z2343,Z3649⟩,⟨Z491,Z1540,Z2659,Z3886⟩,⟨Z692,(R Z1761 u114 114),Z2906,(R Z3976 u79 79)⟩,⟨Z1031,(R u101 Z1995 101),Z3303,Z4064⟩⟩,⟨⟨⟨Z176,Z4162,Z176,Z176⟩,Z1341,Z2401,Z3719⟩,⟨Z516,Z1561,(R u37 (R u21 Z2716 21) 37),Z3918⟩,⟨Z787,Z1801,(R u58 (R u57 Z2951 57) 58),Z4005⟩,⟨(R u21 Z1078 21),Z2031,Z3323,Z4083⟩⟩,⟨⟨(R Z296 u69 69),Z1404,(R (R Z2458 u44 44) u64 64),Z3775⟩,⟨Z558,(R Z1603 u79 79),Z2812,Z3938⟩,⟨Z823,(R Z1870 u108 108),Z3178,(R Z4028 u20 20)⟩,⟨(R u21 Z1142 21),Z2057,Z3433,Z4104⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
