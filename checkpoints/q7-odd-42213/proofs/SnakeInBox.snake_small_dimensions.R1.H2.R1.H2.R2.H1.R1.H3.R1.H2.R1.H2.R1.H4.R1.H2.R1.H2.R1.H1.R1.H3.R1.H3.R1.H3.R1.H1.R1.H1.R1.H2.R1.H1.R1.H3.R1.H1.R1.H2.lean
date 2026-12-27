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
private def s2540097 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 109961363914776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10847144907794593103878) (lf 57729796874249) (lf 131407143362735)) (node (node (lf 7379454317793297612932) (lf 13423149128) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 62126769446959) (lf 123709085573321) (lf 140204578824415)) (node (node (lf 30238650343447) (lf 16912449603) (lf 30238650343447) (lf 30238650343447)) (lf 4228358203) (lf 69825498701911) (lf 3227941)) (node (lf 103914386186389) (lf 1581121) (lf 1071983720075411622) (lf 3318163))) (node (node (node (lf 11074084997) (lf 10469531676) (lf 11074084997) (lf 11074084997)) (lf 792726454291169416) (lf 12175328519692063703106) (lf 141303419314385)) (node (node (lf 26939175837705) (lf 123157382692916) (lf 26939175837705) (lf 26939175837705)) (lf 132504104607917) (lf 8855378520966094717072) (lf 141304358772929)) (node (node (lf 819738705199775878) (lf 15772336214) (lf 819738705199775878) (lf 819738705199775878)) (lf 35738221977645) (lf 9371954918371161194702) (lf 3424565)) (node (lf 35736342749213) (lf 1153027620231151792) (lf 16712081641) (lf 3285391))) (node (node (node (lf 11208302727) (lf 12885426206) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 15906480325) (lf 1024053)) (node (node (lf 12013756563) (lf 15772074038) (lf 12013756563) (lf 12013756563)) (lf 103915996995749) (lf 188022797295686) (lf 3187075)) (node (node (lf 10330428900450345582600) (lf 138553901154406) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 139101174472877) (lf 123709957996704) (lf 3522881)) (node (lf 53330676293657) (lf 1646789) (lf 1941613) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 12885426211) (lf 84122371432583) (lf 84122371432583)) (lf 3288719375) (lf 16040845519) (lf 1711436585126035516)) (node (node (lf 86321931657349) (lf 139650862661696) (lf 86321931657349) (lf 86321931657349)) (lf 104465887019174) (lf 14698569883) (lf 3326223)) (node (lf 120407060603027) (lf 69823350956079) (lf 1892455) (lf 3293515)) (node (lf 319523) (lf 127007486189767) (lf 62129856897071) (lf 9664225296)))) (node (node (node (node (lf 1204359) (lf 10201423896) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 12101532530700077023240) (lf 9372026984762365821102)) (node (node (lf 112710479126669) (lf 1376363) (lf 112710479126669) (lf 112710479126669)) (lf 11215908654132681342992) (lf 123709085573265) (lf 1153061709118423230)) (node (node (lf 47832447000599) (lf 117661166649416) (lf 47832447000599) (lf 47832447000599)) (lf 12685107379) (lf 69825498701855) (lf 3309863)) (node (lf 846764701413228684) (lf 11806208975238779568160) (lf 66527500755017) (lf 3473761))) (node (node (node (lf 13221666949) (lf 123155772080156) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957384) (lf 1695939) (lf 9445818464107209818288)) (node (node (lf 7674638256168252850312) (lf 131953475846196) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607889) (lf 1728659) (lf 141304224686305)) (node (node (lf 963870385950048390) (lf 139652339056726) (lf 963870385950048390) (lf 963870385950048390)) (lf 68723839311917) (lf 1144037465621446862) (lf 3473719)) (node (lf 53328528793625) (lf 1153027620096835744) (lf 16712016041) (lf 3457393))) (node (node (node (lf 13355835527) (lf 14362001438) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 5436465223) (lf 17181909224)) (node (node (lf 15944596496403) (lf 139650191573046) (lf 15944596496403) (lf 15944596496403)) (lf 103366241173668) (lf 1540282755446259734) (lf 3260675)) (node (node (lf 88520954912905) (lf 16643981419) (lf 88520954912905) (lf 88520954912905)) (lf 139100905971869) (lf 140752589553824) (lf 3227975)) (node (lf 123705863938201) (lf 13758931077) (lf 16980517101) (lf 3441023))) (node (node (node (lf 110511187370119) (lf 15033172003) (lf 110511187370119) (lf 110511187370119)) (lf 4228243471) (lf 1712209) (lf 1153060609606910140)) (node (node (lf 10268876933) (lf 14362894422) (lf 10268876933) (lf 10268876933)) (lf 855784546461073558) (lf 53332555816989) (lf 3408153)) (node (lf 981886983818403986) (lf 69823216672815) (lf 1612349146718330950) (lf 3408215)) (node (lf 99517413531813) (lf 127007083520135) (lf 69826438291503) (lf 131951059927056)))) (node (node (node (node (lf 1089541) (lf 138548666662936) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 936859236700815496) (lf 62129856913489)) (node (node (lf 25840603766799) (lf 16912810108) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849705) (lf 132506252353741) (lf 141304359002353)) (node (node (lf 84023517546408279781031942) (lf 15772221512) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16845889723) (lf 105785658223678075989245982) (lf 3244331)) (node (lf 52231030431767) (lf 106115691421873) (lf 15638257865) (lf 3359079))) (node (node (node (lf 1543577607) (lf 131951865233436) (lf 1543577607) (lf 1543577607)) (lf 1433773) (lf 1679437) (lf 2056403)) (node (node (lf 1812111379) (lf 105565330604086) (lf 1812111379) (lf 1812111379)) (lf 12282405043) (lf 14161584277) (lf 141303956250817)) (node (node (lf 31337759301653) (lf 131956428636256) (lf 31337759301653) (lf 31337759301653)) (lf 106115557187765) (lf 1585320401457348688) (lf 3522875)) (node (lf 18143888220177) (lf 1614019) (lf 132506789159081) (lf 3375481))) (node (node (node (lf 7305658333200028598407) (lf 1925150) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218149) (lf 7449731143) (lf 17114833147)) (node (node (lf 29138736029701) (lf 117660629778496) (lf 29138736029701) (lf 29138736029701)) (lf 103366241058964) (lf 118211594469526) (lf 3449251)) (node (node (lf 84122707067016) (lf 17046683755) (lf 84122707067016) (lf 84122707067016)) (lf 1564735) (lf 15906709669) (lf 3424585)) (node (lf 106113677861009) (lf 56630151028807) (lf 139104396091565) (lf 83572547584016))) (node (node (node (lf 92919001325701) (lf 16643981347) (lf 92919001325701) (lf 92919001325701)) (lf 16040468655) (lf 53331750395977) (lf 2089087)) (node (node (lf 12147990677) (lf 15436636262) (lf 12147990677) (lf 12147990677)) (lf 35737953558553) (lf 12839492374438441861148) (lf 3522841)) (node (lf 51129237020685) (lf 140200686117051) (lf 13208364209916567142438) (lf 3539287)) (node (lf 11342749829) (lf 127008023044231) (lf 140203907735783) (lf 10200793112)))) (node (node (node (node (lf 4630618117) (lf 11275567132) (lf 4630618117) (lf 4630618117)) (lf 1035927981531652230) (lf 1044949476249731208) (lf 13577312605488510992432)) (node (node (lf 113811198713999) (lf 12080144436) (lf 113811198713999) (lf 113811198713999)) (lf 106114751766697) (lf 123709085524113) (lf 141304358969569)) (node (node (lf 118207768879239) (lf 139651399532616) (lf 118207768879239) (lf 118207768879239)) (lf 1548349) (lf 140202833862871) (lf 3391789)) (node (lf 86441664369572614550765582) (lf 106115557105825) (lf 132506789404841) (lf 3178861))) (node (node (node (lf 2617434119) (lf 286750) (lf 2617434119) (lf 2617434119)) (lf 128655344124076) (lf 7315496973) (lf 1728691)) (node (node (lf 12013707411) (lf 117659958689846) (lf 12013707411) (lf 12013707411)) (lf 12282388627) (lf 14094467220) (lf 9482770506747171569856)) (node (node (lf 10330320810210796666888) (lf 15435915366) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139100906021021) (lf 1585320401323032608) (lf 3408193)) (node (lf 53328528777233) (lf 1613893) (lf 1941739) (lf 3506553))) (node (node (node (lf 13745036271621) (lf 17046683678) (lf 13745036271621) (lf 13745036271621)) (lf 8707709976289488437388) (lf 14027448463) (lf 17114816699)) (node (node (lf 10268876947) (lf 15772155968) (lf 10268876947) (lf 10268876947)) (lf 1396149973103861782) (lf 6376104027) (lf 3178761)) (node (node (lf 17044376608787) (lf 139654083887216) (lf 17044376608787) (lf 17044376608787)) (lf 35738356211759) (lf 129757943185572) (lf 3162443)) (node (lf 1008894837687255184) (lf 56630687883271) (lf 9298240007368015970476) (lf 11275468816))) (node (node (node (lf 110511187435657) (lf 12215189558) (lf 110511187435657) (lf 110511187435657)) (lf 16040583343) (lf 53331750363153) (lf 210015244501054)) (node (node (lf 17044108140563) (lf 16107044931) (lf 17044108140563) (lf 17044108140563)) (lf 66524816023605) (lf 53332690034775) (lf 3440925)) (node (lf 85837127663781805736280076) (lf 140200551866551) (lf 1071984270166999238) (lf 3293533)) (node (lf 1368103) (lf 8486466157489704943750) (lf 140203907735727) (lf 100065759117336))))) (node (node (node (node (node (lf 1106053) (lf 117657945423896) (lf 1106053) (lf 1106053)) (lf 100617059377319) (lf 12101532530700077023300) (lf 140203773255855)) (node (node (lf 1155085) (lf 14362673238) (lf 1155085) (lf 1155085)) (lf 35737416605713) (lf 132505178595529) (lf 140204578824383)) (node (node (lf 47830836387863) (lf 16913031292) (lf 47830836387863) (lf 47830836387863)) (lf 4228341787) (lf 53332690001951) (lf 3309861)) (node (lf 88521223348365) (lf 35738356260913) (lf 1908841) (lf 3375457))) (node (node (node (lf 13221568645) (lf 13087506460) (lf 13221568645) (lf 13221568645)) (lf 1044931881915957412) (lf 1695949) (lf 9445818464107210014928)) (node (node (lf 6493974569610265067656) (lf 126455917625396) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751733905) (lf 8855446076609906966672) (lf 141304224751857)) (node (node (lf 963853893275631750) (lf 131955757547606) (lf 963853893275631750) (lf 963853893275631750)) (lf 35738221977629) (lf 1008928926708973774) (lf 3522869)) (node (lf 53328528793629) (lf 1153027620231151776) (lf 16175145161) (lf 3309935))) (node (node (node (lf 13355786375) (lf 548894) (lf 13355786375) (lf 13355786375)) (lf 7315234829) (lf 13758931085) (lf 2039929)) (node (node (lf 14161240211) (lf 131953610063926) (lf 14161240211) (lf 14161240211)) (lf 103915996995733) (lf 188022797295638) (lf 3195139)) (node (node (lf 88520954929301) (lf 139653412798566) (lf 88520954929301) (lf 88520954929301)) (lf 139101174472861) (lf 140752589668512) (lf 3547567)) (node (lf 53330676293649) (lf 13490495621) (lf 68727060930637) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 1597475) (lf 92918464454791) (lf 92918464454791)) (lf 7449485359) (lf 14966972559) (lf 139105067180221)) (node (node (lf 99516339658901) (lf 13422362691) (lf 99516339658901) (lf 99516339658901)) (lf 104465887019158) (lf 16846119067) (lf 3277077)) (node (lf 120409073885339) (lf 69823350956063) (lf 61029942616103) (lf 3342667)) (node (lf 1351717) (lf 113812943986823) (lf 69826572574799) (lf 13087408144)))) (node (node (node (node (lf 1597575) (lf 15771828248) (lf 1597575) (lf 1597575)) (lf 127005875314855) (lf 12101532530700077006856) (lf 9372022478413690945710)) (node (node (lf 918828891648401540) (lf 1925288) (lf 918828891648401540) (lf 918828891648401540)) (lf 11216124826914795126800) (lf 123709085556937) (lf 1153061708313116862)) (node (node (lf 47832446984211) (lf 123158724870216) (lf 47832446984211) (lf 47832446984211)) (lf 12685107355) (lf 69825364451415) (lf 3326247)) (node (lf 846764701413179532) (lf 11806208975238779502624) (lf 66528037642313) (lf 3490145))) (node (node (node (lf 13221798021) (lf 126454307012636) (lf 13221798021) (lf 13221798021)) (lf 1044931881915941000) (lf 1794255) (lf 9445818464106941382832)) (node (node (lf 7674638256168252833928) (lf 136351522422836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497320616) (lf 14698602707) (lf 141304224686273)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 68723839311901) (lf 1144036915530088654) (lf 3506487)) (node (lf 35736342749201) (lf 1597507) (lf 15638012073) (lf 3482023))) (node (node (node (lf 11208417415) (lf 15033171998) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 6376005711) (lf 2097401)) (node (node (lf 29138736029715) (lf 12885450816) (lf 29138736029715) (lf 29138736029715)) (lf 103366241173652) (lf 118211661586583) (lf 3293443)) (node (node (lf 720660063086346376) (lf 16644923512) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100905906333) (lf 1892579) (lf 3293511)) (node (lf 106113677893777) (lf 1613957) (lf 16175177933) (lf 3473791))) (node (node (node (lf 110512261111943) (lf 15435874339) (lf 110512261111943) (lf 110512261111943)) (lf 7449600047) (lf 53331750412361) (lf 140754468946108)) (node (node (lf 12147957909) (lf 15033172035) (lf 12147957909) (lf 12147957909)) (lf 35737953558581) (lf 68725987057741) (lf 3424537)) (node (lf 119859250946194) (lf 69823216672799) (lf 1612349146718330918) (lf 3424599)) (node (lf 11611218085) (lf 127008023109831) (lf 69826438094895) (lf 136349106503696)))) (node (node (node (node (lf 872488965) (lf 139648178307096) (lf 872488965) (lf 872488965)) (lf 127005338427527) (lf 8560226109437932765320) (lf 62129856716849)) (node (node (lf 9961593105863934074886) (lf 17047027838) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751783057) (lf 123709085556881) (lf 141304359002337)) (node (node (lf 100615582834835) (lf 131954818023496) (lf 100615582834835) (lf 100615582834835)) (lf 12550824091) (lf 123710025195735) (lf 3260715)) (node (lf 86441664234464075638292494) (lf 106115691421857) (lf 15638257833) (lf 3424615))) (node (node (node (lf 2617319431) (lf 136349911810076) (lf 2617319431) (lf 2617319431)) (lf 1532077) (lf 6241787981) (lf 2056371)) (node (node (lf 1812127763) (lf 12214362166) (lf 1812127763) (lf 1812127763)) (lf 12550840499) (lf 1720516) (lf 141303956119745)) (node (node (lf 18143619768329) (lf 136354475212896) (lf 18143619768329) (lf 18143619768329)) (lf 139101174472891) (lf 1585320401457348640) (lf 3277117)) (node (lf 35736342732825) (lf 1630403) (lf 136904835670185) (lf 3424633))) (node (node (node (lf 1122313) (lf 16107044894) (lf 1122313) (lf 1122313)) (lf 12684992653) (lf 14027448519) (lf 16980599003)) (node (node (lf 10182836931262867980292) (lf 123158187999296) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1499191) (lf 122060220711062) (lf 3514795)) (node (node (lf 87971199107208) (lf 17047576702) (lf 87971199107208) (lf 87971199107208)) (lf 35738356244535) (lf 15637979301) (lf 3457353)) (node (lf 123705863905425) (lf 56630687899719) (lf 16980484301) (lf 85771570872336))) (node (node (node (lf 110511187370117) (lf 16912449571) (lf 110511187370117) (lf 110511187370117)) (lf 12819226791) (lf 62128917192781) (lf 69826438225983)) (node (node (lf 12147925125) (lf 1925187) (lf 12147925125) (lf 12147925125)) (lf 66524816023607) (lf 12839492372788972978204) (lf 3326235)) (node (lf 51131384569877) (lf 106115691372719) (lf 1612349146650951718) (lf 3178845)) (node (lf 12148121765) (lf 7896134315035445444742) (lf 132507192058063) (lf 10200834072)))) (node (node (node (node (lf 4630683653) (lf 98966515908636) (lf 4630683653) (lf 4630683653)) (lf 97318121824421) (lf 647245) (lf 13577312605488510795824)) (node (node (lf 113261375774854) (lf 13087703092) (lf 113261375774854) (lf 113261375774854)) (lf 97318390276241) (lf 132505178546321) (lf 141304358969537)) (node (node (lf 118209782161559) (lf 123159664394326) (lf 118209782161559) (lf 118209782161559)) (lf 35738222026805) (lf 140202833862863) (lf 3178801)) (node (lf 1318945) (lf 141300197728433) (lf 136904835915977) (lf 3309933))) (node (node (node (lf 4764917767) (lf 1376286) (lf 4764917767) (lf 4764917767)) (lf 3288703013) (lf 14027432133) (lf 137454121795762)) (node (node (lf 14161191059) (lf 123157516910646) (lf 14161191059) (lf 14161191059)) (lf 837769598330101906) (lf 1605780) (lf 9482770504547611443392)) (node (node (lf 10330428900450345598996) (lf 15772467302) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 106115557138605) (lf 123710025113761) (lf 3440961)) (node (lf 53330676293661) (lf 1459208065340948484) (lf 1958123) (lf 3539321))) (node (node (node (lf 40133852209157) (lf 1376291) (lf 40133852209157) (lf 40133852209157)) (lf 1433647) (lf 14966972615) (lf 16846119099)) (node (node (lf 99516339626131) (lf 131954281152576) (lf 99516339626131) (lf 99516339626131)) (lf 1396146674501730326) (lf 6241869851) (lf 3211529)) (node (node (lf 32437673631771) (lf 138555109113976) (lf 32437673631771) (lf 32437673631771)) (lf 35738356211743) (lf 127558517031076) (lf 3195211)) (node (lf 1008911880453062808) (lf 98531217785703672605851654) (lf 1957999) (lf 98965710602256))) (node (node (node (lf 110512261177481) (lf 12886278208) (lf 110512261177481) (lf 110512261177481)) (lf 16040452239) (lf 62127843385361) (lf 1720444884026638398)) (node (node (lf 30238247673875) (lf 16107724912) (lf 30238247673875) (lf 30238247673875)) (lf 66524279119897) (lf 69825498701915) (lf 3522845)) (node (lf 85837127663781805736230924) (lf 140200551833775) (lf 1071984270166999206) (lf 3342685)) (node (lf 56628540203047) (lf 1646665) (lf 132507191861423) (lf 105563317338136))))) (node (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 96218610196615) (lf 12101424440460528091144) (lf 9372026984762366017742)) (node (node (lf 86321394720901) (lf 15033761888) (lf 86321394720901) (lf 86321394720901)) (lf 62126769446957) (lf 114912858284177) (lf 1153061709118554334)) (node (node (lf 30238247673863) (lf 17046683715) (lf 30238247673863) (lf 30238247673863)) (lf 1414164371881811994) (lf 69825498701903) (lf 3211559)) (node (lf 103914654638229) (lf 35738356228145) (lf 66528037642343) (lf 3408225))) (node (node (node (lf 13221601413) (lf 109961632350236) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 1679555) (lf 9445818464107210014896)) (node (node (lf 7674638247921714299016) (lf 12080472116) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607913) (lf 1761491) (lf 141304224751841)) (node (node (lf 963870386017198226) (lf 136353804124246) (lf 963870386017198226) (lf 963870386017198226)) (lf 68723839311925) (lf 1144037465621479638) (lf 3359031)) (node (lf 18144022437905) (lf 9445602264933595480224) (lf 16175145129) (lf 3342703))) (node (node (node (lf 10134610055) (lf 1597470) (lf 10134610055) (lf 10134610055)) (lf 90673421238059478307602444) (lf 15906480269) (lf 206716307046456)) (node (node (lf 7748434236364146507923) (lf 136351656640566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 99517816152213) (lf 188022327394326) (lf 3227907)) (node (node (lf 84122774184073) (lf 16107044971) (lf 84122774184073) (lf 84122774184073)) (lf 103915996946589) (lf 1153045214564843680) (lf 3178821)) (node (lf 88521223381137) (lf 13490495621) (lf 68727060930605) (lf 3359103))) (node (node (node (lf 110510650499207) (lf 13422362659) (lf 110510650499207) (lf 110510650499207)) (lf 4228243495) (lf 16040714383) (lf 141304224653501)) (node (node (lf 10537345173) (lf 13423370312) (lf 10537345173) (lf 10537345173)) (lf 100617260679318) (lf 1126021967331868826) (lf 3277079)) (node (lf 102265051635858) (lf 69823216705591) (lf 57731273252903) (lf 3178833)) (node (lf 1315075282931302404) (lf 127008023060679) (lf 69826572574767) (lf 109960827043856)))) (node (node (node (node (lf 1597587) (lf 131951596797976) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 114912455614661) (lf 1974385)) (node (node (lf 918828892453707908) (lf 16107503728) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783081) (lf 132505178579145) (lf 1148555359906676926)) (node (node (lf 47832447049751) (lf 126457259802696) (lf 47832447049751) (lf 47832447049751)) (lf 16845873339) (lf 52232909938719) (lf 3162411)) (node (lf 52231030448159) (lf 11806208975238511067168) (lf 16175145191) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 10469859356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385069) (lf 1794243) (lf 9445818463007429755056)) (node (node (lf 1204243) (lf 138550545711156) (lf 1204243) (lf 1204243)) (lf 8855234388183685070992) (lf 14430134419) (lf 141304224555201)) (node (node (lf 18143619768341) (lf 15033262176) (lf 18143619768341) (lf 18143619768341)) (lf 68723570745373) (lf 1843297) (lf 3522871)) (node (lf 53328528793617) (lf 565315) (lf 136905372803273) (lf 3506545))) (node (node (node (lf 13355901063) (lf 15435874334) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 7449747535) (lf 2040040)) (node (node (lf 15944596496389) (lf 13087801408) (lf 15944596496389) (lf 15944596496389)) (lf 99517749035156) (lf 122060220809414) (lf 3326211)) (node (node (lf 720660063086346376) (lf 16912449643) (lf 720660063086346376) (lf 720660063086346376)) (lf 7084401006900703232156) (lf 15906660549) (lf 3342663)) (node (lf 123705863938193) (lf 1630279) (lf 16175177901) (lf 3506559))) (node (node (node (lf 84122371432581) (lf 1925155) (lf 84122371432581) (lf 84122371432581)) (lf 11879702695) (lf 62127843434569) (lf 139105000063164)) (node (node (lf 99516339626117) (lf 15033983072) (lf 99516339626117) (lf 99516339626117)) (lf 31339772813337) (lf 53332555702301) (lf 3473689)) (node (lf 1286173) (lf 69823216607263) (lf 13208364209916567142438) (lf 3473751)) (node (lf 99517145063557) (lf 118211393151111) (lf 110620845065368920025317422) (lf 139647641436176)))) (node (node (node (node (lf 1409359877) (lf 10469228572) (lf 1409359877) (lf 1409359877)) (lf 127005875298439) (lf 1044945627757707400) (lf 62129454063665)) (node (node (lf 96216999387271) (lf 100067638165556) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607919) (lf 132505178579089) (lf 141304359002305)) (node (node (lf 118207768879251) (lf 136352864600136) (lf 118207768879251) (lf 118207768879251)) (lf 16845856923) (lf 140202833862875) (lf 3309867)) (node (lf 86441664369572614550798358) (lf 141300197744817) (lf 136905372803303) (lf 3457383))) (node (node (node (lf 4764803079) (lf 138548935098396) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 6241755205) (lf 1859795)) (node (node (lf 10134659219) (lf 13087719478) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 1720468) (lf 141303419248833)) (node (node (lf 31338296188949) (lf 138553498501216) (lf 31338296188949) (lf 31338296188949)) (lf 103916399665309) (lf 12986944728738600452128) (lf 3350935)) (node (lf 53328528777241) (lf 1728707) (lf 893035) (lf 3449251))) (node (node (node (lf 13745036271623) (lf 16643981342) (lf 13745036271623) (lf 13745036271623)) (lf 15906349229) (lf 14966989007) (lf 16980598971)) (node (node (lf 86321931657363) (lf 126456722931776) (lf 86321931657363) (lf 86321931657363)) (lf 34638441930791) (lf 999917328870719638) (lf 3547567)) (node (node (lf 87971199090824) (lf 136355548954736) (lf 87971199090824) (lf 87971199090824)) (lf 35738356244511) (lf 15906414757) (lf 3490121)) (node (lf 123708011454617) (lf 47833655336967) (lf 16980484269) (lf 9663922192))) (node (node (node (lf 110512261111941) (lf 17046683683) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 53331750395921) (lf 210015244632158)) (node (node (lf 6641530511650192507012) (lf 1597547) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524279136281) (lf 12839492374438441746460) (lf 3375389)) (node (lf 85835946946058649289785356) (lf 140200686117047) (lf 128108608413863) (lf 3244381)) (node (lf 12148056197) (lf 8486430125394151096454) (lf 132507192058031) (lf 11275534360)))) (node (node (node (node (lf 9463472261) (lf 100066027552796) (lf 9463472261) (lf 9463472261)) (lf 128104984289445) (lf 745549) (lf 13577312605488242360368)) (node (node (lf 1187857) (lf 109963242962996) (lf 1187857) (lf 1187857)) (lf 132503030833321) (lf 132506252353681) (lf 141304358904033)) (node (node (lf 118209782145171) (lf 126458199326806) (lf 118209782145171) (lf 118209782145171)) (lf 35738222026781) (lf 140202699612375) (lf 3211569)) (node (lf 18144022470681) (lf 141300197728417) (lf 136904835915945) (lf 3211631))) (node (node (node (lf 4765048839) (lf 12080021534) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 15906513101) (lf 1024121)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 1761367) (lf 9482761497348356702400)) (node (node (lf 10330428896601853558792) (lf 131956831289446) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115557138589) (lf 141302345490593) (lf 3473729)) (node (lf 35736342700049) (lf 13758963909) (lf 1925347) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 12080021539) (lf 40133852274697) (lf 40133852274697)) (lf 3288719399) (lf 16040714439) (lf 2072701)) (node (node (lf 10537312403) (lf 136352327729216) (lf 10537312403) (lf 10537312403)) (lf 11437260579666835849238) (lf 16846151899) (lf 3211535)) (node (node (lf 50029859676187) (lf 139654620758136) (lf 50029859676187) (lf 50029859676187)) (lf 69823350956087) (lf 129757540286628) (lf 3244363)) (node (lf 1008911880453062800) (lf 98531217821735768159698950) (lf 69826572574823) (lf 100065222246416))) (node (node (node (lf 110512261243017) (lf 1376323) (lf 110512261243017) (lf 110512261243017)) (lf 8781505959783715618958) (lf 62128917192721) (lf 141304358887615)) (node (node (lf 47830433718291) (lf 16643981379) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023577) (lf 53332690034719) (lf 3490079)) (node (lf 88521223397525) (lf 864796144299327662) (lf 1044962122311188646) (lf 3211615)) (node (lf 56628540137479) (lf 57729796874311) (lf 140203773452495) (lf 10201096216))))) (node (node (node (node (node (lf 1597573) (lf 126454038577176) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 12101532526851584983048) (lf 8855513644349823500462)) (node (node (lf 95118293082253) (lf 15436415078) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446929) (lf 132506252353743) (lf 1153061709118554302)) (node (node (lf 47830433718279) (lf 17047249022) (lf 47830433718279) (lf 47830433718279)) (lf 12819341499) (lf 53332689936415) (lf 3227943)) (node (lf 846764701413228692) (lf 11806208975238779568176) (lf 62129454243913) (lf 3440993))) (node (node (node (lf 11074183301) (lf 117658213859356) (lf 11074183301) (lf 11074183301)) (lf 1044928033423917192) (lf 1794253) (lf 8892402629997261095088)) (node (node (lf 7674638256168252850316) (lf 15772057652) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030800529) (lf 1794259) (lf 141304224751809)) (node (node (lf 963870386017198214) (lf 138552827412566) (lf 963870386017198214) (lf 963870386017198214)) (lf 35738221912093) (lf 1144037465621479630) (lf 3424567)) (node (lf 35736342749209) (lf 1153027620231053472) (lf 16712016073) (lf 3375473))) (node (node (node (lf 11208351879) (lf 13422362654) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 1062963875027648652) (lf 17181909224)) (node (node (lf 1220629) (lf 138550679928886) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 1540282755446259734) (lf 3252619)) (node (node (lf 88520954929289) (lf 16108052592) (lf 88520954929289) (lf 88520954929289)) (lf 139100905971885) (lf 1153045214564843680) (lf 3227973)) (node (lf 106113677893785) (lf 1679557) (lf 13429734148749316948012) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 14362001443) (lf 92919001325703) (lf 92919001325703)) (lf 7449468967) (lf 8781650092566125265038) (lf 140754468946156)) (node (node (lf 99516071190661) (lf 14362001475) (lf 99516071190661) (lf 99516071190661)) (lf 104465886920854) (lf 68725987057755) (lf 3375385)) (node (lf 119857237680274) (lf 69823216705567) (lf 61029808136231) (lf 3359063)) (node (lf 1315079680977813508) (lf 118210990497927) (lf 69826438291535) (lf 126453501706256)))) (node (node (node (node (lf 106662426886276) (lf 136349643374616) (lf 106662426886276) (lf 106662426886276)) (lf 100617059360903) (lf 1044949476249747652) (lf 62129856946257)) (node (node (lf 17043571204103) (lf 16644374648) (lf 17043571204103) (lf 17043571204103)) (lf 97318524493969) (lf 114912724066449) (lf 141304359002361)) (node (node (lf 47832446984199) (lf 13422649416) (lf 47832446984199) (lf 47832446984199)) (lf 12819325083) (lf 69825364418591) (lf 3195179)) (node (lf 34636696870935) (lf 11806208974138999439392) (lf 16712016103) (lf 3539297))) (node (node (node (lf 1105927) (lf 15771861020) (lf 1105927) (lf 1105927)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 2056419)) (node (node (lf 1543675923) (lf 139650057355316) (lf 1543675923) (lf 1543675923)) (lf 8855301943827497320592) (lf 14698569875) (lf 141303956250849)) (node (node (lf 13745439023113) (lf 15772418144) (lf 13745439023113) (lf 13745439023113)) (lf 95509714816837451367415836) (lf 53332690051153) (lf 3309881)) (node (lf 53330676293663) (lf 581699) (lf 136905372803241) (lf 3252619))) (node (node (node (lf 13356032135) (lf 876574) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 6375989319) (lf 17181909224)) (node (node (lf 29139004497941) (lf 109964048269376) (lf 29139004497941) (lf 29139004497941)) (lf 846776247694688404) (lf 122060220809366) (lf 3350935)) (node (node (lf 87971199107220) (lf 16913358972) (lf 87971199107220) (lf 87971199107220)) (lf 9298023808194401632412) (lf 15906709701) (lf 3375433)) (node (lf 123708011454621) (lf 47834058006599) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 92918464454789) (lf 16107044899) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 62128917192783) (lf 140754468831420)) (node (node (lf 10537312389) (lf 15435874371) (lf 10537312389) (lf 10537312389)) (lf 66524279136309) (lf 68725987057693) (lf 3490073)) (node (lf 51129505521685) (lf 106115691405495) (lf 1612345848116068390) (lf 3490135)) (node (lf 12148088997) (lf 127007486173319) (lf 110621361574202983892762670) (lf 85772107743256)))) (node (node (node (node (lf 4630585349) (lf 10469269532) (lf 4630585349) (lf 4630585349)) (lf 1035923583082487942) (lf 1044949476249747592) (lf 13577312605488510992464)) (node (node (lf 113809185431687) (lf 105565196386356) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849681) (lf 132506252353737) (lf 141304358969585)) (node (node (lf 100615582834823) (lf 138551887888456) (lf 100615582834823) (lf 100615582834823)) (lf 9224227824150620029082) (lf 123710025162959) (lf 3326251)) (node (lf 86441664369572614550798350) (lf 141300197744801) (lf 132506789404873) (lf 3506535))) (node (node (node (lf 1543626759) (lf 139648446742556) (lf 1543626759) (lf 1543626759)) (lf 1925295) (lf 7315628109) (lf 1859763)) (node (node (lf 10403094675) (lf 109963377180726) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 14094467220) (lf 9482770506747171700928)) (node (node (lf 31337759285257) (lf 139653010145376) (lf 31337759285257) (lf 31337759285257)) (lf 139100906021045) (lf 1585320401457250336) (lf 3375425)) (node (lf 35736342732817) (lf 1859779) (lf 909419) (lf 3473785))) (node (node (node (lf 40133852209159) (lf 16912449566) (lf 40133852209159) (lf 40133852209159)) (lf 15906218125) (lf 16040730831) (lf 17114816731)) (node (node (lf 99516071190675) (lf 12885778496) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973103861798) (lf 1794139) (lf 3383707)) (node (node (lf 1269787) (lf 138554572243056) (lf 1269787) (lf 1269787)) (lf 69823350956091) (lf 129757943185604) (lf 3539273)) (node (lf 123708011454609) (lf 56630687948871) (lf 15906480301) (lf 9663963152))) (node (node (node (lf 92919001391241) (lf 12080971828) (lf 92919001391241) (lf 92919001391241)) (lf 12819226767) (lf 62128917192777) (lf 210015244632126)) (node (node (lf 1237015) (lf 1925315) (lf 1237015) (lf 1237015)) (lf 35737953542169) (lf 1826911) (lf 3391773)) (node (lf 85837127663781805736280084) (lf 140200686117039) (lf 131407143297191) (lf 3277149)) (node (lf 810742502202318980) (lf 8486466154191170060422) (lf 140203907735759) (lf 98966247473176)))) (node (node (node (node (lf 10000343173) (lf 105563585773596) (lf 10000343173) (lf 10000343173)) (lf 128104984289417) (lf 745551) (lf 13577312604388730732592)) (node (node (lf 26939175854089) (lf 117659824472116) (lf 26939175854089) (lf 26939175854089)) (lf 106114751766673) (lf 8855446076609906966728) (lf 141304358904001)) (node (node (lf 118209782145159) (lf 14362173526) (lf 118209782145159) (lf 118209782145159)) (lf 68723839311931) (lf 140202699579599) (lf 3391797)) (node (lf 18144022470673) (lf 869299194305052832) (lf 128108608430249) (lf 3244399))) (node (node (node (lf 10134560903) (lf 12214255646) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 14027432077) (lf 991285)) (node (node (lf 14161207443) (lf 12214689846) (lf 14161207443) (lf 14161207443)) (lf 11363464596172608667668) (lf 52232641372183) (lf 3162371)) (node (node (lf 10330428900450345598984) (lf 136354877866086) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 139101174472885) (lf 140752589668560) (lf 3506497)) (node (lf 53328528744465) (lf 13758963909) (lf 2056427) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 12214255651) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228259887) (lf 13893165199) (lf 68726792364093)) (node (node (lf 12147925139) (lf 138551351017536) (lf 12147925139) (lf 12147925139)) (lf 105015642742935) (lf 14967070875) (lf 3293455)) (node (node (lf 10404369013426501148690) (lf 139654889193596) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738356146207) (lf 129757942939812) (lf 3260747)) (node (lf 303139) (lf 118211393167559) (lf 62129856897103) (lf 105562780467216))) (node (node (node (lf 7379382255801213173892) (lf 1597608) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1450033) (lf 101553901283135817486237712) (lf 141304358756543)) (node (node (lf 17044108140551) (lf 16644595832) (lf 17044108140551) (lf 17044108140551)) (lf 11511056563710617616408) (lf 53332690001999) (lf 3522847)) (node (lf 103914654638235) (lf 1144019871287689390) (lf 1071984270166769830) (lf 3244383)) (node (lf 10846928735012479320070) (lf 44535120453641) (lf 140203773452463) (lf 13087473688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25860d0835b0711 0x13024b1c2f310f1 0x1614461496587a6 0xc643364967917a) (w 0x1bac3da878692d3 0x25b615882e292d7 0x8e24b7c36b0cf1 0x131a1b8c37106ee)) (q (w 0x4fc37386d70ece 0x22a4b9c50312e3 0x140c26349758886 0x25e628f84cc92ef) (w 0x1d3c4bdc7c70ecd 0x25fe3e3872492fb 0x4ec4c0c2d90dce 0x1f063e187c09307))) (q (q (w 0x4ea4c2c6370af5 0x177433b49878212 0x262e0f782ce9313 0x2924c6c6390962) (w 0x25e217808d012e 0x199a4c7c6310d09 0x264e32989918b92 0x5f60be80b702c9)) (q (w 0x1b9a4cac30b02d5 0x2666261899792f6 0x1dac36887c90cf1 0x266e033888e8da3) (w 0x267633386310969 0x199a4cfc10d05b1 0x1f1c3e249a18ca2 0x269608684c49347)))) (q (q (q (w 0x143c4d3c6d10985 0xf7c26949a9821a 0xf0c25b49ab8a2e 0x40c4bb49ad81e6) (w 0x22a42e488ac92ef 0xf040f7855e935f 0x1bde3e186f69363 0x26ce32886950cd5)) (q (w 0x237a4dac0eb0969 0x23824dbc69b0d1e 0x26de4db895f0d4e 0x236c4dcc5c91341) (w 0x26f646f88e11377 0x223444989b91121 0x26fe3df875a9373 0x26ca4e0c6510cd5))) (q (q (w 0x204440989c3867e 0x271e3e38782938b 0x272e29b89c98f8a 0x1a4c32883470cd5) (w 0x273e3478646939b 0x1912390c7b50e41 0x14da2b1c6770ac6 0x161430e49d18f06)) (q (w 0x1b4c3c5853693a7 0x1a5446e49d58e7e 0x26de4db895b12ba 0x275e3ca87ab0ed9) (w 0x155a4ecc3c10829 0x16ac2ab49db8b92 0x271e4e3876693bb 0x277e36b87670981))))) (q (q (q (q (w 0x15f24f0c9c70981 0x1e343c549e38416 0xe2a4f2c73f0f17 0xf9426849e793aa) (w 0x27ae36987cc93d3 0x12ca4f6c9cb0cf1 0x194433449ef877a 0x27ce1ae867893e3)) (q (w 0x1cda4fac2f305ad 0x1a4c4e049f78f8e 0x27ee4bf873693f3 0x206a2d6c5ad0c9d) (w 0xa6411c49fd81d6 0x28061de84ba93ff 0x1522501c2a50751 0x17043364a05892e))) (q (q (w 0x282617582be940f 0x1e9a505c0eb10ed 0x16cc3264a0d8f8e 0x28462e4866e941f) (w 0x22ba509c9e10a6d 0x3ac4544a1581d6 0x1c543c08760942f 0xb9250cc22f0842)) (q (w 0xad41654a1b8412 0xa941d04a1d81be 0x28861f3800e943f 0x1c5a511c33f0cd5) (w 0x12d238bc22f0d9e 0x8241734a25894a 0x7a41b883a0944f 0xd243354a29867e)))) (q (q (q (w 0x28b632a82389457 0xb2a4fec0e513f9 0x91c11c4a2f8562 0x1c7e3e1871e9463) (w 0x19ba47fc8ff001d 0x37425d4a338b9e 0x28aa51bc3bd146b 0xae40074a398ca2)) (q (w 0x28f61a482ca9477 0x80c1734a3f81e2 0x290e1bc82389483 0xe344fbc9f70f89) (w 0x291e31c84b8948b 0x29260f783c1059e 0x292e45081d5112d 0x19aa510c3b31441))) (q (q (w 0x1ed43d9453d8a7a 0x1e42526c73b0f67 0x18e417247918f8e 0x293e32984e48f8f) (w 0x8ba528c5c90c49 0x28343e247158e2a 0x177433d89d30f8b 0x167c106822893a7)) (q (w 0x294e1248238941b 0x82c1f48a3b05c9 0x12bc0b084e49477 0x12be0f7822482c3) (w 0x130a52ac9f71311 0x1e0c3b3c6d70ece 0x3a52cc53714af 0xac451e4845908a)))))) (q (q (q (q (q (w 0x296e2808a58947b 0x29762d882a50451 0x71e0e383430751 0x297e1f583e11211) (w 0xb5a530c9fb0711 0x3840aa4a6386ba 0x299e1e0855a94cb 0x1932534c65b0c75)) (q (w 0x6bc3f84a6b8aea 0x1b4c3b784c094db 0x1ed43b54a6f8e56 0x1304538c7c90ed7) (w 0x29d61b1838c94e7 0x1ed43a84a77835e 0x102453cc7870ea3 0x1a1253ec53714f7))) (q (q (w 0x1ed43934a7f8ca2 0x19e416b87278f92 0x1c443d786c49503 0x9442ec4a838002) (w 0x8aa542c5570ab6 0x2a1e2ec824b04a2 0xb32544c3470471 0xcdc5444a47948e)) (q (w 0x2a2e15882cc9513 0x155a546c5010981 0x174c2ac4a8f8ba6 0x2a4e17582d69523) (w 0xce619c834b0471 0x27b254ac9c90cf1 0x1b324f6c3630a12 0xad406246cd8d9e)))) (q (q (q (w 0x1b3e15b863a818b 0x1dba32dc4ab0cb6 0x2a663958a978f1a 0x8e254dc3510cf1) (w 0xd745494a9d856e 0x2a7e23b85369527 0x14ca550c9e50711 0x11dc29c49e193c2)) (q (w 0x18ac12586229547 0x1b4c39582da954b 0x196411c46d38ede 0x25ce0818972954f) (w 0x1bc23aac78d0ea9 0x11f429b46f18daa 0x1b1c36280009553 0x9cc13683a08d8b))) (q (q (w 0x29a62558a688d8f 0xb8a555c0f70275 0xb22556c211153a 0x1b543964aaf8562) (w 0x2ac610382388e5b 0x19da559c2f114c5 0x1b543914ab586a2 0x1c8e541822e8dab)) (q (w 0x14e2541c1f3155d 0x11dc4464ab794f2 0x2aee23b84029573 0x1082388c711045d) (w 0xcc411c475d8eba 0xd1419a8238957b 0x1ea63d587a8957f 0x9c1654ac18f12))))) (q (q (q (q (w 0x2b1612682ca9587 0x2b1e17b82f11129 0x2b1c45882ed112d 0x2b263518648958f) (w 0x1bb43a9c7ab0ea5 0x30606082ba9597 0x1f62566c0850315 0x25ac29c4acf80ba)) (q (w 0x2b4e2ea855895a3 0x2b560e081b5103d 0x1afe36086bf0001 0x1312360c6d30989) (w 0x42456bc987132e 0x1dbc4f5867495b3 0x27ae0da85328edf 0x2a9a56dc3750d0d))) (q (q (w 0xbc443d4aa78b7e 0x82c43d4add90f2 0x25ce0d4897295bf 0xc5a375c7b50dd5) (w 0xd6c16e4ae1856e 0x2b96328868695c7 0x502573c103107d 0x1cdc1c74ae980b6)) (q (w 0x2bb606384b495d7 0x156a577c0290965 0x1c9416d4af18796 0x271c29b46d78dae) (w 0x2b2c09f4725898e 0x2bce32088909597 0x224a57ac3cb0975 0x18ea57bc8830a02)))) (q (q (q (w 0x22c257cc4a90572 0x22424f4adf95be 0x2bee0e280a30152 0x127a57ec4770e49) (w 0x2bfe05480a3087e 0x220a4d4c36b1351 0x12942674b01899e 0x10844df877c9607)) (q (w 0x3dc262477d8a22 0x2c16143838a937f 0xd3a55ec33b1579 0x170430c4b07849a) (w 0x2c2e25284b69613 0x2c3628783630cf1 0x2c3e1e9850f098d 0xe9c1d182931579))) (q (q (w 0xea414f83709623 0x91c1644b138746 0x2c5612586690c66 0x19d258bc47b0811) (w 0x1f1430e4b198bba 0x2c6e3da87c88f8b 0x9bc1bf82330555 0x8c4119837e8557)) (q (w 0x2c7e2a5857c963b 0xc0914b218b1e 0x1acc3254b23800a 0x2c9e28b84cc964b) (w 0x2b0e1588ac3155d 0x2ca608e84ad09a1 0x2af2595c11d11fd 0x1f6a596c33f129e))))))) (q (q (q (q (q (q (w 0x169c3264b2f88f6 0x15c44eb84c49663 0x13402782e49667 0x2cde22e8608966b) (w 0x2ce62f385e91431 0x15ea4bec97d080d 0x166c3264b3b8a96 0xb8c1398216967b)) (q (w 0xb3259fc6390f8e 0x2d0607381550042 0x15225a1c50f12dd 0x2c6c3c94b458916) (w 0x1e563d587949637 0x1eae24385170a8d 0x56404780910e45 0x67c0ca819902b6))) (q (q (w 0x176c1e68580811f 0x67e2c7864c8123 0xb341658307160d 0x2c1e31982ca8e47) (w 0xdbc1b982a10471 0x15f25a3c3a30752 0x1ec25a4c1f9079a 0x2d362618b4b92f6)) (q (w 0x8e25a7c6ad0cd5 0x29c42614b5186de 0x2d4e1ba82e094e3 0x28c25aac5c90cd1) (w 0x29c45a14a3184de 0x2d66021857c96af 0xb2c16882b31461 0x3ac25b4b5b8752)))) (q (q (q (w 0x2d7e011855a96bb 0x15645b0c6370591 0x2d9623d840a96c7 0x15225b3c6370599) (w 0x11140464b69887a 0x1b363668000888b 0x15f25b5c51309a5 0x15c25b6c54b0b1a)) (q (w 0xc1c1bf4b6f87a6 0x290e1bd8a4296e3 0xb825b9c1f50599 0xdec3438b7584ea) (w 0x9cc1724b778ca2 0x19ea5bcc2b112da 0x17741c58b7b93ee 0x25b45bc8b7096fb))) (q (q (w 0x2dfe1f4841696e3 0x4a2562cac50599 0xb9a002c0050006 0x176c3464b8186a2) (w 0x1d063a187409707 0xe2a5c2c7cf0716 0x9b41734b8786c6 0x2e2e521896c9713)) (q (w 0x2c325c6c3d30add 0xb2a538c50f14e2 0x25b25b8c2b116e2 0xf4c5994b8f86ea) (w 0x2ddc5444b338bba 0x2a9c3434b778562 0x2e4e1e084b69723 0x11e02080470145))))) (q (q (q (q (w 0x49609380090249 0x19ea093c04b05c1 0xf4c2ee85711636 0x1e4e3da8792972b) (w 0x1ed61a083330471 0x2b925cbc50f1079 0x1a1a5ccc7b504e2 0x152c2bc4b9b8c66)) (q (w 0xdcc5c483a6973b 0x2e7e2ed85809713 0x2a9a37fc7430dfd 0x2e8634586890bf2) (w 0x267431c85550599 0x267607589b50976 0x291658683631489 0x2e8e333862f0ab9))) (q (q (w 0x2d6c31985b90cd1 0x2d6e19f83a30596 0x182a4bac02512e9 0x16ec302460b8b76) (w 0xfe61d983f88c0b 0xfd2303c5bb0c0d 0xecc1f943f58766 0xfde1d983f687e7)) (q (w 0x1762304c5bb0c11 0xc4c06045d98b72 0x2cde2dd8b368183 0x171a2d6c6af0b59) (w 0x7840ff45c78b6a 0x8060f0820083ff 0xf721ddc3ad0775 0xebc1ed43dd875e)))) (q (q (q (w 0x17be2db85ee87b7 0x7922f6c5b70bd9 0x77c0f341e583be 0x79e0358a0c83bf) (w 0x2c52506c103161d 0x16e45434b0f868e 0x28ee1d98a3a950f 0x2e521cdc39b1731)) (q (w 0x161c5994b158b0e 0x2ce62db8b389667 0x204bc00b012d 0x1b0c00046cb8d96) (w 0x636480008d87 0x8ba364c70d045d 0x1c4c117470d8e1e 0x91638c8244845f))) (q (q (w 0x1082182c7310609 0x1d6c210470f8eb2 0x1c663af84208e27 0x1082398c7610841) (w 0x1f0c12244218ec6 0x1bbe3c686ee848b 0x1bea37ec78d0df9 0x1d0c18246fb8e86)) (q (w 0x1b263de86c8860b 0x1b0a387c7bd0e1d 0x1efc38646c38f7e 0x1c4e3df87128e1b) (w 0x1c1a380c7af0e01 0x1ebc3a347078f5e 0x1d1e3d787488e87 0x8ba000c7a10001)))))) (q (q (q (q (q (w 0x1e8438c422f8f42 0x1b7e3c086de8e33 0x1de23a4c7810e95 0x1e04365474b8f02) (w 0x1cc63c087308d97 0x1bca370c7350dc1 0x1cd438546f38e6a 0x1cd647b800e8e17)) (q (w 0x3a214c429001d 0xec400743b5876a 0x1d66431800e8763 0x3a3adc8f5001d) (w 0xecc00743ab8756 0xede1db800e8767 0x3a212c425001d 0x21fc007442d885a))) (q (q (w 0x1d86472800e8ebf 0x3a3b1c8cd001d 0x241c00747799206 0x1e3647d800e8f03) (w 0x3a3d0c8e9001d 0x23c400747af916a 0x1efe3ff800e8f7b 0x3a3e1c8ed001d)) (q (w 0x1f8c00747ff9136 0x3e411800e8fc7 0x10ba006c00d085d 0x2c2174007800e) (w 0x10be55682e68017 0xe6a411c1af13d9 0xc04b43918722 0x45c0898762812f)))) (q (q (q (w 0x12a41e183b48737 0x20d2431c4b50976 0x23fa43fc323064a 0x252c003800b001a) (w 0x45c08983b09137 0x45c08988fe916b 0x23961ad899e919b 0x1f3c474c72d05b1)) (q (w 0x172c248862291db 0x145428d800a91e3 0x23de12a866a91eb 0xb32157c26f055d) (w 0x240e0f788fb856a 0xe22483ca4305c5 0x3a43af49ed949a 0xbe444a4aad81b2))) (q (q (w 0xf4c4514b9585e6 0x17c43124b99913a 0x17744514ba58b32 0x7b41664ba79152) (w 0xed25d5c2b11753 0x14fa5d6c7c70412 0x44c3af4baf890e 0x44c3ff4bb1822e)) (q (w 0x82c2bd4bb3822e 0xe441bb83a6976b 0x17044b443918f6a 0xa4c14f8b50976f) (w 0xe9a5dcc3a90746 0x1ed41498bbb86e6 0xe441d14bbd9772 0x16042ed86768723))))) (q (q (q (q (w 0x7045514bbf8c5e 0x9bc13b80a29783 0x2f1601382c89787 0x28b255bcab70815) (w 0x28b6337866b0496 0x8e25e3c6510d11 0x1b1214fc29f0526 0x13ec33c4bc981f6)) (q (w 0x11bc23984209797 0x2f3e319866c979b 0x14ca5e8c0cd0281 0x16dc30c4bd389fa) (w 0x43724bd58b6a 0x272429941118222 0x2f5e07d82d88dcb 0x21625ecc4fb0a65))) (q (q (w 0x226a5edc83f06ea 0x19543354bdd8a3a 0xcbc117873297bf 0x600086e2845f) (w 0x232197c4e917b1 0x17742b546e38886 0x2f6607884b48e67 0x142433d4be1894a)) (q (w 0x3cc1d54be386d6 0xf7c4bc4be581be 0x2f9e06486ca92f3 0x1d8a5f4c5dd0ad1) (w 0x2fae003800b001a 0x19e25f6c695178d 0x16dc30b436786ce 0x4145e44bef8b6a)))) (q (q (q (w 0x2fc606384b89793 0x19e25f9c10105b1 0x47c5954bf59346 0x97c13186769657) (w 0x97c131867a97ef 0x2fee063814097f3 0x11fe23f870f0ec9 0x1de23b2c69114fd)) (q (w 0x34a5fec11f023a 0x9742b540018002 0xcfc51740d384c6 0x300637887ba97ff) (w 0x1d72601c5f10c55 0xcfc5574c0588d6 0x30261ba83a0980f 0x231c45886ab1185))) (q (q (w 0x1ddc06484f29817 0x30363ae87190d8a 0x240447c86ab1195 0x3046319866a981f) (w 0x16dc33a4c13859e 0x305e1ab8678982b 0x3066348869511b5 0x306447086ab12b1)) (q (w 0x237c34f895e9837 0x66260dcc1b12ae 0x1912130c25f04c2 0xf942bc4c1d9802) (w 0x14dc2268674983f 0xac1d84c218a0a 0xc7c1aa83889847 0x27a625289e8984b)))))))) (q (q (q (q (q (q (q (w 0x1ee2613c0f30ef1 0x3c425c4c298eaa 0x29343224c2b894a 0x13c26a4a4d871e) (w 0x2fae46c8bea985b 0x29fa617c5050cf1 0x17444f84c318bee 0x270261ac3471867)) (q (w 0x341d94c378d22 0x1cc43cd85c69873 0x30ee3d285ec8f37 0x30f62fa82110af5) (w 0x34003800b0f41 0xdcc1d047a19242 0x14dc53c840a987f 0x3106195883294f3))) (q (q (w 0x2e4a621cb2b099d 0x47c2684c4581be 0x129426a4c4787ce 0x29ee53d85389893) (w 0xee43788bfb1615 0x2fee29b8a790f1e 0x312e375873b0711 0xe32626c9a30cf5)) (q (w 0x19543364b7b96f6 0x31464bf82d8989f 0x314e34f83711741 0x315637687530815) (w 0xa8414a83711721 0x194c3354b918d3e 0x31662ed867498af 0x226a62dc3cd09a5)))) (q (q (q (w 0x12d262ec483091a 0x19543344c5f81be 0x1b96372867898c3 0x192a631c3b9080d) (w 0x2c6114c658d2e 0x141427d873098cf 0x141427d875c98d3 0x144626c851098d7)) (q (w 0x2aba626cc4d0f05 0x1a3c5e34c6d84a2 0x31c6229849e98df 0xa8615082950471) (w 0xb3261acc3506e1 0xf3426a4c738c66 0x14da63bc0f718eb 0xb4263cc14112d6))) (q (q (w 0xf9c61c4c7b867a 0x314439b4c3987be 0x31fe06f83b298fb 0x14d630f8ac10a69) (w 0x3142640c4a51359 0x126c20b4c8386ba 0x8c207406580ca 0x37c25b4c85882e)) (q (w 0x132e2658b3e990f 0x181a59fcbc50595 0xfc2084bc584f2 0x322e25683b49913) (w 0x14cc4e4c9c90ce9 0x323e2e789a0991b 0x32460788abf0595 0x2122636cc6d0cd1))))) (q (q (q (q (w 0x115c3044c938202 0x100c2278536992b 0x15c09f4c9788d6 0x34e069838c9933) (w 0x326e080835b05b1 0x15a264ec0530449 0x29a64fc44d0892 0xe3a00ec0a9003a)) (q (w 0x141c29b40a78506 0x328e10182e09943 0x2b8a652c51d0999 0x29ac2bd4ae38202) (w 0x2f40b54a6b8af2 0x32a6281883a994f 0x130a655c78b0f71 0x11e429b4cad821a))) (q (q (w 0x43c1004caf837e 0x316662c86269963 0x2202659c0f705cd 0x12042a34cb592ca) (w 0x32de352864a8a8f 0x152265cc6990c95 0x116c1fc4cbb8932 0x35c034875e997b)) (q (w 0x2d045d8814f02a6 0xbe44b188770562 0x17241888668997f 0x9bc58782ad0472) (w 0x2c3e445833f0752 0xdcc3da8a2d0751 0x2c3c43b82ef10f2 0x32fc43d86ad1976)))) (q (q (q (w 0x2c3e598888f1116 0x2c3c65dc63d1121 0x21da587cb31111e 0x21e405f82ef188a) (w 0x1cc0348bb10ebe 0x2cc4447814f02aa 0x330631e888e988b 0x3a45d84cc39662)) (q (w 0x21dc17788791712 0x1ab41d187b5067e 0x330c4488cbf10f6 0x223c4458b0f188a) (w 0x268c4c44b0f9662 0x32fe52a838a988b 0x32fc1958cb71121 0xa1c4438cb91126))) (q (q (w 0x223c2d6888d167a 0x330e43c896306b6 0x221c4498363197d 0x16b44468b3d1972) (w 0x32dc14388910656 0x14fa2d6c5ad111a 0x45c4314cbf8d52 0x16b46604cc58286)) (q (w 0x74c3ec81d510f6 0x66c41d81c91032 0x33145058b70998f 0x33260ea867110ee) (w 0x199a665ca0b0595 0x2ddc6364ccd8d52 0x224c34989070ca2 0x331466388911992)))))) (q (q (q (q (q (w 0x223c17c88770562 0x1f6443d8cc30b5a 0x74c0ea883b1032 0x222c587819b0392) (w 0xac415e8cca8b5b 0x31b628784c2961f 0x2de407b811b1106 0xa1c1c5873712f6)) (q (w 0x1aa4449888d06c6 0x1f6441d819b0d26 0xc640ea887b03a6 0x26744458b0f1512) (w 0x330e505814e961f 0x330a662c2b105c9 0x2ec2661c2bd161e 0x2c3c6618cc79682))) (q (q (w 0xdd41c84b0f8562 0x13440218aac8723 0x46c252814f02a6 0x1ed41508bba9987) (w 0x223a5a3cb470666 0x21dc65b8cc98c7e 0x1e542b44b0f961e 0x32dc4474ccb8eda)) (q (w 0x267443b82ef199f 0x267658788790d5a 0x267443d8963199d 0x2c3e65d899d961e) (w 0x2c3c668c64b111d 0x33560cf888699a7 0xe2c39b89a31312 0x224c4468363050e)))) (q (q (q (w 0x334c66086990d5e 0x20643ec887b0656 0x7240e981d51076 0x334e4ce88910336) (w 0x1f241e9876b0991 0x143c0cf8b43110e 0x1d7c08a883b1106 0x331a5a1c03f01ee)) (q (w 0x18e45ae4cc78562 0x335e5a0802316bb 0x2d0c43b8a0b02aa 0x53c0aa8cc710f2) (w 0x21dc65c88931416 0x2204587888f0c82 0x334c4ce88910b5a 0x26762f88b908b5b))) (q (q (w 0x2d62587c6411415 0x1a6c3254b438082 0x2e465f4888c96b3 0x22445f4c6a70c95) (w 0x223c669c641198f 0x336617582ef10f6 0x2ec40a9804105c9 0x2bca66dcaad01d2)) (q (w 0x2e7c33d4af38d4e 0x1e0c1e989a3110e 0x29f6280853714fa 0x1a5c4f382871119) (w 0xc8c281888f0c96 0xdd443d883b05f2 0x6e423c8a7d1126 0x220417387d906a2))))) (q (q (q (q (w 0x1a402080610086 0x220c0a9863700a6 0x21e46618bb119b6 0x3a42d6888519b2) (w 0x29f60728819155a 0x2bcc3274b9f8b06 0xbac177887b111e 0x152c5a14cc3973e)) (q (w 0x223a66cc589110e 0x29f466c8cdb8c9a 0x2ec40a980691102 0x2ab45cf8cc310f2) (w 0x2bcc43d4a7d81d2 0x12ea5cfc87905d6 0x33665d88cc38046 0x53c0aa82ef10f2))) (q (q (w 0x33640aa4cdd94fa 0x334c43d4cd9829e 0x223c66c887905d6 0x193253eca7d19ba) (w 0x1040a84cd38b06 0x33765d88cd985ca 0x12a4325875f173e 0x21ea5cfc4b50c72)) (q (w 0xbac4498cdf96b2 0x46c41d88790a12 0x16b444284a5099e 0x32a44414ce189ee) (w 0x33862d6888519c2 0x224a671c47714b1 0x338c446869714e2 0x22040a880f71076)))) (q (q (q (w 0x14ca672c3c30046 0x339425d4ce794ae 0x66c2d6888510f6 0x192c6708b9f14fa) (w 0x21e2672c64b15e6 0x21ec0a882eb0236 0x129425b8af30046 0x2e7c67288830c96)) (q (w 0x2943108c70973f 0xdfc213808d04de 0x19fc2938b1d03ba 0x13c02482b705ce) (w 0x133c6238b3507da 0xf3c392462189a2 0x90c1af818f1432 0x11dc29a89e70872))) (q (q (w 0x640098a78831f 0x100c1e98cd48033 0xa0414287148487 0x5740ac818f0d96) (w 0x20ec23b801902b6 0xbc444887d10b6 0x168444640198336 0x1bec0bd81770032)) (q (w 0xc8c0cd85330f1e 0x169c44040198b06 0x188400cc8830032 0x21ec17588790c9a) (w 0x31c2d6888515e6 0x3a453e81430292 0x2e7c0728819155a 0x129400c864c82b3))))))) (q (q (q (q (q (q (w 0x192c579815910f6 0x29f406385ad110a 0x2e7c0728819155a 0x1f243c9856a8033) (w 0x160c0aec67b02b3 0xd8c41d418f8bba 0xc1221cc1f9031e 0x1c1441d870d02b6)) (q (w 0xa0414287cf03fe 0xd445be867b031e 0x222442d843905ce 0x1774169802f0336) (w 0x63e252862082b7 0xee43c387510485 0x1f1c23b84b30a6e 0x221c2cd82151102))) (q (q (w 0xc8c0c7888302b6 0x1a8c449887b111a 0x192c2c1868f0d4e 0x20640cd88850c9a) (w 0xbac5f4887a82b7 0x13bc448815b10f2 0x5242d688850032 0x2ab40748a7d0286)) (q (w 0x33845cf80e51032 0x52665585368033 0xe4200cc0191991 0x1a54572415b8d2a) (w 0xc163558b468487 0x192a1c8c97b12c9 0x1f1c26844398d46 0x1a41da45358236)))) (q (q (q (w 0x13dc2818b008c43 0x140c1e9872493cf 0x12b44414a7d88ee 0xfd2579c50313ce) (w 0x13442678b0188b6 0x15a25bec4ad168f 0x19ea5cfc5df07a2 0xd8c2848c718bba)) (q (w 0xed459a84d299ab 0x140c4f38af31106 0x162444349e789ee 0xac25d4af39102) (w 0x18e44da4bb19762 0x6443b80eb0596 0x154c4b18cda99c3 0xb340158c2319ba))) (q (q (w 0x26d425d86390952 0x3ac670833f10f6 0x12ea611c01910ee 0x18e41668cdb8aa6) (w 0x21da66ec87701d6 0x3374670c019136a 0x258c447864d0032 0x336c326496390f6)) (q (w 0x3ac1588cdb859a 0x1ae45d88b8a99bb 0xac41668ac519ba 0x3ac2d6888b12c6) (w 0x16b6611801910ee 0x2d040aa803f0ebd 0x12a4165839d029e 0x32ea35cc0eb0c72))))) (q (q (q (q (w 0xfc0aa49639846 0x1ae46704b41829e 0x6600c88770b5a 0x643258963111d) (w 0x16b65b3855a8033 0x206235cc5851119 0x117c04d49638686 0x308e2ea866c9763)) (q (w 0x1a2266ec63f10ed 0xcfc65d4ce189ee 0x17340f9855899cb 0x33ae2c5888c99d3) (w 0x14da676c10d0ecd 0x2a32677c1af0a06 0x152c2ac4cf1879a 0x33d62d0864899e7))) (q (q (w 0x220c67bc0f70985 0x3c46488a2516f2 0x1e1429984ef1032 0xac40e0888b0ed2) (w 0xbdc43b838115ba 0x2dd23b4c0190fea 0x29c441d4b7584f2 0x224c67dc0f719f3)) (q (w 0xac44458c9116f2 0x2894441838115ba 0x21dc277881901e2 0x33f600c87f505ee) (w 0x83c25a84a90245 0x2de467e837b05c2 0x206464880f1144a 0x21dc158888b09de)))) (q (q (q (w 0x1fd41c08add05ee 0x33ec4414cfd8032 0x224c5bc8a2519f7 0xbdc43b838115ba) (w 0x33ea67fc0190fea 0x2d4079875f023e 0x2b745bc889319fe 0x1fd417b88770702)) (q (w 0x3cc3af4cfb8032 0x339c4414cff816a 0x1d7a680c0f7023a 0x2a2c6808d0383ea) (w 0xdec170820f19fe 0xac40e08b7919f6 0xbdc43b838115ba 0x83e67e80190fea))) (q (q (w 0xac467dc0f316e5 0x704680875e99ff 0xbdc43b8cfd19fe 0x643fa838115ba) (w 0x28405187d89a03 0x20c1c5813904fe 0x1e3c0bd87410de2 0xd443918533018e)) (q (w 0x11401f82e103b6 0x14b407b8d010096 0x1da437b865d0382 0x324440c832b19fa) (w 0xe0456e82b1041e 0x1fd417b88771116 0x27c3ec40a18032 0x40c0cc80470272)))))) (q (q (q (q (q (w 0xe2c13f883b03b6 0x1e3c3a086f10dfe 0xd44172852d0a66 0x20c67f80df0ebe) (w 0x25b439180c702f6 0xcac0e0865d0142 0xac41078c911032 0x21dc445838115ba)) (q (w 0x33f400c87f505ee 0x1342023c7690dee 0x11c441809f894a 0x1c8c06f875f166a) (w 0x324467f80a112da 0x2b74158888b041e 0x1fd417b88770702 0x3342023c65d0032))) (q (q (w 0x643fa80a185fa 0x6661e084ba82f7 0xf4c44382111641 0x220423b8725079a) (w 0x5ec351888d0332 0x2de407b8a251106 0x70444582cb1512 0x21dc1c08add0562)) (q (w 0x1fd417e888f05ee 0x5ee02388910032 0x83e07980df0ebd 0x1fd417b887702f6) (w 0x854590417b8032 0xac4093896c8ed3 0x11dc2098880824f 0x1f343c5853708d2)))) (q (q (q (w 0x17242aa888d19aa 0xc44336883b0aa2 0x2de417282390082 0x290c44982b1166a) (w 0x1f62648c88b03e6 0x3356234847d0152 0x19443478b770cd5 0x18341558cd499fb)) (q (w 0xaac21c888c8557 0xfc41d81db1046 0x5ec093852d008a 0x224451f82fd111e) (w 0xe0456e82b1008e 0x643fa82f710ee 0x324444341db9126 0xb945448215155e))) (q (q (w 0x222c67e81db16f2 0x11c44882b10382 0xbf4447817b024e 0xe0456e82f710ee) (w 0x131a023c0190fea 0x2e6c5a9417b87a6 0x337a0edc2110bfe 0x2e6e66082ab808e)) (q (w 0x1862648c3431365 0x270c43b4cd584fe 0x2244155888f05f6 0x21ec00c87f51736) (w 0x12c3af42ab808e 0x2e6e17182e1016a 0x7cc11c4cdf8562 0x2cfc66f837306de))))) (q (q (q (q (w 0x21ec4458bff180e 0xbd443c82b1008e 0x643fa82fb10ee 0x21dc672888f1976) (w 0x643fa888f05f6 0x29aa66fc04710f6 0x221c67ec58f0a96 0x1ac43254d018bba)) (q (w 0x341e2c786489a0b 0x130c07e81070d99 0x92c1d04d098842 0x332e66584c69a17) (w 0x19d4680c5db1a01 0x11dc29b87831346 0x221a358c6b1111a 0x19d432485dd0b1e))) (q (q (w 0x11dc29b87831346 0xaac4498cdf0d62 0x2232686c04710f6 0x337c3588d0d19ea) (w 0x11c43d82ab1126 0xaae5988880808f 0x15ba023ccdf008e 0x129425946b193ae)) (q (w 0x337e0d4883a93af 0x11e00c87f5008e 0x2a9a050c0a110f5 0x290c345868916ea) (w 0x12dc2a982cc99eb 0x223c32684a5041e 0xbdc43b82b105fa 0x643fa8add10f6)))) (q (q (q (w 0x11c41d85031106 0xc08f89e69a1b 0x20ec28188831a1a 0xbdc43b82b1008e) (w 0x643fa8add10f6 0x3436284883a93cf 0xd9433b4d0f9126 0x343c5ac89e686cb)) (q (w 0xdd46874d11808e 0x21dc67289e69a27 0x1fd4688888f05f6 0x2e6c5174d158032) (w 0x345468bc2b1167e 0xbd443b88791a26 0x279c688888f05f6 0x11e00c87f5008e))) (q (q (w 0x2d924f3c3c10965 0x25ec2624b6580ba 0x344e1e984c49a23 0x339468acb25111d) (w 0x4e2672c047110a 0x143c3b34d199332 0x28c268ec6e71a37 0x11a430e4d1f86de)) (q (w 0x9b410b4d218a82 0x347e68f8aae9a47 0x1fd443c82f519a1 0x19bc65d4d258032) (w 0x8e41288b25111e 0x3494557837306de 0x11c4428ce51116 0xbd468b88789a4b))))))))) (q (q (q (q (q (q (q (q (w 0x1fd4692864b111e 0x32ea672cce50032 0x3496359888f0d5a 0x3396023888519ca) (w 0x2ef2693cb1b0ced 0xbec68a4bbd83ae 0x643fa8ce510ee 0x284672c047110a)) (q (w 0x21da050c0190fea 0x2b7443d82f71a2e 0x345600c87f519ca 0xb84093819f042d) (w 0x223c17b88770562 0x339456e887b05fa 0x2dca10bc0190fea 0x143c58a4d1781da))) (q (q (w 0x474441883b06c6 0x2cc44408d170ebe 0x8d4108834f110e 0x34540fc82170462) (w 0xac44b6812705c2 0x224c56e82f710ee 0x1a94357888d0d32 0x21ec17e888f0142)) (q (w 0x221400c87f519ca 0x33e44414217808e 0x36c5b880f7023a 0x224c1588d170ebe) (w 0x21dc56e80a10d32 0x21ec17e888f05ee 0x221400c87f519ca 0x83c39140db808e)))) (q (q (q (w 0x21dc56e82b101b6 0x223c05086a505ee 0x1fd4672887b05fa 0x85c02388850032) (w 0xd3e08f809e81b7 0x220458aca0d1075 0x26243e4876b1662 0xac459a8769110e)) (q (w 0x2b7406d82f710ee 0x85c1a886af111a 0x223c05086991126 0x1fd4672887b05fa) (w 0x11e02388850032 0x2cd4023834f1105 0xbdc43b82b101b6 0x1fd4672887b15ba))) (q (q (w 0x13e467340198032 0x78416b404789ce 0x36e08484c48143 0x85e1d08c3f16a1) (w 0x18ea3b4c97f0f61 0xd744824add8a96 0x12cc01484b496a3 0x29960388a6499cb)) (q (w 0x1f8267cc1b50a71 0x14c02e82290546 0x16cc2ce83f49a2b 0x34a6067813a9a2f) (w 0x34ae17881c10275 0xe32696cb511195 0x1b442644d2f85e2 0x2dc1d54d318a1e))))) (q (q (q (q (w 0x138467284b51a67 0x14041ae86d09a6b 0x34e62d7887c9a6f 0x160c201847711f2) (w 0x34ee3a983ad075e 0x1dc269ec3af01b5 0x3a469948e991d2 0x34fe31f88fc9a67)) (q (w 0x12ea6a0c63d1201 0x22626a1c0ef0786 0x162c55d4d458c7e 0x35126a3c3ad075e) (w 0x2d441c44d4997ca 0x19b433383190d22 0x23bc2fa8b3a96a3 0x160c0fc85631512))) (q (q (w 0x18fc32289f51132 0x25fc4d187b306ba 0x1a4439b873b120a 0x23cc336866716a2) (w 0x1aa44c8456385e6 0x19126a6c4e31a97 0x238a5a5c0db1696 0x19142c58d4f93ce)) (q (w 0x151624e85449aa3 0xebc4d24d538d52 0x22640fa82ce934b 0xf842bc4d558c7e) (w 0x30c25a43e18bfa 0xacc15a81689aaf 0x356e0f782d09ab3 0x5a26aec5f10d09)))) (q (q (q (w 0x1b426afc30b0692 0x35861d78a8d0a02 0x34c608683af1a61 0x17dc6b1c51b0d15) (w 0x359e0f6887c9acb 0xcf6185833d02d1 0x19ba6b4c25103ed 0x1f40a84d6b8686)) (q (w 0x35be1a1866a9adb 0xb4415a81ed0755 0x30a43224d718596 0x35ce2aa84b89853) (w 0x36a6bac1ef10f9 0x19a26bbc7b112f6 0x35e62ea86510682 0x7926bdc30b0cd5))) (q (q (w 0x3bc1d541e58e02 0x1ec46a84701816e 0xbd41d780db12f6 0x177469385689aa3) (w 0x35fe18582ca9afb 0x36060f7854b14cd 0x157a6c1c0b71aad 0x12e26c2c8e30782)) (q (w 0x22626c3cd490796 0x352431f8d551abe 0x34d41d58d870c72 0x5a26a4cd831a82) (w 0x26543354d559af6 0x357e3478651132b 0x239c6bdc4a519c9 0x24141ae83ab1ac2)))))) (q (q (q (q (q (w 0x18c44ca4d5f9abe 0x26561d586a519ca 0x26564ca8d5f11d5 0x232a6afc6130cf5) (w 0x34d46a488fd132a 0x23a469e49959166 0x19540b548e98212 0x34d41a186a70cd6)) (q (w 0x361e6a488fd132a 0x4ea6c4c6a70cd5 0xc546c44997932e 0x26546c381690616) (w 0xc566a488fd1a6a 0x2656267845b09a1 0x13126c3c1d5029d 0xd6c3724d89932e))) (q (q (w 0x265c2644d8b8382 0x265e51288e68993 0x363608082ed05b1 0x2b5a6c7c59b0c8d) (w 0x2b5e08483af036a 0x232a18acd830629 0x8a468a827f071e 0x4fc0298d3b10fa)) (q (w 0xf0c6b3802c9a2b 0x238c25a80c3076a 0x1d043b681f91a2a 0x424378813f00a6) (w 0x1dc437d81790106 0x289447383af01b6 0x55c320889917ca 0x23ac0da890109de)))) (q (q (q (w 0xebc08486c11042 0x22645f28a2511ce 0xb2a041c9010c82 0x2f9404183191ab2) (w 0x20e48086411132 0x2f946b889030679 0xbb4465887d1132 0x59a041c08305e2)) (q (w 0x1ff469984b50186 0x8c0aa40838106 0xeac3808af48187 0x352447e83150106) (w 0x1c046ab88b31a6a 0x23f469a88b30106 0xe22041c3151a92 0x6bc299415798fa))) (q (q (w 0xc560d4853282f3 0x35f219eca6f133d 0x67c4774701875e 0x193a63ec70114df) (w 0x31f268ac6af1a72 0x192c35988cb06ba 0x23f40418d1511f2 0x363263ec8b31a92)) (q (w 0x334c63e4d1586d6 0x21f263ecd4911fa 0x1a643244d338b52 0x31f44828d331a6b) (w 0x20e6a488fd0106 0x31f6266804d099d 0x1bf43954d39894a 0x40464d835b032a))))) (q (q (q (q (w 0x34cc32646fd85e2 0x352622a800a9a77 0x13426abc5c90ab1 0x16a43244d598096) (w 0x35c602e813e9acf 0x2f163428bc50d11 0x155a380ccd30e01 0xd746b04d7d8782)) (q (w 0x360e28089f29ac3 0x25ec6c8c9a51085 0x232c34a89009b27 0x1ee432282f30c7a) (w 0x36566a3858b0eaa 0x365447c86911a81 0x8a26cbc8e31b2b 0x18f46074d9980ce))) (q (q (w 0x1db43a98d471ac2 0x238c6cb8905151a 0x25bc4214d97875e 0x2a3454b87cd0a02) (w 0x1a546a04d9b875e 0x36764658d9b120a 0x291a6cfc0eb0975 0x1bc469580c71aea)) (q (w 0x1ff408480db0ee2 0x18fc44c83c11b3e 0x23f46cb8d9d075e 0x2c2a523c8b31a76) (w 0x291c4738d758782 0x1ff43788d2b018e 0x36544824d979166 0x365c47182d906ba)))) (q (q (q (w 0x23f445982f50e5a 0x23ba6cac7fd1a76 0x7bc2c48225041a 0x9fc6ba887d11c6) (w 0x34ac1c68053018e 0x25fc3778737027e 0x70417a82d90e56 0xd6c4214d978b06)) (q (w 0x18fc32288991b2e 0x239c0418d950f76 0x1ff445982f5148e 0x30a26cacd3b11fa) (w 0x353c614cd470b16 0xbd431e8c0f094a 0x353e25289ee9a8f 0x23f26cbc1bf1551))) (q (q (w 0x291c4738d951a8e 0x351e69d87fd1166 0x365632a84e302d1 0x2c0a2b1c5c90ac5) (w 0x4044214d9d81ee 0x22cc3fe8d471b43 0x368e07284b49a8f 0x129431f89b51131)) (q (w 0x368a6d3c8e71b4b 0x369c47e4da9894a 0x36ae25289b49b4f 0x34ec5238da71a8d) (w 0x351e2418418948f 0x23f26d3c6310cd5 0x137c6aa4da59b4a 0x12d26aac6510012))))))) (q (q (q (q (q (q (w 0xc4c6bf4dad89c2 0x3ac6d6800902d2 0x28aa189c63f1132 0x22641898da30c62) (w 0x20c31e863f1202 0xc4e5238d3b11fa 0x356a6bfc7b10c89 0x36be31e8901067e)) (q (w 0x594185830f0741 0x23e46d782a501e2 0x36c617a8c2910fa 0x16c452e804f00c9) (w 0x31c4cb406580d6 0x1bc44bd813b134a 0x161432287bb0f62 0x4040d4806511f2))) (q (q (w 0xa8c0f3884311de 0xf9c4ec406585ea 0x34f432288e70b06 0x1e0c3c3897b0f66) (w 0x13c20b41e785ea 0x11f447c85b114ba 0x6fc0f3853708d2 0x238c03580650fc2)) (q (w 0x239a032c0091b62 0x19443e41e793ae 0x288a032c7fd1a8a 0x35045f080091b2a) (w 0x36ba4cbc63f1132 0x208456b887d018e 0x241448088991922 0x239c280863d0c7e)))) (q (q (q (w 0x1ff403282f5132e 0x265e6a088fc80cb 0x138c0b549a59a76 0x5924ecc0090caa) (w 0x2764004866b0616 0x36c60418a47134a 0x129433581810969 0x291c04189d91b62)) (q (w 0x35545e34181934a 0x226416c8a3906a2 0x1dc431f89050e5a 0x239c0848d3d1ac2) (w 0x19446589a50302 0x291c18987fd05ea 0x22cc69d88fd0106 0x35346a888f880cb))) (q (q (w 0xd3427089b50ffa 0x199c185825502d2 0x5a61c08d950cd6 0x24141ae8d311085) (w 0x240b486930303 0x22cc69d88fd0106 0x35120b4c06511d6 0x5a446586ad1446)) (q (w 0x1944758d3b11fa 0x5a604180091b2a 0x15242a184411a91 0x60446543138cce) (w 0x18c418986ad0d26 0x3946d684b50976 0x22cc04188f30392 0x60603288eb02d2))))) (q (q (q (q (w 0x1ab43498d2d11d1 0x28e4482431385ea 0x23a431f835d1132 0x2842474c31305ea) (w 0x369c6a849d98686 0x232c1a189d911f2 0x6043fe831311d2 0x22cc69d88fd02d2)) (q (w 0x59a032c06511d6 0x240b3416989be 0x240b48c7c82cf 0x35120b3c16709c2) (w 0x5a647384a517b2 0x59a0c0c63118f9 0x23f403288e702d2 0x1bf2032c0831a76))) (q (q (w 0x2da43374083834e 0x1ab40ea854282cf 0xfc41068b6c82d3 0x162c2c488f911de) (w 0x34ec032899689bf 0x13860d3838880cb 0xa9431646fd86b6 0x15642e48d4091d3)) (q (w 0x6624cbc87d03de 0x33346a049d981d6 0x18bc31a84b30a9a 0x169443e4997932e) (w 0x12d24cbc997148f 0x19541504b698952 0x88c13983a696db 0x31862e48c609a5b)))) (q (q (q (w 0x156a698c4a91725 0x18c45114d498a96 0x240425988cb0626 0x1bc409d863d0366) (w 0x239c08480db0ee2 0x31c078882113ae 0xf0425d82f5075e 0xc4e45989d90ffa)) (q (w 0x1ec26a6c6ad1445 0x232c17986451b26 0x18c425288e71a9a 0x22cc6a0858b096a) (w 0x265c47c831311c6 0x6cc6d0813a9a83 0xa8c1d44d5185ea 0x232c19f86ad03ae))) (q (q (w 0x101c02e87e11aa2 0x1eec3dc86f10eaa 0x18f4480864510fa 0x3c43fe882105ea) (w 0x162c1d683af01d6 0xc4c6a088e3018e 0xc4e459899711f2 0xeb628a865709c9)) (q (w 0x265e22a84570d15 0xeca189c3131a89 0x18c43334d4198fa 0x10ec21e8d518966) (w 0x35864bf8c9a9aab 0x364e189864b11f9 0x18726cac35d05b1 0xcf26d0c28708f6)))))) (q (q (q (q (q (w 0x9542ec433d86d6 0x29bc38088f89b5b 0x1acc48288cb06ba 0x22cc6c986990d5e) (w 0x31f2189c31311fa 0x3641d546b38956 0x29be2ce864c8e03 0x186a6c9c7510e75)) (q (w 0xd7433b4db18f52 0x36d64e5867a9b67 0x2aa380c0e90e01 0x19326dbc4950112) (w 0xcfc6a24db98b5e 0x23f44808c0f1422 0x18f4465860d1a76 0x157a607cd3b11fa))) (q (q (w 0x18f447e4dbb8796 0x36fe2c186449b7b 0xbd44bf8c9b1085 0x303c69d88fd1166) (w 0x7b42e48dba9b83 0x18f42c1887d1202 0xbd46e087b10c8a 0x36ee69d88fd1166)) (q (w 0x1bf418c898b10f9 0x23f445982f50e6e 0xad44218d611a76 0xbd45f28dbb0756) (w 0x303c69d88fd1166 0x15643178b509317 0x1724523887d03de 0x1eec3a0863d1202)))) (q (q (q (w 0x34ec47e88b305ea 0xc4c4758c0f0382 0x7bc26f8d8496a3 0x24042e4887d0b06) (w 0xbd45a886450c7a 0x262c69d88fd1166 0x21f414884ae89bf 0x4fc5aa80531512)) (q (w 0x1a4432881f9148e 0x241436089010de2 0x42469b863d0ee2 0xebc26f88e71a7a) (w 0x23f445982f511e6 0x23ac60781c11a76 0x34ec47e8d450626 0x30a40cc88e2895f))) (q (q (w 0x22cc17a84af11f2 0x34ec47e831311d6 0x208456b81e689bf 0xf0426f80c701e2) (w 0x30a4471863f1132 0x22cc17a84af11f2 0x34ec47e831311d6 0x12be2fd862483cf)) (q (w 0x14ca26fc1bb0711 0xfd426648f38a06 0x291e6c888b29317 0x23e256bcd3b1a7d) (w 0x27644718c290ac6 0x79c3fe88b30376 0x34ec47e831311d6 0x26944e188cb0ca2))))) (q (q (q (q (w 0x33ba2b1cad71132 0x1e0c3f0884308fa 0x61c4bd88f9038a 0xd240718a47186e) (w 0x23ac0f387fd00ca 0x26944e188cb0626 0x2082032cad71132 0x2412032c0650ac6)) (q (w 0x23ac45980651b36 0x3ac3fe40658626 0x22cc177889903ce 0x22646d78d3b11fa) (w 0xbcc177887d1196 0x34ec47e88b300ca 0xc4e1e089d680cb 0x79c3fe8d3b1b49))) (q (q (w 0x133a032c06511ce 0x18d42ab41e78956 0x1f8606b89028ac7 0x22ce2ad8d690aad) (w 0x82c11349a58c6a 0x2b5e06c8d30948f 0x2d4608b806902a5 0x2f9631f8d9f1131)) (q (w 0x303e5f2864d11f9 0x303a614c11719b1 0x2f9447e4c0f9a66 0x1aa45084be5981e) (w 0x17243488666981f 0x1a3c3254cd98ca2 0x34ce1ba82e69a63 0x1c0269ec07d0831)))) (q (q (q (w 0x1a4c4d04d3f809e 0x358610582e49a8b 0x5426b4c0eb0599 0x14d26c2c0230052) (w 0x36f26c8c0410086 0x1c045b44d3b9a76 0x15bc47782150756 0x160c03283af03f2)) (q (w 0xac40f78d688e03 0x18fc44c887d1b37 0x342c4f84d9f80ca 0x1db43ca870093e3) (w 0x1c0632683af151a 0x12942688d3f1449 0x2f946c2870111ce 0x34c44828cb711d6))) (q (q (w 0x367c47e8d3b1202 0x36440c781528e03 0xe2c6af8cee831f 0x2a5c3a087830f9a) (w 0x239c546877112f6 0x6ec4218509031e 0x208444c83ab0646 0x368c1a882b10572)) (q (w 0x1c043e382e705ca 0x23ac48288cb11f2 0x2fa432584391b0a 0x23f43268cb71a62) (w 0x2f9403283af1b3e 0x22d20c7cd3b1202 0x1945f2818f0796 0xeae2ca8ac8831f)))))))) (q (q (q (q (q (q (q (w 0x54a2cac97b137d 0x1464342470180fa 0x210e28d8c309043 0x322a473c1ef1515) (w 0x23e626984cf07e2 0x24160f782b30591 0xfe24dfc28d13fd 0x103c20c845d0086)) (q (w 0x2b2601581f693ff 0x18bc2ac8557049a 0x1a8c2e48a110cce 0x2fa61a4881e97cb) (w 0x15a42b7826703fd 0x322e2a589e29863 0x4ce20481330a6d 0x29b25cfc587173d))) (q (q (w 0xce46274a6d8382 0xbe43224c4f8472 0x37c0624d0b8b16 0x122c00540c58952) (w 0x162c49e4d3b8902 0x290c5724d3f8b12 0x364608482d89abf 0xc1c11c4d9f92fe)) (q (w 0x3696335866704aa 0x8826d7c19d1a51 0x32926ddc027003e 0x1f40aa4ca58956) (w 0x11e40d685369b7b 0x370e0738ac49b83 0x322a2ebc5d70ab9 0x11943034c8b8b26)))) (q (q (q (w 0xf4262427b84f6 0x1ec4396897b05b6 0xf6a6e2c10f0f76 0x14042614dc78892) (w 0x372e54b80da9b93 0x216a6e6ca970985 0x268c5864dcf8b52 0x2a5c3e68b0c9ba3)) (q (w 0x3756473885a9ba7 0x2b0c16580b50eb1 0x49c17082031512 0x375e158886d12da) (w 0x8a26ddcdbb1755 0x240a6ecc03f0b52 0x36ec6ec8759016a 0x2de4139826f10b6))) (q (q (w 0xb240f7885a9b77 0x21b46dd8a891bb7 0x375c42d4dbb8562 0x69c41c4dbb9b76) (w 0xb240f4885a9baf 0x29c443a8a43068a 0x49c08f883910ce 0xac443680ed0eb2)) (q (w 0x4ea076c0b501ee 0x8746ec43459896 0x9bc5294c4b8096 0x312c5578221060e) (w 0x21b432683450032 0xcac6eb80c701ee 0x36ec43980ed102e 0x49c1a8804b007e))))) (q (q (q (q (w 0x3b4079875881db 0x167442d40ed816a 0x3b60768dd494a7 0x12c6258d1f0451) (w 0x2d43ac8127007e 0x21b456182cb0592 0xdcc6514ac38562 0x216c5618abd1897)) (q (w 0xac443680ed10c2 0x2afc06f872281db 0x2de44368abd12da 0x2b0e15880ed1b76) (w 0x1d6400f85a90455 0x1c8c17282091586 0x36ec55e82b1157e 0xc1c11c824d0492))) (q (q (w 0x21b40768b7912da 0x60c05240ed90b6 0x3b46ed41838152 0x7845c640ed8562) (w 0x1c8c2c7886a8e47 0x160c67787830f22 0x2eb4265472388ee 0x133c47c80d7166a)) (q (w 0x19fc5628dc309a6 0x21b408d896d1716 0x192c07687f30562 0x2194507885a8997) (w 0x193426588670e46 0x1a6c34b886110de 0x21a2265c8390c96 0x20e2265c4cb1972)))) (q (q (q (w 0x15ac3ca87cb161a 0x25b234dc1e10bba 0x1e5408d87cb156a 0x177434d856b10ce) (w 0x1abc4378a5310d6 0x2c94325858310c2 0x3b43f981e10c9a 0x20e2076c4cb10ea)) (q (w 0x1e543e58b190a12 0x1a6e0f085dd0ad6 0x160c34d85a110dd 0x21d443580ed10d2) (w 0x3b60cf864d0996 0x21aa265c11b09a1 0x164c2d2886f0e66 0x1e442c181e110b6))) (q (q (w 0x3cc5d4469b8f62 0x1cce08f8a1a8e47 0x3b447cc63d10e1 0x294e0f78c069437) (w 0x1f5a55aca1b10e6 0x9fc143822100c6 0x1d6417e8a4d040a 0x37c3f983191512)) (q (w 0x7bc4738d690592 0x28fc39188170376 0x3b443882b110da 0x218450d88730b06) (w 0x216c2d2886f156a 0x7a410e82168faf 0x21a4356833f10da 0x286c4398c070fae)))))) (q (q (q (q (q (w 0x1914438421790b6 0x2dda10ec58301da 0x1a6c16488750d26 0x21cc158886d03de) (w 0x8743eb88691436 0x3ac6ea421d90b6 0x218410e82fd0fe6 0x3b60768871042e)) (q (w 0x37c10bc7230eb1 0x87615882e50412 0x1a6e0f6801f044d 0x290c4308a7110e9) (w 0x20e416381e91a3e 0xfc43382270452 0xb7c34d8759023e 0x2d407b80ed10da))) (q (q (w 0xb84025821681db 0xac410e80b501da 0x85e137822281db 0x239a10ec10314e1) (w 0x2f409140ed81da 0x6841c442df8412 0x1d6627b84c28d37 0x1423ebc2111675)) (q (w 0x1d1c3cf4817879a 0x3b6076885a8e8f 0x1e7e31e85c910e5 0x21ac0f785c919e5) (w 0x2f1a434c5830b12 0x28443a83510a32 0x286e17981e114c6 0x28fe39487950ad5)))) (q (q (q (w 0x7bc25a86390599 0x216c561c0eb156b 0x162c434886e9677 0x298c4bf8d7e90d3) (w 0x2ea60f082f5171b 0x219468fcd8110d5 0x2ea42c1858b0b0a 0x21bc430887510b6)) (q (w 0x1aa4356869310e2 0x1fcc076885f0d4a 0x4244334ba99676 0xbd40f08a1b05b6) (w 0x35a63ac853e9437 0x161468fcd1f10b5 0x4246b4849710de 0x1cac54b831310ce))) (q (q (w 0x2cec3f98ba91436 0x219e2c180ed10be 0x2194434c86910b5 0x25fc3d8864510ce) (w 0x1fcc17a8ba91436 0x219e076885f1676 0x2ea451186331bb5 0x219e4338861067e)) (q (w 0x8e44df82070445 0x216c43581ef120a 0x17242ea886f0b0a 0x286e2c1833f10da) (w 0x21c23cbcdcb0f2d 0x219e5d488670c96 0x2b9259dc1f315a5 0xd6c41c4ba98be2))))) (q (q (q (q (w 0x3606076885f1ad3 0x21926ddc33f16a9 0x21a43cf885b1362 0x21823cfc6450b06) (w 0x21d43288dbb1b02 0x36063288dba9363 0x1da63cf87690141 0x360443082f31362)) (q (w 0x217c325887110ea 0xbcc53149b181da 0x2db41d04d8183c2 0x2db619f886d1b76) (w 0xbd43f980eb1ab5 0x1fce076885f10b6 0x36ee19f864b10e2 0x370e4bf87b10f3d))) (q (q (w 0x2db41a88dbb0ed1 0x192c43880ed10be 0xbcc6e18d808ed3 0x217c4d8876910c2) (w 0x1da6325887101da 0x26c62c28d1f10c9 0x21bc322858310d2 0x1da632588710ed2)) (q (w 0x1eec3968d690141 0x3b442f876910d3 0xe8448289be96db 0x216c5b68861067e) (w 0x1eec39680a106a2 0x3b442f886d0ed2 0x218419f87f28ed3 0x192c438876905e6)))) (q (q (q (w 0x29323b4c0ed10be 0x11f40e1861f176e 0x16ac5b1486d850e 0x152c60f4b6383de) (w 0x21c4351886e96db 0x1ec42b586450bba 0x298c394897f0f2a 0xdac41c4c1f83c2)) (q (w 0x19143dd872d0142 0x1a5443888750fe6 0x3b442f833f0d4e 0x21a432240a18ed2) (w 0x28443080ed10be 0x21ac537885a8fe7 0x21c43478875183e 0x1da4076885f0fe6))) (q (q (w 0x5623f9c0a110c2 0x5660f089890bba 0xd740ac8a6f10d5 0x21c442d868f10ea) (w 0x3b442f87f305e6 0x28605088610ed2 0x218443a82f31719 0x1a8c355869110e2)) (q (w 0x217c0f080a110de 0x1aea050c76901da 0x1da443388710f3e 0x56466980a082b3) (w 0x784531897f0f62 0x21d4076885f0702 0xbcc669887082b3 0x284076885f02b2))))))) (q (q (q (q (q (q (w 0x219450d8b6281db 0x21bc438858b10b6 0x1da419f86ab0d4e 0x21c42c589b082b3) (w 0x3b4348868f10de 0x2842c1815910c2 0x1c9c33b40a18ed2 0x19320acc35d01db)) (q (w 0x140433a41e19b9e 0x1da627785388e4f 0x23e2198c3311209 0x286050887303c2) (w 0x278c2bd845d07e5 0x1fce0d488f28f3f 0x8a241cc2b705c1 0x1a94327485b8546))) (q (q (w 0x218631884b890bf 0x424432cd371b91 0x21a62d4864c90cf 0x12d2435c5f90f69) (w 0x11542a4486f9b4e 0x21ce1b1838888ab 0x14da43ac43309e5 0xdd412148f388d2)) (q (w 0x78431f887091f3 0x19ba050c0a110ba 0xe5c17341e18ba2 0x63c3fe485d82a6) (w 0x1ff634a8d78831f 0x2b8a438c6911751 0xbc464d49b185e2 0x2b8e0048b7c9437)))) (q (q (q (w 0x26f237ec2f10df9 0x1a5451449bd9836 0x2d8e34f8c349453 0x2ef25bec28d1a59) (w 0x10ac2944b8d8d5a 0x12a462f45258a4a 0x76e1bd81da8a53 0x1faa1bdc5a117c9)) (q (w 0x23fa5d4c88f00f6 0x13425dec88f00d6 0x301a5f2cb29175a 0x3345f34c1b83d2) (w 0x18c46b94be78142 0x304e335866f1826 0x28aa60fc00d18cd 0x2c1e0788349160e))) (q (q (w 0x151261ac69314fd 0x3f426245458d3a 0x266409d4c5f87a6 0x319e2d482229333) (w 0x15aa180c30105ad 0xf4c2b44c9b84c6 0x347e4ef87b099a7 0x34b617a81090279)) (q (w 0x35a62e883470cdd 0x130a6bcc4970a7d 0x8241134d8181fa 0x3cc63f4da780ce) (w 0x5526ddc4b518ff 0x140c4944dc383aa 0x140442c4dcb8a12 0x131a6e5cdcb1092))))) (q (q (q (q (w 0x4346364dcf938e 0x375e31e89349bab 0x20526ecc6390969 0x1f4a6edc7d50372) (w 0x376e6ed81a3035a 0x2c6222ac4550a85 0x6f405349cb9396 0x12c02784d2814f)) (q (w 0xfc02184d29bbb 0x1f163e2867a9bbf 0x31b2285c50b0ce9 0x14342614c6d8206) (w 0x1224003450d8206 0x17543334de18926 0x37962c586449bc7 0x4fa6f3c6350971))) (q (q (w 0x14ca6f4c103034e 0x23a6f5c5370866 0x28459c408f8142 0x1afe05086be9673) (w 0x1b32361c0a10d85 0x28436246cd8142 0x1b2e05086ca8d8b 0x1c5a38ac0a10e29)) (q (w 0x28438847178142 0x1b2605086c88e23 0x442386c0a10e19 0x28450c41118142) (w 0x8be050822e9433 0x2606c0a11819 0x2845e440018142 0x2860508d089793)))) (q (q (q (w 0x1d7a270c36309c1 0x8241144d0981ba 0x23fa6f7c0671bdb 0x54c0ee80d501c2) (w 0x37c6492811b02a2 0x37ce1b185090cf1 0x37d636587090401 0x21d438cc7190eed)) (q (w 0x65401b81968eef 0x21d62c88b6c806f 0x15ea5b6c98505c9 0x37de2a5820b0b26) (w 0x1d041c485a90031 0x6bc1b18df30f9e 0x93c0464df98c9a 0x29401381830886))) (q (q (w 0x46c6f881510832 0xfe420b4183897a 0x203c296809b0306 0x203c03e84168137) (w 0xf7c54689248307 0x80c04d8183079a 0x1f411582290416 0x29204dc80f1bde)) (q (w 0x313c313808d08ca 0x256a0c1c4230b92 0x182c313424f8c82 0x7ac0f885c90306) (w 0x8a41058203049e 0x1fac4aa80770456 0x26c48a8dc108ee 0x19c41c0853708d2)))))) (q (q (q (q (q (w 0x1e2c3e4876b0a12 0x641c5827f0f9a 0x203c17588c51296 0xe2417b82f91bf2) (w 0xd8c6f987cf0e82 0x11dc4aa409b835e 0x14dc2d585a5122a 0xbe400c8df90136)) (q (w 0x1f343a0878b0712 0x14241b18df30f9e 0x1afc36c409b835e 0x19c0a9418380be) (w 0x110e53288cd11fe 0x34003800b0f85 0x1b3421046bf925e 0x29960d187f08db3))) (q (q (w 0x37c6256811d099d 0x88a435c86b0485 0x1522010c2290042 0x167c2bd4df383aa) (w 0x9540c54df98c6e 0x2ac42bf4dfb84ae 0x37fe08d8b029bfb 0x69c700c1031331)) (q (w 0x8c411a834c9c07 0x8341f8857c9c0b 0x13fc27c875c9c0f 0x382e13185ec9c13) (w 0xb9c48382031539 0x3836521868c953b 0xb644fdc9fb12c1 0x3a425d4e0f86b6)))) (q (q (q (w 0x7c2084e118786 0x3642709c3c30976 0x82c2c04d9185da 0x385e31f894a9c2b) (w 0x38662dc85bf0cd1 0x15ea70dc04307e5 0x13c2bc4e1d8b1a 0x2ec39a4e1f8af6)) (q (w 0x16fc59f82cb0c76 0x18fc45347358b7a 0x54c05a81549c43 0x16f42dc8d7c9c47) (w 0x229c19f86689afb 0x16fc31e863f129e 0x316c2b846698b72 0x253c5968e188ae3))) (q (q (w 0x3a46e14c5b846e 0x2cb434a8e189b87 0x55270cc237129e 0x129431d4e2581d2) (w 0x389e15885bd0b7e 0x222a714c3cd0af1 0x2b242ab4e2b9586 0x42c2614ac98ab2)) (q (w 0x38be1e684c09c5b 0x38c608a80d902a1 0xeca719c50310a1 0x131a71ac029016e) (w 0x1cda69bc5011a6e 0x38e61c68e3797ea 0x16f42dc81ef0ab1 0x16f42dd8bb49c77))))) (q (q (q (q (w 0x38f639682d6976b 0x38ee31f8e3b114d 0x385271fc7c7099d 0x214270ac5bd0b76) (w 0x16fc4104e4186b6 0xc8438b48218b76 0x19344a54e438636 0xca450c4e459c76)) (q (w 0xd4407b82e89c8f 0xf6408784c49c93 0x3916722888a9c97 0x222a726c1c10719) (w 0x222a727ce450b56 0x229a722ce450b52 0x2304728c63f1c4e 0x32ce1a88cb29ca7))) (q (q (w 0x1e926acc04f1ab1 0x13c1fa4e558e2e 0x39662f08a189caf 0x2482530ca611b21) (w 0x3ac1654e5b8a02 0x140423b89ca9cbb 0xd74476867a9cbf 0x344a730c5010212)) (q (w 0x1e446694e6392f6 0x34dc2b38a809ccb 0xd741788e610a02 0x11dc4e84a818212) (w 0x39860f182be9a6f 0x1c9c3e4876b12c9 0x6a44e547278a02 0x29cc58c4e678a12)))) (q (q (q (w 0x54a735c3d31cd3 0x1241fa4e6d80c2 0x385e7228e168093 0x2b6e2dd85bf15b5) (w 0x39be28285e70ce9 0x38ea3ccc6c90f31 0x39c6722894b0b4a 0x16c02b86c30e39)) (q (w 0x39c44a34e738516 0xd5c33b49479116 0x39d624c85409ce3 0x19b273bc7171799) (w 0x6d446c882f0686 0x20be2dc85bf0382 0x39e6261810310a1 0x39ee07e81070d99))) (q (q (w 0x24ea70bce17114d 0x2ed62c18585176a 0x19a646c86ad0cd1 0x39144a58e411ca5) (w 0x39145da894a9ca7 0x38ea5dac88b128e 0x25ec73c4dbf9b7e 0x222c17e8dbf0f62)) (q (w 0x19a4722894b1016 0x39e64a78e451296 0x1ec2410c6931041 0x222c6df8bf597ea) (w 0x39144a5880b05fa 0x19a441089531ca6 0x39144a58e791242 0xfca334c94f125e)))))))))) (q (q (q (q (w 0x18f43344821809a 0x1cd2334ce451296 0x35f239ac2b10e66 0xa141c34d7d8b3e) (w 0x131c23b81329b7f 0x38546be83cd1222 0x1d543d8897b1116 0x2ed432287b90f16)) (q (w 0x39144a586691016 0x2c6449d4133928e 0x19143d889a30266 0x39144a58947176a) (w 0x187411f86169afb 0x35f472889209c2b 0x24426bece451296 0x70429b84771c9e))) (q (q (w 0x202c32287b90f16 0x39144a58669128e 0x254c12188d91223 0x2ed41a885bb1afa) (w 0x35f652988a6976b 0x2ed417e82fb11b2 0x202c722894b1116 0x2d343224bb5929e)) (q (w 0x39144a582f51c9f 0x38ea729c80b0212 0x252c71dc88b0b06 0x268c58c4e799c8a) (w 0x1a1a73fc7b11cfb 0x3a062dd85bf0d2a 0x3a044a9836b10a1 0x2ed44608e4111b2)))) (q (q (q (w 0x2b6a5dac94f06a2 0x236463889530d2a 0x2304099893b1222 0x2ed44a789211ca6) (w 0x252c32287b11346 0xe22099c9471c8a 0x16fc0e0891192d2 0x253c40586690b72)) (q (w 0x19a63dd8741176a 0x39144a58e510265 0x24ee5fa86448267 0x21424a3ce451296) (w 0x254c70c88a71b1a 0x236409988c1128e 0x19143dd872d0cd2 0x2ed44058e451296))) (q (w 0x23646be88c08267 0x4cc17e82f505f6 0x252c445894f1cf2 0x252c31e880b1c8a) (w 0x13bc4f541339c8a 0x16fc34986848cd3 0x5bb8b76 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194611137382822494212),(2,117659959222405),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,702641815212294172),(12,1376313),(14,7674638256168252850309),(16,1044931881915957381),(27,86441664369572614550798343),(35,4612122917624860639254),(36,1035941177416278159),(50,1491011),(65,3468280650071825137689),(71,389300641935207681905832873525591345864708),(72,1040455769877504071),(75,38884340957047103400135936313234882695),(77,4685909879624235917343),(79,14430027926),(80,56826646987983072070380302455355416580),(83,96716463916146683206115345),(96,100067639189659),(97,887297097791078533),(98,99516138307731),(105,7261894951168312287176658507915296),(109,1540278906014588953),(118,170982581846078),(136,212945636025492529259076435972),(146,117659959230615),(147,104465887043719),(153,15771828318),(164,1697910392141512736),(171,19647332235249631732432918),(172,1400689310483095607),(173,9408979016953410019488),(174,38387453524891684802379814),(176,1126021967331434643),(179,9445872500153832145056),(180,1139534415682609305),(188,12986944728738600329247),(189,12618036868861838041110),(190,102265387180181),(192,138003609215111),(193,21763099804354644795244548),(199,548888),(204,1646740),(207,2040039),(227,9445872482559699689625),(237,9445881510650816422063),(239,160532187619332),(240,1153060609002537133),(242,218256011206660),(243,122060489285782),(255,1324087980348203014),(256,1324114368627269638),(263,99517077823622),(267,8560149533948669903012),(270,572004985794191385),(279,307041168527758110209454997532),(289,1148557009173881022),(290,126034501461787381667758092),(295,138555109081141),(304,86441664311034065799340054),(317,131957436235919),(335,1053948428160475281),(336,1085496166010273969),(341,16711483464),(343,8855301951524280041616),(367,64684283618913795192324247),(384,11437256077716543168550),(386,9335137997463043367072),(393,1761481),(394,12986944728738600050713),(407,12987079838376621506589),(408,106115422920873),(412,1139539361270186141),(414,38386863152501987939377183),(418,160950945671164970507236982804),(423,118210789040263),(434,1720444884026351671),(435,1720444882952609823),(440,1148546560793501868),(445,1139547611097104552),(456,1860043277261791305),(461,7084373967159050666048),(469,139104932995303),(470,1148541614736162970),(472,108311694327940),(473,109411205955716),(474,116008275722372),(475,124804368744580),(477,178125984538628),(493,12027736546106405347334),(494,12027736550504854511622),(496,9408884439714182586569),(505,963883583378350214),(506,1035941177416278150),(507,1035945575462789254),(508,1035945575865442438),(528,15053020595190753755202),(530,112709740839044),(532,113809252466820),(534,120406322233476),(535,8634116662475879710870),(540,16980582641),(545,614073574077516144810847780984),(546,1067447680156934276),(554,140752589545632),(575,2271892346101135253292025345753104),(599,77380144848956864486310063),(612,232759024105024499357919133716),(613,968389381894627481),(623,96717644530288698296041501),(624,96718751334932021088870425),(645,1720444884026613847),(646,1540281106178498585),(648,105785658223679725256687646),(658,139653010940118),(660,1482899),(666,968382783818088601),(670,9335178524913900683425),(674,9408924968812025217169),(675,9445746397715132653728),(689,129757943062724),(696,886432171444096440866301599782),(714,227059285286982),(726,1044942877837525140),(733,1148557008972816606),(739,1639371844329504812),(747,1017926228882333860),(748,1135039063399170220),(758,13503521126143398363182),(759,13503584176538181550126),(770,1144046262788341966),(771,1080995317645164718),(772,1144046262788145326),(773,1144045712428351662),(784,7785431306752970793092),(813,1017933926738911415),(820,12987070831177568067609),(845,96716463925156082222358557),(856,1544791853705510950),(857,122060489285767),(860,1080956277666685031),(863,1008926177124515936),(864,3210048751589394792470),(865,1769950938648330244),(866,1787965337157812228),(867,1153027620096827559),(868,1751958533056086060),(869,1823994134176776196),(870,1842008532686258180),(871,1126024165750956215),(872,188574767759422),(873,1544765462204956694),(874,3547445),(875,1860017436120891414),(876,262470492037476332790507159556),(879,3318031),(880,3350799),(881,887303695062114436),(882,4685909895569302077472),(885,3449113),(887,3514649),(888,3547417),(889,3350811),(891,3416349),(893,3547421),(894,11806208974138932191257),(895,3547423),(896,905316444572688534),(899,3252519),(901,3350823),(902,1769972931565568044),(903,14352044320389790793794),(904,1783483730447679532),(905,14499618272979467206722),(906,1819512527466643500),(907,1842030525603495980),(908,12876304794493026664514),(911,3416373),(912,3449141),(913,99517749076101),(914,29319919505397767626555414),(915,4685968447312595968073),(918,3547447),(920,14942340130748496445506),(921,968374537145360519),(922,8670938091929749332137),(928,3547457),(929,3252549),(931,3006791),(932,3318087),(933,3318109),(936,3449161),(937,3481929),(938,3514697),(940,188031454339094),(941,80273342496875),(942,14610298737421724516418),(943,92368775725188),(944,900800198816596040),(945,864771401797632064),(946,1148557009375576286),(947,227055460081686),(948,12987070831176628568093),(949,3449175),(951,188574767890526),(955,2515281262251981717995589676318748),(956,1134987379439861884),(958,2555846082063747991168796903096350),(960,1143994578694602878),(965,3514721),(966,1080944183911415920),(968,3383655),(969,3449191),(970,3481959),(971,1616840099679887385),(972,1643872141999194156),(973,277331515939624790701357154348),(975,4706091024657542299553403883536518),(976,981902380337037398),(980,3481969),(981,9445818456958974943392),(983,819735405523927094),(985,3449209),(986,1139539361538744494),(990,1035908187637710950),(991,684627416702812184),(992,3416445),(993,1008886589873487968),(994,314470926191642825358326612016),(995,116010759012502),(1003,1071984270166646959),(1008,99517144965267),(1009,657604719426961424),(1017,12986944727638752878617),(1022,140204712665261),(1023,810728206269186100),(1035,6124994650490130194503),(1040,963883583378350231),(1041,572010484359241759),(1047,1139539904850829337),(1052,104466155495590),(1057,9445881522748665897167),(1058,80273342496798),(1069,8560158537849188262024),(1070,77680605177702377904586888),(1071,139104932921569),(1072,16845930644),(1073,13490094214),(1074,4685909891719199383574),(1075,4685909891719199383577),(1076,2039977),(1077,77078356138430072930943165),(1078,61149619874742447844358451759849865233),(1079,140754468438164),(1080,1148557009375518910),(1081,96718751334932021088878623),(1082,130857387614409),(1087,1134992872366907445),(1101,1117012568181407864),(1113,8560307171481238175876),(1114,887309742174822532),(1126,9150409303414520447096),(1138,11437373174605389684767),(1139,100617462030484),(1140,77380144848956864553558185),(1142,1724912745901907990),(1144,9445818464106941522125),(1145,1585381974309847072),(1146,9408893443614701092999),(1147,1153060609606918317),(1148,1148557009173881015),(1149,99516809379987),(1151,1116972980930379896),(1153,99517144924307),(1154,103366643851433),(1155,9408893420521936748694),(1160,792358098925168923335864025120),(1181,4686017987458051326008),(1200,96716463916146683877253149),(1201,1139516821281767452),(1202,1540287703718486089),(1203,8855473083358559150134),(1204,139105000063037),(1205,2892057),(1206,104465887043734),(1207,1720444882952577055),(1208,232759024105024499357919133704),(1209,29319661174406345270697992),(1210,108313439240333),(1211,12618009843414641926169),(1212,1148536116574019785),(1213,3383639),(1214,12654934849062871531528),(1215,3383607),(1216,1265545583910117398),(1217,18740416487078581047050260),(1218,1071984270166614182),(1219,84628017358724685541613588),(1220,1720444884228038718),(1221,69521425950599287018160262),(1222,950367835888459945),(1223,1153061708313116883),(1224,140754468946161),(1225,140754468872411),(1226,118211594543254),(1227,1153061706366836926),(1228,28412966746631784064270356),(1229,1116976829422428280),(1230,9408924973760431792305),(1231,11437373172956122243103),(1232,140754603188460),(1233,3383679),(1234,8560239617486827618436),(1235,572008835561537558),(1236,69824827285535),(1237,1013428127551529110),(1238,115462211281029),(1239,1067452076055724084),(1240,11437274089914821238809),(1241,140204712665276),(1242,14094344345),(1243,1157494381789249600),(1244,1153013872040312944),(1245,9445881522745376636992),(1246,864760406010101824),(1247,1053948428160475305),(1248,140754603188412),(1249,140204712665269),(1250,7121258447555781427224),(1251,2892119),(1252,194072326029406),(1253,38387564200849228897583136),(1254,1148557008301367469),(1255,140204713124072),(1256,1855536379099480096),(1257,314473344153958015459305963568),(1258,1445708813008764960),(1259,1761476),(1260,13490364569),(1261,1139543212446990532),(1262,1062973770363863209),(1263,227055460081734),(1264,3579091739247999762464),(1265,8560329705973257527465),(1266,2892097),(1267,1720521),(1268,127008023060630),(1270,13909137799641668452384),(1271,14094541001),(1272,77380661434330680401559725),(1273,1720444882952658999),(1274,11437526296993122934822),(1275,3137857),(1276,140204712927420),(1277,93996380822013768234164253),(1278,84122639171612),(1279,72241878047169870420320452),(1280,13758963860),(1281,9445818439364976648352),(1282,1153054010859135136),(1283,139104999669869),(1284,93089686457302246463143956),(1285,92369245610036),(1286,103367843513964111937658905),(1287,16711753897),(1288,140754468872380),(1289,3579091736498750930976),(1290,1143998427991883828),(1291,1080948033208582196),(1292,262470492037476332793191841836),(1293,1396151622303997977),(1294,12617949331),(1295,9445818439365111021737),(1296,968384434159108228),(1297,1153060609606557877),(1298,1761428),(1299,855784545856962695),(1300,631425893227580086235621040293),(1301,1153060609606459549),(1302,9445872505100493529262),(1303,103366375415956),(1304,1053947328648847525),(1305,1153060609002676412),(1306,13154623635),(1307,112713432014995),(1308,1153061709319413917),(1309,69822882570179408582328452),(1310,1139511323186667668),(1311,1400679964231917606),(1312,855784546259771542),(1313,1148546560659218604),(1314,38386604798998067085049887),(1315,8560329682331811217544),(1316,905326891342569620),(1317,6641553030194527731764),(1318,36573843258876829008003104),(1319,1139532766213980314),(1320,9445872508952140120240),(1321,1139516820879220905),(1322,1445725306958438462),(1323,194070111248406),(1324,3579091736498750619670),(1325,4685909891720205828118),(1326,8892235973167320187016),(1327,1040445326731427912),(1328,1764730586463366491866564361715737),(1329,11437553318590484504614),(1330,684600471889092632),(1331,127558517072036),(1332,1017933926738911410),(1333,1121527164670107874),(1334,83569393803297),(1335,16711999657),(1336,572004985794191382),(1337,210562785665094),(1338,96718751334929821528752159),(1339,96718751479049957943935007),(1340,257520848090832965900827885576),(1341,257520848017045989606123896840),(1342,279805582297411222430007156758),(1343,1153061709319880926),(1344,38387195238940657437827097),(1345,103366375415981),(1346,76171182126846889913057476),(1347,76171182140357687318487176),(1348,1139539361270243502),(1349,100617461989524),(1350,1540300898059345990),(1351,1139538264241840324),(1352,1139538264241840292),(1353,11437553318590417379366),(1354,194072325898302),(1355,3514711),(1356,2810167),(1357,210019539738718),(1358,77077654932443652016119958),(1359,12987016787982039982112),(1360,13023694084103609974816),(1361,12987016787981905764384),(1362,9445818464106941382829),(1363,140204578291884),(1364,12987016787982039646225),(1365,10330856755609555116052),(1366,92369245610118),(1367,103366375415972),(1368,8634116660276118233255),(1369,11437553318590417256473),(1370,12148088980),(1371,257520848017045989605989679112),(1372,1080956276055875657),(1373,99136086640987943144570948),(1374,1053948428361834670),(1375,1053946228801650845),(1376,3023201),(1377,12148088985),(1378,99517749108884),(1379,864791196093325337),(1380,8707908162161353261224),(1381,12138209819673881657352),(1382,6936696433976766767237),(1383,756683907134595081),(1384,1265564827779727392),(1385,1139538264241578148),(1386,864776896871931929),(1387,13490135187),(1388,26296719373020321737285652),(1390,137454457340082),(1391,1040437078246555702),(1392,9224227824150620070042),(1393,1035946125218201747),(1394,1153061709319880894),(1395,819702964561322007),(1396,84627500849877976820645893),(1397,15200409883701556936736),(1398,1720341),(1399,14094082181),(1400,127558516768901),(1401,1035937876733272169),(1402,1212549),(1403,1144031964371361887),(1404,137454121574547),(1405,39881383643390443131807643919503704200),(1406,279803768798001336046537932822),(1407,4868332964281059952614886513688712),(1408,1035950523265114246),(1409,14899929238),(1410,96718234826099057001496593),(1411,140754468380829),(1412,13577871053491706593328),(1413,14430011540),(1414,1720444882482896927),(1415,92369245610109),(1416,77379886400861957086511249),(1417,77380661348762287347073169),(1418,103369356255073344210673689),(1419,99136086640974748803276808),(1420,1720444884228038750),(1421,3137895),(1422,139650863194285),(1423,127558852591782),(1424,136904701427878),(1425,117657945956485),(1426,16711950529),(1427,1013428127752904902),(1428,118210789040275),(1429,9150553435095270719608),(1430,869298644079460476),(1431,6641476447009623318580),(1432,2040009),(1433,38387564200843729929814038),(1434,109413689344135),(1435,1144046262788087982),(1436,314470321470415540720478142508),(1437,1139538264241643693),(1438,16711999689),(1439,103366241173637),(1440,87971199090823),(1441,1044962122310688903),(1442,1153045213423935648),(1443,8486470663288422318214),(1444,1044962122310148135),(1445,36573843357961518368350233),(1446,207264250781718),(1447,1139548159779283132),(1448,905324141154082951),(1449,1148524020133937318),(1450,1153060609606951100),(1451,4685896380919645986838),(1452,17114800321),(1453,9445872482560035258516),(1454,107764287692953),(1455,1044959369370869893),(1456,124807187701924),(1457,77078356138430072930951349),(1458,99136086640974748669124625),(1459,124806717800596),(1460,1212563),(1461,1013430327111630998),(1462,8781695141205171814550),(1463,108202919607636519171989542),(1464,9371810781190369230996),(1465,99517748904069),(1466,131403921899695),(1467,77380661434353220322779317),(1468,100617462079638),(1469,314470018906806646048475709472),(1470,77379812613877415105822880),(1471,8560329696077853819015),(1472,100616455241791),(1473,1148555358832672879),(1474,14130498728526183006240),(1475,96718751334932020552007711),(1476,9445602261084432236694),(1477,9408893420522138075286),(1478,9335106467317849448593),(1479,1148524020133961878),(1480,108207716049339255087751238),(1481,14094508180),(1482,819754096348635193),(1483,810717758291107892),(1484,8486403092793753395252),(1485,7010587004609248796804),(1486,130857454854342),(1487,1612350795918467145),(1488,9445881516150320775340),(1489,1153060608667058340),(1490,77380661380311127124476073),(1491,8855473082259450224692),(1492,1117003217701371920),(1493,824258248953725061),(1494,7785350250756039655556),(1495,1153054010859307215),(1496,109413085077638),(1497,6752319063033396625460),(1499,139104999022653),(1500,77379886400860857709101201),(1501,9445602261084499468448),(1502,9150490364358582894712),(1503,115461677079162465094197310),(1504,106389641527147772022104089),(1505,7047444454062500708488),(1506,77380661420845722727334094),(1507,1153061709319749822),(1508,14647012062339038109700),(1509,1720444883154198590),(1510,123314603042287727034376258),(1511,139104060145843),(1512,84626873552491430371459077),(1513,12986944727639021322271),(1514,1657386792460812336),(1515,11437260579666835742739),(1516,14094344349),(1517,869299739899117598),(1518,77078171589914098054824056),(1519,140754468438203),(1520,14429888669),(1521,14093884489946423025695),(1522,7932991765037983121540),(1523,14942159953224739758086),(1524,9334917296341484306460),(1525,981897982156210240),(1526,1148557008100139198),(1527,1657386792460812368),(1528,14094467093),(1529,11437260579666835791897),(1531,210015244132399),(1532,1720444882952527919),(1533,35725111997507174187946467730003271688),(1534,9298127387684947132540),(1535,1139516820879220884),(1536,3088665),(1537,77380661380308928101482672),(1538,980480551227314684194674253890),(1539,1139516820879220900),(1540,9445881489759759950000),(1541,9482446177196128600118),(1542,168797668150216573936684183442075429158916),(1543,139104395993276),(1544,140754468438195),(1545,1153060605445709972),(1546,210015244607582),(1547,1720444882952659003),(1548,1157565308946219072),(1549,9334921796642577686697),(1550,154489504727096),(1551,8634058124478226407589),(1552,14094897809208430420000),(1553,139104999669933),(1554,96718677547955176494858271),(1555,9297974246605583335548),(1556,824256598612541575),(1557,118210654806173),(1558,8191322758106854899847),(1559,1720444883154100286),(1560,108209708009455643145977862),(1561,9445881522748665594029),(1562,1148557009174143198),(1563,140204713058492),(1564,70730204196258027646017668),(1565,15053047628335000698926),(1566,8892375605650314944687),(1567,9445602263833748308143),(1568,9150287690829337731133),(1569,74961592138865116760277112),(1570,1860056472676524094),(1571,968389382095954055),(1572,122060220711062),(1573,869295345343258793),(1574,1589840494832894014),(1575,9335115479463631356061),(1576,1860020734723022870),(1577,9408924973759827812524),(1578,10367538587771379154952),(1579,140754468692156),(1580,945859036502570463696186761310),(1581,1153050710176604284),(1582,9150670547930928717944),(1583,12618036865012607426579),(1584,1153060609002537147),(1585,12101951378659562012680),(1586,17114800369),(1587,1121493075581255844),(1588,122408425186410819356295234),(1589,119688342092277903713206338),(1590,1540300897387798553),(1591,1148557009912316094),(1592,14093884491596093440062),(1593,138000857333908),(1594,999917328870326343),(1595,999917328869679127),(1596,240188780329855988082560630792),(1597,869294244891959444),(1598,122060220809351),(1599,109413554888838),(1600,118210990350469),(1601,15237582597774652137494),(1602,1044949476249747589),(1603,115461875736723),(1604,7674750867053080666247),(1605,127006882062505),(1606,4685968444013859799072),(1607,1153061709319905485),(1608,140204712665245),(1609,963817602948472855),(1610,1144046262788169902),(1611,871608923411475773052359835680),(1612,84627500849877976820662279),(1613,13208337187765423038502),(1614,8560081976655523119113),(1615,1612345848116158543),(1616,12986944721041146249247),(1617,855784546461147305),(1618,140202431144134),(1619,119859250946199),(1620,92365487071319),(1621,3088737),(1622,1540282755446136863),(1623,12986944728737324933137),(1624,88859811269309688327757847),(1625,100616454529047),(1626,12618473758708697120855),(1627,16980582625),(1628,17114800353),(1629,16912810105),(1630,1035950524204638342),(1631,1139543211977195728),(1632,16644374653),(1633,9933234309),(1634,100617462005910),(1635,136902151045244),(1636,16644374581),(1637,33249297426092078395867158),(1638,1139548160853377249),(1639,139103321784440),(1640,17181245560),(1641,13208364209916567281737),(1642,13577600837514064396392),(1643,815239503753060485),(1644,17114833137),(1645,136901345820820),(1646,12080971897),(1647,92365486563353),(1648,1153061709118160991),(1649,34155733495849772466307094),(1650,1720453),(1651,3579091739247999451158),(1652,1085495068713197741),(1653,1080956277666685001),(1654,1860038328989442079),(1655,12986944724889504325663),(1656,1540340482491293783),(1657,129757943226532),(1658,77380661348778229930279084),(1659,188026622558295),(1660,12986944727638283100185),(1661,12148162693),(1662,16712057063),(1663,12282404997),(1664,1121488674715738223),(1665,815243902604951686),(1666,16712081601),(1667,17181909223),(1668,756691059061342340),(1669,13872496541111801094197),(1670,92367500353631),(1671,139649251811423),(1672,227054990180374),(1673,1540287703248609302),(1674,11437553313092724842521),(1675,9187528000683587739782),(1676,28412966638541544515338248),(1677,1860056470931103766),(1678,1265581320118198294),(1679,207264250781766),(1680,911191879182468212014042644528),(1681,1035925232349929606),(1682,141302345244840),(1683,197370860912702),(1684,84626873647068672082255894),(1685,84628386334138555909193748),(1686,84629271876933285769805832),(1687,96716463925153332906426393),(1688,17114833145),(1689,1148524020133838998),(1690,140204444549345),(1691,15200626076827186176032),(1692,14899929223),(1693,8634089656273023344775),(1694,8560226109437798326425),(1695,1080990362527146057),(1696,8191322758109002350724),(1697,13490167941),(1698,140204713017569),(1699,8892375592454497796232),(1700,127558852575396),(1701,139105000104161),(1702,1139548159779283125),(1703,14430085321),(1704,140754468831428),(1705,9335137992517187010705),(1706,140754468610253),(1707,1139543212446990500),(1708,118211594215559),(1709,103366241099924),(1710,9445881521099398504670),(1711,77380661434355422365933740),(1712,1040432131183288470),(1713,9445881514501254799550),(1714,9445881516150522241214),(1715,17181909161),(1716,1153060609002479789),(1717,1153060608667033757),(1718,905316444102901908),(1719,1153060609606557853),(1720,84627500849877976820662289),(1721,130306222104724),(1722,14430052500),(1723,1697904892972556313),(1724,1153054010859307209),(1725,1761413),(1727,226507516346424),(1728,1540282755445891091),(1729,14093884482798926438455),(1730,108312164221061),(1731,1013416029299327124),(1732,26296719373007676883779604),(1733,314466089898014497342797111321),(1735,140754200355017),(1736,11437373172956055117849),(1737,2695489),(1738,11437553318590484504598),(1739,12987016787982039588881),(1740,8560081976655523029127),(1741,100617462030489),(1742,14899929111),(1743,15237402452140289875993),(1744,111225344864159680946511889),(1745,14094147737),(1746,9445872513899673673902),(1747,8560113501852780404871),(1748,14429692057),(1749,14429888665),(1750,1135039063399170237),(1751,84626873647068122326442006),(1752,15680241429891399680048),(1753,1720444884026400823),(1754,38387453493361538668937248),(1755,72845344589573134576918664),(1756,16712081577),(1757,115462077063302),(1758,905316444572688532),(1759,96718234826099057001693229),(1760,12986944728737324982289),(1761,1013416029299212421),(1762,1697904892033032199),(1763,12027736547755672788998),(1764,1540300898059345942),(1765,139652338819167),(1766,235851553103894),(1767,1589822351347335190),(1768,1860056470931382303),(1769,1544804497015447583),(1770,1540300897387995167),(1771,138553498476640),(1772,1466516),(1773,85771571437601),(1774,122060220457095),(1775,122060220211335),(1776,8634089656273022886021),(1777,140754468946093),(1778,1693419987928686648),(1779,15235317908),(1780,84628017399257631876653064),(1781,1585320401457225760),(1782,8560113505701406507143),(1783,8560113505701406646407),(1784,122060220588179),(1785,1153045213625196697),(1786,30830043577577798159613956),(1787,130857387352233),(1788,8781690621112601616550),(1789,1067448230181314708),(1790,589330189420618157237992784041),(1791,122060220588185),(1792,28412966746631784466948116),(1793,28412966787177375252815892),(1794,864795044384989340),(1795,8560329705974398263431),(1796,119687567288493311217205314),(1797,13503521126143398363185),(1798,77078245444454833737621676),(1799,19647258430258387018293270),(1800,13490135173),(1801,114362699792517),(1802,13577312605488242360365),(1803,1925300),(1804,1148547110549233788),(1805,963883583378350217),(1806,1085498367583994022),(1807,1071984270166999175),(1808,15772057721),(1809,87971199082632),(1810,87971198992517),(1811,129207046168757),(1812,1071984270166999111),(1813,15772065945),(1814,1540282755446136851),(1815,188029843783767),(1816,118207768846472),(1817,129199126601815),(1818,896324638145159302),(1819,176480139853886),(1820,38386863053418398090657824),(1821,15771574377),(1822,1950092727270432806),(1823,999917327058518166),(1824,129196978855991),(1825,15089914069593136472110),(1826,2040043),(1827,20771337592410081520240230993746149422),(1828,824256599484260375),(1829,1540287703248461831),(1830,96717644530288698027540505),(1831,4464580491881843458070),(1834,1652879341253935148),(1835,1035941177416278183),(1836,18777597050402363529304283675741339692),(1837,1058463568699859039),(1838,103366241173657),(1839,38387564200849228427763744),(1840,11363937476332707291156),(1841,1860043276791914518),(1842,15237506058024617959497),(1843,38387564200849227957657625),(1844,4685981958111276752966),(1845,4685981958111276752969),(1846,720660063086321799),(1847,1720444883556900943),(1848,1720444884026400827),(1849,18610672720312785016853349397329739785),(1850,1013431975439237265),(1851,2292174757820739162940200808988716),(1853,15089828501747556081668),(1854,1860056472676524126),(1855,1697926886091186270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2540097,get4 s2540097 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2540097 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21424a3c4370c2d 0x13dc2dd89530a1e 0x16ee497894f0266 0x18ea428c2810e29) (w 0x12d431f88a70586 0x16ec49084a50cda 0x252c2de85b90b7e 0xb6a161c94f1c8a)) (q (w 0x4ca019c1090066 0x24422ddc2c31c66 0x20bc2dc85bf1c82 0x2cb433645bd9016) (w 0x389c46085bd11b2 0x8dc2df85bb1242 0x19143dd87410b72 0xb0c4a78e451296))) (q (q (w 0xb0e722894b1c42 0x254c39a8e5b125d 0x316c70c8b2d0d5a 0xbec46c88c1114e) (w 0x252c11b82fd05ea 0x4cc445880b1c8a 0x38ec1614133929e 0x18f4722894b0266)) (q (w 0x100a099ce451296 0x8de1dc844b089e 0xb0e1b083570e29 0x35aa225c5dd19a5) (w 0x3bc57a45b98d5a 0x4ce71581328b77 0x385a226c44d1431 0x167c11441338266)))) (q (q (q (w 0x994135856a8b7b 0x1cd64f686448b7f 0x1352120c2410c3d 0xc9c161480b8086) (w 0x250451c8942905f 0x114433a488b9056 0x371c26048a78982 0x236619f8be89183)) (q (w 0x27e2488c6171289 0x159c16e49218692 0x187e143861e925f 0x204c3f789211021) (w 0x28f24a5c7f7100a 0x1ab41d4494f81c6 0x27143fb4953867e 0x27ae10a857c938b))) (q (q (w 0x8e24f6ca9b05c5 0x4cc171836f06e6 0x28f60e987d49473 0x2a6e2c685f11739) (w 0x290a56dc1331abd 0x168c2af4a438266 0xd7c3884bb58b92 0x270c49a4be986aa)) (q (w 0x22a25fac9371142 0x22bc4568c5b99b2 0x2fb61ba8bec9abf 0x234a6bec6ad126d) (w 0x23826c6c6950d26 0x38726becd8d1afa 0x1a226e3c54b0be2 0x301c4504e1786ea))))) (q (q (q (q (w 0x386649a88bb11a6 0x225444b86511c2d 0x18bc2ab4e1d915e 0x225c34a8e1c9c43) (w 0x17fc61a4e1d915e 0x389e2c68556986b 0x2d6a085c10b05b1 0x204c49b88e103aa)) (q (w 0x17540fb4e2b9afa 0x5cc0b7838883ef 0x5ce71588ae82df 0x22a4713c54b1c4d) (w 0xdc2715c8a3135e 0x4cc11c43718266 0x25e09980968473 0x10ba514c1331451))) (q (q (w 0x4cc19c442f8266 0x2afe0998abe8673 0x2af2542c1331509 0x4cc5184abd8266) (w 0x1ed609987b49463 0x2dda544c1331511 0x4cc5c54b778266 0x2c460998b109717)) (q (w 0x1a483c133120d 0x4cc5dc40078266 0x2c4e0998b129773 0xa7a516c1331459) (w 0x4cc005429f8266 0x36099800c8017 0x314a47ac13311e9 0x4cc1504c538266)))) (q (q (q (w 0x2d8e0998b628543 0xc124cec1331339 0x4cc0ad43058266 0x30e60998c3882b7) (w 0x2e3267ac13319e9 0x4cc6d24b8d8266 0x26fe09989be9b4b 0x313a69dc1331a75)) (q (w 0x4cc6f04c4f8266 0x307e0998c1e9bc3 0x37f2706c1331c19 0x4cc5584dfd8266) (w 0x21ae099886a9563 0x1ffa099c1331539 0xd6438a4a9d800e 0x2fd65fa88d29c67))) (q (q (w 0x38ee003800d0f5d 0x3712720c3cd0989 0xcec1b84dc585de 0x340058a9c8677) (w 0xea414c8370953b 0x16941114e458746 0x7ac2e6855e9ca3 0xacc4df45cd8b4a)) (q (w 0xcfc16882cb1452 0x2d8e5b18a1e9453 0x394e003800d0ebd 0xccc1b889bf074d) (w 0x391634a8e450682 0x2d8e19f869516c5 0x254c72dc28d1459 0xdbc4df4953867e)))))) (q (q (q (q (q (w 0x2eea73cc3a90746 0x39e419987b5137e 0xc5c16f82e09777 0x4ce0998239056e) (w 0x16b2016c0850059 0x352216fc1ef0b56 0xc8438a43178b26 0xcac40c45ad8636)) (q (w 0x16942e4855e9a93 0x43c1ea84c49d03 0x3a16348888c9d07 0x3a1e17e82f30ff1) (w 0x8a2744c3190e69 0xc5a2d8c2a70b62 0x290c6514e8b83de 0x1a4c19c89c09d1b))) (q (q (w 0x15602a813e9d1f 0x2e62597cb2f0815 0x289a748c3cd1916 0xa7411c4a27822e) (w 0x40c6d74e938522 0x3a5e64588d49d2b 0x250a74cc1ef155d 0xd0c73c4e9b9916)) (q (w 0xd246ad4e79839e 0x3a7e4e287fa9d3b 0xe8414682990265 0x1184291413386ea) (w 0x21da291cbc715ca 0x253e43c8819129e 0x3a750c1e9155d 0x3a8e003800d0016)))) (q (q (q (w 0x19ba752c1c31551 0xae43ff424d849a 0x3aa601f82209d4f 0x394a755c2b91ac1) (w 0x2c71d4e538016 0x3ab61b782389c77 0x278a757c2b11ac1 0x167c758cd610c6e)) (q (w 0x99613282009d67 0x8824a9c6ad12a5 0x1ab473c4eb580a6 0x16ac4df822a9cf3) (w 0x3ab275bc1ef0662 0x16941144ead86e6 0x26bc2d286249d73 0x9bc1104ebb9152))) (q (q (w 0x29045444ebd9512 0x322c59b8df69d7f 0x18662f286189d83 0x25f61e9897d0981) (w 0x3882758c5991d61 0x38864c885a50b92 0x3aca761c811101a 0x19c3b04a3b9476)) (q (w 0x3b1e21984029d8b 0x7e4105856b1271 0x2cdc2bd4ec98b6e 0x3b36560861c9d97) (w 0x37e41738279166d 0x37e61058eb31ac2 0x3ace26183510da1 0x3af2625cc4b1579))))) (q (q (q (q (w 0x3aa40914ebd858e 0x312e1588c4a9d53 0x8a2767c7cd1631 0x29cc5864e1b9c36) (w 0x3b462ce864894e7 0x7ac5694ed38d4a 0x16c603d85b09dab 0x226a76bc5f50af5)) (q (w 0x36a76cc4890926 0x2ea448a46b18d62 0x3b7602088fe9db7 0x2cce0fc8b33127d) (w 0x3b7e2e485a50ab1 0x8e2770c5d50471 0x7544a94ee395a6 0x29c60868a7092a7))) (q (q (w 0x2a244828b611dc5 0x2416113822b04da 0x3b8e0f7807d0b56 0xe7a772c3d315b1) (w 0x271c6894ee78396 0x3ba60278218938f 0x1c9a482c1ef1209 0x17946fa47278bba)) (q (w 0x8e2775c67700b6 0xb2c16882b303d2 0x11bc1eb87249ddb 0x7ec2b54eef89fe) (w 0x240c1d84ef18bc2 0xa1c3ed42df85be 0x206c1a188969207 0x3bd6140838c9de7)))) (q (q (q (w 0x1b9a62acc55027d 0x19c1db4ef79cc6 0x16944828edf00e2 0x226a77cc1ef0fc2) (w 0x3b7a77dc5150a36 0x3a4c70d4efd8a96 0x3ac415b898508ba 0x1e3270dc20b1ac2)) (q (w 0xa0430c4eb180ce 0x3bfe2ed857e8c33 0x5e2780c5fd07e5 0x27941c741798a06) (w 0x2cd41d949e58a72 0x3c0e0fc82da966b 0x171a782c2b911fd 0xe5441c45c78f32))) (q (q (w 0x1b145f44395937e 0x3c1e4d488548f33 0x4ea784c4910a91 0x45c3b04f0b834e) (w 0xf5c36c4f0d8226 0xf3477f43d787b2 0x31c6638893e8db3 0x3bfe0e182870719)) (q (w 0xa6e14d828f0471 0x11f40e189d51dfd 0x1ab428089329dff 0x3c3e32e88dd136e) (w 0x2152788c285071d 0x115c44d4f138352 0x3c5e1758d949e2b 0x396a719c3531c65))))))) (q (q (q (q (q (q (w 0x380a72dc1c70686 0x2fb44ae4f198a1e 0x215278dc4f70a1e 0x3ab41d04f1d8a06) (w 0x4ca78fc2a50ba2 0x1ec11541338ca2 0x3c8e23c84089e43 0x11f41438ecd1d49)) (q (w 0x3c2e0818f0a9d9b 0x14da792c3390cd5 0x130a560c6171582 0x9bc51646d38da6) (w 0x7e41e686c09e4f 0xdc2794c57b0af2 0x3cae34487fd8ffa 0x19443438461178d))) (q (q (w 0x193e2d3864e978f 0x2662796c0b505c9 0x3cbe081850f033a 0x2222798c46f1819) (w 0x7dc2ad45b38b66 0x7d42ad41f78aae 0x184433a4f33878a 0x307c241862c8c23)) (q (w 0x155c32982a1077e 0x51c70d4f358ab2 0x3cde105822900fa 0x3cd279cc9bf0451) (w 0x17245aa8c610c5e 0x3cd62ff824296ab 0x2ffa79dc5ff0af5 0x7bc77e4f3d818e)))) (q (q (q (w 0x26fc55882229dfb 0x152c19881ef1daa 0x1ed42fa8a509e7f 0x7c418b4f41854a) (w 0x9c430343c5878a 0x3d165aa88469e87 0x15f27a3c2710fad 0x3ab41704ecb9d96)) (q (w 0x3d26158820b1836 0x1ed41a083711e69 0x2d562d18b549e6b 0x3ab251fca3f05b5) (w 0xfc03f4c1b9836 0x1c00587609e97 0x4245734761801a 0x2cec7568b9a95cf))) (q (q (w 0x152c5ff82b11e66 0x160c440888710f2 0xa825cdc88d0b0a 0xc1c17042a198c2) (w 0x3cea184ce930612 0x2a3a5ffc2391562 0x18042bd4a8f877e 0x19545f582391562)) (q (w 0x174411c4c618ca6 0x195461e866f0ba3 0x189279dc66b0c5e 0x3d3e76b8f4d84da) (w 0xce41a585f915b5 0x3d3613a8f4c8697 0x20a27a8c9cf1025 0x91c2ac4f538366))))) (q (q (q (q (w 0x194c33642479592 0x33ce2c68cf29593 0x2b927aac5ff15b5 0x19547704f578c0e) (w 0x3d662e986669dc3 0xce43358ee10cdd 0x3d5e5e38f569dc3 0x2b4a7adc3070699)) (q (w 0x52a126c5d5049a 0x19cc30e4f5d838a 0x3d7e14085ac8ce7 0x1f5a7b0cd9f0dcd) (w 0x177c72c4f638bfe 0x123c04484469cb3 0x2b32223c5d3077e 0xfbc2be4acd81c2))) (q (q (w 0x9601286e29ecb 0x210a371c2b10e45 0x197471547238d26 0xd2e348834a9087) (w 0x3c7a1ebc3af07ad 0x164c79f4e2b8d56 0x39662db8e589e3f 0x298264dc1fb1935)) (q (w 0x18cc4f64a6185da 0x4ce34a813293db 0x318270dc5991c35 0x37641654c618c5e) (w 0x273a79fc34901e2 0x12247294f678b1e 0x27264e485369ed3 0x19ac33786550ba1)))) (q (q (q (w 0x2a327b5c3390ba3 0x104a7b6c7c90ed6 0x7bc76f4f6f87c6 0x6f402e81409ee3) (w 0x34d669a88929ee7 0xba2311c9ff0c45 0x117441049ff8c66 0x20866fb8c8b1c36)) (q (w 0x2a223a3c7470bd9 0x27364fc89cd1eaa 0x3a8270dc1b30275 0x1b5c3734ea19512) (w 0x17be72a85ee9eeb 0x39560dd81c10fdd 0x152c2c785fd14d5 0xa5e14b80a89eef))) (q (q (w 0x2dea7bccd8f1101 0x367c39b4f7b8bca 0x3dfe019813e9efb 0x3e0614282810e2d) (w 0x22027c1ca891dd9 0xfa41d94ceb99d6 0xba41a8867a9f0b 0x15f42bf86370bb6)) (q (w 0x2a3426183cd01ee 0x3e1e280897b1346 0x2e927c4c2fd0fed 0x33cc3488dc70436) (w 0x28ec410421b8b92 0x300409d4a3b916a 0x2a245ef8238974b 0x3e2e317866a97bf)))))) (q (q (q (q (q (w 0x3e227c6c2791d81 0x16144514f8985f2 0xb827c7c63f1152 0x19945ef8203042e) (w 0xd1c15881ef0abe 0x161448642179d32 0x3dec38a46659226 0x243618d83210586)) (q (w 0x2432460c7491181 0x41c261490d9ebe 0x217c44248c19182 0x9c0cc4f7b911e) (w 0x3e461e08a6703ee 0x1b3a7c9c4a71135 0x9c25d4f95894e 0x224c57b89c89f2f))) (q (q (w 0x394a4e4c1c1097a 0x9342e982391f2a 0x3d8c7bb868f0cce 0x223423b89c90ca2) (w 0x29ac440837b0bb6 0x21e42c78f7b1f22 0x9363fa854b111e 0x2f1a1bdc0dd16d1)) (q (w 0x140c41e49c986ea 0x3dde65b88a094d7 0x14dc4b5c96b0275 0x20ec7c8c5030206) (w 0x220423b8cdf0032 0x32dc446859b110a 0x21ec35383ab0c92 0x3cd44d9424d849a)))) (q (q (q (w 0x93612687f49f2b 0x2bc27ccc5f50c55 0x3e627cbc3cb1f2e 0x165c79d87b50732) (w 0x165e3568497140a 0x28161d282931459 0x15240d284990fd5 0x237449986ad10aa)) (q (w 0x9344474a2d8336 0x27b628089ec849b 0x268260ecc1d0281 0x93247bc65111ee) (w 0xf0444e424d99ba 0x38027cdc63f1086 0xffc5464e018a06 0x3dac14a83a49f3b))) (q (q (w 0x183c33a43a58686 0xe247af838c8c1f 0x62a7cfc2c31ebf 0x299a7d0c08501de) (w 0x15727d1c54b0b22 0x12d27d2c5d3078e 0x2be46728fa781ea 0xea257cc653094e)) (q (w 0x2572793c3a31e4e 0x40c42a4fa99b92 0x322c1e68d891f57 0x93453788dd0382) (w 0x3eb613782389b13 0x9346c48a6f1265 0x3ebe53788aa9b13 0x3eba7d8ca6f11b9))))) (q (q (q (q (w 0x9346c48fb105ee 0x362453788c49b13 0x3b4c7d54d89849a 0x3ec617b89989f5f) (w 0x25723cfc20b0f3d 0x2c344ae4fb389c2 0x13dc7d84fb593f2 0x25741a886510d12)) (q (w 0x3ed418c84e1068a 0x1b9c37789a30e7e 0x215417b8f0b034e 0x3b4c45588dd1f5e) (w 0x278c6728f849f5f 0x3ec631b86390572 0x1a4c4ae8f1910a9 0x22ac46e82f71f5e))) (q (q (w 0x36261268d891da6 0x18b278cc6a71da1 0x216a715c2a51c56 0x11f448a87eb1752) (w 0x11a4715895508ee 0x12f4099895d14b6 0x1e7a42dcf190416 0x3ce403d80630a96)) (q (w 0x216c1a1833303b2 0x3c64499820b1776 0x11f476d485b897a 0x255452d822908ee) (w 0x216c35589b7072a 0x24cc10583810cba 0x6a42c983959e32 0x3c6449988550206)))) (q (q (q (w 0x2ea62cb882090b7 0x15ec4f18b75166d 0x82c3358f8b0c66 0x8401f8f049c57) (w 0xe6479c8a4105c2 0x38ac19987b50726 0x2eec7ca820b1752 0x346276dcf190d5a)) (q (w 0x3b6c2cf891500ba 0x1fac0818f1b033a 0x39e45c6883310aa 0x216e25e8f1910b6) (w 0x362442d8f191189 0x3e1c3c1485b849a 0x386c72483889a33 0x18fc44b4d898366))) (q (q (w 0x50413f8c9c9c93 0x3e1c5754c9d871e 0x140429b86450c2a 0xa1416146159a32) (w 0xe3c1c488c115d7 0x1eec3d8874112f6 0x346429b84770c2a 0x18560e085610a02)) (q (w 0x34662a581f115e1 0x3b6e1db83b313c5 0x322a782cf8d1bed 0x3c2c373897b1c82) (w 0x3e2431f883d0206 0xa9c24e8f989c83 0x3d527c3c6a91ed6 0x3e2e3498e8f11ee)))))))) (q (q (q (q (q (q (q (w 0x93442d8e411c91 0xc9c428838c9c83 0xba46c48351063a 0x386c07b81b30e82) (w 0xc9c38a48518de2 0x2bac1c74d89863a 0x25ec6e44aeb8712 0x4ec68e88ae9f1b)) (q (w 0x18fc41e81031f2a 0x34763568bbb0336 0xb84010803f1d4d 0xe4c1cc8f391482) (w 0x3e5471583330f6a 0x2eec68e82fb1752 0x8610584bd0d5a 0x2a325d4cf350265))) (q (q (w 0x37dc1e685db0ede 0x228453588af1916 0x3a9a010c0210c7e 0x3ab417382e1009a) (w 0x152c6458ed51a32 0x2ea4010476f8416 0x93425e8e410b26 0x8b42d6402190b6)) (q (w 0x1b2c116cf9f15d6 0x347631f88949753 0xba2010c85b0042 0xe4c170485b856e) (w 0x165c7158bbb1f62 0x165e2cf820b0d5a 0x84715c63f0fed 0x3904537880e9c83)))) (q (q (q (w 0x34b2010c24d0042 0xf5416e810b1dd6 0x35dc39686f11346 0x1946f287bb0f62) (w 0x93617a810905a6 0x1f6a16ec2f51b3d 0x386c7b9881b1f0e 0x1b9c69588a10b32)) (q (w 0xd7412688a905ba 0x4242b0863f112e 0x3c2c41e4e4185ea 0x86c4544ea785ea) (w 0x3a9c37787b91bca 0x390431f8897115e 0x152c5a44e4185ea 0x25fc4bd82db098a))) (q (q (w 0x2274753859f0dce 0x424720863f112e 0x20f25a4c02105ea 0x39063d8897b1baa) (w 0x315a775c0210c7e 0x17cc2fa8c1f0f6a 0xf1c35582a51d76 0x210c454854b1dbe)) (q (w 0x307e2b0865d1bca 0x3bac62bcf95115d 0x8417a863f183e 0x35bc07a4ebb9692) (w 0x279c25d86310952 0x1ffa76fc3c10d5a 0x176c7944eeb81ba 0x130c54b87cd0cea))))) (q (q (q (q (w 0xf1476f88a114d6 0x2d2417a81090a96 0x8431f889d0b3e 0x2d2431f8c571d76) (w 0x217c42a4a6b99ba 0x315e7858b498b26 0x3aee01082ed14d6 0x3aec769ced311b9)) (q (w 0x3c5c7694ebb94d6 0x42475d86e712fe 0x3ca275dca6b0042 0x167433b85db0a96) (w 0xd7439689330f9e 0x4241768f171a56 0x3cd608487669e53 0x234c7c3c1a91081))) (q (q (w 0x424176813b1e52 0x3c5c6e488d29e53 0x3ca4373897f12f6 0x8453581091d76) (w 0x25fc4728b489d77 0xbb47698c570dce 0x3c2c695884a9693 0x39841114c578212)) (q (w 0x186a1c1c27f0706 0x164c1c1838f176e 0x14dc27b868d0bb6 0x1944438895508ee) (w 0x1c7c499895d0382 0x1cfc37687a90dd2 0xd44378878f0dde 0x25fc16d81f91b22)))) (q (q (q (w 0x3aec5a48c570dce 0x8408482ed14d6 0x186e3ac8c6e8707 0x10d42024759926e) (w 0x11c4100853907aa 0x13fc3888a190e0e 0x8ec1c7440589f2 0x130a11dc321057e)) (q (w 0x1c1c1008033080a 0x42416980650e22 0x251427b8a9e880b 0x10144a8887118de) (w 0xb6c2b081c10476 0xd4c1a8810905da 0x4243ac8d9106b2 0xe0c202cd9106a2))) (q (q (w 0x25ec3a9873f0f1e 0x1bbc378871f12fe 0x315c37486e70dda 0x29ac75d8b4905da) (w 0x2a7c46d43838042 0xd44344887109ee 0x1bc44bf878f1b22 0x19447c3813b0dce)) (q (w 0xe0c4db88d311c2 0x42432e8ebb1692 0xe0e01082ed14d6 0xbb45358b4918ad) (w 0xf406d4bb78042 0x315e38887070402 0x252449981c10476 0x25ec374871f0ac2)))))) (q (q (q (q (q (w 0xd641a986ef0e7e 0x2d2417682db1b22 0x4245db86e712fe 0x315a637c02114d6) (w 0x3c5c17682db12a2 0x36441ac83530212 0x1d640e0823b0c36 0x3c5c1a88b4918de)) (q (w 0x25fc4bd873f1b22 0x1ba437386ef0e3e 0x29ac0848561176e 0x2c8230dc02105da) (w 0x1b4c0fc83c51f0a 0x1b4e2808f34878b 0x4ec56a837b0789 0x26dc28086d30dce))) (q (q (w 0x233c2ce88d30c8e 0xe0c30d88dd1da6 0xbb453581090cba 0x164c11243838042) (w 0x1f3c33c41e383c6 0x364428783c58e5a 0x1ab4502835110aa 0x191e74a88548c37)) (q (w 0x1fac30d83431066 0x424176813b0336 0xbb4084813d00ba 0x215230dc6ad1da2) (w 0x186c373897b1baa 0x367a30dc6ad1da2 0x4ec42a86e706d6 0x3b4430d8915145a)))) (q (q (q (w 0xbb4084852d0d5a 0x3c4c09d461b8702 0x186c49982ed0212 0x28b636986e68eb3) (w 0x186e30d89330eb2 0x186c3accf9512b9 0x8453583831e32 0xd6c0d38a608707)) (q (w 0x1b4c4e788ae8c37 0x225c4508d2b0dce 0x22ac2ce8f1910be 0x29ac01081090706) (w 0x2d2647288548707 0x25ec374871f0809 0x1bbc39f86ed0ea6 0x25fc78b86f10f1e))) (q (q (w 0x10160848d2b0dce 0x2204449859b139d 0x1b9c4bf8f17080a 0x32dc08488851a56) (w 0x29ac1c18021111e 0x223a202c38310f6 0x3dea3a9c38314d6 0x224a4e7c52d0b1e)) (q (w 0x29ac4e74bb79f2a 0x36424e7c7530706 0xd0c5028351078a 0x66c0da87d91032) (w 0x42409e813b00ba 0x1a9c51685010032 0x841c18885176e 0x3de44e78753080a))))) (q (q (q (q (w 0x10143a986a70706 0x203a1c1c38310ee 0xe0c1e2c7f70c7e 0x217c2ce87f4880b) (w 0x1dac6788b208ea7 0x1cb454981f90f92 0x20143fd8d830f9e 0xe0c3fb84050ea6)) (q (w 0x3c643fa40218042 0x861c184050042 0x1014010858f1ea1 0x2c1f940218706) (w 0x101631f88548707 0x15f42bd845d0705 0x194c25c8ab1078e 0x164c2a586310caa))) (q (q (w 0x1d4e31f89328707 0xe0a42fce2f1915 0x35ca4e7c63113ce 0x2d0c0058225094e) (w 0x3b043cf845d04e2 0x164c2a58c8b1bee 0x29ae31f8832945b 0xec2549c1cd1aa5)) (q (w 0xf2c1e3800b001a 0xbec17b88dc9643 0x237410e8854976f 0x70439a4c578c7e) (w 0xf346f389e298df 0x33c620584090772 0x344083812d1751 0xd42634ba98196)))) (q (q (q (w 0x360e1d784c09aa7 0x12ea730c50f10a9 0xf544b84e959642 0x18fc46243d580ae) (w 0x19ac2ea89ce9d77 0x73c7934ec18b72 0x25d47568a049da7 0x25d61a1818b1bf6)) (q (w 0x18fc419834310dd 0x315c01080cf018e 0x28163a283ba90df 0x167c3c18a9f1229) (w 0x215408183950ece 0x255444789331e26 0x1aac31f88c51e1e 0x315c1c0886f0d5a))) (q (q (w 0x379423b8148872b 0x21be10e883c8293 0xf5254fc395112e 0x2d3460f43d5820e) (w 0x165c41e889d0206 0x1dba62bcb970ce2 0x22840a4889d0b3e 0x33c26fdcb9718ae)) (q (w 0x1f6c2c5847b0b26 0x165e2cb8b8d113a 0x2274151807b0b79 0x14dc55484770fb6) (w 0x1d3c3c185971142 0x37ec09881370ece 0x2e5c1058671018e 0x6d462b88a08263))))))) (q (q (q (q (q (q (w 0x2a7209ac131026a 0x4d443b4137894e 0x2a7c45588950042 0x20f209ac3951152) (w 0x39e409888a10352 0x19ac4ba88608263 0xd0c35681cf0b72 0x206c09888768b2f)) (q (w 0x225401088a9026a 0x4c654f83951156 0x1dba09ac78311e5 0x2a7c09888770b32) (w 0x2152098c395112a 0x3c5c39687cf161a 0xe5631f88dd0212 0x1ec22dcc1091b91))) (q (q (w 0x16f60848de51906 0x16f43b7c1991139 0x352a2dec8a9018e 0x2a5c2dc88a1139e) (w 0xb642a58ed50e56 0xd7408484bd0b32 0x22ac44b85bd10ee 0x840638ac7072a)) (q (w 0x37d21cac13105a6 0x1ab476045bd9b8a 0x1b447d448618686 0x25d628081090ce2) (w 0x25d454fc36b10a9 0x218625e88611266 0x25d61a186ad1da5 0x18fc4198861111d)))) (q (q (q (w 0x33c0988395018e 0x37943b748618042 0x31c563ce410edf 0x3e6a62bc8a905ea) (w 0x18347208561183e 0x22ac43b82f518ae 0x84098839510c2 0x341a1caca6f0263)) (q (w 0x307e44288618d4a 0x275262bc3950262 0x22344408ba908ee 0x140400c887d10f6) (w 0x14044d18c15025a 0xeca59ecb3d1f1a 0xfa41e18c838952 0x166c20b8419096a))) (q (q (w 0x2ae42348881082f 0x70409f853700a6 0x1e0c3738019018e 0x2ae659e850110f6) (w 0x2ea648788e31751 0x18d42548b430769 0x105c25a84bb0046 0x11dc5d440238b36)) (q (w 0x8c4298477119e 0x40c096853708d2 0x2cf439b87831572 0x842808019018e) (w 0xeac62b83950262 0x3e3460f44178262 0x18e41a08a388b37 0x29e41dc84b90cd6))))) (q (q (q (q (w 0x1a9c32489ed0b06 0x214c23b88790a02 0x40c097812d108e 0x363c4d1859b01ee) (w 0x4b60638c1f0d4e 0x66c35389631e4d 0x1e0c28084770a6e 0xd0c0e58bb8825f)) (q (w 0x4bc46188310fd2 0x1e0c28086a7195e 0x66c55487e4825f 0x20941a18f270396) (w 0x4b43c1812f1226 0x363c0678c1f0a02 0x4c420b83ab0d4e 0x212a096c3950042))) (q (q (w 0x3c5c3958a971baa 0x22140848f1911a6 0x4c44308131025a 0x14dc0e08f86825f) (w 0x1b4c3c18f1908ee 0x219446d43958a02 0xe5678c8109072a 0x15e45f586011929)) (q (w 0x103431a84a7077a 0x233c01184b50976 0x31c2ce8f19072a 0x8e08488650ce2) (w 0x8c084886510f5 0x2c843008ee0872b 0x18c432984b919fa 0x31c40c83430cd6)))) (q (q (q (w 0xe543538023019e 0x4b40108131025e 0x35c2011c1310756 0x29bc43b412d837a) (w 0x1012011c0230262 0x3e2c516412f834e 0x3b544e78f590cce 0x12f42c9820b0a96)) (q (w 0x3e2c4ae413187f6 0x4c47c58892872b 0x12ec2538b208263 0x23dc5218bc7096a) (w 0xe52098c131126e 0xce450343958c7e 0x16042ed85ff0c2e 0xf341ff88850416))) (q (q (w 0x25ec3d484c5027e 0x1ec43db86350de2 0x342c2c584b50f76 0xe5435d89330ca2) (w 0x31c0978a6b0262 0x2edc01080cf0046 0x69c1a88734825f 0xc642ff883f0d0e)) (q (w 0x19444fc8e8f0d26 0x207446488bb0b16 0x33c011812f118a 0x2382097cbb70042) (w 0x22c4469881f1f16 0x840678023025e 0x4c67ca8836825f 0x324449b85971191)))))) (q (q (q (q (q (w 0x3e2c46143ab8262 0x10164ac88311262 0x20fc42583951029 0xeac202812f0206) (w 0x840678023018e 0x32c06885bc825f 0xbb416d82d300ca 0x1cb46c883590212)) (q (w 0x23841cacd0b0f76 0xe5442a43ab92ba 0x267a1cac561034e 0x2104396868706a2) (w 0x379474787bb0bfe 0x1016349865111ba 0xd4457285ff1d1d 0xc64202839514c2))) (q (q (w 0xeac17689f90d26 0xd646fa43958ac2 0x25ec7418d9105b6 0x342c3dd87b10e5a) (w 0x29ac1ca893311a6 0x34406780230ac2 0xbb408480210196 0x24da1cac2d300ca)) (q (w 0x4c60988c9112ea 0x4c41ca863f12a9 0x840678023025e 0x4c61358b08825f) (w 0x194447b8f551e49 0xeae0cc8918872b 0x4bc0cc863f1229 0x2572097c021018e)))) (q (q (q (w 0x3364202c0230c7e 0x28ca097c12f081b 0x33c53544178696 0x140c52b8cee898b) (w 0x237423b88550206 0x1314648863f12aa 0x165e010812f080a 0x19443c80330305)) (q (w 0x19f459182e88b37 0x278c2bd83e90766 0x12d431c86350952 0x223c1ca820b0b3e) (w 0x165c48a80c7097a 0x101401084c50c7e 0x60c01a8976872b 0x1cac3738a97027e))) (q (q (w 0xd6c50d8eff1b3e 0x231408488550a06 0x255446e81c1072a 0x2edc2cb863f11fa) (w 0x34420284c51922 0x4be09780210196 0x14dc6f580351e61 0x25dc28687f3027e)) (q (w 0xe5608181a90a06 0x224a097c40d025d 0x3d9c011812f14de 0x32ac5e0412f825e) (w 0x354c5f344059bca 0x1a2438a881b09ee 0xd541af82851f16 0xe3c6f4889506a2))))) (q (q (q (q (w 0x1bc44bd86fd0712 0x1dbc3dd87b10e82 0x194444c88a5018e 0x27e418c86930206) (w 0x316c7ca8897034e 0x847ca88971f12 0x20f44558023115e 0xf8409b440d825e)) (q (w 0x167c2a58b93151e 0x3e240a4889d10ee 0x840638f95112e 0x6a44558023115e) (w 0x20f420688a10a06 0xe22010c12f1152 0xc647c488951efa 0x23dc335889715b6))) (q (q (w 0x6a445586511f2a 0x1a4441e840d1142 0x8443883510be2 0x86011812f115e) (w 0x22bc3478ed110ed 0x8609780210046 0x3012011c30b0699 0x4de6f58537065e)) (q (w 0x1fd21e2c0210789 0xf1601083c514de 0x19ec0fc86d91519 0x25fc4bd89a314c6) (w 0xb9a206c35d0a02 0x18fc46684c59e0a 0x24426045978416 0x3a42cb8cc88123)))) (q (q (q (w 0x18fc2214597878a 0x12a45358cc90392 0x1c44224443896a 0x16f60cd81a102aa) (w 0x257442a8d1b0e6d 0x160c2de87350712 0x30a407b83510f3e 0x12f410582e505c2)) (q (w 0x192614387d88b7b 0x110c19185bd1991 0x12d431c86350952 0x44c755444387f6) (w 0xf1422187528b7b 0x119402844438b2e 0x45c10a85810016 0x218c1f483bd00d2))) (q (q (w 0x18d4253863f122a 0x110c2cb84b50976 0x1ed47934443878a 0x754232c6ad1712) (w 0x23322cbc63f11ba 0x110c07485970c7e 0x361c46e4597878a 0x143c420467d8c7e)) (q (w 0x13dc0b488e10d4f 0x23340ea80c28db3 0x12ec33e863f11ba 0x30e22183c50b2e) (w 0x1d4a048c0910cf5 0x68471c40c38186 0x2cba221c50f06c6 0x110a2cbc05300c2))))))))) (q (q (q (q (q (q (q (q (w 0x54c41e81d31206 0x1f1c25983b90b2e 0x162c6f287b90eaa 0x8544fe88a91156) (w 0xf1406c80e90ffe 0x22746fc88768b2f 0x1ffa2cbc8af0b2e 0x12ec25a84a91b0a)) (q (w 0x12d431c8c29078a 0x11922cbc3c50b2e 0xf142cb88971496 0x2d32232c0c31142) (w 0x3a441e876f0a1e 0x22a423280f71766 0xf1406188af1156 0x119610584c48187))) (q (q (w 0x74c1108b1d055d 0x18e40aa802b05c2 0x3a467280710976 0x82c1c082f9119a) (w 0x1ab45dd402b8032 0x50e07481430736 0x18e4157cf0505c1 0x11940158143096a)) (q (w 0x30c1e280190416 0x3a457a402b8ea6 0x642328bb30287 0xae1e280c30056) (w 0xe1c504827f03c5 0x3752061c7410daa 0x19c06188550ee2 0xc8c447835d041a)))) (q (q (q (w 0x257446288ff1066 0x36407480e50c7e 0x266c47f40c3818e 0x5442548d850c7e) (w 0xac06184b50976 0x25405140c3878a 0xe6e3568f2683c7 0x11961b5810d134d)) (q (w 0x23140b484f710aa 0xac31f895d11ba 0x2372061c0c3078a 0x29c441e44c58c7e) (w 0x19f644a88af0b2f 0x2541098061102d 0x1ed425086d1098e 0x19ac4f3836b021a))) (q (q (w 0x2a7432984a7107a 0x152422a8d5509ee 0x225c52586ad02d2 0x36407487ff0cfa) (w 0x30c44a88af078a 0x22a444a8ac70056 0xac06188af1156 0x19f631f88fe8187)) (q (w 0x2154395850f1b99 0x18fc4ae88c51692 0x1b4606180f70056 0x25744628b5710a9) (w 0xac36886d90c7e 0x1b4606180f7078a 0x12845e18293074d 0x279c3da808d028a))))) (q (q (q (q (w 0x19ac6f184b51b46 0x2a7432984a7000a 0x1ab42a484551aaa 0x22542cb88971496) (w 0x12f406186d1115e 0x2282002c02b078a 0x2df2002c0050ea6 0x199c25985930aaa)) (q (w 0x14ac061c653094e 0x5a41cd84550f6a 0x22c40ea81458d5a 0x165e00c8b9505de) (w 0x35543da80c31135 0x1ab42a4839b08aa 0x231417588dd03aa 0x22ea061c0190b2e))) (q (q (w 0x30e061893305de 0x2e5444b8a4b0289 0x6406188a11156 0xf1425e802b000a) (w 0x2c0038eda800b 0x152422a89930922 0xae2de85990d52 0xac79d83091e6d)) (q (w 0xae35485990416 0x30e1da83b10965 0x2c0a2c007001a 0x11544c984910613) (w 0x223a2cbc6a90a92 0x25fc4cf88c50056 0xd8c19183890e6e 0x257446e88551066)))) (q (q (q (w 0x7540cd84bd0c7e 0xf1400285970392 0xbbc01588b08b7b 0x642cb81d505f2) (w 0xac17588c48da3 0x16f400c86d111ba 0xf1425e859703aa 0x1c5c61d45bd800a)) (q (w 0x10be756842e8da3 0x21da2dec5bd0ea5 0x12f453888950056 0x165c52583c5107a) (w 0x142de88af1142 0x29bc4424005878a 0x1ed2002c005196e 0xae1d383a904e6))) (q (q (w 0xf042d185631725 0x129c25945638b92 0x1c5e0678e028b7b 0x29723a9c58314a1) (w 0x33c4cc476f80fa 0x42417681b50f3f 0x1e7e081879e8fe7 0x356a40bc63905c1)) (q (w 0x367c373813b018e 0x287c409835105ea 0x43419f88931586 0x22bc58388370346) (w 0x218e4bf88e490c3 0x21c63f5805d1229 0x21aa04bc043012d 0x20a435c34106e2)))))) (q (q (q (q (q (w 0x8cc1be48e58162 0x3d425c42338462 0x34003800b076a 0x10221bec5d31642) (w 0x194c59049039596 0x12ca4b1c9911c42 0x14546ae49758c62 0x183432e89b89337)) (q (w 0x17463da85d0933f 0x8e24d3c63f1141 0x195476a8e93095e 0x26e62d285c90c5e) (w 0x12be15284af0f69 0xcf24e7c3771ac5 0xbf444b433d8a1e 0x25c1fb42fb85f6))) (q (q (w 0x10ac211809908ce 0x2664dc8962812f 0x5121fbc3b50965 0x174c0b4851511ea) (w 0x270c66e41699a8a 0x26d46d1802288cf 0x8e4fc84a7075a 0x186216806103c5)) (q (w 0x273a0f1c1d508a9 0x26d47ad43ad8c06 0x72422b8997131e 0x23d628d84550a7e) (w 0x180410983ef0b01 0x197431f89c48427 0x1e5c2b443ef8ce2 0x228c5cc868b0bb6)))) (q (q (q (w 0x23dc31f8f9506e2 0x18fc70e43719386 0x270c338838106e2 0x180669f866486e3) (w 0x279c1f783711f2a 0x5a41be84a70a2a 0x5a66a28c911386 0x288c0f786330591)) (q (w 0xeb43da4371867e 0x120429f43ef93f2 0x1e5e05a80f48ccb 0x3e4a4c7c59317fd) (w 0x1ed2332c9e70cca 0xdf46a849b98406 0x2c1da437d9642 0x16ec3188f59138b))) (q (q (w 0x2c841be84b306f6 0xd6c7b08f0a86fb 0x22042c38886939f 0x75418249e3911a) (w 0xa944358c08940f 0x28b66b48bde9413 0x2162528c2950f69 0x6d4403486190c2)) (q (w 0x6d440e4a619056 0x2ae6276853894d7 0x12a43104ac788e2 0x26ea0a6c4b5029a) (w 0x5324ddc60d1386 0x1d1c1ed414d9c22 0x2a342b3826708a2 0xd74087867b05ae))))) (q (q (q (q (w 0x29a087c5011b92 0x308423f8a19064e 0x25ec4d1810e814f 0xcbc053410f92fe) (w 0x1d043c585371bd6 0x268c60b87bb0f72 0xcfc66e40a78a02 0xf6e43d8a1105af)) (q (w 0xb1e5d182c70971 0x9fc3c588f30c51 0x11463228a4d0f72 0x11442c18f4f15e5) (w 0xf0459081bb0bf6 0x2c1c51682c71032 0x18bc00c85c910ee 0xc644c886530c62))) (q (q (w 0x18fc4cf85011422 0x261a163c88507b6 0x37544294451836a 0x38bc208447f9186) (w 0x142c398474780f2 0x184e1c78aeb0c26 0x6ec40c8b0719b9 0xb5e16b887a91e7)) (q (w 0x224a46cc8d91de5 0x261e16b887b1366 0x38440e88b511089 0x211c3ea87f115ae) (w 0xf043a34a2d907e 0x380406683948e8f 0x2b2e5ae8e5c872b 0x11947008f3d10f1)))) (q (q (q (w 0x542cd4ae58a02 0x4fc2288e2d1552 0x1cb4378897b0f16 0x14043dd87b10f72) (w 0x296a2cdc10905a6 0x130c54b87cd0c22 0x524084859b0c8a 0x20ea2cdc501111a)) (q (w 0x21dc56587f515ca 0x52444083c10c7e 0x261c1638501111a 0x19aa16bc01905ae) (w 0x282c5ad461192ea 0x25d60cd863f10ee 0xb5c4ba8cdf0fe9 0xb1c44642d790f6))) (q (q (w 0x2204234874692eb 0x22023a3c1490a6e 0x32a400c814913b2 0x261e4ba863f10ee) (w 0x1144263803d17cd 0x1ec4378897b0dae 0x19141428e330f76 0xf60848a4d0e6a)) (q (w 0x17fc34382730af5 0x160c35c88870a96 0xf45bb88789597 0x2c1c54488191596) (w 0x21f418c801919ba 0x32a43fa86511112 0xb5c1638893130e 0x276443b403d92ea))))))) (q (q (q (q (q (q (w 0x52444089878c7e 0x39da565c0190a02 0x305c29b832f050a 0x1d044d1878b071e) (w 0x2b963dd87b10f72 0x1ae444382110c29 0x21e457286450b06 0x2a2440c825b0b36)) (q (w 0x2b2c3fa8cdd160e 0x21f4444803d0a02 0xc6416b8019058e 0xf616b88f312ea) (w 0x185601e89c11125 0x2c6440c88c11b11 0x1fd43098619160e 0x1d1c237860f10ee))) (q (q (w 0x5246f585370c7e 0x1eec3a0888910fa 0x1ea43d889a312f6 0x1e2c75287d90f6e) (w 0x140400c86450f72 0x84c729460f91e6 0x304c5ef8653041e 0x21dc309c54b0cd6)) (q (w 0x3e8c1288a8f0c7e 0x221c1e0854b0aae 0x183c2c186b919d6 0xb5c01e89750c2a) (w 0x38ca01ec885058e 0xb1e1c78389050a 0x393216bc1491101 0x183e0dd8a4d105e)))) (q (q (q (w 0x2867ce8bd10141 0x29c1b08bf91c99 0x37ac29b8c210142 0x1a444498af7065e) (w 0x222443e84bd0c1a 0x25ec3dd86f10e82 0x1ee43c587b11346 0x4c433646158376)) (q (w 0x293472683191b12 0x4c0ba41318376 0x1bec37880cd0282 0x5d62398ab88027) (w 0x11bc3bb850d1075 0x19746f585330a6e 0x704446888910fa 0x1bee38c84f288e7))) (q (q (w 0x25420a6ccf70299 0x11247b64719982a 0x20be28085371842 0x1e0c4bd89a3114d) (w 0x20ea417c501105e 0x1f643a387f5072a 0x1bc44bd878b1552 0x19143dd87b10f72)) (q (w 0x2bdc444887d0cba 0x1aac44684bd0d2a 0xe56296803d10f6 0xf044ec8e1103ed) (w 0xf142cd8b9a83ef 0x221c2a581f70fea 0x224c1ca85830d72 0x1a5457b81491102))))) (q (q (q (q (w 0x21ec355888d097a 0x21da1cac52d007a 0x166e40c863f1e7e 0x91c62c4395872a) (w 0x91e2e4858d0a96 0x9ae33a826b0bd9 0x7da2f6c0e50975 0x160c67588870a96)) (q (w 0x229e0d1883a8e8f 0x22321cac59b072a 0x5322cdc87b0d56 0xf042f6414d81ca) (w 0x23ce66c888c9183 0xd8c2218e0b0cf5 0x268c4bd8893196a 0x23cc38c87310f46))) (q (q (w 0x33bc0a484e908d6 0x1ec44d1850302f2 0x1e2c563812b031e 0xe5441d86450f72) (w 0x13e427485328887 0x110e22188808f47 0x1a43f1847d0f19 0x168c1e6841100f2)) (q (w 0x279c4ec89a50982 0x25ec29b84691c22 0xf043dc878b0f62 0x3a1401e406995ae) (w 0x32a403440798a5a 0x253a208c6450886 0x221c4f98247057a 0x10444bd89651126)))) (q (q (q (w 0xf432183810d76 0xe543d889a30a5a 0x1ee43c5853708d2 0x2bdc03c88810c8a) (w 0x32a416b84bd00f2 0x12ec072881480f3 0x1e403485030782 0x1fd2034c6450822)) (q (w 0xf4322888d0c2a 0x1e61ca80690a5a 0x4fc26380351819 0xc0c0098e7b1c36) (w 0xa146c48a1918de 0x2f3439881310502 0x1d0432e88890fea 0x1edc3d487bb0de2))) (q (q (w 0x25ec6c181750f46 0x14dc23785330f62 0x32a432287b90f16 0x1e430686bb0ca2) (w 0xe04296803d0c86 0x20ea03cc069072a 0x91e4498131843a 0xf43fa888d0d22)) (q (w 0xb5e03483950a5a 0x25ec1ca84730fe9 0x183403c80690f62 0x19143dc878b05ae) (w 0x6bc41d40699952 0x2a22034c39500d2 0xac416588b516f2 0x29c443b8a0b10f2)))))) (q (q (q (q (q (w 0x155c1e5883b0c7e 0x160c1fd8af30a96 0x1a4444985c900d2 0x1e61ca852d007a) (w 0x22042b1863f1415 0x1ae43a3407980f2 0x1fd203cc06900f2 0x1a4403c8395048e)) (q (w 0x2e4a123c52d007a 0x2712162c63b058a 0x3ccc16284a9094e 0x3e8c1e28a8f07c2) (w 0x1aec44386510a96 0x1e412386b919d6 0xe04296803d0c86 0x640348583072a))) (q (q (w 0x18ac2fa85d0807b 0x1a6355853708d2 0x1e63558cd910c1 0x18fc45442478c7e) (w 0xf45618149058b 0x14cc2748bcc85af 0xdb433d43038a6e 0x20740d1883e86db)) (q (w 0x388c0748762872b 0x22c403e8dbd16a2 0x53440a43e1919e 0x6bc0dd814d908e) (w 0x36241ac8ef48823 0x52a221c731058e 0x20c407281c519ee 0x12ec45a815088e7)))) (q (q (q (w 0x3d7230ace1101ca 0x1d1e3f2882500ee 0x11944de824705ad 0x91e0a4865d10c6) (w 0x20f216bc6ab11d1 0x214c77c87e38c7e 0x1ec401e8149048e 0x2b0c3f142478c8a)) (q (w 0x68c474c03d10c3 0x20f24a7c24711e7 0x18fc4fe88d91ab6 0x19143d8894f19da) (w 0xf4c49e4975807a 0x164c48249bd9a3e 0x1f4c40d882b00ee 0x270474e883c9383))) (q (q (w 0x18fc4fe8d1f07a6 0x91c67689750386 0x19143d8803d129e 0x225441088a2848f) (w 0x25ec25e89650c7e 0x3be41fd86450f62 0x24f2410c247007a 0x524461896510be)) (q (w 0x253e32287b112f6 0x25d601e8ac31079 0xf441088f3129d 0x1dc23948f3848e) (w 0x14dc0a484790fd2 0x230c42f89bc88e7 0x19143d8897b007a 0x20aa3f4c821048e))))) (q (q (q (q (w 0x56c41b8e6b10be 0x22c242fc81d103e 0x3a6c464494f9d2e 0x83405e8128937b) (w 0x164c2bf814b0253 0x27063ee88bd00ee 0xa8c0438ead073d 0x6b44e08c8b0fce)) (q (w 0x322c42647e78336 0x176c3f389c1907e 0x62c0c389bd0cea 0xf4c4a78c910686) (w 0x217c0728d1f079a 0x66c4d184bd0fd2 0x91c479882108e6 0x1ec44bd87b90f16))) (q (q (w 0x270233ac03d0c8a 0x6bc68f83cd07a6 0x23cc41084730cea 0x1ec44bd803d048e) (w 0x91e32287b90f16 0xb5c46783c11a79 0x1062239c5a50b92 0x18fc44e46758b56)) (q (w 0x91c3f4cac30fcf 0x1f433a4821807a 0x11a441086758782 0x19143dc878b0a6e) (w 0x68c4304821807a 0x211a42fc03d1042 0x14dc2348675195a 0x12147514861807a)))) (q (q (q (w 0xf0433a848f0b7a 0x532242c8250fa6 0x217c430819b195a 0x1ee43c587b112f6) (w 0x3ab242fc2470c8a 0x4ac516486183d6 0x66c0d181b907c2 0x1f940428f0c91e7)) (q (w 0x6643a3818b116e 0x6b424280e50686 0x66c1f088f3029a 0x217c410819b0822) (w 0x19143d8897b048e 0x3cfc41e414d807a 0x91e0dd82f9102a 0x225c4bd813505ad))) (q (q (w 0x16942e48ef9195a 0x53417982ef007a 0x338c56188a887c3 0xbbc01e810d07c2) (w 0xbbc4ba43e1829a 0x258a1f0c14d07c2 0xa9416b862508ae 0x17242d284118d56)) (q (w 0xf477c8e490e8f 0x1e0c74889de8fcb 0x11dc31f8537112a 0xfec01e8ac3058a) (w 0x357a3f2c7e507c2 0x3be45ca8e9114e6 0xbe41fd865d0c1a 0x22a450b88e69043)))))))) (q (q (q (q (q (q (q (w 0x3a445ca485f9186 0x263c45e48f385f2 0x2a2c5b38231046a 0x23cc0f780eb1f06) (w 0x259426083cd137a 0x14dc411878312f6 0xbe4410885f08ee 0xfec0a6803d0fca)) (q (w 0x3be441e482187c2 0x81c2be494f85f2 0x2a2c5b388bd0b26 0x23cc0f780eb1f06) (w 0x25ec4b284c1079a 0x217c23b85370f06 0x20843f282f9129e 0xfec0a6803d07c2))) (q (q (w 0x1142158afa87c3 0x2f418787ff02d6 0xa8c355814b073e 0x396c0c38fa100ee) (w 0x356c44b881b0fb6 0x68c0d689fd11b2 0x20f40b5c19b0a5a 0x5aa1cfcac307f6)) (q (w 0xfec01e81af0c7e 0x18fc1cf416b87c2 0x5ac12383e1007a 0x22720b5c14d07c2) (w 0xf3450942479586 0x16ac33a841508d2 0xbbc12383c100fa 0xe7e0b5814d007a)))) (q (q (q (w 0x3dc4f78e111759 0x114c44a8725153a 0x16f420a8905079a 0xf0456b85ab08d2) (w 0xf4123807d0cea 0xe7e31f839f02d6 0x20f21f0c8e7116d 0x36f407589fd0346)) (q (w 0xbbe0cd82ef048e 0x2d4400781a31089 0x388c07480e5072a 0x1fa40cd807d1b7a) (w 0x5340b5839f05de 0x16dc488414d807a 0x3624163416b8b6a 0x100c00b83ba858f))) (q (q (w 0x32ac32240178812 0x53428188e885df 0x20fc5f68840829b 0x5c3a18e08872b) (w 0xeee79f8814873f 0x110a3a1c635151d 0x324440a47e582ea 0x20863f88841036a)) (q (w 0x34a246cc3d31aed 0x32c36648e98212 0xffc26348f381a2 0x28a445243ff8a6e) (w 0x38241ff491191ae 0x13a460643ff958e 0x14cc6f584c70892 0x11d455c44498a6e))))) (q (q (q (q (w 0xffc02f84491c12 0x32436286c30db6 0x2e0c30b405f802a 0x28a4648881a87ff) (w 0x471685031082 0x54019891100be 0x197409d813f018e 0x112608482d300ca)) (q (w 0x3c45ec898d0975 0x11240d4882088eb 0x1cb4378897b0f16 0x19143dd87b10f72) (w 0x197431f8e9f05ea 0x1126338814d007a 0x1fc223ac34908e9 0x3a1c32287b110c6))) (q (q (w 0x1b6e0a682d30892 0x197402f8cd91289 0x1ee43c587b112f6 0x19143dd86f1027e) (w 0x20543488b069043 0x194410883d10a6 0x1ec4396803310c6 0x1eec3788d2b027e)) (q (w 0x18fc36d81090c8a 0x11240a682d31d0e 0x60c23b8bee9043 0x1ec44bd80c900be) (w 0x1edc3d487b90f16 0x11d440a405f802a 0x2084436805f107a 0x424695813f0066)))) (q (q (q (w 0x19401e865d0db6 0x1eec378872d0ca2 0x1edc3d487b110c6 0xb4c2248e870c8a) (w 0x1fba019c63f029a 0x7040dd87f708ea 0xf4224863f0066 0x11943f84033829a)) (q (w 0x53401988130a02 0x112603d8eb680bf 0x130a23ac63f115d 0x19143d8897b1b96) (w 0x12f402f82f50212 0x29943f740338066 0x2e4a02fc7f71e7e 0x294c3fb46db81ea))) (q (q (w 0xcc3fc803d0ff6 0x104a410c63f029a 0x2412436c5ab0782 0x3a3454449118b56) (w 0x3a644a7c2b1068e 0x5343fc803d12eb 0x25f4400498f8066 0x24141dc83c100a6)) (q (w 0x1fdc0f785a51d02 0x534406803d0c7e 0xb8407b8eb292fb 0x25f44038eaf0416) (w 0xcc3fc82b1007a 0x18fc3fb898f1026 0x1ec488497d829a 0x200476687d1137b)))))) (q (q (q (q (q (w 0xaba4e0ce6b0bba 0x270440382af8416 0x263c409897d0c1a 0xf431f87f70562) (w 0x2084019814d0ff2 0x208428187f09043 0x29047ab4821829a 0x40c4208bdb0d2a)) (q (w 0x22724bec67101ee 0x338c59182b90db6 0x25f45208b75094e 0x90c7ab85231152) (w 0x1a5464883751412 0x12f431f8895112e 0x2084019803d0a5a 0xf2121c14d078a))) (q (q (w 0xf3443645238e8e 0x11a43ed807b1cd2 0x39f43c185371552 0x148c4548e5f113a) (w 0x90c31f88af112e 0x18fc451407b807a 0x5341e2807b0487 0x148e00389c480f7)) (q (w 0x1b6e03580750f19 0x20f23a3ce2f10d9 0x1ec44bd84c30206 0x1ec31f82fd0c8a) (w 0x2fe4307407b9042 0x1d043d180a70e62 0x25ec6c189a30f76 0x1ee43c58deb0f62)))) (q (q (q (w 0x29e17e882f0c8a 0x1ee03d85030fc5 0x183e4588b631185 0x3064307894f0cd5) (w 0x25d4458460f8ca2 0x263e4e1807a92fb 0x1ec44bd8ae70985 0x263c4be82fd0c8a)) (q (w 0x208401e807b0066 0x2de47508b8a9383 0x25ec26180f71382 0x25f417e86450f62) (w 0xf4019807b131e 0x16c404b497d9042 0x1b1c13c85cf1c76 0x17446b4866f0ca6))) (q (q (w 0xcfc50f82a51446 0x2b9c0ec8a5b08d2 0xcfc5018b070a4a 0x232445888c31816) (w 0xf429684bd0cba 0x1ec4108033029a 0x306c3558a1e812f 0x40c42045b1867e)) (q (w 0x80c0f78e50931f 0x3a6419b8a891d26 0x236a4e2c03d00f6 0x25c01e89c514a6) (w 0x1f7204bc07b0ac2 0x22dc4588aa90892 0x39f43c144499cbe 0xf44648449138b))))) (q (q (q (q (w 0x25f404b807b0066 0xf4529807a8893 0x233c4de87de93b3 0x14dc23b847d13b2) (w 0x112401e897d012e 0x294c47047df80f6 0x11243ef87831cfa 0x25f403d803d012e)) (q (w 0x3c41a48a48812f 0xe4405388b7103a 0x268c38c80331192 0x25c17e86450f62) (w 0x208401e807b12fa 0x1f7e1a88ebe8893 0x26f617e831918de 0x2c6422449d99d32))) (q (q (w 0x393c07b89d91192 0xbf432287b11346 0xcc01e897d012e 0x372a04bc07b1042) (w 0x20fa1cac4f7072a 0xcc04b84498a06 0x27662d58a6692fb 0x31c0f48aab120d)) (q (w 0xac44a78a2f155e 0x1eec378897d13bf 0x140c1ca82fd0c8a 0xf4019807b012e) (w 0x25c6e58821097a 0x294c4654097897a 0x232e032864505fa 0x22f403d8f1f0079)))) (q (q (q (w 0x29a4bec0970066 0x1bc441787a30142 0x14dc3d8897b0f76 0x19143dc878b1bd6) (w 0x87441f40a185fa 0x2704464897d1162 0xcc22488210066 0x11262d8893c814f)) (q (w 0x16c607b898f1d5e 0x2382224c44911a9 0x82c7a482e11d66 0xcc30785b10892) (w 0xac401e80971042 0x290c170444980f6 0x2abc46a8adf03d2 0x4ce158894f0266))) (q (q (w 0x1ec04b8a5311a9 0x183409982af007a 0xcc0a684bd0892 0x1ec158803d012e) (w 0x3abc07b8e4e8267 0x253c61b414d927a 0x20ac0508942855f 0x1c6472780f71d5e)) (q (w 0x1ec44d1814d055e 0x277a050c2fd0c8a 0xbf432287bb0de2 0x250c4f6866a829b) (w 0x393c07b8eaf137a 0x284306814d0d76 0xbf432287b11346 0x14b432181330702))))))) (q (q (q (q (w 0x29c79f80971042 0x372a050c03d00f6 0x2842818395029a 0xcc01e84bd014e) (w 0x1ec2019c07b1042 0x23bc4658eaf0b2a 0x25c01983af00ca 0xce410803d00f6)) (q (w 0x208401981a90fc5 0xcc0da81a90776 0x336416240339042 0x25e019858500f7) (w 0x297420a82751dd1 0x22dc3a983c100fa 0x1aac2c485610b06 0x3d3452e40a1854a))) (q (q (w 0x211c2e487b500fa 0xf405084651e8a 0x1aac01985890b06 0x20041e08ec2814f) (w 0x161432e86ab014e 0x11d401e80330b12 0x161416240a7812e 0x1d8c2de800a8267)) (q (w 0xf040748483091a 0x233c2b1847315ae 0xf409980a70ff6 0x11d2053c0330b12) (w 0x29e0538501012e 0x1ff46aa89970945 0x74434a86010cea 0xf42968f951c8a)))) (w 0x99ccd90066 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19949194611137382822494212),(2,9372085527155850346583),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,1072074209974613004888471445509),(11,99143871166977702927867974),(12,1376313),(14,7674638256168252850309),(16,9335092931777203462169),(17,77078356066364232488550553),(18,108313439338637),(21,9445872482559699771552),(22,59243416400319521383055493),(25,1139477233158332503),(27,86441664369572614550798343),(30,1139503072822435927),(35,4612122917624860639254),(36,1035941177416278159),(42,84626873552489231146950663),(47,9334737101770197311512),(48,4442283510989952532075843041722500),(50,1491011),(52,58491163860923247436740763845850284064),(60,5132046375158128091452475504517172),(61,1148557005280977008),(65,3468280650071825137689),(71,389300641935207681905832873525591345864708),(72,7748727289405614060789395989651518),(75,77078355863648367213813847),(76,1153060609674059945),(77,4685909879624235917343),(79,14430027926),(80,42041723905312312057792935491753795638),(83,5131900294304298954326962201952280),(96,100067639189659),(97,9798992004),(98,99516138307731),(105,7261894951168312287176658507915296),(109,1540278906014588953),(118,170982581846078),(133,11437373172956122243091),(135,8376949636931620381092710065831991),(136,212945636025492529259076435972),(146,117659959230615),(147,104465887043719),(148,69823362108956434649800855),(150,84627500890423567606530065),(151,76473081297118850762317849),(152,756674562225610777),(153,77078355922212755763634263),(154,1855597951952076832),(155,65803925514002631188525785215066701853),(161,1253509),(162,119860593524870),(164,36574175444404036694376480),(171,19647332235249631732432918),(172,1400689310483095607),(173,1148557006153900192),(174,38387453524891684802379814),(176,1126021967331434643),(179,9445872500153832145056),(180,5192928284428276713674549576540247),(181,1657456611449176144),(183,96717496956336108350971925),(185,628950009975867557095984758808),(186,12987016787980898795549),(188,12986944727638753157151),(189,12618036868861838041110),(190,102265387180181),(192,138003609215111),(193,21763099804354644795244548),(199,548888),(204,1646740),(207,2040039),(227,9445872482559699689625),(237,9445881510650816422063),(239,160532187619332),(240,1153060609002537133),(241,1153045213558087833),(242,218256011206660),(243,122060489285782),(251,9335097460668887269529),(255,1324087980348203014),(256,1324114368627269638),(263,99517077823622),(265,1040455772629491847),(267,9335097444175004999849),(269,1148557009375518889),(270,572004985794191385),(278,8194885799887981708993058002346016),(279,307041168527758110209454997532),(281,105565935550637),(283,12101951378661038481481),(284,12483674284),(285,792374714829082662683344633876),(288,111225344837124888237309997),(289,126455917781094),(290,126034501461787381667758092),(291,900812844474892340),(294,21103948884452861031427615557324840980),(295,138555109081141),(304,86441664311034065799340054),(306,1324114369768120326),(309,945896811412502722554310017087),(317,131957436235919),(331,72845455265533976401526920),(333,102266461036689),(335,106115355779217),(336,9445872508949119860913),(341,16711483464),(353,14905541226988472623148),(354,131953475919984),(355,67132504438017907927222610865932206109),(363,76473450484245892672528553),(366,15237555588271918473241),(367,7416406362082459566212),(375,194071923327032),(381,864790092622274585),(384,11437256077716543168550),(385,8276094662233603991441753449431069),(386,1139543209829392544),(388,14631420108),(393,1761481),(394,12986944728738600050713),(395,127006747730084),(407,12987079838376621506589),(408,106115422920873),(412,139100905914525),(413,1148524020670898357),(414,4685864846376472862751),(418,160950945671164970507236982804),(421,9408979020801432281245),(423,118210789040263),(434,1720444884026351671),(435,1720444882952609823),(438,14093884489946221633567),(440,1153060605781254313),(445,1286291),(446,9445872496305608491160),(449,626473528496942879416446689428),(456,1860043277261791305),(461,1139534413736411296),(463,446468079780826202061856857903898064109634),(466,77380587593311190034677917),(469,139647909871688),(470,9445881507353221144751),(472,108311694327940),(473,109411205955716),(474,116008275722372),(475,124804368744580),(477,139100367863836),(482,1139537711398584407),(490,28412966823206172338888711),(491,262474421489161483201370275844),(493,9445872508947441590336),(494,12027736550504854511622),(496,7379512873935039954998),(503,9445881522747592007873),(505,963883583378350214),(506,1035941177416278150),(507,107761938514052),(508,1035945575865442438),(511,7464558159129905195981896342634576),(514,299615645240548861401681559577),(518,8377209640306520294174322013438007),(520,9335137998565172322473),(523,77380661434357069687218333),(528,15053020595190753755202),(530,112709740839044),(532,113809252466820),(534,120406322233476),(535,1040437629076996246),(540,16980582641),(545,3568273057008844520987282489614879135558271005),(546,1067447680156934276),(547,1139523419156750481),(549,108203546837467972772749385),(550,2251609936497483573855380341899308),(552,693275741660924309344107044884),(554,140752589545632),(562,572008835561480223),(563,1148557006153777273),(570,139650057355385),(575,12618653910391984095319),(578,6235702142573169836048),(599,5192923329041194570882719927476393),(610,136352327270453),(612,232759024105024499357919133716),(613,968389381894627481),(623,96717644530288698296041501),(624,96718751334932021088870425),(645,1720444884026613847),(646,1540281106178498585),(648,105785658223679725256687646),(657,981900731069595794),(658,139653010940118),(660,1482899),(666,968382783818088601),(670,9335178524913900683425),(674,9408924968812025217169),(675,9445746397715132653728),(696,886432171444096440866301599782),(715,139104395993248),(717,1157564203730337856),(726,14905446628856040955950),(729,136904835670123),(732,12618144956902162227225),(733,1286277),(734,1794244),(735,1612345848116011055),(739,33853944816841031409844268),(742,132504305901737),(744,1153060609002578094),(747,1017926228882333860),(748,1135039063399170220),(758,13154623641),(759,311994441502579288907440308268),(768,1080990367828877417),(770,1144046262788341966),(771,1080995317645164718),(772,1144046262788145326),(773,1144045712428351662),(776,140754468503740),(777,633901773195519925787689320616),(778,905324140952756360),(780,111225861386506744799698991),(781,26296534923593984560586777),(783,111225344855152482161532945),(784,7785431306752970793092),(785,5192893616968946864281896246386884),(803,693321379828239482600097554457),(804,756683909819277361),(807,17181909193),(813,1017933926738911415),(818,77380403053828802759696504),(820,12987070831177568067609),(825,911162256478245234053829091376),(826,114362699554969),(830,1116972980930379829),(845,96716463925156082222358557),(851,864760953819553856),(856,31435871731111196889497625),(857,122060489285767),(860,1080956277666685031),(863,1008926177124515936),(864,3210048751589394792470),(865,1769950938648330244),(866,1787965337157812228),(867,1153027620096827559),(868,1751958533056086060),(869,1823994134176776196),(870,1842008532686258180),(871,1126024165750956215),(872,277332120402588641210264829996),(873,15237582615368918556697),(874,3547445),(875,1860017436120891414),(876,76776124611424284800901184),(877,8855342471824217809008),(879,3318031),(880,3350799),(881,100617462030469),(882,4685909895569302077472),(885,3449113),(887,3514649),(888,3547417),(889,3350811),(891,3416349),(893,307041169708493860410606764060),(894,11806208974138932191257),(895,3547423),(896,905316444572688534),(899,3252519),(901,3350823),(902,1769972931565568044),(903,14352044320389790793794),(904,1783483730447679532),(905,14499618272979467206722),(906,1819512527466643500),(907,232759023920557070166098419737),(908,210023767433310),(911,3416373),(912,3449141),(913,1148557009375469775),(914,29319919505397767626555414),(915,4685981958111478079561),(918,3547447),(920,14942340130748496445506),(921,968374537145360519),(922,36573843258877928788131872),(928,3547457),(929,1139538263235207369),(931,103370832327901900572442711),(932,3318087),(933,3318109),(936,3449161),(938,3514697),(940,9335169521011167051896),(941,80273342496875),(942,14610298737421724516418),(943,92368775725188),(944,981897982156275784),(945,864771401797632064),(946,1148557009375576286),(947,227055460081686),(948,12987070831176628568093),(949,3449175),(951,8892235973167320187033),(955,2515281262251981717995589676318748),(956,1134987379439861884),(958,2555846082063747991168796903096350),(960,1143994578694602878),(965,3514721),(966,1080944183911415920),(968,3383655),(969,3449191),(970,3481959),(971,6641530511650326749316),(972,2150098845719631791801134055735300),(973,277331515939624790701357154348),(975,232759023588502154495572287513),(976,981902380337037398),(980,3481969),(981,9445818456958974943392),(983,819735405523927094),(985,3449209),(986,139101174472878),(990,1035908187637710950),(991,684627416702812184),(992,3416445),(993,1008886589873487968),(994,314470926191642825358326612016),(995,116010759012502),(1003,1071984270166646959),(1007,76471531784143406464417855),(1008,99517144965267),(1009,12080586782),(1010,32156604294336873187008631993215293213108999553053),(1011,109963243364424),(1012,900812844475293768),(1017,29319919505384022590332953),(1022,140204712665279),(1023,810728206269186100),(1029,8191322758105713942663),(1035,116011228913830),(1041,572010484359241759),(1052,104466155495590),(1057,9334935305787561263156),(1058,80273342496798),(1064,4828661262196525230219089517556902049286922260),(1069,855786745819873430),(1070,77680605177702377904586888),(1071,8855198347837766549556),(1072,869299743725265061),(1073,15237402453789557317663),(1074,4685909891719199383574),(1075,4685909891719199383577),(1076,2039977),(1077,1148557009375207613),(1078,936859236700594312),(1079,6641399871521232945177),(1080,9150485859658302169097),(1081,96718751334932021088878623),(1082,130857387614409),(1087,1134992872366907445),(1093,77379738772830983683883036),(1101,1117012568181407864),(1107,92365486563357),(1113,8560307171481238175876),(1114,887309742174822532),(1120,13490167961),(1126,9150409303414520447096),(1132,13909308950172276285465),(1138,28412155085388391460806675),(1139,100617462030484),(1140,693272718202672635502240440345),(1142,1724912745901907990),(1144,9445818464106941522125),(1145,15089733919008555704326),(1146,633902377437082317216204292249),(1147,140754603188397),(1148,1148557009173881015),(1149,99516809379987),(1151,1116972980930379896),(1153,2109568691251538389290972765929480),(1154,1139538261221646472),(1155,1148518522240204950),(1158,67128589932964404224782481017440477216),(1160,1139521218791415944),(1168,1148557008301367453),(1175,767556375848779145243385061398),(1181,4686017987458051326008),(1187,111225344864159682288812109),(1189,45943830283361617287807000),(1191,9408978992213727289513),(1193,9335065917328211648665),(1200,96716463916146683877253149),(1201,1153060609002684585),(1202,1540287703718486089),(1203,8855473083358559150134),(1204,139105000063037),(1205,13023653535211940134932),(1206,104465887043734),(1207,1720444882952577055),(1208,232759024105024499357919133704),(1209,29319661174406345270697992),(1210,1148557005482795177),(1211,12618009843414641926169),(1212,1148536116574019785),(1213,3383639),(1215,3383607),(1216,1265545583910117398),(1217,18740416487078581047050260),(1218,1071984270166614182),(1219,110512194134137),(1220,1720444884228038718),(1221,69521425950599287018160262),(1222,950367835888459945),(1224,140754468946161),(1225,140754468872411),(1226,118211594543254),(1228,28412966746631784064270356),(1229,77380661420846272550281435),(1230,1148550411634352305),(1231,1153060609002373246),(1232,140754603188460),(1233,3383679),(1234,8560239617486827618436),(1235,123157382897760),(1236,69824827285535),(1237,1013428127551529110),(1238,115462211281029),(1239,1067452076055724084),(1240,11437274089914821238809),(1241,140204712665276),(1242,14094344345),(1243,1157494381789249600),(1244,9334921799941246754983),(1245,9445881522748665536576),(1247,106115355779241),(1249,140204712665269),(1250,1589840495034294366),(1251,1589827299149684758),(1252,9445881522746383933623),(1253,38387564200849228897583136),(1254,77380661434351573471256757),(1255,26296534905579584574660628),(1256,1855536379099480096),(1257,314473344153958015459305963568),(1258,1445708813008764960),(1259,1761476),(1260,124258304204964),(1261,1139543212446990532),(1262,1062973770363863209),(1264,3579091739247999762464),(1265,1080990367829262441),(1266,240188175866986728559863005216),(1267,1720521),(1268,127008023060630),(1269,8560329705973257527431),(1271,14094541001),(1272,77380661434330680401559725),(1273,1720444882952658999),(1274,11437526296993122934822),(1275,3137857),(1276,140204712927420),(1277,93996380822013768234164253),(1278,84122639171612),(1279,1130507972356915350),(1280,13758963860),(1282,213310356627460),(1283,9335137992515241042073),(1285,92369245610036),(1286,103367843513964111937658905),(1287,16711753897),(1288,140754468872380),(1290,1143998427991883828),(1292,262470492037476332793191841836),(1293,1396151622303997977),(1294,12617949331),(1295,9445818439365111021737),(1296,968384434159108228),(1297,1153060609606557877),(1298,1761428),(1299,855784545856987271),(1301,1153060609606459549),(1303,103366375415956),(1304,105015844151461),(1305,1153060609002676412),(1306,13154623635),(1307,112713432014995),(1308,869295345343234198),(1309,596756922297729810627153830020),(1310,1013398437112299536),(1311,33249297426071185527193622),(1312,855784546259771542),(1313,140200551833772),(1314,38386604798998067085049887),(1315,8560329682331811217544),(1317,6641553030194527731764),(1318,36573843258876829008003104),(1319,1139532766213980314),(1320,1139543209829441713),(1321,1139516820879220905),(1322,1445725306958438462),(1323,194070111248406),(1324,3579091736498750619670),(1325,4685909891720205828118),(1327,1040445326731427912),(1328,8486204919017993150497),(1329,11437553318590484504614),(1331,127558517072036),(1332,1017933926738911410),(1333,6715317457702084681753),(1334,83569393803297),(1335,16711999657),(1336,572004985794387999),(1338,96718751334929821528752159),(1339,96718751479049957943935007),(1340,257520848090832965900827885576),(1341,257520848017045989606123896840),(1342,279805582297411222430007156758),(1343,1153061709319880926),(1344,38387195238940657437827097),(1345,103366375415981),(1346,9298240004618700030148),(1347,76171182140357687318487176),(1348,139100905971886),(1349,100617461989524),(1350,1540300898059345990),(1351,1139538264241840329),(1352,1139538264241840292),(1353,9335137992517186986129),(1354,194072325898302),(1355,3514711),(1356,2810167),(1357,140203907670214),(1358,981897982156111924),(1359,1116962534629826615),(1360,13023694084103609974816),(1361,12987016787981905764384),(1362,9445818464106941382829),(1363,140204578291884),(1365,10330856755609555116052),(1366,92369245610118),(1367,103366375415972),(1368,1040433780048076967),(1369,11437553318590417256473),(1370,12148088980),(1371,257520848017045989605989679112),(1373,99136086640987943144570948),(1374,106115557138606),(1375,103915996954781),(1376,279807698323500492044639010848),(1377,12148088985),(1378,99517749108884),(1379,12986944719391476154397),(1380,139104060399804),(1382,6936696433977102311557),(1383,756683907134595081),(1384,1265564827779727392),(1385,1139538264241578148),(1386,864776896871931929),(1387,13490135187),(1388,26296719373020321737285652),(1389,9445881522748464226476),(1390,137454457340082),(1392,9224227824150620070042),(1393,1035946125218201747),(1395,100061396803607),(1396,84627500849877976820645893),(1397,8194885799887981708993058270806048),(1398,1720341),(1399,14094082181),(1400,127558516768901),(1401,1035937876733272169),(1404,76472897005335547806449816),(1406,279803768798001336046537932822),(1407,4868332964281059952614886513688712),(1408,1035950523265114246),(1409,14899929238),(1410,96718234826099057001496593),(1411,140754468380829),(1413,14430011540),(1414,1720444882482896927),(1415,92369245610109),(1416,9445602264933125587089),(1417,9445881489759759761553),(1418,103369356255073344210673689),(1419,99136086640974748803276808),(1420,1720444884228038750),(1421,3137895),(1423,127558852591782),(1424,14631420101),(1425,117657945956485),(1426,16711950529),(1427,1013428127752904902),(1428,118210789040275),(1429,9150553435095270719608),(1430,869298644079460476),(1432,2040009),(1433,5030607084601024522464945716666390),(1434,896316943107244164),(1435,1144046262788087982),(1436,314470321470415540720478142508),(1437,1139538264241643693),(1439,103366241173637),(1440,87971199090823),(1441,1044962122310688903),(1442,1153045213423935648),(1443,8486470663288422318214),(1445,36573843357961518368350233),(1447,1139548159779283132),(1448,905324141154082951),(1449,1148524020133937318),(1450,9445872508949656772796),(1452,17114800321),(1455,1044959369370869893),(1456,124807187701924),(1458,99136086640974748669124625),(1459,124806717800596),(1460,1212563),(1461,1013430327111630998),(1462,8781695141205171814550),(1463,108202919607636519171989542),(1464,9371810781190369230996),(1465,99517748904069),(1466,131403921899695),(1467,9445881522745175892149),(1468,100617462079638),(1469,314470018906806646048475709472),(1471,8560329696077853819015),(1472,100616455241791),(1474,14130498728526183006240),(1475,96718751334932020552007711),(1476,9445602261084432236694),(1477,1148518522441531542),(1478,1139534413736370321),(1479,1148524020133961878),(1480,108207716049339255087751238),(1481,14094508180),(1482,819754096348635193),(1483,810717758291107892),(1486,130857454854342),(1487,1612350795918467145),(1488,9445881516150320775340),(1490,13909097250749998612500),(1491,8855473082259450224692),(1493,824258248953725061),(1495,1153054010859307215),(1496,109413085077638),(1498,1139543210366369956),(1499,1116998264529788953),(1501,9445872482560169549984),(1502,9150490364358582894712),(1503,115461677079162465094197310),(1504,106389641527147772022104089),(1505,7047444454062500708488),(1506,77380661420845722727334094),(1507,1153061709319626942),(1508,14647012062339038109700),(1509,1720444883154198590),(1510,123314603042287727034376258),(1511,139104060145843),(1513,12986944727639021322271),(1514,1657386792460812336),(1515,11437260579666835742739),(1516,14094344349),(1518,77078171589914098054824056),(1520,14429888669),(1521,14093884489946423025695),(1522,7932991765037983121540),(1523,14942159953224739758086),(1524,14610298723676822274079),(1525,981897982156210240),(1526,1148557008100139191),(1527,1657386792460812368),(1528,14094467093),(1529,11437260579666835791897),(1530,8264708866751091703860),(1531,210015244132399),(1532,1720444882952527919),(1533,35725111997507174187946467730003271688),(1534,9298127387684947132540),(1535,77077581330138582339649705),(1536,3088665),(1537,77380661380308928101482672),(1539,1139516820879220900),(1541,9482446177196128600118),(1542,168797668150216573936684183442075429158916),(1543,139104395993276),(1544,140754468438195),(1550,36573843218329037118275592),(1553,139104999669933),(1554,96718677547955176494858271),(1555,9297974246605583335548),(1557,118210654806173),(1558,8191322758106854899847),(1559,1720444883154100286),(1560,108209708009455643145977862),(1561,9445881522748665594029),(1562,9408979015306290380975),(1563,140204713058492),(1564,8043748802220925706372),(1566,8892375605650314944687),(1567,9445602263833748308143),(1568,9150287690829337731133),(1569,74961592138865116760277112),(1570,1860056472676524094),(1571,968389382095954055),(1572,122060220711062),(1573,869298644213735593),(1574,1589840494832894014),(1575,1139540459775164573),(1576,1860020734723022870),(1577,1148550411030372524),(1578,2109568691251464602314677927723016),(1582,9150670547930928717944),(1583,12618036865012607426579),(1584,5132071145749814730407088525484096),(1585,12101951378659562012680),(1586,17114800369),(1587,1121493075581255844),(1588,122408425186410819356295234),(1589,119688342092277903713206338),(1590,1540300897387798553),(1591,299612925157333125248449970201),(1592,945861151900920934069114224702),(1593,138000857333908),(1594,999917328870326343),(1595,999917328869679127),(1596,240188780329855988082560630792),(1597,869294244891959444),(1598,122060220809351),(1599,109413554888838),(1600,118210990350469),(1601,116011832492164),(1602,1044949476249747589),(1603,115461875736723),(1604,7674750867053080666247),(1605,127006882062505),(1606,4685968444013859799072),(1607,1153061709319905485),(1608,140204712665245),(1609,963817602948472855),(1611,871608923411475773052359835680),(1612,84627500849877976820662279),(1613,13208337187765825708079),(1614,3568500386566891169756032749393540665980428308),(1615,1612345848116158543),(1616,12986944721041146249247),(1617,855784546461147305),(1618,140202431144134),(1619,119859250946199),(1623,12986944728737324933137),(1624,88859811269309688327757847),(1625,100616454529047),(1627,16980582625),(1628,17114800353),(1629,16912810105),(1630,1035950524204638342),(1631,1139543211977195728),(1632,16644374653),(1633,9933234309),(1634,100617462005910),(1635,136902151045244),(1637,33249297426092078395867158),(1638,1139548160853377249),(1639,139103321784440),(1640,17181245560),(1641,13208364209916567281737),(1642,13577600837514064396392),(1643,815239503753060485),(1644,17114833137),(1645,136901345820820),(1646,12080971897),(1648,1153061709118160991),(1650,1720453),(1651,3579091739247999451158),(1652,1085495068713197741),(1653,1080973873006977129),(1655,12986944724889504325663),(1657,132506990731428),(1658,9445881505702342967468),(1660,12986944727638283100185),(1661,12148162693),(1663,12282404997),(1664,1121488674715738223),(1665,815243902604951686),(1666,16712081601),(1668,756691059061342340),(1670,92367500353631),(1671,139649251811423),(1672,227054990180374),(1673,1540287703248609302),(1674,11437553313092724842521),(1675,9187528000683587739782),(1676,127558852354181),(1678,100067638714422),(1680,911191879182468212014042644528),(1681,1035925232349929606),(1682,141302345244840),(1683,197370860912702),(1685,84628386334138555909193748),(1686,84629271876933285769805832),(1687,96716463925153332906426393),(1688,17114833145),(1689,1148524020133838998),(1690,1121523865664946302),(1691,15200626076827186176032),(1692,14899929223),(1693,1013429776953188487),(1695,1080990362527146057),(1696,8191322758109002350724),(1697,13490167941),(1698,140204713017569),(1699,8892375592454497796232),(1700,756690507694350397),(1701,139105000104161),(1702,1139548159779283125),(1703,14430085321),(1706,140754468610253),(1707,1139543212446990500),(1708,118211594215559),(1709,103366241099924),(1710,9445881521099398504670),(1711,810717210481655860),(1712,1040432131183288470),(1714,9445881516150522241214),(1715,17181909161),(1717,1153060608667033757),(1718,905316444102901908),(1719,1153060609606557853),(1721,130306222104724),(1722,14430052500),(1723,1697904892972556313),(1724,1153054010859307209),(1725,1761413),(1726,1157564200911634496),(1727,226507516346424),(1728,1540282755445891091),(1732,14905446628856040898589),(1733,314466089898014497342797111321),(1734,1157565308946088000),(1736,11437373172956055117849),(1737,2695489),(1738,11437553318590484504598),(1739,12987016787982039588881),(1740,8560081976655523029127),(1741,100617462030489),(1742,14899929111),(1744,111225344864159680946511889),(1746,1153060609606541486),(1747,8560113501852780404871),(1748,14429692057),(1749,14429888665),(1750,1135039063399170237),(1751,84626873647068122326442006),(1752,15680241429891399680048),(1753,1720444884026400823),(1754,38387453493361538668937248),(1755,72845344589573134576918664),(1756,16712081577),(1757,115462077063302),(1759,96718234826099057001693229),(1760,12986944728737324982289),(1761,1013416029299212421),(1763,140203907670182),(1764,1540300898059345942),(1765,139652338819167),(1767,1589822351347335190),(1768,1860056470931382303),(1769,1544804497015447583),(1771,138553498476640),(1772,1466516),(1773,85771571437601),(1774,122060220457095),(1775,122060220211335),(1776,1013429776952729733),(1778,1693419987928686648),(1779,15235317908),(1781,1585320401457225760),(1782,8560113505701406507143),(1783,8560113505701406646407),(1784,122060220588179),(1785,1153045213625196697),(1786,30830043577577798159613956),(1787,130857387352233),(1790,71939646596761015184359593),(1791,122060220588185),(1792,29319661111342756347977748),(1794,864795044384989340),(1795,8560329705974398263431),(1796,119687567288493311217205314),(1797,13503521126143398363185),(1798,9408965508355497320620),(1799,19647258430258387018293270),(1800,13490135173),(1801,114362699792517),(1802,13577312605488242360365),(1803,9445881521098123124919),(1804,67705896988974545163960372),(1805,84627205701971148200394772),(1807,1071984270166999175),(1809,87971199082632),(1810,87971198992517),(1811,132506990731460),(1812,1071984270166999111),(1813,98966248038424),(1816,118207768846472),(1818,896324638145159302),(1819,176480139853886),(1820,38386863053418398090657824),(1822,1950092727270432806),(1823,999917327058518166),(1825,15089914069593136472110),(1827,20771337592410081520240230993746149422),(1828,105565196853312),(1829,1540287703248461831),(1830,96717644530288698027540505),(1833,119860593524904),(1834,702645111263600673),(1835,1035941177416278183),(1836,279808000370424893023302664236),(1840,1116962534630088791),(1841,1860043276791914518),(1842,15237506058024617959497),(1843,38387564200849227957657625),(1845,4685981958111276752969),(1846,720660063086321799),(1847,1720444883556900943),(1848,1720444884026400827),(1849,18610672720312785016853349397329739785),(1850,1013431975439237265),(1853,15089828501747556081668),(1854,1860056472676524126),(1855,1697926886091186270),(1856,1139543210030604452),(1859,819738703185846329),(1860,57126209557267165752000544),(1861,127006747828393),(1865,132503634845865),(1866,14631420052),(1868,103366375415977),(1875,5679520384009826525179767880359956),(1876,529891535785952985962639450258),(1878,106115691372716),(1879,1040432131384615062),(1880,72541784865505680842326128),(1882,792726454291169289),(1883,905329640121639048),(1884,1085464278562291848),(1885,136351656099893),(1886,626455393059973521956687487112),(1890,60452526669359389095264328),(1891,99135754550044025355288644),(1892,13208693008427788361832),(1893,76775645027646455489609894),(1895,1927610467087081566),(1898,1139538264241578153),(1899,8892375605650314879142),(1900,9150598490336890331256),(1901,70126220757662196286144644),(1902,9150337241971252297848),(1903,76472860030788104652783748),(1904,140754468323485),(1905,1139521218791415961),(1906,255041944922841821393214185492),(1907,7121298999746992775313),(1909,6641535013599545688116),(1910,846776247426293908),(1911,34155954870289456265691158),(1912,13208377720715449131055),(1915,1265568125979009046),(1916,1139543209023971481),(1917,9408956494009484279928),(1918,1139543212379513001),(1920,77077839584549018143350918),(1921,1396207697464320022),(1922,9372026980361433440425),(1923,1116962534630023223),(1924,1153054010859167904),(1925,84628017399257631876653076),(1928,96718234826097957221539872),(1929,1116958684795379737),(1930,9150661540731674001528),(1933,626472620400485963268558086175),(1934,1116958684795887703),(1935,1139537712271237289),(1936,8560194570494699405457),(1937,99135754568056224639754248),(1941,9445881522749269852353),(1942,824256599484965011),(1943,38386604758451925268242452),(1945,1044959371854258309),(1946,1860038328989442073),(1948,8560158547195238596744),(1951,16980025501),(1952,633901773564580931691752169641),(1953,1080995317645164721),(1954,633901773564580910800694738974),(1955,1044962119425335471),(1957,7379382259649973657732),(1958,9445818463007429484711),(1961,8264843959344669401113),(1963,77380661434356521609183406),(1967,8194885795656482901275589967519776),(1969,1148545463831945391),(1970,8560329705973861367943),(1972,8302016732800721682577),(1973,1153060609002422429),(1974,1724948482781536326),(1975,70125372315538792245166215),(1976,1139543212043968681),(1977,84627500890423567606513681),(1978,1265542285307985942),(1979,1139547607002775604),(1983,6288240249850220504047604797194247),(1984,15089945617330784911409),(1986,1040442028197036164),(1987,864744459064320025),(1991,1080990366486700137),(1992,240186664709671662481907589140),(1994,140204712976577),(1995,15571107973),(1997,9334863215757930315848),(2001,15503794340),(2002,139103389196452),(2003,7748443244663047078020),(2005,1116958684124225559),(2006,105015844151468),(2009,6491000021666319836294433177067545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2540097 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4cc0a6c3c5100d 0x11944a14133814e 0x2842157c8bd109a 0xabc35585831e82) (w 0xf401984bd1b96 0xe560538133058a 0x2b5c1e08f850829 0x1fa41d7cd1900fa)) (q (w 0xcc2c5803d0b06 0x4cc0a68395055e 0x12f40998dcb014e 0x162c1d788ce814f) (w 0x29c72441338b06 0x2d542578962814f 0x160c32e89af113a 0x18fc35585890b0a))) (q (q (w 0xcc7c78033007a 0x90c053812b0042 0x3924053812b0042 0xf410d8242814f) (w 0x230c2c588b6855f 0x10f421d8556872b 0xebc2c5889c8893 0x11ce121863f1152)) (q (w 0xf404b814d055e 0x19d204bc0330b06 0x2274280810f026a 0xf431f8895115e) (w 0x16242c280a7172a 0x43e04b8e2b0066 0x14dc3b583fd1519 0x10344f987830f92)))) (q (q (q (w 0x22bc45185011f36 0x160c306863f112a 0x25c0538b950066 0x43c0a68473021e) (w 0x25e0198583007a 0x22ba03dc60d00f5 0x1ec31f88951502 0x16141628097014e)) (q (w 0x25c09580210486 0x1a444dd407b8066 0x1fec19f8b60812f 0x29e77c81ef1ee2) (w 0x7bc40083c11769 0xcc2c4803d1df2 0x14042328f44821f 0x233c48c833f0d56))) (q (q (w 0xf40f78e810782 0x2d5209ac0330b06 0x22c460588b7067e 0x183432e8097026a) (w 0x24620a6c0330b12 0x7bc74083c11502 0x5340198589007a 0xabe03d8cd9021e)) (q (w 0x22dc0f783c11d01 0xcc01e8589055e 0x29c01e42af80f6 0x119442642c580f6) (w 0x4d21fec9430a02 0x1e0c09f85370802 0xcc28086d30dce 0x238209ac10905ea))))) (q (q (q (q (w 0x1e615e813500f2 0x14045738a5700d1 0x22c446488bd054a 0xf404b82c500f2) (w 0xabc03d80330b06 0x1e677c880680d3 0xabc03d803d1dfa 0x33644328942826b)) (q (w 0xb1601e8efd0212 0x4d41628efd1179 0x1ec01e82af00d2 0xcfc5b089d880d3) (w 0x180446d813583de 0x236a157c5610b0a 0x4d430041338266 0x236a09ac2af11aa))) (q (q (w 0x3c7c46742af9e3e 0x7bc7d182af0b16 0xcc01e82af826a 0x2032162c06900f6) (w 0x131a206c8070b0a 0x11964bd86d70aca 0x11ce3738bf11a55 0x119608482f308ca)) (q (w 0x1614232850310a5 0x3b8c20686350782 0xf430081ef13b2 0x3cd423944658066) (w 0x140c42644738212 0x3b8c206846508e6 0x18041e089d90c6a 0x119601e81ef0066)))) (q (q (q (w 0x20343f08eb11209 0x1f84762890488e7 0x160c239858b1002 0xacc4c6863a8947) (w 0x12be3288bff066e 0x12bc48c456392b2 0x128c43385630b16 0x152c68c8fa31676)) (q (w 0xf40f784651d16 0x22da232c0330b06 0x230c745858b0782 0x1a4162846512ce) (w 0x1a6019803d00f6 0xa94355802b0edd 0xcc2c487e680f7 0x16f42418bea858b))) (q (q (w 0xf0433a807b13de 0x35ac24d8dda80f7 0x1ec3fd86ab05ae 0xb141e085570c6a) (w 0x172401985830486 0x35aa03dc03d0336 0x233c41282c58d56 0x23541628a6088cb)) (q (w 0x35ac24d87d2858b 0x119442086ab05ae 0x6a40df82c50b12 0x172403d812b036a) (w 0x1ee0198583007a 0x1ec04b814d07f9 0x35ac535407b80d2 0x22f405085c90ff2)))))) (q (q (q (q (q (w 0x197403d88b11816 0x18340348033007a 0x1aac7a083a880f7 0x66c2c18e49054a) (w 0xf40198069014e 0x3bf4010409780f6 0xf403d80970256 0x121446087e68043)) (q (w 0x90c2c48e2b007a 0x1a40e081c30376 0x1e203dc0210066 0x70401e807b021e) (w 0x27ca03cc0690042 0x17d46fe83cd1eda 0x206c2808c4f046a 0x152c76a863f115e))) (q (q (w 0x160c01e821b0b92 0x8468e81bb0066 0x1e477e807900d2 0x1d0c4f74021807a) (w 0x105422983f90016 0xf0403e86750b7a 0xf409a8f8e80f3 0x211a03dc0210066)) (q (w 0x25e0d188530b16 0x286412858b1061 0xa8c0a581290451 0x19b42e9808b00ee) (w 0xd0c1c1818b030e 0x4cc04b80a101ca 0x34641e28ed5075e 0x12f403d82af0a96)))) (q (q (q (w 0x66c0198583007a 0x103203dc02100d2 0x22e2c1860100f2 0x34641d784a30fc5) (w 0x70404581af0b06 0xcc010806900f6 0x128a04bc4bd007a 0xf140f78d191f46)) (q (w 0x1ec0e0808b012e 0xf425e80690042 0x1042010c0330b06 0x162446740698b92) (w 0x1ee2c1806911aa 0x3ab417089b916a9 0x155c31b8e490d56 0x1ec1e085cd042e))) (q (q (w 0xcc2c1803d0b92 0x28ec1e2407b8042 0x152c68c8efd0aae 0x12f403d80978b92) (w 0x840198583007a 0x29e00383b480f7 0x43e4a185891231 0x4a645185891139)) (q (w 0x4ce40385891001 0x536019863f0251 0x11d431f886f0fed 0x12f40a6807919b2) (w 0xf403d80330b06 0x3a4c101822280f7 0x7bc74c83371512 0xcc2c1803d00f6))))) (q (q (q (q (w 0xf425e80970042 0x1ee01080330b06 0x25e46d858511a9 0x18041e082171f1d) (w 0x840198583007a 0x290c782414d80f6 0xebc0f783c4842f 0x85c513421b9f46)) (q (w 0xfcc0268eaf078a 0x152c22e8ed50436 0x1ec0a68df71916 0xf401985830042) (w 0x27e44494021897a 0xf601088848067 0xf6a03dc35d0e69 0x20ea0a6c03d0d52))) (q (q (w 0x1ec44d1899f161a 0x64579814d0c8a 0x188a0a6c03d0d52 0x125c2e483c10b46) (w 0x12f401e86a9029a 0x85e2258892829b 0x174c47a802317d5 0xabe6a289f911ee)) (q (w 0x22044498b150fe9 0x19143d8897b1386 0x33746a68631136a 0x534675803d0032) (w 0x394a162c87b110e 0x23dc2e988f50046 0x344216bcd4513f2 0x1ec441d83af8206)))) (q (q (q (w 0x374441d43db87a6 0xe043fa82d71126 0xf6c00c86450f62 0x33ac44080190c8a) (w 0xb16162803d029a 0x1ec43c882171119 0x1a4c00c8ceb0c8a 0xf40a682c51102)) (q (w 0xb164c38217910e 0x119c4498c6d1075 0x19143d8897b10f6 0xb5e35c80190fea) (w 0x31c1edcf0b1075 0x1eec37882d70332 0x6416287f50c8a 0x5360a686b9042e))) (q (q (w 0x85e20c8043081d 0x119c157c2af0ff5 0xb5e50a8812858b 0x328a0a6c14d110d) (w 0xfe631c87b50726 0x42417a8d111afd 0x42417a813a87fb 0x1046191869a881b)) (q (w 0x19da232c0f30f7d 0x4241ae8d77125e 0x268c3dd872d05fa 0x2f9c16344758f62) (w 0x392c242c1b31c36 0x73473a44978212 0x26604c8d4a8937 0xabc0b4c3ef02d1))))))) (q (q (q (q (q (q (w 0xfbe2d58078855f 0x1a4c47a80231d29 0x158e6a285d513f2 0x3a40058b2107ed) (w 0x158c47a802301b2 0x17542e989f90d26 0x1aa404c40239a8a 0x242c03c88048ac7)) (q (w 0x160c04585890ac6 0x201456188a080f3 0x22e010814d0c7e 0x35f415782d702e5) (w 0x236a0b9c5630042 0x334a157c8a912a6 0x254c46745659636 0x1b647354595913a))) (q (q (w 0x5cc33882af0b2a 0xfbc04585630c7e 0x22ba0b9c4bd029a 0x11fa157c2d7156a) (w 0x25ec3c882d30896 0x112e17986450f62 0x348223fc5dd1cc9 0x36843228a3d070a)) (q (w 0x177423f87a70f62 0xe16735850f09ee 0x17741c285651311 0xabc123844b10be) (w 0xfbc0b983810046 0x12f401080790c7e 0x5ce0a6808b0ac6 0x1fc2123c6ad06e1)))) (q (q (q (w 0x37943dd874112c2 0x18d44ec42af901a 0xc64157438593ce 0x1974409894b13f2) (w 0x1ec423f82f30042 0xabe40682f30c8a 0x204c735850f0fe1 0xabc3fc8e99129e)) (q (w 0x91c3fd83851002 0x5cc40687f703de 0x1e431f808b0ac6 0x1e60a68021097a) (w 0x1ac469681f91d69 0x242c3dd83d30de2 0xbd406389d90c8a 0x38644df8d5b16c2))) (q (q (w 0x22840f78331067e 0x8432e88d30c7e 0xf4c17e8b4a8117 0x20a40788de682e7) (w 0xf044ec8ef1090a 0x42472581731216 0x336449889751176 0x1bc43a0892d11d6)) (q (w 0x1ec43c8897b0f76 0x7bc04582fd0c8a 0x5ce010863f1142 0xabe49b821d1095) (w 0x22e010808b02e6 0xf0474081ef134d 0x16142c489311216 0xe12045c0210116))))) (q (q (q (q (w 0xff20b9cedf03e2 0x91c45743ef87a6 0x233a225c56302d2 0x25d41c288b107de) (w 0x112c44b88e103de 0x18fc04580211afa 0x39aa1f7c14d00f2 0x112e12388a9172e)) (q (w 0x112c46d86a71cd5 0x112e31f808b0ac6 0x233c2b2c1ef0709 0x5cc44e4595912e) (w 0xfbc2258595048e 0x1e4045812b0c7e 0x4d40b943ef829a 0x4ac1f780970c02))) (q (q (w 0x53403c808b0ac6 0x105403583b4812f 0x16ac4f385bb06f6 0x4d642388150782) (w 0xe220b9c1031a25 0x2b9c74c83190fbe 0x398c07b83bb0366 0x1eec3a08173107a)) (q (w 0xbf432287b112f6 0x31c4fc83aa82e7 0x1d0437e8f0b0632 0x15946af43ab8de2) (w 0xa1c0c143bb9226 0x33409f8bd50192 0x4240d984971c36 0xfbe16980651c96)))) (q (q (q (w 0x227448c89211049 0x7ec1f781348897 0x1d046888a3f079a 0x1ea43d8897b0de2) (w 0x19742b183bb0f6e 0x1eec0b983ab0212 0x4d604582fd0c8a 0xe1406381ef1d4d)) (q (w 0x178424b844b0332 0xb4c03281350b6e 0x25ec3dd86f10e82 0xeec17e86450f62) (w 0x1974045856302e6 0x6641f0889c826b 0x20f42b288468757 0x4d41d580c71e16))) (q (q (w 0x19143dd86f102e6 0x1264436413585fa 0x20920b9c89d0fb6 0x5cc0f780f1070a) (w 0x4ec1e68053037a 0x31c6888e1b027a 0x15a425f8e7c82e7 0x177423f83ab02e6)) (q (w 0x4d410e847510a6 0x1ec437887910c7e 0x22c2b186450f76 0x1e404b82fd029a) (w 0x4d669d8418812f 0x12a40f886db0f1a 0xf044f383850b7a 0x25c2c185850c02)))))) (q (q (q (q (q (w 0x53403c808b0ac6 0x18fc56188a280f3 0x22e03c814d100e 0x1e449582470485) (w 0x121204bc14d0042 0x96c08481739efe 0x2ddc54481b3117a 0x27e431f88a31116)) (q (w 0x23bc32e89430d26 0x24ac2b1893d1272 0x1cb43a0814d0042 0xbf432287bb0de2) (w 0x22c03c809711aa 0x90c10e884c8487 0x1e4045809711aa 0x1ef403581348117))) (q (q (w 0xe142de84a903e2 0x158c30083c113ce 0x1e4495808b0b06 0x2b8203cc021029a) (w 0xc7439a408b86de 0x32c416c409786ae 0xd7416e413594c6 0x90e37e883a829b)) (q (w 0x1d0412183190065 0xce00c86450f76 0x21e444986931399 0x2f9c57486ca85bb) (w 0xac410a8850870b 0x103407e8879070a 0x206401781b31c36 0x22241078881111a)))) (q (q (q (w 0x1fd407880c70de2 0x4d61ae81348757 0x254441b81b302e5 0x5ce16980650212) (w 0x386c6c480fd0709 0x22fc1c287148777 0xa047578065116e 0x3dc08380fd064e)) (q (w 0x386c04b8735071a 0x1eec37887410366 0x19b204bc2fd0c8a 0xf8631986391ae6) (w 0x19b41f7c555059d 0x234c78f89a6881b 0x269a225c02100f2 0x19c3e144758042))) (q (q (w 0xaba24bc7e1120a 0x3a2c24b8805095e 0x346476a844b08ea 0x152c010803d0b26) (w 0x3634162403d80f2 0x841e280050256 0xf8416542af80f2 0x175430942c585a2)) (q (w 0x1ab419f866f0ba6 0x1e401e82af10f6 0xf140118004855f 0x2a22011c0790042) (w 0x2c8420683b10426 0x18e425484a70796 0x3ac4da84bb0c62 0x1ec01942138a96))))) (q (q (q (q (w 0x3b5a019c01919d6 0x152c2c685c91e9a 0x20640d9803280f7 0x1e41098f3f0fea) (w 0xf415783810046 0xcc354807a8067 0x8c03c83191512 0xce01e82af0702)) (q (w 0xabc1c08023058a 0x4c416e407b807a 0x1e410981318fea 0xabc1c0802300f6) (w 0x4c403c407b807a 0x19141d587ba8263 0x1940198c0f19d6 0x1e4109801905a6))) (q (q (w 0xabc1c0802300f6 0x4c40114033807a 0x8c10980330702 0x1e401e82af0702) (w 0x8c34a81688067 0x158c03c8021000a 0x3d92010c03d0066 0x129c1da8b21041a)) (q (w 0x152c25a84bb0952 0x8e07585931a32 0x2d0c4c282710449 0x1d8c03dcab10472) (w 0xb32098c2b50566 0x12c431d416983de 0x3464630813102d2 0x3e941238e8b1daa)))) (q (q (q (w 0x842c9854b03de 0x4c603c803d0066 0x5a64098a710fe1 0x1d0439686f102e5) (w 0x5ce4ac8de50f76 0xe2432281b30141 0xd740a687370f62 0xd2418c816902e6)) (q (w 0x41c64c40a184b6 0x1bc464e8aeb17ce 0x6cc6f287bb0e82 0x207445f88c31192) (w 0x2a2455880a10ff2 0x3b5418c83370692 0x1940f7854b0b26 0x1ec1d840a19d0e))) (q (q (w 0x103203dc2b50566 0x12f447383830142 0x158c25781310046 0x7bc745807b007a) (w 0x164c68c8ed50042 0x28603c854b0066 0x1ec2ac86630c75 0x164c76a81ef1d16)) (q (w 0x18c112407b8a96 0xe1c0db827f0fa2 0x19143dd87410e6a 0x1c34382813482d3) (w 0x18640b48327063a 0x1eec3db872d0f52 0xb5c3f7864506ba 0xaf440484a308e6)))))))) (q (q (q (q (q (q (q (w 0x300470d413583de 0x5a64ac88371bca 0x9343738e1b1061 0x4240b4835d029a) (w 0x31c2c98561026a 0xeec64e4135841a 0x1eec1b087410de2 0x6cc2c58de5012e)) (q (w 0x207445f88c31192 0x19474381350ff2 0xbc106807b1d32 0x37c07884b10762) (w 0x158c25780a1018e 0x17047458ed51a32 0x164c2a581ef0ab2 0xf401980210046))) (q (q (w 0x211a03dc13100f2 0x16542578919043a 0x91c011807b1002 0x3b5401082bd1d16) (w 0x152c01e80330b26 0x7dc1e2402180f2 0x1e42c8821b0a96 0xfa420740238042)) (q (w 0x16f406f83b51a76 0x7d401e819913ce 0x3e8c1e085910046 0x2372010c0790042) (w 0x1c6a011c6a30d56 0x5aa019c28b0d92 0x229201ec94508ee 0x283c44440798c7e)))) (q (q (q (w 0x25e72b82e680f7 0x1d6c31f8cff1149 0x247c45f811d023e 0x18ec1a38b608143) (w 0x12941588b8b03e6 0x18fc4a688a50ca2 0x2844a881318c7a 0x2532050c91f117e)) (q (w 0x4d64a88d310c82 0x2a8c2778be11059 0x11dc5f787ad0f16 0x1a5c4a2807b121e) (w 0x1934325894d0b06 0x247c42781a91a62 0x32e44968135114a 0x20244a880a11292))) (q (q (w 0x4d625284cc8143 0x2544098c11b0261 0x25446988949117e 0x229433f896c82d3) (w 0x37fc08d86410c96 0x5a44a681311292 0x247c45f89510142 0x4c632088a48143)) (q (w 0x1e20b4c20b1111 0x10520b5c11b12da 0x35b403e8be50052 0x160c2c48889121e) (w 0x16dc2b9856b079a 0xac403c40298236 0xa40fc817385ca 0x5a40b940298236))))) (q (q (q (q (w 0x1f243c980291272 0x16dc0b583510cee 0x243a014c8bf0236 0x5a62c1803d0b66) (w 0x24e44c48ec91701 0x19ea0b5c5830b3a 0xb9c71f835109ee 0x268c0b5888882e7)) (q (w 0x25140b487a70f22 0x32dc21c892d0c9a 0x345c44441698236 0x133c2688d5908b6) (w 0x46c17186390c9a 0x5740cf893882d7 0x7e432685b70b06 0x15b20aec16b06a2))) (q (q (w 0x160c2ba89391a4e 0x13dc26983cd0c9a 0x7e408d85b702ba 0x4c20aec16b06a2) (w 0x25340ae82e50562 0x2522098c11b02d2 0xa645f81310052 0x1d6a098c5f31739)) (q (w 0x34e41588c7f16e6 0x37c432088a5026a 0x64409d415d929a 0x57448f4169831a) (w 0x3af4170415d917e 0x2eac544801f0406 0x1ccc6f8875b167e 0x247c03c88890562)))) (q (q (q (w 0x25220b5c15d117e 0x5760ae816b196e 0x144c0b5cb2113ad 0x247c0ae818d8a2e) (w 0x235c6258e9882bb 0x213a0c8c2fd1112 0x213a0fbc7190a12 0x36e44a284771cce)) (q (w 0x243c4448a6f1272 0x6444a4807b80f6 0x7de33881f68323 0x222449c8efd1289) (w 0x7da109c5890b16 0x84c32287b11346 0x18f44a68313121e 0x64448f807b1292))) (q (q (w 0x57403c8809125a 0x22fc48f80a10052 0x252443488888053 0xe444e840298052) (w 0x1ee0e1853680f3 0x2f4185817f02c9 0x57601088d08143 0x12d4272830b02f9)) (q (w 0x194c3358653094e 0x31dc20441658a86 0x1ee43788755027e 0x18fc44f417d8f76) (w 0xbf417a88b082ff 0x1ed40508a408323 0x592050c66b0726 0x7de35681c38a26)))))) (q (q (q (q (q (w 0x6432986ad0141 0x86e1fc866a8143 0x6410d853d09c9 0x28605086530d5a) (w 0x86e11485510441 0x290459186671e96 0xe4c1cc87b50406 0x7dc35686530142)) (q (w 0x28600c81d503ae 0xae410d806b0245 0x1ed41018a4105c2 0x19ac33383930732) (w 0x1ab432980190142 0x385a050c1d503ee 0x32dc49241238a2a 0x288c44f863f0437))) (q (q (w 0x876356865303ee 0x2152123ccb71065 0x32dc407424d996e 0x1e7c7bb88aa855f) (w 0x91c126850f055e 0x1ab43298a230a5a 0x87405081d50336 0x28465b895c8143)) (q (w 0x194c091821d0042 0x8444140a18d5a 0x1ab45dd88828247 0x223a0fbc0a103ee) (w 0x8763568cb71776 0x35bc0fb80210142 0x872050c6ad0ca6 0x39ac49f41f78042)))) (q (q (q (w 0x2641b88955078a 0x184204cc0210d5a 0x301c19f866f0aaa 0x116c709421d8d5a) (w 0x1ab43328edf0902 0x644b842478846 0x245402e83d30132 0x24fc4e4895d048e)) (q (w 0x1ab410e83c506fa 0x8465b880f0142 0x203c3f581031e36 0x66c0108cb710aa) (w 0xb8204cc1f703ae 0xe8415082ad0d8e 0xcfc35681f31d5a 0x7de5c68c070562))) (q (q (w 0x8762528d7b1f4d 0x35ec621851706f9 0x3502123c925094a 0xdf428b81351be2) (w 0x220c156c4a51af6 0x2640fb86ad0142 0xab4529817e83ef 0x2843568a53048e)) (q (w 0x26665b81f70132 0x151a0bfcacf1101 0x11540a241f78a2e 0x2843568b51168a) (w 0x14aa0a2c09903aa 0x59c3da8b890236 0x150c22a85490942 0x7540ad80a10d5a))))) (q (q (q (q (w 0x2645c68a07028a 0x5161d889d68143 0x124c6f0800b001a 0x165c6aa84a082b7) (w 0x150c22a851302b6 0x59e0ea86ad1be6 0x2d140fb81c30611 0x59e0ea86ad02ce)) (q (w 0x7de28285e30cf5 0x91e2fe83eb0af1 0xab608f811d0761 0xabe09f80150275) (w 0x7f60fe83d90d61 0x772162c35d02ad 0xecc1bf80e10a32 0x35b429a8c471c7e))) (q (q (w 0x9bc15c87c70e02 0xadc4df829b05ce 0x772070c11b05ca 0x38fc1bf851901ca) (w 0xa6c10f815302a2 0xadc173826f137e 0x369c0eec11b05ca 0xb9c17282b71462)) (q (w 0x1c4523421f8236 0x116c1fa83b303ba 0xadc1738a310572 0x87c070811b05ca) (w 0x19b432886ba80e3 0x13c6e340e18cde 0x2c8425941dd9536 0x7d45b38af0843f)))) (q (q (q (w 0xb5e12e89f48537 0xb761d983b50999 0x26a171ce370711 0xf4c57e430b8646) (w 0xe0e72c861686c3 0x2a721d5cabd1dd9 0x227a1ddc51f0a3a 0x168445943d98042)) (q (w 0xfe62e48cf287c3 0x1cd2204c4351d8d 0x6bc0a4440d835e 0x37fc58084d08897) (w 0x100a239c4a50236 0x1da21e8cc9f07a2 0xfd426a447588ee 0x128e22983f4892f))) (q (q (w 0x31ba257c5070a61 0x194434644bf85fa 0xb0a28ac68b0d7a 0xbc456c452b98d2) (w 0x1c3438e82888a63 0x14d65d286448513 0x150a29ec5191605 0x6f41c745478a26)) (q (w 0x18f43bc41bd850e 0x159617e82d88aa3 0x2a122b5ca0f0ec1 0x3f40c1456d8b4e) (w 0x10a4216856a81fb 0x842a84183884a 0x1e840c1855191fe 0x1094214842d028a))))))) (q (q (q (q (q (q (w 0x16a454241838ebe 0x15ce1a88ce08ad7 0xec4212865d0ad5 0x359a2b5c60d076e) (w 0x1afc39387810d1e 0x1e8453787bd196e 0x10b42128429028a 0x1d7c2b587790306)) (q (w 0x10940a287a10aa2 0x31f20c1c42d0852 0x144c63e442d8a2e 0x18ec271800c8aa3) (w 0x882271c54b07d6 0x12c5a9456b8412 0x227a2bac2b1171e 0xbcc45c82f91b36))) (q (q (w 0x165600c82fd1006 0x22cbc0cb0d85 0xb4c032810b1b22 0x34e2df80d28217) (w 0x167623884eb0a71 0x28a098c3eb0261 0x155a2d0c0ab08b2 0x11ac39245b18b96)) (q (w 0xadc11c45b389fe 0x118426645bf9472 0xe409f44cd8af2 0xfac593403980ae) (w 0x17862548c868b9b 0xcb619685c50cc1 0x1c7408380550515 0x97c38a870d0d96)))) (q (q (q (w 0x79a02ac38f0712 0xf2c016460f8a26 0xa5e04a8296805b 0x2242309c33f1b59) (w 0x16a665b864d0b52 0x1a30cc69d1805 0x12d21efcc3907be 0x1ffa311c4ef13fa)) (q (w 0x8e2332c119022a 0x142441e467f84f2 0x11e45688f728d2f 0x1a9e6fa83008d37) (w 0x21da35cc00301e9 0x69462a46bf90d2 0x69c53a41a588f6 0x18ac12a867e8d87))) (q (q (w 0x22aa315c3070c5a 0x3d0c1d0467f8d7e 0x23b433c46878d0e 0xdbe1b7885a8d8f) (w 0xf6436bc63d1159 0xa543da82a08db3 0xa865c28678852b 0x2e426784dd0c75)) (q (w 0x152c25284b5016a 0x2c842e58e268173 0x2e40988a9d0db7 0x22a47038d190ffe) (w 0x4a42c5854b10ee 0x1c061898583113a 0xaea386c8430dad 0xd3c31d8609046a))))) (q (q (q (q (w 0xfc426e83bb0b02 0x109c2528d5918fa 0x9c18b88768577 0xaec3ff83cb096e) (w 0xaee2a584a50172 0x3d41f8866509a1 0x164c43b43178ffe 0x129415d821e896f)) (q (w 0xfac25b84cc8577 0xaee2a584a50576 0x158405c8b210e19 0x34643ff81310c1a) (w 0x152c15d858d1c0e 0xaee5fc8a188173 0x133a05cc0b910ed 0x21cc44b44b78776))) (q (q (w 0x19b44c986ab0632 0x1e2c2998623115a 0x19143dd87b90e82 0x133625a89fd0346) (w 0x188e65286b307e9 0x3a22359c63d135d 0x206c450866d0376 0x1c046d485630ca6)) (q (w 0x37ba386c35d0dae 0x2f942398d5900e2 0x22ba038c4a51bfe 0x12941e384b70e1a) (w 0x199403888951642 0x2e41e583c110ee 0x225c03486d6896f 0x12de43b84b700d3)))) (q (q (q (w 0x1c425b8b9500d1 0x199443b83c10172 0x265430686b30796 0x1a61e584a50cca) (w 0x1c602d80570d89 0x2762177c2ef0a71 0x18d42b644b783e2 0x19ea2b6cb930782)) (q (w 0xa52359c50906c6 0xc4c1ec42958d56 0x2f1a386c6bf1156 0x68c64647198ffa) (w 0x1a54795471d8a12 0x1d4e34a87188e87 0x1d6e28481a90a6d 0x152c2c882750af9))) (q (q (w 0x1816302860907ca 0x1742039c0730c41 0x147c3b246218d56 0x163409845f78bee) (w 0x9ae13586788263 0x10323b0cd611cad 0xd41ee476986b6 0x2323b5c4030816)) (q (w 0x12946ac425384a6 0x19fa3b7c67f0db2 0x36a41ec47818c7a 0x19fc40d8781115a) (w 0x152c2c98e068f3f 0x1e8e36c867e8f43 0x19fc36c811902a5 0x12f436c47bd80ce)))))) (q (q (q (q (q (w 0x147410f47bf8cfe 0x129426784a50a3e 0x1f463d181190f87 0xdbc4e9836b1129) (w 0xdbe33f827f137e 0x36d23efc861144d 0x1f7c44a87e186d6 0x11f42ee836f0442)) (q (w 0x5b425283171146 0x4640a880090006 0x20f428487bf113e 0x7443ed87d1115e) (w 0x1ef40cd83811496 0xc5e033876f0f3e 0xc5c45482a51d71 0x1e8a18bc76f00ce))) (q (q (w 0x2c2a1b7c67f0e02 0x2940e580f5004a 0x17441188095052e 0xc004853708d2) (w 0x21ac61940258d56 0x22ba14bc6ab18a6 0xa5e27b82970d2e 0xa5c2e8c7811159)) (q (w 0x1fdc14b8cae8d2f 0xa5e386889d062e 0x1f6c03186970049 0x22b43d182a5052e) (w 0x762012c3170f02 0x35ac114830500c6 0xbd44d785a5112a 0x943c387b30c8a)))) (q (q (q (w 0xa94306836f0fee 0xc5c3c088ad0d56 0x20f2012c67f0a5a 0x1fdc05c88a31cce) (w 0x227423b867f062e 0x22a433f83d90e1a 0xa5e1f884d083b3 0xfec09487a110ed)) (q (w 0xc5e36281368253 0x268c1b38bcb0575 0x191425f87b1047a 0x6a417e83631c72) (w 0x18f43bb42bb8a12 0x4fc05786cd019a 0x3ae2057c4210282 0x2bc02988770412))) (q (q (w 0x226449d836b112a 0x1bc401788a9114a 0xe92017c6450f76 0x22b41a881cb0d56) (w 0x13a42738bcb1036 0x19143d889a3005e 0x225c15485090352 0x2264452846b0576)) (q (w 0x92017c4771152 0x6417a88950412 0x4a415d8897005e 0x37ac29988a51132) (w 0x14246e087db0352 0x1d6c23b88a908d6 0xae408e82e4804b 0x2be1e08a34805f))))) (q (q (q (q (w 0xf6439986331add 0xb9c1cb863d115a 0x227438685d08253 0xdbe0748cc28577) (w 0x3a41d2c3cb1615 0x17463e183d98cca 0x19e43558363112d 0x1e0c5d389a31322)) (q (w 0x19960d185330e3a 0xd8c1b5872f05fd 0x1d441e886790e62 0x1e0c3c387911346) (w 0x1a42d2801885ff 0xbfc29b84771152 0x228c09588a51132 0x1c3444e84d70772))) (q (q (w 0x20f433284ed0346 0x22bc05c865309ee 0x144c45087010ba2 0x206c25284b31642) (w 0xbfe31e88ad1b52 0x52445489af0999 0x22742598b210ca6 0xbfc31e88ad0e1a)) (q (w 0x144c450883d0346 0x1744457870109ee 0x12cc5908da91036 0x169403442ff894a) (w 0x1c042b48ba710ee 0x1912034c0b91146 0x26443558897172a 0x20f2266c63d115a)))) (q (q (q (w 0x13345d3867706d6 0x1e443ca87b10f96 0x134c44a83cd00d2 0x2c8432982ff1bfe) (w 0x1c041ec84a50966 0x18f445685d1115e 0xf6425289950172 0x3bc77540698cfe)) (q (w 0x2c0c05a83b28173 0xc5217fc1351a72 0xf1c25943158a12 0x1e5a266c4a507b3) (w 0x5b451284a515de 0x1d8417245d180d2 0x134454e8af90c6e 0x22b438685d1132a))) (q (q (w 0x1334252816d0c7a 0x22ac17a88950032 0x174603487f70d7e 0x4a4456830503b1) (w 0x2e408f82090f02 0xbd444a85d11036 0x1fdc512801905f6 0x4a635f88ab00d2)) (q (w 0x2e415d80251079 0x19143dc878b144a 0x1c0403487f70252 0x1ae2012c6bf1156) (w 0x38d427241d98012 0x367429a42bb8966 0x1c043fb881b036a 0x1afc4558129018e))))))))) (q (q (q (q (q (q (q (q (w 0xc160348a25004a 0x1c3444e805b062d 0x18f441e88ad01f2 0x504018830509ee) (w 0x9440d81b50a6a 0x1eec3dc86f10f16 0x229444c81290c8a 0x22ac38080690fee)) (q (w 0x9651280c70d7e 0x4a628985171539 0xbd444a80990dad 0x6746ce853505f6) (w 0x31c45587010fee 0x289435f883d00d2 0x133401288a10252 0x206c63e80b880d3))) (q (q (w 0x94450812900d2 0x962528a25099a 0xe32034c35d18dd 0xd742b24099847a) (w 0x2e632287bb0e5a 0x2f12094cc6b026d 0xf641dd41378cae 0x9601288af094a)) (q (w 0x39341c7835f1c8d 0x323a17dc1c1184a 0x9e453f43058d22 0xc5e32886891b4a) (w 0x129467282ff1449 0x3282012c0250777 0x1a4418b43d988d6 0x139613c8608899b)))) (q (q (q (w 0x27a22e8c35d1a5d 0x165a1e1c3c3055a 0x27dc1c4459781a2 0xc1c1248fac8c13) (w 0x4f60bf813c8493 0x5fe40180cf104d 0x199607c80ff0f31 0x19de07c80ff0d89)) (q (w 0x19e61af83550d91 0x107627a841d09e1 0xba21f4c3e913d5 0x9e610887d704f2) (w 0x25b2183c307145d 0x2ee05d8307017e 0xc4451780b512d9 0x152c05d863b061a))) (q (q (w 0x95455740bb8562 0x84411c81f30ab2 0x3cb205fc0bb0a96 0xb3a108c0bf0562) (w 0x9560f9855904aa 0x84412a8b750471 0x152c05d80bf0af6 0x3b6c3af40bb8562)) (q (w 0x2c842d8800a817f 0xba4188863b094e 0xac42bb83f3009a 0x152c61e8ce90472) (w 0x2bc41d842118be6 0x322c3af43078ab6 0x15f410a830703ea 0x8462a580bb0422))))) (q (q (q (q (w 0x8541d981f5060d 0x2ec2a5857b0af2 0xfce0c1878c8623 0x156a0fac30703ea) (w 0x18ec0f982550962 0xba459b86831486 0x8542be804d04f2 0x2ec158854b03ea)) (q (w 0x3ccc05f42558622 0xc4412a821107d2 0x340a05fc0bb0a96 0x152c05d830703de) (w 0x8461f889ea8177 0x2ee2a580bf0176 0x32ea05fc63d11bd 0x163c44782558042))) (q (q (w 0x164c44180bb0b26 0xf1c25c42798176 0x47406284e3060f 0x129463f83a50766) (w 0x316158827907e2 0x2ca213cc4a5060d 0x1a042724307818a 0x13542c082e908c2)) (q (w 0xe9210ac11f042a 0xc1c0a2431181e6 0x129431d82150622 0x2ec2c682b10a96) (w 0x18f44ab40c5818a 0xc1e12a8882842b 0x223c06280bb0b26 0x2ee05d85930b1e)))) (q (q (q (w 0x2a0a062c1f30bad 0x2dea0f9cead157a 0x69c40a43118a1e 0x2b144838b7087d3) (w 0x2c842ab44618562 0x139615b8a3089c7 0x1482232c0df08c9 0x1512278c423084e)) (q (w 0x99416d44f5839a 0x1a841d6426585b2 0x14861b98a40875b 0x2b32232c0eb08c9) (w 0x3cc14d4545838a 0x154625585508537 0x56a0f9c37303e5 0x3bc016415b8912))) (q (q (w 0x15de124862a805b 0x273a2c0c5b70da1 0x161c23f458f85e2 0x16c617688e888ff) (w 0x3e421e7c3cf0b65 0xbdc38b45b38352 0x18ae21987768baf 0x1a6a16bc36905ad)) (q (w 0x1740d24369837e 0x19fe0dd87e4834b 0x2502242c2f10909 0x22f2340c9170b12) (w 0x2502341c8b70b12 0x204234bc9570b0a 0x195c4cd469b8c7a 0x290c5d046b98d3a)))))) (q (q (q (q (q (w 0x1b5e52188388da3 0x18bc553826d0af5 0x20942c4882a84db 0x245c2c589568e03) (w 0x1c5e00383f28e1b 0xecc1da84cb0f5d 0x1c7628487e08997 0x125e004811d092d)) (q (w 0x36ca397c51918f9 0x18260d9835d0c12 0x3c823b0c3390cd9 0xd8c188476f8546) (w 0x1dde01088908623 0x88a3c0c4a713cd 0x1e360f78331137e 0x1e6631f81ef1159))) (q (q (w 0x22423cfc1f10455 0x2cb455747a19586 0x1ebe28083908f47 0x14843bc803f0ad5) (w 0xa2c0fb867e8ad7 0x2f9c38d8c1d00b2 0xb5c6c486c90d96 0x268c3c585d11796)) (q (w 0x41407d87410e5a 0x1ec43dc831d064e 0x191403480b90f76 0x1661ae82fd0382) (w 0x215a07dc79914cd 0xa2e17e80b90202 0x166169806500b1 0x297c006800b0765)))) (q (q (q (w 0x10243358653177e 0x18345e686bb05de 0x1e9421883dd1c16 0x1c2438587130e92) (w 0x37d410080110e0a 0xc047388c2f03f2 0x190c296828b045e 0x1d5418c86710702)) (q (w 0x2f2c4bd85b90f72 0x18fc11e87b11346 0xb4c03280b9020a 0x2f5c3a085d105ae) (w 0x19143dd835d0e5a 0x1640e082fd00d2 0x2132034c63d0ac2 0x1a417e80b90202))) (q (q (w 0x2e61a089f080d3 0x12ea145c31f02ad 0x11ec481431d8792 0xcac27789e4864f) (w 0x373c0bc43dd8376 0x12742a045b98a06 0x1b262778cf88cff 0x1b3e11c8aa70d9d)) (q (w 0x100a385c46b0a6d 0x9436c471b8a5e 0x64a012c6bf1156 0xf5a058c0930162) (w 0x25dc0818d81055e 0x1e7a1ebc5030352 0x40c263407580ea 0x95e12b8444898f))))) (q (q (q (q (w 0x4da10cc0410431 0x8fc14441378856 0x122144c6170c3a 0x10fc046404988be) (w 0x8c41498bc30152 0x14dc11e844c811b 0x2fe45e583671bd6 0x268c3c588730d66)) (q (w 0x1eec3d887b90e82 0xa4e1b181af1c72 0x921b3cabd0049 0x37c754433f867e) (w 0x239c290828d0406 0xbd446f88c70f46 0x1e84408879905fa 0x37c2b5443f8c7a))) (q (q (w 0x26fc47386e30f46 0x287461343318662 0x1e321d5cabd0756 0x2d2c46344458b56) (w 0x12f43cc843f0662 0xf4c34087a11022 0x844a08445122e 0xcc42c9878c8663)) (q (w 0x83410383aa887f 0x1b041e98941088b 0xbd4084843f03f2 0x113601087a11022) (w 0x10fe0108445087d 0x1d416f80df076d 0x113448b85ab01f6 0xcc4010828d040a)))) (q (q (q (w 0x3adc48b4075887e 0x1d41d58041089a 0x1d621f83310042 0x231c10182090755) (w 0x8421f833100ea 0x3ee06f8c2680eb 0xb7e2a8842d0015 0xcc62a5858d19d1)) (q (w 0x1a1a1d5c6570d11 0x10fe32887190ffa 0x11160d485090291 0x92186c30d0471) (w 0xbf46f2444d8c82 0x21604280a488bf 0xfca2b5c51f17b9 0x3641f94687852e))) (q (q (w 0x1ace25284b51af6 0x335a35fc119052d 0x33943b14147828e 0x147409b45298a52) (w 0x3bc06e83f28d83 0x14740b08a208db3 0x73c2a141618cae 0x79e28e81e68dc7)) (q (w 0x1b1a1f1c3e3081d 0x40417a836b0a12 0x1c6631f80248d8f 0x1d8e08f811d07e5) (w 0x1e36020803f05cd 0x474594860f07bd 0x1e7e31e89168f33 0x16342e482950c59))))))) (q (q (q (q (q (q (w 0x13f421042958d56 0x249c03a88908f47 0x1e963d0881080eb 0xe8450f899d1a45) (w 0x1ece6f586fa8743 0x70a3dec0211239 0xdec0c147bf8d4a 0x1d8c34341839a86)) (q (w 0x14244ea8a768d0f 0x2e61ba80b88f87 0xfae2f983eb0afd 0x17ce15a80df059d) (w 0x31ea3e5c4f90985 0xe3a3e8c02501e2 0x1f0439f8661047e 0x1f5e19486e90dde))) (q (q (w 0x33ba145c3530515 0x55a3edc8630f06 0x1f8608687df86b6 0x14241b581a30dc9) (w 0x2c4c19d8b108dcb 0x1f8e25384b48677 0x923f2cb4316fd 0x39440c42cb8596)) (q (w 0x1f6e23b87da8fcf 0x129c56e82c10cd9 0x6bc3e142c18ca6 0x1fa634783168f87) (w 0x29a3fbc1091925 0x29e24584811a76 0xfba3fecd491121 0x21ea1f7c6390962)))) (q (q (q (w 0x2c38b44b18ffa 0x32642424717801a 0xb4c03287390dd2 0x923fec1b305e2) (w 0x3c401247ff9e7e 0x13e42748ce69037 0x3624082838489f3 0xe166268532820b)) (q (w 0x1d6a410c5eb1b69 0x14241b58825952a 0x20ae17689829053 0x56e0eb815b0a91) (w 0x20b63e7872d1a29 0xb12245c48b0e2d 0x1c3c502482f864a 0x182617886089063))) (q (q (w 0x59241cc287170d 0x37c47d483d8d4a 0xd8c52a84e09087 0x106425480a6909b) (w 0x213e1e0878113ce 0x21ea428cd351109 0x283242dc83b034e 0x22040cf88871ba6)) (q (w 0x194c15d84b490bf 0x1f645678f228577 0x218e28e8e5290c3 0x220219dc33b0049) (w 0x28042b648659cd6 0x289444187271102 0x22340cf88870cba 0x15b4078844c8adb))))) (q (q (q (q (w 0x2c944428b591126 0x229c40c486b9a0a 0x21ae592888510d6 0x20642778d0f1919) (w 0x67c44385dd110a 0x11dc155486f9126 0x3943fa883b1cce 0x224c435886f0ada)) (q (w 0x22140cf888716b2 0x331c682888d164a 0x20b64168be28adb 0x14e238ec5dd0e39) (w 0x119c447453992d6 0x1fd2233ccbb0ada 0x640638a0b08a2 0x21be2b68cc090d7))) (q (q (w 0x92439c307111d 0xf2458548779386 0x2cfc01243c981de 0x15b4233888e9117) (w 0xc4c18344679126 0x225e2b6888f112b 0xe8e1d38a510745 0x20ea1d3cdab0e31)) (q (w 0x225c4408899888a 0x119c00c856d111e 0x227e0988af2913b 0x202450cf3f0e31) (w 0x18a200ec0a9003a 0x19a444886ab0b92 0x1174229883b0a12 0xb9c43c40818552)))) (q (q (q (w 0xfd4026883b0d8e 0x220443080811cae 0x1d541e68819112e 0x6432287b90f16) (w 0xd44686893a8103 0x223c00c84670102 0x128c00e40818ada 0x1d6c41d401d8092)) (q (w 0x10c054846907eb 0xaa404081cb003a 0x225c440804910c2 0x1e2c3aa83cd0256) (w 0x223c23386450f72 0x221c5c880190ada 0x19143d88791079a 0x642b6888f08ce))) (q (q (w 0x1e2c18a883a803b 0x6423386450f72 0xa52040c56d111e 0x223441d875b08d2) (w 0x119c32287b90f16 0x22442b6888f0032 0x7444b88811132 0x15b4447801908ce)) (q (w 0x1c4c3ce826a852b 0x22741fa846b0a5e 0x204204829509ce 0x742b088971102) (w 0x1ee44d187550f16 0x119c44786450f62 0x222400c887d0ada 0x1424149401d879a)))))) (q (q (q (q (q (w 0x4ec13080b08103 0x16c02b80710cee 0x102429780168163 0x19da00bc7b90eaa) (w 0x101c0a0813f0036 0x1b843a280170162 0x1084387875d05f6 0x1bc43a081c10df6)) (q (w 0x1d5420487bb0dfe 0x1c6200bc16d0f72 0x223c25a801b98fe 0x2c625283f1033e) (w 0x12ec1dc871b0981 0x206431f802501e2 0x2c4441877709de 0x1ee43aa87b112f6))) (q (q (w 0x640cf888f0c8a 0x3bc68440b1879a 0x17c43b28cba84c3 0x13dc41d83151126) (w 0x2c42028533111a 0x223c32287b90f16 0x21ec0e08019033e 0x133444640b1803a)) (q (w 0x218404e8017080a 0x1e2c0e083d90eaa 0x222404088930f72 0x21ec32283cd10fa) (w 0x218a00bc019003a 0x9ae2fb84cd060a 0x7040a4888d1976 0x25ec1e689771106)))) (q (q (q (w 0x191404088930f62 0x64444801d10f6 0x2b1c389429390fa 0x5c0ff88190e0a) (w 0x15a4448803904ce 0x13f431e8a1b0ade 0x21f41ec829309ee 0x221c0e083cd1112)) (q (w 0x1eec378872d0162 0x1ee43c587b10f22 0x6400e887b0c8a 0x764508890802f) (w 0x3da200bc0171075 0xf1c2a080b18fc6 0x20643fa85ed01ca 0x6ac0d081a70fb2))) (q (q (w 0x394a0ffc8850336 0x3294252897913de 0x1ec44d18db284cf 0x3c425883448527) (w 0x64080882f004a 0xe041b580c70cba 0xaa658787f4852b 0x1f9c3fa4295852a)) (q (w 0xa5614a81a70342 0x21ea1facbe10049 0x223a14ac29510de 0xa54449863d1972) (w 0x12c4192881a8983 0xd12192c87b0cba 0xd6c06380190202 0x21ec2608885035e))))) (q (q (q (q (w 0xaa414a8467064a 0x79c4ca8e52852b 0x223468086b68553 0x124465f43459126) (w 0x14b429383ba8983 0x109e63284270846 0x22442528b0f0969 0x49c121887889fb)) (q (w 0x21ec00c838906a2 0xf9c13342438ada 0x2c6455188931102 0x1cdc39f89a30f16) (w 0x206427b84ef0486 0x3cc078820f05fe 0x1fd40e08641004a 0x129425a832509fa))) (q (q (w 0x221c4488427111a 0x90e2b6887b033e 0x6439d86eb07b5 0x99e441856d10f6) (w 0x28643c784ff0cd1 0x21ac27c86f10fae 0x49c43c810906a6 0xe241c7835104be)) (q (w 0x206472a84ef04ce 0x282c078820f0fea 0x6443e80c7064a 0x220c2b6887b1112) (w 0x376466d40f1804a 0x90c0788127804a 0x224432088910862 0x38e071802481e3)))) (q (q (q (w 0x38da121cb0f1121 0x20ec27083630a12 0x15b4192887b0032 0x47c107844c84bf) (w 0x224441d829510f2 0x129412f88930552 0x90c3fa80f11122 0x97e4b6802481e3)) (q (w 0x21ec0e080191c01 0x20ec2b680c71106 0x3c612187f501e2 0x90e215851d0c45) (w 0x92133c0f11449 0x19040934295856a 0x1872078c0f11122 0xe32154c5e517ee))) (q (q (w 0x1ea43dd87410ce6 0x844a642b58f6e 0xf4c2c483fc85ff 0x6cc067823a87b7) (w 0x109e2d5888e87fb 0x920f4c1e90049 0xb3401242c98592 0x3ae0758024859b)) (q (w 0x92167c2cf0049 0xaf407a42d185a2 0x35e06b802481eb 0x9206fc0df0049) (w 0x3cc01240e781ce 0x7b60f6802481e7 0xd32158c2b10049 0xacc012434d857a)))))))) (q (q (q (q (q (q (q (w 0xcd619a80248567 0x9219bc3370049 0xd2401241ef83de 0xd1e1a380248693) (w 0x92226caaf0049 0x2a2c01244e1957e 0x30615e80c089fb 0x9227fcac50049)) (q (w 0x2ddc012452f9512 0x17965bc80248adf 0x92311cb610049 0x2f64012466996ce) (w 0x1ade5d580248ce7 0x92370cc070049 0x26b401247059856 0x83e10780248e1f))) (q (q (w 0x92389ca2b0049 0xaf44d247199b56 0x1d1664080248e37 0x923b2c8e70049) (w 0x2b0c01247779b76 0x1f8e58380248f3b 0x38123f3cc7f0049 0x3314012482f857a)) (q (w 0x218e625802490c3 0x92435ceb70049 0x3ccc012486f9d32 0x22867b88024912f) (w 0x4ba1b8c3710049 0xaf4002412f857a 0x228e4888024800b 0x921bec2bd06f9)))) (q (q (q (w 0xaf41f0429b8536 0x84e109802487c3 0x1e5a1e2c2bd0789 0xaf410e4797857a) (w 0x184e3098024843b 0x922f0c5e10049 0x15d401248a5943a 0x7ce0f980248aeb)) (q (w 0x92230c4610049 0x31401241f583ea 0x11962328024818b 0x920ecc2bd03b1) (w 0x2ec01242bd99f6 0x1e863d080248177 0x92453cc730049 0x14a401247a58f4a))) (q (q (w 0x1d603a80248a53 0x922f9c5f30049 0x3ec0124147828e 0xcc6198802481f7) (w 0x92160c2c10049 0x210c01243ef87de 0x203c43487f4804b 0x22a62ed8e0c9087)) (q (w 0x18ee32c82b30c75 0xb3a240c4810915 0xa8219ac2b3066a 0x3c2a150c363050e) (w 0xb72245c8dd176e 0x35ec25a80b518fa 0x196629e8519094a 0xeca455c4a512f1))))) (q (q (q (q (w 0x29c20781d9003e 0xf0442781990952 0x1092053c78113ce 0x1e621d9cd4301ba) (w 0x35ec0a2440f9a9e 0x51620784a5188e 0x1342207cc89013d 0xb7c090860f07be)) (q (w 0x26ac5b5800a8243 0x1294090442587ce 0x32090cd4f028a 0x353c05a89ab0c1e) (w 0x51631e80fa801b 0x1092006c00d0241 0x36425983b10232 0x346a784a51c22))) (q (q (w 0x1a32006c4a5096a 0x1a12090c685072e 0x19121cbc6570a3a 0x183c59044258b12) (w 0x134625289d7132a 0x87a262c19f0989 0x12942e686858a26 0x31f426285288b9b)) (q (w 0x2e2262c4a50b9a 0x168c2ab40b98d2a 0xe8a1dfc3bf0b96 0xc8c0ab43a38d56) (w 0x16ac0f7855e8a53 0x48e091888e8aaf 0xf0420c85a710e5 0x129456b80730cea)))) (q (q (q (w 0x317421e85d88b9b 0x276450789dd03d6 0x173425386350782 0x1e66598888e8ceb) (w 0x114c00346758cea 0x19d631f8674800f 0x105421e84530a45 0x18d41e085ab13ba)) (q (w 0x173456b8073094e 0x1c6c5478006909f 0x48a003c635082a 0x19d400385a7094a) (w 0x129c2e680730782 0x1e82003c84f15ae 0x223c44180210c7a 0x129442780071662))) (q (q (w 0x3e5c07a400793ce 0x12cc25d86350952 0x1ce2d180070782 0xefc0358d470015) (w 0x18d4253871b076a 0xf0425985bb06f6 0xf8a039c0730b46 0xfda091c00b0906)) (q (w 0xed61e080730bc2 0x48e091848d042d 0xefe44b86350e1d 0xefc1e081230769) (w 0x22e2039c5a300e6 0x1ca091cae70fee 0x148a039c3c10b7a 0x3dba1dac4a9094e)))))) (q (q (q (q (q (w 0x37b2035c42900d6 0x3dd21dfc8ff177a 0x85a1f1c13b03f2 0x350c1bd88ff084e) (w 0x24cc3c084810782 0x67442a421780e6 0x1c40782171066 0x676003880f1e26)) (q (w 0x249210bc86d111d 0x7c5de43f78626 0x12ca00fc3c10976 0x7e1e0801f0952) (w 0x105629081eb0b7d 0xfca12fc76304bd 0x1cc6ba874501be 0x7c435888e8853))) (q (q (w 0x1f1c29888c48907 0x13c25d84b3018e 0x23740ce83c1009a 0x203c18989250906) (w 0x12ea241c3cd000e 0x120e1e084830fce 0x155c451843d150d 0x104c44780730782)) (q (w 0x120c00f83c1084e 0x120421384188827 0x1cc1e089330f02 0x14341eb4419803e) (w 0x109e127841287af 0x23143f582a3077d 0x1c945db82ed08fa 0x11f606880110992)))) (q (q (q (w 0xf34436846914b1 0x106400f819d08fa 0x203c209807312aa 0x3eac2d580af000e) (w 0x11f64478007101e 0x1e3c29b84690e8d 0x67437386f112f6 0x223c3238419003e)) (q (w 0x104c407847d1066 0x80c79c4483800e 0x8e2246c3330f6a 0x3ce4115820303d6) (w 0x8245d844bb937e 0xa8c4368229014a 0x365c29b87eb08d2 0x19b44ae8257138a))) (q (q (w 0x195411a80111366 0xbb4462848d0976 0x24fc23e888f0b56 0x25540ce8419025e) (w 0x2edc00f842700e6 0x1c40784130906 0x8d61fb84191e3a 0x1dbc15181f1077d)) (q (w 0x1d9c3c18d970fd6 0x22c4ae80bd0a02 0x123425d8bed0caa 0x6417685ab118a) (w 0x255420c801f176e 0x104c189892500e6 0x3dc003880f084e 0x109c5f681248117))))) (q (q (q (q (w 0x4964ae80070626 0x21542d9862b02f1 0x1bc43c78eef0cba 0x4ec373897b0f96) (w 0x3dc045812511ba 0x2494213812f127e 0x67420984190626 0x23f4003880f1292)) (q (w 0xafa1dfc07312aa 0x5d4191875d03ca 0x49446e823b077e 0x3bbc11a894911fa) (w 0x1c7c49f807312aa 0x1e3c377873f0dd2 0x1b9c4bd87cb0de2 0x10640ce808b0276))) (q (q (w 0x109c209812f01ee 0xc4c4928007101e 0x4ec373897b1b92 0xc4c4928419033a) (w 0x22c07b8007101e 0x1f3428586fa8117 0x339c3c18a971bd6 0x14042ee87670986)) (q (w 0x12dc03541259dde 0x1c5c44783c10b56 0x14dc3f58469088e 0x255420c819d1b2e) (w 0x1c407842700e6 0x379c78e806b8f06 0x2e4c25384a90782 0x10641898925018e)))) (q (q (q (w 0x203c04580cf1066 0x130a045c413000e 0x22c4bd81e59e3a 0x1064189892501ee) (w 0x379c26b806a8117 0x33bc77780c70c56 0x40c281848b02f2 0xf040b680af10aa)) (q (w 0x19740ce894911fa 0x24fc03989550832 0xc4c4928427025e 0x104c46e87830dce) (w 0x3f2035c007101e 0x4ec0a081bd020e 0x1ac41980cf0646 0x23f41fd88dd176e))) (q (q (w 0x203c11a8413033a 0x25541898925000e 0x1ae373873700e6 0x642d584150edd) (w 0x365c73d87eb0276 0x2fb44ae85010606 0x23f406785b1118a 0x109c209819d1292)) (q (w 0x2494003880f046a 0x1cc4aa84190626 0x1ac3c186e70116 0x25747d581248117) (w 0x1ac04588331922 0x19740ce894911fa 0x24fc03989550832 0x203c2138413025e))))))) (q (w 0x1ae1898925000e 0xc4c49281e50831 0x24947d5806b12f6 0x1ae003880f0626) (w 0x24940038fab101d 0x1ac27b84c30626 0x22e4bd8313124a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,19949194611137382822494212),(2,9372085527150213128245),(3,1646745),(5,119860593524871),(6,15101255881),(7,702641815212294172),(9,1072074209974613004888471445509),(11,60150258176829303877607449),(12,1376313),(13,109411407282297),(14,92369513840761),(15,136352931848312),(16,16979533911),(17,1157564208629350464),(18,11007057972),(20,7181353014),(21,9445872482559699771552),(22,738676660283441285),(23,118209782268051),(25,33853833920188962826453008),(27,86441664369572614550798343),(28,84627500849881825581146119),(30,13577884560991651110985),(35,4612122917624860639254),(36,126457260597391),(42,1961803823414759016182111563419314598217376360053566750724),(44,2576165633193640785307732891901977),(47,9334737101770197311512),(48,4442283510989952532075843041722500),(50,1491011),(52,2576165633193640807843323886100505),(53,136354341658744),(56,14647043593583743614985),(57,1974473),(58,9298122889581065871412),(60,31133418946813199999639584),(61,12986944728737795022865),(64,933445176927096120828762718239),(65,3468280650071825137689),(66,62870636581019528467644549),(69,227065795780728),(70,3914977999496187675971710406951044),(71,389300641935207681905832873525591345864708),(72,7748727289405614060789395989651518),(75,69520835587228885514117270),(76,96716463925156631978287136),(77,4685909879624235917343),(79,14430027926),(80,139103321989303),(83,8560302670628779130933),(88,8301976197652880195729),(92,1148557006153900205),(93,15503646772),(95,138551350992960),(96,100067571884085),(97,9798992004),(98,1017926228882333748),(105,886461786031288120992841719840),(107,84122639949876),(109,1540278906014588953),(111,10000425012),(112,76473708756679523212722364),(113,86321931657268),(115,84122639835188),(117,10268876852),(118,170982581846078),(120,138555176583265),(121,10000310324),(122,5756068780064155664437),(125,1134989028707237940),(130,209530557990172604677963060854804173387077892601733138),(133,51509349559822499632479128535584260100),(135,9371981927318366920809),(136,212945636025492529259076435972),(144,9408965508355497402529),(145,117659958190103),(147,16711319604),(148,65803925514002631188444720421774032925),(150,84627500890423567606530065),(151,9335092916379678318617),(152,132506655056079),(153,8486403077402872586264),(154,14899929286),(155,9445881515601102094555),(158,693306874489548243302999048212),(161,1253509),(162,1134989028707213364),(163,689133765310586932),(164,36574175444404036694376480),(166,124826276893188572544688153),(171,19647332235249631732432918),(172,1400689310483095607),(173,9445746395516646203537),(174,1139528366354800704),(176,77077101642721328830324868),(178,1153060607929073883),(179,1139534415212847257),(180,84628312538155611974737940),(181,14631493838),(183,96717496956336108350971925),(185,115460348697398782632910958),(186,12987016787980898795549),(188,12986944727638753157151),(189,12618036868861838041110),(190,513182699754896265354874107342859243036680),(191,7895909108658213396501),(192,138003609215111),(193,110511455780977),(198,15101321431),(199,548888),(200,864791192133902361),(204,1646740),(206,136352931708961),(207,2040039),(210,2292169798806215334382848591446033),(225,1153060607929049303),(227,9445872482559699689625),(236,702645114753835061),(237,9445881510650816422063),(238,140203907670151),(239,160532187619332),(240,1153060609002537133),(241,1153045213558087833),(243,140202431144086),(244,95119098552372),(246,92919806599220),(247,11342749748),(249,106115691372596),(250,8855482114748747661364),(251,14093884491595690663998),(254,3837386685925652897799),(255,8191111026245359640607),(256,1324114368627269638),(263,92368977051700),(264,8560329705974398378119),(265,9334597495682864062516),(266,138554572218480),(267,9150521919796637925496),(268,1035927981531652233),(269,1139534415145140310),(270,968359691993366581),(271,14631452878),(278,8194885799887981708993058002346016),(279,307041168527758110209454997532),(281,105565935550637),(282,136352931708933),(283,12101951378661038481481),(284,12483674284),(285,792374714829082662683344633876),(288,111225344837124888237309997),(289,1148544363515273416),(290,126034501461787381667758092),(291,9408884439714182652111),(292,12819341489),(294,139103321391134),(295,138555109081141),(297,918838238302544004),(298,11275280471),(299,130302598029444),(303,8855405533766356074548),(304,92369514045574),(306,93702598165047054264614918),(307,1135044009724805217),(309,1148557009375387816),(310,77078282337941882249027756),(316,14430085268),(317,131957436235919),(324,61146779990770191806619569453269368848),(325,37781330205429911982964758),(329,1697926885889548343),(330,12013690932),(331,1040449725516660871),(333,15570346036),(335,106115355779217),(336,314470925601171355919234359313),(340,115465993148854618477428783),(341,16711483464),(342,968382234062151812),(343,10330428900450345598981),(344,12282388532),(345,12550823988),(346,62642445447189708727783369215259836448),(349,9335052420824927101062),(350,11946467380),(352,9335115477817383755828),(353,14905541226988472623148),(354,38385793119740826197688342),(355,67132504438017907927222610865932206109),(356,103366039732276),(357,103366039601204),(358,97867541938228),(359,846774597487591476),(360,103365100077108),(363,93696437038099775996960815),(366,999917324575228036),(367,1013428127752880263),(369,38386863053418398359158816),(375,36573843403009610880581664),(381,29231426687488808817556849196952186265974580961305),(383,68177841971287),(384,11437256077716543168550),(385,8276094662233603991441753449431069),(386,140204713058509),(387,14362673273),(388,14631420108),(389,4685909879623765975069),(390,138001394286764),(392,314470018648552225717470101535),(393,1761481),(394,12987079838376688607257),(395,140754603188446),(398,13758529669),(402,864783497432113213),(403,18777454991821120482178606575340625928),(406,14020088508101261893661),(407,12987079838376621506589),(408,132506654711860),(410,842263300809064500),(411,139100906020916),(412,139100905914525),(413,9445881489757880590388),(414,4685864846376472862751),(415,139101174472756),(418,77682855991268429306069103),(419,139100905906228),(420,139100905775156),(421,9408979020801432281245),(422,7084401006900166230069),(423,118210789040263),(432,279805582297442755326731616278),(434,1720444884026351671),(435,106115557081140),(436,240188175608732309326825422865),(438,14093884489946221633567),(439,10268778629),(440,1153060605781155892),(445,1286291),(446,9445872496305608261685),(449,500914421643819640010504582637496452988972),(450,38387453493361539474243616),(456,1860043277261791305),(458,8855337975369738035254),(459,1153061708313092311),(461,1139534413736411296),(463,446468079780826202061856857903898064109634),(464,633902378027315076080547979398),(465,1139543209829449888),(466,14429618309),(467,14429659257),(469,1153061707239350462),(470,1148541613930717359),(471,1860034479557697561),(472,108311694327940),(473,923348435066855558),(474,14161658060),(475,124804368744580),(477,1818839),(481,1040449724913066167),(482,1139537709519003701),(484,118211258589317),(487,3579060206902842753046),(488,108210962388052655999623236),(490,28412966823206172338888711),(491,56830176156968597781772357289642287129),(492,12986944720490987782175),(493,4464575984432985858073),(494,37782510891631169438613533),(495,981902929958609095),(496,75264524619575473329963061),(497,50474719251962596883087380),(500,702597278212522009),(501,8892375605649576943782),(503,1067469123385524276),(505,131951194325124),(506,14429691956),(508,139104396042404),(510,792374714829082662683344609305),(511,7464558159129905195981896342634576),(514,299615645240548861401681559577),(516,12101532537847171063878),(518,299612925157333125248449970207),(519,7933036810931808010375),(520,96716463925153882997776413),(521,136352931708980),(523,77380661434357069687218333),(524,136352931709024),(526,1567320846489067548),(528,15053020595190753755202),(530,1693419987257598008),(531,138555109744760),(532,118210989965364),(534,1013428127752904839),(535,1040437629076996246),(540,16980582641),(543,77380661434356521609207996),(545,3568273057008844520987282489614879135558271005),(546,314473344153930982315058782233),(547,1139523419156750481),(548,127558517137613),(549,299615645240557868600936300575),(550,103366375276596),(552,693275741660924309344107044884),(554,140752589545632),(559,13872496541111801094169),(560,864791743836618804),(562,81922609283096),(563,12953387134),(569,8486470657789723353222),(570,106390084321065883868069917),(575,15237582624166085582921),(576,1080987620258488521),(578,3568500366793346693032449944603238202729480198),(587,569519521387309359252769267859),(589,1013431975439212689),(593,1035942826683719814),(599,12986944727638283509791),(600,1135012670489198653),(605,8560158547196178145416),(607,36573843402994766265679897),(608,1139543211977195725),(610,1040455223410688064),(611,12617996332615759814681),(612,232759024105024499357919133716),(613,7932789082711437377590),(614,140204713058526),(616,15101255830),(623,96717644530288698296041501),(624,103915527053364),(625,1062977070576648398),(626,860288146155643045),(632,1144037465621446861),(634,9408924968812025192593),(636,3579078225696647258134),(638,100616321007668),(639,97868145918004),(648,105785658223679725256687646),(650,631424382291869182459486142654),(658,139653010940118),(660,160950945523586525863275110422),(661,2576128492272046993798201755557932),(663,139100905914420),(666,36573843218329037118291988),(668,240188175866946180767973294100),(670,140202833797270),(674,846763051877277829),(675,1153045214363574432),(680,123709756727431),(689,139104395993257),(690,93696215424967663081955350),(693,9408956492909435781240),(694,16711688360),(695,9445881522745175892020),(696,886432171444096440866301599782),(697,1153061709117382719),(698,1148524020133584948),(699,9445818460806795747517),(704,33854018585804027250196524),(711,3210026233039891406868),(714,963836846482661433),(715,14499438108649850052614),(717,1157564203730337856),(718,12987070831176427577376),(720,7637744768020833730696),(724,16711950460),(726,14905446628856040955950),(728,84628017354219986402648089),(732,29319845718415974894657558),(739,33853944816841031409844268),(744,96718751334929271772938265),(747,28412966787175725985407001),(748,1135039063399170220),(754,100617059221556),(758,13154623641),(759,311994441502579288907440308268),(761,103365100068916),(763,1148557009375387855),(768,1080990367828877417),(770,9372026984761090752713),(771,1080995317645164718),(772,38387453349227657217417241),(773,1144045712428351662),(775,123709756727446),(776,140754468503740),(777,8855504620655411175476),(778,905324140952756360),(780,77077913376038260135559344),(781,26296534923593984560586777),(783,111225344855152482161532945),(784,139104395731118),(785,124807187562548),(797,1148542163887808564),(804,756683909819277361),(807,17181909193),(812,17114603735),(813,1017933926738911415),(818,2150098845719631791801134525636612),(820,124805576818740),(825,14094147636),(827,14647012049144898576388),(828,14352044306644888551455),(830,1116972980930379829),(831,1085491220153893009),(832,9298194951023394496617),(833,8486403093895547002934),(834,1013432526134984910),(835,72544072541029185182908548),(843,9298240003512342618217),(845,138548666638360),(851,421967083977700032731489223504772712153092),(856,31435871731111196889497625),(857,131955824992390),(859,824251650474549300),(860,1148550411634614491),(863,1040449725516685447),(864,9445881515601102069975),(865,96718751334929821528743961),(866,1787965337157812228),(867,4686017983607143129113),(868,12987070831176628543513),(869,1823994134176776196),(870,1842008532686258180),(871,9408857406568660320428),(872,9445881516150320717996),(873,15237582615368918556697),(874,3547445),(875,1148520721599004838),(876,131951932645510),(877,1085494518420717773),(879,3318031),(880,1139516820879081524),(881,1153045214564720797),(882,4685909894467307167773),(885,3449113),(887,3514649),(888,3547417),(889,3350811),(891,3416349),(893,307041169708493860410606764060),(894,11806208974138932191257),(895,3547423),(896,8486403079601895841820),(898,118210654609460),(899,3252519),(901,12986944728737727979552),(902,9298239987019668201577),(904,1783483730447679532),(905,1153060609606262836),(906,1819512527466643500),(907,131956026753228),(908,14429659188),(910,314470925933356875430741934111),(911,3416373),(912,3449141),(913,1148557009375469775),(914,29319919505397767626555414),(915,4685981958111478079561),(918,3547447),(919,1148541614467727495),(920,14942340130748496445506),(921,968374537145360519),(922,36573843258877928788131872),(928,3547457),(929,1148557009979424961),(932,3318087),(933,3318109),(936,3449161),(937,140204712779969),(938,3514697),(940,9335169521011167051896),(941,12987079838375883300889),(942,14610298737421724516418),(943,92368775725188),(944,1139548160517324957),(945,1080982120351064196),(946,100616656551988),(947,227055460081686),(948,299612925157333124148669898783),(949,6653437518339196800118881595760708),(955,115462076678196),(956,1134987379439861884),(958,2555846082063747991168796903096350),(960,1794249),(965,3514721),(966,104465886683271),(968,3383655),(969,3449191),(970,3481959),(971,5756068781163868618805),(972,13490258040),(973,277331515939624790701357154348),(974,11342651444),(975,138551887863880),(976,138548733771828),(977,1010191112170186327141122588703),(978,138546787024920),(980,3481969),(981,9445818456958974943392),(983,15237582618668124790857),(985,479138177808791629520348145693450481958940),(986,139101174472878),(990,1139537163924217958),(991,1139547610023682263),(992,3416445),(993,38386973801438484025966623),(994,314470926191642825358326612016),(997,1540284404982276118),(1000,106113879220276),(1003,84931650928313030515466272),(1005,279803768539683864220835176479),(1007,19647258430258387085418518),(1008,26296534923594534450626591),(1009,140754468184116),(1010,8560329705973928763527),(1011,109411407282228),(1012,140204713124062),(1017,29319919505384022590332953),(1022,69122147955566191652788911287486849046),(1023,16979828788),(1029,8191322758105713942663),(1035,116011228913830),(1037,10537312308),(1040,314466089897960461844319952928),(1041,572010484359241759),(1042,38386973864497125548875801),(1044,4685909887870237401113),(1045,18740379584583234373206036),(1046,38387453493340096380002329),(1047,864795044049289269),(1048,32039854985043497856811012),(1052,792320012706673068033370742801),(1054,1139547610023706843),(1057,10201530392),(1058,80273342496798),(1062,314470925933212749247616901145),(1064,1121523861839396960),(1069,105564390826009),(1070,77680605177702377904586888),(1071,616554592053778122110702706713),(1072,100616455241780),(1073,869298644213637172),(1074,60452489658759507140657239),(1075,4685909891719199383577),(1076,2039977),(1078,936859236700594312),(1079,103366375317556),(1080,9150485859658302169097),(1082,130857387614409),(1083,140204712665140),(1087,1134992872366907445),(1093,103366039478324),(1098,13490258041),(1100,415986241059281562769220370457),(1101,1117012568181407864),(1102,869287094643335193),(1103,72845713664088188186992745),(1104,1139543212043870260),(1106,12617670708),(1107,137999716352052),(1108,9408965499556786962543),(1109,140202162643145),(1114,887309742174822532),(1126,9150409303414520447096),(1132,13909308950172276285465),(1138,28412155085388391460806675),(1144,9445818464106941522125),(1145,15089733919008555704326),(1147,140754603188397),(1148,1148557009173881015),(1151,1116972980930379896),(1153,2109568691251538389290972765929480),(1155,1148518522240204950),(1158,67128589932964404224782481017440477216),(1187,111225344864159682288812109),(1201,1153060609002684585),(1202,1540287703718486089),(1204,139105000063037),(1207,1720444882952577055),(1208,232759024105024499357919133704),(1209,29319661174406345270697992),(1211,12618009843414641926169),(1213,3383639),(1215,3383607),(1216,1265545583910117398),(1218,1071984270166614182),(1220,1720444884228038718),(1221,69521425950599287018160262),(1224,140754468946161),(1225,140754468872411),(1226,118211594543254),(1228,28412966746631784064270356),(1232,140754603188460),(1233,3383679),(1236,69824827285535),(1240,11437274089914821238809),(1241,140204712665276),(1243,1157494381789249600),(1251,1589827299149684758),(1253,38387564200849228897583136),(1259,1761476),(1261,1139543212446990532),(1264,3579091739247999762464),(1265,1080990367829262441),(1268,127008023060630),(1271,14094541001),(1273,1720444882952658999),(1274,11437526296993122934822),(1276,140204712927420),(1277,93996380822013768234164253),(1279,1130507972356915350),(1280,13758963860),(1288,140754468872380),(1292,262470492037476332793191841836),(1293,1396151622303997977),(1296,968384434159108228),(1298,1761428),(1305,1153060609002676412),(1307,112713432014995),(1313,140200551833772),(1314,38386604798998067085049887),(1318,36573843258876829008003104),(1319,1139532766213980314),(1325,4685909891720205828118),(1331,127558517072036),(1332,1017933926738911410),(1334,83569393803297),(1340,257520848090832965900827885576),(1341,257520848017045989606123896840),(1342,279805582297411222430007156758),(1344,38387195238940657437827097),(1352,1139538264241840292),(1353,9335137992517186986129),(1355,3514711),(1356,2810167),(1357,140203907670214),(1359,1116962534629826615),(1360,13023694084103609974816),(1361,12987016787981905764384),(1362,9445818464106941382829),(1365,10330856755609555116052),(1366,92369245610118),(1369,11437553318590417256473),(1371,257520848017045989605989679112),(1373,99136086640987943144570948),(1376,279807698323500492044639010848),(1379,12986944719391476154397),(1380,139104060399804),(1383,756683907134595081),(1385,1139538264241578148),(1386,864776896871931929),(1389,9445881522748464226476),(1390,137454457340082),(1393,1035946125218201747),(1397,8194885799887981708993058270806048),(1398,1720341),(1401,1035937876733272169),(1407,4868332964281059952614886513688712),(1409,14899929238),(1410,96718234826099057001496593),(1413,14430011540),(1414,1720444882482896927),(1419,99136086640974748803276808),(1420,1720444884228038750),(1423,127558852591782),(1424,14631420101),(1428,118210789040275),(1429,9150553435095270719608),(1433,5030607084601024522464945716666390),(1434,896316943107244164),(1436,314470321470415540720478142508),(1440,87971199090823),(1441,1044962122310688903),(1443,8486470663288422318214),(1447,1139548159779283132),(1449,1148524020133937318),(1455,1044959369370869893),(1458,99136086640974748669124625),(1460,1212563),(1462,8781695141205171814550),(1463,108202919607636519171989542),(1469,314470018906806646048475709472),(1481,14094508180),(1487,1612350795918467145),(1495,1153054010859307215),(1499,1116998264529788953),(1504,106389641527147772022104089),(1507,1153061709319626942),(1508,14647012062339038109700),(1509,1720444883154198590),(1511,139104060145843),(1513,12986944727639021322271),(1515,11437260579666835742739),(1523,14942159953224739758086),(1524,14610298723676822274079),(1526,1148557008100139191),(1529,11437260579666835791897),(1530,8264708866751091703860),(1531,210015244132399),(1533,35725111997507174187946467730003271688),(1534,9298127387684947132540),(1542,168797668150216573936684183442075429158916),(1543,139104395993276),(1544,140754468438195),(1553,139104999669933),(1554,96718677547955176494858271),(1558,8191322758106854899847),(1560,108209708009455643145977862),(1562,9408979015306290380975),(1563,140204713058492),(1567,9445602263833748308143),(1568,9150287690829337731133),(1570,1860056472676524094),(1571,968389382095954055),(1572,122060220711062),(1575,1139540459775164573),(1576,1860020734723022870),(1577,1148550411030372524),(1578,2109568691251464602314677927723016),(1583,12618036865012607426579),(1585,12101951378659562012680),(1587,1121493075581255844),(1588,122408425186410819356295234),(1592,945861151900920934069114224702),(1594,999917328870326343),(1596,240188780329855988082560630792),(1598,122060220809351),(1601,116011832492164),(1602,1044949476249747589),(1607,1153061709319905485),(1608,140204712665245),(1611,871608923411475773052359835680),(1613,13208337187765825708079),(1616,12986944721041146249247),(1618,140202431144134),(1619,119859250946199),(1623,12986944728737324933137),(1625,100616454529047),(1627,16980582625),(1628,17114800353),(1630,1035950524204638342),(1637,33249297426092078395867158),(1638,1139548160853377249),(1639,139103321784440),(1640,17181245560),(1642,13577600837514064396392),(1644,17114833137),(1650,1720453),(1653,1080973873006977129),(1655,12986944724889504325663),(1658,9445881505702342967468),(1672,227054990180374),(1674,11437553313092724842521),(1682,141302345244840),(1685,84628386334138555909193748),(1688,17114833145),(1689,1148524020133838998),(1691,15200626076827186176032),(1695,1080990362527146057),(1697,13490167941),(1698,140204713017569),(1703,14430085321),(1706,140754468610253),(1707,1139543212446990500),(1708,118211594215559),(1710,9445881521099398504670),(1714,9445881516150522241214),(1719,1153060609606557853),(1722,14430052500),(1723,1697904892972556313),(1724,1153054010859307209),(1725,1761413),(1732,14905446628856040898589),(1733,314466089898014497342797111321),(1737,2695489),(1738,11437553318590484504598),(1739,12987016787982039588881),(1740,8560081976655523029127),(1742,14899929111),(1744,111225344864159680946511889),(1746,1153060609606541486),(1748,14429692057),(1750,1135039063399170237),(1751,84626873647068122326442006),(1752,15680241429891399680048),(1753,1720444884026400823),(1754,38387453493361538668937248),(1755,72845344589573134576918664),(1759,96718234826099057001693229),(1760,12986944728737324982289),(1761,1013416029299212421),(1763,140203907670182),(1768,1860056470931382303),(1771,138553498476640),(1774,122060220457095),(1775,122060220211335),(1778,1693419987928686648),(1781,1585320401457225760),(1784,122060220588179),(1791,122060220588185),(1795,8560329705974398263431),(1796,119687567288493311217205314),(1799,19647258430258387018293270),(1802,13577312605488242360365),(1805,84627205701971148200394772),(1807,1071984270166999175),(1809,87971199082632),(1810,87971198992517),(1812,1071984270166999111),(1816,118207768846472),(1822,1950092727270432806),(1825,15089914069593136472110),(1827,20771337592410081520240230993746149422),(1829,1540287703248461831),(1830,96717644530288698027540505),(1833,119860593524904),(1834,702645111263600673),(1835,1035941177416278183),(1840,1116962534630088791),(1843,38387564200849227957657625),(1845,4685981958111276752969),(1846,720660063086321799),(1847,1720444883556900943),(1849,18610672720312785016853349397329739785),(1853,15089828501747556081668),(1855,1697926886091186270),(1859,819738703185846329),(1878,106115691372716),(1885,136351656099893),(1893,76775645027646455489609894),(1895,1927610467087081566),(1899,8892375605650314879142),(1900,9150598490336890331256),(1902,9150337241971252297848),(1904,140754468323485),(1906,255041944922841821393214185492),(1907,7121298999746992775313),(1911,34155954870289456265691158),(1915,1265568125979009046),(1917,9408956494009484279928),(1920,77077839584549018143350918),(1921,1396207697464320022),(1923,1116962534630023223),(1924,1153054010859167904),(1928,96718234826097957221539872),(1929,1116958684795379737),(1930,9150661540731674001528),(1934,1116958684795887703),(1943,38386604758451925268242452),(1955,1044962119425335471),(1961,8264843959344669401113),(1963,77380661434356521609183406),(1967,8194885795656482901275589967519776),(1969,1148545463831945391),(1973,1153060609002422429),(1984,15089945617330784911409),(1987,864744459064320025),(1994,140204712976577),(1995,15571107973),(2001,15503794340),(2002,139103389196452),(2005,1116958684124225559),(2009,6491000021666319836294433177067545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2540097 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ec00c85ab0975 0xc0c2d88e7b118a 0x26cc4198333019e 0x7c4a488fd1922) (w 0x1b9c11a84270826 0x1cc4aa808b0f06 0x1c4078313124a 0x67420c806b09ee)) (q (w 0x1bec26b8716815f 0x1974039816d088e 0x386c73d830281fb 0x116c07e8833019e) (w 0x23745db888f10da 0x7c4a488fd015e 0x1b9c2138413046a 0x365c3f58deb0a66))) (q (q (w 0x1e0c29b846f08d2 0x2494003880f0116 0x1ac27b819d0626 0x2be20c807312aa) (w 0x3f41da80f51725 0x32f422d80090006 0x2bc2788217000e 0x14dc3f5846908de)) (q (w 0x1e0c2998deb1b2e 0x4bc03584f70116 0x14b42138313124a 0x67400f84130832) (w 0x255447e880f1292 0x394a00fc073000e 0x1ae579889f0db6 0x339425a80b505b9)))) (q (q (q (w 0x1ac30785510a26 0x22e252800d19d6 0x4ec09e819b0cfd 0x3ca05acaed015f) (w 0x4743af831d0c7e 0x394c4b78879023e 0x146428b88931076 0x19143d889a309ee)) (q (w 0x2ba07ac0190116 0x3dc576800d0032 0x22c32287bb0de2 0x12941d387f50032) (w 0x144c05a40af81ea 0x1bc425280f7015e 0x6404586450f76 0x2c0c00683a70fea))) (q (q (w 0x2d628b8684815f 0x2062057c4a5015e 0x1d7c07b80ef1b5e 0xd3c594809f041e) (w 0xfc400d40f58032 0x21e407a8b19110e 0x268c3dd86f112de 0x6404586450f62)) (q (w 0x2bc44683a70fea 0x216c69285428037 0x13dc6ce813b0336 0x19143dd86f10036) (w 0xe9c3fa80190116 0x216c555401b818e 0x6c44984670a7a 0x1eec37880c71076))))) (q (q (q (q (w 0x1fd400c808b0c8a 0x6e25284b5074e 0xc1a045c69d1ac9 0xd4366401b8036) (w 0x1ee23c807a806b 0x954441806b19d5 0x7631e801c80d7 0xe04446859b1421)) (q (w 0x2be31e8891067e 0x3d600d889d1109 0x2be07a863f015d 0x31c60682370971) (w 0x3dc02d80571c36 0x1bc43aa8c4902fa 0x1ee427684e909ee 0x10140a480170f76))) (q (q (w 0x2234675847708be 0x21f400c888904d6 0x224412a8883094a 0x20640da88810c7a) (w 0x21ec00d8885003a 0x6444c4017815e 0x172416083f8803b 0x18f44488af300d6)) (q (w 0x224c00e888d0c7e 0x6c4428881002e 0x1914040883a803b 0x21ec00b8893003a) (w 0x21f400c8889015e 0x1fd200bc01b110a 0x95444180170e32 0x206200bc8950c7e)))) (q (q (q (w 0x21ec130820f0616 0x6e00b888f0ada 0x2ab43af879715c5 0x12d46bd8261041e) (w 0x5c44784a5033e 0x223c347864e803b 0x6c5c9406b802e 0x34442806b1126)) (q (w 0x6e41d84a5003a 0x6bc00ec4771b69 0x177418983631102 0x13dc0cf8887111a) (w 0x21ec252801b18fa 0x20ec00b888f0ada 0x1efc216821e80d7 0x223c252806b110a))) (q (q (w 0x223c21c801b002e 0x147c0b5406b802e 0xc4c03588930486 0x12940cf801b18fa) (w 0x224a00dc017111e 0x2d41dd406b9972 0x6c1338885094a 0x49a00dc017111e)) (q (w 0x2b3c48140af81d6 0x22044f1848907a6 0x11a46aa84811ca6 0x64352883d0a7e) (w 0x5c447819f110e 0x20ec00d88830206 0x1f645678326816b 0x213403540f58032)))))) (q (q (q (q (q (w 0xf4c07a81cd0962 0x221c00c888113c6 0x223c2b6887b033e 0x220c081819b002e) (w 0x224a035c88d0036 0x12c429f884d0d32 0x221c00c849b0932 0x3d62b6887b033e)) (q (w 0x1a6409b84810a7d 0x3d43248a451126 0x6444680b500d6 0x220c2b6887b033e) (w 0x20ec00b888f0036 0x160c428406b8336 0xf4c567885f1206 0x14fc4408469093a))) (q (q (w 0x40c03586af1af2 0x21ec0cf88870032 0x14b400d88830ada 0x66c41d8017111e) (w 0xd6c086852880d7 0x223428782a0816b 0x192c34c86af1126 0x7243ec88190646)) (q (w 0x1ac3fa81d3015e 0x220c2b6887b0336 0x20ec00b888f0036 0xc9424980b080d7) (w 0x6418883890c92 0x2c343e7874106c6 0x21ec448801b1106 0x7fc00b888f0ada)))) (q (q (q (w 0x1abc1a28893111a 0x15042a186a50d32 0x14b42b6887b00d6 0x1ae41d8017111e) (w 0xaaa057c01719a1 0x2bc351888d0e4e 0x221407887e91126 0x223c0cf888700d6)) (q (w 0x1ae00d8883002e 0x333a058c0170f31 0x19c429240f5802e 0x3d607a806b0036) (w 0x223c07a8d311125 0x2c443240f5802e 0x1a643578893111a 0x3d40788885015e))) (q (q (w 0x6c441806b09ee 0x5c447819f110e 0x6e0e0801c802f 0x762558163149d) (w 0xaa2035c46d0c2d 0x1edc3d487b11346 0x26604c8734815f 0x2c6256811d09a9)) (q (w 0x15b2078c35d09bd 0x200c010880f10d2 0x184207ac00d000e 0x3f6356833f0782) (w 0x11540e785ab014d 0x3f407a812b0d5a 0x29c3c0837c814f 0x3f407a812b0d5a))))) (q (q (q (q (w 0x266449240a7802e 0x66c1768cb70c7e 0x5a07ac2d30246 0x7e413e80fd851a) (w 0x1b9c1a8897f05b6 0x41e11c813b1056 0x115427b851701e9 0x195408340f58d5a)) (q (w 0x1ab4337866b0baa 0xf8c13e410785da 0x41c1c983990f6a 0x66c17682d30246) (w 0x4763cb84d2820f 0x115c22981071af6 0x78c07a853f08b2 0x31c3568455039e))) (q (q (w 0x20cc797885481eb 0xbb431f895d124a 0x5fc0108832820f 0x2f1c65b8107019e) (w 0x18c4252866b0726 0x11540e780f5096a 0x249207ac6ad03c6 0x472083c91502f6)) (q (w 0x1b8c29f84b508a6 0x200c28b8d7b094a 0x3d465b880f0042 0x258a07ac6ad03c6) (w 0x47607a80170d5a 0x932091c5131135 0x3512092c63f1352 0x4944ae81278ba6)))) (q (q (q (w 0x49631f821b196e 0x42442a8ef71b5d 0x203c419893f05da 0x86c1e280a7122a) (w 0x1c5c3298d6f0c7e 0x47435680f5024a 0x70c1be4125996e 0x49607a86ad024a)) (q (w 0x4be09281d50735 0xa7c25a80d900c1 0x12841298717076a 0x1ed42a481431aaa) (w 0x75409783330686 0x1ab407a811d024a 0x5c3568371014e 0x29e2e9871680c3))) (q (q (w 0x2b2207ac47f127d 0x124c76c825304ae 0x2d2051c0a90146 0x19aa054c2eb0342) (w 0x2d63288f57105e 0x20aa08ece07002d 0x4960d4810106d6 0x5c037806311fd)) (q (w 0x4de3848c30825f 0x200c09ec0210d35 0x3a1c17c876482c7 0x58a0b5c0190ff6) (w 0xac40b584650e66 0x1fec743801905f2 0x58e0f580168033 0x5a0b5c63d101d))))))) (q (q (q (q (q (q (w 0x21bc00b417b8b4a 0x676105801682ff 0x102c20180150069 0x15ec780857c802b) (w 0x1de03b8016806b 0x4a201dc03b0221 0x4ec563805b1792 0x4a6377878b0282)) (q (w 0x6f603080a11171 0x319a0e7c5c11581 0x3b416c41e383de 0x187a0f2c5dd01db) (w 0x158c00b41eb88f6 0x82e2cc801683ff 0x27a107c79d002d 0x7b400b42178086))) (q (q (w 0x86e115801683db 0x5a0f4c1e9002d 0x83400b406780ce 0x7be0f78016841b) (w 0x23fa10fc2950599 0x5a08ac1150232 0x81c00b422b8442 0x8d60e88e6c840f)) (q (w 0x23a11bc6330595 0x21a400b408f8dfe 0x20cc27786e48487 0x242a126c8c510aa) (w 0x218c00b425380e6 0x95e320820e84ab 0x83c6ac8d331d75 0x98626581190486)))) (q (q (q (w 0x256a133c63f041d 0xb9c32083731b4a 0x137413388c510ba 0x31f46ac89950a4e) (w 0x7541308243041e 0x38c4265811902a6 0x9ae011899284c3 0x9fc11085531b31)) (q (w 0x17742c380170f8a 0x25741b5826b12aa 0x11e442a83810a3a 0x54c0ea8933122a) (w 0x46411a82430fd6 0x11044d0422189ee 0x884293800b0d2a 0x13c12b895b0966))) (q (q (w 0x54c0ea826108b6 0x90c35f893f0232 0x199c1ce866c8017 0x464005809e8443) (w 0x89e11380168017 0x12cc110854f0aaa 0x6046ee864112b6 0x54c121820f0016)) (q (w 0x27a005c2670232 0x2c08c8e311442 0x353c15d83de8017 0x24fa0c0c3e7094a) (w 0x1382110c5870b16 0x8d615882e10406 0x35e08980d708c1 0x45c00788b50bd9))))) (q (q (q (q (w 0x1fc20a3c1470226 0x1fba12bc1b30342 0x201212bc25707d2 0x986536884b034e) (w 0x99e72a8f531009 0x21140db806d0fa9 0x1b43e941b7902a 0x6dc0d081ab001e)) (q (w 0x53c5a081550226 0x53a007c0eb0336 0x51c0cd800f01c6 0x38c0aa800f02da) (w 0x5a007c19b001e 0xfd4401406d8e66 0x38e0d3800f027a 0x1b209ec7ff10ad))) (q (q (w 0x18f409e406d8562 0x8d400b40e381c6 0x21540d3880e827b 0xac440d82ca828f) (w 0x9bc0f1801682ab 0x554270813d04e6 0x38e00780e3028e 0x5a09ec6b7002d)) (q (w 0x6cc40741558412 0x38c12b41a79066 0x7a4226400f801e 0x31f46bd82dc81c7) (w 0x1aa451941b7894a 0x82601088b883c7 0x8d628e851f0e2d 0x276a12bce870809)))) (q (q (q (w 0x89400b426b8b4a 0x9be2d78016844b 0xfcc13583e10cf9 0x5a135c3b1076e) (w 0x1de41f983b71142 0x1d0a135c77904d6 0x12b424b42738ca2 0xa362db85ee84fb)) (q (w 0x1da214fc5b50b8d 0x16d43cd42a185e6 0x23613b808c8553 0x14520adc1c302b5) (w 0x6ac41c419f833e 0x13fc18682368357 0xa6400b42378c66 0xa6614e801684ef))) (q (q (w 0x5a14ec2a3002d 0x164c00b42a3854a 0xaae2d58016854b 0x5a15dc59f002d) (w 0xa4400b42a7854e 0xa3e14780168523 0x5a03ec07d002d 0x18c00b406f80de)) (q (w 0x80e101801680c7 0x5a102c205002d 0x88c00b41f183e2 0x5e11480168447) (w 0x156a114c4e717a5 0x190413542bf83de 0xb060bd82be84d7 0x23fc1f9826f0c99)))))) (q (q (q (q (q (w 0xb2e5fb803284df 0x362a16dc1550185 0xa4411c42dd8a12 0x8c50842998532) (w 0x24941e984c68607 0x145c0914307922a 0xc3634884168247 0x157a188c19d16a5)) (q (w 0x2c5a18ec5cb078e 0xc9648a87eb10e2 0x7aa193c3d3075d 0x177c03541eb8b82) (w 0xcce0aa82e080d7 0xd162a582a50ab1 0x370a1b8c0d9029d 0x45c061437386de))) (q (q (w 0xdc208bce2302a6 0x19c06143718226 0x2421b9c373022e 0xb9c17283510c6e) (w 0x25ec0ce876701ee 0x19c00540919346 0x55408f82e68017 0x27c4ca809686fb)) (q (w 0xc846df4097894a 0xe4e03b8152813f 0x174c5488163189d 0xe6e05087f88733) (w 0x23521cec0d90185 0x321406143af898a 0x152c30284570fca 0xec61f288750b22)))) (q (q (q (w 0x5866a181611949 0x54204bc11b012d 0x3e5a075c2f901d6 0x97a17cc2a50a96) (w 0x404076425f86ea 0x15c2076c2f506d6 0x2c640b984f703f2 0x5ce2ee87911346)) (q (w 0x2e00184a50015 0x2d1a08bce25022d 0xfc10b436b894a 0xb942728016842f) (w 0x80c11c43b585ce 0x241c52182b705ce 0xb9e0f784fc856f 0xede0ce820b002d))) (q (q (w 0x89a1ddc0df0185 0x92411143b5876a 0x317c03843bf85c2 0x1624129893087c3) (w 0x71a129c92b0b0a 0xe8417041c78546 0xe861ba82b10aea 0x10411c81e90435)) (q (w 0x1cc34041e9840a 0xcfc60882c887c7 0x82c1038ed687cf 0x147405389a087d3) (w 0x2eba053c75304e6 0x78436842738a2e 0xfde14c862883c3 0xfee0bd81ef0abd))))) (q (q (q (q (w 0x100e28c872f1315 0x101659085cb07f5 0x9b2205c58d11e1 0x9b62f88619154a) (w 0x48219dc1d70675 0x1f9c2a183ad046e 0x4d4201872f08ba 0x1fa090c519094a)) (q (w 0x7a4111407f840a 0x8de784830883d3 0x7560ea837106e5 0x8de3d58547046d) (w 0xdc62ea81630ab1 0x19e033836f04d5 0x118443080e705b5 0x18c11540d781ae))) (q (q (w 0x1b2c7af40e782aa 0x102216dc66504d7 0xf4487436f879a 0x38e1a380e2807b) (w 0x35a1a3c56f0cd5 0x19441a340d78236 0xdce17e8018868f 0xbec1d6cf810841)) (q (w 0x8f611e824085f7 0x9061ad81010ac9 0x10dc50c844f0ad1 0x1a342ed86171c2a) (w 0x1941a8835306b2 0x100e26c84f705a6 0x10560e0800f0ff1 0xb3a20bc46b095d)))) (q (q (q (w 0x130418444198c72 0xe8612a83a0884f 0xe0a1cdc39b1021 0xe0e27384eb0cbe) (w 0x32821d0c69f0741 0x14740f0442d88de 0x17dc186834b0612 0x10cc1eb41e18d22)) (q (w 0x1eec3788cef02f2 0x1ee43c587b112f6 0x222c101852e82f3 0x241c521876305c2) (w 0x1982071c2b101c6 0x1c4a186c75d0b86 0xbcc22143d78ca2 0x12141ac856485e7))) (q (q (w 0x2042219c1091c96 0x10fa221c8570352 0xa74773443f8d2a 0x11360da8174888f) (w 0x168412c843d093d 0xeda055c0870156 0x44c1bc80670532 0x6744c28b6d05c2)) (q (w 0x1b3a12cc5f10416 0x76c40b86370172 0x1a541ba819d0622 0x20342c5880083b7) (w 0xc462ff8e1e85c3 0x1a4464783970611 0x13ac1d643758bee 0x29341aa84d90a0e)))))))) (q (q (q (q (q (q (q (w 0x162c206814905de 0xed21aac1af08ee 0x2c7c01a8043009a 0xd60ce854b054a) (w 0x185a026c4411b59 0x19442e085d51152 0xe5e130814886f3 0x1fea1d6c63b0471)) (q (w 0x29a21dac8410352 0x1a4c1eb43b78566 0x1c8c0b2842687af 0xc220b2c5190d3a) (w 0x1a7404586890cae 0x17e4297408b8a32 0xc221bacc3706ea 0x17c434e86b90816))) (q (q (w 0x8d40c081348817 0x176c4a341819a9e 0xd440b4868d181a 0x13dc26c86510cba) (w 0x13541b7875c82d3 0x31221b7c0f70cee 0x15340fa82250096 0x153c2aa80ad079a)) (q (w 0x303458580010812 0xdbc09d80c702de 0x393418c827f01c2 0x20fc1ec8169097e) (w 0xa432e80650c86 0x1bc43a084d9097a 0x1ee43c587550f76 0x15c02987b70f52)))) (q (q (q (w 0x52427b817d00b6 0x11dc458845f094a 0x1df21b7c8bb1186 0x176c30b8437173e) (w 0x10541b78256881b 0x22c445b87f906e6 0x18041d388c31176 0x159c180436f8c7e)) (q (w 0xc0637d822f0812 0x185c180817505e5 0xa0407085c100d6 0x1cd404c838d0632) (w 0x52417784d90806 0x1d04328865d0c86 0x1ec43c887bb0e5a 0x1ea43dc878b0eaa))) (q (q (w 0x1ae23b86450f6e 0xdcc406880704c2 0x1c1c5e4826482eb 0x1a342ed8e150e22) (w 0x9961a8835306b2 0x1b2c14086a70e29 0x2f5c25f8e4d0132 0x5f402b805b04ca)) (q (w 0x1944252847700d6 0x1ea43dd872d0e82 0x9960e086450f6e 0x1cb4180ca1b10a5) (w 0x100e30086450f76 0x100a213c05d1ce5 0x18fc032817504ca 0xf432186bd06de))))) (q (q (q (q (w 0xdcc32287b70f52 0x211a0bac601074e 0x1eec39682418482 0x90440044038c8a) (w 0x1af41b781750483 0x19143dd872d0c86 0x5d630083a706e6 0x902180c3011019)) (q (w 0x98429b830108ee 0x1af41b7817509ee 0x1e2c3dd872d0c86 0xe9c1b986450f72) (w 0x286c42541758c02 0x1cb40ba8241900a 0xe9c1b986450f76 0x190c35e836f0c02))) (q (q (w 0x2f5c563800082eb 0xf6409d8169181a 0x136423b865d0202 0x15c02d88411546) (w 0x12940a484f702fa 0x1af41b7863f00ca 0x233c23b88d70c86 0x1bc439688d311b6)) (q (w 0x1ea43dc878b0f76 0x1fec0c886450f6e 0x3e1c30083a702ea 0xe9c0ba88d30ff6) (w 0x1f8c72a806a82d3 0xf40b480650c7e 0xdcc32287b70f52 0x1fe4403880d0c02)))) (q (q (q (w 0x1bc1f9406b874e 0x1ac34d406f80c6 0x8f41c1406b874e 0x325c3be8355184a) (w 0x207431f87050772 0xdbc463859d09de 0x19425e8671117a 0x1e2c3aa87bb0e82)) (q (w 0x1edc3d4803d0f72 0x11dc0a4825709b2 0xe9c1b986450382 0x1a2a0bac06b0c02) (w 0x13643388351081a 0x106c279423d89ee 0x1c441638511063e 0x1b2c14087750efe))) (q (q (w 0x12fc726809900e2 0x52426c867117ae 0x286c02d80570382 0x19143dd872d0e82) (w 0x8f431e8940858f 0x286c31f8265058e 0x52427b817d02ea 0x129425e825708ee)) (q (w 0x1eec396816900ca 0x1ea401e87b10f22 0xe9c1b986450f6e 0x1ae03581c10c02) (w 0x230a0bacc9b1b11 0x1eec396806b0602 0x18041d383730c8a 0x180420188b680d7)))))) (q (q (q (q (q (w 0xe9c1b9806b1002 0x1ac12088ba80d7 0xdcc32287bb0e5a 0x2fa035c601074e) (w 0x5a40a484f7062e 0x64446988cf11b6 0x3e1c1d3806b0ff6 0xe9c03588d30ff6)) (q (w 0x309411482fa80d7 0x1b046a7871682d3 0x22ac0c0823d8d7a 0x1022035c64300d6) (w 0x3bc37d876318ea 0xb4c01484a502da 0x18fc0714241897a 0x20341cb880084af))) (q (q (w 0xc7c3d4838284cb 0xbbc1aa87b70652 0x1fc44088de508ee 0x2034403880104c2) (w 0xa46ff825706e6 0x63c30084bd05a6 0x58c7d242c780d6 0x66c39a863710fe)) (q (w 0x54c1a88b3501ca 0x85c15b80eb02a2 0x35c0048003069e 0x1804239811b012e) (w 0xc1b982648007 0x1ac16384f7046a 0x37fc0018234812f 0xc04b88048007)))) (q (q (q (w 0x3354042409780d6 0x1d8403787630b82 0x117430180b109aa 0x2162ed8651094a) (w 0x1bc04482710149 0x21413e87170c0e 0x95c035408584f6 0x33d40a284fe8113)) (q (w 0x1af431f82b100da 0x29603586430112 0x238c4238169122d 0x14dc6f5814908de) (w 0x95c10a81c109ee 0x12f41698029014a 0x1ee43c587bb0e82 0x1ac00183730c8a))) (q (q (w 0xb6a001c0970c02 0x95c6eb409781f2 0x2fa001c00300d6 0x8f2001c0030112) (w 0xc0c088ab0c86 0x1ae02584d48007 0x5ec11240899cae 0x12c01f80a583de)) (q (w 0x1d8a058c3ed09aa 0x1a8409040bf827a 0x954445825e81af 0xfc57f40eb8562) (w 0x7c40164045808a 0x1c5c2e984e2805b 0x2b740608a4f0243 0x2c2a060c54b0ca2))))) (q (q (q (q (w 0x2aec06183b901ba 0x1d8c26a83cd07e2 0x3cc05f40dd894a 0x1b401788610186) (w 0x1ddc09a40bf833a 0x288451b83de827b 0x4f20a2cd4302c2 0x4f631f84a518fa)) (q (w 0x152c19882070759 0x7b45fe41619b8e 0xac407d8461059a 0x524461416980da) (w 0x20fc4588305035e 0x146427b88bb118e 0x4f428f851d0612 0x3a607480c283db))) (q (q (w 0x29a10ac14910a5 0x112c40640a78d2a 0x85e40287f10ff6 0x6211ecb211615) (w 0x31c11e42578322 0x4041ad89810276 0x97e09e851f0a3a 0x98412f82151095)) (q (w 0xc24182851909ee 0x85609e851f0a3a 0x2fd446d83b50291 0x95c0f68217042a) (w 0x19c418288770e32 0x1474184851909ee 0x255a0f6c13d0a3e 0x110c17a8149080a)))) (q (q (q (w 0x24d43d088c70f4a 0xc2428c84f703da 0x18fc09e851f0a3a 0xc2418280e283db) (w 0x38e09e851f0a3a 0x38c0b483a101d5 0x38e31e863f03da 0x4f428c80bf0005)) (q (w 0x1c644f788008007 0x147418484a50c7e 0x2fe071813d0a3e 0x103a075c25f116d) (w 0x51450083b3091e 0x211c40a87d5077a 0xc240da81bf0352 0x3aa0a2c51f0a3a))) (q (q (w 0x18fc467800305fa 0x38c42380bf028a 0x21dc3cf4003827a 0x1014071863f0006) (w 0x18fc28f851d0612 0xc2425289ef027a 0xe09e851f0a3a 0xc240718d4f1215)) (q (w 0x1464001851f0a3a 0x1aac0e34003827a 0x16dc6d98028817f 0x2ce41b68a1881c7) (w 0x14142f1801a81d7 0x1d0436a823a827b 0x1f3c12e8e3c828b 0x14142f5867b16f6))))))) (q (q (q (q (q (q (w 0x36d20e3c35d05d6 0x7b6282846b0bce 0x19b4627862f06e1 0x1c5a10ac3390b92) (w 0x3d8c1cc82390cb6 0x85e2a5824706e2 0x15ac123801d0e2d 0x3b841cc82390d76)) (q (w 0xc2200ec54b06e2 0x189431785fb0892 0xc142b5423b8c5a 0x20c42a4257899a) (w 0x109a041c4fb09b6 0x1f0c53c832111ca 0x704284809b024a 0x390c550425d85ee))) (q (q (w 0x11ac0e3877b0a6e 0xd7437d84f30a0a 0x1f0c131825c838f 0x10d42388855105a) (w 0x5b432e8083038e 0xbdc0e088fd1292 0x245412b895d0c1a 0x2152041cda9101e)) (q (w 0xb0c41041c78136 0x1d2c0e383211c86 0x13cc282846b0ef6 0x71e47e89490df6) (w 0x1ec190831b0065 0x1d043c58389071a 0x13ec5e587cf0f9a 0x21c423c8bfa84bb)))) (q (q (q (w 0x34a12fc9150fd6 0x1f3c3e487410f26 0x18344a48bcb04ba 0x17d41bf89fe81a7) (w 0x25a43138b2b0caa 0x226c2e784950792 0x24fc105819d07d6 0x21541b1809b01a6)) (q (w 0x135c27d825f054e 0x95c4ae82f70382 0x36a440789150702 0x2742f4803281a7) (w 0x97c6da83210636 0x2524284809b0f86 0x21541b182f70382 0x25743068da9101e))) (q (q (w 0x98c2c0403384ae 0x1f0c6da83210636 0x215428483630136 0x71c20d84710066) (w 0x245404188c501a6 0xbdc0e0816d0cba 0x25743068da9101e 0x1424412403384ae)) (q (w 0x2152041c35d10aa 0x11c412b895d1046 0x2152069c01f122a 0x96c12e820b86c6) (w 0x183417b8949042a 0x95c00f891512ba 0x160c6d4880f0382 0x245401980d3038e))))) (q (q (q (q (w 0x197412b895d003e 0x36a440781c102da 0x19e47218f108067 0x1e3c3a08f5f06be) (w 0x1dec3a58855085a 0x197437d84f30ee6 0x70447e894902da 0x203c019895505ee)) (q (w 0x1cdc13540d39b52 0x2fcc415897f0196 0x71e1ad810105ee 0x3062a582470181) (w 0x315402b805b038d 0xbdc47e89490202 0x21540c0891512aa 0x8820e3cda9101e))) (q (q (w 0xb4c0e385830182 0x60448a8955094a 0xab462440c18ad6 0x9041e68b0b074a) (w 0x25a20e3c41b0812 0x1d043d6838906f2 0x19740e387570eaa 0x36a440782f711fa)) (q (w 0x60448a865112aa 0xffa10ac4310ad6 0x8543aa83510f5a 0x255447e865d038e) (w 0x10dc0c089150ca2 0x30446284310ad6 0x11dc0698431086a 0x25740c08955122a)))) (q (q (q (w 0x36a440781c10066 0x160c10b8220838f 0x10d406088c5038e 0x203c0e080d30862) (w 0x60448a84771b52 0x306019895512ba 0x203c4628a1b10a9 0x18c57f40d39b52)) (q (w 0x1b640c2828f012a 0x174c11e80e10ec2 0x194429683810846 0x115c04240958302) (w 0xa0404940858302 0xe3401b81970dbe 0x21434683511ebe 0x2542b5871710aa))) (q (q (w 0x1d04328894901a6 0x1ea43c786ff0e5a 0x245423b85370f12 0x60412f809d12aa) (w 0x36a440781c105ee 0xa0414681ce806f 0xe3404f831b12d2 0x1d044ae86510712)) (q (w 0x1a1a042c5370f1e 0x6743b182e90572 0x1c5c2fe819e812b 0x231404a83c90ad6) (w 0x2141a8885506b6 0x14b41c080370ac2 0x203c17b81c1094a 0x60448a84771b52)))))) (q (q (q (q (q (w 0x48201bc95512ba 0x160c110854b048e 0x135c26c84db006e 0x60448a80c1083e) (w 0xde019895512ba 0x245400d850910a9 0x6e105893f0bba 0x1e1c3a487510ed5)) (q (w 0x142404d875b121a 0x215423b82f70382 0x12f409e86fb086a 0x245447e894902da) (w 0x203c4aa801b0ac2 0xcc105865d1b52 0x118c293401b806e 0xfc403180dd00a2))) (q (q (w 0x2c2c36c80ef023e 0x23143b5819d0772 0x1d4411689f30e92 0x1e1c49f87411346) (w 0x97c4e5878f0f06 0x107c26b84fb0a6e 0x12f448a84770036 0xbdc0e089490a5a)) (q (w 0xcc4aa8da9101e 0x12d200dc0370ce2 0x81c2be83f10db2 0x160c110854b003a) (w 0x255400f89150036 0x14b41c084a50066 0x4a439f401b8486 0x215200ec1bb01e2)))) (q (q (q (w 0x95c4ae80338616 0x199409d40379066 0x1d0437881450822 0x31e442a878f00b6) (w 0x23f44a484f70a6e 0x14617b80cf0376 0xbdc19181011c1d 0x79c4ca8b20810b)) (q (w 0x12942598ce5022a 0x1e5c02884ce812b 0x339425a8095101e 0x25740c0891508ee) (w 0xdc4aa84a51066 0x245201bc8330066 0x9ba028c221003e 0x27625280d90d7e))) (q (q (w 0xdaa00dc01b006d 0xde3cb81d90626 0x1f7a00dc2430035 0x6c127409f8202) (w 0xd74622401b8486 0x1aa40c282368183 0x55a069ca25181e 0x3dc27b835d121a)) (q (w 0xa5c63e88c5028e 0x30c4aa86870e96 0x35ec1bd80d3083a 0xbdc0b689490cba) (w 0x90c49984a5101e 0x1d8c26840dd8036 0x51c7af40e19af6 0x2314060835d0e6e))))) (q (q (q (q (w 0x1d2c06e893f01c2 0x34c20e895d12aa 0x5b44a4865d0cb2 0x6c499880f05ee) (w 0x34e121824f0486 0x3d1c0f88b5f0449 0x152c1088ecb04de 0x48a06ec19d054a)) (q (w 0x1aa42a485430922 0x34e6d480d281c3 0x21541b182f705c5 0xc8c27b851912ba) (w 0x3be419880f034e 0x13040e182730611 0x37c410e411f8d52 0x203c42a8085118a))) (q (q (w 0x24cc06980ef1066 0xfda077c2430036 0x333404e86550c16 0x145c3548a251af6) (w 0x48c2e780e10a76 0x48c0f1882f023e 0x2763388381023e 0x1faa070c1d30725)) (q (w 0x36840cd827f0146 0x1cdc3d38389070e 0xd7406080490bba 0x134c49f805105d6) (w 0x4646ef86bf118a 0x1acc6ff8d7b122a 0x255419184a5001a 0x126419809d031a)))) (q (q (q (w 0x90c49980ef01a6 0x276121824f0036 0x257429e81430229 0x90c49980ef013a) (w 0x172411d401b8036 0x2dc0c5409d9322 0x2ac043806f0312 0xa742238ead02c6)) (q (w 0xf0c01b40878396 0x129451284b319ca 0x28e07e8c3e806f 0x231405bc82910a9) (w 0x255423b80a30183 0x7c7708303122a 0x34e00d88dd0686 0x3be06e819d005d))) (q (q (w 0x2154284825f00a2 0x24cc04387eb037e 0x7c4aa83430ce2 0x1b641d280c2822b) (w 0x237408a80c08233 0x255400f891508ee 0x24cc00d80d30046 0x3741a88c708183)) (q (w 0x2554338800906fa 0x6740288a788013 0x464585802f0772 0x1e0c4d180090db2) (w 0x21540df85090eb6 0x231404387eb10e2 0x245423b80c105da 0x255446e8343003e))))))))) (q (q (q (q (q (q (q (q (w 0x6c49980d30046 0x5ec329809c8013 0x8c31082a31322 0x3bc733893e805f) (w 0x11dc42a8125118a 0x7c48a802f12aa 0x24cc338801b11ba 0x203c0048833019e)) (q (w 0x95c05340098486 0x6c46e800912ba 0x26121824f0486 0x21e0388bc9027d) (w 0x27603080a11189 0x6c060c8dd049e 0x190400485a90012 0x3394005839c8013))) (q (q (w 0x2e46e84a5096a 0x2612180090036 0x20cc067812510a9 0x93c4998759101e) (w 0x23140ed80ee8037 0x215200dc24f0036 0x2572069c5dd105a 0x24fc4aa80d3014e)) (q (w 0x11dc733885481bb 0xdc053891512ba 0x374462893f12aa 0x93c00d8933101e) (w 0x2554069893e8037 0xde4998c9112ba 0x1e3c3968d1510a9 0x25744aa80091546)))) (q (q (q (w 0x20b2053c9151922 0x2154025857f0bb6 0x27a415d83e50306 0x255401b8f13014e) (w 0xde4998c9112ba 0x3bc2848ecf127d 0x231442a83150f16 0x24648895d006e)) (q (w 0x203c00d89551266 0xe04017401b849e 0x6e00d824f005f 0x215201bc08510a9) (w 0x504018805b012e 0x1bc40e08539028a 0x11dc5e0878f0e82 0x23745db891512aa))) (q (q (w 0x244a488fd1266 0x4fc07f88548097 0x16b4788408580ae 0x3d7c42a835f17d2) (w 0x32c04286cb0d8a 0x1bc40e0804b01a2 0x25545e0878f0e82 0x24cc46e8bb7122a)) (q (w 0x7c004894911fa 0x2372025c80f0036 0xde4078833006e 0x137c2998ac70a55) (w 0x1c7c39f878f07fa 0x70437486ef0de2 0xd5c16540858646 0x1ce41fe84df071e))))) (q (q (q (q (w 0x1be437b89a30e42 0x44405981770dea 0x386c0a0803100b6 0xc8c0e0830b010a) (w 0x1332042c0cf06d2 0x1e3c4ad853309ee 0x25e00486f10c82 0x14cc56384170f45)) (q (w 0x51433284de814f 0x1b34053878f0e82 0xc402d885501f2 0x257404b8e1b0282) (w 0x252400484bd010a 0xc8c30681c111fa 0xdc5db88dd019e 0x24cc407801b1066))) (q (q (w 0x2152018c9150096 0x93a01bc00905ba 0x237401b895d04ae 0x3e421340379266) (w 0xe3409d814104c6 0xe143c787410de2 0xd8c28483150642 0x2442a81c10136)) (q (w 0x21648a860d11fa 0x109c3888677027d 0x1d0437886c304c6 0xc8418d83850f1e) (w 0x26c1b18509062a 0x34406588550382 0x23f44a48009010a 0x183449988dd176e)))) (q (q (q (w 0x7841274009922a 0xdc462800912ba 0x203c00d804b0062 0x1342004c04b00e6) (w 0x245128d7b0f2e 0x63463e86d88037 0x6c00484a5144a 0xc60c6811e8037)) (q (w 0x26127801b0012 0x5cc3d3400b8016 0x257404a80088037 0x2c41989330066) (w 0x240b3824e8017 0x12e14e822a806f 0x256a01bc03711b9 0x2400586410092))) (q (q (w 0x3dc7078854810b 0xbac19180958a7a 0xdc042895d006e 0x1872042c8330016) (w 0x257200dc5dd0036 0x88449f801b0a7a 0x1fac23d8037050e 0x2454004811b01c2)) (q (w 0x2c04288c512aa 0x129435f86b28037 0x2c006801b0012 0x93c46e802f0037) (w 0x1ed4013808c806f 0xe8c1d4814b0456 0xa8c0e880770056 0x594024895c804f)))))) (q (q (q (q (q (w 0xdc12780090036 0x354033400b8016 0x2200dc153029e 0x26121800b1b52) (w 0x2e11182190435 0x4e2015c3c5049d 0xde3f588710362 0x2454024ce611cd5)) (q (w 0x256c1e2893f12aa 0x7c4ae8009124a 0x25ec1f040858c82 0x11444818e090dce) (w 0xf4c17681090fe6 0x2b02046c0cf036a 0x2fb447c84f70bb6 0x26842e0808d118a))) (q (q (w 0x24944a488fd09da 0x246488833036a 0x245404e893308ee 0x25ec4bb8854811b) (w 0x6d40468aa30f06 0x144419893307a6 0xf14648809d127e 0x2554492895b136e)) (q (w 0x245446e80850ce2 0x236320880f0012 0x24fc004802b1249 0x23600f808c812f) (w 0x2662053ca7d10a9 0xf541e7842111e6 0x7047d580a68167 0x25540048925014f)))) (q (q (q (w 0x203c04b801f122a 0x186c42a4097811a 0x2449289f90632 0x234462880f049e) (w 0x34604b8933010a 0x31c1e981991229 0x2449289991996 0xc5c2ed810309ee)) (q (w 0x23dc56d8855028e 0xf14349893f00a2 0xbdc4aa8009124a 0x25c499880f011a) (w 0x146127808501a2 0x13e43988401026d 0x23f456383cf0e4a 0x4e402b83d31292))) (q (q (w 0x6a408180cf0b62 0x249442a8503101e 0x324412740858012 0x203c176833d12ba) (w 0x2449283d310aa 0x28c7b5408d91ba 0x231412780230686 0x1440428833011a)) (q (w 0x1bc43ca878311ba 0xc1c3b8876d12f6 0x2154281880f127e 0xac0048915124a) (w 0x142042c009124a 0x216042808d80e6 0x21404bc0c11265 0x18b46aa8f14810b))))) (q (q (q (q (w 0x24a051c9930c4a 0x136c0c9819504d2 0xf3c2dc8deb0df6 0x24e281894911fa) (w 0x24c0238deb0165 0x165c37f87830dba 0x13243b8897b00ba 0x175c4bb897307aa)) (q (w 0xf4c42a81030a06 0x24944a488fd127e 0x704004891505ee 0xac40780851266) (w 0x30da015c009124a 0x33644ae40938696 0x256c02888550a1e 0x3eca059c009124a))) (q (q (w 0x1b2c12d8efb0b5a 0x2a4c0e682a71b6e 0x16c0658f6b0e82 0x20cc3b8805310e2) (w 0xc1c1ea89710992 0x21540a381030bae 0x21417b894911fa 0x14401586a9101e)) (q (w 0x256c1e2893f07a6 0x2cc48a8009124a 0x2572015c08d0c82 0x24944aa847714b6) (w 0x24fa028c9150012 0x14442a8a7d1f2a 0x2454004892512b6 0x52a028c8dd12aa)))) (q (q (q (w 0x21603b8545119a 0x329c47f842b0089 0x111c0a5830f017a 0x61c03b8545053a) (w 0x20cc3f580e50686 0xac42a81a3035a 0x66c4ad88dd0a5a 0x2372022c01f00a2)) (q (w 0x256c0228051805e 0x2e415b40458c82 0x3dc42a810d118a 0x43442a407792b6) (w 0x2aa046c009124a 0x19c3f5883304a2 0x66c0d681a30cda 0x14dc42a86330572))) (q (q (w 0x1e0c172834104ee 0x2314048819d085e 0x11dc393893f011a 0x14b448a80f712aa) (w 0x1dc4ae895b1e3a 0x23600489250056 0x1e0c0488391127d 0x4343f588c51b82)) (q (w 0x8c05f8855004e 0x3c7403b895d011a 0x11407b88dd12b6 0x2449289150056) (w 0x2492011c01f0c82 0x9e4ae80091e0e 0x8a022c0d901d1 0x212019c95d0066))))))) (q (q (q (q (q (q (w 0x1e0c03d87eb038a 0x215404d8dd10632 0x2574280802301ca 0x23140048925122a) (w 0xcc419802b004e 0xc2c30a88328067 0x8c015807d10aa 0xcc01388c512ba)) (q (w 0x245401a8220804f 0x140c4b2403392aa 0x1de4bd8915124a 0x1e0c03b8035127d) (w 0x255423b803599de 0x2a44628915004e 0x24492802310aa 0x6ec27789e080ef))) (q (q (w 0x1ec66c895a80f7 0x1dc12c893f07a6 0x140c48a80270056 0x8c42a80a9118a) (w 0x215203bc009124a 0x2314175807b8fb6 0x2449289150046 0xd442a407d92aa)) (q (w 0x2494011802700fa 0x24544aa84770012 0xc643f08854806b 0x9c1278925186e) (w 0x23141758009006a 0x6bc42a407d8046 0x93a011c02300fa 0x20cc01380350126)))) (q (q (q (w 0x7e00f802300ee 0xa945994023812e 0x93a013c21b0456 0x2a442a40358d26) (w 0x8c46289251066 0x3c1c4ae40238012 0x1de00488c5124a 0x150c2a4843b1df5)) (q (w 0x7242f68077006a 0xac00f89330046 0x257400280f48047 0xd60048925003e) (w 0xd401981eb1a89 0x255439b873d0f52 0x240ea88dd122a 0xac00f89330046))) (q (q (w 0xd340ce86d68067 0x1a4c4fc80b511ee 0x2c140d5835112ba 0x68419189550066) (w 0x75446e88551066 0x7c49980230056 0x45c0e987eb049e 0x7c49980230056)) (q (w 0x19c06c8b688067 0xce0158033006b 0x6c08b811300cd 0x7c49980330392) (w 0xac003802b0046 0x24cc0ea802a800f 0x5a00dc023003e 0x544022815502f6))))) (q (q (q (q (w 0x440478770802f 0x5c07b88cd020e 0x1cdc1c5827f0506 0xd8c287893f0722) (w 0x23f466c895d000a 0x1c00489251292 0x74c3f5819b10aa 0x45c0e488330646)) (q (w 0xac00f89330046 0x93c48a801b11ba 0x1c039802b006a 0x156413b85d8800b) (w 0x90c00240078436 0x2dbc16a8988800b 0x262ee87911346 0x1e2008c28f0449))) (q (q (w 0x1ecc299401788ee 0x13ac2388a7a8037 0x8e118800a803f 0xae41b86c71029) (w 0x12019c1b50251 0x19401940058c7e 0x13dc0be403385a6 0x543a64035995e)) (q (w 0x1ef44a040158ed6 0x2840ad87dc808b 0xee45b240678d5a 0x2342033c9d700ce) (w 0x232203bc927037a 0x204203cc0610142 0xd203ec39b00c2 0x232201ac1bf08f2)))) (q (q (q (w 0x101a042c8b90006 0x249a01dc13f0076 0x2162046c95f0006 0x2342047c8490006) (w 0xd2048c8e10006 0xd63dc878b00ba 0x17648d8003126d 0x1424114859d01d5)) (q (w 0x231a049ce6f0352 0x1c2c39840978412 0x26e563832f18d2 0x1dc48d40a18376) (w 0xc03c893680ef 0x256203cc08d00ee 0xa2054c9230006 0xbfc48f402985fe))) (q (q (w 0x1de01080768157 0x242203cc0790121 0xf8c34b40b38042 0x24240018918816b) (w 0x20dc00188268173 0x146c1368d5c817b 0x2fe34e840b090e 0x1c62060c1b90135)) (q (w 0xd2433640cb800a 0x1410740cf800a 0x231c34b805881a3 0x37c62388350762) (w 0x1cc6ba84291036 0x2344a680d11022 0x144938003094a 0xd942b38c6281a7)))))) (q (q (q (q (q (w 0x8bc55982c1084e 0x2645eb863717ee 0x268c3aa82cf0ba2 0x1ee418c87410e5a) (w 0x16439a87bb0f62 0x25344808589084a 0x20440e0838106e6 0x1834069891701a2)) (q (w 0x140f7808d06ba 0x8e400283b68133 0x4c41f482c11642 0x356002854b0662) (w 0x16404c881b1069 0x204406a86811282 0x234493894d01a2 0x231a02cc00501a6))) (q (q (w 0xe0402c809982d2 0x1a202cc005124e 0x268c04c835d1312 0x1c344ab86450f62) (w 0x249c04680d300b2 0x20441c08373129a 0x1ec202cc00501a2 0x11448b84250f5e)) (q (w 0x39fc4ab4069897a 0x1a405a80730c8a 0x219c04b80bb008a 0x20441c083730a02) (w 0x1402c84bd01a2 0xf4c6bb842480d3 0xbe4641816081a7 0x36600281dd1536)))) (q (q (q (w 0xe041b980d3008a 0x16425e80d11022 0x1cc48b806912be 0x3860bc885681bb) (w 0x25c05d8045084a 0x2534039891701ba 0x344408838106e6 0x3760028059097a)) (q (w 0x42c00d862f0ae5 0x10cc3e582ab14ce 0x25ec3c58917055e 0x23643a0872d0de2) (w 0x14d43dd87b10f72 0x16140fe8eef0c8a 0x7041b9894d1202 0x1af44ab806912be))) (q (q (w 0x14b41c0864301ba 0x34440880590212 0x2bb200dc00503de 0x1c346d6853507de) (w 0xd147d182bf0882 0x6c022854b054a 0x7041c0837303de 0x16408480dd097a)) (q (w 0x6e00280d11022 0x11405a80e10c89 0x12f400d80970176 0xdcc4a6881100b2) (w 0x6e002838101a2 0xb5c2b28bd70209 0x1d0439686f10ba2 0x6cc32287350f76))))) (q (q (q (q (w 0x35405a405986ba 0x16404c40698e1a 0x3441a891700d2 0x2044493808d07ea) (w 0x3441b9894d1202 0x1400d89350702 0x176c71480da801b 0xb643958159152e)) (q (w 0x245c1ed80450a96 0xd7425e807302f6 0x34084838106e6 0x1912034c0d11022) (w 0x2662c285dd0526 0x53448b87b11bc9 0x255c04c80451f46 0x12f41c0837300d2))) (q (q (w 0x7bc0688811001a 0x34c0224069800a 0x1cc0bd8917017e 0x6c49a838106e6) (w 0x344408800d097a 0x215a00dc06912be 0x19143dd872d1436 0x2d0c11240698b0a)) (q (w 0x17cc0fa8073841a 0x11042ec8dad0496 0x152c1528345057e 0x6c4ab8069008a) (w 0x3441b9881103de 0x1400684bd0702 0x14d40aa8cb28037 0xc6406380fb0712)))) (q (q (q (w 0x1d04007817f05ce 0x2ec05a86450f76 0xdcc25e801b012e 0x344408800d0702) (w 0x87c061400d800a 0x88c10d804101f6 0x7bc0bd82a30536 0x3b442b401b800a)) (q (w 0x255c04688110bba 0x34400688df0036 0x22945a180c28083 0xafc2208dad000e) (w 0x152c152834505f2 0x5fa034c00503de 0x250402088c704aa 0x3446f801b00d2))) (q (q (w 0x12f403a401b800a 0x1400688df0036 0x3c40ba838c801b 0x6e1ae82670142) (w 0x1fec020c6ab07cd 0x1d043c8878b0036 0x1eec3d887b90fde 0x201c3178645019e)) (q (w 0x3546ab88050266 0x7bc01885c902f6 0xc4098809031e 0x8440183131002) (w 0x2b1c179401b800a 0x2f2c3f187ef04ce 0x190c40286bb03ee 0xd744068809031e)))))))) (q (q (q (q (q (w 0x200c00188130ff6 0x31f203ac0050042 0x2894232808d831a 0x8440184a500ea) (w 0x1ec44d187bb0e82 0x20346f287b90f16 0x3041444075800a 0x2bc1b28e150e2a)) (q (w 0x1e2c3d889a30bba 0x11dc3db87a90f72 0x2be152811c8133 0x11943f78099100e) (w 0x201416887ff0c46 0x1d41c0807d067e 0x6c40682e11bca 0x204c404818f03de))) (q (q (w 0x200c18988010006 0x14068800d0042 0x1b423282e68037 0x344401801b0ff2) (w 0x6e002800d0042 0xa542f9866315b9 0x242c363884680eb 0x2d618980210172)) (q (w 0x289406f818d036d 0x6c0068005016a 0x1c2401c8200816b 0x1bac3c5809b13ea) (w 0x94c2c4821312fe 0x1cdc39d873f0e02 0xd7413383890e6a 0xe600282d300ca)))) (q (q (q (w 0xe446986c71081 0x33c06a80310626 0xcfc297825b0632 0x5ec6ab862f0cda) (w 0xe600281ef0b92 0x17408782a1011d 0xc6419f80390122 0x3546ab862f0cda)) (q (w 0x8401885c902f6 0x14189800303de 0x286c1fa88148073 0x1cb44d180e300b2) (w 0x8432287bb0f62 0x16600282d300ca 0x7d202ec00500e9 0x152c1a2805d023a))) (q (q (w 0x12940f785831a7e 0x286c0474075800a 0x1eec396802100b2 0x34401c80750c8a) (w 0x16600d80b5001a 0x32428288310029 0x2641978149019a 0x207c56a844d0066)) (q (w 0x236c35d84770fc6 0xb4c03280210c86 0x19143dc878b0eaa 0xaa00ac0050a5a) (w 0x1ffc16880c70066 0x7bc01e8015067e 0x1ea43dc83130006 0x1403a86450f6e))))) (q (q (q (q (w 0x1774076884a802b 0x89a015c9311256 0xa9401ec20d1686 0x3cc061802b011f) (w 0xcfc2f9862305a2 0xae00281ef11a6 0x236c2ee80ed1081 0x540158061075e)) (q (w 0x2d400680d10072 0x8aa00ac0590036 0x1bc27b80f7185a 0x30c0a48535053a) (w 0x31c07981b50fda 0x1ffc16880bd006a 0x2a403c833f0be6 0x191402c80150122))) (q (q (w 0x34405a803900ea 0x6c0f7800d0042 0x560028003094a 0xae00282ad0bc9) (w 0xa4410280630149 0x4c01d4039800a 0x1d74379807102be 0xd5c563832f0842)) (q (w 0x1bc41338081097e 0x1ee43c587550f76 0xe406180ad1162 0x1f743c8875507a2) (w 0x109401a87b10f72 0x21440e88bb0d06 0xac03288b7117a 0x19b418c833f0a5e)))) (q (q (q (w 0x18bc1dc83cb019e 0x5ec06a8d5707f6 0x7bc01080310b92 0x4e0028313094a) (w 0x1b417382bd0775 0x2baa015c0050562 0x207414080a11b12 0x1aec29b87e3056a)) (q (w 0x1942968477082a 0x1e2c3dd87411186 0xc600283810f72 0x37c1e382df0185) (w 0x22ec5128d7b13ae 0xc25286430062 0x230c6f28021010a 0x111441f4031800a))) (q (w 0xc445880671176 0xe546f287b90eaa 0xac45b88c3010a 0xc4c00a80290026) (w 0x6c006802101a2 0x27 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,19949194611137382822494212),(1,17114521721),(2,53),(3,623994323909315712179798048904),(4,8376949637234110162479240205246519),(5,8560325178182897877156),(6,16912449657),(7,100609676443681),(8,8560077471406493933704),(9,118205822476344),(11,34155954870293305093595168),(12,864774699459485720),(13,68177841553432),(14,1416241615948639275616930556146785454162911252),(15,309516445471670216691156254728),(16,16979533911),(17,8560325178182897868964),(18,11007057972),(19,41209637979508075803497749949526384662),(21,1761463),(22,86321394679941),(23,139104395731064),(25,71282427402458384919713634523791171604),(27,5679688767733557450794167292837908),(30,1044962122310910087),(32,1139543209829236788),(34,1035945570361876582),(35,4612122917624860639254),(36,74958086829595815662248009),(37,869285998554652808),(38,1135039063399112893),(40,1139547061340799040),(42,1961803823414759016182111563419314598217376360053566750724),(46,9335119981416407138451),(47,9334737101770197311512),(50,1491011),(52,138554573119681),(53,8191322758108935413895),(55,131951194415241),(56,14647043593583743614985),(57,8560329705971780976775),(58,9335133483413223055433),(59,9335016339795132284992),(61,5030334721470776220721772065390647),(62,1013416029232005144),(63,60452748093341967397757060),(65,614056647307976851665237499929),(66,819724409534857270),(67,65968618546274667738542343942266044420),(68,569519521387309359252769136775),(69,9408924968811555815614),(70,123709488251015),(71,127008760955015),(73,34897276695314462295247227371740166600586707591193),(74,42374172960363900931810743642680123421),(75,963870384137904182),(78,1139547060267655288),(79,19647258430258387085418521),(81,633901773822875883871728435320),(82,1085464278360719412),(83,5030334721470997626694349972054041),(85,117656066662507),(87,127008761372807),(88,596754202251587725848694808628),(89,1139528366891671624),(91,74958086829587018025459737),(93,15503646772),(97,9798992004),(98,1017926228882333748),(101,1761433),(103,139105000063133),(104,153),(106,16175128791),(107,77077507516134643362963508),(108,17114734823),(111,10000425012),(115,824255499839086727),(121,10000310324),(126,12953460911),(133,51509349559822499632479128535584260100),(140,1080982118606192774),(145,9150598493086072537208),(147,140204712927437),(150,84627500890423567606530065),(151,1116972981668618360),(154,14899929286),(163,1116976278525190177),(170,12282290311),(171,19647332235249631732432918),(174,1139528366354800704),(181,136349643415576),(183,96717496956336108350971925),(189,1974505),(191,12617965620),(200,864791192133902361),(210,2292169798806215334382848591446033),(211,9150287705672744706081),(239,160532187619332),(242,38387564200829984893755414),(244,8560127016499953066036),(246,38387195238936259928244256),(247,1351732),(249,106115691372596),(250,8855482114748747661364),(254,3837386685925652897799),(255,16980517089),(257,12282355879),(258,11745419399),(262,15503515783),(269,127555161325704),(272,1117019159009239113),(273,127555161342116),(274,1044931881714614408),(275,127554490237064),(276,12987070831177366765599),(277,96768164659336),(281,105565935550637),(282,1148549861341847756),(283,1153054010859249824),(284,12483674284),(289,249),(290,126034501461787381667758092),(291,9408884439714182652111),(292,12819341489),(294,74960116133581208356323425),(316,14430085268),(325,37781330205429911982964758),(328,16174686383),(332,16174760113),(333,15570346036),(334,12953460881),(335,4132561606655657492524),(337,16174817457),(338,1908967),(339,16174686353),(340,33853944744784538091667500),(341,1908937),(343,10330428900450345598981),(344,12282388532),(345,12550823988),(350,11946467380),(351,127558517030964),(354,38385793119740826197688342),(356,103366039732276),(360,103365100077108),(367,1013428127752880263),(371,12282134580),(380,1892485),(390,65804493416521889230372855713733558332),(392,9408884439714182324359),(393,1761481),(398,132506722082980),(402,6653244428708837631189820144926745),(403,15237474523479363805209),(406,14020088508101261893661),(409,104465887019143),(410,842263300809064500),(411,139100906020916),(413,9445881507352281227316),(415,139101174472756),(418,15839584420),(419,1153061709319430196),(420,139100905775156),(432,279805582297442755326731616278),(435,106115557081140),(442,1148557009375387700),(449,4103507276490550193379988303330092996650025004),(463,446468079780826202061856857903898064109634),(469,1153061707239350462),(479,8560140531148065652900),(487,3579060206902842753046),(490,28412966823206172338888711),(491,1148557008301170740),(492,12986944720490987782175),(494,37782510891631169438613533),(496,983027758150590121552694681609),(506,14429691956),(508,139104396042404),(521,136352931708980),(524,950362886475251764),(530,1693419987257598008),(540,16980582641),(543,9408979020254428012732),(552,693275741660924309344107044884),(562,81922609283096),(570,106390084321065883868069917),(578,3568500366793346693032449944603238202729480198),(593,1035942826683719814),(623,96717644530288698296041501),(634,9408924968812025192593),(663,139100905914420),(666,36573843218329037118291988),(668,240188175866946180767973294100),(693,9408956492909435781240),(699,9445818460806795747517),(711,3210026233039891406868),(714,963836846482661433),(718,12987070831176427577376),(748,1135039063399170220),(761,103365100068916),(772,38387453349227657217417241),(777,8855504620655411175476),(785,124807187562548),(797,1148542163887808564),(820,124805576818740),(825,14094147636),(856,31435871731111196889497625),(868,12987070831176628543513),(873,15237582615368918556697),(880,1139516820879081524),(885,3449113),(887,3514649),(888,3547417),(894,11806208974138932191257),(898,118210654609460),(904,1783483730447679532),(906,1819512527466643500),(910,314470925933356875430741934111),(915,4685981958111478079561),(918,3547447),(919,1148541614467727495),(922,36573843258877928788131872),(928,3547457),(942,14610298737421724516418),(955,115462076678196),(965,3514721),(966,104465886683271),(980,3481969),(992,3416445),(1000,106113879220276),(1003,84931650928313030515466272),(1022,69122147955566191652788911287486849046),(1023,16979828788),(1029,8191322758105713942663),(1037,10537312308),(1057,10201530392),(1075,4685909891719199383577),(1080,9150485859658302169097),(1083,140204712665140),(1106,12617670708),(1107,137999716352052),(1138,28412155085388391460806675),(1151,1116972980930379896),(1209,29319661174406345270697992),(1215,3383607),(1216,1265545583910117398),(1233,3383679),(1240,11437274089914821238809),(1251,1589827299149684758),(1259,1761476),(1276,140204712927420),(1277,93996380822013768234164253),(1292,262470492037476332793191841836),(1293,1396151622303997977),(1298,1761428),(1331,127558517072036),(1344,38387195238940657437827097),(1356,2810167),(1359,1116962534629826615),(1361,12987016787981905764384),(1371,257520848017045989605989679112),(1376,279807698323500492044639010848),(1379,12986944719391476154397),(1385,1139538264241578148),(1410,96718234826099057001496593),(1424,14631420101),(1441,1044962122310688903),(1447,1139548159779283132),(1504,106389641527147772022104089),(1509,1720444883154198590),(1511,139104060145843),(1523,14942159953224739758086),(1553,139104999669933),(1562,9408979015306290380975),(1563,140204713058492),(1568,9150287690829337731133),(1576,1860020734723022870),(1577,1148550411030372524),(1578,2109568691251464602314677927723016),(1625,100616454529047),(1644,17114833137),(1672,227054990180374),(1685,84628386334138555909193748),(1691,15200626076827186176032),(1707,1139543212446990500),(1725,1761413),(1737,2695489),(1738,11437553318590484504598),(1742,14899929111),(1752,15680241429891399680048),(1778,1693419987928686648),(1805,84627205701971148200394772),(1807,1071984270166999175),(1827,20771337592410081520240230993746149422),(1902,9150337241971252297848),(1906,255041944922841821393214185492),(1917,9408956494009484279928),(1921,1396207697464320022),(1923,1116962534630023223),(1934,1116958684795887703),(2002,139103389196452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2540097 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xaac53386350965 0x4c0f780b30782 0x212200ac005001a 0x1cb40ae80299436) (w 0x109433687bb067e 0xfe46ab80450c5e 0x4c0f785c902f6 0x6c00a800d0042)) (q (w 0x10643394031800a 0xd6002881b0692 0x37943dd872d0051 0x24a2014c0211246) (w 0x209c063803310ee 0x1dc19f87ff05a2 0x37943dc802902ba 0x8400a80311246))) (q (q (w 0x2ac00d81ef001a 0xefa00ac0050026 0x5fc15881ef0556 0x32cc29a4029800a) (w 0xa405985890e6a 0x14bc063800f0406 0xb9c022815d0632 0x25c05d86e102fe)) (q (w 0x7bc00d8013002a 0x102009c005001a 0x1c743f84015800a 0x203423b802b0ff2) (w 0xc4c40081ef002a 0x17a00dc005100e 0x6c4094029800a 0x119405780290006)))) (q (q (q (w 0xcfc0f782d10c46 0x6403e8805000a 0xe009800d01a2 0x8ac27b803f1015) (w 0x170407e82051582 0x18cc6118bcf0472 0x7bc19f82c90566 0x1d42528019800a)) (q (w 0x229416880f30186 0xc4c45b8477067e 0xac0f780151186 0xa9470f401b800a) (w 0x6c2ed85dd117a 0x30c5a788bb036a 0xb2446180f30c66 0x5445282d10c46))) (q (q (w 0x2140c8881d067e 0xc17a81ef0056 0x3400987ff0042 0x1b8404b4003800a) (w 0x165417a815d03de 0x8400980031006 0xe00280d1001a 0x36001824312b5)) (q (w 0x4e00180d11085 0x6e48a84391225 0x2f2c56380870eb9 0x3344d186eb0f16) (w 0x1cdc39d873f0192 0x20cc18c84df003a 0x18bc0f680cf0cda 0x5ec06a8d57127e))))) (q (q (q (q (w 0x25540e0835d0b92 0x1940f7894911ba 0x14189801b0056 0x23144aa837512ba) (w 0x6e002802b0486 0x237401580831189 0x34009801b08ee 0xc1898243122a)) (q (w 0x1fac0298010803b 0x4040d2820518aa 0xee42a788550472 0xcd406781191846) (w 0xc4c48a881b0e0a 0x18340158243118a 0x4600281ef0be6 0x1cdc70d816f1781))) (q (q (w 0x1cac4bf86ef0f16 0x2154080835b1436 0x231400880219066 0x11dc46e81c10056) (w 0x88400e895d0ca2 0x245400680130036 0x4600183130486 0x245400883490041)) (q (w 0x6c189802b118a 0x90c00188dd0026 0x23fa008c005001a 0x2b4c02e82390622) (w 0xa941a282f90c76 0x744ae80110a96 0x7bc00684a50006 0x62008c0050486)))) (q (q (q (w 0x88421f895d0bba 0x255423b84a5127e 0x23fc1898915002a 0x17cc12182d101e6) (w 0x5600281ef067e 0x3cc0da88ff011e 0x1ffc31182d11066 0xc008833f0be6)) (q (w 0x90c00981ef001a 0xf1c16f400d800a 0x35ec4eb80df11fe 0x90c0068933144a) (w 0x3600284a50006 0x37c14881e911fd 0x5ec15e852f066e 0x2554158817f05ce))) (q (q (w 0x24545408727118a 0x4600281ef0826 0x23144aa86d31a6d 0x4449f80bb07f2) (w 0x104c48a85010382 0x24fa009c00503de 0x255420989150092 0x231200cc00503fe)) (q (w 0x24cc00c80bb1e0e 0x2494068880f0026 0x14001895b001a 0x28c19b82988027) (w 0x17240bd8691186e 0x3c7400b401b800a 0x6c0538954802f 0x760028413122a)))))) (q (q (q (q (q (w 0x24fc05d807b1189 0x245400d8955003a 0x2494068880f0826 0x4c4ae895b001a) (w 0x76002800311ba 0x344439b86e70909 0x24fc11083d303fa 0x96c4628c350212)) (q (w 0xd1c41989551df6 0xf5c66c81270a5e 0x7449989f90d26 0x23f44a4801312ba) (w 0x3444078413122a 0x23744ad800d124a 0x2572009c0050006 0x1e3c43b85370a02))) (q (q (w 0x11dc0da84510de2 0x25544628833018e 0xbc0bf803505a2 0xcfc209891503de) (w 0x4c002809d1266 0x344407895b124a 0x36121800d0006 0x6d4178801511b9)) (q (w 0x344ad87ff1066 0x1400180d1101e 0x237404e89328027 0xac46282f10026) (w 0x256c068880f001a 0xbc402840138006 0x256c068880f001a 0x4402840158006)))) (q (q (q (w 0x104c48a872712aa 0x256c068880f000a 0xc2b08013124a 0x4400c89328023) (w 0x256c2b08013124a 0xf447f40118006 0x3e9446e8613114a 0xd1417c82f1002a)) (q (w 0x2ec46281ef054a 0x344407800d0a96 0x56002800312b6 0x245400d801712a9) (w 0x249449f801112ba 0x256c3ff8833036a 0x34400a8013101e 0x4e00280030826))) (q (q (w 0x23741a382f11189 0x4c499809d0d26 0x5449f801112ba 0xc068880f12b6) (w 0xe1218005001a 0x2c10d81d700fd 0x1ad411b829b0446 0x7bc06a817b0546)) (q (w 0x2e00280cb0626 0xa941a2804d0ab5 0x140f780030cba 0x4631e8002801b) (w 0x4e00180d102d5 0x215200ac0050fa1 0x4c00880178202 0x1f3c04988548033))))) (q (q (q (q (w 0x1cac39683290f16 0x641458d9502ae 0x24544a482d300ca 0xc06a893f0826) (w 0x441ae80130382 0x5c009401b800a 0x4400d8932803b 0x237400a824c8037)) (q (w 0x24cc16980030036 0x6e00281ef0022 0x2b447f80b10111 0x21c4000802d014a) (w 0x4ec157805300ae 0x4c1698065027e 0x3542528413122a 0x20cc40d83350532))) (q (q (w 0x8600281ef0022 0x8a41ec81fb1c8d 0xb4c03289b10dfa 0x1e3c42a81c10b3a) (w 0x1bbc378897f0e7e 0x7414580210dce 0x24fc20989151292 0x5ec18e856b01aa)) (q (w 0x704001801103de 0x26c200ec0050026 0x4c0fc885513f6 0x86001832b0022) (w 0x14c43882a70149 0x6409f4029800a 0x7401080290382 0x4c008841312aa)))) (q (q (q (w 0xd6414f4021800a 0x198426f859d06a6 0x1f5c3e0873f0f1e 0x8437486ef0de2) (w 0x70400e84ef0656 0x104c00989150006 0x76002801112aa 0x2374151802318a5)) (q (w 0x6c4ae856b003a 0x25540bd831d01aa 0x4449981ef05a6 0x11dc05b401b800a) (w 0x24cc20989150036 0x7600280130022 0x1ea43c583831781 0x27c394872b0652))) (q (q (w 0x11dc16980651436 0x245411088550382 0x70400c828b0826 0xc499801b0026) (w 0x660028011127e 0x8d42ec82330755 0x91c15f84411642 0x19742a582a5068a)) (q (w 0x6400281ef0006 0xe0435e801d12ba 0xc30682d30cba 0x8aa00cc0110036) (w 0x14c438829d1e06 0x1cb43788017027e 0x20cc0da86c90f1e 0x11dc00c88dd002a))))))) (q (q (q (q (q (q (w 0x4c00189330036 0x44209891503de 0x36741624019800a 0x7bc0bd831d0246) (w 0xcac009812b034e 0xc169800b11ba 0x255400c83f51066 0x2e0028011124a)) (q (w 0x23fc25185770be5 0x1a74045872f026a 0x354091800b12ba 0x7bc4aa817b063a) (w 0x646bd84a50826 0x2e0028011124a 0xa9470f87770af1 0x176c2ee893f0a96))) (q (q (w 0xcac25280130c12 0x141fa88330006 0x6c04a895c8037 0xfd441980030656) (w 0x2c00889250032 0x2a7c0f2401b800a 0x24fc06b895d002e 0x183400d88dd00d2)) (q (w 0x197449280190016 0x4420980130006 0x16c000400b800a 0x25cc2c788e507aa) (w 0x70416980650a06 0x24cc48a8855000a 0x7c3eb8a188003 0x7e40fd8029027e)))) (q (q (q (w 0x252416980650d62 0x7041e780470516 0x6648a83d30212 0x1f0402a823f0cc1) (w 0xf743c787850e82 0x34ac20080c90d92 0xb4c032813f055e 0x13bc08481c10516)) (q (w 0x1674154401b8656 0x1f5c3e0878f0cc2 0x6400d86e90de2 0xf4c00084ef0656) (w 0x1944aa80d9127e 0x219c4ae894905a6 0x70400183cf008e 0x2454009800b0212))) (q (q (w 0x1400889330826 0x1e0c2ce839e8003 0xf4c1b08d110e9e 0xb4c0328221127e) (w 0x23fa00cc4771292 0x17642f9824b00e6 0xbe400682bf0882 0x642a582a5068a)) (q (w 0x19740e080010c1a 0x42448a81ef0006 0x24cc00984130016 0x92000c0050022) (w 0x3b741114019800a 0x5ec151829b0436 0x6e00281ef0032 0x4fc18c80710619))))) (q (q (q (q (w 0x32437887c105a2 0x14e43c78785018e 0x11dc5518047079e 0x6d4277801b12aa) (w 0x446e80151066 0xb4c03280031266 0x42448a894903de 0x4c00884130016)) (q (w 0x26040964001800a 0x13d442a87eb06b6 0x2454783895d1df6 0xd6c42a401d8212) (w 0x746208156803f 0xc09581470212 0x7c00984130016 0x40bd81ef063a))) (q (q (w 0xf82000c0050022 0x4ec388810b1532 0x1b9c194813f055e 0xb4c0328c5102ae) (w 0xc00f81090516 0x1ac40fd81fd1292 0x884005801307a6 0x104c48a800112aa)) (q (w 0x760028011127e 0xcb42e281710489 0x1c0c38a81df050a 0x1f0477280cd17ce) (w 0x7ec00e832b0ffa 0x24fc0fe83d30d62 0x252416980650442 0xa2c4aa8413122a)))) (q (q (q (w 0x42400180110002 0x7600280130016 0x11ec14385db1b61 0x4fc3f5857f0dda) (w 0x894029806f0086 0x17cc12581f5041a 0xafc2e084410bb2 0x152c1528345001a)) (q (w 0x7bc001865d003a 0x4c2098109122a 0x4400089550016 0x440958147000a) (w 0x14c02540018026 0x1b9c3a7813f064a 0xf4c35881f91a22 0x42448a8221127e))) (q (q (w 0x11045a18006801b 0xa941a282bf03ea 0x64001865d0a96 0x8aa003c00503de) (w 0x1fac0fc829d025e 0x341e981b10d62 0x25540038221127e 0x5400d80191066)) (q (w 0x2454005800111ba 0x4c0f780110826 0x23447f4001800a 0x934499400b9af6) (w 0xc252800b05a6 0x23740f78019002a 0x4c00082f505e2 0x4bc013400b800a)))))) (q (q (q (q (w 0xf4c3a78325053a 0x2c49281090012 0x255411081ef0032 0x1c49f8413122a) (w 0xbd417888dd0036 0x2600280130002 0xb4433486130ab9 0x2adc09c83b9018e)) (q (w 0x9d4346400b800a 0xb44453836706ee 0x13c035400d800a 0x8ac00680f311fe) (w 0x2c0298871053a 0x129411080190ad6 0x1e3c378847709de 0x24cc0da8475002e))) (q (q (w 0x7bc00a883301ae 0x25540038003122a 0x257417888dd0036 0x417a84130012) (w 0x8e2005c0050026 0xd9c311863b018a 0x14c14e822b040a 0x3cc09c803711fe)) (q (w 0x2c1e38279018e 0x11d43c786f1002e 0x129406b8933036a 0x1c20989150006) (w 0x20cc00d89550032 0xbc446e81ef002a 0x417a800912ba 0x11d2005c0050026)))) (q (q (q (w 0xc9c3a7400d938e 0x1a8419d8855064a 0x24541e9800d1266 0x1a8419d400d800a) (w 0x6d43f58933000a 0x2494084800d0362 0x20cc004895d0016 0x544aa8221127e)) (q (w 0x23740f7801b000e 0xbd41788413122a 0x1400180130002 0x89c124878c8003) (w 0x8aa001c1550446 0x7cc1b3878d01fa 0x140aa817f03de 0x4401588c4800f))) (q (q (w 0x364c58240098002 0x92407387eb064a 0x5ec4aa833306a2 0xc6447f80030b06) (w 0x3c0f7817f0032 0xf4c00982b1057a 0x104c48a8009124a 0x446280bb127e)) (q (w 0x23fa001c0050022 0xaf40f780070032 0x237400088c50562 0x90c00280110006) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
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
  have good : Claims4 f s2540097 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3928,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z959 u20 20),Z1837,Z2851⟩,⟨⟨Z191,(R Z4022 u20 20),Z191,Z191⟩,Z1191,Z2042,Z3251⟩,⟨⟨Z518,Z4099,Z518,Z518⟩,(R u21 Z1449 21),Z2388,Z3491⟩,⟨Z703,Z1606,(R Z2646 u123 123),Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3947,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1036 u92 92),(R u37 (R Z1888 u5 5) 37),Z2902⟩,⟨⟨Z365,Z4041,Z365,Z365⟩,Z1223,Z2060,Z3300⟩,⟨⟨(R Z559 u79 79),Z4128,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1511,Z2429,Z3566⟩,⟨Z780,(R Z1654 u92 92),(R u114 Z2684 114),Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3966 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1085 21),(R u101 Z1937 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u65 Z449 65),Z4060,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1319,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3318⟩,⟨⟨(R Z591 u44 44),Z4152,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1541,(R (R Z2483 u108 108) u110 110),Z3619⟩,⟨Z796,(R u114 (R u106 Z1752 106) 114),Z2753,Z3874⟩⟩,⟨⟨⟨Z172,Z3987,Z172,Z172⟩,(R u21 Z1132 21),(R u101 Z1998 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z496,Z4078,Z496,Z496⟩,(R (R Z1389 u92 92) u123 123),(R u101 Z2320 101),Z3390⟩,⟨Z651,Z1562,Z2594,Z3668⟩,⟨(R u21 (R u1 Z842 1) 21),Z1797,Z2813,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3934,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R Z1843 u44 44),Z2856⟩,⟨⟨Z288,(R Z4028 u20 20),Z288,Z288⟩,(R Z1203 u20 20),Z2046,(R Z3260 u123 123)⟩,⟨⟨Z522,Z4104,Z522,Z522⟩,(R u85 Z1478 85),Z2392,Z3505⟩,⟨(R Z721 u110 110),(R Z1629 u64 64),Z2655,Z3761⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3952,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1040 u92 92),(R u101 Z1894 101),Z2909⟩,⟨⟨Z404,Z4046,Z404,Z404⟩,Z1228,(R u121 (R u106 Z2100 106) 121),Z3304⟩,⟨⟨(R Z564 u79 79),Z4132,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1515,(R Z2433 u79 79),Z3577⟩,⟨Z784,(R Z1658 u92 92),(R u114 Z2688 114),Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3971 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1104 85),(R u37 Z1959 37),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z460,Z4064,Z460,Z460⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2196 u41 41) u59 59),Z3323⟩,⟨⟨Z602,Z4156,Z602,Z602⟩,Z1545,(R (R Z2487 u108 108) u110 110),Z3645⟩,⟨Z816,(R u106 Z1756 106),(R u114 Z2790 114),Z3883⟩⟩,⟨⟨⟨Z176,Z3999,Z176,Z176⟩,(R u21 Z1143 21),Z2011,(R Z3206 u122 122)⟩,⟨⟨(R u106 Z500 106),Z4084,(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1393 u123 123),Z2333,Z3433⟩,⟨(R Z669 u69 69),Z1571,(R (R Z2615 u49 49) u59 59),Z3718⟩,⟨Z920,Z1801,Z2824,Z3914⟩⟩⟩,⟨⟨⟨⟨Z35,Z3938,Z35,Z35⟩,Z980,(R Z1866 u108 108),Z2865⟩,⟨⟨Z308,(R Z4032 u20 20),Z308,Z308⟩,Z1215,Z2051,Z3292⟩,⟨⟨Z538,Z4109,Z538,Z538⟩,(R u85 Z1488 85),Z2408,Z3521⟩,⟨Z743,Z1634,(R u114 Z2676 114),Z3784⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3957,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1060 85),Z1905,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z411 1),Z4050,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1265 121),(R u106 Z2152 106),Z3308⟩,⟨⟨Z568,Z4137,Z568,Z568⟩,Z1527,(R (R Z2456 u44 44) u64 64),Z3596⟩,⟨Z788,(R u101 (R u65 Z1692 65) 101),Z2692,Z3858⟩⟩,⟨⟨⟨Z139,(R Z3976 u79 79),Z139,Z139⟩,(R u85 Z1109 85),(R u37 Z1970 37),(R u121 Z3132 121)⟩,⟨⟨Z473,Z4069,Z473,Z473⟩,(R (R Z1340 u92 92) u122 122),(R (R Z2220 u108 108) u123 123),Z3333⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4160,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1553,(R u114 Z2580 114),Z3654⟩,⟨Z820,Z1771,Z2794,Z3895⟩⟩,⟨⟨⟨Z181,Z4011,Z181,Z181⟩,(R u85 Z1159 85),Z2022,Z3211⟩,⟨⟨(R u106 Z504 106),Z4090,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1400,(R Z2352 u42 42),Z3439⟩,⟨Z689,Z1583,(R Z2619 u59 59),Z3724⟩,⟨(R u114 Z925 114),Z1811,Z2837,(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3943 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z988 u81 81),(R Z1870 u108 108),(R Z2881 u64 64)⟩,⟨⟨Z336,Z4036,Z336,Z336⟩,Z1219,Z2055,Z3296⟩,⟨⟨Z547,Z4113,Z547,Z547⟩,Z1500,Z2414,Z3528⟩,⟨Z749,Z1646,Z2680,Z3810⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3961 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1915 37),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z440 65),Z4055,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1277 121),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3313⟩,⟨⟨(R Z587 u44 44),Z4148,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1536,(R (R Z2461 u44 44) u64 64),Z3615⟩,⟨Z792,Z1712,(R u101 (R u85 Z2736 85) 101),Z3863⟩⟩,⟨⟨⟨Z152,(R Z3980 u79 79),Z152,Z152⟩,Z1128,(R u101 Z1988 101),(R u121 Z3144 121)⟩,⟨⟨(R u106 Z489 106),Z4074,(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R Z1364 u25 25) u59 59),(R u37 Z2278 37),Z3351⟩,⟨⟨Z619,Z4164,Z619,Z619⟩,Z1558,(R (R u114 Z2589 114) u122 122),Z3661⟩,⟨(R Z825 u79 79),Z1785,Z2803,(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z185,(R Z4018 u20 20),Z185,Z185⟩,(R u85 Z1170 85),Z2029,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z513,Z4095,Z513,Z513⟩,Z1407,Z2383,Z3454⟩,⟨Z695,Z1592,(R Z2641 u123 123),Z3747⟩,⟨Z936,Z1817,Z2841,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3930,(R u65 Z19 65),(R u65 Z19 65)⟩,Z967,(R Z1839 u44 44),Z2852⟩,⟨⟨Z247,(R Z4024 u20 20),Z247,Z247⟩,Z1196,Z2043,Z3252⟩,⟨⟨Z519,Z4100,Z519,Z519⟩,(R u21 Z1461 21),Z2389,Z3495⟩,⟨Z708,Z1608,Z2647,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3948,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1037 u92 92),(R u101 Z1889 101),Z2906⟩,⟨⟨Z400,Z4043,Z400,Z400⟩,Z1225,Z2061,Z3301⟩,⟨⟨(R Z560 u79 79),Z4129,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1512,(R Z2430 u79 79),Z3570⟩,⟨Z781,(R Z1655 u92 92),(R u114 Z2685 114),Z3824⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3967 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1086 21),(R u101 Z1938 101),Z3052⟩,⟨⟨(R u65 Z450 65),Z4061,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1320,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3319⟩,⟨⟨Z592,Z4153,Z592,Z592⟩,Z1542,(R (R Z2484 u108 108) u110 110),Z3620⟩,⟨Z797,(R u106 Z1753 106),Z2767,Z3875⟩⟩,⟨⟨⟨Z173,Z3990,Z173,Z173⟩,(R u21 Z1133 21),(R u101 Z1999 101),Z3193⟩,⟨⟨Z497,Z4079,Z497,Z497⟩,(R (R Z1390 u92 92) u123 123),(R u101 Z2322 101),Z3417⟩,⟨Z654,Z1563,Z2601,Z3670⟩,⟨Z883,Z1798,Z2814,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3935,(R u65 Z27 65),(R u65 Z27 65)⟩,Z971,(R Z1844 u44 44),Z2858⟩,⟨⟨(R Z296 u69 69),(R Z4029 u20 20),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1205 u20 20),Z2048,(R Z3262 u123 123)⟩,⟨⟨Z528,Z4105,Z528,Z528⟩,(R u85 Z1481 85),Z2394,Z3506⟩,⟨(R Z723 u110 110),(R Z1630 u64 64),Z2664,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3954,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1041 u92 92),(R u101 Z1895 101),Z2910⟩,⟨⟨Z405,Z4047,Z405,Z405⟩,Z1230,(R u121 Z2102 121),Z3305⟩,⟨⟨Z565,Z4134,Z565,Z565⟩,Z1516,(R Z2434 u79 79),Z3578⟩,⟨Z785,Z1659,(R u114 Z2689 114),Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3972 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),(R u37 Z1960 37),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z462,Z4065,Z462,Z462⟩,(R (R Z1337 u92 92) u122 122),Z2211,Z3325⟩,⟨⟨(R Z612 u92 92),Z4157,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1546,(R u121 (R u114 Z2516 114) 121),Z3649⟩,⟨Z817,(R u114 (R u106 Z1758 106) 114),(R u114 Z2791 114),Z3884⟩⟩,⟨⟨⟨Z177,Z4003,Z177,Z177⟩,(R u21 Z1144 21),Z2016,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u106 Z501 106),Z4085,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1395,Z2343,Z3434⟩,⟨(R (R Z670 u69 69) u79 79),Z1572,(R (R Z2616 u49 49) u59 59),Z3719⟩,⟨(R u114 Z922 114),Z1808,Z2826,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3939,(R u1 Z36 1),(R u1 Z36 1)⟩,Z981,Z1867,Z2869⟩,⟨⟨(R Z323 u5 5),(R Z4033 u20 20),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1216,Z2052,Z3293⟩,⟨⟨Z541,Z4110,Z541,Z541⟩,(R u85 Z1490 85),Z2409,Z3522⟩,⟨Z746,Z1635,(R u114 Z2677 114),Z3787⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3958,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1062 85),(R u37 Z1907 37),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z417 1),Z4051,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1268 121),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3309⟩,⟨⟨Z570,Z4138,Z570,Z570⟩,Z1530,(R (R Z2458 u44 44) u64 64),Z3602⟩,⟨Z789,(R u101 (R u65 Z1698 65) 101),Z2693,Z3860⟩⟩,⟨⟨⟨Z141,(R Z3977 u79 79),Z141,Z141⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R u121 Z3137 121)⟩,⟨⟨(R Z484 u42 42),Z4070,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1341,(R (R Z2221 u108 108) u123 123),Z3337⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4161,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1554,(R u114 Z2583 114),Z3656⟩,⟨Z821,Z1773,(R u114 Z2796 114),Z3896⟩⟩,⟨⟨⟨Z182,Z4013,Z182,Z182⟩,(R u85 Z1166 85),Z2025,Z3231⟩,⟨⟨(R u106 Z505 106),Z4092,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1401,(R Z2354 u42 42),Z3449⟩,⟨Z690,Z1584,(R (R Z2620 u49 49) u59 59),Z3742⟩,⟨(R u114 Z927 114),Z1813,Z2838,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3944,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1016,(R u37 Z1873 37),(R Z2883 u64 64)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4037,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1220,Z2056,Z3297⟩,⟨⟨Z548,Z4124,Z548,Z548⟩,Z1501,Z2416,Z3545⟩,⟨Z777,Z1647,Z2681,Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3963 u20 20) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1077 21),(R u101 Z1932 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z441 65),Z4056,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1282 u81 81),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3315⟩,⟨⟨(R Z588 u44 44),Z4149,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1537,Z2470,Z3616⟩,⟨Z793,(R (R Z1737 u42 42) u50 50),(R u101 (R u85 Z2742 85) 101),Z3864⟩⟩,⟨⟨⟨Z156,(R Z3981 u20 20),Z156,Z156⟩,Z1129,(R u101 Z1995 101),(R u121 Z3150 121)⟩,⟨⟨Z491,Z4075,Z491,Z491⟩,(R (R Z1365 u25 25) u59 59),(R u37 Z2285 37),Z3352⟩,⟨⟨Z621,Z4165,Z621,Z621⟩,Z1559,(R (R u114 Z2591 114) u122 122),Z3663⟩,⟨(R Z826 u79 79),Z1788,Z2806,Z3901⟩⟩,⟨⟨⟨Z186,(R Z4019 u20 20),Z186,Z186⟩,(R u85 Z1171 85),Z2030,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z515,Z4096,Z515,Z515⟩,Z1410,Z2385,Z3458⟩,⟨Z697,Z1597,(R Z2642 u123 123),Z3749⟩,⟨Z954,Z1818,Z2842,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3931,(R u65 Z21 65),(R u65 Z21 65)⟩,Z968,(R Z1840 u44 44),Z2853⟩,⟨⟨Z284,(R Z4025 u20 20),Z284,Z284⟩,Z1197,Z2044,(R Z3258 u123 123)⟩,⟨⟨Z520,Z4101,Z520,Z520⟩,(R (R Z1470 u25 25) u61 61),Z2390,Z3500⟩,⟨Z709,Z1611,Z2652,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3949,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1038,(R u101 Z1890 101),Z2907⟩,⟨⟨Z402,Z4044,Z402,Z402⟩,Z1226,(R u121 (R u106 Z2093 106) 121),Z3302⟩,⟨⟨(R Z561 u79 79),Z4130,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1513,(R Z2431 u79 79),Z3572⟩,⟨Z782,Z1656,(R u114 Z2686 114),Z3825⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3968 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1102,(R u101 Z1941 101),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z455,Z4062,Z455,Z455⟩,Z1322,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3321⟩,⟨⟨Z593,Z4154,Z593,Z593⟩,Z1543,(R Z2485 u110 110),Z3632⟩,⟨Z814,(R u114 Z1754 114),Z2768,Z3880⟩⟩,⟨⟨⟨Z174,Z3993,Z174,Z174⟩,(R u21 Z1140 21),(R u101 Z2000 101),Z3199⟩,⟨⟨(R u106 Z498 106),Z4080,(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R Z1391 u92 92) u123 123),(R Z2325 u110 110),Z3427⟩,⟨(R (R Z665 u69 69) u79 79),Z1566,Z2604,Z3689⟩,⟨(R (R Z906 u20 20) u50 50),Z1799,Z2815,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,Z1845,Z2859⟩,⟨⟨(R Z298 u69 69),(R Z4030 u20 20),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1213,Z2049,(R Z3263 u123 123)⟩,⟨⟨Z531,Z4107,Z531,Z531⟩,(R u85 Z1482 85),Z2395,Z3517⟩,⟨Z734,(R Z1631 u64 64),(R u114 Z2674 114),Z3763⟩⟩,⟨⟨⟨Z87,Z3955,Z87,Z87⟩,(R u21 Z1044 21),(R u101 Z1898 101),Z2911⟩,⟨⟨Z406,Z4048,Z406,Z406⟩,Z1231,(R u121 Z2106 121),Z3306⟩,⟨⟨Z566,Z4135,Z566,Z566⟩,Z1520,Z2435,Z3579⟩,⟨Z786,(R u37 (R u1 Z1666 1) 37),Z2690,Z3831⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3974 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),(R u37 Z1961 37),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z470,Z4066,Z470,Z470⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2217 u108 108) u123 123),Z3327⟩,⟨⟨(R Z613 u108 108),Z4158,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1547,(R u114 Z2573 114),Z3651⟩,⟨Z818,Z1765,(R u114 Z2792 114),Z3885⟩⟩,⟨⟨⟨Z178,Z4006,Z178,Z178⟩,(R u85 Z1156 85),Z2017,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z502,Z4086,Z502,Z502⟩,Z1397,Z2344,Z3436⟩,⟨Z671,Z1573,(R Z2617 u49 49),Z3721⟩,⟨Z923,Z1809,Z2829,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3940 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,Z982,(R Z1868 u108 108),Z2878⟩,⟨⟨Z332,Z4034,Z332,Z332⟩,Z1217,Z2053,Z3294⟩,⟨⟨Z542,Z4111,Z542,Z542⟩,(R u85 Z1493 85),Z2411,Z3524⟩,⟨Z747,Z1641,Z2678,Z3789⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3959,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),(R u37 Z1910 37),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z434 65),Z4052,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1271 121),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3310⟩,⟨⟨Z577,Z4139,Z577,Z577⟩,Z1532,(R Z2459 u64 64),Z3613⟩,⟨Z790,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z3861⟩⟩,⟨⟨⟨Z146,(R Z3978 u79 79),Z146,Z146⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R u121 Z3138 121)⟩,⟨⟨Z486,Z4072,Z486,Z486⟩,Z1346,(R Z2222 u123 123),Z3339⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4162,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1556,(R u114 Z2586 114),Z3658⟩,⟨Z822,Z1774,(R u114 Z2797 114),(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z183,Z4015,Z183,Z183⟩,(R u85 Z1168 85),Z2026,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z506,Z4093,Z506,Z506⟩,Z1404,(R Z2355 u42 42),Z3451⟩,⟨Z692,Z1586,Z2630,Z3745⟩,⟨(R u114 Z929 114),Z1814,Z2839,(R Z3922 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3945,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1028,(R u37 Z1875 37),(R Z2884 u64 64)⟩,⟨⟨Z353,Z4038,Z353,Z353⟩,Z1221,Z2057,Z3298⟩,⟨⟨Z554,Z4126,Z554,Z554⟩,Z1503,Z2420,Z3546⟩,⟨Z778,Z1648,Z2682,Z3820⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3964 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u65 Z443 65),Z4058,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,Z2170,Z3316⟩,⟨⟨(R Z589 u44 44),Z4150,(R Z589 u44 44),(R Z589 u44 44)⟩,Z1538,Z2471,Z3617⟩,⟨Z794,(R u106 Z1749 106),(R u101 (R u85 Z2745 85) 101),Z3866⟩⟩,⟨⟨⟨Z159,Z3983,Z159,Z159⟩,(R u21 Z1130 21),(R u101 Z1996 101),Z3158⟩,⟨⟨(R u106 Z492 106),Z4076,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1366 u59 59),(R u101 Z2316 101),Z3384⟩,⟨⟨Z622,Z4166,Z622,Z622⟩,Z1560,(R (R u114 Z2592 114) u122 122),Z3665⟩,⟨(R Z827 u79 79),Z1791,Z2811,Z3902⟩⟩,⟨⟨⟨Z187,(R Z4020 u20 20),Z187,Z187⟩,Z1180,Z2031,Z3246⟩,⟨⟨Z516,Z4097,Z516,Z516⟩,Z1413,Z2386,Z3465⟩,⟨Z698,(R Z1600 u79 79),(R Z2644 u123 123),Z3752⟩,⟨Z956,Z1824,Z2849,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3933,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,(R Z1842 u44 44),Z2855⟩,⟨⟨Z287,(R Z4027 u20 20),Z287,Z287⟩,Z1202,Z2045,(R Z3259 u123 123)⟩,⟨⟨Z521,Z4102,Z521,Z521⟩,(R u85 Z1475 85),Z2391,Z3501⟩,⟨(R Z720 u110 110),(R Z1628 u64 64),Z2653,Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3951,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1039 u92 92),(R u101 Z1891 101),Z2908⟩,⟨⟨Z403,Z4045,Z403,Z403⟩,Z1227,(R u121 (R u106 Z2096 106) 121),Z3303⟩,⟨⟨(R Z563 u79 79),Z4131,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1514,(R Z2432 u79 79),Z3575⟩,⟨Z783,(R Z1657 u92 92),(R u114 Z2687 114),Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3969 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),(R Z1957 u110 110),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z459,Z4063,Z459,Z459⟩,Z1331,(R (R Z2195 u44 44) u59 59),Z3322⟩,⟨⟨Z596,Z4155,Z596,Z596⟩,Z1544,(R Z2486 u108 108),Z3635⟩,⟨Z815,(R u114 (R u106 Z1755 106) 114),(R Z2776 u50 50),Z3881⟩⟩,⟨⟨⟨Z175,Z3997,Z175,Z175⟩,(R u21 Z1142 21),Z2009,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z499,Z4083,Z499,Z499⟩,(R (R Z1392 u92 92) u123 123),Z2332,Z3432⟩,⟨(R (R Z666 u69 69) u79 79),Z1569,Z2613,Z3716⟩,⟨(R (R Z907 u20 20) u50 50),Z1800,Z2823,Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3937,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z979,(R Z1865 u108 108),Z2862⟩,⟨⟨Z305,(R Z4031 u20 20),Z305,Z305⟩,Z1214,Z2050,Z3291⟩,⟨⟨Z532,Z4108,Z532,Z532⟩,(R u85 Z1487 85),Z2401,Z3519⟩,⟨Z736,(R Z1632 u64 64),(R u114 Z2675 114),Z3764⟩⟩,⟨⟨⟨Z88,Z3956,Z88,Z88⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z408 1),Z4049,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1232,(R u121 Z2109 121),Z3307⟩,⟨⟨Z567,Z4136,Z567,Z567⟩,Z1525,Z2437,Z3586⟩,⟨Z787,(R u37 (R u1 Z1672 1) 37),Z2691,Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3975 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),(R u37 Z1969 37),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z471,Z4067,Z471,Z471⟩,(R Z1339 u122 122),(R (R Z2219 u108 108) u123 123),Z3328⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4159,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1550,(R u114 Z2579 114),Z3652⟩,⟨Z819,Z1770,Z2793,Z3886⟩⟩,⟨⟨⟨Z179,Z4009,Z179,Z179⟩,(R u85 Z1157 85),Z2019,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u106 Z503 106),Z4089,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1398,Z2345,Z3437⟩,⟨Z684,Z1580,(R (R Z2618 u49 49) u59 59),Z3722⟩,⟨(R u114 Z924 114),Z1810,Z2832,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3941,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z985 u81 81),(R Z1869 u108 108),(R Z2880 u64 64)⟩,⟨⟨Z333,Z4035,Z333,Z333⟩,Z1218,Z2054,Z3295⟩,⟨⟨Z546,Z4112,Z546,Z546⟩,Z1496,Z2413,Z3525⟩,⟨Z748,Z1642,Z2679,Z3791⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3960,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1068 85),(R u37 Z1913 37),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z437 65),Z4053,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1274 121),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3312⟩,⟨⟨Z579,Z4140,Z579,Z579⟩,Z1533,(R (R Z2460 u44 44) u64 64),Z3614⟩,⟨Z791,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3862⟩⟩,⟨⟨⟨Z150,(R Z3979 u79 79),Z150,Z150⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R u121 Z3143 121)⟩,⟨⟨Z488,Z4073,Z488,Z488⟩,(R (R Z1363 u25 25) u59 59),Z2276,Z3341⟩,⟨⟨Z618,Z4163,Z618,Z618⟩,Z1557,(R (R u114 Z2588 114) u122 122),Z3660⟩,⟨Z823,Z1782,(R u114 Z2798 114),Z3898⟩⟩,⟨⟨⟨Z184,(R Z4017 u20 20),Z184,Z184⟩,(R u85 Z1169 85),Z2028,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z512,Z4094,Z512,Z512⟩,Z1406,Z2382,Z3452⟩,⟨Z694,Z1588,Z2639,Z3746⟩,⟨(R Z930 u81 81),Z1815,Z2840,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3946,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1034,(R u37 Z1879 37),(R Z2885 u64 64)⟩,⟨⟨Z359,Z4040,Z359,Z359⟩,Z1222,Z2058,Z3299⟩,⟨⟨Z558,Z4127,Z558,Z558⟩,Z1504,Z2425,Z3564⟩,⟨Z779,(R Z1653 u92 92),Z2683,Z3821⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3965 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1080 21),(R u101 Z1935 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u65 Z447 65),Z4059,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1309 u25 25),Z2188,Z3317⟩,⟨⟨(R Z590 u44 44),Z4151,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1539,(R (R Z2482 u108 108) u110 110),Z3618⟩,⟨Z795,(R u114 Z1750 114),(R u101 (R u85 Z2746 85) 101),Z3868⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3985,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1131 21),(R u101 Z1997 101),Z3178⟩,⟨⟨(R u106 Z495 106),Z4077,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1384,(R u101 Z2317 101),Z3388⟩,⟨⟨(R Z644 u5 5),Z4167,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1561,(R (R u114 Z2593 114) u122 122),Z3666⟩,⟨(R u21 (R u1 Z836 1) 21),Z1796,Z2812,Z3903⟩⟩,⟨⟨⟨Z189,(R Z4021 u20 20),Z189,Z189⟩,Z1182,Z2034,Z3247⟩,⟨⟨Z517,Z4098,Z517,Z517⟩,(R Z1415 u20 20),Z2387,Z3467⟩,⟨Z700,(R Z1603 u79 79),(R Z2645 u123 123),Z3753⟩,⟨(R Z957 u20 20),Z1825,Z2850,Z3927⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
