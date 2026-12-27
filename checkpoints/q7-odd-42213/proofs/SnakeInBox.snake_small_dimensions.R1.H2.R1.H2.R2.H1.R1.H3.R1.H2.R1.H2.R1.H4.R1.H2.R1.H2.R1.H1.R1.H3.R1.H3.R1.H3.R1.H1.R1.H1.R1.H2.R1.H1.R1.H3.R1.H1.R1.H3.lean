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
private def s2721374 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13423370312) (lf 57349) (lf 57349)) (lf 1433773) (lf 100949364644900102929432590) (lf 141303956250817)) (node (node (lf 95118293082253) (lf 16913358972) (lf 95118293082253) (lf 95118293082253)) (lf 103915996995733) (lf 14967070875) (lf 3342663)) (node (lf 100615582834835) (lf 139101174472861) (lf 62129454243913) (lf 3441023)) (node (lf 999903581216882830) (lf 56630687899719) (lf 141303419347121) (lf 15435874339))) (node (node (node (lf 13221568645) (lf 16913031292) (lf 13221568645) (lf 13221568645)) (lf 8707709976289488437388) (lf 62128917192781) (lf 3514795)) (node (lf 114908697043081) (lf 105015642742935) (lf 12913288357382577635406) (lf 3359063)) (node (lf 10330320810210796666888) (lf 12953575611) (lf 1117024664621465800) (lf 126453501706256)) (node (lf 10805780625) (lf 127008023044231) (lf 827445) (lf 1376363))) (node (node (node (lf 10134610055) (lf 14362173526) (lf 10134610055) (lf 10134610055)) (lf 16040583343) (lf 123709085556881) (lf 3522845)) (node (lf 15944596496403) (lf 1531963) (lf 9371954918371161194702) (lf 3391845)) (node (lf 51129505521685) (lf 1581121) (lf 1957999) (lf 123155503644696)) (node (lf 94569275629700) (lf 1044949476249731208) (lf 1153060609606910140) (lf 131953475846196))) (node (node (node (lf 92919001325703) (lf 1925220) (lf 92919001325703) (lf 92919001325703)) (lf 106114751766697) (lf 1605780) (lf 3522869)) (node (lf 10268876933) (lf 68723839311925) (lf 61029808136231) (lf 3506545)) (node (lf 846763051944411276) (lf 565315) (lf 140203773452463) (lf 117658213859356)) (node (lf 819750800968704134) (lf 7315628109) (lf 141304359002361) (lf 138550679928886)))) (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 14027448463) (lf 9482770504547611443392)) (node (node (lf 918828892453707908) (lf 138554572243056) (lf 918828892453707908) (lf 918828892453707908)) (lf 103366241173652) (lf 68725987057741) (lf 3457353)) (node (lf 14429659287) (lf 139100905906333) (lf 66527500738633) (lf 83572547584016)) (node (lf 53328528777241) (lf 56630687883271) (lf 2056419) (lf 16912449571))) (node (node (node (lf 13221666949) (lf 123158724870216) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 62127843385361) (lf 3211529)) (node (lf 7674638247921714299016) (lf 104465886920854) (lf 123710025162959) (lf 3539287)) (node (lf 10330428900450345582600) (lf 140200686117047) (lf 1958123) (lf 136349106503696)) (node (lf 15100813457) (lf 8486466157489704943750) (lf 17181909224) (lf 16912810108))) (node (node (node (lf 13356032135) (lf 138552827412566) (lf 13356032135) (lf 13356032135)) (lf 35737416622097) (lf 132505178546321) (lf 3309863)) (node (lf 29138736029701) (lf 12685107379) (lf 1585320401457250336) (lf 3457383)) (node (lf 85837127663781805736280084) (lf 11806208974138999439392) (lf 69826572574799) (lf 15771828248)) (node (lf 56628540137479) (lf 1695949) (lf 2089087) (lf 105565330604086))) (node (node (node (lf 92918464454789) (lf 17046683748) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607917) (lf 188022797295638) (lf 3506487)) (node (lf 12147990677) (lf 95509714816837451367415836) (lf 13208364209916567142438) (lf 3424633)) (node (lf 14966595739) (lf 1728707) (lf 9372026984762365821102) (lf 10469859356)) (node (lf 128104447402149) (lf 14027432077) (lf 141304358969585) (lf 109964048269376)))) (node (node (node (node (lf 1089541) (lf 15436636262) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 16040714383) (lf 3195139)) (node (node (lf 11745239183) (lf 139654889193596) (lf 11745239183) (lf 11745239183)) (lf 1499191) (lf 1826911) (lf 3195211)) (node (lf 12282159251) (lf 35738356244535) (lf 132506789404841) (lf 100065222246416)) (node (lf 35736342700049) (lf 118211393167559) (lf 1859763) (lf 12886278208))) (node (node (node (lf 2617319431) (lf 15772221512) (lf 2617319431) (lf 2617319431)) (lf 7449468943) (lf 114912858284177) (lf 3277077)) (node (lf 1543675923) (lf 66524279136309) (lf 17114603743) (lf 3318163)) (node (lf 84122707067016) (lf 12819325111) (lf 68727060930661) (lf 11275534360)) (node (lf 123708011454617) (lf 12101532530700077023300) (lf 17114833147) (lf 12080144436))) (node (node (node (lf 13745036271621) (lf 15033262176) (lf 13745036271621) (lf 13745036271621)) (lf 62126769446929) (lf 1728659) (lf 3244331)) (node (lf 10268876947) (lf 16845856923) (lf 123709957996704) (lf 3244399)) (node (lf 103914386186381) (lf 141300197728417) (lf 110621361578709332567638062) (lf 139648178307096)) (node (lf 96218610196615) (lf 1794255) (lf 210015244501054) (lf 117659958689846))) (node (node (node (lf 92919001391241) (lf 136354877866086) (lf 92919001391241) (lf 92919001391241)) (lf 8855301943827497320592) (lf 122060220809414) (lf 3375425)) (node (lf 30238247673875) (lf 103916399665309) (lf 1044962122311188646) (lf 3539321)) (node (lf 10403111055) (lf 55530236715013) (lf 13577312605488510992464) (lf 138548935098396)) (node (lf 128104447385737) (lf 1695823) (lf 141304358904001) (lf 126456722931776)))) (node (node (node (node (lf 4630683653) (lf 16107724912) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 62127843434569) (lf 3293443)) (node (lf 44533509398537) (lf 1396149973103861798) (lf 69825498701911) (lf 3342667)) (node (lf 14429642887) (lf 69823350956079) (lf 136905372803273) (lf 109960827043856)) (node (lf 10805813401) (lf 127007083520135) (lf 991333) (lf 14362673238))) (node (node (node (lf 9597689991) (lf 139651399532616) (lf 9597689991) (lf 9597689991)) (lf 16040468655) (lf 123709085556937) (lf 3473689)) (node (lf 12013707411) (lf 35737953542169) (lf 140202699579599) (lf 3490145)) (node (lf 12550643867) (lf 140200551833775) (lf 139104396091565) (lf 10201096216)) (node (lf 1351717) (lf 12101532530700077006856) (lf 17114816699) (lf 123157382692916))) (node (node (node (lf 9739988966106397196292) (lf 138553498501216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 132503030849705) (lf 1720516) (lf 3178801)) (node (lf 86321931657349) (lf 35738222026781) (lf 140752589553824) (lf 3408241)) (node (lf 6936696433977169445004) (lf 9445602264933595480224) (lf 132507192058031) (lf 105563585773596)) (node (lf 127004935774343) (lf 1679437) (lf 1153061709118554302) (lf 12214689846))) (node (node (node (lf 7379382255801213173892) (lf 16108052592) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12550856883) (lf 999917328870719638) (lf 3522881)) (node (lf 47832447000599) (lf 106115557138589) (lf 62129454243941) (lf 3416479)) (node (lf 999887088542466190) (lf 918844288368394372) (lf 13577312604388730732592) (lf 12214255651)) (node (lf 1044931881915957384) (lf 6375989319) (lf 141304224686305) (lf 136352327729216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925293) (lf 14027448519) (lf 141303956119745)) (node (node (lf 112710479126669) (lf 17046683755) (lf 112710479126669) (lf 112710479126669)) (lf 99517816152213) (lf 1126021967331868826) (lf 3375433)) (node (lf 118207768879251) (lf 103915996946589) (lf 66527500755017) (lf 3473791)) (node (lf 1318945) (lf 47833655336967) (lf 9445818464107210014896) (lf 1925155))) (node (node (node (lf 11074117765) (lf 17046683715) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 53331750395921) (lf 3547567)) (node (lf 114910844559501) (lf 104465887019174) (lf 123710025195735) (lf 3424599)) (node (lf 10330428900450345598996) (lf 140200686117051) (lf 893035) (lf 9664552976)) (node (lf 12953329817) (lf 8486466157489772093634) (lf 2039929) (lf 1925288))) (node (node (node (lf 13355835527) (lf 15772336214) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 132505178579089) (lf 3178789)) (node (lf 29138736029715) (lf 4228358203) (lf 1843297) (lf 3506533)) (node (lf 33537050976269) (lf 11806208975238779568160) (lf 69826572574823) (lf 10201366552)) (node (lf 98967590576260) (lf 647245) (lf 140754468946108) (lf 136351522422836))) (node (node (node (lf 110511187370119) (lf 16107044964) (lf 110511187370119) (lf 110511187370119)) (lf 97318390276241) (lf 1761367) (lf 3359031)) (node (lf 12147957909) (lf 35738221912093) (lf 1612349146718330950) (lf 3539313)) (node (lf 846764701413179532) (lf 581699) (lf 131407143362735) (lf 123155772080156)) (node (lf 1035923583082487942) (lf 100344827939109294114897932) (lf 141304359002353) (lf 139650191573046)))) (node (node (node (node (lf 1597575) (lf 819267) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 14966972615) (lf 9482761497348356702400)) (node (node (lf 1171471) (lf 139654083887216) (lf 1171471) (lf 1171471)) (lf 99517749035156) (lf 53332555702301) (lf 3490121)) (node (lf 100615582834823) (lf 7084401006900703232156) (lf 66528037642313) (lf 85771570872336)) (node (lf 35736342732817) (lf 98530627489893313900199942) (lf 2056403) (lf 17046683683))) (node (node (node (lf 13221798021) (lf 13422592072) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 62128917192721) (lf 3326217)) (node (lf 7674638256168252850316) (lf 855784546461073558) (lf 140202833862871) (lf 3277149)) (node (lf 720660063086346376) (lf 12953575599) (lf 1925347) (lf 138548129792016)) (node (lf 15101075617) (lf 1646665) (lf 2097401) (lf 17047027838))) (node (node (node (lf 7305658333200028598407) (lf 139652339056726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446959) (lf 8855446076609906966728) (lf 3326247)) (node (lf 10182836931262867980292) (lf 16845873339) (lf 1585320401323032608) (lf 3506535)) (node (lf 85837127663781805736230924) (lf 106115691421873) (lf 69826572574767) (lf 131951596797976)) (node (lf 10846928735012479320070) (lf 1679555) (lf 69826438225983) (lf 12214362166))) (node (node (node (lf 92919001325701) (lf 15435915366) (lf 92919001325701) (lf 92919001325701)) (lf 106114751733905) (lf 188022327394326) (lf 3522871)) (node (lf 12147925125) (lf 106115557187765) (lf 131407277777063) (lf 3449251)) (node (lf 12819112087) (lf 1859779) (lf 1974385) (lf 15771861020)) (node (lf 128104447402121) (lf 15906480325) (lf 141304358969569) (lf 117660629778496)))) (node (node (node (node (lf 1409359877) (lf 1597547) (lf 1409359877) (lf 1409359877)) (lf 12685025453) (lf 8781650092566125265038) (lf 3227907)) (node (lf 13892722831) (lf 34638441930791) (lf 53332690034775) (lf 3244363)) (node (lf 14429642899) (lf 69823350956091) (lf 136904835915977) (lf 105562780467216)) (node (lf 53328528744465) (lf 127007486189767) (lf 1728691) (lf 1376323))) (node (node (node (lf 2617434119) (lf 131954818023496) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 132506252353743) (lf 3375385)) (node (lf 1812127763) (lf 35737953558553) (lf 140202699612375) (lf 3375457)) (node (lf 87971199107208) (lf 140200551866551) (lf 62129722662989) (lf 98966247473176)) (node (lf 123708011454609) (lf 12101424440460528091144) (lf 16980599003) (lf 13087703092))) (node (node (node (lf 40133315338245) (lf 15772418144) (lf 40133315338245) (lf 40133315338245)) (lf 11216124826914795126800) (lf 14698602707) (lf 3260715)) (node (lf 99516339626131) (lf 9224227824150620029082) (lf 140752589668512) (lf 3285391)) (node (lf 88521223348365) (lf 869299194305052832) (lf 110621361574202983892762670) (lf 11275567132)) (node (lf 127005338443943) (lf 1925327) (lf 1720444884026638398) (lf 123157516910646))) (node (node (node (lf 110511187435657) (lf 138553901154406) (lf 110511187435657) (lf 110511187435657)) (lf 12282405043) (lf 122060220809366) (lf 3440961)) (node (lf 47830433718291) (lf 139100906021045) (lf 1071984270166769830) (lf 3187075)) (node (lf 12819062935) (lf 13758963909) (lf 13577312605488510992432) (lf 139648446742556)) (node (lf 792726454291169416) (lf 5436465223) (lf 141304224751857) (lf 12885778496)))) (node (node (node (node (lf 9463472261) (lf 16643981379) (lf 9463472261) (lf 9463472261)) (lf 12684992653) (lf 62128917192783) (lf 3326211)) (node (lf 82209907356971112272592904) (lf 1396149973103861782) (lf 69825498701903) (lf 3490125)) (node (lf 14429905047) (lf 69823216705591) (lf 136905372803241) (lf 117657408552976)) (node (lf 10805813393) (lf 127008023109831) (lf 991285) (lf 15033761888))) (node (node (node (lf 10134560903) (lf 123159664394326) (lf 10134560903) (lf 10134560903)) (lf 12819226791) (lf 132505178579145) (lf 3490073)) (node (lf 14161191059) (lf 66524816023605) (lf 14967038159) (lf 3514795)) (node (lf 14698127515) (lf 17114325175) (lf 132507057627309) (lf 13087473688)) (node (lf 10773132750418740527108) (lf 128106595147913) (lf 2072701) (lf 12080414772))) (node (node (node (lf 9740205138888510980100) (lf 139653010145376) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 106114751783057) (lf 1720468) (lf 3211569)) (node (lf 99516339658901) (lf 68723839311931) (lf 128658297348290) (lf 3441009)) (node (lf 720662262378037388) (lf 1153027620231053472) (lf 140203907735759) (lf 10469531676)) (node (lf 127005875364007) (lf 6241787981) (lf 1153061709118423230) (lf 15772074038))) (node (node (node (lf 9887797121270329483268) (lf 16643981419) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12282388627) (lf 1794139) (lf 3547567)) (node (lf 47832446984211) (lf 139101174472885) (lf 66527500755045) (lf 3359103)) (node (lf 999903581619568790) (lf 1630279) (lf 132507192107217) (lf 12885426211)) (node (lf 1044931881915941000) (lf 7449731143) (lf 141304224686273) (lf 138551351017536))))) (node (node (node (node (node (lf 1106053) (lf 14362894422) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 14966989007) (lf 9482770506747171700960)) (node (node (lf 918828891648401540) (lf 17047576702) (lf 918828891648401540) (lf 918828891648401540)) (lf 103915996881045) (lf 68725987057755) (lf 3408201)) (node (lf 10268893319) (lf 139100905971885) (lf 66528037642341) (lf 3506559)) (node (lf 18143888220177) (lf 56629748359175) (lf 9445818464106941382832) (lf 16107044899))) (node (node (node (lf 13221601413) (lf 17047249022) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 62128917192777) (lf 3383707)) (node (lf 6493974569610265067656) (lf 104465887019158) (lf 140202833862875) (lf 3473751)) (node (lf 10330428896601853558792) (lf 106115691372719) (lf 909419) (lf 15771762704)) (node (lf 15100813465) (lf 7896134315035445444742) (lf 206716307046456) (lf 16107503728))) (node (node (node (lf 11208417415) (lf 131955757547606) (lf 11208417415) (lf 11208417415)) (lf 8781505959783715618958) (lf 132506252353737) (lf 3211559)) (node (lf 15944596496389) (lf 4228341787) (lf 53332690051153) (lf 3359079)) (node (lf 51131384569877) (lf 11806208975238779502624) (lf 62129856897103) (lf 126454038577176)) (node (lf 1368103) (lf 745549) (lf 139105000063164) (lf 138550545711156))) (node (node (node (lf 110512261111943) (lf 16643981412) (lf 110512261111943) (lf 110512261111943)) (lf 132503030833321) (lf 52232641372183) (lf 3424567)) (node (lf 99516339626117) (lf 68723839311917) (lf 1612349146718330918) (lf 3252619)) (node (lf 10805797007) (lf 1614019) (lf 140203773255855) (lf 10469802012)) (node (lf 1035927981531652230) (lf 14027432133) (lf 141304359002337) (lf 12885450816)))) (node (node (node (node (lf 1597587) (lf 1597540) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 13893165199) (lf 3162371)) (node (node (lf 9731956871) (lf 138555109113976) (lf 9731956871) (lf 9731956871)) (lf 846776247694688404) (lf 68725987057693) (lf 3539273)) (node (lf 118207768879239) (lf 9298023808194401632412) (lf 136905372803303) (lf 11275468816)) (node (lf 53328528777233) (lf 98531217785703672605851654) (lf 2056371) (lf 12080971828))) (node (node (node (lf 7231862348606289805445) (lf 126457259802696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 101553901283135817486237712) (lf 3293453)) (node (lf 7674638256168252850312) (lf 35737953558581) (lf 15101321431) (lf 3211615)) (node (lf 720660063086346376) (lf 140200686117039) (lf 2056427) (lf 139647641436176)) (node (lf 88521223381137) (lf 44535120453641) (lf 2040040) (lf 100067638165556))) (node (node (node (lf 1122313) (lf 15033204832) (lf 1122313) (lf 1122313)) (lf 35737416605713) (lf 1761491) (lf 3162411)) (node (lf 86321931657363) (lf 12819325083) (lf 141302345490593) (lf 3539303)) (node (lf 86322065875085) (lf 106115557105825) (lf 69826438291503) (lf 136349643374616)) (node (lf 10847144907794593103878) (lf 1794253) (lf 210015244632158) (lf 13087719478))) (node (node (node (lf 110511187370117) (lf 15772467302) (lf 110511187370117) (lf 110511187370117)) (lf 132504104607913) (lf 1540282755446259734) (lf 3277117)) (node (lf 6641530511650192507012) (lf 106115557187741) (lf 1071984270166999238) (lf 3473785)) (node (lf 14966595735) (lf 1613893) (lf 62129856913489) (lf 131951865233436)) (node (lf 97318121808009) (lf 13758931085) (lf 141304358969537) (lf 123158187999296)))) (node (node (node (node (lf 2483101701) (lf 1925315) (lf 2483101701) (lf 2483101701)) (lf 15906250925) (lf 1712209) (lf 3252619)) (node (lf 11745222791) (lf 34638441930775) (lf 69825498701915) (lf 3260747)) (node (lf 118209782145171) (lf 35738356211759) (lf 136904835915945) (lf 9664225296)) (node (lf 53330676293657) (lf 113812943986823) (lf 137454121795762) (lf 1597608))) (node (node (node (lf 4764917767) (lf 136352864600136) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 123709085573265) (lf 3408153)) (node (lf 10134659219) (lf 66524816023607) (lf 14967070935) (lf 3440993)) (node (lf 87971199090824) (lf 17114325179) (lf 62129722662957) (lf 100065759117336)) (node (lf 303139) (lf 12101532526851584983048) (lf 16980598971) (lf 109963242962996))) (node (node (node (lf 40133852209157) (lf 131956428636256) (lf 40133852209157) (lf 40133852209157)) (lf 106114751783081) (lf 14430134419) (lf 3309867)) (node (lf 10537312403) (lf 1548349) (lf 1153045214564843680) (lf 3342703)) (node (lf 103914654638229) (lf 1153027620231151792) (lf 140203907735783) (lf 98966515908636)) (node (lf 100616656707719) (lf 1794243) (lf 141304358756543) (lf 12214632502))) (node (node (node (lf 110512261177481) (lf 139653412798566) (lf 110512261177481) (lf 110512261177481)) (lf 12550840499) (lf 118211594469526) (lf 3473729)) (node (lf 30238247673863) (lf 139100906021021) (lf 1071983720075411622) (lf 3219847)) (node (lf 14966513807) (lf 13490495621) (lf 13577312605488510795824) (lf 1376291)) (node (lf 1044931881915957412) (lf 6376005711) (lf 141304224751841) (lf 15772155968)))) (node (node (node (node (lf 10000343173) (lf 16644595832) (lf 10000343173) (lf 10000343173)) (lf 15906349229) (lf 53331750395977) (lf 3350935)) (node (lf 82209907429036952849072136) (lf 1396146674501730326) (lf 69825364451415) (lf 3359055)) (node (lf 118209782145159) (lf 69823216672815) (lf 132506789159081) (lf 123154966773776)) (node (lf 12953329821) (lf 118211393151111) (lf 1024101) (lf 1376356))) (node (node (node (lf 11208302727) (lf 14362116182) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 114912724066449) (lf 3522841)) (node (lf 7748434236364146507923) (lf 66524279119897) (lf 17114587351) (lf 3539297)) (node (lf 981886983818403986) (lf 17114325167) (lf 139104127393965) (lf 109961363914776)) (node (lf 99517413531813) (lf 1044945627757707400) (lf 1711436585126035516) (lf 126455917625396))) (node (node (node (lf 84122371432583) (lf 15435874404) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607919) (lf 14094467220) (lf 3326257)) (node (lf 10537345173) (lf 35738221977645) (lf 13134568226422339960868) (lf 3457393)) (node (lf 846764701413228692) (lf 1153027620096835744) (lf 140203907735727) (lf 13087506460)) (node (lf 127005338427527) (lf 5436448781) (lf 1153061708313116862) (lf 131953610063926))) (node (node (node (lf 86321394720901) (lf 16644923512) (lf 86321394720901) (lf 86321394720901)) (lf 1482805) (lf 6376104027) (lf 3227975)) (node (lf 47832446984199) (lf 106115557073053) (lf 57731273498697) (lf 3383707)) (node (lf 999903581619568782) (lf 47834058006599) (lf 141303419347177) (lf 1597475)) (node (lf 385069) (lf 5302181903) (lf 141304224555201) (lf 139650862661696))))) (node (node (node (node (node (lf 1597573) (lf 15033172035) (lf 1597573) (lf 1597573)) (lf 128655344124076) (lf 16040730831) (lf 9482770506746634698944)) (node (node (lf 918828892453732493) (lf 136355548954736) (lf 918828892453732493) (lf 918828892453732493)) (lf 103366241173668) (lf 53332555816989) (lf 3424585)) (node (lf 12282175639) (lf 139100905971869) (lf 62129454227529) (lf 3539327)) (node (lf 35736342732825) (lf 56630687948871) (lf 9445818463007429755056) (lf 16643981347))) (node (node (node (lf 11074183301) (lf 117661166649416) (lf 11074183301) (lf 11074183301)) (lf 4228259887) (lf 53331750363153) (lf 3178761)) (node (lf 7674566190327676371080) (lf 100617260679318) (lf 15101321435) (lf 3490135)) (node (lf 10330428900450345598984) (lf 12953575607) (lf 1941739) (lf 131951059927056)) (node (lf 12953329809) (lf 8486430125394151096454) (lf 17181909224) (lf 16644374648))) (node (node (node (lf 13355901063) (lf 136353804124246) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 123709085524113) (lf 3227943)) (node (lf 29139004497941) (lf 12819341499) (lf 1585320401457348640) (lf 3424615)) (node (lf 85835946946058649289785356) (lf 11806208975238511067168) (lf 62129856897071) (lf 10201423896)) (node (lf 56628540203047) (lf 12175328519692063703106) (lf 140754468831420) (lf 139650057355316))) (node (node (node (lf 84122371432581) (lf 16912449636) (lf 84122371432581) (lf 84122371432581)) (lf 106114751766673) (lf 188022797295686) (lf 3473719)) (node (lf 10537312389) (lf 68723839311901) (lf 1612345848116068390) (lf 3375481)) (node (lf 12819112091) (lf 1630403) (lf 8855513644349823500462) (lf 126454307012636)) (node (lf 92919941079177) (lf 15906513101) (lf 141304359002305) (lf 13087801408)))) (node (node (node (node (lf 106662426886276) (lf 15435874371) (lf 106662426886276) (lf 106662426886276)) (lf 7315267629) (lf 16040845519) (lf 3187075)) (node (node (lf 113809185431687) (lf 139654620758136) (lf 113809185431687) (lf 113809185431687)) (lf 103366241058964) (lf 12839492372788972978204) (lf 3162443)) (node (lf 118209782161559) (lf 1564735) (lf 132506789404873) (lf 98965710602256)) (node (lf 53330676293661) (lf 98531217821735768159698950) (lf 1859795) (lf 12215189558))) (node (node (node (lf 1105927) (lf 13422649416) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 123709085573321) (lf 3522833)) (node (lf 7674638256168252833928) (lf 31339772813337) (lf 15101321423) (lf 3293535)) (node (lf 87971199107220) (lf 17114341567) (lf 1941613) (lf 85772107743256)) (node (lf 106113677893777) (lf 57729796874249) (lf 17181909224) (lf 105565196386356))) (node (node (node (lf 40133852209159) (lf 126458870415456) (lf 40133852209159) (lf 40133852209159)) (lf 62126769446957) (lf 1794259) (lf 3195179)) (node (lf 99516071190675) (lf 16845889723) (lf 140752589668560) (lf 3211631)) (node (lf 103914386186389) (lf 141300197728433) (lf 110620845065368920025317422) (lf 138548666662936)) (node (lf 100617059377319) (lf 1695939) (lf 210015244632126) (lf 109963377180726))) (node (node (node (lf 110512261111941) (lf 131956831289446) (lf 110512261111941) (lf 110512261111941)) (lf 132503030800529) (lf 1540282755446259734) (lf 3350935)) (node (lf 1237015) (lf 139101174472891) (lf 1071984270166999206) (lf 3506553)) (node (lf 14966841505) (lf 55530505183301) (lf 62129856716849) (lf 136349911810076)) (node (lf 128104984289445) (lf 15906480269) (lf 141304358904033) (lf 12885721152)))) (node (node (node (node (lf 1409392645) (lf 16107044931) (lf 1409392645) (lf 1409392645)) (lf 12684992677) (lf 53331750412361) (lf 3260675)) (node (lf 13892706439) (lf 34638307581975) (lf 53332690001999) (lf 3293515)) (node (lf 12282159239) (lf 69823350956087) (lf 128108608430249) (lf 13087408144)) (node (lf 53330676293649) (lf 118210990497927) (lf 1024121) (lf 13423149128))) (node (node (node (lf 4765048839) (lf 138551887888456) (lf 4765048839) (lf 4765048839)) (lf 11879702671) (lf 132505178595473) (lf 3424537)) (node (lf 10403094675) (lf 66524279136281) (lf 17114587355) (lf 3473761)) (node (lf 10537361555) (lf 12819292335) (lf 139104396091597) (lf 105563317338136)) (node (lf 319523) (lf 12101532530700077023240) (lf 17114816731) (lf 117659824472116))) (node (node (node (lf 40133852274697) (lf 136354475212896) (lf 40133852274697) (lf 40133852274697)) (lf 97318524493969) (lf 14161584277) (lf 3326251)) (node (lf 12147925139) (lf 35738222026805) (lf 1153045214564843680) (lf 3375473)) (node (lf 103914386137229) (lf 1153027620231151776) (lf 132507192058063) (lf 100066027552796)) (node (lf 127005875314855) (lf 1053962173398220994) (lf 1153061709118554334) (lf 126456051843126))) (node (node (node (lf 110512261243017) (lf 16107044971) (lf 110512261243017) (lf 110512261243017)) (lf 12148170899) (lf 122060220711062) (lf 3506497)) (node (lf 47830433718279) (lf 106115557138605) (lf 1908841) (lf 3391869)) (node (lf 855771900466610318) (lf 13758931077) (lf 13577312605488242360368) (lf 12080021539)) (node (lf 1044928033423917192) (lf 7449747535) (lf 141304224751809) (lf 131954281152576)))) (node (node (node (node (lf 11074084997) (lf 16912449603) (lf 11074084997) (lf 11074084997)) (lf 15906218125) (lf 62127843418185) (lf 3449251)) (node (lf 97316510998665) (lf 11437260579666835849238) (lf 69825364418639) (lf 3178833)) (node (lf 1253401) (lf 106115691405495) (lf 136904835670185) (lf 9664495632)) (node (lf 15100813469) (lf 127007486173319) (lf 1024053) (lf 15436415078))) (node (node (node (lf 13355786375) (lf 126458199326806) (lf 13355786375) (lf 13355786375)) (lf 12819226767) (lf 132506252353741) (lf 3391773)) (node (lf 1220629) (lf 66524816023577) (lf 17114587343) (lf 3375461)) (node (lf 1286173) (lf 9371810785588751548590) (lf 1080994218401956012) (lf 117657945423896)) (node (lf 99517145063557) (lf 1044949476249747592) (lf 140754468946156) (lf 12080472116))) (node (node (node (lf 92918464454791) (lf 876644) (lf 92918464454791) (lf 92918464454791)) (lf 132503030849681) (lf 14094467220) (lf 3391797)) (node (lf 99516071190661) (lf 35738221977629) (lf 1892455) (lf 3482023)) (node (lf 846764701413228684) (lf 1597507) (lf 140203773452495) (lf 109961632350236)) (node (lf 127005875298439) (lf 6241755205) (lf 1148555359906676926) (lf 136351656640566))) (node (node (node (lf 95117487743109) (lf 16912449643) (lf 95117487743109) (lf 95117487743109)) (lf 11363464596172608667668) (lf 16846151899) (lf 3293511)) (node (lf 10268893331) (lf 139101174472877) (lf 66528037642343) (lf 3408255)) (node (lf 999903581619536014) (lf 56630151028807) (lf 141303419347153) (lf 819235)) (node (lf 10994736881380318609442) (lf 7449862223) (lf 141303956250849) (lf 13422362691))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x119a449c38108cd 0x171244ac387092e 0x1bac35a489785aa 0x9cc15248998c6e) (w 0x3940df828e9137 0xc8c196820681cb 0x5fc02384128647 0x227611a8239095e)) (q (w 0x11b2360c6f90d81 0x49c31986250d42 0x228625c8470913f 0x1a0c451c6fd0d41) (w 0x229e37e8662914b 0x22a6091829b0c66 0x13ba37bc6f90ded 0x3e409148ab8b22))) (q (q (w 0x22be2a185ce915b 0xfac14681bd0a7d 0xde222bc59308ae 0x113c22c845b0052) (w 0x22ce45186329163 0x1c042e848b588d2 0x116a30fc6a30c3e 0x16fa45bc5bf0b16)) (q (w 0x42423948b98b62 0x22f637e86fa9177 0x22fe07f8105001d 0x2306254839108ed) (w 0x230e075837508b9 0x1fb2462c5e11171 0x1fea463c5f70bea 0x232646388590c06)))) (q (q (q (w 0x81a465c1a50265 0x4ca190c3210656 0x1be431f48cd8346 0x16c42f385c28c7f) (w 0x2346071845a919f 0x1fea469c51f0b5d 0x1ff246ac5ed0bc2 0x235e46a88910bee)) (q (w 0x170a46cc6f50d21 0xbec46748db8b62 0x237e3a7875111bb 0x1bec470c6fd0d65) (w 0x81a472c4c911c7 0x17842d348e7867a 0x23ae35984c891d3 0x19dc31086b90991))) (q (q (w 0x223c2f387f891db 0x1a92477c8d7111a 0xa92478c6c90dbe 0x238435048f38676) (w 0x1894350846691c3 0x23de470846691eb 0x1ae247cc1d709e1 0x23ee33b86b98d76)) (q (w 0x1c1247ec8ed0689 0xdcc22c46218c42 0x24062d885c091ff 0x11da481c27311e5) (w 0xc5c2e84905872e 0x242615a8298920f 0x236a485c6fd0ce1 0x13ec426490d8bca))))) (q (q (q (q (w 0x24460cc8176921f 0x1d5228cc5190b5d 0x984103491381c6 0x245e1b98460922b) (w 0x171248cc19902f1 0x111426c491b87de 0x247e29785c4923b 0x1ed2490c0e30f19)) (q (w 0x1bf436b492381c6 0x249e07187ac924b 0x1f0a494c51f0b59 0x38c3e2492b81c6) (w 0x24be07187c6925b 0x1a5a498c0e30f81 0x7fc1e386550d62 0x24d60ea82a69267))) (q (q (w 0x24de06b82770511 0xd521fec3fd08cd 0xe5c007493984da 0x24f60de828e9277) (w 0x170a49fc2fb0b85 0x187432b494185aa 0x113422d465783fe 0x25160ea82a89287)) (q (w 0xc8c1aa4947864e 0x170a4a4c2fb037a 0x16d4103494b860e 0x244e06e8912929b) (w 0xefa4a7c2730511 0x197a1dec3bd07ca 0x2074007465f8df2 0x20761cb84748df3)))) (q (q (q (w 0x25463a585050e85 0x81a4a9c1cf0551 0x242c37d43338666 0x24ee1b3893a9217) (w 0x1ba633986eb0dd1 0x255613685fb06b9 0x120a362c6fd0d89 0x19540ff49578b66)) (q (w 0x1bee49286fa8cab 0x249628b81d903f1 0x11a24acc90b115d 0x1acc350c6250d42) (w 0x22fa4aec4c912b7 0x209a45fc109100a 0x20aa4afc39b0726 0x168441549618b3a))) (q (q (w 0x2596039812c92c7 0x1d3a4b3c3170531 0x36409a49698b3e 0x120624084c092d7) (w 0x13060bf81770816 0x1c04351c6eb0d45 0x1a1a4b7c46712db 0x25ce35a89718dd6)) (q (w 0x175a4bac4c9076e 0x1bac33249778b62 0xa644bcc7010ccb 0xc14103497b8ba2) (w 0x25fe144897d85e6 0x1d0a4c0c2730515 0x126423349838b3a 0x261e09d8482930b)))))) (q (q (q (q (q (w 0xbd617a8309040d 0xcfa4c4c8e30ba1 0x262e0bf8179059a 0x81a30dc61d0c35) (w 0xa2c1448331042e 0x1a9a30ec2731136 0xc3c2e8498d8d76 0x264613c8206931f)) (q (w 0x264e26388fb0685 0xf5a4cac4250995 0x16142c184030a76 0x16e4103453b86ce) (w 0x1a2e35d868a8b07 0xc8231ec6230c79 0x6741ae835b05fa 0x26660778126932f))) (q (q (w 0xa4cdc42b0991 0x48a309c6150c26 0x9cc143461581de 0x19ae311866a933b) (w 0x19824cfc1d3040d 0x9ac1a946618c46 0x268e4b984ca9343 0xec24d2c4250f49)) (q (w 0x19440ff49a7884a 0x1a4e34983c68ca3 0x81a4d4c2eb040d 0x1b72178c30305e2) (w 0x1b7635b83038dbe 0xec24d5c4cb0af2 0x17a444449ad92e6 0x17cc44549af8bc2)))) (q (q (q (w 0x261a4d8c9af1122 0xec24d9c5b7096e 0x188c37149b58d16 0xa22311c6790af2) (w 0x85c14449b7804e 0x26ee2f985a89373 0x18e4344c6df0d11 0x10942158718937b)) (q (w 0x270602b870c937f 0x270e0ca81890eb1 0x1836307860d0005 0x1732307c32706a5) (w 0x131a310c6a70c42 0x14b42c146a78312 0x1e3c15987908b07 0x18de3758636938b))) (q (q (w 0x272609189c78ce6 0x16c42ec49cb868e 0x273e02a8128939b 0x15bc26449d18192) (w 0x27562d087d493a7 0x25fa4ebc5a10fdd 0x1e720f0c1e104e6 0x198c14e497f8b3a)) (q (w 0x4dc0ae46258c4a 0x27662cf87fa8cc7 0x276e23688e10991 0x1ea24eec9bd024d) (w 0x12643d549df8b3e 0x9ec2ca49e18f32 0x4dc05e49e388a2 0x114413d89e581aa))))) (q (q (q (q (w 0x27a619a85de93cf 0x23ee1a388fb0995 0x2b24f5c42513b5 0x4ec0ae49ed80e2) (w 0x27c6226847293df 0x12841e388d90d59 0x23662dc89e88d5b 0x26a24f4c2510689)) (q (w 0x85c18649a985ee 0x27b613789ec842f 0x11824f9c59f1121 0x14bc2b949f586da) (w 0x27264e483488ae7 0x16524fbc44d08b9 0x96c4d449f988aa 0xa1a4fdc35b06ae))) (q (q (w 0x8542e0858d0422 0x27fe04880ac93fb 0x1c02500c5430b99 0x2040b14a038dd6) (w 0x281e30185aa940b 0x26de13989b71339 0x81a504c1150df1 0x176a176c2ed05fa)) (q (w 0x26f409042fd8962 0x1241534a0b876e 0xac0e04a0d808e 0x284628985ac941f) (w 0x1b1a36dc6eb0db5 0x1b7c3644a039406 0x10cc25484d68d93 0xa24163821689af)))) (q (q (q (w 0x1b6c34342178516 0xc84119835a8d0f 0xc8236dc2f71352 0x1b7e1ab835d04ce) (w 0x96c509c0910489 0xbdc4d486db0642 0x163414446db8dbe 0xc941348206942b)) (q (w 0x285e1ab835d063e 0x28660e2837b09e1 0x1b9a50dc1db0545 0x81a50ec4691146) (w 0x4e41694a1f863e 0x28864b6846885a7 0x572511c3290545 0xe044194a258272))) (q (q (w 0xfc2784a27908a 0x28ae071845c9453 0xa516c4290771 0x128c23b461b8c36) (w 0xcce19c8332945f 0xa8a518c2050619 0xce42ec823d847a 0x8ec1534a338b62)) (q (w 0x174a51ac2731136 0x28d41034a379216 0x1a1c1db4a398b6a 0x1a1e21485430aee) (w 0x177a4dcc9b90515 0x19ec33c4a3b8a82 0x28f6199889a8cf3 0x187251fc38109cd))))))) (q (q (q (q (q (q (w 0x24c209461d946a 0x9cc519897c9483 0x290e05d85949467 0x29160d5832106b5) (w 0x1b1a523c0450545 0xbbc10346c78dd6 0x8e44e646eb85fe 0x15742c14a498dd6)) (q (w 0xa2a525c5dd0bb6 0x164c29c8a4d941e 0x23ca527c461116e 0x292a479c273020e) (w 0x239e2aa88d911ce 0x160c10383350bb5 0xea61b383a89497 0xe8a2b3c5290acd))) (q (q (w 0xd9c1d343a386ce 0x136e1b584da874f 0xde21d2c3670749 0x14a42b4437986ca) (w 0x14fe293853e8a53 0x7320e5c1b70395 0xd8c1c541cd836e 0xe3e1b1838e8717)) (q (w 0x6ea1c6c3630719 0x14942a841b5836a 0x154629285528377 0x251a2a7c5250a9d) (w 0x1944924553822e 0x249627e8a3e8ad3 0x14ea4a3c30513f9 0x69c36f42038406)))) (q (q (q (w 0x1b7e1ea88b08a77 0xff222bc52708ad 0xd3c52443fd893e 0x1b6e0d386da869f) (w 0x1a1a11bc2371139 0x186400146878a02 0x184630880028c33 0x7fa001c6170005)) (q (w 0x193c0ff46178c9a 0x7fe32981fe8c9b 0xf1a327c68f078d 0x1a541e346538d22) (w 0x1a4634b83c68d1f 0xf8a1e3c699078d 0x1a7420043e38d36 0x1aec31d44018dfa))) (q (q (w 0xf8e35d83e28c77 0x18ba320c67b0c81 0x1bcc30b462f8cf6 0x193e379864e8c2f) (w 0x1932308c6f50c21 0x1bd4329464d8dea 0x191e37286468ca7 0xa33dc6e50cf9)) (q (w 0x1b4c0ff40038da6 0x19f6369868e83ff 0x19fa316c6b10c59 0x1ac4357467f8d62) (w 0x186635886188d1f 0x192a348c6b10d21 0x19bc315464b8cde 0x1976337865c8c57))))) (q (q (q (q (w 0x3a337c815001d 0xda400743cf879e 0xd961b2800e86d3 0x3a34ac77d001d) (w 0xd7c00746979026 0xd9e1b3800e86bf 0x3a1b5c36b001d 0xf5400743cb8796)) (q (w 0x1a663ca800e87ab 0x3a34dc80d001d 0x1f9c007469d9002 0x1ac6410800e8d5f) (w 0x3a35dc825001d 0x201400746d39032 0x1bce3e6800e8dcb 0x3a37ac811001d))) (q (q (w 0x202400746fd8e76 0x1df63d9800e8e77 0x3a38bc717001d 0x341eb400f8eba) (w 0x1e00383d6801b 0x1b7a005c00b07ad 0xd2c1a743d7879a 0x11441ba83688697)) (q (w 0x7021a7c45b08c2 0x1b7e14589b9003e 0x1c005800d0df1 0x4041b2475d90fa) (w 0x19ac14d47958216 0x170a3e6c7070f67 0x200629f87e7843a 0x116c23083eb0b16)))) (q (q (q (w 0x8d41384805916e 0x7dc10881c284e3 0x70e0ec85170ad2 0x16e44dc830d0511) (w 0x9dc14542118b1a 0x16e619982a4861b 0x1ef2404c6e90685 0x1ef2406c7b50702)) (q (w 0xa2a408c7c10a86 0x20561398813837e 0x206643485051115 0x20863ea85050fb9) (w 0x209641c850910d1 0x2276282850b1055 0x22c63ea85090f9d 0x22de27d850510dd))) (q (q (w 0x219a400c8010b7d 0x28fe2cb89fd8b32 0xd92524c433099d 0x294623088d108a2) (w 0x1664529c59b0f75 0x11641f5880094ab 0xd6a52bc8b90b62 0xcb6375834b065a)) (q (w 0x287a1a5c52f112d 0xd741ab825b04ce 0x287e192835a912f 0x173a196c32d06ad) (w 0x29662c484f50a82 0xa1a52dc1951329 0x10941dc4a5d804e 0x268e4d183b894bf)))))) (q (q (q (q (q (w 0x2532530c49108f1 0x25362e385c3042a 0x702531c5b10bb5 0xa1c14480270432) (w 0x29962e385c30b1a 0x99e133825b040d 0x1742533c0f10c25 0x10841e34a69892a)) (q (w 0x14cc2b84a6b8836 0x29be062812894db 0xb4a48fc91f0af1 0x114c4c342d384ea) (w 0x2f2538c5b3096a 0x4dc13b84550226 0x238c2634a7381a6 0x29de078829a94eb))) (q (q (w 0x29e608d83270549 0x131a53dc7df04e6 0xcbc3f14a7d892a 0x12cc3ae4a7f864e) (w 0x2a0e2da85c29503 0x7fe17481ff0cd9 0x29f2001c0030c61 0x66c3ac42e9890e)) (q (w 0x3a422d46318e26 0x228253ec44d0cdb 0x3ac49d48a18722 0x120c22d8471016e) (w 0x228447f875d0966 0x116a49dc5b1089a 0x30430c4a8581d6 0x2a262a184e2950f)))) (q (q (q (w 0x2214003800b0d75 0x2a362f38a629517 0x2a3e04680810149 0x2a4629185250ae1) (w 0x117a533c0f514cd 0x4644824a93817e 0x2a5645e85d0920b 0xfb454bc02506f1)) (q (w 0x2a66074816308be 0x282240ec1191039 0x8a42e74a09823a 0x8a42e94a9b844e) (w 0x2fc0944a9d844e 0x10b4327869e953f 0x193e19b8a12885b 0x298a34fc5e312ed))) (q (q (w 0x19741e34a138676 0x89c112829e8cbb 0xe00180ca9543 0x139201ac03509cd) (w 0x138a065c229044a 0x1dc21ffc3f907fe 0x253a551c2fb05f2 0xcc01a4aa585f6)) (q (w 0x2a9e31e86f0806b 0x1a4a554c4bd1121 0xbec4ce4aab882e 0x1aac060848e955b) (w 0x2abe349867d0c26 0xa34558c58d0b85 0x14942e64ab385f6 0x2ade18985d0956b))))) (q (q (q (q (w 0x2ae62f185e70fed 0x2ae43fe85fb1115 0x1fec2f888909577 0x169255dcabb1112) (w 0xfdc2e64aa7954e 0xd0a55ec49b0992 0x2c40014abf8626 0x2b0601583648163)) (q (w 0x1a6a561c4270771 0x2c34d4ac581ae 0x1bba563c007001a 0x3a422f4ac98d16) (w 0x1ba42d24acb889a 0x126c2e846e98692 0xc1429c8900959b 0x2b3e2f188da9203))) (q (q (w 0x153a568c00d06cd 0x10541df4ad38daa 0x2afe16d8abe95ab 0x1b9256bc5e31201) (w 0x210c00680070016 0x13244b983b895b3 0x2b6e2c485de92e7 0xdb431e8a9f13ed)) (q (w 0x27de26489730d7a 0xd1a4e3c9c70251 0x16d42e24a37946e 0x2b76453829a953f) (w 0xee631c86890771 0x116a1dac3710769 0x29d42e84adf81ae 0x25dc1208a4a94eb)))) (q (q (q (w 0x702570c90114c6 0x1702571c99d136e 0x2b96103897d0a72 0xde2573c5e90b55) (w 0x16242774ae9800e 0x175c2c484ec89df 0x126c24a869095d7 0x126c24a869295db)) (q (w 0x128623e84a095df 0x2a2e442800d1515 0x298a578c2191339 0x9044d44af38bc2) (w 0x69c29d86db13f6 0x27ee21184ca8db7 0x976134825d040d 0x1322134c9010645))) (q (q (w 0x3a191c1291132 0xa3a480c0e901d6 0x1b6c38c4af585f2 0x1b6c38f4af79062) (w 0xe5c56846db90c2 0x2c3694ad18722 0x19c257cc879001a 0x35c1b34afb95ba)) (q (w 0x230e22688c295fb 0x2bfe1c884bb08e1 0x2b72480c0d71201 0x14ac26d4b01862e) (w 0x2c04338834689b7 0x35c22e452b862e 0x297652e82889607 0xd1a582c2410acd)))))))) (q (q (q (q (q (q (q (w 0x11541b44b0792b2 0x131c47185cc9613 0x2c3629b88b89617 0x97c587c0910155) (w 0x157419e85d89623 0x2b8e5198ae29627 0xa2250dc3371435 0x29258ac0e905e2)) (q (w 0x2bc42e04b17811a 0x17842d88a3315c6 0x2bc6203852895c7 0xd1a561c0571585) (w 0xfac1bc4b198196 0xffe1ff84c89637 0x2c7618a81c70531 0xffc1fb83f309c5))) (q (q (w 0x23403e86ae87ff 0x1aba58fc0ad015e 0x1ffa590c05f00d2 0xd861b183610762) (w 0xa8a591c24d0691 0x12cc2384b25839e 0x2ca635c86ee964f 0x16aa595c5a10f39)) (q (w 0x25fc3d44b2d8bea 0xea620683a8965f 0x1e32598c5eb0b55 0x1ea2599c79d0b42) (w 0x16643ce4b358b3a 0x1b406f8134966f 0x2ce62cb87a880db 0x133a59dc8bd115d)))) (q (q (q (w 0x17e42df4b3d8bf2 0x2d062488466967f 0x287a196c3290659 0x285c17786eb04ba) (w 0x1a9436484e284bb 0x2d0e59687a6942f 0x138a5a2c5ab0f4d 0xe925a3c7010d8e)) (q (w 0x167c4904b498806 0x1a1e1c086869697 0x28a25a6c03f074d 0x17b42d54a29807a) (w 0x2d462fb85aa969f 0x11825a9c5090f39 0x13dc2d64b558042 0xa9c01e813096af))) (q (q (w 0x124422688ba96b3 0x2576212895c9177 0x13924adc95b098d 0x1e425adc7010d8e) (w 0x2ca42644b5d96a2 0x1e7428287a496bf 0xcb62f3832c96c3 0x4d212ec5fb04b9)) (q (w 0x228c4494b6380ce 0x2d9e2f985aa96cb 0xda25b4c42b0af1 0x10ac4d54b6b80c6) (w 0x102c1d349ab84a2 0x4ca5b6c47508e6 0x1740d08b6f820a 0x15141bf84e296e3))))) (q (q (q (q (w 0x15162a185d286ff 0x2342506ca0d08ed 0x38c1448b738b26 0x2dde595878d16eb) (w 0x234423085931499 0x29360718b77060a 0x11825bbcb2b0f1a 0x283e14589b9141e)) (q (w 0x2de63c680e30b26 0x2de459588d10f19 0xec09a4b799656 0xdd40e04b7b825e) (w 0x2df6227845e8383 0x16a25bfc2fb1671 0x3bc234450d8a1a 0x8f6120823c9703))) (q (q (w 0x2d125c1c44d08e9 0x2de43988b85857e 0x7060e08460970f 0x276c1c08a1b0f3d) (w 0x1e940e08797084a 0x250c3cc8b870be6 0x26e44be8a3501de 0x6543d189810512)) (q (w 0x1e341a089c504e6 0x1cc415f87a70572 0x7064bf87a916f2 0x26e607580d70d31) (w 0x1cc415c878d0382 0x291c44d41c196f2 0x2d6c4574a1b84e6 0x77c3cf854309f2)))) (q (q (q (w 0x1e9408b82a7038a 0x2b8c53287ab0be6 0xc3c13987a30f3a 0x28cc2e14a479436) (w 0x702532c5b10bc2 0x1cc41a089c5022e 0x25f45234b8796f2 0x1ea43d18b87146a)) (q (w 0xafc3d381c112fe 0xd044e282b90f1a 0x78a0e0cb790e62 0xc044674a47808a) (w 0x2d40228698970f 0x1e9a5c4c2a50546 0x18042d54b8b966e 0x16ac2fb8b34971b))) (q (q (w 0x7065c581c10f22 0x186a5c5c5ab1715 0xf1c23480f301ee 0xdf41fe8400971f) (w 0x11b21fec8a30a92 0x7043ce4401942e 0x2e2c2fb8b2e8383 0x2e2e47884e6942f)) (q (w 0x116237dc6fb0ae1 0x2e143c84b91889a 0x2e4e5bc8731170b 0x2cba0f1c4eb03c5) (w 0xafc3d38b930bc2 0x13ae5bc87310f22 0x18744dc82731419 0x1e3427589e10236)))))) (q (q (q (q (q (w 0x1e8c3c889c50572 0x7042488b790e62 0x26e44a189e089d7 0xc6c2e749c58382) (w 0x2e4e5a784ea941b 0x4644f849c5938a 0x27145c989e1172b 0x176a4e2c1c10922)) (q (w 0x12423c89e10bda 0xa94154858d0b26 0x288a5c9c1170922 0x17742c6823d03c6) (w 0x78e2f685a90bb6 0x46c152859308e5 0xc9c5c981e313c2 0x27143c682af0f1e))) (q (q (w 0x7042488b790e62 0x2dfc27541c189d6 0x7043d382bd0f1a 0x253a0f1cb790e62) (w 0x8f61398a5d1712 0x1e343c7832703c6 0x7043d382bd056e 0x7065bc873109d6)) (q (w 0x11aa0f1c0570d0d 0xe0423544eb9146 0x1a1e50387a68bdb 0x27160e0879b16fe) (w 0x1cc43c782b71689 0x171c59c4a2396f2 0x81c10c8a070f4e 0x288c4ce8325063e)))) (q (q (q (w 0x7043cd89c50f46 0xadc11e878e9447 0x1cc451185ab0f4e 0x2ce211ec9c516f2) (w 0x8f430187a70bfa 0x280211ec1c10f36 0x280c2e7496d92da 0x1e3415e8686938b)) (q (w 0x1e6c5bc8731047a 0x1cc45c2823d8382 0x17d4597468796f2 0x1e4415f87a70d0e) (w 0x1cc40e0879b047a 0x124c4ad41c196f2 0x3e4235423d890a 0x1164014845a8d0f))) (q (q (w 0x25ae035896a9447 0x48a59cc0c70245 0x202a5bcc2b3032a 0xacc1a34b7f8b3a) (w 0x126418b861e970b 0x205c28d87929713 0x1aa63d986a89727 0x11822aec55d0bb9)) (q (w 0x202a3d9c0e706ea 0xe4c2764b978b32 0x175a5cdc55f1733 0x1dc0984b9d8aaa) (w 0x156c25f85dc973f 0x1b9c45186869743 0x150c4e284e29747 0x2e9e2268a22974b))))) (q (q (q (q (w 0x1e4a5d4c1990269 0x22cc0914bab9252 0x11cc2058474975b 0x25960d089648817) (w 0xa6a5d6cbad08dd 0x1c40954baf855e 0x2dfc40f4bb18342 0x2ed657d83429767)) (q (w 0x176a5dbc54109c5 0x16ba168c2d1059a 0xd8c5d24bb98c06 0x2eee28a8792974b) (w 0x11ba5a3cb471401 0xc5c457446f81f2 0x2efe2ce881e977b 0x2f06238804708e5))) (q (q (w 0x11e25e1c3eb0a7d 0x11423a4bc58232 0x2eee5dd85ac978f 0x49a5e4c53706f1) (w 0x2c142ed4bcb80ae 0x2d5c5d24b058bae 0x2f3624c8906974b 0x206a5e7c06103f1)) (q (w 0x113447f4bd1972e 0x2f560c9899a97a7 0x116a5ebc39d08f1 0x2f6e2268bd981ba) (w 0x16925eec44d11a1 0x2e444014bdf8dce 0x2f8e2c58bc097c3 0x24125f2c1870685)))) (q (q (q (w 0x114422d4be7895a 0x2fae2fe893e97d3 0xf9c22c858b0b7d 0x16ac40d4bed87ca) (w 0xc5c14d4bef972e 0x944214857697e3 0x2e965d2881697e7 0xc5c5d28bbb101d)) (q (w 0x17fc30188230fca 0x206c3e58bef0bd6 0x3441af45eb972e 0x169e28d85a68f97) (w 0x14542d64ba58bfe 0x1b2c34583609777 0xd825f7c50109c6 0x224c2808361914a))) (q (q (w 0x2fba452c7ff084a 0x2fbe3ff83630a86 0x203a5fac3170b9d 0x1ffc2128bef1776) (w 0x207c2f088231756 0x17ac40385ab16fe 0x23942e945eb8f26 0x1f2e07087ca97df)) (q (w 0x17ae2d685eb1725 0x2e4e2218083015d 0x2b825fbc51b0b59 0x12442644ae18bc6) (w 0x17ae2f58bd097f3 0xefa5e8c5991035 0x63c1a14bfb8726 0x2ffe1d3847097fb))))))) (q (q (q (q (q (q (w 0x11ca600c1d903ed 0x9ec1534c0388a6 0x42c0318132980b 0x208c24c88a4980f) (w 0x302659685e1100e 0x16aa5acc10b16b1 0x30365d98c0b8bc2 0x208c24c8bab1149)) (q (w 0xd8423348a5981a 0x203c28987ff084a 0x30344118499114a 0x2f441b185ad09ee) (w 0x17cc5df43619016 0x205c2cc881b0b56 0xd865f0880b06c2 0xd844038b2d1765))) (q (q (w 0x144e02487ca86c3 0xa9a452c5e51171 0xd845e84bab83ae 0x38c14543619016) (w 0x840148130977f 0x2f860ea879297a3 0x77c1af87cb17d1 0xd8c0e284e7101e)) (q (w 0x200a0efc4f70bd6 0x2f841af47cb88e6 0x17ac1b08bd104f6 0x124424c87ca97c3) (w 0x1c54128842b11fa 0x2f84154830f16e2 0xd7c3ad82df031e 0x9cc13d8bd90f62)))) (q (q (q (w 0x201c1b08bd10b26 0x1f946058823165a 0x17ac5b3881716a2 0x77a1afcb7f103e) (w 0xd8c4c286a50d92 0x144c4a141df8b5a 0x77c401844d08ea 0x2cb4403836117a2)) (q (w 0x2dfc40f8c0b1046 0xa9a0efcb971036 0x2e5c40d81df06be 0x30245d941df8bd6) (w 0x2fdc28a8817101e 0x1e541ba810f1006 0x16b42d5836103be 0x1e4c5cb881b0bd6))) (q (q (w 0xd7e03b813283bf 0xb4a1b0c5411399 0xe8458442d3866a 0x14a223bc47708e6) (w 0x95448a45138472 0x74c12c81f88e2b 0xf8423e83c68eb7 0x1ec62aa84f288fb)) (q (w 0x72a3e5c3070eb1 0x139e27184e7045a 0xdfa3f2c4311481 0xbd454f437f8a02) (w 0x3437e4915840e 0x29063a480070016 0xbf2166c2cd0279 0x2a7e2c582fd8bca))))) (q (q (q (q (w 0x2c2621784390015 0x229c5bfc0f90535 0x2f4616382069767 0x2f662e185bf043a) (w 0x2be643c800715f1 0x6e011801b03e5 0x2f86013801d03e5 0x5e2593c453164d)) (q (w 0x1dc09a42cd859a 0x90c20885669813 0x104624c84688487 0x1dfa606c1a10255) (w 0x22ba3c4c7890b3a 0x23c42364c0f8e0e 0x1a52608c381124a 0x25f44db8289016a))) (q (q (w 0x226c50d82a3039e 0x1a52609c2730f06 0x9cc14480b5022e 0x1e0c19b897d136e) (w 0x136c1678a42982b 0x7540eb82070d2a 0x1dd41398783037a 0xa244db8c15054e)) (q (w 0x1e0c19b897d050e 0x304c3ba469584e6 0x2c9234ac7890d2a 0x54c0544783864a) (w 0x3ac4094153815a 0x290e08e89349027 0x1e1c609c5990efd 0x305e33d86d0982b)))) (q (q (q (w 0x116c60cc5930515 0x259c4538bde9837 0x304c2d58786983b 0x30862aa89cc983f) (w 0x65c2bc834b0dd1 0x1e121a5c2510856 0x16942a187870be6 0x229c36486e709ca)) (q (w 0x199e0db89670cce 0x308e60f85f71829 0x199c3c08bbb0ee9 0x304c3c385e10f16) (w 0x1dec60f86950ef2 0x150c5ad46679846 0x1e025adc1b7115e 0x1e2c18b8b5b1776))) (q (q (w 0xad43c387750bc2 0x307c34a87790cce 0x3072333cc230ef6 0x1e1c3bd878b056a) (w 0x1e142f985fb0bc6 0x1a543bc81b70cce 0x6de60a8b57183e 0xc5c333c9790b9d)) (q (w 0x6de0db87888d2b 0x17323bac37b14c1 0x123426547798932 0x42c030812a8ef7) (w 0x7641cc84f08f03 0xfbc10f853e8f0b 0x16c3158a6a8f0f 0x1e265c484108c57)))))) (q (q (q (q (q (w 0x16843bf478b81f2 0x27fa0dbc1b70eee 0x1dfe038877784ae 0x28024bcc40509b1) (w 0x77c39c4a619406 0x1ce62f18c2083bf 0x1d6a5adc4fb09c9 0x148c23e475b8a22)) (q (w 0x2a2627c8a8888fb 0x2522108c5b10421 0x140e149498bce 0x295e2f28a568387) (w 0x9a2528c0e314a1 0x66c58f42698be2 0xff624f83fc8be3 0x236a56fc45115bd))) (q (q (w 0x1940e148db8bc2 0xff620c83fc8387 0x2c7e38f84fb0e41 0x2a1a556c1bd1559) (w 0x252a543c1b7018a 0x252e0748307142a 0x25da50ac78702c5 0x146c4dd4c138bca)) (q (w 0x305628d87909377 0x171a60ec4db0b29 0x30861bc8c1f87d6 0x30562f98c150b51) (w 0x11aa459c8b30d0d 0x48a611c38101e6 0xb0c14c48b5916a 0x1b7c0308368984b)))) (q (q (q (w 0x138a36fc593003e 0x23d43734c278702 0x2bc611c8af091eb 0x1652563c861158d) (w 0xc142e34c298b62 0x11142674c2b8a72 0x30be0798468985b 0x2bf2618c59910d1)) (q (w 0x30ce22d8afd81d6 0x30425b1c0df16c5 0x167442c4c3581de 0x204c2c98a22986f) (w 0x30ee2ce885c9873 0xd9422f4c3d90e6 0x22062ce8880987f 0x16744324c4190c2))) (q (q (w 0x20ca622c88d1887 0x311e44e88630a12 0x12a624c2fb147d 0x1b7c61f43a38746) (w 0x15842ef46df81c6 0x21f62cc887c987f 0x215c625c5991099 0x313e2cb8858989b)) (q (w 0x2232628c3510b55 0x31446224c538b3a 0xbec07181f1026a 0x2f3c36f4c5196ea) (w 0x4d236fcc3903f2 0x1b7a1a6c34d03da 0xd36071834d15be 0x1142d78adf0df1))))) (q (q (q (q (w 0x79c09a813106a2 0x2dd40718c51069a 0x164c22d434d9872 0x38c1a68c1a86a3) (w 0x1b7e2a08244869b 0xd365ba8c490699 0x2dd621584271065 0x25da4bcc97909a5)) (q (w 0x8b42bb4bcf8bc2 0x23945004c1b844a 0x2c8e0c88b2291cb 0x57411f821b17a1) (w 0x5ee0bd891902b6 0xe3210dc49d0b99 0x1794509423f8d02 0x246628585a48d03))) (q (q (w 0x131a5e8c58f08bd 0x183261cc4c907b6 0x6dc308460d836e 0x186e0db861a8c23) (w 0x1862309c1b70c25 0x6dc32a4619836e 0x195e0db86568cab 0x185a328c1b70ca1)) (q (w 0x6dc3264617836e 0x24ce0db89328c9b 0x2aba0ffc1b703fd 0x6dc0014aaf836e) (w 0x2c60db80b08007 0x2e3a533c1b714cd 0x105c49941b7836e 0x186432481cc971f)))) (q (q (q (w 0x1f5427d87d69893 0x19f633e86aa98a3 0x1aae216824d1265 0x1caa62ac5a110c5) (w 0x223262bc837084e 0x16844324c598b3e 0x16c306862698b7 0x317e212857698bb)) (q (w 0x34003800b0e75 0xdf41d84c6190a6 0x16643a14c63882e 0x319e2cc874c98cb) (w 0x31a622a811508e5 0x5a60b0816902c5 0x31ae0fc801f03e9 0x31b610f821d02c5))) (q (q (w 0x119a637c99f09e5 0xc2a638c49f06fa 0x13c2639c201040a 0x1a4a63ac1d90742) (w 0x153a63bc4970926 0x73c4c84c798452 0x11824c8c2a9054a 0x2dfa63dc37501c2)) (q (w 0xfc1d24c7d855e 0x1a4c33d838c98ff 0x2f161d08bc49903 0x320e09980b50269) (w 0x2ffe5ca844d17fd 0x291e1518a470549 0x149e29685270b7d 0x1674563452d8bee))))))))) (q (q (q (q (q (q (q (q (w 0x321e1c083b0990b 0x8fa644c0f90c49 0x364095423f8c36 0x323607d84689917) (w 0x262a647c37b08cd 0xd9a648c0470086 0x14aa014c029016e 0x11b205bc19501f2)) (q (w 0x19c2295c4991712 0xa625c4c347152a 0xa8a649c6f10cd6 0x46c1544c9584e6) (w 0x1ac0df81f6992f 0xe2407e846a9933 0x32760ca83469937 0x19ba620c5e11881))) (q (q (w 0x19be6418b7112d6 0x1f6a4b5c273177d 0x1f6e1878317192e 0xe9a5dfc049178d) (w 0x28843bc40498092 0x28862a1849901f2 0x23925e3c0e30511 0x327e24c8c97884a)) (q (w 0x3e418b87cd0ba5 0x228c2f647cd8932 0x139c30c86489943 0x32963628c269947) (w 0x126429584e112f5 0x3e418b82b30f9a 0x329e21288ea8a57 0x14b6430852d1101)))) (q (q (q (w 0x1de438086a31125 0x149c44047798932 0x3106620852790c2 0x1c943b580710cdd) (w 0x6540cb818f0e92 0x7143ed466f8306 0x1b1445e84e50ba6 0x2ffa392c4c90d66)) (q (w 0x13dc1e987250922 0x327c42184250a86 0x214c29687f50cde 0x149c62088850bea) (w 0x147c418851b10f2 0x16b43d1851510da 0x24ca1e9c8611102 0xd22293c5350a66))) (q (q (w 0x25bc500452d938e 0x10c1d345358702 0x11be24c846e8cdf 0x134200cc0190161) (w 0x4444f24725895a 0x21f23a4c45104f6 0x184432d43d387a6 0x196e1298055009e)) (q (w 0x173a1e9c3d310c1 0x3dc30d476b8626 0x28742d247a381e6 0x1fd645e8a008fb7) (w 0x1a9a418c5a50dce 0xc414e46a7891a 0x1934322484381f2 0xfd41fc83b08c9b))))) (q (q (q (q (w 0x19340e643f586da 0xc64189865487f3 0x214e2a18c268c9b 0x27ea430c06b1915) (w 0x8bc272486d8912 0x20242d248798456 0x21f607081309013 0x1a02440c2e30c99)) (q (w 0xe2423546818962 0x1732442c7a30c36 0x1f2a4b7c46707f6 0x15c443b47cb85f6) (w 0x1f2450987fc938f 0x27ee270829e93cb 0xd7250ec8f30f9d 0x1cca620c2fb0bfa))) (q (q (w 0xf4c51c48df91be 0x263e4c782a49473 0x322e1f983fb0ae1 0x12a64fc55909e9) (w 0xf4c1994ca9811a 0xca61948a8c8667 0x304a03dc07b028d 0x3ec14d41478ac2)) (q (w 0x5140a08342951b 0x81e1e982068283 0x2522190c3d30641 0xf4c4cb494987a6) (w 0xbd61e982f4932f 0x26a2178c3d305e1 0xf4c17649a987a6 0x7861e981e085db)))) (q (q (q (w 0x14ea473c3d311cd 0xf4c522453b87a6 0x1bae1e986ea948b 0x292a4bec3d312f9) (w 0xf4c30e4a4b87a6 0x28ce1e98a328c3b 0x16e251ec3d31479 0xf4c00345b987a6)) (q (w 0x225e1e98896800f 0x99a4a6c3d31299 0xf4c005426787a6 0x361e9800c8017) (w 0x2b92570c3d315c1 0xf4c5744ae587a6 0x2c561e98b1495d3 0x2992571c3d315c5))) (q (q (w 0xf4c1344a6587a6 0x9761e9825c84d3 0x2b42196c3d30659 0xf4c5ec4ad187a6) (w 0x1c561e9871497b3 0x2452584c3d31611 0xf4c0bd491587a6 0x26461e9899082f7)) (q (w 0x267a609c3d318dd 0x3fc35843d387a6 0x31be003877c933f 0x1952655c1170551) (w 0x31b429f4cad862a 0x58c56785c507de 0x1bd2636c3070b62 0x32be003800d0016)))))) (q (q (q (q (q (w 0x18c40d3819d0e15 0x340058c6e8c63 0xc8438a835298df 0x252413a87149963) (w 0x252617d828f0512 0x1a62134c2691271 0x9a2659c007001a 0x2532134c2fb0bce)) (q (w 0xbec6208cb584aa 0xd5c18f87149883 0x1c5450f4cb786ba 0x287e65b82ef0dd6) (w 0x81a2aec33d0ab9 0xb340bf4cb7867a 0x139a166c105012e 0xb7432a4035806a))) (q (q (w 0xb9c3a942d785ae 0x32ee088869a9973 0x20c29f4cbd822e 0x32fe0b185c50102) (w 0x1c2a61fc33d187d 0x1cd2660c1990342 0x2c92661c2bf056a 0x95c0524b258666)) (q (w 0x56c0b1817105ea 0x244052417180fa 0x331e19c8bd8998b 0x81a4a2c10b1289) (w 0x81a664c25904ca 0x5740408ccb8272 0x81a666c2f502c6 0x32fa198c3370662)))) (q (q (q (w 0x32fe18382890b1a 0x267246fc8df0e6d 0x2540254ccf837a 0x2c0074cd183a2) (w 0x12dc25f8007001a 0x334e2f18b0d15c2 0xbd24cdc1971335 0x20c057816304ae)) (q (w 0x15844e64cd5887a 0x5ee09b817a99af 0x1c7a66cc97d0b85 0x9ec5d54cdb80e2) (w 0x32ce0058cb299bb 0x2eaa18fc31f040d 0x28941034cdf84e6 0x8ae11581cc944b))) (q (q (w 0x6f4042858d1235 0xa3c0b18289197e 0x4e4658408581ca 0x6ac3e940e582ba) (w 0x31062fe8c409237 0xaa408b81110d5d 0x253c4be81cf066e 0x7546554cb1902a)) (q (w 0x17f40d58a1e9957 0x184082812a943f 0x5ee07f817a997f 0x2912670c2610641) (w 0xbfc1778a458e2a 0xc7e192831e99c7 0xc9608881170e75 0x33964be823503e5))))) (q (q (q (q (w 0xec2673c95312f9 0x139443543db87b6 0x33a629281c503ae 0x6940974ceb854e) (w 0x44437c4ced820e 0x23c42f64cef822e 0x33c636e857691e3 0x33923c1c7831351)) (q (w 0x6f41994285850a 0x1e0e13987829353 0x1e02672c7051401 0x41437c47818332) (w 0x24f40724cf381fe 0x160c16940e585f2 0x158427742d3840e 0x13be0e98517187e))) (q (q (w 0x160e28e825903f5 0x7e249ecb8b0d0d 0x16125c5c25903a2 0xf9c26a4b499692) (w 0x179425888010b7e 0x12dc3ae44d58b62 0x2a3e02f8a8e8ebb 0x300267ac23502fd)) (q (w 0x23842f64c018a2e 0x33de07f86f291c3 0x232e03081051195 0x33e603580610d61) (w 0x136267dc0ff0d35 0x20042df83e7034a 0x33fe33c86e299fb 0x1de2680c3171311)))) (q (q (q (w 0xacc5f847798a86 0x1c0c4574d0381f2 0x341e18b86c91a0b 0x81a600c0651801) (w 0xa241478275037a 0x2a3e1318a8e9a13 0x125c20d838713b5 0x342e2ce87ee870f)) (q (w 0x151e2a381c709c9 0x1eba686ccff068d 0xd1a687c7550602 0x15942ef4d118496) (w 0xee61dc81269a27 0x14fa68ac689076d 0x32843194d178796 0x1d7625f875c9943))) (q (q (w 0x1b4a354c6a90bd9 0x13c0924d1981fe 0x267e082899e824b 0x2a2268dc54109e5) (w 0x90c2ef4d1d8702 0xcc44c84d1f82fe 0x33de0828cf69323 0x348608280ff0d75)) (q (w 0x13924d5c1971355 0x8cc0f24d23938a 0x105412385769a4b 0x64c21584ca9a4f) (w 0x15c128852c9a53 0x10fc26c452d8322 0x280e50185449a57 0x15da68dc37b1a35))))))) (q (q (q (q (q (q (w 0x9441a34d2d8856 0x9ac3074d2f832e 0x2fc61568bf08c1f 0x32b25b4c25116d1) (w 0xcf44e64cad8622 0x41435d4d318ac2 0x33dc06c81709a67 0x33c44cd40d980e2)) (q (w 0x1aba4cdc42b04a2 0x170a69ac0ff020a 0x1b742644d3785ea 0x33841ab46dd8ae2) (w 0x6ac6718ce186ba 0x6ae0d58ce099c7 0x298a670c2351299 0x34e62d885d9081e))) (q (q (w 0x225c1ad82ef04cd 0x1dda0d3c327034e 0x14e4190426780ea 0x221a177c5c106aa) (w 0x7e22e0c8650a0e 0xe4c27948978e2a 0x34ee18f82a28727 0x34f613981d7155a)) (q (w 0x1a7269fcaad063d 0x1a7600680070016 0x213248dc0f91235 0x13fc42e4a1f943e) (w 0x14e410344ff90c6 0x350619a82068a73 0x2e626a1c25f13fd 0x61c3b145578aae)))) (q (q (q (w 0x32de19a8cb69733 0x27326a2c8bd120d 0x12bc26745678ace 0x41c0994d47885e) (w 0x12dc25f869c9a93 0x353625b8cae9a97 0x159a6a7c3e71001 0xb1c18545679a72)) (q (w 0x16fe6a785be8617 0x15da0d6c1ad0255 0x92c16b45778b96 0x65c47683488b97) (w 0x353e13988129a73 0x1c9267bc10719ed 0x143c2ab419f833e 0x8fe1b1823e8a1f))) (q (q (w 0x2da169c2f105a5 0xd8c64040b78566 0x1c965528cb08aaf 0x149a166c0090599) (w 0xacc3e645278a46 0x263e2c6898e8f9b 0x3352042c3070109 0x66c06c4c8180ea)) (q (w 0x3a41a8828881b3 0x13f46134cb1860e 0x2a3e0cd8a8e984f 0x5ea166c3d10599) (w 0x67407240cd819a 0x5ee2fe8ce281cb 0x5c206cc10701b1 0x51c5ec41718336))))) (q (q (q (q (w 0x12dc52043d194c6 0xcd619a8ae49483 0x133a572c447077d 0x16d429c4cd5894e) (w 0x14e617a85c30b8e 0x1a8e38086a31309 0x4a24c8c1171321 0x33f2671c19100ae)) (q (w 0x10242944d518b66 0x12c66883bf09e6 0x153a294c39903b2 0x12c45704c17982e) (w 0x34c419a873899a3 0x48a698c5e30b62 0x25f46674d53830e 0x18963128632999f))) (q (q (w 0x35560c781950e5d 0x344e25f833d1a25 0x262a2a5c54b146d 0x2ecc338498b99ea) (w 0x33d64218126946f 0x19c433988a70c6e 0x99e22482669aaf 0x7e26acc4f711d1)) (q (w 0xbcc4be8cc9039e 0x92c32b4cc9929e 0x25f46844d5b849e 0x35760778cde9a13) (w 0x2b1a5a9cb530f2d 0x16441524cd599aa 0x358618b878e9abf 0x166c3dd84fb0f79)))) (q (q (q (w 0x243e487884e9ac7 0x1504155830f0ba5 0x3bc27884f30b22 0x22f44c2846906f6) (w 0x3122155c4991146 0x45c35d44f1845a 0x1d0c27d87449acb 0x1dc3ad8d089acf)) (q (w 0x25f454182069ad3 0x142427d882c9507 0x20ac281885c9ad7 0x31fc6094d6b9ad6) (w 0x304e10285590eb6 0x170a27fc8b709fd 0x127c11f48b78b12 0x1d94282876c847f))) (q (q (w 0x1d2c03b883298ff 0x35be2f987a69adb 0x152e326854b0ca9 0x11826b8c0f31169) (w 0x33c42644d73804e 0x35d606a8be899e3 0x16126bbc8990245 0x96c4a64d798ab2)) (q (w 0x12644c7425b86b2 0x2a9e55381289af7 0x1f9e2d887e71171 0xd1a6bec3ad1309) (w 0x172e32683430b96 0x58e03e80e702c5 0x24c0bf84050159 0xd5c670835c9aff)))))) (q (q (q (q (q (w 0x338624c895a86bb 0x2ccc2d08bbb10c9 0x360e11a82069b03 0x2ccc6c08bbb0f85) (w 0x360620f85709667 0x5c231ccd150c71 0x166c3d7417181ce 0x3616127864c9a2b)) (q (w 0x5c2599ca551665 0x45c08886af1642 0xdac1b388f882e3 0xb64171865491f3) (w 0xd0c6c283489b0f 0xdbc20f83e29b0b 0x14cc6c0436f8a66 0x104210dc21b078e))) (q (q (w 0xf941bc43e39146 0x23fc2c58b3e883f 0x12c41e84d818a6e 0xb5a1e8c5b10bca) (w 0x7f62e58d8503fa 0x145c08b80650a51 0x172e02f8ca885af 0x198a6c4c2b71765)) (q (w 0x3e4350466381aa 0x9fc10583489b17 0xf6429f420b85ba 0x363624c8d8a85bb) (w 0x10141228ccb02f9 0x2f343a84ccb880e 0xa7401b846c979b 0x3bc3504d8f81fa)))) (q (q (q (w 0x341b4845e8d43 0x2ba6005800715d2 0x2022155c1d70555 0x14441554d91832a) (w 0xd8e1b184669b27 0xe0e0278383113d 0x119e48c842516bd 0x261a1c1c0f70705)) (q (w 0x2d7e2d98987889e 0x1e326cac0f90821 0x1d8a6cbc7b51252 0x1a063ab87730d02) (w 0x20126ccc59b110d 0x8bc2b94d9b8bca 0x24419e8244845f 0x33342b081d304ae))) (q (q (w 0x16445cd45738336 0x332e665844a9b3b 0x178c39c8b1317b1 0x840534b138b62) (w 0x11a2012c379004a 0x145c1554d9f893a 0x36860cd8ccc8557 0x30e426482e91555)) (q (w 0x71468d89849557 0x228c45e89670ba6 0x259e18b8499114e 0x337268dc2510e19) (w 0x38439d4cdd8202 0xdec2e54da381a2 0x29e04680a69b4b 0x2132294c5170a51))))) (q (q (q (q (w 0xd9422c4da78b42 0x346d5c3691b53 0x10fc6d6c00b000e 0x247426c897907ae) (w 0x2b4a48ec1a50bf2 0xde422c4ad38cae 0x36c622784589b5f 0x22d26d9c0d10da5)) (q (w 0x164c1514db5818e 0x5dc240817e9b6f 0x1f52240c0911afe 0x327c5414d7f8b32) (w 0x327e17d8c2b116e 0xa1a6dcc5990fdd 0xc842c68dbb837a 0xbec136893905de))) (q (q (w 0x1ca402b883485df 0x16c419e8bd89b7b 0xa940e28c349b7f 0x18e40944c358546) (w 0xede4ee83b68c73 0x22e440083eb08c1 0x162c22c49dd8b62 0x12962528b9c9b83)) (q (w 0x116a6e1c4bf0ab9 0x6145e54a4f949e 0xaf415f87ae9b8b 0x371e6688c30857b) (w 0x1b426e4ccab0d5d 0x204c1bc46d18c8e 0x234407184610b26 0x371e6e38a549b97)))) (q (q (q (w 0x56a6d7ca231b5d 0x295254bc45f152e 0x38c4ee4dcd91ba 0x2fb40058da89b9f) (w 0x35442c580e101a2 0x6c467e880509b2 0x6c60d8897899fb 0x158c0ee839f09e9)) (q (w 0xe7e2cc886283bb 0x33f22b1c0b501d9 0x14fc2e341b18362 0x20042c682fb1b76) (w 0x25e62c58dae9003 0x159a67ec00b06d1 0x1f9c0aa830b18e6 0x30ac5414d51921a))) (q (q (w 0x2e846e18d409b53 0x36be25b8ac69a83 0x1ef457084bf1a99 0x6243a24d4d961a) (w 0x88c6c34dd18ece 0x375624584ca9ba7 0x361c3744dd7883a 0x4b42288b6a9bb3)) (q (w 0x23746dc412d88b6 0x4b663d812c96d7 0x118408280ff06c9 0x6646edcc7b025a) (w 0x2e846e183349bbb 0x305c1c643358b62 0x2614270822d07f6 0xc5c07e85d30532)))))))) (q (q (q (q (q (q (q (w 0x2c8a14cc4990822 0x2af4216893305c6 0x104606e8dda87f7 0x6540c787430eca) (w 0x36bc570442d8306 0x22f414c44e1866a 0xfea14cc8a71146 0x1ae42648c3905d2)) (q (w 0x2adc37886ef0cf2 0x26221fdc499117a 0x2aba4c2c4c7061e 0x6244564b23818a) (w 0x2e8607c87ce915b 0x305e397818d0e11 0x343a6d7c38111e9 0x37042e14d0f8f96))) (q (q (w 0xd0c1278cac9b83 0x92c48f4dc38692 0x1a446e182d51b0e 0x1ba44408c9c9bbf) (w 0x29bc0db4881831e 0x8bc2e241b79afa 0x1ba464e82d51b0e 0x108448f422f831e)) (q (w 0x1ba411782d50d22 0x10846ea422f831e 0x29be0748c6c923f 0x4b2247c67d091d) (w 0x19f641c892f1702 0x171264ec05d0255 0x363c30d4a15942a 0x32341b186f10cd6)))) (q (q (q (w 0x2af26bec6e71146 0x1bbc35c86e7117a 0x117c22886ba9b1f 0x1f4056802500ba) (w 0x97c58880910106 0x1dcc39680dd199a 0x110c21b8ae8804b 0x65c6ed872d004a)) (q (w 0x1dcc06e84c90306 0x1d546ee87b484bf 0x2ba655a88828887 0x113c09d8ddb152d) (w 0x132412f8183079a 0x11aa12fc77301ba 0xfcc35143cd8f46 0x1a8e24c84c9157a))) (q (q (w 0x1acc45188bd12dd 0x8ba351c4990d46 0xc0c3788679090e 0x1f92117c5a50dda) (w 0xdec6d080ad0472 0x49c23580bf009a 0x228c378863d0246 0x1f9621880930dce)) (q (w 0x25be21e84311515 0x131a545c03508d9 0x104254bc493090e 0x2c463b68abd8332) (w 0x1324263848714d5 0x34ce0708d329bbb 0x378659b834d14a9 0x364e3ea8d9310b9))))) (q (q (q (q (w 0x33da6d9c0e11b65 0x1dc604813301c2 0x2c4e5898d4c9bc7 0x36a403881a10eed) (w 0x166c58987c70e5a 0x1b9c59b842716ca 0x1bbc35c84c9082a 0x2e2c5284de58b4a)) (q (w 0x36a403b851d18f6 0x1ed46a58ae09bcf 0x147464783be9a97 0x2c346a58de980ee) (w 0x20e26f5c6e71146 0x166c6f587c71bce 0x132420a8b371bca 0x37962d286ef0d72))) (q (q (w 0x37966f285e31861 0x65c12f84150049 0x960c187fd031e 0x2c4a12fcb6b0f5d) (w 0x1bbc35c80251b5e 0xeac6f28de10b4a 0x178c0124b138b36 0x1bbc35c83ab1626)) (q (w 0x966f28de10b4a 0x1cb406e82671999 0x20e40c781970ee6 0x15ac2dd85e31576) (w 0x30246a54b138306 0x2c3412f818f1226 0x166c33e8183166e 0x37940c180251626)))) (q (q (q (w 0x169437388a3166e 0x1dfc666425f9bc2 0x241c3ac871301ba 0x38c5d8467d9982) (w 0x1dfe3d787131a6a 0x324c2e9822d1b0d 0x443bf83171012 0x166c1e386911afa)) (q (w 0x2cdc213867d05d2 0x2ad46f0811f03be 0x30e46c786e7117a 0x1bbc35c84c9082a) (w 0x37a43f4467d8b4a 0x132420a867d0532 0x1bbc35c88a3166e 0x1b9c12f856b1bc2))) (q (q (w 0x1b442a7467d8b4a 0x8b44498c71039a 0x2c0464985d301fa 0x22f44518db9062e) (w 0x15ac6f085a50dce 0x344096422d84be 0x2341ba83651a6a 0x1c4c22489ed0782)) (q (w 0x14742088759031a 0x8b414c87e900ee 0x2cdc12f867d0306 0x15ac6f085a50dce) (w 0x8b66f08db8825b 0x1b9c5b285991b25 0x4b459b80250b4a 0xa6650e87b4804b)))))) (q (q (q (q (q (w 0x1dc28e80e31991 0x153e3f487c90f5e 0xefc3de837b1515 0x1eb403b851d0556) (w 0xaae36288a30f6a 0x342411186ab1bb1 0x1a4432382ab01c6 0x47c0ef82e90d26)) (q (w 0x30e46c78ab50ad6 0x1bbc35c84c9082a 0x942cd854f156e 0x22f459b8de1025a) (w 0xaae12f85a50dce 0xc3c3ab80ef12a5 0x29a46588d0908d2 0xaac489848f0886))) (q (q (w 0x363c2638c390b36 0x47c0ef8b370b76 0x4b437786b91146 0x22f412f8ab5004a) (w 0x1aba12fc5a50dce 0x30246038c8301c2 0xaae3f487c900ee 0x10463ab84110f9d)) (q (w 0x1c643af80dd1761 0x65c208810706be 0x97c0c182ab031e 0x378459b812d004a) (w 0x1f044988d08804b 0x1c40d087770b36 0x2cdc23384270e4e 0x1ae42648415004a)))) (q (q (q (w 0x20ca096c5a50dde 0x374c6e1425f9622 0xaae07186911a12 0xd7e41989311bb5) (w 0x1ed403887771a11 0x3442208cc090e32 0x110e6e18d87062a 0x38c3df854f8d22)) (q (w 0xd7c20d842b0822 0xd7e20a811f03be 0x31ec52881050261 0x35b441987c11262) (w 0x1c8c155467d823e 0x19f420d842b0e1e 0x2cdc54b835f0342 0x30e4264811f03be))) (q (q (w 0x10ac66084108557 0x166c155891304be 0x19e459b812d045a 0x132420a80250de2) (w 0x97e2d286ef0d72 0x4c2155cb810255 0x24c463d8a510216 0x1f746b688330f82)) (q (w 0x1664415435f823e 0x1dc5c081308823 0x4b437388a30822 0x361a355c5a5166e) (w 0x1ef440483470196 0x1a444a281c3061e 0x249c49187bf0efa 0x1aac07180e101a2))))) (q (q (q (q (w 0x2a5c2cd835f0836 0x1bc433c811f03be 0x36e461c86e70d8a 0x1ae4264825f025a) (w 0x16946f080250dde 0x1e5409840cb966e 0x31ec06e81c388c2 0x1f746b688330eda)) (q (w 0x1c40d6435f823e 0x3bc5cf87190ebe 0x166c48941ad88d2 0xd7c21581ad0d57) (w 0x1ae426486e71146 0x2ec20d6c5a50dde 0x32c0d6435f820e 0x9459b825f025a))) (q (q (w 0x38c5c08bb08197 0x634389859b0f5e 0x169437388a3031e 0x15cc48387c6825b) (w 0x6b63aa870f101a 0x2b41f4801b0111 0x95c0e98071014a 0x1c2c3b382010122)) (q (w 0x166c0d680851a12 0x60c45e88f50702 0x941d5812d0dce 0x65c2d28b371bc2) (w 0x295200dc0cb045a 0x36e200dc01b01c6 0x279c3574025831e 0x3743c0810710c2)))) (q (q (q (w 0x1c2a042c7590f92 0x2ec2044c75706be 0x218438b40d981b2 0x1c44390810719ba) (w 0x60c0448cbf01b2 0x2cdc47a8381032e 0x42c64785ca825b 0x3c3ab870b03aa)) (q (w 0x4b407080d101ba 0x6c0128085032e 0x169437388a3166e 0x6e06581831bc2) (w 0x963f48b8112c9 0x1c4c01280e31a29 0x1b9c451818f031a 0x1dc15540258b4a))) (q (q (w 0x943558b370822 0x37842d286e71146 0x6e00d80cb0306 0x961a9830f1529) (w 0x29542cc834d0fdd 0x21600d8b37056a 0x1664065ccb10ec9 0x1c7c1af87d4825b)) (q (w 0x109c52a859901c6 0x6360428b370992 0x1f540778cdf10b9 0x29542cc84691126) (w 0x2140c686b31146 0x364387418d966e 0xaec48980891962 0x214116818f032e))))))) (q (q (q (q (q (q (w 0x6e00d8b37031a 0x38c03b8c7b0385 0x166452a882b0faa 0x6e042801b166e) (w 0x184a042c1831bc5 0x14944e340318062 0x13843dd40898a46 0x17742a08d4d184e)) (q (w 0x2b3c16a8343061e 0x178c58685b1173a 0x1d6c038872c81b3 0x309c6568875049a) (w 0x361c0dd86e90686 0x375c32986910d9e 0x32c468487730446 0x220c3e3892f10d2))) (q (q (w 0x77c59b856b01b2 0x125c24c8491023e 0x1bc433c801b0926 0x1bbc35c86e70d8a) (w 0x166c11682b50b4a 0x6366c38dc281b3 0x6ee6eb81ad8d22 0x32c2128dd71bbd)) (q (w 0x166442f87bb10c6 0x125c08f81df0b62 0x1bc433c801b0926 0x1bb418186ef0d72) (w 0x166c11682b50b4a 0x88c0dd41c381b2 0x222c6588d090ee6 0x70c44187c7125e)))) (q (q (q (w 0x19e435c859b01b2 0xad42d286f10dde 0x47c0ef8b37045a 0x6c24984970932) (w 0x6ee59485a481b3 0x36452a88f31afd 0x36600d84991862 0x63c2cc80cb0f75)) (q (w 0x32e06c859b045a 0x138a06ccae10f69 0x15042bd83bf06f6 0xb541a1830f0bba) (w 0x14742f18acf1172 0x2e746a680d900ee 0x6b206cc5b10bc6 0x34243af8223123e))) (q (q (w 0x20cc3da89231962 0x6b608f81df105e 0x1c8c07181a11811 0x247c2a741c38f7e) (w 0x244c6608c0884bf 0x19f41a581c304be 0x77c59b80d9035a 0x124c24b8491023e)) (q (w 0x19e42d880cb0036 0x1ae437386c50de2 0x169437683030dde 0x3662cd822d056a) (w 0x6b63da8cb10ebd 0x60c0c789131812 0x2cdc116859b01b2 0x34cc60440d98196))))) (q (q (q (q (w 0x1dc0d188cd1906 0x222c0df85828347 0x3fc082825f0d76 0x342409886790d72) (w 0x24bc2d286f10dde 0x63c2cd82b50f8e 0x68c3fe8abd0ee6 0x364441883900ee)) (q (w 0x126408f81df166e 0x32c00d8493092e 0x1df419d894481b3 0x38c07080d1124e) (w 0x28ac2c988128387 0x33dc08383750f5a 0xa6403b81c30262 0x3640658b370b36))) (q (q (w 0x202418789448387 0x24bc16f86bb0576 0x4c43b980e101a2 0x41c55e87fd010a) (w 0x20e43f180770346 0x126406580d90386 0x17b200dcb370036 0x3e459c408581f2)) (q (w 0x15c41f0848e8197 0x13241d6846c81b3 0x1fcc4a487be8347 0x375c63b81a28387) (w 0xfcc2438aae83bf 0x13242638c3908da 0x31dc2118dd48533 0x18a40ef805b0532)))) (q (q (q (w 0x4c06086130c22 0x1fdc51d857080b7 0x2abc56788cf07c2 0x77e2d885bb0996) (w 0xa664a48b870ea9 0x2ae450a8d290c61 0x1d643d7894b159e 0xc3c0ef84c50532)) (q (w 0x29dc24884970926 0x16c6878003191a 0x2fc00988430386 0x17ac2dd8123024e) (w 0x70e07c85b10522 0x2e1c1ac826b0e15 0x11820efc32f0bce 0xa66074866d08ae))) (q (q (w 0x1d643d785c5159e 0x6240c98d0f03be 0x1ae418181c30306 0x1bb4335863d1146) (w 0x169437886e70dde 0x16ec2cd88df056e 0x16c42e4801b166e 0x2b8419a8a408387)) (q (w 0x97a0efc5e3161a 0xaae14885eb152e 0xaee074819b18d9 0x106c38482ab0e5e) (w 0x13240ef874b0856 0x1bbc35c86f10cf2 0x70c66185a50e8e 0x166c00d87330522)))))) (q (q (q (q (q (w 0xc1c14c85c483bf 0x1d2c155872f0533 0x77c248849715c2 0x16c459b87470e66) (w 0x1bbc35c86f10cf2 0xa440e18cc30b4a 0x1ba20efc59b0036 0xc62e81450132)) (q (w 0x323426484c70346 0x1b9c45182910bd6 0x4c2d286ef0d72 0xcbe2cc885e8347) (w 0x1b9c45185bb00b6 0x18f409386ef0d72 0x1d5219ac5a50de2 0x252c66943599a6e))) (q (q (w 0x16c42f1855d06b2 0x1f0414c876c86b3 0x16c42f5833506b2 0x19ac42181a30922) (w 0x1bc431e8b79024e 0x166c0ef80f90b4a 0x70c00d82911986 0x10945484335966e)) (q (w 0x228c060805b18ba 0xc0c37786b90dce 0x31ba1acc0130dda 0x2d7c0cd87e51902) (w 0x2ccc3aa880d0e1e 0xd7e37388a308d6 0x1bbc35c80d90995 0x18aa06cc6ed0606)))) (q (q (q (w 0x1da451d80d9084a 0x29dc187835f0532 0x15ac1a583590006 0x124424b8493066a) (w 0x2fc42180130346 0x77c07c8b79024e 0x16c42f58b370b76 0xc0c378863d0cd6)) (q (w 0x70c66185a50dda 0x3662cd801b0522 0x63c3998a6f0e5d 0x166c06c8183032a) (w 0xbba06cc01b0386 0x9ac01241a38bf6 0x70e00d8c64804b 0x1dcc072859b0f8d))) (q (q (w 0x126444187fd00b6 0x49c05f884308d2 0x18f445186b90246 0x1bc437386ef0cd6) (w 0x70c15b80f90b4a 0xa442f58b370b76 0x9460b405b81b2 0x166c39982fb1962)) (q (w 0x60c59b85a50dce 0x1d4424c873700b6 0x1712012c01b01b2 0x17c04680a5043e) (w 0x3ac06b858d0dfa 0xcac1908d091b76 0x32c460b826b06a6 0x94158873305f6))))) (q (q (q (q (w 0x60c00d8b370e6e 0x3a4072402580b6 0x3963fe87730f8e 0x7341c6867f0c91) (w 0x16946c586e683bf 0x332a10fc025056e 0x2942fd896f07d2 0x2340e2825b015a)) (q (w 0xa74187805f151e 0x9ac0b18c7d0d76 0x394180866316be 0x12643fe87730e5a) (w 0x1bc4335821f0922 0x3e40c481930b4a 0x16c0c18025056e 0x9606c8b370986))) (q (q (w 0x1b9c45e80d91799 0xa440128cc30b4a 0x3654618405b8036 0x169437388a300b6) (w 0xa4406c80251986 0x2c944be40258036 0x1d6202dc273060a 0x1c67e40d9865a)) (q (w 0x192c0e58b5a81cb 0x8bc6ee856f0496 0x106c26386e70d8a 0x169437786b90992) (w 0x2a74440421f857e 0x19e454b83fb0d22 0x228c1b188bd0de2 0x1bbc35c8c390dce)))) (q (q (q (w 0x8be15f86a30b4a 0x96e3e482690fb9 0x2ae412d805b0b85 0x1664270425b8b62) (w 0x29542f18b0d0bc6 0x9a448187dc84d3 0x1b9c451846901de 0x295412d82bf0b4a)) (q (w 0x96e0e18b37004a 0x1d5a10fc21f0fa9 0xd2c388821f0576 0x96c2d886ed0606) (w 0x1b9c451846901ee 0x37346dc82bf0b4a 0x87e0e18a55004a 0x87c51a8ccf1479))) (q (q (w 0x1b9c451846901de 0x37346dc82bf0b4a 0x87e0e18b3714aa 0x9cc15189a91339) (w 0x87c3ec8ce900b6 0xafc2d286e70d8a 0x9459b8dcd1b72 0x1f7210fca550386)) (q (w 0x9459b87c90346 0x17ec49c425b94aa 0x29546dc82fb1a7e 0x96e12d839f166e) (w 0x21a2134c0251afd 0xa662cc846912da 0xaa42e281d51a2d 0x35c14c80ef1472)))))))))) (q (q (q (q (q (q (w 0xbec5528aad1a7e 0x29546a7856b043e 0x9a412d8db9166e 0x36441878ce684b7) (w 0x1a6a14cc2bf05aa 0x16042cc81f903aa 0x171402686090afa 0x6f451c81290b86)) (q (w 0x253c4ce80bf01ae 0x130c2d18d4f0532 0x1694378863d0682 0x3bc13482b1857e) (w 0x87c12d82bf0fb6 0x87e52a81c3166e 0x96e2f38a7f14c5 0x1c9419d80d71b91))) (q (q (w 0x96e12d87c91a9e 0x1c942a980d70d75 0x96c3f187fd1a9e 0x18542dc425b8922) (w 0x253c4ce80bf037a 0x9a415dc27300b6 0xafc2d286f10c7a 0x295410f849904b6)) (q (w 0xbbe0e18b37004a 0xac4196c1111ac9 0x96c17787e31a9e 0x9459b821f0932) (w 0x87e5cb8a550386 0x1a8c54b81b7045d 0x1b9c45186f10c7a 0x1bbc35c8c390992)))) (q (q (q (w 0x21720dbc2bf0b4a 0xac610f822f8b32 0x2cdc1588d3d1b71 0x3bc3ed42b194aa) (w 0x2b3a177c86f19be 0x6dc43a405b80b6 0x1f6c0778cdf0ece 0x22f4177805b15d2)) (q (w 0x16e15f85a50dce 0x1694378863d0575 0x35ec2e141b7857e 0x3bc66f829910ea) (w 0x15ac0db86090fb6 0x169437388bd00b6 0x168c1588341057e 0x32c410f81c30986))) (q (q (w 0x16e59b8a5504d2 0x6dc43a832d19bd 0x353c02d849904b6 0x70c0128b3704d2) (w 0x16e5cb821f14aa 0x34520dbc32106a5 0x6540c180d9170e 0x9a40e1805b0312)) (q (w 0x60c12e876c843f 0x2554307872684b7 0x96e0c1825b0602 0x60c13388930fd1) (w 0x2a3c2bf891484bb 0x3543578b210be2 0x974666853901ce 0x169413786e71146))))) (q (q (q (q (w 0xaf43ac87130fee 0x6540c18b3704b6 0x70c02d81930312 0x166c687425d84d2) (w 0x1cb453f89a084cf 0x166c307870e8533 0x20c43fe426784ce 0x87c12e8267057a)) (q (w 0x6240ca8183166e 0x9a40e1805b0326 0x96c55d89e4843f 0x5c468f425b8b76) (w 0x364194833b0e26 0xa6206cc1830b62 0x3643b987fd0602 0x124424c825b0ad6))) (q (q (w 0xc0430740d98306 0x87c6e887f10e42 0x6c59b8b3301b2 0x6240ca8183004a) (w 0x9a40e1805b0326 0x270c2a989008037 0x6c3e58cb1129e 0x16c0ca818904d2)) (q (w 0x1d1200dcb370386 0x14143f740259666 0x6c5998d6280b7 0x2e2c0df8cfa81b3) (w 0x1dc68481310b06 0x2cdc3a18d6b01c6 0x6c27d84df09ee 0x68e0d187ee82e3)))) (q (q (q (w 0x6c27d81c3966e 0x178c58684e0843f 0x21a212dc01b09f6 0x6c07c84fb0f12) (w 0x36412d8171043e 0x5c600d84df18a2 0x70a10fc0e31ad1 0xd0a0e1c0d90b32)) (q (w 0x8ba12dc6711282 0x109c66d425d9a62 0x1acc0e284c903f2 0x1d0c415896712f6) (w 0xc5c5c482470b32 0xad427b88250932 0x99c10f8c6484cf 0x974117801b166e))) (q (q (w 0x9760e1817101b2 0x1cd43eb821f1161 0x36400d8b3704ba 0x2ecc12d425d82e2) (w 0x16c42f18739061e 0x1e2c618425b857e 0x9746bf822f04b6 0x1fda0b8c1710386)) (q (w 0x25441a6805b80b6 0x11a42b6862084b7 0x1acc264859910c6 0x2dac40c84991b1a) (w 0x2cdc00d825b01f2 0x5c406c801b1042 0xe6407f836684b7 0x32640fc823909e6)))))) (q (q (q (w 0x1dc684813103a6 0x15cc3b2423981c6 0x10ac20d871f0556 0x1acc5bc84c9017e) (w 0x2cdc6c586710c66 0x141442f80f9056a 0xdc0ef425d8036 0xa6c14e846b062a)) (q (w 0x3e415a88a3114e 0xa346ce8ac6806f 0xb4c2e281bd0a7a 0x2de43b280bf16be) (w 0x19c431986b304be 0x124c277897d006e 0x217c12e8491092e 0x20642d8839f0a0a))) (q (q (w 0x8e44a880f90f16 0x13fc62384df0756 0xad400d84f7166e 0x3640b8825b1042) (w 0xea201bc5eb0036 0x11244f683bf0086 0x35ac6b38b1f00ee 0x6c59b846309ee)) (w 0x70c0cb81950306 0x43806e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(12,20856405592772658254225414),(13,1139477233158332503),(18,98966247882776),(20,896324638145159302),(24,14647012053542475210756),(26,108209708009455643145977879),(27,9334872222956178300960),(33,76473450457196801278353495),(36,1035941177416278183),(45,1080969471806218304),(54,905323041642455173),(61,386605299501656585157741767432309592686596),(66,12618036865012607672345),(68,1657456611449176144),(83,7674566190327542120583),(88,19949194611138482535448580),(91,38386973832963681350451225),(101,693272718202672635502240440345),(102,999887088743817363),(114,981900731069595794),(146,84627500849874128328622087),(150,139100368609308),(160,96717496956336108350971925),(163,9408979015306290380975),(169,62870636581021727692275848),(177,846764701413154949),(180,1004406081533935756),(189,139103321989289),(198,67132504438017907927222610865932206109),(207,123709488234653),(209,9335137968324373938240),(211,1153060605781270673),(213,1153045212618522793),(214,1139520661719777308),(216,9445872508401511571609),(218,1315079681447600132),(219,869298093988085920),(221,194071923327032),(224,1376313),(225,9335137935334193160256),(229,1324087980348203014),(230,1324114368627269638),(238,1040455772629491847),(240,76471236595698683505442950),(241,314470925933311835585707712529),(254,8194885799887981708993058002346016),(255,307041168527758110209454997532),(257,633898146676441616215547707565),(259,12483674284),(261,792374714829082662683344633876),(264,9408969986663605567636),(267,76169411045732989051043988),(269,37272551695187691657453164375678201947836954255426),(271,76473450461710850293309593),(277,1324114369768120326),(278,10268647488),(279,15436030054),(283,68009752131199995640807559),(286,4612122917624860639254),(287,2576118588146974635031855737389060),(289,131957436235919),(303,32156604294336873187008631993215293213108999553053),(312,8855301951524280041616),(322,626455393059973521956687487112),(358,8191286701821307068551),(360,1153061707239088283),(361,1148517422460141725),(363,76775645023126360302100615),(366,131957301542989),(372,12987079838376621506589),(374,106115557081245),(376,103915996954781),(378,139100905914525),(382,1148557009979449534),(385,3481969),(389,7084410015749225414812),(390,99516809379987),(399,106115691372716),(400,12953575596),(401,240188780329855988082560630792),(402,1008906931979452512),(406,1144014920800567422),(407,991339),(408,12819292332),(409,140200551833772),(422,106115020169369),(423,13490094214),(424,1466516),(430,1153060605781311648),(432,1153061709319487599),(434,108311694327940),(435,109411205955716),(436,116008275722372),(437,124804368744580),(439,129661463572743782413180940),(444,112163609419908),(447,1612350795918467145),(449,28412966823206172338888711),(451,34155954870289456265691158),(453,12027664488512367419398),(455,12027736550504854511622),(457,8781695141206782714022),(463,16107118704),(465,4665484109443757495728421985124487),(466,963883583378350214),(467,1035941177416278150),(474,99135754586070623149162501),(475,2109568691251538389290972765929480),(476,2109568691251464602314677927723016),(478,1044947826982305928),(483,15053020595190753755202),(485,112709740839044),(486,123625283020393905364606980),(487,113809252466820),(488,140204712976609),(489,1040433780048076967),(490,120406322233476),(491,1794248),(493,99135754550044025355288644),(497,1860056471602651158),(506,12101951378661038481481),(508,32040297616812779986280454),(510,15237582624165011775561),(511,108211847831768195266109472),(512,33249297426092078395867158),(517,118211594543254),(520,13422764104),(527,114912388489348),(534,905278507192950817),(545,8194885795656482901272291365355549),(563,36574175444404036694376480),(567,103367843486942513972305945),(571,1040453574142902404),(574,15053034108739421585474),(576,42207532655818064223487422742362464392),(583,307041169708493860410606764060),(592,12913288357382778961998),(594,77380661420846272550281435),(608,628941247698974383220416757902),(618,1148557009308360864),(619,9445818456958974943392),(621,1884387),(627,108209708009455643145977862),(629,227054990180374),(632,33551454927356013437829124),(639,131956831363177),(646,140754200436967),(647,1085494518957596873),(649,1144046262788145329),(652,140754200436937),(659,279807395833728110513388732462),(660,628946084029451135896951783559),(661,38387195238940657437827097),(662,279796514173050885457527865361),(666,4685981958111276752969),(669,140750441906321),(671,131957301805228),(674,14093884491596093440062),(675,13208377720715449131055),(677,549917408730844399409418070984073171796000),(679,3568273057008844520987282489614879135558271005),(680,13503584176538181550126),(683,262474119257666047147497807878),(689,6641530511650326749316),(691,77380661434356521609183406),(692,1040442026653720711),(699,911162256478245234053829091376),(723,140754200436905),(732,1148518522240204950),(735,1153060609606942929),(736,1117024657037140041),(741,7305671852795540676743),(757,1491011),(774,1751936540138848260),(776,1769950938648330244),(777,1787965337157812228),(778,10330856755609555116052),(779,1751958533056086060),(780,1823994134176776196),(781,1842008532686258180),(782,100617461874836),(783,188574767759422),(785,11843318661460032880688),(786,1265542285307985942),(790,3318029),(791,3547409),(792,88514981232656),(795,3449113),(796,2109568691251538389290972765913096),(797,3514649),(798,3547417),(799,3416349),(800,3547421),(803,3252519),(805,3350823),(806,14905541226988472623148),(807,8781474434586324025489),(808,1783483730447679532),(809,14499618272979467206722),(810,1819512527466643500),(811,1842030525603495980),(813,18610672720312785016853349397329739785),(814,11252991316006586122306),(815,3416373),(816,3547445),(817,103364831715475),(818,3449143),(819,170982581846078),(821,3547447),(823,1035941177416278159),(828,3547457),(829,3252551),(831,3318087),(832,9334755132114578358300),(835,1540278906014588953),(836,3481929),(837,3514697),(839,3318111),(840,14942340130748496445506),(841,14610298737421724516418),(842,1400689310483095607),(843,80273342496875),(844,92368775725188),(845,80273342496868),(846,981897982156275784),(847,1148557009375576286),(848,227059285344343),(851,12987070831177568067609),(852,31133049917342388127719446),(854,311992929939422362203222278210),(855,864771401797632064),(856,1134987379439861884),(860,3514721),(861,1143994578694602878),(864,3416421),(866,3383655),(867,3449191),(868,3481959),(873,1080944183911415920),(877,1153027619626450960),(878,279807698323500492044639010848),(879,7010555477762455486575),(882,963850593599782998),(885,139101174472878),(889,819735405523927094),(890,1035908187637710950),(891,3416445),(892,1116972980930379896),(893,14130714927699797540944),(894,684627416702812184),(906,106115355779241),(925,1008886589873487968),(932,12282208403),(942,1148554259388268664),(949,1720444884026400827),(954,968389378672681031),(956,4685981958111478079561),(957,12987070831176628568093),(958,810728206269186100),(961,869298644213735593),(962,8560329705973458739335),(963,16108069005),(964,4685909891719199383574),(965,4685909891719199383577),(977,15089828501747556081668),(984,9408924972660920205478),(985,13490167941),(998,38387453493357689371549721),(1011,140754603188397),(1018,1860056472676524126),(1024,77380587588813637922758825),(1026,140754468864148),(1028,36573843258877928788131872),(1032,8855473082259450224692),(1033,99517749076101),(1034,824258248953725061),(1036,1144046255204147305),(1038,118211594494087),(1040,1080963974248079414),(1065,108203546837467972772749385),(1078,12987070831176427241489),(1084,1612345848116011055),(1086,84122706968709),(1090,1012738319093439244299231444996),(1097,1540287703718486089),(1098,1540287703919812687),(1099,8560158547195238596744),(1100,2892057),(1101,104465887043734),(1102,109959283875945),(1103,232759024105024499357919133704),(1104,1148536116574019785),(1105,3383639),(1106,140204713017569),(1107,3383607),(1108,18740416487078581047050260),(1109,1071984270166614182),(1110,693275741660924309344107044884),(1111,1720444884228038718),(1113,1265559328744988697),(1114,28412966746631784064270356),(1115,140754468757692),(1117,14429659231),(1118,3383679),(1119,84122774044758),(1120,1013428127551529110),(1121,118210990350469),(1122,140204713124076),(1123,1157564209166024768),(1124,1157562001754161216),(1125,123706400776327),(1126,106113140965512),(1128,14094344345),(1129,140754200109225),(1130,1157565308677881920),(1131,1157562001888608320),(1132,140203706269883),(1133,140204713124028),(1134,140204712665269),(1136,1589827299149684758),(1137,3137889),(1138,38387564200849228897583136),(1139,9445881516150925017260),(1140,140204713124072),(1141,1855536379099480096),(1142,1445708813008764960),(1143,1157494381789249600),(1144,1616848896913907734),(1147,194070111248454),(1148,70126220757662196286144644),(1149,240188175866986729659374632992),(1150,240188780329896536974230421536),(1151,14094541001),(1152,99515802632220),(1153,140200014946454),(1154,122060220735623),(1156,11437526296993122934822),(1157,3137857),(1158,140204712927420),(1159,1035951067718557792),(1160,7010469897823791005838),(1161,84122639171612),(1163,13758963860),(1164,1693419987928686648),(1165,58337386136381010359820311),(1166,139104395993241),(1167,12987016787980898795549),(1168,92369245610036),(1170,13208332683068834390054),(1172,16711753897),(1173,1116976830227611700),(1174,1134991228737126452),(1175,1143998427991883828),(1176,1080948033208582196),(1177,262470492037476332793191841836),(1178,824256599686299783),(1179,12617949331),(1181,77078356169944825498869880),(1182,31435871731111196889497625),(1183,1153060609606557877),(1185,1761428),(1187,1153060604975915181),(1189,140754468380829),(1190,1153060605445677230),(1191,103366375415956),(1192,1080947481573662744),(1193,855784546259771542),(1195,1139532766213980314),(1196,1445725306958438462),(1197,3579091739247999451158),(1198,34155733495849772466307094),(1199,1040445326731427912),(1200,13422796872),(1201,13422362677),(1204,138548666081304),(1205,100617461989529),(1206,1544804498760589406),(1208,3449161),(1209,257520848090832965900827885576),(1210,257520848090832965900962103304),(1211,1153061709319880926),(1212,16845996232),(1214,139100905971886),(1215,1376381),(1216,100617461989524),(1217,10201571352),(1218,7047228246642347704352),(1219,137453853434013),(1220,194072325898302),(1221,628940642424331268322118254734),(1222,3514711),(1223,14094442976435948740702),(1224,100616858050695),(1225,240188780772618394743259725856),(1226,12987016787981905764384),(1227,140750441808029),(1228,10330856755609555116040),(1229,34156213156237184156049425),(1230,103366375415972),(1231,1134991228871409788),(1233,257520848017045989605989679112),(1234,1080956276055875657),(1235,99136086640987943144570948),(1237,34156139369260889183625233),(1238,13023869734385554604100),(1239,1157565308677881968),(1240,1157562001888608368),(1241,140202431103133),(1242,15827774833589406449732),(1243,103366375415941),(1244,99517077823622),(1245,139104932995241),(1246,2695449),(1247,900799097895395409),(1248,756683907134595081),(1249,864776896871931929),(1250,197370860912702),(1252,160950341060645181805954252820),(1253,160950945523554989120541605908),(1254,1153061709319880894),(1255,84627500849877976820645893),(1256,84627500849889522162540549),(1257,106389641590200916993515552),(1258,12214255669),(1259,12885426229),(1260,138551350526005),(1261,29319919505397767626555414),(1262,1153061709319897236),(1263,16912810037),(1264,1144031964371361887),(1265,137454121574547),(1268,96718234826099057001496593),(1269,279803768798001336046537932822),(1271,986391683225854100),(1272,14899929238),(1273,139654889193525),(1274,1212485),(1275,35725111997507174187946467730003271688),(1276,1126024166086426771),(1277,767556375848779145243385061398),(1278,16912449657),(1279,7674638264415596716168),(1280,1720444884228038750),(1281,13245334264205454065726),(1282,6936754982421794029713),(1283,16711950529),(1284,9150553435095270719608),(1285,2109568691251538281200733216997384),(1286,1720444884026351671),(1287,99517749067924),(1288,16711999689),(1289,1153061709319749815),(1290,76473782543629425476608148),(1291,16711688360),(1292,1044962122310148135),(1293,104465887043719),(1295,9334921796641771782240),(1296,38387564200849228427616281),(1297,1720453),(1298,6936759492618692567188),(1299,8855401035659521876039),(1300,1044962122310688903),(1301,115461875736729),(1302,99136086640974748669059080),(1303,1013430327111630998),(1304,9298023808193663434908),(1305,9445881522745175892149),(1306,100617462079638),(1307,11843201542577732378649),(1308,9335183005420965167254),(1311,2064505),(1313,968374537145360519),(1314,9445746381770804527273),(1315,8486358058452854882472),(1316,1153054010859307215),(1317,1153061707238981804),(1318,139100368994457),(1319,9445872508948314390676),(1320,99516071067780),(1321,12080586852),(1322,1474681),(1323,1148557009308360914),(1324,115461677079162465094197310),(1325,106389641527147772022104089),(1326,103366241173637),(1327,99136086640987943144554504),(1328,1616862092798517342),(1330,1148557009911996597),(1331,14647012062339038109700),(1332,1720444883154198590),(1333,123314603042287727034376258),(1334,111225344864159682825683021),(1335,1148557005348405405),(1336,139102919516317),(1337,118209647976595),(1338,4685909895569302077472),(1339,11437260579666835742739),(1340,118210453495986),(1341,9150553440594842026038),(1342,14429888669),(1344,77078171589914098054824056),(1345,1153060604975890604),(1346,14094344325),(1347,14942159953224739758086),(1348,13208440776058035019846),(1350,11437373172956122243091),(1353,14094467093),(1356,7748533334249726804125),(1357,210015244132399),(1359,1148557008301613246),(1360,11437233557518913232918),(1361,869298644079050780),(1363,36573843218329037118275592),(1364,1135029716073300092),(1365,65803925514002631188525785215066701853),(1367,168797668150216573936684183442075429158916),(1368,140754468438195),(1369,9445872482560035291284),(1374,13490167961),(1375,96718751605150747711701024),(1376,108312969494662),(1377,99135754568056224505602065),(1378,815233455163998308),(1379,119860593524836),(1380,3088713),(1381,118210654806173),(1382,1720444883154100286),(1384,8043748802220925706372),(1385,277332120402588641210264829996),(1386,1044945627757215825),(1387,1148557009375109293),(1388,981902380337037398),(1389,1148548762098712766),(1390,1860020734723022870),(1391,1482899),(1393,9408979025199076122792),(1394,8560302670631597645960),(1395,17114800369),(1397,77380661366798129219485894),(1398,122408425186410819356295234),(1399,119688342092277903713206338),(1400,1144046262788169905),(1401,1148557009912316094),(1402,869294244891959444),(1403,9445633791779783901200),(1404,1080983771162443888),(1405,1445689569004937238),(1406,109413554888838),(1407,118211594543305),(1408,15237582597774652137494),(1409,115461875736723),(1410,77380661420845722727334094),(1411,314470925933212750347128668192),(1412,1013429776953188487),(1413,4685968444013859799072),(1414,1153061709319905485),(1415,7674638264415596716172),(1416,1080974421756084252),(1418,99517749117085),(1419,6493974569610130817159),(1420,7261894951168312287176658507915296),(1421,130305551278212),(1422,11437445232199427612719),(1425,168797668150216573936684183444274720972806),(1427,140202431144134),(1429,1376309),(1430,16980582625),(1431,2064552),(1432,17114800353),(1433,1892532),(1434,16912810085),(1435,1376377),(1437,1860056472676524094),(1438,1139543211977195728),(1439,1139548160853377249),(1440,188031454339142),(1441,139103321784440),(1442,17181245560),(1443,38387564232378275183968326),(1444,5192893617573409702023919610232966),(1445,92369245610109),(1446,1035941177416278153),(1447,17114800321),(1448,16980582593),(1449,109962438058089),(1450,9933234309),(1451,2039913),(1452,824256598612541575),(1454,139104932397120),(1456,131952670613609),(1457,815239503753126021),(1458,1860043277261791305),(1459,16980582641),(1460,111225344855152483302383633),(1462,8486470663288422318214),(1463,87971198992519),(1464,10268844167),(1465,12148170905),(1466,1080973868241920017),(1467,16979919001),(1468,84628386334138555909193748),(1469,87971199090823),(1470,14698446996),(1471,11437373172956122243097),(1473,14430027926),(1474,96716463925153332906426393),(1478,16712081601),(1479,17614238560735380151456110419145769004),(1480,1761476),(1481,72845344589573134576918664),(1482,14899929223),(1484,8264843959344669401113),(1485,9408884439714182586569),(1488,7379517332449589927959),(1489,1697904892972556313),(1490,136905372737705),(1491,1761413),(1492,86321931649160),(1493,1040432131183288470),(1494,232759024105024499357919133716),(1495,11437260579116945711126),(1496,761192459732680849),(1497,15237402452140289875993),(1498,19647332235249631732432918),(1499,1612420065218322502),(1500,136904768757953),(1501,16711999657),(1502,14093884491596093202487),(1503,118211594215559),(1504,122060220809351),(1505,131957301747884),(1506,1040453574143393927),(1507,103366241173657),(1508,9335137999112780685444),(1509,84627500849877976820662289),(1511,1148557009912447198),(1512,15235317908),(1513,14430085321),(1514,12987016787982039588881),(1515,8191322758109539254407),(1516,1153060609606541486),(1517,14429692057),(1518,14429888665),(1519,226507516346424),(1520,792726454291046533),(1521,138003609215111),(1522,96716463925156082222342169),(1523,123709488177287),(1524,1212563),(1525,1139548159779283125),(1526,140754468610253),(1527,38387453493361538668937248),(1528,11437553318590417379350),(1529,111225344864159680946511889),(1530,1720444884026400823),(1531,16712081577),(1532,1585389670891126816),(1533,8560329696078257004680),(1534,96717644530288698296041501),(1535,1035949974515990728),(1536,1040442026183917703),(1537,122060489285782),(1538,100616455241875),(1541,17114833145),(1542,689133216293068936),(1543,1945624865596563518),(1544,31133566520765789206003734),(1545,4888635188481643205678709427503273),(1546,1139547611097202752),(1548,116010624778388),(1549,13577312602188096593959),(1550,137454390231218),(1551,1153060606586691772),(1552,9445872486409399926916),(1553,12618036865012607426579),(1554,11437256077716543168550),(1555,13208364209366677250121),(1556,1148557008368713906),(1557,1153060609002479789),(1558,1153054010859307209),(1559,1540282755445891091),(1560,17046683769),(1561,115462077063302),(1562,470472529852196690280275697737),(1563,138553498312800),(1564,1585320401457225760),(1565,15436062822),(1566,16913317990),(1567,1148555359436914863),(1568,9335065917328211648672),(1569,16644022392),(1570,16913465464),(1571,131954818097257),(1572,30830043577577798159613956),(1573,15033376864),(1574,16644833376),(1575,138553498476640),(1577,138555109081189),(1578,16107044917),(1579,9298059812248247607377),(1580,138555109081141),(1581,16643981365),(1583,111225344864159682557190192),(1584,1008926177124515936),(1585,99135754568063921825587268),(1586,10201538584),(1587,136349643218968),(1588,122060220588179),(1589,1044931881915957381),(1593,864795044384989340),(1594,8560329705974398263431),(1595,119687567288493311217205314),(1596,13503521126143398363185),(1597,13490135173),(1599,1080949680596918300),(1601,87971199082632),(1602,119860593524861),(1603,99135754595085519656919108),(1604,15237402448841687744537),(1605,13577312604388730724423),(1608,628940642682630724100044357767),(1610,104465887043750),(1611,38387564200849228897525792),(1613,1540287703248461831),(1614,5903647236803349586055),(1615,633901773564576409950182875302),(1616,1265568125979009046),(1617,7261360160767892067384578992553988),(1618,15237506058024617959497),(1619,15200626076827186176032),(1620,7305658333200229924999),(1621,104465886945415),(1623,1035947774888738918),(1624,16980025501),(1625,119860593524904),(1626,9445872482560505159849),(1627,17114325164),(1628,756690507694350397),(1629,824241753930367076),(1630,100615448461412),(1634,6494042131851214160008),(1635,9445881522749269598391),(1640,1148557009375469749),(1642,9445746390018484174948),(1643,9445881522747994521775),(1644,1153060609606459566),(1647,1040432131384615062),(1648,4685909894469454659606),(1649,84627500890423567606513681),(1650,1927610467087081566),(1653,108205613165573941303795816),(1654,123707340300436),(1655,1116993323036344440),(1656,279807698175895012607363776544),(1657,1116976830361927800),(1658,6288240249850220504047604797194247),(1660,9297920205609078169724),(1661,689133765109252196),(1663,3023169),(1664,1589840493758914615),(1665,11437553330685716389913),(1666,1909596068577599550),(1667,13245334264205453828151),(1668,1139510223205376148),(1669,12885925952),(1670,13613989894462047125536),(1673,140204511453359),(1676,8855126289145694027888),(1677,756683909819277361),(1678,108203546837467422882717769),(1680,1143998428126150782),(1681,4685968447862754230310),(1682,1035927981732978822),(1683,13577744987886713684072),(1685,1153054010859167904),(1686,111225344864159682556985361),(1687,96718234970215894479208465),(1691,1153060609606402205),(1692,240188780329896535874450358289),(1693,869295345343234214),(1694,9335092938926110187689),(1696,1153061708514320556),(1697,8892267488468502978696),(1698,1860056471401144375),(1699,140752589545673),(1700,100616052613256),(1703,100617462030469),(1704,42540468506036443022974918715237474453),(1705,84627205701971148200394772),(1706,702645111263600673),(1707,794783801424073806498626715655),(1708,140204713123945),(1709,15089945617330784911409),(1710,1040432131384614935),(1711,124807321936022),(1712,819747499681521727),(1715,1035911485299957784),(1717,126457259958377),(1719,1157564208629743736),(1720,28412966746631784064253971),(1721,13154689157),(1722,1286291),(1723,13023653535211940134932),(1724,77380144830941916288123055),(1727,12214804534),(1728,1139543211977056457),(1729,105015844151468),(1730,8194885799887981708993058270806048),(1731,14905446628856040898589),(1732,15237555588271918473241),(1734,15237582615368918556697),(1736,299612925157333125248449970201),(1738,12618144956902162227225),(1739,136901277843508),(1740,136355548889141),(1741,1148557009308360852),(1743,1540300897656692758),(1744,1139506373773656209),(1745,1008890439170834528),(1746,6235747176925075923015),(1747,15033172021),(1748,1153060609002479790),(1749,9798992004),(1750,14631420108),(1752,1794244),(1753,1080948033208762480),(1754,232759023588502154495438037014),(1755,116011228913830),(1756,12885893184),(1758,9150485859658302169097),(1759,140754603188415),(1760,140754468503740),(1762,84627500849876327553220625),(1763,1139543211976409209),(1765,918844287294447769),(1767,9445881522748598427801),(1768,8486204919017993150497),(1771,12986944719391476154397),(1774,8276094662233603991441753449431069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721374,get4 s2721374 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721374 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b406cc5090ec9 0x319413e821f1962 0x6540c7804314aa 0xdc00d8b370386) (w 0x10c27f801a8087 0x25440c4812c82e3 0xdc00d822d1666 0x2c42096c1710086)) (q (w 0x63c623842d0a0a 0x6c0218037025a 0x10c096819512a2 0x35e200dc01b006e) (w 0x32ea01bcda904b2 0x36a419889531956 0x2b1468440439856 0x4b66a781cf03aa))) (q (q (w 0x353c0968cbd054d 0x29542cc812d84e6 0x361a00dc01b166e 0x2a1c6c341718c32) (w 0x16fc6a884d8835b 0x16c42f289dd1b9e 0x17946df8a9e8387 0x87e22789b283bf)) (q (w 0x312a116c92f0ea1 0x247463242398036 0x17f40d8425b8472 0x6c612d82391b72) (w 0x200417d83731b81 0x6c60d88c6484b7 0x166c2cc81a30f75 0x13ac5ef41a3966e)))) (q (q (q (w 0x1f5412ec0f9056e 0x16644158381143e 0xadc09142678036 0x17f412d426981f2) (w 0x99c11c8a5504b7 0x68c27f81b1166e 0x2ef443441a39b72 0x166448e81c310c6)) (q (w 0x1b9c45e82390682 0x31940d182b50b4a 0x99e07586fc8387 0x9cc6a78b5914a1) (w 0x166452a87d501c6 0x70e0e18c65166e 0x70c27f891d1acd 0x27ec2e741c38472))) (q (q (w 0xafc07c83171746 0x1b9c45e86f10cd6 0xaae6e382388533 0x3352158c0550769) (w 0x17e46c084451a8e 0x294c6a780428577 0xaac14c85990faa 0x2cdc2d282390bf2)) (q (w 0x10e0d181c3057e 0x243c27d82bb1ad5 0x632021c01b0086 0xaae0c38d53150e) (w 0x328a15dc0f91936 0x1a0215ec3811846 0x1f52177c809030e 0x28cc3b282230576))))) (q (q (q (q (w 0x166c3dd894b1506 0x22942f2890d043a 0x202c42f886310d2 0x19e400d8599109a) (w 0x1b9c45186f10c7a 0xafc02184ff0b4a 0x1b4a10ec1a30386 0x267406b81bd1322)) (q (w 0x61c40482d5129e 0x1f046a78cb10eda 0x1eea15dc2bf0fba 0x16643ea859b025a) (w 0x13fc2d2821d0532 0x68c0e182bf0086 0xa5c2744043966e 0x3292096c6c509d6))) (q (q (w 0x228c04241a38a86 0x10e021822e810b 0x1a4c0a2814306dd 0x1864309849d1b0a) (w 0x4c060804f08d2 0x50e0c38d53024e 0xbc235823f08d1 0x2fc00980c1069e)) (q (w 0x5160c38d53024e 0x20220e1ccf50555 0x362210ec31305b2 0x145c3c2422f862e) (w 0x307c22f423f8b1e 0x171c10c858b0a7e 0x17f417d8ab317d6 0xa5e1e887728433)))) (q (q (q (w 0xa6654389cf0c31 0x293a189c3eb0b89 0x2c0414b43298bf2 0x36e214bc0f91aa6) (w 0x8146d442198432 0x31ac01f8078840b 0x9b444b8c9f0366 0x8141e98db91882)) (q (w 0x10c28885f91856 0x47c59b8a550472 0x86411c40798362 0x282a102c07914aa) (w 0x1f7438880570852 0x13d41bd825d0f9e 0x1c5454183550482 0x246c2da853d07a6))) (q (q (w 0x171c45b81830366 0xbec6208beb1002 0x10c00d85fd1a7a 0x36e459b8a550472) (w 0x6c403c8205017e 0x17e4222803680f3 0x96c6dc41b18a2e 0x8e402180790362)) (q (w 0x304a03ccb3714aa 0x14446d480370866 0x10c23185f91856 0x2cdc01bca550472) (w 0x8160718c648367 0xddc1e581a516f5 0x31946e58adf08c2 0x81459b8a550472)))))) (q (q (q (q (q (w 0x6cc1cf420594aa 0x1dcc0c381c28433 0xa442f580f91106 0x9742d882fc84bb) (w 0x1dca12ec30f062a 0x20240c1818709aa 0x19e416a830704ba 0x1694378863d0cd6)) (q (w 0x2434618425d857e 0x295411c821904ba 0x8bc10280790366 0x1e415f85a50dce) (w 0x179466b4219840a 0xf4c4be8c950fc6 0xbba12ec30505e6 0xb54183825d061e))) (q (q (w 0x253c3f1425d857e 0xa62177c25d121a 0x361407b82fd81e6 0x1d5c1fe81870286) (w 0x1f3c3ec87d50fba 0x32520a1c8a30bd6 0xc1c1e981430662 0x1b9c16a830505e6)) (q (w 0x1bc431e86790dde 0x35fa179c2bf0b4a 0x86417782f3129e 0x295411c80430036) (w 0x81403c81b3166e 0xbbe2cc87648433 0x1bc431e80f91aa6 0x1f8a179c2bf0b4a)))) (q (q (q (w 0x1a044868d531aba 0x1694378863d04ba 0x75c64a425d857e 0x354c17e8d86866b) (w 0x1d5c0a1802f030e 0x17ac3e787d90de6 0x50e1878319066a 0x1f3c3ec82990ca9)) (q (w 0xb8c1258cdf0bd6 0xd1c07780f701e6 0x61c6a9821d1012 0x1694378863d0cf2) (w 0x45c66f421d857e 0xaec10e89010eae 0x3a4179825d0286 0x86405f80d701d6))) (q (q (w 0x1b9c37786790c7a 0x81415f85a50de2 0x8e4021801b0366 0x1e459b8a5504fa) (w 0x116c11f834e8287 0x295c28985688367 0x8fc1df84f3085e 0x6c41cc81d900ca)) (q (w 0x38c06b80eb0dfa 0x14a2102c5170366 0x1d5c0a2806501de 0x10c1d584df0de6) (w 0x23e20a2c5c9057e 0x17240d8814505ae 0x3ac074829704ba 0x228c0d980bf01ae))))) (q (q (q (q (w 0x169437886e70c7a 0x50c28b8205057e 0x6c52a8b3700f2 0x311a00dc2390086) (w 0xde00d8b53006e 0x8cc279839915f9 0x36a42ac83290b0a 0x13dc5b085f9088a)) (q (w 0x6c52a81b100f3 0x50e0218239006e 0x8bc11f8a571031 0x9a42cc86330d36) (w 0x61c07580d7017e 0x50c63f825b00b6 0x1e410281b301d2 0x8e452a80370036))) (q (q (w 0x2b94138405b8086 0x15a41cc8065037a 0x208419a88f91802 0x3ac0a1825b00b6) (w 0x295403c81b301ae 0x8e400d84f7006e 0x14d43fb401b8086 0x10e00d87a6806f)) (q (w 0x12643f880370fd1 0x1e9429a87aa806f 0x118c3cd879f13c2 0x228c36282bc80b7) (w 0x132402780550d66 0x16a03cc38112ea 0x6c5a2405b8bc2 0x5165b286328287)))) (q (q (q (w 0x6c600d8d6f0285 0x50c0d8805b0085 0x6c633b854e80b7 0x2fc31e89990c39) (w 0x6ce26483230d7a 0x10a02dc05b0f2d 0x143402dc05b165a 0x86602185f3040b)) (q (w 0x78210ecd010991 0x286c15181db1372 0x1eaa0edcb3304e6 0xc3c0ed81e19ac2) (w 0x363447541db80b6 0x26943d589e10f1e 0x1e5c6aa84630e62 0x30bc1258170845f))) (q (q (w 0x19e445183470686 0x13c02a86bd0d66 0x278421281b30992 0x1e4c3d287530e62) (w 0x355423187970f42 0x32c40ed81c1045e 0x16e2f0805b1666 0x4d409780671a31)) (q (w 0x19e0d08b711b66 0x8643cd8b7700b5 0x10a02dc0430286 0x10e596805b16ba) (w 0x174202dc01b0f4e 0x109404441438636 0x168442f408990ee 0x6ce2cd87be82e3))))))) (q (q (q (q (q (q (w 0xaa20edc9290f41 0x113423842198092 0x21fc2ce885e845f 0x73c14282a28473) (w 0x297440a897d003a 0x9cc5218c690d2e 0x1f6442081b30f42 0x2cb443d41b38472)) (q (w 0x210425682390366 0x1b1408d8cea8367 0x21dc28080890dae 0x1e845dd886b17ee) (w 0xcbc43d81db105e 0x76e42882731082 0x1efa11cc11b13e1 0x1f640d981db02e2))) (q (q (w 0x6ce5b288ea82e3 0x348a0edc1970991 0x16fa11fc31d038e 0x96e2d983d7088a) (w 0x133a12eccff0ae9 0x6c3f5425b84b6 0x9c62cc883c84d3 0xa1615f82b70f91)) (q (w 0x1dba14bc4a304b5 0x2cb43a642bb965a 0xbce2cc884685af 0x13d217ec83d165a) (w 0xd945c843198b1e 0x126c2a485d28637 0xcbe2808c868653 0x4e09380130245)))) (q (q (q (w 0xcd60e483891279 0x186a1a5c3171769 0x229c31b8a770026 0x13221acc6710ce6) (w 0x18cc35981270132 0x49a1afc0f91766 0x29dc14f80130062 0x21b435e866b0c7a)) (q (w 0x195c1af8497078e 0xb9416d82490ca2 0x3e411e8343068e 0x16c43044031946e) (w 0xc821afc5c70b8a 0x291217fc53b05fe 0x7040d582f705d6 0x89611289088357))) (q (q (w 0xbae1b3836908e1 0x1aca17bc42114d9 0xe044f5436396ca 0x1b2c34582b086df) (w 0xe0427e87a3006a 0x32846a940358c96 0x1df21bbc2b9018e 0x168434d43898b42)) (q (w 0xe7e1ef83da871b 0x1dea1d4c59d0d35 0x1ae45fc43ad884a 0xf4618b8d04876b) (w 0x177a1e9cd0d18bd 0xf5e2ee860b0b62 0x27c21edcaed0c99 0x128c26943df8956))))) (q (q (q (q (w 0x9440c8834887c3 0xfee2cb86b087e7 0xa6a211c6650535 0x24a434e4429857e) (w 0x11260408158885b 0xf2c1e783d50859 0x1be400d83fa885b 0xc6c56c842d07f7)) (q (w 0x1a641e583cf07aa 0xea61d486b0885b 0x16c42f084911609 0x1de40c486bb06de) (w 0x2cb46588c61001e 0x1bd42b580f90752 0xda451586fd1776 0xc6c56c842d06ca))) (q (q (w 0x115e1ea83cb079e 0x1aec6148c850d61 0x2eec37a836b0ef2 0xc6c56c842d06d2) (w 0x9cc1ea83cb079e 0xea21b5c4570de6 0xf3c1b58c61165a 0x1a641b5c3d50796)) (q (w 0x2b641fd869b0712 0xf541e783cb0636 0xe262548bc08637 0xc4a1d4c4a31781) (w 0x38422e43138b12 0x33c06f86e48797 0x40408586e4879f 0x18403586e48217)))) (q (q (q (w 0x30e061861080d7 0x4c21eac8791631 0x223c2d681f11a42 0x6fc5ee884b0036) (w 0x167443443fb949a 0x24bc1fd842d9122 0xac415e43fb8f8e 0x228c362868b0d0e)) (q (w 0xaf61c086bf0d86 0x11f222bc9f509b9 0x224c44a8a5b006a 0x228c35b868708d6) (w 0xdb419786830d12 0x2cb442d8461084a 0x115c298889111ae 0x11344258381057a))) (q (q (w 0xbc22d85ab1046 0x222c41c8adf0d76 0x21a427b851b0a3e 0xd62d68bbb10ea) (w 0x13e42d7859d1361 0xaf65dd887509ee 0x63607882990319 0x18f436283d516f2)) (q (w 0x61c35e86b30cf2 0x328445643d58566 0x12445ca884b01f2 0x220c15983d50992) (w 0x10940c3802f1046 0x1f8c19682a687ab 0x235c596885b07aa 0x222c41c859d1122)))))) (q (q (q (q (q (w 0x16b428d851f03d2 0x16ac15e8bbb10ea 0x35c14187730d76 0x6e401a80bf01d2) (w 0x1d443e38869037e 0x132a01ac88f07f6 0x1eaa141c41d0912 0xac6b94035806a)) (q (w 0x2bc20480a48057 0xcb62d08868857b 0x276a1eacca10245 0x49a1fdc497082e) (w 0x102602781c90c4a 0xd6618832d0069 0x33220ec4511605 0x128c60140cd8332))) (q (q (w 0x10cc2ff84ce88af 0xf2e1ba83ca8867 0x32a222ec0dd0ee5 0x23426084810466) (w 0x302c598885888d7 0x34467c87a888fb 0x2cb40d28133025e 0x128e46485aa893b)) (q (w 0x24b4260c5a110cd 0x33e409a44d9965a 0x136424e80ff034a 0x127659687a9165a) (w 0xe465688391000d 0x228c6448a1908d9 0x167424e44d981f2 0x434081877c89c3)))) (q (q (q (w 0x13a660587c48207 0x13be33d8aef1401 0x146227dc3171389 0x1de43de44ff8be6) (w 0x10c4dd8bbb0f82 0x365c1d584e90f8e 0x288c1b340438f8a 0x2f044f884710226)) (q (w 0x6545f784910a0b 0x1edc22684e90f8e 0x14366cb84250086 0xdec23a8a230205) (w 0x151438086c71512 0x143439987bb1176 0x13a43e38811089a 0x1ebc4dd87c109be))) (q (q (w 0x1f1402187b716a2 0x46c6558b6c8207 0x40c18783170f5a 0x1f142268b510f5e) (w 0x365c1d584e90f8e 0x10e26f80430f6e 0x10e0218bbb0f79 0x11dc08c811305d5)) (q (w 0x11de00280ec8207 0x1f12021c0430f19 0x167402187b9165a 0x18042d340438f76) (w 0x10e02187c289d3 0x2e4239847f0b29 0x13c30940b9816a 0x6ec265447f80aa))))) (q (q (q (q (w 0xc60ca80308377 0x14404d80170251 0x26e08488cc802f 0x14362ad84b90d3d) (w 0xa9a291c3a108e9 0x2d5213dc27b022a 0x2954021452981c2 0x14e630385aa8087)) (q (w 0x2e544f880b506cd 0x2423b453b845e 0x116401484828013 0x11de18b8d908053) (w 0x1bc433583170851 0x64c5e544838b4a 0x154e5778aaa8a93 0x25da2adc5e31619))) (q (q (w 0x16c42ed8bd90482 0x141622685048abb 0x2e122b4c5e30ab9 0x141c5f9456d862e) (w 0x30e06480c28adf 0x360a064c90b0685 0x7cc2b9c2c70426 0x11d41dd8b4c8aeb)) (q (w 0xc6c36943bb8816 0x15f62cb88888af7 0x20da2bfc59f1091 0x35c13345838b3e) (w 0x34407086f884cf 0xdcc21d83c08b0b 0x10ee0828c9c8783 0x131c2648485171d)))) (q (q (q (w 0x8ac14e44859872 0xdc41d8422b8536 0x162609c817c853b 0x8e2085c10f0215) (w 0x38c1334239895a 0xea622983a884cf 0x2b4a229c50110a5 0x14040d145958a4a)) (q (w 0x32e15780ca8347 0x8921fdc37d07f5 0x3d42044225863a 0x86e283821a863b) (w 0xaaa12fc18f04bd 0x165c3a742ab8566 0x17bc2db84a48813 0x1e003857a894b))) (q (q (w 0xa6a2d3c2011461 0x17e42e342c38586 0xc5c0648bf48ba7 0x16743ea40c9830e) (w 0x179e23f86508bbb 0x19ac2568b7f1091 0x222443985450e0e 0xc5c1598ba51776)) (q (w 0x127c10d45ed8922 0x1c0c15885350f46 0x1b14364868b0dae 0x224468e85430d96) (w 0x21fc24e847d0e9e 0xe0443384c3103e 0x146c4398889106e 0x16b427b851f0a2a)))))))) (q (q (q (q (q (q (q (w 0x309a158c8490f52 0x150c424886711e2 0x2eec439847d1122 0xc5c15986a8893f) (w 0x17c63838bf48a2b 0x222424f8929106d 0xac43d484c3174a 0x127624e874e8563)) (q (w 0x11c41bd84fb09c5 0x2cc444885430bda 0x127e2268ba51112 0x232424f82390fc1) (w 0x21cc27b84c30b56 0x1ea415885ad1776 0x9442b642b1893a 0x12dc2ed449d8322))) (q (q (w 0x1de441b449f8b6e 0x2dcc40944e390e6 0x2b7c67c8131133e 0x31dc6ee45db8f52) (w 0xe00186130c36 0x176a2f6c44f11a1 0x12fc23545db81c6 0x10ee0d0843a8bfb)) (q (w 0x144129832904bd 0x18645438659154e 0x29a41128d870c2e 0x19ac45e86b90ada) (w 0xb8c07a80f10cf2 0x1bc437386ef05b2 0x6542d284770906 0x3122194c317057e)))) (q (q (q (w 0x181e07a82910bd6 0x1ac41d0831908f1 0x12442a086070022 0x30940a1876b038a) (w 0x29dc3b881ff14e6 0x21cc43f820d062e 0x166c19487c501de 0x17ac43f88490906)) (q (w 0x19ac11284770522 0x65437886790ada 0x1b9c45188bd1b2a 0xca218cc2bf0b4a) (w 0xd9a194c2910bd6 0x29644af800d0016 0x6ec1cf85c30b66 0x31e42b58a6b0c12))) (q (q (w 0x19fc36a83d9071e 0x1914324864b0ca6 0x71462481cd0022 0x7fc612876b159a) (w 0xd042d184c30632 0x1bbc34582d50b92 0x22f453488a31b2a 0x3d42cd820d0dce)) (q (w 0x89414885eb0906 0x19ac53b86790ada 0x11dc2d286f1062e 0x137c1948195057e) (w 0x172c39041bb8b2e 0x31e46578251073a 0x1bd432986d507b2 0x73400886450c96))))) (q (q (q (q (w 0x1dac56681c51892 0xc640ff8a71184a 0x1d9c3cf8a730b2e 0x228c6ca883f0f7a) (w 0x83437388bd14d2 0x120c07a859b01de 0x15b411282910bd6 0xc5c3358a770cf2)) (q (w 0xafc23b85a50de2 0x6ee0dd8329032a 0x2ed20e6c395077d 0x3e46ab42db85b6) (w 0x162c5a085de8633 0xe5620b84c8871f 0x7921cfc3150c2d 0x3d409241e5807a))) (q (q (w 0x1036206866e824b 0xfa422584050599 0x23402e80ad014a 0xb3617d8042814b) (w 0xdec0fc8d27077d 0xc0c2728a89038a 0x1dc28f83d10d92 0xbee27c85430f32)) (q (w 0x2a1e8c01b147d 0x33ea1c4c3a90712 0x17f434d43a9820a 0x4ec09b8207158e) (w 0x66c488817f0272 0x105e04180810752 0x1a6c22782c90179 0x2440468ac7040e)))) (q (q (q (w 0x81a05ec1770126 0x24456389870596 0x20c040809302ea 0x1d2408b869a82eb) (w 0x10c2cf88668593 0x1fba165c2f90602 0x2b1a165c2cb0f12 0xb2a23bc21f097e)) (q (w 0x21a416487d501de 0x2f40ba817d08ee 0x66c040807d02ae 0x2b1a165c08302a2) (w 0x1a6a241c4a7095e 0xb2c41e81190226 0x5d40be8483109a 0x20c040819b017a))) (q (q (w 0x2f60a8815700fa 0x5d625d84b5158d 0x217402e852b0e85 0x2b1c20281dd015a) (w 0x163c227845106d2 0x21340ba883d08b6 0x2ed20eec0910906 0x2df2165c2b3032a)) (q (w 0x10d42238ac706f2 0x20c165884d09a2 0x1fbc0ab82d500fa 0x5e41d4874301de) (w 0xcfc434809103ba 0x15cc16387ef0faa 0xc3c1908331196e 0x66c0ab8151017a)))))) (q (q (q (q (q (w 0x2f603e80830102 0x12c050c0a10825 0x5fc1ce823b0482 0x1a6c09d81190016) (w 0x1f40cd866302ba 0x20c0ba8091017a 0x55e3c587d482a3 0x2dc3e682470dbd)) (q (w 0x10d411b80ac83bb 0x9140518412846f 0x21340ee88690aca 0x1143a187d5046e) (w 0xea4164803b008e 0x198c34d800b02e6 0x1f405e819b0122 0x282022c13b0106))) (q (q (w 0x100c0564047807e 0x90411a80470096 0x2c022817f0476 0x198c0ae869b0276) (w 0x2f403e80830336 0x1160a8883d0122 0xb243a181dd0fa9 0x8d4119846b082e)) (q (w 0x20f4048807d0336 0x55a023c84d10d2 0x27c01e87430c9e 0x11c056403d80ba) (w 0x54441e8091007a 0x120c426847710d2 0x27bc5638405081e 0x114041819b017a)))) (q (q (q (w 0xf45f4869a807b 0x2f40408a2500fa 0x9ac3ce403d8336 0x11605e819b06a6) (w 0x20401e87ef0642 0x1e2402287ee807b 0x21a4426883d0faa 0x120c0ba80ef0592)) (q (w 0x66c0be817708ee 0x1a6c046814d0106 0x11603e803d01aa 0x5d442680b71079) (w 0x15042f840478906 0x2b1c5d784130cd6 0x5e4648898701de 0x8d410382cf008e))) (q (q (w 0x20c0cd82470146 0x10c06e8743029a 0x35434d808d01d2 0x1fbc187807d007a) (w 0x1f5465b88690642 0x11e04080450662 0x111c56383791b61 0x26346ca884d086a)) (q (w 0x2ebc41e81530cd2 0x5e407781190076 0x1d0c0a680830336 0x234074804301ba) (w 0x1f401e80d50d36 0x1f5465b8869061e 0x11c04080450662 0x21343c5883c808f))))) (q (q (q (q (w 0x21a4023848302ea 0xcc465b87ef0faa 0x3743a180450642 0xf60418081007a) (w 0xf40cd80d502b5 0x167c021403d826e 0x11e25c8a80808b 0x2dba02ec2110085)) (q (w 0x3fc2bd406380c6 0x27e2ce886280fb 0x1e92050c4e90f2d 0x15ea051c8331252) (w 0x2bba05ec0e701aa 0x1464050414d94ce 0x3664050c0a30c02 0x211400d857c8147))) (q (q (w 0x2be20a8c0a1110e 0x241425d84b517a6 0x2b7c02188c30af6 0x20cc05181510086) (w 0x54600d88888147 0x54e08e81150af5 0x1d3a0abc3d11091 0x6c41d415b8bb6)) (q (w 0x5ce00d883c82bb 0x112a0bac25d0691 0xac442c4179880e 0x18520eec59f02ff) (w 0xfa40bc42118c7a 0x1ecc6ba831a82f3 0x8de08c8522846b 0x8ee1cd84bb08f1)))) (q (q (q (w 0x9063f7859d0ff5 0x2bd212ec49308d1 0x354a163c04301d2 0xd22164c0f90566) (w 0x1bdc33b85bd041e 0x83e17286350c76 0x4ba167c31105b5 0x94469c407d80fa)) (q (w 0x876212821c85b7 0x116a172c9830e9d 0xa24021431b889e 0x2dc45b1807c8513) (w 0x17842ae407d8342 0xe6e02d8798867f 0x5f21cec98913a5 0x11220bec091067a))) (q (q (w 0x4dc0be82d305e2 0x20416940d381a6 0x1ea20acc17d02b2 0x2eec34c43a99972) (w 0x3ac0158c1887d3 0x2b7c1f48403950a 0xe6e1cd8b2e87d3 0xe6a202c44d046d)) (q (w 0xe6e1f484051776 0x10a1d4c3a90f21 0x1a1cdca110736 0x2c0431940078016) (w 0x3e40ca8ce087d3 0x1e0068006880b 0x1a1420c8c8b0761 0x1674426440f8db2))))))) (q (q (q (q (q (q (w 0x105e2ce883c8827 0x10a20ccb750e4d 0x3a402144499962 0x17ac12f87a488d7) (w 0x19dc3d087910522 0x97e31e86bd0c76 0x11de249848712b5 0x120e31981410245)) (q (w 0x3d414c44a78ce2 0x168441e44af9b0e 0x13a615788a889a3 0x148e2d585f51099) (w 0xe6e1cd827d1665 0xd2a21cc439000d 0xacc064455d85c2 0x15961598be48193))) (q (q (w 0xac22bec4ad1079 0x16f64948b2d12c2 0xac212dc5f504b5 0x35c18645db8b3a) (w 0x1c58481cc861b 0x44c08c86ae839b 0xe7e188839e8bbf 0xa62d9802908b5)) (q (w 0xb0c0ff81c90555 0x2fc414f824b049e 0x19ac31e83470686 0x1e3c0f085f10cf2) (w 0x7043c981950236 0x17dc3c880ef0f42 0x1e942a185f50f36 0x1eac1cd879f0be6)))) (q (q (q (w 0x1cc22d9c7a90bc2 0x16ec2d585b30212 0xbe617c80428b67 0x132a2f8ca230d31) (w 0x1de43d545fd9aee 0x248445687308c0f 0x10a307c1c1017e 0x2974021461191ba)) (q (w 0x228447f8cb28c2b 0x2fd2310cb27089a 0x10a312c6e7117a 0xb84235462994fa) (w 0xb863c885bb0752 0x7821d4c43f1679 0x123453a830f1136 0x3a44dc87530232))) (q (q (w 0x11345ff845b0922 0x2b9c3d5839b0792 0x10c5ee8731032a 0x1a62315ca170f22) (w 0xdcc461881d083a 0x277c021862b089a 0x2d2c22d441d8f52 0x782315c7a9089a)) (q (w 0xd0c1878a1b097a 0x78650b87910382 0x1eac3cb83970c41 0x22f435c8a01132a) (w 0x12340f086710cee 0x26e429d87530922 0x167c02180eb01d2 0xb843158731032a))))) (q (q (q (q (w 0x10743d2844d08b6 0x1e441cd879f0f52 0x240c4f041e1942e 0x48c353878f01de) (w 0x19dc31b86b9115a 0x10763cc81c10ce6 0x24cc35e84970d4d 0x183c23b863d041e)) (q (w 0x286c3c780f90622 0xd0c1a4830f044e 0x1d4c6aa848d083a 0x248407489b90e62) (w 0x7043c980bf05c2 0x1e6450b87910f42 0xd44507420f8086 0x78410786218086))) (q (q (w 0xe520f0c7a907b2 0x167c0f0462b892e 0x36c02141e18f52 0x192e5a587a881b7) (w 0x27c420584b51965 0x1574021464f889a 0x46408d89b90f1e 0x6540e0864f01de)) (q (w 0x1122aeca170f22 0x1eac25e8b951372 0x192c0f087310aba 0x226c02140458f52) (w 0x17a412f860e8abb 0xc3c44d849f0f1e 0x83c20e83c30686 0x1e440ca81c10086)))) (q (q (q (w 0x11ec50b82e10f32 0x167c05f821f0ea6 0x97c2f482d08787 0x6043c7813d0c1e) (w 0x10741a1830f1136 0x35c1e28753012e 0x10c10780e91372 0x32cc1f884bf0b3e)) (q (w 0x1e440ca81c10786 0x285c05f82e10f32 0x132c1ee820e812f 0x654246859f0296) (w 0x285c05f82e10f22 0x18f435e86350c7e 0x167c02180e90ea6 0x226c244898481d3))) (q (q (w 0x27842cf8043041e 0x3e404b878f0f56 0x1e64074812301de 0x1e440ca80bf0382) (w 0x192c3988045142e 0x26b2022c1e10f52 0x1144a14097884a 0x4f625d8cb281d3)) (q (w 0x18820a5c2770085 0x11602287a90b3e 0xd1a0c0c9b70085 0xc0c37886790aee) (w 0x31c10541e18dda 0x6f4021420f830e 0x97e1438042837b 0x10a13bc28b0085)))))) (q (q (q (q (q (w 0xa3402140e381c6 0xa2e1478042850f 0x10a076c27d01d9 0x35c02140cf819e) (w 0x37e06f804281af 0x10a075c0eb0085 0x9cc02141bf837e 0xa06140804284e7)) (q (w 0x10a13ac2750085 0xc14021428d860e 0xb464688042851f 0x10a170c99d0085) (w 0x260402142f185e2 0xc1e5158042860b 0x10a1e1c9470085 0x25f40214217842e))) (q (q (w 0xf7651a8042878b 0x10a20eca7b0085 0x2054021447b94e6 0x123649d80428913) (w 0x10a24fcad70085 0x2a6402145779596 0x183e56f80428bd3 0x10a310caa30085)) (q (w 0x2404021463f962a 0x193e50d80428c97 0x10a331c6db0085 0x2bdc021466595c6) (w 0x19be53280428cdb 0x10a036c06d0085 0x2f74021467b927e 0x19fe46180428cfb)))) (q (q (q (w 0x10a340cc2b0085 0xd3402146839866 0x1a1e4a58042869b 0x10a344cafd0085) (w 0x9f463946979a9e 0x1a6e51c80428d33 0x10a30ec61d0085 0xb4c021469d8f06)) (q (w 0x1a7e668804285a7 0xc2a351cbc70085 0x3424021430b84fa 0x9613e80248d4f) (w 0x10a354ca6f0085 0x6ac02146ab9b52 0x1abe66c80428357 0x10a2b1c27d0ac5))) (q (q (w 0x24dc021436b86d6 0x99e13380428d63 0x10a004c27d0011 0x3064021427d8bda) (w 0x1aee4b580428bdb 0x10a0adc15b0085 0x1f402143cf879e 0x34e069804280fb)) (q (w 0x10a0acc1590085 0xc3402144038806 0x45c08886e48087 0x1afe59682b0861b) (w 0x1b0e35f8d9b1119 0x16f44bf46cb9886 0x16f636183ab0d96 0xb4a217c42f0871))))) (q (q (q (q (w 0xbaa21cc2f1140a 0x2e9c22d80b51782 0xbae1ef84ab089a 0x5660ac817d05e1) (w 0x18920bec0c11ae1 0x28bc00543df8a86 0x32005c3971182 0x2f4c05a88c108ae)) (q (w 0x2f9c33f8366801b 0x3b205ac4ad045e 0x113400680b51446 0xd94086800a801b) (w 0x113463d80d108b2 0x31943a6400b97a6 0x15ec222819e816b 0x343d980d50712))) (q (q (w 0x116c5e9844d0016 0x28c3fb400b889a 0x16dc25985d6801b 0x67e28185a481ab) (w 0x174c5d38bc91721 0xb0c0ff43658016 0x19e4335834317e2 0xacc1a54367862e)) (q (w 0xe2657684848697 0x115e42384e11079 0x320c09a80e10dc9 0x121603881a116e2) (w 0xf4e128819707a5 0xab41e984850e35 0x150c18b84571076 0x21142808c0b1096)))) (q (q (q (w 0xe6c41f88491376 0x100c45f43d3908e 0x38c307806b0262 0x1ae20b87eb07a6) (w 0x1ac41382fb1079 0x26ec60588451096 0xe6c41f84171092 0x24d2035c7eb108e)) (q (w 0x9cc06f83cf0216 0x1224085861c85f7 0x1ac3e884d105f6 0x105c5a8884880d7) (w 0x1ae3cc884700d6 0x392085c3c505c1 0x313a072c451089e 0x12fc56d415d82ba))) (q (q (w 0x16c42ea8cc685f7 0x150c0c78b0a879f 0x76e21381da87a7 0x2b0a09ec4b50279) (w 0x117a22bc5a51592 0xa423843f587ea 0x2bfc40e813d000e 0x1e9c22684ff11fe)) (q (w 0x44c2f84471966e 0x44e22684750232 0x317c38682470151 0x2a2436286d717e6) (w 0x13f450b87910a86 0x1e92242c39b0f3e 0xf943ce848516ce 0xe9c22c803f07da))))))))) (q (q (q (q (q (q (q (q (w 0x12ec09e879b0f56 0x1e5c22684ad097a 0xe6c089840d06f6 0x44e2388b370f4e) (w 0x113408985b308e5 0x1412089cb370f4e 0x44c074879b095a 0x338a074cb370f4e)) (q (w 0xdb405f83b3137a 0x3941c0845908b6 0x1e5c398870d1382 0x6940d48415087e) (w 0x10cc26984cf185a 0x1e441cd879f0382 0x17fc0748799142e 0x16aa089cb370f4e))) (q (q (w 0x2f3c3d5413d8bfe 0x32cc3cb81e3080e 0x10bc68d87310e1a 0x1e940d281a917da) (w 0x96c08984d3099e 0x1e7c4bf82b10bea 0x1e6450b87910736 0x44e59b87a701d2)) (q (w 0x44c3cd833f0089 0x8120f1cb370f4e 0x152a102c5f309fe 0xb8c16c8d870496) (w 0x132420d86911b0a 0x1fd40c786710d66 0x1e941e9848b090e 0x1e4c0e087a1040a)))) (q (q (q (w 0x3a43cc839b0f3e 0x1e9c50b8791008a 0x3a44f0825b966e 0x78c3d581130f36) (w 0x81610287a483c7 0x1d4c3ce85a10891 0x44c3cd804503c6 0x2d0a022cb370f4e)) (q (w 0x38c03e4113966e 0x2ff469782df0e1a 0x1c1c55e86790ea6 0xc5c29585450e62) (w 0x1e441cd879f0382 0x12440748799142e 0x2cdc3d3856b008a 0x44e089879b0f1e))) (q (q (w 0x1e9c0898c0b0f55 0x96c3a94113966e 0x2cac33284490f56 0x1e9c08980450922) (w 0x2cb43cd4045966e 0x11659b87a7008a 0x16ac3cd85e10c0d 0x1e9c1cd879f165a)) (q (w 0x1e5c0748799166e 0x3a43cc8205008a 0x1e7459a8b370f4e 0x3a6277838a808b) (w 0x112089c31717f9 0x2cb443241c184aa 0x5ee0bd804483c7 0xb4439f801b0e99))))) (q (q (q (q (w 0x81659685c30b16 0x15b454d804f0359 0x1c1c16481270aca 0x229c335863b0ce2) (w 0x3e414885eb0cd2 0xa6c0c383170566 0x1dbc159831704ab 0x3e443d87f9111e)) (q (w 0x20f212dc6870036 0x243412d838b85e6 0x8161028b2d02f6 0x96e351859305a1) (w 0x2a3410d801309e1 0x68c31b8303053e 0xd6445388bd07fa 0x19c433986750632))) (q (q (w 0xacc07c82910bd6 0x9543b741a3862e 0x3e415983170892 0x1d3443d87f9111e) (w 0x179412d838b0036 0x8160bd82050bea 0xc5c0c381a30ac9 0x219444788870ede)) (q (w 0x68e3a6887b0ff2 0xc5c596869f111d 0x2cb4443421b8aca 0x1a7c580888e84ab) (w 0x95415980f9165a 0x95416a821b0ce2 0x11a424881468437 0x19c4451808510e2)))) (q (q (q (w 0x6a426a408581f2 0x68c04283f30e52 0x15ac159817b165a 0xaec16b821b078a) (w 0x81414682d50036 0x21459687f8810b 0xa62042c17b0036 0x21417e40f181e2)) (q (w 0x183c4658368810b 0x21604282d10806 0x316a0a3c0f91759 0x2142cd8085165a) (w 0x170c60f8978810b 0x21402241a39b82 0x86e07c8514840b 0x29212acd450ce1))) (q (q (w 0x316c49540a58342 0xa7e5d8804484b7 0x16c42b386990b85 0xb5e5308a888577) (w 0x16e038807300b5 0x1ce27b8c750089 0x6f437e869b13f1 0xf14170861509b6)) (q (w 0xf741398a431756 0x1cfc00d840885fb 0xda62ce874e86b3 0x319a1e9c5750545) (w 0x1d0c1b4874316a2 0xf963bc874a86d3 0x190a0ebc1d70089 0x1c4022439f873e)))))) (q (q (q (q (q (w 0xfce102882680e3 0x375c02a8a670aa5 0x18ec35c81290246 0x101e4dd879887fb) (w 0x1026022851f11d1 0x1244462852f0db9 0x16c42ec8af30a82 0x10941cd883f0a02)) (q (w 0x1d840c48407108a 0x1784042883b0892 0x114268866f0fa2 0x1ac39f8409104e) (w 0xcf435740858b46 0x16c42f084d1010a 0x72c2b287ea810b 0x171c32382d5059a))) (q (q (w 0xe1460d852f0d26 0x2a24272857105ee 0x126c33c86c70606 0x1c1c3808703092a) (w 0x10940c485cf17de 0x2cb4224883b0ec2 0x1ac39f88031082 0x21442585430b46)) (q (w 0xe6c41f8407108a 0x209c41e84f7061e 0x72e02285a90a3e 0xa8c0e781e90215) (w 0x1faa085c5a904e6 0x150c16a82cd0192 0x212c0e5810b0fa2 0x20fc2248761010a)))) (q (q (q (w 0x11420388450736 0x7a62d1806b0e7e 0x14bc17bc6fb0b9d 0x21442585430b8e) (w 0x1404596883b084a 0x20fc02288d3104e 0x7a420388450736 0x1fac65a8354870b)) (q (w 0x1f440f48385062e 0x21442581cb0216 0x604186410b808a 0xc3c18b87d10aba) (w 0x1574088857a8397 0x6f40f4c3310c9e 0x6063e882e10302 0x21142a186670535))) (q (q (w 0x212c0e5839b107e 0x11404281810566 0x168c035873f080e 0xe1608585f70fd6) (w 0x12745448da50e35 0x15ea204c6790d8e 0xdec5f085cb0d62 0x2a24123871b038a)) (q (w 0x1b1c2b6849d09ca 0x150c38387010cf2 0x173c42284f9032a 0x1ac39f81cb0a86) (w 0x21141cd883f0b46 0x1c040e88408881b 0x52c457836b0e0e 0x1a9c1458289037e))))) (q (q (q (q (w 0xe14077883d081a 0xe6c41f81cb0302 0x21142d1806b0e7e 0x114042884b080e) (w 0x17d441d85f70fd6 0x25642b241818216 0xc341ee41cb862e 0xe6c41f81cb0fa2)) (q (w 0x1ac39f87eb1096 0xc363b082d50b46 0x150c18280c90fa1 0x1ac39f839b107e) (w 0x6fc18640c98b46 0xe6c0e5883e861b 0x1d842d1806b0e7e 0x1fac0c082d5051a))) (q (q (w 0x214425810b0bee 0xf4a0e5c407108a 0x1f440e781e9003a 0xc3406482810396) (w 0xa3c1e2828d0ec2 0x17dc3f5818105aa 0x11420388450216 0x112042c0851096)) (q (w 0x134404240c99252 0x6062888044810b 0x1120e5c51d0089 0xfc5c141e9869a) (w 0x6fe0df80448503 0x1120fdc1fb0089 0x18402241bd837a 0x7660ec804480c3)))) (q (q (q (w 0x9da186c5910511 0x1062067c0cf0296 0x3643af414b937e 0x7ce0f9804481b3) (w 0x15ea0e9c1d30089 0x7e5bd8135003e 0x7a21a6c69d0089 0xeec04d436b8b3e)) (q (w 0x16b4226839b0212 0xe1606488368213 0x180444483bb8ef2 0xe6c43985a300d6) (w 0x4245a7889102fe 0x4261b58b510b56 0x1121b5c51f0089 0x1a2414341f783ee))) (q (q (w 0x2f4c014839087a7 0x20f2014c397089a 0x73c17843918a12 0x291a178c2730546) (w 0xe5e13986150b4e 0x101e6aa8b990e81 0x1572204c0e319d9 0x36c30e440d8662)) (q (w 0x62c14f871c81b7 0x102408380db0ec6 0xa7e521804481b7 0x244a06dc0e301b5) (w 0x41c06d861d031e 0xa7e139829e81b7 0xa2419b82f10089 0xbc6139846b0c7e))))))) (q (q (q (q (q (q (w 0x102638481950e39 0x6460c881970e81 0x8ce15482330901 0x1d320eac1d50089) (w 0xa9a20cc76f030e 0x10ce08b827303aa 0x15740888697001d 0xbc40c38433008a)) (q (w 0x10fe00d8760801f 0x85a22cc1bd05c1 0x3c11c843f0c96 0x101c1a08273030e) (w 0x3e21980db05e2 0x165c0ad82fd0e61 0x36c00783590236 0x8e6133861c801f))) (q (q (w 0x99c5968217072d 0x1bf434b839b04e6 0x101c1a082390222 0xbc400784190866) (w 0x16743b2411181b6 0x4440c38b2d0562 0xbc4203800f0832 0x6c3e8400f81b6)) (q (w 0x12cc25c800681b7 0x8e628d80448223 0x1022158c445085d 0x9cc69d41918322) (w 0x8fe2a6823e85e3 0xb2a05cc0bb0171 0xe6c1eb40bb862e 0xb6e21582da8597)))) (q (q (q (w 0x10e20acc19b02b1 0xacc01842fd8336 0x98613080448063 0x112131c2630089) (w 0x9ac022426584ca 0x9b6136804484d7 0x1121acc5170089 0x964022426f84de)) (q (w 0x95e12b804484b3 0x1120f7c1ef0089 0x1d402241ed83da 0x1de03b804480eb) (w 0x112034c0690089 0x194022405f80be 0x7ae0f5804480cb 0x1120e7c1cf0089))) (q (q (w 0x1bc02241d183a2 0x7c60f8804480df 0x1120f3c1e70089 0x7e402241f583ea) (w 0x7e611c85ac808b 0x1c7a1cbc6f90af6 0x2ba01ec765007a 0x1fe03f826300d2)) (q (w 0xaa44f181d51b55 0x158416543d79abe 0x96410342cb867a 0x30146d5440984ca) (w 0x7ae294806103d6 0x2aa217c257161d 0x4ba01cc0af0072 0x6c3a7443381a2))))) (q (q (q (q (w 0x26e030809a8873 0x4760ea811d0551 0x11345c1840b0431 0x10fe0688daa8433) (w 0x3fe08280ff1b55 0x862222c36b0b5d 0x2d641cb4219821e 0x13ca228c59308a2)) (q (w 0x1aea234c39903b2 0x167c0714471837e 0x11f2240c1eb0262 0x14a443e44858b3a) (w 0x6846d181348913 0x91c02244ab96e2 0x37c0df828a8973 0x38c228845a81bf))) (q (q (w 0x12445018a8888a3 0x133e5c189f106f6 0x250c6ba80e7072d 0xe5e2268b6c81cf) (w 0x16b2140c03b0501 0x14a439d810103d6 0x120423e410180c2 0x27a438e44818b5a)) (q (w 0x216c60786790956 0xaa416f830f0902 0x3740c181d50ec6 0x4c40998da301c6) (w 0xe6c42781090fda 0x16b411c88550202 0x341c2294101820e 0x4243f6848510b6)))) (q (q (q (w 0x213c41481010fa6 0x2d9c61b41018736 0x406426810110aa 0x114e0fd8d2503ed) (w 0xaa4240c1cf040d 0x12162dc833304f2 0x402132c26503f5 0x118c0ae41018192)) (q (w 0x36aa080c10110ae 0x18429481f1019e 0x6f4192840c82bb 0xf741e241bf837e) (w 0x7c60df832505c2 0x6fc0f880eb0609 0x1f4c2098859037f 0x4043a082b90566))) (q (q (w 0xc963f3848483e3 0x2c5a0dfcda7037d 0x98c04083dd80be 0xb34558825e881b) (w 0x12a62548a488957 0x135c1f08d2b1b59 0x184294838c87c3 0x7ae0f5813289a3)) (q (w 0x1162044c089105d 0x40441d428f851e 0x134e6ad83c688b3 0x1cd226ac5210089) (w 0x1a007c195001e 0xe40568083011e 0x20e29b8dac800f 0x28b2047c0931b59)))))) (q (q (q (q (q (w 0x944696409380a6 0x9960de826489af 0xa86150857303e5 0x112a270c189123d) (w 0x2bc15e822107ce 0x11643a042218102 0x2c3406a8dac857b 0x97a06ac50d0bc6)) (q (w 0x98c057445984ea 0x112057c19b0102 0x13be0c0825903a6 0x76402f81191951) (w 0x102410144ff8742 0x12c446c88e715d6 0x17bc25281810aaa 0x24412b82448407))) (q (q (w 0x12962b081d3067a 0x4ee25b813b02b1 0x108453585570799 0x7a43a141598836) (w 0x165c0ad43cd8fde 0x444014822e8963 0x4645eb402997a6 0x142602b865a8a07)) (q (w 0x1a602f80690af5 0x1352258c59b0961 0xfe1d38049007e 0x12603f81650151) (w 0x8ba03fc18d0555 0x166c2268bc10d06 0x3860708daa8153 0xf02054c4bd0151)))) (q (q (q (w 0x4720b2c1cb00ee 0x23c056411d864e 0x36b2047c19b1726 0x9bc5c9808f086e) (w 0x14945fa8170811f 0x82413c8480815b 0x82a0b8c2a50552 0x23a0c6c6790cc2)) (q (w 0x156c023408f8336 0x109c4fb40478ad2 0x82e41a87291b7a 0x316a117c2290b29) (w 0x25c44d342ab96ce 0x132423a86b506f6 0x231441c84250232 0xde41b6849107d6))) (q (q (w 0x11342828a231722 0x6546058750874f 0xf0406483a68783 0xc5c1548734874f) (w 0x1d0c08c84cf061e 0xe6c3a2844d177e 0x109404b84c88783 0x20b416b882a812f)) (q (w 0x46423a837b012e 0xdb4248844d0736 0x1af41088b82886f 0x109404b84c906f6) (w 0xf040ca8436812f 0x31541d380c917b6 0x2f6c2828b9101ce 0x316c5ab8c5b0556))))) (q (q (q (q (w 0x18b4059807a8423 0x6340fe81230532 0x15433c863d0c82 0x132419186bd009e) (w 0xb7c063852d031e 0x219203dc4250572 0x20a0c6c87109f2 0x1434462833f0966)) (q (w 0xaec29e830a8107 0xcfc46d85e10222 0x20e041839b118a 0xc3c18b82190ead) (w 0x3241c6810d099e 0xe6c3b380d10eca 0x36b426d80b88223 0x3b41cb840b17a6))) (q (q (w 0x2622685630012 0x2e63b981110ed9 0xb7c15682550225 0x2e419689d501db) (w 0x434099816f0432 0x34406484d1071a 0x12440418b670012 0x113428289431446)) (q (w 0xd041088c5b0736 0x2e62cf84c08107 0x5c432640838106 0x9e4152410d861e) (w 0x36b2088c331040e 0x3743a24133896a 0x11743a8416f8ece 0x84625e82ca82e3)))) (q (q (q (w 0x11344a18a230011 0x168429140098736 0x20e04181dd0106 0x88210cc6ff1401) (w 0x4dc0348dab004e 0x66c6d0815f07ba 0x20413183090402 0x10d42208dac804f)) (q (w 0x17e40aa83e08103 0x36b209bc94306ca 0x17e41d482970952 0x20e0418c5a82ab) (w 0x2e0c1bd89b519c9 0xdb424884250bbe 0x57e3f784f90fda 0x1fc40af881d0fd1))) (q (q (w 0x2e44282839b0fee 0x39c5a8844d1446 0x39e0fc80830012 0xbda0afc2571989) (w 0x15c4b942018a86 0x90604182408443 0x3439381930441 0x1a2c4d38582801b)) (q (w 0x64c04b422199ca 0x1f5c4168721055e 0x52c1cd800d0442 0xb5c426400d92d2) (w 0xdec006884f10aa 0x67408c80a71706 0xde427b83ed023a 0xa0406485ad083e)))))))) (q (q (q (q (q (q (q (w 0x12441b680bf017a 0x2e444a18a230012 0xe6c041844d0a0a 0x260fc80e70482) (w 0x20c2dd88ef0b55 0x27645a7842c801b 0x316c0048083001a 0x11fc53381268013)) (q (w 0x1fe40bd8c58801b 0x2435f80090106 0x26c21f40098b3e 0x1fe4226845b1446) (w 0x275a04bc0090106 0x20c00480970212 0xb1405985e68013 0xd242fe8129044e))) (q (q (w 0x31c5fe820f0292 0x2532041c19505be 0xf6a04bc25705ea 0x83c5fe84c71bae) (w 0x18f432f86770d7a 0xb7c0ca86350c76 0x29e19083568137 0x29a059c03307f1)) (q (w 0x29e4cb819d04c2 0x20e33086410105 0x2f6280850710b9 0x2d1a073c2df0225) (w 0x11d4239837b0922 0x7940fd41138a86 0x614090411d83ea 0x292a090c7291b7a)))) (q (q (q (w 0x125c16589330412 0x37720a4c4c30922 0x11fc3d18c7706c6 0x122c079863900aa) (w 0x65415c80c706ee 0x36d202ac381084a 0xd220f2c1950572 0xd8c55541f58c46)) (q (w 0x12640a2812908fe 0x3cc06381950572 0x73c154414586ee 0x23c6de420f866e) (w 0x704176408f809a 0x81a110c997014e 0x704375422784c2 0x4aa120c35706b6))) (q (q (w 0x29603880a50b0a 0xab40c788ed01cd 0x4ae24c80ec81cf 0x15a2068c0d101c1) (w 0x4d2070c55b0eba 0x112068cb7101a2 0xe4a12ac3bf15e2 0x5ec3fc42638abe)) (q (w 0x1de43af4279911a 0xa063b687670ee6 0x1de41f18ba10e79 0x1c743bc8718852f) (w 0x1c6c39387210e5a 0x1d2c3bc873c854b 0x1f3c0a287d68557 0x12642f580ed0fb2))))) (q (q (q (q (w 0x3b4095873481db 0x3e41bb40ed806e 0x21d441c87fd0fc6 0x3b614080ed0ea2) (w 0x213c10dc21b0fa5 0xaf4414885b0fda 0xe6c004808501da 0xaac3a240ed98b6)) (q (w 0x264c14c810c8557 0x21bc03d848b0136 0xb7c1cd880f10d6 0x21dc0a2407b8572) (w 0x3bc03d8779102e 0x12640f280f701e6 0x377400a888480f7 0x18cc359827f0252))) (q (q (w 0x8644b687f50cbe 0x3cc15c80c705be 0x20b4419849903ca 0xe6c03d87ff105e) (w 0x561cd80370556 0x1af433c863d0105 0x140402a84cb0107 0x20e43fe82b9084a)) (q (w 0x21d441188831116 0x316a04dc0150ea2 0xf943a240f396a2 0x3b203dc39b00f6) (w 0xe6c14080f30136 0x316c00480850306 0x2d440df80ec8137 0x222204dcc5b0136)))) (q (q (q (w 0x316c1cd859f09c6 0x3ce4f980090afe 0x26e62d809b03ba 0x263c187848907ad) (w 0x41c33c88bd13d2 0x1f5c35e86b3054a 0x109407384c90342 0xb7c24c81830ef2)) (q (w 0xe6c1408109006e 0x26c004806b0202 0xd8c0ed40f798b6 0x3dc43781a1054a) (w 0x40408480370932 0xe6c004809b00d6 0x2d5c4cd40f798b6 0x20cc2a181a1054a))) (q (q (w 0x126401b80f7105a 0x316c1cd81010212 0xcb4004809b00d6 0x3de19382408137) (w 0x1ec3f8810d8bee 0x1af431e80cb0fae 0x1de421280250992 0x2404284990736)) (q (w 0xabc0a3402598b6 0x1ec07b87dc80f7 0x31c0a287f70bee 0x205c43b874b144e) (w 0x12641cd802510de 0x9662d8009010a 0x940c483e51ba1 0x2404282810136)))))) (q (q (q (q (q (w 0x32a012cc5b0736 0x62414b87cf0c66 0x69c38c407b8e7a 0x17dc3fa86b317aa) (w 0x20cc03d873d0932 0x1ec00a839b105a 0x20b4419873d0312 0x240428281004a)) (q (w 0x90200acc5b0736 0x17dc07c84e9061e 0x31c04d80ed0fc6 0x5414087510312) (w 0x316c00480850736 0x1540418a5a804b 0x9408687fd0572 0x222c41c84250a02))) (q (q (w 0x1d4443a88231106 0x26c1cd8281002a 0x5662d8009010a 0x1f4a012c8b30195) (w 0xe040128055837e 0xe6c4278829057a 0x9662d8009010a 0x231c38e82ff0481)) (q (w 0x940c381850fda 0x2400a82bd0ec6 0x3cc00ac09b18b6 0x5662d801503ba) (w 0x962d6810703d5 0x1de421280e70fae 0x1ac24c8c5b0736 0x52c4ba407b8012)))) (q (q (q (w 0x352403384f7009a 0x289c09587dd0b5a 0x126401b807b10de 0x1ac62d81090736) (w 0xe6c140832d0012 0x19e004806b18b6 0x1aa03dc0370ff9 0x1f3a041c0090256)) (q (w 0x19c41c8083004a 0xa04084807b031e 0x316c1cd800900d6 0x26c00a806b0202) (w 0x124419f40158012 0x1244509402586de 0x546058c5a80cf 0x1c603880d0802b))) (q (q (w 0x1c200ac0150171 0x1c63a8872d0342 0x54041c0c918b5 0x562cf8c5b0d7e) (w 0x22ba035c06b0e7d 0x26e2a188bd025a 0x212205cc6030889 0x17dc11040c7810a)) (q (w 0xe6c43987f10197 0xc040ce835c81a3 0x31c3bc817f1192 0x6bc0a588e481cf) (w 0xc042fb835d0306 0x39c41488370932 0x235c11040e7818e 0x1fb2068c0d101ce))))) (q (q (q (q (w 0x31c1cd80d100f6 0x1ec46a85aa80f7 0x3240048c5b002a 0x32c444407b98b6) (w 0x316c00a807b0fee 0x30bc4e8861880f7 0x19e431e88a303fa 0xe0c26486bd0d66)) (q (w 0x10940ca82b90932 0x15046ac86dc8197 0x19e41a1830f139a 0x124429784c90d7a) (w 0x236c19f88c505aa 0x109406588750bc2 0xae41cd886b101e 0x32441640cb832a))) (q (q (w 0x32e1cd80cb01a3 0x35d4073c4d11751 0x21cc065874502de 0x32e09f839b109e) (w 0x86a076c77912c5 0x32c0768829037e 0x368405f83d481db 0x3e40ca82b904ae)) (q (w 0x13402b82a503e6 0x941db81c5006a 0xae41cd80f9127a 0x14041c0819501da) (w 0x24063807b0196 0x3ce2128c5b002a 0x14bc19e83610db9 0xcfc4628d370922)))) (q (q (q (w 0x3cc3f185b10bc2 0x3b40658501084a 0x2462d80c7002a 0x2aa079c07b032a) (w 0x25c04887870b7e 0x124416d87190336 0xcfc4628d3705aa 0x20e42d885e111b6)) (q (w 0x5407682b901e6 0x1ec0048c5b018e 0x1ec076832c8123 0x316c00a8009018e) (w 0x940778484812f 0x32c04b85e10fce 0x65400480c7002a 0x9662d809100f6))) (q (q (w 0xb6c0b6842f0e31 0xb543c384850b7e 0x23143f38d3700ce 0x16c42f088db067e) (w 0xae404880251072 0x24063807b01da 0x2732012cc5b002a 0x1a9465b86c9176e)) (q (w 0x1f4c24880f908da 0x14042f0833f0fce 0x20a442d81bf0702 0x1ec06580ed004a) (w 0x2462d80c7002a 0x1c0bc8244804b 0x1624103825702be 0x1034046819b196e))))))) (q (q (q (q (w 0x9426040678336 0x2462188dac804b 0x39a012c0830049 0xcfc3a88171019a) (w 0x25e2488083827e 0x2732055c77906de 0x1b5c2b88541196e 0x231427587e70a5e)) (q (w 0x2ac0cb80710bc2 0xe042808779084a 0x35d406e80e68157 0x9400a873d019b) (w 0x6440a7812e81bb 0xfbc121842f02ee 0x32dc6d689cd07ce 0x60c1cd821f097e))) (q (q (w 0x34dc3f388c511b6 0x6ca073c5b10bc2 0x39c03840ed884a 0x25c07681970106) (w 0x1c63bc80ab01de 0x32c03880c901b9 0xaf462d8015018e 0x1c603d8009004a)) (q (w 0x9403880cd0e9d 0x1b5c2bc4025802a 0x22d405f880480e3 0x222c4d8833f0922) (w 0xe6c437852b01f2 0x20e0ca82b91112 0x30c364864509cd 0x11b41c183af0d4a)))) (w 0x12645d6889f13b6 0x65441982b9102e 0x12f 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,32154296157679423409373186054131757113508085415940),(3,4868318109604165922084120947654791),(4,14429388853),(5,15101255881),(6,65968618546274667738542343942266044420),(7,5608247083309310836769),(9,10330428900450345598981),(10,131951865298997),(11,5679748152584421537332547559735301),(12,20856405592772658254225414),(13,16979533911),(15,8855180337290299998354),(18,8855446029874890678325),(19,76473413536696955189829777),(20,1148557009308278985),(21,1351813),(24,20771337609743961784390301034488209425),(26,17047003262),(27,594280739471172763566899650624),(28,7674638256168252833927),(30,80820815757328),(31,74962256289203566832836784),(33,11007057972),(34,127555161342088),(35,9408979024653212901496),(36,515036255462052825211459403909),(42,139103254085686),(45,1139494828096168023),(46,9408969986661927780404),(47,9731907719),(48,10268778631),(49,110511657263239),(50,13490004103),(51,347127895643040242698082711909084865560711),(52,131951194415241),(53,117655797940248),(54,905311496300437556),(55,13490004101),(56,15200626082875171274800),(57,1040455773166035049),(58,13490069641),(59,13490135177),(60,141574580417182622171313540291119479521305),(61,8855446029874890276917),(62,1080948033141743668),(63,239478005799084820490659234402415346549747235487424518),(64,123709689569425),(65,41377089454153366189816459088462520345),(66,139104932773974),(68,13577884612119143186529),(71,614091105309861620140296314889),(72,981899631423725713),(73,99136086640974748669059077),(75,21924754807365450512475530164649294997239112081430),(77,1022576860013929463193266602039),(79,16107151472),(80,136902150586440),(81,131954348261448),(82,337599989369199483664182775651201734287480),(83,140750441906333),(84,17114521721),(86,1720444883825246273),(87,936843840786145416),(88,19949194611138482535448580),(89,32040297616812779986280471),(90,16644243480),(91,38386973832963681350451225),(92,136904298799297),(93,38386973733881740769042454),(94,126451421356105),(99,136903559970902),(100,2040009),(102,10537345077),(103,90170222338100),(104,136904633532488),(105,77077212075463598836686900),(106,1148557009375576279),(107,10000425012),(108,900805695502098460),(109,1139528365683712054),(111,103364361756724),(112,1148557009845362808),(113,10268876852),(114,14161658060),(116,34894767842420658075219174058499441811031088185350),(117,10000310324),(118,34155954870293305093595168),(120,551303958872552108944966869015059511828486),(127,10268893316),(128,123155570753623),(129,127008492937348),(133,9445872513348574822452),(136,100616992293014),(137,64987511112407046830227559),(142,8560325178182897877156),(144,5679688767733557450794167292837908),(146,84627500849890621204365319),(153,122609976590540),(155,1139543211977138333),(157,9408825852231861542964),(158,16712081633),(160,96717496956336108350971925),(161,1720444882952609847),(164,191585237966984945194384048190387371709755341108887598),(165,1080973871396167761),(166,21103644608692608973194863281422131204),(168,1080932088410931287),(169,1080982120351064196),(170,1139543211977195735),(171,138552827412601),(172,31240857634348440055852013311651984294608388538372),(173,138546787024920),(174,128103373414452),(175,788217905451991176),(177,846764701413154949),(178,132504910110873),(180,1004406081533935756),(185,139102583201892),(186,2292184664665230442980263334379552),(189,16980385985),(190,28412966746631784332730387),(191,138555176222816),(192,16175145191),(198,1117019159479066729),(207,1693419987257598008),(209,140754468536508),(213,1153045212617449524),(214,2150098845719558013830939430526982),(216,4772513297729498170630211276337890656881213469),(218,1315079681447600132),(219,869298093988085920),(221,2576165633193640807843323886100505),(222,11611185204),(224,12953460911),(225,1961826287425753689298559800113078265787056847611368775702),(229,16175145161),(230,594281344856536910495453610119),(231,12282355879),(232,11745419399),(233,15503581351),(234,12282290311),(235,15503646887),(236,15503515783),(237,12986944728737325260817),(239,140204712927443),(240,62642445447189708727783369215259836448),(241,139103321391204),(243,11208532105),(244,12953264180),(246,11879620745),(247,15637815461),(248,1008859098928128057),(249,96768164659336),(250,2292179711696147481844534563176480),(251,127554490237064),(252,2040049),(253,127555161325704),(255,307041168527758110209454997532),(256,38387564223371075929112638),(257,140203907670241),(258,1139534415144755255),(259,12483674284),(261,337595835044796159103012122802731792728089),(263,12282355862),(264,77077876478042664127168687),(267,76169411045731338307141684),(270,314470925711982431899725783072),(271,17114554525),(274,93696437038099775996960815),(275,106115355779246),(277,93702598165047054264614918),(278,1143996227424518168),(279,33854018585804027250221100),(281,42207532655818064481741839774296187016),(282,110511455780977),(283,127008023134343),(284,16712081641),(285,1040449725517127830),(286,4612122917624860639254),(287,572014334193360943),(298,628946084324738670260160610440),(299,11879702673),(300,16174686383),(301,136349710721144),(302,1540284404982276118),(303,103366039732276),(304,12953460909),(305,9408884439712907468966),(306,1085495065156059188),(307,81922609283096),(308,1139528366354800704),(309,12953460881),(310,16174817457),(311,16174686353),(312,14362288214),(313,12282388532),(314,12550823988),(315,97867541938228),(316,1117016410968490048),(317,118209782268051),(318,14698094644),(320,628946083992553136999522557980),(321,12987070831176427577376),(322,864791192133902361),(323,846774597487591476),(324,103366039601204),(325,103365100077108),(326,139100905775156),(327,139100503253044),(332,67297846542059583611342566561849425926),(334,99135754586074471641694213),(335,118209782014004),(336,7047507517102942773384),(344,123709689569481),(350,123159664394264),(353,11437256077716543168534),(355,106113879220276),(356,84628017399257081986621460),(357,77077876478042664596930735),(358,139101174472756),(359,37781330205429911982964758),(360,14094114868),(361,1148513574035103796),(366,131957301542989),(368,103366375276596),(370,16912678936),(372,12987079838376621506589),(373,17114603735),(375,10469974044),(376,869295344940531764),(377,136353803968598),(380,106115556941876),(381,1148548762098589886),(382,9408623190248629870644),(385,3481969),(386,100616321007668),(387,115461875507252),(390,124807187431476),(393,1139535514053419196),(396,97019507009774634582351879),(397,1794196),(398,31132533331943280693420039),(399,106115691372716),(400,12953575596),(402,1153061709319430294),(404,2576165633193640785307732891901977),(407,99136086636478846428848196),(408,12819292332),(409,140200551833772),(410,3837386685925652897799),(415,140204713124062),(421,38385793119740274898313238),(422,106115557154868),(423,13490094214),(424,1466516),(428,15638257865),(431,76473708756679523212722364),(435,4828284219529459777915237605325971874923118614),(436,12953255960),(437,16712016073),(439,279805582297442755326731616278),(444,112163609419908),(447,1612350795918467145),(450,138555176222792),(451,34155954870289456265691158),(452,36998185298977635240150162691437845901240288247840),(453,16644751446),(455,103372566488501108851007558),(456,963836847757901897),(458,12986944728737727979552),(461,2040039),(462,314470926228504788307146055712),(463,10810269444492654731308),(465,4665484109443757495728421985124487),(466,963883583378350214),(470,106390084321065883868069917),(474,1932166842198655008),(475,2109568691251538389290972765929480),(476,2109568691251464602314677927723016),(477,623997040118134172420624097367),(478,1044947826982305928),(481,1153060604707446836),(482,139100905914420),(483,15053020595190753755202),(485,115462211051653),(486,54979876782104),(487,1148557008167231671),(488,991319),(489,7342650915933889019956),(495,13909417050858997686327),(497,1860056471602651158),(500,10367642162315330510870),(505,9335065928874358128695),(506,99139665507500476169052233),(509,3579060206902842753046),(510,4783682726141453019239735569762428659135881236),(511,108211847831768195266109472),(512,33249297426092078395867158),(513,1089588),(514,38386973855493774786355225),(515,1008892088639037473),(516,16174760113),(519,125732454690528032190963780),(520,13422764104),(521,15033409632),(523,14362320982),(524,9150287705672744706081),(526,9150553440590747844660),(527,114912388489348),(529,1896049531741986838),(532,93696215424967663081955350),(537,87971199107219),(540,684615321202122776),(541,84122572824711),(545,8194885795656482901272291365355549),(548,16979828788),(552,824242853307678772),(553,8560325178182092259462),(555,299612925157369157343735128081),(556,103366643712052),(563,36574175444404036694376480),(564,1071984270166794375),(565,10537312308),(567,103367843486942513972305945),(568,100615582687284),(571,3579078225696647258134),(573,118208037281844),(574,140204443664480),(575,14647043593583743614985),(577,68461732384272830628379679893424906262),(582,77078356169944825498370100),(583,307041169708493860410606764060),(590,96718751551107551914565649),(591,1148557009375043636),(592,12913288357382778961998),(593,136897519943744),(594,140203236122769),(595,8356583033199127512619436105474070),(597,1153060605781114932),(599,209530557990172604677963060854804173387077892601733138),(600,16912424984),(604,127554490007601),(615,64985297399527713002004542),(617,2292174755704676234238833057022001),(619,111225344864159682557124625),(620,8377209640310172735990117018558489),(621,1884387),(624,12987016787980898770969),(631,132506654728328),(632,33551454927356013437829124),(637,1616862092596879415),(639,127008022601863),(641,999917328870793351),(642,1818839),(644,2271810634803806764752606127603721),(647,1085494518957596873),(649,1144046262788145329),(652,140754200436937),(659,279807395833728110513388732462),(660,10268778629),(661,38387195238940657437827097),(666,4685981958111276752969),(668,9372081033455855206592),(669,122060220309636),(671,131957301805228),(674,14093884491596093440062),(675,13208377720715449131055),(676,84628386370167902683971601),(679,3568273057008844520987282489614879135558271005),(680,13503584176538181550126),(681,65803925514002631188444720421774032925),(685,140204713058509),(690,96716463925156082155233305),(692,140204713058526),(694,96718751334929271772938265),(695,111225344864158031679070225),(699,118210654609460),(702,123710024220758),(714,33854018585804027250196524),(734,9408920465210988462200),(736,1117024657037140041),(749,138555177050213),(750,12214837302),(756,7748533334248317493300),(757,1491011),(758,116009483796532),(766,240188175866946180767973294100),(774,1751936540138848260),(775,1204276),(776,140204712665140),(777,1787965337157812228),(778,103366039478324),(779,1751958533056086060),(780,1823994134176776196),(781,1842008532686258180),(782,100615381483572),(783,188574767759422),(784,869298640253255708),(788,14429691956),(789,12986944724889437282336),(791,3547409),(792,88514981232656),(795,3449113),(797,3514649),(798,3547417),(799,97868213100596),(805,81922609283100),(807,104465886666804),(808,1783483730447679532),(809,14499618272979467206722),(810,1819512527466643500),(811,1842030525603495980),(814,11252991316006586122306),(817,1153027614190239760),(821,3547447),(822,9445633791772468871184),(828,3547457),(829,1153060609606557748),(830,14429659188),(831,118210989957172),(832,1153060609002414132),(835,140754468184116),(839,3318111),(840,14942340130748496445506),(842,1400689310483095607),(845,9335183005420361007156),(848,227059285344343),(849,103366039642164),(852,1148557003939094580),(853,1153060609002422324),(854,311992929939422362203222278210),(856,12617670708),(860,3514721),(863,16711950460),(864,3416421),(866,3383655),(867,3449191),(879,7010555477762455486575),(932,12282208403),(942,1148554259388268664),(954,968389378672681031),(956,4685981958111478079561),(963,16108069005),(965,4685909891719199383577),(984,9408924972660920205478),(998,38387453493357689371549721),(1011,140754603188397),(1028,36573843258877928788131872),(1100,2892057),(1102,109959283875945),(1103,232759024105024499357919133704),(1105,3383639),(1107,3383607),(1109,1071984270166614182),(1110,693275741660924309344107044884),(1111,1720444884228038718),(1114,28412966746631784064270356),(1118,3383679),(1122,140204713124076),(1131,1157562001888608320),(1136,1589827299149684758),(1137,3137889),(1138,38387564200849228897583136),(1147,194070111248454),(1149,240188175866986729659374632992),(1150,240188780329896536974230421536),(1154,122060220735623),(1156,11437526296993122934822),(1163,13758963860),(1164,1693419987928686648),(1167,12987016787980898795549),(1170,13208332683068834390054),(1176,1080948033208582196),(1182,31435871731111196889497625),(1185,1761428),(1195,1139532766213980314),(1196,1445725306958438462),(1198,34155733495849772466307094),(1200,13422796872),(1208,3449161),(1209,257520848090832965900827885576),(1220,194072325898302),(1221,628940642424331268322118254734),(1226,12987016787981905764384),(1229,34156213156237184156049425),(1233,257520848017045989605989679112),(1237,34156139369260889183625233),(1239,1157565308677881968),(1240,1157562001888608368),(1249,864776896871931929),(1252,160950341060645181805954252820),(1253,160950945523554989120541605908),(1265,137454121574547),(1268,96718234826099057001496593),(1272,14899929238),(1278,16912449657),(1279,7674638264415596716168),(1283,16711950529),(1284,9150553435095270719608),(1286,1720444884026351671),(1290,76473782543629425476608148),(1296,38387564200849228427616281),(1297,1720453),(1299,8855401035659521876039),(1300,1044962122310688903),(1311,2064505),(1323,1148557009308360914),(1325,106389641527147772022104089),(1327,99136086640987943144554504),(1331,14647012062339038109700),(1336,139102919516317),(1339,11437260579666835742739),(1340,118210453495986),(1347,14942159953224739758086),(1348,13208440776058035019846),(1353,14094467093),(1357,210015244132399),(1360,11437233557518913232918),(1364,1135029716073300092),(1365,65803925514002631188525785215066701853),(1367,168797668150216573936684183442075429158916),(1375,96718751605150747711701024),(1376,108312969494662),(1377,99135754568056224505602065),(1382,1720444883154100286),(1386,1044945627757215825),(1390,1860020734723022870),(1395,17114800369),(1398,122408425186410819356295234),(1405,1445689569004937238),(1408,15237582597774652137494),(1411,314470925933212750347128668192),(1421,130305551278212),(1422,11437445232199427612719),(1425,168797668150216573936684183444274720972806),(1430,16980582625),(1432,17114800353),(1437,1860056472676524094),(1439,1139548160853377249),(1444,5192893617573409702023919610232966),(1447,17114800321),(1448,16980582593),(1458,1860043277261791305),(1459,16980582641),(1460,111225344855152483302383633),(1468,84628386334138555909193748),(1478,16712081601),(1480,1761476),(1485,9408884439714182586569),(1491,1761413),(1497,15237402452140289875993),(1498,19647332235249631732432918),(1500,136904768757953),(1505,131957301747884),(1506,1040453574143393927),(1512,15235317908),(1513,14430085321),(1514,12987016787982039588881),(1521,138003609215111),(1527,38387453493361538668937248),(1530,1720444884026400823),(1533,8560329696078257004680),(1541,17114833145),(1542,689133216293068936),(1544,31133566520765789206003734),(1546,1139547611097202752),(1550,137454390231218),(1552,9445872486409399926916),(1554,11437256077716543168550),(1555,13208364209366677250121),(1560,17046683769),(1562,470472529852196690280275697737),(1564,1585320401457225760),(1565,15436062822),(1566,16913317990),(1567,1148555359436914863),(1569,16644022392),(1570,16913465464),(1571,131954818097257),(1572,30830043577577798159613956),(1573,15033376864),(1574,16644833376),(1577,138555109081189),(1579,9298059812248247607377),(1581,16643981365),(1585,99135754568063921825587268),(1586,10201538584),(1595,119687567288493311217205314),(1611,38387564200849228897525792),(1619,15200626076827186176032),(1627,17114325164),(1655,1116993323036344440),(1656,279807698175895012607363776544),(1657,1116976830361927800),(1665,11437553330685716389913),(1669,12885925952),(1673,140204511453359),(1681,4685968447862754230310),(1687,96718234970215894479208465),(1691,1153060609606402205),(1696,1153061708514320556),(1697,8892267488468502978696),(1705,84627205701971148200394772),(1706,702645111263600673),(1717,126457259958377),(1722,1286291),(1727,12214804534),(1730,8194885799887981708993058270806048),(1731,14905446628856040898589),(1734,15237582615368918556697),(1743,1540300897656692758),(1744,1139506373773656209),(1749,9798992004),(1750,14631420108),(1755,116011228913830),(1758,9150485859658302169097),(1760,140754468503740),(1762,84627500849876327553220625),(1768,8486204919017993150497),(1771,12986944719391476154397),(1774,8276094662233603991441753449431069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721374 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c45a8db71525 0x34dc24883cf1786 0x16c419f88c50fce 0x21bc04b888b1362) (w 0x3240ca82b90736 0x25e44480830fba 0x9c08883310465 0x1e40a580690336)) (q (w 0xc92013c5c90932 0x13f4013888b1362 0x25c077874910c6 0x21bc0648a271066) (w 0x1f740ca88170736 0x215444480150106 0x9400480c700f6 0x3343a5400998b6))) (q (q (w 0x2600a80250012 0x2600486bf18b5 0x560c98057076d 0x9603780651b55) (w 0x22013c1171b55 0x146441440098b3e 0x1be0bf85f3165a 0x2600481f918b5)) (q (w 0x304420081c50dbd 0x6241fe407b8702 0x262cd80088107 0x20e14885eb0105) (w 0xa8a04bc4bb0a05 0x70411340ab839e 0x15c0c981288187 0x161c2da84088197)))) (q (q (q (w 0x2e9c58d841f167e 0xeac1c885f91722 0x2a442d40cd89ee 0x11fc55540dd9076) (w 0x3ce00d885881cf 0x1fea06dc0db0fc1 0xe5434840f784d2 0x63c6eb82e915da)) (q (w 0x21a4054883c820f 0x2e6c2af82fa8153 0x24621e80908213 0x3684048825713fd) (w 0x43603a821f0336 0x36b2088c4bb0265 0x2a2084c109043e 0x2433e41178b32))) (q (q (w 0x43e087861c8257 0x4b6004828d0b89 0x4ce18b88af0375 0x8942148a77095d) (w 0x19e4335863d0ada 0x61c2d288090de2 0x17ec2554145862e 0x8dc1ef8766828f)) (q (w 0x250c314864b0eda 0x1b9c45e80ad028a 0x17ac226801b0b4a 0x36120a7c0090522) (w 0x1d5c12581071b0e 0x1824264868703c2 0x17ac2618425001e 0x1ae437886790fba))))) (q (q (q (q (w 0x3e00483410dde 0x20ca0a3c009028d 0x329a0b6c83516ce 0x122c0d8416f9b1a) (w 0x3e445685fd0c76 0x1acc0734171832a 0x11bc07c88a3113e 0x14d41c088770fba)) (q (w 0x12640c4817d0bd6 0x1f5c0b7886e81cf 0x1264140818901ce 0x14ac3e740e78b92) (w 0x1f7a0b7c82d1052 0xdc3f641778566 0x152400c80ca806f 0xb1a00cc00908ae))) (q (q (w 0x2402140cb8012 0x5e647083ac8087 0x43e00480e3021d 0x5f66d5852908a5) (w 0x7441e28459040d 0x1840fd81f70786 0x74c1e241838012 0x5f429480df03ee)) (q (w 0x2406781831b56 0x5f6004825e819f 0xa220c1c00904ed 0x2414341858012) (w 0x64e004828a8323 0x35a0cbc00908d5 0x2407540d78012 0x69e00481b481d7)))) (q (q (q (w 0x9d20d7c00904e5 0x2416641b18012 0x6d6004828c8367 0x24c20ddc00905a1) (w 0x2417041bf8012 0x77600483048383 0xf120f2c009042d 0x2420e41eb8012)) (q (w 0x7f6004847a83ef 0x123202ec00900b9 0x2424f42178012 0x86e00485e88433) (w 0x7fa110c0090c1d 0x2430841ff8012 0x8ce0048620844f 0x18fa058c0090161))) (q (q (w 0x2432742378012 0x90e00486628483 0x1b2122c0090cd9 0x2430a406d8012) (w 0x9a6004862884bf 0x19fa139c0090cf5 0x2434042758012 0x9fe004868684ef)) (q (w 0x1872140c0090d35 0x2416942878012 0xa2e00486a88513 0x1aaa116c0090459) (w 0x240d5428d8012 0xa5e00484488357 0xc1a152c0090d45 0x2435842ab8012)))))) (q (q (q (q (q (w 0x99e0048266855b 0xa157c00905e1 0x242bb40038012 0xaee00485ec8573) (w 0x192a0adc00902b5 0x2413e42c58012 0x1f6004807c84fb 0x100a071c00901c5)) (q (w 0x2417c42c78012 0x34e00480d2859b 0x7a2168c00905f9 0x241e941e98012) (w 0x42e004810a85a7 0x6f216bc0090619 0x2422841bd8012 0x576004815c85b7))) (q (q (w 0xa3a06fc00901bd 0x24132428f8012 0xa7e004829e84cb 0x11c216fc0090699) (w 0x241e642e18012 0x26004813a85d3 0x1b407f84331b55 0xb340c2406380c6)) (q (w 0x236046898a80db 0x215a09dc17f1119 0x62c4f440dd81ba 0x1d0408080dc82ff) (w 0x4640468006830b 0x6d404081631b56 0x12b40fe806914e2 0x7415040078352)))) (q (q (q (w 0x73c10782a302a6 0x4ac05a401d835e 0x2062878dac80d3 0x1a4046c27100d5) (w 0x54e2cb8c4280d3 0x58e13a89051b55 0x1d320c5c12b18c9 0xdd401641a98256)) (q (w 0x68407f80870056 0x18c09882650332 0x38c03b81cb02ca 0x35c0888162805b) (w 0x1c7a031c94317a6 0x21e2cc882b08ae 0x13cc5e28ac105a5 0x21c27b8d6b1156))) (q (q (w 0x28340e284910a82 0x8340ff8c250286 0x15b41a18a9b015a 0x1b9c33c866b117a) (w 0xc5c22681950de2 0x12a043c36d00c6 0x22c18983a11452 0x4400b8dad1b56)) (q (w 0x3d40e28c490476 0xd9c53b890901de 0xc5c335863d0c5e 0x13dc2cc885f0b76) (w 0x5e12682490b4a 0x2f142c88ac10321 0xdec248854109da 0x1c1c1d981db17ea))))) (q (q (q (q (w 0xdb4226868d0d7a 0x5c2b6404b884e 0x109c02b804b0cf2 0x1c7c27b8d6b033e) (w 0x21c2cc85a51056 0x29c415c821b0336 0x4fc0cb81fd036a 0x16ec031844d032a)) (q (w 0x2b419482ee802f 0x15e2d286e7117a 0x6b412980510251 0x185c07a8a670cb2) (w 0x83416c84290ca2 0x15b41a18a9b015a 0x19e4335863d117a 0x14618b86f10dce))) (q (q (w 0x89448480b30535 0x2b341174087862e 0x21c33586950e0e 0x15b41a1820d05b2) (w 0x166442f8317032a 0x31401984f0810f 0x29dc484829b17ea 0x19dc45388bd0106)) (q (w 0x217c41580870ce2 0x35ac06c84df0b32 0x18c51f801700ae 0x17ac1428d7f062e) (w 0xa0c1c48654802f 0xde400880b08067 0x3d431e83d90252 0x268c1dc868d091e)))) (q (q (q (w 0x109c56184950936 0xdb40cd87290416 0x29c415c821b011e 0x20d443d844d027e) (w 0x45334057911a 0x14243288299024e 0x18f453b8a9b1b0e 0xb642b6820d0cd6)) (q (w 0x618b82b30686 0x21e0838a9b1b0d 0xd0c2b680010d7a 0x22e18b82b3032a) (w 0x361c263814d1541 0x41c6eb80c50282 0x19ac058c6b90106 0x1dbc04587070e0a))) (q (q (w 0x20d4443887b00ae 0xb542b68c4300c6 0xc5c15981950686 0x36ac189807280af) (w 0x312411d80111b5a 0x29dc61280ef01ea 0x7fc025866b06ce 0x23c0cd87290492)) (q (w 0x7f453882b90436 0x11340ca813f032e 0xb54106888d10f6 0x219427e887109ee) (w 0xc5c1598063106a 0x405887048097 0x6541a1856d0cd6 0x21a000c3170566))))))) (q (q (q (q (q (q (w 0x1dbc00086bd0e0e 0x15b41a180570096 0x20d4443887b032a 0x310c18b82b300c6) (w 0x31400685528003 0x3635c80831bae 0x109c0ed87750765 0x66c093872901de)) (q (w 0xae410d808f06da 0x343b781b514e2 0x25c431b86b914ee 0x19c43398677114e) (w 0x20d4621888d0002 0x221c18b82b300c6 0x113400b87df10f6 0xe2c03481950bd6))) (q (q (w 0x20c060800c8003 0x1fbc2cc87f8802f 0x662680010097 0x15e156825f1b55) (w 0x1ce06b80eb1b55 0x20e08d829f050e 0x21e075802b0305 0x15a000c0830001)) (q (w 0xaa40e781d503d6 0x15e0d7828f0662 0x1042000c0010715 0x2afc019408f80c6) (w 0x2b4099800f0fc2 0x22f435c824f0496 0x1b9c37781e10cf2 0x109428584670de2)))) (q (q (q (w 0x654142808f1232 0x15ac2e4818b023e 0x1fa007c0010bd6 0x19c4319824b0392) (w 0x150c59d8b071a46 0x41a019c2b3062e 0x654221807f1132 0x29dc006408f8566)) (q (w 0x19cc33b88a70c6e 0x3d4211400d8ce2 0x92c083808f0d6a 0xc5c006856d0886) (w 0x314a047c2b3032a 0x20d4047876f04fe 0x21ec43281a900c6 0x15ac304800f0fbe))) (q (q (w 0xe2c00085eb0b92 0xe2c041804b189a 0x3e29784dc8003 0x134025cc0d0e51) (w 0xd1c04c8126815b 0x262433886330992 0x65415983171602 0x132447181428133)) (q (w 0xb340ce81b68163 0x17142fd853e8167 0x7ca06bc1b304e6 0xd52083c261037a) (w 0x4460d9826d0bf6 0x51c08881bd0641 0x46e01581928223 0xab413381299b56))))) (q (q (q (q (w 0x5060d78a788267 0x50e1a0859905d1 0x6f4302826d0165 0x8cc3b880cb014e) (w 0xc840de811c814f 0x13fc1a985210656 0x64318870b04d6 0x1d7c2f58341005e)) (q (w 0x3642d286f10c7a 0x6416281288033 0xab405382970222 0x3a200cc1410466) (w 0x1322053ca8907fe 0x2f1427f84910296 0x311c01780a7105a 0x46a053c82b1066))) (q (q (w 0x29c059cdab01d6 0x22400b883309c2 0x1b1445e86b90606 0x1b9c37786ed0c7a) (w 0xab462385a50de2 0x62451f81b30222 0x172415b80630032 0x50c0a085eb089a)) (q (w 0x40a08d7f0002 0x2260158daa8033 0x1b200cc5970031 0xab4059406d832e) (w 0x6600c8c4a814f 0xde420f83ed0071 0x641384039800a 0xa5c059cc450033)))) (q (q (q (w 0xa5405f81208197 0x76427a820b05ae 0x21c42a083a109fe 0x22f42e888e50b9a) (w 0x132435e86b30c7a 0x18c41a84250312 0xfc23c40d9814e 0x149c16080c3012e)) (q (w 0x139201fcbc50232 0x18f436280170526 0x80437186d70dc2 0x150c11f803f0ae2) (w 0x125424d8bc510e2 0x170421280d90922 0x11340538063106a 0x6cc432887b1036))) (q (q (w 0x221c0f4874d0312 0x211c42b811103ee 0x32c3b780010166 0x5e0fc80018032) (w 0x6641e859d018d 0xfe15381d500e5 0x42e480170a71 0x1d940478862802f)) (q (w 0x1d0c42f87d51056 0x46405340638bd6 0x133c077834b05aa 0x1f3c0b6882d062e) (w 0x35542d1839b0e7a 0xa5c09580c900c6 0x99a04bc08516ce 0x1d2c26789430232)))))) (q (q (q (q (q (w 0x4ac5b3839b0e8a 0xff4382808a8167 0x133c43b876d001a 0x250c05f80730232) (w 0x1d9a045c2b3062e 0x22c435886f011e 0x2d9c1cd83170166 0x22e14b812b1aaa)) (q (w 0x1f5a031c0630fdd 0x25c04587dd192e 0xa5c5b3839b1aaa 0x141424885eb0256) (w 0x325a045c001010a 0x1cdc3f487f71386 0x1244031808b0fe2 0xa5c09580c90a0a))) (q (q (w 0x2145b3839b0106 0x1f4a031c001002e 0x214440380830066 0x20a4283839b109e) (w 0x2d9c42688550192 0xa5c20387630e82 0x21403187ed0256 0x222200bc001002e)) (q (w 0x44a019cb8d013e 0x11344a180730232 0xe6c2d684f7187a 0x2d4400080170066) (w 0x400c80170002 0x5e00d84b08003 0x7ac099401990ca 0x16c0d0843b1a86)))) (q (q (q (w 0x13240ed84150e52 0xb441a8b650d66 0x6c3b787f9031e 0x424c80e3052e) (w 0x40ad801b0e9a 0xb600080190b3a 0x40168017110d 0x1fe42ce80f6802f)) (q (w 0x118c00b852b0fde 0x6c415240178002 0x13bc13281eb040e 0xfc41d2402d8302) (w 0x156412684f30b2a 0x2fbc47e822303a6 0x109c16a81eb0162 0x1dc3948133106a))) (q (q (w 0x604016805b00c2 0x1fe4438818f062e 0x118c14b801b0ede 0x1d3400080170932) (w 0x5e000815b0036 0x56c00b801b110d 0x400c859d0002 0x118c3c580f6802f)) (q (w 0x367c1fb865c8067 0x187c26482531872 0x26410682291312 0x1f3418b81950176) (w 0x126443d87f9016e 0x18e07c82910bd6 0x5c03185970065 0x6c4fe40178002))))) (q (q (q (q (w 0x1942c080448067 0x7ac14680a70b8a 0x7ac05340638396 0x18a042c1cf03aa) (w 0x92031c2070b6a 0x18c12c80450442 0x33bc02b40638396 0x15e3ef81af010e)) (q (w 0x214045c3310545 0x2232047c28f035e 0x400b803300ae 0x5c6218597002f) (w 0x1040b5807a802f 0x7bc0f5813101de 0x7c030883309ee 0x36ac06485ad054a))) (q (q (w 0x88416385930576 0xe6c43788630376 0x56c5b3874b037e 0x7e00080170932) (w 0xce3fd852b10e5 0x1d9c435800d0905 0xc5c1598b0102de 0x305428c852b080a)) (q (w 0xa442f5839b0be6 0xa5c4e1800101f2 0x21bc29587f6801b 0x400f8033001a) (w 0x56a006c0170736 0xb8416d401f96ce 0x168c00f874b0fba 0x6bc19b8236803f)))) (q (q (q (w 0x75402f80448083 0x9bc02081e500e6 0x13f461a807918ae 0x6540d780c9106e) (w 0x219c3f0881f10e6 0x8e41cd84990ff6 0x22a020c00116ce 0x1f7202fc085051e)) (q (w 0x7c0208889011e 0x14e2006c017001a 0x16ec00b85c903f2 0xdcc040400d801a) (w 0x6ec230858f089e 0x1fe400d87fa802f 0x10621c874c803f 0x44403cc1571119))) (q (q (w 0x223203dc00108c6 0x36c3ef408193fa 0xeac03d80a28117 0x30846e0407b801a) (w 0x29c44380050bf6 0x118c03c81b30036 0x25e0a88886800b 0x4006807b0009)) (q (w 0xd44036400582a6 0x7a41b4406d832e 0x2665c6886280f7 0x304423782930c3d) (w 0xa5c073886f144e 0x118c04c8b8d1112 0x2841d5839b0932 0x403d80f90522)))))))) (q (q (q (q (q (q (q (w 0x27a03dc00d000a 0x34002807b171a 0x21414782ae80f7 0x7040de831e810b) (w 0x21bc0d782df186a 0x12645c688630fba 0x1403d80a10736 0x1ca2002c001001a)) (q (w 0x1c0c18184d700fa 0x126427c85430a8a 0x33ca006c3170ad6 0x21c41ac80cf0056) (w 0x20d403b8131001a 0x38c00c801f0522 0x142b586090082 0x40ad801b0b92))) (q (q (w 0xa5c3b7818f043a 0x1424c815b0036 0x1f32006c001003e 0x12640ca80b7073a) (w 0x6618b80050002 0x36000801f001a 0x7e432817310cd 0x22c0d7805f0101)) (q (w 0x54c0008463001a 0x17e064882a801b 0x17a03dc39b01a1 0x17e1cd885d0ef2) (w 0x38c064807d0e31 0x1d456a407d8ad6 0x101c384836b17de 0x2a241bd807d0e7a)))) (q (q (q (w 0x15144cd87010d8e 0x12643bc84f90a86 0xc5c00282970002 0x4c435086b280fb) (w 0x16b4212815d0992 0x1d9c071818f00f6 0x424c807d0e8a 0x1ee00282970736)) (q (w 0x17c03d80c9006d 0x142b5800102b6 0xefa03dc00d0736 0x13241108415004a) (w 0x270c20086b306f6 0x13e42a183e306d6 0x1fbc3f88037052e 0x1ec07c80190066))) (q (q (w 0x142b580010932 0x1f3a00cc00d0736 0xce3bc80c9011e 0xcc1cd808f0fad) (w 0x642b585c90a72 0x660008005001a 0x17a019c24100e5 0x400c80378b3a)) (q (w 0x35a006c00d000a 0x144c06183c90b6a 0x1942348045020e 0x660ec85c906b2) (w 0x21c400c895d1069 0x15ac24c80f91442 0x1dbc0c481b3014e 0x22a00cc01b052e))))) (q (q (q (q (w 0x10403c8019010a 0x7a4002800108c6 0x2d440ad4019801a 0x17dc0648244808b) (w 0xf8c3598bd50776 0x11407c84990ef2 0x3244ae882c80bf 0x17c43982971ba2)) (q (w 0xe6c0f4849901f2 0x2143e74045808a 0x1f5a02fc3850192 0x17c3bc8873010a) (w 0x400c839b008a 0x54c006c00d000a 0x1162ce82e88033 0x400680370031))) (q (q (w 0x6b41644005800a 0x2ed419a8633038e 0xe0427e8add127a 0xc5c037800d81f2) (w 0x214440382bd109a 0x1d8c1cd884f08c6 0x9fc080840703e2 0x407988570be6)) (q (w 0x216402a800510b2 0x2e343f64019800a 0x3cc42b88550032 0x12e200cc0050002) (w 0xdac15689cb004a 0x7140e382d5035a 0x348c19a834b1052 0xaf407c8317001a)))) (q (q (q (w 0x150c2318851100e 0xe6c427884d09f2 0x40420381f10ec6 0x215c42c8019052e) (w 0x154002800101e6 0x215c251800510b2 0x6002800101e6 0x660d7803f050d)) (q (w 0x14426859d0001 0x1609b87648003 0x1d0c002818700a1 0xad440585a50256) (w 0x20f4000817b0fde 0x2c6b5400590c6 0x137c41e8001000a 0x512002c00103c6))) (q (q (w 0x2c3b2882b019a 0x17e442f880b04fe 0x5ec3f782b5107a 0x219409587430002) (w 0x218c002885d0736 0x20c3ea4005907a 0x164338005107a 0x142318b2d003d)) (q (w 0x162cb800110ce 0x4bc09a852901fd 0x219409e8000806f 0x1664002c863000a) (w 0xa040eb8c1c807f 0x36ac22a811504f6 0x6bc14f828f04be 0x156039834e80a3)))))) (q (q (q (q (q (w 0x11342568a230205 0x4ec256815480bf 0x1be000803f0986 0x17e4037810b108d) (w 0xfc00084c30276 0x1e62ce800480df 0x2cb42ed406f80de 0x221c002c00500f7)) (q (w 0x1be0378001007e 0xde0d280e3006d 0x744031407d8002 0x17e413b828d00aa) (w 0x20d4102805680c7 0x4261813b00c6 0x1bc01f807908c6 0x5da02bc001027a))) (q (q (w 0xfc4434063857e 0x14000403f80ae 0x2c0464005807e 0x4ac1f9403f8002) (w 0x1f7a02bc0b50002 0xfc02b87d50b32 0x2d201fc15302b6 0xfe01f808d021e)) (q (w 0xfc2d1812b00d5 0x15c03d874280af 0x201fc001007e 0x53c415400b8016) (w 0x1f54433800b113a 0xfc2cc80050ad6 0x17142668be280af 0x1cc58d81a30072)))) (q (q (q (w 0x91c4a18ba71722 0x10642b2856d05aa 0x127439480070ede 0x47c1a0856b0b92) (w 0xc5c00084c30276 0x144ac87df000a 0x1fa003c7df062e 0x17c0004039824a)) (q (w 0xfc005800710e2 0x310c2cb800780ae 0x2003c083000e 0x3bc1a5400b8d7e) (w 0x1d944f8818705ce 0x9a401f87d50afa 0x1c005859d0002 0x31c17940078106))) (q (q (w 0x20f42ce8007107a 0x740c14007800e 0x7ac1078a090056 0x2cb403181af00a2) (w 0x130c09d80050ad6 0x211a005c2bf0002 0x1c15f800b018e 0x20c2ee400b807e)) (q (w 0x1c00584170566 0x5ec3f74007807e 0x166413c400b90ce 0x1afc00380010016) (w 0x762cb800b8002 0x16744328a070fdd 0x2c00e8001000e 0x2e2cc801e800f))))) (q (q (q (q (w 0x165c2d1800708c6 0x1f46818742803b 0x217445787070cd6 0x21943ea839b062e) (w 0x7e00e8007000a 0x7459680370e99 0xfa4091403f8002 0x150c27d8547035a)) (q (w 0x1dbc07c887b0bd6 0x47c00282970832 0x81441a8055005e 0x7400384630fbe) (w 0x3e4031834b0002 0x146003801d0fbe 0x7641cc825508d1 0x142b585c906b2))) (q (q (w 0x634028405780ca 0x20d402a805710e2 0xa5c3ef8419040a 0x401f811f165a) (w 0x740038463000a 0x4ec2ce801e807f 0x7400084c3007e 0x4ec5968278803f)) (q (w 0xfe00e80010986 0x7c01f801d1885 0x116022803e803b 0x14600f8d0b007d) (w 0x6ac12186331b89 0x20ac3b283810136 0x1c07c80050002 0x1b45dc84f70b3a)))) (q (q (q (w 0xfc02880b90c06 0x7c00e80450002 0xe6c00f803f1876 0x7c01f85dd003a) (w 0x160da8a148003 0x21c00c8221004d 0x2a2000c001035e 0x1e000886507a2)) (q (w 0xaec1e5401d8b32 0x384447401f8056 0x7c67940278002 0x7e12d80770262) (w 0x2540e88d130745 0x1840d881bd040e 0x29c1528193020a 0x7ec0118cf2807f))) (q (q (w 0x68402d80a502be 0xdc12382510e52 0x6c00f8027052e 0xdb41c7845e8047) (w 0x25c4613832f0a82 0x19c433988a30d8a 0x1c2022c381084a 0xfec23b86c50a4e)) (q (w 0xa4c14a8311124a 0x8c0228349068a 0xb540f58223067a 0x20d42908425007e) (w 0x9c04b84f9003e 0x1740c2876f031e 0x96c01b888f052e 0x118c020801b0116))))))) (q (q (q (q (q (q (w 0x17ac26f834100d2 0x6e000815b000e 0x35046d684b70ad1 0x8e2ad85e30432) (w 0x1af452d84a10991 0x151c1bf807f0c7a 0x654221868f084a 0x2c7401c40378002)) (q (w 0xdc366866b0c7a 0x65418e8443150e 0x247c24386ac806f 0x1ae41bf8a5b0992) (w 0xdc33886770d8a 0x10940ca82970ede 0x221c06e883509f2 0x17ac02382eb042e))) (q (q (w 0x21ec00d8063000e 0x223c42387df111a 0xb7201cc001003a 0x151c0ff8aaf0412) (w 0xb0c5bc801304ba 0x19ac31e88a30d8a 0x2da40fa86e30dae 0x14bc128842b1356)) (q (w 0x65c086812d0e52 0x223c2d8887b0ede 0xcd407c8195070e 0x1c013809709f2) (w 0x18c3ef8039111a 0x400e85eb0036 0x2a1c2108170807f 0x1060ca84430a9e)))) (q (q (q (w 0x4c48f80c10005 0x19dc31b86b91aa6 0xfc23b80410ce6 0x17ac0ca8387066a) (w 0x25c27c80f910f6 0x743ef888d004e 0x1c01c801b00c6 0x215c0ef8a568007)) (q (w 0x223444780270006 0xa2a001c001003a 0x2fc02240138336 0x340208171061e) (w 0x5439480130ede 0x25c1b784250926 0x215c0ca83fb0046 0x81427e8381066a))) (q (q (w 0x118c07c8003106a 0x223c3ef888d0072 0x6c031801d10f6 0x167400080070bd6) (w 0x1744f14003800e 0x20c00540079b56 0xce4055400b8006 0x1cc003400d835e)) (q (w 0x2e2cb800a800f 0xccc0de82a10381 0x75415382a30076 0x6bc0438237000e) (w 0xc4478007801a 0x2c1a084df09b6 0x461840038002 0x3600081168017))))) (q (q (q (q (w 0x24425280af0511 0xac45fd401380ea 0x1294168401b9b5a 0x361e8800c804f) (w 0x245c01281cd0469 0x960cb8d750636 0x21942aa80d518a5 0x211c447800310e2)) (q (w 0x211a01cc001001a 0x223a01fc00d04d2 0x3401c88470052 0xe7c69740298002) (w 0x12426e8729034e 0x36b422586c112ae 0x82410a80110042 0x2c6c1f583f1081e))) (q (q (w 0x14bc3c3836d1786 0x121c2e2845f0a9e 0x7ac2d888650916 0x2f1403983410422) (w 0xbac06e84bd089a 0x223401488350b82 0xfc3b7811f0832 0x1a40318039110e)) (q (w 0x223c2f5887b0fbe 0x34423800310e2 0x13c54340118002 0x3c2010c5fd024e) (w 0x1af431e802101ea 0x17ac2218011132a 0x1dbc03187df10f6 0x1a408f803f0832)))) (q (q (q (w 0x223c17580dd084a 0x22340148835108e 0x40068039110e 0x121c1fa86ac8023) (w 0x1ae46eb8a5b0992 0x44339867712e2 0x109425e8bc500e6 0x17ac22682eb01ba)) (q (w 0x221c001887110f6 0x47c01f84190ede 0xa441a80390b82 0x223c4238069111a) (w 0x346218001001a 0x1d3407180168023 0x7b45a487b0802f 0xb4067806103ce))) (q (q (w 0x314c2aa81810bc6 0x21c44478865002e 0x1d3400884630006 0x1d3200bc001001a) (w 0x314a00fc00d003e 0x860068865052e 0xdc435a897118c5 0x110c2a786190c56)) (q (w 0x122c07d80fd031e 0xa7430d4029890e 0x18ac26483c708ca 0x19cc33b89710d72) (w 0x109424584870052 0xa607d80fd031e 0x297c016c0930159 0x25c4221861906e2)))))) (q (q (q (q (q (w 0x132c35e86b50cf2 0x3bc07e80fb0052 0x21ec432818f084a 0x4cc017822a8053) (w 0x13242488c3f03d6 0x19dc32488a70d72 0x63c2a786910ce2 0x7ac21d8132805f)) (q (w 0x1d744d58c3f0e52 0x21941ec848b0a66 0x38c0018871111e 0xba01cc0010e9a) (w 0x21c401483fb08ee 0xe40c784250006 0x22342f5887b0fbe 0xd0402e88650b3a))) (q (q (w 0x1dbc447874d01c6 0x7c41a85c10042 0x3400b88870022 0x6e400740298002) (w 0x1a140c985c50d82 0x119461f83b103d6 0x14c025400f8922 0xdc40078973009a)) (q (w 0x4077888f10ca 0x18ac1be88f6801f 0x186c30983c718ee 0xc4388487001e) (w 0x21ec01c818f084a 0x21942ce888d0bd6 0x1d34071834100ba 0x1704010876f111e)))) (q (q (q (w 0x5c443801f106a 0x343ef80fb01fa 0x268a007c0010022 0x25c44328371005a) (w 0xb621284cb0d6a 0x26ac16a852f06bd 0x130c1a0805902fe 0x2741188d86805f)) (q (w 0xfe128817f0ade 0x11e071805b1819 0x11c394802f007d 0xb430686190c4e) (w 0x1adc33c862f0606 0xa5400784cb0d7a 0x38c07780fd01f6 0x22340c784250e9a))) (q (q (w 0x1704010876f0b3a 0x5c443801f106a 0x21ec43287df0022 0x3e014800d0bd6) (w 0x17142c98b1b0555 0x33c2014c0df054a 0x1544394849104a2 0xd0411184a50596)) (q (w 0x130c0018871111e 0xa2016c001110e 0x194c367802d03d6 0xe400783fb08ee) (w 0x1740c7859d111a 0x170421280210ede 0x5c443801f106a 0x21ec2f5834101c6))))) (q (q (q (q (w 0x1d34008888f10ca 0x314a007c001001a 0x3444788650046 0x136435940178002) (w 0xdcc0a48bd117aa 0xc3c18a810907b2 0x182c167823d0062 0x223c43d8341111a)) (q (w 0x221c0ca80f90986 0x42200fc001032e 0x59c16582070a7a 0x1e1c0b081690272) (w 0x16c40da8005025a 0x65c0098729003e 0x130c4478341043e 0x440078063002e))) (q (q (w 0x21c41ac85eb0fbe 0x160008003001a 0x4e07c8bb3094d 0x19e4335863d0385) (w 0x2c8a00fc0f90d7a 0xb8c4e480218632 0x106c32b84d30a9e 0xc4400f84c91bba)) (q (w 0x3e423b8013062a 0x5c2009c48b032a 0x131424b854f0042 0x3e423b848b0026) (w 0xc545d94013832a 0x65426386b3003e 0x23ec125801e8043 0x153a011c1950996)))) (q (q (q (w 0x11dc011842115f6 0x8424b819501f2 0x228c06281588053 0x361c33883191392) (w 0x132c348854f09a6 0xc54188801f09c2 0x4c01084970052 0x1dbc23b8c450b76)) (q (w 0xc43d8835000a 0x5c443819501f2 0x1f7c008800f00c6 0xee2002c00d0bd6) (w 0x1184013836d1b7a 0x40cb83ab111e 0x65407c800310e2 0x10942e087df00c6))) (q (q (w 0x140068017110e 0x7a010c00f0022 0x4c4ca8023062a 0x1094010876f0b3a) (w 0x17ac00b8887000a 0x343ef886510f6 0x44007819500c6 0x1dc48b801a800b)) (q (w 0x3e13e80e306b2 0x5e41a820518a5 0x1f7c432874d001e 0x44231800310e2) (w 0x3e006800510ae 0x223c001820310e1 0x4006800510ae 0x14c417381748037))))))))) (q (q (q (q (q (w 0x295c394888d04a2 0x15040728415088e 0x11a413183bd077e 0x1cc0ec839900ca) (w 0x942de876f0832 0x21c4447886506b2 0x47c00288570006 0x6c443800f00c6)) (q (w 0x118c00b8001001a 0x1f7c00288570022 0x21d2002c00d10ca 0x3600084db000e) (w 0x60c150803b00e5 0x2c19981bd02fa 0x340eb82a70546 0x140d780030682))) (q (q (w 0x36ac01d82a08017 0x360d7804302fa 0x21c40eb833b0545 0x140d7800b111e) (w 0x6ea001c0010006 0x1d4401a822d0576 0x5742d640058002 0x3e07181308017)) (q (w 0x2c00782c701fd 0x302c001400b8006 0x16002800b05ca 0x88c009801f14b5) (w 0x64c4a181eb1096 0x101c3b982b31106 0x2cb442d811f052e 0x19da005c0011122)))) (q (q (q (w 0x212c01b8505076a 0x47c20388830bd6 0x1dcc212886909fa 0x216c1cd8875052e) (w 0x1f8c1598003165a 0x17f2007c001000a 0x4615980f90026 0x109400580bf001e)) (q (w 0x32441c8b671116 0xa5c42d8773080e 0x17ac0018891165a 0x220c3f18005023e) (w 0x21a401a859d0002 0x302c41b400b8002 0x3e001800b0192 0x14ea009c9af0b55))) (q (q (w 0x44a180eb1552 0x84c12b8206802f 0x60c0c981f30362 0x19c0698daa8037) (w 0x1043b880090336 0x6f40158cb7008a 0x21fc43384c30036 0x124c24883fb066a)) (q (w 0xedc02685eb01da 0x1cac49e81c5032a 0xacc4398381002a 0x31c07c839b017a) (w 0x4c21287e1002e 0x140018ae70192 0x65c00887708013 0x5c0638009017e))))) (q (q (q (q (w 0x6542f587e110fe 0xc0028013084a 0x3c001800b1816 0x26001800b08fa) (w 0x2400180c912c1 0x3ac25e853a801f 0x22008c00b1286 0x222008c011082e)) (q (w 0x1c7c026801b00ce 0xedc24881c5007a 0x3b410f893d002a 0xeac573885d0702) (w 0x10941cd80bd0986 0x22009c13f01f2 0x167400940158b3a 0xc0058ae7013e))) (q (q (w 0x241598011001e 0x1d92009c005032a 0xe6c00a885d02f2 0x3c0ca80090006) (w 0x4a002c00501f2 0x27c0088005032e 0x24001800b15ce 0x104a002c0090bba)) (q (w 0xc00580051662 0x3401940058012 0xd400c808703ba 0x1c0008005035e) (w 0xc1cd84db0682 0x30c44474003800a 0x89c44640058002 0x167400187f9000a)))) (q (q (w 0x16aa002c01d10ca 0x4001800511ae 0x1e00187ef0b3a 0x6cc0be858d04e5) (w 0x1400188d71122 0x16740008035000e 0x1a000c00110d2 0x8005169e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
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
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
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
  have good : Claims4 f s2721374 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4080,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1060 85),Z1983,Z3308⟩,⟨⟨Z287,Z4159,Z287,Z287⟩,Z1320,(R u101 Z2317 101),Z3651⟩,⟨Z541,Z1542,Z2653,Z3883⟩,⟨(R u79 Z776 79),Z1773,Z2900,Z4003⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1128,Z2025,Z3337⟩,⟨Z392,Z1384,(R Z2408 u15 15),Z3716⟩,⟨(R Z587 u44 44),(R u79 Z1582 79),(R Z2694 u114 114),Z3911⟩,⟨(R u79 Z808 79),Z1811,(R u58 (R u57 Z2955 57) 58),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4127,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1170 85),Z2052,Z3458⟩,⟨Z460,Z1447,Z2429,Z3776⟩,⟨Z684,Z1606,Z2806,Z3931⟩,⟨(R (R Z932 u81 81) u114 114),(R Z1870 u108 108),(R Z3206 u122 122),Z4046⟩⟩,⟨⟨⟨Z175,(R Z4143 u114 114),Z175,Z175⟩,Z1219,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3570⟩,⟨(R u106 Z500 106),Z1513,Z2613,Z3831⟩,⟨(R Z722 u110 110),(R u37 (R u1 Z1666 1) 37),Z2850,Z3951⟩,⟨(R Z983 u81 81),(R u37 Z1913 37),Z3291,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u101 Z1988 101),Z3315⟩,⟨⟨(R Z298 u69 69),Z4163,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1337 u92 92) u122 122),Z2343,Z3656⟩,⟨(R u79 Z545 79),Z1546,Z2661,Z3895⟩,⟨Z790,Z1785,(R u121 Z2939 121),Z4013⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4105,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),Z2030,Z3352⟩,⟨Z402,(R (R Z1392 u92 92) u123 123),Z2413,Z3724⟩,⟨(R Z591 u44 44),Z1586,(R u101 (R u85 Z2742 85) 101),Z3915⟩,⟨(R u79 Z812 79),Z1817,(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4131,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1190,Z2056,Z3505⟩,⟨Z473,(R u85 Z1478 85),(R (R Z2460 u44 44) u64 64),Z3789⟩,⟨Z694,(R Z1632 u64 64),Z2814,Z3935⟩,⟨Z956,(R u101 Z1889 101),Z3211,Z4050⟩⟩,⟨⟨⟨Z179,(R Z4147 u114 114),Z179,Z179⟩,Z1223,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3578⟩,⟨(R u106 Z504 106),Z1525,(R Z2619 u59 59),Z3860⟩,⟨(R u79 Z754 79),(R u101 (R u65 Z1703 65) 101),Z2856,Z3955⟩,⟨Z1019,(R u101 Z1935 101),Z3295,Z4067⟩⟩⟩,⟨⟨⟨⟨Z35,Z4090,Z35,Z35⟩,(R u85 Z1103 85),(R u101 Z2000 101),Z3319⟩,⟨⟨(R u79 Z334 79),Z4167,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1341,Z2382,Z3663⟩,⟨(R u79 Z550 79),Z1554,Z2680,Z3902⟩,⟨Z794,Z1796,(R u121 Z2943 121),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4109,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1145 21),Z2044,Z3417⟩,⟨(R u1 Z408 1),Z1398,(R u79 Z2418 79),Z3756⟩,⟨(R (R Z615 u92 92) u108 108),(R u79 Z1591 79),Z2764,(R Z3922 u20 20)⟩,⟨Z822,(R Z1839 u44 44),(R u121 Z3132 121),Z4036⟩⟩,⟨⟨⟨Z152,Z4135,Z152,Z152⟩,Z1202,(R u121 (R u106 Z2100 106) 121),Z3521⟩,⟨(R u106 Z489 106),(R u85 Z1493 85),(R (R Z2483 u108 108) u110 110),Z3821⟩,⟨Z705,Z1648,Z2830,Z3939⟩,⟨Z968,(R u101 Z1895 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4055⟩⟩,⟨⟨⟨Z184,Z4151,Z184,Z184⟩,Z1232,(R (R Z2217 u108 108) u123 123),Z3614⟩,⟨Z515,Z1532,(R Z2644 u123 123),Z3864⟩,⟨(R u79 Z761 79),Z1728,(R Z2880 u64 64),Z3959⟩,⟨Z1031,Z1958,Z3299,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4096,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),Z2017,Z3325⟩,⟨Z372,(R (R Z1363 u25 25) u59 59),Z2388,Z3670⟩,⟨(R u79 Z556 79),Z1562,Z2690,Z3906⟩,⟨(R u79 Z804 79),Z1801,(R u58 (R u57 Z2948 57) 58),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4113,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1159 85),Z2048,Z3436⟩,⟨(R u65 Z440 65),Z1406,Z2425,Z3762⟩,⟨(R u79 Z647 79),Z1597,Z2794,Z3926⟩,⟨Z883,(R Z1844 u44 44),(R u121 Z3144 121),Z4041⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4139,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1215,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3545⟩,⟨Z496,Z1503,(R (R Z2487 u108 108) u110 110),Z3827⟩,⟨Z718,Z1656,Z2839,Z3946⟩,⟨Z972,Z1905,(R Z3259 u123 123),Z4059⟩⟩,⟨⟨⟨Z189,Z4155,Z189,Z189⟩,(R u121 Z1274 121),(R Z2222 u123 123),Z3619⟩,⟨Z522,Z1538,Z2648,Z3875⟩,⟨(R u79 Z772 79),(R Z1761 u114 114),(R Z2885 u64 64),Z3985⟩,⟨(R Z1040 u92 92),(R u37 Z1969 37),Z3304,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4083,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1064 85),(R u101 Z1985 101),Z3309⟩,⟨⟨Z288,Z4160,Z288,Z288⟩,Z1322,(R Z2325 u110 110),Z3652⟩,⟨Z542,Z1543,Z2655,Z3884⟩,⟨Z777,Z1774,Z2907,Z4006⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4101,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,Z2026,Z3339⟩,⟨Z395,(R (R Z1389 u92 92) u123 123),Z2409,Z3719⟩,⟨(R Z588 u44 44),Z1583,(R u37 (R u21 Z2710 21) 37),Z3912⟩,⟨(R u79 Z809 79),Z1812,Z3052,(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4128,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),Z2053,Z3488⟩,⟨Z462,(R u21 Z1449 21),Z2435,Z3782⟩,⟨Z688,(R Z1629 u64 64),Z2811,(R Z3932 u114 114)⟩,⟨(R (R Z934 u81 81) u114 114),(R u37 Z1873 37),(R (R Z3207 u110 110) u122 122),Z4047⟩⟩,⟨⟨⟨Z176,(R Z4144 u114 114),Z176,Z176⟩,Z1220,Z2170,Z3572⟩,⟨(R u106 Z501 106),Z1514,(R (R Z2615 u49 49) u59 59),Z3832⟩,⟨(R Z723 u110 110),(R u37 (R u1 Z1672 1) 37),Z2851,Z3952⟩,⟨(R Z985 u81 81),Z1931,Z3292,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4087 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1077 21),(R u101 Z1995 101),Z3316⟩,⟨⟨Z300,Z4164,Z300,Z300⟩,(R (R Z1338 u92 92) u122 122),Z2344,Z3658⟩,⟨Z546,Z1547,Z2664,Z3896⟩,⟨Z791,Z1787,(R u121 Z2940 121),Z4015⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4106 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),Z2031,Z3359⟩,⟨Z403,(R Z1393 u123 123),Z2414,Z3746⟩,⟨(R Z612 u92 92),(R u79 Z1587 79),(R u101 (R u85 Z2745 85) 101),Z3916⟩,⟨(R u79 Z813 79),Z1818,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),(R Z4033 u20 20)⟩⟩,⟨⟨⟨Z139,Z4132,Z139,Z139⟩,Z1191,Z2058,Z3506⟩,⟨(R Z484 u42 42),(R u85 Z1482 85),(R (R Z2461 u44 44) u64 64),Z3791⟩,⟨Z697,Z1634,Z2815,Z3936⟩,⟨(R Z957 u20 20),(R u101 Z1890 101),Z3231,Z4051⟩⟩,⟨⟨⟨Z181,Z4148,Z181,Z181⟩,Z1225,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3579⟩,⟨(R u106 Z505 106),Z1527,Z2627,Z3861⟩,⟨(R u79 Z756 79),(R u101 (R u65 Z1704 65) 101),Z2859,Z3956⟩,⟨Z1025,(R u101 Z1937 101),Z3296,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4093,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1104 85),Z2009,Z3321⟩,⟨(R u79 Z335 79),Z1346,Z2383,Z3665⟩,⟨(R u79 Z551 79),Z1557,Z2681,Z3903⟩,⟨Z795,Z1797,(R u121 Z2944 121),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4110,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),Z2045,Z3432⟩,⟨(R u1 Z417 1),Z1400,Z2420,Z3758⟩,⟨(R (R Z616 u92 92) u108 108),Z1592,Z2765,Z3923⟩,⟨Z823,(R Z1840 u44 44),(R u121 Z3137 121),Z4037⟩⟩,⟨⟨⟨Z154,Z4136,Z154,Z154⟩,(R Z1205 u20 20),(R u121 Z2102 121),Z3522⟩,⟨Z491,Z1496,(R (R Z2484 u108 108) u110 110),Z3823⟩,⟨Z708,(R Z1653 u92 92),Z2832,(R Z3943 u20 20)⟩,⟨Z969,(R u101 Z1896 101),(R (R Z3236 u59 59) u64 64),Z4056⟩⟩,⟨⟨⟨Z185,Z4152,Z185,Z185⟩,(R u121 Z1265 121),(R (R Z2219 u108 108) u123 123),Z3616⟩,⟨Z516,Z1533,(R Z2645 u123 123),Z3866⟩,⟨(R u79 Z762 79),(R u106 Z1749 106),(R Z2881 u64 64),Z3960⟩,⟨(R Z1036 u92 92),(R u37 Z1959 37),Z3301,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4097,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1110 85),Z2019,Z3327⟩,⟨Z375,(R (R Z1364 u25 25) u59 59),Z2390,Z3677⟩,⟨(R u79 Z557 79),Z1566,Z2691,Z3908⟩,⟨(R u79 Z805 79),Z1808,(R u58 (R u57 Z2950 57) 58),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4124,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1166 85),Z2049,Z3437⟩,⟨(R u65 Z441 65),Z1407,(R u79 Z2426 79),Z3763⟩,⟨(R u79 Z648 79),(R u79 Z1598 79),Z2795,Z3927⟩,⟨(R Z904 u20 20),Z1854,Z3158,(R Z4042 u114 114)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4140,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1216,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3546⟩,⟨Z497,Z1504,(R (R Z2537 u81 81) u114 114),Z3828⟩,⟨(R Z719 u110 110),(R Z1657 u92 92),Z2840,Z3947⟩,⟨Z980,(R u37 Z1907 37),(R Z3260 u123 123),Z4060⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4156,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1277 121),Z2276,Z3620⟩,⟨Z528,Z1539,Z2649,Z3880⟩,⟨(R u79 Z773 79),Z1765,Z2888,Z3987⟩,⟨(R Z1041 u92 92),(R u37 Z1970 37),Z3305,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4084,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),(R u101 Z1986 101),Z3311⟩,⟨⟨(R Z296 u69 69),Z4161,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1331,Z2332,Z3653⟩,⟨(R u79 Z543 79),Z1544,Z2658,Z3885⟩,⟨Z788,Z1775,Z2910,Z4009⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4102,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1130 21),Z2028,Z3341⟩,⟨Z400,(R (R Z1390 u92 92) u123 123),Z2411,Z3721⟩,⟨(R Z589 u44 44),Z1584,(R u37 (R u21 Z2716 21) 37),Z3913⟩,⟨(R u79 Z810 79),Z1813,(R (R (R Z3077 u44 44) u59 59) u64 64),(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4129,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1180,Z2054,Z3500⟩,⟨Z470,(R u21 Z1461 21),Z2437,Z3784⟩,⟨Z690,(R Z1630 u64 64),Z2812,Z3933⟩,⟨Z936,(R u37 Z1875 37),(R (R Z3209 u110 110) u122 122),Z4048⟩⟩,⟨⟨⟨Z177,(R Z4145 u114 114),Z177,Z177⟩,Z1221,Z2188,Z3575⟩,⟨Z502,Z1515,(R (R Z2616 u49 49) u59 59),Z3854⟩,⟨(R u79 Z752 79),(R u101 (R u65 Z1692 65) 101),Z2852,(R Z3953 u114 114)⟩,⟨(R Z988 u81 81),(R u101 Z1932 101),Z3293,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4088 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1078 21),(R u101 Z1997 101),Z3317⟩,⟨⟨(R u79 Z331 79),Z4165,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1339 u122 122),Z2345,Z3660⟩,⟨Z547,Z1550,Z2678,(R Z3900 u20 20)⟩,⟨Z792,Z1788,(R u121 Z2941 121),(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z87,Z4107,Z87,Z87⟩,(R u21 Z1142 21),Z2034,Z3378⟩,⟨Z404,Z1395,(R u79 Z2415 79),Z3752⟩,⟨(R Z613 u108 108),Z1588,(R u101 (R u85 Z2746 85) 101),Z3917⟩,⟨Z814,Z1825,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4034⟩⟩,⟨⟨⟨Z141,(R Z4133 u114 114),Z141,Z141⟩,Z1196,(R u121 (R u106 Z2093 106) 121),Z3517⟩,⟨Z486,(R u85 Z1487 85),Z2471,Z3792⟩,⟨Z702,Z1646,Z2824,Z3937⟩,⟨(R Z959 u20 20),(R u101 Z1891 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4052⟩⟩,⟨⟨⟨Z182,Z4149,Z182,Z182⟩,Z1226,(R (R Z2195 u44 44) u59 59),Z3602⟩,⟨Z506,Z1529,(R Z2641 u123 123),Z3862⟩,⟨(R u79 Z757 79),Z1712,Z2865,Z3957⟩,⟨Z1027,(R u101 Z1938 101),Z3297,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4094,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1106 85),Z2011,Z3322⟩,⟨(R u79 Z343 79),Z1347,Z2385,Z3666⟩,⟨Z554,Z1558,Z2682,Z3904⟩,⟨Z796,Z1798,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4111,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),Z2046,Z3433⟩,⟨(R u65 Z434 65),Z1401,(R u79 Z2421 79),Z3760⟩,⟨(R (R Z617 u92 92) u108 108),(R u79 Z1595 79),Z2766,Z3924⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1842 u44 44),(R u121 Z3138 121),Z4038⟩⟩,⟨⟨⟨Z156,Z4137,Z156,Z156⟩,Z1213,(R u121 Z2106 121),Z3524⟩,⟨(R u106 Z492 106),Z1500,(R Z2485 u110 110),Z3825⟩,⟨Z709,(R Z1654 u92 92),Z2837,Z3944⟩,⟨Z970,(R u101 Z1898 101),Z3247,(R Z4057 u114 114)⟩⟩,⟨⟨⟨Z186,Z4153,Z186,Z186⟩,(R u121 Z1268 121),(R (R Z2220 u108 108) u123 123),Z3617⟩,⟨Z520,Z1536,(R Z2646 u123 123),Z3868⟩,⟨(R u79 Z768 79),(R u106 Z1753 106),(R Z2883 u64 64),(R Z3981 u20 20)⟩,⟨(R Z1037 u92 92),(R u37 Z1960 37),Z3302,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4098,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1111 85),Z2022,Z3328⟩,⟨Z378,(R (R Z1365 u25 25) u59 59),Z2394,Z3680⟩,⟨Z558,Z1571,Z2692,Z3909⟩,⟨(R u79 Z806 79),Z1809,(R u58 (R u57 Z2951 57) 58),(R (R Z4026 u20 20) u114 114)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4125 u114 114),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),Z2050,Z3439⟩,⟨Z455,Z1410,(R u79 Z2427 79),Z3764⟩,⟨(R Z669 u69 69),(R u79 Z1599 79),Z2799,Z3928⟩,⟨Z920,(R Z1868 u108 108),(R (R Z3182 u61 61) u64 64),Z4043⟩⟩,⟨⟨⟨Z172,(R Z4141 u114 114),Z172,Z172⟩,Z1217,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3551⟩,⟨(R u106 Z498 106),Z1511,(R Z2564 u49 49),Z3829⟩,⟨(R Z720 u110 110),(R Z1658 u92 92),Z2841,Z3948⟩,⟨Z981,(R u37 Z1909 37),(R Z3262 u123 123),Z4061⟩⟩,⟨⟨⟨Z284,Z4157,Z284,Z284⟩,Z1288,(R u37 Z2278 37),Z3645⟩,⟨Z532,Z1540,Z2650,Z3881⟩,⟨(R u79 Z774 79),Z1770,Z2896,Z3990⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),Z3306,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4085,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1987 101),Z3314⟩,⟨⟨(R Z297 u69 69),Z4162,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1336 u92 92) u122 122),Z2333,Z3654⟩,⟨(R u79 Z544 79),Z1545,Z2659,Z3886⟩,⟨Z789,Z1782,Z2911,Z4011⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4104,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1131 21),Z2029,Z3351⟩,⟨Z401,(R (R Z1391 u92 92) u123 123),(R u79 Z2412 79),Z3722⟩,⟨(R Z590 u44 44),(R u79 Z1585 79),(R u101 (R u85 Z2736 85) 101),Z3914⟩,⟨(R u79 Z811 79),Z1814,(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4130,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,Z2055,Z3501⟩,⟨Z471,(R u85 Z1475 85),(R (R Z2458 u44 44) u64 64),Z3787⟩,⟨Z692,(R Z1631 u64 64),Z2813,Z3934⟩,⟨Z954,(R u37 (R Z1888 u5 5) 37),(R (R Z3210 u110 110) u122 122),Z4049⟩⟩,⟨⟨⟨Z178,(R Z4146 u114 114),Z178,Z178⟩,Z1222,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3577⟩,⟨(R u106 Z503 106),Z1516,(R (R Z2618 u49 49) u59 59),Z3858⟩,⟨(R u79 Z753 79),(R u101 (R u65 Z1698 65) 101),Z2855,Z3954⟩,⟨Z1018,(R u101 Z1934 101),Z3294,Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4089,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1080 21),(R u101 Z1998 101),Z3318⟩,⟨⟨Z333,Z4166,Z333,Z333⟩,(R (R Z1340 u92 92) u122 122),(R Z2354 u42 42),Z3661⟩,⟨Z548,Z1553,Z2679,Z3901⟩,⟨Z793,Z1791,(R u121 Z2942 121),(R Z4018 u20 20)⟩⟩,⟨⟨⟨Z88,Z4108,Z88,Z88⟩,(R u21 Z1144 21),Z2042,Z3399⟩,⟨Z405,Z1397,(R u79 Z2417 79),Z3755⟩,⟨(R (R Z614 u92 92) u108 108),(R u79 Z1589 79),Z2753,Z3918⟩,⟨Z817,Z1837,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4035⟩⟩,⟨⟨⟨Z150,Z4134,Z150,Z150⟩,Z1197,(R u121 (R u106 Z2096 106) 121),Z3519⟩,⟨Z488,(R u85 Z1488 85),(R (R Z2482 u108 108) u110 110),Z3820⟩,⟨Z703,Z1647,Z2829,Z3938⟩,⟨Z967,(R u101 Z1894 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4053⟩⟩,⟨⟨⟨Z183,Z4150,Z183,Z183⟩,Z1227,(R (R Z2196 u41 41) u59 59),Z3613⟩,⟨Z512,Z1530,(R Z2642 u123 123),Z3863⟩,⟨(R u79 Z760 79),Z1724,Z2869,Z3958⟩,⟨Z1028,(R u101 Z1941 101),Z3298,(R Z4071 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4095,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1107 85),Z2016,Z3323⟩,⟨(R u79 Z344 79),Z1358,Z2387,Z3668⟩,⟨(R u79 Z555 79),Z1560,Z2683,Z3905⟩,⟨Z797,Z1800,(R u58 (R u57 Z2947 57) 58),(R Z4022 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4112,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1158 85),Z2047,Z3434⟩,⟨(R u65 Z437 65),Z1404,(R u79 Z2424 79),Z3761⟩,⟨(R u79 Z645 79),(R u79 Z1596 79),Z2793,Z3925⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1843 u44 44),(R u121 Z3143 121),Z4040⟩⟩,⟨⟨⟨Z159,Z4138,Z159,Z159⟩,Z1214,(R u106 Z2152 106),Z3525⟩,⟨(R u106 Z495 106),Z1501,(R Z2486 u108 108),Z3826⟩,⟨Z714,(R Z1655 u92 92),Z2838,Z3945⟩,⟨Z971,(R u101 (R Z1904 u69 69) 101),(R Z3258 u123 123),Z4058⟩⟩,⟨⟨⟨Z187,Z4154,Z187,Z187⟩,(R u121 Z1271 121),(R (R Z2221 u108 108) u123 123),Z3618⟩,⟨Z521,Z1537,Z2647,Z3874⟩,⟨(R u79 Z771 79),(R u106 Z1756 106),(R Z2884 u64 64),Z3983⟩,⟨(R Z1039 u92 92),(R u37 Z1961 37),Z3303,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4099,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1112 85),Z2023,Z3333⟩,⟨Z391,(R Z1366 u59 59),Z2399,Z3689⟩,⟨Z565,Z1580,Z2693,(R Z3910 u114 114)⟩,⟨(R u79 Z807 79),Z1810,(R u58 (R u57 Z2953 57) 58),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4126,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1169 85),Z2051,Z3452⟩,⟨Z459,Z1413,(R u79 Z2428 79),Z3775⟩,⟨Z671,Z1601,(R Z2802 u114 114),Z3930⟩,⟨Z923,(R Z1869 u108 108),(R (R Z3205 u110 110) u122 122),Z4044⟩⟩,⟨⟨⟨Z173,(R Z4142 u114 114),Z173,Z173⟩,Z1218,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3564⟩,⟨Z499,Z1512,Z2594,Z3830⟩,⟨(R Z721 u110 110),Z1659,Z2849,Z3949⟩,⟨Z982,(R u37 Z1910 37),(R Z3263 u123 123),Z4062⟩⟩,⟨⟨⟨Z285,Z4158,Z285,Z285⟩,(R Z1309 u25 25),(R u101 Z2316 101),Z3649⟩,⟨(R u79 Z539 79),Z1541,Z2652,Z3882⟩,⟨(R u79 Z775 79),Z1771,Z2899,(R Z4001 u114 114)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),Z3307,Z4079⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
