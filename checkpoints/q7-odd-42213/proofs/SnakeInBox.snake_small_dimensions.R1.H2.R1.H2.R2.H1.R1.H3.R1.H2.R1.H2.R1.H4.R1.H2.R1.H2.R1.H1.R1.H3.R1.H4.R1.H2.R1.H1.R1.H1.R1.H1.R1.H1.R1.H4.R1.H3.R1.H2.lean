import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2675589 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107372656) (lf 57349) (lf 57349)) (lf 7315234853) (lf 14832738445) (lf 16712114405)) (node (node (lf 113809185431687) (lf 16912449571) (lf 113809185431687) (lf 113809185431687)) (lf 3557187603) (lf 188022327492678) (lf 141304224555201)) (node (node (lf 10404224882845128286226) (lf 16107724912) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738222026805) (lf 193520556802080) (lf 3408183)) (node (lf 1368227) (lf 680003) (lf 132507057823949) (lf 3342703))) (node (node (node (lf 1409359877) (lf 131951865233436) (lf 1409359877) (lf 1409359877)) (lf 3288719375) (lf 16040845519) (lf 3080313)) (node (node (lf 10134659219) (lf 100067638165556) (lf 10134659219) (lf 10134659219)) (lf 12685058213) (lf 2039961) (lf 3350935)) (node (node (lf 51129505521685) (lf 126458199326806) (lf 51129505521685) (lf 51129505521685)) (lf 139100906021045) (lf 1099004218327990436) (lf 3227973)) (node (lf 125906229502117) (lf 125908377182341) (lf 110620845065368920025317422) (lf 3187075))) (node (node (node (lf 4764917767) (lf 136350046027806) (lf 4764917767) (lf 4764917767)) (lf 16040452239) (lf 16174948557) (lf 1711436586065690716)) (node (node (lf 10182981046450943836164) (lf 116560447045686) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16711606453) (lf 68725718605909) (lf 3244315)) (node (node (lf 8191075032088930599054) (lf 131956697071716) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 4362592311) (lf 7584145509) (lf 3424597)) (node (lf 127005875364007) (lf 1712327) (lf 132507192107185) (lf 85771570872336))) (node (node (node (lf 84122371432581) (lf 14362001443) (lf 84122371432581) (lf 84122371432581)) (lf 132504104607919) (lf 14295916691) (lf 139104127525053)) (node (node (lf 47832447049751) (lf 126456722931776) (lf 47832447049751) (lf 47832447049751)) (lf 16711491737) (lf 139103053717709) (lf 3375401)) (node (node (lf 106113677910173) (lf 138555109113976) (lf 106113677910173) (lf 106113677910173)) (lf 864796144299327662) (lf 893035) (lf 3408225)) (node (lf 483363) (lf 1925327) (lf 2056437) (lf 10604445726)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469269532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 5436465223) (lf 16980549845)) (node (node (lf 113811198828687) (lf 105564391079976) (lf 113811198828687) (lf 113811198828687)) (lf 12550840499) (lf 9076798001593970114710) (lf 1157563659344150720)) (node (node (lf 87421711769747) (lf 16913031292) (lf 87421711769747) (lf 87421711769747)) (lf 35738221977645) (lf 1859683) (lf 3391803)) (node (lf 29140078370853) (lf 1728707) (lf 132507057627309) (lf 3359091))) (node (node (node (lf 9463472261) (lf 10940039198) (lf 9463472261) (lf 9463472261)) (lf 7449468967) (lf 1712209) (lf 8389615707)) (node (node (lf 14161207443) (lf 116560312827956) (lf 14161207443) (lf 14161207443)) (lf 1499191) (lf 12765696388745191374874) (lf 3547567)) (node (node (lf 8117414157133615939732) (lf 136353804124246) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472861) (lf 7449927751) (lf 3227975)) (node (lf 8412490009117514285188) (lf 56630687883271) (lf 131407143362735) (lf 3416479))) (node (node (node (lf 11208302727) (lf 12080021539) (lf 11208302727) (lf 11208302727)) (lf 35737416622097) (lf 16175079633) (lf 1711436585126035516)) (node (node (lf 86321931657349) (lf 126456051843126) (lf 86321931657349) (lf 86321931657349)) (lf 12282306713) (lf 68725987057741) (lf 3359007)) (node (node (lf 8191210140077751713934) (lf 15772467302) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4228341791) (lf 7584145449) (lf 3408215)) (node (lf 8486285992611741450374) (lf 14027366537) (lf 141303419347121) (lf 92368640737296))) (node (node (node (lf 10268844169) (lf 15301640227) (lf 10268844169) (lf 10268844169)) (lf 106114751766673) (lf 8043744303020015894674) (lf 9445872513899808129212)) (node (node (lf 87421443301523) (lf 136352327729216) (lf 87421443301523) (lf 87421443301523)) (lf 1116998272919339160) (lf 9298167940976811344076) (lf 3244331)) (node (lf 106113677910161) (lf 1441187619047702576) (lf 1941739) (lf 3514795)) (node (lf 1532077) (lf 1679437) (lf 2056439) (lf 12080840756)))) (node (node (node (node (lf 1597573) (lf 100066027552796) (lf 1597573) (lf 1597573)) (lf 11611185293) (lf 5302181903) (lf 16443416757)) (node (node (lf 44533509398543) (lf 123156577386536) (lf 44533509398543) (lf 44533509398543)) (lf 6863008549520194945170) (lf 1761433) (lf 3187075)) (node (node (lf 120407060603027) (lf 126458065109076) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311901) (lf 1876069) (lf 3350935)) (node (lf 55528894341157) (lf 55531042021381) (lf 8855504637150434525356) (lf 3252619))) (node (node (node (lf 11074183301) (lf 105563719991326) (lf 11074183301) (lf 11074183301)) (lf 91277957943850287122137102) (lf 53331750395921) (lf 8255135803)) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (lf 1396146124410372118) (lf 14967070875) (lf 3391763)) (node (node (lf 1302559) (lf 15033262176) (lf 1302559) (lf 1302559)) (lf 139100905906333) (lf 127008828350631) (lf 3195211)) (node (lf 56628540153895) (lf 13893165191) (lf 1974385) (lf 3359103))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (lf 62126769446957) (lf 1728595) (lf 141304224719085)) (node (node (lf 117108525670533) (lf 136351656640566) (lf 117108525670533) (lf 117108525670533)) (lf 12953493657) (lf 105181121531399715726917660) (lf 3244321)) (node (node (lf 53328528793617) (lf 16107044971) (lf 53328528793617) (lf 53328528793617)) (lf 96111964126363120197550110) (lf 8120999977) (lf 3539287)) (node (lf 10920688686960707141640) (lf 745551) (lf 9445818464107209818288) (lf 116557896908816))) (node (node (node (lf 95118293082253) (lf 876579) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607913) (lf 1531274456545771540) (lf 210014909087806)) (node (node (lf 118208171532435) (lf 14362894422) (lf 118208171532435) (lf 118208171532435)) (lf 94905178124558541550665754) (lf 122610245099679) (lf 3457327)) (node (lf 123708011454621) (lf 12953575601) (lf 1941613) (lf 3211625)) (node (lf 1925295) (lf 6241755205) (lf 2056419) (lf 1597592)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 15906218125) (lf 14027448463) (lf 16577781975)) (node (node (lf 7674638256168252850312) (lf 15771959336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387141674136125476) (lf 16711852185) (lf 3260675)) (node (node (lf 33537319477275) (lf 136353669906516) (lf 33537319477275) (lf 33537319477275)) (lf 95507501207548606221221916) (lf 59930162274341) (lf 3506497)) (node (lf 125905692598437) (lf 15369674949) (lf 7584211023) (lf 3449251))) (node (node (node (lf 1105927) (lf 123155906297886) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 16174948559) (lf 1135045110511911098)) (node (node (lf 46731190509573) (lf 136351522422836) (lf 46731190509573) (lf 46731190509573)) (lf 9076653868811560468630) (lf 1810525) (lf 3277079)) (node (node (lf 10551816850933027127310) (lf 138553498501216) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 35738356244535) (lf 1071983720075411622) (lf 3342667)) (node (lf 96218610196615) (lf 127008023044231) (lf 62129856716849) (lf 3473791))) (node (node (node (lf 1188972292462395396) (lf 1335363) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 106114751783081) (lf 6107619411) (lf 141304224653501)) (node (node (lf 30238650327059) (lf 116561118134336) (lf 30238650327059) (lf 30238650327059)) (lf 16711590041) (lf 121510733455517) (lf 3309861)) (node (node (lf 53330676293649) (lf 16912449643) (lf 53330676293649) (lf 53330676293649)) (lf 106115691372703) (lf 1621361843396968488) (lf 3277149)) (node (lf 11879653541) (lf 1794253) (lf 1007667) (lf 15771762704))) (node (node (node (lf 112711552966797) (lf 16107044899) (lf 112711552966797) (lf 112711552966797)) (lf 8855301943827497320616) (lf 14295802005) (lf 141304224751841)) (node (node (lf 7896026202252887867526) (lf 15436636262) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12550824091) (lf 1008928926440472734) (lf 3473717)) (node (lf 319523) (lf 9445602264933595480224) (lf 68726792429645) (lf 3309933)) (node (lf 3288703013) (lf 14832738501) (lf 1859763) (lf 15302066276))))) (node (node (node (node (node (lf 155653) (lf 16644243576) (lf 155653) (lf 155653)) (lf 4094009357) (lf 15906480269) (lf 16712114389)) (node (node (lf 96217938927759) (lf 16912769148) (lf 96217938927759) (lf 96217938927759)) (lf 3959873587) (lf 188022327492630) (lf 141303956250849)) (node (node (lf 10404368998033204142098) (lf 16643981379) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738222026781) (lf 193520556703776) (lf 3424567)) (node (lf 1466531) (lf 811075) (lf 132507057823917) (lf 3408241))) (node (node (node (lf 2483200005) (lf 136349911810076) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 14966972559) (lf 2040055)) (node (node (lf 10403094675) (lf 105565196386356) (lf 10403094675) (lf 10403094675)) (lf 12148056213) (lf 1117015867253227672) (lf 3416479)) (node (node (lf 121506572230797) (lf 14362173526) (lf 121506572230797) (lf 121506572230797)) (lf 139100906021021) (lf 9003074083391570215076) (lf 3293509)) (node (lf 125905692565637) (lf 8412670172895966150788) (lf 132507192058063) (lf 3219847))) (node (node (node (lf 4765048839) (lf 138549069316126) (lf 4765048839) (lf 4765048839)) (lf 8781505959783715618958) (lf 14027432081) (lf 1711436586065690684)) (node (node (lf 99516339626131) (lf 117659958689846) (lf 99516339626131) (lf 99516339626131)) (lf 12953510057) (lf 53332555767885) (lf 3277083)) (node (node (lf 8191210140627843104918) (lf 136354743648356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592303) (lf 8121016421) (lf 3490133)) (node (lf 127005338427527) (lf 14027382921) (lf 141303419363537) (lf 86871082516496))) (node (node (node (lf 9731907717) (lf 14362632278) (lf 9731907717) (lf 9731907717)) (lf 132503030849681) (lf 14698602707) (lf 9445872513900345131228)) (node (node (lf 47832446984199) (lf 12885778496) (lf 47832446984199) (lf 47832446984199)) (lf 864791196094234776) (lf 121510330736797) (lf 3522857)) (node (lf 123705863954589) (lf 864796144299262110) (lf 909419) (lf 3440993)) (node (lf 10994736881380318609442) (lf 1794243) (lf 2007267) (lf 1245219)))) (node (node (node (node (lf 1106053) (lf 10940022812) (lf 1106053) (lf 1106053)) (lf 11879686285) (lf 7449747535) (lf 16980549813)) (node (node (lf 783713206245908614) (lf 13087604776) (lf 783713206245908614) (lf 783713206245908614)) (lf 12148170899) (lf 1761493) (lf 1157563658807279808)) (node (node (lf 102815008792731) (lf 117661971955796) (lf 102815008792731) (lf 102815008792731)) (lf 35738221977629) (lf 6913040483) (lf 3178813)) (node (lf 29139809902597) (lf 1859779) (lf 139104127590605) (lf 3391859))) (node (node (node (lf 11074084997) (lf 92369580261406) (lf 11074084997) (lf 11074084997)) (lf 4228243471) (lf 62128917192783) (lf 8389615675)) (node (node (lf 12013756563) (lf 117659824472116) (lf 12013756563) (lf 12013756563)) (lf 34638307680279) (lf 14967087323) (lf 3383707)) (node (node (lf 8117414157133615939724) (lf 138552827412566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103915996946589) (lf 7449927719) (lf 3293511)) (node (lf 1368103) (lf 12027736546106338197510) (lf 1080995317913796814) (lf 3441021))) (node (node (node (lf 11208351879) (lf 12080930868) (lf 11208351879) (lf 11208351879)) (lf 62126769446959) (lf 15101206673) (lf 141304224768237)) (node (node (lf 99516339658901) (lf 12214689846) (lf 99516339658901) (lf 99516339658901)) (lf 16711606441) (lf 68725987057693) (lf 3522847)) (node (node (lf 1318945) (lf 131956831289446) (lf 1318945) (lf 1318945)) (lf 4228309039) (lf 8121016361) (lf 3424599)) (node (lf 1384489) (lf 114362498449544) (lf 1153054011731837136) (lf 100065222246416))) (node (node (node (lf 11342585993) (lf 15302156388) (lf 11342585993) (lf 11342585993)) (lf 132504104607917) (lf 1744981) (lf 9335178535360133824700)) (node (node (lf 87421443301511) (lf 138551351017536) (lf 87421443301511) (lf 87421443301511)) (lf 1116998272785121432) (lf 8265136760400524181660) (lf 3260715)) (node (lf 123708011454623) (lf 1441187619047702560) (lf 1958123) (lf 3539297)) (node (lf 1925293) (lf 5436448837) (lf 2023651) (lf 12215058486)))) (node (node (node (node (lf 1204359) (lf 105563585773596) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 7449731087) (lf 9298276040562678857908)) (node (node (lf 82209907429028706310520840) (lf 125355600674856) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1482805) (lf 1843413) (lf 3195139)) (node (node (lf 120409073885339) (lf 14227955796) (lf 120409073885339) (lf 120409073885339)) (lf 33538661785629) (lf 59930162520133) (lf 3375425)) (node (lf 55528894275589) (lf 11953940561512599404548) (lf 9298240007368015970476) (lf 3375481))) (node (node (node (lf 13221666949) (lf 13087522846) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 62128917192721) (lf 16980599003)) (node (node (lf 29139004465171) (lf 12080472116) (lf 29139004465171) (lf 29139004465171)) (lf 12282388647) (lf 14698569883) (lf 3490067)) (node (node (lf 34636831121435) (lf 15772418144) (lf 34636831121435) (lf 34636831121435)) (lf 7084401006900703232156) (lf 131407143297191) (lf 3244363)) (node (lf 56628540203047) (lf 15503909063) (lf 7584211053) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 12886237248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416572945) (lf 5839167571) (lf 141304224719069)) (node (node (lf 117110136348821) (lf 138550679928886) (lf 117110136348821) (lf 117110136348821)) (lf 16711688373) (lf 105181121517887267174711324) (lf 3293473)) (node (node (lf 53330676293663) (lf 16108052592) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405495) (lf 8121098281) (lf 3391835)) (node (lf 97318121824421) (lf 12175328519692063703106) (lf 1153054011731607728) (lf 117657408552976))) (node (node (node (lf 112710479126669) (lf 1925155) (lf 112710479126669) (lf 112710479126669)) (lf 132503030800529) (lf 1531270608053633044) (lf 25636585534)) (node (node (lf 100615985488007) (lf 15033172035) (lf 100615985488007) (lf 100615985488007)) (lf 12819341499) (lf 122609976598687) (lf 3375413)) (node (lf 123708011454617) (lf 17248559295) (lf 68727060930661) (lf 3342697)) (node (lf 1925307) (lf 7315497029) (lf 2056403) (lf 14228324436)))) (node (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 14966972615) (lf 16577781943)) (node (node (lf 7674638256168252833928) (lf 131952670539816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136125460) (lf 2040033) (lf 3293443)) (node (node (lf 51129237069845) (lf 138552693194836) (lf 51129237069845) (lf 51129237069845)) (lf 95509714830349899919622172) (lf 1099008066820260036) (lf 3522881)) (node (lf 99517145063557) (lf 15369543813) (lf 7584210991) (lf 3473785))) (node (node (node (lf 1543577607) (lf 126454441230366) (lf 1543577607) (lf 1543577607)) (lf 11745419407) (lf 14027448465) (lf 2072701)) (node (node (lf 46732801187861) (lf 138550545711156) (lf 46732801187861) (lf 46732801187861)) (lf 12953510069) (lf 53332555817045) (lf 3293463)) (node (node (lf 10551816850933027094542) (lf 126459138850916) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 4362592315) (lf 1108012517094375590) (lf 3178833)) (node (lf 127005338443943) (lf 8486466157489704943750) (lf 13577312605488510795824) (lf 3506559))) (node (node (node (lf 9731907719) (lf 1597603) (lf 9731907719) (lf 9731907719)) (lf 97318524493969) (lf 5839151123) (lf 141304224522429)) (node (node (lf 47830836371475) (lf 117660629778496) (lf 47830836371475) (lf 47830836371475)) (lf 12953395353) (lf 139103053766813) (lf 3211559)) (node (node (lf 10625612834976808796176) (lf 16913358972) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 106115691307167) (lf 1621361844068073512) (lf 3293533)) (node (lf 11342749833) (lf 1925325) (lf 679987) (lf 136349106503696))) (node (node (node (lf 918828891648401540) (lf 16107462768) (lf 918828891648401540) (lf 918828891648401540)) (lf 1466419) (lf 121510330671253) (lf 141304224751809)) (node (node (lf 10268893333) (lf 1925187) (lf 10268893333) (lf 10268893333)) (lf 16845856923) (lf 1843297) (lf 3506485)) (node (lf 417827) (lf 1597507) (lf 110016382146554406048989228) (lf 3211631)) (node (lf 4094042157) (lf 15906480325) (lf 1728691) (lf 15436284006))))) (node (node (node (node (node (lf 155655) (lf 16912679036) (lf 155655) (lf 155655)) (lf 7315365933) (lf 8707854109071898083468) (lf 16712114357)) (node (node (lf 113810124972175) (lf 98967321215016) (lf 113810124972175) (lf 113810124972175)) (lf 3691405331) (lf 1540278906820018198) (lf 141303956250817)) (node (node (lf 10404369013426501156891) (lf 16644595832) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 33539064504349) (lf 1585320401323032608) (lf 3506487)) (node (lf 1859747) (lf 1614019) (lf 139104396091597) (lf 3457393))) (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (lf 4228243495) (lf 16040714383) (lf 2056315)) (node (node (lf 14161191059) (lf 12080144436) (lf 14161191059) (lf 14161191059)) (lf 103915996881045) (lf 1794139) (lf 3449251)) (node (node (lf 6936696433977169445004) (lf 15772336214) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472885) (lf 1099008066820014244) (lf 3162439)) (node (lf 125906229436549) (lf 1630279) (lf 132507192058031) (lf 3375485))) (node (node (node (lf 9597689991) (lf 11274616867) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 132506252353741) (lf 1711436586065559612)) (node (node (lf 117108525670547) (lf 123157516910646) (lf 117108525670547) (lf 117108525670547)) (lf 12953510041) (lf 68725987057749) (lf 3293467)) (node (node (lf 8191210140627843104910) (lf 138553766936676) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4362592287) (lf 6913040425) (lf 3539285)) (node (lf 127005875298439) (lf 1630345) (lf 141303419363505) (lf 9663963152))) (node (node (node (lf 10268778629) (lf 15033172003) (lf 10268778629) (lf 10268778629)) (lf 106114751766697) (lf 14430134419) (lf 9445872513900345131196)) (node (node (lf 10256632915856606773254) (lf 15772155968) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1116998272919437480) (lf 139103053717661) (lf 3162411)) (node (lf 88521357598865) (lf 1581121) (lf 876643) (lf 3473761)) (node (lf 1433773) (lf 1925339) (lf 2007251) (lf 1335448)))) (node (node (node (node (lf 1204357) (lf 92369446043676) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 5436465167) (lf 16443547861)) (node (node (lf 927837190414786694) (lf 116559507521576) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550856883) (lf 1843415) (lf 1157561459784024256)) (node (node (lf 120407194837147) (lf 123159530176596) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311925) (lf 106993846205060452603936802) (lf 3277117)) (node (lf 55528894308389) (lf 1613893) (lf 139104127590573) (lf 3424627))) (node (node (node (lf 11074117765) (lf 98966650126366) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 53331750412305) (lf 1007707)) (node (node (lf 14161240211) (lf 123157382692916) (lf 14161240211) (lf 14161240211)) (lf 1396149973036711974) (lf 16846135515) (lf 3211529)) (node (node (lf 8117414155484147122316) (lf 125359358771296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905971885) (lf 6912794663) (lf 3342663)) (node (lf 30239724216359) (lf 14430101703) (lf 1080995317913600174) (lf 3506557))) (node (node (node (lf 11208417415) (lf 12214255651) (lf 11208417415) (lf 11208417415)) (lf 35737416605737) (lf 16174948497) (lf 141304224768221)) (node (node (lf 117110136316053) (lf 15772074038) (lf 117110136316053) (lf 117110136316053)) (lf 16711606425) (lf 68725718556749) (lf 3178785)) (node (node (lf 35736342749213) (lf 136354877866086) (lf 35736342749213) (lf 35736342749213)) (lf 4228309023) (lf 8121098341) (lf 3473751)) (node (lf 26940786663461) (lf 647245) (lf 1153054011731837104) (lf 105562780467216))) (node (node (node (lf 11342651529) (lf 15435874339) (lf 11342651529) (lf 11342651529)) (lf 132503030833297) (lf 51132995510293) (lf 9445872510601273245884)) (node (node (lf 100615985504407) (lf 14228676692) (lf 100615985504407) (lf 100615985504407)) (lf 4228358203) (lf 123710025195679) (lf 3309867)) (node (lf 88521223381137) (lf 1441187619047604256) (lf 1925347) (lf 3342691)) (node (lf 1433763) (lf 6241787981) (lf 2023635) (lf 12886147136)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (lf 12684992653) (lf 14966989007) (lf 16712130791)) (node (node (lf 7674566190327676371080) (lf 126455112319016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 33538661834773) (lf 2040021) (lf 3227907)) (node (node (lf 981886983818403986) (lf 15772319828) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570810925) (lf 7315693637) (lf 3408193)) (node (lf 88255274378863047984037892) (lf 15369609413) (lf 1957999) (lf 3408249))) (node (node (node (lf 13221798021) (lf 116558836432926) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 12396716465226540220432) (lf 16980598971)) (node (node (lf 46732801122323) (lf 15772057652) (lf 46732801122323) (lf 46732801122323)) (lf 12819292327) (lf 16846119067) (lf 3178773)) (node (node (lf 34636831121431) (lf 131956428636256) (lf 34636831121431) (lf 34636831121431)) (lf 9298023808194401697964) (lf 1108016365720846534) (lf 3260747)) (node (lf 56628540137479) (lf 14430036103) (lf 62129856946257) (lf 3408255))) (node (node (node (lf 1122313) (lf 548899) (lf 1122313) (lf 1122313)) (lf 62126769446953) (lf 6107603027) (lf 141304224719037)) (node (node (lf 117110136283269) (lf 12885450816) (lf 117110136283269) (lf 117110136283269)) (lf 12148088985) (lf 139103322218715) (lf 3178789)) (node (node (lf 53328528777233) (lf 16643981419) (lf 53328528777233) (lf 53328528777233)) (lf 106115691405471) (lf 1621361844068073572) (lf 3440987)) (node (lf 11342766245) (lf 1695949) (lf 1153054011597390000) (lf 125353990062096))) (node (node (node (lf 95118293049477) (lf 1335403) (lf 95118293049477) (lf 95118293049477)) (lf 132504104607889) (lf 1531274456545656852) (lf 25636487230)) (node (node (lf 118208171532423) (lf 15033983072) (lf 118208171532423) (lf 118208171532423)) (lf 12685107355) (lf 1008928926708973774) (lf 3391797)) (node (lf 1335331) (lf 17248559293) (lf 68727060930637) (lf 3178861)) (node (lf 1053944579064430754) (lf 7315628109) (lf 2056371) (lf 14362542166)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 16040714439) (lf 16577650871)) (node (node (lf 1543675923) (lf 136350717116456) (lf 1543675923) (lf 1543675923)) (lf 1387137825643986964) (lf 1843353) (lf 3318163)) (node (node (lf 51131384569883) (lf 123159664394326) (lf 51131384569883) (lf 51131384569883)) (lf 95509714816837451367415836) (lf 1099008066820260004) (lf 3547567)) (node (lf 125906229469349) (lf 125908377247941) (lf 7449927759) (lf 3506553))) (node (node (node (lf 1543626759) (lf 15771877406) (lf 1543626759) (lf 1543626759)) (lf 16040452263) (lf 132506252353743) (lf 68727731888189)) (node (node (lf 46732801122309) (lf 105565330604086) (lf 46732801122309) (lf 46732801122309)) (lf 12282405033) (lf 68725987057755) (lf 3326231)) (node (node (lf 122606352326811) (lf 15301697636) (lf 122606352326811) (lf 122606352326811)) (lf 35738356211759) (lf 1108016365720617126) (lf 3375445)) (node (lf 127005875314855) (lf 14027382981) (lf 141303419363565) (lf 3539327))) (node (node (node (lf 10268778631) (lf 14227767331) (lf 10268778631) (lf 10268778631)) (lf 132503030849705) (lf 14430150867) (lf 139104664527069)) (node (node (lf 47832446984211) (lf 123158187999296) (lf 47832446984211) (lf 47832446984211)) (lf 16711688361) (lf 139103322218701) (lf 3227943)) (node (node (lf 88521357631641) (lf 136355548954736) (lf 88521357631641) (lf 88521357631641)) (lf 105015911309471) (lf 1621361844068057128) (lf 3318163)) (node (lf 792726454291169416) (lf 1695939) (lf 1666398938913718322) (lf 138548129792016))) (node (node (node (lf 918828892453707908) (lf 16643981347) (lf 918828892453707908) (lf 918828892453707908)) (lf 3691421747) (lf 9003002017000365523092) (lf 141304224686305)) (node (node (lf 1253525) (lf 1597547) (lf 1253525) (lf 1253525)) (lf 9224227824150620029082) (lf 53332555735073) (lf 3522869)) (node (lf 811043) (lf 565315) (lf 110016824868412175078228012) (lf 3244399)) (node (lf 4094009381) (lf 13758931085) (lf 9224480056518695862450) (lf 1245291))))) (node (node (node (node (node (lf 286739) (lf 86871887822876) (lf 286739) (lf 286739)) (lf 11879686309) (lf 1695823) (lf 16980549861)) (node (node (lf 96217938911367) (lf 100066832859176) (lf 96217938911367) (lf 96217938911367)) (lf 12282405043) (lf 188022327394326) (lf 1157563659344281824)) (node (node (lf 10404369013426366930962) (lf 16912449603) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723570860085) (lf 9445746397716005126304) (lf 3522871)) (node (lf 1351717) (lf 1630403) (lf 139104396091565) (lf 3482023))) (node (node (node (lf 4630814725) (lf 10603487262) (lf 4630814725) (lf 4630814725)) (lf 3154436111) (lf 8781650092566125265038) (lf 1024123)) (node (node (lf 10403111059) (lf 13087703092) (lf 10403111059) (lf 10403111059)) (lf 9002857884217955877012) (lf 6241869907) (lf 3514795)) (node (node (lf 8117288054694580748428) (lf 131955757547606) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472877) (lf 1892455) (lf 3211591)) (node (lf 6641602578041397330052) (lf 56630687948871) (lf 132507191861423) (lf 3391869))) (node (node (node (lf 10134560903) (lf 11275624488) (lf 10134560903) (lf 10134560903)) (lf 35737416622121) (lf 132505178579089) (lf 14020088513050138345532)) (node (node (lf 117110136283283) (lf 125356540198966) (lf 117110136283283) (lf 117110136283283)) (lf 16711688375) (lf 53332555767837) (lf 3326235)) (node (node (lf 8191210140627843072142) (lf 15435915366) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4228341815) (lf 8121098343) (lf 3359063)) (node (lf 6715398561535624495238) (lf 1712325) (lf 141303419347153) (lf 10939924496))) (node (node (node (lf 11342520453) (lf 15033720928) (lf 11342520453) (lf 11342520453)) (lf 132503030833321) (lf 14698569875) (lf 9445872513900345000124)) (node (node (lf 10256777031044682629126) (lf 131954281152576) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1116992775226982552) (lf 139103053652125) (lf 3195179)) (node (lf 106113677910169) (lf 35738356260897) (lf 1007723) (lf 3490145)) (node (lf 1417379) (lf 1053962173398220994) (lf 2007219) (lf 11275534376)))) (node (node (node (node (lf 1335429) (lf 98966515908636) (lf 1335429) (lf 1335429)) (lf 12684992677) (lf 7449731143) (lf 16443547829)) (node (node (lf 927837191354310790) (lf 117659019165736) (lf 927837191354310790) (lf 927837191354310790)) (lf 12282388627) (lf 2040023) (lf 3162371)) (node (node (lf 102814874558611) (lf 125358553464916) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311917) (lf 15504023779) (lf 3309887)) (node (lf 29140078338053) (lf 55531042086981) (lf 139104127393965) (lf 3506547))) (node (node (node (lf 13221601413) (lf 100066161770526) (lf 13221601413) (lf 13221601413)) (lf 7449468943) (lf 62128917192781) (lf 1007675)) (node (node (lf 7748434236364146507923) (lf 125356405981236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396149973036711958) (lf 14967070931) (lf 3522833)) (node (node (lf 8117414157133615890572) (lf 126458870415456) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905971869) (lf 61029808136231) (lf 3162443)) (node (lf 30239321546759) (lf 15503843527) (lf 1076488969238724782) (lf 3539325))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (lf 35737416605713) (lf 132506252353681) (lf 139105067180253)) (node (node (lf 99516339626117) (lf 131953610063926) (lf 99516339626117) (lf 99516339626117)) (lf 12953493673) (lf 68725718556701) (lf 3211553)) (node (node (lf 53328528793629) (lf 138553901154406) (lf 53328528793629) (lf 53328528793629)) (lf 4228243487) (lf 7584129065) (lf 3490135)) (node (lf 2751782949) (lf 745549) (lf 1085498367919390896) (lf 13087408144))) (node (node (node (lf 86321394720901) (lf 15436374118) (lf 86321394720901) (lf 86321394720901)) (lf 106114751733905) (lf 1531274456545771588) (lf 25636585582)) (node (node (lf 100615985488019) (lf 14362001475) (lf 100615985488019) (lf 100615985488019)) (lf 8254890043) (lf 123710025097375) (lf 3326251)) (node (lf 106113677893785) (lf 1441187618913386528) (lf 2056427) (lf 3178857)) (node (lf 1532079) (lf 7315529805) (lf 2023603) (lf 1245251)))) (node (node (node (node (lf 1597575) (lf 116558702215196) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 16040730831) (lf 16712130743)) (node (node (lf 7674638256168252850316) (lf 11275165736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 33538661720085) (lf 1745049) (lf 3252619)) (node (node (lf 1286173) (lf 131955623329876) (lf 1286173) (lf 1286173)) (lf 68723570810909) (lf 6778560549) (lf 3440961)) (node (lf 99517413531813) (lf 13758931077) (lf 7584211047) (lf 3424633))) (node (node (node (lf 7231862348606289805445) (lf 117658348077086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 15101206735) (lf 16846119099)) (node (node (lf 29139004465157) (lf 131953475846196) (lf 29139004465157) (lf 29139004465157)) (lf 12282290327) (lf 9224371956933029675162) (lf 3211543)) (node (node (lf 10551816850933027127318) (lf 136354475212896) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 1564735) (lf 1108016365720846502) (lf 3293515)) (node (lf 88859811084653856798556166) (lf 15503777927) (lf 7584211025) (lf 3441023))) (node (node (node (lf 22541129293831) (lf 1597475) (lf 22541129293831) (lf 22541129293831)) (lf 62126769446929) (lf 5704933395) (lf 141304224653533)) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (lf 16711590057) (lf 139103053766869) (lf 3227941)) (node (node (lf 53330676293661) (lf 16644923512) (lf 53330676293661) (lf 53330676293661)) (lf 106115691372719) (lf 1621357445350457384) (lf 3178845)) (node (lf 11879653543) (lf 1679555) (lf 1007699) (lf 126453501706256))) (node (node (node (lf 112710479093893) (lf 1925283) (lf 112710479093893) (lf 112710479093893)) (lf 7084346957107568115856) (lf 14832804051) (lf 141304224751857)) (node (node (lf 118209782210711) (lf 15302418532) (lf 118209782210711) (lf 118209782210711)) (lf 12819325083) (lf 1008928926708973726) (lf 3424565)) (node (lf 303139) (lf 17248559265) (lf 68727060930605) (lf 3244397)) (node (lf 1417261) (lf 15906513101) (lf 1859795) (lf 15033630816)))) (node (node (node (node (lf 1089541) (lf 15771861020) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 13893165199) (lf 2039929)) (node (node (lf 82814444134824463330082835) (lf 138549740404776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387141674136010772) (lf 16711950489) (lf 3326211)) (node (node (lf 33537319477269) (lf 125358687682646) (lf 33537319477269) (lf 33537319477269)) (lf 139101174472891) (lf 1062975421309026468) (lf 3178821)) (node (lf 125905424130181) (lf 125907840311429) (lf 7449927727) (lf 3539321))) (node (node (node (lf 2617434119) (lf 131951999451166) (lf 2617434119) (lf 2617434119)) (lf 16040583343) (lf 132505178595473) (lf 68726792364093)) (node (node (lf 10182836931262867980292) (lf 13087719478) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12282405017) (lf 53332555816989) (lf 3162395)) (node (node (lf 7010483411371519295630) (lf 15772450916) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738356211743) (lf 9076870067985174806694) (lf 3391829)) (node (lf 127004935774343) (lf 1630405) (lf 132507192107217) (lf 10201726992))) (node (node (node (lf 11342520455) (lf 14228414548) (lf 11342520455) (lf 11342520455)) (lf 106114751783057) (lf 14698586323) (lf 139104664527037)) (node (node (lf 47830836371463) (lf 125357211287616) (lf 47830836371463) (lf 47830836371463)) (lf 16711688345) (lf 139103322218653) (lf 3309863)) (node (node (lf 88521357631633) (lf 138554572243056) (lf 88521357631633) (lf 88521357631633)) (lf 105015642808479) (lf 1925227) (lf 3375457)) (node (lf 385069) (lf 1794255) (lf 2023669) (lf 10470227996))) (node (node (node (lf 87420906365063) (lf 16644333688) (lf 87420906365063) (lf 87420906365063)) (lf 3959857203) (lf 1761367) (lf 141304224686273)) (node (node (lf 1319065) (lf 16107044931) (lf 1319065) (lf 1319065)) (lf 1548349) (lf 193520556802128) (lf 3359031)) (node (lf 1351843) (lf 581699) (lf 139104396091621) (lf 3285391)) (node (lf 3020201997) (lf 15906611405) (lf 16980582645) (lf 1925272))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233a4b1c3a70901 0x19ca4b2c8c90a8e 0x25a61a689678c4e 0x4924b5c4530905) (w 0x11ba4b6c20f0422 0x19ca4b7c6410bae 0x178433449718bae 0x1ecc3a346698cda)) (q (w 0x1bfe3d986fe8cdb 0x1d844b9c7a90f4d 0x14044bbc64112eb 0x147c2f1852492f3) (w 0xd2c0d682ac8a3f 0x1b54374819503c6 0x1a3c34a86910d2e 0x12ac1f345258012))) (q (q (w 0x49609281290802 0x10062f785f90a6d 0x1c1433985d9055d 0x1d3c35286a70f6e) (w 0x176c24144ab8e96 0x25f613e82ae92f7 0x114c238497f81c2 0x260e3d987b09303)) (q (w 0x191433989858f4a 0x12ac24149878c4e 0x22224c4c45301c2 0x243a4c5c8e905c2) (w 0x263648b891b0afe 0x263e16a82d11111 0xd561aa835b03e9 0xd6e45c84951151)))) (q (q (q (w 0x264625084971231 0x200c4c9c4950fe5 0x24da4cbc991132b 0x266e2508999893a) (w 0x266c401849b0fed 0x267e24b88a8933b 0x18843d887b30f25 0x268e3d9873c9343)) (q (w 0x1ea438a49a58e8e 0x26a616f898a934f 0x22724d5c7a30e61 0x262e4c589a905b6) (w 0x5ce0b981671071 0x1fa241cc4930fe5 0x1ecc3af499f933e 0x140c4d6c7b11353))) (q (q (w 0x1aac3c485dc935f 0xb5416c889c8f13 0x1aac3d886729363 0x26d624b890c9367) (w 0x1e6437b49b7893a 0x26ee24587f29373 0x26f635587b10cdd 0x1d844dfc7a90e7d)) (q (w 0x270e2bf851a9383 0x18824e2c49711b1 0x22f24e3c6a50f2e 0x221a4e4c8890592) (w 0x27264e482c505b6 0x1f9c4e5c2c30fd9 0x1d1a4e6c9c90fd6 0x273e24089a99352))))) (q (q (q (q (w 0x1c644e8c7690ecd 0x1bd24eac50313a7 0xb7440149d7934e 0x27664c587e70fda) (w 0x1d024edc6270cdd 0x1bec14e49dd8f32 0x19ba4efc7430d4e 0x278e24089e18bae)) (q (w 0x19ca3b1c9c70ec5 0xb3c3f649af935e 0x23724f2c98f0fce 0x24fc0fa49e7893a) (w 0x65e0bf8197033a 0x189c4f4c3410ce5 0x27b63d9871293d7 0x1a8c4f7c7950c41))) (q (q (w 0x1c5a4f9c73f13e3 0x27de1b689f5938e 0x1ec4355871306d9 0x27ee0b7880693f3) (w 0x1c4a4fec6b701c9 0x57409f49ff8dfe 0x99613281f49403 0x2032501c4a11171)) (q (w 0x20aa502c81305b6 0x1bd2415c83105b6 0x281e14e89f193e2 0x89c1564a0984fa) (w 0x5740a042278456 0x282e13e829c8457 0x19a2506c5d90cdd 0x1a7435d4a0f8afe)))) (q (q (q (w 0x228c16d88848d3b 0x1d8c28146bb931e 0x1bb43ae8736931f 0x22e2508c1e307a6) (w 0x278a509c60b0bfe 0x1bba208c4110826 0x1202209c1e30d42 0x182c33346ef92e2)) (q (w 0x18d40fa49e3865e 0x285e2cb8674942b 0x286644282c91141 0x286416a82bf110d) (w 0x1af635086bc9433 0x7250dc7a90de9 0x2342482c87f120a 0x19a250ec2c905c2))) (q (q (w 0x1bea50fc4e70b0a 0x11ca510c7430ed2 0x289613e8a2393be 0x289e24884a11251) (w 0x28a6400854d0ff1 0x1ec2515c5730ff1 0x27e433a49ed93da 0x28b63b4874293f3)) (q (w 0x1e5a517c4c51009 0x1c5e38b8a318f32 0x188423989bf0f29 0x18b43394a3388a6) (w 0x28de2ec8672946b 0xf9a51cc57f0b99 0x176c2394a3b89b6 0x1bb637681e2947b)))))) (q (q (q (q (q (w 0x200251fc41d0b5d 0x179c3314a418a8e 0x119c08884b69487 0x29162ca86748223) (w 0x291e33985d90539 0x29262c382670ba9 0x72525c9710905 0xdaa419c8291066)) (q (w 0x26e43d54a4d93fe 0x293e3cc87aa9373 0x1c54528c34106d5 0x9f414d86f50d46) (w 0x2956265864494a7 0x191252bc4ad0bf9 0x52c1b74a598c4e 0x2976313864294b7))) (q (q (w 0x297e3f482c10fd5 0x297c16682d91141 0x297e1a082ac85b3 0x29361a08a4d0559) (w 0x13d2530c9a70f4d 0x4fc20d8a638962 0xe642904a65828e 0x29a631b85fc94cf)) (q (w 0x1aac535c7470901 0x29be2ed829a94db 0x29ac35587a514b1 0x29c60a987e094d7) (w 0x16841e989ab0ef5 0x1edc3a786ee8ef7 0x1c0c38286a50d4e 0x1d2a377c341055a)))) (q (q (q (w 0x12043db89ab8f32 0x17642ed89e914e7 0xd141b646ef8dde 0x1e643814a7582a6) (w 0x19cc15687038f6e 0x29e63c8869494ef 0x28aa53dc0090dd2 0x84c2c94a2b8a36)) (q (w 0x7d253ec51b0a42 0x1cca53fc321065a 0x29e61e9800914f2 0x19124bbc97709fd) (w 0x1912540c6a30f4e 0x9f414c4a8392ea 0x2a1e3c88732950b 0x12da544ca6d0e79))) (q (q (w 0x146a545c10d09b6 0x9f41564a8d8b16 0x2a460398094951f 0x2a4e191833103e9) (w 0x101251dc4e71475 0x7d400e858f0066 0x43408580a307ce 0x28ec549812f0256)) (q (w 0x7431981108147 0x28c039806f07ce 0x26b433940a39476 0x26be1a289ae8257) (w 0x51c0a082f706c1 0x1a7e350869e8283 0x17f2350c28b015d 0x274427f4a95851a))))) (q (q (q (q (w 0xe3428d4a978f76 0x19b43d24a9988de 0x1fb41868a6a9537 0x13ec3454a6b8d0a) (w 0x120454d8640953b 0x29ac40085730c4e 0x20143f487f9098a 0x114c2ff86050c02)) (q (w 0x19042da866e8c0b 0x1d7c3d287b709fe 0x1d1c3a586ab0d4a 0x201431384c50902) (w 0x28aa535c4530cf6 0x1da43a74a2b8ae2 0x2a72550c705153f 0xecc3fa880114d6))) (q (q (w 0x2a761d284950fe6 0x29940a280a701f1 0x28c11d82390382 0x54c3df87df0fc2) (w 0x10a4219814b02ae 0x13ec1c384ff0a02 0x28e3ff80510302 0x4a2053c3a50ddd)) (q (w 0x18940a585fd015a 0x23207cc67306da 0x424094814902be 0x23607c83450fc2) (w 0x146c07cc54f0ff1 0x11cc2fe838d0c96 0xad404680b1014a 0x1cf4389828f056e)))) (q (q (q (w 0x1a943db87470d56 0x1fac22984810e96 0x9540c087ff1526 0xc429080f8811b) (w 0x12cc2fe4aa38066 0xb432583e7025a 0x2a96290851b0b16 0x1634552828d03e9)) (q (w 0x2a8c2a787f90a36 0xefc3ff8a93070e 0x7043f3808d003a 0x1f7c05387eb037a) (w 0x1d7c05184b9098e 0x2a7424087470d56 0xe1c4008a6b0fda 0x14c402881ab0302))) (q (q (w 0x1fd43028453075e 0x185424a87f30766 0xd9c4b3408d874a 0x1e943db85010c8a) (w 0x1d2c35586a50ebe 0x1314051c4810e8e 0x19dc3f688050c4e 0x1fd4229808d0d0a)) (q (w 0x12543f983a50766 0x189c22980a2811b 0xecc3fa40a3898a 0x1fb440280a30c0b) (w 0x1fcc1d286850cee 0x189c3204685892a 0x2a961a08a8e953b 0x4943f581c11525))))))) (q (q (q (q (q (q (w 0x52c0ab87df014e 0x1d7c23885010162 0x12043a386ab0e7a 0x13ec1c384f50962) (w 0x106c3ff81ab0302 0x29ac3f68453011a 0x1a1440083b30fea 0x1a2c1d284950fe6)) (q (w 0xecc3fa8a6b09f6 0x12543f986851002 0xefc01b4125874a 0x2a8c03a8213078a) (w 0x2a4c00e81f50cd6 0x704147828d0fce 0x18cc3f585fd037a 0x1fd427a80a7095e))) (q (q (w 0x17fc33d87ed0766 0x131c26287df100a 0x1a1440081250972 0x18541c3808d0836) (w 0x1440d5818109f6 0x12543f987ff0a62 0x23631985fc80eb 0x29e26380bb08e1)) (q (w 0x18d41f3858f03e9 0x2a4c33486670c66 0x5843f041259476 0xca41568379069a) (w 0x7043f582e304fa 0x49411c82330376 0xa4c3ff81ab0302 0x28ac2e58800824b)))) (q (q (q (w 0x131431386410ae2 0xefc1e08125100a 0x14c42998387075e 0x1a9c38287a500ea) (w 0x1cf405387df0e9e 0xe9424087470d56 0x1d624a87f308a6 0x11bc14a85130bb9)) (q (w 0x189c322864108e2 0x180440287f9098a 0x1e9439e80750bfe 0x1a8c3c587470d56) (w 0x114c1d284810e92 0x1fb203ac4950fe6 0x1fa416982d90dde 0x1d60d583a500ea))) (q (q (w 0x1812092c9750a09 0x274c1b5407580ea 0x273c28043c58a02 0x12be22984808837) (w 0xa6c258c9d706d5 0x14c654185008a27 0x75e11981d7038d 0x140a299caa10561)) (q (w 0x27743d546058866 0x19142eb84708d0b 0x1a9435387ab0e86 0x22345c6f70df6) (w 0x11c234ac6970d2a 0x1eac2ed86a50e82 0x1a5e34586450536 0x11c2352c6010a35))))) (q (q (q (q (w 0x11c2355c4531512 0xde237bc29d0bb6 0x50a11cc2390466 0x1d8428047418216) (w 0x29a23a1c7a70d46 0x104c3c0497588c6 0x274e1f98640939f 0x1b8a4ebc0b108e9)) (q (w 0x1aa438346e38d52 0x28ae0dd81f48e0f 0x78a354c6a90df9 0xe3429046fd94f6) (w 0x1a2c14d4a3b830e 0x78a535c5d90d17 0x1a1423846e98dd2 0x175c32046858c82))) (q (q (w 0x1ccc1e94a7b88e2 0x11bc2eb86448e67 0x2a26351873f0f4e 0xa423c2c7870f09) (w 0x17644f440ab8156 0x2a862c6851c8523 0x11ba551c38d08e5 0x1a3c0044aa78986)) (q (w 0x1cfc238468f8d22 0x131c35546918d46 0x2aae26384709553 0x1212556c4c70a01) (w 0x35c2434aaf8a66 0x1a8c3d38a589563 0x294652887151567 0x75a55ac38d08dd)))) (q (q (q (w 0x269c39f41d78302 0x168419d89ce8e7f 0x269e3378673045a 0x140255bc3a10a41) (w 0x1902353c6a70ece 0x4a23b3c6a30f4e 0x17643224ab98212 0x1a8c37a87a70536)) (q (w 0x1afe3d086be8d47 0x17f237ac26d012d 0x22223d3c461051e 0x294255dc8bd037a) (w 0x189c3234a518622 0x2af62ec829a8c8f 0x2aa203ac4a100e9 0x18404a4aa98176))) (q (q (w 0x1b863d986e080c3 0x262255fc6770ba5 0x4340944989869a 0xc5c05d868a9583) (w 0x2b0e19f8a8e8d17 0x273a258c4b10531 0x8b42ee85a102fa 0x16d418382950816)) (q (w 0x19bc4b38561040a 0x1e3c320864509fe 0x1da43d2875f0f6e 0x1d2c3a787b30f32) (w 0x114c25786ab0e8e 0x17f23a5c4c50c4e 0x1823a7c2fb05f2 0xbd419a406180de)))))) (q (q (q (q (q (w 0x1e3e129836e866b 0x14724e7c5d70901 0x1a2a562c52107f6 0xd14339468b899e) (w 0xc5c2678696958f 0x23e11d808e9593 0x262565c4cf1301 0x165c3374acd8106)) (q (w 0x2b462678470959f 0xd8a569c7b70cdd 0x14ea1b1c1e503d2 0x1d1a56ac6150a1e) (w 0x269423846e18dc2 0x10742d6474792d6 0x16742cf8a10934b 0x2b66287853695af))) (q (q (w 0x90a3d8c9a30f61 0x293c3cb42438106 0x19b43c947978c8a 0x293e08582fc9347) (w 0x4a256dc5950a69 0x15fc3324add8216 0x14fe30c853e95bf 0x22570c4490ba5)) (q (w 0x186429d469f8d3e 0x2502572c50f15c7 0x262573c5530aa2 0x133c3224ae980fe) (w 0x1c6e38e871a95d7 0x2bb62c083950a35 0x2bbe193831f03e9 0x19bc578c3a515b5)))) (q (q (q (w 0x2b4605d8ad095e7 0x14d257ac5491299 0x114c3a34af78a1e 0x1b2e38e86ca8e8f) (w 0x1c8257cc34513ed 0x1c861c983d3150e 0x2a1e33185f10a45 0x6a601682110351)) (q (w 0x6a2047c04b011d 0x15bc31c41a982fe 0x16be2b585ae8c73 0xeea2d5c56b0b55) (w 0xe2423443bb870e 0xe8e1c283a288d3 0x7220e3c181038d 0x15ac2d641c98302))) (q (q (w 0x16462b485908b5b 0x69a2c9c5690b25 0x15ac51f41a782fe 0x2ae17c80aa947f) (w 0x15f217cc56b1349 0x15842bd457d8ac2 0x6de0bc81b68af7 0xeaa1c9c37d0725)) (q (w 0x158c2d043ab86fe 0x14362b2850c8b43 0x299a0cac1770329 0x181c55049a58c1a) (w 0x1860b6806094cf 0x2a1a550c60d156d 0x2ec5644a878c0e 0x2b262b18ad6956f))))) (q (q (q (q (w 0x22292c1770a49 0x1a4c004469b8d36 0x2634c80088d27 0x27a34cc6b1013d) (w 0x1b940f1409f8d66 0x1ace37381e28d63 0x8c20f1c6eb03c5 0x1c2417842318de2)) (q (w 0x1b9639783d285e3 0xf4a373c73107a5 0x1cdc1e946eb8e6a 0xf4e39c83d28de3) (w 0x12a2384c7530951 0x1db428644a98eaa 0x1cbe3c585dc8a1b 0x1b222eec78d0bb9))) (q (q (w 0x1ea434c46c98f66 0xbc63d482f08d33 0x1cba384c7a90e11 0x1e1c118472f8f52) (w 0x17763cc85dc8463 0x1aba04fc769013d 0x1e8439246af8e3a 0x1ac63d086b08e3b)) (q (w 0x1a4a372c7a10dc9 0x1e8c35946938f46 0x1b9e3d186e68d67 0x1b7236bc7910dad) (w 0x1e4439446dd8f22 0x263bf80088e4b 0x1baa0f1c77f03c5 0x1d7436246eb8efe)))) (q (q (q (w 0x1b4e3ae86d28d8b 0x1caa391c75d0e45 0x1d743ad47298eba 0x1a6e3ae869a8e57) (w 0x1b1a378c75d0de1 0xf7400e46c78e22 0xe261c4801c87bb 0x721c2c3850039)) (q (w 0x23f400e471190ae 0xdee1bd801c8e63 0x721c3c3870039 0xf5c00e438b8716) (w 0xf8e1f1801c87af 0x7239ac88b0039 0x23b400e473791ee 0x1d4e46b801c8e73))) (q (q (w 0x723aac9090039 0x23c400e475b9202 0x1da645f801c8ebb 0x723b6c8f90039) (w 0x23d400e477f8fe2 0x1e2e453801c8f0f 0x723c6c7cf0039 0x6c1f3401d902a)) (q (w 0x1e4642d83e68037 0xf9a008c01107cd 0x21dc3c84017802e 0x2ae0c180aa87cf) (w 0x1cc2388c1750e21 0x21641bd473190ea 0xe2e0c2838a86f7 0x1cd2286c17d0a19)))))))) (q (q (q (q (q (q (q (w 0x21ac39b4735908e 0x1ce642f87388e6f 0x1d523a9c8530ea5 0x21ec3ad47559106) (w 0x1d76431875c8eb7 0x1db23b4c84f0ed1 0x1f943bf476d90de 0x1e1e43387868eff)) (q (w 0x1e323c5c84b0f15 0x202c00e478d8f8e 0x1e460a989ae803b 0x62c140827f0df9) (w 0x241237ec29f0536 0x255c00880170036 0xcfc07082ae8f33 0x1e8e30d853a8f43))) (q (q (w 0x1c1c15747a9837a 0x25a43e3c7bd0f67 0x1f3e070827d069a 0x175431a82670665) (w 0x181c2bf86690cc6 0x20561a6897e8fe3 0xd14310871706d5 0x153446747178616)) (q (w 0x15344a54857918e 0x12ac4b548598a86 0x21de0de853690b7 0x222e22b845514f1) (w 0x286c4df8a3d0535 0x199c1068a14914f 0x29ac34b420d8cd2 0x9a412f81f48d2f)))) (q (q (q (w 0x10ac21783d2917f 0x16e62dc867491af 0x2a2a476c25506dd 0x118e31984f108c6) (w 0xa2c23280f1015d 0x11d2057c0c30212 0x26b428040f187e6 0xaba145c4bb146a)) (q (w 0x153c4a144f1850a 0x12ec23748f18aa6 0x23de25d850091eb 0x23e633283ff0b21) (w 0x26fc4c1897108e1 0x23f628087610ebe 0x1c32480c6350ccd 0x140218ec31d03c6))) (q (q (w 0xd3433a44bf897e 0x5c00d87529213 0x176415649af8022 0x29ae0d782b0942b) (w 0x18e03780630135 0x19ca53cc05b15d1 0x1c2c18c43498692 0x1c2e2b386408633)) (q (w 0x29e60318a791209 0x2a72545c9731539 0x88c3384ad78ae6 0x88c33a4ae9843e) (w 0x28545744223843e 0x1cea10fc21f043a 0x23fc21ac4350dca 0xd7c121473b92a2))))) (q (q (q (q (w 0x15ac11e8a7e8487 0x15843854a158302 0x2b8e1d98ae28e17 0x233a574c1070271) (w 0x2bee46988bd0cfe 0x199a57ec58706a9 0x19ba57fc2a70bea 0x19ca580c5670ac6)) (q (w 0x2c1619d8b038c5e 0x14d257fc60b15fd 0x11341e54b078766 0x140c205866e9613) (w 0x2c3601a83849617 0xae2110c22115d1 0x5c39b4ae98382 0x11f2587c0110036))) (q (q (w 0x2c3222ec45d01a6 0x3dc15c4b0d82fe 0x26be47289ae9623 0x2c4e2ca826d0ba1) (w 0x1f763e084e50fb9 0x25ba58ac01b070d 0x15ea58bc3eb07de 0x168258cc6f10ef2)) (q (w 0x1a9c3ce4b1b8f02 0x2bf42ea46a78c42 0x9343764afd86f2 0x70429b424d848e) (w 0x5c3ae4b1d8b4a 0x2c7e492801b0022 0x29e2590c551123d 0x1c6c1b54a7982be)))) (q (q (q (w 0x2c965828a109647 0x1e62593c45508dd 0x19aa594c4e709b6 0xa441574b2b8c6a) (w 0x1c4c148c6ff1306 0x5a457e4b2d86da 0x5a633f8275089a 0x14ec29a823d03e9)) (q (w 0x199c2c385f10c6a 0x11043cc4afd8cd2 0x15144a64b2f8872 0x2cce31a86649663) (w 0x14f221ac40b0869 0x189c2984b358b4a 0x2ce600b8b0c966f 0x19d247ac45511e9))) (q (q (w 0xcbc50f4b3b8f7a 0x132c2804b3d8cee 0x9ac13081f4967f 0x12242fb853a9683) (w 0x2d1626288d29687 0xed61d683b51629 0x254c00d80170eb5 0xa461a08290962b)) (q (w 0x14ec29a823d038d 0x2cb61a08b2c968f 0x11c25a4c34513f1 0x2d362808b4b9382) (w 0x19ba553c9bf154d 0x2d3e28089ad935a 0x1de223dc47b054d 0x1c8e2bd83930e46)))))) (q (q (q (q (q (w 0x1de62388205004a 0x26fc2bc838f12dd 0x6cc156496f92e6 0xc343214b51867a) (w 0x264014807c96a7 0x55c5564029812e 0x2d5639787b480fb 0x198a5abc4690bf9)) (q (w 0x1eec33a4b598afe 0x2d762b8851e96b7 0x1d7c5afc66d0905 0x153444d4b618a02) (w 0x2a043da4b639126 0xc5c4c34b658c4e 0x1c7c1c949878996 0x49432443938d1e))) (q (q (w 0x166c3178a10824b 0x120433a8673081e 0x25aa38fc66d1306 0x1d429b4b678cda) (w 0x2a7c5ad4b698a6a 0x2db60a9850296d7 0x1a925b7c50f0a39 0x175c5af4b718a1e)) (q (w 0x1e4628187910ebe 0x2da2095c12b0a01 0x19ba5afc6150a1e 0x11242ea4b738b32) (w 0x189c4d0867096eb 0x268e4d1862096ef 0x1e4a5bcc9f308dd 0x17f25bdc6210dfe)))) (q (q (q (w 0x9f414d4b7d8a1e 0x2e061a082ae96ff 0x9f45c1c6270e5d 0x2e1e1a084aa970b) (w 0xa6a5c4c4a10fdd 0x29b43c94b8b9442 0x1e4c3104a6d8c42 0x2e3e1d78534971b)) (q (w 0x29b61c0837f14d9 0x2c1e2878619160d 0xa6a559cab30f29 0x268c2424b918176) (w 0x2e4e10981a69347 0x18825cac3290cd1 0x13943354ab39566 0xc9c3324b978c12))) (q (q (w 0x2e6e4f8829a9733 0x1d425aecb5d0c91 0x143c4d247b38f66 0x2e7e1cc851e973b) (w 0x140a5d0c66d095d 0x1d7c3dd836d0b72 0x1d443368a9f0e36 0x54c28045b9895e)) (q (w 0x2e96129836c9747 0xa725d3c27d0e5d 0x54c1b64ba98d52 0x10842d64bab867e) (w 0x2ebe2bf851c975b 0x1bba5d8c2a10a39 0xdfc24046ef8362 0x29b44814bb38702))))) (q (q (q (q (w 0x2ed62e0837894db 0x2dda5acc60716b1 0x9c42ea4bb78b2e 0x189c4d089e89773) (w 0x2ef64fa836e9777 0x164a599c57f1665 0x143c2904bbf8432 0x2b7e3038ade9783)) (q (w 0x14f25e1c34106d1 0x2e025e2c6190766 0x189c55b4b8184fa 0x2f1e3c285ba956f) (w 0x26a59dc7071675 0x111e2238bc980e6 0x2f2e2d384390ba5 0x2f362ea84170b99))) (q (q (w 0x146a5e7c5710b95 0x2f4e1cc8bd18a1e 0x17325eac1870a3d 0x2e245364bd78b4e) (w 0x23bc24887ee94db 0x2e4c28d47ef94da 0x23be2f285f70a42 0x29b6287819f0a41)) (q (w 0x1c5a4e1c6071385 0x12e4335414d829a 0x2e2610881a68e2f 0x1ce25c9c97b0561) (w 0x245400b80110036 0xd043138a7697b3 0x2f7611b85ac97b7 0x9925efc3a7095d)))) (q (q (q (w 0x9742e6426584b2 0x2f863348a930b4a 0x2a524d1c4531345 0xd2c5084a958c36) (w 0x189c4bc4be3868e 0xd40d34979898a 0x1474352820f006b 0x15fc50786630be2)) (q (w 0xcbc4094be58cee 0x2fa628787a897cf 0x2d3e2628627169d 0x2fae194867f0cd1) (w 0x2cae0fa8a931655 0x2fb605a80bd0d3d 0x1dfa5f7c4c51511 0x1ffc00880170036))) (q (q (w 0x254c0088b1497e3 0x189c18b8a54962b 0x2fce18a864494ab 0x178c2f883290cc9) (w 0x38c535819497eb 0x1bb4374869b0dae 0xa64100864897ef 0x2fe64b98a1b062a)) (q (w 0x19b415880430909 0x38c3cf87930e0e 0x2ff620483aa97f7 0x25aa5ffc3411495) (w 0x384600c705153e 0x2a94428497f92fe 0x301603487c49807 0xd1408380910271))))))) (q (q (q (q (q (q (w 0x5b436187c515f2 0x10241f688090dd6 0x2db42808aad11ee 0x1b2c33689d10902) (w 0x18843cf87930f3a 0x21540f0800708a6 0xc44298400790e2 0x12843f140918996)) (q (w 0x14c60e08ad883c3 0x21f415e854b1089 0x1694298485583c2 0x154c2a8887910d2) (w 0x21f442a886d0c36 0x215615e884503c2 0x21a4438c3b315c9 0x1c943be4aad8aa2))) (q (q (w 0x1194046801a8efb 0x147428d8b0d072a 0x276c440408d8afe 0x14d42ca85a3011a) (w 0x21cc55683b3038a 0x1544434850f0c36 0x154c43c854b10da 0x2ab62ca89da811b)) (q (w 0x1c440fa86370035 0x146c0d281a10b02 0x114c42e8399134a 0x5d40bd86250e5e) (w 0x183c42a817d10e6 0x14dc0e2855310f2 0x21a42878535075e 0x152c436861b0aa2)))) (q (q (q (w 0xaf442281e110fa 0x17f42288b828e23 0x5f40bd8aad0e22 0x152c436850f0c36) (w 0x21a4307808d10c2 0x21f415e88450aa2 0x11ba388c28703c2 0x217431a84530e2e)) (q (w 0x6841c6839903ea 0x29fc2bf851d0a36 0x23443087111102 0x1e543c989bf1306) (w 0xa1c43981750c42 0x21a4287860f10aa 0x21e42a5886d0aa2 0x21f415e88450aa6))) (q (q (w 0x2784241408d83c2 0x1c465bd8a5e82eb 0x214242ac55310f1 0x14cc24147118e22) (w 0x21ce0d08a668a67 0x5e43f182d10e21 0x21340f0887d02f6 0x5643e2408d811a)) (q (w 0x786214844d0a06 0x5f40bd84530e5d 0x1cbe3138ace8e23 0x2cd23e2c4c51301) (w 0x12443f149818376 0x18844de879293c3 0x14d42ca862715b3 0x1e54313871095cb))))) (q (q (q (q (w 0x125c42e47118c42 0x18341cc847c90bb 0x2cd642e87e295f3 0x21325c1c3f70a35) (w 0x1c4459a484d9806 0x1c44250887c8e23 0x12e455a47118fc6 0x143c331851b166b)) (q (w 0x21e443686070afe 0x15442a9854b10d2 0x21b624e87e290d3 0x164620182190b21) (w 0xe8c303857f0cd5 0x12e4097802f07fa 0xbe235838d08de 0x7841fec3a50795))) (q (q (w 0x274443284530902 0x21f42a988790f3a 0x7441298c0483c3 0x21e401781e100aa) (w 0x5e416288510aa6 0x1e2431287111102 0xa6417f86e302fa 0x5dc310879f0d52)) (q (w 0x212443280a71012 0x1f8c4368453011a 0x1560bd866d10fa 0xb94434867f10a9) (w 0x1c44440884500aa 0x2340be87890c4a 0x1560bd887d08a6 0x15416482db1099)))) (q (q (q (w 0x21243f186ff02f2 0x1c4134055811a 0x52c0b7815d10a2 0x5dc0bd8a06800f) (w 0x154058808d1092 0x21940538809000e 0x212422987e310da 0x21f45c6887d011a)) (q (w 0x1f8c250887d13e6 0x1562728666800f 0x1e3f1800710b9 0xa62046c34506d5) (w 0xfb4269417793e2 0x5ee20489ce82f3 0x186c298417d9616 0x134e510847083c3))) (q (q (w 0x287a298c5a90a69 0x278443047118652 0xe0c2864007800e 0x14362018bbe8707) (w 0x1172388c67f0e21 0x18545b4445d8c22 0x1f8e3038b328c23 0x2d22404c4cd12dd)) (q (w 0x18045f2482782a6 0x13dc1ef84f8908b 0x14e42f5853c89ef 0x14e62668b1689f3) (w 0x14f62a585511275 0x1f563ea85430fad 0xf4a3ebc18d1411 0x2ce2424c4bb0986)))))) (q (q (q (q (q (w 0x1644097484d8036 0x64c14e45918cd2 0xe4e003839290a3 0x278a42ac5a30c21) (w 0x19a242ec63309b6 0x19b45c9486187f6 0x12843f648658dfe 0x21b6224850690d3)) (q (w 0x19a243cc93f161d 0x452196c587065a 0x21f60a3814902ba 0xe4c1e984c108dd) (w 0xac2440c0070d3e 0x11ba142c0dd050a 0x25cc4df84cd13a6 0x1a3c35a80be92df))) (q (q (w 0x9f45ed40bf800e 0x13fc4d4896a939f 0x38c05f49a9898a 0x175c5b949e181ba) (w 0x1e5e3cb862093c7 0xabc156803f01cd 0x281e316866e93e3 0x11f2585c72d0755)) (q (w 0x1402587c5e30bee 0x269a58bc50307da 0x1c56449a7800e 0x1bf600386fc9593) (w 0x22347c0070d1d 0x1c3494009800e 0x222e003888a8d27 0x1a5234fc0070d3d)))) (q (q (q (w 0x1c34d4695800e 0x1bb600386ec8d37 0x1ba2209c0070825 0x1c35846e9800e) (w 0x1ace00386b28d63 0x2c920f1c00703c5 0x1c5084b25800e 0x936003824c9423)) (q (w 0x1c7a18ec0070639 0x1c5f1471f800e 0x2ce60038bec9667 0x2962003c00717ed) (w 0x54c2894b49861a 0x6da289c345146e 0x234a5b4c69b0dbe 0x1a7a5c9c8050592))) (q (q (w 0x2cc09b8139007a 0x4e208dc0b70236 0x2ce40838137007a 0x1d5c08d8179016a) (w 0x102c1e986e50d8e 0x158c2808503162e 0x1c644e887130d92 0x247c5ce8920807b)) (q (w 0x4de34d86ec8237 0xf20bcc0df0905 0x18bc289836b0fde 0x54c4b38a350ce6) (w 0x21da01ec3450cea 0x2c8c3de45138a1e 0xf60a98345007a 0x84e10982070b9d))))) (q (q (q (q (w 0x1b1e0ca869b0db1 0x1a5437686c10441 0x12ec5a642218d36 0x4400b87868db3) (w 0xf4a372c9330036 0x27402084090d3e 0x25ac27f8025071e 0x2744238846f0902)) (q (w 0x1edc3dd89bf1356 0x2fc238cc4530f6a 0x2cfa3abc4e709b6 0x15fc2ea4b2382ae) (w 0x4f40974b3f8892 0xfe4430413d825a 0x19a431984ea87f3 0x63414e44eb8cca))) (q (q (w 0x27643f5827d10c3 0x2efe40187ed058e 0x4ba521c5f51485 0x28aa5edc219042e) (w 0x2f8e27c8a2b8302 0xa6414d80230d8d 0x27f634989fc8d8f 0x2e4205fc09d017d)) (q (w 0x26fc37b4be58616 0x1bde3cf87950d52 0x15444a982711131 0x186c2894bed8a9a) (w 0x300e19b896697ef 0x14d40e983bf0a3d 0x15b42b4856b0a6e 0x74c1df84f8980b)))) (q (q (q (w 0x30142ef851d0a36 0x74e2b685690ad6 0x14d243bc61b10ed 0x15b42b5853700a2) (w 0x1ccc39283aa980b 0xf6c2a188788e4b 0x254a603c3e507c2 0x152c44c82710a8e)) (q (w 0x302e2a589569813 0x255a606c1b1151d 0x2842604c4a11812 0x283414d45778aee) (w 0xf6c6048bf0981f 0x2fc2604c3e507c2 0x30461ed83e107ca 0x2ac2585c69f1615))) (q (q (w 0x207a558c2b9074a 0x1b9240fc95b172e 0x252224fc49f0c22 0x146a0e9cc0903a6) (w 0x7ac5cbc51d006a 0x71a609c56d0ad2 0x177c29b8c05058a 0x9c45f6893f1826)) (q (w 0x127c4ab829303e2 0x15b460489491822 0x15ac1ed83e107ca 0x24fc0e98898980b) (w 0x127c4ab8bed0aa6 0x15b460489491822 0x15ac1ed83e107ca 0x120a0e9cc0512a6))))))))) (q (q (q (q (q (q (q (q (w 0x12bc48a43db81ba 0x74c16888b4893f 0x125c48a41d39822 0x1a0c22785ca97db) (w 0x15a42b586111266 0xecc49246838ada 0x11bc01289e0980b 0x186c4f588cc9813)) (q (w 0x1e4c4c1856d0a6a 0x239433e895b0c42 0x15ac2b4844f0b96 0x9dc13c868312ae) (w 0x113e0f881eb03a6 0x1e4c3368493093d 0x113c60283a50c42 0x9dc13c868312ae))) (q (q (w 0x113e0e981f103d6 0x12bc48a84970ffd 0x249431087930cda 0x1a0c4ab83b3074a) (w 0x74c0f5827704f2 0x54c596449f83e2 0x57c08a468381c2 0x1a0c41e81470292)) (q (w 0x13d4009804d0096 0x23341b081c7124a 0x14d427c861b0c32 0xf941f081f30ad6) (w 0x113c49982450ada 0x23940f881eb04ee 0x1472009c49f03a6 0x7cc0f8893f032e)))) (q (q (q (w 0x21da025c56d0ad2 0x1e4a026c56d0ad6 0x125c31089151742 0x13e430c83a5124a) (w 0x18444ab87ff0a6e 0x456499856d0ad6 0x1c1c4c18a370559 0x18840cbc79f0f26)) (q (w 0x23341a081150356 0x18444ab8013009a 0x23942b689330ad6 0x12743ff401383a6) (w 0x207a009c013022b 0x15bc17f830b061a 0x2cd433541eb8ad2 0x245430384530a36))) (q (q (w 0xbfc18681eb12b6 0x7ae2b685690ade 0x2fbc08ac1151265 0x181c1c6891512b6) (w 0x76428e851f0c1a 0x26fc2b6856903d6 0x74c47286210f2a 0x7ae24887fe83a7)) (q (w 0x252460381d3124a 0x183c02541d38026 0x74c45a8543127e 0x1ffa025c0131292) (w 0x12c4ab81d38942 0x7c634f872c8097 0x4c4a481d31815 0x1ba2009c04b1132))))) (q (q (q (q (w 0x1304320404b8dae 0x13145a441f38c52 0xf860d889ce86c3 0xa7a1f2c4bd1591) (w 0x25ec3e3444f830e 0x15b65398ace893f 0xa622b7c18d0531 0x1674337468384fe)) (q (w 0x1b5e35887748b3b 0x1f1e20489e30901 0x207e37481af0d29 0x20f631583070c85) (w 0x28ca43bc8d70a05 0x1acc36d4915871a 0xcec3764933836e 0x114c4b7493f8686))) (q (q (w 0x1a0426f8b94939f 0x140c0ac87d893c7 0x29ce08a8429089a 0x1a4c184818f0531) (w 0x14bc0db86db0d66 0x25c433a84810452 0x2a941a080dd01c6 0x23ec2af827d0522)) (q (w 0x63e4c18b050cda 0x4a2359c40b1421 0x25ec3d04acf8972 0x38c34a4b2d81c2) (w 0x2a3c0e682989693 0x1c6c38386a906d2 0x27c400486b8839b 0x30161a08c0c8d73)))) (q (q (q (w 0x29a5d2c1591749 0x29ca603cbe50bb6 0x173c310879d13a2 0x15ac44c855312a6) (w 0x74c4ab80130ad2 0x27440ac850294e7 0x10a4226879d0fb2 0x151c4a985cf0c42)) (q (w 0x15a42b5804d1292 0x4540e989570026 0x63c45a404d94e6 0x29cc0e587ff05aa) (w 0x1e7c38389250d52 0x13446686210f26 0x1a52026c1d312ae 0x7ac026418f817a))) (q (q (w 0x1042078880809b 0x12044ed809d004a 0x19b44c1846f08e2 0x1d843af89bf139e) (w 0x189c26284ff1352 0x1734214867f12b6 0x154c2a889530b9e 0x23ec2b4855f0ad6)) (q (w 0x74c4ab81150026 0xb6c44c401388a6 0x23943ff89250026 0x1ffc5f681eb009a) (w 0x13608f83688027 0x7c45fe411593ee 0x74e071869e823f 0x276a0f5c93f0ce9)))))) (q (q (q (q (q (w 0x157e24081f1881e 0x15a6375875909a1 0x26420f807f0775 0x1124251407f8796) (w 0x2ff424043bb8796 0x13043148796883f 0x1bae1928be68ad7 0x1a0426f886d0b21)) (q (w 0x1894337475982e2 0x238a3ffc66b0fb3 0x21b62b0856716a6 0xc6e18d81e30e19) (w 0x1ea386c3290eb1 0x18cc21b844b0022 0x141c09782190b16 0x278c19486070cce))) (q (q (w 0x4c0b8868109be 0x10de1b38a368433 0x1e22225ca4509f1 0xc07242ef85de) (w 0x1fbc42487210d7a 0x1c92283c4bb07e2 0x1a7c4244759881e 0x22d60e2853a9133)) (q (w 0x23362b385650f11 0x23960c48309053d 0xd2247dc2290dd1 0x18b41e943498c5e) (w 0x249633a8673081e 0x14924a4c3471605 0xde2292c27d0312 0x634292495384ea)))) (q (q (q (w 0x18bc17686728a4b 0x15f61fa857c92af 0x1a0a4adc57f0a3d 0x18c43c44683860e) (w 0xfc41c946318dd2 0xe4a4d4c47108e6 0x113c5434a73879a 0x2f9e2bf8a0f05fe)) (q (w 0x2fb633e867f11b9 0x27a5c4c02d1711 0x17c428d409f81ba 0x13c606e84f09817) (w 0x69a608c0251615 0x4c0fa4c138b1a 0xd56009835483eb 0x29f2549c0131525))) (q (q (w 0x4c5774a7d8026 0x29fe0098a7e95df 0x832008c0130021 0x4c45f420d8026) (w 0x5e0098016917f 0x5a200dc0130035 0x4c57e41698026 0x2d060098b4095fb)) (q (w 0x9921dac0130769 0x4c5f042658026 0x2cae0098b2a97c3 0x2f8a426c0131099) (w 0x4c5154be38026 0xa0e14182ee8027 0xbbe3f7809d13f9 0x5cc3fb816b0fc1))))) (q (q (q (q (w 0x5ce19e86ec82d7 0x1da218cc6b10631 0x90a19ec0110036 0x90e0e082630b4a) (w 0x2fea515c01b0ea9 0x305e59c8c1584fa 0x3066008801b0e69 0x305a4fdc16713f5)) (q (w 0xc343244c1788a6 0x306e2ec82988c93 0x28aa60ec4130705 0xda2515c011002e) (w 0x307e14c86c703f2 0x308618083090dd9 0x1fa260dcc1b0c89 0x1f02611c7df0176))) (q (q (w 0x1f0a3e0c15d02ca 0x1f063e0880702da 0x3096307819d1781 0x99e12e826703e9) (w 0x5744184c2783ba 0x42c0fa4c2993f6 0x2a4c097812900e2 0x7fc0fc80929857)) (q (w 0xd7c1ae81f483ff 0x30be05e82ee985b 0xf2a618c43309fd 0x10a41c683a500da) (w 0x30d626d89ae9867 0x14a61bc23714fd 0x19aa0dcc1b9010e 0x5c00e4c3997b6)))) (q (q (q (w 0x2a4a61dc0110036 0x1cc04d812f04b6 0x83c3344c3d8886 0x1c263148708987f) (w 0xfdc1eb805f0795 0x2f6c09385930212 0x26a21fbc51f0a1a 0x64414c4c41804e)) (q (w 0x5c60c4c438612 0xcf600b833c9833 0x16b21a9c35303e9 0x2b740fa4c45880e) (w 0x311e10d8add9526 0xa142788225036d 0x31263d4876c844b 0x6da1a9c35706a5))) (q (q (w 0xe2c62443578452 0x312e077877e9893 0x186c5f482f90a25 0x30b43a081f48a27) (w 0x30b45498c388e83 0x178c2fc82b906be 0x181c6054c398be2 0x1fe4626cb590afe)) (q (w 0x16ba627c8051002 0xd5c33a45af8872 0xd2c4924357951e 0x7f434f86950dd2) (w 0x1c32628c957004e 0x8660588c230432 0xa7414d83f118a1 0x1c363f7827d08e6))))))) (q (q (q (q (q (q (w 0x24a628c2db11b9 0xa62049c20303f6 0x1ba40ad809303fe 0x10441a583470a06) (w 0x130c42489250812 0x1b4425787ef04fa 0x7fe24e8c508127 0x4f4101c40317e1)) (q (w 0x278c19484ef09da 0x308c402821909be 0x7fc3fb87e10fda 0x14da09ec2930162) (w 0xe341e541ff85f2 0xde28680368433 0x15a218cc2050631 0x131c5a5440387e2))) (q (q (w 0x299a208c45300fa 0x3ac48244ed8332 0x169429b44ef81d2 0x278e0a98b608ad3) (w 0x9745a5c5a70ba1 0x25aa330ca7f0cc2 0x19f45ac4b87970e 0x314e2c681f498a3)) (q (w 0x14d2074c0e90ed1 0xe8c1e54c5597ba 0x316612886ec98af 0x19c22bac5750aed) (w 0x10f433045778452 0x16041ca851e8cc3 0x316e0c98a248ce3 0x200262ec59509f1)))) (q (q (q (w 0xebc5ee4c5f893a 0x67c1cd851e97bb 0x318e084890498c3 0x319638d86a9183d) (w 0x67c1cd803718c1 0x318601388a6806f 0x25aa074c0eb01d1 0x3ae2628a591536)) (q (w 0x2f9254dc0bb0821 0x288613e80a71442 0x25fa5f2cc650f79 0x1304508497f867e) (w 0x1b5c2bd44cd899a 0x319e2cc8b0a8daf 0x189c4ed85b50d09 0x1d8427f84c508a6))) (q (q (w 0x11c439e89bf1306 0x27aa634c4c508a6 0x13fa4c2ca59130a 0xd7c15c441f883e) (w 0x11c44e084fe98d7 0x2d9e5b3873c9383 0x1fe2348c4b90d21 0xe9462e4c6d8942)) (q (w 0x10341178b2498df 0x1b2c3dd813b0cea 0x25ac1f68751153e 0xa2c229879113c6) (w 0x86209dc34502a6 0x12e426d846f165e 0x26a4013847287db 0x103650d89bf053a))))) (q (q (q (q (w 0xdb23c8cc010f41 0x1e4212bc15904ae 0x130c390479181c2 0x11cc23880031353) (w 0x1b524f1c9bf081a 0x65425d81050d7e 0x37434c83090602 0xa6c14e84710006)) (q (w 0x9f450d89bf081a 0x262082c4531442 0x31744a64699810a 0x2c961c88c5a8d7f) (w 0x1ba2000c0011351 0x1ecc4b549a984a2 0x5644ea82568f67 0x142c0d9863093ab))) (q (q (w 0x1d841568c43083e 0x26fc38386a90cda 0x142e13e87450e7a 0xd5a318c43313a9) (w 0x260c25786750a5e 0x275655283578cda 0x1a4c55286db06ad 0x1d1439e81930e0e)) (q (w 0xd042298473144a 0x64e5c380dd01c6 0xdba1abc50b08e1 0x1b6443b450b82b2) (w 0x114c18483670826 0x12e0258194944b 0x13442cc872b03d5 0x13ec25141eb8806)))) (q (q (q (w 0x6d41d48aae8807 0xf4184813a89a3 0x240c0ae88410277 0x4e2395ca9b1046) (w 0x41e08387130d92 0x5ca09cc4e71879 0x17c45d741738672 0x4ba19cc60718a2)) (q (w 0x2f944f446c985fe 0x2d64507862505fe 0x2f5a5f2c34104fa 0x30061918a9304ce) (w 0x30043f182671799 0x10bc38f42678afe 0x7d238fca3509fe 0xae42fc828d0ad2))) (q (q (w 0x213261ec61b185a 0x3134319843d088a 0x10f662883390fe2 0x26fc4538c41053d) (w 0xdbc38a84459436 0xe5460586628fe3 0x2d32620c6070b16 0x5643024c518972)) (q (w 0x2d7c3da8a448c0b 0x29163f787f9081a 0x316e0c3838d1781 0x260462eca9315f9) (w 0x99c3ab8be49303 0x2f9634f838284cf 0x1faa62ec4df18b9 0x12843fd4c718942)))))) (q (q (q (q (q (w 0x21241ab83d298e7 0x1a7c34a838f0e4e 0x114c59281930d26 0x2e1c06e80e30682) (w 0x1c6638c892486af 0x2ae055810916ad 0x21ea5abc4e71869 0x149261ac17f175e)) (q (w 0x38c26845258316 0x1c1c141852489a3 0x11c2141c7450e7a 0x28b40534c7593be) (w 0x62c5f2828298ef 0x1d14354829b053a 0x2bf42c8428384fa 0xe9458584070eae))) (q (q (w 0x2f963fd87e50fde 0x2bf425a83af17e1 0x164409486670e22 0x50a25ac3290fca) (w 0x163421080ab06aa 0x199c332875709b6 0x2ae0b083290fca 0x14d40d583a5155d)) (q (w 0x10940a045918a6e 0x2b52557c5a90842 0x8fc63cc24114ca 0x319a63dc5ad047a) (w 0x277c0534c678082 0x2abc63d49df8176 0xd413585d498f7 0x143c352851d078e)))) (q (q (q (w 0x31f633d85ff0afe 0x12e43dd87d90ccd 0x1f664b58747153e 0x9a431a88f90419) (w 0x97e1bc88bf04be 0xd2134c2ff053d 0x2b7c352851d064e 0xd343d948f98afe)) (q (w 0xebc2d184f898ff 0x153c3ab88011903 0x2f72641c7f9096a 0x320c56a8b5f18fa) (w 0x1fec3f0816106f2 0x6ac0d88337069a 0x1f9c22985330f66 0x2c416387eb05ba))) (q (q (w 0x17fc16f8c230652 0x315a56ac67b05a6 0x71c21c800b0092 0x139c03a82391002) (w 0x12d4641854f0eae 0xb743f382c70ff2 0xca42ff867b05be 0x18942ee8ad280eb)) (q (w 0x2d7c05583830b2a 0x1fec03a85110a1e 0x19ec16f82c705a6 0x175203ac1610bfe) (w 0x2fd43528b41078e 0x1fe4400857f0fc6 0x2ce403a85450a92 0x35c07080e30fc2))))) (q (q (q (q (w 0x2c4611832915aa 0x11fc23582d308a6 0x1f9416e87e70fde 0xb7c16387eb04fa) (w 0x12e457e40758cf6 0x12042388329074a 0x20043368a2d0fbe 0x153c37986fb13be)) (q (w 0x187c2298bbf031a 0x9f43f282dd0fce 0x19ec16f82c70fd6 0x2aa11cc0750bfe) (w 0x1ed43ef866f0c4a 0x374141840d014e 0x11fc23580d701c6 0x143c13e87ef08a6))) (q (q (w 0x1f842ca87fb0ff2 0x1f7a055c7eb1312 0x1d1c3ec84c70652 0x1fe45af85950156) (w 0xb1c16987fb0472 0x19ec16f82dd0fce 0xa72055c0750bfe 0x1d141a386a90a4a)) (q (w 0x12e43808471181a 0x200406e8845081a 0x152426887f90a66 0x1d405585450362) (w 0x114c3f387eb04fa 0xb1c3f782dd05a6 0xb7c16987e905be 0x293c0fa407590d2)))) (q (q (q (w 0x8e60e08c3c8157 0x31e225ac4210e81 0x12d42d645dd8382 0x177661685dd096b) (w 0x2672569c51708e5 0x1d603a8ad58c3e 0x1f9a5dfc61518e5 0x15144ec4bdd8942)) (q (w 0x2fd603a861f177e 0x1fe42a488f91001 0xb4c16e82df13b2 0x17ac2f485ff0c3e) (w 0x2fd403a8bbf0cf6 0x12843fe407590d2 0x174a03ac07505bf 0x2cbc5a0867b8b46))) (q (q (w 0x21fc31986350f32 0x2fac19b8bb491f3 0x168c3cc84db0f66 0x1c4419484530b22) (w 0x1ece2d185ca8b23 0x19745dac799165e 0x293c5a0465d89b6 0xd545fac379177f)) (q (w 0x210432e8beb0b0e 0x5bc388859101c2 0x114c4ef88230652 0xb4445c827d10fe) (w 0x178c2f082c511a2 0x315a0b7c9990bce 0x2d1c20b800b00ba 0x139c3cc83af0a6a)))))))) (q (q (q (q (q (q (q (w 0x1d7c618441789b6 0x106c367866d02b6 0x114c5858693095e 0x134c42845918fde) (w 0x6bc2c844d3817a 0x3742c846cf816a 0x1b3c3a3459181c6 0x164413e84530a66)) (q (w 0x134c3cc84070b23 0x208c25c84db09ce 0x114c0c6827d13be 0x21242c846cf80ea) (w 0x1fbc05e8b390fde 0x21f404381f48b23 0x13d403c807707ae 0x42c084810d0f32))) (q (q (w 0x21e43f8129025e 0xe5401a88f91731 0x181c2bf851b0a3a 0x37414144f58a1e) (w 0x131c55487470082 0x4ba43ec0bb014e 0x148428d802d0cae 0x13bc07d839b005b)) (q (w 0x90453240fb8c0e 0x164420380868483 0x21e401847f0162 0x31fa277c45310f9) (w 0x2efc2e9465781c2 0x161c59785a306aa 0x253443f86cf12ba 0x1e6419486571082)))) (q (q (q (w 0x277c41184e709b6 0x1d4229818d04fa 0x38c0d785328d9f 0x21f613e8656835f) (w 0x2c2c1e683d10e31 0xb238cc0bd1672 0xb6303839b0192 0x3264c187610e3d)) (q (w 0x114c237873d137e 0x2d1e11984f88e3f 0x1b3c2f785f9082d 0xca423586650cce) (w 0x277c411871111f2 0xb6c27a8943031a 0x234413e89d90526 0x25342298803058a))) (q (q (w 0x177c0b7441780ea 0x13d44a1818d082e 0x200c16d8293129a 0x13fa0b7c9d900ea) (w 0x19b42c8875f0856 0x6bc43e896b0e8e 0x164220bc45304fa 0x103423780bd14e6)) (q (w 0x9f40d7887d137e 0x13bc20b80dd08a6 0x281c39244178fde 0x13fc21787c70b6e) (w 0x1d843da848109eb 0x6bc3f784170e92 0x105e2a7845304fa 0x1e640fa83af0a61))))) (q (q (q (q (w 0x16342f486330c6a 0x12e462086690cce 0x13bc4118329082e 0x23c42a786070a1e) (w 0x21fc3f7816f12ba 0xb1446889d9129a 0x21a0b7c0751006 0x114c13e81af09f6)) (q (w 0x21e411887d1082 0x14cc3a881cf1751 0x73e13e845312d6 0x14c628d8c130a41) (w 0x3741418473071a 0x3ec0168087039e 0x143c27784b91046 0x23c42a784170c0e))) (q (q (w 0x19fc1b9837512ba 0x6bc420816702de 0xb14468827d10fa 0x1fbc22982db13b2) (w 0x1d4149894d1006 0x260c3b084f4810f 0x1cf44df80410cda 0x2ec0538aa90e8e)) (q (w 0x181c29840fb88a6 0x3ee26380fa82df 0x2412043c0871339 0x69429041cf80ba) (w 0xb4445c44178736 0x21e03a8803010e 0x173431985a31099 0xd4193826b15be)))) (q (q (q (w 0x15fc28e851b072a 0x1fe440086070a1e 0xd63f385510aa6 0x19d42c385950b99) (w 0x5841bc833706aa 0x260c05387df0652 0x18843ca8793137e 0xde2135c7e508a6)) (q (w 0x29242d2835515de 0x1fdc0b5844915c2 0x273443e87e104d6 0x9ae13881cb0fca) (w 0x100a277c87d0fc1 0x832201c47f08d6 0x76412c8bc1166a 0xa6a0ecc60706f2))) (q (q (w 0x76417f83291846 0x26fc1aa840302d6 0x1e7c3ca87e10d52 0x2734310827d10fa) (w 0x72c3f2807508a6 0x15343fc850f09da 0xa4c01a826b1002 0x1cb20b5c0870ff6)) (q (w 0x114c238841f1672 0x177c2f1853483b3 0x52c1bc86670b82 0x19bc28183370c4a) (w 0x1c9420784090cea 0x12e426184bb0cd2 0x25ac1d2804103b2 0x19b44c189d10902)))))) (q (q (q (q (q (w 0x1e543c9879d137e 0x2242106c4530c42 0x12744964259893a 0x9ac2a8825884d7) (w 0xe545e6884c84d7 0x147428d86331682 0x15fc56f87e30807 0x13d613586070a1e)) (q (w 0x83427a849d10cd 0x836043816b0fde 0x2bbc40d85a51471 0xca4406880b0aa2) (w 0x14c64f980a689eb 0x2244299c5511259 0x174c2e684490afe 0x16de3038bae8b23))) (q (q (w 0x614423855110d6 0x14c42c845c182fe 0x2bbc5a085a509ea 0x114c2e0820d063e) (w 0x178c62a420d810e 0x52c33383790bbe 0x19bc28183370c4a 0x101c20784090cea)) (q (w 0x12e426184bb0e4a 0x25ac1d2804103b2 0x19b44c189d10902 0x1e543c9879d137e) (w 0x2d8a27ac4530c42 0x127449a459195ce 0x17bc2a982588bdf 0x5ac3f784f50d9f)))) (q (q (q (w 0x208227ac087041a 0x14823e3c80d0aa6 0x1e7c1c686a9089e 0x1f1c05d86211466) (w 0x143c27a82ff0652 0x21c10685910c0e 0x100a106c16b05b6 0x181c56f87e30be2)) (q (w 0x14c449744038afe 0xca45a0881d16ea 0x252c2bf8403063e 0x21bc44a853d0aa6) (w 0x21c229820d05b6 0x15443fc416b82d6 0x17043f38403041b 0x1aec2a888ae889f))) (q (q (w 0x154444244f585a2 0x103c60847c7915e 0x113c20184f49037 0x113e0b580870b82) (w 0x1f9c27ac5531001 0x22dc2a9888491f3 0x23e44f9c2d113bf 0x113e0b58087089e)) (q (w 0x28e65a085a50b99 0x1f1c4ef8aef0afe 0x113c18f83251096 0x1fa2227c16b010e) (w 0x72c0b589e505b6 0xb6c3f2444f889e 0x1fec16888b094e7 0x2c520b5c16b089e))))) (q (q (q (q (w 0x101c05883951582 0xb4392840d02de 0x12e426184bb01ba 0x20fc0ec896b1042) (w 0x21f460a85310902 0x114c57d893504fa 0x26fc14985110c76 0x27443c9866d0f2a)) (q (w 0x3062227c6210f3a 0xe542038129021a 0x10340b787250162 0xb425c84c30976) (w 0x203441581d901ba 0x9f443e8c1512d6 0x22444e485310902 0xb141bb844f0aa6))) (q (q (w 0x1644288868108a6 0x1e544df82930cfe 0x1e744e887930cda 0x10408f416f8c42) (w 0x25ac27f809d0172 0x19b44e884710902 0x1e543c9879d137e 0x47e31084c708a6)) (q (w 0x1644287816f13e5 0x154c4a5416f8cfe 0x19645cb444f912a 0x143c0b78327064a) (w 0x164447c8607089e 0x5ac33f80870fde 0x1ffc086820282df 0x101c2078129025e)))) (q (q (q (w 0x12ec38687250162 0x76406e84b90986 0x260c4e8848112d6 0x1f8435489bf0cda) (w 0x1e543c9879d182a 0x2734310887d0f3e 0x5bc0e5845306ee 0x1f7c0438a290c0e)) (q (w 0x1fdc33f880101f6 0x21e3f7816b0d02 0x1fa207dc39b14d9 0x21e0b782cf010e) (w 0x103414d811d013d 0x9f422980bb08e2 0x153439b409f937e 0x5bc16d8086823b))) (q (q (w 0x13fa043c16b06ea 0x100c4a8416b8ec2 0x21d42a88553127a 0x80e16d889682df) (w 0x1d44aa87fd02de 0x154c101416f810e 0x1ff40b7867f12a2 0x5be043807512aa)) (q (w 0x28e2101c5a515c1 0x24f44a8857f0cfe 0xb6c44b85510aa6 0x21d40b7831f15de) (w 0x21c4aa89470ffa 0x100c4a1408780ea 0x21fc2a4854512ba 0x5be03a808713b2))))))) (q (q (q (q (q (q (w 0x19fc4ae854913b1 0x5be043807502de 0x1f9440084030ff1 0x226c201889286eb) (w 0xdde1ba82db108e 0x19fc44d82db1001 0x152c2a3854306ee 0x26720b7c08702de)) (q (w 0xa6c37d8a2d014e 0x114c16288d104fa 0x208c17f80bb1006 0x5bc19288b90652) (w 0x28143ef437780ea 0x164405d8b9a8b23 0xca417f89cd04fa 0x21c1bb854b02de))) (q (q (w 0x164435d87e88b23 0xddc2a5816f064a 0x17c454c4087810e 0x15fc5078adf0972) (w 0x23c44ae416f8c0e 0xae40e080aa86ef 0x90429d40ab8c36 0xa34159840103ea)) (q (w 0x1e6421d8a788483 0x4bc086810900e6 0x170443d45918252 0x28ca340c5530396) (w 0x313235dca090a2e 0x18841c687950d22 0x24ea348c4531466 0x2bba386c9410a8e)))) (q (q (q (w 0x2d02410c5cd0b4a 0x168c4d7482b8fc6 0xfe456f85cd0c66 0x2e5c28d820f040e) (w 0x181c2bf850f0a3a 0x152c46f88e711c2 0xfe60e585510aa6 0x1ab402cc0590125)) (q (w 0x2744349869503b2 0x1abc4df866d1306 0x1e7460a8c170d52 0x18843cf87950f26) (w 0x2f405a849d11ba 0x238c46a84530176 0x228c43e87ed07f2 0x24e03a808711d2))) (q (q (w 0x237c2a1883f8d76 0x18843ca89bf02de 0x1d447488a308a6 0x16420f4875810e) (w 0x1a4c34a872d0d5a 0x2f405a8c17027a 0x1aa42298c1510fa 0x260c336879f0d5e)) (q (w 0x18843ce89d10f26 0x28cc62d8a0880b3 0x1aa404f80590d5b 0x1e7c3ca879d182a) (w 0x237c31088e10c0e 0x21d4473854d0a8e 0x238c46a863b08a6 0x23a41fc88891146))))) (q (q (q (q (w 0xfe44e6808700ea 0x1abe043807511d2 0x23a42a1883f1145 0xfe44e6808700ea) (w 0x20fe043807511d2 0x2f7c4248ab51899 0x30045ab89bf0cda 0x1e543c98093182e)) (q (w 0x14c431086911026 0x238c46a845313ce 0xfe444488a310a6 0x1fb4357807511d2) (w 0x21c41f88df0afe 0x1d447483f9139a 0x16414d4093810e 0x1e7460a86a9013e))) (q (q (w 0x9f4310879f0f2a 0x23a447188d508a6 0x239c2a389cd1112 0xfe4451863b0126) (w 0x1abc17f807511d2 0x2a32049c087107e 0x10e433d409f872a 0x24c2a889e48a63)) (q (w 0x19ee043807511d2 0x1694348c4390b95 0x1f8c31981f5135e 0x1abe2bf885315be) (w 0x172c2e683bd168d 0xe543578a7f0b4a 0x238428788730a36 0x15fc30588530a96)))) (q (q (q (w 0x28541e48c268d5f 0xc8412e85cd0baa 0x14742f88adf14fe 0x1abc444819d12b6) (w 0x214c33d88df0afe 0x182c03a808711d2 0x16a429b43c98126 0x18d44d781f50026)) (q (w 0x19ee42985e90c66 0x279241fc4b916f1 0x24c1e488e70aa6 0x24e03a808711d2) (w 0x154435d811f00b1 0x238c46a89cd0a86 0x23a42a888891146 0x18ec2a688e717da))) (q (q (w 0x21c049807511d2 0x1043ac87fe80b3 0x12044b584b90986 0xe34198846f11ea) (w 0x2e5c4df866d1306 0x1e543c988130a36 0x2384310811f0a1e 0x235422981cb0a96)) (q (w 0x181c03a88e911c6 0x21c02c88df0afe 0x107a1e4c09317da 0x1d84240896b0082) (w 0x11bc39e89bf0cda 0xef45f1475988a6 0xc8c2d2825d0b9e 0x131c33588131526)))))) (q (q (q (q (q (w 0x1c7433d87590972 0x146c3b7838d072a 0x149c287855709da 0x15fc5f6860710a6) (w 0x222404985b111be 0x30cc27f4323810e 0x14a43ff84b908de 0x19b44c189d10902)) (q (w 0x1e543c9879d137e 0x18840498bed08a6 0x15fc303807511d2 0xc8c470888911be) (w 0x19ee04380590792 0x305c4ad88491569 0xa645bf8963030e 0x1e4c35489bf0cda))) (q (q (w 0x9f4310879f0f2a 0x237c47188d508a6 0x19ec17f832311c2 0x1645f683c90fda) (w 0x1d447480931146 0xc8e1e489cd010e 0x4f643e813d0d59 0xf2615c80d71345)) (q (w 0xedc11f8753051e 0x2fdc289861b074a 0x4f445e8abb17d2 0x238407d868d09f6) (w 0x239c2a988890a8e 0x237c303832311d2 0x21c31d88a300b2 0x2bca02cc09300ea)))) (q (q (q (w 0xbc24085e90c4a 0x26fc33689831852 0x1e4c40986eb0162 0x47c51987ed0f2a) (w 0x235422989890c42 0x146c1c6809317da 0x143c2a988e70afe 0x154446f854b11c2)) (q (w 0x182c03a808711d2 0xafc3f6407580b2 0x1640438075117a 0x1d44f2805880eb) (w 0x1d625082e280b3 0x2402043c9250901 0x16942d181f50eae 0x17c442a40938fca))) (q (q (w 0x47e33486650eae 0x193c3cc83af15f9 0x2ed209ec87f0c66 0x1c62171c66909b6) (w 0x106c1a280b501be 0x29c43f08b4d16c2 0x320415b82b50156 0x17e433384b90eae)) (q (w 0x114c04986110be2 0x1f943fe87ef0a4e 0x1fdc02c8a9b0fbe 0x47a049c4a10936) (w 0x2a6c3ef80930b0e 0x126c03a87e90fee 0x24e02c83650942 0x18d408fc4db0ccd))))) (q (q (q (w 0x16942d181f50f32 0x4f2191ca1f10fe 0x214420413d8bd2 0xe8c38d806114ea) (w 0x1a41f683cb0e8a 0xebc122823304ee 0x2cbc3cc85d31902 0xc8c09e866709b6)) (q (w 0x287c1b2846b0b0e 0x2a6c4118a1f05c6 0x200c4ce805908a6 0x1eca030c0931172) (w 0x30b405540938872 0xb8e2c381f4827b 0x17c431a8b1d0cd2 0x255c37643238cce))) (q (q (w 0x2a9414c8c43035a 0x2a7c38386a90f76 0x31d438c84810ea2 0xd040c684d30d36) (w 0x374229827d035e 0x31b44a144d3970e 0x1efa030c0610c9f 0x914131871b0a16)) (q (w 0xf042408abf0ea2 0x16940e084f9074a 0x1fa454d87df1526 0x128403a899d0fca) (w 0xbfc02c836508a6 0xa17 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17614299425298978950484433854215503879),(3,28317776298909169624835092882556359134184931999748),(4,1805979735667294212),(8,119860593524869),(9,1040433780048076967),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(20,515044718053547161499015979150),(22,5213205735017699649397080919842949),(23,462826060919042155833056520739263953412178),(26,633901773195470381792869154937),(27,76171182104294251924881541),(30,436884902009806879),(37,262473513614020486333089488900),(38,96716463925149483609071637),(42,77380587633871625771253917),(44,139094060081216),(48,2854839791713586255993224908490230729408176213),(49,7674638256169058181253),(58,1121501872546807976),(62,1585320400853147677),(63,4665484110048072876624641868832904),(67,8276169007846964242153174976708670),(70,1441187618913255455),(71,113260906135695),(72,4612235510912603389981),(73,1153054011597578447),(79,1139544861513105613),(81,4612122915425703477313),(83,12544222866021097578525),(85,340320752233440098372717451361705985810582),(87,968373436358566035),(95,19949194611138482535448580),(100,566298482243898757305806982752839318093868),(116,6715330999293802741814),(117,4612122915425703395350),(120,12544276913065118244884),(124,125354527039529),(125,1099005318040723589),(130,38091501592240599280787141565140540733572335697926),(131,53340993193225926732863732435355058190),(136,9224371956933029240979),(138,96718529974004235548991509),(141,7896165820435117408342),(142,8412372896833290051697),(143,77380587633871626173907101),(146,37782916796576829731733536),(149,549492487027671072),(155,262463237744553761983627837444),(156,5131957236223072967631589717713032),(157,2150175604651971249095767331430422),(158,41543060570417834259477853543242899606),(160,549703412597448901392638066830),(166,544971292596756509),(180,76473450290566916352499857),(181,228704928890960),(183,841876607301651917912513618002),(185,14905446628856175190060),(186,1720563081526566934),(187,544968543817842724),(188,1540278906819698695),(189,1540298698364952655),(190,945892588104166460805685567520),(199,119989023840511190087385094),(201,16783268226890441443448524921289113620),(202,10773348923201055662084),(203,207262103035942),(211,810742502202318980),(212,125355601207437),(215,3210102794234831904775),(219,10847144907794660253702),(220,59848285192545700758487175),(227,819750800968704134),(228,1035923583082487942),(230,1072075721353374567144484126761),(231,9150274191576469110904),(233,123615875086332472095555588),(235,100067437764742),(236,479174404017772996039425965158122784202758),(240,1071983720276615343),(241,1806001728584532012),(245,34894734391302860137297692217898057938496884408348),(248,210015110160455),(249,1711436585126027349),(250,102266259734690),(255,74357793383910846921818278),(257,9445818460258180661423),(262,125354527105065),(265,1085498366040055973),(268,114362497957957),(271,1720545485649223727),(272,214020291209609472131673714381322180278170208276889604),(273,25635987503),(274,767611684168205080125381959686),(275,1396146124410445839),(277,67101249760377172994998414),(280,128452426897000134244352014),(284,596756921153932592817575813270),(288,22473163717685545075670978005152165714023509385366),(289,8892371075658985758865),(294,14905446628855839596585),(299,11806425167262682431505),(300,92369245175848),(303,348491185511909907976733763917101919371409),(306,869296994543542434),(307,12857055419917808144212925155711660781546344126566582316056582),(308,1387212592636002324),(309,1026913084285853792),(321,3802421353022731113800506731092599344665346054),(322,1396163716931960851),(325,436899197338763296),(328,227053513662486),(364,16710549556),(367,2039915),(369,9335137999111840972962),(375,1992383480595245744132),(376,126035017979635242799349786),(380,131957435981998),(396,269902967459890680502558244892),(397,307041168638452088749129302044),(398,307041168527758110209454997532),(401,42540427923887284501313768214396068002),(406,9445872508950931742893),(410,9298023808193998979227),(412,9335137994716412084388),(414,981897982156128310),(420,25636069407),(425,869299743725289634),(426,869299742987010207),(427,1182076985717013314641638093337423558260097044),(429,98964100251700),(432,14020088499304699273269),(433,105565935476894),(442,77380587377135656591294564),(443,1117024664285020201),(445,80273342496835),(449,224307217989731),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(457,30225949706249592599789572),(465,1026937276964839556),(469,1468229558850871302),(474,8043748802220791185540),(477,614091105162341733291238031496),(482,3579082717203660242976),(484,4989943235028163404719075262898246),(489,15053020595190753755202),(491,923326993851793540),(493,1540278906819895315),(494,932334193106534532),(496,4612149924926826389545),(497,986377388634980484),(498,2535576054278599099717986134999084),(499,119860593524899),(502,462826060878477343879677018938273056858194),(507,188590712333277188279100729114852752746953587117162628),(508,77380587372627656836644905),(510,114362363740231),(512,130857387319462),(513,77380587593330981445533858),(518,69288037731723697135179020372218626054),(520,3579060210200840740884),(521,1842030525603495980),(523,1099004218327867525),(525,3579082729299630407712),(527,7140255030003477060620525169688582),(538,277332120402534599665211949072),(539,1720410795877490721),(542,42540427911503350046291045257693175964),(546,69288037731723697135210547218877661190),(547,72845344589573134576918664),(549,1720502064537452606),(551,1080990365681393766),(558,8117535783463230546077),(561,1139531116677685405),(564,981902380739747986),(573,604181540181999570305777287332),(591,14131746239366994255894),(596,15495814511654205014042),(597,188570405363734),(599,188022327517254),(600,19647332235247982129479712),(602,39881687822581397934357584650968473750),(607,1585320401255530525),(614,2535563671855448907461402672087084),(616,3800421137435417001991),(617,1182078347511297837717867734062236950499598377),(629,5192923329947888899567644306800796),(630,1139536614974136489),(631,5829855722270039138357),(632,1396163717401862163),(634,131951596871721),(635,123160269340830),(636,130857387475110),(643,144296340892049234050952912657769606340614),(645,42041886283446195121834498645320982613),(646,138554573168781),(649,8855477612800871088297),(655,129757741613220),(658,51509734935509093791522631834990166022),(664,1153054011261837488),(665,1026943868463743017),(668,14021056788617746849869),(670,126459139006505),(671,8781690634858913120422),(687,14094852772111974023247),(692,9076883578784056729766),(693,563016479982395452),(694,4501514517373711433798),(695,11363649245956354228265),(698,2535581007852476998544656895000622),(699,1720442132025958439),(701,13429734148748914294828),(702,13429788191944442880044),(712,41210530464963848838551576559135891576),(713,1135039063399170220),(718,210014909030479),(720,13503521126143398363182),(725,131957436235982),(726,131957436039342),(727,1085498917272559790),(731,1139543212245663908),(732,279803768539737910165746728992),(736,1139543208151507065),(750,186345845929855624964864008767669078420137214521614486),(759,131951663906912),(770,1585329197751476241),(776,1121527164602957921),(792,508960088569397265),(796,138555311210682),(803,1711436585126035516),(804,14020088505352482988085),(807,15301804132),(811,391859900516810783),(814,42540427928839346889910193522115584120),(816,42540427911502140972838929594485907618),(820,1153060608667254972),(822,3383639),(824,132506520756388),(832,139099160649769),(833,1387177408666705956),(834,37783433354950489835978772),(837,562996686222671901),(839,1751936540138848260),(840,1153054011731837135),(841,1769950938648330244),(842,1787965337157812228),(843,4612100396326377136148),(844,62871780364728738858016904),(845,1823994134176776196),(846,3318039),(847,1842008532686258180),(848,7748447747163028619411),(849,15385147558008749203476),(850,1121526064957112516),(851,66526963793952),(852,3547445),(853,414379000178720788),(854,4949479940804625105993391189434388),(855,5192923329040936136307404414910505),(856,1751958533056086060),(857,2251609936497483573855380341899308),(860,51509329287318229683920250671667920900),(861,36573732677505322381123604),(862,3350807),(863,9150476864553676038246),(866,3318043),(867,51177306242105847302383458256748167174),(868,8117288054694178029629),(869,3547423),(871,1080956279814299744),(873,3318049),(875,277331515939669825596911108140),(876,3579078224600491098132),(878,3252519),(880,2810153),(881,3547433),(882,1008926177124515936),(883,14499618272979467206722),(884,1783483730447679532),(886,1819512527466643500),(887,3800421130839018364969),(888,14942340130748496445506),(890,72845455256526777146785932),(891,13909259409475521249300),(894,51177427936563469212387987541813526534),(895,3383607),(897,3137847),(899,3547447),(900,15385147558010829815834),(901,208915598762076),(902,1080990369707925604),(904,1139543210634780829),(907,9335178535360133562461),(909,3547457),(910,3187015),(911,18777495616068099907162435118158037036),(912,262473514794756239832709087236),(913,33853944789819434383802372),(914,262474119257666047147430658054),(916,3318087),(917,337586861802491934195857145817181414924310),(919,210015110439015),(920,80273342496875),(921,14610298737421724516418),(922,756685010740740136),(923,1026900988382969956),(924,954843394345042004),(925,72539681652918763341316112),(927,2793793),(928,4503148070659668846165739286274198),(929,209463475404832),(931,414379000178327572),(933,37782695435645196773670965),(935,9076897086833086128283),(937,864771401797632064),(938,1134987379439861884),(939,1139532215585317016),(941,1080944183911415920),(942,963850593599782998),(945,2891897),(947,1878069772278399068),(948,819735405523927094),(950,1035908187637710950),(956,56494461720635688689786308427396980797),(957,2271904730338006202848682145497134),(958,3006791),(959,83572682702980),(962,3481969),(963,1008886589873487968),(964,1860053722890649650),(965,810728206269186100),(966,657604719426961424),(967,11806208974137992675345),(968,3210116310531607773215),(971,563017031751532604),(972,1117012568181407864),(976,11437373174605322534943),(977,1040455772025577638),(979,75566940623001156706558099),(980,1040455772025577641),(984,3137877),(985,9445818463007362646223),(992,725163654659670032),(994,12544348973408069525524),(995,1026919682362253364),(999,562997785868541983),(1002,1035953268285448208),(1003,4464566959640202780692),(1004,5192923329946117498657483205558292),(1006,8154420226473410658320),(1009,9445872508951535780027),(1015,67),(1016,1115152969557210032933933118475665126310690822),(1023,115461750924706449433526382),(1028,1878069770868924493),(1034,1396163716932083743),(1037,274853518949503037197898629126),(1039,17613609726801645310645872814238875652),(1040,5192923329041194566371423450169506),(1043,495449289687171103),(1045,633901773564567400001813487778),(1049,711649014467035166),(1052,15100739668),(1054,1711436585125765173),(1055,995362043807285316),(1058,76473745654667421699965096),(1060,123314344747336099095494722),(1062,981897982156251301),(1064,11363649242107861958661),(1067,1080989267109290038),(1068,131956831363173),(1069,391859900986613782),(1070,1153060607526084765),(1072,11363649242107862130708),(1074,1860034478551121942),(1076,16711680064),(1078,1711473419906539573),(1080,127008962699430),(1081,1139536614974202029),(1083,1010265461698437987236273733664),(1084,1026940575633997924),(1086,391859900516835359),(1088,3791296842547965798877896812522907600360095748),(1093,262468981064678267941168398340),(1100,2150175606465360032561454028734468),(1107,15384967400829514850324),(1114,9076838540037124972679),(1119,869296994543485073),(1126,227056332455986),(1131,123314603042287727034376258),(1138,11363487112520941248532),(1142,11806425149670160670752),(1143,8449559153044570308740),(1147,1585320401255964704),(1148,131952670867577),(1149,14610321264214611951655),(1150,3579082728198776291348),(1152,9445872510600199241915),(1154,1116972980930379896),(1156,210014103330847),(1162,887275652884635668),(1170,123324527390587836625862718),(1177,262474118076930293647676858374),(1183,1819512527936544812),(1188,25636069431),(1193,77380144655278989489995921),(1195,25636085819),(1197,1139543212245418148),(1202,1080990366620917814),(1203,25636610110),(1204,210015109963807),(1205,188022327517206),(1206,6383316631413488566420),(1207,15385147574503101579341),(1208,25636266046),(1209,3416445),(1210,74357940935341591244529842),(1211,4612235516962065317968),(1212,563009333559468064),(1213,188022327238678),(1214,1396149973036736534),(1215,3210116310531607797791),(1216,348491185552484634634762389217829207687325),(1217,3383679),(1218,563000535318757431),(1219,563003283896442909),(1220,47834460512287),(1221,84120693112872),(1222,8744711522236567945300),(1223,66526963695648),(1224,10268639316),(1225,16711352404),(1226,10201530452),(1227,983124),(1228,136349710483552),(1229,10268639328),(1230,983136),(1231,12080283700),(1232,3137657),(1233,544983389372465174),(1234,125909249728676),(1235,945823066384076886364528320556),(1236,119687825583426245176467502),(1237,3449175),(1238,23690428526),(1239,981897982156210240),(1240,99516070953000),(1241,27716960318),(1242,123155570753620),(1243,10268442708),(1244,3121461),(1245,14429651028),(1246,27716960366),(1247,3416405),(1248,3579082728200118861844),(1249,1139543212245663940),(1250,105563384610880),(1251,3448953),(1253,100616656584768),(1254,4295409704),(1255,15385147574503235821645),(1256,3514721),(1257,14020088513049064480837),(1258,562197983701470857864068657603060502429702),(1259,1531305793096949828),(1261,25636610158),(1262,3449173),(1263,1080962877890699316),(1264,215421516141055859897210675204),(1265,38091568498561244912161653757231522440353801207814),(1266,12147228712),(1268,210014908719159),(1269,210015110045751),(1270,3137857),(1271,3407993),(1272,767606847874518221259964399634),(1274,2629753),(1275,544971293200875552),(1276,495431697299800096),(1277,869283249036443676),(1278,19949268407121976427069444),(1279,2629943),(1280,57429843203460139597349006),(1281,98966315139124),(1283,25636487259),(1284,544965795038658580),(1285,1387138925356941332),(1286,25636487219),(1287,9445872508951536042172),(1288,262470492037476332793191841836),(1289,139104663568436),(1291,210014305050686),(1292,84116263829544),(1293,3416373),(1294,92919001186358),(1295,9445872508949925167261),(1296,29319587441478195374104605),(1297,25692699239112873404039188),(1298,263407994123709836569767681845810372099719854280785940),(1299,10268639318),(1300,131956697399417),(1301,1135026966690889852),(1302,3514709),(1303,1134990675491397717),(1304,3449209),(1305,544983389372448788),(1306,25636331582),(1307,25636094003),(1309,1099004218326949925),(1310,1531270607113969684),(1311,131407076188334),(1312,131951596871783),(1313,1153060608667254963),(1314,22747195173940903356999795964908187138841643204614),(1315,14094699615087745073172),(1316,9445872508950126370985),(1317,1720563079982858262),(1318,2398346975799809458208),(1319,75564874335441879278280861),(1320,4612100385330925142045),(1321,2398346975800010735636),(1322,1711436584387518493),(1323,74357940935342691024781490),(1324,208915598639164),(1325,1441240395807162416),(1326,208915598770236),(1327,1396151622304153638),(1328,3121473),(1329,1008928926440472731),(1330,554661822473859659052858130574),(1331,1139536614974136484),(1332,74357940935341590908985522),(1333,11437229051169969717255),(1335,1387154318989631508),(1336,711652310518341665),(1337,12953395363),(1338,1441205211434975263),(1339,549473243091058726),(1341,114860497212369227316109332),(1342,76171329727819428086251716),(1343,1139514621721690274),(1344,1878069772278267964),(1345,1589839396126556220),(1346,1387141674270367780),(1347,77380587570812985120686244),(1348,15385147558010427047996),(1349,229256563884124),(1351,1396149973036736550),(1352,62871706505693199774892168),(1353,1139514621251829917),(1354,75566866777478066511241399),(1355,210562987032656),(1357,3579060210200840937501),(1358,208915598770268),(1359,3514711),(1360,1031448573777313925),(1361,1531332180906229780),(1362,1396151622304178214),(1363,15385021453372368724036),(1365,12544222866021097381908),(1366,25637544061),(1367,591805161882311353947127013526),(1368,846825343151766333608108015703),(1369,68727597662268),(1371,68725181423645),(1372,66497856775239681491239059),(1374,1387176309222187028),(1376,66499000599473590939918484),(1377,11437274089915827929119),(1378,1099004218328064164),(1379,210014908719135),(1380,33551491928950896100589612),(1381,12544348967910376710164),(1382,62870636662092569238446216),(1383,6936696433977169444957),(1384,12544348966810663952413),(1385,12544240880419606929428),(1386,2039904),(1387,1711436585461653596),(1388,8188272750),(1389,1108012517094375535),(1390,5131994375935777747448446611333268),(1391,9445872513900143747260),(1393,127008761372838),(1394,9076838540037124497529),(1396,74357461157846294518423702),(1397,14020088513048594579485),(1398,1099010815599329485),(1399,1139516821281816738),(1400,1108012517093662791),(1402,1117019159479066665),(1403,1108016365720871110),(1404,1031445275242807444),(1407,77380587498732848476881044),(1408,3129451),(1409,25636094011),(1410,25636118587),(1411,130857387729111),(1412,1085476375001964680),(1413,30830486412040401280090116),(1414,108312969494662),(1415,1022438075987951764),(1416,74356870862035935812698271),(1417,77380144848943668064821359),(1419,193520556679200),(1420,2271899778577775274351287710793772),(1421,15053047628335000698926),(1422,9076883578784056795311),(1423,981902380337037398),(1424,1026938370905522217),(1425,1585335794821242909),(1426,30528513261087326856183813),(1427,1531274456948449348),(1428,9335169515514481582200),(1429,626471413061253001856599474333),(1430,12618969110134936494111),(1431,1117025213370474616),(1432,1117019159478968361),(1433,262470492037476332793527459884),(1435,563003285909766176),(1436,15089819494550180372486),(1437,20871757886),(1438,9335174030109158318237),(1439,9445872508951536083120),(1440,1085473625552068770),(1441,74357461301979076122427542),(1442,9297978721614351212598),(1444,119989097627488584571437060),(1445,77380144848943670346776751),(1446,3579082728200118468628),(1447,563010433071095840),(1448,11437445232199360462895),(1449,14020088513050138124341),(1450,1724945734069534770),(1452,9445872513900143747292),(1453,28723494974),(1454,114856402354971225879183420),(1455,1121527164602982497),(1456,3579082729299630096406),(1458,210564866080828),(1459,187472571703318),(1460,252559716987521837668862312452),(1461,23019241534),(1462,1585320400517603359),(1463,1099008066954502308),(1464,1121526065091354820),(1465,210014909112399),(1467,68727597809726),(1468,544986138151632964),(1469,2547833),(1470,75566940623003906559590578),(1471,1387141674270367764),(1472,1396151622304178198),(1473,9003042556543770403012),(1474,15385147561308760498229),(1475,391859901187940374),(1476,98967322140813),(1477,1535760461839351828),(1478,3375225),(1479,1108016365720846543),(1480,11363577188362316300317),(1481,138549807513654),(1482,9445872506202152771741),(1483,73753182891143742128226472),(1486,127008962683044),(1487,129757741752484),(1488,227054990303302),(1489,1585320401322909727),(1490,11806353092076256960529),(1491,15385134050509878386741),(1493,11806353092075787255839),(1494,131957436178606),(1496,9003074083391570157749),(1497,22951944259),(1499,563016481458937918),(1500,9445818463005819019433),(1501,68727597441079),(1502,544971293066657824),(1504,1099005318040944804),(1505,1441187618913443888),(1506,130857387614374),(1507,15680241429891399680048),(1508,62871706577752443885592712),(1509,1153054009650970799),(1511,1153054011731607661),(1512,1099008066954502340),(1513,1099008066954502357),(1514,129757741613093),(1515,9445818463005751771311),(1516,981901280825409620),(1517,8744747577974843482260),(1518,16711483432),(1519,1540287703248707663),(1520,5192923329041194566386265514852509),(1522,1569464773396072162044971627096448903960537228797844439044),(1523,6247616059698279057990599152410644),(1524,1040457421293019305),(1527,15385147560759206117436),(1528,119860593524888),(1529,14020088513049064284205),(1530,348490686990447881973653780134568473649309),(1532,15385147558008279416877),(1533,13909236889828251287559),(1534,1468229559052197894),(1535,14094852751219776479254),(1537,25637150845),(1538,11437445232199360487465),(1539,102770058298488782395449373),(1540,462799306899207946952516221462738133770261),(1541,1130537662728151236),(1542,11437445230550093045801),(1543,14094699641476494041108),(1546,13909236889828251312135),(1547,1012748896604056054748563283989),(1548,981897982156013608),(1549,114859316620739711664037924),(1550,32040297805993102333558828),(1551,3568538476257635046128936893837132156448686086),(1552,14905446628856040955950),(1553,810733705034899477),(1554,1040457421158785193),(1555,72844643581776435227148424),(1557,5131994375935408803559223275454609),(1558,860288145685758111),(1559,25691666153878105062809606),(1562,9335151505515360837744),(1563,9335128965523971645602),(1564,2821379143184480994498338360671455288979800212),(1565,981897982155915292),(1566,596756921153919078720158818454),(1567,9445872506202152607909),(1568,1153060608197492941),(1569,11363649248705133297709),(1570,131957435777103),(1571,5131994375330945893751908688101423),(1572,59848580340443732211957862),(1573,6752224486891466047620),(1575,77379369905517797554651236),(1576,8153897776478224121876),(1577,9335119980315284979874),(1580,122105677222655503525879854),(1582,348491185552484634634762411735827680084125),(1583,16107970672),(1584,126033652911562739270451205),(1585,74959267587872811111186552),(1586,589385676195812714953657517110199597547526),(1587,279808000333445830982519373828),(1588,4612194978517433884692),(1589,74355690216367624021074070),(1590,16711975012),(1591,127004733988935),(1592,16711598134),(1593,16711991398),(1594,27808430166953311500271636),(1595,15827743311141397766173),(1597,2776769488004678859783172738110863125922439318),(1600,132506654990502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675589,get4 s2675589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a4c19880ed0471 0x2a6c01e88231082 0x8e643f82ff00b2 0x2b3233dc9991005) (w 0x1a422686eb84c6 0xd0425881590fb6 0x2344549815d04fa 0xf411c88231082)) (q (w 0x634401867b1536 0x164285887f1172 0x186030864f05fe 0xacc0fa86350155) (w 0x3b46168c3d0382 0x16f42d28b2a8157 0xf74037808a8567 0x1e640e283af084e))) (q (q (w 0xbdc08781130572 0x186c43f81f5051a 0x7c088890480df 0x13e434d8799076e) (w 0x86c0e086ed1902 0x192c2e3858500de 0x1be33b890312aa 0x19ac59585f11639)) (q (w 0x1bc097408b8c36 0xacc04580ff0252 0x35c06f80db0972 0x4ec184830111fa) (w 0x13dc1a2803d02a6 0x11fc07e80ab1082 0x208c43f890312aa 0x19f449b88031536)))) (q (q (q (w 0x41a037c67700b2 0x1b0c4138a75045e 0x1a6c004824d0dda 0xc24180828b01be) (w 0xd1401e81530276 0x2605a80bd1536 0x1bc00480ab1081 0x208c43f890312aa)) (q (w 0x19f449b88031536 0x1e62037c67700b2 0x4a4097810d00f2 0x3142055cb290117) (w 0x82c3ed812f02b2 0x10e42d185cf04da 0x3fe2c3815d0156 0x29d423983910441))) (q (q (w 0x1ed438d86cb137e 0x19ac3128ac70f7a 0xc0406f80db0972 0x54c09d828b11fa) (w 0x3fc4208345007a 0x208c481895508a6 0x161c0fb80591536 0x2d840208b0a81b7)) (q (w 0x4bc0ac84b90836 0x173c136820b0fb6 0x2ac20384390b46 0x2d4004884102ba) (w 0x149c22980db017a 0x2a6c411890312aa 0x3f42c380591006 0x19f449b880300de))))) (q (q (q (q (w 0x21a037c6771286 0x1a7c379866d1306 0x9f42298b25053a 0x21e1a0885b01ba) (w 0x1960848065039d 0x22e41b2806f05c9 0x1be030867700b2 0x200c037823905c9)) (q (w 0x19dc33e88b9126e 0x18602c836500c2 0x17942f08113096d 0x36e2d18b8e80df) (w 0x1bc17e835d09ed 0x19a42c381f50226 0x208c50f865d0f32 0x16423f84fb1536))) (q (q (w 0x21fc50985e70bc2 0x178c58e80db0bfe 0x127440140df8bbe 0x37e06f899c81ff) (w 0x21c3cc80b11581 0x12e42618a1f02ba 0x2a6c26981af1046 0x21f44208803133a)) (q (w 0x114c06f88d104fa 0x16448189550a4e 0x17fc06d8a13031a 0x173206fc5df0bc6) (w 0x16942b481078466 0x19ec54d88231526 0x177c02c80df0cbe 0x17fc509887f0bc6)))) (q (q (q (w 0x4f407e808a81bf 0x22e43f80ed02ba 0x1f6c034816d1791 0x16542e2882704a6) (w 0x1a40b68a9081fb 0x14dc2e7808f04ee 0x1bc597879901fa 0x36c43f836503ea)) (q (w 0x1be42085df0bc6 0x1f6c1f1816d00c5 0x209c3cc82530222 0x16542e185c501fa) (w 0x1eec523408f90fe 0x12043a88a9f0d52 0x7140478535074a 0x35c03783630572))) (q (q (w 0x13dc1a280090276 0x11fc58e808b1082 0x179c2f0836508a6 0x36c0c6890312aa) (w 0x2a6c41185df0bc6 0xb944a189371006 0x19f432986550ca2 0x17fc509894301be)) (q (w 0x18602c836500c2 0x172a037c5450ff5 0x8f4083408b8b4e 0x31b4250806e811f) (w 0x3f624e87f881bf 0x28da083c06101bd 0xd04526836b13da 0x41c5988942821f)))))) (q (q (q (q (q (w 0x81c2ea406180c2 0x2e5c28e83c7020f 0x108413687408223 0x172c2ea87bf0b4e) (w 0x52c0ac8a710eae 0x1f7c06b84290fca 0x2a6c4b584ff0a02 0xb3433b857f00b2)) (q (w 0x26fc3b0873d0cda 0x211425c845308e2 0x44608886a48227 0x44e03081131339) (w 0x172c56f85a71525 0x1d5c08884390be2 0xb340898c230fca 0x181c33b88450afe))) (q (q (w 0x1641b2807500c2 0x44e2298b4c8223 0x44409dca030fd1 0x2e5c083851c8223) (w 0x199426d85f1165e 0x41e2bf86070cd2 0x30b415c80ed05d5 0x23c42085eb0bf2)) (q (w 0xcc4549803d172e 0x2a6c411810705fe 0x15fc303805906ca 0x1472047c8b910fe) (w 0xbaa09ecb97040e 0x3b415c416d9336 0xd94047816c839f 0x23e030811100b2)))) (q (q (q (w 0x136c597808b0f31 0x2e5c2f88b5909ce 0x181c08383311526 0x2672045c87f0afe) (w 0x234404588231442 0x18402c8453011e 0x19aa045c1111172 0xbf2047c63309b6)) (q (w 0x48c2fc81f5185a 0x25409e826304da 0x210404280690132 0x5640a988030fb6) (w 0x139c5a687990296 0x24dc43f84b90c9a 0x15fc0478b2f0cfa 0x26f439e41078c0e))) (q (q (w 0xe3410984730b2a 0x18945cb851b0a3a 0x2cbc083866b0be2 0x41e2bf8607011e) (w 0x28042e7810d165d 0x4f6119823b047a 0x30b440180ed0572 0x2e5c42085eb0bf2)) (q (w 0xbfc1988a93007a 0x15fc3038453020e 0x16454d882310fe 0x41e45c867d126e) (w 0xe1415a805d00a5 0x10942108109028e 0x2ac109896d083a 0x2e5c28d851d005a))))) (q (q (q (q (w 0x2cbc0ae80ed10fe 0x2ae303857f011e 0x7d42d382330b9d 0x42661682b9149e) (w 0x1441778b6707d9 0x114c0e4803900ba 0x1ec41f6405d9006 0x5b62ca8a3f0cea)) (q (w 0x1f6c017873f1749 0x173c109826d0a3e 0x194115402f8afe 0xbc212842102da) (w 0x79402e82b9066e 0x19ac27387990212 0x17ac2f885f90a1e 0x114c0478b2f0156))) (q (q (w 0xaa443f857f0c0e 0x57407680bd0162 0x210454d88231006 0x19f449b81070012) (w 0x1644aa89031172 0x17ac09e8c38805f 0xcc45498b97185a 0x3b40ae802f0cb6)) (q (w 0x2c400488031082 0x25542bf8607020e 0x2a6c411887f1206 0x22e433e893700b2) (w 0xbe0d58c6e8013 0x444045800905c9 0x2602c836500c2 0x2402ecbdd1139)))) (q (q (q (w 0x16540d584f88013 0x28dc33a83a514be 0x1c1c33689830902 0x1861a087450e7a) (w 0x1bf2032cc2d028d 0x17c45cb408b91ca 0x260c21b8b4c8157 0x41e22984710e7a)) (q (w 0x2002084c4a117e1 0x31b42a781118942 0xa7c0838c74827b 0x114c23887450d52) (w 0x72621d809482db 0x2ba209ec0090279 0x1044b54207985a 0x10435486fc8417))) (q (q (w 0x1aac3a387450312 0x886229847102da 0x90209ec13d17b9 0x140a115cc2d0bf2) (w 0x3082117ca11085a 0x145c04342398d36 0x86c5084087879a 0x1c5211dc1f5080e)) (q (w 0x1fc41b7837d114e 0x9de31a8c528483 0x278c238800108e5 0x15c42dd4001937e) (w 0x62c02089fc8567 0xbde3f7816d0d56 0x18d42c6823b17e1 0x310433386690c66))))))) (q (q (q (q (q (q (w 0x1ff425c84c30976 0xd9c064423b8fca 0x11c45a6873d137e 0xbfc18483010476) (w 0x1ff43f7805908a6 0x3941d4856c8193 0x21240e086bd0ff6 0x7d461684070572)) (q (w 0x18cc31a858d17e2 0x199c33485f50c4a 0x35c17b84b91882 0x1ff415487ef08a6) (w 0x32401e87e10fca 0x2d7c3fd40e580b2 0x1f6217bc5950b2e 0x1e0c2dd40e581ca))) (q (q (w 0x906120844509fa 0x1e141b784fd0b75 0xd763a8874d0e36 0x114c12080410902) (w 0x2ac33142418fde 0x9041ae84828157 0x88425c80ab0ae2 0x39454983310436)) (q (w 0x9543f7851108a6 0x2a6c3ef87e50ffa 0x198a072c0c900b2 0x189425c84fd0566) (w 0x1c54337847106de 0x286c4c18785145a 0xa6c37986f90df6 0x32417b80e50502)))) (q (q (q (w 0x17fc22986170942 0x1fea064c05904aa 0x14944fe40e58a92 0x1040a98707119a) (w 0x41c3a2873d0316 0x5b43558b4d0e8e 0xc0433384b908e2 0x1fbc02c845305fe)) (q (w 0x39625080e4820f 0xd9408880c900e9 0x41a064cbdd00b2 0x1ed41b489e90c4a) (w 0x38c06e840d0e2a 0x114c13e8341170e 0x2672083c7ef00b2 0x326004813d0192))) (q (q (w 0x1a6c241893f16d5 0x2d405e8453185e 0x1b840e842418fde 0xfc01d84810503) (w 0xd9c5ad403b8082 0xec2418b61153e 0xbdc11d88270482 0x114c15484a10ffa)) (q (w 0xbfc12a87ef0bfe 0x1641808309052e 0xace41382408477 0x1641b2823b00e9) (w 0x8ee506829880eb 0x1d4454f86a90f76 0x30bc12084830312 0x1772198c03d08a6))))) (q (q (q (q (w 0x1d44533871b14b6 0x10401d8481030e 0x143c27d847f01ae 0x312c2ee435d96be) (w 0x61c2908a670736 0x19bc0a585d90532 0x1c6c35487bb06de 0xd742418751153e)) (q (w 0x15243fd850f16be 0xbdc3f083310072 0x128461187fd0fca 0x17fc229847f0552) (w 0x16401e825509f6 0x19d42cc83aa8073 0x19b44c18c0d0902 0x2ce4389872d0dfe))) (q (q (w 0x9f41a081af06d2 0x95403a803918e2 0x1643f784530222 0x19d43818aa480eb) (w 0xcc6610859b035a 0x285a03ac07517b9 0xa621b1cc0d0e06 0x1d44ce43c78a4a)) (q (w 0x1d609e80090192 0x2f7c2b88b710ff5 0x13f41c685070b76 0x11c4239896b0193) (w 0x1ee44df89ab0f0a 0x27e433a87b50f6e 0x209c3fe851108a6 0x15f45e3443785ee)))) (q (q (q (w 0x2d343ba88d70eca 0x1ac42098a250db2 0x18ec229834306ce 0x16418083090fde) (w 0x26ac1058480888b 0x114c33a84370f6e 0x3241b7420b85ee 0x28b438a896b08e6)) (q (w 0x1bec50d866d0f0a 0x114c04586f30df2 0xd0c11082f7104e 0x14443fe82550416) (w 0x1eec607408b8fde 0x120c3a88a9f0d52 0x22c2a487fb06ba 0x209c3f0820b088a))) (q (q (w 0x1ff43f287df05ee 0x95454d84530942 0x22e02c85110222 0x3a4064cc7b16bd) (w 0x22e0458c708417 0x1664209884908e1 0xc2418081ad0506 0xda45528b010cea)) (q (w 0x103438a87010f6a 0x2e1c0d7836301ba 0x954045827d0682 0x144402c84530222) (w 0x104c43b408b8fde 0x22e0458bdc8443 0x19e404584a10fed 0xd0c1b382208117)))))) (q (q (q (q (q (w 0x1d7c3dd8675140e 0xec241866d153e 0xc2418088270482 0xe43fe82f7052e) (w 0x9543f784530942 0xaca01cc2a900b2 0x2f434d8c210b36 0x88618487ef016a)) (q (w 0x35c3fd814b0191 0x2e1c1b189f90fc2 0x11fc3f582f70f22 0x882120c25506ca) (w 0x2d405e869b0662 0x82a141c2550fde 0x19e43e0882f005a 0x209a159c50f1022))) (q (q (w 0x23245af82b30b2a 0xd9423f8549035e 0x2d5458042b384aa 0xacc14185670aca) (w 0x114c17f82950482 0x16431880bb0cf2 0x19d450b8c668483 0x19b44c1848112d6)) (q (w 0x114c12083690e26 0x9543f780b5017a 0x1a92120c03900b2 0x82c016839b0cb2) (w 0x5742a488c90a1e 0xd043f58811105e 0xd9423f8241068a 0xe402c80bb0cf2)))) (q (q (q (w 0x2674045811117ba 0xb6004813d00ea 0xb401cc4a10fd1 0x199c13b8668805b) (w 0xbcc19940759526 0x4460e08c6a8117 0x4f62c68c3f14cd 0x1012105c24b1841)) (q (w 0xe54273844300e6 0x62414c42418b16 0x16e457889f884ef 0xebc21d82188567) (w 0x12e4594871f0433 0x81a198c90312aa 0x181c09e80750456 0x12d209ec61b0a1e))) (q (q (w 0x61c29a8a670b52 0x12e4594816d075e 0x11fc0ae80ed027a 0xd9427d868d10fe) (w 0x143c02c8a9b1046 0xd14159416d8c36 0x186c0b6884102a6 0x143c401810711a2)) (q (w 0x9542a789430c0e 0xd9427d868d12ba 0x41e4ae8af500b2 0x41c4cd802d1005) (w 0xb400488b9113a 0xcc41b38500820f 0x3b4034813d0972 0x29d430288410fb6))))) (q (q (q (q (w 0x1d44336871b0ebe 0x88401d872b0906 0x2554229847f0552 0x208c401825510fe) (w 0xc2414b84fb0176 0x6bc141403b80b2 0xa5401d88d10682 0xee02c895508a6)) (q (w 0x108421282b5028d 0x2ca41d7853b0a6a 0x21fc30d80ed027a 0x2104172815d0a1e) (w 0x200c23f803b007a 0x13ec34680bb1046 0x41c2a7894306ca 0x22e4004895d113a))) (q (q (w 0x227457a802d00b2 0x2674016800912ba 0xee30d81108013 0xbf405684b308d1) (w 0x3a2083c28d152a 0x61461a40e981da 0x4f630784168223 0x2c720b6c67d167d)) (q (w 0xe0444542078c36 0x8ae1be83928443 0x27f2141c6191685 0x1fbc05f42958fde) (w 0xa5e1bf8b0a817f 0x1d201bc067006d 0xdf439040758c0e 0xcc61bf872485fb)))) (q (q (q (w 0x8921aec5610ae9 0x1ac09c4005800a 0x89633e86608273 0x24921b1c6af07f1) (w 0x57c2c8437d86fe 0xfe658089a68727 0x220220bc67d18b9 0xdc1fb42218442)) (q (w 0x446303811087ef 0xb21becb0106f9 0x152440044378582 0x15fc5d88ade888b) (w 0x18cc1ca884c8963 0x12c406d8b7116de 0x18542ff86770afe 0x8dc0fa44b18a1e))) (q (q (w 0x422259c5d50b96 0x42633b8b3d10ba 0x101c084854f1001 0x1f7c1c8869f1092) (w 0x114c208847108e6 0xaca084c0590ffa 0x31ec400814b04aa 0x1fe42878b5f0962)) (q (w 0x38c06e87e10212 0x2e1c03080d701c2 0x185424d84a10fee 0x1fbc1b2845308fe) (w 0x37c084c0590682 0x37e016843718e2 0x17c421c88730965 0x217433287e317e2)))))))) (q (q (q (q (q (q (q (w 0x1f942ff832f167a 0xace2bf86770942 0xacc3ef84111339 0xb402c84a101be) (w 0x128422287fa81bf 0x10dc638810901be 0x12ba06fcbdd005a 0x19b44c1869f06fa)) (q (w 0x216c38980e301ba 0xb8a084c34106d2 0xb8e33386690c6a 0xb2c3f544459526) (w 0x37c170c2e10967 0xd5c0438192896b 0x21e5c380e30fde 0x1fbc0e5867704cd))) (q (q (w 0x1fea0c9c7f90fca 0x291454784810a5a 0x21c08287010e92 0xd040e584530ffa) (w 0x38c13e86570fde 0x1642508b8701ba 0x1034569829c84cf 0x1d443a486a9137e)) (q (w 0x12d4133899c86af 0x37c16b813b01be 0x2209dc80301bf 0x21a133c13b0592) (w 0x24dc4aa80090396 0x22e402c826711a2 0x14b435f408781be 0x2a9433a83a50356)))) (q (q (q (w 0xd5c38087b50902 0x9f44818453020a 0x2e1c06e80e30682 0x12d62f8866a86af) (w 0x37c02c81cb06ad 0x2445c8937010e 0x37c13388d10262 0x99e24e813a810f)) (q (w 0x287409d4087810e 0x21c420887d0012 0x19aa043c0df1172 0xd5e25c838d1816) (w 0x208a25bcb4d08e6 0xafc04344d38822 0x2344235847f0946 0x17c443944db81be))) (q (q (w 0x29fc3f18adf03ea 0xff211bc5cb046e 0x1d442398481071a 0xa5a1fec4530e8a) (w 0x136a273c5990b2e 0x7c44c426784ce 0xe4c3cc807b080e 0x19ac2e485870b0a)) (q (w 0x4341538aff0bea 0x12e409781290352 0xcbc305890312aa 0x6a63be85a080f7) (w 0x103c114852f17fa 0x28dc33a84ff055a 0x26fc38389830ec2 0x1aac23887450e7a))))) (q (q (q (q (w 0x2104065815d00f6 0x262406e80e31046 0x21c2298b870822 0x2574288813b0682) (w 0x267402c826701be 0x32e09d808705aa 0x37c065854f1139 0x32e09d808705aa)) (q (w 0x143c0308aa30a35 0x18944f444db88a6 0x1cf4335898309fb 0x114c47e84b70972) (w 0x28da25bc0590682 0xe3415684730f62 0x1a41fe83cb0e0e 0xe9425b81590fb6))) (q (q (w 0x136c4a681b10dde 0xb5444e834108a6 0x2cbc02c82670276 0x250c2bf860b011e) (w 0x37c043832f0196 0x267406f805909a6 0x1e6410c847287fb 0x253442e824100c2)) (q (w 0x114c20885491046 0x18c43ed80690d1a 0xb5444e83fd12ba 0xd9404380cb1286) (w 0x24dc02c82670682 0x4ec24e813b01be 0x32e0c5829c810f 0x71a06fcc370b95)))) (q (q (q (w 0x4ee64085310466 0x19d20e3c23702d9 0x55c3ef421995e2 0x2c09d8010846f) (w 0x4ec02483ca8017 0x2c1d183af1902 0x21745f8806f0872 0x1f9c33b846b167a)) (q (w 0xf341be400b8ff2 0x1d7c20d8983052e 0x55c263869f0a8a 0x1f7c037c0b900fa) (w 0x1fbc22987f90016 0x38c04e83410fce 0x13aa005c059170e 0xa2c17f83d307d2))) (q (q (w 0x55c08783a70d3e 0x1f7c0d886ef0172 0x12c42bf82b30ff6 0xd0404e80e30016) (w 0x1ff416c87e7170e 0xa4c02c85ff08d6 0x2e3fb86770fde 0x3e640080f90fcd)) (q (w 0x27e40a580c901c9 0x9541b2847f05ee 0x2e1c06b83411002 0x3e43f589890fc2) (w 0x1fdc02c800b0fce 0x1284043802d086e 0xb6026836c8017 0x11bc2a280611299)))))) (q (q (q (q (q (w 0x57405f807b0722 0x22740588453022e 0x21c04e80090526 0x21041a0885b01c6) (w 0x1364a180591312 0x114c026806f1045 0x38c043809d1206 0x234402c834110b6)) (q (w 0x22744018009057e 0xddc00589371286 0xa02026c00b113a 0x173c0d58481048a) (w 0x101c5578c810756 0x27c3b787990e3a 0x1444293850f0aaa 0x186597857f0b62))) (q (q (w 0x91403483ed0725 0x26fc5d281d10fb6 0x1ef43da871b0dc6 0x1bbc29483a50cea) (w 0x114c030894d0362 0x38c06b80870162 0x21040ae834110b6 0x1641b288d11312)) (q (w 0x8c010857f011e 0x21c08b832f017e 0x216c071860b0526 0x16415f88d10682) (w 0xc0c126802c8043 0x1a6c3b583c50e36 0x2e403e8157098e 0xb40108822805b)))) (q (q (q (w 0x38c4aa8903013a 0x23441a0885b010e 0x318a010c059057e 0x8cc532813f00a6) (w 0x2640388279046a 0x1e64042843b012a 0x1f6c0ae80690482 0x2574346863110ba)) (q (w 0x208c05f801f0042 0x38c420804d005a 0x216c4c480d7013a 0xa4c15f88d10682) (w 0x1641b288030012 0x2554481889d126e 0x26043847f0016 0x22005c0850391))) (q (q (w 0x2ec40e40218936 0x13ec4cd402d9162 0x2601088030012 0x42438a838f154d) (w 0x861a0845306d2 0xd042cf8b3b16a1 0x1c5431782f0809b 0xa2c1b586e90206)) (q (w 0x14e3608159049e 0x4e403183a300fd 0x186226815f00d6 0x8412280530f7e) (w 0x156c293804d1842 0x2c4235847f1002 0x4c461181170396 0x1ff43f283410ff2))))) (q (q (q (q (w 0x2ce43b9827d0012 0x1fa405e869b0d2a 0x1645c3809d01c6 0x1be3f780870fd6) (w 0x2f942cd8b6b0901 0x1ee3fe82ff1842 0x1ba40db862f14ed 0x1ec01082510496)) (q (w 0x15043df815f0c46 0x1a6c36f806f0c62 0x1fa405e827d0d2a 0x2e1c04e80e30ffa) (w 0x308c0e580b108a6 0x1fac1a087ef0ff2 0x21c2ff80090596 0x12cc004406f80b2))) (q (q (w 0xa5c62284f880f7 0x2a3c24081ab074a 0x1ef43db87071356 0x1fe10d859b0cea) (w 0x29dc010862f1351 0x1b7c03f81b71842 0x1fec07186950d36 0x2f413e8541170e)) (q (w 0x1fbc3fe87e9016a 0x19dc400807b0682 0x1fdc0e5845300de 0x2402c80870ff2) (w 0x1ef46108c6480df 0x156403dca17009a 0x1a6c0c987731002 0xd045c380e31672)))) (q (q (q (w 0x308c00481cb04fa 0x2f405a87fd0fde 0xa5204ac7e9010e 0x25417040bf8752) (w 0x1bc004851100b2 0x1fa44bf84b280df 0x1bc3f080590012 0x2416b84a10936)) (q (w 0x1a4c0718b8680df 0x240c0e5855b0ee2 0x287402c80bd016a 0x1bc04388030012) (w 0x1843ed40958b62 0x250c010824500a6 0x2d443f890308d6 0x21041a0847f017a))) (q (q (w 0x2ec411827d0f22 0x287402c80b112aa 0x1bc04388030012 0x14c288855c80a7) (w 0x1a6c3b9804d1842 0x149c2688b390d2a 0x72c22985b1012a 0x2f405a89551206)) (q (w 0x2450e805904fa 0x13603780871006 0x29dc010862f18b1 0x1fc5b485591842) (w 0xd0413e84530a4e 0x865c380e30d36 0x844a6854100f5 0x38c59c869b0ee6))))))) (q (q (q (q (q (q (w 0x1344ae8b870682 0x240c0e58a1d04fa 0x24dc4aa800900b2 0x22e440180bd016a) (w 0x200a010c06f010e 0x1bc00481cb1362 0xd0433a40098042 0x286c3898c1e8043)) (q (w 0x308455287010dfe 0x1a6c1a0827d16d2 0x1bc07f8008809b 0x224c2a188948013) (w 0xd5c23840538a7a 0x1e544df84531466 0x24ba037c0090c42 0x1fea03dc8910a96))) (q (q (w 0x21e3f3807f8a96 0x128a04ac20d0fcd 0x2430f80c988fe 0x152c44d40e588d6) (w 0x8d41e440f98a8e 0x169427c85d3074a 0x2207fc61b0382 0x11240e34103812a)) (q (w 0x170433e81030afe 0x187c02c836505d6 0x211a072c0e50012 0x39447c41038d02) (w 0xd9c55e40e58012 0x140c3378675185e 0x1aa4204840f16da 0x1e744e889830f3e)))) (q (q (q (w 0x19b424184810082 0x42622986210f26 0x76426184bb0661 0x43e22984830082) (w 0x26fc22984810212 0x27443c9866d0f2a 0x9ac09cc6210f3a 0x14c29387ef127a)) (q (w 0x4ee00480590f8e 0x154444b813904b1 0xaa415f87c70276 0x149c07287ef00b2) (w 0x19d209dc00900a6 0x19b42408197005e 0xd040c9c7931306 0x114c0dbc8c70363))) (q (q (w 0x2402c862100a6 0x15440d88a18838f 0xb941498621038e 0x187c22980530276) (w 0x394004805906ca 0x1ffc20783f88277 0x189402c84530902 0x260c23784b90cd6)) (q (w 0x1e543c989bf0cda 0x2e5c0fb820f0c42 0x16c40728453057e 0x146c1c68b6f0a4e) (w 0x4ec2bf86070a1e 0x20fc33541c78012 0x173a0e4c57f0c0e 0x14d40e181d7077a))))) (q (q (q (q (w 0x18d40fa85a50ad2 0x21cc15081c90bd2 0x146c1c681c705ca 0x187c229850f16de) (w 0x24081805906ca 0x70e09d857f0c0e 0x251c09c849d00f5 0x2402c87ef1162)) (q (w 0x17646178000838f 0x281c33a866f068a 0x4244b580410a52 0x19b43ca84530902) (w 0x631087931306 0x152c44b8a1904b2 0x16415482bf038e 0x4ec28880e50fde))) (q (q (w 0x1ba0e3c0090386 0x19d431281c91036 0xd044f480dd065e 0x15fc30388c9103a) (w 0x260c3ce89d100fa 0x19b424184810082 0x114c02c86210f26 0x8450c41c98012)) (q (w 0x12040e4854b0a52 0x19b414987ef08a6 0x16431087931306 0x37c0b740218012) (w 0x1ec33e844902da 0x18843ca89bf0042 0x15fc0e181c705ca 0xd9430f84530276)))) (q (q (q (w 0x394004810300b2 0x260c58081388043 0xa7a06fc6210f26 0x2ec1858a331476) (w 0x4ee310879f0d52 0xafc4ef80df0d9d 0x3943f780590552 0x396004802101f2)) (q (w 0x221c0e1c553119d 0xd040c98620838f 0x113c07281c70393 0x164229802101f2) (w 0x154446340218012 0x3e61f5822a81cb 0x103c294810f1161 0x83c5cb410f86fe))) (q (q (w 0x37a0e3c50f16de 0x1fbc31084530362 0x75e24e88f881bf 0x7661a282190901) (w 0x1ea406b83a51345 0x22c210cc1bd187a 0x18210dc8af0a86 0x27dc0ac87d504e6)) (q (w 0x5cc5478b69043a 0x2d405e8c430d36 0x305413e80b1005a 0x251c464892f0d76) (w 0x11ac23f854310de 0x1fbc01081cb08a6 0x18843cf86a90e0e 0xb600480590436)))))) (q (q (q (q (q (w 0x5e458b84090661 0x54c5b688f70902 0x150c4a3892f1076 0x12743fd406188a6) (w 0xae419b867482e7 0x14ec27c85f90b2a 0x120424183a501ae 0x5e630d866d1306)) (q (w 0x6f411ac453171a 0x93611486748497 0x305427880bd16d2 0x23141a08aa50d76) (w 0x1fbc293845301be 0x1e4c4c1879f0e0e 0x6c445042558c42 0x96412a81b684b3))) (q (q (w 0x72c12584530c42 0x6de00480590042 0x105c1dd8c231229 0xe2c07f83a500ce) (w 0x3cc2f185f91346 0x30f410c80d701de 0x112424e8a490fca 0x19f430f846b08fe)) (q (w 0x2401081bd0c36 0x58c62340ef836e 0x308c5b484df01e7 0x305427880b1017a) (w 0x1fac1a08aa50d76 0x1fbc01081cb08a6 0x164310879f0e0e 0x292424e87e50012)))) (q (q (q (w 0x149c33e80210892 0x1fa2077c0ef036e 0x6dc07780ff893a 0x2602077c1b701fa) (w 0x12042f184df074a 0x1f940a681d90fbe 0x19f401084530fc2 0x18843c989830cda)) (q (w 0x186c24e800900b2 0x53607781b701fe 0x127410cc4ef0fd5 0x22844c4882c8497) (w 0x3bc0db814d0496 0x24bc154813881df 0x1fbc2a1802d128e 0x2402c80ef0436))) (q (q (w 0x12042968aa4805b 0x24ec49e892d0002 0x1e7c38387ef08a6 0x631087930cda) (w 0x19b4000802d00c1 0x18843ce89d10f26 0x2402c80ef0436 0x3bc2a181728003)) (q (w 0x407e80010012 0x1dcc60b88c48003 0x1884293855701be 0x10414a402d8fde) (w 0x19b40d884810906 0x96431040618f26 0xb40de817881df 0x114c3108a330f26))))) (q (q (q (q (w 0xb24077402d8396 0x164229802d0fd2 0xe3401085b10a22 0x181c2bf850f0a36) (w 0x2f82016c0090002 0x16c4088857f09be 0x11243d940ef8cfa 0x10f426a84dd109a)) (q (w 0x146c016867d01de 0x1641b2850f16de 0x42bf86070042 0x11c42838472805b) (w 0x19d2077c041185e 0x120c0778345021e 0x114c24081091602 0x19b43ca89bf0a22))) (q (q (w 0x1e744e887931306 0x3be00480590c42 0xe3414f818712b5 0x114c037847305fe) (w 0x1e7c354857f0c0e 0x243108795137e 0x3f6294848080df 0xaa407782c90fed)) (q (w 0x8a45b441098042 0xd0455286750a5a 0x120407782910082 0x1fbc01081cb08a6) (w 0x260c336879f0e0e 0x2402c86210f26 0x6cc11c8c6481df 0xd04552827d182a)))) (q (q (q (w 0x3bc4978931118a 0x1bc05a80bd0212 0x18843f7879f0e0e 0x144401081cb08a6) (w 0x2402c802d0002 0x3bc16487e881df 0x14b424041098042 0xd043c981970cda)) (q (w 0x22c408488a10c42 0x2402c845301de 0x9740b6402d805a 0x4443ef84df00ea) (w 0x3be164867d0b62 0xd0413e8c15183d 0x18843cf86a90e36 0x42424e87ea8213))) (q (q (w 0x26fc0b782ff01de 0x1bc3ca80bb016a 0x16422986210fde 0x144401081cb0012) (w 0x3fc016867d0002 0x150c3fd4001805a 0x8d4004402d8ff2 0x322037c021037a)) (q (w 0x8416a861f08d6 0x1faa064c0090002 0xb5422986210362 0x415e802081df) (w 0x4e603e87de821f 0x182c53f890103e9 0x21ac2a1886e829b 0x53412e820282db))))))))) (q (q (q (q (q (q (q (q (w 0x12e419687e5029b 0x18843ca89bf08e2 0x19f4000802108a6 0x4520b7c0090192) (w 0x2fc43ef8531048a 0x19f426a84dd09be 0x534310879f0e36 0x1fac1a084491492)) (q (w 0x4010816f0fca 0x43c02c80c90cfa 0x1274004802d0012 0x441c5410f8192) (w 0x89408ac0170036 0x135426e85f115be 0x67408883390b6e 0x4064867d021e))) (q (q (w 0x1c32000c0210b62 0x178c33340c990b2 0x4514410f8be2 0xb24010414d8012) (w 0x4120a6c14d02df 0x1e4435d8795182a 0x41613e84530c42 0x215c06484530391)) (q (w 0x2402c8001029a 0x21ec2a6886a8193 0x6de52087fa829b 0x726004800100de) (w 0x80e45b85471161 0x86e49785471269 0x1620b7c16f0391 0x37e004852701be)))) (q (q (q (w 0x5bc310845304b1 0x19d20e4c00900b2 0x72c1a0804d0b36 0x24d43c989830042) (w 0x3242888c151262 0x2402c80010c42 0x1ab405a80bd08a6 0x149c0e480df118a)) (q (w 0x5bc3f780c90c0e 0xd044ea40df8012 0x2d405e86930db6 0x30543cf8707020a) (w 0x86c22986210f26 0x1fbc06f820312ca 0x72c004805902de 0x317c06fc0010042))) (q (q (w 0x151c0b941058002 0x1bc06f810502df 0x5bc62f406f8012 0x24fc39483aa820b) (w 0x25ac2408a370082 0xa7418481eb07a2 0xfc45e08187053e 0x11c41c688cf1196)) (q (w 0x114c31d8a330d5a 0x1fbc06f84fb0002 0x1e544df879f0d52 0x18843c989830cda) (w 0x181c037813b0a4e 0x2402c80c90a1e 0x13407982188277 0x1f943fe8c1509be))))) (q (q (q (q (w 0x72c22987eb1846 0x18843f780df0a22 0x13b4293805900de 0x2406480210a1e) (w 0x4ec05e80b50162 0x37c07f80df093a 0x2406f8001020a 0xaf40778058809b)) (q (w 0x1660048021009a 0x164037c2d5036d 0x8402680010012 0x2617c853a8003) (w 0x1bc45fe84a70901 0x138460c404d8e52 0x44ca405989ae 0x37e2728b948193))) (q (q (w 0xc8c06d858507cd 0x18cc334810f0c36 0x1a7c46b40ef8cce 0xa5c240838108b2) (w 0x3ce58085030856 0x5440584e50e71 0x2a5207fc019001e 0x22fc287863508ee)) (q (w 0x416304837904be 0xca4222826106f1 0x5be0be85028277 0x13fc20f845911ad) (w 0x5f613d82b882e7 0xbaa02ac0550fbd 0x7040be41c98c3e 0xc9c577829b06a6)))) (q (q (q (w 0x23e20bec61b05fe 0x19fc47c41eb81de 0x140425c81eb0407 0x1e744e887f30c12) (w 0x1e7c35481c902fa 0x1fa43f280010c42 0x1efc1ac89528433 0x1f7c0a781550fc2)) (q (w 0x52c30480ef09ca 0x1f841ac810481df 0x1f7c219814f0f7e 0x7ac25c84e509fe) (w 0x3bc400814b0c12 0x43f987e502fa 0x1fa406b82190406 0x1e744e8879f0d52))) (q (q (w 0x1fac06481c90c42 0x143c56d817481df 0xe9414e818d0ff2 0x260c077848712f6) (w 0x1e7c3c986a90cda 0x1f9c3f586210c36 0xdb2064c0c90fd2 0x3be49f836b0416)) (q (w 0x2140a384150131 0x1fdc0008838820b 0x30ea064c0c902fb 0x24fa0e4c4d709c2) (w 0x67c55041eb84a2 0x100455842038a1e 0x19bc19b859509f2 0x186c0bc85d712e2)))))) (q (q (q (q (q (w 0x1e4c0bcc9830cda 0x7ac1b7420b8c42 0x18b425441eb86d6 0xc4c376421988b2) (w 0x6f4105421b860a 0x7ac0ef8c208417 0x6f40bc40ef81de 0x7ae13f829a83bf)) (q (w 0x18843c981df0fd5 0x125440140c98192 0x32600087f30192 0x2ae2017c02f02e9) (w 0x25c40d84225818a 0x18843c989830682 0x4c2c78bf08363 0x165429a8537075e))) (q (q (w 0x189431a86330cde 0x199c334810f0bd2 0x9bc0358698821f 0x52c0aa84290f7e) (w 0x140427f87df17e2 0x12e427284d709c2 0x43f98609021e 0x2e743fc410f8fee)) (q (w 0x260c4b88192846b 0x10c24341938f26 0x12021c0e30562 0x1bb4374869b0dba) (w 0x10c3eb81930696 0x255c5ce87f910a2 0x19b44c18b7f03fa 0x1e7c3c987070d52)))) (q (q (q (w 0x200c5048621030e 0x1fcc3fe87ef0a4e 0x3243f4827d0002 0xbfc1858054800b) (w 0x14000899280ab 0x1563048054800b 0xf9c00b801b0709 0x1112064c3a1073a)) (q (w 0x2ffa0fec1810382 0x1c143838a9f0f7a 0x62400342399702 0x1e3f7827d031a) (w 0x1fbc34786b50181 0x30401182988183 0x77c175405580aa 0x12fc21586f08313))) (q (q (w 0x55c0778b170a06 0x13f4021805481df 0x1fac13e834109e2 0x260c4e880ef0312) (w 0x1c6c38386a90cda 0x1a343cf87930f3a 0x1fbc00283650c42 0x200c00087f30ffa)) (q (w 0x20040be84fb0fd2 0x61c0c6823480ab 0x1e4c0ef88f881df 0xf6a0c4c8030c42) (w 0x35c0dc423588b6 0x1654108817515ba 0x6fc02f84f903ba 0x4a4085812f04ca))))) (q (q (q (q (w 0x23e41db81610652 0x894060801f0efe 0x1f7c27281610652 0x1fcc3f280050162) (w 0x1e4c4c1866d0002 0x4840b941758c42 0x1a4c34f80f30e4e 0x10c11a8175016e)) (q (w 0x1c1c336898313a2 0x18843cf87930f3a 0x1fb40c487eb04fa 0x1ff43f7852700aa) (w 0x1fa40be88011006 0x2dec40a4055800a 0x1543f081890fd6 0x30aa02ac7e91006))) (q (q (w 0x15c02640f382be 0x2ef40e8842d1842 0x140458b85030686 0x1efc0ac8ba504a6) (w 0x7f433f87ed01e6 0x1f943f7852709ca 0x1b8c38d86090ffa 0x1e744e8866d0f3e)) (q (w 0x1fcc0ef87e701de 0x5e40e081ab0002 0xa62026c6210f26 0x1aa418580610bb6) (w 0x19fc01a40578f3e 0x2dc0598056806b 0x2c4098804d0fbe 0x1e4c0ef87e701de)))) (q (q (q (w 0x13600087f30c42 0x2e9433a8a350869 0x29c41a28b6d162e 0xd43f6804d0fc2) (w 0x260c0ef89d10fce 0x1e7c3c9879d0e36 0x1ff43f780050c42 0x162d887e91006)) (q (w 0x174c27c83c3184d 0xa6400985a5030e 0xbfc193831f15de 0x19fc3f28271021e) (w 0x64c1a087ed05ce 0x260c4e888150fc2 0x1e4c3ce87070d52 0x1fac13e86210f3e))) (q (q (w 0x5f427d8055000a 0x120a002c7e91006 0x4e06082ef08b6 0x4002861f132d) (w 0xd2c0d68a8e800b 0x1c1c11a8524806b 0x18843cf87930cda 0x38c535404d9412)) (q (w 0x1c1c13e804d00ab 0x2c6a026c6210f3e 0x2dc34d40578826 0x2dba030c21b0166) (w 0x4440b640ef8c0e 0x4865398846821f 0x51a0b6c57f038d 0x20c082813f14c6))))))) (q (q (q (q (q (q (w 0x41623d85228107 0x5ce37f866d1659 0x5d62c382090ba1 0x12020bec0e10fc1) (w 0x135c5f841898bb6 0x7460b6807a8373 0x182423e80b117cd 0x2bbc5a08b4a83bf)) (q (w 0x2bbc17141fd863e 0x135c27086e48413 0x9c45eb8aee8437 0x9461f383888497) (w 0xa2129c3470dd9 0xdb20f2c1e504c6 0x2140144247848e 0x125c3fc425584ea))) (q (q (w 0x12ac24f8a4a84b3 0xeaa12ec34d01c2 0x14bc114840f0352 0x19d451b82ad0902) (w 0x2ffc1a080e312e2 0x97e24b87e68353 0x260c0d442658aa2 0x2e340d4c6ff0cda)) (q (w 0x996132825884cf 0x2aa123c343048d 0x2ae5078327064a 0x1752135c57f0c12) (w 0x5543e48275087e 0x9ac25c80590d4e 0x15fc44480df101a 0xd1c1e3405984ca)))) (q (q (q (w 0x37e13e8055046a 0xa6402a8b030a49 0x2c0413e823501be 0x6c162877e81bf) (w 0x7f419e80170022 0x20a20fec4e109ae 0x5540a7878d04aa 0x3c00a880b07ce)) (q (w 0xc9c06f81fd0032 0x135c2728bb305fe 0x1e320fec14b09c2 0x3c00a880b02aa) (w 0x174413a882b0032 0x2b7c312866f0b2a 0x7f6272857f03fa 0xa604b82150051))) (q (q (w 0x22c10ac2f5027d 0x3b4014826d0666 0xa4c17f80df117a 0x7d4589866e84ab) (w 0x9ae56f87e30c4a 0x20c404281e504aa 0x5540a787ed0f9a 0x7f44298813135e)) (q (w 0x135c2728bb30afe 0x2aa0fec14b09c2 0x10a40fe40ab8afe 0x260c4e8850109fe) (w 0x1e7438386a90cda 0x12e4310879f0f26 0xc940e388b083fb 0x2ac0fe84030afe))))) (q (q (q (q (w 0x1642a583630206 0x174202cc2650c12 0x140c5de8429048a 0x1efc07481468157) (w 0x106420a843f0f86 0x1f2c07482b8828f 0x8cc13187c30f7e 0x213c0e7882881d3)) (q (w 0x3a403a81810fca 0x51c0ba85d10666 0x1654055814b02b2 0xf433789e9066e) (w 0x77c1d080c90ce6 0x1e74354898313a2 0xa4c310879f0f26 0x17a42bf8a4306ca))) (q (q (w 0x18cc31a86250be6 0x1d650782ff16b2 0x182454382a508f9 0x15fc44280ab8732) (w 0x1d45078b590be6 0x5b42a588b08193 0x32403a8a0f0c12 0x2d6450785f30156)) (q (w 0x3b410a40758afe 0x9b440883330116 0xa4c17f802901be 0x1f7404281e504d6) (w 0x3fc0e488070fbe 0x52c0ab8159101a 0x2ecc27f85010852 0x19b44c189d11746)))) (q (q (q (w 0x1e4c3ce87070d52 0x431d86210f3e 0x139425c83650afe 0xa2045c07509c2) (w 0x29fc044843f04c6 0x3fc0e488070fba 0x54c0ab8159101e 0x431d86a70296)) (q (w 0xa627084e50972 0x2140d081e503e9 0x201c3ee8105087e 0x56440780ff0392) (w 0x1a9c0a5815302ae 0x2b7c3f185f10bea 0x1394270808b0052 0x18ec02c80750972))) (q (q (w 0x9942bf86090002 0x182414981d08053 0x22b202cc2650052 0x2d642f980590156) (w 0x16601482650afe 0x74453f85a70d21 0x15fc30480590436 0x166014886704ca)) (q (w 0x283c10d809300f5 0x9942bf802900b2 0x1f7c0aa87be8053 0x1d611a80c080b3) (w 0xa403dc4971001 0x74a014c25f0aa6 0x5ba044cbb3046a 0x1e4c045c9830cda)))))) (q (q (q (q (q (w 0x24e310879d13a2 0x2ae337822d0b41 0x120424180410661 0x15fc5e988e08193) (w 0x23e2074c6090cfe 0x97c2a580e9092e 0x3a613284fb0052 0x1fea041c2630105)) (q (w 0x152c1cc851b0a1e 0x15fc24b860904be 0xa430f868d04ca 0xa6074836509f6) (w 0x2ee2074c0230181 0x3745a440ff8cfe 0x51e1cc83ca820b 0x6e20b7c2db0051))) (q (q (w 0x3fc1258c4f0882 0xb41ba857f0732 0x149c31d867f02de 0xa453985430a8e) (w 0x5d62a3807a82df 0x5d40b789c50fd9 0x143fd416f8002 0x5be0b78175892e)) (q (w 0x151c24b82670fd5 0x6a4464416f82de 0x5be0b781748353 0x18820bac1a90f25) (w 0xe644ad41a98326 0x150c0148259033a 0x72c4f241b982de 0x18820e3c16f0052)))) (q (q (q (w 0x6e40d885b102ea 0xb543f54175838e 0x5d60b7802902ea 0xa20dcc4971451) (w 0x6e40ce8b9d00de 0x1be0b781750052 0x6da0b7c4970fd5 0x125c0164175892e)) (q (w 0xa424b89ca8373 0x165411d41c780de 0x91449f85cf03f2 0x2ef41b586f10852) (w 0x12fc0498503162e 0x1aa438d81570616 0x2ecc3ce89d10f3e 0x1e4c4c18b010cda))) (q (q (w 0x75415c40938c42 0x1fa20e4c5f90bd6 0x2c413440938126 0x17c43048b0f0cd6) (w 0x74427287de83a3 0x1fa4310879f0d52 0x256c28d81870126 0x71c3048399092e)) (q (w 0xa415e81b90afe 0xa4037820b00de 0x5fc0c289a48127 0x24e04981748373) (w 0x24c037820b0051 0x1be06a877e8053 0x1fda049c49d0059 0x26dc3fb40d5892e))))) (q (q (q (q (w 0x1e4a014c0290002 0x124c01441759366 0x27604e80c08053 0x1eaa060c24301e5) (w 0x168c57b40f3938e 0x1e4c4c18b00838f 0x123c49141d18c42 0x74c0e8895483a7)) (q (w 0x74e537847083a3 0x2d4a0d6c1ad103d 0x2e2c56841df8ae2 0x17ac53e41e58176) (w 0x154c49341fd8bbe 0x14602882b8842b 0x86e2c383270cd1 0x8ce45480011155))) (q (q (w 0x8ee447854b1241 0x90e01480010e71 0x2462125cb21111d 0x12343fa42558aa2) (w 0x14741088b9684b3 0x2c7c0008bd88423 0x1134136809a84c7 0x18641d781c684cb)) (q (w 0x99e18a8276838f 0x87a009c0750025 0x117400e42699342 0x12e426284cb0e72) (w 0x230c00088c0803b 0x9b6186803c84d7 0x61c2ec81df0a3d 0x77e186829f0536)))) (q (q (q (w 0x9be00080291219 0x14ea0bbc30d02ed 0xecc13ac181030a 0x8ca13bc8630c32) (w 0x14fa13cc8ab0052 0x21fa13fc1850302 0x3ba140c7e50942 0x186c0e740ef8afe)) (q (w 0xd041a287691052 0x3c0c18019066e 0x2ddc0c1c181002a 0x5400780190ea6) (w 0x90c13b41cf90de 0x642ca81cf1106 0x73e4378015001e 0x1da213fc3b304fd))) (q (q (w 0x60c29b861b0352 0x60400a800f0032 0x21bc13f8863030a 0x3c00c8753039e) (w 0xb544234183802a 0xa040c1884b0a96 0x15fc29141cf8fca 0x9fe0c2817f0c0e)) (q (w 0x60c164854b0e69 0xa2e00a800f0032 0x9f405a80bd0d71 0x211c03681dc8523) (w 0x6040bf854b03bb 0xa2c3b48bc3048a 0x643a982810306 0x27d43f28015001e)))))))) (q (q (q (q (q (w 0x151c08742458502 0x60c18688830a4e 0x1d4c3f28281048a 0x73c00a800f0032) (w 0x60e05a818e821f 0x63e05a845708e1 0x4820e7ca73021d 0x1f92090c10f0a96)) (q (w 0x48448242458942 0x540078019048a 0x6140bf8ac48243 0x5fc0f3851d0b26) (w 0xf7c31c41e7830a 0xa2e30081e68503 0x43c16d85530e69 0x6400789050fca))) (q (q (w 0x15344824295802a 0xb8e54587948567 0x1e544df897314f5 0x123c3ae42e58c42) (w 0x644d2885f0002 0x6140bf8015001e 0x24308428b8516 0x1cdc2a0886f0c2a)) (q (w 0x642d882950516 0x6140c08015001e 0x126c433400983da 0x79c0a640098012) (w 0x151c571886e829b 0x2448281850302 0x79e00a8019001e 0x21bc2ef81ff04e9)))) (q (q (q (w 0x6042d88547029a 0x2448281ed030a 0x90c00a8019001e 0x640078009120a) (w 0x1b243214009802a 0x1d720a6c5710a1a 0x3c00a800903ce 0x12445f840098032)) (q (w 0x79e53e8878830b 0xe2c2a3853b0ed9 0x6120f6c009070e 0x241f183dd07ae) (w 0x14d411e85ac830b 0x15340f341ff8a76 0x183c43c41e78b62 0x29f2145c54d03ce))) (q (q (w 0x154c48242958c02 0xa542a7873685cf 0xe2c2d8849504c6 0xf5c1ee8185070a) (w 0xb9e173800907c6 0x2412159c4950565 0x476301860d023a 0x241443c824314f9)) (q (w 0x16c408e84950566 0x61458f83850716 0x241eb83dd07c6 0x13a40ea83f6823b) (w 0x20cc058849d02ba 0xa14070840d17e2 0x1e7c3ca87070562 0x1a2c3108bfb1876))))) (q (q (q (w 0x31240d5876904fa 0x7f4482854703da 0xe2c2d88879052a 0x1cd41c3838506f6) (w 0x2c7c39c845305ce 0x61408e82630eaa 0x241ee83d707c6 0x241430981e681c3)) (q (w 0x61413183850716 0x241ee83d707c6 0x79c250877e83cf 0x47414980e10a22) (w 0x1db430a81fe81c3 0x98c14a87370a82 0xe141c585b1092a 0xf741f18185070e))) (q (w 0xa2a08ec00907ae 0xe2c08e89050486 0xf8c0c28b1f070a 0x1e2c00483d707ba) (w 0xe181c2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,1139537711398584407),(3,421967749017621098016838501415330152333316),(4,1335409),(5,7637672709877039988872),(8,119860593524869),(9,846777284106964853982148739076),(11,119860593524871),(13,119860593524883),(14,4361203391989789400602839052197981),(16,139099495915605),(20,139102516093015),(22,126459139260537),(23,115465034386522850961186838),(26,1396146124611772457),(27,9298240002965606924421),(28,16711581748),(29,8523220018653901873302),(30,436884902009806879),(33,12618969110134265364487),(37,262473513614020486333089488900),(38,2454434031626752429990828744974356),(40,74356280566225577106915463),(41,126459139391609),(42,11437373169107428777991),(43,277332120402588641210264829996),(44,702645114417979425),(46,11275272232),(48,262463237855265752723526688774),(49,7674638256169058181253),(50,549700692145365843807275499662),(55,7859128210505707176070),(58,846777284107077443972833001476),(61,16107872368),(62,1585320400853147677),(63,126454038732841),(65,40047537162667575893057693577821429896),(67,126455112728697),(68,15090976931199420915716),(69,15238595925285077114912),(70,1441187618913255455),(71,9335151509363181977757),(72,4612235510912603389981),(73,126459139858553),(74,125355601100921),(78,3099179117818564100100),(79,1139544861513105613),(81,4612122915425703477313),(83,12544222866021097578525),(85,115465919339359775612321855),(87,968373436358566035),(95,255041944849045824154621853700),(96,42041723999407240355317562715971682449),(100,846783027168961058541601931340),(101,11363433067675876753413),(106,15034130528),(109,1108018014988288207),(111,63477574150430096657518613362144354345),(112,80273342496881),(114,1026920778719215657),(116,3099219652963989602310),(117,4612122915425703395350),(119,1139543212379906212),(120,12544276913065118244884),(121,3121273),(124,3689713644246086500356),(125,1099005318040723589),(126,1540292102368976978),(127,9335137998563561709737),(129,139099496538233),(130,14647106643980540108804),(131,41543324348218522390642658449754120375),(132,164713282704454205398497107450905030361106),(135,1573027),(136,139103590178928),(137,3579082729299831422996),(138,124809201172684),(141,7896165820435117408342),(143,77380587633871626173907101),(144,1335399),(146,37782916796576829731733536),(149,549492487027671072),(155,262463237744553761983627837444),(156,12987210473002788102209),(157,42540427918934616874873131766857859229),(158,125909249466501),(160,549703412597448901392638066830),(163,1031441426616467592),(166,63143441561286480012960423494999318650),(180,76473450290566916352499857),(181,228704928890960),(182,626471413245770012427306827944),(183,14295679030),(185,1860034479222349855),(186,25301041214),(187,4612230989719984816164),(188,1860113651979305047),(189,1540298698364952655),(190,711652309847171095),(193,14647097636781151133702),(194,968354193227153521),(196,188022327394355),(199,1531274456545533971),(201,1697984058950664247),(202,10773348923201055662084),(203,207262103035942),(211,810742502202318980),(212,1040398040215044151),(214,2150098843603716459575852614696964),(215,3210102794234831904775),(216,1040398040215068727),(219,131956831617145),(220,15369674915),(225,1080963974247661609),(227,1085494519158989007),(228,8375677594009993519254),(230,1072075721353374567144484126761),(231,1384611),(232,876630),(233,102770058275970783923052564),(235,131956496203897),(236,7748727293939270621978979094503455),(238,6494001601654799147048),(239,940927525594490895379565289492),(240,1071983720276615343),(241,1806001728584532012),(242,37782068178777850683736093),(245,1387141674538803220),(248,210015110160455),(249,1711436585126027349),(250,102266259734690),(255,9076879075184429613254),(257,1040457422299537541),(259,1085494518957400239),(260,633901773675301922483341738146),(261,1040432130578915415),(262,125354527105065),(264,73753182891143742128193677),(265,1085498366040055973),(266,1080981566433968169),(268,1891562427138105370),(269,9445872508950931841197),(271,1720545485649223727),(272,462804790350093481308189430282135533568004),(273,25635987503),(274,66498779238544706425299091),(275,1396146124410445839),(277,3689691126247949647876),(279,479135186863242090425056626409597661610001),(280,128452426897000134244352014),(281,1139528367697461300),(282,188022327271443),(283,702645111263600673),(284,391848905400557590),(285,1035945573314666582),(288,1139536613564719249),(290,2039971),(291,1441187618040913952),(293,1026938374059925590),(294,210010882039847),(296,65894242622850078675615876),(297,14905446627756126617644),(298,1117009262599110697),(299,11806425167262682431505),(300,15100739670),(302,5838921759),(303,14295564328),(305,9335034403677772824780),(306,8892109854234201129096),(307,11363757328498919055401),(308,1396182408629723183),(309,1139528367697477686),(310,563003284097769503),(311,1139533859148005463),(314,135255433986211),(315,15503482966),(316,1139528365549494324),(319,1139543212245418147),(320,138555311120570),(321,8523395679381877997718),(328,51509329334361160360861263422269071366),(330,76171514195260165181767876),(331,3763487110841554223108),(364,16710549556),(367,2039915),(368,16711491638),(369,207266331328604),(370,4612231013362102345748),(380,131957435981998),(382,32040223973969267557703684),(396,269902967459890680502558244892),(397,307041168638452088749129302044),(398,307041168527758110209454997532),(410,9298023808193998979227),(420,25636069407),(426,869299742987010207),(429,98964100251700),(430,309519165997544756919495245870),(432,14020088499304699273269),(445,80273342496835),(449,224307217989731),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(469,1468229558850871302),(474,8043748802220791185540),(491,923326993851793540),(494,932334193106534532),(496,4612149924926826389545),(497,986377388634980484),(498,2535576054278599099717986134999084),(499,119860593524899),(513,77380587593330981445533858),(518,69288037731723697135179020372218626054),(521,1842030525603495980),(525,3579082729299630407712),(527,7140255030003477060620525169688582),(547,72845344589573134576918664),(549,1720502064537452606),(561,1139531116677685405),(564,981902380739747986),(599,188022327517254),(602,9335151509363719110844),(614,2535563671855448907461402672087084),(627,4169464099250867585028),(634,131951596871721),(635,123160269340830),(636,130857387475110),(646,138554573168781),(649,8855477612800871088297),(655,129757741613220),(658,51509734935509093791522631834990166022),(664,1153054011261837488),(665,1026943868463743017),(668,14021056788617746849869),(687,14094852772111974023247),(692,9076883578784056729766),(693,563016479982395452),(694,4501514517373711433798),(695,11363649245956354228265),(699,1720442132025958439),(701,13429734148748914294828),(713,1135039063399170220),(718,210014909030479),(725,131957436235982),(726,131957436039342),(727,1085498917272559790),(731,1139543212245663908),(759,131951663906912),(776,1121527164602957921),(796,138555311210682),(803,1711436585126035516),(804,14020088505352482988085),(822,3383639),(824,132506520756388),(829,16643981408),(833,1387177408666705956),(834,37783433354950489835978772),(841,1769950938648330244),(842,1787965337157812228),(843,4612100396326377136148),(845,1823994134176776196),(846,3318039),(848,7748447747163028619411),(849,15385147558008749203476),(850,1121526064957112516),(851,66526963793952),(852,3547445),(856,1751958533056086060),(857,2251609936497483573855380341899308),(866,3318043),(867,51177306242105847302383458256748167174),(873,3318049),(875,277331515939669825596911108140),(883,14499618272979467206722),(884,1783483730447679532),(885,72845455265533977341075592),(886,1819512527466643500),(888,14942340130748496445506),(890,72845455256526777146785932),(891,13909259409475521249300),(894,51177427936563469212387987541813526534),(895,3383607),(897,3137847),(899,3547447),(900,15385147558010829815834),(901,208915598762076),(904,1139543210634780829),(907,9335178535360133562461),(909,3547457),(913,33853944789819434383802372),(919,210015110439015),(920,80273342496875),(921,14610298737421724516418),(923,1026900988382969956),(924,954843394345042004),(925,72539681652918763341316112),(929,209463475404832),(931,414379000178327572),(933,37782695435645196773670965),(935,9076897086833086128283),(937,864771401797632064),(938,1134987379439861884),(939,1139532215585317016),(941,1080944183911415920),(942,963850593599782998),(945,2891897),(947,1878069772278399068),(948,819735405523927094),(950,1035908187637710950),(956,56494461720635688689786308427396980797),(957,2271904730338006202848682145497134),(959,83572682702980),(963,1008886589873487968),(964,1860053722890649650),(967,11806208974137992675345),(971,563017031751532604),(972,1117012568181407864),(976,11437373174605322534943),(977,1040455772025577638),(979,75566940623001156706558099),(994,12544348973408069525524),(995,1026919682362253364),(999,562997785868541983),(1015,67),(1028,1878069770868924493),(1040,5192923329041194566371423450169506),(1045,633901773564567400001813487778),(1054,1711436585125765173),(1064,11363649242107861958661),(1072,11363649242107862130708),(1074,1860034478551121942),(1076,16711680064),(1078,1711473419906539573),(1080,127008962699430),(1081,1139536614974202029),(1086,391859900516835359),(1114,9076838540037124972679),(1138,11363487112520941248532),(1142,11806425149670160670752),(1143,8449559153044570308740),(1147,1585320401255964704),(1149,14610321264214611951655),(1154,1116972980930379896),(1156,210014103330847),(1162,887275652884635668),(1177,262474118076930293647676858374),(1188,25636069431),(1195,25636085819),(1197,1139543212245418148),(1203,25636610110),(1204,210015109963807),(1205,188022327517206),(1207,15385147574503101579341),(1208,25636266046),(1209,3416445),(1210,74357940935341591244529842),(1211,4612235516962065317968),(1212,563009333559468064),(1213,188022327238678),(1214,1396149973036736534),(1217,3383679),(1218,563000535318757431),(1219,563003283896442909),(1221,84120693112872),(1222,8744711522236567945300),(1223,66526963695648),(1224,10268639316),(1225,16711352404),(1227,983124),(1230,983136),(1231,12080283700),(1234,125909249728676),(1237,3449175),(1238,23690428526),(1242,123155570753620),(1243,10268442708),(1244,3121461),(1245,14429651028),(1247,3416405),(1248,3579082728200118861844),(1249,1139543212245663940),(1250,105563384610880),(1254,4295409704),(1255,15385147574503235821645),(1256,3514721),(1257,14020088513049064480837),(1259,1531305793096949828),(1261,25636610158),(1262,3449173),(1264,215421516141055859897210675204),(1266,12147228712),(1268,210014908719159),(1269,210015110045751),(1271,3407993),(1272,767606847874518221259964399634),(1275,544971293200875552),(1277,869283249036443676),(1279,2629943),(1284,544965795038658580),(1285,1387138925356941332),(1288,262470492037476332793191841836),(1292,84116263829544),(1293,3416373),(1297,25692699239112873404039188),(1299,10268639318),(1300,131956697399417),(1301,1135026966690889852),(1302,3514709),(1303,1134990675491397717),(1304,3449209),(1305,544983389372448788),(1306,25636331582),(1310,1531270607113969684),(1320,4612100385330925142045),(1321,2398346975800010735636),(1322,1711436584387518493),(1323,74357940935342691024781490),(1324,208915598639164),(1326,208915598770236),(1327,1396151622304153638),(1328,3121473),(1332,74357940935341590908985522),(1336,711652310518341665),(1342,76171329727819428086251716),(1343,1139514621721690274),(1344,1878069772278267964),(1345,1589839396126556220),(1346,1387141674270367780),(1348,15385147558010427047996),(1351,1396149973036736550),(1353,1139514621251829917),(1355,210562987032656),(1358,208915598770268),(1360,1031448573777313925),(1362,1396151622304178214),(1365,12544222866021097381908),(1366,25637544061),(1369,68727597662268),(1371,68725181423645),(1377,11437274089915827929119),(1380,33551491928950896100589612),(1381,12544348967910376710164),(1383,6936696433977169444957),(1386,2039904),(1387,1711436585461653596),(1388,8188272750),(1394,9076838540037124497529),(1397,14020088513048594579485),(1398,1099010815599329485),(1399,1139516821281816738),(1400,1108012517093662791),(1404,1031445275242807444),(1408,3129451),(1410,25636118587),(1411,130857387729111),(1412,1085476375001964680),(1414,108312969494662),(1415,1022438075987951764),(1416,74356870862035935812698271),(1419,193520556679200),(1420,2271899778577775274351287710793772),(1423,981902380337037398),(1425,1585335794821242909),(1427,1531274456948449348),(1429,626471413061253001856599474333),(1433,262470492037476332793527459884),(1435,563003285909766176),(1436,15089819494550180372486),(1440,1085473625552068770),(1442,9297978721614351212598),(1447,563010433071095840),(1449,14020088513050138124341),(1454,114856402354971225879183420),(1455,1121527164602982497),(1456,3579082729299630096406),(1458,210564866080828),(1460,252559716987521837668862312452),(1464,1121526065091354820),(1465,210014909112399),(1467,68727597809726),(1468,544986138151632964),(1470,75566940623003906559590578),(1471,1387141674270367764),(1472,1396151622304178198),(1473,9003042556543770403012),(1474,15385147561308760498229),(1475,391859901187940374),(1476,98967322140813),(1480,11363577188362316300317),(1481,138549807513654),(1483,73753182891143742128226472),(1486,127008962683044),(1487,129757741752484),(1488,227054990303302),(1490,11806353092076256960529),(1491,15385134050509878386741),(1493,11806353092075787255839),(1494,131957436178606),(1499,563016481458937918),(1501,68727597441079),(1502,544971293066657824),(1505,1441187618913443888),(1506,130857387614374),(1509,1153054009650970799),(1511,1153054011731607661),(1512,1099008066954502340),(1514,129757741613093),(1516,981901280825409620),(1517,8744747577974843482260),(1518,16711483432),(1524,1040457421293019305),(1527,15385147560759206117436),(1528,119860593524888),(1529,14020088513049064284205),(1530,348490686990447881973653780134568473649309),(1532,15385147558008279416877),(1533,13909236889828251287559),(1534,1468229559052197894),(1537,25637150845),(1538,11437445232199360487465),(1539,102770058298488782395449373),(1540,462799306899207946952516221462738133770261),(1542,11437445230550093045801),(1546,13909236889828251312135),(1547,1012748896604056054748563283989),(1549,114859316620739711664037924),(1550,32040297805993102333558828),(1552,14905446628856040955950),(1553,810733705034899477),(1554,1040457421158785193),(1558,860288145685758111),(1559,25691666153878105062809606),(1584,126033652911562739270451205),(1588,4612194978517433884692),(1592,16711598134),(1593,16711991398),(1595,15827743311141397766173),(1600,132506654990502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b208ecb8314f9 0x1e3a0f3c64714c2 0x25cc60d41ed82b2 0xc5c0f241fd9436) (w 0x90e28787a283cb 0x5da142c3070359 0xcd4097417784fa 0x25cc0ef4127824e)) (q (w 0xa2e3cf87950d52 0x42159c7630a09 0x8ca173c3b5075a 0xd6c45d846b091e) (w 0x131408942338c3e 0x131454184fe8227 0x276c578848085d7 0x984577882a85df))) (q (q (w 0xbc62c08bd084c3 0xbd607b861d0911 0x10a417bc76309fd 0xc7e2c18bd08607) (w 0xc8e23785151539 0x22e413c84910fd1 0x199a119c63b0466 0x19d213cc66b0b7a)) (q (w 0x19fc1304327868a 0xbf601282fc84c3 0xecc287823d0a75 0x8f62d585ad0c32) (w 0x1de1cb80770809 0x51a055c0ab0ce5 0x11f20a3c05f0762 0x18341cc8461018a)))) (q (q (q (w 0x28441878350865b 0x19cc4ed822d12ae 0xc3e378870f0c4e 0x16b2198c3411749) (w 0x260c4ed4333847e 0x2460ab8090866b 0xce630d83b71169 0x164c25680db1455)) (q (w 0x146c0d0847d07fe 0x2e7423080c70f4e 0x1d54307861b0732 0xcf62878339027a) (w 0x25821a8c46714ad 0xb044af889f0aa6 0x68428e8583057a 0x29a21a9c60f0a1e))) (q (q (w 0x81c51581f508ce 0x186c441859301b6 0xad4199853686af 0xa841acc61b020e) (w 0xa1c30d85fd08ca 0xade15b86a086b7 0xbec2d685370546 0x186c0fa835b0be6)) (q (w 0x17f405482b885f7 0x7040f08639047e 0x160429082fb03de 0xd5c1ea83d9072a) (w 0x183c143861b1106 0xce409e8755067a 0xae217dc3530a1e 0x186c0e081e1047e))))) (q (q (q (q (w 0x6c576835883c3 0x1e8c15c841d05e6 0x183c143850f0c36 0x2a423284610be6) (w 0x36c00d42f388ce 0x148428e83fb0b26 0x41c19082a1067b 0x7a4307850f0c36)) (q (w 0x119c23284610be6 0xad41798536820f 0x41e287861b020e 0x107417c8aed0035) (w 0x17f431b87a30a6e 0x186c2878287020e 0xcf2150c1ef0c1e 0x18dc15082b70546))) (q (q (w 0x41c2fe874f0c6a 0xa1c287861b03d2 0xefc0ff41078c1e 0xa9c05285fd0502) (w 0x148428e82170b06 0x7040fa81a110e6 0x183c143850f0c36 0xcca140c1070032)) (q (w 0x7d4151851d0b06 0xa1c05081e10572 0x107408380190c1e 0x143c14085370f46) (w 0x85c15340a18c36 0xa8630781a10a3a 0xa8e04f86330035 0xf6415bc3bf14f9)))) (q (q (q (w 0x2a42fe82a30c72 0xa840fa856903c2 0x1e8c29b841d0142 0x186c00c81070502) (w 0x28630782870a1e 0x1d72083c50f0671 0x28408387390042 0x86287813d057a)) (q (w 0x6040e2813d070d 0x143c30d85370a6a 0xce41c242818142 0x68415085210066) (w 0x28430782870a1e 0xb0456c89048547 0x41c3aa82f38c4e 0x8414085950142))) (q (q (w 0xe12010c50f027a 0x694083c5211542 0x14dc29a81c5070e 0x6e4050860f0a1e) (w 0x1d6a140c61b0042 0x41c0d2833381c2 0x78417c41078c1e 0x41c0e287a3009e)) (q (w 0x6e405082870a1e 0xbea083c2810042 0xe6428d857f05e6 0x16540838339027a) (w 0x183c28780210502 0xee445a40218142 0x168c2c941078c36 0xa9c28e80110642)))))) (q (q (q (q (q (w 0xe140198b0d073e 0x1882019c60f0a1e 0x1e1c00e81c585c6 0x1d541608905091a) (w 0x15c40c2875b0afe 0xcc290851b034a 0x70415181f512ea 0x186c29d853504ea)) (q (w 0x41c050860f050e 0x841d9850f0042 0x86004887a803b 0xce06180cf0665) (w 0x2863f980010fe9 0x30e4468001111d 0x33e48c80011251 0x41e17c81ef0c71))) (q (q (w 0x61622a84c10e11 0x1ba0bac62702e9 0xe6418f406f818e 0xbb418c40c78c1a) (w 0x260048110834b 0x276a088c60d16f9 0x5120f7c967045a 0x9fc01041458216)) (q (w 0x1be066806e8043 0x2c4204fc607013d 0x19fc20140cd8c3a 0x5b6303816c84eb) (w 0x692104c67f0411 0x158c02b41a58ac2 0x4ee33f813a80af 0xc3a13fc7ef0521)))) (q (q (q (w 0x154c4af42819602 0x151c4a74291913e 0x103433682348547 0x18845fd87950f26) (w 0x1fa44e6851104fa 0x2c43f784531452 0xd9424e81cb059e 0xbb6000880485c7)) (q (w 0x61c31e814d0a3d 0x1fac0b88a0916fe 0x2b2c51487df0fd2 0x11c41c684b905da) (w 0xb8c24e800108e6 0xb3c4b989bf1436 0xe0c5c2414d88a6 0x153422987e9182e))) (q (q (w 0x201431088010a8e 0x43f7814d0fd6 0x27bc16182cf093a 0x2454145414d83ae) (w 0x15c45ea41718c42 0xe34236864903fa 0x4ba145c30d12e6 0xb8e5c48127041e)) (q (w 0x1fb2151c2a312bd 0x784289417182e2 0x1dfc242828f01ae 0x143c5f48339074a) (w 0xbcc08487ea85e7 0x2d401b87ed061a 0x19b422981710162 0xbb40e586210f26))))) (q (q (q (q (w 0x5343f781d7093a 0x12740db85110002 0x28a201bc49d1452 0x58c3f04109893a) (w 0x1f7c13d8bdb0f42 0x2c425c84cf0542 0x1fac519846f0b26 0x7428e838d072a)) (q (w 0x143c307819d184a 0x114c3f681b70fd2 0x1e544df879f0e0e 0x127417680010c42) (w 0x42401b814d03ae 0x424e8804806f 0x11c438582fc8213 0x15c45e8414d88de))) (q (q (w 0x5c61ca82f082c7 0x2c9a0ebcb010191 0x13042b581f30ef2 0x25cc4df8453079e) (w 0x532150c6210f2a 0x25cc33689830abe 0x1e52176c9cf137e 0x157c0eb42f19512)) (q (w 0x3f607e89da85e7 0x18843c9866d1306 0x157c07e81d685f3 0x1e4c4e7866d1306) (w 0x188431382a10f2a 0x144401b85b108a6 0x114c07e41098212 0xa8428a8b2681fb)))) (q (q (q (w 0x25cc4df84c103e6 0x24a0f9c6210f2a 0x149c06440938212 0x1fe440481f30ffa) (w 0x157c2d887950212 0x201433680370126 0x18843c989830002 0xc8a01bc49d08a6)) (q (w 0x24e0a68973137e 0x4264a28551113d 0x5362af89cf03ad 0x24e4b989bf0125) (w 0x862150c0110665 0x80454242198202 0x1e7c354831514ba 0x1e5a17dc79512e6))) (q (q (w 0x448742fd898a 0x101218cc91f061f 0x148203cc0790b12 0xa4488431f8736) (w 0x102c4ed43218002 0xcf617d86208647 0xa5400683d908d1 0x2012006c5f711de)) (q (w 0x1c413242958942 0x126c01b896084cb 0x258416d829086a7 0x6c45c94357900a) (w 0xa8c148835711d6 0x82c4b0429192c2 0x22c1b386fc8417 0x130c33a81d70686))))))) (q (q (q (q (q (q (w 0x11c447285950976 0xe940208c2f0a6a 0x2744257896b03b2 0x1aa44df866d1306) (w 0x1e7c3ca87930f3a 0x143c00e86211176 0x186c105889f0212 0x114c48389590a4e)) (q (w 0xaa41a9893912c2 0x152c164889e8117 0x22c4a7880512c2 0x253c2968ba08117) (w 0x18840d881970f26 0x258404588d30682 0x152c16d889e8117 0x6c64b08805129e))) (q (q (w 0x2d0420f810b159d 0x2c460b83790e5a 0x37c026882505fe 0x227c16888bb014e) (w 0x12bc4b5804105b6 0x274419b834702ce 0x1aa44df866d1306 0x1e740c988430e0e)) (q (w 0x9743cf87950f26 0x220c48389590c42 0x24e44b0880508a6 0x234c0d8852706a6) (w 0xa4404588eb058a 0xb14402408b900a 0x42e1a9808b0d12 0x2e2408686711455)))) (q (q (q (w 0x107c25c812f0252 0xbfc14b872d080e 0x37c05880bd1672 0x241c4ac88bb009a) (w 0x1c1c084868708a6 0x27444c1879f0d52 0x253c0c983470f3a 0x97442181670a96)) (q (w 0x8d4402808b0d12 0x19b44b584af0082 0x42c46986210f26 0x25841a98939113e) (w 0xd4c045868905a2 0x2e407c404d900a 0x131c555846f09fe 0x8d4020804d104a))) (q (q (w 0x19b44e884af12d6 0x1e543c9879d137e 0x154408588d30c42 0x24e44b08453113e) (w 0x22c34482db06a6 0x13614a880506a6 0xe44336808912d5 0x2ce44308a230de6)) (q (w 0x63413e8453035e 0x13424b891a8113 0x22e40284911256 0xa3431b845f0221) (w 0x81c06d81f51456 0x31c28788830c36 0x201205cc60d02e2 0x136457c40df892e))))) (q (q (q (q (w 0x42651387f481f3 0x1314085c45308dd 0x2a740d286448223 0x1c437a412f8c4e) (w 0x22ac22982ee80e3 0x1fa430d850f0922 0x1e4c4c1866d1152 0x22ec01c88b90c42)) (q (w 0x22e40e587c70466 0x6963f484970072 0x6943f482a91431 0x22e42a58a18834b) (w 0x69445882a90072 0x179c33541a58fd2 0x13fc1f786408363 0x11ac4cf41d78992))) (q (q (w 0x81e5568b0683b3 0x157c4b781f30191 0x176c22b89f08417 0x284408c8184851b) (w 0x13fc205834b025e 0x27ac4a489db12ce 0x229445986a703ae 0x1e744e887931306)) (q (w 0x1e544b98a9d040a 0x189c17e84c50c42 0xe445c81a51142 0x8cc45d81d91152) (w 0x941154119915a 0xdc24688aa825f 0x22e408c81d91152 0x2f3c54e40398072)))) (q (q (q (w 0xb443fa41198b2a 0x20644e8807d11b6 0x7ec35941a5923a 0x28d41a48b170a06) (w 0x274404683270446 0x1e4c3ce871b1306 0xd140a989f70f3e 0x7661928038811b)) (q (w 0x4a111c3f113a5 0xa418740138086 0x3262af80c88457 0x8ce495804d1235) (w 0x2fd2148c2d30071 0x16ba151c5e70bc2 0xdc42e685d5047e 0x99c4dc8bf2847f))) (q (q (w 0x41435480ca85df 0x60c3e287470e8a 0x9f422981af098a 0x1a141f7857a8197) (w 0x5aa187c4c51382 0x13142bd89cf07de 0x10c44ee822082d7 0x25dc0ad87ab085a)) (q (w 0x2f40b589790c82 0x1b443bb830f016a 0x21f417781af0196 0x114c0f287ef0c4e) (w 0x8cc065c4c504fa 0x11ac24787f50142 0x1fac3f387fd06ca 0x128416e8291058e)))))) (q (q (q (q (q (w 0x13fa0b5c61f132e 0xeac5fe840f135a 0x6bc39685450e96 0x114c3f7827d0112) (w 0x1faa044c627098a 0x2841198089058e 0x264c235848f0fea 0x128416e87e702d6)) (q (w 0x15a044cad50522 0x10409b416b9592 0x4ac18a8307045a 0x2d3c5b080b5017a) (w 0x44c20d8627166e 0x1fd2089c4c508a6 0x87c118412b891e 0xd2c113859f0366))) (q (q (w 0xa40008916826f 0xc1c31587968367 0x87e248892683cb 0x249a113c3f30e45) (w 0xd942a884910196 0x245c4af880112a2 0x32e044895d00f6 0x200406582db1135)) (q (w 0x9c28c87228197 0x26fc50482e508ea 0x2842116c6210f2a 0x1c1c3cd81370b3a) (w 0x8c63c989830f3e 0x32c40081b3043d 0x20042f7808912ba 0x249c01b89168197)))) (q (q (q (w 0x2244ae848d0926 0x10240aa873a843f 0x1a9c25789e10a72 0x7cc47f896b09fe) (w 0x27443c9866d12e6 0x26fc3e280250f3a 0x114c5bc86210f2a 0x32c0d9895f098a)) (q (w 0x2244ae821f126a 0x1ec48b40cb924e 0x1244400407b8196 0x131c353407b80f6) (w 0x55615d80388197 0x1ec46782c51001 0x87e27982f480f7 0x4fe0a18423027d))) (q (q (w 0x50e3f980370fe9 0xdc5ec42bb893a 0x124c0a142dd963e 0x2974100829e85df) (w 0x132c40b4201862a 0x12e457c42f5898a 0xc9624587f4861f 0x40a193c2e70911)) (q (w 0xc8449041038586 0x9be137891c8687 0xb1416182750129 0x14125434580f6) (w 0x70427c82c50766 0x247a0e0c2930b4a 0x704029422b8456 0x55403d834515de))))) (q (q (q (q (w 0x5b4162808680a7 0xd140aa829300a6 0x14e08182c300f6 0x49a081c4c907c9) (w 0x164c0f383ff0296 0xc345cb85710a1a 0x123c11941278072 0x11e417140b98172)) (q (w 0x12e40af86a50a3a 0x2d4c32287bf0ae2 0x1c6c4b987df03da 0x1f843de87b50122) (w 0x1f9c313826d13b6 0xc341b286010932 0x12843f940918072 0x276a048c0910297))) (q (q (w 0x143c308859516ca 0x131400e8039061a 0xb2c00e85950122 0x24605c850f0c22) (w 0x192205cc593172d 0x85c09682f50e86 0x1d820b6c5710a1a 0x4b417a850103fa)) (q (w 0x14741088187041e 0x52453880b902da 0x14ec2108425056a 0xe541df85ad09d2) (w 0x2b400680a503c2 0x143c30886150152 0x8cc186828f0942 0x13ec04882cb092a)))) (q (q (q (w 0x3600e80390c02 0x7a40ff83d50171 0x342fe8639020e 0x143c308801d0c2a) (w 0x180404882cb051e 0xf6415b81fe801b 0xce4199800d07be 0x24428786010c2a)) (q (w 0x49c3ef400d891e 0xd942628ab70fce 0x68c01887f30072 0x123c18f88010466) (w 0x34250849501f6 0x7428786010122 0x24624780a0801b 0x12542508c71001a))) (q (q (w 0x2961638868801b 0x3656a800d18e2 0x139a03dc07b11cd 0x12bc4ed896b0082) (w 0x2b654087488153 0x125424780a10465 0x4aa05ccc71059a 0xa5a07dcc71059a)) (q (w 0x1d2c2af84830082 0x2d405e87490f6a 0x1314229869703fa 0x2940c6830d132e) (w 0x149c30f87e70ff2 0xb0401c8ad5001a 0x2e463882cd05c2 0x104617400d81f6)))))))) (q (q (q (q (q (q (q (w 0x29630f81088083 0x2e600087c50099 0x1ed44df810b132d 0x2dc42ca838d0cde) (w 0x15cc31f87f916be 0x3ee313861f0ae2 0x8d423780250151 0x1eac336898313ba)) (q (w 0x131463486410f4a 0x3424a87f308a6 0x3ee07d80a98c4e 0xbac3d285b50669) (w 0x22405480fb0c8a 0xfc13f40a98c4e 0x2e04552829d01f7 0x9f41a087070d52))) (q (q (w 0x2e1c60487c4820f 0x26143da830d137e 0x131422987ef13d6 0x49e18889848217) (w 0x9f415780fb0559 0x4b606c81ac81f7 0x27aa0a4c27d0399 0x5b618681490f7a)) (q (w 0xa643f783150509 0x4ac1698004831b 0x1fb20d1c4a10fda 0x68c40284c50152) (w 0x12840958ad50942 0x1fca054c61f132e 0x340ab84950216 0x2b52095c0a915aa)))) (q (q (q (w 0x294400680a90216 0x340548ad5098a 0x12843fa812b1326 0x2a61a0816c801b) (w 0x27a006c48f0019 0x139440c412b8a1e 0x36006829482af 0x125400684a10121)) (q (w 0x2460088250801b 0x5b600d80170541 0x68e46c800111b5 0x24ca048c0170121) (w 0x63415841ad8602 0x63613e87070d52 0x1cba0e0c2d70071 0x15e439941cd952e))) (q (q (w 0x2dc5fd86950d8e 0x191c2eb86290166 0xc5c5fc879716fe 0x25cc3cf86a904fa) (w 0x5ec3cb40b38f2a 0x1e4c33683170166 0xdc249888c8167 0x12345ee889d111e)) (q (w 0x273c0f98092816f 0x1f9a049c4c50c4e 0x614508417b8922 0x8141a781330646) (w 0x1e5c28084ff03ae 0x13143138a9d12ce 0x1e744e8879512e6 0x18843c989830692))))) (q (q (q (q (w 0x7864f280388267 0x114c44f81f10125 0x5ec44780c3095e 0x1e543c9866d1306) (w 0x22442d8846b0c42 0x24e5ee889d016e 0x2de4b38b330501 0x2fba069c0d30071)) (q (w 0xc3434b41e78516 0x2564014891283d3 0x81633f821a83ff 0x1202108c2d10071) (w 0x85e33a89710a5e 0xe210dc32b0071 0xa9c01c424b8582 0x9b6307803884a3))) (q (q (w 0xe213fc2cf0071 0x66c01c428185aa 0xa1615e80388337 0xe2145c2bf0071) (w 0xa2401c4287850e 0x6760ce80388513 0x69a0d0c1a10071 0xa9401c41a78526)) (q (w 0xa861978038852b 0xe2152ca7f0071 0xa4c47740af815e 0xac61498c22854f) (w 0x1209ec13d0071 0x1bc01c40058526 0xce019803880df 0xe200ec01d0071)))) (q (q (q (w 0x28f44284039834a 0x3448841a58722 0x9f45c842939232 0xade24e87f4856b) (w 0x282215ec1750c41 0xa7a15fc0bd0316 0x1aa43ca80bd18c2 0xd1c29242c18f3e)) (q (w 0x274405984fe858f 0x18843cb879d0ace 0x2ce18b87ef0996 0xb2e41a8001106d) (w 0xa4e14980011241 0x19b4432802f090d 0x1534487402f9306 0xb3e0d58196859b))) (q (q (w 0x167426484bd1631 0xb4631386450c86 0x1320ecc1d904e9 0xc5c575404d8002) (w 0x11d4111822c85a7 0x8b2111c627098a 0x3c64df82e501e2 0x74e50d89bf03a5)) (q (w 0x24aa116c4971215 0x55e186830b02ae 0x247216ac19d0a3d 0xc340f342d7856e) (w 0x18820f3c4c503d2 0x132c3cb408d811a 0x55e0ab88da85c3 0xb8e18b84cb0d45)))))) (q (q (q (q (q (w 0x49618b80590249 0x51a171c2e313dd 0x24415383890872 0x51e1cc81b908c2) (w 0x3e2153c54b111d 0x2fc402c845f01a6 0x2dc16840f9892e 0x2c4313859d0402)) (q (w 0x12f422f815115f2 0x2fc43fd87bf0992 0x25cc4c188050ffa 0x1e7c3ca87930d52) (w 0x14443f780f90c42 0xbdc25c85b1092e 0x10a422684410872 0xd0a0a8c429131e))) (q (q (w 0x544153c029054e 0xc40d341518916 0x2a7425c8af901f2 0x18844c7879512e6) (w 0x16fc04585350bda 0x2f4406385710afe 0x18340a8850f173a 0x110422684290732)) (q (w 0x13e2063c3c10872 0x2e745e885bf03aa 0x31c1e083990c1a 0x2c450489cc82a3) (w 0x2a745a984b915f2 0x31c0ce81870396 0xb4607985710c4e 0x40c58780b10401)))) (q (q (q (w 0x1f7c27f89db09b2 0x260c4e886830ff6 0x1e7c3c9879d0d52 0x4540798a550c42) (w 0x125c30682d10a36 0xe6421c84410852 0x6740c387ef02a2 0x2c418740f3818e)) (q (w 0x263a168c29f03fa 0x4943ef40f981f2 0x8c2092c4b909b2 0x1fac313820104fa) (w 0x1e7c3548b010ff6 0x1e4c4c1879512e6 0x2732100c4c90c42 0x2a740ef82010552))) (q (q (w 0x20f40928af90162 0x1e54354897301f2 0x15c425286210f3e 0x3cc4d2851f022a) (w 0x113421484970fde 0x31c0e584390882 0x1fd2063c1510732 0x122c06388050052)) (q (w 0x117c04840c7892e 0x31c06a409188c2 0x124c22084390122 0x1e5435482d0818f) (w 0x3ce18686210f3e 0xae206ac49301a9 0x11e1e58049008e 0x147a024c04f00a1))))) (q (q (q (q (w 0x34a027c5830342 0x114457c80b1053a 0xbc06481870556 0x259c043854b173a) (w 0x1aa433689830fbe 0x12e426584c9097a 0x18840e2879f0f26 0x35440287fd0fce)) (q (w 0x14624b857f0ae2 0x2be40588a0901a5 0x1dec0c384070122 0x1fbc2d885110236) (w 0xd2c2a5848b1246 0x1e4c4c189db12ce 0x132425e88190c42 0x223c0e284b90996))) (q (q (w 0x35424580511256 0x1462bf85810ae2 0x9f419e883d0461 0x12f426486270fde) (w 0x18843ca8973038a 0x122c24b87f481f3 0x4961db83ca822b 0x2e7410181db0efe)) (q (w 0x3e417f87fb044a 0x1f7c13f816114ba 0x1ff43f087ed12e6 0x7143ca84b90996) (w 0x125c1cc825d0c42 0x2eec0288571018e 0x15fc40280d5022a 0x3fc0ab4051892e)))) (q (q (q (w 0xa440240f99256 0x75c05b40f981f2 0x1fd43fd84590b3a 0xcf44b4870b0f12) (w 0xa6425c80f90c4e 0x25cc4c189d115f2 0x1e4c3ce80b10d52 0x1884504879f0f2a)) (q (w 0x122c24b82d504fa 0x2f4406a87ef018e 0x183428d85090bee 0xe64028851f030e) (w 0x18340288bd1010e 0x51a028c4970732 0x25cc5ae40f988be 0xc343ca818701ff))) (q (q (w 0x12e41cc862101e6 0x1fd4014880508ee 0x1444e684970916 0x2e7404340f38396) (w 0x7120a3c49701e6 0xebc04341518ae2 0x84c0d3802b0796 0x138c26c8bf1155a)) (q (w 0x7f44c183170fbe 0x201431087950f26 0x3cc25c80c70732 0x51e0a38187092e) (w 0x15fc0148bd10475 0x122c1cc860d028e 0x58c46440f381e6 0x51e443854b038a))))))) (q (q (q (q (q (q (w 0x234c0a3815105a9 0xe6430688c30052 0x3cc25c80510916 0x172c4c18aac828f) (w 0x71431085710f26 0xa9c344808b0972 0x51c00e8155050a 0x31c24984950916)) (q (w 0x1440b740f381e6 0x11e024804680a3 0x1aa433681890539 0xe94310879f0f26) (w 0x76c1e540498fea 0x2c406384970092 0x160c0d381870916 0x269401883990a36))) (q (q (w 0x7240d340498c1a 0x165419b80d70426 0x454337867312f6 0x19b44c1829d0bb2) (w 0x18843cf87930d52 0x1240588051018e 0x11a018c031030e 0x314339838b066e)) (q (w 0xb8c3c987df1306 0x17e42f580b10c42 0x12402880c70c4e 0xe64018895b100a) (w 0x1f7a024c49701aa 0x201402480d105c6 0x256c05880d5092e 0x8ea018c3990062)))) (q (q (q (w 0x18843c9866d0902 0x36c01583cb074a 0x114404880f9033e 0x2be44d28aed0bda) (w 0xe643068031161e 0xae07980c70916 0x109c2ca8b771009 0x30b41e584f7008a)) (q (w 0xe2402383b1066e 0x17b423080910afe 0x2be428d8aed027a 0x125c30681b9161e) (w 0x13c07980c70926 0x14401582870732 0xa5425a40318916 0x18342bf895b0a36))) (q (q (w 0xc401580f30732 0x71426587de8093 0x13e2f5851b0ae2 0x300c027804700dd) (w 0x183431087931306 0xa1c1cc80c7092e 0xac06a803101a6 0xae02480df00a2)) (q (w 0x265a018c373047d 0x200a023c46b0056 0x6841284049892e 0x1462a3805c809f) (w 0x226a02ec30103d5 0x97c44680510126 0x1be0fc8a8480a3 0x24612f817b0185))))) (q (q (q (q (w 0x7144c185b30cdd 0x224431084c50f26 0x189c0bd888f006e 0x24c44d8091113e) (w 0x97c446800d113a 0x27ba028c051112a 0xc2c529409183ce 0x2a3c01f897c8127)) (q (w 0x30e2ec8bf8807f 0x1b9c35b8b330519 0x42c02640c588aa 0x3464eb8250818f) (w 0x200a06ac0bd0349 0x1fd405080290936 0x14206fc48d093a 0xac43f940f385b6))) (q (q (w 0x260c2bb8a8e81f3 0x33a085c34b0dfe 0xac01640cf892e 0xa14028402b8a4e) (w 0x4f61a08174822b 0x51e1a5833d04a5 0x1e520aacb451181 0x2de431085d70ece)) (q (w 0x1f4400087d282af 0x5d617886208003 0x1420bdc1d30f29 0x4844374189833a) (w 0x446088804c8243 0x67618b84cb0c8d 0x1fda04ec0230139 0x126c43f41a582b2)))) (q (q (q (w 0x21c00e80948393 0xa2c1258803050a 0x230c014826a810f 0x6e60dc8384812b) (w 0x74e02885511209 0x124c39c80370391 0x7261c2848d0eba 0x74a0edc2450709)) (q (w 0x1f940e9c1cf0942 0x6e40efc737070a 0x1eb40eb80c88373 0x28b433689830ec2) (w 0x114c252873d137e 0x19c413b83e70222 0x6042a5886f1902 0x73c02840c98c4e))) (q (q (w 0x1ce40ed89050192 0xe141c687310372 0x16dc3aa81c90f0e 0xccc1c58b0d03be) (w 0x840e987368193 0x863aa877f0192 0x1e620dcc48b0eb9 0xf741f18029092a)) (q (w 0x6e43aa802107ae 0x6e424882628373 0x841ee83d707c6 0x12343c340218eaa) (w 0x86010877e8373 0xa4a0e4c04d03fd 0x6943df41cf8686 0x28e051804c834b)))))) (q (q (q (q (q (w 0x132004c00904e9 0x158436b41d38e96 0x77e0f9804c83b7 0xa8a089c1130099) (w 0x53c06541eb82c2 0x1e0c580068197 0xb4c3d6845318ed 0x1420a7c04d0c4e)) (q (w 0xb0c028418b84e2 0x7e613f805083e7 0x1420fec27300a1 0x1ac02841ff84b6) (w 0x1b6036805080d7 0x14202fc05f00a1 0xb24028419b8336 0x6ee0dd80508403))) (q (q (w 0x1420dfc1bf00a1 0x66402841bd837a 0x67e0cf80508333 0x142033c06700a1) (w 0xa0402841d583aa 0x1460e080508407 0xba20d3c1cb034d 0x2c0405b41c18396)) (q (w 0x9b40c48520816f 0x1d4c079877e8397 0x7aa109c79503ce 0x84c31041eb86aa) (w 0x841c580c90396 0x72c02387388397 0x2b920dcc1b90666 0x6e42a5876d0c32)))) (q (q (q (w 0x6e61c380210716 0x6e60dc848f1209 0x2c220e5c1bd0a75 0x12443bf421380d6) (w 0x5fc0c081dc8463 0x246048875283bb 0x776087818b03b9 0x8c63c3823105b9)) (q (w 0x146a11dc5510405 0xb743c384c502a2 0x8ec39b826d0372 0x43c1eb83e307ba) (w 0xe2c06480210422 0x82087c4970e72 0x43c24b87390122 0x1ba4082875c8123))) (q (q (w 0x2f405a81b9031a 0x88c0bf8187006a 0x26fc4b9851f0ed2 0x1e542b882c50e0e) (w 0x71418a83070f3e 0xdec0488ab30c42 0x43c06480e10e62 0x125c39c84c50e6e)) (q (w 0x21c409040918042 0xdc3ae81b90302 0x1ce439b80910f0e 0xf2a048c551092e) (w 0xe1c064806d0606 0xccc0ee8021098a 0x8624b87390122 0x8c2036c61b0395))))) (q (q (q (q (w 0xf5c1f183dd0042 0xccc24b809103ba 0x8425089048043 0x24609380c68043) (w 0x47a010c0210efd 0x31ca064c6330652 0xc0ca40e1801a 0x1a7435880e70daa)) (q (w 0xa7461083010612 0x3ec15781b50536 0x1aa4383827d055a 0x39e1868b7e8007) (w 0x11604d8045012d 0x25e40280290fe5 0x26e1db81bf09f1 0x43e287819f1541))) (q (q (w 0x11fc13782f91271 0x24dc24b890d08a6 0x74299411f8942 0x24dc08f892f0402) (w 0x130417941218942 0x19b424b890d08a6 0x2d4c1fa87931306 0xc343cb879512e6)) (q (w 0x48416288dd0c4e 0x11fc13789390c42 0x48608f84a1126e 0x49e10889e911b9) (w 0x18843c989830c4e 0x9bc49c8121118a 0x54623f84a1126e 0x42c5d389491839)))) (q (q (q (w 0x26d42298151067a 0x47c31389310a22 0x18843c989830f2a 0x9bc49c8121118a) (w 0x546250893708fe 0x1e0431385730155 0x13344db40ab8826 0x25cc49880ab0c82)) (q (w 0x54449689830f2a 0x189c3c9810b067a 0x24e408f88f30c42 0x11fc250893704de) (w 0x26da055c121118a 0x19b4055855f08a6 0x24e431087931306 0x11fc250893704de))) (q (q (w 0x18843c989831292 0x128449b8121118a 0x18843c98983024e 0x24e43138121118a) (w 0x128449b847f04de 0x9c0128a0a8157 0x2dfc1838006804b 0x1e7c35487071412)) (q (w 0x143c4e1411f8c42 0x15fc41080088243 0x44010412784c2 0x1472008c01b002e) (w 0x5e303858d0332 0x94200dc0ab1239 0xcc010827b0336 0x2bc06b80f5055e))))))))) (q (q (q (q (q (q (q (q (w 0x1cc040816c8067 0x42022c0450132 0x2fe40784073810a 0x206310879504fa) (w 0x1e4c33687070025 0x39c0bb802304fa 0x4e310879f0d52 0x14741c685f901a1)) (q (w 0x15c4055c26d0a3e 0x35e2a3892681a3 0x5d43ca838d01fd 0xbfc06840f18c42) (w 0xfc0fd81ac81a3 0xcfc5d5821d06d6 0x1fda07acac302a6 0xe340ab40ff8036))) (q (q (w 0x9b428e85210ae2 0xbf20a8c50f0312 0x1ba20abc3070c56 0x1fbc0c7869503ca) (w 0x5d607b87ea82db 0x13e136821b009d 0x1fe20bbc28912e9 0x69a0bfc8df0422)) (q (w 0x2744591407780ee 0x5401041818f3a 0xb82007c019001e 0x1cc04c4015862e) (w 0x4200cc15f088e 0x7f42238019087e 0x11d401286928033 0xfc4f880fb0d6e)))) (q (q (q (w 0x960c7827d0fde 0x21403884f300c9 0x3c0af80f7087e 0x99c2b781da80cb) (w 0x1ce248880280e3 0x3ea00cc15f0031 0xd0401e836b13fe 0x6362fa81b08133)) (q (w 0x27a04cc09914a5 0x33204fc58b096a 0x66e0de806d0bf2 0x4203bc07900ed) (w 0x1e62bf8171011e 0x1de1ca80770ce1 0x67e46e84c511d5 0xd5409d41ad91b2))) (q (q (w 0x4ee007820502c2 0x6c64a784c51221 0x4ea0daca2f0fe5 0x3c102832903d6) (w 0x6e602489188277 0xd520dfc00f03e9 0x3c54941cb801e 0x79600782a483bb)) (q (w 0xb9a0b4c00f02d1 0x3c59541eb801e 0x7f60078c2c83eb 0x302102c00f0411) (w 0x3c13040c1801e 0x86e00783268413 0x49a0ecc00f03b1 0xc14025400f801e))))) (q (q (q (q (w 0xad414e810b0626 0x24a025c27d0176 0x24e07c87df046e 0x15b205dc48f00e5) (w 0x6f40bc4127874e 0x2ec067896082f3 0x2b44b540cf9006 0x200c3138991098a)) (q (w 0x2b606780bb1252 0x264210ec98b1005 0x1c14c4223898a 0x1e13e80dd1292) (w 0x2e425781350081 0x1c02489190226 0x260c4ee896703de 0x1eac38386a90cda))) (q (q (w 0x88c32287af0f4a 0x255448180cf0c4e 0x2b440180bb1252 0x1c0c01a40ad843a) (w 0x6bc0c140dd83de 0x6e413e845318d2 0x23444c580dd0dd2 0x25744aa8903058a)) (q (w 0x200c47480bb1252 0x2b40678315060e 0x6e616288d0826b 0x10c40ed86a910a1) (w 0x270434281050e8a 0x56c0c187470172 0x114c2628113035e 0x240c09880491232)))) (q (q (q (w 0x189c18b81350b62 0x1bb436986e904fa 0x2ec494821d01ba 0x33c1838955062a) (w 0x1f3c42040ad815a 0x33c05d8929015a 0x2b640188e90372 0x39c14c80e30139)) (q (w 0x1ef406386a90472 0x33c18689eb130e 0x24a4056827d0682 0xd7c041409d8176) (w 0x54c08989908107 0x1040f440c79082 0x28c18684c501d6 0x24a40988991009a))) (q (q (w 0x2b404e88030176 0x24a44aa8903018e 0x19ec05688030176 0xa64030829c813b) (w 0x2b624d809c80c3 0x42063c4950139 0x128404e40cf8876 0x246c25080a081c7)) (q (w 0x27405d80a5009a 0x17c01040a1818e 0x5140df406780ce 0x25cc56b8220818f) (w 0x1ed421783a9137e 0x2d405e81cd0ada 0x165c634812713b6 0x38426284530c4e)))))) (q (q (q (q (q (w 0x3fc0848997013a 0xb7c05087ef0176 0x2fc24040a1813a 0x38c40040bf8906) (w 0x2a12050c0ad0142 0x39e13e829b01d2 0x1fb2074c0470ff1 0x27400687fb07c2)) (q (w 0x27741c6811081d7 0xe940d287ab0426 0x1314051811314b2 0xc343fe87ef01fe) (w 0x2842d880890fda 0x4244cb804d013a 0x28e04e849b0176 0x1d2405a80bd017d))) (q (q (w 0x3ac01e81e703d2 0x343fd8453098a 0x13405187f9061a 0x1fb405d8109132e) (w 0x27405085b10112 0x28605d80ad01fe 0x1fec05085450145 0x36071809d001a)) (q (w 0x253a04ec03f1265 0x37c40240a18686 0x2b62b189da8147 0x2f0a05dc09511a5) (w 0x31a037c30900de 0x27455240bf8396 0xcb4010409d8682 0x10c415940c7821e)))) (q (q (q (w 0x1ae035801881bf 0xa0c2fc803b1759 0x6f43d180f709f2 0x13cc05f403b8766) (w 0x58400b81bb084a 0x143c4388b07047a 0x2a940d5844a802f 0x260c3cf87070682)) (q (w 0x110c06740bf8f26 0x181c0e38078819f 0x440f5821e80f3 0x38e2db86710bee) (w 0x112075c1c91245 0x116031802100b6 0x16e4b980c317e5 0x112031c0470429))) (q (q (w 0xbf44dd4045819e 0x12343fb800d0c4e 0x56c216816a8187 0x140427f89db030a) (w 0x75c35886cd0fde 0x27440f186c30202 0x1e744b989830216 0x188405a87950f26)) (q (w 0x1ff40f987eb0102 0x1fb418383150c4e 0x6d43f98317061a 0x1fdc06183250c76) (w 0x4cc00687f5091a 0x12343fb83250fe6 0x343fa87fd0fde 0x131c0bd86208103))))) (q (q (q (q (w 0x122c05ac7f301f2 0x30e3fb800d0fbe 0x332067c3b30335 0x6540ea829904f6) (w 0x33c016851101c6 0xcdc19d86b10daa 0x1fac127824906d6 0x2645de871b0d52)) (q (w 0x1efc0d2879f0582 0x118c3f9806b0c42 0xf43f080c30916 0x1fdc402800d0ffa) (w 0x1fd44008081091a 0x1f7c19280b4807b 0x343fa848d0fee 0x72c2c380308133))) (q (q (w 0x58400883790a62 0x264388832908c6 0x1fb433f818b0fea 0x20040408805007a) (w 0x30e06589ba8063 0x42065c00d0fbe 0x139406482051796 0x326388867f0c12)) (q (w 0x24240c1819111f5 0xfc5bf8a850692 0x65c38386a91306 0x1fcc310879f0f26) (w 0xca400487f90192 0xc43f0834d0196 0x1fb40c580530fd6 0x343fe87ef007a)))) (q (q (q (w 0x20424687f7100a 0x29a018c7f51002 0x10c438389bf018a 0xacc3cf8795085a) (w 0xc943f984c70c42 0x4c40b487bf00b2 0x12343fb87fd0fde 0x1fac17f88010626)) (q (w 0x1f7c18587ed00a6 0x1fd404088050062 0x30c3f0403d801a 0x1fdc00687df007a) (w 0x9e201ec7f5091a 0x2f142f885e30eae 0xecc0de806d1902 0xb6016800c80b3))) (q (q (w 0x2bb410d84f30ead 0x3342fc85fb031a 0x38c0cc81fd03aa 0x16401686070afe) (w 0x118c3f581750c3a 0x130c124822e805b 0xb41a0802506da 0xc2418081a511ee)) (q (w 0xc417f87fd0fde 0x1ac3df87f30262 0x1aa4383871b08c6 0x27443ca89bf0f3e) (w 0xf424586210f3a 0x20424687f7100a 0xb600687f51002 0xde425c83370049))))))) (q (q (q (q (q (q (w 0x19fc0b0813b0fd6 0xb43f6818b00a6 0x1e5438386a9137e 0xc417f86210f3e) (w 0xf424587f30262 0x1fd44008081100a 0x1fbc0464025801a 0x12343fb800d0ffa)) (q (w 0x8a42a18b68805b 0x25f406a890901b2 0x1aa44df8983007e 0x1e543c981970e0e) (w 0x1fcc310834d0f3e 0x2406487eb0ff2 0xb43f6818b00a6 0xbfc01e80250fc2))) (q (q (w 0x200404088050062 0x9600687f50fde 0xb63ef80b50019 0x7cc3f5854d0095) (w 0x2aac23a85d7004e 0x1e543c986a9137e 0x131c31086f70f3e 0x1fdc19287f301f2)) (q (w 0xc5c18587ed0146 0x9400687fd0132 0xec0db40278fbe 0x942d8800d0fea) (w 0x1b0c08081848063 0x2dcc0c781e306ba 0x55c17d8a9d0216 0x1ff43f78627098a)))) (q (q (q (w 0x260c3ca8973137e 0xee00686210f26 0x2fc3f680171451 0xec40286210766) (w 0x122c3f980310fd6 0x4c412c87f70b62 0x1fd40128027022e 0x27c0084017801a)) (q (w 0x6da013c6070eae 0x3401285b1002e 0x6f41218a28802f 0x3401285b10fd6) (w 0x2a3a018c7f50766 0x16540d589090e06 0x28a41a68b0710e2 0x1f8401285b10062))) (q (q (w 0x6dc00687f5002e 0x5e01285b1001a 0x5c012c47f05dd 0x892018c7f7001a) (w 0x12e417f817d02c2 0x13fc01087f301ce 0x7c4191801f03a6 0x51c3f680570d36)) (q (w 0xbec01780431292 0x1fac13e8bbb046a 0x19cc2ca809b02f2 0x27443ef81ef13b6) (w 0x1c1c354866d1306 0x1e7c3c9879d002a 0x1fbc31380310c42 0x149c2d8800d0ffa))))) (q (q (q (q (w 0x1600b8005100a 0x1fca00fc0fd0099 0x143fd801f0056 0x18843c989830cda) (w 0x492002c00d002e 0x6743ef80c700be 0x29f408e857107fe 0x143c1cc860d0a36)) (q (w 0x18843ca8973000a 0x28a431d800d0062 0x1faa010c00d000a 0x53c099803b02f2) (w 0x1ff43f780210fe6 0x18843c980051002 0x8600680170062 0x260c010872f0ff5))) (q (q (w 0x200400686210f26 0x13404b4005800a 0x3400b80050043 0x5e0068551000b) (w 0x12015c48d0fed 0x3a2018c00d041a 0xac0a180050aa2 0x1427a87f7001a)) (q (w 0x1d5c060402b801a 0xa7c3df80b100ca 0xee015800503da 0xf6006854b0009) (w 0x260c01e82070ff5 0x1fd401886210f26 0xbfc01d403d801a 0x38c0c3871b00f2)))) (q (q (q (w 0x1ff404687e108c6 0x26fc60387df0fde 0x1e7c35487f30f2a 0xac00680470c42) (w 0xc402987ed00fe 0x343fa80051002 0x1e201dc03d100a 0x30140a487fb05fe)) (q (w 0x1e7c38380930682 0x1401580470c42 0xca4016403f801a 0xfc3f6800905fe) (w 0xf4402803b0fd6 0xac3fa8031008e 0x152c0a640099002 0x1fcc0ef84530c4e))) (q (q (w 0x19b44c1801701d2 0x8431087950f26 0x3400288010012 0x1600680050aa6) (w 0x127400d4009892e 0xae0028491002f 0x4a016c2011185 0x18843c981730166)) (q (w 0xaa009c02b001a 0x10c03a403181ea 0x8c3c9866d0e0e 0x1aa413e829b0532) (w 0x8e00686210f3e 0x82a01dc0f30009 0x4f446c88db08a6 0x1e4c4c1866d0c4e)))))) (q (q (q (q (q (w 0x18843ca897310da 0x2f414b403d801a 0x74c05c818f182a 0x23640d688db08a6) (w 0xf4313813d16e6 0x260c3ca89bf0c76 0x3427d86210f26 0x174126809c807b)) (q (w 0x297c0c9890b01f6 0x68c018834100de 0x260c01e823301d6 0x1e4c38d87070d52) (w 0x149c01586210f3e 0xc6006827d0012 0xc401fc4910009 0xd8446040318076))) (q (q (w 0x1e544b98201117a 0xac0048031000a 0x2ea021c00d0c42 0x14021804b8402) (w 0x25aa018c00d0062 0x26fc33680b90082 0x188409987950f26 0x8cc020c7ef001a)) (q (w 0x9ac46081d31196 0x124401d80308087 0x4c4704031800a 0x862009c031129e) (w 0x167408180b70d8a 0x8d40118949028e 0x1fbc00987cf067a 0x189c006867313b6)))) (q (q (q (w 0x232409e88e08027 0x7c00988c08047 0x274443681d70046 0x28c44b9866d1306) (w 0x18843ca87930f3a 0x340048031002a 0x4e01586270c76 0x65c3368983042d)) (q (w 0xd0400686210f26 0x8cc05080bb0346 0x2400680310026 0x1040e940138076) (w 0x141008012802b 0xd0415e800c8027 0x7c07988da803f 0x140168013000a))) (q (q (w 0x2424001401f8026 0x2a9409b85430a56 0x1e4c3cd87071306 0x248c48586210f3e) (w 0x4c1a0827d1242 0x12c00680310012 0xe002800d003e 0x7c119803b0345)) (q (w 0xe01f80090006 0x3ba009c309045d 0x301408381cf030e 0xfc48587070006) (w 0xca415a8818803f 0x303419b837905fe 0x19fc104800f0142 0x1400f81a302ce))))) (q (q (q (q (w 0x1aa4383800d0006 0xfc48582330596 0x13ec4db8004801f 0x4c26180de803f) (w 0x7b447b82470602 0x6c00187ef02b2 0x4e006803f000a 0x7d409f81230015)) (q (w 0x23c132826303fa 0x904034808303ba 0x3b42bf8607007e 0x4c000800502ba) (w 0x248c3f7808d0596 0xfc23580050036 0x7dc0964001801a 0xe6c0d38a8f12fa))) (q (q (w 0x3bc15f834d0692 0x249c485800f0242 0x28407585530fde 0x260c3cf87070a96) (w 0x2411986210f26 0x2e0068003007e 0x1c03081f70635 0xd04163839b034e)) (q (w 0x3bc11a8949005e 0x6cc0c980550242 0x19b44c180350016 0x1e7c3c987070d52) (w 0x3ac2a987ef0c42 0x8cc001854b0142 0x9f4006803f0012 0x2e006803f0176)))) (q (q (q (w 0xafc06e805502d9 0x251c0d8827d05f6 0x152c46489111242 0x26fc3cf87070c76) (w 0x2400186210f2a 0x76a007c03f001a 0xcf401a8a9d03ae 0x230c26281570c4e)) (q (w 0x1c1c2a885531216 0x27443ca89730f3e 0x2400186210f3a 0x1da009c03f001a) (w 0x43400885810882 0x20d440b84b90252 0x2c40c182ff153a 0x1ba400381db080e))) (q (q (w 0xbc0eb8057023e 0x1ec4fd82351292 0x276c13e803d00aa 0x1f3c19e803514aa) (w 0x2b402186270152 0x15442a980050fde 0x1e7c35487070a96 0x260c336879512e6)) (q (w 0x18843ce89d10f26 0xfc00680090006 0x1e0058013001e 0x6c15b8037003d) (w 0x3401f8005000e 0x13144df816c800f 0x305400d879501ba 0xafc1198621067a)))))))) (q (q (q (q (q (q (w 0x247c4638453006e 0x1c487893d0456 0x240018551000a 0x2062003c03f001a) (w 0x249c4858001180e 0x154c00380530346 0x26fc3cf86a90e36 0x18843ce89d10f2a)) (q (w 0x34004800309f6 0xd443354001807e 0x98c107828f0c66 0x36c1cd81a7161a) (w 0x6cc4c6812101de 0x181c2a88553009a 0x186c00482330256 0x284003850f0672))) (q (q (w 0x34001854b007e 0x2c000802a8017 0x6004803f0466 0x242c0f382c511b5) (w 0x1e540008007000a 0xfc00680090c42 0x2d4c58280708017 0x176c16289c5061a)) (q (w 0x165429a83a50902 0x276c287861b03ae 0x14488862703de 0x4003854b0aa6) (w 0x1e544b9879f0d52 0x27443c989830cda 0x2400186210f3a 0x2a72007c00b001a)))) (q (q (q (w 0x44402d80bd044e 0x2c00784c50172 0x18843ca89bf12e6 0x3400185510aa6) (w 0xfc00280170002 0xdc00a801a8003 0x24f4115891f0466 0x1c1548001121e)) (q (w 0xfc2a8854b0012 0x600680050006 0x35a001c1bf02ee 0x1444023811b0052) (w 0x22c014848b0312 0xa424580630002 0x3a2002c0490116 0x125400240078a22))) (q (q (w 0x410187f4800b 0x2e00082028013 0x2c4018bbb0fd9 0x3600081f9000a) (w 0x125c401800709e9 0x138c2c94007801a 0x18ec069804f161e 0x3600085f9000a)) (q (w 0x20440c081f91179 0xe645cf89a5001a 0x40c48005008e 0x1600388c50c42) (w 0x1c00280470385 0x408a40058926 0x152c023894a800f 0x1400e80070aa6))))) (q (q (q (q (w 0x1624a80490002 0x2aa006c46b132d 0x3e000826d0e2e 0xbfc150823706d5) (w 0x15fc2db85f1001e 0x34454e400f8002 0x3c04581b501e2 0xd0438d89bf12e6)) (q (w 0x1fcc310879f0f2a 0x1410188030fd6 0x502007c0010312 0x114279808503fe) (w 0x2bc0af8033004e 0x1fac13682a108c6 0x1fac1a083650002 0x1fea008c79f0e0e))) (q (q (w 0x22c0da8151176e 0x95c3df81390022 0x1e7c3ce871b13a2 0x23431083410fc2) (w 0x1fac3f987fd1002 0x124400440119006 0x14004800f0022 0x2dda004c0010fde)) (q (w 0x22c34484c50232 0xb3c640401189f6 0x23c58f854b0142 0x18ec461826d0482) (w 0x113437581e50afe 0x441b816500d2 0xd0422680110072 0x1f4c3ca89730f3a)))) (q (q (q (w 0x18843cf871b0662 0x24491808d1186 0x1448584fb06ca 0x424887ef1252) (w 0x461b280090382 0x44004849109e9 0x260088009042a 0x260048a271005)) (q (w 0x712008c00103c1 0x23640d682fd01a2 0x26fc31384fb000a 0x4e00086210f2a) (w 0x5c45f885a50005 0x143c30c81c7160e 0x68403f800104da 0x1e542b889bf0156))) (q (q (w 0xbf431081c505fe 0x189c24887f3036a 0xe00080050116 0xc24881d90fd9) (w 0x236a001c0110002 0x5600087f50422 0x78200bc0090922 0x20042a980010012)) (q (w 0x2400a8003002e 0x200c10888e88007 0x40048003002b 0x152c0d483208007) (w 0x11fc5dd82330682 0x77c1764009800a 0x189c31087950f26 0x2ec04a815508a6)))))) (q (q (q (w 0x1428880091182 0xc00785b108fe 0x8cc2a981b28013 0x70c23f80051776) (w 0x2600180090016 0x1fac007cbbb0041 0x242004c0030012 0x234400bc04d098a)) (q (w 0xc00280091232 0x68c0c480128013 0x84446c804d08fe 0x58a009c001000a) (w 0x714470801b871a 0x9b4009854b16f2 0x23640cf804d08a6 0x11fc10881a309f6))) (w 0x9c001000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,1117018613883871318),(2,1876181),(3,1499176),(4,1117018613883871297),(5,1253416),(6,1745016),(7,684613669652799543),(8,524328),(9,8449297903028926079040),(10,136347495432244),(11,436896998315532343),(12,72845824128356207287140392),(13,1099005318040232005),(16,83571206201431),(18,123705259663447),(20,139102516093015),(27,123703179010133),(36,16644743288),(38,8322211925),(40,16710533160),(51,9799016488),(57,16644759672),(62,1585320400853147677),(67,1499188),(68,16711688304),(69,2064508),(70,4464589500728956428319),(82,16711860310),(87,968361341596360756),(112,2039910),(114,1026920778719215657),(127,15034138720),(132,14362280022),(136,1531277205459083332),(151,3689691126248151072774),(165,16711843924),(183,14295679030),(191,125351036977204),(210,1008889889078911009),(218,1135023664531251293),(226,68727597793372),(232,876630),(252,12952436776),(264,12953264180),(278,117658012532820),(281,138552828133500),(282,188022327271443),(298,1117009262599110697),(308,1396182408629723183),(310,16443547700),(325,12282175540),(328,16711688244),(349,123709421158521),(358,1026937271394115668),(363,14362083414),(364,16710549556),(396,1139536064413335652),(398,307041168527758110209454997532),(561,1139531116677685405),(694,4501514517373711433798),(899,3547447),(909,3547457),(919,210015110439015),(1015,67),(1076,16711680064),(1188,25636069431),(1203,25636610110),(1207,15385147574503101579341),(1217,3383679),(1230,983136),(1237,3449175),(1243,10268442708),(1247,3416405),(1256,3514721),(1275,544971293200875552),(1300,131956697399417),(1387,1711436585461653596),(1468,544986138151632964),(1501,68727597441079),(1588,4612194978517433884692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2675589 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x2de40e2801b0ff5 0x114c13680110a96 0x143f98021098a 0x2400180130002) (w 0xe0008009002a 0x1faa004c0050295 0x42425087ed002e 0x4e001861f091e)) (q (w 0x4a00ac4a10005 0x4e00180090112 0x4ba004c0090005 0x26ac1d48111046a) (w 0x1edc2b689bf12de 0x189c3978c690f6a 0x123c084804d08a6 0x24070861f0a22))) (q (q (w 0x1faa001c0130006 0xa42001c003002a 0x416c40098002 0x5600080ae8027) (w 0xa2a00dc0010639 0x4028401d8002 0x860008210803f 0x21a011c00103f1)) (q (w 0x40bf40278002 0x1fdc24880fe8003 0x12443f5402b8006 0xbe246802a805b) (w 0xbc01580050575 0x14001899c800b 0x12443f94003804e 0x8b43fa40058916)))) (q (q (q (w 0x252400d4005800a 0x6e1b5826903f6 0x22a015c4910fc1 0x18843c9898312ce) (w 0x69400d89f6805f 0x5403384630032 0x1e7c383871b0fbe 0xd0431087931306)) (q (w 0x2004017807d0c76 0xac3ce89d10922 0x1fbc0e8808d0682 0x1fe2002c0050c42) (w 0x142a880158922 0x1fda002c02d0006 0x28a2002c0050922 0xc00285b10922))) (q (q (w 0x12443f6400580e6 0xc00a4005800a 0x1cc00280070aa2 0x1fd42a8800a800b) (w 0xc0028929123e 0x562a88000800b 0x8c002401986ca 0x6c00180188037)) (q (w 0x140108803000a 0x14052848f000b 0x440078802800b 0xa4024400f8016) (w 0x3e00780048023 0x3c00580070fd5 0x128400b87f2800f 0x1e00f80068017))))) (q (q (q (q (w 0x3e00280110115 0x3c11982550631 0x14003847f009a 0x2eec0b7400f8006) (w 0x23a2006c00d004e 0x34008c8df0aa2 0x36001800f000e 0xc5dd802701c9)) (q (w 0x5c00e88d08033 0x1400c89191006 0x5c0018010802f 0x1e003800f001a) (w 0x2c009400d892a 0x21a40028007001a 0x2e0118007800e 0x841b280151005))) (q (q (w 0x2e001800b000e 0x2a006c0070112 0x134166400b892a 0x2448c400f8006) (w 0x34002804d001e 0x382004c00b000e 0x15344c188030e5e 0x40da8ad70f4a)) (q (w 0xc31d802106ca 0x34003800b0012 0x423f80fe8003 0xb5c2468001800a) (w 0x2001c00109f6 0x26dc0124005893a 0xc00084fb006e 0xc00288028007)))) (w 0x10936 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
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
  intro h12 h28 h44 h47 h52 h58 h59 h63 h64 h92 h100 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675589 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3936 u12 12),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1083 21),(R u101 Z1940 101),(R u121 Z2974 121)⟩,⟨⟨Z333,Z4013,Z333,Z333⟩,(R u57 Z1245 57),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3306⟩,⟨⟨(R Z639 u5 5),Z4096,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1501,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3574⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1677 1) 37),Z2791,Z3825⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3957,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1132 21),(R u101 Z1998 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4034,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1325 92),(R u108 (R u100 Z2269 100) 108),Z3328⟩,⟨⟨Z684,Z4126,Z684,Z684⟩,Z1533,(R Z2591 u116 116),Z3635⟩,⟨Z927,Z1758,Z2829,Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3978,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1171 85),(R u100 Z2049 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z481 u12 12),Z4054,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u92 Z1424 92),Z2335,Z3445⟩,⟨⟨Z772,Z4144,Z772,Z772⟩,(R u63 Z1560 63),(R u52 Z2648 52),Z3710⟩,⟨Z980,(R u108 (R u100 Z1849 100) 108),Z2889,Z3896⟩⟩,⟨⟨⟨Z178,Z3997,Z178,Z178⟩,Z1217,(R u121 Z2100 121),Z3204⟩,⟨⟨Z531,Z4072,Z531,Z531⟩,(R u92 Z1440 92),Z2372,Z3508⟩,⟨⟨Z806,Z4165,Z806,Z806⟩,(R Z1601 u127 127),(R u37 (R u21 Z2710 21) 37),Z3759⟩,⟨(R u21 Z1053 21),(R u101 Z1896 101),(R u121 Z2931 121),(R Z3919 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3941,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),(R u37 Z1959 37),(R u121 Z2978 121)⟩,⟨⟨Z346,Z4019,Z346,Z346⟩,(R u121 Z1268 121),Z2222,(R Z3313 u127 127)⟩,⟨⟨Z645,Z4100,Z645,Z645⟩,Z1511,Z2488,Z3591⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),Z2795,Z3833⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3962,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1142 21),Z2011,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z447 65),Z4039,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1341,(R Z2299 u47 47),Z3339⟩,⟨⟨Z720,Z4130,Z720,Z720⟩,Z1542,(R u52 Z2600 52),Z3645⟩,⟨Z932,Z1785,Z2851,Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3983,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1190,(R u100 Z2054 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z496,Z4058,Z496,Z496⟩,(R u92 Z1428 92),Z2343,Z3460⟩,⟨⟨Z776,Z4149,Z776,Z776⟩,(R u63 Z1569 63),(R u52 Z2654 52),Z3718⟩,⟨Z985,(R u100 Z1857 100),Z2900,Z3900⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4001,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1222,Z2112,Z3208⟩,⟨⟨Z539,Z4076,Z539,Z539⟩,(R u92 Z1445 92),Z2376,Z3521⟩,⟨Z811,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3763⟩,⟨(R u85 Z1062 85),Z1905,(R u121 Z2935 121),(R Z3923 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3945,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1108 85),(R u37 Z1971 37),(R u121 Z2982 121)⟩,⟨⟨Z363,Z4025,Z363,Z363⟩,Z1282,(R u108 (R u100 Z2258 100) 108),Z3318⟩,⟨⟨Z651,Z4117,Z651,Z651⟩,Z1516,Z2541,Z3613⟩,⟨Z901,Z1732,Z2802,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3966,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1154,Z2026,(R u57 Z3124 57)⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2317 101),Z3403⟩,⟨⟨Z724,Z4135,Z724,Z724⟩,Z1546,Z2636,Z3663⟩,⟨Z945,(R u100 Z1798 100),Z2859,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3987,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1197,Z2064,Z3195⟩,⟨⟨Z503,Z4062,Z503,Z503⟩,(R u92 Z1432 92),Z2353,Z3471⟩,⟨⟨Z786,Z4154,Z786,Z786⟩,Z1574,(R u52 Z2662 52),Z3724⟩,⟨(R Z1010 u28 28),(R u37 Z1879 37),Z2909,Z3907⟩⟩,⟨⟨⟨Z287,Z4005,Z287,Z287⟩,Z1226,(R (R Z2140 u44 44) u58 58),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z551,Z4084,Z551,Z551⟩,Z1470,Z2421,Z3540⟩,⟨Z819,(R u92 Z1637 92),Z2753,Z3794⟩,⟨(R u85 Z1068 85),(R u37 Z1910 37),(R u121 Z2939 121),(R Z3927 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1112 85),(R u101 Z1988 101),(R u121 Z3039 121)⟩,⟨⟨Z404,Z4029,Z404,Z404⟩,(R (R Z1310 u28 28) u58 58),(R u108 Z2265 108),Z3323⟩,⟨⟨Z674,Z4121,Z674,Z674⟩,Z1521,Z2560,Z3618⟩,⟨Z922,(R u100 Z1752 100),(R u63 Z2814 63),Z3861⟩⟩,⟨⟨⟨Z88,Z3972,Z88,Z88⟩,(R u85 Z1166 85),(R u100 Z2043 100),(R Z3155 u127 127)⟩,⟨⟨Z477,Z4047,Z477,Z477⟩,Z1393,Z2329,Z3427⟩,⟨⟨(R Z748 u47 47),Z4139,(R Z748 u47 47),(R Z748 u47 47)⟩,Z1554,(R Z2643 u116 116),Z3670⟩,⟨Z968,Z1811,Z2869,Z3884⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3991,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,Z1213,(R u57 Z2076 57),Z3199⟩,⟨⟨Z524,Z4068,Z524,Z524⟩,(R u92 Z1436 92),Z2362,Z3495⟩,⟨⟨Z797,Z4158,Z797,Z797⟩,Z1585,(R u52 (R Z2671 u36 36) 52),Z3746⟩,⟨(R u92 Z1026 92),(R u101 Z1891 101),(R u57 Z2925 57),Z3913⟩⟩,⟨⟨⟨Z293,Z4009,Z293,Z293⟩,Z1230,(R u108 Z2158 108),Z3302⟩,⟨⟨Z562,Z4090,Z562,Z562⟩,(R u85 Z1490 85),(R Z2433 u127 127),Z3568⟩,⟨(R u21 (R u1 Z842 1) 21),Z1656,Z2770,Z3816⟩,⟨(R u21 Z1077 21),(R u101 Z1936 101),(R u121 Z2943 121),(R Z3932 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3937 u12 12),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1084 21),(R u101 Z1941 101),(R u121 Z2975 121)⟩,⟨⟨Z334,Z4014,Z334,Z334⟩,(R u57 Z1248 57),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3307⟩,⟨⟨(R Z640 u5 5),Z4097,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1503,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3575⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1678 1) 37),Z2792,Z3827⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3958,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1133 21),(R u101 Z1999 101),(R u108 (R u92 Z3088 92) 108)⟩,⟨⟨(R u65 Z437 65),Z4035,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1328 92),(R u108 Z2272 108),Z3331⟩,⟨⟨Z706,Z4127,Z706,Z706⟩,Z1536,Z2592,Z3639⟩,⟨Z928,Z1763,Z2838,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3979,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1180,(R u100 Z2050 100),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z491,Z4055,Z491,Z491⟩,(R u92 Z1425 92),Z2340,Z3446⟩,⟨⟨Z773,Z4145,Z773,Z773⟩,(R u63 Z1562 63),(R u52 Z2649 52),Z3713⟩,⟨Z981,(R u100 Z1851 100),Z2893,Z3897⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3998,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1218,(R u121 Z2102 121),Z3205⟩,⟨⟨Z532,Z4073,Z532,Z532⟩,(R u92 Z1441 92),Z2373,Z3515⟩,⟨Z807,(R Z1603 u127 127),(R u37 (R u21 Z2716 21) 37),Z3760⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),(R u121 Z2932 121),(R Z3920 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3942,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1105 85),(R u37 Z1961 37),(R u121 Z2979 121)⟩,⟨⟨(R Z347 u69 69),Z4021,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u121 Z1271 121),(R u108 (R u100 Z2251 100) 108),(R Z3314 u127 127)⟩,⟨⟨Z647,Z4114,Z647,Z647⟩,Z1512,(R u57 Z2490 57),Z3598⟩,⟨Z897,(R u101 (R u65 Z1704 65) 101),Z2796,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3963,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1143 21),Z2019,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z449 65),Z4040,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1353,(R u101 Z2304 101),Z3341⟩,⟨⟨Z721,Z4131,Z721,Z721⟩,Z1543,(R u52 Z2601 52),Z3649⟩,⟨Z936,(R Z1788 u36 36),(R Z2853 u127 127),Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3984,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1191,(R u100 Z2055 100),Z3186⟩,⟨⟨Z497,Z4059,Z497,Z497⟩,(R u92 Z1429 92),Z2345,Z3467⟩,⟨⟨Z777,Z4150,Z777,Z777⟩,(R u63 Z1571 63),(R u52 Z2656 52),Z3719⟩,⟨Z989,(R (R u100 Z1867 100) u116 116),(R Z2906 u116 116),Z3902⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4002,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1223,Z2117,Z3209⟩,⟨⟨Z543,Z4077,Z543,Z543⟩,(R u92 Z1446 92),Z2377,Z3522⟩,⟨Z813,(R (R Z1629 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3764⟩,⟨(R u85 Z1064 85),(R u37 Z1906 37),(R u121 Z2936 121),(R Z3924 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R u37 Z1974 37),Z2998⟩,⟨⟨Z376,Z4026,Z376,Z376⟩,Z1288,(R u108 (R u100 Z2260 100) 108),Z3319⟩,⟨⟨Z654,Z4118,Z654,Z654⟩,Z1517,Z2547,Z3614⟩,⟨Z903,(R Z1735 u36 36),Z2803,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3968,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),Z2031,(R u121 Z3137 121)⟩,⟨⟨Z465,Z4044,Z465,Z465⟩,(R u92 Z1369 92),(R u101 Z2320 101),Z3408⟩,⟨⟨Z727,Z4136,Z727,Z727⟩,Z1547,Z2639,Z3665⟩,⟨Z954,(R u100 Z1799 100),(R u52 Z2860 52),Z3881⟩⟩,⟨⟨⟨Z139,Z3988,Z139,Z139⟩,Z1199,(R u57 Z2067 57),Z3196⟩,⟨⟨Z504,Z4063,Z504,Z504⟩,(R u92 Z1433 92),Z2354,Z3473⟩,⟨⟨Z787,Z4155,Z787,Z787⟩,Z1580,(R u52 Z2665 52),Z3735⟩,⟨Z1016,(R u37 (R Z1888 u5 5) 37),(R Z2910 u116 116),Z3908⟩⟩,⟨⟨⟨Z288,Z4006,Z288,Z288⟩,Z1227,(R (R Z2141 u44 44) u58 58),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z555,Z4085,Z555,Z555⟩,(R u85 Z1475 85),Z2426,Z3563⟩,⟨Z822,(R u92 Z1639 92),Z2764,Z3800⟩,⟨(R u85 Z1073 85),(R u37 Z1911 37),(R u121 Z2940 121),(R Z3929 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R u101 Z1995 101),(R u121 Z3040 121)⟩,⟨⟨Z405,Z4030,Z405,Z405⟩,(R (R Z1311 u28 28) u58 58),(R u108 (R u100 Z2266 100) 108),Z3325⟩,⟨⟨Z678,Z4122,Z678,Z678⟩,Z1524,(R Z2588 u116 116),Z3619⟩,⟨Z923,(R u100 Z1754 100),(R u63 Z2815 63),Z3862⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3974,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1167 85),(R u100 Z2044 100),Z3158⟩,⟨⟨Z478,Z4048,Z478,Z478⟩,(R u92 Z1421 92),Z2330,Z3428⟩,⟨⟨(R Z749 u47 47),Z4141,(R Z749 u47 47),(R Z749 u47 47)⟩,(R u63 Z1557 63),(R Z2644 u116 116),Z3689⟩,⟨Z969,Z1817,(R Z2883 u64 64),Z3885⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3992,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1214,(R u57 Z2080 57),Z3200⟩,⟨⟨Z525,Z4069,Z525,Z525⟩,(R u92 Z1437 92),Z2365,Z3500⟩,⟨⟨(R Z798 u12 12),Z4159,(R Z798 u12 12),(R Z798 u12 12)⟩,Z1587,(R u52 (R Z2672 u36 36) 52),Z3747⟩,⟨(R u92 Z1029 92),(R u101 Z1892 101),(R u57 Z2928 57),Z3915⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4010,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1235,Z2161,Z3303⟩,⟨⟨(R u92 Z594 92),Z4092,(R u92 Z594 92),(R u92 Z594 92)⟩,(R u85 Z1493 85),Z2435,Z3569⟩,⟨(R u21 (R u1 Z847 1) 21),Z1659,Z2776,Z3820⟩,⟨(R u21 Z1078 21),(R u101 Z1937 101),(R u121 Z2944 121),(R Z3933 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3938 u12 12),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1085 21),Z1957,(R u121 Z2976 121)⟩,⟨⟨Z335,Z4017,Z335,Z335⟩,(R u57 Z1251 57),(R (R Z2194 u44 44) u59 59),Z3308⟩,⟨⟨(R Z642 u5 5),Z4098,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1506,(R (R Z2461 u44 44) u64 64),Z3578⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1692 65) 101),Z2793,Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3959,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1140 21),(R u101 Z2000 101),Z3105⟩,⟨⟨(R u65 Z441 65),Z4036,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1331,Z2276,Z3333⟩,⟨⟨Z718,Z4128,Z718,Z718⟩,Z1539,(R Z2593 u116 116),Z3642⟩,⟨Z929,Z1765,Z2839,Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3981,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1182,Z2051,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z492,Z4056,Z492,Z492⟩,(R u92 Z1426 92),Z2341,Z3447⟩,⟨⟨Z774,Z4146,Z774,Z774⟩,(R u63 Z1563 63),(R u52 Z2651 52),Z3715⟩,⟨Z982,(R u108 (R u100 Z1853 100) 108),Z2894,Z3898⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3999,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1219,(R u121 Z2106 121),Z3206⟩,⟨⟨(R Z533 u12 12),Z4074,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u92 Z1442 92),Z2374,Z3517⟩,⟨Z808,Z1606,(R u37 (R u21 Z2719 21) 37),Z3761⟩,⟨(R u85 Z1060 85),(R u101 Z1901 101),(R u121 Z2933 121),(R Z3921 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1106 85),(R u37 Z1962 37),(R u121 Z2980 121)⟩,⟨⟨(R Z349 u69 69),Z4023,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1274 121),(R u108 (R u100 Z2254 100) 108),(R Z3315 u127 127)⟩,⟨⟨Z648,Z4115,Z648,Z648⟩,Z1513,Z2511,Z3602⟩,⟨Z898,Z1712,Z2797,Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3964,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),Z2020,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u65 Z450 65),Z4041,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2310 101),Z3352⟩,⟨⟨Z722,Z4133,Z722,Z722⟩,Z1544,(R u52 Z2604 52),Z3651⟩,⟨Z941,(R u100 Z1796 100),(R Z2856 u127 127),Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3985,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1193,(R u100 Z2056 100),Z3187⟩,⟨⟨Z501,Z4060,Z501,Z501⟩,(R u92 Z1430 92),Z2346,Z3469⟩,⟨⟨Z780,Z4151,Z780,Z780⟩,(R u63 Z1572 63),(R u52 Z2658 52),Z3721⟩,⟨Z990,(R u37 Z1873 37),(R Z2907 u116 116),Z3903⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4003,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1224,Z2135,Z3210⟩,⟨⟨Z544,Z4082,Z544,Z544⟩,(R u21 Z1449 21),Z2412,Z3524⟩,⟨Z814,(R (R Z1631 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3774⟩,⟨(R u85 Z1065 85),(R u37 Z1907 37),(R u121 Z2937 121),(R Z3925 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3948,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1110 85),(R u101 Z1986 101),(R u121 Z3027 121)⟩,⟨⟨Z401,Z4027,Z401,Z401⟩,Z1294,(R u108 (R u100 Z2263 100) 108),Z3321⟩,⟨⟨(R Z669 u69 69),Z4119,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1518,(R u52 Z2553 52),Z3615⟩,⟨Z906,(R u100 Z1750 100),Z2806,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3970,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),(R Z2034 u36 36),(R u121 Z3138 121)⟩,⟨⟨Z469,Z4045,Z469,Z469⟩,(R u92 Z1372 92),(R u101 Z2322 101),Z3412⟩,⟨⟨Z730,Z4137,Z730,Z730⟩,Z1548,(R Z2641 u116 116),Z3666⟩,⟨Z956,(R u100 Z1800 100),Z2862,Z3882⟩⟩,⟨⟨⟨Z141,Z3989,Z141,Z141⟩,Z1200,(R u57 Z2070 57),Z3197⟩,⟨⟨Z505,Z4065,Z505,Z505⟩,(R u92 Z1434 92),Z2358,Z3488⟩,⟨⟨Z792,Z4156,Z792,Z792⟩,Z1582,(R u52 (R Z2668 u36 36) 52),Z3737⟩,⟨(R u92 Z1017 92),(R u101 Z1889 101),(R Z2911 u116 116),Z3910⟩⟩,⟨⟨⟨Z290,Z4007,Z290,Z290⟩,Z1228,(R (R Z2143 u44 44) u58 58),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z556,Z4086,Z556,Z556⟩,(R u85 Z1481 85),(R Z2429 u127 127),Z3564⟩,⟨Z830,(R u92 Z1645 92),Z2767,Z3810⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1913 37),(R u121 Z2941 121),(R Z3930 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3954,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R u121 Z3041 121)⟩,⟨⟨(R u1 Z408 1),Z4031,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1312 u28 28) u58 58),(R u108 (R u100 Z2267 100) 108),Z3326⟩,⟨⟨Z681,Z4124,Z681,Z681⟩,Z1525,(R Z2589 u116 116),Z3620⟩,⟨Z924,Z1755,(R u63 Z2823 63),Z3863⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3976,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1168 85),Z2045,Z3168⟩,⟨⟨Z479,Z4050,Z479,Z479⟩,(R u92 Z1422 92),Z2332,Z3430⟩,⟨⟨Z754,Z4142,Z754,Z754⟩,Z1558,(R Z2645 u116 116),Z3707⟩,⟨Z971,(R u100 Z1845 100),Z2887,Z3886⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3995,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1215,(R u121 Z2093 121),Z3201⟩,⟨⟨Z528,Z4070,Z528,Z528⟩,(R u92 Z1438 92),Z2369,Z3501⟩,⟨⟨Z804,Z4162,Z804,Z804⟩,Z1591,(R u52 (R Z2673 u36 36) 52),Z3756⟩,⟨(R Z1038 u116 116),(R u101 Z1894 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3916⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4011,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1239 57),Z2168,Z3304⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z4093,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,Z1496,Z2450,Z3570⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1666 1) 37),Z2778,Z3821⟩,⟨(R u21 Z1081 21),(R u101 Z1938 101),(R u121 Z2945 121),(R Z3934 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3940,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1103 85),Z1958,(R u121 Z2977 121)⟩,⟨⟨Z343,Z4018,Z343,Z343⟩,(R u121 Z1265 121),(R (R (R Z2195 u44 44) u47 47) u59 59),(R Z3311 u127 127)⟩,⟨⟨(R Z643 u5 5),Z4099,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1507,Z2485,Z3579⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),Z2794,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3961,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1141 21),Z2009,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u65 Z443 65),Z4037,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1339,(R u37 Z2281 37),Z3337⟩,⟨⟨Z719,Z4129,Z719,Z719⟩,Z1541,Z2594,Z3644⟩,⟨Z930,Z1782,Z2842,Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3982,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1187,Z2053,(R Z3182 u64 64)⟩,⟨⟨Z495,Z4057,Z495,Z495⟩,(R u92 Z1427 92),Z2342,Z3449⟩,⟨⟨Z775,Z4148,Z775,Z775⟩,(R u63 Z1566 63),(R u52 Z2652 52),Z3716⟩,⟨Z983,(R u108 (R u100 Z1855 100) 108),Z2899,Z3899⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4000,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1221,(R u121 Z2109 121),Z3207⟩,⟨⟨(R Z534 u12 12),Z4075,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u92 Z1444 92),Z2375,Z3519⟩,⟨Z809,Z1609,(R u37 (R u21 Z2720 21) 37),Z3762⟩,⟨(R u85 Z1061 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2934 121),(R Z3922 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3944,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1107 85),(R u37 Z1970 37),(R u121 Z2981 121)⟩,⟨⟨(R Z352 u69 69),Z4024,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1277 121),(R u108 (R u100 Z2257 100) 108),Z3317⟩,⟨⟨Z650,Z4116,Z650,Z650⟩,Z1515,(R u121 Z2516 121),Z3611⟩,⟨Z900,Z1729,Z2799,Z3840⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3965,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1145 21),Z2025,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z455,Z4042,Z455,Z455⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2313 101),Z3399⟩,⟨⟨Z723,Z4134,Z723,Z723⟩,Z1545,Z2613,Z3661⟩,⟨Z944,(R u100 Z1797 100),(R Z2858 u127 127),Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1196,Z2057,Z3192⟩,⟨⟨Z502,Z4061,Z502,Z502⟩,(R u92 Z1431 92),Z2348,Z3470⟩,⟨⟨Z781,Z4152,Z781,Z781⟩,(R u63 Z1573 63),(R u52 Z2660 52),Z3722⟩,⟨(R u52 Z993 52),(R u37 Z1875 37),(R Z2908 u116 116),Z3905⟩⟩,⟨⟨⟨Z284,Z4004,Z284,Z284⟩,Z1225,(R (R Z2138 u44 44) u58 58),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z550,Z4083,Z550,Z550⟩,(R u21 Z1456 21),Z2417,Z3525⟩,⟨Z815,(R (R Z1632 u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3793⟩,⟨(R u85 Z1066 85),(R u37 Z1908 37),(R u121 Z2938 121),(R Z3926 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3950,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u121 Z3029 121)⟩,⟨⟨Z403,Z4028,Z403,Z403⟩,Z1305,(R u108 (R u100 Z2264 100) 108),Z3322⟩,⟨⟨Z671,Z4120,Z671,Z671⟩,Z1519,(R u52 Z2557 52),Z3616⟩,⟨Z920,(R u100 Z1751 100),(R u63 Z2811 63),Z3860⟩⟩,⟨⟨⟨Z87,Z3971,Z87,Z87⟩,(R u85 Z1159 85),(R u100 Z2042 100),(R u121 Z3150 121)⟩,⟨⟨Z476,Z4046,Z476,Z476⟩,(R u92 Z1375 92),Z2325,Z3424⟩,⟨⟨(R Z747 u47 47),Z4138,(R Z747 u47 47),(R Z747 u47 47)⟩,Z1553,(R Z2642 u116 116),Z3668⟩,⟨Z959,(R u100 Z1801 100),(R u52 Z2865 52),Z3883⟩⟩,⟨⟨⟨Z147,Z3990,Z147,Z147⟩,Z1202,(R u57 Z2074 57),Z3198⟩,⟨⟨Z512,Z4066,Z512,Z512⟩,(R u92 Z1435 92),Z2361,Z3491⟩,⟨⟨Z793,Z4157,Z793,Z793⟩,Z1584,(R u52 (R Z2670 u36 36) 52),Z3742⟩,⟨(R u92 Z1020 92),(R u101 Z1890 101),(R u57 Z2924 57),Z3911⟩⟩,⟨⟨⟨Z291,Z4008,Z291,Z291⟩,Z1229,(R u108 Z2144 108),Z3301⟩,⟨⟨Z557,Z4088,Z557,Z557⟩,(R u85 Z1487 85),(R Z2431 u127 127),Z3566⟩,⟨(R u21 (R u1 Z836 1) 21),(R u92 Z1651 92),Z2768,Z3813⟩,⟨Z1076,(R u101 Z1934 101),(R u121 Z2942 121),(R Z3931 u12 12)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3956,Z35,Z35⟩,(R u21 Z1131 21),(R u101 Z1997 101),Z3052⟩,⟨⟨Z429,Z4032,Z429,Z429⟩,(R (R Z1314 u28 28) u58 58),(R u108 Z2268 108),Z3327⟩,⟨⟨Z683,Z4125,Z683,Z683⟩,Z1530,(R Z2590 u116 116),Z3632⟩,⟨Z925,Z1757,(R u63 Z2824 63),Z3864⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3977,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1170 85),Z2047,Z3178⟩,⟨⟨(R Z480 u12 12),Z4052,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u92 Z1423 92),Z2333,Z3441⟩,⟨⟨Z771,Z4143,Z771,Z771⟩,Z1559,Z2646,Z3708⟩,⟨Z972,(R u108 (R u100 Z1846 100) 108),Z2888,(R Z3895 u12 12)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3996,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1216,(R u121 Z2096 121),Z3202⟩,⟨⟨Z530,Z4071,Z530,Z530⟩,(R u92 Z1439 92),Z2371,Z3505⟩,⟨⟨Z805,Z4163,Z805,Z805⟩,Z1596,Z2700,Z3758⟩,⟨(R u21 Z1044 21),(R u101 Z1895 101),(R u121 Z2930 121),(R Z3918 u12 12)⟩⟩,⟨⟨⟨Z331,Z4012,Z331,Z331⟩,(R u57 Z1242 57),Z2170,Z3305⟩,⟨⟨(R u108 (R u92 Z610 92) 108),Z4095,(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,Z1500,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3572⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1672 1) 37),Z2790,Z3823⟩,⟨(R u21 Z1082 21),(R u101 Z1939 101),(R u121 Z2973 121),(R Z3935 u12 12)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
