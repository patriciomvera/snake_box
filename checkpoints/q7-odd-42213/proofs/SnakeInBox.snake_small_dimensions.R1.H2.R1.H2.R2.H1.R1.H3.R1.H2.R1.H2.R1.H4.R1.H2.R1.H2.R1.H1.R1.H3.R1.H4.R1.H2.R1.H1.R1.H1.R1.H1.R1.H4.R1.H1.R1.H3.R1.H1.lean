import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11363716799950764785684) (lf 136904835899561) (lf 16107044936)) (node (lf 1220629) (lf 11806208975238779502624) (lf 1728691) (lf 1220629)) (node (lf 85837127663781805736230924) (lf 16040845519) (lf 3244331) (lf 85837127663781805736230924)) (node (lf 100616656707719) (lf 14967070935) (lf 117657945423896) (lf 100616656707719))) (node (node (lf 11074183301) (lf 1107989974220161190) (lf 13429720636300764741676) (lf 16913399920)) (node (lf 6641530511650192507012) (lf 1859779) (lf 1007707) (lf 6641530511650192507012)) (node (lf 35736342749213) (lf 1794259) (lf 3408193) (lf 35736342749213)) (node (lf 1532079) (lf 140752254009504) (lf 12080930868) (lf 1532079))) (node (node (lf 84122371432583) (lf 35738221912093) (lf 132507192058031) (lf 84122371432583)) (node (lf 118208171532435) (lf 5436416071) (lf 1720442135247568958) (lf 118208171532435)) (node (lf 10805780625) (lf 1108007568553951382) (lf 3457381) (lf 10805780625)) (node (lf 12819226791) (lf 1044961022799544484) (lf 2064419) (lf 12819226791))) (node (node (lf 96216999387271) (lf 4362592311) (lf 1007733) (lf 96216999387271)) (node (lf 87971199090824) (lf 14027432133) (lf 3449251) (lf 87971199090824)) (node (lf 55528894308389) (lf 16980353243) (lf 3449251) (lf 55528894308389)) (node (lf 132504104607917) (lf 57731273498697) (lf 12885450816) (lf 132504104607917)))) (node (node (node (lf 1204359) (lf 103366241173668) (lf 1117020816129425576) (lf 16644751446)) (node (lf 10537312403) (lf 1153027620231151792) (lf 16712130775) (lf 10537312403)) (node (lf 8117288054694580748428) (lf 62127843418185) (lf 3391797) (lf 8117288054694580748428)) (node (lf 6715398561535624495238) (lf 14966972575) (lf 86871887822876) (lf 6715398561535624495238))) (node (node (lf 9597689991) (lf 9076653868811560468630) (lf 139104396091597) (lf 9597689991)) (node (lf 30238247673863) (lf 15369543813) (lf 1135045110511911098) (lf 30238247673863)) (node (lf 35736342732817) (lf 14161584277) (lf 3547567) (lf 35736342732817)) (node (lf 11879686309) (lf 8634112179769926238370) (lf 1597603) (lf 11879686309))) (node (node (lf 92918464454789) (lf 139100906021045) (lf 1974385) (lf 92918464454789)) (node (lf 118209782210711) (lf 99135754491495030974873608) (lf 17249050865) (lf 118209782210711)) (node (lf 1335331) (lf 5839069209) (lf 3424615) (lf 1335331)) (node (lf 35737416572945) (lf 13208337187768711561254) (lf 126455112319016) (lf 35737416572945))) (node (node (lf 6493974569610265067656) (lf 4228309023) (lf 1007667) (lf 6493974569610265067656)) (node (lf 32437539397651) (lf 15906480325) (lf 3457297) (lf 32437539397651)) (node (lf 99517145063557) (lf 1810637) (lf 3383707) (lf 99517145063557)) (node (lf 3691421747) (lf 57731273269289) (lf 16913006656) (lf 3691421747)))) (node (node (node (lf 1597587) (lf 103366241058964) (lf 876643) (lf 131956831289446)) (node (lf 10537345173) (lf 1597507) (lf 16577650871) (lf 10537345173)) (node (lf 1302559) (lf 132505178595473) (lf 3359031) (lf 1302559)) (node (lf 10920940892388331929608) (lf 17248805073) (lf 16644276252) (lf 10920940892388331929608))) (node (node (lf 13355835527) (lf 16845873339) (lf 8855504637150434525356) (lf 13355835527)) (node (lf 100615582834835) (lf 56630687899719) (lf 1153060609606910140) (lf 100615582834835)) (node (lf 106113677910169) (lf 14094467220) (lf 3342667) (lf 106113677910169)) (node (lf 15906218149) (lf 107598678058756990325784612) (lf 15301640227) (lf 15906218149))) (node (node (lf 42333143965709) (lf 139101174472877) (lf 13577312605488242360368) (lf 42333143965709)) (node (lf 1253401) (lf 1695939) (lf 141303956250817) (lf 1253401)) (node (lf 811043) (lf 14967087323) (lf 3178861) (lf 811043)) (node (lf 106114751783081) (lf 128108608413863) (lf 105565196386356) (lf 106114751783081))) (node (node (lf 7674638256168252850312) (lf 105015642808479) (lf 2056439) (lf 7674638256168252850312)) (node (lf 981871590655615122) (lf 8707854109071898083468) (lf 3522847) (lf 981871590655615122)) (node (lf 6641602578041397330052) (lf 16980353181) (lf 9663963152) (lf 6641602578041397330052)) (node (lf 12282405043) (lf 62129453998121) (lf 1925187) (lf 12282405043)))) (node (node (node (lf 11074084997) (lf 1396146124410372118) (lf 2056427) (lf 2031851)) (node (lf 99516339626117) (lf 811075) (lf 17181909238) (lf 99516339626117)) (node (lf 8191075032088930599054) (lf 16174948497) (lf 3506487) (lf 8191075032088930599054)) (node (lf 1044931881915957384) (lf 140752388325584) (lf 16644292638) (lf 1044931881915957384))) (node (node (lf 1122313) (lf 16845856923) (lf 62129856897103) (lf 1122313)) (node (lf 100615582834823) (lf 127008023044231) (lf 210014909087838) (lf 100615582834823)) (node (lf 10805813401) (lf 6376054807) (lf 3539287) (lf 10805813401)) (node (lf 3288719399) (lf 128108474179749) (lf 16107044899) (lf 3288719399))) (node (node (lf 774704907479523460) (lf 7084401006900703232156) (lf 9445818464107210014928) (lf 774704907479523460)) (node (lf 720660063086346376) (lf 1679437) (lf 3293443) (lf 720660063086346376)) (node (lf 1859747) (lf 14698569883) (lf 3457393) (lf 1859747)) (node (lf 132503030849681) (lf 9076843046387410583718) (lf 12214362166) (lf 132503030849681))) (node (node (lf 12013723795) (lf 35738356260913) (lf 2056403) (lf 12013723795)) (node (lf 1286173) (lf 16040730831) (lf 3408169) (lf 1286173)) (node (lf 56628540153895) (lf 139103053652125) (lf 16912613392) (lf 56628540153895)) (node (lf 12282388627) (lf 136905372803303) (lf 2064451) (lf 12282388627))))) (node (node (node (node (lf 1106053) (lf 11363716796102272647188) (lf 136905372803241) (lf 2031688)) (node (lf 29139004497941) (lf 1441187619047604256) (lf 1126035161941164210) (lf 29139004497941)) (node (lf 88521223397525) (lf 14966972559) (lf 3309867) (lf 88521223397525)) (node (lf 127005875314855) (lf 14967070879) (lf 131951596797976) (lf 127005875314855))) (node (node (lf 13221666949) (lf 1107989974220161174) (lf 139104396091621) (lf 2064632)) (node (lf 1237015) (lf 1613893) (lf 1007675) (lf 1237015)) (node (lf 35736342749209) (lf 1728659) (lf 3440961) (lf 35736342749209)) (node (lf 1532067) (lf 1859683) (lf 12214255651) (lf 1532067))) (node (node (lf 92918464454791) (lf 33538661785629) (lf 132507191861423) (lf 92918464454791)) (node (lf 118209782145171) (lf 44535120437257) (lf 141304224751857) (lf 118209782145171)) (node (lf 12953329817) (lf 1108003719927611542) (lf 3539301) (lf 12953329817)) (node (lf 16040452263) (lf 1062975421309026468) (lf 2064547) (lf 16040452263))) (node (node (lf 113809185431687) (lf 4362592303) (lf 958515) (lf 113809185431687)) (node (lf 1269787) (lf 14832771277) (lf 3514795) (lf 1269787)) (node (lf 55528894275589) (lf 16980353243) (lf 3187075) (lf 55528894275589)) (node (lf 132504104607913) (lf 57731273498665) (lf 12885491776) (lf 132504104607913)))) (node (node (node (lf 1335431) (lf 103366241173652) (lf 1117024664621465768) (lf 16913186902)) (node (lf 12147925139) (lf 1153027620231151776) (lf 16712130743) (lf 12147925139)) (node (lf 8117414157133615939732) (lf 62127843385361) (lf 3424565) (lf 8117414157133615939732)) (node (lf 1384489) (lf 122610245099679) (lf 10469269532) (lf 1384489))) (node (node (lf 10134560903) (lf 94905178124558541550665754) (lf 139104396091565) (lf 10134560903)) (node (lf 47832447000599) (lf 1026932878448541828) (lf 139105067180253) (lf 47832447000599)) (node (lf 35736342700049) (lf 14832672917) (lf 3375433) (lf 35736342700049)) (node (lf 15906250925) (lf 1876069) (lf 589859) (lf 15906250925))) (node (node (lf 92919001325701) (lf 106115557138605) (lf 13577312605488510992464) (lf 92919001325701)) (node (lf 118209782145159) (lf 12175328519692063703106) (lf 141304224686273) (lf 118209782145159)) (node (lf 303139) (lf 1794139) (lf 3457383) (lf 303139)) (node (lf 62126769446953) (lf 13208364209916567142438) (lf 131952670539816) (lf 62126769446953))) (node (node (lf 7674566190327676371080) (lf 106115691405495) (lf 811091) (lf 7674566190327676371080)) (node (lf 87421711769747) (lf 13758931085) (lf 3424537) (lf 87421711769747)) (node (lf 125906229469349) (lf 2072797) (lf 3441023) (lf 125906229469349)) (node (lf 3959857203) (lf 62129454227529) (lf 589891) (lf 3959857203)))) (node (node (node (lf 873787397950718084) (lf 1499191) (lf 1941739) (lf 16644882534)) (node (lf 99516071190661) (lf 565315) (lf 141303956300009) (lf 99516071190661)) (node (lf 86441664369572614550798358) (lf 16174948557) (lf 3408183) (lf 86441664369572614550798358)) (node (lf 10920940892388331913224) (lf 14966988961) (lf 16912711708) (lf 10920940892388331913224))) (node (node (lf 11208417415) (lf 12819325083) (lf 9298240007368015970476) (lf 11208417415)) (node (lf 118207768879251) (lf 127008023109831) (lf 1153060609606779068) (lf 118207768879251)) (node (lf 10805829785) (lf 120960373522580) (lf 3424599) (lf 10805829785)) (node (lf 12684992653) (lf 107598678076773038304034852) (lf 15435874339) (lf 12684992653))) (node (node (lf 86321394720901) (lf 139101174472861) (lf 13577312604388730732592) (lf 86321394720901)) (node (lf 10330320810210796666888) (lf 1794255) (lf 17249018049) (lf 10330320810210796666888)) (node (lf 1351843) (lf 16846135515) (lf 3309933) (lf 1351843)) (node (lf 132503030849705) (lf 131407143297191) (lf 12080144436) (lf 132503030849705))) (node (node (lf 7674638256168252833928) (lf 864796144299327662) (lf 2023635) (lf 7674638256168252833928)) (node (lf 981886983952629915) (lf 1695823) (lf 3162407) (lf 981886983952629915)) (node (lf 8412490009117514285188) (lf 16980353229) (lf 9664225296) (lf 8412490009117514285188)) (node (lf 12550840499) (lf 132506789404901) (lf 16107044931) (lf 12550840499)))) (node (node (node (lf 13221568645) (lf 1396149973036613654) (lf 1941613) (lf 2064491)) (node (lf 10537312389) (lf 1614019) (lf 16712122600) (lf 10537312389)) (node (lf 8191210140627843072142) (lf 1080978823360118928) (lf 3522871) (lf 8191210140627843072142)) (node (lf 10994736881380318609442) (lf 122060556337312) (lf 16912728094) (lf 10994736881380318609442))) (node (node (lf 40133852274697) (lf 1548349) (lf 7584211023) (lf 40133852274697)) (node (lf 118207768879239) (lf 963883583311200390) (lf 210014909087806) (lf 118207768879239)) (node (lf 10805813393) (lf 12617996332616565440534) (lf 3318163) (lf 10805813393)) (node (lf 7449468967) (lf 130307497435301) (lf 16107462768) (lf 7449468967))) (node (node (lf 918828891648401540) (lf 1564735) (lf 9445818464107210014896) (lf 918828891648401540)) (node (lf 87971199107220) (lf 7315497029) (lf 3326211) (lf 87971199107220)) (node (lf 1351717) (lf 16846119067) (lf 3482023) (lf 1351717)) (node (lf 106114751766697) (lf 9076870067985174806694) (lf 117659958689846) (lf 106114751766697))) (node (node (lf 14161207443) (lf 11806208975238779502624) (lf 2056371) (lf 14161207443)) (node (lf 51129237069845) (lf 14966972615) (lf 3424553) (lf 51129237069845)) (node (lf 56628540203047) (lf 1826911) (lf 10200834072) (lf 56628540203047)) (node (lf 1482805) (lf 136904835915945) (lf 2064579) (lf 1482805))))) (node (node (node (node (lf 1204357) (lf 93091568025196665124454420) (lf 1117024664621465828) (lf 2064456)) (node (lf 10268876947) (lf 1441187618913386528) (lf 7852564533) (lf 10268876947)) (node (lf 103914386186389) (lf 1712209) (lf 3326251) (lf 103914386186389)) (node (lf 127005875364007) (lf 14967038159) (lf 16644243480) (lf 127005875364007))) (node (node (lf 13221798021) (lf 1107986125593821334) (lf 132507057823949) (lf 13221798021)) (node (lf 30238247673875) (lf 15369609413) (lf 16980599003) (lf 30238247673875)) (node (lf 35736342749201) (lf 14698602707) (lf 3473729) (lf 35736342749201)) (node (lf 1053944579064430754) (lf 6913040483) (lf 12885426211) (lf 1053944579064430754))) (node (node (lf 92919001325703) (lf 106115557187741) (lf 1080995317913600174) (lf 92919001325703)) (node (lf 100615985488007) (lf 4899512329) (lf 17249050873) (lf 100615985488007)) (node (lf 12953329809) (lf 1108007568553853078) (lf 3359079) (lf 12953329809)) (node (lf 16040583343) (lf 13208364209916567371846) (lf 11274838056) (lf 16040583343))) (node (node (lf 113810124955783) (lf 4362592287) (lf 1007715) (lf 113810124955783)) (node (lf 32437673631771) (lf 15906513101) (lf 3547567) (lf 32437673631771)) (node (lf 99517413531813) (lf 14832853149) (lf 3416479) (lf 99517413531813)) (node (lf 8855234388183685070992) (lf 62129454243913) (lf 117660629778496) (lf 8855234388183685070992)))) (node (node (node (lf 1597575) (lf 99517749035156) (lf 1117024664621449384) (lf 16644866148)) (node (lf 86321931657349) (lf 1153027620231053472) (lf 16577781975) (lf 86321931657349)) (node (lf 8117414155484147122316) (lf 16174948559) (lf 3473717) (lf 8117414155484147122316)) (node (lf 10920940892388331929636) (lf 1004422578034032798) (lf 10940022812) (lf 10920940892388331929636))) (node (node (lf 11208302727) (lf 12819341499) (lf 139104127590605) (lf 11208302727)) (node (lf 47832447049751) (lf 1630279) (lf 139105067180221) (lf 47832447049751)) (node (lf 10805829789) (lf 14765670596) (lf 3539273) (lf 10805829789)) (node (lf 12684992677) (lf 107598678076773038304280644) (lf 14362001443) (lf 12684992677))) (node (node (lf 92919001391241) (lf 139101174472885) (lf 13577312605488510992432) (lf 92919001391241)) (node (lf 6715326495144419672198) (lf 1695949) (lf 17249050817) (lf 6715326495144419672198)) (node (lf 319523) (lf 6376104027) (lf 3506535) (lf 319523)) (node (lf 62125695639569) (lf 128108608643271) (lf 16644374568) (lf 62125695639569))) (node (node (lf 7674638247921714299016) (lf 106115691372719) (lf 811059) (lf 7674638247921714299016)) (node (lf 120407194837147) (lf 15906611405) (lf 3490073) (lf 120407194837147)) (node (lf 125906229502117) (lf 1810589) (lf 3473791) (lf 125906229502117)) (node (lf 3557187603) (lf 62129454227497) (lf 14362001475) (lf 3557187603)))) (node (node (node (lf 4630814725) (lf 1396149973036711974) (lf 1958123) (lf 16913317990)) (node (lf 10268876933) (lf 581699) (lf 140754200477928) (lf 10268876933)) (node (lf 122606218076311) (lf 14027432081) (lf 3424567) (lf 122606218076311)) (node (lf 8560081976655523119240) (lf 17248805025) (lf 10603487262) (lf 8560081976655523119240))) (node (node (lf 13355901063) (lf 16845889723) (lf 1957999) (lf 13355901063)) (node (lf 87421443301511) (lf 118211393151111) (lf 1139548160517701820) (lf 87421443301511)) (node (lf 10805829777) (lf 14765555860) (lf 3473751) (lf 10805829777)) (node (lf 15906349229) (lf 130307766132933) (lf 1925155) (lf 15906349229))) (node (node (lf 95118293082253) (lf 139100905971885) (lf 141303419363565) (lf 95118293082253)) (node (lf 88520954929301) (lf 1794243) (lf 3227907) (lf 88520954929301)) (node (lf 1368227) (lf 14832853147) (lf 3342701) (lf 1368227)) (node (lf 106114751783057) (lf 9076870068535266394310) (lf 16644472884) (lf 106114751783057))) (node (node (lf 10134659219) (lf 864796144299262110) (lf 2023603) (lf 10134659219)) (node (lf 981886983818403986) (lf 14027448519) (lf 3227943) (lf 981886983818403986)) (node (lf 8412526040113556504708) (lf 14832738461) (lf 131951059927056) (lf 8412526040113556504708)) (node (lf 12148170899) (lf 136904835916005) (lf 2031683) (lf 12148170899)))) (node (node (node (lf 11074117765) (lf 11437260579116744491030) (lf 62129722662989) (lf 2064619)) (node (lf 12147990677) (lf 1630403) (lf 17181909224) (lf 12147990677)) (node (lf 1318945) (lf 1728595) (lf 3359035) (lf 1318945)) (node (lf 1433773) (lf 140752388325536) (lf 11274616867) (lf 1433773))) (node (node (lf 40134926016521) (lf 35738221977645) (lf 7584210991) (lf 40134926016521)) (node (lf 118209782161559) (lf 1035941177349128326) (lf 210014908956734) (lf 118209782161559)) (node (lf 12953329821) (lf 1108007568553951430) (lf 3514795) (lf 12953329821)) (node (lf 11879702695) (lf 1062977070778040516) (lf 2031651) (lf 11879702695))) (node (node (lf 918828892453707908) (lf 4362592315) (lf 9445818464107209818288) (lf 918828892453707908)) (node (lf 84122707067016) (lf 7315628109) (lf 3350935) (lf 84122707067016)) (node (lf 29140078370853) (lf 9224371956933029675162) (lf 3539313) (lf 29140078370853)) (node (lf 132503030833321) (lf 1908841) (lf 16644489270) (lf 132503030833321))) (node (node (lf 14161240211) (lf 1441187619047702576) (lf 1859795) (lf 14161240211)) (node (lf 85837127663781805736280084) (lf 16040714439) (lf 3457321) (lf 85837127663781805736280084)) (node (lf 56628540137479) (lf 6376087639) (lf 105563317338136) (lf 56628540137479)) (node (lf 11363464594523139899412) (lf 136905372803301) (lf 14362001480) (lf 11363464594523139899412))))) (node (node (node (node (lf 1597573) (lf 11363716799950764670996) (lf 1080992019110461608) (lf 131955757547606)) (node (lf 99516339626131) (lf 106115691421857) (lf 16712130791) (lf 99516339626131)) (node (lf 103914654638229) (lf 62127843434569) (lf 3375413) (lf 103914654638229)) (node (lf 127005875298439) (lf 14967038111) (lf 16912678936) (lf 127005875298439))) (node (node (lf 1105927) (lf 1107989974220062870) (lf 132507057823917) (lf 1105927)) (node (lf 30238650343447) (lf 13758931077) (lf 16980598971) (lf 30238650343447)) (node (lf 35736342732825) (lf 14430134419) (lf 3522881) (lf 35736342732825)) (node (lf 3288703013) (lf 15504023779) (lf 1335363) (lf 3288703013))) (node (node (lf 84122371432581) (lf 139101174472891) (lf 1076488969238724782) (lf 84122371432581)) (node (lf 118208171532423) (lf 5436416009) (lf 141304224751809) (lf 118208171532423)) (node (lf 7084274890716363292816) (lf 9076798001593970114710) (lf 3408231) (lf 7084274890716363292816)) (node (lf 1450033) (lf 13208364209916567371814) (lf 11274879016) (lf 1450033))) (node (node (lf 82209907429036952849055752) (lf 4228341791) (lf 1007699) (lf 82209907429036952849055752)) (node (lf 50029859676187) (lf 14832738501) (lf 3383707) (lf 50029859676187)) (node (lf 125905692598437) (lf 139103053766813) (lf 3359103) (lf 125905692598437)) (node (lf 1466419) (lf 62129454243881) (lf 16644571200) (lf 1466419)))) (node (node (node (lf 1335443) (lf 846776247694688404) (lf 893035) (lf 16913301604)) (node (lf 99516339658901) (lf 1153027620096835744) (lf 16577781943) (lf 99516339658901)) (node (lf 8117414157133615890572) (lf 14027448465) (lf 3522869) (lf 8117414157133615890572)) (node (lf 10920940888539839889416) (lf 17248805085) (lf 13087506460) (lf 10920940888539839889416))) (node (node (lf 13355786375) (lf 12685107355) (lf 139104127590573) (lf 13355786375)) (node (lf 87421443301523) (lf 56630151028807) (lf 1153060609606910172) (lf 87421443301523)) (node (lf 88521357598865) (lf 14765670548) (lf 3293515) (lf 88521357598865)) (node (lf 11611185293) (lf 107598678076773038304280612) (lf 14362632278) (lf 11611185293))) (node (node (lf 24740957921293) (lf 106115557073053) (lf 111225344864161882050265136) (lf 24740957921293)) (node (lf 7896026205551422750854) (lf 1794253) (lf 17249018097) (lf 7896026205551422750854)) (node (lf 417827) (lf 8255152219) (lf 3539303) (lf 417827)) (node (lf 62126769446929) (lf 131407277777095) (lf 16912810024) (lf 62126769446929))) (node (node (lf 7674638256168252850316) (lf 105015911309471) (lf 679987) (lf 7674638256168252850316)) (node (lf 837756402579759250) (lf 15906480269) (lf 3391773) (lf 837756402579759250)) (node (lf 125906229436549) (lf 16980353229) (lf 3539327) (lf 125906229436549)) (node (lf 3691405331) (lf 57731139051561) (lf 15435874371) (lf 3691405331)))) (node (node (node (lf 10000343173) (lf 1396149973036711958) (lf 1925347) (lf 2031723)) (node (lf 12147957909) (lf 680003) (lf 140754200477928) (lf 12147957909)) (node (lf 7010483411371519295630) (lf 132505178579089) (lf 3473719) (lf 7010483411371519295630)) (node (lf 1044928033423917192) (lf 17248788641) (lf 10603749406) (lf 1044928033423917192))) (node (node (lf 13356032135) (lf 12550824091) (lf 7584211047) (lf 13356032135)) (node (lf 100615985504407) (lf 127007486173319) (lf 1153060608667254972) (lf 100615985504407)) (node (lf 12953329823) (lf 1761367) (lf 3490135) (lf 12953329823)) (node (lf 15906218125) (lf 130307766132901) (lf 1925283) (lf 15906218125))) (node (node (lf 112710479126669) (lf 139100905971869) (lf 132507057856721) (lf 112710479126669)) (node (lf 720660063086346376) (lf 1053962173398220994) (lf 3252619) (lf 720660063086346376)) (node (lf 1466531) (lf 14967070875) (lf 3375473) (lf 1466531)) (node (lf 132504104607919) (lf 9076870068535266394278) (lf 16912908340) (lf 132504104607919))) (node (node (lf 10403094675) (lf 1581121) (lf 2056419) (lf 10403094675)) (node (lf 981886983952621714) (lf 14966989007) (lf 3375401) (lf 981886983952621714)) (node (lf 1368103) (lf 16980353181) (lf 16644177936) (lf 1368103)) (node (lf 12550856883) (lf 128108608659625) (lf 2031811) (lf 12550856883)))) (node (node (node (lf 13221601413) (lf 855784546461073558) (lf 62129722662957) (lf 16644964464)) (node (lf 12147925125) (lf 1728707) (lf 2056315) (lf 12147925125)) (node (lf 18144022470673) (lf 1761491) (lf 3375425) (lf 18144022470673)) (node (lf 1532077) (lf 140752388227232) (lf 12080021539) (lf 1532077))) (node (node (lf 40134926082057) (lf 35738221977629) (lf 132507192058063) (lf 40134926082057)) (node (lf 100615985488019) (lf 40136939708425) (lf 210014103650366) (lf 100615985488019)) (node (lf 106113677861009) (lf 999917328870719638) (lf 3391845) (lf 106113677861009)) (node (lf 12819243183) (lf 1062977070778040484) (lf 2031779) (lf 12819243183))) (node (node (lf 87420906365063) (lf 35738356211743) (lf 9445818463007429755056) (lf 87420906365063)) (node (lf 87971199107208) (lf 7315496973) (lf 3416479) (lf 87971199107208)) (node (lf 29139809902597) (lf 1810651) (lf 3252619) (lf 29139809902597)) (node (lf 106114751766673) (lf 62129454243941) (lf 16912924726) (lf 106114751766673))) (node (node (lf 7748434236364146507923) (lf 1441187619047702560) (lf 1859763) (lf 7748434236364146507923)) (node (lf 85837127663780156267462668) (lf 13893165199) (lf 3522857) (lf 85837127663780156267462668)) (node (lf 88859811120685952352403462) (lf 6376054815) (lf 10201096216) (lf 88859811120685952352403462)) (node (lf 11363716799950764785700) (lf 132506789388457) (lf 15435874376) (lf 11363716799950764785700))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1896090825f04fd 0x8fc25a83770b21 0x11d411346278476 0x7c4111421f843e) (w 0x2640b48210844f 0x14fe2b2853e8133 0x1442314c2eb00b5 0x10dc25d462b8ad2)) (q (w 0x108c01182aa8c5b 0x1294257832d065e 0x1dc077462f8642 0x8bc07b46318206) (w 0x85a084c109021e 0x18d625e863388d2 0x1384271856b0a32 0x1732270c5330a6e))) (q (q (w 0x10402285770392 0x12bc23c832e89c7 0x18e60f482168c6f 0x15a42b3463b815a) (w 0xcfc23983448c7b 0x7e40fb80f4867f 0x131426985e883ef 0x18fe23884ae868b)) (q (w 0xf12320c13301bd 0x15942774643874a 0x191604b832e89df 0x12f2323c5650a41) (w 0x142a324c4e70ace 0x156c29a450b8ac2 0x18ac283464b8a96 0x191e32385088c9b)))) (q (q (q (w 0xd02327c1fd04f6 0x14841424651870e 0x195613084bc8ca7 0xa0a32bc5690a3d) (w 0x19662b384e70a3e 0x81a32dc62b0a3d 0x9ec23185230a16 0x11d4105450b8c9e)) (q (w 0x76e0ed81a48c9f 0x7f232ec2610505 0x155a0fec20708c6 0x1752103c5450ad2) (w 0x108c25b4463812e 0x198604b85d68cbf 0xb2c281853b0a5d 0x122424c46638336))) (q (q (w 0x199e24584988ccb 0x1412334c24d0965 0xcba282c19b09ba 0x60410f466b863e) (w 0x19be23683b08cdb 0x692338c2570965 0x10dc25f4673894e 0x19de1bb832e8ceb)) (q (w 0x142233cc1a90349 0x17dc009467b8aca 0x10a425b45f78b7e 0x195e32b85668cfb) (w 0xa1232cc659097d 0x106c25b467f8c8e 0x1a0e2b485448d03 0x892342c4a10979))))) (q (q (q (q (w 0x12f2343c4730902 0x12941ae468988d2 0x1a361b783988d17 0x19c2281c5030335) (w 0x1244112468f86e2 0x72c33f81fc8d23 0x98413f467f82c2 0x80428484df0a42)) (q (w 0x98410a44df83d2 0x14242b284f88d27 0x72c1f681ff031a 0x1584291450982c2) (w 0x1584299456589f6 0x15ac2b085148a67 0x14042af84d48a2b 0x9540d246958002))) (q (q (w 0x13ee2b084fa8d2f 0x83234bc2490d2d 0xd9c1ae469983e2 0x11b410a40ed81da) (w 0x1a760f482148d37 0x46c08c823304e5 0x136e26e84da84e7 0x69226ec1f500fd)) (q (w 0x834105826f035a 0x14da34fc1f1044e 0x98434e45378a7a 0x804323827e8d43) (w 0x135c26a80008d47 0x7040de828889ab 0x135e0f88208837b 0x146a27fc4e509fd)))) (q (q (q (w 0x1a9610a851b89ca 0x66a287c4e50a1d 0x14040cd46958d2a 0x14062ad85588337) (w 0x15722acc47b041d 0x1396293845309ca 0x82a353c0210415 0x11a432a41ad835a)) (q (w 0x14442b386930d53 0x10bc1df44e789ce 0x9a4053821a8acf 0x13f62ad84fc8d57) (w 0xf02275c56109d5 0xfbc0c746ad8552 0x3ac08546af82c2 0x1ac602a806e8217))) (q (q (w 0x120a359c2a90669 0x1aa35ac32303f2 0x15a427b406b808e 0xd02288c5110d6f) (w 0x8dc24146b9863e 0x73c14042378472 0x193632682008d77 0xcc235ec3870735)) (q (w 0x99425e46bf863e 0x11b41d746c186fe 0xfc0c846c38406 0x1264239832c8d8b) (w 0xedc10446c786d6 0x126423884750962 0x10dc25c43b7893a 0x39407386628d93)))))) (q (q (q (q (q (w 0x39e2b0856a81cb 0x121c1fc84cf092d 0x6740cf82748d97 0xfd41d383d88d9b) (w 0x134c33246cf890e 0x1b4e1c2833c8da3 0x1a9e0f886a709ad 0x124406183270685)) (q (w 0x1b5e06185f68dab 0x916122824f0349 0x67c0f981730411 0xd401b8224849f) (w 0x1b6e17e84448db3 0x5ca36ec46b0791 0xe9c1eb46df804a 0x1b8e01680de8dc3))) (q (q (w 0x14d410e846f0675 0x10dc1e2421d8a2e 0xa3c136824488df 0x11941e24517851a) (w 0x2b41bf821c8dcb 0x39c2a4421d84d2 0x152e2ad854a81cf 0xe7a373c30d073d)) (q (w 0x1512374c30d070a 0xdfc2cd45458d6e 0x156c2a046b78c16 0x37c00b80da8a83) (w 0x121c1fa849a802f 0x1bb61fc849c8dd7 0x1bbe266836b0965 0xf1a378c26b0349)))) (q (q (q (w 0x6fc33c46f3886e 0x1bd601783d88cf3 0x82c10881f30cf1 0x25c1984679851e) (w 0x1be623f820c8def 0x17237dc2e50741 0x136c00046fd85de 0x40402780e489b7)) (q (w 0x184a027c11f01fa 0x61c11240fd82f2 0x9d61168274823f 0x89237fc16f0419) (w 0x7060f882270382 0x83213ac22704ea 0xc06741ad835a 0xdbc21840cf800a))) (q (q (w 0x12c425983b70362 0x126423a820908e2 0x1c061ca80de876f 0x15d60e581c90ae9) (w 0x149a381c39701c1 0x99414045278a52 0xac41d283c88e0b 0x1c2624f84b48e0f)) (q (w 0x82c0e0869f04e9 0x134c333470b83e2 0x15e40e686208e1b 0x1c461a486028e1f) (w 0x1522389c0e7097d 0xdac19745498ac2 0x94412381a48ac3 0x38400d83308e2b))))) (q (q (q (q (w 0x13c238bc473012a 0xed425744f18a52 0x832294c36b0d8e 0x120421584230dbe) (w 0xdac32283350c6e 0xeec21846df812e 0x1204174820d035a 0xdac32283350c6e)) (q (w 0x104c31b4719812e 0x1b7c04b836b0e32 0x11ec20984b08dbf 0x934145820b0cf2) (w 0x740d781728cf3 0x18a600f86288e33 0x12a238cc1530e31 0x105422344a98832))) (q (q (w 0xaf614e82bc888f 0xaea150c2a10751 0xa6c15542bb853a 0x6260aa81888557) (w 0x10c21d4c4150889 0x104c21944318826 0x5ce0a981728867 0x5d20b8c15302e1)) (q (w 0x122c113417582a6 0x11162448494844f 0x126a38dc48b092d 0x105436d471d8912) (w 0x10862078420882b 0x1c1a0bfc14d02fd 0x131436343e187c2 0x68e0d1824e8d8f)))) (q (q (q (w 0x18ba127c4c50a51 0x70434f452985aa 0x626c80008383 0xb2a115c51d0455) (w 0x14c416544d98a5e 0x8ae2b4822a8597 0x13b2274c55b09d1 0x158c27944ed8a7a)) (q (w 0x13d62af84f489e7 0x1362000c53b0001 0xb4400944d98a76 0xa7e14f801285a3) (w 0x4a14dc29b0025 0xa7400942918522 0xb5616a8012853b 0x4a28ec5fb0025))) (q (q (w 0x4416b40138b1e 0x14be2d482d68023 0xb5a003c00705ad 0x16dc297400d801a) (w 0xa860ac82a085af 0x1472148c5a70521 0x1634009451d8b86 0x14a616785288027)) (q (w 0x1b0a284c4850a11 0x196c13d452f82c2 0xeca298c25f0c76 0x19bc0ff43b382c2) (w 0x8fc2c9453b82c2 0x7b40f586948a7b 0x57e0fe820102be 0x121433d853f0a75))))))) (q (q (q (q (q (q (w 0x3400885f683db 0xa6a29dc619000e 0x17da2adc0b90162 0x85a2afc0b90162) (w 0xf622b1c25f015a 0x16360c18569891e 0x163e21881b50965 0xcbc19a82e908f2)) (q (w 0x5d22d3c36b0c6e 0x7d410641758352 0xa8c19845a982d6 0x17ee0b4820c8b6f) (w 0x18be3438181053d 0xe622c7c58f095d 0xc8c14d466f861a 0x1a7e19a86450d2b))) (q (q (w 0x18ea298c23f0a61 0x193612f81e90c9a 0xa2c0ea81df0de1 0x9b414646c3851e) (w 0x1b0c38a81d50db7 0x1bc615183328d87 0x68c0f980210411 0x12cc0d586728347)) (q (w 0x6c40b941ab896e 0x11ec104820b0042 0x82a339c4b70966 0x6920d1c1f30346) (w 0x13520efc1df03aa 0x11e41a141f3814a 0x9a4053863489ab 0x1c1e0e582848c6b)))) (q (q (q (w 0x1c7e0a6814b0319 0x12941c5832501d9 0xc9c060807e81db 0x1fe04380eb03ea) (w 0x21e26c85530841 0x29605281ef042d 0x64a075c3ed0c19 0x129c25941ef8072)) (q (w 0xe2e175805c83eb 0xcba1f6c1790791 0x27c1974553813a 0x1c8e1d2846e8e43) (w 0x12f2225c41b0895 0x2a40f9426784ce 0x7ce05382168153 0x1c96175801f0555))) (q (q (w 0x1b5a2a9c31f0aa5 0x7c410546d78196 0x104620883ae8e4f 0x63a394c46d0791) (w 0x135a395c14d0296 0x11ec259472d849a 0xc7c199472f841e 0x1544279817e8e63)) (q (w 0x1046207841089e7 0x14722a8c0250535 0x61c1144733813e 0x1cde12d84bc8e6b) (w 0xcfa2a8c1530aa1 0x12ea39cc2ad06f6 0x18c038473b8946 0x11040c283d68e7b))))) (q (q (q (q (w 0xa0c2b281908883 0x124436b83408e7f 0x1d06293827e8daf 0x85a3a1c56f0979) (w 0x1aa6315863d0d52 0x64207ec3db01f9 0x8c40d147458a8a 0xcc417382aa8347)) (q (w 0x140458747865e 0x12c625384b08e93 0x135e26b86a702e5 0xd0419e80350199) (w 0x9d436684d6819b 0x1c1554227844e 0xcbc19882e704eb 0x1a9e28d854e89af))) (q (q (w 0x159413d474b842a 0x146427680d28e9b 0x7840eb81a489db 0x55c0a9820883c3) (w 0x27404f80128a33 0x4c06385888027 0x18ac10b4013813a 0x22c14e45898a3e)) (q (w 0x1aa613086a88e9f 0xf641ea81c30311 0x70e20b82a08313 0xa7a20bc1790e7d) (w 0x131c24c4751864e 0x1d5617482aa8ea7 0x4054817d0431 0xaf2000c5030336)))) (q (q (q (w 0x82a054c3cf05fa 0x131424c417d811e 0x19e62668678879f 0xf3a3abc4c9095d) (w 0xdac19a47598916 0x1d7621184ae8eb7 0x3d208fc48f023d 0xb437a475f845e)) (q (w 0x89401680dc8deb 0x1c160e787048ec3 0x1d8e05e86870685 0x37a3b2c2fb0579) (w 0x4be020812f016a 0xabe21c82af0789 0x10e601283b902e5 0x1d9e06d802b01c1))) (q (q (w 0x8343b4c1ad02e5 0x109c0b683be8ed7 0x125e1fe84968edb 0x236046804701ad) (w 0x199206bc31f0685 0x6b421c476f898e 0x1dce1b584b68ee3 0x35a361c1450d85)) (q (w 0xe1c11347758196 0x7c436c80cb067e 0x53c10a42278916 0x98410b4777829a) (w 0xcb4011832e8ef3 0x1dee12f82828047 0x13861bf84e10675 0x8c19780770521)))))) (q (q (q (q (q (w 0xe721aac35506b2 0x15fa1acc4c50266 0x5ac108477d8692 0x1e0615482748eff) (w 0x2b414b829509c1 0x44003829089c3 0xe7a3c2c30d0f07 0x12341a14787861e)) (q (w 0x1e2e0d881708f13 0xfb614c829507d9 0x1e123c6c2530965 0xddc25a47858626) (w 0x1dc04d82908f1f 0xe2417287808f23 0x1e441ce83a10eb6 0x8bc07b80f5025a))) (q (q (w 0x8c23c84b3095e 0xa442f884c506d6 0xcc2148c5f506aa 0xbec1a1435588e6) (w 0x1f42b047818682 0xdcc335407d80ee 0x7ce0f481f28f23 0xa423c9c4f90325)) (q (w 0xb9c198407d80fa 0x6c0704291865e 0x1e5e1f483ec8f2b 0x1e122c4c58904fd) (w 0x134c24e47858be2 0x19941a485ec8f33 0x1f603e85f88f37 0x12720f9c26903e5)))) (q (q (q (w 0xda419a479d899e 0xcf401a83408f3f 0xa9415082368f43 0xdcc048832d01ea) (w 0xae415a800d0f22 0xd5c00480bb0686 0xad6244831f0f42 0xa8411b838701ed)) (q (w 0x12243d083570012 0xa862f8807d063e 0x146c1c386ab0b2d 0x17141f681790a9e) (w 0x17642f782a10802 0xc7c24487a107ba 0x1f42fc82b50afe 0xba421842a18be2))) (q (q (w 0x8e41bb878f065a 0x3dc078819f045e 0xfe41fa8343022a 0x1e841ab82a10572) (w 0x122403e8009063e 0xc7c3d041158bf2 0x45438e419f8912 0x8e60638346822b)) (q (w 0x1262150c4c50bf1 0xdce15082b5890e 0x127424c8471049d 0x2743af424f8542) (w 0x2761b586370ee6 0x1d6c1c4810301e1 0xaac00683990742 0x14a404e842908ae))))) (q (q (q (q (w 0x2761b580030012 0x169c04b879b0afd 0x17c4127849d013a 0xba4257409d8542) (w 0x126436384710556 0x40e15080f186d6 0x3d4216822f0ee5 0x2441c48357001a)) (q (w 0x2b42bf859706b2 0x153c28d82190156 0x10042e2817907da 0xc00485f10206) (w 0x2742e981e90542 0x17bc2f983e506d6 0x2841ab83588207 0x8bc08280f501de))) (q (q (w 0x40c24a84710966 0x27415080030012 0xed424a409d86d6 0x3be31b875b08e6) (w 0xa8404e85610b4e 0x10a4155409d86d6 0x18dc3ad81038846 0x41407a424f86d6)) (q (w 0x93c078865f045e 0x241b5809d0a52 0x17b42fc82a10006 0x153c28d8692813b) (w 0xdcc04e85ea820b 0x1f62ec807d022a 0x19da04ec0810401 0x11e425941158122)))) (q (q (q (w 0x11c423c87a0849f 0xdce37d84b686b3 0xcba1f6c12704fd 0x174e048845786da) (w 0x9fa03ec07d0be9 0x1b1e12f86ab8246 0x191237dc00d0f09 0xc8c197475f863e)) (q (w 0x1e0e00687828f0b 0x1bea258c4230961 0xb8c37dc30d0be2 0x165c056833a8f23) (w 0xa5437483890bda 0x1e0a3d1c37b052e 0x1e8c1cf45f18be2 0x17c23c1c7910be2))) (q (q (w 0x12ba3c8c381070a 0xb943d1c32d08f2 0xc8434547a585c2 0xe62345c7a50be2) (w 0xe323d3c3690542 0xe8433287a98266 0x1e9c15082cf059a 0x19942f647a786d2)) (q (w 0x15fc1a485ea8f57 0x17d415087ab0f4e 0x1eae24c85f48f4f 0x1eac243846f0bdd) (w 0x17d414c829507ba 0x7a43bc446f8d06 0x1c8a3d6c0ab0ef3 0x11bc24e43df87be)))))))) (q (q (q (q (q (q (q (w 0x12742fa446f8bea 0x73c18584508e47 0x50c2b985e10f5f 0xe242cb45e18282) (w 0xd4419d85f1015a 0x17841cf83a106f6 0x17b42f5879b0afe 0xf142a685370cca)) (q (w 0xa6414b8295086e 0x155c3d385f50bb2 0xa5e39183dd08de 0x17d414b82b50bdd) (w 0xad605384ec852f 0x1e0a1a8c1330ef9 0xd441cf83a10706 0x19942f6821d0b2e))) (q (q (w 0x5e42a6854b0a6e 0x100c2f585c50f2e 0x17cc37685ef093a 0x17d42ec8295052e) (w 0x6d421942978f4e 0xe7e1af835c86a3 0xa5e2fa82a1052d 0x1b3c1ed84770b1d)) (q (w 0x6443cb81770bde 0x14b429584ff0d06 0x15cc0e6803d0592 0xbe417a85f30bd6) (w 0xa542f886fb061e 0xa4e26283050526 0xdac14982d30d15 0x1f42ec849507ba)))) (q (q (q (w 0x17d42fc84c5052e 0x1e5c103844e8527 0x15cc1f881cd086e 0x1bec18785f30bd6) (w 0x12bc1ae841b0be2 0x1314182807d0bb2 0xf43a242078bea 0x15cc1f881cd0f2e)) (q (w 0x1bec18785f30bd6 0x5e410383610be2 0x11c423984870bde 0x17d42ec85f90526) (w 0x9a42704207852e 0x17b42f883830b2e 0x1764103879105ee 0x100c24a4207852e))) (q (q (w 0xfec24d4293899e 0x17d415087aa8593 0x100407885f885f3 0x15fc2f0849d0e2e) (w 0xf1434185570692 0x17b414c829507ca 0x121c2f784370912 0x81c2e285eb01e3)) (q (w 0x1bea14ac5f505f2 0x1f414a85f3073e 0xbe42398471052e 0x17ca03ec5f50542) (w 0x127420185eb01e2 0x171417c807d0722 0x1f614b85f5040e 0x17e4078c2e30f49))))) (q (q (q (q (w 0x17d4150829700fa 0x81e0e5845080fb 0x102214ac44308b5 0xaf419e42978316) (w 0xa8619283408533 0xb8e24880bd0d71 0xef217cc3690659 0xe4623e83c10f16)) (q (w 0x1d821cfc48b0935 0x4e406d44098172 0x116e264865e889f 0xcb2237c4910451) (w 0x60c11244e186d6 0x14ae04b820c89db 0x1244016802f0ec5 0x14b60e4827a805b))) (q (q (w 0x1d420bfc4f502fd 0x123419f83410572 0x76e0e881da89eb 0x16322b9c48f0441) (w 0xf94157457f874e 0xc8c04584dc855f 0x3d611980f489bb 0x12bc0da822d0349)) (q (w 0x3d408c42338966 0x15fe1fb857e81eb 0x72c34985110e3d 0x151438f45118b72) (w 0x16e415881cb0792 0xf741fa83fd0b66 0x1ae22cbc151029a 0x13142e045c58912)))) (q (q (q (w 0x178609980e08bb3 0x17ae28f863d0d81 0x17b62d683490b55 0xf222f7c545078d) (w 0x17c60a8814d0562 0x16ca2f9c7590b81 0x27c2fd465f8de6 0x7360e6871e8bf7)) (q (w 0x9fa345c1f10bf5 0x61437046fb8242 0x1c8e2f985bc8dc3 0x1a4a3a2c36b0ebd) (w 0x16aa3a8c14f029a 0x1b7a3afc3dd0be2 0x52626281490806 0xedc12686930b49))) (q (q (w 0x1d7c2a7851b0292 0xf3c24e84870b66 0x16d40a7814d098a 0x1c8c2d187450b5a) (w 0x120410641498b7a 0x16d626285bc876f 0x17b2349c0ab0431 0x15ec2da85bd0cca)) (q (w 0xfc2d541498292 0x106c11d84b48b6b 0x130c28885a48bdb 0x14460a7814d098e) (w 0x170236fc713078d 0x17bc39541498292 0x16742d9803f086e 0x5440a6840107ea)))))) (q (q (q (q (q (w 0x16d439545ef87ba 0x53c0a686928b6b 0x5440a686f28d27 0xf5c17e82ba8de7) (w 0x115e22b858a8e27 0x16ca2c6c7130b19 0x1e642d246f38de6 0x8ec34046a18d42)) (q (w 0xbbc0db84308d03 0x165e2cb85aa8e47 0x7f4283862b0d41 0xcbc2d1823b0102) (w 0x11c4239848b0966 0x534262836b092a 0x17040a4859f0296 0x1d7e1bb858a8d43))) (q (q (w 0x12da2cbc5970d41 0x106c041823b0ebe 0x1d7e1d7820303fe 0x176415183550931) (w 0x14fc10183b10102 0xf842a785470a1e 0x16ac2d885b3090a 0x53c0a6840107f6)) (q (w 0x5242cf81510296 0x16921aac6a107ba 0x2042ca80d90262 0x28c056803904f2) (w 0x1cac38f820303fe 0x13fc28787770432 0x52c0a7814d0a36 0x168c1ee81490b3e)))) (q (q (q (w 0xd542ce86a10be6 0x1444239849884f3 0x17cc2d183550b3a 0x176635083dd0b82) (w 0x1d442d281310519 0x96c05681c70b2a 0x13f43bb82190e3e 0x80c283850d0c56)) (q (w 0xa8c2ec83310102 0x53413c85430762 0x14440a8814b029e 0x17cc2d183550b3a) (w 0x121435083dd0b82 0x1d7a098c1490b3e 0x1a4c289867b0a7e 0x53c24281310af6))) (q (q (w 0x5242cf81510296 0x168c1aa859d0a22 0x1a841ee85c10be6 0x4fe09f828c8263) (w 0x15ec12d81c70ae2 0x1a4c3bb871f039a 0x17c42a7851b09fe 0x16e42d985ab0b4a)) (q (w 0x16c41fe83f50b2e 0xd542ce85110262 0x1a841ee85f30b46 0x1582098c5bd0b82) (w 0xe820e6c36b049e 0x123c370421985ee 0xec415f83c8849f 0x1a0c27e8541031e))))) (q (q (q (q (w 0x52c0a685070a1a 0x5242cf848502a2 0x20433b858a831f 0x7fc10185c1047e) (w 0x16ac2d98485031e 0xf741fe83f90b62 0x52c0a784cf088a 0x16b418f81490b3e)) (q (w 0x100c38e418f8262 0x4c42d6818f0b3a 0x16942688664831f 0x63e09885ad031e) (w 0x167c040808308ad 0x4c42d6831f0292 0x16c42f785aa84f3 0x111413c8203090a))) (q (q (w 0x4c42d6814b029e 0x5242cf818f0b72 0xfd4379428d89a6 0x9e410184850b62) (w 0x16b40a5814f088a 0x1c7c27b86830262 0x16e40e581490b3e 0x16942e084c5031e)) (q (w 0xfc42d54203851a 0x63c2dc820304f3 0x143427e85b48407 0x63c2dc82790406) (w 0x16b41ee871c8407 0xa8c27042798262 0x151c29f83b10b82 0x16cc2428437078e)))) (q (q (q (w 0x1a8420083fb0b62 0x534101859d04f2 0x5242cf81510296 0x16b418f818f0b72) (w 0x2042db42038262 0x143c29f82050762 0x8fc1e3854f0a8e 0x16cc2d28485086e)) (q (w 0x10041fd84c70b62 0x52c0a7814d0cca 0x16e40a4859f02a2 0x4542c583dd031e) (w 0x15ec09885ad063e 0xfd432f414b8406 0x142427b85b10d06 0x16940e5823f0e3e))) (q (q (w 0x162c0a5859d0ea6 0x5440a7814d022a 0x16e424481490b3e 0x4c42d6831f031e) (w 0x17041ee82030af6 0x4c42d684890936 0x10a4189845e822b 0x5261b783728263)) (q (w 0x2040a5c31f0ac1 0x53e17582aa829b 0x194208ac1150b79 0x12443ba41518912) (w 0x80e1b18528831f 0x14c213cc4850765 0x1d4009428d8242 0xafe04b869e8027))))))) (q (q (q (q (q (q (w 0x1b0a043c40f010d 0x121429742f7899a 0x89e386822686ab 0x1cb21b9c3230e91) (w 0x12141d843b382ca 0x43a1e4c3a502c2 0x4b407b43f98e46 0x5cc086810f000a)) (q (w 0xd9c33840f78e32 0xba425b410d894a 0xfee33285e486cf 0x11d437b87710a55) (w 0x111604b849908e6 0xfec22283490af9 0x127426184030bc6 0x1a6c1e343fb8986))) (q (q (w 0x941dc82aa88af 0xf1615883c48773 0x130e2158255096d 0x65e0228181032d) (w 0x14aa263c09f0e9d 0xe72268c0970ed2 0x6ec22842198432 0x16a41b941b98372)) (q (w 0xdc19f41bb8116 0xbc19f40378066 0x30427a44d38056 0x141e0078005070e) (w 0xebc16d841f0cc5 0x12e216dc1150762 0x1a1d8c4a106fa 0x12ba25cc315061e)))) (q (q (q (w 0x392284c58f085e 0x45402740e5822a 0x57e08a815e809f 0x140a26dc11509b5) (w 0x4542824503822a 0x66e08a819a8a0b 0x2286c1150cc5 0x9943554001822a)) (q (w 0x1140c08198822b 0x60c1fb83d68333 0x1d042b7450f874e 0x124406183408a23) (w 0xb9c1b34327864e 0xd9e0a183a085cf 0x6760ce81a104b1 0x1892049c0930dfd))) (q (q (w 0x68612f82170cb6 0x143a276c48f09d9 0x5840c94529891e 0x8e615c82388a5f) (w 0x1272298c1790d39 0xc7c14c43fd87fa 0x12ba14cc489033e 0x104e209841906d6)) (q (w 0x1b8a20cc4450939 0x118432440338066 0x7c426844458a3e 0x150618f84e089a3) (w 0x150e1b5831f0045 0x15c613281230505 0x9f22a9c36d0aa5 0x1ca410a457b8c8e))))) (q (q (q (q (w 0x15f61b583a0842b 0x186430e84c50825 0x162e15883de8827 0x107620f841d0a19) (w 0x7fe0b0848503fd 0xaf2286c5650325 0xdb435e40318062 0x159612e873a857b)) (q (w 0x140a2cac1cb04f9 0x18b2281c26304ba 0x26c35945978dca 0x167e23283c68b3b) (w 0x19ca2d1c4c90d1d 0x12ea2d2c24d099a 0x5fc0cd45a984c2 0x66e0c383d882ff))) (q (q (w 0x11c424f87370445 0x9b40aa81a48b57 0x104c111822504d6 0x57411e81fc8b5b) (w 0x99e2518266847b 0x7f22d8c43d097d 0xf2a0aec15d0486 0x11dc1de424382f2)) (q (w 0x69620981a48797 0x9120e0c4130381 0x104c28b42458826 0x16ce20987148a2f) (w 0x1c2a2dac4130d2d 0x104c00345b78826 0x6ae20981aa800f 0x320efc41303bd)))) (q (q (q (w 0x104c008400d8826 0x135e20984d68023 0x78213ac41304e9 0x104c17b41e18826) (w 0x8ce209823285ef 0x12e20edc41303b5 0x4428e44138826 0xa2c13581da8973)) (q (w 0x76c36d45b9851e 0x76e2dc82470b66 0x2d403280f50235 0x1c00684b880cb) (w 0x55c0a9820c81eb 0x15402b843082af 0x38202ac10f096a 0x2e433644b9809a))) (q (q (w 0x74c0ee81a48b7b 0x9c413781a48b83 0x12d4177805a84df 0x11ec0b285a300aa) (w 0x5f43bf810f0422 0x15612b808f0132 0x69202dc1f909d9 0x106c1d7408f84d6)) (q (w 0x5f60c185728133 0x9ae0a9872d0b85 0x18b2047c26d011d 0x143a136c3c508ca) (w 0xbbe247857f082a 0x1d741ff84230795 0x145c0e882448797 0x4cc06d41d18b72)))))) (q (q (q (q (q (w 0x2dc0e04245816e 0x143e32583e08383 0xf5a28bc71307b1 0x1d6428e4573882a) (w 0x16da2d1c0b90162 0x16e60f881ad0b5a 0x17da0b3c1670acd 0x14ea2b3c0af016a)) (q (w 0xe822ecc30f062a 0xe2429d43198632 0x17be02285f68bc7 0x1b922f8c4c90eb9) (w 0xffc1df45f3886e 0x6fc08d46198846 0x11405a86408c3b 0x100e201879c8c4b))) (q (q (w 0x190602580450a39 0xb941d087a90731 0x163c25782cd059e 0x1576293855c8c8f) (w 0x1132164c4870591 0xa4c21941a7834e 0xefc23a81b505d2 0x1be410682110782)) (q (w 0xb6a149c16b0802 0x4f40e8443388ca 0x192636c829c83a3 0x892325c3130741) (w 0x100424e46518162 0xbbc0e2821e8cb7 0x9f2177c1830a52 0xdbc29d44e589ca)))) (q (q (q (w 0x99433a452986c2 0x54c30c85ba8cbf 0x6ae0df81aa82a7 0xd520aec15d02bd) (w 0x15620afc1fd0d02 0xfec2e841bf8e32 0x10f421d843286ab 0xfee13384bf097a)) (q (w 0x10ce30683eb0c3d 0x46c08b838303ed 0xece1d9808e83ef 0x6920f0c4b103c1) (w 0x195c344442b8856 0x12fe31e86548963 0x15660f6852104f9 0xde62168379095d))) (q (q (w 0x962172c2e50b1d 0xb94257422d845a 0x7f62bd81fc84b3 0x802172c4b10d45) (w 0x148431e867b0d12 0x802258c27d0a3e 0x16ee0f482610af6 0xf3a1c5c01f0715)) (q (w 0x7c404945d18912 0xf261f183c88127 0xaf2098c4c90261 0x5640a9412d825a) (w 0xaf6247844082a7 0x19202ac13900a9 0x103c20e40658012 0x10760ab85b687c7))))) (q (q (q (q (w 0xb6a220c47b0b55 0x8c15542db8822 0xcb4174849d076a 0x11c41b584af08e6) (w 0x152174c4c50932 0xb4c032405586e2 0x15bc23686a480cb 0x16ae21b86750dbe)) (q (w 0x16de1f883e90c21 0x12cc25b84a70855 0x18461bf865e8857 0x186625283610c8d) (w 0x98431d85150c21 0xe0e1c185e28a2b 0x9fa2f1c0270bed 0x6c407b42e585ca))) (q (q (w 0x43425b872f094e 0x3de12b83710ce2 0xfe408781bf0f1d 0x3dc264825706e2) (w 0x43630e827281ef 0xdbc29483830dcd 0xe7418983828363 0x6c609981b10742)) (q (w 0x8520dfc3e30759 0x14e429a851b0a96 0x16d40fa81a4842b 0x9ce051877883eb) (w 0x58433d853f02bd 0x12de262849482bf 0x19da29ac30f0735 0xcd229cc0890646)))) (q (q (q (w 0x1c442c240218042 0x18ee0c281a48c3b 0x14e029809b021d 0x6ae14581ab051d) (w 0x60e0c1848f0b19 0xb92145c2e10555 0x224085428f84ca 0xb962b986ce8217)) (q (w 0xf3a2b9c51b0e85 0xba42c28711090e 0xc6c20982aa879f 0xa6a170c2e105ea) (w 0xa9416b800d0022 0xa7c199458d8552 0x3400382750022 0x4f40d5427585ae))) (q (q (w 0x7da0d5c253099a 0xc0c1cd465780be 0xaa4209827500d6 0xc8419a82a7003e) (w 0x2c402d401f865e 0x12e02585ee80b7 0x1382035c06100d1 0x4416b829f0536)) (q (w 0x80c189800d000e 0x13241b583a10432 0x7b404086f084eb 0xaac270430382be) (w 0x15ee2bd81fe8bdf 0xd8e1b183210659 0x198e23984810441 0x8220f1c1e30511))))))))) (q (q (q (q (q (q (q (q (w 0xec301416582ca 0x284199403b8aee 0x44003800d053e 0x19b6216858d05ae) (w 0x12bc01187550659 0xf842a286ae8ce3 0x19de1bb878c8ce7 0x19c623884730ce1)) (q (w 0x1d741e584a50b19 0x1a060a182748797 0x106c19982a304f1 0x2643ab468988f2) (w 0xc0c0ff847908da 0x2660b0853f06d6 0x8ec3b986890965 0xdac0af80810132))) (q (q (w 0x11e419640998a7e 0x121433d809882bf 0x15dc132852c8133 0x6c40a0811d0b32) (w 0x50413a41ff84ea 0xf860bc83e08607 0x1344296c0250a55 0x1344296875a8d13)) (q (w 0x3f2268c09703e2 0x3f6056821b02ee 0xbec07e86890bb9 0xc34221862b0732) (w 0x9940ff853b0a3e 0x11f4190823b0852 0x1d6c2cc84730902 0x6c432281cd0c6e)))) (q (q (q (w 0x16fc0fa85cd012e 0x10aa07ec36b0986 0xa540d241b18b66 0x11dc25381670b82) (w 0xaaa0b3c3ff0846 0x8c2f741f58bf6 0x59c1e541ff86d6 0x3414d832c82cf)) (q (w 0x25404280f105ae 0x169c1d0861908f2 0xa561b581430c8e 0xb54035c04100d5) (w 0xbee0a1821885ab 0x19a40b5847b0411 0x1d4050430d849a 0xdac17d82948797))) (q (q (w 0x5942188772852b 0xdac2c7847b049a 0x754035829a8857 0x8c2d9838b010a) (w 0x12cc2848677065e 0x14ec252832106c6 0xbec1d080f10636 0x1ae2df836b0286)) (q (w 0xd8e26084670675 0x13821c5c47903fd 0x3c41c5444388f2 0x12da12cc36b04b2) (w 0x3bc2b0446788e2 0xed422140ef86d6 0x110e1b587730966 0xdac2c6866d0f45))))) (q (q (q (q (w 0x12de16b829e88ef 0x167423c8379001a 0x163423b84e10a72 0x110c233437986d6) (w 0x17fa221c36b0966 0x119e2db860107ce 0x172c2e383e50b91 0x75409f446788ce)) (q (w 0x57c259413f811e 0x75628c85a082bf 0x1e3a0e0c0970381 0x7021bbc37707f2) (w 0x156c06e41c1891e 0x132c0f143f9866a 0x1cb20f1c24d0766 0x541d643b382d6))) (q (q (w 0xeb604b85a6802b 0xa521c8c0950721 0x3141144295899a 0x11de11f86fa818b) (w 0x13061bf80ad0d51 0x54c1b581670be1 0x9b20a9c4c90892 0x59e21b86830c7a)) (q (w 0xa8c0f685ed04f1 0xdac2b0875b08f2 0x1bd406c426d8a7e 0x3160c380c484f3) (w 0x83a1bbc47906ed 0xaa41e143bb8776 0xba42e6444982de 0x142617485e68987)))) (q (q (q (w 0x2640e4803d0f25 0x1324306857702c2 0xfa428482e90133 0x1a0413a81410986) (w 0x146617485848987 0xb341c644c38986 0xe8423c813303fe 0x96430c86470732)) (q (w 0xb0c10342cd86d6 0x14fc2ab81930792 0x153c2a3868309fe 0x58421b81cb0b16) (w 0x18342e685e70c3e 0xcdc14a82cd098a 0x19c424a429588ce 0x101c14a8585098a))) (q (q (w 0xa561a4836b0986 0xa5614a82e90c25 0xa5614a82e90c05 0xa5614a82e90ba9) (w 0x161407e86810a11 0xb0e3018349052a 0xeb41c6c3490b09 0xba414a86030586)) (q (w 0x12ec11d8708852b 0x107c26c850304fa 0xec418483070836 0x155c2b68207089a) (w 0x153c341854b0a4e 0x187c0e584370b16 0x173430985e708ce 0x17d430b86030c1a)))))) (q (q (q (q (q (w 0xa5426284cd0992 0x7042cc429586d6 0x16fc13082650bba 0x9f4162850c8383) (w 0xb0e0b083ef0ab2 0x147a162c68507f5 0x7b432943078982 0xf3c14a41ed847e)) (q (w 0xeb617384308613 0xb3619b82cd0611 0x50407e80990ba9 0xfbc34082750bce) (w 0xb341c685cd0c1a 0x9e204cc2e90c06 0x15dc00f82bf0ace 0x164409081290b32))) (q (q (w 0x25c2df811d01ee 0xdac322847d08e6 0x6c37a82be81ef 0x3f6322847d08e6) (w 0x6241bd82e10735 0x36405180b50d52 0x13042cc813301fa 0x177407b82830a3e)) (q (w 0x1d6c239847d0642 0x25c32284d10382 0x10342df836b052a 0x187c26685e70396) (w 0xba42e680990992 0x7c2bb40f78612 0x64c2ee803d0abe 0x9b428984f90ef2)))) (q (q (q (w 0x58430183ef06d6 0xa342ee40fd8146 0x159c2af85910b32 0x3f607e80950122) (w 0x15dc24786570e69 0x4a42ee825b0b32 0x19fc2dd81fd0242 0x2442fb8591047e)) (q (w 0x72c0408085012a 0x7ba0c4c48502c2 0x62413680d909f2 0x72c30183ef01fa) (w 0x99416140fd82c2 0x4cc2c88599047e 0x3dc2ea80fd0272 0x179c30f81cb0612))) (q (q (w 0x173404c84cd0992 0xa5417486030c1a 0x3de04f86fe8133 0x1ae207ec31f0679) (w 0x133c31040c98192 0xcd41c8832c8313 0x7be1c485348383 0xf1c0ad83a3077d)) (q (w 0x63627e854b031a 0xb3c16982030635 0xe7409a839903fb 0x8bc318420386c2) (w 0x1294190856106ba 0xe7425284b306c2 0x80e1c0820306c2 0x199c304422f899a))))) (q (q (q (q (w 0x1c42117c4cd045e 0x133428c826d8cce 0xa56117814304f3 0x9b215fc7590c11) (w 0x16ca117c22f099a 0x16fc2c281fd027e 0x94414a86670742 0x12941b084cd0966)) (q (w 0x1a04035413f845e 0x1bba035c4cd0b0a 0x7940de822108e2 0x5b4047828903c2) (w 0x1cb40f8824d099a 0x1692047c26b05ee 0x1dca047c08f06d6 0x16b412885410eaa))) (q (q (w 0x1426684910186 0x1613c82bf03f2 0xc7c2a180a10ac1 0x1d640d58609037b) (w 0x23c13c800506d6 0xb9c10c82d6800b 0x6f41b58253027a 0x133400785af0a82)) (q (w 0x9e404780050357 0xe141bc4005827e 0x182418f85430dae 0x133409f875903c3) (w 0x1613c808f000a 0x4fc26683b303c1 0x23e3ac800504f2 0x7863ac82790c11)))) (q (q (q (w 0x9340f182e70855 0x420f1c4cd04d6 0x88c1c2828705ce 0x6f40fc80c3064e) (w 0x78c0d581d103b6 0x23c0f084910a82 0x1413c813f099a 0x120c1e681c2800b)) (q (w 0x55431d408f867a 0x1aa09fc3a707b6 0x16002875901a2 0xb5c035c29b0a81) (w 0xc54209800d0022 0x9d4078831a8357 0xe7410c83810356 0x50c266836b06ce))) (q (q (w 0x7461c287868387 0x76e257847109a9 0x78606580c30535 0xcf20f1c4810521) (w 0x15f20f2c29d053e 0x10820e8c1d10356 0x9fa0fec5050aaa 0x1d340c94221888a)) (q (w 0xcd2111c1c9007a 0xdb40678109029e 0x1ee03d831f0642 0x33e29886a707c1) (w 0x53e2df82e90b85 0x145a117c3f505c9 0x2e0ac81550016 0x2f417187650685))))))) (q (q (q (q (q (q (w 0x7520aac31f0922 0xcd20acc5a1049a 0x121c11741d586da 0x9461d6815e845f) (w 0x9ae1c0835f0739 0x1aa136c4890679 0xcb2035c51d029e 0x138428e427986da)) (q (w 0xa1e0a7829f0536 0x192144c4370789 0x1e82032c3890266 0xe043d04295870a) (w 0x120c1ad8010857f 0x1bfa161c3a70566 0xc8c11b42cd83e2 0xfc430f423789ba))) (q (q (w 0x82e04b820a85af 0xb8614883b90661 0x49414242e58422 0x9401042f78392) (w 0x9621283bc8043 0x25400c87030041 0x123415986d28033 0xc7c1af832e8613)) (q (w 0xcf61b4864a864f 0xa821b0c4cf07f9 0xd9419742a18702 0x75604881d486cb) (w 0xd9e191808b065d 0xe0403b847106b9 0x1de18f83270542 0x8542a586dd0675)))) (q (q (q (w 0x173c0bc83e9043a 0x85615880ad06fe 0x1524149858b0c1d 0x14542b585d70cc2) (w 0x85420186210c22 0x1ec197421d84ca 0x164c1b68091089e 0x147c141811d0242)) (q (w 0x18842e781cb0d52 0x185436582c90dd6 0x44410980ad043a 0xba4302837f04ca) (w 0xcc41cb879480f7 0x14f4111421d8046 0x6c2bc81d5024a 0x7b2023c5cf008e))) (q (q (w 0x4e419a85930546 0x11c070811d072e 0x6434c85d702c2 0xa7a023c2e90b9e) (w 0x1d1c24083230812 0x199c302814f008e 0x183c1cf83dd0916 0x14f4258404785d2)) (q (w 0x2043308091090a 0x173c30781cb008e 0xba413282c90dd6 0x1984048853c808f) (w 0x28c0e580db04fa 0x504200833b0b9e 0xa242bc860f08d6 0x14cc2a487af0b16))))) (q (q (q (q (w 0x59c2b5851f0aae 0x18541588675086e 0xe7c0c483dd008e 0x181403d85df0cce) (w 0x11e174837f04ca 0xb62e2802d0e01 0x8bc28f81670c29 0x9c409482830c1e)) (q (w 0x173c2bc85750af6 0x79c23f825b0b36 0x181402380450082 0xcc06f8225043e) (w 0x624267848b0b26 0xd1429e839f07ba 0xb430580910cc2 0x21428e86670b46))) (q (q (w 0x166a019c2e9012a 0xcc0998045808e 0x168c1a2802d0c16 0x254042851d0cce) (w 0x1142f4403385d2 0x11617481430266 0x18ac37585310c29 0x58403dc51f0c1e)) (q (w 0x724094850b04f6 0x4962c982610a7a 0x10dc0c885450485 0x183c1b086210e1e) (w 0x185415881790ce6 0x1e6424c83dd090e 0x15e409285e9068a 0x190402085cf0c0a)))) (q (q (q (w 0x21433080910a3a 0x36c00b80390102 0x5e174804501be 0x11613482150c09) (w 0x152c29b856d06c5 0xac42c584370a9a 0x100c302860f0c42 0x1adc13480450cb6)) (q (w 0x185405180b50b36 0x12643058487002e 0x21428e83450cca 0x166a05ac2e9012a) (w 0x73c0908579025e 0x9840f485bb0d46 0x182c051801682c3 0x100428d871d0ef2))) (q (q (w 0x121425d860f0ade 0x188421b816108c2 0x20416484030c2a 0x164c04a80850a3a) (w 0x198405a853d04c2 0x6820b0c2e90122 0x1042cd80df0146 0x4942bc812f0282)) (q (w 0x2d429e81610b9e 0x24428e81e90b26 0x20404280950cc2 0x33c30540b585d2) (w 0x181430786150b9e 0xd8437684030cca 0x33e17486210312 0x72c2bd807b04f9)))))) (q (q (q (q (q (w 0x2bc168407b83d2 0xe5c2cd858d0ece 0x87400b851506be 0x11cc305832f0662) (w 0x100424e849b0e3a 0x98406780b50b86 0x49617482c90c2a 0x2bc099864101c1)) (q (w 0x2d400b85150b36 0xb2430a8261019e 0x874155416185d2 0x199418f86bf0522) (w 0xba409281610c16 0x6c34a4125816a 0x7543b380e1065e 0x1ea0b0c13906da))) (q (q (w 0x58406785cf0a7a 0x170c05a8261024a 0x5dc343407b85d2 0xe5c01c832f0e7e) (w 0xf7433380db01ba 0x11c3054039873e 0x72c01c80bd019f 0x99433381890b9e)) (q (w 0x164c122859b0242 0x1ec2ef803302c2 0x55201cc2e90b86 0x11c30580bd005a) (w 0x9142cd80390592 0x1ec2ef86670066 0x19ac067402d85d2 0x38409983970b36)))) (q (q (q (w 0x175c24c81bb0c82 0xce174802d0cc2 0x11d414881f50ded 0x175c149803308e6) (w 0xce174802d0cc2 0x98413e818d0a49 0x1dac0bc843707ce 0x18542ef823b06a2)) (q (w 0x193c2498291043a 0x11cc23a84870916 0x6240e584cf0cc2 0x173c01685d70832) (w 0x14aa01cc2e90066 0x1d9c14d807905c2 0xcbc37b839701b6 0x10e41cb8334808f))) (q (q (w 0xa7c0d6852b0ece 0x11e02384810646 0x11c00c83b70439 0xcc20c80390936) (w 0x170c01685d70cc2 0x1142cd401985d2 0xa6c3a380af0802 0x5c19886150ece)) (q (w 0x1c5c2398487016a 0x50c24c860b0bbe 0xd1433286670f32 0xba42e180190bd2) (w 0xf2c03b80a0802f 0xc941af832f0046 0xb6152879e8033 0xc62019c48901f9))))) (q (q (q (q (w 0x157422640398282 0x31c06081e4808b 0xc050404789ea 0x1e61e5874680ef) (w 0x1ee28d854908ad 0x322050c2e90bad 0x1ec2b540af8922 0x171203dc4bb0ade)) (q (w 0xe0414c40b58146 0x18f42cb40c185a6 0x16a2064c4370d06 0x6cc02e40cf8c66) (w 0x38615c878880bb 0x12440fc80c30449 0x4963aa875681fb 0x67c2e280750539))) (q (q (w 0x2842ea41558066 0x1de0048076831b 0x19aa0cfc2a90e61 0x6b618f802302aa) (w 0xea209dc13b0735 0xfac3d741b3838a 0x197c07383de8377 0x7160e2822881cf)) (q (w 0x7562478185049e 0x1c9a0f2c0c30575 0xc8c24182310116 0x7b60f883a7091e) (w 0xefc0da808b041d 0xe9c0c281a502da 0x7d60f6800f03e2 0x7d40f880750449)))) (q (q (q (w 0x6d41074075891e 0x7520dac16d077e 0x1d40da81a503ca 0x7d42b483d705fa) (w 0x123c004800f03da 0x32004c1f1074e 0x120c190858d004a 0xaec01a8229046a)) (q (w 0x1db40d281f107a6 0x123c00583a7057a 0x1ab414d400f887e 0x1c6c2fb40258782) (w 0x61c012816f08aa 0xe9c004800f07b2 0x15441de848f0016 0x3c1ec8187004a))) (q (q (w 0x123c0058009074e 0xa740b78024801f 0xe9c1eb83d5030e 0x1d6247800b0012) (w 0x96012816f050d 0x15a401a81d50829 0x7c41d38025030e 0x1d4247800b0012)) (q (w 0x92005c075001e 0x260a783a70012 0x2424782b90335 0x12a2004c3a70016) (w 0x2e1678235085a 0x7c404986510c91 0x9630e8608801f 0x2fc14e407587ea)))))))) (q (q (q (q (q (q (q (w 0x5b41378229006a 0x1872049c1f102de 0xf44247800f07ea 0xfd43048009029e) (w 0x1bfc324400f8012 0x1a05fc1f101fa 0x67c224835305da 0xdd404980f281fb)) (q (w 0xa9400583330786 0x8dc23782c306b6 0x3f414e80c309ba 0xacc18f84c70906) (w 0x123c1e8800f0572 0x240a781f1074e 0xd42007c6d50017 0x112410784ab05da))) (q (q (w 0x6ca049c19f02de 0xd1c1ed846f0602 0x3ce24780cb030e 0x1aa049c09f0125) (w 0x120c0798093001e 0x7c41d3848f063e 0x3e005800907e6 0x1ae0b68255041d)) (q (w 0x69409f81850389 0x2c0a781f1091e 0x2c03584a88017 0x7c426e823706b6) (w 0xe9c24786b50116 0x1ae38886088017 0x3c00580b10049 0x22005c00907ea)))) (q (q (q (w 0x312004c00f00ea 0xdfc32c400f891e 0x2405c811e80eb 0x27c166400983e2) (w 0x260058009050e 0x2e2e682d70c05 0x24e042809505a1 0x592057c387015d)) (q (w 0x131407740b18496 0x31626284428173 0x6c2077c325057d 0xc3c0d540f38996) (w 0x47e20781fc81fb 0xa22023c48d008d 0x55c2dc413f87ca 0x5961f2816682af))) (q (q (w 0xa1a0b3c4110589 0x13243b9416d800e 0x98428885a882df 0x2243c24185824e) (w 0x1d613280748337 0x7cc30583870b35 0xabc07241ab8f5a 0x5ec1d281130482)) (q (w 0x48436380a705b2 0x166c07a85ab0c1e 0xf7420085930c0a 0x154c1c38381070a) (w 0x149c2fc861b0e3a 0x2842b5854909e2 0x19d42b7851b0356 0x188413082c90c2a))))) (q (q (q (q (w 0x1812072c37b0806 0x2ac10b846d027e 0x146c2a480e50c16 0x185433a856f0ad6) (w 0x98420182c90c42 0x5442cd40ab86f6 0x44e00b858681cb 0x6ae302813f8692)) (q (w 0x15b406741b18c16 0x9842a7854b0a36 0x6ce1a4860a819f 0x28c15680cf0c85) (w 0x1224055834104da 0xc7c2018621086e 0x11dc064851e8157 0xdb41368593055a))) (q (q (w 0x1a2c01185d7071e 0x2bc2cd8265063e 0x7841a140cf868a 0xe3c073832d055a) (w 0x33c3a3815506f6 0x2ac2ef80af0b36 0x100c31085c3063e 0x18541ee8665068a)) (q (w 0x126c200860f0592 0x2ae2e781b10912 0x44a067c1410971 0x73c32e40ab8156) (w 0xfbc29741138256 0x86c1bd80b48363 0x2d6315826109ce 0x161c05180a701c9)))) (q (q (q (w 0x30407a40e5802e 0x1884376833d0dd2 0x2d427b40c18312 0x4c17240b58d8a) (w 0x8ec09380a102a2 0x9f414181b10b36 0xfc28f84f70ae2 0x5c2c380ab0c0a)) (q (w 0x12a2009c71d063e 0x6b4047835f0346 0x85c1bd80a103ce 0x4c31586a90ef2) (w 0x5e430a86eb0c1e 0x3940e583f1016a 0x122418f80c10e3a 0x984302813f0c16))) (q (q (w 0x161c055818b0b86 0xe5c0d64013802e 0x182c2448499072a 0x181400985c3027e) (w 0x163417c80f48027 0xd24368860a811f 0x4c2f480170b0e 0x62433340138c0a)) (q (w 0x199a05ac0130bbe 0x1ccc34c40c1868a 0x2840ad8373044e 0x148c27d81b10326) (w 0x166c05a81cb0ae2 0x3041a4860b015e 0x177c0c5860f07de 0x2ac302803f0026)))))) (q (q (q (q (q (w 0x2fa050c0170b0e 0xdec0bb803302aa 0x48c13286590e7e 0x122c2e180af0b36) (w 0xfc400b8587007e 0x2ac06081cb0c0a 0x185421b81f101ee 0x4c2ef80a10012)) (q (w 0x181400b85870366 0xe141c080f48013 0xdb413c81ad054a 0x23a019c31f0b86) (w 0x20c06980a30f02 0x13ac01985930032 0x166c09185710a46 0x6ac305831f015e))) (q (q (w 0xfc24580090bae 0x72c00b85870c0a 0x4c2ef80a10182 0x62424b40098156) (w 0x122c05080090c42 0x188c004c0130bbe 0x660f886908027 0x1bf2019c2a70669)) (q (w 0xdb409d408f836e 0xc617f80308143 0x32055c24d0319 0x1a3205ac0ef052a) (w 0x11cc20e40bf8992 0x65c0ba81988183 0x396070828681a7 0xa1a077c5f30d91)))) (q (q (q (w 0xc7c2b08543010a 0xce1b4803281eb 0x14aa070c0bb01c1 0x224143413b83e2) (w 0x30c14340898136 0x9940b3413f8196 0x14fc28f863d00fa 0xba400441518a42)) (q (w 0x5d63ac800882cf 0xa3a072c13f01c9 0x10414f41898246 0x23606c808d0083) (w 0xa1a0c9c25f0b11 0x9641d041978176 0x65c27a419986d6 0x65c05984f4832f))) (q (q (w 0x65e19083648167 0x12da04bc0970319 0xca41dd41a3800e 0x841db41ab8902) (w 0x18020d6c721013e 0x340b641b18692 0x11432e40118022 0x3600681a2808b)) (q (w 0x7ca0a2c14503a1 0xdb40cd416d856a 0x68e17485ce8337 0xeba0d9c58d0659) (w 0x6320d3c41f034e 0xc4c05f41b58aa6 0x43602f810c817f 0x78a019c0950065))))) (q (q (q (q (w 0xf6a04ec1e7013a 0x8240c64187830e 0x716106818c836f 0x6320e8c20f0319) (w 0x22c0c641d58422 0x27e04f818c8117 0x6320b4c1690319 0x9240c641e383e2)) (q (w 0x5ae0b5818c83cb 0x6320b8c1fb02e1 0x19140c641e784ae 0x7c634c818c83db) (w 0x6320f9c5b50319 0x1fc0c641f5883a 0x7e61b9818c80ff 0x6320fec6690319))) (q (q (w 0x7ec0ce42098e8a 0x55e0ab818c833b 0x632106c6790319 0x82c0c6405580aa) (w 0x83e186818c8417 0x632108c1fb0459 0x7ec1bc40b18162 0x7060fd81c0842b)) (q (w 0x6f210bc1fb0795 0xd9c0c641bd83f6 0x1e60fd80788437 0x63203bc1fb00ed) (w 0x640c640f781ee 0x8761db818c8033 0x63209dc13b0319 0x7ec06940c18182)))) (q (q (q (w 0x6ae0d5818c81a7 0x60a0c6c1ad0319 0xe9c177857f006a 0x864008403587ee) (w 0x17320a4c4cd0292 0xc7c0d941838e0e 0x17742478186835b 0x19415b8599051a)) (q (w 0xc8c2b040f981f2 0x24e07c809305a2 0x24c30483850165 0x25435940b3829e) (w 0x17742af84ec81f3 0x18f433d8655013a 0xd3c142851f0a42 0x136a04ec23f069a))) (q (q (w 0x17740b1805b0bc6 0x3ec07485bb040a 0x147c290822b0cf6 0x140c25181eb0502) (w 0x185c26c82cb07c6 0xb7411f84850bea 0x11f40ff405b883e 0xd2c04e853b0166)) (q (w 0x188c24283ab00b6 0x150c081854080b7 0xa842c6409d82de 0x2ce18f85410f02) (w 0x3a637485290741 0x3ee0f4823f0b11 0x9842c484690309 0x58e00b86088207))))))) (q (q (q (q (q (q (w 0x167a0b7c1670c11 0x98403d8469020a 0xc8c190800c820b 0x61e1048012801b) (w 0x3ea0d9c31f0ba5 0x173207dc25f015a 0x98c2d841a38346 0x7ee1b7867c83d7)) (q (w 0xe14102c2e900d5 0x150c10b833e843f 0x87c1cc82f5040a 0xdac10c813d05f6) (w 0xc7c102413d899a 0x14641b5813d065e 0x4f6266836b05f6 0x81628c816700d5))) (q (q (w 0xe0429d42198d02 0x117405481da843f 0x85c07884290262 0x94c0eb853b00ee) (w 0x27407982030ac2 0x16fc2948543063e 0x8640e1813d099a 0x182203bc2190ba2)) (q (w 0xec0b640a985d2 0xba404085990b0a 0x6642d3811d026e 0x8141018215028a) (w 0xee03b813d099a 0x133425984a50291 0x3ce01d836b0286 0x77c2b0808505a9)))) (q (q (q (w 0xc6c02e8011001a 0x6641d080f901e2 0x3cc12382530b66 0x53c01d814306d6) (w 0xee266813d00ee 0x50c0ac80970419 0x116c0ff40778076 0x11e405587730852)) (q (w 0x133401d836b03fa 0x83c058825081e3 0x7f423d80ab0ee6 0x3c4266803b06d6) (w 0x264062861c8163 0x2ac03b80b10152 0x2d414d40778076 0x15042a182e70436))) (q (q (w 0x11c423c814f00ee 0x2ac266836b03fa 0x12040f6403b8076 0xba430f40778416) (w 0x2c617485908157 0x3162bb8463019d 0x166410d8625053d 0xdac17481ed031a)) (q (w 0x634155875a81e3 0x2ac1b580970262 0x2aa079c3dd07d6 0x2ae1f580f30b82) (w 0x9d2079c21d0ac1 0x9d41bb41318266 0x4e41b88091065e 0x12cc173838a826f))))) (q (q (q (q (w 0x164209ec36b02be 0x179c2c2823f026e 0x4f4262806b0476 0x1dc28c41378476) (w 0x4f4262806b026e 0x1ae11d803b06d6 0x187c1bf81510e09 0x1d5423c815b0eae)) (q (w 0x3cc3ad8121018a 0xba40c681ed0162 0xdac02a809701e2 0x166402585e081e7) (w 0x50e2b0832305d2 0x19ec2b182010102 0x7a428f85210c56 0x36c00f8566828b))) (q (q (w 0x340ff40db8266 0x17dc02f8071062a 0x7bc06d8095010a 0x71c0e78577009a) (w 0x4c430f826104fa 0x361b585990266 0x3c400684850289 0x422006c2e90c1a)) (q (w 0x1d6c0cd81970e4a 0x16240408591023a 0x7a4242864d0342 0x97c088860d06d6) (w 0x17ac382404d815a 0x1d5c079861f08c2 0x1d5423c80ab0252 0x79406280b10eb6)))) (q (q (q (w 0x15404b818d03da 0x84c006804d00ee 0x18341b5814f00d6 0xba42f380a905d2) (w 0x2a41a485190076 0x3404c80a8801b 0xd241818584801b 0x18dc07d8462809b)) (q (w 0x179c1b5800d0846 0x47409885990d02 0x161413a81390b22 0x15619b84c90692) (w 0x8419a855b0181 0x8609d809703da 0x5dc158850f0675 0x37433186130146))) (q (q (w 0x183404c801b02fa 0x1d54240831d0466 0x15840ce84ad0846 0x4e40e68637066a) (w 0x1664264837f04ea 0x1542ee80210262 0xd242c2836b0d02 0x18f4220401b8b7e)) (q (w 0x26417b85f10a3e 0x1ae1bf836b0346 0x54c36682110279 0x3542fb806b0b7a) (w 0x8fc00d8095010a 0x164402a85dd0042 0x179c2cc85770272 0x4c402684c904ea)))))) (q (q (q (q (q (w 0xd242c285bf0d02 0x16c027401b86d6 0x114c21a843d0876 0x10cc0dd840505b2) (w 0x17d430680d303fe 0x73c18580810c2e 0x1494280852109de 0x164411f861f0d76)) (q (w 0x16fc1b580210122 0x2142fb85bd04b6 0x13600285e7012a 0x13401a81650c25) (w 0x5042bb86bb0a3e 0x189406f8599023a 0x16f4025862f04b6 0x17dc2af801b0c3e))) (q (q (w 0x164411f8095010a 0x1401085e70122 0xd242c2836b0bba 0x47a01ac5bf066e) (w 0x7ac033823d05be 0x19ec27484e504ce 0xdfc185803d0c7a 0x147c290852504ca)) (q (w 0x5040c185990aee 0x68c0e5811d0266 0x10dc2798420809b 0x1ebc22981b900a2) (w 0x140411e819100ce 0x149433d84fb09d2 0xf40c185210a46 0x72c11f81290616)))) (q (q (q (w 0xdf425e403d8346 0x47c043846104ba 0x114421e843b02ba 0x18f40e5823f08a6) (w 0x8f429285010a3e 0x12f2027c5210cf6 0x5740bf846104ba 0x6441bd81eb01de)) (q (w 0xc1416082c70736 0x18f434181cb047e 0x8f429184fb0a3e 0x402028c5210cf6) (w 0x114c02782dd05be 0x1494277850100a2 0x185c2fa81830a42 0x8fc02681a30396))) (q (q (w 0x46202ac3490b0a 0xb7c1c180ff01c6 0x114c02782d905ba 0x149402884ef0a02) (w 0x8fc30b85f50a42 0x16340e0404f8396 0x46c00783570816 0x9f412d81f7022e)) (q (w 0x1664032805f009e 0xf42bb80550242 0x2c0e583ab009a 0x9c01a81a30132) (w 0x157c2c885f7047e 0x20404a8091010a 0xdac010801b0c3e 0x179c2df83490b0a))))) (w 0x5c5dd000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3456759802610970293228846808983953707041439748),(2,16980123831),(3,119860593524869),(4,2064633),(5,9335169475924076339254),(6,1139536064412196919),(8,14631420108),(9,252),(10,881448370804924729788666781701),(11,2039961),(12,968374536339898420),(13,1139547061340528713),(15,8117288052495154815109),(16,8117432184176844677172),(17,14765670533),(18,16644751512),(22,15369609364),(24,15436669071),(25,13758570629),(27,122060220457095),(28,1153054010523197585),(29,16980123703),(32,63776814418882587928895620),(34,279807698323500474449835458592),(35,8523395679379462021252),(37,1116985626589282441),(41,8117414157133615865989),(46,918838238302544004),(50,932332544510337159),(58,4058675545121031979039),(60,68916520053189935857958965),(61,36876296250373396186456102),(62,1491011),(63,968361341596360756),(68,10537312390),(69,10000425012),(70,4279989567306056674019465418129553),(71,130302598029444),(73,189339732022777606494733517439282488909437049653035037),(75,10268876852),(76,139103523110999),(78,139104395911356),(79,10000310324),(80,122059750613137),(82,1396149973036507155),(84,16980295766),(87,14429905055),(89,1139545961024643222),(90,1108003719927660679),(92,139104932896916),(95,139104395968717),(100,15237519568823499931710),(102,609133602644441514852582883474),(103,92919001415825),(107,135254360244374),(112,1040449725516685447),(114,8523364151434700537988),(115,34155954888307702462160927),(116,77380587624862777383452832),(117,1117018059497611305),(118,1139531116677685405),(122,139102650572934),(123,125906027847732),(124,125908846583941),(125,26296534901074885502820381),(126,1139530566922281105),(129,272366455901209402620680282134),(130,4058752127206559244326),(133,8117414157133750182035),(134,4503170355998412080672933300805767),(137,11806425149669824995345),(138,1441187618913247257),(146,76473782548155019363393668),(150,118211459932317),(151,87421443252359),(155,9335079439672703164469),(158,140754468765884),(159,118209782145156),(161,1139503624726151198),(165,16980304020),(166,16980303893),(167,163),(170,9187478466033005797508),(171,1107986123714625588),(176,89070979195028),(177,14362550358),(179,249),(180,92919806599220),(181,125905424130100),(183,1753174),(184,774711505958502453),(185,1026915284316102788),(186,2039991),(194,36876296074709370749034521),(195,14429659188),(196,287230501269316142261225070612),(198,14765039668),(199,118210789040263),(201,19647258425752038678978582),(206,864795044049289269),(207,1031445275376517253),(209,1376296),(210,102266259734690),(211,7464808182514804135206361469042733),(213,8744788131264694026292),(214,1031445275578392782),(216,131948912238617),(217,14429692057),(218,14429691956),(219,103366039732276),(222,9335020860989026484277),(223,3969690555134157295794631275832247299990831150),(225,139102650900633),(226,97867541938228),(232,846774597487591476),(234,103365100077108),(240,7932987261437885997188),(241,12282388532),(243,139100905775156),(245,1720437186371264559),(248,100616321007668),(249,1139514621251829812),(250,9076662876008936013876),(252,15302025268),(253,1153060609002676412),(255,139103523455180),(257,140754468692183),(259,111225344864159681416273961),(260,139102650572852),(267,5756068781163868618805),(271,1117015317564473548),(272,4316961487351297048608),(284,74357461301979076927676551),(307,210013029621791),(309,140752186957984),(313,1396198901975277621),(323,9798992004),(325,125358352932996),(331,1117020816129425449),(335,950348591616016516),(341,125358017388676),(343,13208377720165357969481),(365,3969690555134157295794631275832246199942234148),(369,122060220588185),(372,2072825),(387,1445703313504264223),(388,127008023134415),(414,140753663271072),(415,122060220711062),(426,9335174030108284944436),(428,138003609215111),(495,1612350795918647366),(497,279807395833728110513388732462),(502,11806208975238779346969),(508,66497672316802844511502468),(523,2109625634075198725154377962881032),(537,1117024664284897353),(547,131407076245678),(549,13577871053491706593360),(561,136349710721076),(607,1860053722622074935),(617,122060220211335),(619,1026940575902449812),(623,35061247115800046077214740),(625,9150274186628532019249),(640,3481969),(643,127008022716563),(668,16979828883),(669,136354073264332),(671,3416421),(672,16980304068),(673,16980304005),(687,1116993323170717828),(688,16980263060),(690,210014103412795),(696,1441187618107940889),(697,170982246170686),(708,19647332235249081641074710),(710,125908712800453),(714,11806425149670295044137),(719,13208422760010325221414),(744,16980582615),(748,136354073288849),(763,136349240836228),(776,14093821435702678134815),(787,76473782579684604398510133),(788,108313439240333),(789,3383607),(790,1720442135448969278),(794,14094708639879320035353),(795,1153060608667254932),(796,1396149973036736534),(798,3383679),(799,1153060609405583580),(814,1441187618577842208),(818,17181909207),(823,1153054010657964239),(826,1720437186975481918),(833,3383655),(856,62870636653085369849487502),(862,990910129481449631),(864,1720442133703827487),(872,16711868609),(875,9150584977888808198276),(884,1153054010188095648),(904,16643711001),(910,16712007895),(924,118207567093831),(926,62871780364728737918419079),(933,1616826354777866278),(938,130307430326404),(939,1139548160853377244),(941,16980148372),(947,87971199090823),(951,139104932782273),(957,11806208971389683367967),(976,1108007568553951367),(983,111225344864159680946511889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x2dc00f804101b1 0x47409485990aee 0x16fc13e828504ca 0x33c2bb400f8646) (w 0x7e0e581cf0346 0x142f3836b001d 0x5842c8400f8ac2 0x3e2df800f004f)) (q (w 0x16fc1a481610b09 0x24c30940358016 0x48403a8611086a 0x163414f80650b32) (w 0xdac2df809901f2 0x1644190832308fa 0x10cc17981be807b 0x118423284a10c1a))) (q (q (w 0x3e4019800703d6 0xfe41bf86c104ce 0xd401e804b0286 0x147c290863d0a7e) (w 0xa8c2df80210bea 0xc84191836b066a 0x179c005801f0ac2 0x6c30f85dd000a)) (q (w 0x18a2003c3490b0a 0x4e4087855f011a 0x189c2c880f9085e 0x8411d823f026e) (w 0x179c2df83490b0a 0xdac19a85dd000a 0x2c2b0832308f2 0x1c0074021866e)))) (q (q (q (w 0x142f3800b003e 0x161400d861f0bba 0x1662003c0210692 0x4740998281060e) (w 0xec2f3876704c2 0x161407c85bf053e 0x34191836b0692 0x2e19b8561000e)) (q (w 0x12d40d5823f004d 0xcd401d85e70476 0x15841b585bf08f2 0x5042ec873c801f) (w 0x71c0e784e30aee 0xa7c29d800f0016 0x158401683230642 0x179c00d861f0b7e))) (q (q (w 0x1c00680f90076 0xcdc1b583490b0a 0x23c25284b48017 0x1a418a85d900ba) (w 0x48407d400f80e2 0x147c23084be8037 0x162413f84df0672 0x15da00fc1e904c2)) (q (w 0x166400f8129025e 0x16442fb823f0036 0x2042318091010a 0x342f380f90016) (w 0x16141b580070076 0x176a003c3370692 0x17f2005c03b000a 0x5ac0d1401b801a))))) (q (q (q (q (w 0x860038602803f 0x184a013c5730c71 0x48c2c2403587ca 0x49c2c2403d8b32) (w 0x174400440418b22 0x166c17485988097 0x13e26481fa809b 0x68a028c1230ef5)) (q (w 0x10040d1405583ba 0x1761ff81a280b7 0x68a032c1d30345 0x10c0d140498092) (w 0x19e0b481a28087 0x68a034c1810345 0x62c0b9406b832a 0x1de0c5817080eb))) (q (q (w 0x692043c4cf0cc9 0x87a032c05500ca 0xa4037408d870a 0x7403b402980e6) (w 0x10941e182f1035e 0x16c38e401d8626 0xfc0e5841680b7 0x1ce4064403f87ca)) (q (w 0x35a037c63d0cea 0x7c2015c02b005e 0xe14337402f803e 0x117414b806480e7) (w 0x15422f406588b2 0x16400e805d084e 0xcb4178809708fa 0xe42c6802d084a)))) (q (q (q (w 0xcf409c83130066 0x9ac19e8010803b 0x32c00c402d8dd2 0x18c008401980d2) (w 0xce014807100ae 0xa1a01cc1a90d61 0x67a021c0430092 0xdec01340498136)) (q (w 0x15601a8602804f 0xc7c04280e1050d 0x61423084de80af 0x29c0c94059847e) (w 0x18ac139806e80bb 0xc54008406384c2 0x41c0164069861e 0x1c60a5809d0992))) (q (q (w 0xdec15680e70c19 0x1b5c0c785990166 0xc7c24880af027e 0x3f203bc61f0a86) (w 0x47401e86bd01da 0xe74189808c810b 0x622047c4c901d2 0xe1c2cc82650442)) (q (w 0x20c020823f06f6 0x42048c5910b0a 0x132405f820300e6 0x184c21b805880e7) (w 0x6f405785070bba 0x16442c280830082 0x129c223806480b3 0x150c00e875700ae)))))) (q (q (q (q (q (w 0xe041c284c90296 0x234214808f0726 0x13c0ce814f00e6 0x7613b8073011a) (w 0x1dc24284df0bb9 0x3842c686130c1a 0x8fc18f80f50a82 0x16640908381070a)) (q (w 0x3c2bb404f870e 0x9f43d7811d038e 0x10dc28f855704fe 0x15413080630062) (w 0x3842ee833f0c26 0x150c30180bb09a6 0x8fc18f80f505c6 0x740a6804f0c3e))) (q (q (w 0x123411c400f8b22 0xec00285dc803b 0xc62f38623000b 0x13e1c083850359) (w 0x12618f80490dad 0x7ca02ac1c30c45 0x53c0f04057829e 0x11e0a7804680cb)) (q (w 0x1662041c14f02a9 0x1042c2805d00b2 0x7a40188591047e 0x150c10b80b280b3) (w 0x1642ee84910296 0xd0202ec6230c3e 0xc7c2a180790122 0x177424880798062)))) (q (q (q (w 0x187c02e862300b2 0xc14225862680b3 0x15dc04280a104fe 0x18c28f85570226) (w 0x9843098035086e 0x1e841ac85dd091a 0x52c02780890092 0x187c2c28031063e)) (q (w 0x126301805906e2 0x189c24f802706b1 0x2042c284df014e 0x9e01882650296) (w 0x177407280770c25 0x4b42cc803d004e 0x14e404487550516 0xc7c0a585430a82))) (q (q (w 0x164018860d090a 0x1ca013c6230092 0x9c01ec36b009e 0x11c409240498c46) (w 0x1e42a1854106d6 0x12601380490c46 0x12401380710c45 0x9c02a85e6804f)) (q (w 0x188c1b5800e8093 0x9c0d98049004e 0x3a013c5d1001f 0x20a004c0270012) (w 0x15842a1836b009e 0x1c311400f863e 0x59c30180090c12 0x260b18580800f))))) (q (q (q (q (w 0x42013c1b10b05 0x2c2f24011862e 0x194059400b8c16 0x12624885410a86) (w 0x61a02ac36b00e5 0x2f40ab4059800e 0x18e003820880bb 0x58c04b80b90041)) (q (w 0x1960098059000e 0x742037c0a300dd 0x1ce00384b50656 0xbc07b808b050d) (w 0xbe00381e30032 0x1de032805b0b09 0xed403581c70089 0x116003801f0836))) (q (q (w 0x9fc081806f0a3d 0x10dc02280730476 0x11d42468613006a 0x2d41ac812704c2) (w 0xdc152861f0bce 0x17dc027859109a6 0x150401e803b0116 0x52c2a1836b036a)) (q (w 0x1dc02d86030bba 0x4c18f801f005e 0x3c2c2401f800e 0x184a017c01300ca) (w 0x1e84130848d007e 0x13c02085dd0c3e 0x12401e808b0bee 0x52c2a1836b036a)))) (q (q (q (w 0xc7c03286030bce 0x1c017801f0026 0x14007c013001e 0x4c007876f0026) (w 0x3c0328024801f 0x172007c01305d2 0x7e0038491012e 0x712012c007036d)) (q (w 0x1c0ea402f800e 0xde003808a806b 0x78a01dc007013d 0x1c0f3403d800e) (w 0x1160038056807f 0x7e2024c00700fd 0x1c1aa404f800e 0x16e00381f480af))) (q (q (w 0x63202ec007012d 0x1c0334065800e 0x1e003801880cf 0x9404484810039) (w 0x1d2c2cf4019806a 0xca012c07b08d2 0x14c14380c7021a 0x3b401f837100d2)) (q (w 0x4d41c380490086 0xd60e585708067 0x4603683110021 0xfe01b803b050d) (w 0xbe01d8067005d 0xa1c01b80c300b5 0x124401e8007005e 0xa2c1758028800f))))))) (q (q (q (q (q (w 0xe00780030556 0x18d2014c1790209 0x21c2c2402f86f6 0xde00480590b06) (w 0x3c18f804f0199 0x4ac0e4865c8077 0x10e1c38054807b 0x135a024c0af0099)) (q (w 0xc2401f802306be 0xc7c1c3801d008e 0x764008401d801e 0x51c31f802b00c2) (w 0x1143aa82eb007e 0x52c1b5802d03fe 0xc7c04e85430a82 0x4600784c90406))) (q (q (w 0x42011c0570bcd 0x34413b801300e2 0x12008c0130086 0xdc00880230da2) (w 0x742cc40058026 0x4c00280a88023 0x181c025861e800b 0x1943aa4005800a)) (q (w 0x13241b5875b0c6e 0x1614009800f00ba 0x177400686028047 0x8c3888004801b) (w 0x5c30f802382ce 0x160028023004e 0x5e00284370051 0x1614031800f0035)))) (q (q (q (w 0x161200dc0130bba 0x6e00d8009003e 0x2600d804b0011 0x1a403a805f0071) (w 0x14c0768019050e 0xe541ac40198216 0x1d5409e8003096a 0xdac2a18541007e)) (q (w 0x71c11d800f0296 0x4c02881150007 0x142ee81130aee 0xfb4001865c8037) (w 0x166401985910082 0x9dc08985770036 0x14130801301a2 0x5400040038bba))) (q (q (w 0x12840d382db07c6 0x18b42b2846908c2 0x14fc28080a5055e 0x149431586830c7a) (w 0x5ec001851f0a42 0x1421b83a5004a 0x98430b860d00fa 0x600786030bba)) (q (w 0x4309801b0021 0xbc2cc40038012 0x1774068801d0076 0x147c315863d091a) (w 0x430980030023 0xfac30140018012 0x3c30680050002 0xe1c1b880188003))))) (q (q (q (w 0x15dc11d811d0082 0xf42ca865d0b32 0x72c13080d1006a 0x1407580170c26) (w 0x5c3098011001e 0x1774009800101d6 0x60078009000a 0x122001c277000d)) (q (w 0x240028003006a 0x150c07240078002 0x184c007831f009e 0xf7c16082068013) (w 0x3ac3018009086e 0x149434185010006 0x183400980070a3e 0x12c0078001000a))) (q (w 0x12c018800182de 0x32000c0010016 0x3c000833705d2 0x8400940038026) (w 0x181750002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h59 h60 h62 h63 h64 h92 h100 h106 h112 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1311 u28 28),Z2688,(R Z4110 u100 100)⟩,⟨Z459,(R Z1630 u64 64),(R u121 Z2944 121),Z459⟩,⟨Z697,(R u101 Z1998 101),Z3521,Z697⟩,⟨Z970,(R u112 Z2409 112),Z3930,Z970⟩⟩,⟨⟨(R u65 Z69 65),(R Z1389 u92 92),(R Z2778 u62 62),(R Z4163 u62 62)⟩,⟨Z506,(R u101 (R u65 Z1704 65) 101),(R u63 (R u57 Z3117 57) 63),Z506⟩,⟨Z780,(R u121 (R u106 Z2096 106) 121),Z3615,Z780⟩,⟨(R u85 Z1066 85),(R u112 (R Z2487 u108 108) 112),Z3984,(R u85 Z1066 85)⟩⟩,⟨⟨Z172,Z1514,Z2839,Z172⟩,⟨Z551,(R u44 Z1823 44),(R u63 (R Z3237 u59 59) 63),Z551⟩,⟨(R u112 Z821 112),(R Z2219 u108 108),Z3780,(R u112 Z821 112)⟩,⟨(R u85 Z1166 85),(R Z2591 u122 122),(R Z4013 u62 62),(R u85 Z1166 85)⟩⟩,⟨⟨Z332,(R u63 Z1560 63),(R u57 Z2915 57),Z332⟩,⟨(R (R Z617 u92 92) u108 108),(R u101 Z1932 101),Z3333,(R (R Z617 u92 92) u108 108)⟩,⟨Z898,(R u112 Z2358 112),Z3861,Z898⟩,⟨Z1223,Z2650,Z4065,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1336 u92 92) u122 122),(R Z2697 u100 100),(R Z4130 u60 60)⟩,⟨(R u106 Z492 106),(R Z1654 u92 92),(R u121 Z3028 121),(R u106 Z492 106)⟩,⟨Z719,Z2023,Z3564,Z719⟩,⟨Z983,(R u112 Z2417 112),Z3940,Z983⟩⟩,⟨⟨(R u65 Z115 65),Z1393,Z2793,(R u65 Z115 65)⟩,⟨Z520,(R u106 Z1758 106),(R Z3155 u127 127),Z520⟩,⟨Z791,(R u106 Z2152 106),Z3620,Z791⟩,⟨(R u85 Z1103 85),Z2537,Z3992,(R u85 Z1103 85)⟩⟩,⟨⟨Z179,Z1533,Z2859,Z179⟩,⟨Z557,Z1841,(R u112 Z3304 112),Z557⟩,⟨Z830,(R u44 Z2232 44),Z3787,Z830⟩,⟨Z1199,(R Z2618 u59 59),Z4027,Z1199⟩⟩,⟨⟨Z400,(R u63 Z1572 63),(R u57 Z2925 57),Z400⟩,⟨Z624,(R u101 Z1937 101),Z3395,Z624⟩,⟨Z923,(R u112 (R u106 Z2366 106) 112),Z3881,Z923⟩,⟨(R u57 Z1239 57),Z2657,(R Z4077 u62 62),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1340 u92 92) u122 122),(R u37 (R u21 Z2719 21) 37),Z4150⟩,⟨(R u106 Z498 106),Z1659,(R u121 Z3041 121),(R u106 Z498 106)⟩,⟨Z724,Z2047,Z3572,Z724⟩,⟨(R Z1014 u28 28),(R u112 Z2469 112),(R Z3958 u60 60),(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1482 85),Z2802,(R u65 Z127 65)⟩,⟨Z541,Z1773,(R Z3206 u122 122),Z541⟩,⟨Z809,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3670,Z809⟩,⟨(R u85 Z1109 85),Z2565,Z4001,(R u85 Z1109 85)⟩⟩,⟨⟨Z262,Z1541,(R Z2884 u64 64),Z262⟩,⟨Z565,(R u101 Z1894 101),Z3308,Z565⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2304 101),Z3810,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1213,Z2630,Z4035,Z1213⟩⟩,⟨⟨Z404,Z1596,(R u121 Z2935 121),Z404⟩,⟨(R Z666 u69 69),Z1957,Z3467,(R Z666 u69 69)⟩,⟨Z930,(R u112 Z2371 112),Z3898,Z930⟩,⟨(R u121 Z1265 121),Z2666,Z4092,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1365 u28 28) u59 59),(R u101 (R u85 Z2746 85) 101),(R Z4157 u60 60)⟩,⟨Z502,(R u37 (R u1 Z1678 1) 37),(R (R (R Z3101 u92 92) u108 108) u122 122),Z502⟩,⟨Z772,(R u112 Z2057 112),Z3578,Z772⟩,⟨(R Z1040 u92 92),(R u112 (R Z2482 u108 108) 112),(R Z3978 u60 60),(R Z1040 u92 92)⟩⟩,⟨⟨Z141,(R u85 Z1493 85),Z2812,Z141⟩,⟨Z546,Z1811,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z546⟩,⟨(R u112 Z816 112),(R u44 Z2177 44),Z3724,(R u112 Z816 112)⟩,⟨(R u21 Z1130 21),Z2583,Z4009,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z294 u69 69),Z1547,Z2906,(R Z294 u69 69)⟩,⟨(R Z613 u108 108),Z1905,Z3325,(R Z613 u108 108)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z2320 101),Z3829,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1218,Z2644,Z4051,Z1218⟩⟩,⟨⟨(R u65 Z446 65),Z1608,(R u121 Z2940 121),(R u65 Z446 65)⟩,⟨Z671,(R u101 Z1987 101),Z3509,Z671⟩,⟨Z945,Z2375,(R Z3916 u62 62),Z945⟩,⟨(R u121 Z1277 121),Z2678,(R Z4099 u62 62),(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1312 u28 28),Z2691,(R (R Z4111 u60 60) u100 100)⟩,⟨Z471,(R (R Z1631 u28 28) u64 64),(R (R u121 Z2945 121) u122 122),Z471⟩,⟨Z698,(R u101 Z1999 101),Z3524,Z698⟩,⟨Z971,(R u112 Z2412 112),Z3936,Z971⟩⟩,⟨⟨(R u65 Z70 65),(R Z1390 u92 92),Z2790,(R (R Z4165 u60 60) u62 62)⟩,⟨Z512,Z1712,(R u63 (R u57 Z3118 57) 63),Z512⟩,⟨Z783,(R u121 (R u106 Z2100 106) 121),Z3616,Z783⟩,⟨(R u85 Z1069 85),Z2488,Z3985,(R u85 Z1069 85)⟩⟩,⟨⟨Z173,Z1517,Z2842,Z173⟩,⟨Z554,Z1831,Z3301,Z554⟩,⟨(R u112 Z822 112),(R Z2220 u108 108),Z3783,(R u112 Z822 112)⟩,⟨(R u85 Z1168 85),(R Z2592 u122 122),(R Z4014 u62 62),(R u85 Z1168 85)⟩⟩,⟨⟨Z333,(R u63 Z1562 63),(R u57 Z2918 57),Z333⟩,⟨Z618,(R u101 Z1933 101),Z3337,Z618⟩,⟨Z903,(R u106 Z2361 106),Z3866,Z903⟩,⟨Z1226,Z2651,(R Z4067 u100 100),Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1337 u92 92) u122 122),(R Z2698 u100 100),(R Z4131 u62 62)⟩,⟨(R u106 Z495 106),(R Z1655 u92 92),(R u121 Z3029 121),(R u106 Z495 106)⟩,⟨Z720,Z2030,Z3566,Z720⟩,⟨Z989,Z2421,Z3941,Z989⟩⟩,⟨⟨(R u65 Z116 65),Z1470,Z2794,(R u65 Z116 65)⟩,⟨Z522,(R Z1761 u100 100),Z3192,Z522⟩,⟨Z794,(R u106 Z2161 106),Z3652,Z794⟩,⟨(R u85 Z1106 85),Z2541,(R Z3993 u100 100),(R u85 Z1106 85)⟩⟩,⟨⟨Z181,Z1537,(R Z2880 u64 64),Z181⟩,⟨Z558,(R u37 (R Z1888 u5 5) 37),Z3305,Z558⟩,⟨(R u21 (R u1 Z836 1) 21),Z2276,Z3789,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1200,(R Z2619 u59 59),Z4030,Z1200⟩⟩,⟨⟨Z401,Z1580,(R u57 Z2926 57),Z401⟩,⟨Z645,(R u101 Z1938 101),Z3434,Z645⟩,⟨Z924,(R u112 (R u106 Z2367 106) 112),Z3883,Z924⟩,⟨(R u57 Z1242 57),Z2659,(R Z4079 u100 100),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1341,(R u101 (R u85 Z2736 85) 101),(R Z4151 u60 60)⟩,⟨Z499,(R u37 (R u1 Z1666 1) 37),Z3083,Z499⟩,⟨Z747,(R u112 Z2051 112),Z3574,Z747⟩,⟨(R Z1015 u28 28),(R u112 Z2470 112),(R Z3959 u62 62),(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1487 85),Z2803,(R u65 Z128 65)⟩,⟨Z542,Z1808,(R Z3207 u122 122),Z542⟩,⟨(R u112 Z810 112),(R (R u106 Z2168 106) u122 122),Z3719,(R u112 Z810 112)⟩,⟨(R u85 Z1110 85),Z2567,Z4003,(R u85 Z1110 85)⟩⟩,⟨⟨Z284,Z1542,(R Z2885 u64 64),Z284⟩,⟨(R Z586 u28 28),(R u101 Z1895 101),(R u112 Z3309 112),(R Z586 u28 28)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z2310 101),Z3816,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1215,Z2639,Z4036,Z1215⟩⟩,⟨⟨Z405,(R Z1601 u127 127),(R u121 Z2937 121),Z405⟩,⟨(R Z668 u69 69),Z1958,Z3498,(R Z668 u69 69)⟩,⟨Z932,(R u106 Z2372 106),Z3904,Z932⟩,⟨(R u121 Z1268 121),Z2674,Z4095,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1366 u28 28) u59 59),Z2753,(R Z4158 u62 62)⟩,⟨(R u106 Z503 106),(R u101 (R u65 Z1692 65) 101),(R (R (R Z3102 u92 92) u108 108) u122 122),(R u106 Z503 106)⟩,⟨Z775,(R Z2060 u100 100),Z3579,Z775⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u112 (R Z2483 u108 108) 112),(R Z3979 u62 62),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z159,Z1500,(R u63 Z2814 63),Z159⟩,⟨Z547,(R Z1813 u100 100),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z547⟩,⟨(R u112 Z818 112),(R Z2196 u59 59),Z3756,(R u112 Z818 112)⟩,⟨(R u21 Z1142 21),Z2586,Z4010,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1553,Z2907,(R Z296 u69 69)⟩,⟨(R (R Z614 u92 92) u108 108),(R u37 Z1911 37),Z3327,(R (R Z614 u92 92) u108 108)⟩,⟨Z883,(R u101 Z2322 101),Z3830,Z883⟩,⟨Z1219,Z2646,Z4055,Z1219⟩⟩,⟨⟨(R u65 Z447 65),(R Z1627 u28 28),(R u121 Z2941 121),(R u65 Z447 65)⟩,⟨Z678,(R u101 Z1995 101),Z3510,Z678⟩,⟨Z954,Z2382,Z3920,Z954⟩,⟨Z1288,Z2682,(R Z4100 u62 62),Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1313,(R Z2694 u100 100),(R (R Z4112 u62 62) u100 100)⟩,⟨(R u106 Z489 106),(R (R Z1632 u28 28) u64 64),(R u57 Z2955 57),(R u106 Z489 106)⟩,⟨Z703,Z2011,Z3525,Z703⟩,⟨Z980,(R u112 Z2413 112),(R Z3937 u60 60),Z980⟩⟩,⟨⟨(R u65 Z71 65),(R Z1391 u92 92),Z2791,(R u65 Z71 65)⟩,⟨Z515,(R u106 Z1755 106),(R u121 Z3137 121),Z515⟩,⟨Z785,(R u121 Z2102 121),Z3617,Z785⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2490 57),Z3987,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z175,Z1529,(R Z2856 u127 127),Z175⟩,⟨Z555,(R u44 Z1833 44),(R u112 Z3302 112),Z555⟩,⟨(R u112 Z823 112),(R Z2221 u108 108),Z3784,(R u112 Z823 112)⟩,⟨(R u85 Z1170 85),(R Z2615 u59 59),Z4020,(R u85 Z1170 85)⟩⟩,⟨⟨Z344,(R u63 Z1563 63),(R u57 Z2923 57),Z344⟩,⟨Z621,(R u101 Z1934 101),Z3339,Z621⟩,⟨Z920,(R u106 Z2362 106),Z3875,Z920⟩,⟨Z1231,Z2653,Z4069,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1338 u92 92) u122 122),(R Z2699 u100 100),(R Z4145 u60 60)⟩,⟨Z496,(R Z1657 u92 92),(R u121 Z3039 121),Z496⟩,⟨Z722,(R u112 Z2045 112),Z3568,Z722⟩,⟨(R Z1011 u28 28),(R Z2434 u127 127),Z3942,(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1475 85),Z2796,(R u65 Z117 65)⟩,⟨Z531,Z1765,Z3193,Z531⟩,⟨(R u112 Z807 112),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3660,(R u112 Z807 112)⟩,⟨(R u85 Z1107 85),Z2562,Z3997,(R u85 Z1107 85)⟩⟩,⟨⟨Z184,Z1539,(R Z2881 u64 64),Z184⟩,⟨Z559,(R u101 Z1889 101),(R u112 Z3306 112),Z559⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z2278 37),Z3791,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1201,Z2623,(R Z4031 u60 60),Z1201⟩⟩,⟨⟨Z402,Z1584,(R u57 Z2927 57),Z402⟩,⟨Z648,(R u101 Z1939 101),Z3437,Z648⟩,⟨Z927,(R u112 (R u106 Z2368 106) 112),Z3884,Z927⟩,⟨(R u57 Z1245 57),Z2660,Z4083,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1363 u28 28) u59 59),(R u101 (R u85 Z2742 85) 101),(R Z4152 u62 62)⟩,⟨(R u106 Z500 106),(R u37 (R u1 Z1672 1) 37),(R (R Z3099 u108 108) u122 122),(R u106 Z500 106)⟩,⟨Z763,(R u112 Z2052 112),Z3575,Z763⟩,⟨Z1038,(R u112 Z2471 112),Z3961,Z1038⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1488 85),Z2806,(R u65 Z129 65)⟩,⟨Z543,Z1809,(R Z3209 u122 122),Z543⟩,⟨(R u112 Z812 112),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3721,(R u112 Z812 112)⟩,⟨(R u85 Z1111 85),Z2579,Z4006,(R u85 Z1111 85)⟩⟩,⟨⟨Z287,Z1544,Z2887,Z287⟩,⟨Z592,(R u101 Z1898 101),Z3321,Z592⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z2311 101),Z3817,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1216,Z2641,(R Z4047 u60 60),Z1216⟩⟩,⟨⟨(R u65 Z434 65),(R Z1603 u127 127),(R u121 Z2938 121),(R u65 Z434 65)⟩,⟨(R Z669 u69 69),(R u101 Z1985 101),Z3501,(R Z669 u69 69)⟩,⟨Z934,(R u106 Z2373 106),Z3914,Z934⟩,⟨(R u121 Z1271 121),Z2675,(R Z4097 u60 60),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1367 u59 59),Z2765,(R Z4159 u62 62)⟩,⟨(R u106 Z504 106),(R u101 (R u65 Z1698 65) 101),(R (R (R Z3104 u92 92) u108 108) u122 122),(R u106 Z504 106)⟩,⟨Z777,Z2064,Z3589,Z777⟩,⟨(R u85 Z1060 85),(R u112 (R Z2484 u108 108) 112),Z3981,(R u85 Z1060 85)⟩⟩,⟨⟨Z160,Z1511,(R u63 Z2815 63),Z160⟩,⟨Z548,(R Z1814 u100 100),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z548⟩,⟨(R u112 Z819 112),(R Z2217 u108 108),Z3763,(R u112 Z819 112)⟩,⟨(R u85 Z1156 85),(R Z2588 u122 122),(R Z4011 u60 60),(R u85 Z1156 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u63 Z1557 63),Z2909,(R Z298 u69 69)⟩,⟨(R (R Z615 u92 92) u108 108),(R u37 Z1913 37),Z3328,(R (R Z615 u92 92) u108 108)⟩,⟨Z894,Z2325,Z3832,Z894⟩,⟨Z1221,Z2647,(R Z4062 u60 60),Z1221⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1628 u28 28) u64 64),(R u121 Z2942 121),(R u65 Z450 65)⟩,⟨Z694,(R u101 Z1996 101),Z3512,Z694⟩,⟨Z956,(R u63 Z2394 63),Z3925,Z956⟩,⟨(R Z1309 u28 28),Z2684,(R Z4104 u100 100),(R Z1309 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1314 u28 28),(R Z2696 u100 100),Z4129⟩,⟨Z491,Z1635,(R u121 Z3027 121),Z491⟩,⟨Z709,Z2017,Z3563,Z709⟩,⟨Z982,(R u112 Z2415 112),(R Z3938 u62 62),Z982⟩⟩,⟨⟨Z88,(R Z1392 u92 92),Z2792,Z88⟩,⟨Z518,(R u106 Z1756 106),(R u121 Z3138 121),Z518⟩,⟨Z789,(R u121 Z2106 121),Z3619,Z789⟩,⟨(R u21 Z1077 21),(R u121 Z2516 121),Z3991,(R u21 Z1077 21)⟩⟩,⟨⟨Z178,Z1530,(R Z2858 u127 127),Z178⟩,⟨Z556,(R u44 Z1836 44),Z3303,Z556⟩,⟨Z824,Z2222,Z3786,Z824⟩,⟨Z1182,(R Z2616 u59 59),(R Z4022 u100 100),Z1182⟩⟩,⟨⟨Z379,(R u63 Z1569 63),(R u57 Z2924 57),Z379⟩,⟨Z622,(R u101 Z1936 101),Z3341,Z622⟩,⟨Z922,Z2365,Z3880,Z922⟩,⟨Z1235,Z2654,(R Z4076 u60 60),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1339 u122 122),(R u37 (R u21 Z2710 21) 37),(R Z4146 u62 62)⟩,⟨Z497,(R Z1658 u92 92),(R u121 Z3040 121),Z497⟩,⟨Z723,(R u112 Z2046 112),Z3570,Z723⟩,⟨(R Z1013 u28 28),(R u112 Z2464 112),Z3948,(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1481 85),Z2797,(R u65 Z118 65)⟩,⟨Z539,Z1771,(R Z3205 u122 122),Z539⟩,⟨Z808,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3668,Z808⟩,⟨(R u85 Z1108 85),Z2563,Z3998,(R u85 Z1108 85)⟩⟩,⟨⟨Z261,Z1540,Z2882,Z261⟩,⟨Z564,(R u101 Z1891 101),(R u112 Z3307 112),Z564⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z2284 37),Z3792,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1202,Z2626,(R Z4032 u62 62),Z1202⟩⟩,⟨⟨Z403,Z1591,(R u57 Z2928 57),Z403⟩,⟨(R Z665 u69 69),(R u101 Z1941 101),Z3452,(R Z665 u69 69)⟩,⟨Z929,(R u112 Z2369 112),Z3886,Z929⟩,⟨(R u57 Z1251 57),Z2663,Z4089,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1364 u28 28) u59 59),(R u101 (R u85 Z2745 85) 101),(R Z4156 u60 60)⟩,⟨(R u106 Z501 106),(R u37 (R u1 Z1677 1) 37),(R (R Z3100 u92 92) u122 122),(R u106 Z501 106)⟩,⟨Z771,Z2053,Z3577,Z771⟩,⟨(R Z1039 u92 92),(R u112 Z2477 112),Z3967,(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1490 85),(R u63 Z2811 63),(R u65 Z130 65)⟩,⟨Z544,Z1810,(R Z3210 u122 122),Z544⟩,⟨(R u112 Z813 112),Z2170,Z3722,(R u112 Z813 112)⟩,⟨(R u85 Z1112 85),Z2580,Z4008,(R u85 Z1112 85)⟩⟩,⟨⟨Z288,Z1545,Z2897,Z288⟩,⟨(R Z612 u92 92),(R u101 (R Z1904 u69 69) 101),Z3322,(R Z612 u92 92)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z2317 101),Z3826,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1217,Z2642,(R Z4048 u62 62),Z1217⟩⟩,⟨⟨(R u65 Z437 65),Z1606,(R u121 Z2939 121),(R u65 Z437 65)⟩,⟨(R Z670 u69 69),(R u101 Z1986 101),Z3508,(R Z670 u69 69)⟩,⟨Z936,(R u106 Z2374 106),(R Z3915 u60 60),Z936⟩,⟨(R u121 Z1274 121),Z2677,(R Z4098 u60 60),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1388 u92 92),Z2766,(R Z4162 u60 60)⟩,⟨(R u106 Z505 106),(R u101 (R u65 Z1703 65) 101),Z3105,(R u106 Z505 106)⟩,⟨Z779,(R u121 (R u106 Z2093 106) 121),Z3614,Z779⟩,⟨(R u85 Z1062 85),(R u112 (R Z2486 u108 108) 112),Z3983,(R u85 Z1062 85)⟩⟩,⟨⟨Z161,Z1512,Z2838,Z161⟩,⟨Z550,Z1822,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z550⟩,⟨Z820,(R Z2218 u108 108),Z3776,Z820⟩,⟨(R u85 Z1157 85),(R Z2589 u122 122),(R Z4012 u60 60),(R u85 Z1157 85)⟩⟩,⟨⟨Z331,Z1559,Z2911,Z331⟩,⟨(R (R Z616 u92 92) u108 108),(R u37 Z1915 37),Z3331,(R (R Z616 u92 92) u108 108)⟩,⟨Z897,(R u112 (R u106 Z2356 106) 112),Z3854,Z897⟩,⟨Z1222,Z2648,(R Z4063 u62 62),Z1222⟩⟩,⟨⟨Z455,(R (R Z1629 u28 28) u64 64),(R u121 Z2943 121),Z455⟩,⟨Z696,(R u101 Z1997 101),Z3515,Z696⟩,⟨Z962,(R u63 Z2401 63),Z3926,Z962⟩,⟨(R Z1310 u28 28),Z2686,(R Z4107 u100 100),(R Z1310 u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
