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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 126453501706256) (lf 548869) (lf 548869)) (lf 417827) (lf 1441187619047604256) (lf 1941613)) (node (node (lf 92919001325701) (lf 1597475) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915957412) (lf 1679437) (lf 16577781975)) (node (node (lf 10537312389) (lf 589891) (lf 10537312389) (lf 10537312389)) (lf 62126769446953) (lf 6376054867) (lf 3309861)) (node (lf 51129237069845) (lf 1107989974220062870) (lf 140752388325584) (lf 3342685))) (node (node (node (lf 2483101701) (lf 125354526933016) (lf 2483101701) (lf 2483101701)) (lf 99517413531813) (lf 680003) (lf 7584211023)) (node (node (lf 25840603766799) (lf 2031651) (lf 25840603766799) (lf 25840603766799)) (lf 1053944579064430754) (lf 5436465223) (lf 25636487262)) (node (node (lf 87421443301523) (lf 14362001480) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833297) (lf 23086039064) (lf 3375413)) (node (lf 34636696870935) (lf 4362575917) (lf 1044961022799544484) (lf 3178861))) (node (node (node (lf 1105927) (lf 117658213859356) (lf 1105927) (lf 1105927)) (lf 56628540203047) (lf 56630687899719) (lf 13577312604388730732592)) (node (node (lf 7674638256168252850316) (lf 105565196386356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992653) (lf 16040714383) (lf 3293443)) (node (node (lf 6715326495144419672198) (lf 131956697071716) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12148170899) (lf 14832853149) (lf 3408193)) (node (lf 18144022470681) (lf 851282596235411612) (lf 9076870067985174806694) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 117658348077086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486322024707295297670) (lf 4899512329) (lf 2056439)) (node (node (lf 29138736029701) (lf 125356540198966) (lf 29138736029701) (lf 29138736029701)) (lf 16040452263) (lf 5839151123) (lf 3424537)) (node (lf 87971199107208) (lf 846776247694688404) (lf 14967038159) (lf 3244363)) (node (lf 106113677910169) (lf 106115691405471) (lf 132506789404841) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 85772107743256) (lf 1106053) (lf 1106053)) (lf 1466531) (lf 141300197744817) (lf 7584194605)) (node (node (lf 756688309476966532) (lf 1335368) (lf 756688309476966532) (lf 756688309476966532)) (lf 1044931881915941000) (lf 6241755205) (lf 140754200477928)) (node (node (lf 1237015) (lf 15301640259) (lf 1237015) (lf 1237015)) (lf 91882494649641645491191824) (lf 52232641470535) (lf 3408169)) (node (lf 85837127663781805736280084) (lf 4094124083) (lf 140752254009504) (lf 3309923))) (node (node (node (lf 4630814725) (lf 131951596797976) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 1728707) (lf 110620845065368920025317422)) (node (node (lf 96216999387271) (lf 105564391079976) (lf 96216999387271) (lf 96216999387271)) (lf 7315267629) (lf 7449731143) (lf 210014103650366)) (node (node (lf 100615985504407) (lf 1925192) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607889) (lf 14967087323) (lf 3506485)) (node (lf 86441664369572614550798358) (lf 4094074909) (lf 13208364209916567371846) (lf 3342703))) (node (node (node (lf 4765048839) (lf 15771861020) (lf 4765048839) (lf 4765048839)) (lf 88859811120685952352403462) (lf 98530627489893313900199942) (lf 9445818464107210014896)) (node (node (lf 10134659219) (lf 117659824472116) (lf 10134659219) (lf 10134659219)) (lf 4228259887) (lf 62127843418185) (lf 3449251)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 14832738461) (lf 3547567)) (node (lf 35736342749209) (lf 4362592315) (lf 57731273498665) (lf 3375485))) (node (node (node (lf 40134925950983) (lf 15771877406) (lf 40134925950983) (lf 40134925950983)) (lf 10920940888539839889416) (lf 745539) (lf 2056419)) (node (node (lf 99516071190675) (lf 131953610063926) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715618958) (lf 1728659) (lf 3277083)) (node (lf 32437673631771) (lf 1396149973036711974) (lf 122609976598687) (lf 3211601)) (node (lf 12953329823) (lf 105015911309471) (lf 136904835899561) (lf 86871082516496)))) (node (node (node (node (lf 1204359) (lf 92369177608216) (lf 1204359) (lf 1204359)) (lf 55528357437477) (lf 1153027620231151792) (lf 132507057823949)) (node (node (lf 95117487743109) (lf 15302156388) (lf 95117487743109) (lf 95117487743109)) (lf 1417379) (lf 14832771277) (lf 17181909224)) (node (node (lf 30238650343447) (lf 876611) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783057) (lf 1108007568553951430) (lf 3162411)) (node (lf 121508719763613) (lf 12819325083) (lf 1876069) (lf 3457381))) (node (node (node (lf 11074084997) (lf 10940022812) (lf 11074084997) (lf 11074084997)) (lf 8412490009117514285188) (lf 55530236715013) (lf 1080995317913600174)) (node (node (lf 113811198713999) (lf 117659019165736) (lf 113811198713999) (lf 113811198713999)) (lf 7315234829) (lf 14966989007) (lf 17248952513)) (node (node (lf 118209782161559) (lf 126458199326806) (lf 118209782161559) (lf 118209782161559)) (lf 1466419) (lf 14967070875) (lf 3424567)) (node (lf 105014031999119) (lf 106115557187741) (lf 13208364209916567142438) (lf 3457393))) (node (node (node (lf 11208302727) (lf 10940039198) (lf 11208302727) (lf 11208302727)) (lf 100616656707719) (lf 127008023044231) (lf 9445818463007429755056)) (node (node (lf 14161207443) (lf 15772057652) (lf 14161207443) (lf 14161207443)) (lf 7449468967) (lf 14027448465) (lf 3383707)) (node (node (lf 2214797321) (lf 2031723) (lf 2214797321) (lf 2214797321)) (lf 11363716799950764785700) (lf 52232909938719) (lf 3227975)) (node (lf 35736342732817) (lf 35738356146207) (lf 62129454227529) (lf 3473789))) (node (node (node (lf 22541666230281) (lf 11275624488) (lf 22541666230281) (lf 22541666230281)) (lf 128104447402149) (lf 1794253) (lf 1728691)) (node (node (lf 12147925139) (lf 12885491776) (lf 12147925139) (lf 12147925139)) (lf 35737416622097) (lf 14161584277) (lf 3522845)) (node (lf 102815008792731) (lf 11437260579116744491030) (lf 14967087265) (lf 3490135)) (node (lf 10805813393) (lf 860289795624386718) (lf 1925227) (lf 98965710602256)))) (node (node (node (node (lf 1597587) (lf 10201096216) (lf 1597587) (lf 1597587)) (lf 55528894341157) (lf 1153027620096835744) (lf 1957999)) (node (node (lf 112710479093893) (lf 1335403) (lf 112710479093893) (lf 112710479093893)) (lf 1532079) (lf 13758931085) (lf 208914994790492)) (node (node (lf 47832446984211) (lf 16107044931) (lf 47832446984211) (lf 47832446984211)) (lf 97318390276241) (lf 1108007568553853078) (lf 3309867)) (node (lf 8117414157133615939724) (lf 4094124061) (lf 107598678076773038304034852) (lf 3424615))) (node (node (node (lf 13221601413) (lf 105563585773596) (lf 13221601413) (lf 13221601413)) (lf 56628003282983) (lf 15369543813) (lf 62129856946225)) (node (node (lf 1187857) (lf 15771959336) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 16040714439) (lf 3195139)) (node (node (lf 100615985488007) (lf 16644751446) (lf 100615985488007) (lf 100615985488007)) (lf 3959873587) (lf 6241869853) (lf 3391803)) (node (lf 8191075032088930599054) (lf 106115557073053) (lf 9076870068535266394278) (lf 3391859))) (node (node (node (lf 13355835527) (lf 105563719991326) (lf 13355835527) (lf 13355835527)) (lf 127005875298439) (lf 1035945575395639430) (lf 811091)) (node (node (lf 29138736029715) (lf 12214362166) (lf 29138736029715) (lf 29138736029715)) (lf 11879702671) (lf 16174948497) (lf 3178773)) (node (lf 720660063086346376) (lf 11363716799950764670996) (lf 6375989279) (lf 3490121)) (node (lf 88521357631633) (lf 4228341791) (lf 132506789404901) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 12215148598) (lf 84122371432583) (lf 84122371432583)) (lf 128104984289445) (lf 1925327) (lf 7852564533)) (node (node (lf 99516071190661) (lf 12885778496) (lf 99516071190661) (lf 99516071190661)) (lf 62125695672361) (lf 14094467220) (lf 3522847)) (node (lf 981886983952629915) (lf 855784546461073558) (lf 17248788689) (lf 3359067)) (node (lf 12953329809) (lf 11806208975238779502624) (lf 1941739) (lf 13087408144))))) (node (node (node (node (node (lf 548871) (lf 15771762704) (lf 548871) (lf 548871)) (lf 811043) (lf 1441187618913386528) (lf 7584194661)) (node (node (lf 92919001391241) (lf 1335363) (lf 92919001391241) (lf 92919001391241)) (lf 8560081976655523119240) (lf 5436448837) (lf 16577781943)) (node (node (lf 12147990677) (lf 1597512) (lf 12147990677) (lf 12147990677)) (lf 62125695639569) (lf 5839151127) (lf 3211559)) (node (lf 51131384569883) (lf 9076653868811560468630) (lf 122060556337312) (lf 3211615))) (node (node (node (lf 4630585349) (lf 126454038577176) (lf 4630585349) (lf 4630585349)) (lf 99517145063557) (lf 811075) (lf 7584210991)) (node (node (lf 43432789811215) (lf 2031779) (lf 43432789811215) (lf 43432789811215)) (lf 1417261) (lf 6376005711) (lf 25636487230)) (node (node (lf 100615582834835) (lf 15301640264) (lf 100615582834835) (lf 100615582834835)) (lf 106114751733905) (lf 1794139) (lf 3391797)) (node (lf 52228882915351) (lf 4362575901) (lf 1062975421309026468) (lf 3309933))) (node (node (node (lf 4764803079) (lf 125354795368476) (lf 4764803079) (lf 4764803079)) (lf 56628540137479) (lf 56629748359175) (lf 141303419347121)) (node (node (lf 7674638256168252850312) (lf 12080144436) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906349229) (lf 8781650092566125265038) (lf 3326211)) (node (node (lf 7895918115861830975622) (lf 16644866148) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550856883) (lf 14832853149) (lf 3440961)) (node (lf 18144022470673) (lf 1564735) (lf 1908841) (lf 3449251))) (node (node (node (lf 1122313) (lf 125354929586206) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 5436416009) (lf 2023651)) (node (node (lf 29139004465157) (lf 126456051843126) (lf 29139004465157) (lf 29139004465157)) (lf 12819226767) (lf 6107586579) (lf 3473689)) (node (lf 87971199090824) (lf 103366241058964) (lf 14967038111) (lf 3293515)) (node (lf 10805829785) (lf 106115691372719) (lf 136904835915945) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 86871619387416) (lf 1204357) (lf 1204357)) (lf 1859747) (lf 141300197744801) (lf 7315693645)) (node (node (lf 15944059559941) (lf 14362001443) (lf 15944059559941) (lf 15944059559941)) (lf 385069) (lf 7315497029) (lf 140754200477928)) (node (node (lf 17044108140563) (lf 15302418532) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783081) (lf 52232641470487) (lf 3424553)) (node (lf 85837127663781805736230924) (lf 11584834534455804051482) (lf 6913040483) (lf 3375461))) (node (node (node (lf 78582687194285503361908741) (lf 16644243480) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229502117) (lf 1859779) (lf 132507192058063)) (node (node (lf 113809185431687) (lf 11274838056) (lf 113809185431687) (lf 113809185431687)) (lf 4094009381) (lf 7449862223) (lf 17249018097)) (node (node (lf 118208171548823) (lf 16107044936) (lf 118208171548823) (lf 118208171548823)) (lf 7084346957107568115856) (lf 16846135515) (lf 3522869)) (node (lf 86441664369572614550798350) (lf 4094009373) (lf 13208364209916567371814) (lf 3375473))) (node (node (node (lf 79187223900077411688054791) (lf 131951865233436) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 100617059377319) (lf 127008023109831) (lf 8892402629997261095088)) (node (node (lf 10403094675) (lf 125356405981236) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 62127843385361) (lf 3457285)) (node (node (lf 18143619768341) (lf 16644882534) (lf 18143619768341) (lf 18143619768341)) (lf 33538661834789) (lf 14832738461) (lf 3227973)) (node (lf 35736342749201) (lf 35738356211759) (lf 62129454243913) (lf 3391869))) (node (node (node (lf 22541666164741) (lf 131951999451166) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331929608) (lf 12175328519692063703106) (lf 2056403)) (node (node (lf 10268876947) (lf 16644489270) (lf 10268876947) (lf 10268876947)) (lf 1450033) (lf 14698602707) (lf 3293467)) (node (lf 50029859676187) (lf 1396149973036711958) (lf 1004422578034032798) (lf 3359063)) (node (lf 88521223381137) (lf 105015642808479) (lf 136905372803241) (lf 9663963152)))) (node (node (node (node (lf 1335431) (lf 98966247473176) (lf 1335431) (lf 1335431)) (lf 29139809902597) (lf 1153027620231151776) (lf 132507057823917)) (node (node (lf 95118293082253) (lf 15435874339) (lf 95118293082253) (lf 95118293082253)) (lf 1532077) (lf 15906513101) (lf 16846119099)) (node (node (lf 47830836387863) (lf 1925187) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607919) (lf 999917328870719638) (lf 3195179)) (node (lf 103914386137229) (lf 1548349) (lf 107598678076773038304280644) (lf 3539301))) (node (node (node (lf 13221568645) (lf 92369446043676) (lf 13221568645) (lf 13221568645)) (lf 8412526040113556504708) (lf 11953832472922519257092) (lf 1076488969238724782)) (node (node (lf 113810124955783) (lf 125355600674856) (lf 113810124955783) (lf 113810124955783)) (lf 90673421238059478307602444) (lf 16040730831) (lf 141303889133760)) (node (node (lf 100615985488019) (lf 14362173526) (lf 100615985488019) (lf 100615985488019)) (lf 3691421747) (lf 14698569883) (lf 3473719)) (node (lf 122606218043535) (lf 103916399665309) (lf 131407277777123) (lf 3482023))) (node (node (node (lf 13355786375) (lf 92369580261406) (lf 13355786375) (lf 13355786375)) (lf 127005875314855) (lf 1035945575865442498) (lf 958563)) (node (node (lf 7748434236364146507923) (lf 131953475846196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449600047) (lf 132505178595473) (lf 3490055)) (node (node (lf 10330320810210796666888) (lf 2031851) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363716799950764785684) (lf 6376087583) (lf 3293511)) (node (lf 35736342700049) (lf 4362592303) (lf 62129454227497) (lf 3506557))) (node (node (node (lf 40133852274697) (lf 12080021539) (lf 40133852274697) (lf 40133852274697)) (lf 128104984289447) (lf 1925325) (lf 1126035161941164210)) (node (node (lf 86321931657349) (lf 117660629778496) (lf 86321931657349) (lf 86321931657349)) (lf 62126769446959) (lf 14832672917) (lf 3359007)) (node (lf 120407194837147) (lf 105015642841255) (lf 17248805073) (lf 3539287)) (node (lf 12953329821) (lf 1581121) (lf 893035) (lf 100065222246416)))) (node (node (node (node (lf 873787397950718084) (lf 13087473688) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894275589) (lf 1597507) (lf 7584211047)) (node (node (lf 918828892453707908) (lf 1925283) (lf 918828892453707908) (lf 918828892453707908)) (lf 1925295) (lf 15906611405) (lf 208914994790460)) (node (node (lf 47832447049751) (lf 16107724912) (lf 47832447049751) (lf 47832447049751)) (lf 132503030833321) (lf 9076798001593970114710) (lf 3326251)) (node (lf 8117414157133615890572) (lf 35738221977645) (lf 128108474179749) (lf 3457383))) (node (node (node (lf 11074183301) (lf 10469531676) (lf 11074183301) (lf 11074183301)) (lf 30239321546759) (lf 1026932878448541828) (lf 13577312605488510992464)) (node (node (lf 6493974569610265067656) (lf 131952670539816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992677) (lf 13893165199) (lf 3227907)) (node (node (lf 118208171532423) (lf 126459138850916) (lf 118208171532423) (lf 118208171532423)) (lf 3691405331) (lf 6241755165) (lf 3522875)) (node (lf 8191210140627843104918) (lf 103915996946589) (lf 8781695141208057757862) (lf 3424627))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (lf 6715398561535624495238) (lf 44535120453701) (lf 811059)) (node (node (lf 29139004465171) (lf 13087719478) (lf 29139004465171) (lf 29139004465171)) (lf 16040468655) (lf 1080978823360118928) (lf 3277079)) (node (lf 720660063086346376) (lf 103366241173668) (lf 12913148743045081579550) (lf 3539273)) (node (lf 106113677910173) (lf 4228309039) (lf 136904835916005) (lf 3408255))) (node (node (node (lf 92918464454791) (lf 12885426211) (lf 92918464454791) (lf 92918464454791)) (lf 128104447385737) (lf 1794243) (lf 16712130791)) (node (node (lf 10268876933) (lf 15772155968) (lf 10268876933) (lf 10268876933)) (lf 35737416605713) (lf 120960373522580) (lf 3211553)) (node (lf 981886983818403986) (lf 1107989974220161190) (lf 14832771233) (lf 3391835)) (node (lf 1335331) (lf 1441187619047702576) (lf 1958123) (lf 9664266256))))) (node (node (node (node (node (lf 548883) (lf 131951059927056) (lf 548883) (lf 548883)) (lf 1351843) (lf 106115691421873) (lf 62129722662957)) (node (node (lf 684626317392527492) (lf 1597603) (lf 684626317392527492) (lf 684626317392527492)) (lf 1044928033423917192) (lf 6241787981) (lf 16577650871)) (node (node (lf 12147925125) (lf 14362001475) (lf 12147925125) (lf 12147925125)) (lf 62126769446929) (lf 6376054855) (lf 3227943)) (node (lf 51129505521685) (lf 1531963) (lf 140752388325536) (lf 3318163))) (node (node (node (lf 2483200005) (lf 10201423896) (lf 2483200005) (lf 2483200005)) (lf 125906229469349) (lf 1614019) (lf 7449927759)) (node (node (lf 9961593105863934074886) (lf 98967321215016) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288703013) (lf 7449747535) (lf 25636356158)) (node (node (lf 118207768879251) (lf 15435874376) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607913) (lf 6376104027) (lf 3424565)) (node (lf 52231030431771) (lf 33538661785629) (lf 1062977070777794724) (lf 3211631))) (node (node (node (lf 2617434119) (lf 126454307012636) (lf 2617434119) (lf 2617434119)) (lf 88858040197222780681601030) (lf 56630687948871) (lf 141303419314353)) (node (node (lf 7674638256168252833928) (lf 13087703092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218125) (lf 1712209) (lf 3350935)) (node (node (lf 7896026202252887867526) (lf 15435915366) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12282388627) (lf 1810637) (lf 3473729)) (node (lf 35736342749213) (lf 35738356244535) (lf 62129454243941) (lf 3187075))) (node (node (node (lf 22541666164743) (lf 126454441230366) (lf 22541666164743) (lf 22541666164743)) (lf 26940786663461) (lf 99135754491495030974873608) (lf 2023635)) (node (node (lf 10182728842672787832836) (lf 12214689846) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040583343) (lf 1761491) (lf 3490073)) (node (lf 1269787) (lf 1499191) (lf 14966972575) (lf 3342667)) (node (lf 106113677910161) (lf 106115691372703) (lf 136905372803301) (lf 83572547584016)))) (node (node (node (node (lf 1335429) (lf 10200834072) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 106115557105825) (lf 7315693613)) (node (node (lf 24740957921293) (lf 14362632278) (lf 24740957921293) (lf 24740957921293)) (lf 10994736881380318609442) (lf 7315628109) (lf 17181909238)) (node (node (lf 30238247673875) (lf 15435874371) (lf 30238247673875) (lf 30238247673875)) (lf 97318524493969) (lf 52232641372183) (lf 3457321)) (node (lf 86322065875085) (lf 12819341499) (lf 106993846205060452603936802) (lf 3391845))) (node (node (node (lf 9463472261) (lf 86871887822876) (lf 9463472261) (lf 9463472261)) (lf 125906229436549) (lf 1613893) (lf 132507192058031)) (node (node (lf 96217938927759) (lf 13087604776) (lf 96217938927759) (lf 96217938927759)) (lf 7315234853) (lf 100949364644900102929432590) (lf 141303956250817)) (node (node (lf 100615582834823) (lf 2031688) (lf 100615582834823) (lf 100615582834823)) (lf 8855301943827497320616) (lf 14832853147) (lf 3359031)) (node (lf 86441664369572614550765582) (lf 95507501207548606221221916) (lf 108202919607636519910162470) (lf 3408241))) (node (node (node (lf 9597689991) (lf 16644276252) (lf 9597689991) (lf 9597689991)) (lf 96218610196615) (lf 118211393151111) (lf 9445818464107209818288)) (node (node (lf 12013707411) (lf 126455917625396) (lf 12013707411) (lf 12013707411)) (lf 4228243495) (lf 12396576851988690042896) (lf 3514795)) (node (node (lf 2214797335) (lf 16107044971) (lf 2214797335) (lf 2214797335)) (lf 29140480991253) (lf 1826911) (lf 3293509)) (node (lf 18143888220177) (lf 35738356211743) (lf 62129454243881) (lf 3416479))) (node (node (node (lf 40133852209157) (lf 16644292638) (lf 40133852209157) (lf 40133852209157)) (lf 10920940892388331913224) (lf 1695949) (lf 1859795)) (node (node (lf 99516339626131) (lf 12885450816) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622121) (lf 14430134419) (lf 3375389)) (node (lf 10404369013426366930962) (lf 1396146124410372118) (lf 14967087313) (lf 3424599)) (node (lf 106113677893785) (lf 864796144299327662) (lf 1080992019110461608) (lf 10939924496)))) (node (node (node (node (lf 1597575) (lf 100065759117336) (lf 1597575) (lf 1597575)) (lf 55528894308389) (lf 9445602264933595480224) (lf 1080994218401956012)) (node (node (lf 112710479126669) (lf 15436374118) (lf 112710479126669) (lf 112710479126669)) (lf 1925293) (lf 14832738501) (lf 138004414546106)) (node (node (lf 30238247673863) (lf 1597547) (lf 30238247673863) (lf 30238247673863)) (lf 132503030849681) (lf 1108007568553951382) (lf 3244331)) (node (lf 8117288054694580748428) (lf 4362575931) (lf 107598678076773038304280612) (lf 3359079))) (node (node (node (lf 10000375941) (lf 98966515908636) (lf 10000375941) (lf 10000375941)) (lf 1368103) (lf 15369609413) (lf 1974385)) (node (node (lf 927837190414786694) (lf 126455112319016) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686309) (lf 14027448463) (lf 3162371)) (node (node (lf 118208171532435) (lf 15772336214) (lf 118208171532435) (lf 118208171532435)) (lf 3959857203) (lf 9224371956933029675162) (lf 3506487)) (node (lf 122608365592727) (lf 106115557138605) (lf 128108608413863) (lf 3539313))) (node (node (node (lf 10134610055) (lf 98966650126366) (lf 10134610055) (lf 10134610055)) (lf 127005875364007) (lf 963883583311200390) (lf 958547)) (node (node (lf 1220629) (lf 16644472884) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 16174948557) (lf 3211535)) (node (node (lf 88520954929301) (lf 16644964464) (lf 88520954929301) (lf 88520954929301)) (lf 11363716796102272647188) (lf 6376054863) (lf 3375433)) (node (lf 10625473221738958618640) (lf 4362592287) (lf 57731139051561) (lf 3539325))) (node (node (node (lf 40134926016521) (lf 12080930868) (lf 40134926016521) (lf 40134926016521)) (lf 128104447402121) (lf 1695939) (lf 958565)) (node (node (lf 99516339658901) (lf 125357211287616) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605737) (lf 14765670596) (lf 3473695)) (node (lf 102815008776339) (lf 135802505322663) (lf 14966988961) (lf 3227993)) (node (lf 10805780625) (lf 35738356260913) (lf 909419) (lf 105562780467216)))) (node (node (node (node (lf 1089541) (lf 10201137176) (lf 1089541) (lf 1089541)) (lf 88255274378863047984037892) (lf 565315) (lf 62129856897103)) (node (node (lf 1171471) (lf 16107044899) (lf 1171471) (lf 1171471)) (lf 1532067) (lf 15906480269) (lf 208914994659388)) (node (node (lf 47832446984199) (lf 2031683) (lf 47832446984199) (lf 47832446984199)) (lf 106114751766673) (lf 5839069209) (lf 3391789)) (node (lf 1302559) (lf 35738221977629) (lf 1062977070778040516) (lf 3506535))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (lf 56628540153895) (lf 1630279) (lf 13577312605488510992432)) (node (node (lf 7674566190327676371080) (lf 16644374568) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11611185293) (lf 16040845519) (lf 3252619)) (node (node (lf 118209782210711) (lf 15301697636) (lf 118209782210711) (lf 118209782210711)) (lf 12282405043) (lf 1567303803656044572) (lf 3178813)) (node (lf 8191210140627843072142) (lf 864795044787683500) (lf 9076843046387410583718) (lf 3506547))) (node (node (node (lf 13355901063) (lf 13087522846) (lf 13355901063) (lf 13355901063)) (lf 8486322024707362447522) (lf 4899528773) (lf 679987)) (node (node (lf 15944596496389) (lf 12214403126) (lf 15944596496389) (lf 15944596496389)) (lf 12819226791) (lf 1728595) (lf 3375385)) (node (lf 87971199107220) (lf 103366241173652) (lf 14967070935) (lf 3162443)) (node (lf 10805829789) (lf 4228309023) (lf 128108608659625) (lf 3441023))) (node (node (node (lf 92919001325703) (lf 12886237248) (lf 92919001325703) (lf 92919001325703)) (lf 128104984289417) (lf 1925339) (lf 16712130775)) (node (node (lf 12147957909) (lf 131954281152576) (lf 12147957909) (lf 12147957909)) (lf 62126769446957) (lf 14765555860) (lf 3178789)) (node (lf 981886983952621714) (lf 1107989974220161174) (lf 17248788641) (lf 3178845)) (node (lf 303139) (lf 1441187619047702560) (lf 1925347) (lf 117657408552976))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644177936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368227) (lf 106115691323553) (lf 7584194637)) (node (node (lf 756683911430455428) (lf 589859) (lf 756683911430455428) (lf 756683911430455428)) (lf 1044931881915957384) (lf 7315529805) (lf 141303956300009)) (node (node (lf 6641530511650192507012) (lf 14362894422) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 91880723694654925561987088) (lf 5839052823) (lf 3375401)) (node (lf 51131384602653) (lf 4228358203) (lf 140752388227232) (lf 3514795))) (node (node (node (lf 4630683653) (lf 15771828248) (lf 4630683653) (lf 4630683653)) (lf 125905424130181) (lf 1630403) (lf 7449927727)) (node (node (lf 87420906365063) (lf 100066832859176) (lf 87420906365063) (lf 87420906365063)) (lf 4094042157) (lf 6375989319) (lf 210014103650366)) (node (node (lf 87421443301511) (lf 876616) (lf 87421443301511) (lf 87421443301511)) (lf 132503030800529) (lf 12765570287955625000986) (lf 3473717)) (node (lf 86440483642843358226989070) (lf 4094074925) (lf 1892455) (lf 3285391))) (node (node (node (lf 4764917767) (lf 10469859356) (lf 4764917767) (lf 4764917767)) (lf 88859811084653856798556166) (lf 56630687883271) (lf 9445818464107210014928)) (node (node (lf 1543675923) (lf 12080185396) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 62127843434569) (lf 3416479)) (node (node (lf 7896026205551422750854) (lf 15772467302) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 6863008549520194945170) (lf 1810589) (lf 3522881)) (node (lf 18144022437905) (lf 35738356244511) (lf 57731273498697) (lf 3219847))) (node (node (node (lf 40133852209159) (lf 10604077086) (lf 40133852209159) (lf 40133852209159)) (lf 10920940892388331929636) (lf 647235) (lf 2023603)) (node (node (lf 86321931657363) (lf 15772074038) (lf 86321931657363) (lf 86321931657363)) (lf 16040452239) (lf 1794259) (lf 3522841)) (node (lf 17044376608787) (lf 34638307680295) (lf 122610245099679) (lf 3457359)) (node (lf 10805829777) (lf 106115691307167) (lf 132506789388457) (lf 85771570872336)))) (node (node (node (node (lf 1597573) (lf 10939990040) (lf 1597573) (lf 1597573)) (lf 29140078370853) (lf 141300197728433) (lf 110016382146554406048989228)) (node (node (lf 86321394720901) (lf 15301640227) (lf 86321394720901) (lf 86321394720901)) (lf 1433773) (lf 14027432133) (lf 16712122600)) (node (node (lf 17044108140551) (lf 15436636262) (lf 17044108140551) (lf 17044108140551)) (lf 132503030849705) (lf 12617996332616565440534) (lf 3522857)) (node (lf 121508719730843) (lf 12685107355) (lf 15504023779) (lf 3424613))) (node (node (node (lf 10000343173) (lf 10469269532) (lf 10000343173) (lf 10000343173)) (lf 6641602578041397330052) (lf 55530505183301) (lf 131407143362735)) (node (node (lf 113810124972175) (lf 11274879016) (lf 113810124972175) (lf 113810124972175)) (lf 7315365933) (lf 14027448519) (lf 17249018049)) (node (node (lf 118207768879239) (lf 125358687682646) (lf 118207768879239) (lf 118207768879239)) (lf 8855301943827497320592) (lf 16846151899) (lf 3408183)) (node (lf 105014166282391) (lf 106115557187765) (lf 13208337187768711561254) (lf 3441009))) (node (node (node (lf 10134560903) (lf 10603487262) (lf 10134560903) (lf 10134560903)) (lf 127005338443943) (lf 127007486173319) (lf 9445818464106941382832)) (node (node (lf 12013723795) (lf 12080472116) (lf 12013723795) (lf 12013723795)) (lf 3154436111) (lf 16174948559) (lf 3547567)) (node (node (lf 2214797333) (lf 16108052592) (lf 2214797333) (lf 2214797333)) (lf 11363464594523139899412) (lf 6376087639) (lf 3342661)) (node (lf 35736342732825) (lf 4362592311) (lf 57731273269289) (lf 3441021))) (node (node (node (lf 40134925950981) (lf 11274616867) (lf 40134925950981) (lf 40134925950981)) (lf 92919941079177) (lf 1679555) (lf 1859763)) (node (node (lf 10537312403) (lf 13087801408) (lf 10537312403) (lf 10537312403)) (lf 62125695688745) (lf 14832787653) (lf 3490077)) (node (lf 87421711769747) (lf 1396149973036613654) (lf 17248805085) (lf 3473751)) (node (lf 10805813401) (lf 864796144299262110) (lf 1117020816129425576) (lf 92368640737296)))) (node (node (node (node (lf 1335443) (lf 105563317338136) (lf 1335443) (lf 1335443)) (lf 55528088969221) (lf 1153027620231053472) (lf 1067481769849749676)) (node (node (lf 112711552868493) (lf 1925155) (lf 112711552868493) (lf 112711552868493)) (lf 1433763) (lf 15906480325) (lf 7315628093)) (node (node (lf 47832447000599) (lf 1925315) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766697) (lf 1108003719927611542) (lf 3260715)) (node (lf 8117414157133615939732) (lf 4094124085) (lf 107598678058756990325784612) (lf 3408231))) (node (node (node (lf 11074117765) (lf 100066027552796) (lf 11074117765) (lf 11074117765)) (lf 30239724216359) (lf 13758931077) (lf 62129856946281)) (node (node (lf 927837191354310790) (lf 11275165736) (lf 927837191354310790) (lf 927837191354310790)) (lf 12685025453) (lf 14966972615) (lf 3187075)) (node (node (lf 118209782145171) (lf 131955757547606) (lf 118209782145171) (lf 118209782145171)) (lf 3557187603) (lf 1810525) (lf 3522871)) (node (lf 7010483411371519295630) (lf 106115557138589) (lf 9076870068535266394310) (lf 3359091))) (node (node (node (lf 11208351879) (lf 100066161770526) (lf 11208351879) (lf 11208351879)) (lf 127005338427527) (lf 1035941177349128326) (lf 958515)) (node (node (lf 15944596496403) (lf 105565330604086) (lf 15944596496403) (lf 15944596496403)) (lf 12819243183) (lf 14027432081) (lf 3293455)) (node (lf 88520954929289) (lf 93091568025196665124454420) (lf 6376054815) (lf 3408201)) (node (lf 88521357631641) (lf 4228341815) (lf 62129453998121) (lf 3359103))) (node (node (node (lf 40134926082057) (lf 12214255651) (lf 40134926082057) (lf 40134926082057)) (lf 97318121808009) (lf 1794255) (lf 958517)) (node (node (lf 10537345173) (lf 126456722931776) (lf 10537345173) (lf 10537345173)) (lf 26941055115281) (lf 14765670548) (lf 3490079)) (node (lf 981871590655615122) (lf 135802505322647) (lf 17248805025) (lf 3293529)) (node (lf 12953329817) (lf 35738356260897) (lf 876643) (lf 9664225296)))) (node (node (node (node (lf 1409359877) (lf 117657945423896) (lf 1409359877) (lf 1409359877)) (lf 88255274414894044026257412) (lf 581699) (lf 62129856897071)) (node (node (lf 17043571204103) (lf 16107462768) (lf 17043571204103) (lf 17043571204103)) (lf 1925307) (lf 1695823) (lf 208914457788476)) (node (node (lf 84023517438318590189256710) (lf 2031811) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132504104607917) (lf 23086153800) (lf 3178801)) (node (lf 18144022454295) (lf 4362575925) (lf 1062977070778040484) (lf 3539303))) (node (node (node (lf 13221798021) (lf 10469572636) (lf 13221798021) (lf 13221798021)) (lf 56627600613383) (lf 56630151028807) (lf 13577312605488242360368)) (node (node (lf 7674638247921714299016) (lf 100067638165556) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218149) (lf 14966972559) (lf 3260675)) (node (node (lf 118209782145159) (lf 15772450916) (lf 118209782145159) (lf 118209782145159)) (lf 12550840499) (lf 1810651) (lf 3375425)) (node (lf 1318945) (lf 864795044787617948) (lf 9076870068535266164902) (lf 3539315))) (node (node (node (lf 13356032135) (lf 10603790366) (lf 13356032135) (lf 13356032135)) (lf 8486285992611741450374) (lf 40136939708425) (lf 1666395640378834994)) (node (node (lf 29139004497941) (lf 117659958689846) (lf 29139004497941) (lf 29139004497941)) (lf 11745419407) (lf 6107619411) (lf 3408153)) (node (lf 84122707067016) (lf 99517749035156) (lf 14967070879) (lf 3195211)) (node (lf 88521357598865) (lf 106115691405495) (lf 136905372803303) (lf 3473791))) (node (node (node (lf 84122371432581) (lf 548899) (lf 84122371432581) (lf 84122371432581)) (lf 792726454291169416) (lf 1053962173398220994) (lf 16712130743)) (node (node (lf 99516339626117) (lf 16644571200) (lf 99516339626117) (lf 99516339626117)) (lf 35737416572945) (lf 1761367) (lf 3227941)) (node (lf 1286173) (lf 1107986125593821334) (lf 17248690337) (lf 3277149)) (node (lf 319523) (lf 11806208975238779502624) (lf 2056427) (lf 125353990062096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x255e0e283cd07f9 0xde61bc86670701 0x3fc11483bb06c5 0xe0619e837c8453) (w 0x1e324acc3dd0d49 0x256e3d6878d8f9a 0x1cb23b5c7d90ed5 0x1f343e5495d8fb2)) (q (w 0xf6c11b836892bf 0x1bf438a821d051a 0x1ad435d86b70d7a 0x186c3514961800e) (w 0x26c05580be92c7 0xe3c0be496588fe 0x1a920bec1950336 0x1b263b686c90fba))) (q (q (w 0x1f440382ff1179 0x157c23f496780f2 0xccc1b549698aca 0x1f5a4b6c11b12d7) (w 0x25c63e4896f8fb2 0x25ce2ab869d0d4a 0x25d609081270035 0x144e28986650a31)) (q (w 0x1a6428cc95f0f59 0x37c1a949778c76 0xd141a1817a92f3 0x25f60f1816092f7) (w 0xf861f083e70541 0x16a21f3c1e102c1 0x3f427b497f8b16 0x21b40f488fe9303)))) (q (q (q (w 0x26163e687409307 0x197a3afc7c70ebd 0x1a3a3dbc6d10f6e 0x1f5c35249878cf6) (w 0x1c924c4c73f0da2 0x78c42c47258f86 0x1c824c5c16103ee 0x17a447a498d92ba)) (q (w 0x1c8a4c7c8a911fe 0x1a141be4991930a 0x265600f83549327 0xa824cbc5630a29) (w 0x8141108225127e 0x266e1e786a49333 0x10024cec7d90e7d 0x267e3eb86d10e7e))) (q (q (w 0x1cfa4d0c7d90f91 0x3f441a49a392ba 0x269e333835c934b 0x10024d4c3170541) (w 0xc9420c49ab879e 0x26be0eb81b8935b 0xd3a4d8c72d06d1 0x22921a7c3590cae)) (q (w 0x1f643d5435981fa 0x22fa4dac7951367 0x3f446a49b781fa 0x1b3636686ee9373) (w 0x11ac38c87850ec5 0x19f434646ef851a 0x24b44dec9211377 0x2706128837e937f))))) (q (q (q (q (w 0xd724e1c67f0d19 0x271e07889c58682 0x1c6e14686c50e35 0x165a4e4c4e509ed) (w 0x3dc4d249cb8cb6 0x273630d86a6934b 0x1c8a4e7c2b50541 0x247c00d49d18f9a)) (q (w 0x92c1bc491f9146 0x26764ce87d693a7 0x23024eac99f0d4d 0x7dc47949d783ee) (w 0x276e338851693b3 0x144a4eec1ef02b5 0x1f643ca49df8ac6 0xdfa4f1c78b13c3))) (q (q (w 0x16ba4f2c6650ce2 0x1c6414649e793c6 0x26ce4d987d68e33 0x1e542d449e98d46) (w 0x27ae2c5861b0da2 0x6a4f6c99f12c5 0x49442ec85110ba 0x21824f7c12b025e)) (q (w 0x27bc446890712ea 0x27be342837e92eb 0x27c6103820910f2 0x1f3a4f9c9a307f9) (w 0x1f0c3e747258e4a 0x1c96392869c93eb 0x16d44c349f7869e 0x27ee1e783fc93f3)))) (q (q (q (w 0x1f224fec5370d39 0xf3c34e836912ba 0x28062a6899a93ff 0xff2501c3cf06d1) (w 0x27cc1b44a058e7e 0x26143e54a07879e 0x1c22504c3fd130b 0x1d0a391c7230f9a)) (q (w 0x1852505c70b0f86 0x1a4c3394a0d892e 0x284636787d4941f 0x145401e80c90035) (w 0x14ac29784f509ee 0x1d7c3d24a1389ca 0x99a3d2c62908d6 0x1f0c3b64a15841a))) (q (q (w 0x1cdc508869a8edb 0x1f743e187309423 0x285e35283690e63 0x1aea50cc0750fc9) (w 0x286e00387150f82 0x16742d082bf0c29 0x1c2e3e1870a857f 0x1f2c34e4a1d8f5e)) (q (w 0x10e415f4a1f8d8e 0x288e19983509443 0xd7a3e5c7cb0d35 0x1b444d84a25867a) (w 0x26c61c9835c8da3 0xda2513c65b06d1 0x25405e4a298666 0x6e41c883ec9457)))))) (q (q (q (q (q (w 0x1b1436143ed837a 0xae43218a0c8d87 0x8942cf82890b42 0xfa415d82a08d8b) (w 0xcf41c0835f06ba 0x3fc076801a941b 0x204c404833d06ba 0x28b61c9839f0746)) (q (w 0x27123b8c7870ee1 0xd0c15049c581da 0x28c61e78a28945f 0x28ce10a85d50b2d) (w 0x1a7251ac3df0825 0x180c4744a378f92 0x282434e4a3991c2 0x28ee4c883fc9413))) (q (q (w 0xae43234a3d86a6 0xae632386170c9e 0x100c51fc9850d35 0x1a6a520c39f0cee) (w 0x1b1c3e54a438c12 0x1d663c387588d8f 0x1b9a3e5c6390d35 0x180c52046e78d9e)) (q (w 0xee41f04a458602 0x291e0ed8419082e 0x1aee35e86bb000d 0x192432784930c2d) (w 0x5c60b881ba8c93 0x193e49186031255 0x283a35ec10906dd 0x122c34c4a0f89d6)))) (q (q (q (w 0x954517837c9493 0xcf41ad4a4b840e 0x293e19e88d0949b 0x1cda387c6cf0e1d) (w 0x294e1b48a518d9e 0x1caa52ac3c30d45 0x286c14646cf8d9e 0x295e1158a4c9437)) (q (w 0x250238ac7150519 0x1d842354a598baa 0x296e1d782a08ec3 0x29761dd83b30541) (w 0x14d23d8c7b30f61 0x1e343844a5f82e6 0x298e01d835c94c3 0xdba532c2bb06b9))) (q (q (w 0x1ad40034a678222 0xf7453346b58d6e 0x29a63b587208d6f 0xff2386c7b30e19) (w 0x287c3a04a6b8746 0x1b824fdc9fb14db 0xf341b746e18f86 0x29c6089885694df)) (q (w 0x13da539c33306d9 0x168253ac0d50a6e 0xf744b94a778872 0xf3c32b8a0894f3) (w 0x17541344a7b940e 0x27cc5144a7d842a 0x29fe04980c093e7 0x13f2540c3210181))))) (q (q (q (q (w 0xd143394a838872 0x5bc0694a8589d2 0x1a72544c0ef150f 0x2f23e9c6770fa6) (w 0x1f643834a8b80fe 0x65a396c72d151b 0x28ec1a84a8f82e6 0x2a4630186989477)) (q (w 0x1a6a549c4e50a29 0x1e0a54ac609074e 0x2d23afc46b0ebe 0xbfc20140b585be) (w 0x2a5e1d488388f07 0xefa52dc3b514b5 0x26cc31e4a998576 0x26341a94a9b8d42))) (q (q (w 0x10044d1836e953b 0x2a862b18582953f 0x160a551c42d09f9 0x139427c4aa5895e) (w 0xe8c0e78402954f 0x2aae3ec878a9553 0x1a92556c1bf07f9 0xdf2557c55707aa)) (q (w 0x196c2ca4ab18252 0x1e3c55ac3551567 0x1f3c3a487c30e56 0x1dc135472b8faa) (w 0x18f255cc5d7156f 0xc4452d49e993d2 0x1a8255dc4170826 0x5ac3774abd8c36)))) (q (q (q (w 0x2aac3eb4abf82d2 0x2aae4d9863e8faf 0x1f0c3ee4ac18d42 0x2b16357868c9587) (w 0x177c563c6ab0d15 0xfba565c67b1593 0x16f2566c28f0526 0x2b3e33d85db0b1e)) (q (w 0x2b4600580090285 0x1e3a569c6af1375 0x2b5634d89f593ea 0x144256bc38d077d) (w 0x298c5264ad98ac2 0x15742884a63867a 0x4dc48f4adb89d6 0x1dc03887fa95bb))) (q (q (w 0xec41dc82a095bf 0xee630d85b08763 0x16ac34d89a10f29 0x268633a858b0c06) (w 0xdfa570c1f30831 0x18c2571c05d00be 0x189c3774ae58972 0x1f0c3d74ae78c4a)) (q (w 0x97a3d7c7990c7a 0x19c44f2837d05ba 0xf6c2a786ee95d3 0x128c243860907ae) (w 0x18fc31e86a30d42 0x1f643e187ab0fba 0x8f42d887950f32 0x19642874aeb8c36))))))) (q (q (q (q (q (q (w 0x180c3d785aa95db 0x2bbe02881608f5f 0x1eba578c61b1341 0xd7a3d7c58b0c36) (w 0x2bce07c81630062 0x143a57ac55712b1 0x1ccc3b783710cba 0x1f0c3ee86a895ef)) (q (w 0x256c31e4af98f32 0x2bee30d85a892b7 0x105c20c83e30761 0xa841d88a3495fb) (w 0x28d657e831f0626 0x2bda57fc61b0c79 0x2bde1ee811b0aae 0x1d2432d873706e1))) (q (q (w 0x2bd457c87e30b56 0xdc61ee811b0aae 0x149a39bcaf90b55 0x1f0c3c74b0182d6) (w 0x1de43ec86ec8f1f 0x137c0b58b010312 0x1bb6561879882d7 0x21523bcc54d0b0d)) (q (w 0x25a646288d112d2 0x104c20c831f07c1 0x1e6e3d9879a9587 0x161a0d2c1a50311) (w 0x158c2c34b01899e 0x27c609889f09607 0x2c1626785610b0d 0x2c1e2ae85410b09)))) (q (q (q (w 0xd5a3caca8d0f29 0xcdc06d850f14d2 0x28455f44e189c2 0x27c0508a1a94d3) (w 0x6a40d6816902ce 0x180c34d40a18386 0x145c2da837e82cf 0x1e463d9879082d3)) (q (w 0x2a360b0802f02b9 0x2c2633d85db0d1d 0x2a62585c5df0d21 0x2a661af835d071a) (w 0x296c1f082d5082d 0xc741f04b0d876a 0xba2587c4130832 0x2c341f08311015a))) (q (q (w 0xba658783b514b6 0xf7c1f1831f0541 0xdea586c4130832 0xf7c150425584aa) (w 0xbc01883629623 0x24dc220892a9627 0x2c5e30d85aa962b 0x16f24e7c2d7139d)) (q (w 0x3f427c4b1980a6 0x1a6428c86409637 0x2c7e337835a963b 0x2c6a590c66f06bd) (w 0x127404d4b2389ca 0x1b0e3618006893b 0x6240c5808d157d 0x132c58e418b8386))))) (q (q (q (q (w 0xe4c1e18412957f 0x2c9e1898a5a964b 0x296a594c25906fd 0x2cae20c841707c6) (w 0x21aa1b8c61b06e1 0x16c2596c8e90236 0x2b40de4b2f8882 0x2cce1c683ee9663)) (q (w 0xefa59ac3d512e5 0x8b41af4b378532 0x2cee26285869673 0xdfa59ec2e106f5) (w 0x2cfe19e838105ba 0x9525a0c58b0b55 0x1a0c1c042558d06 0xe0459f8b329687))) (q (q (w 0x2996532835e968b 0x2d1e0058009028d 0x2d263f087710a1d 0x20125a5c3c306f1) (w 0x28fa5a6c30105fe 0x58a5a7c6750c06 0x1d243a34b518afa 0x2d4e3f183ff0e8f)) (q (w 0xdea5aac3d507fd 0x132c3204b578786 0x2d6e01b819a96b3 0x2d76220858b0b5d) (w 0x2d125afc2b50659 0xcf41ae8b3f141a 0x1f94181882896c3 0x2d9635789c296c7)))) (q (q (q (w 0x2d9e02880570175 0x105a5b4c51d1259 0xdea5b5c1e907c2 0x2be42d84b6d80b6) (w 0x1e625b7c4410c36 0x132c3f247998f86 0x2dce2a6858496e3 0x2dd614782990781)) (q (w 0x13e25bbc58f0b6d 0x3ec0b18b798066 0xc0c47e4b7b8cca 0x2aba5bfc7f516fb) (w 0x1be25c0c3d516a6 0xe8c41b46f98e92 0x2e161d188449707 0x267a5c3c3a3107d))) (q (q (w 0x2c324cfcaaf07aa 0x1062593cb2b164e 0x51a595c3b5063e 0x1a925c4c33d0682) (w 0xaf41184b8b8aae 0x15c05a4037806e 0xde1028036816b 0xd1a12ec20704b9)) (q (w 0x17fc34a43478412 0x18ce2fd86328d2b 0x115a229c42708a5 0x109c22a4457884e) (w 0x10ee212843a88ab 0x98212dc20704b5 0x81c12f4261840e 0x1166213845884bf)))))) (q (q (q (q (q (w 0x1852318c5fb0c61 0x17e430b46158bf2 0x8c610282308c2f 0x8ca117c205045d) (w 0x19fc1c04233840a 0x2e3e33e8688971b 0x1a3a5c8c67f0d15 0x8144e74b938cfa)) (q (w 0x2b962fd8ae4939f 0x912307c5f30c1d 0x7fc124424583fe 0x91e0ff82468493) (w 0x10ca224c41f0891 0x17d43144433883a 0x16362fb858c8c53 0x87a10ec1fd0439))) (q (q (w 0x19fc558421f83fa 0x2d762e38b5c9563 0x292a519c6791465 0x19e43954a4b8d06) (w 0x2c3e0f28b0e8e57 0x2bc23d7c5c50f5d 0x19945744af18b8a 0x284e23d8a1295d3)) (q (w 0x2dba0b5c55102d5 0x17d457345518b96 0xba60f282e895cf 0x28b2506cb3f1419) (w 0x17144d04a2d9036 0x259600a89649343 0x2582575c5cd15d5 0x1b04003496183fa)))) (q (q (q (w 0x1ae635c80068d83 0xaa003c6bf000d 0x1b4c025402b8d96 0x1afe388828c8097) (w 0xa32365c7130519 0x1c74159428d8e2e 0x1b4e39c838a8567 0x11aa1c5c73b0715)) (q (w 0x1d8c23547118eba 0x11ae3b2846a8e27 0x149a256c7670959 0x1e242c645278ef6) (w 0x1c5e3dc865e8b1b 0x197a38ec7bb0cbd 0x1ef432f47398f7e 0x1bce3ec86f28cbf))) (q (q (w 0x1b4a159c7cd0565 0x1f3429346d38f9a 0x1c5e3e687168a4f 0x12b2015c7b30055) (w 0x1f0c38e44ad8f66 0x1b963c386e48e3b 0x12a37bc7870ded 0x1d24378404b8f0e)) (q (w 0xe2e3a4838a8de3 0x1c4235fc7c50d7d 0x1f1c35c47118f8a 0x1b2e3e386ca8d73) (w 0x1c1237fc7c10dfd 0x1f043a547058f82 0x1d263e087508e77 0x1a3a5c7c10ee9))))) (q (q (q (q (w 0x1e9c14640078f4e 0x1b5e3c286d6851b 0x1d32375c7850dd5 0x1e143a9474d8f0a) (w 0x1d4e3c287768ea3 0x1c4a360c7850d81 0x245c00d47138f0a 0x11d623a801a8ebb)) (q (w 0x6a214c4290035 0x220400d4425884a 0x1d9648a801a8ec7 0x6a20dc41b0035) (w 0x10ac00d4427884e 0x11be237801a8857 0x6a23dc47b0035 0x242c00d4767915a))) (q (q (w 0x1dde481801a8eeb 0x6a3bdc8ef0035 0x241c00d47859236 0x1e2646d801a8f0f) (w 0x6a3d3c90f0035 0x231400d47b39036 0x1eee3fc801a8f73 0x11fa00dc83d0035)) (q (w 0x221423f40198032 0x3e007847e8f7b 0x1ef200ac01508fd 0x226c3ae447f9136) (w 0x1d8e0fd87628ebb 0x106a3b2c8990ec9 0x82c215441b9106 0x1636101858c8857)))) (q (q (q (w 0x1dd23b3c8710ecd 0x22243bb47759122 0x1dee43e877a8f7b 0x1e1a3c2c89f0f09) (w 0x21e43c44787911a 0x1e9e44a87a68f13 0x1ee23d9c80f0f65 0x1fb43dd47b990ea)) (q (w 0x6e418801a8f77 0x284a3dfca4b06f1 0x17a436247c18cc2 0x1f0e4078a2c8d8b) (w 0x2ad23e2c00912c9 0x48c3bd47c7842a 0x18042d147cd825a 0x25b44d183f88fb3))) (q (q (w 0x8542cc47ed879a 0x8544e583508ff3 0xcdc19a8a1a9037 0xd3c1a98213107b) (w 0x2994018823090f3 0x1e3440d487d86be 0x247a40dc67913a2 0x254c00780150032)) (q (w 0x4b409184249103 0x4b4091891e910b 0x1e3c5598350915b 0x1a6c3ea87cf0d9e) (w 0x19dc10a85d30c06 0xf3408d836a918b 0x59e33a816691b7 0x23be12986830b79)))))))) (q (q (q (q (q (q (q (w 0x2bd43f18a5106d5 0x240e08d833307ba 0x1a62197c2d7065d 0x257c0d481670306) (w 0x2bd43f187db0df2 0x241e301855707ba 0xd7a485c3dd12d9 0x1d9a487c2250682)) (q (w 0x2d6248ac0eb01f6 0x233248bc3050c06 0x233248dc8c70882 0x236a4b2c8d30c36) (w 0x88c1af49cb8666 0xe7c1d188349427 0x292e2678580945b 0x2604559c4e90849))) (q (q (w 0x19d44834ab589fa 0x2dbe4af8166920f 0x2e5e48b8b958f5a 0x28c0d48a690359) (w 0xe743f64a69835a 0xccc54e896c8fdb 0x4b40918766953b 0x4b409187b89733)) (q (w 0xc4418e8b109737 0xd6a588c4190826 0xdc0cd4b9d8076 0x257c34c4b9f86c6) (w 0x8fc50d4ba18cea 0xc441504ba38472 0x43435d4311863a 0x186c11e85aa863b)))) (q (q (q (w 0x8f45a04ba58b16 0x2ea61808402974f 0x2eae2f985f50c79 0x2eb60ff81fd04cd) (w 0x4345d7c33b06d5 0x2ec62e98942821b 0x8c25d9c65d06d5 0x8f42d742b5856a)) (q (w 0x3c4082841a976b 0x2ee61e788ec976f 0x13da5ddc10309ed 0x159c4404bbd820a) (w 0x162c57d45678ad2 0x5400c877a977f 0x8ec1b64bc1801e 0x29c04980ba9787))) (q (q (w 0x2f1e1ec86a4978b 0x7f41018595111d 0x45608a831c9793 0x6a218ec11106d5) (w 0x2f363f18bcb8df2 0x24245e7c6030b25 0x1a6a5e8c41d0846 0x1cf41d64bd38be6)) (q (w 0x10561e18414875b 0x13ec24c80390875 0x2eea39ec1030336 0x19d45484bd589ca) (w 0x2f5e34085109523 0x2f6609a813b123d 0x1a8a56ec13f15b9 0x145a5edc2c90596))))) (q (q (q (q (w 0x1afc38f4bdd827a 0x1b0c3a743098612 0x17dc2ca474f8866 0x2f8632d85ae97bf) (w 0x9a25f1c2c906d1 0x1a625f2c1ff03fa 0x11c2d74be78c16 0xb2c1638b40808f)) (q (w 0x11e02280468597 0x9a25f4c58b0b25 0x139427d4beb80ee 0x2f7e2f98bde97db) (w 0x2fbe30682a70d35 0xff25f8c03f0849 0x9a25f9c395078e 0x543ba4bf5804a))) (q (q (w 0x9b25fbc00f0032 0x9aa5fcc21700d6 0x2fc2371c6e30e1a 0x4f41c14bf1840a) (w 0x2f0647d8bc097f7 0x183a5fec11106d9 0x18a25ffc7130f46 0x543c346298f52)) (q (w 0x1ea649a8019001e 0x30062008a0b04d5 0x300e3428add0a29 0xff2602c74707f9) (w 0x8d41344c079312 0x2be45d34c098706 0x2f642b3851295f3 0x302e4b7899a8acf)))) (q (q (q (w 0x9a2606c79504d5 0x27d42c94c0f847a 0x19d430584830d32 0x2e9c25485ae8907) (w 0x304611e858b0b92 0x10ea609c43d0a25 0x305627b84f9092a 0x8c260bc00b01e2)) (q (w 0x50260cca4d14c6 0x306e28a851100ba 0x2e345a28acd1831 0x3076007843a968b) (w 0x307e27b84f9092a 0xff2610ca510f3d 0x1b443834c23947e 0xfe650583f88da3))) (q (q (w 0x162c11e8c0d0b5d 0x1b940a94a0b8b92 0x29662eb8a58981b 0x2f2612cbf109f1) (w 0x54a0d7c1b1035e 0xb9452d41b18dc2 0x79458782e91576 0xc7c18982a085d3)) (q (w 0x2c3e338835c863f 0x309e08181050035 0x24a442f82e90ff5 0xc540604c299112) (w 0x6400a87849857 0x25741b54c2d929e 0x3c42134c2f8e7e 0x30ce4c284029863)))))) (q (q (q (q (q (w 0x96a613c0f1184d 0x30d62de85b705c2 0x2a7a5bec2ff16f9 0x8f46004c37847a) (w 0x28563858a149873 0x1a525cecb9d06b9 0x99431e4c3b8a56 0x30f63d885951682)) (q (w 0x30261fc4ed0851 0xd72620c315015a 0x2182621c10314ba 0x182c2c94c458222) (w 0x91a217c675085e 0xdaa623c7150e0a 0x10ea624c111079a 0x1242244c4b892e))) (q (q (w 0x4441e681ac8893 0xf2c1208368989b 0x129425085a88797 0x30c01680c0894b) (w 0x31462478880989f 0x1a6a537c11114dd 0x3c2134c53873e 0x13e42a2853f0192)) (q (w 0x1a4262ac05d09ea 0xb404d4c578d5a 0x25da62cc0c10186 0x186c54d4c5b8c36) (w 0x31765b787da9537 0x27a2483c11b120d 0x49c3b349e98c06 0x1443b34c5f8242)))) (q (q (q (w 0x2ca63418b2898c3 0x27f2631c13102b9 0x4ac4cb49fd8726 0x2c660288b1898cb) (w 0x57a633c0331635 0x1452634c37f00a2 0x287c3ed4c6b8262 0x31be03f816298db)) (q (w 0x1fc5cc4c7181e6 0x2d561828b549733 0x31ce09889e50a2d 0x31865468c6102c1) (w 0x145463ac4b708ad 0x19f42768c778a2e 0x77c093816098f3 0x10fc2d44c7b80f2))) (q (q (w 0x4bc0b0443f8c3a 0xfc2cd823098fb 0x574027816298ff 0xd7c53282309903) (w 0x184c115859e9907 0x321e33d868a990b 0x16e2644c6031639 0x2ac24fcc5b713f2)) (q (w 0x163c2cf4c8b87d6 0x1a2e2f2868a991b 0x566079807f02b1 0x323e2ed858f0b39) (w 0x1d9a59ec2e51679 0x145a648c1330272 0x3c43b34c9389ca 0x2db45c64c95820a))))) (q (q (q (q (w 0x97a5b6c33d0cfe 0x16c3b34c9780b6 0x32661be837b0192 0x2f3e2c58675179d) (w 0x2af44d9c9b30c75 0x139427a4c9b8c36 0x327e5328c7e993b 0x1a8a650c2d504bd)) (q (w 0xeec52b4ca38dda 0x295e09f8c928777 0x4fc28985631689 0x324e33f833d15c6) (w 0x32962c585c50b29 0x309609b84e51849 0x329e0ff820106d1 0x1bae38c86eb02d9))) (q (q (w 0xdaa654c58f0ce5 0xe7c4624cab879e 0x32be3578584995b 0x32c627a803d09ed) (w 0x2fc2659c1f7195d 0x2fc61b1835d0682 0x2ee25dbcbb709ed 0x1b242874bb9995e)) (q (w 0x106a65bc557196b 0x32c427b8cb98196 0x1a8a299c52d0a66 0x1f6c3e483fb0f96) (w 0xe7c38b87b70e82 0xf3c21184210666 0x2abc2ab8b488f97 0x2d26210841f0236)))) (q (q (q (w 0x32e265dc51d1031 0x3e420d4cb981f6 0xf3c3db8a04997b 0x108c2108583037e) (w 0x1dca502c39f0666 0x1edc51b4bcb9796 0x108c2108333073e 0x2a962b08aa4946f)) (q (w 0x5da04cc09902f9 0x32da65fc1ef03c6 0x32de08d8421083e 0x108420f8bcb0a1d) (w 0x3c20d4bcb8aae 0x330e2678cc18032 0x6f2662c9130922 0x331e2c384b5896a))) (q (q (w 0x2c6a664c4d10b0d 0x332e1ae8bf10ce2 0x572666c1e102b9 0x1a0428b4ccf83ee) (w 0x108c20f8bb499a3 0x330e26a8cc299a7 0x106a65ec0cb1979 0x6a2065c0cb0202)) (q (w 0x1b3c3c94cd58dee 0x145425b851699af 0xc76199831c99b3 0x13e266dc70904d9) (w 0x58a66ec4f7092a 0x1f5434e4cdf8066 0x338e66988aa99c3 0xff2669c5cf19a5))))))) (q (q (q (q (q (q (w 0x17ac6714ce5985e 0xbfc2004ce38b86 0x330e4898cc299cf 0x28dc48c8537140a) (w 0x2402502c6770f96 0x19ec51bc90d0b96 0x1a44355868f1232 0x1abc3484ce98b86)) (q (w 0x7bc0c7858499d7 0xd74532838f077e 0x16a20c7c68d0cce 0x186c4b1838f8dda) (w 0x26c2676c423083e 0x1d1c3db83fb0662 0x2f4418087930f16 0x24242f186751156))) (q (q (w 0x243433d8b090d1e 0x63c355891919da 0xf3c50288c3197a 0xfcc211842119d2) (w 0x63e46c8533123a 0x26c6484867517a1 0x2816676890d1612 0x28142e18987146d)) (q (w 0x1f6c3c683cf123a 0x23640c7854d1336 0x1a44671890c946f 0x28dc48c86ab1596) (w 0x24744cd87dd0f32 0x63e0c7854d11b2 0xbac51bc3c3082d 0x1eac3ef863f0d46)))) (q (q (q (w 0x186c2d489e10f36 0x2464346867b121a 0x32cc2c384c5198a 0x7dc3578423083e) (w 0x2af265ecceb0b86 0x108c20f861b071e 0x13e45bd843a871f 0x17942c48cb90a8a)) (q (w 0x24341c789191986 0x1abc34686650cf6 0x153467585c303ee 0x14cc0c788ed197a) (w 0x1474482418f923a 0x240465ec9bb0a67 0x32c4e44cc58d56 0x1e4a065c51d120a))) (q (q (w 0xe8c50283fd0e8e 0x2f2a671c1cf079e 0x241442d811707ba 0x32bc4dd81bf03d2) (w 0x20ec67188ed0d5e 0x20ea065c1650196 0x1abc4768ce30a8e 0x32e48080cb197a)) (q (w 0x160a5e5c5db190d 0x1a640df84c50a6e 0x1eb43e884010c82 0x1e4c3c687910e8e) (w 0x242433a860317a2 0x3314065891899c7 0x236448e818f1032 0x33be08b850e8197))))) (q (q (q (q (w 0x266c3ed878d1409 0x2b144764cf1879e 0xe3c486867b19e2 0x331448c80cb0a9a) (w 0x23640c78819123a 0x108420f8cee8197 0xc761ee831c831f 0x63c482856310b6)) (q (w 0x197c39c877114a2 0x108c21083330cee 0x1aac348465f8a9a 0x33be2a284fc998b) (w 0x32e48e8ce90195 0x33a6288805d0a29 0x153467185db1219 0xf3c678830119da))) (q (q (w 0x1abc35588ed1232 0x33c646c85c31376 0x19d45e889eb0f15 0x17ac484890d1232) (w 0x33c445585e90bc6 0x33a24f5c5c3083e 0x33b2678c67d09ca 0x1bdc39a4cf38b9a)) (q (w 0x33de1e78cec99eb 0x146a4f5c9eb1725 0x19f45634cf98276 0x33f602d851699f7) (w 0x338a3e5c6770f95 0x1e2c180896f1402 0x170c2f18a051156 0x23b41e7868f1612)))) (q (q (q (w 0x19ec35586af1232 0x33fe33d868c9403 0x33da500c8d91402 0x1abc48c88ed0b96) (w 0x135400a4cf78d56 0x16142c485310962 0x32fc09381bc9a03 0x2cc1c88cbb0022)) (q (w 0x540bb817b0aca 0x244c29685450a8e 0x172c1c741778022 0x1614680854d1232) (w 0x244c28e881903c6 0x14c4258856a997f 0x23b2298c5850b12 0x32ec42d81f71692))) (q (q (w 0x33dc0bb8cbf0a62 0xe3a0bbc905121a 0x5dc48045318aae 0x236406589eb1402) (w 0xccc33b83528197 0x19843358ce882ef 0x6a467a836a8cd7 0x255c4d188da93d7)) (q (w 0x78c0f7885b1076 0x32fe0e783fc9403 0x151c27b4cf58746 0x2472681c0f71a03) (w 0x7241fe40cb8196 0x330a683c3cd1a0b 0x13944c04cc3802a 0xd0427680d29a13)))))) (q (q (q (q (q (w 0x13da685c12501d2 0x546604d0d89d2 0xa0416e84169983 0x133c4898cc29a1f) (w 0x143a688c4911987 0x1594482885b0236 0x1534210841f160a 0x33064898cc09a27)) (q (w 0x34446608d130b0d 0x15742b08cc09a23 0x15942af8cc09a27 0x13942b08bd69a2b) (w 0x170c5024bd78896 0x19f43a0868f0f1a 0xc141d1890507fe 0x1fdc41d83cf1692))) (q (q (w 0x7bc476891910b6 0x1aac0df81e303ea 0x345e2c085831966 0x345a68cc1f70b0d) (w 0x78c2b54d178a8a 0x11c423685891376 0x243467b89009a37 0x1e3450285c3130e)) (q (w 0x24642a6899b0fb6 0x1abc47683cf0d56 0x281668b85451a36 0x1abc48c87cb11d9) (w 0x26ec4824d178d56 0x160432f88d89a37 0x281440c8d170a8a 0x240232fc8d9123a)))) (q (q (q (w 0x346c50288190a3a 0xe8416786ea9a37 0x29bc62681a90746 0x4440e48d0717e6) (w 0x63c482856310b6 0x1d1c52886f90eda 0xf3c4cd87e30fba 0x153468d86af11da)) (q (w 0x11a4002891110fe 0x6620c7ca051032 0x1fdc2a481f1012a 0xe4c1d183051076) (w 0x24640658d070802 0x72446c83cf0d56 0x6a648e86af11da 0x21fc17e8301188d))) (q (q (w 0x147a167c0031222 0x28240c0815300ee 0x2940d3816d0746 0x1d2c36a86e9048e) (w 0x1c54365828d0e0a 0xc488887f08ce 0x160e48469000a 0x27220b6c3a11485)) (q (w 0x9b20d3c0d50a6e 0x1a643018637043e 0x91c0388153034e 0x1c5400286ff0e0a) (w 0xce416882cf02da 0x29bc4b186a30cae 0x257c38586e11892 0x1d0c379895d12de))))) (q (q (q (q (w 0x24140d4873f0e82 0x21fc08881c91692 0x246400180011222 0x1abc47683cf0d56) (w 0x160a000c8d9123a 0x2eda001c54903ba 0x1629b8cf109ca 0xdbc00281171209)) (q (w 0x176c2dc823514f6 0x1864484867b0b1e 0x258c3518167121a 0x1d044b7895d12be) (w 0xe8c0e783fd0e7e 0x442d80031076 0x1abc48c88ed079e 0x63c50288190d56))) (q (q (w 0x236448e865f1186 0x42a285808003 0x648e88d9031e 0x2432002c68d1239) (w 0x170c002867b15f6 0x278448e8423083e 0x69e1998caa831f 0x17145df41a9822e)) (q (w 0x24740c78690859f 0x119e348891c831f 0x11a618284cb0c7d 0x7d40fb87f711da) (w 0x46c2b2885a8a3f 0x1534294850f1982 0x206428f85870b12 0x26ec4828901197a)))) (q (q (q (w 0x186c2d4879d0ee2 0x23642118421083e 0x63c3d58001123a 0x24320c7c4670b86) (w 0x63e48e818f19fe 0x3442233c1e31975 0x119c2c385890abe 0x26ec4828af710b6)) (q (w 0x8f43ce879b0ee2 0x17ac48088ab19a6 0x2464585890d0d22 0x247446c841f031e) (w 0x345442d418f8002 0x119e68989051692 0xd6c31bc2c30c29 0x1a3c33186670b3e))) (q (q (w 0x17144558909044a 0x24646768cf30b86 0x22ac1808ce28cbf 0x1b562e185db0bc6) (w 0x1a3a374c53f0a69 0x197c486867b0daa 0x23b446183cf08ce 0x1aac3578d171232)) (q (w 0x247446c8001031e 0x13ac3e085348003 0x32c441851d120a 0x13ac674418f8a7e) (w 0x63e0c7853308cf 0x345c1cf8a010b09 0x260447688c30666 0x241429f84e71966))))))))) (q (q (q (q (q (q (q (q (w 0x14ce48e88d908ce 0x13dc29ac0eb0835 0x14cc29f84e71962 0x63e480818f1032) (w 0x334c11a85c11219 0x1d5438789e104d6 0xc0c03a84650eb6 0x246448087f70bae)) (q (w 0x330c26884b3095e 0x107420f818f1982 0x63e00084c511b2 0x8d44868acf1361) (w 0x1e344f0826b19a6 0x1d6c3ab87550e1e 0x175c181807508ca 0x12bc48c89010fee))) (q (q (w 0x107c6608cc309a2 0x1ba2259c4c5083a 0x32c0c786690cda 0x236448e80010966) (w 0x198433286e8831f 0x2364259818f0196 0x32da0c7c001123a 0x33042af885b07ba)) (q (w 0x63c68984b1120a 0x1a320c7c00111b2 0x17ac34444b38ae6 0x19a648e85338d56) (w 0x243436ac5e30d1d 0x345c5dc88c30cbe 0x19a400285790afe 0x448e88d90966)))) (q (q (q (w 0x2f42002c18f1156 0x3f448488c30cf2 0x147c34881630bd2 0x119428e80631032) (w 0x27843c687590f56 0x172c2d487970f3a 0x2414211841d083e 0x19ec486861b0cfa)) (q (w 0x426289010967 0x2474002818f1156 0x24643748cc28a3f 0x198400080cb0a3e) (w 0x230a065c0050cca 0x15fc68b8bb90cbe 0x236406586ab0af2 0x1433d890d0002))) (q (q (w 0x12cc48c40cb923a 0x15cc34885eb1202 0x63c45580050196 0x1600084c5123a) (w 0x131448e84b30d19 0x1426a89191202 0x323c4d840cb8002 0x1e344f08cd3121a)) (q (w 0x1d423287570eaa 0x107c06588ab0bae 0x131448e88d9083a 0x24644808493091e) (w 0x1426b87f709aa 0x174467140cb8002 0x33dc4868c8f1212 0x15cc4768bb9060a))))) (q (q (q (q (w 0x1fdc06586af0afe 0x124c26b89011232 0x14248848f09aa 0x648e88d90002) (w 0xd42002c3010c7d 0x3d40ae40cb873e 0x3ec29a418f9076 0x12ce07b89c88927)) (q (w 0x144228fc2630bdd 0xf0c1c1453588ae 0x15fe27585148ae7 0x2a4a2f7c0fb02bd) (w 0x13d232fc6850262 0x19fc34746698a8a 0x1bae000891d0dd3 0x216a3a5c12d18d1))) (q (q (w 0x1d2c57481290a62 0x13e433884e5120a 0x2434000867f1106 0x23b418083fe8eab) (w 0x6fc20583a90e8e 0xf0c2d781610f3e 0x27941be823500a2 0x19fc211841f0ce2)) (q (w 0x1f4a1ffc001025a 0x1fdc26584650eb2 0x15f40b0806300f2 0x4b4480841d083e) (w 0x33c2205c5370002 0xea4205441d8ade 0x230c41d83ff09ea 0x3ec07e80f70836)))) (q (q (q (w 0x1a342e1875501d6 0x243445580010cfe 0x102e0f7815c87ff 0x17a458483ff1231) (w 0xffe48e86eb0bca 0x124a20dc6850705 0x139427c84f5083a 0x63c461441d9376)) (q (w 0xe7c1d1812903c6 0x1f44557816710b6 0x26c43c5879112de 0x1abc2e1891911da) (w 0x2424346868f0d56 0x2414000867f07fe 0x3f41af418f883a 0x63e0c7891c87ff))) (q (q (w 0x1076019803d02bd 0x1a14028805318e5 0x58402984928dd7 0x145c689857719ba) (w 0x19fc34684e50a2a 0x124e0008131123a 0x10e455787d71361 0x220c094888510b6)) (q (w 0x170c2498905031e 0x23b435589190d1e 0x433f868d0d5e 0x269455a4755923a) (w 0xe8c29b82591186 0x1a64486837f073e 0x1f445df83310d36 0x1e2c3c889e10f6e)))))) (q (q (q (q (q (w 0x24244d886750c06 0x108c2108883083e 0x1aac48c868f0b86 0x19fc34686af11da) (w 0x448e8755083a 0x14465c418f831e 0x25f40dd837902ba 0x153442d83c303c6)) (q (w 0x24341c7853119da 0x24643aa818f1612 0x1a3434786ab0b86 0x247433f8493120a) (w 0x3a41af418f8002 0x107c57d438f844a 0x1c14124441f8846 0x14542288c3e8843))) (q (q (w 0x18c2249c6810a26 0xc2c4d442db85b6 0x1d56341837a8a63 0x1d5e246852508d5) (w 0x1d6e1eb83db0ddd 0xd7a3b8c03f045d 0x10fa3e0c33d0206 0x195c1b5443f8b96)) (q (w 0x5400c87b28fef 0x5ea42dc827001e 0xe34150487f8722 0x253c0078c2c91b3) (w 0x94361875691db 0xd4434e83530d36 0x20f641e8352921b 0x13e243fc87f0371)))) (q (q (q (w 0x144a488c66501d6 0x2f0c10e49a98262 0x1c5436086ff023a 0x80406549b18e32) (w 0x28c443d40cb83fa 0x281633e8a929403 0x2aba065c6770195 0xe8c4174a4392de)) (q (w 0x2d2628e888695f7 0x186c4494bb79116 0x2efe08287629773 0x20bc09c80ff0ec5) (w 0x3240e481cf109e 0xff4521873e97a3 0x40c41783a317a2 0x2db41e18139109e))) (q (q (w 0x3245df813f1116 0x2edc09f8c249487 0x21ea521ca43144a 0x222a521ca4316ca) (w 0x2b8c443851d14ae 0x2a6407881050ec6 0x225c0fd8a5b14ba 0x2e3433f833d167e)) (q (w 0x2bec1fe4bb79486 0x2f9438687450206 0x2bee2e1888700ee 0x273c3b182bd16cd) (w 0x1fac1f480ed0542 0x73c0e9884f105e 0x225c0fd81bf0392 0x9c457d886e8ec7))))) (q (q (q (q (w 0xdfc1e187630d1e 0x2edc1ae8a6306b6 0x2e3433f8b3f067a 0x1abc43d42719486) (w 0x16ba138c9c304e2 0x1d8e10181ff0882 0x1a8c42783c31561 0x16ac3cd87df155e)) (q (w 0x290e10181ff0c36 0x180c5d68a611791 0x21bc44783010cea 0x29862e185e30bb6) (w 0x4c43ef8a551719 0x290c2d5888b0f36 0x227453088930c36 0x1a342e1887b0d56))) (q (q (w 0x80c0ff868f16ca 0x9c4406867f067a 0x2f244fa869884e3 0x145a4fac88f0c06) (w 0x7fc5f54a438262 0x4145094a5583fa 0x270609f89c095f7 0x2bea5b3c3031759)) (q (w 0x7141fe4bb7867a 0x13640fa80c2977f 0x9c613888a097a3 0x2eb25f5c6eb02c1) (w 0x7fc5014bf38602 0x1e6c2d54c258402 0x1d8c4434c2d8e66 0x19c41af4c3f8b86)))) (q (q (q (w 0x312661f8892988f 0x21ba52aca5510dd 0x287431f4bf397e6 0x177c530889c943b) (w 0x313639886a294c3 0x7fc5018c69879e 0x32de13888770402 0x1aac5308bb91139)) (q (w 0x19f465b89bb0d1e 0x223c33a89f49773 0x32de569887a93eb 0x31243484bb99772) (w 0x32e64f0868d0cf6 0x32942e18c871125 0x180c65c878b0b2a 0x32e610181fd0cea))) (q (q (w 0x46c3f582e9109d 0x2944387836d16ce 0x224c44387630f3e 0x7fc2f485db10de) (w 0x1abc44b81fb0402 0x2ee44458ceb0b86 0x223a0fdc27110ee 0x2ee444581fb1972)) (q (w 0x7dc20b41fb8d5e 0x1dc175880d0fd7 0x329c5f28bad0786 0x21bc3cf8a510e1e) (w 0x33ac2e185eb0ec6 0x227456588871126 0x9c443b86af03f6 0x21da0fdcbb91116))))))) (q (q (q (q (q (q (w 0x7ec43d8271184a 0x225e5308c48909f 0x186c530c9871125 0x1a8c34886ab113a) (w 0x1e6c3f18897079e 0x21ec427873314a2 0x222c138887703f6 0x3f40b141fb9772)) (q (w 0x1a3c33383fe84e3 0x80c0ff8b16909f 0x3192530ca61112f 0x2d9e3408b1789ca) (w 0x2f225d6c96f12b1 0x22825dcc88f0c06 0xea441741fb83f6 0x80406a80f706ae))) (q (q (w 0x7ec439867703fa 0x309625c845497cb 0x34044174c498b72 0x7f45f283510752) (w 0x19dc38b84dd13a2 0x80410181fb10e6 0x2f24301889c905f 0x170c2f485eb111e)) (q (w 0x2f260fd88730cee 0x329e0fd80cb10e5 0x7ec43986771771 0x20bc5a4880c9773) (w 0x2d264e88ca6905f 0x225e33d88971125 0x1edc29b84dd09ed 0x1e2c3678be513ea)))) (q (q (q (w 0x224c2ed8bb90f26 0x225c34788870ec6 0x21cc33b82030402 0x2284417879703f6) (w 0x1ab450088768403 0x30fc34786910cfe 0x80444e8acb1126 0x1cbc0fd887303fe)) (q (w 0x806450882f0f2e 0x221c3b18acb1125 0x225e450882f0f2e 0x2284417879714c1) (w 0x295244bc897113a 0x221c3b188930bc6 0x1c24100880d112e 0x806450882f0f2e))) (q (q (w 0x21dc5188ceb10f5 0x8042e1868f0cfe 0x7fc417872f1142 0x2a8a100c1fb10e6) (w 0x12c42c4476381aa 0x165c22f85ae8963 0x2784386879104d2 0x7f40ff87210e4e)) (q (w 0x7ec43986790406 0x223c44388930196 0x2e3c2e185e50bbe 0x222c0fd88730d56) (w 0x17ac5c940cb8402 0x80444580cb10de 0x1ab42f586908197 0x21ec35689ba83f7))))) (q (q (q (q (w 0x32e100888b0196 0x1c9c3c88bc917e5 0x22745a48709194e 0x222c65b85c30196) (w 0x222c33e868f0402 0x2040b140cb8402 0x7fe26c858683fb 0x126421d420183ea)) (q (w 0xbac1c984188407 0x20be375846e901b 0x2282437c6ed1579 0x63c40c40cb8196) (w 0x108e211858c831f 0x265a2c6c67b13f1 0x19ec65448198cfa 0x21de3428a5690e7))) (q (q (w 0x1d5a43dc6851381 0x17345d247578be6 0x1fe633c87f8910f 0x245a3f6c1c50fd9) (w 0x19d45f7488b8ba2 0x224e3428c72911f 0x2ad244bc01118f1 0x1214241489d81fa)) (q (w 0x22861858d0e8907 0x5a23e3c6790f8d 0x19d434d41698d06 0x265e2e48af8922f) (w 0x324a4e0c67517cd 0x198c2df49f596ca 0xd041c745bb8b76 0x16fe2e48ba6871f)))) (q (q (q (w 0x27024fcc4e9182d 0x19fc5a24485890a 0x85433c85969383 0x286440e4a018b16) (w 0x11c50d4a1995be 0xd441648387018e 0x28a41b6826706aa 0xccc528870f0d9e)) (q (w 0xd42164c0cb047a 0x1b3c1648267054e 0xa9e11e83330e1e 0xb2c16986d104cd) (w 0xb262df823d0b92 0x9c02380c70d81 0x25741aa859706da 0x1c2438389d10f1a))) (q (q (w 0xd9400083330cf2 0x8f42e482150b16 0x265415340278196 0xd9400083330d9e) (w 0x117c2458432808f 0x1e4c2cb85950046 0x1d340138269008e 0x17242d786790e32)) (q (w 0xccc164858b047a 0x32c2df85f5042a 0xa9e2718738804f 0xb263b0873b0865) (w 0xa9c3a744338916 0x165422f848b0866 0x19e402387930b2e 0x17d460883650002)))))) (q (q (q (q (q (w 0x16bc13480430b7e 0x32c2c5823d0b92 0x11e10d83548087 0x19611f806504d1) (w 0x199c58d8c9f07fd 0xa9e07e868d0cca 0x165a219c5eb1721 0x117e33c835519ae)) (q (w 0xda2245c5e90501 0x16aa1c4c3870712 0x166c21d44e3944e 0x13c21446d1807e) (w 0x19c40b1815d15e6 0x1cee22085a88e73 0x24fc5fb474d8b16 0x2d74610836c8e9f))) (q (q (w 0x286e0828c30932b 0x2d3c2014a2789ee 0x46419d836c94ab 0x2986152821e94af) (w 0x57255ac0f918dd 0x58a57cc12501d2 0x643dd4b4583ee 0x2d264018015001e)) (q (w 0x1f1a258c4b10b09 0x30bc1fd47c78f1a 0x23625c8c3cf0666 0x6540cb82e30582) (w 0x47a0cbc1bb135e 0x47e1b58369008a 0x2366078890f13f1 0x243e02d805f0a25)))) (q (q (q (w 0x26be02780530a25 0xdba5d2caab0d4d 0x1a825d3c3dd0236 0x79c0dc4bb98a9e) (w 0x153c2aa86ee9793 0x1d1c1fd4be58196 0x13440074be78faa 0x32c0504bef89ae)) (q (w 0x62e065818a8143 0x2b9a575c0cb15d5 0x32c43c4ae78196 0x2e8e0658ba290f3) (w 0x1a35ac0cb0d69 0x32c35c40078196 0x1b0e06586c28d73 0x1b0235dc0cb0d75))) (q (q (w 0x32c38c46c18196 0x29a60658a688e33 0x1c5238dc0cb0e35 0x32c35f47158196) (w 0x1b2e06586ca8d7f 0x1bba146c0cb0519 0x32c18446ef8196 0x45606581148613)) (q (w 0x20f23adc0cb0eb5 0x32c486483d8196 0x32e06589b0921b 0x1ba24d8c3d51a09) (w 0x18944a44bf38bd2 0x110c2d74bf78c42 0x29605281aa9823 0x305e49782151161))))) (q (q (q (q (w 0x1f8a325c6330c95 0x1b043804c05980a 0x20c0b0421d843a 0x1c5438282448e03) (w 0x30be361846a848b 0x16aa570c3b115c1 0x27841b68c318cb6 0x31345144c3f94a2)) (q (w 0x90431383db189b 0x1a1409b851498df 0x8541aa4c7389da 0x20a45b8881c98f3) (w 0x4bc4d7815a96e3 0x1994098837c9927 0x1df429e4c9f8ce2 0x115c28947118e22))) (q (q (w 0x9410e477d8926 0x18ea10ec35106a6 0x92c5174ca78946 0x28be33f837906fa) (w 0x255a654c0f91671 0x45c1b54cb79346 0x102467f4cb98666 0x32f612d85c09977)) (q (w 0x9b265dccbb12a5 0x32046654cc1842a 0x17c2db4cc381fa 0x114467c4ccb8b72) (w 0x338e098837e99a7 0x101620284071985 0x330e09180eb02b9 0x33b60b080c902c5)))) (q (q (q (w 0x28a4396c72d04d5 0x18c13e88b9047a 0xfc2679c5c305d6 0x584676875d024e) (w 0xa7c14d836519e6 0x32ec4a384070786 0x254c348840511a2 0x4b43ae4cf78812)) (q (w 0x270c4734cf98246 0x10244a98cf71a0b 0xddc346895299ef 0x101c67b8a8d0812) (w 0x341e07d816286ef 0x1a444a94cf399e6 0xddc4738cf31a1f 0x102420383c319ee))) (q (q (w 0x10144688cbb128e 0x101611e8a2886ef 0x258a203c23d14cd 0x186c4f44a6792de) (w 0x14744dd87a89977 0x11f423c84731252 0x11e423e837710b6 0xdde204895308e6)) (q (w 0x1a42204cab91251 0x33de3568cf38bca 0xd1c3394d1192a6 0x3f407d84f119f2) (w 0x209c0b18ced02c2 0x168c4a984090d0e 0x9ac10680630b3e 0x17e414f85ff04ce)))))))) (q (q (q (q (q (q (q (w 0x22e44a785cd0bfa 0x13c635789528813 0x33c429ac4e50a69 0x304c2d84cf98cfa) (w 0x344e30486ee9827 0x24a42208aeb1a09 0x17c417589bb126a 0x254c27888b91226)) (q (w 0x344649f8d11129e 0x27841a9865b0e75 0x97c1bd4d158d9e 0x3ac092815c9a2f) (w 0xf5c15780269a37 0x2744199840506a2 0x165438389e112ba 0x162c10a87090f1a))) (q (q (w 0x325c1be40278b92 0x2b4c3d44c9786f6 0x254c239847908fa 0x1ab43d7894e9a3b) (w 0x2db419e8d169a3f 0xa9c3484d178cfe 0x239c11e8d1f054f 0xa6c1bb85a71a2e)) (q (w 0x347e1758d111172 0x24a422080771415 0x11e42398d1f10b6 0x345c4738d1d08fa) (w 0x22e414d83770b4e 0xdde4a98d1105d6 0x254a68ec0fb1689 0x9c1334d1f96ca)))) (q (q (q (w 0x347c473823d1a43 0xddc4688679042a 0x22e468885c905d6 0xaac1c3871a86ef) (w 0x16540b3843f08d6 0x257c4f08525085e 0x1eac62d82cd0f1a 0x1ebc65d86030f5a)) (q (w 0x2b0431f858b0cea 0x170c2f484cb0e9e 0x11e423986911252 0x186c48985f108fa) (w 0xc8c5a482eb12a6 0x253c239847d08f2 0xdde2788377064a 0x8d410a8a4f0ea9))) (q (q (w 0x16221c3c26b04da 0x1c4135447383f2 0x1d56106859e89e3 0x1dc62cf87710b39) (w 0x254c527c67b1589 0x2bba1bbc377128e 0x178c2c64aef80b6 0x2d264a985fd0bf6)) (q (w 0x2d2419685df0b19 0xa6c2fd829512a6 0x167a2c6c3770bfa 0xa7c14d893f1332) (w 0x32c24ccc5fd0bf2 0x7242004b4989ca 0x279428a4d1187aa 0x348e286836e9a3f))))) (q (q (q (q (w 0xabe15582af0b29 0xde25eac54717a9 0x26441fd4d25827a 0x32ee2e28cba9323) (w 0xefa693c6ab129e 0x9dc0b1835d0322 0xa5442780fd1302 0x199c3328377053e)) (q (w 0x155448641918d1e 0x244c2f886771336 0x25bc4e8895f0666 0x1cfc3a08119023a) (w 0x23441cf83fb1722 0x24d447383cf0322 0x23ec1758b930dd2 0x3d41df419186ee))) (q (q (w 0x349a427c35b06be 0x1a4437488e7079e 0xddc47d82eb1332 0x34a62c6894712a6) (w 0xbac08b839f1721 0x209a695c37711f6 0x19f449a8d2b0322 0x234437488e70d1e)) (q (w 0xcb2694c9531a52 0xddc14d8295198a 0x85433c8d209a5b 0x2e8a690c5c9047a) (w 0x34b2697c335066e 0x2122694c9531a52 0x1bfc38a4d2d81ea 0xda65f083688dff)))) (q (q (q (w 0x2f860b080790eb9 0x29440fa86bd02c1 0x18c03b879f104e 0x8f41e78a0b16ba) (w 0x23ec17589c311ce 0x24fc322832b1172 0xcb449484410bca 0x34a414d8377052a)) (q (w 0x1a32195c58d128e 0xa6c14a832d0c8a 0xcac49a867d1a52 0xbac65d432b86ee) (w 0x17ac4a785e9127e 0x16344a38d290656 0x21a469288e68d7b 0x34961e183d5079e))) (q (q (w 0x1af61bb88fb0d7a 0x27843d586030c79 0x24a42e182eb0e76 0x186c2f4893f0b16) (w 0x34a419585eb129e 0x146a195c58d128e 0x24d24f2c13d13ca 0xd6a195c32b0d7a)) (q (w 0x1dc13646bd8cce 0x347e3428d1e9a53 0x348a195c32b12a5 0x17c43b4d2394a2) (w 0x33f2698c25f04ba 0x17c22b4cfd80be 0x34d630f86ee9a67 0x163414d86e904c1)))))) (q (q (q (q (q (w 0x34de195827312a6 0x349c19582731a1d 0xddc47d82eb079e 0x239c139899912a6) (w 0x251c1958d3704a2 0x9cc0c84d0f8b1a 0x2e420c8c9530656 0x34ac49a4d27822e)) (q (w 0x1a3c374867d11ce 0x2344195827312a6 0x6460c888271a1e 0xa5419686450dd1) (w 0x1634195829b04ba 0x1a341bb819112a6 0xa6c0c8825d0cfe 0x6464a9858d0656))) (q (q (w 0x9762fe85f90b3d 0xa02139c3011171 0x31c10e432b841a 0x10141a9836b06ef) (w 0x5b40b382430666 0x294433b839f1462 0x1f6c4af87e30d9e 0x9ca2c6c3cf12c6)) (q (w 0x9ce0b383fb1332 0xe4c1d18d2d06b9 0x239c2c688d10cce 0x253c33d89470cfe) (w 0x1a4467588fb0d56 0x163446882731226 0x1f8c3ed874712be 0x251c47383cf12c6)))) (q (q (q (w 0x23ec489867b0cfe 0x1a44355894f19d6 0xcac2ca42738d1e 0x171465d83011172) (w 0x64433a858b0c06 0xcae4b187db0f1a 0x234445c822504b9 0xcac2c6823d127e)) (q (w 0x1f8c528836f046a 0x45c355894f12c6 0x251c4738935079e 0x1a3c33d867f0cfa) (w 0x33ac47d86911226 0x33e212ec273104e 0x1e3c61e42738a9a 0x1f243e787d113c2))) (q (q (w 0xf0c4b1432b8b16 0x30f622082ce9333 0x343e3c5896f1331 0x209a695ca670f15) (w 0x234428e842d1636 0x1c3c3ac8a7d08ca 0x16bc03a879f0f3a 0x131426c823d1006)) (q (w 0x17ac32684411172 0x17e42fd894f1252 0x162c12e85c30322 0xa94263875a88cb) (w 0x18ec31e89631772 0x1eac3ef842f194a 0x1e5c4f0879b0f1a 0x180c30d89290e9a))))) (q (q (q (q (w 0x239c49a858b08ca 0x1a1c33f867d128e 0x19d456286650cf6 0x9742e189130be2) (w 0x258c0f28a3688cb 0x1e6c18187df1006 0xdc42d88aeb10d2 0x24d430d823d0882)) (q (w 0x1a3433f867d11ce 0x170c0c889130be2 0x17944a785e91172 0x24fc49485db128e) (w 0x796357825d08ca 0x59c31e83f512c5 0x1e6c4af87ab0fbe 0x186c301879713c2))) (q (q (w 0x11964da873a87eb 0x18ea343c2351a49 0x1e343d8859308b6 0x34944b187db0fbe) (w 0x1d345a08935046a 0x19d430183f5059e 0x24a44a7858b0c36 0x17a42f58947127e)) (q (w 0x9742e188b90bc6 0x34123acc1e511f6 0x200c03a82ff1416 0x23ec49a844109b2) (w 0x251c494875903ca 0x9742f2893f0bbe 0x17e44a785fb0c9a 0x23420c8c9bb0322)))) (q (q (q (w 0xa541c9839f1832 0x1d6413181e511f6 0x1e7607b815c8bf7 0x6464a786ab0321) (w 0x22e64738d1711a1 0xe7c201899d1579 0xf3c4738d1711a2 0xa6c30d89d50786)) (q (w 0x79447d81910602 0x253e4a3875904c6 0x291444383c31171 0xa6c4a383f51976) (w 0xc04131825d0b86 0x1d640f288fb0322 0xfec1e183869173 0x59c3ea87470e1e))) (q (q (w 0xc0412e85c30bf6 0x1d640f288fb0322 0x5341b54387927e 0xcc43a38a510802) (w 0x13944cd86730fc6 0xe1c49a88e7079e 0x251c49480770a3a 0x170c2fe85ff1536)) (q (w 0x79447d830104ba 0x64449f86030eb2 0x26d628e8928829b 0x151c27c83bf17e1) (w 0x1d741a38bbd020a 0x28146788673019e 0x24a403b838709ca 0x17f414f85ff052a))))))) (q (q (q (q (q (q (w 0x24d42a6875903ca 0x1eba0a6c14d136a 0x5344a38cbb0d0e 0x64418089b5126a) (w 0x24fc3ac81e511f6 0x282c2828996829b 0x24d40a8861b079e 0x19f445c894711ce)) (q (w 0x24fc0a6867b0cfe 0x79447d81910602 0x724434414d8eb2 0x33e4692856313da) (w 0x24a428e89351a62 0xa6c0a685db128e 0x644180825d08f2 0x1d6413181e511f6))) (q (q (w 0x234407a8b9e829b 0xe4c1cf85371092 0xfec34c81bf030e 0x1f6c3a3895f0802) (w 0x19d41e7899b0fc6 0x6fc1384151927e 0x231452a806311a2 0x64418085fb070e)) (q (w 0x24fc3ac81e511f6 0x1d72138c14d104e 0x32040b1873918ce 0xa5644d80fd13f2) (w 0x32ec19583f702cd 0xa6e4a388b90c36 0x4c4031897d1381 0x23440a68827070e)))) (q (q (q (w 0x644131893f195a 0xd1e0f288fb0eb2 0x78c0958a8d0925 0xfde2648640870f) (w 0xe541d087b10dde 0x17c42008a550e8a 0x1d72282c6031226 0x200c07a8ab51926)) (q (w 0x7140e58af91092 0x21a42a98505037e 0x15343118621070e 0x239c1e7815113d2) (w 0x170c44d8929068e 0x534413830104ba 0x24fc65688d10c06 0x23ec3ac819104c6))) (q (q (w 0x188c282434783ca 0x27a42a78555037e 0x239c1e78151052a 0xd1c494893504e2) (w 0x180c180825d0b86 0x5344138cad11a2 0x1d640c88263127e 0x180c14d81e511f6)) (q (w 0x9742e1893f0cea 0x79447d81910602 0x8f420441518eb2 0x1bac3ae427184c6) (w 0x4c444b8161151a 0x1f8c387827111ce 0x18d44a78abd037e 0x79447d81910602))))) (q (q (q (q (w 0x9742ed89470eb2 0x53441381510d1a 0x5442ed847904e6 0x4245f0427184ba) (w 0x19642d1850f0872 0x200c136873b041a 0x118c387876d0f32 0x6fc3f187dd0996)) (q (w 0x17e44a78abd1582 0x17f42e18a850c36 0x24a42208aeb11ce 0x251c0f288fb0602) (w 0x9c449a825d0bb6 0x6443ac814d104e 0x17fc0a885f11226 0x5ec02681b884e7))) (q (q (w 0x57454680f70eba 0x21a40f1812912fa 0x2a14139854d0aae 0x24d42208aeb11ce) (w 0x11f414f85ff04e2 0xc0448985fd0be2 0x1d640f288fb0322 0x176c4a3814d104e)) (q (w 0x53612e81511252 0x239c49a844115d5 0x24a40a6867f0cfa 0x17c40a885db128e) (w 0x644180825d1226 0x5363ac81e511f6 0x54610a867906a1 0x258a0bdc3cf1871)))) (q (q (q (w 0x2f9c0b341918e62 0x9764ce83fa83cb 0x16422b427192c6 0x9ce08a871480b3) (w 0x2a8214ac33506a1 0x1afc3d0429b8a8e 0xd140998a88853f 0xf24351434789d2)) (q (w 0x128c310863e8813 0x1c5411d86ba88c7 0x11f618083fa88f3 0x1a6a282c5250d31) (w 0xbf41fd45f1872e 0xcd436945f98742 0xf4c1e487188bf7 0x17fe01984fc8bfb))) (q (q (w 0x254a343c1011505 0x1364326414d829a 0xb3416985aa8e73 0x28a4132835085a7) (w 0x1d1c52886cf07f6 0x47c00386da8eb3 0x47e0f6879c800f 0x1a6a36dc345150d)) (q (w 0xb1c124475d8c1a 0x9b2124c26904da 0xf3c35147a180e2 0x9a4530826a9007) (w 0xe6c10c834e904f 0x1d761d0875c9093 0x1c62132c2651681 0x9642de48698672)))))) (q (q (q (q (q (w 0xf8c10382a09137 0x5341be837f07be 0x234600f8bf49173 0x18ea381c7030491) (w 0xd3a254c4a10952 0x9b21cdc20f0736 0x83c4b048e78552 0x18247dc2150666)) (q (w 0x108c3db4061814e 0xbe417787148847 0xa561cb829485df 0xf1e1e383d10e29) (w 0x244e104820706f5 0xe9610783a5069d 0x16c2494c3370d85 0x186c2114935847a))) (q (q (w 0x16762ec859c8847 0x167249fc119175d 0x534150459d8b1e 0x1f160a687c48543) (w 0x28821f0c14d07c1 0x5343df4947829a 0x253e0a68a0c8f7f 0x1b124a9c14d148d)) (q (w 0x53432446c5829a 0x25860a68a5c8c93 0x296a15fc14d057d 0x5341d84997829a) (w 0xae60a682b88763 0x2b0a4dac14d15f9 0x53459349e9829a 0x273e0a689ce9417)))) (q (q (q (w 0x2daa506c14d1619 0x5345b04a21829a 0x29160a68aba946f 0x2c42007c14d001d) (w 0x5341884a47829a 0x560a680148623 0x307a00cc14d0031 0x53460e4a55829a)) (q (w 0x29760a68c4294b7 0xc7a174c14d05d1 0x53462a431f829a 0x28d60a68a3494c3) (w 0x2fba298c14d0a61 0x5340cb4a85829a 0x28be0a68a2e832f 0x202a0a6c14d15c1))) (q (q (w 0x282a543c1f703d2 0x3c3dc4a0b8d62 0x2aee09c83789513 0xeb2561c3010c81) (w 0x186c00243ad8d7e 0x6400a87a695c3 0x7e40ff4af9801e 0x7cc0f4882c83ff)) (q (w 0x2a2600a8a8895fb 0x22844cb4b0d8032 0x643b34b11844a 0xf7c2984b27801e) (w 0x16525b0c4190826 0x21fc0de4b6b8b16 0xfea5d7c1270166 0x8761a8821d054a))))) (q (q (q (q (w 0x1f9a5f0c3a31065 0x8141af4be783a6 0x162c2cb4bef8412 0x3076041816297eb) (w 0x215a2ccc6030b31 0x7bc41c4c1f83d2 0xfa41504c4383ee 0x5400d43e987d6)) (q (w 0x1eca62ac00f0032 0x319e40480ed01fe 0x324e0f781f50fcd 0xa82593c015164d) (w 0xb3412343df87be 0xb3606487b8848f 0xf7a55dc2511575 0x188c35143df87c6))) (q (q (w 0x274e1f589d29a0b 0x345e2af85651619 0xa8251ac6b11469 0xfea0b8c3e902e2) (w 0x188c31e4bdb97b6 0x94c2d589449a4b 0x34b62fb85f5046a 0x2d844da830b0761)) (q (w 0x4a40f1815c936b 0x814512887496c3 0x253e094894e9a63 0x34de09c8133123d) (w 0x31262f18c490b79 0x6a572cae50b71 0x22e451b4d398266 0x26d245cc33d14ca)))) (q (q (q (w 0x10ca4dac1f30d5e 0x1bb42d84d3b8d56 0x2f9269ec61b12c6 0x49c48f4d3f8672) (w 0x18b42dc4d418242 0x350e2a088808c5b 0x351626884d71101 0x22026a3c4d90b11)) (q (w 0x1f448f4d498aca 0x1ee03d8bc49a97 0x1e225e2c2d70379 0x49c4be4d4d8242) (w 0x17ac6624d4f80fa 0x167c24b86149aa3 0x1f226aac5a11aa7 0x35661e78d5794ce))) (q (q (w 0xdaa6adc7470f69 0x19ec36a4d5d8e5e 0x357e152863c8dab 0xb0c24b85330c29) (w 0xd8c2d0859f0cce 0x8942f48b2106be 0xcfc11082a08a67 0x35864b0835d06c6)) (q (w 0x16aa03dc31900f5 0x344a6b1c61f0482 0x4843dc4d138c0e 0x15042a480189acb) (w 0x35a616886a29acf 0x2a226a1c5491a85 0x2f6a544c5411ace 0x4843c24bdb87a6)))))))))) (q (q (q (q (q (w 0x34961798d249ad7 0x35b63a386cf0439 0x1682517c3e9145d 0x49c6a64d6f8cc6) (w 0x35c66518b409a9b 0x109a6b9c20d1949 0x17a43474ae395c6 0xa7e14f860e9aeb)) (q (w 0x16226bbc4cf1101 0x1e5c5ae4d7989aa 0x35f62f186909af7 0x25226bfc1730329) (w 0xa026c0c5eb0bc6 0x31226c1c205040e 0x17a43484c498cf6 0x19be33785c09b0b))) (q (q (w 0xa826c3c96f1579 0x2732186c319061a 0x49c3bd431987aa 0x29440d34d898242) (w 0xf4c17e82449b17 0x27840214d8d8792 0x23ee10988fa9b1f 0xfb26c8c2eb04ce)) (q (w 0x364e31784bd0982 0x36562ef85e51275 0x365e47085e511d1 0x1e4c3c5870f1b1d) (w 0xccc2c582150b2a 0x30966128c349b1f 0x924136870505dd 0xbbe1d288788493)))) (q (q (q (w 0x2d5c35243a58d9e 0x7a44294b578662 0x366e31186ee9b33 0x250a6cec11b10d9) (w 0x17444aa4d9f8baa 0x16c2de4da19286 0x36963f18abc9b47 0x25ea6d3cae50b79)) (q (w 0x25ee0de81b70abe 0x195c3298c2d06d9 0x3c00a87bc985b 0x15946634da98032) (w 0x26364c68404998f 0x1e446d5c5c916d5 0x36be1e78c069b5b 0x1a9435083c915cd))) (q (q (w 0x36ce094815a9b63 0x3292646c5d91919 0x15942c0495b92b6 0x2f416c832c9b6b) (w 0xfa43df42d9818a 0x36e609481609b6f 0x16226ddc3d510ad 0x11944a24dbd83de)) (q (w 0x11962fa85f71756 0xf341e88421078d 0xf4630e8d34878f 0x9aa210c20f06a1) (w 0x26441a9406980d2 0x247a5d5c333079e 0xcf46544d3580f2 0x35360948d4c9953))))) (q (q (w 0xa6a500c5c91401 0x19e4023429b83ba 0xfd62e283f4808f 0x2a524f2c68513c9) (w 0x19d42cc4a958cee 0x28d60f98a348b33 0x3582629c67718a5 0x158c1c34d6197de)) (w 0x70f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,999913480244158621),(2,111225344864159681416273961),(3,421964425521710937570674693505602948218884),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(19,89767022214937607485693993),(21,128450877253388956818538501),(27,125355601207437),(33,59488956659663841706005026728650768388),(35,11363649242107861958661),(37,129659876868988179732037639),(44,126457663250575),(48,59847953106111429574983815),(50,89464348038143194538647559),(52,89464347903039054343880711),(61,52292277418492987725455495),(76,4462669916623847844076646281920645),(80,389300641935207681905832873525591345864708),(82,389327891109150983242244042177918917541894),(90,113260906021007),(101,28317776298909169624835092882556359134184931999748),(134,1396149973036507155),(138,14647012062339038109700),(143,106113409425558),(166,9445602257236074447005),(168,11363649245956354228265),(172,5903665252851260727429),(179,208914793406524),(180,70428452356703584127434902),(181,227808473500909905792534290452),(182,1711431637659033645),(184,4503148070659668846165739286274198),(187,1387141674270367764),(189,257522660409538627833044402184),(190,544759509646406076895413289100),(197,3166850113202627131669033295454382120826470417),(199,548888),(200,170981642264638),(203,36890539414285154468593473806165786772),(210,5760439563852157033776580529463316),(211,1396151622304178198),(212,11437373174605322559513),(215,62871189992352237745176712),(216,15532302638996890222600),(242,4169419059959012229168),(253,136905372475561),(254,761196308224704645),(255,1153054010657742993),(256,1153054010657415313),(257,125357547167876),(270,29233467219286267020100236437038163127508077264902),(271,10773348927599370608644),(276,99517413433477),(279,810742502202318980),(280,1026915284316102788),(281,1026919682631049348),(290,262460819745340580137078677510),(291,10847144917140509089798),(292,402913099930024543022337191212044221743110),(298,1040435979809603759),(301,819750800968704134),(302,1724914395572043824),(303,1035923583082487942),(304,1035927981531652230),(306,886398317425758372751909134373),(312,4169428067158266970160),(313,2150098843603716468584700197396484),(326,1806001728584532012),(330,1387172460864380964),(333,118211459932317),(335,277331515939669825596911108140),(336,102266259734690),(339,1153058405952585881),(343,107598678058756990325727277),(345,126034501461787381667758092),(346,1026918033095172228),(348,77380144857964065150599372),(351,8855482116403384385732),(356,262470492037476336092465086468),(357,13208337187768912715823),(358,6641507992001781465140),(359,1612350795918647366),(361,13208337187768711503919),(364,4868293345967529398097962876371080),(365,131957436039345),(372,9445602259984048185489),(375,419247152002633912475140212972383449022470),(388,277330607695589446404865884176),(390,837766848812695697),(392,869296994543485073),(396,14093821435703147896863),(398,1396146124611641369),(399,1085473625552068770),(405,7727885295236613814003110897295401),(407,8855301951524280041616),(419,100615985537171),(423,1387141674136010772),(428,756688860037414952),(436,886458763716739087169086742566),(440,34155991790799199838453791),(443,3434472668208656014157661867579379355255742470),(444,104465886920854),(448,1107989974220185750),(451,1040449722295509145),(452,1396149423549374502),(453,15975159623998677336090),(455,1031423831812808851),(461,11363487112520941248532),(466,589388335463103144206827516688267554750470),(470,262462633392378466706752110620),(472,869298643609600157),(476,13208377720715449253926),(477,1031424932129906845),(483,262474118335261271873208705030),(485,11437445232199360462895),(488,2292187139941694766759676633104428),(495,869299743725289634),(496,869299742987010207),(499,869282149525799048),(500,860288145685758111),(502,549703412597448901392638066830),(506,1616854395546017857),(507,111225344855152481960271920),(508,10957658747848140128288),(511,99517749035161),(514,11437445230550093045801),(515,93695551328666361425813529),(516,210014103412795),(517,86321931665556),(522,9445602263833278414911),(525,7932955736241568268438),(526,108312164221061),(527,1612350795985772611),(528,93091568025196665124528169),(529,1022660578237658777501437673522),(530,887298196832829572),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(535,13134550210374361784393),(537,1153058409979240617),(541,125358017388676),(543,13208377720165357969481),(548,12027664488512367419431),(553,126458200178887),(554,117661570228358),(555,126457663250566),(556,126458200121478),(559,257522057164172478927826354196),(561,13577312602189103489072),(562,69517404073944176476626992),(563,1108007568822427783),(564,111225344864159680946511889),(565,15053020595190753755202),(567,923326993851793540),(569,1153042464846127249),(570,932334193106534532),(572,17613609726801645310645872814238875652),(573,986377388634980484),(574,11806425149670295044137),(575,119860593524899),(577,468429893161066573),(578,208913987936333),(581,9187509969790390550692),(585,8523395679379461947524),(590,1067447680156934276),(594,13208337187768711651407),(596,13577312604388730724423),(598,128452427041132916653998094),(600,140752254001312),(601,120960708747417),(602,67103094659984316997820566),(624,19275712700806748665472476677243322387),(625,886458763938104537795170590758),(632,89464347790445215167488017),(642,1711431637323735131),(649,122060220711062),(652,3121521),(655,1117020816129425449),(659,15385007946422381330458),(664,869296994543542434),(665,1121522213444722836),(666,9076834034239615385734),(680,34155954856778656981172262),(691,9150553446643297149060),(697,9076622340864584368191),(703,1108007568822427798),(710,4169428067708224069685),(716,13134590744420476813348),(718,1085497268072390852),(733,1071984270166769830),(735,13208364209366676987945),(759,84122706968709),(760,1711431637323440181),(764,1441214007528112173),(765,15384863813639971708954),(766,1819512527936544812),(767,120956212289669),(775,13429734148748914294828),(778,131957301805228),(779,130307430383788),(788,15053047628335000698926),(790,74357830281905344559308966),(792,131957436039342),(793,131407076245678),(795,131957301805245),(804,77380144857964065150337196),(805,596758434119235748101247860910),(807,131956697047112),(815,122060220588185),(820,14094540996),(821,138003609215111),(823,9076870067983295602854),(835,125908846616709),(837,1153058410315260133),(842,16846110906),(858,1751936540138848260),(859,1396146123605008409),(860,1769950938648330244),(861,1787965337157812228),(862,135802303979684),(863,1751958533056086060),(864,1823994134176776196),(865,1842008532686258180),(866,77682671420237203461447816),(867,229255959904316),(868,23019110462),(869,1769972931565568044),(870,3514653),(871,3547445),(872,128106796458149),(873,15384863813639971684378),(874,16711999657),(875,3318031),(877,63475357754257671850197139),(880,3449113),(881,10367538570177045381128),(882,3514649),(883,3547417),(884,16712007863),(885,968374535467376775),(886,3137895),(887,262470492037476332793191841836),(888,3547421),(889,3383583),(891,3514655),(892,3547423),(895,1319612968828518444),(896,761196308224721041),(897,7951437456570546440298380358909958),(898,3252519),(901,3449129),(902,3481897),(903,3547433),(904,32039965719552235623956508),(905,14942340130748496445506),(906,1783483730447679532),(907,1878064822865248306),(908,1819512527466643500),(909,1842030525603495980),(910,1896079221374730290),(913,2531625),(914,169882331873340),(917,115154169283443240294711316),(918,11474343214599618478088),(920,3137847),(923,33249297426094277888819238),(924,9445818464107209556113),(925,108202919607636519910301769),(926,68916889231285583149793437),(931,3547457),(932,3252551),(933,9076622340863711936647),(934,108202919607636520111628361),(935,1026940575633997924),(936,3318087),(937,3318105),(938,1062977070778040357),(939,15053034108739421585474),(940,8782570580117619737042018246213673),(941,262470492037476332793527459884),(942,1711431636853727277),(943,12950091770787864870978),(944,14610298737421724516418),(945,14764515349),(946,80273342496875),(947,756685010740740136),(949,3383639),(950,3449175),(952,71335183677961894102401192),(954,1026900988382969956),(955,729663412976517192),(956,140751448309855),(957,864771401797632064),(958,67103316016394208050987140),(961,11806208974137992675345),(962,1080944183911415920),(963,963850593599782998),(964,819735405523927094),(966,3416421),(967,3449189),(968,3481957),(970,2941225),(972,3449191),(973,3481959),(974,87971467567254),(976,89464347790445215033270289),(978,2271904730338006202848682145497134),(979,1035908187637710950),(980,981902380337037398),(983,508963389520085030),(984,3481969),(985,684627416702812184),(987,1860050424355766322),(988,810728206269186100),(989,657604719426961424),(990,80273342496840),(991,1040435979809554582),(992,100617461989533),(993,6752192951792697843736),(994,4422080338314117699579800034803847),(995,1032535084037082625523725967380),(997,508943595894923317),(998,7084373967159050666048),(1001,235301662851125),(1003,3137893),(1004,1031448572636463213),(1013,1153027620231053465),(1014,26296534901074886576562205),(1019,1396180210076278806),(1020,107598382910851808959569961),(1025,210014103412791),(1030,1153027618216845361),(1036,1121514518809403542),(1037,126034354072493372836585513),(1043,6004316231099598000573751083728900),(1047,532376181093206766191595561092),(1054,419247152002633912475140212974032112369668),(1060,11363649248705133256724),(1063,58035302345547020972097689),(1069,981897982155882520),(1070,711649014467035166),(1076,14905446623357811671084),(1079,197369921331294),(1081,9224493560170953719986),(1083,118210789040263),(1084,419247152002633912475140212974033521770502),(1085,968374537145360519),(1086,8412530547011919970441),(1087,4503234731599910820776388678795406),(1088,136354073264332),(1090,7268841412844082880644),(1091,13208377720165559099433),(1093,13577312600538359537681),(1095,208913987674157),(1097,968382783818088601),(1099,1121522765482082451),(1101,74357498236005667501957255),(1102,8117382633035467374724),(1104,77379812613877415105822880),(1110,1116993323170717828),(1116,9076622342513583374484),(1122,508962287257034793),(1128,10920940888539839766533),(1132,12148088979),(1133,11437373174605322534943),(1139,89464532510089730620424200),(1142,1080983771162443888),(1143,8560329705973257527465),(1149,51509734935509093791522631834990166022),(1153,47832447229983),(1155,34155881038259569813610525),(1157,1396163716932083743),(1158,4237560834872821102610224536434885754731249670),(1159,122060220457095),(1160,135802840621203),(1161,135252682399907),(1162,756688860038086696),(1163,208914457862204),(1165,1035926876180766772),(1167,136349240836228),(1172,15089733919010300411908),(1178,108202919607636518030991401),(1183,1396163717401862163),(1187,8855482116403384385669),(1191,74355690229871275607793812),(1193,9445602257235269116061),(1195,11806208974138932191261),(1196,210013029589023),(1197,2353039321721917269673224792571940),(1198,3383607),(1199,3416445),(1200,851279847053607069),(1201,210014305050686),(1202,1080990366486618164),(1203,9150274186628532019249),(1204,1004414879169675294),(1205,1396149973036736534),(1206,11437373172956055117855),(1207,3383679),(1208,3137917),(1209,4280059004099251109919),(1210,689133764974657566),(1211,35063018228440244043874384),(1212,93091568025196665124397081),(1213,470472529889346915496453390478),(1214,87421443293320),(1215,13208364209916567396422),(1216,120960373399705),(1217,136350246895646),(1218,3121473),(1219,16712007911),(1220,21542715454),(1221,689133215487098910),(1222,11400551742402673942569),(1223,1049444273005002792),(1224,1391648023146627120),(1225,968378385771675798),(1226,255046176679795867854066466838),(1227,869298644079460514),(1228,210019539624039),(1229,210013029670967),(1230,3137857),(1231,391848904930623519),(1232,4169459613248996737062),(1233,2629943),(1234,84122639171612),(1235,135802303979668),(1236,999917328065290393),(1237,1441187618577842208),(1238,9445818439364976648352),(1239,122060220211335),(1240,1441187618913247257),(1241,14130714927699797540944),(1242,9187347844052095877277),(1243,819739254820618292),(1244,136349710721076),(1245,17181909207),(1246,140754199167048),(1247,17180573768),(1248,616563055420211393316076634262),(1249,17181909175),(1250,103366241001619),(1251,12617949331),(1252,14765711508),(1253,11437373174605322559519),(1254,1720437186975481918),(1255,105015844151461),(1256,3416373),(1257,824254950418931862),(1258,4058707070319363227680),(1259,810736453880905780),(1260,963858841211682880),(1261,1108003719122149526),(1262,707149264204234888),(1263,118210788843670),(1264,3383655),(1265,2941285),(1266,8191322751510859006111),(1267,13171443699621292458022),(1268,77380144655277888233537695),(1269,232751467765222564116929134614),(1270,4169428067158266871840),(1271,968374537145335958),(1272,968374536138596406),(1273,19647332235249081842450464),(1274,75264044954682815027675271),(1275,4280058989255239958548),(1276,15302303891),(1277,4280058992004488945696),(1278,208922041884788),(1279,35062243262500773443289126),(1280,13134545706772720951337),(1281,1396151622304153638),(1282,136904097587350),(1283,2398346975799809458208),(1284,4280058992004623204384),(1285,8892199938873548357792),(1286,77380144655277889642840224),(1287,9076816018191838306482),(1288,170981843632188),(1289,815249400431542405),(1290,15532901661179784798246),(1291,423372453524684838),(1292,83572547723273),(1293,896315842521899142),(1294,10957874947021486030896),(1295,229255959773244),(1296,9445602257235940229279),(1297,11363716799950899028004),(1298,100617461989524),(1299,8117513257767505510534),(1300,1396149973036736550),(1301,62871706505693199774892168),(1302,98966516015165),(1303,75262384554053699334561942),(1304,1396151622304178214),(1305,107598124629397786098835497),(1306,1085473625350619293),(1307,74356022280282247196229780),(1308,1080989267109191734),(1309,287221736446443471758726299680),(1310,287221736446443471758726266900),(1311,176479401771068),(1312,486424497441079328),(1313,9076766473646994022553),(1314,77378373754332164943773841),(1315,77378373745326065200660625),(1316,1711431636249845829),(1317,1153054010657964239),(1318,103366375415972),(1319,16711999681),(1320,3547447),(1321,1950092727203282982),(1322,1026940575902449812),(1323,1396163716931960851),(1324,1080989261941514281),(1325,1026940575633998021),(1326,815249400767201437),(1327,75566055071195379098968221),(1328,7748560361895811629207),(1329,103366375415941),(1330,99517749108884),(1331,227056735281214),(1332,3189150858733424164177580376726053472253952017),(1333,1441187619047473181),(1334,176479401639996),(1335,11437274089914821238809),(1336,6715326459403781218327),(1337,1396146124611698710),(1338,14093623317),(1339,1044961022799282309),(1340,4280059004099116851231),(1341,3394493676527376711712),(1342,89464237222577360865640456),(1343,62870636653085369849487502),(1344,72845455256526777146785932),(1345,125908846542981),(1346,119860794368133),(1347,106113676853272),(1348,8154388734265127051316),(1349,62870046267194771252543621),(1350,87971199107205),(1351,66499000599473590939918484),(1352,208914793406556),(1353,135254830145686),(1354,208914793013293),(1355,864776894657568821),(1356,7084410011351044554900),(1357,4169450606599632306224),(1358,287228385538451353318900097044),(1359,19647332212727234408218646),(1360,990910129481449631),(1361,14765162565),(1362,990910129414660256),(1363,14430011540),(1364,1441187618107924505),(1365,14130714927699528908848),(1366,1441240395807178812),(1367,210012559908895),(1368,9187334333253817720985),(1369,950367834143244420),(1370,815239503753126021),(1371,89464347903039054343880729),(1372,89464679944432381115809817),(1373,855784545857036423),(1374,210014305050718),(1375,287236245253577481915726168081),(1376,4169459613798282952752),(1377,111225344855152482161532969),(1378,16712122561),(1379,136905708413160),(1380,136905708413159),(1381,16712081639),(1382,105565935476894),(1383,1121523316177813670),(1384,963857191877664901),(1385,16711868609),(1386,196270611071036),(1387,864796144500572316),(1388,1108003719927685318),(1389,135254628819142),(1390,1117010917370028164),(1391,79167588868105),(1392,111225344837137533896237097),(1393,74356280534697629862477956),(1394,609139043437913678974176051366),(1395,33551491928950896100589612),(1396,69521019978091384634785926),(1397,2292174759634017162358106211352617),(1398,12618018854463328534550),(1399,91819959591047),(1400,508963389520183334),(1401,815249399827603589),(1402,210012559826975),(1403,15643230826159879274527),(1404,1035947774888738918),(1405,99517749076101),(1406,106113676853276),(1407,13577312604388730921008),(1408,1153054010657857696),(1409,1153039716066787487),(1410,1153054010188095648),(1411,1153041915559805085),(1412,16711999717),(1413,140754200436967),(1414,981897982156111924),(1415,116011094679700),(1416,5192871331931180512407868379775136),(1417,103366240837765),(1418,1080981565830127687),(1419,135254359924889),(1420,9076843046387410083975),(1421,115461875736729),(1422,35063018219430844960473136),(1423,124807187701924),(1424,124806717800596),(1425,118210654806169),(1426,1153027618216861757),(1427,981897982156013608),(1428,1040432131183132807),(1429,9445818439364506919072),(1430,8855256897381701705751),(1431,108202919607636519171989542),(1432,67102393539577835217404049),(1433,864796144500588702),(1434,4280059004099452436511),(1435,864795044049420444),(1436,1031423832416747653),(1437,140752387833937),(1438,1108016912255041711),(1439,1107986125795221654),(1440,13208364209916567396390),(1441,1040435979809628310),(1442,106113140949128),(1443,963870386419851397),(1444,14765711493),(1445,100616455241791),(1446,1080943079768596521),(1447,176479200387132),(1448,1157546610537955464),(1449,14130498728526183006240),(1450,96718234826097955610812433),(1451,14094420458438885359667),(1452,111225344855152481691631633),(1453,66497856797758229383905413),(1454,13208332683068834390054),(1455,8855301943827497287845),(1456,100615985504404),(1457,8855121781692070961176),(1458,16711688375),(1459,127008022716569),(1460,16643711001),(1461,107598678076773038438522916),(1462,1121500773102297223),(1463,229255758520380),(1464,1080947483116970008),(1465,140752253616223),(1466,103915929854108),(1467,9076870068535266418886),(1468,115458654150789),(1469,135800424702085),(1470,1080969466973855761),(1471,8855301925678172479529),(1472,3210026235789811384351),(1473,819740898450972726),(1474,1035913683047817277),(1475,85766739337277),(1476,7896021713497137275014),(1477,210012559884319),(1478,1121500773102297238),(1479,140754200363223),(1480,2398346975800010866710),(1481,16712007895),(1482,202867479453756),(1483,34155991781784304673587217),(1484,55314555042511816999641128),(1485,6752319063033396625460),(1486,103366241173637),(1487,564567155771003225575670390932),(1488,229255422976092),(1489,2150190453584585897409895756611588),(1490,34156213156235533949059120),(1491,1396163716931960863),(1492,11806425149670160670752),(1493,35061247115800046077345812),(1494,227055459819551),(1495,4503234736435614099234905578946695),(1496,1117018059497611305),(1497,1396161518378606614),(1498,108202698242201285109932073),(1499,100617462030469),(1500,210014103625815),(1501,120960373399709),(1502,120960373399685),(1503,11806208975238779363357),(1504,981897982156210240),(1505,11437229051169969717255),(1506,67101913924231918769062030),(1507,210013029621791),(1508,8191070525740255682702),(1509,140754200355045),(1510,115758115495227372037423126),(1511,13134590744420611301444),(1512,8892123361184792559752),(1513,208914994782268),(1514,14429888669),(1515,15503909071),(1516,1117010915759415428),(1517,1720550983878541359),(1518,9076766473646994022559),(1519,13134604256868827963428),(1520,756690503667785768),(1521,11437229051170506792998),(1522,262472003526792244406432153644),(1523,5756032705080064180249),(1524,107598678076773038438522948),(1525,7932924198398115102855),(1526,120960709066900),(1527,12148039828),(1528,887312492832915590),(1529,136904567087273),(1530,107598678058758090038738980),(1531,131956831281231),(1532,89464348029139843910148101),(1533,74356870862035935812698271),(1534,11437229051169768464409),(1535,2271899778577775274351287710793772),(1536,257511175503540295367743766536),(1537,9150584977888808198276),(1538,1724914395572043808),(1539,423374103261970464),(1540,49186425787276915460773513362661474312),(1541,227055459901495),(1542,15827450544176243048456),(1543,89464348038150891455676424),(1544,108202698242201285311119367),(1545,886432171444096440866301599782),(1546,125358419640452),(1547,8412679160296561352741),(1548,8412562074958963245224),(1549,609133602644441514852582883474),(1550,761196308224704657),(1551,869294794445602846),(1552,2941239),(1553,4280131049598661132320),(1554,4990064567963310287404147288637574),(1555,99515802632220),(1556,9445602259978007330832),(1557,72845455265533976401526924),(1558,35365138975855109248172054),(1559,262470492037476332790507159556),(1560,13208364209916566986790),(1561,1715907196182986784),(1562,609136625549358428175966994566),(1563,255035295425001063863829135382),(1564,2109625634075198725154377962881032),(1565,16846135482),(1566,13208377720165559361609),(1567,1072180899670766655730818007062),(1568,72845455265533977341075596),(1569,88520954216476),(1570,7895918079571503816727),(1571,116010624778388),(1572,75264155684703894810968198),(1573,130307430326404),(1574,495430047562637350),(1575,7674638256168252850309),(1576,1117012568382750917),(1577,208914457567285),(1578,981897982155915292),(1579,136905372795073),(1580,515044718053547161499015979150),(1581,35063018219430845698768976),(1582,210564060848188),(1583,6198822165229935296552),(1584,50781046356995107414229032),(1585,968374535937269908),(1586,1108003719927292057),(1587,6678405983748827086872),(1588,170981440626743),(1589,9076798001593969991833),(1590,210564262101052),(1591,56628540252207),(1592,720662262310903941),(1593,122060220588179),(1594,126458804101254),(1595,9076834030390988685446),(1596,93091568209844249846685716),(1597,87421443252359),(1598,968361891083649159),(1599,1049447026616762533),(1600,87971199090823),(1601,8412530547011919970436),(1602,8892375604550803300525),(1603,140754200363239),(1604,35063018201414797183549488),(1605,9187302805307445731481),(1606,1085497268072390820),(1607,1121526065091354820),(1608,6752265023136403062824),(1609,88520953921552),(1610,815243901531111464),(1611,74357424264358147099312296),(1612,609123930057148854216512536616),(1613,4169450606599632306256),(1614,14765711556),(1615,968389931113570457),(1616,1035925232349929606),(1617,24092983358),(1618,107598678099293235598630948),(1619,111225344864161882050388047),(1620,1031424932129742981),(1621,1396151622304153622),(1622,508962287592579113),(1623,1121518367771467936),(1624,14765670533),(1625,1121518367771467929),(1626,3468379744109651804182),(1627,11474167580812160262173),(1628,11437373172956055117849),(1629,508963389520199728),(1630,4990062091780815668180820811907206),(1631,11806208975238779346969),(1632,89464348029142593159110664),(1633,100616052613267),(1634,16712081640),(1635,9445665315326499479702),(1636,1153043564290375825),(1637,9076870068535266394247),(1638,869282149525799060),(1639,106113140965524),(1640,1040449725517054102),(1641,74357461301979076927676551),(1642,129660762420795607546544150),(1643,2924853),(1644,1108003719927685270),(1645,15348159470078624301064),(1646,14094540948),(1647,887297097791078533),(1648,237502296981564),(1649,9076766458802244731033),(1650,19647332235249081641074710),(1651,11806208975237504303121),(1652,1108007568553951367),(1653,16712007873),(1654,87971199082632),(1655,13758922900),(1656,136904097587335),(1657,140754200436965),(1658,1441187619047448601),(1659,136905372770497),(1660,1121522765952377038),(1661,136905372795095),(1662,1108003719927357575),(1663,17181909223),(1664,14094147732),(1665,14094147737),(1666,210014304714799),(1667,87971198992517),(1668,120960708944025),(1669,968373436022988947),(1670,14765162643),(1671,196275644276839),(1672,1441187618107940889),(1673,279807396018195551250484248622),(1674,589437683255379707268611763062514964144148),(1675,1004414879170551860),(1676,1153043564357755033),(1677,118208238657683),(1678,106113140850821),(1679,999917327058518166),(1680,3800484172986658979881),(1681,130869725246509817381969958),(1682,13577312604388730609711),(1683,26296534923593984560726041),(1684,89464347903039054343864345),(1685,196270409703486),(1686,13208693008427788361832),(1687,2150190453584401461496005454520324),(1688,100616253898804),(1689,126457663250599),(1690,9150274191577006022788),(1691,1116993323573371012),(1692,55314223014629288371585052),(1693,136905372393641),(1694,4169432591649152155686),(1695,2150170652891482066175843270770732),(1696,1116980129031184516),(1697,136354274590877),(1698,136354073288849),(1699,1153054010523254929),(1700,1117015317765783711),(1701,9150346253019401756804),(1702,716156463525953590),(1703,92919404109959),(1704,16712081577),(1705,72544109497576524417958052),(1706,8855482116403384123556),(1707,209464549236798),(1708,1715933587347873847),(1709,3023169),(1710,1873531533537984534),(1711,111225344864161882049978405),(1712,815247201408360596),(1713,108203030288100962167349295),(1714,54407528636407517608443956),(1715,121509860581523),(1716,210010882039847),(1717,72541415930626955229036656),(1718,4828269243116819972885765104543256983550181382),(1719,1112516666678870180),(1720,4058752127208975220774),(1721,107600485893726007131431013),(1722,136905708314793),(1723,1117025213370474700),(1724,1153054010523623584),(1725,15348154995619142377510),(1726,140754200354985),(1727,66499000473372251483439244),(1728,1121524411662205030),(1729,127555161366691),(1730,140754200338601),(1731,227056735281246),(1732,7084265880767993774144),(1733,1950094376470749206),(1734,2292174748148336360236650099695622),(1735,2353026940507951205470604561293316),(1736,28319894974513156732923947583980692228931877748742),(1737,591805161882311353947127013526),(1738,1121528814003601508),(1739,9187527987483609169974),(1740,869287097864093726),(1741,2292187139941215097370564656316460),(1742,1116979574845399063),(1743,1117018058960478249),(1744,1117024664284897353),(1745,74357498236005667501695111),(1746,237502095745118),(1747,74357793388417197140197542),(1748,119860593524808),(1749,107598678076772488547999780),(1750,128452648465124841811681316),(1751,423374103127711776),(1752,945817323322278858333910212652),(1753,6752228994339518447752),(1754,1153042464846241951),(1755,8523220015354494574742),(1756,824246703410585736),(1757,819741997962616886),(1758,1153042464845832345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x344a5d7c011175d 0x17d41e84d138be6 0x28de5f78a3687a3 0x363a0cbc1d7032d) (w 0x17144ad41d78b92 0x10e10a804292b7 0x29a2195c5cd0655 0x19dc4864a698386)) (q (w 0x1d362e3874c921b 0x9a03dc1d900f5 0x11dc5d740278cf2 0x75e33c81d6975f) (w 0x294a5b9c1bf16e5 0x273439b87e30cb6 0x173c4a449cd8c36 0x13445934a538bae))) (q (q (w 0x36b66d687269b1f 0x10a6dfc3c30809 0x16ba6e0c9e10e1a 0x1cbc3cb836f0a0e) (w 0x35262af8d488b5f 0x5c61f48b3102e1 0xee2598c21306a9 0x27521dcc441047a)) (q (w 0x2f141f64dc38c46 0x29443cd8368978b 0x35921b4c7730ede 0x4240d3476f824e) (w 0x17f46e187188ee7 0xd3c10d883c9acb 0x1f1a424c6791092 0x13442c147c793a2)))) (q (q (q (w 0x371628e88f09b87 0x13f26e3c51d11b9 0x10e453b8dc98076 0x37365b4882a9b97) (w 0x373e104820706fd 0x66a6dbc6831b6e 0x6f26e8c08f0202 0xa826e9c565015e)) (q (w 0x132431d4dd585ae 0x10ac21388ee8993 0x375e247843a91df 0xd4a6ecc3d5180d) (w 0x2b945674ddb866a 0x31e633c8c7895cb 0xe0a6eec51d118d 0x139c2b54ddf8ce2))) (q (q (w 0x378e17f826c9bc3 0x11fc00a80190849 0x13ea6f2c439086a 0x3c52d80190852) (w 0x1c0a27dc47f002a 0x8d455b47038d72 0x85410780ca9bcf 0x24ac2e989228197)) (q (w 0xccc0654de994b2 0x29c2065c3650002 0xcc05e4a71822e 0x1b640724deb8072) (w 0x28a2072c18f0d6a 0x25ea36cc3db046e 0x12fc2c1497b814e 0x10e454284fb1516))))) (q (q (q (q (w 0x139c27e84370072 0x36cc0be4a8b89ee 0x1fba0bec0390066 0x22ea6d9c301060a) (w 0x21626f6cdb3169a 0x2b341974def8aae 0x37c605380bc865f 0x2f0a6a5c0811a95)) (q (w 0x142c211411d823a 0xf5c351836b0d4a 0x4744b788fb0d82 0x1d8c1a7411d8666) (w 0x1c6c31444239036 0x18a61ef87be8a17 0x1c8e1368723069d 0x5840ae806301aa))) (q (q (w 0x23ee4c881508f7f 0x13d24c8c33302a1 0x3ac3c24bc389ce 0x31e407180429be7) (w 0x1ccc4e8870d0f36 0xdea6fac3330e5e 0x24b26fbc6650ce2 0xfc2039c80700e6)) (q (w 0x31e2149c28f0526 0x1e4c38786cf11a2 0x172410a81d71b56 0x75e11e83330cf2) (w 0x29f23c9c95d1215 0x1fe23cacb5d0f2a 0x335c1a748d1885a 0x37e611e8b5c9217)))) (q (q (q (w 0x175410b84310b2d 0x95c22785c0842f 0x137c61742578c5e 0x165e064810689bf) (w 0xf0c1eb8d91082d 0x30be3cd8af68c5f 0x22ba3f6c2ff0fd9 0x14744924d918a3a)) (q (w 0x2d3450c826c9bf7 0x36d62678db49bfb 0x249223fc47f0851 0x37fe529892b0b9a) (w 0x22ec45785cb1169 0x172c47b4e019bfe 0x336a701c8fd11e2 0x35ca66dc30300e2))) (q (q (w 0x161a6b9c27f0f1a 0x130a702c4cf0aca 0xc5462c4e078166 0x1d46f14e09851e) (w 0x382e0578c589bc7 0x383606082c118b1 0xcb218ac3150541 0xbac20a4e0f856e)) (q (w 0x253e07e894e882b 0x187630e844512fd 0x2ee2704c0ad1c11 0x3ec6f94e118c36) (w 0x196428485a89be7 0x36666cc88a88a13 0x2efa709c1390705 0x155c6054bbf873a)))))) (q (q (q (q (q (w 0x385e08287b29c2b 0x19ba3d0c3030f41 0x964709466f8c62 0x8b421c85a29c27) (w 0x38661e486ee8b47 0x35aa70dc3cf114d 0x37cc0b1815d00fe 0x308a6b5c1df18f6)) (q (w 0x41459c4e1d873e 0x388627285109c3f 0x58407386eb0ec9 0x211c621815d151a) (w 0x4c42f98c530752 0xf0c2a686a69c47 0x115a68fc3791a3e 0x145c67e84b70b6a))) (q (q (w 0xdf433886e90a2a 0x5a2712c1310d0a 0x170c39b894509ca 0x4c45c985f50bee) (w 0x38941b983c3046a 0x251465185ac82d3 0x10f437485c30b6a 0x17d40b4854d0a26)) (q (w 0xf0c11a81310bee 0x388c5e941699c4a 0x19dc68f87db12be 0x5a41bf833d119e) (w 0x254409886850bea 0x18ac5bb416991ca 0xe4c52688ce86e7 0x9b434d8c53041a)))) (q (q (q (w 0x1ed43d6870f12be 0x22dc03b83010c7a 0x1d922d6c5f50be6 0x16d619e887b176e) (w 0x34b4433843d13c9 0x1d1c4f089b10b52 0x314c1cf87d50f92 0x17cc2d685b5119e)) (q (w 0x172c63985f70bea 0xe4c53188ce8b5b 0x1f6c4af869b18a6 0x219c3b283d50d46) (w 0x112c289813d027e 0x17d42f985ad128a 0x2a4a2d6c92718e6 0xf5443385b5827a))) (q (q (w 0x1a643e4896f0d46 0x133c35585810a6e 0x17d42f985ad129a 0x254456988f90d0a) (w 0x286c59c87648b5b 0x24f47108cf1067a 0x16b433b8675119e 0x1a1444c895118e6)) (q (w 0x23944998169104a 0x10e429f8a5a8b5b 0x29843b28cb1086e 0x13945498e2119e2) (w 0x7cc65745f79132 0x298c1cf88ce93cb 0x31cc2fb4b778726 0x239449989510d0a))))) (q (q (q (q (w 0xf5470e45ad8b5a 0x21ec3b245f78392 0x233c423833d138a 0x314c1c983a316ee) (w 0x22dc3a3895f1362 0x1a9c18087e30fb6 0x23e40e483d513aa 0x17cc35586af129a)) (q (w 0x254441289c30bea 0x16b42a6856310ce 0x5a6472893302d2 0x8544bf89e317bd) (w 0x16b62fa86790b92 0x1a9e19c8d130d35 0x39223cc23708f1 0x63c35d87610a72))) (q (q (w 0x1a8c31c8c5281cb 0x1c84367896f0faa 0x19dc19983531756 0x1b3c06583508ec3) (w 0x160a065c33314a2 0x370a1a8c55f0a7e 0x12d42c147658aca 0x15a422b44b58aca)) (q (w 0x35c2433c5150a2e 0x96a43dc3db0482 0x17e2dc85b700be 0x28844f1c3af063d) (w 0x19ca5bbcb2b13d2 0x1fa25efc2090416 0x1fd2657c1d30392 0x34b66578859038e)))) (q (q (q (w 0x19326b8c78d17d1 0x1a1452144b98972 0x12bc00a84569487 0x33262b08cc89b87) (w 0x109270ec6570d31 0x1fda711c13f026e 0xf3c50483fd1346 0xe841ca8be49c4b)) (q (w 0x163c2ed85b69c4f 0x9942ca4e298cf6 0x1f6c3ee878d0f32 0x162c55e861b1536) (w 0x264a132c6030cea 0x3794334499387ca 0x1082715cda90cd3 0x19c466e4421874e))) (q (q (w 0x8b45908a769c5b 0x199c3388510845b 0x109c21485109643 0x38c61e781e49c5f) (w 0x2312719c3f51879 0x176c2d04e358752 0x1d41fc826c9c6f 0xe7c1fd426d85fe)) (q (w 0x38e6180827087f3 0x270a71dc0c90285 0x74c3c14e3d8d5a 0x11b4247864a8f07) (w 0x360e1928d828c97 0x8141048291109d 0x176c6aa484f853a 0x8141488cad1122))))))) (q (q (q (q (q (q (w 0x288a148c89f0416 0x1e224c6c3cf131a 0x4c006801713e2 0x1d9c10a898c93e3) (w 0x1e142f285eb0eea 0x4c00680170b1a 0x26361cf86771106 0x178c148c2910ecd)) (q (w 0x5c4c688950bbe 0x21d24c6c013001a 0x1dec5c9898d109e 0x27c4009800d002e) (w 0x26366108df8909f 0x354443849f1880a 0xfba4f8c3cf13e2 0x19fc4898dcf1a9a))) (q (q (w 0x4c00680170f12 0x22221f7c29d052e 0x8241ff491393e2 0x244c1f749f1840a) (w 0x1ee4427888d0ef6 0x5c006801313e2 0x16e431584549227 0x19ec2ef85bd08ab)) (q (w 0x82c1038913112a 0x244e00988a3109e 0x4c33d8455159d 0x115610585e5040e) (w 0x24fc20282430439 0x1d1c52886cf1462 0xf3c199869b0faa 0xe7c22a87a707de)))) (q (q (q (w 0x17942cf86010cee 0x82c10289131122 0x213c446877b1106 0x4c45189f10f72) (w 0xfba10ec017001a 0x1ee4441877b0b1a 0x3400988a313e2 0x203c10e889f002e)) (q (w 0x81c0098c4887df 0x176c57244558416 0x225422a82909123 0x27c43dc821d07de) (w 0x1dec40788a3109e 0x876009800d002e 0x1e22148c4d70005 0x123438843ef879e))) (q (q (w 0x156e3af855a88ab 0x145a3afc3011c61 0x1a14098865f18ea 0x337421d484f89ca) (w 0x2b3e312855a9227 0x2a42253c4a70ddd 0x36fc20b4ae58a6e 0x2bac3cf82eb14a2)) (q (w 0x26ec4468441126a 0x7dc44c88830ece 0x1abc67587bd0b86 0x4c006880f043a) (w 0x220e44f861b002e 0x1c5c3ef85011579 0x162c61e87970f36 0x22664dd87868a03))))) (q (q (q (q (w 0x220c2f487750a02 0x1ef433b8333113e 0x3410e86af19d6 0x58a441c0170026) (w 0x18c230845f01aa 0x162c0138a7d042a 0x17943b38775047a 0x170c3de88830bd6)) (q (w 0x3400b8ceb03ee 0x203c10e83330026 0x2d9410e48839146 0x9962e4826494fb) (w 0x4c0068a7d0f11 0x5c441891f002e 0x21d2441c013001a 0xffc43a49f193e2))) (q (q (w 0x203c10282091106 0x29f6533873e9107 0xf543c48bfb10a1 0x341048017079e) (w 0x2fee1e182070026 0x1a52613cc2706c1 0x19f467c8bdf08ee 0x1a8a624c4e5053a)) (q (w 0x11242d44c7587ae 0x370439344498b56 0x1a426aac3330e42 0x36fe13185a70bda) (w 0x18d46df8cff1129 0x147444c4cff8d5e 0x178c44cc7a71106 0x4c00680170d22)))) (q (q (q (w 0x4c00687bd0d5e 0x33fe67f8871002e 0x1a526dfc54709f9 0x2f7c14e8c490aba) (w 0x226214ec67d09ca 0x33fc3de86af1796 0x1a5600b8013001a 0x224244cc51d1119)) (q (w 0x18d46d348918cf6 0x19ec14b820b040e 0x3126248858497bf 0x8241c983a3184d) (w 0x3400b877b040a 0x21d45fd81e50026 0x1a543bd8301195a 0x19ec009800d002e))) (q (q (w 0x1dd45ef85e30ece 0x81c10582971122 0x4c00680170c6a 0x81e28e87bc83cb) (w 0x1a540f2888d043a 0x796009800d002e 0x171430d8b950c79 0xa7444c42098c06)) (q (w 0x79434a821d0f7a 0x796009800d002e 0x1574105c53f0b09 0x14d62ae8534852f) (w 0x1a5618281d30805 0x5c00681e5123d 0x19f428841e58026 0x277e09589de9133)))))) (q (q (q (q (q (w 0x10a42138899123d 0x19f448f4bdf83ca 0x69c59187b897f7 0x1e244cd87e314a2) (w 0x2fec28b81090262 0x158c42e81c910b6 0x109423d8bdf0a9a 0x10a42378475084e)) (q (w 0x1a141f74bdf83ca 0x1ef46f48de687df 0x18643858e290b82 0x27b44ea87430f4e) (w 0x10ac31a83010802 0x23ba613c1e5084e 0x116c2c948ef8bc6 0xb3c2c58c9b19ff))) (q (q (w 0x1ef43ba86030cea 0x1e6434785c30bd2 0xc643ed87dd0f1a 0x309c3b388ef0f4e) (w 0x21741ea88990a9a 0x2f7c0f28429084e 0x10a42138bdd0cfa 0x1442477c67d03ca)) (q (w 0x145c0a481410ac6 0x10a421388ef0cfa 0x3152477c91f03ca 0xe7c1d187b901ea) (w 0x1d9c04181f502c6 0x100418283010f76 0x11ec605873f07fa 0x1e240f2846f08ea)))) (q (q (q (w 0x10a421385170262 0x11bc477885b17be 0x15340f2847b08ea 0x19f44404bdd97f6) (w 0x11d42378bdd1c5e 0x145a5eec1e508f6 0x2f741f783d512ea 0x109c23d88ef10b6)) (q (w 0x794214846f08ea 0x7943bb43ef89fe 0x16dc17086308eef 0x1d2422442e18b7a) (w 0xfbc5698bc08e93 0x11bc23d84751102 0x29446d243ef83ca 0x104c4e7841890b7))) (q (q (w 0x273e2a384f491df 0xb8633d85e305c1 0x1eca5eec5e9057d 0x10942148b1b0a3a) (w 0x11d41f787a90eee 0x2f7e0f2847b08de 0x1a6a170c2e10f4d 0x257c38b8ca50696)) (q (w 0x19dc61e87970f1a 0x1e9c3ba858b0c06 0x10ac31a86d517ba 0x11d41f787a9084a) (w 0x1ddc0f2847b08de 0x1ea21a5cbdf0f72 0x11bc23a83ef0a02 0x195432e81e508f6))))) (q (q (q (q (w 0x2f743ba834b0eee 0x10ac0f2842508de 0x10ac31a82e10c6a 0xb860f28475084e) (w 0x1a743ea8d150f91 0xafc2ed87a70c36 0xea433b88c50e9e 0x13e400d853701aa)) (q (w 0x10ac31a89cf09ea 0xfbc3d48429084a 0x79423d846f08ea 0x1d9c2eb8bdf0f72) (w 0x1cea170c77705c2 0xb8448f434b8c36 0x15940f18bae85c3 0x11ee2b08ce88857))) (q (q (w 0x267a280c55d19d1 0x7244cf46558396 0x1ac426c84728e9f 0x48c096878688e7) (w 0x1ea607e835c8eef 0x2f7603f80790f0d 0x2f7e03e80810f0d 0x1d045fdc95f0d3d)) (q (w 0x1a7c4c28ba8984f 0x13e262ac3a3039e 0xd8c368ccdd0da2 0xbfc0e584029a2b) (w 0x244e4898b1a9b4b 0xeac29c853b0ddd 0x112c1b943998732 0x29ce11e8a728757)))) (q (q (q (w 0xfc6e44da7822e 0x19dc1cf8a3a9b83 0xc45a88dc09477 0xc041fc4dc981f6) (w 0x379e3e8816687f3 0x180c6528e298f22 0xec27c4e3f8cee 0x370a01fc4e5007e)) (q (w 0x16142c3853f0a8a 0x14a425b8de49c83 0x1a0427284930a2e 0x303e03b8c0e9c87) (w 0x3a61acda31869 0x2b626d1c54b0a86 0x3a56cc6810896 0x39166e085450a7e))) (q (q (w 0x35e2723c58b08bd 0xea41a74d798a8a 0x7442014e4981be 0x1aac67944038746) (w 0x391e10a8e4699e7 0x16022bfc55d0afd 0x38da725c4cf0d56 0x150c27b4e378b1e)) (q (w 0x280411e89e69c9b 0x35524f3c5c90b16 0xccc0a889e70862 0x36fe07b8dbe93cf) (w 0x393e27480f109ed 0x394601d80cd084d 0xccc0e780df1479 0x266c25586a29ca7)))))))) (q (q (q (q (q (q (q (w 0x36c022896f01ca 0x339429d873f004a 0x27ec1fe8a3b147a 0xf3c7298333140e) (w 0x337a072c3a30cee 0x28ee65884f90afa 0x58c27b80331565 0x7bc2a38dbf1902)) (q (w 0x33c36883fe9567 0x15f40ae8c81084a 0x13f266fc4f71636 0xffc6408c7f0afa) (w 0x19c4274842914ca 0x311c51d4cdf99be 0x339a51dccdf1b92 0x49428b4cdf8396))) (q (q (w 0x372628e88c899cf 0x170c2e589871199 0x2b144604e53918e 0x66c54582029cab) (w 0x1fc44d28c931b7e 0x222c1c983a3145a 0x1f7c4af87b10d36 0x180c33a88c70fb6)) (q (w 0x2ac442a4e579196 0x1a9455788bf0786 0x257c5724e599336 0x232c72c87db1cae) (w 0x139446486710a9a 0x33ba572c6651caa 0xf3c1384cef886a 0x1d40e88c009cb3)))) (q (q (q (w 0x397629f8b0c9cb7 0x345c2c38585099e 0x2c9465d4e5f9af2 0x355c34d4b258412) (w 0x106420b83930786 0x19d43018b2505d6 0x14fc2678014964b 0x3ac27a85870f72)) (q (w 0x35e460a843b1a2e 0x2dec4668b2511a6 0x395435786650cf6 0x345e46581e31182) (w 0x397e35581e31cbd 0x31b65168c6d1335 0x232c68b8d591521 0x26664cc84169a2f))) (q (q (w 0x1e6c4608d598fbe 0x2bac49a82eb0602 0x345c2f4891b114a 0x19ec45f88cd12ca) (w 0x170c464868d1386 0x233c46186911376 0x345e72f88d303c6 0x1eb2730c5471b79)) (q (w 0x1bfc10f4bfb97f6 0x8415583cb072a 0x9ac1338e1d0d3e 0x1eb4528870f12be) (w 0x8f41808ac30f6a 0x196c1e542ab8b9a 0x87c37e86bf1ac6 0x278413582670042))))) (q (q (q (q (w 0x1ed43d58a510e1e 0x2b842e6823d0602 0x17342c888cf072a 0xaac3048e59098a) (w 0xc042c888cf098a 0x2732010cbcb119a 0x15242a68969079a 0x17340108dbd0b0e)) (q (w 0x22fc5e588cd047a 0x2e9a010c1ef1386 0x2324557821f8e62 0x397c2f2885519f6) (w 0x22fc6c288a5047a 0xaae5e588cd1386 0x15342c285370041 0x39644e681bf145a))) (q (q (w 0x8f418083cf13da 0x270c45f8d85114a 0x234c2e18bcb119a 0x1e6c6ac40218bca) (w 0x246c575893505d6 0x275c4dd88c912ca 0x233c46180211182 0x270c45f8bcb119a)) (q (w 0x234c2e18d85114a 0x348c3f140218bca 0xc044b189cd15d6 0x230c15588d30b9a) (w 0x3614452823d119e 0x19f44648bcb119a 0x270c45f83cf0d12 0x860108ceb1182)))) (q (q (q (w 0x8f42e68c311405 0x121c5f242ab8c36 0x18fc31e83850a1e 0x584175830d0212) (w 0x7d4041816d050e 0x194c32c82350482 0x11a41a585b10fe2 0x230c43a88c71236)) (q (w 0x257c30d85a7119e 0x1f7c3d8876d0fb6 0x17a4347867d1192 0x1f743cc82ab114a) (w 0xf3c4b187e314a2 0x1aac46986af1182 0x172c46343cb8042 0x1aac46983cb0dff))) (q (q (w 0x67c28743cb8042 0x196471381d50a4e 0x131c34b8d130df6 0x18f4365834b090e) (w 0x1db43cc8469000a 0x1eac1ca83a30742 0x9c44f687db0fba 0xc0430d896314ce)) (q (w 0xde40948854833f 0x8e40cf83c307aa 0x52446788c3046a 0xf4c1e48d12833f) (w 0x18f44b18bb9098e 0x1e6c3d587df000a 0x246c0cf85b113c2 0x231c30d85a71186)))))) (q (q (q (q (q (w 0x19c4632419f8602 0xf0c1ea837d10aa 0x1bac1f741d58262 0x27b40df8a8d02c2) (w 0x2324098889703aa 0x17a44528301033e 0x22fc33f86e90b86 0x1aac46985a70796)) (q (w 0x8601086af1182 0x26623885490131 0x860108b091199 0x58a0cfc28f00bd) (w 0xa243f8803b03ea 0xee04082eb060a 0x2da0eac3051701 0x328c2df40b785ce))) (q (q (w 0x8f437488be85cf 0x33ac46083f51682 0x1a4435588d30b8a 0x256a1e5c0211196) (w 0x20401d8285041a 0x2d0411a83cb114a 0x259430185c507ea 0x19d434886ab11a6)) (q (w 0x33ac46080211196 0x233201dc987119a 0x356c66f42859872 0xa142ef88d31116) (w 0x170c17f80750396 0x2a22142c3cd118e 0x26600580f30132 0xd60b180350189)))) (q (q (q (w 0x1fc40fa807f09b2 0xbac6a888a505fe 0x2040fa8d068797 0xc0418288a50fe2) (w 0x1fc21e5c3cb11a6 0x19d40b1807f157e 0x180c07d88c70796 0xec2e185371196)) (q (w 0x2fec44544878042 0x7d40f787f1145a 0x844658603090e 0x100a243c8c70a6e) (w 0xf545044527984e 0x6fc0f78a2d0b7f 0x14dc01088cb0cea 0x121c4698e5f10aa))) (q (q (w 0x72c5168a088d97 0x80426787f10132 0x8446586750b0e 0x397c42a83d50a6e) (w 0x31c451640998d56 0x1d1c66f83fb0fe2 0x2642a686a50fc6 0x21546a888a507aa)) (q (w 0x121c46986cb1cbe 0x19fc72a40998796 0x23043578d17168e 0x230435785371376) (w 0x26604c89d7151a 0xf2e4ac89711521 0x132c1c98b950c81 0xb43f8819b0606))))) (q (q (q (q (w 0x58c079860300fe 0xec2e180211196 0x3cc0f788c70132 0x2abc5b08854805b) (w 0x23247188e57117e 0x3ec18083a309ca 0x2644658e551962 0x8413185ed0cf6)) (q (w 0xb441a86350076 0x3ce33e8e20805b 0xb3c61e843d1192 0x26465988c107ea) (w 0x233401088cb118e 0xb4452803b0bc6 0x1fc40fa8034890f 0x2a6c26284cb05d6))) (q (q (w 0x2334243854d1936 0xb445285e30102 0x170c01088cb0c06 0x32d2016c8c70076) (w 0x23241e7811b1236 0x137427288bf1caa 0x26465889c30cca 0x177c3558e5f10aa)) (q (w 0xd601d802d11a6 0xd2243c3a30b7d 0x26a446440358a9a 0xa1417f88bf0caa) (w 0x80446084570fe2 0x232c01a8cb31c96 0x177c04c80090042 0x21546a888a50076)))) (q (q (q (w 0xb446986ab1cbe 0x2e9c4c688c6805b 0x7144604035847a 0x35444698907164a) (w 0x19ec4668035114a 0x20d44b488bf0d1a 0x232c2a385451386 0xee2b8856f0042)) (q (w 0x14a42b085451619 0x102a01dc03b1192 0x2e6c0bf8099934a 0x1a92100c02d117e) (w 0x1ee44b78aef1696 0x5740b380eb0f92 0x1a3472a8577145a 0x22fc33f8b9b0402))) (q (q (w 0x84465854d005a 0x266c5168c5c8403 0x2c9433d88cc850b 0x23044eb8e550d5e) (w 0x153401088cb050a 0x2b9427b42018402 0x80401d802101ee 0xa160fa8d468403)) (q (w 0x23322b8c2ff0ca9 0x15744648acb006a 0x162425884d5161a 0x354445280211196) (w 0x234c3558e5f10aa 0x337a2f1c03b0402 0x178c4eb899b133a 0x3544452854d07ba))))))) (q (q (q (q (q (q (w 0xa143f88e5f10aa 0xec10088d30d56 0xec4e188be8077 0xee10088d30d56) (w 0x20d451683050a4d 0x275c0fa81ef0fe2 0x80601088cb0c06 0xec1008b3b18b5)) (q (w 0x8446586030cea 0x233434885c311a6 0x13d2100c68d0cf6 0x14dc2c085e39bae) (w 0x8434686650402 0x1ee2100c03b005a 0xd445f46cb824a 0x23344dd88c91386))) (q (q (w 0x229401088cb1596 0x80472f88551aa2 0x80609786ca806b 0x2334365c3f5059d) (w 0x8042898493087a 0x246c4bf420190ea 0x23344b285c507ea 0x1abc46082011192)) (q (w 0xb401d86ab11a6 0x1bae01a80211196 0x155c1e585371cad 0x1dbc45f885515ea) (w 0x230410088c91736 0xd435588d30d5e 0x84465802d0076 0x28b41d180988df7)))) (q (q (q (w 0x2e2c3ed895f02ce 0x230410088c907aa 0xd435588d30d5e 0x84465802d0076) (w 0x1ec45ac403b8df6 0x1e43e883010fe2 0x1b543dc8167114a 0xb44d280eb0746)) (q (w 0x1bac30186af1182 0x234c01088cb0ba2 0x25f40ae80350d56 0x1bec01d885503c6) (w 0xb6073840a8043 0xe0a010c021118d 0x16a411a843d13b6 0x1d2438a40358b56))) (q (q (w 0xf3c11e89cc8077 0x4d471740998b9a 0x41a100c4930276 0xc045d2440b8012) (w 0x29443cc84e28dd7 0x204c6e488c689c7 0x28fc55446fb8042 0x2ba23a4c835145a)) (q (w 0x14542898b0d089a 0x4f4001857f089b 0x2aa441a8d1110aa 0x22fc3f184c50e8e) (w 0x21d404c8abd1582 0x259433e80211026 0xc0446685cd0c6a 0x148c2264099914a))))) (q (q (q (q (w 0x13142ad813d0006 0x18fc23188bf0c0e 0x1e643d882ab0c7a 0x230c43a87dd0fbe) (w 0x259433e84ff119e 0xc0446685cd0c6a 0xe42a8099114a 0x19c425d8d330705)) (q (w 0x4f428a8513037a 0x7741e183cf117e 0x1f8c52880028557 0x233433e82ab12c6) (w 0x14e434e400390aa 0x118c32986070ab6 0x1ec409e80350c7a 0x22fc1e189e112be))) (q (q (w 0x9c439f87410e8a 0x20d45168aa91cb2 0x233c46188550006 0x19f427f80211026) (w 0x23342e6863512ca 0xe04c88a50602 0x72401ac3d513d9 0x204c18080030133)) (q (w 0xe45288cd0042 0xaae0108ddd1025 0x16d2226cad30df5 0xc4c31944638d0a) (w 0x33fc4bf45b58c8e 0x1f243e789e10f1e 0x114443b46478b16 0x1dbe2e28be88df7)))) (q (q (q (w 0x1ee63ea8c3f0f91 0x54a3f8c33908f1 0xc0c278483581aa 0xf5c1ed83ac89e3) (w 0x16d62da86509187 0x1a8c3f184e30fb9 0x246e3568b0a89c7 0xec64f483130761)) (q (w 0x25a62eb82f90c81 0x1a92226c44d11a9 0x19a4586498796a6 0x14542978672931b) (w 0x19ca066c0c9019a 0x13e42958e43019e 0x1a0427280cd09ee 0x1a041d540cd8b1e))) (q (q (w 0x3794308859c819f 0x13dc65882cc8757 0x263429f857f0a02 0xb3634084e515b2) (w 0x146a066c00b0199 0x2da28dc13d0d0a 0x1a1463540b78982 0x14be1e788c28a57)) (q (w 0x33e22cec6031585 0x1c02339c4770aba 0x1764067470183ea 0x230e03c8df0819f) (w 0x33424d2c5570795 0x4dc1bf49cd88a2 0x1ce24ebc685068a 0x2de239cc3290d62)))))) (q (q (q (q (q (w 0x3ec2ff49db81f6 0x27a66b887ac8bff 0x2772010c02111a9 0x10405249dd81ee) (w 0xfbc0b286d71116 0x6646b286f30f62 0x1d1407786210c46 0xe4c1d083950e7e)) (q (w 0x308c688874913aa 0x231c46788a50602 0xb3446586030cea 0x8440981c907aa) (w 0x126436a844d1182 0x295442a8cb109ea 0x158c2b78577161a 0x139456c854d0aba))) (q (q (w 0x8646989bb059a 0x272421d80c908dd 0x3972052c4e51962 0x281453080a5092a) (w 0x2b64010889919e2 0x862728875059a 0x2961fa85c512fd 0xdac32d86ff0b51)) (q (w 0x1f8c3ee8a510f32 0x1ba445f83cf1006 0x42405288cb0bd2 0x22645028003087a) (w 0x113446988c109ca 0xe01088cd12ca 0x232c216878d179d 0x263427a87db1ca6)))) (q (q (q (w 0x15742b0856f157a 0x8446680030a9a 0x1aac4dd84e511a6 0x32421340039376) (w 0x860798cf1140a 0x35e2001c00311a9 0x150c52f40a58d62 0x666008840a8193)) (q (w 0x2fb2166c5431afd 0x844e443ef8872 0x160a205c4e51962 0x257c48b444d83e2) (w 0x17144f4863c88df 0x1bb416744958c36 0x123438943198632 0x1a6c34e85550bfa))) (q (q (w 0x1f545dc86a10d46 0x1b5e39086cf12de 0x1bce1c682b71ba9 0x8ac2cf82c306c1) (w 0x1d2617087848dff 0x1e1634184511135 0x23c20f2c1e5113d 0x24e2409c8af1752)) (q (w 0x157c5e448559b9a 0x2da449c487582e6 0x226e3418e129133 0x20b244fc55713a9) (w 0x4fc59448a58392 0x3b407f8748917f 0x232e5a68b7e9183 0x2fa466ca1904d6))))) (q (q (q (q (w 0x66205fc0af09a2 0x19c471684f50a96 0x13d42a181988a97 0x11d2467c4e709f2) (w 0x2c9a469c0eb01f6 0x389a48bc53f0a8a 0x16740b38623090a 0x16760788e16890b)) (q (w 0x33224b2c2ff0805 0x1aac5e5498d83f2 0xfec154869a93ab 0xc3406149e98742) (w 0x28b60f18db8861b 0x28fe29f85451101 0xfea52fc1c5133d 0x29b61e783a314da))) (q (q (w 0x1dda544cd8303c9 0x158c23147778262 0x2afe1028e5088c7 0x374a2cec0fd0b39) (w 0x4141164ac383ce 0x17c633b85f0845b 0xdca4c9c13d1325 0x13ac28043738bb2)) (q (w 0x2b862768ce68a03 0x1632572c4e70191 0x19dc210458d8f96 0x80634082008843) (w 0x2faa1a5c5cb0695 0x17d428547cb825a 0x10e19980428a17 0x5c245ccbef1171)))) (q (q (q (w 0x163c448417183b2 0x22463588b7683b3 0x244a325c4970c95 0x173c607491381fa) (w 0x2c362e48e4695d3 0x287a4bdc13912f5 0x171c3234b3b8cea 0x149e1d185268c8f)) (q (w 0x2e7a01ec03d02f9 0x19dc2fb417d8206 0x2d2e26784c28bef 0x5bc5a9c00f0e91) (w 0xa3c59b416f82e6 0x10a45218788966f 0x26744d84427884e 0x1aac6a3499d955e))) (q (q (w 0x2d661ef837a9487 0x25e25bbcbe304cd 0x36a24bcc6770752 0x117a5bcc4d109ae) (w 0x9a46aa8023003e 0xccc11e80271446 0x244a00fc2150b16 0x199c3328d8515f6)) (q (w 0x91222fc8c70d1a 0x1244b784091006 0x1b2c3e482f305fa 0x248c0b389a10412) (w 0x3f45598533170e 0x98c36a89250c36 0x1abc47889271112 0x14ce46386ab1256))))))))) (q (q (q (q (q (q (q (q (w 0x237433d8e591249 0x28ec5c386e90d1e 0xc0444480fd1566 0x24ac35788f1115e) (w 0x14ce46385330d56 0x231c299845f054d 0xf3c602880288bf 0x3bc6864533839e)) (q (w 0x244e2f28cfa918f 0x2bee1db86af0825 0x2c0e2b18c491605 0x2dfe46b86cb11c1) (w 0x227a5cac4d91855 0x157c105489f87aa 0x2e6e2b1840a8417 0x161a5cfcc0d0e51))) (q (q (w 0x3072248c5850922 0xc144d54bb983ea 0x17546604bc983a6 0x15dc2be840a97c7) (w 0xae630c82b897d3 0x138a5f5c61b05cd 0x2fbe11e8bed8c36 0x274463c80e10085)) (q (w 0x1ccc3cd870d0e5e 0x2bfe2e68afe8087 0x284a5fdc439154d 0xd145584a13867a) (w 0x303610986c29563 0x2bce4ed867115e5 0x303e273853f1301 0x3f44ed8031188d)))) (q (q (q (w 0x3e40748ae2983b 0xcf44f74c27867a 0xe00188c893df 0x16aa201c3050805) (w 0x339230fc61f0472 0x13f2464c3950672 0xc8418a4437886e 0xe1558002862b)) (q (w 0xaae27280211829 0xe8417a8c330eb9 0x24c54042f58cea 0x112c2b089a88643) (w 0xe00188d48ebb 0x127246ac60912d1 0x144130449d858a 0x11362a3844c84c3))) (q (q (w 0x1624b4c2eb189d 0x278c20b40598976 0x26b24f1c6ad0826 0x2c4432449ad83ee) (w 0x2f7a324c3b5064a 0x179c07e8b4513f2 0x7dc20b82e50c92 0xc9444689ad132e)) (q (w 0x1c3c5bb42e58d62 0xa324c23714a2 0x2341594997932e 0x1834157821105ee) (w 0x1224524408d8f1a 0x140423d80148423 0x163c2ec8c84855f 0xbde28e89228567))))) (q (q (q (q (w 0x24ba23dc543151d 0x34145ff448985ee 0x1a9435184ab0dde 0x1bbc1798bfe8a87) (w 0x29264e68748935b 0x10da540c0eb0e91 0x4bc4e64a8f8a8a 0x55e0ab8af29623)) (q (w 0xffa19dc33b0fe1 0xec44a947f1867a 0x254e71e892a8763 0x7b45148df5107d) (w 0xe4c20884190786 0x348433c82eb003e 0xa579c8af047a 0x24945798b77854e))) (q (q (w 0x248c2f585c31236 0x237435686910bca 0x1d2248dc92b12a6 0x3541af4af38242) (w 0x71c1348153041a 0x185c39c87fb1432 0x1c343728619014a 0x162c39987350e6e)) (q (w 0x22bc4918407047a 0x170c2f585e50aae 0x1a3434889bf0cce 0x2374492885f0222) (w 0xf841e18b0b103a 0x22243568b2b13c6 0x246c00189531256 0x254e03883088e6f)))) (q (q (q (w 0x278e08080ef0e91 0xaa436c838912a5 0x10c00f82690be6 0x17240eb8d21004e) (w 0x9e11e8333042a 0x10e19980430809 0x24944918679004d 0x22bc1c4c5df0bca)) (q (w 0x2e3c71e85eb11ba 0x1ab439b83f31242 0x71c42f45df9256 0x38ac06a81530abe) (w 0x12c427b87fb1432 0x20fc2a389e508e6 0x248c4e886e512f2 0xdb4013872f0e6a))) (q (q (w 0x1994492823d0cee 0x1ab408b86891596 0x354445783890666 0x1cdc495891b103a) (w 0x246c40e85df07e6 0x71c71e88dc838f 0x4445cf41c79256 0x217c50c80df12f2)) (q (w 0x7cc0f481f9107e 0x39221c4c333037e 0x21822efc6011b5a 0x940a9473783b6) (w 0x1b9437b80a104d2 0x1ccc39a808d0e1a 0x155c1ee8ba70b5e 0x20fc42f87fb1432)))))) (q (q (q (q (q (w 0x19d40f981e903f2 0x22bc491823d0b16 0x170c2f585e5022e 0x20744e1869111ba) (w 0x24944938901037e 0x246c0e386ad1616 0x9435689bc804b 0x322046c92b004b)) (q (w 0x151c2c240c98abe 0x1cc44ac41c783e6 0x234427e45af863a 0x2eca34bc5370d2e) (w 0x4dc3a4473194a2 0x151c42548d1827e 0x26f624d861692a7 0x2c2e028804f06f1))) (q (q (w 0x199427481431171 0x163c6a98e36974f 0x17a5d9c22f0bb6 0x6f2318c28f0c62) (w 0x126c647405d80ba 0x163c6e589470872 0x18543b8449b8bb6 0x2d8c32a880a8ee3)) (q (w 0x308a32ac8110fca 0x215c5c183d50392 0x147446f8b9b17aa 0x251e47086750c06) (w 0x14dc2a38c55106d 0x238430188a7128e 0x1f1c06a8696928f 0x162234bc78d1742)))) (q (q (q (w 0x1cac5484b9b89ae 0x305407584269743 0x3ec553442789ca 0x2c244e68427083a) (w 0x4ec4e6441d89ca 0x23740f28946884f 0x1abc46b8cad0006 0x229c474867b0d1a)) (q (w 0x251e58488e10daa 0x251c40a89b71475 0x1abc46b8cad0006 0x23a4453868d0d1e) (w 0x794584867b11c2 0x3f451d49478daa 0x2c7416c8b70936f 0x370429b85790afa))) (q (q (w 0x299443e8c83006e 0xcf433a8603144a 0x202a51dcb651386 0x4e4404881f14be) (w 0x167408189f51652 0x26dc2e1833d1476 0x7944e1867b0d1e 0x1a3c4db88110602)) (q (w 0x205c0f289c30cf6 0x270c5b2868f136e 0x1b540f28b090cf6 0x3dc55949f5928e) (w 0x23141d488391477 0x1a3435788a9102e 0x5745cc81629857 0x245402088489733))))) (q (q (q (q (w 0x1fbc0fa8b9901aa 0x1b3c3d8888b1a4a 0x22bc0b387d50fa2 0x22dc40886e90b86) (w 0xc6158cad073e 0x251c0f2867b13ea 0x2126301818f0daa 0x19ba48ac9c10005)) (q (w 0x96459480530856 0xa3c54680eb0eea 0x28b46db81e316c2 0x10744978a5f10c6) (w 0x210c4a381e50cf6 0x297c43140539612 0x14c0988129125e 0x28ec58489471086))) (q (q (w 0x2d9447a830103ca 0x2c2442488211166 0x214a029c6d5128e 0x364220ec4631362) (w 0x1d1c20e88b1195a 0x59c656839f0faa 0x1474497441d873e 0x24ba424c4630cdf)) (q (w 0x54c0848113139a 0x7245d487430dc2 0xb8406a884910c6 0x151c4638cb109ee) (w 0x44e1cf892300ee 0x248c08984e50cdd 0x23d2089c41d1166 0x1076089867b158a)))) (q (q (q (w 0x104124807711e1 0x1e843fa8dd105c2 0xe4c1cb86970e12 0x174c30185a7118a) (w 0x231c47c841d042a 0x251c02981130a8e 0x1fe2124cb090daa 0x1c243c687c70ec6)) (q (w 0x9240f887f50f42 0x174c30181130a8e 0x251c029841d042a 0x19ec5628b090daa) (w 0x92456288a88493 0x1b54584867b0226 0x320a089c053128e 0x1f042a381031b82))) (q (q (w 0x44c0018249867a 0x44e36a89471612 0x8d43ea870f1199 0x50c0b38b5f017e) (w 0x2401f8e451bee 0x2a6401b8393166e 0x320c368887d1172 0x37a419e8a2506ba)) (q (w 0x10765b2868f13f2 0x4fc337c51d11e5 0x107408282e11652 0x27e45b288f511e2) (w 0x52436a8b090cf6 0x251c19e811300a6 0x2b3456b8c188ec7 0xcf45b68b290272))))))) (q (q (q (q (q (q (w 0xfc20e84888f83 0x1f041708105144a 0xfcc0a4867b13f2 0x14c36a8b090ec6) (w 0x2aa220ec9470226 0x2e9c3a380bf1b66 0xfc7228b371c1e 0x1b4443e87d5006e)) (q (w 0xe8c34d8a2506ba 0x1f044548c950ece 0x19d44fc868f16ca 0x107445988330c06) (w 0x251c584867b067a 0x44c02981490daa 0x118c28e8c16817f 0x17dc0b388530e56))) (q (q (w 0x22bc35785c31152 0x180c33d868d0d1e 0x10761d480df1166 0x20ca395c7d502cd) (w 0x2314491441d883a 0x1d8e41f80030752 0x1d9e4218cad1071 0x218c43c83c71a09)) (q (w 0x2ae40a98463008a 0x1c2c370892f0736 0x1d0c28e896f13a2 0x24f4554873f0e82) (w 0x32b418081cf1212 0xea406f80770cee 0xf1c46288f4878f 0x1d8c5b287670752)))) (q (q (q (w 0x251c58485a7083a 0xc08980530daa 0xb44174053817e 0x324c425815902c2) (w 0xfec6d28bbf169a 0xe7c1ea881b0e82 0x23f2016c13103ca 0x23b445d802d16ca)) (q (w 0xe1c098886b0afe 0xb60f2867b0eba 0x212c3ea86cf1c91 0xe7c29b85470d3a) (w 0x44e28e8936817f 0x2744211438789ca 0x2ca46f943c7842a 0x2abc435812916c2))) (q (q (w 0x24dc3388b6511fa 0xe1c414441d89ca 0xe7c1e387db083a 0x10721c3cb6511fa) (w 0x2fc59d88290fb6 0x85433c83870a6e 0xe1e5b288fd073e 0x2abc20ecd6b10d5)) (q (w 0x108e4b28937100a 0x151c2b7884b0a56 0x107620e88048a57 0x3dc01684231095) (w 0x14ac27a84f7085a 0x24ac1c38b6511fa 0x2cea016c9c31176 0xb2211c3c70a6e))))) (q (q (q (q (w 0x22ec21187410fb6 0xb65b288fd073e 0x30406280a70111 0x10ec0f3848f0932) (w 0x26c427a8cb110d6 0x1d041cf8679017e 0x1c2469482eb1bfa 0x24ac4a082151052)) (q (w 0x2d9447e88bb1bd2 0x37a4016892b070e 0x2fe4a080031176 0x27441e38e4912a5) (w 0x37a40168829017e 0x8545b288fd073e 0xb645d89410006 0x414512803f0225))) (q (q (w 0x1f044db87491052 0x9244fc868d0d1e 0x24ac0f2867b16ca 0x1b545848053005a) (w 0xf8c12a402d928e 0x2fe4688a4880a7 0x379a089ccad11e5 0x16640cd87910726)) (q (w 0x143a124c42d0072 0xf54136425588ba 0xf8e0e48dd8870f 0x32c2016cacb0059) (w 0x3bc60a445d9b46 0x35f2295c45d0ef6 0xb0c30b46e18d5e 0x56403c84288c2f)))) (q (q (q (w 0x311c27b415982b6 0x31e466b85988ebb 0x2b6452a4763842a 0x10da3fcc53f0f83) (w 0x232221bc00f1b46 0x2bcc0ae43c5878a 0x1cae367872a905f 0x1d22424c3cf0ec1)) (q (w 0x195440f4879825e 0x2f540be81f103ba 0xe4c1d188090a8e 0xc180802d1c62) (w 0x2b2c4148821195a 0x205c58486d51022 0xcec1b7417d949e 0xcee1b2800106d6))) (q (q (w 0x3984258848f09f5 0x1d9c2a38dbf01ee 0xc47e88c50752 0x23d4153820b1596) (w 0x13ee0f188a91796 0x3dc0cd82490405 0xe4c1d487671b7e 0x80e2c88215118a)) (q (w 0x92600189b70d1d 0x36245d984b50c61 0x23d42c785db0936 0xb41b2867b0406) (w 0x23c42eb834903c6 0x18c635588fd1152 0x176c3b88c25033d 0xea446288f50b1e)))))) (q (q (q (q (q (w 0x15145e088390856 0x19ec318853f0a8e 0x23f4454802d06ca 0x19ec12483490d56) (w 0xf7442c8b1709f6 0xf0c016867b079e 0x100c6ad888a833f 0x87436a819e8493)) (q (w 0x1d620cfc17d149e 0x23ec30744fb8666 0x1e943d1828b05da 0x149424684ab0e26) (w 0x2f4c629899b0d46 0x13ec3ea87e30d3a 0xe7c19983650002 0xb42d3828b8cee))) (q (q (w 0x2b2445d42ed833e 0xbb636a867b05da 0x1a32307c8790925 0xc318c68f136e) (w 0x5f433d82ed0cab 0xbb636a8a4f043a 0x293c10e867b0c61 0x572318c17d0daa)) (q (w 0x1f540df8a510ee6 0x19dc30181671846 0x1c4e1cf876101aa 0x28c4310823b1219) (w 0x25744e8899b1006 0x1d043ea87e3018e 0xfe427d8b910e7e 0x1c4c49e88b30602)))) (q (q (q (w 0xccc1cf86770ec2 0x458486310006 0x67c01682ed06ca 0x80a063c6d502fa) (w 0xea441c8c430a8e 0x31c45485d3118a 0x80e527817d0daa 0x19ec1018ac911f9)) (q (w 0x3132101ca4f018e 0x76402f82350c32 0x275424d8bb3051e 0x80c47a858f0bb6) (w 0x67c01683650cf6 0x293c36a80c70692 0x5f410e867b0caa 0x124a063c6d5149e))) (q (q (w 0x3ca0bec60f024a 0x39320cfc44b0ad2 0x77c461420389ce 0xa2e1e7828a8477) (w 0x77c63d8ab5105d 0x3f607e8002851f 0x1a9a176cbf908f1 0x257c3fb836b1a0a)) (q (w 0x1cfc3a0895d12de 0xf3c1b2800107f6 0x15a608b8c4487f7 0x183e1e78ded153d) (w 0x22cc42183a308f9 0x1f6c3a3895f1522 0x2c412d46318fc6 0x14ca2ddc5bb0986))))) (q (q (q (q (w 0x18c442586558746 0x23d2318c3cf1006 0x216447e88f3134a 0x151c6c986310d4f) (w 0x18641b285370afa 0x11fe007847e8e27 0x1d6660a86711905 0x23ca3b3c70d1199)) (q (w 0x37123b8c8410caa 0x1f143b881170c1e 0x1e8e6e288f28ee7 0x1d1c4958b871025) (w 0x37144cd87e30a3a 0x1f1637388348f4b 0xc0455b839505d9 0x210c52c85f902ce))) (q (q (w 0x20fc423884b1066 0x33d41e783650002 0x2944387895f021a 0xf3c3f187db0e8e) (w 0x11f22fcc99b05db 0x1cfc457892b170e 0x11f61e78c0b0a3a 0x1d7e497875f126d)) (q (w 0x2ef40828dc1188d 0x1ccc26887669027 0x8d402b836f0986 0x1a8c2a686190b82) (w 0x5241e782ed08fa 0x308a3b3c117089e 0x20cc33a8603039e 0x22a44598e1b1176)))) (q (q (q (w 0x1d7e3af88f2906b 0x24aa43cc30107f5 0x155443c88c38a3a 0x371408b847d0a9e) (w 0xd9441a88798ebe 0x188c2408e269193 0x1a8c00a884b108e 0xbb423e87670746)) (q (w 0xd940008dc5079e 0x23b65f088a8919b 0x242647983a31081 0x232447688cd919a) (w 0x232633684e709ca 0x155442588471b35 0xe8c1ca86a30a9e 0x37141e782ed08fa))) (q (q (w 0x2c7c63f82a31212 0xd940008393119a 0x216243cc8790b86 0x1b744b78c0b12b2) (w 0x2f456f8d2d02a6 0x1534084804f00aa 0xaac21389cd17d2 0x40c46481e510f2)) (q (w 0x1a34357875901aa 0x1b54565868f0b86 0x375c33d802d018e 0x10ec23884810932) (w 0x109e47688348557 0x40c46484f50556 0x1abc40987490eb2 0x2c24347868d0b86)))))))) (q (q (q (q (q (q (w 0xd9433d8e4f1596 0xc36a80c7005a 0x13bc2798d148557 0x16cc703882c906b) (w 0xbb43b383a315ea 0x546e2844f1bd2 0x41401087491212 0x794063802d0cf6)) (q (w 0x8458784f88043 0x15e42a2853f106a 0x151c21389f90ade 0xd9406386d51596) (w 0x19ec3478393005a 0x16ce3388b9c8043 0x27e43a48bf109f2 0x13943fc47679596))) (q (q (w 0x18643188dc48ff3 0x1e8a41ac5470a6e 0x2ac0598d2d1c4a 0x1d7c08b88350986) (w 0x14dc00a8cf1089e 0x15bc2bc85450a7e 0x31c36a8547084e 0x84565802d06ca)) (q (w 0x73c1fd884a8157 0x11f45a68e250a9e 0x3452059c1171b8a 0x12ec2dd80b11c1e) (w 0x37ac36a802d06ca 0xcc01c80b3018a 0x1b54063802d09f2 0x127c4fc8749020a)))) (q (q (q (w 0x1d9c59b8e0e8167 0x1d2408286d5189e 0x32f21fdcacb13f2 0x19ec1fd84bb0162) (w 0x3c36a802d06ca 0xfee56589f90e92 0x16cc2e08b3704b5 0x19b401683650cf6)) (q (w 0x38946f787a484b7 0x1d9c59b83ed1a5a 0x19b41fd825b0976 0x51408b87130166) (w 0x41400787f90ebe 0x109c01080ab0e92 0x524016836513f2 0x2b2c36a8537018e))) (q (q (w 0x15e42a385450a7e 0x30ea010c56f0afa 0xd0402f88730532 0xd9433d8749184a) (w 0x17e2ed858f005a 0x26c16c8d2d0ee5 0x2c64063802d065a 0x176c2c78ccb0c32)) (q (w 0x2bd442c409b8cf6 0x34b4528860f0fc6 0x2f43b8856906da 0x1bfc2cf8331058a) (w 0x8d46c9809b0456 0x76430c84c1186a 0x95c6658b19089e 0x13cc6f28ad900be))))) (q (q (q (q (w 0x176c24d82bf09de 0x15e42be80210b1e 0x31c01683650cf6 0x151429f8acb0daa) (w 0x2df458e40218a8e 0x23f43fa86750c06 0x3224425405f91ea 0x2d34244867514da)) (q (w 0x26e26284d100be 0x17a055c5f90d4d 0x23c447e87f50996 0x212c242884080bf) (w 0x1d14536895f0f62 0x17d44d586750e82 0x18c42fc8b4d0912 0x17e1b2800100be))) (q (q (w 0x24241d18af51059 0x1a9c2b482ed1c4a 0x161c0df805f03ce 0xb41b284270136) (w 0x2f2c56586d5018e 0x2aa02fcc870b86 0xb402f854d0aca 0x2b2c36a8537018e)) (q (w 0x17e0108bcb0a8e 0x17a04dc01516a5 0x2f2c4fc809b17ae 0x151429f8acb0042) (w 0xc155867b158a 0x359c2a0809a8043 0x6404d405f8a92 0x2ae0f88b9a8137)))) (q (q (q (w 0x2ac5838cc90135 0x23c26d40b383e2 0x516004816f032a 0x6560b383991521) (w 0x344a0ecc01508fd 0x73c07242578c42 0xaae63481a684b7 0x23c215fc3cf19c9)) (q (w 0x379452d42c5811a 0x102c530853f0a8a 0x79433d8e211526 0xb662728ad91596) (w 0x21ac21a816710c5 0x26c2a2831d09ea 0x2b6416c85630aba 0x84063802d09ca))) (q (q (w 0x18843ad42ed9596 0x23ca196c6070a72 0x24bc5e586af04b6 0xbb449b893302ce) (w 0x1c844ae86cf0faa 0x31c016833312f2 0x96e56580210752 0x117466c819f0281)) (q (w 0xd9433d800b0012 0x13940638149005a 0x76c35683b08283 0x76e3578bca833f) (w 0x273c0a08dd70b11 0x1abc0f984e50a8e 0x158c2d7882c8283 0x504176c2d90a9a)))))) (q (q (q (q (q (w 0x84063802d03b6 0x31c176802c8283 0x52c6c541db8042 0x2122176cc230faa) (w 0x21644358399873e 0x15342b180d50b5e 0x151c16c8acb1392 0x31c016802103b6)) (q (w 0x336a0a0c25b0282 0x2ac06a87fd0f8e 0x375c467801509fa 0x231c1a481490f0e) (w 0x10da055c92f0a8e 0x2ac658810109ce 0x305c49b892f0c06 0x162425885c31162))) (q (q (w 0x1a2436a8acb1796 0x31c010867b0a8e 0x96c0a0884103e6 0xbb43b040ab8d5e) (w 0xb430183cf02ce 0x841cf8677018e 0x2ac4798acb126e 0x2c2449740ab8282)) (q (w 0x3412055c1410156 0x5061ed86231366 0x76e063851d0155 0x1b84478839f057d) (w 0x2ac08b80210666 0x96e0ed802d018e 0x1eb432084151971 0x162434b84c50e5e)))) (q (q (q (w 0x20fc1c485470d5e 0x231447883930752 0x96c4578cad0ba6 0x840a4860303b6) (w 0x96e05580c7005a 0x96c15fcb091245 0x96e06380ab0a3a 0x6a415586391421)) (q (w 0x19dc08b839f1722 0x2ac01680210557 0x2de43fd40ab818e 0x10b43d085891786) (w 0x1d8c38486af0a8e 0xea441f814f0d2e 0x174c10a88c511e2 0x6fc1998603195a))) (q (q (w 0xb4063802104b6 0x860ed82bf03b6 0x22bc05586e111e1 0x24aa010c1db0042) (w 0x8433d81db1592 0xb601482c88043 0x1dbc2ca85390a76 0x162c33a8a910c3a)) (q (w 0x2fcc491864f0b8a 0x257c3c689271202 0x2af43ee87990fb6 0x153401089251256) (w 0x187443d81948157 0x3612063c61b0b8a 0x1634478814f8d5e 0x14ca0cac021124a))))) (q (q (q (w 0x1abc35e88f10726 0x89440e86910d1e 0x17a40ca800308be 0x2ac46e80c71246) (w 0x257c30d89271202 0x2af43ee87990fb6 0x153401089251256 0x14e4254802c8157)) (q (w 0x2a44167876f0b2a 0x193c2e2858b0cea 0x24ac49389011246 0x15846d484811aea) (w 0x2ac490867d0aba 0x1e344af87990f62 0x2af43ed87dd0fbe 0x84492892b107e))) (q (w 0x317455e402d8a9a 0x1a740c283528157 0xe8c33b833301ca 0x218c2b1892e818f) (w 0x1241638244832b 0x1f6c5b7892283b7 0x249446e8abd17e6 0x96e495854d0042)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,1474612),(2,111225344864159681416273961),(3,421964425521710937570674693505602948218884),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,287233524986002379870711488553),(16,2040039),(18,1121528811319328840),(19,2353036843725960079999665409695769),(21,128450877253388956818538501),(22,9187559535224814796872),(26,4169428067157327216671),(27,125355601207437),(29,3991983132392807325053002493891056829720805420),(30,4462669914206844764081978162167941),(31,14429757573),(33,31133566376633007601950745),(35,11363649242107861958661),(37,129659876868988179732037639),(41,1040437629077045423),(44,15436669071),(46,67102725648525156399825031),(47,131956228079773),(48,59847953106111429574983815),(50,89464348038143194538647559),(52,89464347903039054343880711),(57,136349105725449),(61,6383334645262242160775),(70,136902150586440),(76,4169428067157327208473),(77,131956026753228),(80,389300641935207681905832873525591345864708),(82,132504910045344),(85,508963389520461884),(89,9445813950610568093841),(90,113260906021007),(91,131402243891334),(95,72544072541029185182908548),(99,114859316535156475001479197),(100,1126020317460029597),(101,4828269244114166887945519191159154856819834884),(102,8523427206779433664659),(103,1085494519158989007),(114,3911002507842330820637),(121,136904097587398),(126,10268876852),(134,1396149973036507155),(137,64684615408069254316466217),(138,14647012062339038109700),(142,309071608111263740474642383307061949402243750525288452),(143,106113409425558),(160,4169450606598088482863),(162,39881302521181483182598833949612605573),(166,9445602257236074447005),(167,136904567169193),(168,11363649245956354228265),(171,815235655328145541),(172,4279989567306056674019465418129553),(179,208914793406524),(180,7181353014),(181,227808473500909905792534290452),(182,1711431637659033645),(183,72543150154257864512987270),(184,549700692145365843257385468049),(187,1387141674270367764),(189,257522660409538627833044402184),(190,72544072572557129944342660),(197,3166850113202627131669033295454382120826470417),(199,548888),(200,170981642264638),(202,1026943317298561054),(203,4503239674595318867594980774559892),(204,810733705035423879),(207,9187564022331298013341),(210,5760439563852157033776580529463316),(211,1396151622304178198),(212,11437373174605322559513),(215,62871189992352237745176712),(216,15532302638996890222600),(227,140752388104349),(234,34155364430349062923083793),(235,3984960646211910934569),(236,981900731069595794),(237,262464748901864311817639362599),(242,1966243),(253,136905372475561),(254,761196308224704645),(255,1153054010657742993),(256,8523395679379462021252),(257,14698127508),(259,657599221734236185),(260,508963389520183344),(261,140752186507423),(264,208914994536517),(267,107598678045244540498288645),(270,12886237208),(271,1724926489730007071),(276,99517413433477),(278,127558718234757),(279,810742502202318980),(280,1026915284316102788),(281,1026919682631049348),(285,7674561691126296838279),(290,262460819745340580137078677510),(291,10847144917140509089798),(292,4169419064357259812881),(298,103366625956794904290566166),(299,34156250072239479542202414),(301,75264487712561677178732598),(302,1724914395572043824),(303,1035923583082487942),(304,1035927981531652233),(306,508963389520461865),(310,2109551357672841624852033526038545),(312,4169428067158266970160),(313,2150098843603716468584700197396484),(322,1153054010523197585),(325,4132530075410750677033),(326,1806001728584532012),(327,8855252394334582112401),(328,999911827889692817),(329,105015575683230),(330,1387172460864380964),(331,140752186957984),(333,118211459932317),(334,136904634458275),(335,277331515939669825596911108140),(336,102266259734690),(339,1153058405952585881),(341,4169356009563759222809),(343,1108003719927660679),(345,1085494519158710445),(346,1026918033095172228),(348,77380144830940267020910703),(354,136896714440768),(357,13208337187768912715823),(358,8080394567646874599564),(359,1612350795918647366),(361,13208337187768711503919),(365,131957436039345),(368,80273342496881),(370,72845676707539200691609686),(371,4058747622507218919465),(372,9445602259984048185489),(375,419247152002633912475140212972383449022470),(378,454899299512557600),(379,125351037165593),(388,277330607695589446404865884176),(390,515039277629059442638784151688),(392,869296994543485073),(394,1085469776657268881),(396,34155954888307702462160927),(398,1396146124611641369),(399,1085473625552068770),(400,72845455256526777952116878),(405,943345372953688209717109497897),(406,18777597057830910570007690396182085661),(407,8855301951524279926928),(413,767554863178799545422083964932),(419,100615985537171),(421,13208377720165358035017),(423,1387141674136010772),(424,120410483196063),(428,756688860037414952),(436,103669226418631032005124134),(440,34155991790799199838453791),(441,9076883578784258318534),(443,3434472668208656014157661867579379355255742470),(444,104465886920854),(448,1107989974220185750),(451,2109551357672767752304596720279569),(452,477893520036530762756345110553),(453,15975159623998677336090),(455,1031423831812808851),(460,508942495712190484),(461,11363487112520941248532),(466,589388335463103144206827516688267554750470),(469,8892371100950639263949),(470,262462633392378466706752110620),(476,886399224120123076028819497001),(477,1031424932129906845),(482,292766415063351318),(483,126038633730647414276530217),(485,4169419075903944056863),(488,279808000370424893023302664236),(495,869299743725289634),(496,869299742987010207),(497,423374103127515161),(499,869282149525799048),(500,860288145685758111),(502,549703412597448901392638066830),(503,1031445275376517253),(506,1616854395546017857),(507,111225344855152481960271920),(508,11806425149670294986793),(511,99517749035161),(513,1441214007527841809),(514,11437445230550093045801),(515,93695551328666361425813529),(516,210014103412795),(517,1121518367771648162),(525,7932955736241568268438),(526,1080948030724882448),(527,1612350795985772611),(528,1387137825644060713),(529,15385052987364376748073),(530,887298196832829572),(532,950348591616016516),(533,932332544510337159),(535,13134550210374361784393),(537,1153058409979240617),(539,981897979001733253),(541,125358017388676),(543,13208377720165357969481),(548,7261909808262209505806627541467208),(550,122059750613137),(553,126458200178887),(554,32947139713126520039424028),(555,126457663250566),(556,126458200121478),(559,136899465904180),(561,14429905055),(562,69517404073944176476626992),(563,1108007568822427783),(564,111225344864159680946511889),(565,15053020595190753755202),(567,229255422976060),(569,132505916678289),(570,932334193106534532),(572,2150098843603716459575852614696964),(573,8080520668986331078804),(577,468429893161066573),(579,4280058992002609700893),(581,9187509969790390550692),(584,140752388202656),(585,8523395679379461947524),(586,35063018219430295808540720),(590,130302598029444),(594,13208337187768711651407),(595,2150170653798176453410861072367660),(598,128452427041132916653998094),(600,140752254001312),(601,120960708747417),(602,8117499742019411763350),(604,77380144848943670346965168),(612,111225344864161882050240585),(623,2150150844642001512495151921020932),(624,19275712700806748665472476677243322387),(625,4058752127206357917734),(632,89464680084040121072164881),(637,1072091135268264128056886992937),(640,135254628819079),(642,1711431637323735131),(644,108202919607636519708975187),(645,33854018585804027250196524),(649,122060220711062),(652,3121521),(653,8191322758108935544991),(655,1117020816129425449),(659,3984911086824330600465),(661,68916520278391907861708864),(663,32038858784290777862602780),(664,869296994543542434),(665,4058576463180920496153),(666,9076834032590347944070),(673,63472847843850045757980224514203009068),(677,7564047874715941011591),(680,34155954856778656981172262),(685,262472003637517751443241058334),(691,9150553446643297149060),(692,963857185367072791),(696,391848904460853265),(697,9076622340864584368191),(703,135254628819094),(710,508963387104223285),(715,6641530511650326749316),(716,13134590744420476813348),(718,99515802632216),(721,1062975421308903557),(726,3948067158065498464297),(727,423368605099614233),(730,633898146602654646518383493313),(735,4280058992004488757279),(751,4807218309288126434792188384878617),(753,1026941675414102148),(759,84122706968709),(760,208914457518133),(763,486424497440940057),(765,15384863813639971708954),(766,1819512527936544812),(767,120956547833989),(778,131957301805228),(779,130307430383805),(783,108203030288100962167283753),(788,8523265057398753345686),(790,74357830281905344559308966),(791,1900515987556021394367844024781059385531428267298197225478),(793,131407076245678),(795,131957301805245),(803,943345372842998735326683996233),(804,130870057143776410199203876),(805,72846340956972236466946222),(807,131956697047112),(810,495431696829882393),(815,122060220588185),(820,1031444175529820365),(821,138003609215111),(823,963875878273024025),(825,136904634491095),(835,125908846616709),(837,1153058410315260133),(842,11806425149670160539665),(843,126034501659974903404077097),(858,1751936540138848260),(859,1396146123605008409),(860,1769950938648330244),(861,1787965337157812228),(862,135802303979684),(863,1751958533056086060),(864,1823994134176776196),(865,1842008532686258180),(866,77682671420237203461447816),(867,229255959904316),(868,23019110462),(869,508963389520265281),(870,3514653),(871,3547445),(872,128107198849172),(873,15384863813639971684378),(875,6267551802866851510218861801078828),(876,1396146124611772457),(877,63475357754257671850197139),(881,10367538570177045381128),(882,3514649),(883,3547417),(884,16712007863),(885,279807698175881494110893752361),(886,3137895),(887,262470492037476332793191841836),(888,3547421),(889,105016045478050),(891,3514655),(892,3547423),(893,127008022913159),(896,92919001432209),(897,402911604467305548626650698080924291088388),(898,3252519),(901,3449129),(902,3481897),(903,3547433),(904,32039965719552235623956508),(906,1783483730447679532),(907,1878064822865248306),(908,1819512527466643500),(909,1842030525603495980),(910,1896079221374730290),(913,257509664014224383754369138696),(914,169882331873340),(917,169882130620476),(918,11474343214599618478088),(920,1950104272545177622),(923,7896075746796993429534),(924,1085498367919267985),(925,108202919607636519910301769),(926,68916889231285583149793437),(931,3547457),(932,131951194325124),(933,9076622340863711936647),(934,13208364209366677250121),(935,391848904930615321),(936,3318087),(937,3318105),(938,1062977070778040357),(939,15053034108739421585474),(940,1026920232118288516),(941,262470492037476332793527459884),(942,120958427103380),(944,34154552760099022364385300),(946,990905728213704849),(949,3383639),(950,3449175),(954,1026900988382969956),(955,824242854582845526),(956,140751448309855),(957,864771401797632064),(958,67103316016394208050987140),(961,11806208974137992618001),(962,8560329705974398378119),(963,963850593599782998),(964,819735405523927094),(966,3416421),(967,3449189),(968,3481957),(969,1860034478551244831),(970,255046176679795866753950859272),(972,3449191),(973,3481959),(974,87971467567254),(977,117660629598233),(979,1035908187637710950),(980,103366241173657),(983,508963389520085030),(984,3481969),(985,684627416702812184),(987,1860050424355766322),(988,115154243070420634778779670),(989,657604719426961424),(990,80273342496840),(991,3245564391574844022756722897920036),(992,8523422702630050873492),(993,6752192951792697843736),(994,15975551421770813849608),(997,968374535937269895),(998,7084373967159050666048),(1001,235301662851125),(1003,3137893),(1004,1031448572636463213),(1013,1153027620231053465),(1014,215421213909605466986906886161),(1016,100617461989529),(1019,1396180210076278806),(1025,210014103412791),(1030,1153027618216845361),(1033,14765432965),(1036,1121514518809403542),(1037,126034354072493372836585513),(1043,6004316231099598000573751083728900),(1047,72541452851137800863531140),(1054,419247152002633912475140212974032112369668),(1063,1035946124077375622),(1066,16644751512),(1069,170981642264670),(1070,711649014467035166),(1075,74357424376962979915284614),(1076,14905446623357811671084),(1079,197369921331294),(1082,8080390062947265814670),(1083,118210789040263),(1085,4058752127208975163439),(1086,8412530547011919970441),(1087,4503234731599910820776388678795406),(1088,136354073264332),(1089,10939588632),(1090,7268841412844082880644),(1091,13208377720165559099433),(1093,13577312600538359537681),(1095,208913987674157),(1096,8892199937772761645215),(1097,968382783818088601),(1099,1121522765482082451),(1100,16644751385),(1101,8523251546600273862791),(1102,8117382633035467374724),(1103,4058675545121031979039),(1104,77379812613877415105822880),(1106,5829873724570430832665),(1110,1116993323170717828),(1116,1107986125795016852),(1119,1040449723704950919),(1120,1080963426908545158),(1121,131948912238617),(1122,508962287257034793),(1123,14765236371),(1125,1080969473349263401),(1128,1080982120351064196),(1129,932334193576419462),(1130,13577312588993487282217),(1132,12148088979),(1133,11437373174605322534943),(1139,89464532510089730620424200),(1142,864783497901350952),(1143,9445602263833949544608),(1149,250083535267882063511752671273),(1153,47832447229983),(1155,34155881038259569813610525),(1156,963875883843239997),(1157,1607818055877165076),(1159,122060220457095),(1160,135802840621203),(1161,136905372770519),(1162,616563055420211386168579899444),(1163,121509860671528),(1165,1121502420355907656),(1167,136349240836228),(1172,15089733919010300411908),(1178,108202919607636518030991401),(1183,1396163717401862163),(1191,9076622342513583448217),(1195,11806208974138932191261),(1196,210013029589023),(1197,287236245327382478658266857508),(1198,3383607),(1199,3416445),(1200,851279847053607069),(1201,210014305050686),(1202,1441187617638162449),(1203,9150274186628532019249),(1204,7674566190327676313649),(1205,1396149973036736534),(1206,11437373172956055117855),(1207,3383679),(1208,3137917),(1209,4280059004099251109919),(1210,689133764974657566),(1211,35063018228440244043874384),(1212,1387137825643929625),(1213,470472529889346915496453349511),(1214,87421443293320),(1215,13208364209916567396422),(1216,120960373399705),(1217,136350246895646),(1218,3121473),(1219,3468280653922062172192),(1220,21542715454),(1221,689133215487098910),(1222,1153039715999948945),(1223,1049444273005002792),(1224,11363649245956488470569),(1225,968380035039117471),(1226,255046176679795867854066466838),(1227,869298643609600052),(1228,115461861375454321318961255),(1229,210013029670967),(1230,391848905735921689),(1231,391848904930623519),(1232,4169459613248996737062),(1233,2629943),(1234,4169419074804096884767),(1235,135802303979668),(1236,999917328065290393),(1238,148380726276937133354443399985792811409452),(1239,122060220211335),(1240,1441187618913247257),(1241,14130714927699797540944),(1242,9187347844052095877277),(1244,136349710721076),(1245,17181909207),(1246,130307430523052),(1247,17180573768),(1249,17181909175),(1250,103366241001619),(1251,12617949331),(1252,14765711508),(1253,11437373174605322559519),(1255,14094467229),(1256,3416373),(1257,824254950418931862),(1259,118209782268051),(1260,963858841211682880),(1261,115458989695109),(1262,86321931665544),(1263,118210788843673),(1264,3383655),(1265,131951932645510),(1266,1121518367771467933),(1267,255046176163273525740431646761),(1268,14020966711676054781997),(1269,232751467765222564116929134614),(1270,4169428067158266871840),(1271,968374537346662550),(1272,10939998260),(1273,19647332235249081842450464),(1275,4280058989255239958548),(1276,15302303891),(1277,4280058992004488945696),(1278,208922041884788),(1279,35062243262500773443289126),(1280,13134545706772720951337),(1281,1396151622304153638),(1282,136904097587350),(1283,2398346975799809458208),(1284,4280058992004623204384),(1285,8892199938873548357792),(1286,77380144655277889642840224),(1287,9076816018191838306482),(1289,824258248953725061),(1290,15532901661179784798246),(1291,423372453524684838),(1292,83572547723273),(1293,896315842521899142),(1294,10957874947021486030896),(1295,229255959773244),(1296,9445602257235940229279),(1297,11363716799950899028004),(1298,100617461989524),(1299,8117513257767505510534),(1300,1396149973036736550),(1301,62871706505693199774892168),(1302,100615985504392),(1303,75262384554053699334561942),(1304,1396151622304178214),(1305,107598124629397786098835497),(1306,1085473625350619293),(1307,9076662876011016405140),(1308,1080989267109191734),(1309,10872922265),(1310,287221736446443471758726266900),(1311,16644808910),(1312,486424497441079328),(1313,1121528813131661457),(1314,77378373754332164943773841),(1315,77378373745326065200660625),(1317,1153054010657964239),(1318,103366375415972),(1320,3547447),(1321,1080990361453142057),(1322,1026940575902449812),(1323,1396163716931960851),(1326,815249400767201437),(1329,103366375415941),(1330,99517749108884),(1331,227056735281214),(1332,389300641935232441916208542080267184160785),(1333,1441187619047473181),(1334,4280058992004153344029),(1335,11437274089914821238809),(1336,819741999438700567),(1337,11437445226701668032534),(1338,14093623317),(1339,1044961022799282309),(1340,4280059004099116851231),(1341,3394493676527376711712),(1342,176479200403518),(1343,62870636653085369849487502),(1344,1080948033208762500),(1345,125908846542981),(1346,119860794368133),(1347,106113676853272),(1348,127556302217379),(1349,8117288052495154815109),(1350,87971199107205),(1351,13758529669),(1352,208914793406556),(1353,135254830145686),(1354,208914793013293),(1355,864776894657568821),(1356,7084410011351044554900),(1357,4169450606599632306224),(1358,287228385538451353318900097044),(1360,990910129481449631),(1361,14765162565),(1362,990910129414660256),(1363,14430011540),(1365,14130714927699528908848),(1366,1441240395807178812),(1367,210012559908895),(1368,9187334333252542603411),(1369,89070979195028),(1370,815239503753126021),(1372,89464679944432381115809817),(1373,855784545857036423),(1374,210014305050718),(1375,896314743211597958),(1376,4169459613798282952752),(1377,932349587141869713),(1378,16712122561),(1379,136905708413160),(1382,105565935476894),(1383,2251609940427009059498380134727710),(1384,963857191877664901),(1385,16711868609),(1386,196270611071036),(1388,127008023134415),(1389,135254628819142),(1390,1117010917370028164),(1392,1108003719121936531),(1393,74356280534697629862477956),(1394,1126021967331451037),(1395,33551491928950896100589612),(1396,89464311009554755215458329),(1397,2292174759634017162358106211352617),(1398,12618018854463328534550),(1399,91819959591047),(1400,508963389520183334),(1402,210012559826975),(1403,15643230826159879274527),(1404,1035947774888738918),(1405,9187347847901191864477),(1406,106113676853276),(1407,13577312604388663361577),(1408,1153054010657857696),(1409,1153039715865460895),(1410,1153054010188095648),(1413,104465886683271),(1414,31133566403653505653219348),(1416,1040449725516685447),(1417,103366240837765),(1418,1080981565830127687),(1419,135254359924889),(1420,9076843046387410083975),(1421,115461875736729),(1422,35063018219430844960473136),(1424,122060220711091),(1425,118210654806169),(1426,9445602248435887300709),(1427,981897982156013608),(1428,1040432131183132807),(1429,9445818439364506919072),(1430,8855256897381701705751),(1431,108202919607636519171989542),(1432,93091567993669817861308421),(1433,864796144500588702),(1434,4280059004099452436511),(1435,105565801275548),(1436,1031423832416747653),(1438,1108016912255041711),(1439,1107986125795221654),(1440,13208364209916567396390),(1441,1040435979809628310),(1442,106113140949128),(1443,963870386419851397),(1444,14765711493),(1445,8892402622299001897102),(1447,176479200387132),(1448,1157546610537955464),(1450,96718234826097955610812433),(1451,14094420458438885359667),(1452,74356059173768746019111074),(1453,66497856797758229383905413),(1454,13208332683068834390054),(1455,8855301943827497287845),(1456,100615985504404),(1457,8855121781692070961176),(1458,16711688375),(1459,127008022716569),(1460,16643711001),(1461,107598678076773038438522916),(1462,1121500773102297223),(1464,1080947483116970008),(1465,140752253083681),(1466,103915929854108),(1467,1153058405080047668),(1468,119860794368072),(1469,135800424702085),(1471,68915856087475428927258678),(1472,3210026235789811384351),(1473,819740898450972726),(1474,1035913683047817277),(1475,85766739337277),(1476,7896021713497137275014),(1477,210012559884319),(1478,1121500773102297238),(1479,140754200363223),(1481,16712007895),(1482,8892118861433455886476),(1483,34155991781784304673587217),(1486,103366241173637),(1487,11400231966485950660616),(1488,279807093713003218589962240020),(1489,2150190453584585897409895756611588),(1490,34156213156235533949059120),(1492,11806425149670160670752),(1493,35061247115800046077345812),(1494,227055459819551),(1495,67103020661321796974485639),(1496,1117018059497611305),(1498,108202698242201285109932073),(1499,100617462030469),(1500,92919001415825),(1501,120960373399709),(1505,14765744324),(1506,549703412597462412191520178318),(1507,210013029621791),(1508,11806425149669824995345),(1510,115758115495227372037423126),(1511,13134590744420611301444),(1512,8892123361184792559752),(1514,14429888669),(1516,1117010915759415428),(1517,1720550983878541359),(1518,7895895594564756512854),(1519,7895967656007152246870),(1520,756690503667785768),(1521,89464237222577361335427080),(1522,262472003526792244406432153644),(1523,5756032705080064180249),(1525,4169428086949476229161),(1526,4169432591648615227430),(1527,4169432591648615227433),(1528,887312492832915590),(1529,136904567087273),(1530,107598678058758090038738980),(1531,131956831281231),(1532,89464348029139843910148101),(1533,125908510998661),(1534,11437229051169768464409),(1535,2271899778577775274351287710793772),(1536,257511175503540295367743766536),(1537,9150584977888808198276),(1538,1724914395572043808),(1539,423374103261970464),(1540,49186425787276915460773513362661474312),(1542,123615100264526885496700934),(1543,14698324121),(1544,108202698242201285311119367),(1545,886432171444096440866301599782),(1546,125358419640452),(1547,8412679160296561352741),(1549,609133602644441514852582883474),(1550,99516071092357),(1551,869294794445602846),(1552,2941239),(1553,4280131049598661132320),(1555,74356280534699279129976981),(1556,9445602259978007330832),(1558,35365138975855109248172054),(1559,13245154096577637564447),(1560,13208364209916566986790),(1563,255035295425001063863829135382),(1564,2109625634075198725154377962881032),(1566,13208377720165559361609),(1568,72845455265533977341075596),(1569,88520954216476),(1571,116010624778388),(1573,130307430326404),(1575,7674638256168252850309),(1576,1117012568382750917),(1577,208914457567285),(1579,136905372795073),(1580,515044718053547161499015979150),(1581,35063018219430845698768976),(1582,210564060848188),(1583,6198822165229935296552),(1584,50781046356995107414229032),(1585,968374535937269908),(1586,1108003719927292057),(1587,6678405983748827086872),(1590,54407417789278550237913143),(1591,56628540252207),(1593,122060220588179),(1594,210014103363639),(1595,9076834030390988685446),(1596,11363649242107862130708),(1597,87421443252359),(1598,968361891083649159),(1600,87971199090823),(1601,8412530547011919970436),(1605,9187302805307445731481),(1606,1085497268072390820),(1608,6752265023136403062824),(1611,74357424264358147099312296),(1612,609123930057148854216512536616),(1613,4169450606599632306256),(1614,14765711556),(1615,968389931113570457),(1616,1035925232349929606),(1618,107598678099293235598630948),(1619,111225344864161882050388047),(1620,1031424932129742981),(1621,1396151622304153622),(1622,508962287592579113),(1623,711647910324084761),(1624,14765670533),(1625,1121518367771467929),(1627,11474167580812160262173),(1629,508963389520199728),(1631,11806208975238779346969),(1633,100616052613267),(1634,16712081640),(1635,9445665315326499479702),(1637,9076870068535266394247),(1638,869282149525799060),(1639,106113140965524),(1641,74357461301979076927676551),(1642,129660762420795607546544150),(1644,1108003719927685270),(1646,14094540948),(1648,237502296981564),(1649,9076766458802244731033),(1650,19647332235249081641074710),(1652,1108007568553951367),(1653,16712007873),(1654,87971199082632),(1655,15369609364),(1656,136904097587335),(1657,16712081637),(1659,136905372770497),(1660,1121522765952377038),(1661,136905372795095),(1662,1108003719927357575),(1664,14094147732),(1665,14094147737),(1667,87971198992517),(1668,120960708944025),(1669,968373436022988947),(1671,196275644276839),(1672,1441187618107940889),(1673,34156176199688194714189870),(1676,1153043564357755033),(1677,118208238657683),(1678,106113140850821),(1679,14094280846850437333102),(1680,3800484172986658979881),(1683,26296534923593984560726041),(1685,196270409703486),(1687,2150190453584401461496005454520324),(1688,100616253898804),(1690,9150274191577006022788),(1691,1116993323573371012),(1692,55314223014629288371585052),(1693,136905372393641),(1694,4169432591649152155686),(1695,2150170652891482066175843270770732),(1696,1116980129031184516),(1697,136354274590877),(1698,136354073288849),(1700,136354408792223),(1701,1116985626589282441),(1702,716156463525953590),(1703,92919404109959),(1704,16712081577),(1706,93393320049403090404974596),(1707,209464549236798),(1710,1873531533537984534),(1711,111225344864161882049978405),(1712,815247201408360596),(1713,108203030288100962167349295),(1716,210010882039847),(1717,1080951332012171376),(1718,4828269243116819972885765104543256983550181382),(1719,1112516666678870180),(1721,69289579402852891287114965495422181477),(1722,136905708314793),(1723,1117025213370474700),(1724,140753663271072),(1725,15348154995619142377510),(1728,1121524411662205030),(1730,140754200338601),(1731,227056735281246),(1732,7084265880767993774144),(1734,2292174748148336360236650099695622),(1735,8043721780620946448424),(1736,92364815532057),(1738,1121528814003601508),(1739,9187527987483609169974),(1740,756693252379574302),(1742,1116979574845399063),(1743,1117018058960478249),(1744,1117024664284897353),(1747,93695551441256352915464217),(1749,107598678076772488547999780),(1751,423374103127711776),(1752,945817323322278858333910212652),(1753,756683909819277361),(1754,1153054010523639967),(1756,824246703410585736),(1757,819741997962616886),(1758,1153042464845832345),(1759,13154623641),(1761,1035947775090065607),(1762,105558955261977),(1763,100061397041177),(1766,16644243543),(1767,135252212474006),(1771,125358352932996),(1772,423374103127523359),(1773,11363716799951167463444),(1775,9076748448252361490582),(1776,1004420378809450654),(1777,89464347903048400192700433),(1778,125908712800453),(1784,62870046294216368882516103),(1785,1080948033208762480),(1787,116011228913830),(1788,108202661339699891323461673),(1789,126450683011097),(1791,131956831232041),(1792,131956831748201),(1793,1080990367291875392),(1794,1153054009650839711),(1796,596749970605233053198351302801),(1797,4219253766397522424581977686638737),(1798,515044718533180521813973803150),(1800,1720437186975457367),(1802,1860034479222349855),(1804,2150158270771006118245676999884844),(1805,819747495520755752),(1807,125906229543045),(1808,135254830145734),(1809,7932987261437885997188),(1810,3394493676527376662550),(1811,262472003526792244406902038574),(1812,196270409687100),(1814,13758783636),(1816,4169419059958877970480),(1817,4169428086951154098241),(1818,508962286787174429),(1820,4169428067158266970153),(1821,7895918115861831000198),(1822,136905372475575),(1823,4169428086949341995044),(1824,1153047963343839392),(1828,1387137824704405529),(1829,1121528813266370767),(1836,4169428067158132711472),(1837,2109551357672841570808838131785745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8343c6867516d5 0x1f6c491864f0b86 0x2af45f986e9149a 0x1534010892511ba) (w 0x96c1cf80030726 0x26d4478425b9256 0xb40f2825b11ba 0x1a3c13d830c84b7)) (q (w 0x10a45bc82990152 0x204c6b08665188e 0x151c0818bbb0406 0x1fec054c1f111b2) (w 0x7942c68bc90006 0x1f8c3a3825b005a 0x15340108925157a 0x361449142999256))) (q (q (w 0x1abc0f982bf964a 0x2494016829911e2 0xafa14cc92b0042 0x7bc2c688f10d5e) (w 0x249414c881d08be 0x84016892b04b6 0xa942fe402d9aa2 0x258c652863d0ea2)) (q (w 0x25bc3c787b10892 0x1f243e787d1094a 0xfd42c58a9112ee 0x96e2e286030c36) (w 0x33ac495858d11e1 0x84492845f1aa2 0xa665f988dd0bd2 0x2a441f8b87197d)))) (q (q (q (w 0x1f8c3a38bc90ff6 0x186c4448803079e 0x844928d511256 0x1f6c1758d728153) (w 0xdfc4b18cbb009e 0x19d45b682510786 0xcf4491864f0f7a 0x237433f8bf3176e)) (q (w 0x8449288d90152 0x20f2054cd511256 0xbcc38e86cf069a 0x1f543e7821b054a) (w 0x38fc10484470a12 0xfd436580ab02ce 0x1ba449185c30b16 0x240415588dd17e6))) (q (q (w 0x84492861b124e 0x17da152c39f0cee 0x118c5f9885f0c9e 0xa942c6892111ba) (w 0x8449280a90006 0x217a054cd511256 0x2c940df81e9120e 0x361446e883f1246)) (q (w 0x1abc5b281c7137e 0x354449580a911e2 0xb60108925005a 0x2a635781f71649) (w 0xbf44b784090489 0x82402487c905e6 0xe7c3658c5315e2 0x186c05488f10b1a))))) (q (q (q (q (w 0xa6449589230c9e 0xb440e845f1aa2 0x98c0108927124a 0xa6629f8bc2805b) (w 0x26c2152c547118d 0x1452155c3d514fa 0x64215fc4ed026a 0x2f9a0c8c31d07ba)) (q (w 0x111c6c642c9839e 0x4d409d877a85b3 0xc360f88a4285db 0x2c9a1a6c3b70005) (w 0x366410580a51c0a 0x2a721d8c3f310a6 0xc60a83a901aa 0x147440882a716f6))) (q (q (w 0x199425885471066 0x18d401283dd0d1a 0x2d9445389bb1162 0x22cc33a86ad0762) (w 0x32c42f142a799e6 0x199415389170b12 0xa9e67986ad0d1a 0x7dc1d8c51d1021)) (q (w 0x1ab44dd88b1054e 0x33b2012c635004a 0x10ac17082a7810e 0x16142c3891709a2) (w 0xede6f284f485c3 0x151c17043fb922e 0x2dec1fd84b10aca 0x1a442f6851d1022)))) (q (q (q (w 0x84346820b0cca 0x7a435780251176 0x8472080f285c3 0xb84458856301e7) (w 0xb8645781e90d5e 0x1b243f187310a1d 0x110408d855712c6 0x10561ee8021116a)) (q (w 0x22ec20a89bb1161 0xb8442986af004a 0x964578b65114e 0xb8611583b506b5) (w 0x333220ac5c5179d 0x2e7400144278256 0x18146af85948893 0x30c6278088889f))) (q (q (w 0x11f61018d8e88bb 0x151c07b84350b06 0x1fbc41988111b7e 0x6fc0e581c50392) (w 0x4240e28e2488ff 0x151c5f08cd91066 0x13dc4548537122e 0x139445e80250cfa)) (q (w 0x714072448590a6 0x22a401288bc8913 0xd6407b88330912 0xd6642988b7090a) (w 0xa242cbd50005 0x23b41cf81038206 0x8445a44899152 0x126e45d86b30c36)))))) (q (q (q (q (q (w 0x287a252c5611c95 0x3d400144a98cee 0x12ee5c6800281eb 0x320a1a0c3410005) (w 0x19c4260c68f0b36 0x204c4c084fd0cca 0x311a276c0030eba 0x199427e88130982)) (q (w 0x22ca260c4f70ce2 0x307462f44ef8bca 0x13ce001816302ba 0x15061cf867713f5) (w 0xde201ac1cb0069 0x78c0948ab118c2 0x16ce53180028b37 0x6f414880a702dd))) (q (q (w 0x2a3a0b7cac30376 0x3644458429181f6 0x88611080028b77 0xa1adc35b0005) (w 0x8a4001435f86be 0xe061c080028453 0xa1aec35d0005 0xed400143af875e)) (q (w 0xd861b08002876b 0x41a1b1c3630005 0x3fc00141078692 0x3b6076800281ff) (w 0xa074c0e90005 0x3e400140f181e2 0x416082800281f3 0xa111c2230005)))) (q (q (q (w 0xd241e0433d867a 0xcfe19f80028783 0xa1d9c3b30005 0x8ac0014225844a) (w 0x8be1a4822e8457 0xef2119c3490465 0x260400143bd8692 0x176e52680028b83)) (q (w 0xa2fac6c50005 0x289400145f992c2 0x181659580028bfb 0xa307cb130005) (w 0x2c8c001461d9636 0x18e653280028c63 0xa327ca990005 0x2cfc001467b946e))) (q (q (w 0x1b1659c80028d4f 0x2dd2364ca450005 0x227400146d58692 0x1bfe5c480028dc3) (w 0xa389c87d0005 0x27e400147318e7a 0x1d4652e80028e7b 0xa174c2e90005)) (q (w 0x30a4001475d96da 0xeee1dd80028ebf 0xa3b1cbf10005 0xffc00147679a16) (w 0x1dbe684800287ff 0xa1c7c38f0005 0x23640014771956a 0x1e8650d80028ee7))))) (q (q (q (q (w 0xa3d2cbb70005 0x32a400146bd8d7a 0x1fe645c80028f8f 0xa41acb430005) (w 0x2714001484998ce 0x21e6505800290e7 0xa43ec9a70005 0x168c00147a98f52)) (q (w 0x8b611680028b47 0xa444c8910005 0xd242cb4891944e 0x22761a48c6c8b2f) (w 0x152a45cc9c70005 0x253c001454b8692 0x16762ce80029193 0x662460c8c10005))) (q (q (w 0x387c00141998692 0x233660780028693 0xa467cafb0005 0x311c00148d993de) (w 0x24f65098002921b 0xa4a3cc270005 0x1fc4001494f983a 0xb9617280028fe3)) (q (w 0xa0abc1570005 0xa3c00142b38566 0x1d663ac8002851f 0xa409c8130005) (w 0xb8400149539776 0xe260800285c3 0x156a260c6af0b0d 0x83c1a749618956)))) (q (q (q (w 0x4e4099878692ef 0xdb436c82729303 0x38459842738666 0x28a41eb827281c3) (w 0x210236cc213041e 0x24c44bc81910e6e 0x266239bc3330042 0x1c343f18ab905d6)) (q (w 0x24cc36c873314a2 0x84498823d120a 0x1cde35789210e6e 0x305c39b8cf7126d) (w 0x25e4420473784c6 0x25745fe8861033e 0x24dc0468ae90e0e 0x24c411e8333111a))) (q (q (w 0x1aea0cfc7370042 0x1ccc38a870d00ca 0x2414499827318de 0x3640108931047a) (w 0x108414a80e106aa 0x1cdc0cf85cd0cee 0x19619980211262 0x257438686d915d1)) (q (w 0x8f403287210e4e 0x3665b2893880cb 0x97a070caef0f0d 0x5841bf8aef04ea) (w 0x2ea42548740833f 0xb5416f80c284e7 0x5e213ac5f903e2 0xc144c341798a5a))))))) (q (q (q (q (q (q (w 0x13941db435587aa 0x11c42368a3f076f 0x1f6c4af81671286 0x1cb41b644718d4a) (w 0x11e403486c08a5b 0xe9c10c8e3e80d3 0x1b062b08a3e88f3 0x2a0a36cc23d14f5)) (q (w 0x257c629472d81f6 0x21b41f1882a8e6f 0x269e69584149333 0x26ae29d85250ab5) (w 0x2b3a0bdc2ff02f5 0x8447f49b58a72 0x26fe590835e936f 0xd7a3b8c1f50ee1))) (q (q (w 0x136422e49c18cce 0x239e10788e6938b 0x271e199839d19c9 0x24da4e6c3cf17d5) (w 0x17b2089c6ab0226 0x1994346868f0d5a 0x1a324eac02109f2 0xd443049ef9382)) (q (w 0x24c46798b61126e 0xcc41af49f58042 0x1c1c4ae8a311406 0x237c11e89f984d6) (w 0x8449882ff13ea 0x14b24fac8b100c6 0x8f449b83330606 0x237c67989ef0212)))) (q (q (q (w 0x23cc06c86af199e 0x24843fe85cf13ea 0xc40408bdd1162 0x844988063005e) (w 0x2764683452d8016 0x2ee45cb87fc93eb 0x9244974a0b8b96 0x1ff45a3884117e6)) (q (w 0x57c5dc81e303de 0x354449b80fb02c6 0x24c2124c9f5005a 0xd617f8021006a) (w 0x24dc508c6ab1385 0x21845a387fd006a 0x58c0af81e303ea 0xd612488b113ea))) (q (q (w 0x31e4e8895f018d 0xe1a01ac0fb0069 0x218460b839f0396 0x3645b085fd11e6) (w 0x2f743fe8031005e 0x24842e7852d0016 0x24c401a80811162 0xbfc4fc42498042)) (q (w 0x1ff4018802f00c6 0x24842e7800b17ba 0x22c412488df047a 0x8449880350102) (w 0x9244ea88f28493 0x14b40408033005e 0x8c5004033806a 0x3554386879104d2))))) (q (q (q (q (w 0x8f41cf89910e4e 0x270c46f40238b92 0x22c460b81130046 0xfcc49780211262) (w 0x222c38087fc8047 0x1ddc30187370f5a 0x354449b802d0066 0x35442c68936806b)) (q (w 0xd446f80211262 0x8e49c892f0046 0x223407e8ab31211 0x3f4505403587e6) (w 0xb46a88937006a 0xd649780211262 0xd4089c0fd0eb1 0x8e49c80230066))) (q (q (w 0xcf41e18d5718a5 0x2d0411a837f06f2 0xd6301861b07ea 0x44a124cc5d12c5) (w 0xcc592893705ca 0x1abc0108931125e 0x7c4068d208227 0x24da172c6791162)) (q (w 0x44c1728d510152 0x276449780211262 0x170c06c88df0d5e 0x24e401188f319d6) (w 0x18fc26284c08047 0x1c3c6c387b50a9a 0x25f4031826b0e0e 0x105c430897505d6)))) (q (q (q (w 0xcc27183c307ba 0x33ac2e186af03ee 0x22c406c88df047a 0x24dc01089310c36) (w 0x36649c802319e6 0x186c089c3cf09c5 0x8f467989371bfe 0x8449889c311be)) (q (w 0x44a172c8f31162 0x3d43fc4113847a 0xe1e479839f1212 0x21841a281e301c1) (w 0xf0c1ea837d06f2 0x1ddc33f838704e2 0xc0430d811311be 0xb9435589370b9a))) (q (q (w 0x24c445880d911e6 0x24e401180330042 0xe3c5ef85f48067 0x237c47986630b1a) (w 0x24dc67586910d1e 0xcc6a885e917e6 0x24e401089310046 0x27bc33286d08047)) (q (w 0xce07e868d0d22 0x27ca06cc4e91829 0x8f427140e1873e 0xe1e07a816285cb) (w 0x20da1c7c1e91111 0x187c41e452d8752 0xd4c10782130cb6 0x15a446f45f5869e)))))) (q (q (q (q (q (w 0x139c0ec470194e2 0xe7c13941d989d2 0x8f4371815284e7 0x8e417744e7822e) (w 0x1f542d886cf047e 0x186c254869d0f2e 0x3242177c3a90cee 0x375a371c3810692)) (q (w 0x35e459347379bca 0x15643884777960a 0x139468145538aa6 0x20360f385828f6b) (w 0x13da41ec7ef098a 0x123e27e848f03b2 0x282445d867509dd 0x118c42983d50556))) (q (q (w 0x22d40e78e25114e 0x145408488a90042 0x20cc29b867d09ca 0x21c4205854711da) (w 0x229a277c8bd004a 0x2044095865f06b2 0x19f4272851509de 0x2ab43bb4359917a)) (q (w 0x12243f186ab0e8e 0xfec52a86a50bda 0x158442983d50aba 0x22a41ac854d0ac6) (w 0x22f401084e5004a 0xd6645e867d0d1e 0x1b3c36b87d51529 0x1a3c45e43fb8cee)))) (q (q (q (w 0x40c2a3800289df 0x229c299858d1066 0x22a440884ef0cfe 0x8445a861b004a) (w 0x3f427944ef917a 0x1ba40f188a70b1a 0x944548021116a 0x13b2277c4ef117a)) (q (w 0x14dc40884ed81fa 0x194c1b5869d022e 0x1e64457834b0cb6 0x1f6c3ee8a5112be) (w 0x386c2c688030fc6 0x22c401288a9114e 0x8445a861b06b2 0x30144b144f3917a))) (q (q (w 0x326441983c3039e 0x22d400188130206 0x19fc01288a90042 0x22ca001c33d117a) (w 0xff454883c30dc6 0x1f8c3ed874712be 0x22f433f80251152 0x2cdc2d946d7867a)) (q (w 0xf0c1c08c971922 0x20cc0e786d70d46 0x204400185370a8e 0x22a4438833d1192) (w 0x8445a861b004a 0x3242001c8bd0cfe 0x1344561863d12d2 0xf0c68981e7015e))))) (q (q (q (q (w 0x10243518e110fde 0x25bc3d8840317b6 0x1f543e487d10e8e 0x151c34e849f1066) (w 0x22a44558537122e 0x186c1ac88b1004a 0x19dc45e8021116a 0x20f431d44038006)) (q (w 0x1f443a387b10d2a 0x166c34d88110faa 0x15541e183d31a26 0x2af420486a31c22) (w 0x22c401288a91156 0x8445a861b06b2 0x100c0018677117a 0x166e27785c309e6))) (q (q (w 0x1d9406a848f0b05 0x196c3f7835303ce 0x1ec4457834b08d2 0x166c3ee87df0f32) (w 0xc33b83fb0806 0x186c27785c309e6 0x8445a88ab116e 0xd6445880251152)) (q (w 0xec44574003917a 0x22c42c281e30763 0x100e45e86ab06b2 0x2044247c3590b75) (w 0x133c2c381e309df 0x22ec3558403122e 0xec2001c8bd0006 0x23b41cf854709da)))) (q (q (q (w 0x22c401288a90006 0x271a001c8bd06b2 0x22ea1d8c3cd0236 0x229c4e186ab03aa) (w 0x1fbc419839d0762 0x20440fa84ed03de 0x9445481bf091e 0x214c45e83591162)) (q (w 0x135c23e44038006 0xff46d9848911da 0x1f8c3a383d5113e 0x22a41ac88b1155e) (w 0x22ba23ec8bd004a 0x11f423f88b3187a 0x22ec55787dd0f32 0x160c2c286ab0936))) (q (q (w 0x22a401088b50806 0x22f41ac88b1004a 0x3012201c00310a6 0x71423ecaaf07aa) (w 0x151c41988ed08ff 0x22a400188530806 0xd6445888bd004a 0x1c5c28181a68007)) (q (w 0x1a943f187db14a2 0x15341ac88b11c36 0x22d42c586750006 0x22f401288a90042) (w 0x270c5bb88a70666 0x100e27788b3117a 0x90c528893f1ad9 0xccc4cd8a170fc6)))))))) (q (q (q (q (q (q (q (w 0x229c70d8677073e 0x123c40889c316ee 0x22a401088b51156 0xd6445888bd004a) (w 0x100c2c880030a9a 0x10542448aa28807 0x1e3445d856f0156 0x9424d86a10fb6)) (q (w 0xc2a684030d56 0x122645e8021116a 0x1141cf837706a5 0x20440b6850f09da) (w 0x16c432d86530cb2 0x3804220873b0a3a 0x1db43cc8489115e 0x1f6c3ee86cf12be))) (q (q (w 0x15bc45d86a10fc6 0x153420186ab0936 0x22a41ac88b10006 0x22f40108025116a) (w 0x12412240039156 0x11611585da804b 0x2ffc14f84ab0811 0x5b601086728093)) (q (w 0x2be2115c2930821 0x2202122c8810042 0x2c415043598aba 0x1c62058c46d18b2) (w 0x1a61b2800100d2 0xc140018bb9100d 0x7141d843778602 0xb3e43782ce8763)))) (q (q (q (w 0x25744b78d691451 0x315c4a443db87b6 0x100e0108d8111ee 0x17e44398449123d) (w 0x2aec19e88a313a6 0x34dc07f893c8813 0x25c455744098812 0x1246d8448982ce)) (q (w 0xe2e19a838a891f 0x20aa24dc9c31055 0xd7224dc49b0d5e 0x1a72276c33d0206) (w 0xbcc01244ef94ea 0x3042179c5ab0b52 0xcdc10985f51746 0xd4c1a7865b066a))) (q (q (w 0xc1d483358b9e 0x3dc54a8d4b109a 0x57406a80fd01d6 0xcde4a8891d02c2) (w 0x7d447f8469100d 0x143c084833703ee 0x1ec41a586530cb2 0x1b3c4af876d0f32)) (q (w 0x1f8c3ed87dd0fbe 0x186c22085cb157a 0xcde49c882b1296 0x44a279c5d50845) (w 0x166e2e685038c36 0x16c60108931126e 0x1a8a245c2250915 0x4cc71d45bb9366))))) (q (q (q (q (w 0x17d63ae84bb0e92 0x6ae2ac80a30355 0x2d12329cbcd0d49 0x139407e8c1513b6) (w 0x5e43b346738046 0x1d8c212834d075e 0x109c318876f13e2 0x7dc640417981fa)) (q (w 0x10e4339442781fa 0x8c318842702f2 0xa26144800282f3 0x1062112c2250005) (w 0x2252189c6b10626 0xd041af44279106 0x1f43a4467381d2 0x1b8e6108bb48daf))) (q (q (w 0x247a38bc1310d4d 0x1b1a38cc125025e 0xff467287410cae 0x183e30781628d8f) (w 0xa1b8c23d06e1 0xcf43d447639aea 0x57437f835c8eef 0x7dc0bc84ff1902)) (q (w 0x784640882e8fdf 0x1fbc0f0860f0fde 0x23bc19f87a88c1f 0xd8c30781f70d62) (w 0x37942688e0c8c1f 0xffc11884f919ba 0x1b241718771119a 0x5c06889970622)))) (q (q (q (w 0x5e427f81470dfe 0x183c1d783b5069a 0x3460fb815d1902 0x7fc19481b5082d) (w 0x7dc0ae80d1051e 0x253c640808681a3 0x3440dac1f7168a 0x15e4058809a81a3)) (q (w 0x1e43ac86e119de 0x6d45a288cd00fe 0x34420786b103ca 0x183c1d783b5069a) (w 0x253c36b40b183ee 0x2c43588b450ee6 0x51e3b9814681a3 0x13fc10282771442))) (q (q (w 0x22844cb41b5876a 0x13fc0a341ff9512 0x27c41f0414782f2 0x7fc13e8417028e) (w 0x32040b1815d036a 0x3440fb83b502f2 0xdc2058c60f0162 0x55c5a240d18b9a)) (q (w 0x21e4091812d0e92 0x2c605881f713e2 0x5720a3c5570155 0x2c607e81f70162) (w 0x210a0bcc07d0005 0x24d20dac845164a 0x17340ffcabd0dda 0x49444b42778c36)))))) (q (q (q (q (q (w 0x2a4435427d8042 0x1a2054c02110ca 0xe5c38786490612 0x1e7c08c806f00ea) (w 0x37e44ca879513ce 0x8f42e383330882 0x1a60eb860d042a 0x29e429b85e30b11)) (q (w 0x6d46a783a910c6 0x305407580f70eea 0x2d945bd86651472 0x840fb86af0d1a) (w 0x8c31a80b10cee 0xd5a037c60315a6 0x46633b869d14ea 0x2b12037c14f00dd))) (q (q (w 0x10620dac4f70cca 0x18f417581f70d5e 0x6d407b883f0b96 0x1a641c983a90a6e) (w 0x19dc3e487ab0d36 0x17a443141b58162 0x262c09380a919d6 0x3ac07d874900fa)) (q (w 0x53c60a40a987e6 0x7f4640874909d2 0x2a40a7c149150e 0x2b4c01140a98c6a) (w 0x2af4054855703af 0x186c03781b512de 0x26c6a68cc680df 0x12445bd88570a7e)))) (q (q (q (w 0x1abc3468b651966 0x2b4c0118557150e 0x258c55e83c30a9a 0x1a7204dc6350292) (w 0x32cc0e385370a5a 0x2c433b86af16ca 0x35419a40a98a9a 0x42408f8ccf0a5a)) (q (w 0x110439d86590a1e 0x2a45b288dd11ca 0x186c33b8149031e 0x1db43f186cf0b9a) (w 0x1bc00187dd0f32 0x26c3ed895f152a 0x5da04dc1d70162 0x19dc4e8895f09de))) (q (q (w 0x24d42868abc8153 0x1cbc3cb87db06da 0x6d611e85cd0c36 0xe4c0da86650151) (w 0x8c357868d0826 0xf0c1ee8a8715a6 0x52404d833305ca 0xc2e6861b0162)) (q (w 0x2314001406f80de 0x353c540409b805a 0x1abc3468b7b029e 0x19a4122414f83ee) (w 0x13441538748836b 0x15942a38587175e 0x53c2f681b50962 0x2dec48188650416))))) (q (q (q (q (w 0x1abc34680230cca 0x238c56981f719d6 0x2c431a806f16ca 0x1e4c432406f8042) (w 0x1e9c63c842b0e42 0xa6448880d515f2 0x2dec21d8c151b7e 0x100c00181f71af2)) (q (w 0x19944dd802307e6 0x1a446ca85e50d1a 0x38f447183330d5a 0x2c4010806f1292) (w 0x3dc5bd8c14829f 0x1794346866503da 0x213a0ebc6ad0d22 0x279c42141ed8f96))) (q (q (w 0x279c3ba41fd906e 0x279c3ff42458f12 0x10ac00a42a78fe6 0x2a72184cd790416) (w 0xc466cb886307ba 0x18040c58739054d 0x2d746d5842f0472 0x1ca44f087910d9a)) (q (w 0x215c1a787210e4e 0x162c00f82150b5a 0x133c26084bd0622 0x14dc1848015093e) (w 0x244427a80d5048a 0x2dec21d8c150532 0x63c0fe81f71af2 0x38f405886770292)))) (q (q (q (w 0x19940fd800303ae 0x1a442f285c30d1a 0x1ab44dd80230882 0x62e037891b029e) (w 0x14b4421884700d1 0x8c2f2818b0752 0x75c4dd86910006 0xfcc3568e3d03f6)) (q (w 0x53c037891b0162 0x143c32c8bb480d3 0xf7457b83690f36 0xc435823d0aae) (w 0x1d240848d850242 0x1abc640815d182a 0x2b4c58a80230cca 0x2b140fb8b7b029e))) (q (q (w 0x2d944748ceb0b86 0x18ba0c5c06f00d2 0x2574386840514ae 0x8f40bb87210e4e) (w 0x7dc4a6814f031e 0x170c56980230d5e 0xea45b288e919d6 0x842138a3b1096)) (q (w 0x10406a80b10292 0x1bc034818b1be6 0x7ee6178b5c83af 0x1c8421884df0f6d) (w 0x162c1ab8bf509c2 0x2b9c29c816a83fb 0x14c440283850386 0x83410c827f0646))))))) (q (q (q (q (q (q (w 0x10bc3a6862503fa 0x19dc0c787910f36 0x170c48d8b15129a 0x212c1d488e90666) (w 0x52401084271476 0x2bbc02080d50162 0x2d94596807d03ee 0x37cc6a7886b0aae)) (q (w 0x162c56980230316 0x75c00185e91282 0x53c037806919d6 0x2841918804829f) (w 0x83410d821904fe 0x53c37a872706ae 0x2cb44a0855707ba 0x353c2f4807d10d6))) (q (q (w 0x37cc57781d70006 0x212c1d4818b01aa 0x8c47483331476 0x2b4c0fb8ceb16ca) (w 0x63c0378069129a 0x19dc0a48021084e 0x184c32640698162 0x4bc0fb816080df)) (q (w 0xe7c11085da80fb 0x84498414f8726 0x62e2e5894a82d7 0xcf42248b37192d) (w 0x6c4428dbe8387 0x202a0ebc123025a 0x20220fec1cf038a 0x1fa20fec1fd114a)))) (q (q (q (w 0x20b442e81d100fe 0x6c03f87e68437 0x48c10d81c50396 0x6fc0ae8c8102c6) (w 0x3f45b0401b81fa 0x6fc0ae401b8036 0x75a10dc01b01ea 0x52410e821b02ae)) (q (w 0x58c00d817f07e6 0x6e0df801b01ea 0x37c210dc67f0ff1 0x6dc00a818d09ae) (w 0x3241ba80511586 0x63605386650cc2 0x5120dbc0511be1 0x2e5426884d700be))) (q (q (w 0x2b407f808f189e 0x17c4e2874880bf 0x4cc09c824b05aa 0x1c4c05e4145815a) (w 0x102407f86c5011e 0x19fc0648d371a8a 0x5141bd8df70cc2 0x23e19e83eb015a)) (q (w 0x6ba056c33d0ea1 0x64c2198c970112 0x1aac010867f0bb6 0x7944518d3109b2) (w 0x23c056800d040a 0x2142044c33d0272 0x2b4047c80f0392 0x2b600d81bf0112))))) (q (q (q (q (w 0x2f643681c91055 0x21ac124848b10c5 0x51601088651a76 0x1364061804f08b9) (w 0x5140018e3910d6 0xf0c16e82e305ae 0x84432801b037e 0x218428e885e828b)) (q (w 0x2a120c9c85d026e 0x64c6278ad102da 0x1d741bd82d505be 0x13b41c985f9028a) (w 0x19fc047833d0392 0x6c0df8089017a 0x516355868c811f 0xd741c98e391052))) (q (q (w 0x19fc0bf833d1092 0xc1ea80211046 0x380430d86ea8327 0x208c26284d91052) (w 0xb5c06141af8006 0x2b440f8557035e 0x4fc02a804f0eba 0xf5405e80210326)) (q (w 0x6c044808f1016 0x2fcc410404f837e 0x208c2ab84410632 0x212449e40558042) (w 0x15440f813f11a2 0x13c0168d3b1052 0x22405e808f1016 0x13e0bf801b037e)))) (q (q (q (w 0x1c1c4f08b5d1039 0x172417f823504ce 0x834410800306f6 0x17f4362893d07d2) (w 0x207c42487b30c72 0x202c09e81390266 0x8433f81cb1046 0xcf410e882b0fca)) (q (w 0x13c0bf801b07e6 0x2bc40a2880480ab 0xfa41c9837b046a 0x1b1411484490ffe) (w 0x1eec400800d01fe 0x4e409980210cfe 0x1540e98caf100e 0x86a027c33d009e))) (q (q (w 0x74c40380558206 0x1544154089809e 0x156027801b0112 0x1aac061868b0569) (w 0x1c1c133408989b2 0x20a42e6830114ce 0x176c001820d0112 0x17e4028805704a2)) (q (w 0xf0c07f8849046a 0x86c411837f0d4e 0x20ac010867f0976 0x6fc1f9833d043a) (w 0x154027817f0036 0x186c3d580048113 0x3804432886b14ce 0x30c04984c507d2)))))) (q (q (q (q (q (w 0x9440018b5f0176 0xfcc3a4805100ae 0x3fc1e18021037e 0x23e2fc85db01da) (w 0x97c48a8037036d 0x13643558d3b0d16 0x1a9c2fc85db011e 0x12ec10d8dcf06fe)) (q (w 0xfcc19e80210cfe 0x72402a804f037e 0x2546f840378112 0xfa40b88b0b1a92) (w 0x136445180a70642 0x310404a8880811f 0x1984332825f0192 0x20d41bc8ac30812))) (q (q (w 0x24e04784d90702 0x17e41148873123d 0x24c04ac3eb07d2 0x252047c8a3011e) (w 0x17c48f40939146 0x199412f8ca10db6 0xe0441a83790812 0x17e04788c10126)) (q (w 0x2c2c0c6827510f9 0xd6a047c38106f2 0xeec03d8a7f056a 0x23c1f583e90bf2) (w 0x2405388751a8a 0xdc43688a300be 0x13c02a80890392 0x20aa01bc1bf067a)))) (q (q (q (w 0x38e2027c84d039e 0x202441188290746 0x210c1c9804480ab 0x211442580351c72) (w 0x1aac2e18055039e 0x94434680030d1e 0xfa4027867f06fe 0xcf459480130786)) (q (w 0x6c01b81fd0272 0xd425d804e806b 0x6c01b81fd0272 0x1162ce821a806b) (w 0xcf42ce864f0385 0x1ecc3d2867f0042 0x7f41f980450266 0x6c01b804f006a))) (q (q (w 0x31426c884a808b 0x1bcc71c8091005e 0xe4c1e183e90c9e 0xfcc19e84490386) (w 0xbe00188451062 0xcf41bf86a704bd 0x19fc010802e80ab 0x19fc01080551a72)) (q (w 0x1b2c6ba8842805f 0xb469d84411096 0x211433f8841005e 0x2bc4425402d8042) (w 0x354411a814f1086 0x236402a8a2f17e6 0x20c4422802d027a 0x19fc02281cf0592))))) (q (q (q (q (w 0x7f401a804f0042 0x6e00d81bf006e 0x109448f80210539 0x8428e8426805b) (w 0xb43c387bd1146 0x1a142b9402d884a 0xd609e8980805f 0x33e201bc021112d)) (q (w 0x7cc46740458042 0x17e080843680ab 0xeaa03dc6770529 0x79c3b2408988da) (w 0x24619e8b58811f 0x5f2049c5cd0c3d 0x19fc3a5409583ca 0x2ee2f9829e815b))) (q (q (w 0x25ea076c1f51515 0x189c43d413d83ce 0x53e2f98bfe828b 0x95a0bec6771139) (w 0x72c5aa418d8c46 0x6be22081fa8327 0x1d82005c00b0079 0x172400f403d873e)) (q (w 0x5660f58158803f 0x26b20dbc1cb06a9 0xe2440e41c38552 0x7ae34b842283cb) (w 0xa0fdc5eb0005 0xc6c0014205862e 0x87611080028437 0xa110c30b0005)))) (q (q (q (w 0x17a40014229864a 0x95e2f38002848b 0xa133c5dd0005 0xc9c00142758bc2) (w 0xa661878002852b 0xa13cc2790005 0x20400140838106 0x88e11180028103)) (q (w 0xa125c24b0005 0x93c001424d849a 0x94e1298002849f 0xa113c2270005) (w 0x9bc001427b84f6 0x946128800284df 0xa140c2810005 0xa1c001427f84fe))) (q (q (w 0xe1418002850f 0x8c212fc26304bd 0x98c117423184c6 0xa0e13185ec845f) (w 0x150a043c263010d 0x173417742638be6 0x2a9c4e78106853b 0xa7e11285a0820f)) (q (w 0xa7a153c2530b79 0x1a0c15342a984ae 0xad60fd8cc4854f 0x1d22164c749123e) (w 0x187216ac91f198a 0x5242138429005a 0x1e2216bc91f0042 0x843d3801f1422))))))))) (q (q (q (q (q (q (q (q (w 0xb542f287750cea 0xb2416b839f0e92 0xb2648f80690ef6 0x1394164802d020d) (w 0x41e28e808c805b 0x81e16482070f65 0x8a2016c02d0f0e 0x26ea16ac2eb17c6)) (q (w 0x1d243c382d78d56 0x338a103c91f040e 0x844a242e38d0a 0x1a447b42ef92a2) (w 0xa82184c0211046 0x2af210dc21b0532 0xe7c0bb42998fc2 0xc3e1cf89988617))) (q (q (w 0x81a188c56106b1 0x3e00c8015001e 0x1aac2488b0502da 0x184421a85a4802b) (w 0x1ac412b86508033 0xc5e26a86110452 0x136062804d0181 0x14f4183860707ed)) (q (w 0x1c6c35f87810e3e 0xc1e3578898818b 0x163c13387550231 0x59c34d89430c02) (w 0x240c05841198cee 0x24e441588eb10da 0x344a183c3070d5e 0x20468e43198a72)))) (q (q (q (w 0x58409682068637 0x2c2c103432399da 0x5e410343258646 0xa021aac323064f) (w 0x39c1034357844e 0xd666318a8d0f96 0x3be08080ef040d 0xde464f8cfd18ed)) (q (w 0x7aa1b8c1310d0a 0x5e403e41eb8c06 0xdd6041816080fb 0x23da1c2c0eb040d) (w 0x68c3524389936e 0x10a0c4c1890342 0x81a013c027079e 0x2e4a021c1270242))) (q (q (w 0xc0461c4121848a 0x81a093c5cb00ee 0x2b633884e9015a 0x17ba0d0c25f06f5) (w 0x89c53b41a38102 0x165a113c2670b1e 0x2d3c5d443ab9962 0x9da1ddc3a3039e)) (q (w 0x4ec2a68517087a 0xf86272867d19e2 0xfae27b89fd06b9 0x262a1fbc2831725) (w 0x8d4609440382f2 0x25bc55e8d1f0a9a 0x6f2204c61b13c2 0x1096289841380b2))))) (q (q (q (q (w 0x86a213c6e30809 0x86e17182870686 0x1cba171c4390c61 0x341c19144298152) (w 0x10ce383826a8647 0xa1a21bc1fb0d21 0x1ba221dc23505d6 0x88c1b1445d848a)) (q (w 0x2b4368446d81f2 0x122e37480fd0fe2 0x12465718877040d 0xfe082803f0bf9) (w 0x271a260c4e518ed 0x8941af44df879e 0x97a270c73d0682 0x4dc4eb837d05ba))) (q (q (w 0x361c21942dd868a 0x1f1c245437d8b9a 0x122e2e58d3c8867 0x4b60968123040d) (w 0x376a1fdc61b07f5 0x303423544ed872e 0x13be689860700f6 0x20413d8673040d)) (q (w 0x189c351427b82f2 0x84c39144f987a6 0xb4c253406b80d6 0x2b9c351897f0d42) (w 0x8642ca42d38b16 0x183456a86770c1a 0x12e210cc677074e 0x92c04844a7895e)))) (q (q (q (w 0xa22048c3b5132e 0x93402882a1043a 0x9d4127862c8497 0x12be2b08a4a849f) (w 0x1062253c4a70a21 0x934042441983ee 0x92e1258280810b 0x14d2126c4cf001d)) (q (w 0x35e400744b98a02 0x133c29f800e8a1b 0x7dc68c8d790b0a 0x82c582800e8a23) (w 0x682296c1e91606 0xc7c0048b7b0686 0x330c20b83250452 0x330c18d83548013))) (q (q (w 0xa5c28641a183ee 0x1594007431f960a 0x20401643438416 0x4fc46c402d82f2) (w 0x7bc1c3435584a2 0x14c626a800e870f 0x97a29ac33f06b5 0x2d6c1b042df85be)) (q (w 0xcfc50740ff81fe 0x15ce54683248a87 0x100202bc05705bd 0x205216fc3f90036) (w 0xe02200c8d70162 0xccc21043818262 0x23d405888208843 0x13ee1cf84fa8af3)))))) (q (q (q (q (q (w 0xe11282570005 0x81a09ac135040d 0x3600b800d0026 0x4e02c805d08ad) (w 0xb2200bc10107dd 0x275c05f405d81f6 0x139407e8cdc8593 0x115e1cf8a9687df)) (q (w 0x94c10d89d70059 0x95c119421b84ea 0xcc401786a48467 0x86e006821a805f) (w 0x167641185cb1039 0x81a2d0cc0311d5 0x16b627280eb1622 0x13062cb81990981))) (q (q (w 0x2e4a2cbc2670b3d 0x22444045bd83f6 0x242c50045dd819e 0x8fc27745e1842a) (w 0x211407b882289df 0x250c2ee89548bcf 0xfda2eec5d50bae 0x4c41ac45e98042)) (q (w 0x1e2c4b7802e8bd7 0x272465884c0805f 0x14dc33e802109ca 0x17b60fd8b8e8983) (w 0x6560ca83e31041 0x15341cf84ff1226 0x7c46f188008bdf 0xc7c38689250b86)))) (q (q (q (w 0xd3c3938cfb0d56 0x3542f782150bc2 0x102c64e89c9085a 0x7c6006839f0042) (w 0x1aac6de816d0a61 0x7c42de434f894a 0xe7c0ca41f18966 0xf8c43541958a9a)) (q (w 0xf8c43245319052 0x65429880ab1046 0x158c6f2854d073e 0x102c64e85610aba) (w 0x7c4006802109fe 0xb720cac5370966 0x4633e80210022 0x2a6c56084c71a25))) (q (q (w 0x135c00741f18c36 0xf5471c42dd89a2 0x36ea263c8291016 0x13461808e391cb2) (w 0x20da0cac1950981 0x215a26bc84b0b36 0x301c1e783d51386 0x16242a68563037e)) (q (w 0x5b400784d50b02 0x2502298c4a50d56 0x10b406a8de50bc2 0x32744e485610aba) (w 0xc922dec00d0816 0x102c6588577006e 0x344e1813109ca 0xdc58b8856806f))))) (q (q (q (q (w 0x166c71c83c307aa 0xde298867d0b7a 0x15842ae8de51275 0x25242058c9d195a) (w 0x841cf8531006e 0xb463e4037801a 0x1a3407582070aee 0x139420589c91962)) (q (w 0xdc192c00d0cfa 0x154a01bc537032a 0xf542fb8c07091a 0x24744a8886d017a) (w 0x2b920cac39f1056 0x133c44084b90cc2 0x6542b1829b09aa 0xa6e01b817f0b4e))) (q (q (w 0x6542b18cb10401 0x5fc29b829b1296 0x656006803709ca 0x10d44758685055d) (w 0x231c64e80a9040e 0x1d0430189430d0e 0x74c18286951482 0x255435980b3100e)) (q (w 0x20ac1f98537032a 0x2ce01b839f09ca 0x3220cac96f0d45 0xa6e275857f0cc2) (w 0x2ce29b84b30165 0x15342b183e310d9 0xf8e426882b073a 0x394246c46311d5)))) (q (q (q (w 0xdc059884d12a2 0x1d0c08481b08973 0x21b434289b10a2a 0x254407284b911d6) (w 0x20ac06f804f073a 0x2cc42684e507c6 0x24a423541b1806e 0xc3c1ea8559147a)) (q (w 0x12e4036806710da 0x14e429d892d0362 0xeac27b40678cee 0x24744a8806680db) (w 0x20ac06f804f073a 0x19e01b80b3109a 0x37620d8c1f506e9 0x15342b1886d038a))) (q (q (w 0xdc059884d073a 0x160c26c8806861f 0x23ac07281bf03a2 0x254429b830f0cbe) (w 0xdc059884d00ce 0x21b41ea8470861f 0xe742a685630622 0x6fc072437592aa)) (q (w 0xdd432f858511d6 0xfcc29b830f0d66 0x19c059884d12a2 0x1ab421b4037806e) (w 0x2ce30d85ba80cf 0xc3e4e889e10669 0x921d5c3a712ed 0x60c1a942cb8596))))))) (q (q (q (q (q (q (w 0xf7439789eb13a2 0x37c199831d0222 0x94c6c3894a87c7 0x2f1c10c82d288d7) (w 0x25bc4f0858b0b8e 0x11c63408cd285a7 0x252c55281911305 0x124c28988eb0efa)) (q (w 0x13dc0368c030332 0x139441585371962 0xeda249c00d006e 0x25e21dbc55d0ac2) (w 0x1b3c4b7846b16ae 0x250c0b387d50f92 0xf8c4758685076e 0x15342b1886d0382))) (q (q (w 0x12e61d486770a6e 0x11862c9846102a5 0x213441584b90925 0x3246e144b992aa) (w 0x252c0c8886d0ace 0x23ac674866b0d02 0x327460189e3086a 0x13944aa801709ee)) (q (w 0x2a542f8828c802f 0x1dfc31d87ad12be 0x180c388853d0c42 0x2b6402f8200851b) (w 0x148c2928c9b1296 0x370a275c00d09ca 0x8045ec85670536 0x13ac14684811692)))) (q (q (q (w 0x254423188eb0282 0x160c262817f123a 0x23fc30181f30a6e 0xa6e0068955006e) (w 0x13ae2728cb11805 0x2a542f880b90189 0x257c3d8848109b6 0x1cbc399828d15b2)) (q (w 0x64418e85251296 0x13ac47581410b5e 0x3684301829b10da 0x160c26280171286) (w 0x255448e89510a6e 0xdc47f81f302fe 0xb22062c92d09ca 0x10f4167894b04a6))) (q (q (w 0x23ac3428add0a2e 0x17c43689430b5e 0x15842ae8563076e 0x14dc27280c50a9a) (w 0xb6c1ab40c592aa 0x275c2dc844b040e 0x163c12982a70f0a 0x31425c41418d0a)) (q (w 0xedc24940c59056 0x99c0a0428d8a6e 0xea446289428283 0x2554062884d051a) (w 0xa9e2ac86ee851b 0x14dc00bc0170b05 0x23fc14681f31056 0xb2629b83b7006e))))) (q (q (q (q (w 0x1cbc080831d0b41 0xa6c0f584f710da 0x4064aa853709ca 0x139437d89e309ed) (w 0x252c2d788eb0a6e 0x15342b1826510da 0xb244a18bb10202 0x3144aa882b051a)) (q (w 0x1b40cc877c818b 0x342728cb109ee 0x1ac429b84af00db 0x406062803711fe) (w 0xc7a0ccc00d1469 0x1ac408081eb83e6 0x406062803711fe 0xcc43268b3d0c65))) (q (q (w 0x1c8434d89790c02 0xea433b82d30f92 0x25441f188eb0d0a 0x8a43588677123a) (w 0x135424085610a9a 0x158c43681c10a72 0x250c4a5882b109a 0x3140808311062e)) (q (w 0x3272146c03711fe 0xa3413a8651092e 0x23fc11486b10a6e 0x40418884d5006e) (w 0x16bc4754275818a 0x158c43682750332 0x31441581010a9a 0x16d2080c03711fe)))) (q (q (q (w 0x250c28f82150bbe 0x252c03683b70aea 0xc7c42686771056 0xaa13ac6b1095e) (w 0x43c381808b0862 0x1c2439381530216 0x8541e38e490dbe 0xedc1f185dd1286)) (q (w 0x169c036854d0aba 0x21b40df880704ea 0x14b418f8473095e 0x14dc42680df0752) (w 0x1dc3588677123a 0x23fc062892d0202 0x1ac40f5882b006e 0x1b601b88ff018a))) (q (q (w 0x14dc205408b95a6 0x17c416540c5801a 0x180c1678b411536 0x2a543b188f50b8a) (w 0x1f740c8895f0f32 0x158c55e88590fb6 0x23f430d80c50a9a 0x22c47c881711ee)) (q (w 0x1b433e8021006e 0x42e006840a8203 0x15341db826511e9 0x3401088f70816) (w 0x40404588fd021f 0x40629b806d006e 0x33f4586802f1465 0x10b406a8e2311e2)))))) (q (q (q (q (q (w 0x32744e48cb10a56 0x162c29b867d09ca 0x3401088f711ea 0x13042f6802711ae) (w 0x205c47b88f50cf2 0x13542c0854d0116 0x1294355816d001e 0x8408086351226)) (q (w 0x9e01b853700da 0xb2017c0810e31 0x9c0b1815d024a 0x1f418d838480db) (w 0x23fc01381f700da 0x63449a406d806e 0x10f41eb869b12aa 0x161428984050d62))) (q (q (w 0xedc4ae89e10faa 0x5dc4a187210d9e 0x7b42e788eb003e 0x3ec2d687191296) (w 0x5240c7853701aa 0xea4036867703ee 0x23fc013892d0a72 0x1ac418f406d806e)) (q (w 0x139403684f680fb 0x14dc259406d8a6e 0x1b6013806d109a 0x43a045c5370649) (w 0x22c03488fd0a6e 0x43e4e188d68203 0x23d433c8457003e 0xc2408089130d56)))) (q (q (q (w 0x40604580690292 0x158c4ef8aa50025 0xb941e183dd10b2 0x23f446b85cd0c36) (w 0x4040f7834f0bd6 0x8403483090116 0xdc013814900da 0x358c01d40138a6e)) (q (w 0x19dc3928176804f 0xe5c1d38714806f 0x258c0d28abc8077 0x504436894b0382) (w 0x23ac378896f08c6 0x1a7401b87d50f92 0x37c4aa86770026 0x1b642683a91056))) (q (q (w 0x25e432d818908c1 0x1b3c37380df0cee 0x1f244b787d50de2 0xea434f87cf0f1e) (w 0x35142c4408b8382 0x7e44c68297147e 0x21b4045892c8203 0x1b3c0bb88eb08c6)) (q (w 0x1a7c3ea882b01be 0x4c1d489550c06 0x24b403689431b42 0x2e7c0bb406d909a) (w 0x5a045c3a901be 0x1041234017876e 0x278c4b5836d18b6 0x13dc3828115098a))))) (q (q (q (q (w 0x11c436803b1542 0xccc18e803707b6 0x139433b891d12a2 0x1f24301892d1b42) (w 0x2a443ea86cf14a2 0x151c41580171286 0x252a01dc01312aa 0x2af402f89d7017e)) (q (w 0x15342b0855d08d6 0x151c272895509d6 0x2d246eb404792de 0x21b406a8aa109fa) (w 0x11c475831d0076 0x2a443ea87c914a2 0x20ac00980171286 0x1b42a381f312aa))) (q (q (w 0x6240a9403b91fe 0x1f6c231886d0382 0x12a447586e50d9a 0x4c1d480370fa6) (w 0x180c5d040479056 0x151c00b8943042a 0x4c023884d03e6 0x213200bc9551056)) (q (w 0x5c06a80df1a02 0x25542eb882b00ee 0x106a00bc4e5125a 0x16428d867100ae) (w 0x23fc00b803a808f 0xee00682a0802f 0x283202bc00d132d 0x34510405f801a)))) (q (q (q (w 0x2fe0068a4680db 0x65a08ac00d08e9 0x343d04125801a 0x536006814c8283) (w 0xfa20c6c00d07bd 0x3443c4197801a 0x5c60068170834b 0x22420f6c00d0c51)) (q (w 0x341004247801a 0x33600680cc8403 0xc5213ac00d11a5 0x344a3428d801a) (w 0x5660068158852f 0xba214dc00d0dc1 0x341c742a1801a 0xb2e0068a3a8593))) (q (q (w 0x220ebc00d03ad 0x342484009801a 0x92e006824a85a7 0x22a006c00d0121) (w 0xea401b40918222 0x20ac009884d01be 0x23fc00b86b103d6 0x54c080807283d7)) (q (w 0x264c43681c10312 0x5c35883530662 0x1b3c373882b01be 0x1f244b787d50de2) (w 0x19dc1d480130d3a 0x23ac0cc884d11fe 0x5e47f801703d6 0x13406080b70e71)))))))) (q (q (q (q (q (q (w 0xf940c682c10586 0x13640fc80bf082e 0x118c436404d8d62 0x69c0a58540816f) (w 0x21b423188eb0616 0x1d1c52886cf1362 0x20ac009869d0faa 0x5e33b8017073e)) (q (w 0xb2023c0470379 0x3ec5fd40bf81d6 0x62620487aa8183 0x21b44ef812b0825) (w 0x15341b888eb07ba 0x25bc4b18abd0786 0x4c4a5869d0f92 0x69e00b867703ee))) (q (q (w 0x25642a6831b0129 0x1f244b78b6710da 0x19dc1d480130d3a 0x68447541eb802e) (w 0xea44aa81a703d6 0x2520f5c01711fe 0x3540608cef0622 0x2561d4801702ee)) (q (w 0x4c46318a8d0b59 0x1f54367809511d6 0x69c462869d1286 0x7dc33b83a903d6) (w 0x5c4aa801311fe 0x3042c689548183 0x18fa0d3c94b109a 0x62c4a5861b0312)))) (q (q (q (w 0x201c26580c1060a 0x24b400b81310362 0x21340d388eb12aa 0x21b40e285408313) (w 0x7ae00984e518ca 0x3044758681002e 0x57c55f827e85b7 0x224c016832f08a2)) (q (w 0x6c44eb837906fe 0xb6c098825316ce 0xfcc00b81890d02 0x2520c4c84d0182) (w 0x23ec3a0894313a2 0x2d9c43683cd12ae 0x5c4758333034e 0x3040c48301073a))) (q (q (w 0x197a04ac955109a 0x306060801706ea 0x15fc0f1887f008d 0x16463986850262) (w 0x30442640479352 0x7dc03e4095812a 0x1f604a801711fe 0xccc06d80e3000d)) (q (w 0x90c52886cf0616 0x1a744ff81c50faa 0xccc1ce83cf01ca 0x254400984ff0cee) (w 0x213400b8149123a 0x21b2003c94b00fa 0x19dc00984630b7e 0xe740d8880703a2))))) (q (q (q (q (w 0x23ac098884d00fa 0x2132060c017000e 0x23ac340807d03d6 0x25406080170436) (w 0xf5433b8a088183 0x4c231886d038a 0x23ac03e884d073a 0x622003c0070313)) (q (w 0x30404a86350516 0x1e00385a700fa 0x5840ae80e70059 0x5c3da800680fb) (w 0x1a744c283f8800f 0x24ea00bc39f07aa 0x1a3a04ac5cb0ba2 0x1d8c49140c18506))) (q (q (w 0x62616e858681cf 0x2fec22b80d5006d 0x206408582ed0a8e 0xe240c888590ac6) (w 0x52c6ae41a789ca 0x15041e780370152 0x69c01bc39f0666 0x191c62d414b89ca)) (q (w 0x69e30d86031522 0x25604a88f511ee 0x19dc0108ad3006e 0x17dc43241b189ca) (w 0x24ec471860308c6 0x1b2c231886283d7 0x1534710843d16fe 0xaac3e4896f157a)))) (q (q (q (w 0x2541cf81eb0d3a 0x8409081b115a6 0x258a04ac6770cfa 0x118c4b7880b07aa) (w 0x163434e88150f92 0x208c5698817073e 0x25633b8021012a 0x118c3a389b110d5)) (q (w 0xdc34e88e90faa 0x20a456988fd073e 0x4c2728677012a 0x96c0734095800e) (w 0x13fc56988f10cee 0x8449289270cfa 0x1c00980951256 0x21140df808a812b))) (q (q (w 0x33640e380f30212 0x19f401081b50ac2 0x39e00386af09ca 0x4240df808b15f9) (w 0x22e3578a0501e6 0x15841db8545001d 0x2440c8884a8363 0x39c04580f3037e)) (q (w 0x6c408585470d5e 0xdc47e408b800e 0x1394009808b0296 0xa72045c077000e) (w 0x23a441b88e301be 0x5c43240918002 0xcd2073c67711ee 0x1f54107841f0d9e)))))) (q (q (q (q (q (w 0x12a434e89f70f2e 0x115c073814b8cee 0x21ac0e785be8323 0x3540c8884b11fa) (w 0x118c468845717f6 0x22c0b4809115a6 0x28147108547087a 0x19dc0b681b10216)) (q (w 0x37fc33e801309fe 0x30404a80070042 0x1c01080950cfa 0x294453988148117) (w 0x1a745fd87d511a2 0xea414e867701aa 0x151c084843d1012 0x6c40858a051c42))) (q (q (w 0x20a4412818f0cfa 0x69a048c0211046 0x5b404888210cf2 0x4c04588231052) (w 0x1c01080951bfe 0x6c40f280f28117 0x1abc46e86890506 0x5b433e802116ca)) (q (w 0x118c04c885e8123 0x23c42cd830111ba 0x2494495881d0122 0x1c04a808b0042) (w 0x11413a81628117 0xc942b7857d19e2 0x9f4016867d0d1a 0x3362022c08b000e)))) (q (q (q (w 0x1092048c115025e 0x2164095856303c6 0x23dc17283c307ba 0x115c62185ea812b) (w 0x1f2433b869d0752 0x25446b81310812 0x1a401088f70c36 0x39a04ac0211bfe)) (q (w 0x19f401084e518ca 0x13ec670409980d2 0x262079c3cf073e 0x22c02280950b36) (w 0x11a04cc013000e 0x11e2b181e306b2 0x84471813101ce 0xf0c1b840e780d2))) (q (q (w 0x5c1cf827110ae 0x842728c650cee 0x11a00bc3010cfa 0x39a023c1310042) (w 0x11404a8099002e 0x5e00980070116 0x23f404ac67701e5 0x22c022801300d2)) (q (w 0xd644254099800e 0xe7c2df81bf038a 0x4c4023886b0cee 0x5c47e809911d2) (w 0x1c04580690026 0x9841444013808a 0xb5c00340178502 0x1cac4bc40078026))))) (q (w 0x1c42a40138752 0x11142aa82ce808b 0x22e6a4880c808f 0x28fa04cc58f0b2d) (w 0xb041de40e7897e 0x2b94166847b0d26 0x1e7 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,72846230033291969760231464),(2,111225344864159681416273961),(3,1761333),(4,5192893615154119108661173332213913),(5,544759511011577729990475849861),(6,9076667382909312073768),(7,14631420108),(8,1121514516997365801),(9,4169419053361136902169),(10,1121528813266329760),(11,70126183859674299409661992),(12,1085495068914720932),(13,100609676443681),(15,35062649252999981638787113),(16,2040039),(17,14362550358),(18,262464748901864310168371920935),(19,32702359277124525600797663009032324197346728927276),(21,128450877253388956818538501),(22,689131016530862120),(23,9150553418602596343848),(25,140754199715892),(26,824246153117728854),(27,7748046877861549088793),(29,12483674284),(30,4169256928722689630228),(31,118209781997620),(33,87421443301508),(34,16644243509),(35,508963389520404559),(36,4259594797532611226069142793327421635126738988),(37,129659876868988179732037639),(38,1085473625350733969),(39,1116978479695929377),(41,1040437629077045423),(42,1121502422839304244),(43,106115557081140),(44,15436669071),(46,84122639941766),(47,9445818439364976763040),(48,59847953106111429574983815),(50,2776734090992922493216646775909920072586829849),(51,136905372475432),(52,16711688345),(53,257509664014224383753630941189),(54,1153027619291496607),(55,77380144857962414540718253),(57,136349105725449),(61,169328750534692),(62,5903665252851259973672),(64,84121834528808),(65,84122371432488),(66,52896666505286962776145960),(67,648593671881523241),(68,1085494519159013581),(69,9150575966840859910289),(70,136902150586440),(71,120960171892881),(72,74356870952121120821756036),(73,13208377720165357707305),(74,414366903537410089),(76,1062976521021718568),(77,9186987510995419103285),(80,389300641935207681905832873525591345864708),(82,132504910045344),(84,1878116497361395765),(85,508963389520461884),(86,9187428908844314689668),(88,12953264180),(89,4169450606599632191550),(90,113260906021007),(91,136353871749150),(93,33853944789819433645621292),(94,1116979579207557153),(95,689132665798303784),(96,9187586566172522086441),(98,136904097587293),(99,15385061974772086644765),(100,1126020317460029597),(101,4828269244114166887945519191159154856819834884),(102,1040457422702567571),(103,1085494519158989007),(104,4169428079252424957983),(108,125354258882692),(112,2398355982999265525792),(114,3911002507842330820637),(115,136354408931471),(116,84122639949876),(118,990876040594333829),(119,10537312390),(120,10000425012),(121,549711573215603130669085130805),(122,86321931657268),(124,84122639835188),(126,10268876852),(127,66497856856305024539598900),(128,1153057858478678161),(129,10537312308),(130,10000310324),(131,1121502417604239385),(133,136904097628375),(134,1396149973036507155),(135,1153058406689931318),(137,4058752127206559244329),(140,63144577396029511377194223006327914536),(142,309071608111263740474642383307061949402243750525288452),(143,106113409425558),(144,136904567349288),(146,549711874229559411913618800788),(147,2292167322926026110192649513467929),(150,100615582834820),(154,968361341193601156),(158,57430728746257618438332551),(160,109411407282228),(162,468430992873807919),(163,4169428086951153991711),(165,18777495633402585187575092339624189972),(166,1153027619291512989),(167,277331515718263861816842534956),(168,11363649245956354228265),(171,689133765310586932),(172,63776629951444050058035345),(179,208914793406524),(180,7181353014),(181,136903559790678),(182,16711901399),(183,594278321250454555242496442513),(184,67102135271649454511538321),(187,1387141674270367764),(188,84121834545192),(189,257522660409538623984149602312),(190,5755807539944250335285),(196,1153043565028573329),(197,1117019159009239113),(198,106115691372716),(199,548888),(201,11806425149670160588817),(202,27716862014),(203,105015642783903),(204,132504104657053),(207,4990049712076604849407683971981462),(208,106115154255912),(209,84122706944040),(210,1085473625350602804),(211,35063018201415897299255369),(212,11437373174605322559513),(213,86441110967250403264249873),(215,31133566489232894025056287),(216,125909048443095),(218,1031444175529820262),(219,4169387534761486180369),(225,18112881625602677411431079099828224049),(234,34155364430349062923083793),(235,824242854582845468),(236,14161658060),(237,262464748901864311817639362599),(246,1040437629076996246),(248,18777455066104777648782377983712559150),(253,136905372803112),(254,711654513232584737),(255,279807698175922034204456968233),(256,1040453574142976132),(257,14698127508),(258,106114751766568),(259,9798992004),(260,508963389520183344),(261,140752186507423),(264,208914994536517),(267,107598678045244540498288645),(268,468429893160837165),(270,95118829191208),(271,1724926489730007071),(272,106114751782952),(273,90718635196456),(274,125905154768936),(275,127008962027560),(276,132504104607784),(277,77378373745325516384477342),(278,127558717841460),(279,774709854475821097),(280,1026915284114505769),(281,72846377589229610902921256),(285,7674561691126296838279),(290,136904835899432),(291,990907380098187316),(292,508963389520199740),(293,70124560519167615516966952),(294,132505782591692),(295,9076883578784056729640),(296,100616522227752),(298,103366625956794904290566166),(299,132506789388328),(302,1724914395572043824),(303,1035923583015108649),(305,7748150369749968561456634812383276),(306,508963389520461865),(307,128108608659496),(310,2109551357672841624852033526038545),(311,91820295004200),(313,4169378527561761759264),(315,4169428083101722402857),(316,128104984256552),(317,1049422835011190824),(318,136903627317395),(319,792724804889280552),(320,1044931881714614312),(321,1080992019110461481),(322,1153054010523197585),(323,1044931881714384936),(324,1044931881580167208),(325,4132530075410750677033),(326,132503634845841),(327,8855153311843909509172),(328,13758570629),(329,105015575683230),(330,132503030603816),(331,9076694401206528942132),(332,235303072489566),(333,990876039654703156),(335,8560320698773867495464),(336,1153027618150424628),(338,1286291),(339,2150170653798176430888464083681311),(340,8892362092100639424552),(341,4169428067158132514841),(343,1108003719927660679),(345,1085494519158644788),(346,16712081448),(348,77380144830940267020910703),(351,1108007568553533587),(354,136896714440768),(356,132504104460340),(357,1286297),(358,8080394567646874599564),(359,508963389520461894),(361,9076766458802244567172),(362,732933348158817309264225673224),(363,16712081623),(364,153825244208511947824550666482823995916327),(366,14631444625),(367,96720817586443807854297129),(368,1031430429486719028),(369,1031442522436575284),(371,4058747622507218919465),(374,7932964730244871258176),(375,876646),(377,32702359277124525600797663008257470864362171629608),(378,454899299512557600),(379,125351037165593),(387,1157542764931891358),(388,136896043286552),(390,1121528813131636881),(391,38094991684729949626308627762703313914368245440532),(392,136354408882380),(393,1085473625686270112),(396,279807395538526155540900724765),(397,106113140826152),(399,140753663352992),(400,72845455256526777952116878),(401,100616052613256),(403,689131016531509288),(405,943345372953688209717109497897),(406,18777597057830910570007690396182085661),(410,32704533607949322257717609316852706240407930216468),(411,74961887282213364198613016),(413,767554863178799545422083964932),(414,12282388532),(415,12550823988),(416,12013690932),(417,1153044113844863135),(419,100615985537171),(420,125906027847732),(421,13208377720165358035017),(422,106115556941876),(424,120410483196063),(426,968374534258720808),(429,103366039732276),(430,103366039601204),(431,97867541938228),(432,846774597487591476),(433,103365100077108),(436,103669226418631032005124134),(441,9076883578784258318534),(443,9150274192674369577009),(444,104465886920854),(446,34155954856757214356750344),(448,9076766462650870865972),(451,86321931550772),(452,12885737536),(453,15975159623998677360666),(460,508942495712190484),(461,11363487112520941248532),(466,589388335463103144206827516688267554750470),(469,1387137825308483604),(470,262462633392378466706752110620),(471,106115557187636),(472,3210026233041367851037),(473,103916399468596),(474,106115557072948),(476,886399224120123076028819497001),(477,4169419059957602689049),(480,851282595698409525),(482,292766415063351318),(483,126038633730647414276530217),(485,4169419075903944056863),(488,279808000370424893023302664236),(496,616559125193596326736556384297),(499,869282149525799048),(501,14020471349807474966580),(502,549703412597448901392638066830),(503,118211258556468),(506,1616854395546017857),(507,9187559539077065400361),(509,6267544374017579297858140974317621),(511,97867541979188),(512,819690320177823768),(513,5645379300720558538782),(514,11437445230550093045801),(515,93695551328666361425813529),(522,1603343596663906372),(524,1153027620096835737),(526,1080948030724882448),(528,1387138925357015081),(529,15385052987364376748073),(530,69521425950588288814538902),(531,257522661627091298389806456873),(532,1400734936860123189),(533,932332544510337159),(535,13134550210374361784393),(537,1121522213578809396),(539,140754200436776),(541,1044909883629305895),(543,13208377720165357969481),(548,103366039478324),(550,122059750613137),(551,7464808182514804135206361469042733),(553,126458200178887),(554,32947139713126520039424028),(556,126458200121478),(558,136904567087144),(559,136899465904180),(561,14429905055),(562,69517404073944176476626992),(563,1108007568822427783),(564,111225344864159680946511889),(566,846760851511083048),(567,229255422976060),(568,8523395679382683246727),(569,132505916678289),(572,508963389520125997),(574,391848905735929887),(575,391848905735921693),(577,468429893161066573),(578,14429691956),(579,4280058992002609700893),(580,4169419072053841461279),(581,4169428071556850368550),(582,136353871552566),(583,4259594797532611233498294186314221570989867052),(586,35063018219430295808540720),(589,106115154247704),(590,130302598029444),(595,5192905997880644530527274253541552),(598,128452427041132916653998094),(600,140752254001312),(602,8117499742019411763350),(605,1121500773102043188),(611,594258977035131414711458144280),(612,111225344864161882050240585),(616,55011954472556306771705897),(619,72542264494338751840198684),(623,2398324456700952944662),(624,81373725884456),(625,4058752127206357917734),(627,17282053248811273806551123588829839368),(629,1117014768144277687),(630,1387172460864380948),(631,28135166659104324493412791962900270579720506368018),(632,89464680084040121072164881),(633,15385039461172331847721),(636,210013633650735),(640,135254628819079),(641,4169432591648816554025),(642,1711431637323735131),(644,108202919607636519708975187),(645,33854018585804027250196524),(646,1153054010389414048),(648,1153054010657743001),(649,122060220711062),(652,3121521),(655,1117020816129425449),(659,3984911086824330600465),(662,1153054010187980959),(663,32038858784290777862602780),(665,4058576463180920496153),(666,103366643712052),(673,9076816018191838306356),(677,7564047874164373119029),(680,34155954856778656981172262),(685,262472003637517751443241058334),(692,963857185367072791),(696,391848904460853265),(697,7010586994712637522066),(700,1026875694917255192),(703,135254628819094),(710,508963387104223285),(716,13134590744420476813348),(717,508963387104223273),(718,1035911484763086872),(721,1062975421308510260),(728,75264487671983650330042409),(729,103366375022644),(736,120960373170228),(749,103366375276596),(753,1026941675414102148),(755,1035909834756816920),(756,1121528263913168937),(762,5050914267212664854467792319053876),(765,15384863813639971708954),(766,100616321007668),(767,120956547833989),(770,9445818439363969941556),(778,131957301805228),(779,130307430383805),(782,115461875507252),(792,118210654576692),(795,131957301805245),(805,72846340956972236466946222),(807,7084410009700300652596),(809,3468267126628559306774),(810,495431696829882393),(823,963875878273024025),(825,90170222338100),(829,9076662876008936013876),(835,125908846616709),(858,1751936540138848260),(859,1396146123605008409),(860,1769950938648330244),(861,1787965337157812228),(862,135802303840308),(864,136354408931543),(865,1842008532686258180),(867,32643395485580735895830550),(869,508963389520265281),(871,3547445),(873,15384863813639971684378),(874,103915594154037),(876,31133234348753228625420320),(882,3514649),(884,16712007863),(887,262470492037476332793191841836),(891,3514655),(892,3547423),(893,127008022913159),(896,963870386418819095),(901,3449129),(902,3481897),(906,1783483730447679532),(907,9076766458802043297844),(908,1117010915356762244),(910,1896079221374730290),(918,125908846583941),(920,68916889231285581740482612),(923,981899631557910660),(926,15302025268),(931,3547457),(935,391848904930615321),(937,3318105),(939,15053034108739421585474),(941,262470492037476332793527459884),(942,1121500773101920308),(943,9445602200053281439760),(945,136905708314664),(947,968358592548855860),(949,3383639),(951,120960708714548),(955,103366375186484),(956,140751448309855),(961,11806208974137992618001),(966,3416421),(967,3449189),(972,3449191),(973,3481959),(974,87971467567254),(977,117660629598233),(983,508963389520085030),(984,3481969),(988,115154243070420634778779670),(991,3245564391574844022756722897920036),(992,8523422702630050873492),(993,6752192951792697843736),(994,15975551421770813849608),(998,7084373967159050666048),(1003,3137893),(1004,1031448572636463213),(1013,1153027620231053465),(1014,215421213909605466986906886161),(1019,1396180210076278806),(1020,1107986123714625588),(1025,210014103412791),(1033,14765039668),(1037,126034354072493372836585513),(1043,6004316231099598000573751083728900),(1069,170981642264670),(1075,74357424376962979915284614),(1076,14905446623357811671084),(1082,8080390062947265814670),(1088,136354073264332),(1091,13208377720165559099433),(1095,208913987674157),(1101,8523251546600273862791),(1110,1116993323170717828),(1116,12617670708),(1119,1040449723704950919),(1121,131948912238617),(1125,1080969473349263401),(1126,14698094644),(1130,13577312588993487282217),(1133,11437373174605322534943),(1139,89464532510094128935411720),(1153,47832447229983),(1155,34155881038259569813610525),(1158,116009483796532),(1159,122060220457095),(1161,136905372770519),(1167,136349240836228),(1183,1396163717401862163),(1193,120960373202996),(1196,210013029589023),(1197,287236245327382478658266857508),(1198,3383607),(1199,3416445),(1200,274854728760860953956114251806),(1201,210014305050686),(1202,1441187617638162449),(1203,9150274186628532019249),(1206,11437373172956055117855),(1207,3383679),(1209,4280059004099251109919),(1212,1387137825643929625),(1214,87421443293320),(1217,136350246895646),(1219,3468280653922062172192),(1220,21542715454),(1223,1049444273005002792),(1224,11363649245956488470569),(1229,210013029670967),(1230,391848905735921689),(1231,391848904930623519),(1232,4169459613248996737062),(1233,2629943),(1234,4169419074804096884767),(1235,508963389520248894),(1237,262472003748198215884826984477),(1239,122060220211335),(1240,1441187618913247257),(1242,18445188631978058326091194505946710045),(1244,136349710721076),(1245,17181909207),(1246,130307430523052),(1247,8191322751509583790132),(1248,135800693096500),(1249,17181909175),(1253,11437373174605322559519),(1254,4169428086949677555753),(1255,14094467229),(1256,3416373),(1261,115458989695109),(1262,86321931665544),(1264,3383655),(1266,1121518367771467933),(1268,14020966711676054781997),(1270,4169428067158266871840),(1277,4280058992004488945696),(1279,35062243262500773443289126),(1281,1396151622304153638),(1283,2398346975799809458208),(1288,16712081591),(1290,15532901661179784798246),(1291,423372453524684838),(1292,83572547723273),(1294,10957874947021486030896),(1297,11363716799950899028004),(1301,62871706505693199774892168),(1302,100615985504392),(1310,287221736446443471758726266900),(1311,16644808910),(1312,486424497441079328),(1320,3547447),(1321,1080990361453142057),(1322,1026940575902449812),(1332,389300641935232441916208542080267184160785),(1333,1441187619047473181),(1334,4280058992004153344029),(1335,11437274089914821238809),(1337,11437445226701668032534),(1340,4280059004099116851231),(1347,106113676853272),(1350,87971199107205),(1351,13758529669),(1352,208914793406556),(1353,135254830145686),(1354,208914793013293),(1358,287228385538451353318900097044),(1365,14130714927699528908848),(1367,210012559908895),(1368,9187334333252542603411),(1374,210014305050718),(1376,4169459613798282952752),(1377,932349587141869713),(1379,136905708413160),(1382,105565935476894),(1385,16711868609),(1388,127008023134415),(1389,135254628819142),(1392,1108003719121936531),(1397,2292174759634017162358106211352617),(1398,12618018854463328534550),(1400,508963389520183334),(1402,210012559826975),(1407,13577312604388663361577),(1408,1153054010657857696),(1413,104465886683271),(1416,1040449725516685447),(1420,9076843046387410083975),(1422,35063018219430844960473136),(1424,122060220711091),(1426,9445602248435887300709),(1431,108202919607636519171989542),(1433,864796144500588702),(1434,4280059004099452436511),(1435,105565801275548),(1440,13208364209916567396390),(1442,106113140949128),(1445,8892402622299001897102),(1448,1157546610537955464),(1456,100615985504404),(1457,8855121781692070961176),(1458,16711688375),(1460,16643711001),(1464,1080947483116970008),(1465,140752253083681),(1469,135800424702085),(1471,68915856087475428927258678),(1472,3210026235789811384351),(1473,819740898450972726),(1474,1035913683047817277),(1475,85766739337277),(1477,210012559884319),(1481,16712007895),(1490,34156213156235533949059120),(1492,11806425149670160670752),(1493,35061247115800046077345812),(1494,227055459819551),(1506,549703412597462412191520178318),(1512,8892123361184792559752),(1516,1117010915759415428),(1517,1720550983878541359),(1521,89464237222577361335427080),(1522,262472003526792244406432153644),(1526,4169432591648615227430),(1527,4169432591648615227433),(1531,131956831281231),(1532,89464348029139843910148101),(1533,125908510998661),(1536,257511175503540295367743766536),(1537,9150584977888808198276),(1539,423374103261970464),(1540,49186425787276915460773513362661474312),(1546,125358419640452),(1549,609133602644441514852582883474),(1551,869294794445602846),(1553,4280131049598661132320),(1558,35365138975855109248172054),(1560,13208364209916566986790),(1563,255035295425001063863829135382),(1566,13208377720165559361609),(1568,72845455265533977341075596),(1573,130307430326404),(1575,7674638256168252850309),(1576,1117012568382750917),(1579,136905372795073),(1580,515044718053547161499015979150),(1591,56628540252207),(1594,210014103363639),(1597,87421443252359),(1600,87971199090823),(1605,9187302805307445731481),(1606,1085497268072390820),(1614,14765711556),(1618,107598678099293235598630948),(1619,111225344864161882050388047),(1621,1396151622304153622),(1622,508962287592579113),(1624,14765670533),(1627,11474167580812160262173),(1629,508963389520199728),(1631,11806208975238779346969),(1633,100616052613267),(1635,9445665315326499479702),(1637,9076870068535266394247),(1642,129660762420795607546544150),(1652,1108007568553951367),(1653,16712007873),(1655,15369609364),(1656,136904097587335),(1657,16712081637),(1671,196275644276839),(1672,1441187618107940889),(1673,34156176199688194714189870),(1677,118208238657683),(1683,26296534923593984560726041),(1685,196270409703486),(1687,2150190453584401461496005454520324),(1690,9150274191577006022788),(1695,2150170652891482066175843270770732),(1696,1116980129031184516),(1697,136354274590877),(1698,136354073288849),(1700,136354408792223),(1702,716156463525953590),(1717,1080951332012171376),(1719,1112516666678870180),(1723,1117025213370474700),(1724,140753663271072),(1725,15348154995619142377510),(1731,227056735281246),(1732,7084265880767993774144),(1742,1116979574845399063),(1743,1117018058960478249),(1744,1117024664284897353),(1747,93695551441256352915464217),(1749,107598678076772488547999780),(1751,423374103127711776),(1752,945817323322278858333910212652),(1754,1153054010523639967),(1756,824246703410585736),(1759,13154623641),(1761,1035947775090065607),(1762,105558955261977),(1763,100061397041177),(1766,16644243543),(1771,125358352932996),(1775,9076748448252361490582),(1776,1004420378809450654),(1777,89464347903048400192700433),(1778,125908712800453),(1788,108202661339699891323461673),(1789,126450683011097),(1791,131956831232041),(1793,1080990367291875392),(1796,596749970605233053198351302801),(1797,4219253766397522424581977686638737),(1800,1720437186975457367),(1802,1860034479222349855),(1804,2150158270771006118245676999884844),(1810,3394493676527376662550),(1811,262472003526792244406902038574),(1812,196270409687100),(1814,13758783636),(1816,4169419059958877970480),(1817,4169428086951154098241),(1818,508962286787174429),(1820,4169428067158266970153),(1837,2109551357672841570808838131785745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45634e84550d35 0xf9c0b180fb1a81 0x146446a40fb83c2 0x8f450b412f952a) (w 0x262416f41918666 0x3ac02e41c78602 0x34d20f2c0a703c3 0x134c70541eb80fe)) (q (w 0x31ec0f08162841f 0x56c0f280c28437 0x5720efc12903be 0x6746a0840303c2) (w 0x94e47f831b03ee 0x16142588de10231 0x1f6c29b86cf12be 0x2bd453c83370fc6))) (q (q (w 0x52400389390aae 0x11433b81f70666 0x2554496830710da 0x11412988ff0752) (w 0xb2c426800711d6 0x94c1494119808a 0x10643f5838d0782 0x11408c86b10452)) (q (w 0x46602282cb11fe 0x201c0be82dd0ef1 0x39401e81d1030a 0x78c4aa89510416) (w 0x24e442683b110da 0x1acc02283cf000e 0x23ac08c803d87e6 0x16242588c5082fb)))) (q (q (q (w 0x96e35982538416 0x151c0f7811907e6 0x5f6022817d1b7e 0x155c52887e31335) (w 0x5f4130c86d1396 0x1c08c88eb1272 0x2f440f2815c82fb 0x7960f182950106)) (q (w 0x6cc0578a3f0b05 0xa540418bd103ca 0x3940e8880709b2 0x464475895103c6) (w 0x21b20d9c04502fa 0x1c49c81b30762 0x160a0d9c8eb0232 0xe46a482cd1aee))) (q (q (w 0x36fc2a381ef0522 0xa94016403981ee 0x11401c8d4113ba 0x24e40d9884d04c2) (w 0x5f408c88eb000e 0x4960b981248233 0x78c5b080bf0645 0x7d40ea8806817f)) (q (w 0x1c4aa89390646 0x21b442681c5073a 0x1140d088ff017e 0xddc5c0417d8232) (w 0x7140be802d01d6 0x1c49c884d073a 0x21b40d088ff12aa 0x5f60228119017e))))) (q (q (q (q (w 0x1f419181230059 0x11408c817d03de 0x4640d0804480fb 0x9fc119828682fb) (w 0x24e45668b8105d6 0x21b447f807d000e 0x57c0f0825106f2 0xe740df80bf0346)) (q (w 0x46419181ef109a 0x1f60be88ff008a 0x14ec17d86f914d1 0x155c59a8b810fc6) (w 0x1f408483d5155e 0x201c426839d0cee 0xc8c0df81f503de 0x1c49c8951123a))) (q (q (w 0x2fc436817d11fe 0x1bba03ec0450232 0xbec37c81ab0bf6 0x1f6c29c853b05e2) (w 0x2abc59a8b810fc6 0xe7c33b81cb07aa 0x5740b281ef109a 0x48c1a2880701a6)) (q (w 0xb404180eb09d2 0x247405f886d00fa 0x464003893912a2 0xb60be88ff008a) (w 0x24fa03ec5d70771 0x18fc320869d065a 0x1ec43ea8213023a 0x1b3c3df812f12ba)))) (q (q (q (w 0xc0c26587210e4e 0x38d41d4880702ee 0x354075884d03d6 0x247407d815d023e) (w 0x175c003893912a2 0x19dc02281f7005a 0x24b449c890310da 0x4664aa88eb000e)) (q (w 0xf408fc1ef0f39 0x23ac022811911fe 0x5dc06d811c8233 0x1f2452886cf1446) (w 0x1cb429b869d0faa 0x24741d48e351286 0xb4003893912a2 0x76022801d0cee))) (q (q (w 0x21342a385ff01f5 0x21b46a08045003a 0x23ac00389391206 0x7608c8955008a) (w 0x23ac02282cb0079 0x316200ec01d11fe 0x1364239806f01ce 0x250c40386190652)) (q (w 0x264421080a10d52 0x38c4e886f70fc6 0x2a74397873514a2 0x21b408d83dd12da) (w 0x19dc1d4854d1a92 0x7dc35880a50a22 0x1c49c8951123a 0xf64268045005a)))))) (q (q (q (q (q (w 0x7d443687ed100d 0x114003893903c6 0x259c5d5406f805a 0x57406a81e10cee) (w 0x23fc1ce806f02c2 0x114475884d007a 0x1cba037c045023e 0xf447f8cab018e)) (q (w 0xb2c1998951109a 0x74475806f0212 0x494440401d808a 0x188c1d2403d9a92) (w 0x155c5c58ba50fc6 0xf0c1f2804110da 0x5742b9808701aa 0x24e44a8891d151a))) (q (q (w 0x740fb85d7000e 0xb418183a90cee 0x1140f588070996 0x1f6458e4041925a) (w 0xc44ed85370cda 0x10445684390e5a 0x38d418184cb1286 0xc8c0f58677100e)) (q (w 0x175c00e81f71986 0xc6022892d005a 0x6fc0f1847d10d9 0x10602280071272) (w 0x1a0c12c83c31bbd 0xcdc0e381e109ea 0x1614129854d09fa 0x7401681490d66)))) (q (q (q (w 0x1c1ce8041008a 0x24b44aa803111fe 0xf0c3a382de80df 0x19dc34e8cc70faa) (w 0x1bc29b8a3f0d66 0x1040168301003a 0x255401888ff073a 0xf542ab81c68083)) (q (w 0x1c49c801d005a 0x21b4094804080df 0x11401888ff00de 0x247a018c955003a) (w 0x330c5a28c810bfe 0x10607b854703de 0x36fc2a381ef04b5 0x21b4022801d0082))) (q (q (w 0x213402088ff00de 0x255400e80450062 0x21b42b888068063 0x7dc0f181f511fe) (w 0xb402280071272 0x28c31284ac8083 0x162434d84c5029e 0x14e429d895f078e)) (q (w 0xa8c3ed87df0a6e 0xf0c0c686a512e6 0x352436a886d0012 0x1444052805f0a9a) (w 0x18d400e891d0d62 0xea433b85cf0882 0xc40038939005a 0x24b4426894b0082))))) (q (q (q (q (w 0x14ec2474009808a 0x13e434e88e70a72 0x25bc4af84230e16 0x290439f87410e86) (w 0x23fc17f81d112ca 0x247433b83a90012 0x173c018863512a2 0xb403a884d1296)) (q (w 0x132004c807125a 0xf1c6bd404d8652 0x191411785a51286 0x127404b8499046a) (w 0x7ac11d806103be 0x1c49c80eb03c2 0x24b401685cf003a 0x13640458291050a))) (q (q (w 0xa32030c0450062 0x192c27480d302ea 0x126428f81eb1882 0x13f4677815b1c5a) (w 0x23c045845300c2 0x2426c802d000e 0x252c02080310752 0x1a8a020c84d008a)) (q (w 0xf0c4b784c30c32 0x2b0c05787c908b2 0x28fc34e842b0aca 0x21b409480410a6e) (w 0x24e433b83a908fe 0x23fc26c884d000e 0x740188009009a 0x32342f14009808a)))) (q (q (q (w 0x22b40f682bb0586 0x12c42c485ff03b2 0x1ac402f8323014a 0xc4022801d03ee) (w 0x54432e82548083 0x4244e8881b0ed6 0xb543df87090e0e 0x8542ea864d05d6)) (q (w 0x12dc1b989430c2e 0x28fc2a6856d097a 0x1c49c8511014a 0x17c341892d005a) (w 0x7dc00e80310d62 0x1d41d48041008a 0x106496802d100e 0xa8c05d83d304c5))) (q (q (w 0x3234106822f00f6 0x14dc29c853b0e5a 0x257c279869d1286 0x1d04300896f13a2) (w 0x7444b28a410e7e 0x201c02088ff05fe 0x18d40168045123a 0x24b41d486770062)) (q (w 0x17e09e889a8083 0x56c71680631811 0x1a941e1805f03c2 0x175427987090fb6) (w 0x2242a68943042a 0x4a4341808b0b06 0xea423f886d06a2 0xc402688ff09b2))))))) (q (q (q (q (q (q (w 0x24e4496802d003a 0x2402081f5000e 0x142a02fc045109a 0xa8c0b28bdb0716) (w 0x6e43a3896f0d46 0x1f543e483c3032e 0x127c2b28ac3015e 0x17c29b8a3f0d3a)) (q (w 0x23fc23f886d0252 0xea402081f5009a 0x24e400485a70cee 0x18d400e8045000e) (w 0x1c22004c84d0062 0x160a020cbe3078e 0x10d46a4803d099e 0x10443689430252))) (q (q (w 0x36fc07b839f0ae2 0x7bc00389390a8e 0xb417f892d00ea 0xc4004819911fe) (w 0x173c01ec045003a 0x106496802d1296 0x75c152815909ed 0x7bc0bf84770016)) (q (w 0x2772005c0f71b7e 0x136094834703d6 0x2c02682030ad5 0x2400e844d01ee) (w 0xc426c8007008a 0x13602088070017 0x3524057832102e1 0x350c59a886d0252)))) (q (q (q (w 0x13402fc5370a92 0x24e4020880709b2 0x1c0f7839f0cee 0xc4004819911fe) (w 0x1cda020c045003a 0xe42c180f3099e 0x740cc8dbf01ee 0x114018800903de)) (q (w 0x24e4403857110da 0x240cc88ff000e 0x13600e802d0062 0x24b401e80891b3d) (w 0x21b46a4855f0082 0x23fc00389390ae2 0x7401880090332 0x132016c807005a))) (q (q (w 0xb6004802d0a8e 0xb426c805f0016 0x7bc1cf86771272 0x240cc88ff000e) (w 0x26022801d0062 0x1852005c1d101c9 0x76144859f040a 0x23e2016c0830435)) (q (w 0x7fa018c82500d2 0x8f442d836d0a0e 0xf62e6861b0666 0x106410806911e9) (w 0x1a441228013125d 0x1abc1998009000e 0x7a420b40458012 0x9ac1e1856905d6))))) (q (q (q (q (w 0x1dc11e840514e6 0x1c9c4ae870d008a 0x172c06f81770e42 0x1c1d480211262) (w 0x237a022c0090d5e 0x23cc022804d96ca 0x2400389371242 0xccc0098922808b)) (q (w 0x1abc34882450a3a 0x307c59240139b8a 0x4c6e3405f8aae 0x25745398dfa8027) (w 0x371c08b81770e42 0x24010804501be 0x4c46140618752 0x4e022800900c2))) (q (q (w 0x1146e28b650011 0x8c40f40138026 0x14ec10c875a808b 0x162c02382490a9e) (w 0x91402082cf034e 0x19dc018818f0d22 0x1c02284410752 0x622020c0090612)) (q (w 0x2a1c2a68b630416 0x34401e8aeb1016 0x1abc0188041031e 0x207422080210b3a) (w 0xc24003804500d2 0x2403488150012 0x1554689403d8026 0x2af47088c750d36)))) (q (q (q (w 0x1c84367896f0faa 0xccc33b8c6f06a6 0x1140c780418c36 0x1860048309000e) (w 0x58c0ae80811b11 0x60466a406f83c6 0x29e408d8299030a 0x1bc42c855707ba)) (q (w 0xea433b806101aa 0x205c1848007008a 0xf5c06540618012 0x31bc3cf80db01c6) (w 0x19dc03e80410916 0x18411e84410752 0x1144788031031e 0x240098309000e))) (q (q (w 0x20a201ec03d11ae 0x2162020c8fd00d2 0x1ba405f898f028e 0x2aac35140618012) (w 0x1fd446583c30996 0x36e40f080791616 0xcd2037c1e316c2 0x361c3e48721152a)) (q (w 0x2af43ee87990cee 0x6041ec86d280eb 0x1aec54a869d0e2a 0x257c11c823f0cb6) (w 0x2cbc1a580db01c6 0x1f743cc80750fb6 0x1bc42c8557157a 0xc40c7861b00c2)))))) (q (q (q (q (q (w 0x1041848007008a 0x19dc0108e0311e2 0x2d9400488170752 0x240098041007a) (w 0x24c42c688de8027 0xf60048021000e 0x147446e811709bd 0xf6009803d039e)) (q (w 0xf4030c8c3126d 0xb1c70c403d800e 0x11e429c853b087e 0x2bc41fa82490412) (w 0x172c1ce81a70b16 0x1824187406f8cee 0x2ea4520873f0e82 0x24ba03ac6770602))) (q (q (w 0xe74037807508ba 0x844988933120a 0x1c49080070012 0x1474037c1cf01be) (w 0x11e40ed86ca80eb 0x11744918af10412 0x37c1ce83fb09da 0x249c480867706ca)) (q (w 0x1d40378021124a 0xf44618406f8012 0xe6c4bc84ed1a5e 0x1cfc3a089e113a2) (w 0x2ea403585390a76 0x1bc6ff830104e6 0x1d44808927124a 0xe7400480210cee)))) (q (q (q (w 0xf403081cf01be 0x200201ec013000e 0x21940f1802d0016 0x251441188e30762) (w 0x5e40f0402d8042 0x2dec6a6897d02ba 0x20c21d406183c6 0x7143f98551130e)) (q (w 0x215c2ab81b707aa 0x2054122868f00c2 0xe741f9858d16fe 0x392016c02d0882) (w 0x238c04a8399030a 0x2f9455e40618042 0x1cfc304860712de 0xf241808ba91482))) (q (q (w 0x3532035ce3907a6 0x7840ae816300fe 0x1ac0e887f318f6 0x1634268881503c6) (w 0x1194030818f073a 0xb46ff80210602 0x11400980090042 0x2372016c007007a)) (q (w 0x8401689250b1a 0x2192016c0130012 0x24ec05f80618912 0x84411802108ba) (w 0x1c022839d0012 0x7d4041832280df 0x218c2ab81b70ffe 0x11743658821017e))))) (q (q (q (q (w 0x2403780758882 0x1be0038045073a 0x1bc04d845d1245 0x28f2037c39d0012) (w 0xdfc0e8807b8662 0x2c2c02888010786 0x4a406a81e100f2 0x11fc4328b61145a)) (q (w 0x19fc1ce80211046 0x2f940f840798cee 0x52c1d585390a76 0x1425184ee80ff) (w 0x2af45978e1115fe 0x1f444f0896f0f62 0x36c0c2869d0f92 0x1ac1e483d300fe))) (q (q (w 0xe7430d8e3907f6 0x1e423283010cee 0x37fc0038045031e 0x1bc18080090042) (w 0x78c0948572800b 0x11fc1e1885f1562 0x14492881d1c72 0x24010802d00de)) (q (w 0xf40228013073a 0x11fc20e4005800e 0x20a44a6839d0016 0x1c01e8045000a) (w 0x1ec1bf400b8026 0x74458580510786 0x2d8440280d503c2 0x21ac51681291ad6)))) (q (q (q (w 0x19fc33b839d08fe 0x14414800b11d2 0x1c009803d008a 0x147441f40058012) (w 0x1c42080691012 0x1b2c421400b8012 0x4e010884508ba 0x1104009858d106d)) (q (w 0x8442280071082 0x20fc004800b1072 0x2112009c0051096 0x4c41c802109ae) (w 0xb600480050016 0x20b458581e116c1 0x6fc1e183d50646 0x1474404806b1c72))) (q (q (w 0x20e41cf88471076 0x20fc01088451096 0x2c0038841005a 0x1600480050026) (w 0xa0a005c51d0081 0x8437480ad0e5a 0x4e4103401381ee 0x207403488f0805b)) (q (w 0x4e00984f6807b 0x2400389e50f45 0x1a42028c0050a8e 0x32c46eb406f848a) (w 0x16243468665139e 0x1bc2a381f30d5e 0x1c337406f8d5e 0x24002806f11e2)))))))) (q (q (q (q (q (q (q (w 0x1ee165881680f3 0x24002806f00f2 0x1c2c6893080df 0x249203cc0090042) (w 0x8403c851d0b1a 0x9203fc06f0012 0x92457883d30792 0x24bc044c4790d96)) (q (w 0x24cc49888df08ba 0xe7c0048021000e 0x23e0108dfa8117 0x237422e80891245) (w 0x23c28e839f124e 0x1bc004807f0116 0x842c6882280ff 0x22403a88148113))) (q (q (w 0x1141658823103a 0x1c037839f00fe 0x1be00280090042 0x24c4490806511e5) (w 0x2401080071266 0x37ec032c3650002 0x1d6004802100de 0x19403a885b1b4d)) (q (w 0x14603780510a9a 0xe7c1808d2700f1 0x23ca028c06f00a2 0x2d9446e404d809a) (w 0x1c026851d11e2 0xe0a03ac0510012 0x379411a80798a96 0x15342af837d001e)))) (q (q (q (w 0x136c6f2807880ff 0x5bc2c18173016a 0x12d403f81bb037a 0x21841e181dd006a) (w 0xe7c0a482ab1c72 0x1a1c49080770602 0x81c2a38cad125e 0x237c497867f0d0e)) (q (w 0xa942a380071262 0x1440048021000a 0x1e60378075195a 0x22e03c808f0011) (w 0xb7400780631455 0x29c0b7887500fe 0x7742a38139096a 0x1fec0e9806a80ff))) (q (q (w 0x38e442f83c300fe 0xc041cf81490556 0x32b44918901124e 0x248c33f8687040e) (w 0x1e4045851d11ba 0x151c0288075195a 0x240378005054a 0x344c3d584c880a3)) (q (w 0x278417c83d70eb6 0x2bac245854f0aaa 0x186c13b8c6f00fa 0x202a035c441047a) (w 0x1aa03ac85900d2 0x1ae1848031031e 0x1e60348b651029 0x1ae01e806b00f6))))) (q (q (q (q (w 0x37fc03582cb0111 0x4c471407b8042 0x5fc01088230bce 0x15544af81148027) (w 0x11a456087ad0a9e 0xf0c03f87e516e2 0x5fc30d8e39098e 0xc041cf818f0cee)) (q (w 0x1a1c1038cad1042 0x151c40a88210cfe 0x119403d8cad054a 0x846ff806b0602) (w 0x1ec00982cb103a 0x1c0378051008a 0x4e00285470012 0xb2c028c8c31051))) (q (q (w 0x140098007126e 0x4e0998206800b 0x14003806711e5 0x2dcc4cd406b8012) (w 0x14dc3a087db07fa 0x237c1e780370152 0x1aac34486650cfe 0x241cf800503f6)) (q (w 0x13201bc00700d6 0xdc004800700ca 0x33cc00f892e80cb 0x19dc0108931000a) (w 0xd0a00fc0070012 0x13640f385871af2 0x26c43fe886100d7 0x24bc27987410f06)))) (q (q (q (w 0x237c33f86890bca 0xdc032839f003e 0x1c00280090d56 0x147400fc0071242) (w 0xe7c21481a8806f 0x36d428640658cca 0x1be2a381dd0192 0x1aac00484370009)) (q (w 0x3a03dc009000a 0x35e410583431602 0x2401b82c480fb 0x237203fc0050c6a) (w 0xdc355868d00ca 0x24002801f00fe 0x2260ee807c80cb 0x2401080371249))) (q (q (w 0x23e03e88628117 0x248c04ac5e5158d 0x217c355807c812f 0x1e0c42f87fb03ce) (w 0xe7c03d84230e82 0x14032867f012e 0x267404b85c90012 0x22c01b807f073e)) (q (w 0x19fc03d801f000a 0x22200fc00900ca 0x36410340378d56 0x1fe00f881c80cb) (w 0x22600286350515 0x64429b8b7301c1 0xccc33b83cf13fe 0x1f2045c23d073e)))))) (q (q (q (q (q (w 0x22c044409b83c6 0x1f94035880a8113 0x1c243ed8de3155e 0x1794410821509e6) (w 0x20542e7867f0d12 0x1c02280211046 0x1aac03c810f073e 0x1ae004801f000a)) (q (w 0x1f204dc6ab0135 0x2863568075150e 0xf74213836915d9 0x28e08d823d0aae) (w 0x11042e780790142 0x18d440b808d00ce 0xc240038045000a 0x28a033c01f0012))) (q (q (w 0x1d447884410b9e 0xc24022810f0136 0x24355806700d2 0x1ec003801f000a) (w 0x19c045806a80cf 0x1aac010882300f6 0x1fc0028009003e 0x1aac044807a80d3)) (q (w 0x1ae004800500ce 0x15c429b82850fe5 0x26c0358857166a 0x1ec0228677073e) (w 0x7c35589c300ce 0x240348005000e 0x4a4645819e800b 0x1e33f802103c6)))) (q (q (q (w 0x262d480250b55 0x81a00fc4d50499 0x15842534025855e 0xfb2033c00f0c2e) (w 0x270404840699c12 0x139407e822509c2 0x81a035c00505c6 0x1a04588844b15c2)) (q (w 0x1fe09887f880f7 0x3502044c0050865 0x142a1408b8b46 0x93c1548de50076) (w 0x1a042c782b3019e 0x2c641034091800a 0x125c31b801d1172 0x99c04c8227053e))) (q (q (w 0x1411286810b1e 0x26600882d2803b 0x119a04dc10517f5 0x19cc00782070a52) (w 0x1ac3b782e31382 0xfbc002822501fa 0x7e4042406b800a 0x8b414080170512)) (q (w 0x95c11486b1063e 0x1403582250122 0x9fc02d815e80d7 0x10e415b820702f2) (w 0x19cc30e833f077e 0xd8c486835f0596 0x20ac002822501fa 0x216058882a80b7))))) (q (q (q (q (w 0x379202dc00500b6 0x2c4410380cd00f6 0x14171863109ca 0x201c034886c80f7) (w 0x1b640df81d1038a 0x370c02c89550746 0x144c2e78503109a 0x1c644a58485119a)) (q (w 0x14dc03d892d0622 0xd943b783ef05c6 0x23fc02d8023000a 0x1663328cca8047) (w 0x15346a48d9d0a1d 0x151c2e0858309ba 0x201a034c00503de 0x2d2c36c80af03a2))) (q (q (w 0x10ac2c184590a6e 0x11fc43681e31a92 0x1864034884d0746 0x110411e811306d2) (w 0x24b41e784ff1296 0x14466800f099e 0x170402c829a80d3 0x142c785470d0e)) (q (w 0x8343008c8c80b3 0x74417f826d0a4e 0x190c045407b8746 0x2bc1078e0907da) (w 0x160c29b807b100e 0x21b40f18d490b0e 0x16442683a308fe 0x163c31582b30bb2)))) (q (q (q (w 0x24b41e7836500d2 0x33bc466800f099e 0x21a034c00501fa 0x424300815b0b46) (w 0x74417f8e250a4e 0x141d180fd0172 0x190c0458bc480f7 0x1ec40380af041e)) (q (w 0x10ac2c385830a6e 0x11fc43681e31a92 0xacc02c884d0746 0x173c4a5858f0c56) (w 0xd9426780690b86 0x3f467788cd001e 0x12c202cc005125a 0x201a034c1ef0a8e))) (q (q (w 0x161c29b8d4500f6 0x78c6a4842b0962 0x21341d1847f10da 0x140c4a5858f00d2) (w 0x16435989550bae 0x33bc466800f125a 0x8c47f800501fa 0x14042882b00b6)) (q (w 0x9fc1108056801f 0x33a44d7890f0d7a 0x8dc4344023800a 0xd7a02cc36f06d6) (w 0x270202dc34101e2 0x1454985130282 0x1ee002809a80d3 0xa042ccb714dd))))))) (q (q (q (q (q (q (w 0x140318073052a 0x18044d5869e8007 0x44454986630b3e 0x18e1b280010212) (w 0x35415682b10055 0x1243618003085a 0x8d41218c9d09ee 0x14dc29c853b0eae)) (q (w 0x18c71286c706de 0x25744b7895f021a 0x189c39f87410e8a 0x14cc1fe8c070c4a) (w 0x25440008591079e 0x95c00c831109ca 0x3c0a4804f044a 0xd9403588ff0746))) (q (q (w 0x2444a58485109a 0xe002893912aa 0x332c2db8a3f048d 0x163c133868115b2) (w 0x14cc30c861b1296 0x21341d184e5001e 0xc49c8005090a 0x158c01180688033)) (q (w 0x1394084811110da 0x158c5ec84248047 0xf0c1ee886d1306 0x1a7418c869a8057) (w 0xce41ad843f0726 0xdac3fb83310cb6 0x904528895f0f32 0x138c3f187db0fba)))) (q (q (q (w 0x186c011802b12c6 0x23fc00e818b1296 0x213400186350032 0x449c848500f6) (w 0x24b4112800f06ca 0x1402d4003800a 0x3c5b480028033 0x20fc24289208007)) (q (w 0x15fc0d8401d800a 0x121442640239526 0x70c6114049800a 0xce4255853b0a4a) (w 0x1b646d78c010cae 0x73c1e78a070226 0x8f41b280010746 0x27c221804a80b7))) (q (q (w 0x37441386fd0d6a 0x1c34372815301ae 0x44435b87330e6a 0xc7c4368807037e) (w 0x4358852d0202 0x173c11e807706ca 0x2fb44aa404b800a 0x16c47f802b0096)) (q (w 0x8f42d3807712a2 0x3c2c8892d0b9e 0x24e403d80490006 0x14040a08ada8007) (w 0x2b6451f81b509ee 0x1394001894b0d02 0x3c5b480051272 0x1a1407e807e8007))))) (q (q (q (q (w 0x4fc103400f800a 0x1a14011807b026e 0x11f45b0886c8097 0x23fc00d87770726) (w 0x3f400789390162 0x14415800311d6 0x23ac025893880c7 0xe0318b690006)) (q (w 0x14001845f1039 0xf8409a886680c7 0x186c27183dd00ea 0x173c33e84e50042) (w 0x104184823d007a 0x48403d84011226 0xa034c0050006 0x140c414406b9226))) (q (q (w 0x9203fc8151046 0x294c03f827d07de 0x139403d802100d6 0x18c00181210cfa) (w 0x96022800500d2 0x2e1c5c281271095 0x18e1e78e250746 0x23a4034cb8309a1)) (q (w 0xafc0fe806311c6 0x33c408582070a6e 0x121401181b10212 0x524010891302da) (w 0xc03d81210cfa 0x190c00b4063800a 0x40c21a8b370c6e 0x198c4e08d6f0b3e)))) (q (q (q (w 0x9143b186bd0d22 0x140018021044a 0x1a243328952802f 0x16c42086ab0a8e) (w 0x179449080770b9e 0x8449889330b22 0x5c2d880050006 0x9403188df07e6)) (q (w 0x315c479405b8006 0x16c00185e500d6 0x103c1d7824a80c7 0x1434786910d7a) (w 0x23cc116820700d7 0x89409082450032 0x138a043c0050006 0x8f430d885907ba))) (q (q (w 0x8c1c488fd05da 0x37fc03d867d15a6 0x21c03180030042 0x2b4c46b402380b6) (w 0x8e02d80030046 0xbac2658a1d09e1 0x7a415084170ffa 0xf0c1ee88610d5e)) (q (w 0x8f4490861b09c6 0x8449889370b9a 0x237c47980050006 0x16c03180870046) (w 0xfcc00b4023804a 0x142a38952804b 0x1f9450c817a80b7 0x202c03e81bf03ce)))))) (q (q (q (q (q (w 0x16c40483a308fe 0x208c40e86650b9e 0x8435580330d12 0x199402d4063800a) (w 0x32fa03dc003012a 0x20fc5c3836f1346 0x1f608b851d047a 0x8c031807b1bf6)) (q (w 0x17941e780250042 0x232c72d40638006 0x11fc4358d6b100a 0x117c165884b0746) (w 0x8f46ff807f0a06 0xfcc01180030042 0x1403183cf004a 0x58c0ab804280f7))) (q (q (w 0x11fc43281e302ba 0x3f41658845170a 0xc010807b1046 0x24aa03dc0050046) (w 0xdbc52887e312c6 0x37ec08b851d047a 0x1ec1e780030042 0x18e012802300c6)) (q (w 0x353203dccf30005 0x78c0ae816302ae 0x23a41658b8309a2 0x9440a80fd00f6) (w 0xc010806311c6 0x371c0114025800a 0xa012c02500c6 0x1ac00b403d807a)))) (q (q (q (w 0x8b41128019040e 0x5e0028003048a 0x2bac03a828f1195 0xc440b80fd01a2) (w 0xf418484410082 0x1b200cc0050006 0x2bac170807505d6 0x1abc346866701a2)) (q (w 0xf422080170032 0xc01883090082 0x66002807b0002 0x20fc06a81cd09cd) (w 0x16c1f580710606 0x199c61687b90ebe 0x1a3430d80d10cca 0x24ac2e688f10d5e))) (q (q (w 0x1ec001851d047a 0x5c0118019022e 0x646fd8005004a 0x9401180030042) (w 0x5c6e38400802f 0x5e0028023004a 0xa00cc03510c1 0x19fc04c402388ba)) (q (w 0x24da012c005067a 0xc603d80170096 0xf0c1ea80190975 0x6c010893113da) (w 0x1341808019800a 0x8c01283650062 0xc00b833d0692 0x4c25d4025800a))))) (q (q (q (q (w 0xf0c42f80138eba 0x207449289ed0e9e 0xc6002801b0042 0x267c1e180131015) (w 0x6c010882313da 0xc04018851d000a 0xcf41a4802500a2 0x8c001808900f6)) (q (w 0x205a009c005002e 0x3714012402380f2 0xd9404480130046 0x5c5b28003002e) (w 0x2c447940038006 0x14d2009c005103e 0xd7a00bc0050766 0x141ae4023800a))) (q (q (w 0xc600283b4804b 0xd8a01ac00506c1 0x14081403d800a 0x12e00280e88083) (w 0x3e2031c00501e1 0x14082406b800a 0x1c6002833c80db 0x26e203cc005067d)) (q (w 0x142ed407b800a 0x22600284ba810f 0x16ca045c0050bf9 0x1402b4091800a) (w 0x256002860480af 0x1cc204cc0050c9d 0x1439e409b800a 0x28e002875c813f)))) (q (q (q (w 0x1d9a052c0050891 0x141ff40a7800a 0x2b6002876e8153 0x1fe205ac0050d79) (w 0x140d240b9800a 0x2fe00283ac8177 0x14ba063c0050909 0x1445c40c9800a)) (q (w 0x336002867a8197 0x117a02ac00500a9 0x1448640cf800a 0x34e002829681a3) (w 0x233206bc00502ad 0x1407a40d9800a 0x37600280fc81b7 0xd3206fc0051025))) (q (q (w 0x1416440e1800a 0x39600289be81c7 0x17d2058c0050161 0x1411140e7800a) (w 0x6e002801a81d3 0xca075c0050439 0x1438b4033800a 0x3ce002827a81e3)) (q (w 0xe1a07ac00508d9 0x141aa40f7800a 0x36002800c81f3 0x15e201fc005007d) (w 0x1420040fb800a 0x3fe00280fe81fb 0x2e2a002c0050701 0x268c2034103843e))))))))) (q (q (q (q (q (q (q (q (w 0x24b2082c3cf1362 0x205a067c81d019e 0x252a084c82b15a6 0x24e2086c8f715a6) (w 0xbc0ae410f82d6 0xbe06d81ef01ee 0x97a06dc3011a21 0x2941034113966e)) (q (w 0x29411840cb8196 0x18c0368206822b 0x1b407480228233 0x18c09b80cc81d3) (w 0x1c407c80e9040e 0x45400b40638d0a 0xea00bc00300f2 0x29c01e839101d6))) (q (q (w 0xee07a82070096 0x1a1407c800d0195 0x94408c400d80e2 0xfc169403d86fe) (w 0x2e201fc67d00e2 0x3bc01a404b8262 0x1e62898b210276 0x138c6d7860b1369)) (q (w 0xe8c61186d9020a 0x8f41e785c90cea 0x46008803e814f 0x2fbc3d782f90191) (w 0xcac0b385c9047a 0xfe33a861b0c06 0x3261e18d2b1b55 0xf6038803d0171)))) (q (q (q (w 0x24bc4a082d71285 0x3643e040b98006 0x33600184e501ba 0x5740b180810085) (w 0x1aac01988208087 0x29ac42140818006 0x257403781bf0e7e 0x19843328863011e)) (q (w 0x8f404b810306de 0x24ec35584370a3a 0x20408b83cf0042 0x250405c89430006) (w 0x270c470406f8006 0x25044a186ab00de 0x41c47a406f8006 0x250405c808100de))) (q (q (w 0x20b2037c0031286 0xc9a040c861018e 0x4ac68d8161151a 0x554289408f83c6) (w 0x14dc056409781ca 0x2e61d181c513f6 0x23c017886d109a 0x3dc05c884a805f)) (q (w 0xb5c5c9886b01e6 0x23c0378675005e 0xfcc03188ea811f 0x3e402e804a8173) (w 0xb5c33e88e904fa 0x1b6202ec08f0172 0x14dc4a583a3038a 0x31c05680cd109a))))) (q (q (q (q (w 0x276c60a408f85ae 0xc03d84e502b6 0x23c43681e30256 0x255203dc05d05ae) (w 0xc02e807b0bd2 0x23e00788ea80f7 0x23c01082d707ed 0x176001805d00f6)) (q (w 0x17441482d71055 0xc4115405d808a 0x139404f8c1a8063 0xb5c47f407b8006) (w 0x4c08480b111fa 0x18c46b401380ba 0x384189814c80bb 0x23e11486b103e6))) (q (q (w 0x464658853f14a9 0x158c238820115b2 0xa9a05cc00309ca 0x14ec29c860d05a2) (w 0x308c0428533180e 0x21341d189fb010b 0x2f408883c5018e 0x19d4009814910da)) (q (w 0x25441b2800100de 0x14ec4da40bd879e 0x27ec2998c071296 0x213402783a30172) (w 0x52405e819d018e 0x25441b280010cea 0x2f61e7806f0026 0x193436e86190329)))) (q (q (q (w 0x3546258dd702a6 0x139464e84f701be 0x1f143f140e58006 0x186407486a3182a) (w 0x15ec03d864d0cce 0x52407286c1137a 0x21b41ee811106ca 0x1cc001831f09ca)) (q (w 0xd9411480310202 0x23c42681c10d62 0x2eb2018c0e310da 0x54c2c086dd0a9a) (w 0x13dc65880d51bae 0xc2728111193a 0x147c15c82e680e7 0x28fc2bd8ad91296))) (q (q (w 0x24b403b80730a8a 0xc7c0df84e507ba 0x1bc01886b10006 0x4c05e88ff10da) (w 0x2f447f86b10a5a 0x36c44a5403185ae 0x46460186fb0a9a 0x25bc27284f71962)) (q (w 0x14ec29c860d0e7e 0x121c61183fd0a6e 0x247433a83d50746 0x103429f806680e7) (w 0x29403680df151e 0x2ec272809f05a6 0x70403988ff0d62 0x1c434280c7109a)))))) (q (q (q (q (q (w 0x4c03788eb10da 0x1ea033c0030062 0x31c5c18c070a9a 0x215c46b81c907aa) (w 0x19f456986ab1386 0xc4009814900ce 0x257c062869c80cf 0x20dc3f989650e82)) (q (w 0x7740f388d71706 0x1aac21b80151386 0x19c2b1848d15a6 0x5603786750062) (w 0xe8c24383c50109 0xf7408881c10cea 0x14ec29c89608063 0xf3c4fd8533180e))) (q (q (w 0x25440a4804f0746 0x13e475884d123a 0x19e00a82b51271 0xbfc3fe85470619) (w 0x4c0e48067186e 0xf7400a810f1272 0x25400b83f080cf 0x38404780550626)) (q (w 0x1c0403388f303e6 0x24e4355801311be 0x284401b801510c2 0x8a00bc0151272) (w 0x9a40a9820d01aa 0x1ccc39a870d0dca 0x8f420380770cce 0x23cc04684370d1a)))) (q (q (q (w 0x1c040e083dd0062 0x24cc482806f10c2 0x284446f810f0d56 0x5c42080131272) (w 0x73c0534023802a 0x15407188f280ab 0x5c4208023056a 0x43c499890500de)) (q (w 0x4c49c8a1111be 0x171c4904017802a 0x1bc00a810f002e 0x540638936802b) (w 0x14dc2a6810a802f 0x19d41d18487180e 0x7241ea80171096 0x23f4009806f10d6))) (q (q (w 0x544aa893715a6 0x14e45fb855a8047 0x27ec2998c070a76 0x1561d181cf079e) (w 0x19d402a846311d1 0x253448c801300de 0x8449b8ad311fa 0x212c011819d12aa)) (q (w 0xea009c015002e 0x1a1400280f11666 0x2b200ac0b101f2 0x10a00bc0dd16a2) (w 0x11fa011c1e301ba 0x2134436803b8746 0x2c447f82cb0046 0x4a021c0131056))))) (q (q (q (q (w 0x2132021c04316d2 0xe4c1d180250082 0x57406b806480ab 0x3740f181631902) (w 0x2c441c40678006 0xaf4118406d9012 0x1040cd80ff006a 0x85c29040358006)) (q (w 0xcec02c865b0ea6 0x1e2c52889e911b6 0x46c3f1873f0f92 0x19d40098aaf1c2a) (w 0x97202cc3cf00de 0xd44b386a50726 0x160c33889dd0a9a 0x16c6a08dd7040e))) (q (q (w 0x23fc01c85471b7e 0xc04f81e30162 0x25f40768d408073 0x201c34e81eb0a6e) (w 0x301c3ed81d112be 0x23fc1d180dd0d4a 0x2bc62740778162 0xbac17f8065100e)) (q (w 0x14dc51f8a6d0856 0x7c03b854d0b06 0x78c04f8039109a 0x37406c805910da) (w 0x1bc021867512a2 0x20ac05888ff079e 0x213200fc8eb0006 0xb2c02a886d08fe)))) (q (q (q (w 0x1c405888ff00ce 0x4c415801f0073 0xd200fc01316d2 0xad400f40438ce2) (w 0x266c27c8d3e80b3 0x19d421789e91406 0x29443c6895f0fbe 0x1e7c3cb879b0e8e)) (q (w 0x162c6fc823d079e 0x17544118825102a 0x4c03780cf0066 0x16400f86ab0042) (w 0x28440b40658002 0x1bc0678033035e 0xc2411e86ab0026 0x19407e8059003e))) (q (q (w 0x40c01b885e8067 0x84492823d00fa 0x4c6e3851d079e 0xde0198059003e) (w 0x7c009851d0589 0x7a019c0370066 0x20aa00fc0331422 0x212a019c8ff0162)) (q (w 0x255201bc86b0076 0x19c01b403b803e 0x14400f80130596 0x32a01bc013003e) (w 0x84051837b0226 0x4a028c67f00e2 0x7c01b892b0016 0x4e281800b8076))))))) (q (q (q (q (q (q (w 0xbc00980cd1295 0x250c06786751b42 0x114001800b0c6a 0x20aa00fc8eb1056) (w 0x3e00f8045001e 0xc040098b851c61 0x3cc00b40138016 0x26ec5c98283002f)) (q (w 0x114010800b0c6a 0x105200fc003001e 0x2cc3ed845b0f1a 0x207430186cb12c6) (w 0x205441183cf0b8a 0x84005801f1042 0x25a00fc003001e 0x5456685770462))) (q (q (w 0x1c0cf806b01a6 0x4c400280f10096 0x270c038867d0042 0x922002c0030dd2) (w 0xdfc1e1813f0f86 0xfd45a0823506f6 0x1441088230c36 0x7c03886e90b86)) (q (w 0x3c01080450cfa 0x1600183f30016 0x144268031009d 0x19d447589510002) (w 0x1e06380031286 0x122007c3f300c5 0xc4a1801b00e6 0xaaa003c007016e)))) (q (q (q (w 0x2c421893b0746 0x1f5c20a40158006 0x2e0c5c2899b003f 0x5433a86031846) (w 0x15342b78c9d085a 0x52400580c700f6 0x841ea81c9033a 0x1c33e89bb000a)) (q (w 0x210c30d8654802b 0x1400588e11276 0x312017c003018e 0x20442281a70ac6) (w 0x31c010800b003a 0x113c004401d8cea 0x1e3c3d8861b0b16 0x1f440b488e313c2))) (q (q (w 0xf4c1e487c90f9e 0xe8c6118167079e 0x19d4301801d039e 0x14010800b005e) (w 0x1c33e868f0b86 0x2fe419d4009802a 0x1c2c08885d305ea 0x238c177893b12ba)) (q (w 0x36c4f6873f0e86 0x2c18081c907aa 0x166c49d40158006 0xc00ec00b11c2) (w 0x174c0638012805f 0x83403c40318016 0x256c41b843d0726 0xeec36582090ac6))))) (q (q (q (q (w 0xc447188570c36 0x5401786750c06 0x8400580090602 0x3a002c005000e) (w 0x1600380050022 0x116c20a40079272 0xe54250878d004e 0x92405982fd0fb6)) (q (w 0x1b2c1fa8cbb12c6 0x24c430d85c50b16 0x2c30180070042 0xf3c0028933125e) (w 0x1e00288df0006 0x32ec1ca83a105e5 0x8d41bd83c31846 0x17142c583f51682))) (q (q (w 0x24e4087867f0c36 0x24bc00586750c06 0x1c41b280051266 0x2600180070036) (w 0x6410483930121 0x241808939021e 0x2c002892f000e 0x15c06540058006)) (q (w 0x205a003c053117e 0x19f44dd868f002e 0x26002803315a6 0xc4a18ad311e9) (w 0x10b400f8abc801f 0x2c0858c9d0a9a 0x380c47881a70a6e 0x18d447f8021021a)))) (q (q (q (w 0x2c002800f0cea 0x10b401589a68023 0x69c29b8c9d01be 0x17142d38675125a) (w 0x2b4c002800b001e 0x1f6c0c1846e802b 0x4441e589590ca6 0x21b42a681c107ba)) (q (w 0x27c05c8c1b109a 0x52430184e5018e 0xc005868111d6 0x23ac00a8017821a) (w 0x3c004801115a6 0x329c3ad4009800a 0x2fc008c7ab0a76 0x14144f08a91111e))) (q (q (w 0xcac1eb89a10f5e 0x8f41328887028a 0x84086861b17de 0x447c88ff11ae) (w 0x3c2e986030cea 0x223c00840158016 0x1ebc28289e11522 0x994443803f0656)) (q (w 0x19d430d8bef047a 0x4600585d30c06 0xcc4a888eb002e 0x3c004801515a6) (w 0x172004c0050002 0x36002800d06ca 0x18d447f80210181 0x3400580050d0a)))))) (q (q (q (q (q (w 0x14dc27540158006 0x994195854d1522 0x3430186750c36 0x2b4c002800f0016) (w 0x432006c009002a 0x1c400a800d000e 0x16a003c0050012 0x132004c0350ce2)) (q (w 0x180c26580b307ba 0x21840fc87fd0b8a 0x24bc3578b2503d2 0x23cc49c810f0016) (w 0x24840018007000a 0x61c4d24005800e 0x1e002800b120e 0x2641bc826f02bd))) (q (q (w 0x37416587cd0152 0x3603880e9102e 0xc4a180210039 0xb7404180c2801f) (w 0xbac3ff809d03ea 0x46c5c08193035a 0x218c1d18557038a 0xb2c06c80231086)) (q (w 0x1f8c37c8747000a 0x250c010893b12c6 0x56001800b079e 0x32ac32d834b1245) (w 0x1e6400a8821022e 0x258c3f187dd14a2 0x841e7893b001e 0x14005894311c2)))) (q (q (q (w 0xa435c400f8006 0x24fc20a85950ed2 0x120c528878d099a 0x2cc3f187db060a) (w 0x19d41e788031976 0x162c30d80470c06 0x1b2c22383f5187a 0x33a00ac0050016)) (q (w 0x1400583f5187a 0x2e140304017801e 0x208c16580230033 0x76002800b0042) (w 0x21340e2890711d5 0x20ac01182cb10da 0x7e00780050016 0x3c00f80170039))) (q (q (w 0x765b48004802f 0x38a42cc401f802e 0x9410685c30726 0x19c4068842d0d1e) (w 0x10402d84fd0cca 0x1b1a013c00b0a8e 0xa64228b85039e 0x45c01485c50029)) (q (w 0x2c3018005079e 0x1b2c16c8248802b 0x23944718af10412 0x8401380151706) (w 0x140058017003e 0x2200ac00f0002 0xe8c426854703de 0x23ac4158e310726))))) (q (q (q (q (w 0x2c00a8301001e 0x19c03488e28013 0x84013807f0026 0x542e986350012) (w 0x10a004c00f0016 0x151c02d839303ba 0x27340098e3110ca 0x8400583010ba6)) (q (w 0x24c1088e268027 0x125413282090656 0x238c30d858b07ea 0x4010801311ca) (w 0x1d3c00786030cea 0x54002800b0602 0x77404d40138012 0x15442686710a8e))) (q (q (w 0x21b471883930746 0x243a7801311d6 0x2c00780150602 0x1c72004c003000a) (w 0x1f3c1b389e10a12 0x9240558af10f92 0x74019400f82ce 0x1c05540138012)) (q (w 0x1e002800b0aae 0x205c3578a871649 0x1b400380750046 0x2c07d8309004e) (w 0x147400240078006 0x186c0078004802b 0x162c00585c50cea 0x2400a88f0801f)))) (q (q (q (w 0x560048013000e 0x5e00182f70009 0x9e46528d0f0821 0x3c1c980b5041a) (w 0x1a3400b86750c06 0x2c00a86af19d6 0x37ec0048013000e 0x840048005000e)) (q (w 0x371c07e40078026 0x1e0048005000e 0x23d447c801111ed 0x8400380090002) (w 0x33aa000c0030026 0x1c00586350506 0xc00980010042 0x238c02f82648003))) (q (q (w 0x235c47080210d5e 0x24003800111d6 0x600180050016 0x400280391b99) (w 0x208c7198820800f 0x84002800b103a 0xf403880e9025a 0xc00080070cfe)) (q (w 0x9242208b868013 0x64002800b0d96 0xf0c0048017004e 0x27c09681430146) (w 0x13fc00580e9007a 0x19fc0108071000a 0x260018001000e 0x145b28dc50019)))))))) (q (q (q (w 0x260048001000e 0x3a401e809f0059 0x4003867f00e2 0x22a004c0030012) (w 0x2ea40778743142a 0x81c0488393166e 0x97c3d788630266 0x224051837b046a)) (q (w 0x1c42e689ed0786 0xfcc003867f0042 0x240058301133e 0xc000801b000a) (w 0x2e141e18c22801b 0xfcc004802700a2 0x180c33a80010036 0x1c010800d1276))) (q (w 0x205a006c0030016 0x155c03a80670936 0x1c00280fb04ca 0x2c00680090002) (w 0xf8006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,182),(1,229),(2,86),(3,248),(4,40),(5,112),(6,65),(7,843800),(16,2040039),(18,12617924756),(56,1499315),(67,12617965732),(72,12617965701),(100,472928158025234695307273773092),(115,616566683009358502742650429572),(179,208914793406524),(405,943345372953688209717109497897),(1458,16711688375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696166 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (w 0x460008b65000d 0x9410680c901cd 0x59c1c980870122 0x186c00781490656) (w 0x1c400284ff0c6a 0x19d40048001000e 0x3400888f50c06 0x4447b80030016)) (w 0x38021001a 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h28 h44 h59 h60 h62 h63 h64 h92 h100 h106 h112 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3911,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 (R u1 Z847 1) 21),(R (R Z1631 u28 28) u64 64),Z2753⟩,⟨⟨Z181,Z3990,Z181,Z181⟩,(R Z1037 u92 92),Z1905,(R u121 Z3039 121)⟩,⟨⟨(R u106 Z503 106),(R Z4079 u100 100),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1200,(R u44 Z2171 44),Z3495⟩,⟨Z678,(R Z1392 u92 92),(R u112 (R Z2482 u108 108) 112),Z3749⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3932,(R u1 Z38 1),(R u1 Z38 1)⟩,Z920,(R u37 (R u1 Z1677 1) 37),(R u63 Z2814 63)⟩,⟨⟨Z308,(R Z4011 u60 60),Z308,Z308⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1959 37),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z539,(R Z4104 u100 100),Z539,Z539⟩,Z1224,(R (R (R u44 (R Z2249 u42 42) 44) u48 48) u60 60),Z3563⟩,⟨Z736,(R u62 Z1515 62),(R Z2591 u122 122),Z3810⟩⟩,⟨⟨⟨Z88,Z3951,Z88,Z88⟩,Z954,Z1773,(R Z2885 u64 64)⟩,⟨⟨Z403,Z4035,Z403,Z403⟩,(R u85 Z1110 85),(R u101 Z2000 101),Z3325⟩,⟨⟨Z559,Z4144,Z559,Z559⟩,(R u121 Z1271 121),(R u112 Z2359 112),Z3615⟩,⟨Z778,(R Z1551 u126 126),Z2646,Z3854⟩⟩,⟨⟨⟨Z139,Z3971,Z139,Z139⟩,Z988,(R u44 Z1833 44),(R u121 Z2935 121)⟩,⟨⟨Z473,Z4057,Z473,Z473⟩,(R u85 Z1168 85),(R u57 Z2080 57),Z3434⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1339 u122 122),(R u112 Z2413 112),Z3665⟩,⟨Z809,Z1582,Z2680,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3918,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z873 65) 85),Z1641,(R u62 Z2768 62)⟩,⟨⟨(R Z191 u100 100),(R Z3994 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,(R Z1041 u92 92),(R u37 Z1910 37),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z512,Z4087,Z512,Z512⟩,Z1206,Z2181,Z3509⟩,⟨Z694,(R u21 Z1452 21),(R u112 (R Z2487 u108 108) 112),Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3936,(R u1 Z45 1),(R u1 Z45 1)⟩,Z926,(R u101 (R u65 Z1703 65) 101),Z2829⟩,⟨⟨Z332,Z4019,Z332,Z332⟩,(R u21 Z1080 21),(R u37 Z1970 37),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z544,(R Z4109 u100 100),Z544,Z544⟩,Z1228,(R u101 Z2304 101),Z3569⟩,⟨Z747,(R u62 Z1519 62),(R Z2615 u59 59),Z3825⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3956,(R u1 Z104 1),(R u1 Z104 1)⟩,Z962,Z1787,Z2907⟩,⟨⟨(R u65 Z434 65),Z4040,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1131 21),Z2023,Z3333⟩,⟨⟨Z565,Z4150,Z565,Z565⟩,Z1288,(R u112 Z2370 112),Z3620⟩,⟨Z783,(R u63 Z1557 63),Z2651,Z3873⟩⟩,⟨⟨⟨Z151,Z3976,Z151,Z151⟩,(R Z1013 u28 28),(R u37 Z1882 37),(R u121 Z2939 121)⟩,⟨⟨Z488,Z4061,Z488,Z488⟩,Z1180,(R u121 (R u106 Z2100 106) 121),Z3446⟩,⟨Z621,(R (R Z1363 u28 28) u59 59),Z2426,Z3690⟩,⟨(R u112 Z813 112),Z1591,Z2688,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3922,(R u65 Z25 65),(R u65 Z25 65)⟩,Z896,(R Z1654 u92 92),Z2791⟩,⟨⟨Z285,Z4002,Z285,Z285⟩,(R u85 Z1061 85),(R u101 Z1933 101),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z518,Z4091,Z518,Z518⟩,Z1216,(R Z2217 u108 108),Z3517⟩,⟨Z713,(R u85 Z1487 85),Z2541,Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3942,(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,Z1728,(R Z2856 u127 127)⟩,⟨⟨Z336,Z4024,Z336,Z336⟩,(R u21 Z1086 21),(R u101 Z1986 101),(R u112 Z3310 112)⟩,⟨⟨Z548,Z4126,Z548,Z548⟩,Z1235,(R u101 Z2317 101),Z3575⟩,⟨Z767,Z1529,(R Z2619 u59 59),Z3829⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3962,(R u65 Z117 65),(R u65 Z117 65)⟩,Z970,Z1811,Z2911⟩,⟨⟨(R u65 Z447 65),Z4045,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1142 21),(R u112 Z2046 112),Z3341⟩,⟨⟨(R u44 Z583 44),(R Z4156 u60 60),(R u44 Z583 44),(R u44 Z583 44)⟩,(R Z1310 u28 28),Z2395,Z3645⟩,⟨Z791,Z1561,Z2659,Z3877⟩⟩,⟨⟨⟨Z158,Z3982,Z158,Z158⟩,Z1019,(R u101 Z1891 101),(R u121 Z2944 121)⟩,⟨⟨(R u106 Z495 106),(R Z4067 u100 100),(R u106 Z495 106),(R u106 Z495 106)⟩,Z1190,(R u106 Z2152 106),Z3458⟩,⟨Z647,(R Z1367 u59 59),(R u112 Z2465 112),Z3722⟩,⟨(R u112 Z818 112),(R Z1605 u127 127),Z2700,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3926,(R u65 Z32 65),(R u65 Z32 65)⟩,Z901,(R Z1658 u92 92),Z2806⟩,⟨⟨Z291,Z4007,Z291,Z291⟩,(R u85 Z1066 85),(R u101 Z1938 101),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z528,Z4095,Z528,Z528⟩,Z1220,(R Z2221 u108 108),Z3524⟩,⟨Z721,(R u62 Z1510 62),Z2567,Z3787⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3946,(R u65 Z68 65),(R u65 Z68 65)⟩,Z943,(R u106 Z1758 106),Z2863⟩,⟨⟨Z353,Z4029,Z353,Z353⟩,(R u85 Z1106 85),(R u101 Z1996 101),Z3319⟩,⟨⟨Z555,(R Z4130 u60 60),Z555,Z555⟩,(R u57 Z1248 57),(R u62 Z2339 62),Z3591⟩,⟨Z772,Z1540,Z2642,Z3835⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3966,(R u65 Z127 65),(R u65 Z127 65)⟩,Z982,(R Z1815 u100 100),(R u57 Z2926 57)⟩,⟨⟨Z462,Z4051,Z462,Z462⟩,(R u85 Z1158 85),(R u112 Z2057 112),Z3412⟩,⟨(R Z612 u92 92),(R Z1314 u28 28),(R u63 Z2402 63),Z3658⟩,⟨Z805,(R u63 Z1569 63),Z2674,Z3881⟩⟩,⟨⟨⟨Z172,Z3986,Z172,Z172⟩,Z1028,(R u101 Z1896 101),(R u57 Z2955 57)⟩,⟨⟨Z499,Z4073,Z499,Z499⟩,Z1195,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3467⟩,⟨(R Z668 u69 69),(R Z1388 u92 92),(R u112 Z2475 112),Z3733⟩,⟨(R u112 Z823 112),(R Z1627 u28 28),(R u101 (R u85 Z2736 85) 101),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3913,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 (R u1 Z849 1) 21),(R (R Z1632 u28 28) u64 64),(R u62 Z2764 62)⟩,⟨⟨Z184,Z3991,Z184,Z184⟩,Z1038,(R u37 Z1906 37),(R u121 Z3040 121)⟩,⟨⟨(R u106 Z504 106),(R Z4080 u100 100),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1201,(R u44 Z2174 44),Z3500⟩,⟨Z681,Z1393,(R u112 (R Z2483 u108 108) 112),Z3752⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3933,(R u1 Z39 1),(R u1 Z39 1)⟩,Z923,(R u37 (R u1 Z1678 1) 37),(R u63 Z2815 63)⟩,⟨⟨Z309,(R Z4012 u60 60),Z309,Z309⟩,Z1076,(R u37 Z1960 37),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z541,(R Z4106 u100 100),Z541,Z541⟩,Z1225,Z2276,Z3564⟩,⟨Z737,(R u62 Z1516 62),(R Z2592 u122 122),Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3953,(R u1 Z92 1),(R u1 Z92 1)⟩,Z956,Z1775,Z2900⟩,⟨⟨Z404,Z4036,Z404,Z404⟩,(R u85 Z1111 85),Z2009,Z3327⟩,⟨⟨Z560,(R Z4145 u60 60),Z560,Z560⟩,(R u121 Z1274 121),(R u106 Z2362 106),Z3616⟩,⟨Z779,Z1553,Z2647,Z3861⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,Z989,(R u44 Z1836 44),(R u121 Z2936 121)⟩,⟨⟨Z476,Z4058,Z476,Z476⟩,(R u85 Z1169 85),(R u57 Z2083 57),Z3436⟩,⟨(R (R Z617 u92 92) u108 108),(R (R Z1340 u92 92) u122 122),(R u112 Z2415 112),Z3668⟩,⟨(R u112 Z810 112),Z1584,Z2682,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3919,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z875 65) 85),Z1642,(R u62 Z2770 62)⟩,⟨⟨Z258,Z3997,Z258,Z258⟩,(R u21 Z1044 21),(R u37 Z1911 37),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z513,Z4088,Z513,Z513⟩,Z1213,Z2183,Z3510⟩,⟨Z697,(R Z1470 u61 61),(R u57 Z2490 57),Z3775⟩⟩,⟨⟨⟨Z61,(R Z3937 u60 60),Z61,Z61⟩,Z927,(R u101 (R u65 Z1704 65) 101),Z2838⟩,⟨⟨Z333,Z4020,Z333,Z333⟩,(R u21 Z1081 21),(R u37 Z1972 37),(R u112 Z3307 112)⟩,⟨⟨Z545,(R Z4110 u100 100),Z545,Z545⟩,Z1229,(R u101 Z2310 101),Z3570⟩,⟨Z748,(R u62 Z1520 62),(R Z2616 u59 59),Z3826⟩⟩,⟨⟨⟨Z113,Z3957,Z113,Z113⟩,Z967,Z1808,Z2908⟩,⟨⟨(R u65 Z437 65),Z4042,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1133 21),Z2030,Z3334⟩,⟨⟨Z566,(R Z4151 u60 60),Z566,Z566⟩,Z1293,(R u106 Z2373 106),Z3635⟩,⟨Z785,Z1558,Z2653,Z3874⟩⟩,⟨⟨⟨Z155,Z3977,Z155,Z155⟩,(R Z1014 u28 28),(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121)⟩,⟨⟨(R u106 Z489 106),(R Z4062 u60 60),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1182,(R u121 Z2102 121),Z3447⟩,⟨Z622,(R (R Z1364 u28 28) u59 59),(R Z2434 u127 127),Z3716⟩,⟨Z814,Z1596,Z2691,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3923,(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,(R Z1655 u92 92),Z2792⟩,⟨⟨Z287,Z4003,Z287,Z287⟩,(R u85 Z1062 85),(R u101 Z1934 101),(R u121 Z3150 121)⟩,⟨⟨Z519,Z4092,Z519,Z519⟩,Z1217,(R Z2218 u108 108),Z3519⟩,⟨Z714,Z1500,Z2562,Z3783⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3943,(R u65 Z65 65),(R u65 Z65 65)⟩,Z934,(R Z1734 u42 42),(R Z2858 u127 127)⟩,⟨⟨Z344,Z4026,Z344,Z344⟩,Z1102,(R u101 Z1987 101),(R (R Z3312 u126 126) u127 127)⟩,⟨⟨Z550,Z4127,Z550,Z550⟩,(R u57 Z1239 57),(R u101 Z2320 101),Z3577⟩,⟨Z768,Z1532,Z2621,Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3963,(R u65 Z118 65),(R u65 Z118 65)⟩,Z971,(R Z1812 u100 100),(R u57 Z2916 57)⟩,⟨⟨Z455,Z4046,Z455,Z455⟩,(R u21 Z1144 21),Z2047,Z3347⟩,⟨⟨(R Z586 u28 28),(R Z4157 u60 60),(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1311 u28 28),(R u63 Z2398 63),Z3649⟩,⟨Z794,(R u63 Z1562 63),Z2660,Z3878⟩⟩,⟨⟨⟨Z159,Z3983,Z159,Z159⟩,Z1022,(R u101 Z1892 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z496,Z4069,Z496,Z496⟩,Z1191,(R u106 Z2161 106),Z3460⟩,⟨Z648,Z1378,(R u112 Z2469 112),Z3724⟩,⟨(R u112 Z819 112),Z1606,(R u37 (R u21 Z2710 21) 37),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3927,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z903,Z1659,(R u63 Z2811 63)⟩,⟨⟨(R Z298 u69 69),Z4008,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1068 85),(R u101 Z1939 101),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z531,Z4096,Z531,Z531⟩,Z1221,Z2222,Z3525⟩,⟨Z723,Z1511,Z2583,Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R u65 Z69 65),(R u65 Z69 65)⟩,Z944,(R Z1761 u100 100),(R Z2880 u64 64)⟩,⟨⟨Z400,Z4030,Z400,Z400⟩,(R u85 Z1107 85),(R u101 Z1997 101),Z3321⟩,⟨⟨Z556,Z4141,Z556,Z556⟩,(R u57 Z1251 57),(R u62 Z2349 62),Z3596⟩,⟨Z773,Z1543,Z2643,Z3837⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3967,(R u65 Z128 65),(R u65 Z128 65)⟩,Z983,Z1819,(R u57 Z2927 57)⟩,⟨⟨Z465,Z4052,Z465,Z465⟩,(R u85 Z1159 85),(R Z2060 u100 100),Z3427⟩,⟨(R Z613 u108 108),(R (R Z1336 u92 92) u122 122),(R Z2404 u48 48),Z3660⟩,⟨Z806,(R u63 Z1571 63),Z2675,Z3882⟩⟩,⟨⟨⟨Z173,Z3987,Z173,Z173⟩,Z1031,(R u101 Z1898 101),(R u121 Z3027 121)⟩,⟨⟨(R u106 Z500 106),Z4074,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1196,(R (R u106 Z2168 106) u122 122),Z3470⟩,⟨(R Z669 u69 69),(R Z1389 u92 92),(R u112 Z2476 112),Z3735⟩,⟨Z830,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),(R Z3906 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3914,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 (R u65 Z862 65) 85),Z1634,Z2766⟩,⟨⟨(R Z189 u100 100),Z3992,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1039 u92 92),(R u37 Z1907 37),(R u121 Z3041 121)⟩,⟨⟨(R u106 Z505 106),Z4083,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1202,(R u44 Z2175 44),Z3501⟩,⟨Z684,Z1447,(R u112 (R Z2484 u108 108) 112),Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3934,(R u1 Z43 1),(R u1 Z43 1)⟩,Z924,(R u101 (R u65 Z1692 65) 101),(R u63 Z2823 63)⟩,⟨⟨(R Z323 u5 5),Z4017,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1077 21),(R u37 Z1961 37),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z542,(R Z4107 u100 100),Z542,Z542⟩,Z1226,(R u37 Z2278 37),Z3566⟩,⟨Z740,Z1517,(R Z2593 u122 122),Z3820⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3954,(R u1 Z102 1),(R u1 Z102 1)⟩,Z957,Z1782,Z2903⟩,⟨⟨Z405,Z4037,Z405,Z405⟩,(R u85 Z1112 85),Z2011,Z3328⟩,⟨⟨Z562,Z4148,Z562,Z562⟩,(R u121 Z1277 121),(R u112 (R u106 Z2366 106) 112),Z3617⟩,⟨Z780,Z1554,Z2648,Z3866⟩⟩,⟨⟨⟨Z149,Z3974,Z149,Z149⟩,Z990,Z1841,(R u121 Z2937 121)⟩,⟨⟨(R Z481 u42 42),Z4059,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1170 85),(R u121 (R u106 Z2093 106) 121),Z3437⟩,⟨Z618,Z1341,(R u112 Z2417 112),Z3670⟩,⟨Z811,Z1585,Z2684,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3920,(R u65 Z22 65),(R u65 Z22 65)⟩,Z883,Z1646,(R u62 Z2771 62)⟩,⟨⟨Z261,Z3998,Z261,Z261⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1913 37),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z515,Z4089,Z515,Z515⟩,Z1214,Z2188,Z3512⟩,⟨Z702,(R u85 Z1475 85),Z2511,Z3776⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3940,(R u65 Z62 65),(R u65 Z62 65)⟩,Z929,Z1712,Z2839⟩,⟨⟨Z334,Z4021,Z334,Z334⟩,(R u21 Z1083 21),Z1983,Z3308⟩,⟨⟨Z546,(R (R Z4111 u60 60) u100 100),Z546,Z546⟩,Z1230,(R u101 Z2311 101),Z3572⟩,⟨Z749,Z1521,Z2617,Z3827⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3958 u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,Z968,Z1809,Z2909⟩,⟨⟨(R u65 Z440 65),Z4043,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1140 21),(R Z2033 u48 48),Z3337⟩,⟨⟨(R u44 Z572 44),Z4154,(R u44 Z572 44),(R u44 Z572 44)⟩,Z1296,Z2382,Z3639⟩,⟨Z788,Z1559,Z2654,Z3875⟩⟩,⟨⟨⟨Z156,(R Z3978 u60 60),Z156,Z156⟩,(R Z1015 u28 28),(R u101 Z1889 101),(R u121 Z2942 121)⟩,⟨⟨Z491,Z4065,Z491,Z491⟩,Z1187,(R u121 Z2106 121),Z3451⟩,⟨(R Z643 u5 5),(R (R Z1365 u28 28) u59 59),(R u112 Z2463 112),Z3719⟩,⟨Z815,(R Z1601 u127 127),(R Z2696 u100 100),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3924,(R u65 Z27 65),(R u65 Z27 65)⟩,Z898,Z1656,(R Z2803 u126 126)⟩,⟨⟨Z288,Z4004,Z288,Z288⟩,(R u85 Z1064 85),(R u101 Z1936 101),(R (R Z3155 u126 126) u127 127)⟩,⟨⟨Z520,Z4093,Z520,Z520⟩,Z1218,(R Z2219 u108 108),Z3521⟩,⟨Z719,(R u62 Z1504 62),Z2563,Z3784⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3944,(R u65 Z66 65),(R u65 Z66 65)⟩,Z936,(R u106 Z1755 106),Z2859⟩,⟨⟨(R Z349 u69 69),Z4027,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1103 85),(R u101 Z1988 101),Z3317⟩,⟨⟨Z551,Z4128,Z551,Z551⟩,(R u57 Z1242 57),Z2325,Z3578⟩,⟨Z769,Z1537,Z2630,Z3832⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3964,(R u65 Z125 65),(R u65 Z125 65)⟩,Z980,(R Z1813 u100 100),(R u57 Z2917 57)⟩,⟨⟨Z459,(R Z4047 u60 60),Z459,Z459⟩,(R u85 Z1156 85),(R u112 Z2051 112),Z3384⟩,⟨⟨Z592,(R Z4162 u60 60),Z592,Z592⟩,(R Z1312 u28 28),(R u63 Z2399 63),Z3652⟩,⟨(R Z799 u48 48),(R u63 Z1563 63),Z2663,Z3879⟩⟩,⟨⟨⟨Z160,Z3984,Z160,Z160⟩,Z1025,(R u101 Z1894 101),(R u62 (R u57 Z2951 57) 62)⟩,⟨⟨Z497,Z4071,Z497,Z497⟩,Z1193,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3464⟩,⟨Z656,Z1385,(R u112 Z2470 112),Z3727⟩,⟨(R u112 Z821 112),Z1608,(R u37 (R u21 Z2716 21) 37),Z3903⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3928 u100 100),Z35,Z35⟩,Z906,(R u37 (R u1 Z1666 1) 37),Z2812⟩,⟨⟨Z300,Z4009,Z300,Z300⟩,(R u85 Z1069 85),(R u101 Z1941 101),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z532,(R Z4097 u60 60),Z532,Z532⟩,Z1222,(R u44 Z2232 44),Z3528⟩,⟨Z724,Z1512,(R Z2588 u122 122),Z3791⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3948,(R u65 Z70 65),(R u65 Z70 65)⟩,Z945,Z1765,(R Z2881 u64 64)⟩,⟨⟨Z401,(R Z4031 u60 60),Z401,Z401⟩,(R u85 Z1108 85),(R u101 Z1998 101),Z3322⟩,⟨⟨Z557,Z4142,Z557,Z557⟩,(R u121 Z1265 121),(R (R Z2351 u42 42) u48 48),Z3598⟩,⟨Z775,(R Z1548 u126 126),Z2644,Z3840⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3968,(R u65 Z129 65),(R u65 Z129 65)⟩,Z984,(R u44 Z1820 44),(R u57 Z2928 57)⟩,⟨⟨Z470,(R Z4053 u100 100),Z470,Z470⟩,(R u85 Z1166 85),Z2064,Z3432⟩,⟨(R (R Z614 u92 92) u108 108),(R (R Z1337 u92 92) u122 122),(R u112 Z2409 112),Z3661⟩,⟨(R u112 Z807 112),(R u63 Z1572 63),Z2677,Z3883⟩⟩,⟨⟨⟨Z175,Z3988,Z175,Z175⟩,Z1034,(R u101 Z1901 101),(R u121 Z3028 121)⟩,⟨⟨(R u106 Z501 106),Z4075,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1197,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3488⟩,⟨(R Z670 u69 69),(R Z1390 u92 92),(R u112 Z2477 112),Z3742⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1629 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3915 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z868 65) 85),Z1640,(R u62 Z2767 62)⟩,⟨⟨(R Z190 u100 100),(R Z3993 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1040 u92 92),(R u37 Z1908 37),Z3083⟩,⟨⟨Z506,Z4084,Z506,Z506⟩,Z1203,(R u44 Z2179 44),Z3508⟩,⟨Z687,(R u21 Z1449 21),(R u112 (R Z2486 u108 108) 112),Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3935,(R u1 Z44 1),(R u1 Z44 1)⟩,Z925,(R u101 (R u65 Z1698 65) 101),(R u63 Z2824 63)⟩,⟨⟨Z331,Z4018,Z331,Z331⟩,(R u21 Z1078 21),(R u37 Z1969 37),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z543,(R Z4108 u100 100),Z543,Z543⟩,Z1227,(R Z2299 u61 61),Z3568⟩,⟨Z745,(R u62 Z1518 62),Z2594,Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3955,(R u1 Z103 1),(R u1 Z103 1)⟩,Z959,Z1785,Z2906⟩,⟨⟨(R u1 Z408 1),(R Z4038 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1130 21),Z2017,Z3331⟩,⟨⟨Z564,Z4149,Z564,Z564⟩,Z1282,(R u112 (R u106 Z2368 106) 112),Z3619⟩,⟨Z782,Z1556,Z2650,Z3868⟩⟩,⟨⟨⟨Z150,Z3975,Z150,Z150⟩,(R Z1011 u28 28),(R u37 Z1878 37),(R u121 Z2938 121)⟩,⟨⟨Z486,Z4060,Z486,Z486⟩,(R u85 Z1171 85),(R u121 (R u106 Z2096 106) 121),Z3439⟩,⟨Z619,Z1352,Z2421,Z3684⟩,⟨(R u112 Z812 112),Z1587,Z2686,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3921,(R u65 Z23 65),(R u65 Z23 65)⟩,Z894,Z1647,Z2776⟩,⟨⟨Z284,Z4001,Z284,Z284⟩,(R u85 Z1060 85),(R u101 Z1932 101),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z517,Z4090,Z517,Z517⟩,Z1215,(R Z2196 u59 59),Z3515⟩,⟨Z707,(R u85 Z1481 85),(R u121 Z2516 121),Z3778⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3941,(R u65 Z63 65),(R u65 Z63 65)⟩,Z930,Z1724,Z2851⟩,⟨⟨Z335,(R Z4022 u100 100),Z335,Z335⟩,(R u21 Z1085 21),(R u101 Z1985 101),(R u112 Z3309 112)⟩,⟨⟨Z547,Z4125,Z547,Z547⟩,Z1232,(R u101 Z2316 101),Z3574⟩,⟨Z756,Z1527,(R Z2618 u59 59),Z3828⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3961,(R u65 Z116 65),(R u65 Z116 65)⟩,Z969,Z1810,Z2910⟩,⟨⟨(R u65 Z446 65),Z4044,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1141 21),(R u112 Z2045 112),Z3339⟩,⟨⟨(R u44 Z578 44),Z4155,(R u44 Z578 44),(R u44 Z578 44)⟩,(R Z1309 u28 28),(R u63 Z2394 63),Z3641⟩,⟨Z789,(R u63 Z1560 63),Z2657,Z3876⟩⟩,⟨⟨⟨Z157,Z3981,Z157,Z157⟩,Z1018,(R u101 Z1890 101),(R u121 Z2943 121)⟩,⟨⟨(R u106 Z492 106),Z4066,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1189,(R u106 Z2148 106),Z3456⟩,⟨Z645,(R (R Z1366 u28 28) u59 59),(R u112 Z2464 112),Z3721⟩,⟨(R u112 Z816 112),(R Z1603 u127 127),(R Z2697 u100 100),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3925,(R u65 Z31 65),(R u65 Z31 65)⟩,Z899,(R Z1657 u92 92),(R Z2804 u126 126)⟩,⟨⟨Z289,Z4006,Z289,Z289⟩,(R u85 Z1065 85),(R u101 Z1937 101),(R u62 Z3178 62)⟩,⟨⟨Z522,Z4094,Z522,Z522⟩,Z1219,(R Z2220 u108 108),Z3522⟩,⟨Z720,(R u62 Z1507 62),Z2565,Z3786⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3945,(R u65 Z67 65),(R u65 Z67 65)⟩,Z941,(R u106 Z1756 106),Z2860⟩,⟨⟨(R Z352 u69 69),Z4028,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1104 85),(R u101 Z1995 101),Z3318⟩,⟨⟨Z554,Z4129,Z554,Z554⟩,(R u57 Z1245 57),Z2329,Z3579⟩,⟨Z771,Z1538,Z2641,Z3833⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3965,(R u65 Z126 65),(R u65 Z126 65)⟩,Z981,(R Z1814 u100 100),(R u57 Z2918 57)⟩,⟨⟨Z460,Z4050,Z460,Z460⟩,(R u85 Z1157 85),(R u112 Z2052 112),Z3388⟩,⟨Z596,Z1313,(R u63 Z2401 63),Z3653⟩,⟨Z804,(R u63 Z1566 63),Z2666,Z3880⟩⟩,⟨⟨⟨Z161,Z3985,Z161,Z161⟩,Z1027,(R u101 Z1895 101),(R u62 (R u57 Z2953 57) 62)⟩,⟨⟨(R u106 Z498 106),Z4072,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1194,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3465⟩,⟨(R Z666 u69 69),Z1386,(R u112 Z2471 112),Z3730⟩,⟨(R u112 Z822 112),Z1609,(R u37 (R u21 Z2719 21) 37),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3930,(R u1 Z37 1),(R u1 Z37 1)⟩,Z908,(R u37 (R u1 Z1672 1) 37),Z2813⟩,⟨⟨Z305,Z4010,Z305,Z305⟩,(R u85 Z1073 85),Z1958,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z534,(R Z4098 u60 60),Z534,Z534⟩,Z1223,(R (R (R u44 (R Z2244 u42 42) 44) u48 48) u60 60),Z3545⟩,⟨Z725,(R u62 Z1513 62),(R Z2589 u122 122),Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3949 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,Z946,Z1771,(R Z2884 u64 64)⟩,⟨⟨Z402,Z4034,Z402,Z402⟩,(R u85 Z1109 85),(R u101 Z1999 101),Z3323⟩,⟨⟨Z558,Z4143,Z558,Z558⟩,(R u121 Z1268 121),(R u112 (R u106 Z2356 106) 112),Z3614⟩,⟨Z777,(R Z1550 u126 126),Z2645,Z3841⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3969 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,Z985,Z1822,(R (R (R u57 Z2929 57) u59 59) u61 61)⟩,⟨⟨Z471,Z4055,Z471,Z471⟩,(R u85 Z1167 85),(R u57 Z2076 57),Z3433⟩,⟨(R (R Z615 u92 92) u108 108),(R (R Z1338 u92 92) u122 122),(R u112 Z2412 112),Z3663⟩,⟨Z808,Z1580,Z2678,Z3884⟩⟩,⟨⟨⟨Z178,Z3989,Z178,Z178⟩,(R Z1036 u92 92),(R u101 (R Z1904 u69 69) 101),(R u121 Z3029 121)⟩,⟨⟨Z502,(R Z4076 u60 60),Z502,Z502⟩,Z1199,Z2170,Z3491⟩,⟨Z671,(R Z1391 u92 92),(R u112 Z2481 112),Z3746⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1630 u64 64),(R u101 (R u85 Z2746 85) 101),Z3910⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
