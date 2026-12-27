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
private def s2690538 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 57349) (lf 57349)) (lf 1859747) (lf 4228243487) (lf 9076843046387410583718)) (node (node (lf 42333143965709) (lf 9663963152) (lf 42333143965709) (lf 42333143965709)) (lf 1044928033423917192) (lf 963883583311200390) (lf 7584211023)) (node (node (lf 10537312389) (lf 138549069316126) (lf 10537312389) (lf 10537312389)) (lf 62126769446953) (lf 1728595) (lf 25233883240)) (node (node (lf 51129237069845) (lf 13087801408) (lf 51129237069845) (lf 51129237069845)) (lf 4094124083) (lf 14832738461) (lf 3522845))) (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (lf 99517413499013) (lf 35738356260897) (lf 7047258153)) (node (node (lf 113811198713999) (lf 10200834072) (lf 113811198713999) (lf 113811198713999)) (lf 1053944579064430754) (lf 1925339) (lf 13577312605488510992464)) (node (node (lf 84023517546408279781031942) (lf 15301640227) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132504104607889) (lf 6376054855) (lf 14020088513050675347516)) (node (node (lf 52229017165847) (lf 15436636262) (lf 52229017165847) (lf 52229017165847)) (lf 68723570860085) (lf 122609976598687) (lf 3162411))) (node (node (node (lf 1105927) (lf 3408241) (lf 1105927) (lf 1105927)) (lf 88859811120685952352403462) (lf 869299194305052832) (lf 876643)) (node (node (lf 5570224147) (lf 86871887822876) (lf 5570224147) (lf 5570224147)) (lf 15906218125) (lf 15906480269) (lf 9445818464107209818288)) (node (node (lf 118209782145159) (lf 11274879016) (lf 118209782145159) (lf 118209782145159)) (lf 12282388627) (lf 1794139) (lf 210014908956734)) (node (node (lf 18143888220177) (lf 126458199326806) (lf 18143888220177) (lf 18143888220177)) (lf 139100906021045) (lf 8634112179769926238370) (lf 3473719))) (node (node (node (lf 13745036271623) (lf 3219847) (lf 13745036271623) (lf 13745036271623)) (lf 26940786663461) (lf 11953832472922519257092) (lf 110016824881924623630434348)) (node (node (lf 29139004497941) (lf 138548935098396) (lf 29139004497941) (lf 29139004497941)) (lf 11745419407) (lf 14966972559) (lf 2056419)) (node (node (lf 1269787) (lf 12080472116) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 68725718605853) (lf 3350935)) (node (node (lf 10805813401) (lf 16913358972) (lf 10805813401) (lf 10805813401)) (lf 1564735) (lf 1062977070777794724) (lf 3293511)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (lf 55528894308389) (lf 106115691372719) (lf 62129454243941)) (node (node (lf 112711552868493) (lf 100065222246416) (lf 112711552868493) (lf 112711552868493)) (lf 368675) (lf 99135754491495030974873608) (lf 7449731119)) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (lf 91882494582086001678942224) (lf 1794259) (lf 8389615675)) (node (node (lf 51131384602653) (lf 126456722931776) (lf 51131384602653) (lf 51131384602653)) (lf 12685107355) (lf 6376087639) (lf 3178789))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (lf 8412490009117514285188) (lf 11806208975238779502624) (lf 7047028777)) (node (node (lf 927837191354310790) (lf 100065759117336) (lf 927837191354310790) (lf 927837191354310790)) (lf 7315267629) (lf 7315529805) (lf 132507192107241)) (node (node (lf 87421443301511) (lf 1925155) (lf 87421443301511) (lf 87421443301511)) (lf 8855301943827497320592) (lf 135804653068487) (lf 139105067180253)) (node (node (lf 86441664369572614550765582) (lf 16107044931) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723839311925) (lf 17248805025) (lf 3309867))) (node (node (node (lf 4765048839) (lf 3359091) (lf 4765048839) (lf 4765048839)) (lf 100616656707719) (lf 1153027620096835744) (lf 1925347)) (node (node (lf 12013707411) (lf 98966515908636) (lf 12013707411) (lf 12013707411)) (lf 4228259887) (lf 7449747535) (lf 958563)) (node (node (lf 18143619768341) (lf 11275165736) (lf 18143619768341) (lf 18143619768341)) (lf 11363464594523139899412) (lf 6376087635) (lf 17249050817)) (node (node (lf 10625473221738958618640) (lf 138552827412566) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139101174472885) (lf 59930430971941) (lf 3440955))) (node (node (node (lf 40134925950981) (lf 3441021) (lf 40134925950981) (lf 40134925950981)) (lf 10920940888539839889416) (lf 1026932878448541828) (lf 139104396091597)) (node (node (lf 86321931657363) (lf 98966650126366) (lf 86321931657363) (lf 86321931657363)) (lf 16040452239) (lf 62127843434569) (lf 1859763)) (node (node (lf 10404369013426366930962) (lf 105565330604086) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1396146124410372118) (lf 16980353243) (lf 3383707)) (node (lf 10805780625) (lf 35738356211759) (lf 61029808136231) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1335429) (lf 1335429)) (lf 88253503491431971867082756) (lf 105015642808479) (lf 7584161895)) (node (node (lf 17043571204103) (lf 117657408552976) (lf 17043571204103) (lf 17043571204103)) (lf 1417379) (lf 1695949) (lf 132507191861423)) (node (node (lf 47832447000599) (lf 12886237248) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607919) (lf 14698569875) (lf 16980598971)) (node (node (lf 103914654638235) (lf 138551351017536) (lf 103914654638235) (lf 103914654638235)) (lf 12550824091) (lf 6375989279) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3260781) (lf 11074084997) (lf 11074084997)) (lf 56628003282983) (lf 106115691421857) (lf 132506789404841)) (node (node (lf 114908697059465) (lf 10201137176) (lf 114908697059465) (lf 114908697059465)) (lf 11879686309) (lf 100344827939109294114897932) (lf 132507057856689)) (node (node (lf 118207768879239) (lf 16107462768) (lf 118207768879239) (lf 118207768879239)) (lf 3557187603) (lf 1108007568553951382) (lf 1153060609606779068)) (node (node (lf 8191210140627843104918) (lf 14362001480) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33538661785629) (lf 140752388325536) (lf 3227955))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (lf 127005875364007) (lf 680003) (lf 62129722662989)) (node (node (lf 14161207443) (lf 13087506460) (lf 14161207443) (lf 14161207443)) (lf 7449468967) (lf 14027448519) (lf 1007667)) (node (node (lf 88520954929301) (lf 100067638165556) (lf 88520954929301) (lf 88520954929301)) (lf 93091568025196665124454420) (lf 16846135515) (lf 3187075)) (node (node (lf 10805829789) (lf 131956697071716) (lf 10805829789) (lf 10805829789)) (lf 103915996946589) (lf 107598678058756990325784612) (lf 3408193))) (node (node (node (lf 84122371432583) (lf 3408255) (lf 84122371432583) (lf 84122371432583)) (lf 97318121824393) (lf 56629748359175) (lf 139104127590573)) (node (node (lf 12147925139) (lf 13087522846) (lf 12147925139) (lf 12147925139)) (lf 26941189333009) (lf 12396576851988690042896) (lf 958565)) (node (node (lf 120409073901723) (lf 117659958689846) (lf 120409073901723) (lf 120409073901723)) (lf 855784546461073558) (lf 139103053766813) (lf 3522835)) (node (lf 1335331) (lf 4362592303) (lf 13208364209916567142438) (lf 3391821)))) (node (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (lf 125905692598437) (lf 864796144030826654) (lf 7047274537)) (node (node (lf 87420906365063) (lf 131951059927056) (lf 87420906365063) (lf 87420906365063)) (lf 1532079) (lf 1695939) (lf 1974385)) (node (node (lf 47830836371463) (lf 589859) (lf 47830836371463) (lf 47830836371463)) (lf 132504104607917) (lf 14094467220) (lf 68727732019293)) (node (node (lf 8117414157133615939724) (lf 14362894422) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738222026805) (lf 14967038159) (lf 3408169))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (lf 56628540203047) (lf 106115557105825) (lf 131957033566376)) (node (node (lf 7674638256168252833928) (lf 10201423896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11611185293) (lf 14832738501) (lf 132506789224625)) (node (node (lf 118209782145171) (lf 100066832859176) (lf 118209782145171) (lf 118209782145171)) (lf 12282405043) (lf 712777) (lf 8255299647)) (node (node (lf 18144022470673) (lf 1925192) (lf 18144022470673) (lf 18144022470673)) (lf 106115557187765) (lf 1859683) (lf 3522869))) (node (node (node (lf 11208417415) (lf 3473785) (lf 11208417415) (lf 11208417415)) (lf 8486322024707362447522) (lf 1728707) (lf 68726792429645)) (node (node (lf 1220629) (lf 126454307012636) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 14966972615) (lf 2056439)) (node (node (lf 87971199107220) (lf 12080185396) (lf 87971199107220) (lf 87971199107220)) (lf 103366241173652) (lf 14698569883) (lf 3260675)) (node (node (lf 10805829777) (lf 131956831289446) (lf 10805829777) (lf 10805829777)) (lf 7084401006900703232156) (lf 1062977070778040516) (lf 3293509))) (node (node (node (lf 92919001391241) (lf 3539327) (lf 92919001391241) (lf 92919001391241)) (lf 128104984289417) (lf 127008023109831) (lf 9298226494919463764140)) (node (node (lf 99516071190661) (lf 126454441230366) (lf 99516071190661) (lf 99516071190661)) (lf 35737416605737) (lf 16174948557) (lf 7852564533)) (node (node (lf 981886983818403986) (lf 15772074038) (lf 981886983818403986) (lf 981886983818403986)) (lf 1107989974220062870) (lf 16980353229) (lf 3293463)) (node (lf 811043) (lf 4228341791) (lf 131407143297191) (lf 3277139))))) (node (node (node (node (node (lf 155653) (lf 3342685) (lf 155653) (lf 155653)) (lf 1351717) (lf 96111964126363120197550110) (lf 9076870068535266164902)) (node (node (lf 86321394720901) (lf 10939924496) (lf 86321394720901) (lf 86321394720901)) (lf 1044931881915957384) (lf 1035941177349128326) (lf 7584210991)) (node (node (lf 12147990677) (lf 11274616867) (lf 12147990677) (lf 12147990677)) (lf 62125695639569) (lf 6107586579) (lf 2056315)) (node (node (lf 51129237069837) (lf 12885491776) (lf 51129237069837) (lf 51129237069837)) (lf 94905178124558541550665754) (lf 16980353181) (lf 3490079))) (node (node (node (lf 1409359877) (lf 3457383) (lf 1409359877) (lf 1409359877)) (lf 125906229502117) (lf 11806208975238779502624) (lf 57731139051561)) (node (node (lf 113810124955783) (lf 10939990040) (lf 113810124955783) (lf 113810124955783)) (lf 1417261) (lf 1053962173398220994) (lf 13577312605488510992432)) (node (node (lf 87421443301523) (lf 15302156388) (lf 87421443301523) (lf 87421443301523)) (lf 7084346957107568115856) (lf 6376054807) (lf 14020088513050675216444)) (node (node (lf 52229017165839) (lf 1925187) (lf 52229017165839) (lf 52229017165839)) (lf 68723570860061) (lf 1004422578034032798) (lf 3195179))) (node (node (node (lf 2617319431) (lf 3441009) (lf 2617319431) (lf 2617319431)) (lf 100617059377319) (lf 1153027620231151792) (lf 1007723)) (node (node (lf 82814444134824463330082835) (lf 10469269532) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707709976289488437388) (lf 1695823) (lf 9445818464106941382832)) (node (node (lf 6715326495144419672198) (lf 117659019165736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550824083) (lf 6376104027) (lf 210014103650366)) (node (node (lf 35736342732825) (lf 14362173526) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021021) (lf 1876069) (lf 3506487))) (node (node (node (lf 40133315338247) (lf 3375485) (lf 40133315338247) (lf 40133315338247)) (lf 26940786647049) (lf 15369609413) (lf 139104396091621)) (node (node (lf 29138736029701) (lf 10603487262) (lf 29138736029701) (lf 29138736029701)) (lf 16040452263) (lf 16040714383) (lf 2056403)) (node (node (lf 17044376608787) (lf 15772057652) (lf 17044376608787) (lf 17044376608787)) (lf 34638307680295) (lf 68725718491165) (lf 3416479)) (node (node (lf 10805813393) (lf 138554572243056) (lf 10805813393) (lf 10805813393)) (lf 35738356244535) (lf 1892455) (lf 3490121)))) (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528088969221) (lf 106115691372703) (lf 7047274597)) (node (node (lf 112710479093893) (lf 9664225296) (lf 112710479093893) (lf 112710479093893)) (lf 483373) (lf 647245) (lf 110620845065368920025317422)) (node (node (lf 30238247673875) (lf 12214255651) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783081) (lf 1728659) (lf 1007707)) (node (node (lf 85837127663781805736280084) (lf 12885778496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16845873339) (lf 6376087583) (lf 3227941))) (node (node (node (lf 2483200005) (lf 3260777) (lf 2483200005) (lf 2483200005)) (lf 8412526040113556504708) (lf 1441187619047604256) (lf 108807456308923179341512744)) (node (node (lf 1187857) (lf 105563317338136) (lf 1187857) (lf 1187857)) (lf 4094009381) (lf 6241755205) (lf 141303419363565)) (node (node (lf 100615985504407) (lf 1335403) (lf 100615985504407) (lf 100615985504407)) (lf 1466419) (lf 122609976533143) (lf 139104127525053)) (node (node (lf 122608365609119) (lf 16107724912) (lf 122608365609119) (lf 122608365609119)) (lf 35738221912093) (lf 17248788689) (lf 3326251))) (node (node (node (lf 79187223900077411688054791) (lf 3391859) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 127005875314855) (lf 1597507) (lf 2056427)) (node (node (lf 14161191059) (lf 100066027552796) (lf 14161191059) (lf 14161191059)) (lf 7449485359) (lf 6375989319) (lf 958515)) (node (node (lf 2214797333) (lf 15771959336) (lf 2214797333) (lf 2214797333)) (lf 11363716799950764785700) (lf 8255168603) (lf 17248952513)) (node (node (lf 88521357631641) (lf 126459138850916) (lf 88521357631641) (lf 88521357631641)) (lf 106115557073053) (lf 59930162274341) (lf 3522875))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331929608) (lf 1630279) (lf 139104396091565)) (node (node (lf 99516071190675) (lf 100066161770526) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715618958) (lf 62127843418185) (lf 1728691)) (node (node (lf 87421711769747) (lf 12214362166) (lf 87421711769747) (lf 87421711769747)) (lf 1396149973036613654) (lf 14832853149) (lf 3522823)) (node (lf 12953329817) (lf 35738356211743) (lf 13208364209916567371846) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 1597573) (lf 1597573)) (lf 88255274378863047984037892) (lf 864796144299327662) (lf 62129454243913)) (node (node (lf 25840603766799) (lf 125353990062096) (lf 25840603766799) (lf 25840603766799)) (lf 1532077) (lf 1679555) (lf 131407143362735)) (node (node (lf 30238650327059) (lf 1597475) (lf 30238650327059) (lf 30238650327059)) (lf 106114751766697) (lf 14832672917) (lf 16846119099)) (node (node (lf 103914654638229) (lf 589891) (lf 103914654638229) (lf 103914654638229)) (lf 16845856923) (lf 12913148743045081579550) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (lf 30239321546759) (lf 141300197744829) (lf 132506789388457)) (node (node (lf 6493974569610265067656) (lf 117657945423896) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685025453) (lf 14027432133) (lf 141303419347121)) (node (node (lf 118209782161559) (lf 16912449571) (lf 118209782161559) (lf 118209782161559)) (lf 3959873587) (lf 1108003719927611542) (lf 1139548160517701820)) (node (node (lf 8191210140627843072142) (lf 15301640264) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 68723570810925) (lf 1153043565163184288) (lf 3375413))) (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (lf 127005338427527) (lf 811075) (lf 62129722662957)) (node (node (lf 12013756563) (lf 10469572636) (lf 12013756563) (lf 12013756563)) (lf 4228243471) (lf 14966989007) (lf 811091)) (node (node (lf 88520954929289) (lf 105565196386356) (lf 88520954929289) (lf 88520954929289)) (lf 11363716799950764670996) (lf 14832853147) (lf 3195139)) (node (node (lf 88521357598865) (lf 138553766936676) (lf 88521357598865) (lf 88521357598865)) (lf 139100905971885) (lf 107598678076771388835266596) (lf 3440961))) (node (node (node (lf 92919001325703) (lf 3441023) (lf 92919001325703) (lf 92919001325703)) (lf 128104984289447) (lf 56630687948871) (lf 9298240007368016167116)) (node (node (lf 86321931657349) (lf 10603790366) (lf 86321931657349) (lf 86321931657349)) (lf 62125695688745) (lf 16174948559) (lf 958517)) (node (node (lf 837756402579759250) (lf 125356540198966) (lf 837756402579759250) (lf 837756402579759250)) (lf 1107989974220161190) (lf 1810637) (lf 3178773)) (node (lf 303139) (lf 4362592287) (lf 135805726957799) (lf 3490125)))) (node (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (lf 99517145063557) (lf 860289795624386718) (lf 7584161893)) (node (node (lf 96216999387271) (lf 138548129792016) (lf 96216999387271) (lf 96216999387271)) (lf 1925295) (lf 1794255) (lf 62129856946281)) (node (node (lf 47832447049751) (lf 1335368) (lf 47832447049751) (lf 47832447049751)) (lf 106114751733905) (lf 120960373522580) (lf 68727329366109)) (node (node (lf 8117414157133615890572) (lf 15301640259) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738222026781) (lf 14967038111) (lf 3424553))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (lf 56628540137479) (lf 141300197728433) (lf 1925227)) (node (node (lf 1204243) (lf 15771828248) (lf 1204243) (lf 1204243)) (lf 15906218149) (lf 15906480325) (lf 9445818464107210014928)) (node (node (lf 100615985488007) (lf 105564391079976) (lf 100615985488007) (lf 100615985488007)) (lf 12550840499) (lf 712729) (lf 7449862207)) (node (node (lf 35736342749213) (lf 16107044936) (lf 35736342749213) (lf 35736342749213)) (lf 106115557187741) (lf 6913040483) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3506553) (lf 13355901063) (lf 13355901063)) (lf 8486285992611741450374) (lf 1859779) (lf 68726792429613)) (node (node (lf 15944596496403) (lf 10469859356) (lf 15944596496403) (lf 15944596496403)) (lf 12819243183) (lf 16040714439) (lf 2023651)) (node (node (lf 84122707067016) (lf 117659824472116) (lf 84122707067016) (lf 84122707067016)) (lf 99517749035156) (lf 16846119067) (lf 3293443)) (node (node (lf 12953329823) (lf 138553901154406) (lf 12953329823) (lf 12953329823)) (lf 9298023808194401697964) (lf 1062977070778040484) (lf 3342661))) (node (node (node (lf 684626317392527492) (lf 83572547584016) (lf 684626317392527492) (lf 684626317392527492)) (lf 792726454291169416) (lf 118211393151111) (lf 1957999)) (node (node (lf 10268876933) (lf 10604077086) (lf 10268876933) (lf 10268876933)) (lf 26941055115281) (lf 14027432081) (lf 16577781975)) (node (node (lf 981886983952621714) (lf 131953610063926) (lf 981886983952621714) (lf 981886983952621714)) (lf 9076653868811560468630) (lf 14832738461) (lf 3408153)) (node (lf 1351843) (lf 34638307647519) (lf 9076870068535266394310) (lf 3211609))))) (node (node (node (node (node (lf 155655) (lf 3211615) (lf 155655) (lf 155655)) (lf 29140078370853) (lf 106115691405495) (lf 9076870067985174806694)) (node (node (lf 95118293082253) (lf 92368640737296) (lf 95118293082253) (lf 95118293082253)) (lf 1044931881915941000) (lf 5436416071) (lf 7449927759)) (node (node (lf 12147925125) (lf 11275624488) (lf 12147925125) (lf 12147925125)) (lf 62126769446929) (lf 12470404365078690807826) (lf 1024123)) (node (node (lf 51129505521685) (lf 117660629778496) (lf 51129505521685) (lf 51129505521685)) (lf 12819341499) (lf 139103053652125) (lf 3522847))) (node (node (node (lf 2483101701) (lf 3539303) (lf 2483101701) (lf 2483101701)) (lf 125906229436549) (lf 1441187619047702576) (lf 7584161865)) (node (node (lf 783713206245908614) (lf 92369177608216) (lf 783713206245908614) (lf 783713206245908614)) (lf 3288703013) (lf 1679437) (lf 13577312605488242360368)) (node (node (lf 100615582834835) (lf 15435874339) (lf 100615582834835) (lf 100615582834835)) (lf 8855301943827497320616) (lf 52232641470487) (lf 14020088513050138345532)) (node (node (lf 86440483642843358226989070) (lf 1597547) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 35738221977645) (lf 14967087265) (lf 3244331))) (node (node (node (lf 2617434119) (lf 3457393) (lf 2617434119) (lf 2617434119)) (lf 96218610196615) (lf 1153027620231151776) (lf 1941739)) (node (node (lf 10134659219) (lf 10940022812) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 5436465223) (lf 9445818463007429755056)) (node (node (lf 7896026205551422750854) (lf 125355600674856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 6863008549520194945170) (lf 6241869907) (lf 17249050865)) (node (node (lf 35736342732817) (lf 15772336214) (lf 35736342732817) (lf 35736342732817)) (lf 106115557138605) (lf 59930430972003) (lf 3522871))) (node (node (node (lf 40134925950983) (lf 3391869) (lf 40134925950983) (lf 40134925950983)) (lf 57727649128485) (lf 13758931077) (lf 132507057823949)) (node (node (lf 29139004465157) (lf 10940039198) (lf 29139004465157) (lf 29139004465157)) (lf 12819226767) (lf 8781650092566125265038) (lf 2056371)) (node (node (lf 32437673631771) (lf 131953475846196) (lf 32437673631771) (lf 32437673631771)) (lf 1396149973036711974) (lf 1567303803656044572) (lf 3482023)) (node (lf 12953329821) (lf 35738356244511) (lf 61029942616103) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 1106053) (lf 1106053)) (lf 55528894341157) (lf 106115691307167) (lf 57731273498697)) (node (node (lf 918828891648401540) (lf 13087408144) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736881380318609442) (lf 745551) (lf 132507192058063)) (node (node (lf 30238650343447) (lf 12215148598) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849705) (lf 14698602707) (lf 1007675)) (node (node (lf 85837127663781805736230924) (lf 15772155968) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12819325083) (lf 6376054863) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3178861) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 1441187618913386528) (lf 132506789404901)) (node (node (lf 82208726765350394861289480) (lf 10201096216) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7315234853) (lf 7315497029) (lf 132507192107217)) (node (node (lf 118208171548823) (lf 1925283) (lf 118208171548823) (lf 118208171548823)) (lf 3691421747) (lf 1108007568553951430) (lf 1153060609606910172)) (node (node (lf 122608365592727) (lf 16912449603) (lf 122608365592727) (lf 122608365592727)) (lf 68723839311917) (lf 140752388325584) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3539315) (lf 9597689991) (lf 9597689991)) (lf 127004935774343) (lf 565315) (lf 1941613)) (node (node (lf 10403111059) (lf 105563585773596) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 7449731143) (lf 1007715)) (node (node (lf 2214797321) (lf 131952670539816) (lf 2214797321) (lf 2214797321)) (lf 11363716799950764785684) (lf 6376087579) (lf 141304157569216)) (node (node (lf 88521357631633) (lf 15301697636) (lf 88521357631633) (lf 88521357631633)) (lf 139101174472877) (lf 107598678076773038304280644) (lf 3211583))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 40134926016521) (lf 40134926016521)) (lf 10920940892388331913224) (lf 56630151028807) (lf 132507057627309)) (node (node (lf 10268876947) (lf 105563719991326) (lf 10268876947) (lf 10268876947)) (lf 1450033) (lf 44535388905489) (lf 1126035161941164210)) (node (node (lf 102815008792731) (lf 13087719478) (lf 102815008792731) (lf 102815008792731)) (lf 105015642841239) (lf 16980353243) (lf 3293455)) (node (lf 12953329809) (lf 4362592311) (lf 13208364209916567371814) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 864796144299327646) (lf 62129454243881)) (node (node (lf 43432789811215) (lf 126453501706256) (lf 43432789811215) (lf 43432789811215)) (lf 1925293) (lf 1794253) (lf 1080995317913600174)) (node (node (lf 47832446984211) (lf 1335363) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833321) (lf 14765670596) (lf 1135045110511911098)) (node (node (lf 8117288054694580748428) (lf 1597512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9224227824150620029082) (lf 14967070935) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3342701) (lf 10000375941) (lf 10000375941)) (lf 56628540153895) (lf 106115691323553) (lf 128108541542568)) (node (node (lf 7674638256168252850316) (lf 125354526933016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906250925) (lf 14832771277) (lf 132507057660081)) (node (node (lf 100615985488019) (lf 16912769148) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 1108007568553853078) (lf 1153060608667254972)) (node (node (lf 8191210140077751713934) (lf 15435874376) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 68723570810909) (lf 140752388227232) (lf 3391797))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (lf 127005875298439) (lf 1614019) (lf 68727060930637)) (node (node (lf 14161240211) (lf 117658213859356) (lf 14161240211) (lf 14161240211)) (lf 7449600047) (lf 16040730831) (lf 811059)) (node (node (lf 720660063086346376) (lf 12080144436) (lf 720660063086346376) (lf 720660063086346376)) (lf 103915996995749) (lf 16846151899) (lf 3227907)) (node (node (lf 106113677910169) (lf 15435915366) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971869) (lf 107598678076773038304034852) (lf 3522881))) (node (node (node (lf 84122371432581) (lf 3473791) (lf 84122371432581) (lf 84122371432581)) (lf 97318121808009) (lf 56630687883271) (lf 8855504637150434525356)) (node (node (lf 99516339658901) (lf 117658348077086) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622097) (lf 14027448465) (lf 8389566565)) (node (node (lf 981871590655615122) (lf 126456051843126) (lf 981871590655615122) (lf 981871590655615122)) (lf 1107989974220161174) (lf 2072797) (lf 3227927)) (node (lf 319523) (lf 34638576148511) (lf 131407277777095) (lf 3342673)))) (node (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (lf 125906229469349) (lf 1581121) (lf 62129454227529)) (node (node (lf 96217938927759) (lf 85772107743256) (lf 96217938927759) (lf 96217938927759)) (lf 1532067) (lf 1925327) (lf 62129856946225)) (node (node (lf 47832446984199) (lf 14362001443) (lf 47832446984199) (lf 47832446984199)) (lf 132504104607913) (lf 14765555860) (lf 68726792364093)) (node (node (lf 1302559) (lf 15302418532) (lf 1302559) (lf 1302559)) (lf 68723839311931) (lf 14966972575) (lf 3457321))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (lf 88858040197222780681601030) (lf 141300197728417) (lf 893035)) (node (node (lf 1543675923) (lf 131951596797976) (lf 1543675923) (lf 1543675923)) (lf 12684992653) (lf 13758931085) (lf 9445818464107210014896)) (node (node (lf 118208171532423) (lf 11274838056) (lf 118208171532423) (lf 118208171532423)) (lf 12148170899) (lf 598041) (lf 210014909087838)) (node (node (lf 35736342749209) (lf 16912449608) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472891) (lf 106993846205060452603936802) (lf 3408183))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (lf 8486322024707295297670) (lf 1613893) (lf 68726792233005)) (node (node (lf 29138736029715) (lf 15771861020) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 13893165199) (lf 2023635)) (node (node (lf 87971199107208) (lf 125356405981236) (lf 87971199107208) (lf 87971199107208)) (lf 846776247694688404) (lf 9224371956933029675162) (lf 3318163)) (node (node (lf 88521223381137) (lf 16108052592) (lf 88521223381137) (lf 88521223381137)) (lf 9298023808194401632412) (lf 1044961022799544484) (lf 3211591))) (node (node (node (lf 756683911430455428) (lf 85771570872336) (lf 756683911430455428) (lf 756683911430455428)) (lf 1044931881915957412) (lf 127007486173319) (lf 7584211047)) (node (node (lf 12147957909) (lf 15771877406) (lf 12147957909) (lf 12147957909)) (lf 62126769446957) (lf 16174948497) (lf 16577781943)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 16980353181) (lf 3522841)) (node (lf 1368227) (lf 4228309039) (lf 9076870068535266394278) (lf 3227993))))) (node (node (node (node (node (lf 286739) (lf 3244383) (lf 286739) (lf 286739)) (lf 29139809902597) (lf 106115691405471) (lf 1908841)) (node (node (lf 112710479126669) (lf 98965710602256) (lf 112710479126669) (lf 112710479126669)) (lf 385069) (lf 4899528713) (lf 7449927727)) (node (node (lf 6641530511650192507012) (lf 12080021539) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 91880723694654925561987088) (lf 1761491) (lf 8389615707)) (node (node (lf 33537319477261) (lf 125357211287616) (lf 33537319477261) (lf 33537319477261)) (lf 12685107379) (lf 1826911) (lf 3293473))) (node (node (node (lf 4630585349) (lf 3178857) (lf 4630585349) (lf 4630585349)) (lf 6641602578041397330052) (lf 1441187619047702560) (lf 7584161833)) (node (node (lf 927837190414786694) (lf 98966247473176) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094042157) (lf 6241787981) (lf 13577312604388730732592)) (node (node (lf 118207768879251) (lf 15436374118) (lf 118207768879251) (lf 118207768879251)) (lf 8855234388183685070992) (lf 52232641372183) (lf 14020088509751603462204)) (node (node (lf 86441664369572614550798358) (lf 1925315) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738221977629) (lf 14966988961) (lf 3260715))) (node (node (node (lf 4764917767) (lf 3482023) (lf 4764917767) (lf 4764917767)) (lf 127005338443943) (lf 1153027620231053472) (lf 1958123)) (node (node (lf 10403094675) (lf 92369446043676) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 6376005711) (lf 1007733)) (node (node (lf 1253401) (lf 126455112319016) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 8255152219) (lf 141304224686273)) (node (node (lf 35736342700049) (lf 131955757547606) (lf 35736342700049) (lf 35736342700049)) (lf 106115557138589) (lf 59930162520101) (lf 3391803))) (node (node (node (lf 13745036271621) (lf 3416479) (lf 13745036271621) (lf 13745036271621)) (lf 10920940892388331929636) (lf 15369543813) (lf 132507057823917)) (node (node (lf 10182728842672787832836) (lf 92369580261406) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040583343) (lf 1712209) (lf 1859795)) (node (node (lf 50029859676187) (lf 138550545711156) (lf 50029859676187) (lf 50029859676187)) (lf 1396149973036711958) (lf 1810651) (lf 3547567)) (node (lf 106113677861009) (lf 4362592315) (lf 61029808365607) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 105015911309471) (lf 57731273498665)) (node (node (lf 918828892453707908) (lf 9664266256) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433773) (lf 12175328519692063703106) (lf 132507192058031)) (node (node (lf 30238247673863) (lf 12885426211) (lf 30238247673863) (lf 30238247673863)) (lf 106114751783057) (lf 14430134419) (lf 16980599003)) (node (node (lf 88521223397525) (lf 131954281152576) (lf 88521223397525) (lf 88521223397525)) (lf 16845889723) (lf 6376054815) (lf 3162407))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 106115691421873) (lf 128108608659625)) (node (node (lf 82209907429036952849072136) (lf 13087473688) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7315365933) (lf 7315628109) (lf 141303419363537)) (node (node (lf 100615582834823) (lf 16107044899) (lf 100615582834823) (lf 100615582834823)) (lf 3959857203) (lf 999917328870719638) (lf 1153060609606910140)) (node (node (lf 8191075032088930599054) (lf 16913031292) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 68723839311901) (lf 122060556337312) (lf 3178801))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (lf 100617059360903) (lf 581699) (lf 68727060930661)) (node (node (lf 12013723795) (lf 10469531676) (lf 12013723795) (lf 12013723795)) (lf 3154436111) (lf 7449862223) (lf 1007699)) (node (node (lf 10330320810210796666888) (lf 138549740404776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363716796102272647188) (lf 14967087323) (lf 3162371)) (node (node (lf 106113677910173) (lf 15772450916) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472861) (lf 107598678076773038304280612) (lf 3375425))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (lf 97318121824421) (lf 56630687899719) (lf 139104127590605)) (node (node (lf 10537312403) (lf 10603749406) (lf 10537312403) (lf 10537312403)) (lf 35737416622121) (lf 62127843385361) (lf 1024117)) (node (node (lf 120407194837147) (lf 12214403126) (lf 120407194837147) (lf 120407194837147)) (lf 105015642742935) (lf 14832853149) (lf 3522833)) (node (lf 7084274890716363292816) (lf 35738356146207) (lf 13208337187768711561254) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 1335431) (lf 1335431)) (lf 95119098552453) (lf 864796144299262110) (lf 7047274569)) (node (node (lf 9961593105864873598982) (lf 15771762704) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1433763) (lf 1925325) (lf 1076488969238724782)) (node (node (lf 30238650327047) (lf 1597603) (lf 30238650327047) (lf 30238650327047)) (lf 106114751766673) (lf 14765670548) (lf 2072701)) (node (node (lf 8117414157133615939732) (lf 14362001475) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 14967070879) (lf 3375401))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (lf 56627600613383) (lf 141300197744817) (lf 131957033582760)) (node (node (lf 7674638256168252850312) (lf 126454038577176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12684992677) (lf 15906513101) (lf 141303419314353)) (node (node (lf 118208171532435) (lf 98967321215016) (lf 118208171532435) (lf 118208171532435)) (lf 92484965266054652776169490) (lf 9076798001593970114710) (lf 8255299679)) (node (node (lf 1318945) (lf 876616) (lf 1318945) (lf 1318945)) (lf 68723570745373) (lf 140752254009504) (lf 3424565))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (lf 6715398561535624495238) (lf 1630403) (lf 68727060930605)) (node (node (lf 7748434236364146507923) (lf 125354795368476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 91277957943850287122137102) (lf 14027448463) (lf 13651140117477859147826)) (node (node (lf 720660063086346376) (lf 13087703092) (lf 720660063086346376) (lf 720660063086346376)) (lf 103366241173668) (lf 14967070875) (lf 3252619)) (node (node (lf 10805829785) (lf 15772467302) (lf 10805829785) (lf 10805829785)) (lf 139100905906333) (lf 130307497435301) (lf 3547567))) (node (node (node (lf 92919001325701) (lf 3506559) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289445) (lf 98530627489893313900199942) (lf 9298240007368015970476)) (node (node (lf 10537345173) (lf 125354929586206) (lf 10537345173) (lf 10537345173)) (lf 62126769446959) (lf 132505178595473) (lf 8389566517)) (node (node (lf 981886983952629915) (lf 12214689846) (lf 981886983952629915) (lf 981886983952629915)) (lf 1107986125593821334) (lf 1810589) (lf 3277079)) (node (lf 417827) (lf 4228341815) (lf 128108608413863) (lf 3227987)))) (node (node (node (node (lf 873787397950718084) (lf 3359079) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905424130181) (lf 35738356260913) (lf 7047258185)) (node (node (lf 113810124972175) (lf 86871619387416) (lf 113810124972175) (lf 113810124972175)) (lf 1925307) (lf 1794243) (lf 62129856913457)) (node (node (lf 84023517438318590189256710) (lf 14362632278) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030800529) (lf 1761367) (lf 14020088513050675347548)) (node (node (lf 52229017165851) (lf 15435874371) (lf 52229017165851) (lf 52229017165851)) (lf 33539064504349) (lf 122610245099679) (lf 3522857))) (node (node (node (lf 13221798021) (lf 3375473) (lf 13221798021) (lf 13221798021)) (lf 88859811084653856798556166) (lf 141300197630113) (lf 909419)) (node (node (lf 5570207763) (lf 138548666662936) (lf 5570207763) (lf 5570207763)) (lf 15906349229) (lf 15906611405) (lf 8892402629997261095088)) (node (node (lf 118209782210711) (lf 13087604776) (lf 118209782210711) (lf 118209782210711)) (lf 12550856883) (lf 189121771929624) (lf 210014909087806)) (node (node (lf 35736342749201) (lf 125358687682646) (lf 35736342749201) (lf 35736342749201)) (lf 103916399665309) (lf 15504023779) (lf 3424567))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 55530505183301) (lf 110016382146554406048989228)) (node (node (lf 29139004465171) (lf 131951865233436) (lf 29139004465171) (lf 29139004465171)) (lf 12819226791) (lf 16040845519) (lf 2023603)) (node (node (lf 87971199090824) (lf 126455917625396) (lf 87971199090824) (lf 87971199090824)) (lf 103366241058964) (lf 1810525) (lf 3326211)) (node (node (lf 106113677893785) (lf 16912449643) (lf 106113677893785) (lf 106113677893785)) (lf 9298010295745849426076) (lf 1062975421309026468) (lf 3227975))) (node (node (node (lf 24740957921293) (lf 86871082516496) (lf 24740957921293) (lf 24740957921293)) (lf 8560081976655523119240) (lf 127008023044231) (lf 62129856897103)) (node (node (lf 99516339626117) (lf 131951999451166) (lf 99516339626117) (lf 99516339626117)) (lf 35737416572945) (lf 1080978823360118928) (lf 16577650871)) (node (node (lf 18143888236565) (lf 12885450816) (lf 18143888236565) (lf 18143888236565)) (lf 4228358203) (lf 16980353229) (lf 3293467)) (node (lf 1466531) (lf 4228309023) (lf 8781695141208057757862) (lf 3178845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27960dd83eb084d 0xdc61b886df06f1 0x3fc11083d106bd 0xde619c83748443) (w 0x279e07f821b06bd 0xffc4f4c7050e81 0x27b6367874093d7 0x23240cc8671031)) (q (w 0x1b541b449ef897a 0x21bc3dd49f18bde 0x27d6433886493e7 0xa341fe822f06c9) (w 0x1d5c3c487a50426 0x2c3a787550ea2 0x1b7c37485fc93ef 0x27ee33e873e93f3))) (q (q (w 0x145c331803d08d1 0x1424387872d0a2a 0x63c063817293fb 0x66c1c4817a831f) (w 0x1b441b349ff832a 0x145a501c7411403 0x281e3968a058dc6 0x46c504c32d06cd)) (q (w 0x2836437886c9417 0x163c391874110c6 0x4a400f4a0f8e0a 0x1b7429a4a118246) (w 0x27d4420452f8a5e 0x2106070834c8a6b 0x25944b3866312b9 0x28560eb815c9427)))) (q (q (q (w 0x101e203840d0541 0x17aa206c1d502b9 0x21bc4284a178b76 0x3f428b4a1990da) (w 0x287643387d09437 0x20c250fc8610fcd 0x212436b48319076 0x21b43a048498ed2)) (q (w 0x1eda510c7cf0ed2 0x184435247b790ae 0x289636487009447 0x5740f581d711d9) (w 0x28a64f987b2944f 0x28743da4a2b86ca 0x28be37f8374945b 0xd3a518c7050e79))) (q (q (w 0x8c1a74a2b9456 0x28d62cd85309467 0xa8251bc7050e7d 0x7ec10a821d139e) (w 0x28ee1f687409473 0x21bc3e74a3d8e0a 0x1da43e7842a947f 0x27cc3e7476990da)) (q (w 0x290e07e88c89483 0xd92522c3130541 0xd3a167c2d3059e 0x1b2c1a442d3865a) (w 0x3f449b434986a6 0x291e07e895886a7 0x207c524c86f107d 0x2936368873e9497))))) (q (q (q (q (w 0x1de2527c6630e69 0x202c3f6475d8eba 0x1de6146848f0f52 0xd62528c24906ed) (w 0x1cc2529c0f1067a 0x7540d94a558792 0x29661cb873094af 0x1eae14687610f55)) (q (w 0x214a515c32d1455 0x145a52dc7b510ce 0x9241b84a5d8a0e 0x29861a0837494bf) (w 0x1cc2531c6d50ba1 0x1c441504a6587aa 0x29a60e5815694cf 0x290a3bac84f0ee9))) (q (q (w 0x19f43a14a4381ee 0x29b62c1851694d7 0x1ed2537c2b10541 0x19a439a4a7190ce) (w 0x22f430d88b494e7 0x28fe51f886c94eb 0x22d253bc7690e85 0x7ac4a945d38ba6)) (q (w 0x29ee0f5898494f3 0xa0253ec5a90e61 0x1cd253fc1fb03fa 0x215c42a4a818c9a) (w 0x1c04542c7d31507 0x55a544c42b150f 0xe9c4694a8b83c2 0x2a3e2cd852e951b)))) (q (q (q (w 0xdda40fc86f103d 0x1d02548c6dd0dd6 0x1c3c2ae4a938da2 0x2a5e2bc85ac952b) (w 0x21b23d4c7a90519 0xb7c20d486d9492 0x1d9442c4a49870a 0x1d9651188450e02)) (q (w 0x1a5a532c57d14c9 0x12e42514a9989b6 0x16d42db84d90a9e 0x2394478801e9537) (w 0x4b4098812711e3 0x266450888f4953b 0xdda508ca9d123e 0x7fc4868a9f8dfe))) (q (q (w 0x29042134aa183fa 0x1ede3db88689547 0x1c8a552c85710d1 0xfb42134aa78f6e) (w 0x1ed43b187d11553 0x1c8a555c32d069a 0x1c143904aad8e0a 0x2ac62af8722955f)) (q (w 0xd92559c4670a31 0x2a8c1b24ab587da 0x28744324aa387da 0x1e6255bc427143b) (w 0x2ae613387b510ce 0x57a55dc0d902b5 0x215c3e94abd81e6 0x1c4c376479b8f36)))))) (q (q (q (q (q (w 0x123c50f8836957f 0x99a561c68b1583 0x215c3df4ac58406 0x1d041b287bf90e6) (w 0x2b26036887a958f 0x2c3d2884f0ea9 0xf041e982a09597 0x2b36196834a8783)) (q (w 0xd6a567c6cd0b9d 0xe5c1ac4ad18672 0x2b5636a836495a7 0xa8256bc32d06c9) (w 0x104a1e1c3c307ae 0xf5e0d981af071a 0x35a3afc7610ebd 0xadc1504761867a))) (q (q (w 0xde41ad8359081e 0x1c0c3a04ad98672 0x2b7619f82a095b7 0x2b5a56fc7050e3d) (w 0xfb45634ae187da 0x2b9638786ec95c7 0x1c8a573c4050889 0x193c4bd4ae990c6)) (q (w 0x28b42134aeb92e6 0x1c82577c34d15db 0x195c3904a1d943a 0x1f8e40787e295e3) (w 0x1df2579c69d0e41 0x1d54005477d8ece 0xb6422147558eae 0x12dc33c475785be)))) (q (q (q (w 0x26ea57ac6bd0d86 0xdaa57bc9b30c9e 0x143455f4af98212 0x2bf6256871e95f7) (w 0x7f41288add06e9 0x2bfe19c835695bb 0x1f123cfc7670f3d 0x91c15047c58ece)) (q (w 0x1d9e3b387b89603 0x2bfa3dccacb0519 0x1e941464acb8446 0x2504125896e8f4b) (w 0x2c1636685cc9607 0xa823f4c7e9091d 0xefc1504b078772 0x211c42243bf87a2))) (q (q (w 0x211615b835887a3 0x28ea069c0d30689 0x19c42ed4b098da2 0x2c36086836a9617) (w 0x1d3e3a8874f0015 0x1e723a8c3ff1619 0x2194556479d908e 0x2c463e88b0f8ec6)) (q (w 0xafc1ec4aa99552 0x2c5619683689627 0x2c5e06c855f0a2d 0x23fa58cc4670bb9) (w 0x161c2984b1b87fe 0x5ac0cb4b1d8212 0x2c863688722963f 0x1d8c3da8865069a))))) (q (q (q (q (w 0x1ed619583748ec7 0x1bb2432c4670a39 0x35a591c50b0682 0x1c920b5c0ef02d6) (w 0x21bc3cb47258e0a 0x5bc0cb47bb8f76 0x21be0db815e82df 0x2b5a592c10906d1)) (q (w 0x2bb41a54b2787d6 0x2cae327871e9653 0x1bb2596c5070a61 0x1c821c9c3930722) (w 0x2012597c6570766 0xf6a402c48f143e 0xed446643db8712 0x2c1e1e28b06943f))) (q (q (w 0x16ba598c2b707b9 0x117428e4b338b36 0x2cde26885ae966b 0x10b259cc5070a31) (w 0x1d0259dc3af0386 0x2cfe2c78b3d87e6 0x2d061a786d50b9d 0x2c1a5a1c2e10151)) (q (w 0x2d162238445061e 0x1cbc37282b106ad 0x19f439e4b47856a 0x5940b387789693) (w 0x21b643686a482cf 0x105a5a5c85710e5 0x206a5a6c28f0526 0x14b25a7c721154a)))) (q (q (q (w 0x7941ef4b518b32 0x143c2994b53888e 0x1c7a5aac6ff0272 0x118c28a4b578d9a) (w 0x1bc035888e96b3 0xeec1e582a096b7 0xf2e33e85f08777 0xa4c19d822906ad)) (q (w 0x16c02e837696bb 0x2d86101835e96bf 0x1de25b1c4db0d29 0x16b25b2c6850d0e) (w 0x16fc2fe4b678abe 0x1a8c42b884296d3 0x572421c5ed1042 0xc41ad4b6b80a2))) (q (q (w 0x27aa5b6c0f902be 0x19f42f54b6f8b1e 0x112420483ba96e3 0xeec5734b73888e) (w 0x2dcc18c83110542 0x2dd633e86a295cf 0x206a5bbc6cd0bd5 0x2d2c410481b90ae)) (q (w 0x2de62c385b49697 0x11142248319080d 0x208e423882296f7 0x2a825bec59b0b69) (w 0x16642da4b7f8266 0x15ac2d84b8189e6 0x24c0b34b838b2a 0x2e1e3278720970b))))))) (q (q (q (q (q (q (w 0x56240ec8471039 0x2cc25c4c15d005e 0x2cc61ad8359070a 0x101420483190541) (w 0xdca5c5c4450892 0x2a9442a4b8d84a2 0x2a963a586bc90ab 0x1d245c7c5750e61)) (q (w 0x2e4e20282a09723 0xd7a1cac16d0729 0x26d25cac02f0062 0x1cba5cbc6290c32) (w 0x19f42f64b998cc6 0x29be16d8a6e9737 0x29ba5cec0530c01 0x11241ac835f0676))) (q (q (w 0x2e8607e8518973f 0x14d638f85350d4d 0x18125d1c6e906b5 0x141c5d04ba58df6) (w 0x2ea625b85b6974f 0x59a3afc75f0015 0x6e40c5818d00fe 0x62e2ca852e80ff)) (q (w 0x16fc31686fb0c01 0x2eb61888b069757 0x2c1a5d7c25506ed 0x2ec622484470812) (w 0x283a5d9c385082d 0x8941ad4bb587e6 0x2ee627385b4976f 0xce41bc82df06ed)))) (q (q (q (w 0x1b6438882a11777 0x2efe32686c0977b 0x2e325e0c5bb0bd9 0x2eec5d94b8d8dfa) (w 0x21141ad4bb386f2 0x3c0068144908b 0x2d861cb8b609787 0x10a43eac7d70fa9)) (q (w 0xb641b8442990f2 0x2f1627786a685b3 0x17ba5e3c0370335 0x2eca5e4c46f0b76) (w 0xce41ac8bbb15b2 0x76c20384469767 0x208642b88209797 0x145a42bc36116fd))) (q (q (w 0x161c2d84b7f8aea 0xf341de82a0979b 0xa3c14c83de979f 0x2f4e2df85fa97a3) (w 0xb6620482d9088d 0x57c5eac0330a31 0x1e125ebc6dd01f6 0x1c1459f47858fae)) (q (w 0x25f41d788ca97b3 0x276c1d788d897b7 0x26f41d788d297bb 0x2f641f9876897bf) (w 0x18a431389ba8ed3 0x2ec45d68b8a97c3 0xf1418c8448975b 0x1b94322872e9763))))) (q (q (q (q (w 0xf242228359173e 0xce419e8144973f 0x2f962c789e897c7 0x2d0a4f7c03913dd) (w 0x7f412c4b4380aa 0xd160ff834484b3 0x1a5a38ac64b0e29 0x115c24146978c8e)) (q (w 0x170622d85c08907 0x11a2240c4570901 0x7f412b446988aa 0x9760fe825c84af) (w 0x1a5212dc1fd04b5 0x191433946958c8e 0x19d632286748ce7 0x19e233bc6450ced))) (q (q (w 0x7ec11446798c8a 0x89e0fd82268453 0x2a62115c1fb0455 0xe440694a998c8e) (w 0x29be0fd8a6e81a7 0x19825b1c64716c5 0x18f432f46618c7a 0x8f60fa823c8cbf)) (q (w 0x8fa120c1f50481 0x7dc19b423f83ea 0x14162288504866f 0x84223bc44f08ed) (w 0x1134230421183e6 0x1a2e31f868a88c3 0x84a2dec6410b79 0x1bcc169421383e6)))) (q (q (q (w 0x18363068bc885a7 0x2d1a515c6f31455 0x115454d4b4787a6 0x2b7637e8adc9537) (w 0x27f25aec29d16b9 0x18fc5b249fd893e 0x2b665dd8ad896cb 0x2a4fbc1f313ed)) (q (w 0x1d4c005475b8eb6 0x2e3ac800a8ea7 0x30a025c76b0095 0x1e8414640c38ee2) (w 0x1dae3d1828c8eb3 0xb5a146c7a70519 0x1ec419b42d78f5a 0x1dc63e38382866f))) (q (q (w 0xe0a3d0c7c90705 0x1f9424743838f96 0x1e9e3f3848e8f47 0x123a3d6c7eb091d) (w 0x1fbc24747b18fda 0x1f1e3f884b0891f 0x1412258c7f30961 0x1fe428247c98fee)) (q (w 0x1f2e40985bc8a0b 0x16f23f2c8170b79 0x20542de47e79022 0x1fae42586d68b7b) (w 0x1dc236bc84d0dad 0x219c3e3477190ce 0x1fae43387ea8f8f 0x1e0a16bc84705ad)))))) (q (q (q (q (q (w 0x203c2584783901e 0x1e063eb87808963 0x12a3b7c7d70edd 0x1f5c061404b8fae) (w 0xe0e3eb83828187 0x1d623c7c85f0f1d 0x217c3d1475990be 0x1d4e43087528f47)) (q (w 0x1e9a3b5c8610ed5 0x21843f347a790c2 0x1e2e427878a8faf 0x1f7a3c9c84f0f25) (w 0x213c3fe47df909e 0xcde42783368fcf 0x1f2a3e4c84f0f91 0x20ec41547cb909e))) (q (q (w 0x2e41d800a8fdb 0x1eb2146c83b0519 0x202c3b647ad9076 0x1dfe405877e8edb) (w 0x1f623c3c80b0f0d 0x202c3f047d99016 0x1d6e405875a8fc3 0x7a3d8c80b0f61)) (q (w 0x126400f47ef934e 0x116622c801e8933 0x7a22ac455003d 0x269400f47f19226) (w 0x112e225801e8fe7 0x7a22bc457003d 0x124c00f445b88b6 0x127e24f801e8927)))) (q (q (q (w 0x7a3fbc93f003d 0x265400f47f9933a 0x202e4c0801e8ffb 0x7a407c9af003d) (w 0x266400f48119356 0x20564b6801e9027 0x7a40bc9a1003d 0x255c00f482b915e)) (q (w 0x211e446801e9077 0x128a00fc8d1003d 0x245c251401d803a 0x4e00984a29097) (w 0x212a00cc0190945 0x24b43f744a3925a 0x170610085c08fdf 0x1fc2069c1ff01a5))) (q (q (w 0x24ac3f947f183e2 0x112e48a844a8fe7 0x1f9222dc20108b5 0x7e42de47e583f2) (w 0x1f5e0fc87d68b7b 0x1fda3e5c1f90f95 0x248c3fc47f7920a 0x212e48d87fc8ff3)) (q (w 0x203a405c9111015 0x24c4408480f926a 0x204e48f88129023 0x205a40ac90d1029) (w 0x228c4154817924e 0x20ee484883a9057 0x7a423c883108d 0x2b741b8401f918a))))) (q (q (q (q (w 0x213e24a89fc909b 0x202a42fc2091681 0x177a430c12f024a 0x157c37387270c9a) (w 0x10b2433c51d0a32 0x8242ea4883950e 0x824531834a911b 0x23161f98a88915f)) (q (w 0x23461d383a911c1 0x241631486211365 0x81c198832f0f71 0x22ba489c349069a) (w 0x22be37c8a711032 0x245e097812508a9 0x24fe1f5811b06cd 0x18024abc6f5170d))) (q (q (w 0x2606125896d8dfa 0x2dbc43c87c506cd 0x265608d832d07fe 0x176c19d866707b9) (w 0x8745d1835f06b6 0xafc39849998c66 0x12ec371899d8cea 0x15d450385170a3a)) (q (w 0x269616d83289343 0xd324d3c3ff1415 0x26ae196870114b6 0x26be10e833d06b5) (w 0x220a4feca85084d 0x27f43804a0b874e 0x1fda531c3f313fb 0x2f1256ec0ed01f6)))) (q (q (q (w 0x1f1a5a0c3050c9e 0x158c22f808109da 0x19f44af44ed8cb2 0xc1454447c792ca) (w 0x2a1e54389e49513 0x25ea5c3c21b06b5 0x23ca5e2c9730c36 0x26ca5e4c8f70c3e)) (q (w 0x25ba5f3c61b0c4a 0x278a5f4c9730c3e 0x23225f5c9d30c36 0x11625f6c3a9075e) (w 0x1cb25f7ca910492 0x1bc44e9499d933a 0x13cc2d64bf18dde 0x2fd6285845497e7))) (q (q (w 0x25725fbc51d1436 0x25725fcc6f10de6 0x26f25fdc9590c3e 0x6a25fec9d30c3e) (w 0x6a404a81a7170a 0x2e1612585fc812b 0x111418783171725 0x10242234b938892)) (q (w 0x2e4c5e7830f17ff 0x300e22e851a9803 0xd5a602c1090a65 0x2d7419d8c078076) (w 0x11145a382db0542 0x173a5a3cb9f0892 0x1bd440c89f516ae 0x1cc415a8a6696af)))))))) (q (q (q (q (q (q (q (w 0x8dc3dc42b58e6a 0xf245a342378462 0xec15d822894cf 0x1cc4372835706b2) (w 0xc3c1504b478e6a 0x42c3aa4b5d862e 0x19f411a85ec9813 0x1b8c2994c0b8b76)) (q (w 0xffc0868a02981b 0x303e180842c9407 0x304631e863f0d45 0x42c609c33506cd) (w 0x305e3888730982b 0x1d0260cc03f08d1 0x306e29887030b0e 0x17ba60ec13f0a61))) (q (q (w 0x30862dd8c1f846a 0x160c611c1030a2d 0x309e0828516984b 0x202a614c5bb16e1) (w 0x30ae0098019003a 0xda2616c6d106c9 0xfe43a04c2f8466 0x18f431f86a09863)) (q (w 0x7e42e789209867 0x43c6044c3583e6 0x30de08683669813 0x266c4d6864f0b99) (w 0x277a61cc44d08a6 0x30ee31e86430e42 0x11a261ec70512ad 0x66c28d84bd0072)))) (q (q (q (w 0x190c38f4c3f8206 0x308e2838c229883 0x1c8a621c5a10a5d 0x311e1d18c458e12) (w 0x312637a864f15bd 0x1cfa625c6fb0a59 0x62626c2c90596 0x30b46264c4f88f6)) (q (w 0xd62616c2c9058e 0x19042e74c518672 0x315636a85ee98a7 0x310262bc2c906c9) (w 0x7cc1344c418c7a 0x11c2f74c5983ea 0xb2c1638bc098b7 0x207640e885898bb))) (q (q (w 0x173262dc04518b5 0xf2457f4c5f8b76 0x12ac25785d498c3 0x190c31f873c98c7) (w 0x319e386874098cb 0x141c28d4c6987ce 0x314e31e8c5298d7 0x2122636c3e7084d)) (q (w 0x1c822e3c7190b8e 0xfc22a4719960a 0xe741f28426960b 0x31be015826887cb) (w 0x2c12638c6ff06f1 0x4242974b0583f6 0x31d609f837a98e7 0x30aa63bc5870a5d))))) (q (q (q (q (w 0x11ac63b4c2b931a 0x2b263cc10918ef 0xfbc2154097812e 0x18f432085cc87df) (w 0x31f6386873e98f7 0x197a63fc82310b1 0x1a2a640c7b11066 0xe746364c83907a)) (q (w 0x1a3c12885fc98db 0x4c00c8812990b 0x109a643c9c5003a 0x28842134c898faa) (w 0x283458483669443 0x40c6284b0993e6 0x11ac2974c8b878e 0x12e42344c8d8212))) (q (q (w 0x3c4647c5170a32 0x2adc5564c91801e 0x324e388872e956f 0x14c4296805b0285) (w 0x325e0098468992b 0x326628b85190972 0x109a64dc7c51049 0x1e6c2114a1d943a)) (q (w 0xc6418882a08847 0x7fc0fd83568623 0x40c082801e8f37 0x1f3c4f98366993b) (w 0x32860788456993f 0x128a64ec0f11939 0x116c22b81ff15ca 0x2c261f68b089947)))) (q (q (q (w 0x18042fd82e304ad 0x170632485c0994b 0xd62653c0f10a31 0x2be42974c07980e) (w 0x32a62a8871495f3 0x66a655c50f08b1 0xefc1ac4cad810e 0x135434a43bf8206)) (q (w 0xfbe17a83ee995f 0x1bd422f86590b99 0x4341f583669963 0x32d625d84689967) (w 0xd9265bc04908ed 0xda265cc3e90472 0x1e943ad8c090476 0x13142f54cbb8f52))) (q (q (w 0x90c1b944c58992 0x32f61d487208993 0x32fe2fa84db0905 0x159c062801308ad) (w 0x16c28a85190ae6 0x136429584809983 0x47411f452b80b6 0x2dc016808e9987)) (q (w 0x3d41ac4cc5816a 0x6bc17280a6998f 0x1fac4384cc98362 0x105414c84189997) (w 0x10663a48b9e882b 0x1cb253ec5a514f9 0x105c1ba4b9f8e8a 0x333e2ba851c999b)))))) (q (q (q (q (q (w 0x2ffa668c6630e59 0x2e2c1de8bcf0622 0x2ebe37e8bae99a7 0x2ac266ac38902f1) (w 0x14c2414ab1872e 0x335e29885330b32 0x2e7251ac12d1469 0xc458c4b9d80a2)) (q (w 0xddc028815a99b3 0x337632685cc99b7 0xdc266fc1330a61 0x1d1c669424f849e) (w 0x338e03a815e99c3 0x33960998a910a65 0x14c4673c4d90905 0x4a40ae4ce98a66))) (q (q (w 0x56a675c07103a6 0x27a44a74ced8212 0x33c6098815c99df 0x33ce4a08617128d) (w 0x33d607c8b9502b5 0x57a67bc13102b5 0xd7a67cc159009e 0xcc01f815f087a)) (q (w 0x33ee5d185dc887b 0xd6c67ec8450451 0x199c11185da99ff 0x340e312894c9a03) (w 0x552682c5bf0bb5 0x14ca683c0f300ea 0x16412d4d098a0e 0x3436340873c9a17)))) (q (q (q (w 0x1cd2687c5070a29 0x2d2c39f4d118aea 0x30060f68c009a27 0x173a68ac1411a11) (w 0xd9268bc5bb0c12 0x214268cc1f503ee 0xfb41b34d1b93e6 0x347e38287ea9a3b)) (q (w 0x348628a803d0a2d 0xd7c1ac833d1609 0x40c1e3851b1a47 0x349e1f5842a9a4b) (w 0x145c694c0c70895 0x34ae2a985591a42 0x34a2579caf30e7d 0x34b628b8d2981f6))) (q (q (w 0x264a68fcd1f10a5 0x40428b4d2f8a7a 0x34ce40e85cc9a63 0x34d62a98745109d) (w 0x186c699cd330e01 0x1136229844d0de2 0x34de3a284fd0b65 0xd9c4cb81090a61)) (q (w 0x113269cc3eb127e 0xebc5434d3b8c9e 0x5e41c883589a7b 0x34fe10e835e8723) (w 0xcb41d4884915d1 0x1c02574c45308a2 0x141c6964d1f9a3e 0x350627385ae9a5b))))) (q (q (q (q (w 0x27fa59bc599166d 0x75c0ba408b8116 0x14e44c94d4383c2 0x34b46a3c9971a8b) (w 0x352613785fc9a5b 0x352e00e80130895 0x35364d184b509e6 0xf5c05a828f011d)) (q (w 0x3c066801d013e 0x353c66a83909a9f 0x10944f482ed0b0e 0x23bc44587d5141a) (w 0x7144aa886b10c6 0x2ba439181b70376 0x1bbc38283af156e 0x15cc2bb89ad119e))) (q (q (w 0xfb42af89a30aea 0x25fc6958d2d1a9a 0x2c3c429439192d6 0x264c3128ae98e02) (w 0x15dc4d688cf075e 0x25fc696855f0aea 0x26b21c8c3911352 0xe42587c6ef0aea)) (q (w 0xe466968b0f1a52 0x2e8266ac4d70365 0x35361ac8d230dd6 0x5626a7c1d502b1) (w 0x3360668d5183d6 0x354e0ef81d502e9 0x2e24096857702e9 0x112c6a98d45132e)))) (q (q (q (w 0x34ac1c88d29019a 0xe4637d8532819b 0x307a694c8530e01 0x1cc2695c453089e) (w 0x3346964d53879e 0x1d2c69d89a8819b 0x355669788ac9a5b 0x160c39940cd819a)) (q (w 0x1c04363873e9aaf 0x207c411885110ea 0x267c308867d0bd6 0x265c2cd85310df6) (w 0x3566229844f0a76 0x1f3c4f98ced06cd 0x1c0c4244ced884e 0x14ca6adc45308a2))) (q (q (w 0x30da6aec53109b2 0x1e40aa4d5f865a 0x12e428c4d6183a6 0xc7c05c4d638a2e) (w 0x1fac19689549acb 0x35a664f84269acf 0x25fa6b5c2ff0855 0x2d2c2f54d6d8752)) (q (w 0x113c33e89fb1adf 0xcac5694d7188a6 0x266c37a8c3895a7 0x35ce2bb88ce9873) (w 0x357a5dcc1b71771 0x15cc28e4d7587fe 0x14b402d85309aef 0x35ee23d852e9af3))))))) (q (q (q (q (q (q (w 0x15e40ba8019027a 0x1f0a6bec0150afa 0x32cc1f581a70f06 0x4f429b47c3821a) (w 0x360602c85329aff 0x360e331866908d1 0x155c26984f90031 0xd326c2c5b10b6e)) (q (w 0xd326c3c32d0dee 0x1cc1414d8981b2 0x36361d3834c9b17 0x363e388855b02f1) (w 0x141c6c8c0f714d9 0x36561da834c9b27 0x365e2ac85530a2d 0x1cc26ccc1db0b61))) (q (q (w 0x12dc6274d9b8dc6 0x166c09e85b30a6e 0x1b8c388855b02f6 0x1cd439880150db2) (w 0x268c2be81e5079e 0x166c0ba417b8e92 0x1d246cc4c4f8aae 0x5cc1c487309b33)) (q (w 0x313c6c787491b32 0x154c6be4d99802a 0x5ec6278d991b3b 0x36720bdc0151346) (w 0x266a6ccc015189e 0x644d4866f089a 0x1ccc23d87450c9a 0x4f41c4852f0e62)))) (q (q (q (w 0x313c6c7817502f2 0x5d64d18d99002a 0x1b4441287c51965 0x184433e8d710bd6) (w 0x34d437d89a9133e 0x5c447783eb1af2 0x546278453089e 0x5ec4bf81750ab2)) (q (w 0x35644d44825915a 0x5d42ac8d3507da 0x4f4456817b12fe 0x5ce00a882502e6) (w 0x19f43808c7f0bd5 0x1bec379899f0c22 0x141c6128d7912aa 0x114c22787451352))) (q (q (w 0x1b8c6bc4175932e 0x64439848258db2 0x20940ba857d0b62 0x3346a2899702e6) (w 0x21dc51d417392d6 0x69c3e187830da2 0x23bc08681bd07d6 0x25fc0b985870b36)) (q (w 0x3340b088ad02f6 0x5866a2899712d6 0x1cd20b9c7451b09 0x364c62741759752) (w 0x292c511417b802a 0x222c33e83050bd6 0x139c27d89a912fe 0x16c42d781730e92))))) (q (q (q (q (w 0x113c6a18d7d0032 0x11ec00a84531346 0x264c23f899f0c2e 0x1c020b9c1310a5e) (w 0x6461f689fb0d8e 0x69e3a481eb0b61 0x36437983a71355 0x36446cb8955119e)) (q (w 0x154c0d3897f1436 0x267c30b81730ab2 0x5ec297847f1326 0x35144cb81610262) (w 0x214a0b0c96b019a 0x185c3808a1b1ace 0x1bec4cf87051326 0x1bbc22984511af2))) (q (q (w 0x155c2ac89ad1a8e 0x70c21341738aa6 0x5ce0b98d5482f7 0x15660988539132d) (w 0x145a3c1c32d0699 0x21de07b87c38aee 0x222e283852f189e 0x26a462784f90b5d)) (q (w 0x185c6b880f70ae6 0x11ec4cf81570032 0xfb4445847f00a6 0x268c29c89970e0a) (w 0x22b42ac80151a86 0x3340b989931a5e 0x5860b089ad12d6 0x13c29c888b132d)))) (q (q (q (w 0x265a0b9c01500a6 0x5cc0f5853919e2 0x161c4f541739326 0x25fc0b98d5488f7) (w 0x109a066c0cd02c2 0xc743624161837a 0x15662838d4682e7 0x141c50d488b9436)) (q (w 0x292e29c89971447 0x222e697888b1159 0x207c5d4c8510e01 0xcf428780d6989f) (w 0x145a63fc12701d6 0x646a54cb38a16 0x9f416f84469a6b 0x324e3318c929a87))) (q (q (w 0x351a69ac9a31a69 0x352e2b38d351702 0x35663a5888b0ae6 0x35566ac81eb1aa9) (w 0x14b2627cb0f189d 0x141c37d8d3508f2 0x264c29c89970ace 0x16946278d2b133e)) (q (w 0x313e4cd893d0c42 0x27d439183af1ae5 0x1c044d688530e0a 0x157c6278d4b0e8a) (w 0x266c49e8621161e 0x233c1d78ae8989f 0x313c2bc857b135a 0x24f43108d5512fe)))))) (q (q (q (q (q (w 0x222c587855f12d6 0x1dc234493d9336 0x3f45d3857302be 0x14f429c88ad132e) (w 0x34f44d64c4f9326 0x15d44bf88cf11de 0x22b40f581e103ae 0x313c4c9861f0a7a)) (q (w 0x2c3c4b5899b127a 0x4c46bd493d9116 0x112c695c599189f 0x2e9c63f8d3508ce) (w 0x22b44cb85670ae6 0x264c69ec53d0a72 0x222e066888b127a 0x295249ec5951529))) (q (q (w 0x15d45254d4b8e92 0x266c69e8a4a9aab 0x35544d680cd1a76 0x26a44c98d2f115a) (w 0x166469a488b9116 0xfb42124a4b8b2a 0x135c0588cc89a5f 0x2c60d78157009a)) (q (w 0x347a26bcd7908ad 0x312a664c45308a2 0x265c23c85070b32 0x264c30b8539133e) (w 0x33242b985671a6a 0x1bcc1968575135a 0x49c690844a9897 0x265c283852f0262)))) (q (q (q (w 0x264c29e8539115a 0x34e268fc4d309a2 0x185c4f9899f0df6 0xe9c4f28a870f9e) (w 0x75c467897f11de 0x16642d781e103d6 0x14e445689970a0e 0x347c379832d0a7a)) (q (w 0x347e4aa89931896 0x11443828ccb13d5 0x356c3994ccb88a6 0x1c044d58851072e) (w 0x187c69cc6f3065a 0x12ec231899b1a77 0x2dfc4c9851501b2 0x23bc69a8ccb135a))) (q (q (w 0x265c283859b0b2a 0x1bcc19685871a8a 0x222c68f89551896 0x1b8c3964ccb92d6) (w 0x12cc25b8d3d8a2a 0x34d42848a949aab 0x14ec4128996952b 0x3dc07788ad093e)) (q (w 0x1ecc1a683b5119e 0x145c690884901b2 0x2454284855d0e06 0x3566379845308a2) (w 0x187c6968d6d1355 0x118c4c985ad1336 0x145c28a80d90966 0x356469a85590de6))))) (q (q (q (q (w 0xcb46258d1f1996 0x3344b5888b12aa 0x34e430385d88ab3 0x147428a80d90dce) (w 0x34ea696c4630cde 0x14544c980d90976 0x35144cb850716fe 0x2a546258d2d1336)) (q (w 0x347c6658559135a 0x222c4aa8c4b019a 0x7ac2da40cd92d6 0x222e0eb85a28ab3) (w 0x34724b5c3ad15e1 0x1824614499b865a 0xc1427786a48c13 0x2bc615f8676952b))) (q (q (w 0x112a614c50d1af1 0x12d46aa4c4b81da 0x30e661c89ac9997 0xd2a68fc3010d49) (w 0xf840d84d2d8752 0x312e07d8c4a9a6b 0x1af269cc10906cd 0xffc5084d3b8d22)) (q (w 0x2ace07d8ab29a8b 0x112e03980770895 0x9aa6acc4830a59 0x23126adc37b045a) (w 0x14342984d67837e 0x1bfc0998b2c9adb 0x292e52580cd1ae3 0x141c6b9c5730a29)))) (q (q (q (w 0xd041bb4a4b9496 0xddc1258cd69af7 0x1bfc22583410a1e 0x109a225c0cd0266) (w 0x92c1404d7d874e 0x292e5258d469b0b 0x293a66dc12f19b5 0x1bfc1bd4d8f8e8a)) (q (w 0x366637583749b2f 0x14526cec3a714c5 0x92c1bb4d9f8aea 0x368e07e835a9b43) (w 0x157c5878a0f1359 0xfcc50d8b7f132e 0x2ecc47786dd0dfe 0x5640f581d712fe))) (q (q (w 0xd6401f8397122e 0x268c48a80fd1b46 0x26b606683391496 0x2c3e019803d02b5) (w 0x5640f4844b00f9 0x292c0998b0f02b6 0x298a225cc4b019a 0x11fc4c9899f0c2e)) (q (w 0x25fc46783a71a2a 0x6dc0f581e111de 0x2554379815d142a 0x233e06681330dfe) (w 0x1bfc028805319c9 0x33422588cf11df 0x2cb2225cd47135a 0x79c03e48cf8dfe))))))))) (q (q (q (q (q (q (q (q (w 0x2c3c0ad815911de 0x874075835a92ff 0x26b61d78882933f 0x292e229844f16e1) (w 0x2b42587c6c7167d 0x292c4d44c4b843a 0x14c423f8caa9353 0x1a52655c6fb0a5e)) (q (w 0xc2c5224d4785ba 0x91c1868282948b 0x369e37e83729b4b 0x17f42ff86fb0901) (w 0x12bc2a1848e9b53 0xfdc1fe87789b57 0x36be01f82269b5b 0x17ac2f782d10479))) (q (q (w 0x36ce2df89809b63 0x20aa6dac6cb06cd 0x22ec0098019003a 0x142c07887609b6f) (w 0x15a4286893c8ec3 0x36e61c68178927b 0x36ee30b862513b1 0x1c84015875f1b55)) (q (w 0x36ae1a58723069a 0xb601b802d04f5 0xde01d802f04f5 0x6ba534c12914d1) (w 0xecc3914db99b72 0x36fe099852e9b7b 0x84a6d9c62f1b65 0x1d6c3c5811d185e)))) (q (q (q (w 0x1c9a6e0c7a90f4a 0x29c41d9834b055a 0x7dc696472793ea 0xea45768d2d83e6) (w 0x34b2576c9070dee 0x75c0af4d2d8dee 0x132620484c89b87 0x243a6e2c1330a65)) (q (w 0x14e448c4dc794c6 0x2e1a6e5c91d1b93 0x5045284dcd820a 0x373e29e891894a3) (w 0x6ec4fe4dd19142 0x21643804dd3875e 0x6ec5314dd58f3a 0x3ac07c87f09baf))) (q (q (w 0x376e19c8dcc9bb3 0x2da26eec1bb084d 0x7a405b4b6984a2 0x16940ac40b789fa) (w 0x141c07e8a1b0a62 0x246429e88a10266 0x5726efcdcb0dfe 0x18a448c4de191de)) (q (w 0x288a6f2c9031bc7 0x7d455a4de78aea 0x27cc5d44de983ee 0x24726f4cde91bd7) (w 0xd6a6f6cde70a72 0x37b448c4def8dd6 0x37c630f89189bdb 0x37ce49786251231))))) (q (q (q (q (w 0x4c00c801d0fe1 0x37b66f68dd09beb 0x238a6fbc1d50889 0x49c3f84df987fe) (w 0xe5c3994dfb8262 0x1efc39f4dfd8c9a 0x38062c38b489bff 0x2e6a701c1eb088d)) (q (w 0x2b8a5cdc1f903ea 0x7dc0fa85870e0a 0x377c4858ded1266 0x24cc3778de895c7) (w 0x37a66ef890b1bda 0x24946f486171231 0x38162838a349bd3 0x24746f48e078df6))) (q (q (w 0x1fc2704cdd11b92 0x1b9c6ec8ca5170e 0x14b409881270dd6 0x24746f486fb0a5e) (w 0x181c5718dd11b92 0x34644f988510e02 0x1bbc70488e307d6 0x377c4858ded1266)) (q (w 0x141c2bb8a1a95c7 0x187c49789211332 0x24646ec8de50c4a 0x21443808ae308fe) (w 0x238c1f58d1913e6 0x24746e88de91c12 0x377c485841d1b92 0x2b8e6f689330dde)))) (q (q (q (w 0x2e1e09380770fe1 0x37a60f5815902be 0x11fc6ec8ae3121e 0x5540f388809c13) (w 0x3164084805f00da 0x7d43e2879f06d2 0x242c571890f03ee 0x21743804e0b9bbe)) (q (w 0x38244818de51c16 0x1bbc23f89191bb2 0x1c026eccded1266 0x38266f689330dde) (w 0x30141b44e0b8c52 0x7d4705885d0f8a 0x30166ef890b03ee 0x14cc07e81311bd1))) (q (q (w 0x30144818ae3121e 0x141c48c86fb1bb2 0x301429e88a0980b 0x1c0440e8c34980b) (w 0x372c6028918903b 0x17fc2688da8980b 0x214440f8b9a986b 0x37541344dd98e02)) (q (w 0x377e0f981f500be 0x119c0f58dfb02b1 0x3f4571890f174e 0x3822571cdd11b96) (w 0x249457189210c16 0x1c144994dcb980a 0x14045d04de99bda 0x174422e8de90fd6)))))) (q (q (q (q (q (w 0x22846e588531032 0x2b8c490860b1b9e 0x24cc3778c05124a 0x7e40f981f71bda) (w 0xd441da88c295c7 0x7cc0fb80d901ee 0xd4657189070dee 0x30162fe84db0901)) (q (w 0x34b65718d2d120d 0x24a42c0856f1be9 0x37a660289809b97 0x242a6f6c6270e01) (w 0xe5c5404dfb86d2 0x130416086749503 0x3826371851a8583 0x111a59ac0d91669))) (q (q (w 0x29c469441e783ce 0x15d46cd8b7e9c17 0x383626985b69b37 0x243c00c81eb034e) (w 0x230c6cf83a70976 0x3b4371870f0fe2 0x344439880fb01ee 0x241c49483971b36)) (q (w 0x109a707c57515c6 0x3b43f84e1187e6 0x1bf45e94e1381f6 0x2da637e8b689c2b) (w 0x1fc21cac33f0729 0x362c03b81531af6 0x18c437e824b0506 0x2b8c5764d7b863a)))) (q (q (q (w 0x1364125848295db 0x386620483709c2f 0x37d270dc07702bd 0x4cc6fd4df59252) (w 0x1bcc6ec4dfb8212 0x37663088ae3120e 0x7d46fd4e1d924a 0x37ee6e4891d03ee)) (q (w 0x2b8c48386f30e01 0xd2a70fc62510ba 0x1bcc0f98e0f9c1e 0x1d9c0fb8ae3120e) (w 0x102434a4e219c3e 0xddc1b8847913f2 0x4cc37f824b19ca 0x24bc71089189c47))) (q (q (w 0x1b1426a86969c43 0x1014150866b0d7a 0x389649481f10812 0x110c1b88243179d) (w 0x24a40f8831d1c4a 0xd3c02f8aba9c4b 0x21743cf876718b2 0x389448186190e02)) (q (w 0x1bcc0f981f7124a 0x2aee7108ae3120e 0x364283897f0a31 0x1c024bfcdc9123a) (w 0xd3c53888531bc6 0x2aec6bd890312fe 0x24a40f881f719a6 0x2b8c48386f303e6))))) (q (q (q (q (w 0x7546fc497f9c42 0x241c3798dea9577 0x377c0ab4cd395c6 0x35ee1ff88e303aa) (w 0x241c3798cd31a32 0x140451a4cd395c6 0xd3a68cc84911c6 0x334c06c8ddf9c16)) (q (w 0x1bcc0f981f71bc6 0x25fc4858ae3120e 0xf8455d844699a7 0x14cc26c801c9577) (w 0x358c2b687f11956 0x1cc03b85070a2e 0x2aec51580d902b6 0x1bec6698903063a))) (q (q (w 0x7cc49481f103ea 0x372448e8ae3120e 0x24a64bf890b1c42 0x28aa669c0d91aa1) (w 0x7d418e8cd31576 0x3884571890703e6 0x377a55dc97f1216 0x241c37981f303ee)) (q (w 0x1bcc6bd4cd395c6 0x36430c8ae3120e 0x2b5a669c61919a6 0x240c30c8cd31bd6) (w 0x242c49489251576 0x241c37981f512fe 0x364c461492995c6 0x7dc1a583a712ff)))) (q (q (q (w 0x1bcc6e4891d03e6 0x2df255dcae3120e 0x6ec44088e309fa 0xe9c21381b7038a) (w 0x372448e8ae3120e 0x2aec53887d112fe 0x24a44878dc9123a 0x166c47148819c42)) (q (w 0x22046e4891d07e6 0x242a55dc929121e 0x220455d83ed119e 0x372448e8929121e) (w 0x7cc5388e0e9103 0x7dc57189070de6 0x37444408dfb0f7a 0x241c379881c9103))) (q (q (w 0x13e4362481d95c6 0x387c48c48cf8cd2 0x7cc0fb834f0ece 0x24a657189070de6) (w 0x384461858314b9 0x24a406c8e211142 0x2b8c4838dc9123a 0x15e40ba4929925e)) (q (w 0x2e242878bee82eb 0x1bfc0f881eb0a62 0x2aee6e4891d0266 0x7a4669c4fd0b69) (w 0x377e2838b7e9af7 0x7dc1a78de381b2 0x1bcc6e4891d03e6 0x37d26fccae3120e))))))) (q (q (q (q (q (q (w 0x16b46aa84f3109e 0x371a6aac9290aea 0x1cd40db81eb072e 0x15e433484f90b6e) (w 0x166c2ca8df511c6 0x35546e788a10b32 0x24cc44086071252 0x241c3798dc9123a)) (q (w 0x37c432f488195c6 0x12bc2a285051062 0x2ab438087211092 0x7e400381f70e0a) (w 0x1a643798dc90512 0x1ecc57189070752 0x1d9c4358a7110a6 0x562003c8811a5a))) (q (q (w 0xed446181e51bf6 0xa2657189071102 0x20c62b985671be9 0x16dc2ca84f91be9) (w 0x372448e8b810b62 0x372448e8b811062 0x20c40f58dd09063 0x1c02003c007121e)) (q (w 0x2b8c48386f31be6 0xa244874007800e 0x1d9c696834b06a2 0x7dc003885d0f8a) (w 0x2b8c48386f303e6 0x3872003cdd11102 0x24743a3892f1c46 0x2d22144c0071b92)))) (q (q (q (w 0x161c3088b9b1696 0x24bc7118abb124a 0x24cc3828dc9123a 0x3744003874b0512) (w 0x2484327881c8513 0x20763a4800686a3 0x1d2c497860706a1 0x18bc70e4351800e)) (q (w 0x24bc40e893306a2 0xa2614480070e96 0x5640af8131170d 0x34621a8cdc9123a) (w 0xb4c51587b307fe 0x7ac1a886fb01b2 0x1c146ec88a1124a 0x1d2c499892f1b9e))) (q (q (w 0x7cc0fb81f50e92 0x1bcc6e4891d03f2 0x241c144890b000e 0x25fc49941f995c6) (w 0xa261a58d2d074e 0x7dc6fd87bd14e2 0x1bcc6e4891d03e6 0xa221a8cae3120e)) (q (w 0x24740f981f70f66 0x2b8c48386f31b92 0xdda144c1f9121e 0x2d541a085311c2e) (w 0x23bc03b87f10a1e 0x2ad448586ff02b6 0x7d41a8828913e6 0x243c6e4891d03ee))))) (q (q (q (q (w 0x372c28b428983f2 0x1bfc298853309b2 0x7d44f98ab51216 0x2474283890f03ee) (w 0x37e449947f19b92 0x24ca40ec7b31a5a 0xfcc0de8aed14da 0x2ad4485813f11c6)) (q (w 0x141c40e89f30fe2 0xa2445080e11186 0x24740fb81f501b2 0x241c0fc890f1b92) (w 0x185c49247f195c6 0x372448e847f1232 0x214c38085331c26 0x372448e86ff14e2))) (q (q (w 0x373c450828906a2 0x1ecc4f98ab51216 0x7cc37987f1069e 0x7e448781f503ee) (w 0x230a40ecae3120e 0x3cc1f081b71afa 0x143c5f783751712 0xd44144881d0dd6)) (q (w 0x242c37f8dcf1142 0x29c44f987d1156a 0x243c3f8834f0f66 0x7c40fb81f503f2) (w 0x1bcc6e4891d03e6 0x37940f8cae3120e 0x1f146fd8dd083f3 0x241c379870110ba)))) (q (q (q (w 0x55c6e8428995c6 0x372448e85310b52 0x3643cf8c5900be 0x1c0442e8767069e) (w 0x1bcc0f88903000e 0x7cc571890703ee 0x24ba0f8c1f90512 0x2ad46ec890f0e96)) (q (w 0x1bfc37d890b124a 0x1c0442e87c503e2 0x24740fb81f503f2 0x241c00386f31b92) (w 0x372448e850715c6 0x7c622588ac800f 0x1f2a0f9c4530b79 0x114c3f241f588a6))) (q (q (w 0x7e622987d683ef 0x3452144c60b1781 0x1bfc52843518dfe 0x16a63188da48897) (w 0x302a2dec56d109d 0x1be444647cb8c2a 0x187630e8b408faf 0xfba3f2c6ff19c9)) (q (w 0x3f45fb43ef837e 0x10f601e843c8fe3 0x64240ec30b1a85 0x1d2460041918c22) (w 0x213e3798a0a9063 0x1c6242fc6f910bd 0x1c6c2e347198dea 0x17fc36d86028b8f)))))) (q (q (q (q (q (w 0x180e19e899e8bff 0x26aa38dc50b1921 0x1bbc66448818de6 0x186431089ca911b) (w 0x14cc5508bee9143 0x3182456cb550dfe 0x1be42e848c3842a 0x33ca471c5bb0412)) (q (w 0x2b244584903972e 0xb040cd490796b6 0x2f462d87b88583 0xd3c1a582c906fe) (w 0x1d9c56b836904ce 0x8d419687c50f3e 0xa9c1a547b9800e 0x1e7c3b387b904ce))) (q (q (w 0x1d9c5198235065a 0x1ee61b080cd065a 0x1cd22e0c5c10dd9 0x2b542f6490b8976) (w 0xb2616582c9121f 0x246633583d30e69 0x247603982490501 0x145c490c1051941)) (q (w 0x24a607c8ce2924b 0x24be09380eb02b1 0x24ce07e8cfd1b45 0x26ea4bfc1eb02bd) (w 0x267e5f389d10c3e 0x211a4d5cacf12ad 0x225c00c8013003a 0x28ae70685b09417)))) (q (q (q (w 0x28ce27c857b0b65 0x294616382d10d49 0x141255dc81910bd 0x327c2124ac98a92) (w 0x47a567c3ed065a 0x2b561b38365008a 0x26be07889af0e35 0x2b8e02c805d0a5d)) (q (w 0x2bb602780530a5d 0x27ac50cca190e01 0x166c09b8caa9683 0x1d0a5a5c01b001e) (w 0x194c3bc486d90da 0x1c2e885cf095a 0x1c2c2c4873c895b 0x16242c687788ba3))) (q (q (w 0x1f542124b5b800e 0x2e1e4b582fd10d6 0x2e6e27d84f50025 0x1fa0b3c00702cd) (w 0x1c5b2407f800e 0x244e003891296cb 0x1d3a11bc007046d 0x1c005474f800e)) (q (w 0x1d4e00387528017 0x1d523afc0070ebd 0x1c3ad4755800e 0x1ea600387a88eb7) (w 0x1eaa04ac0070129 0x1c3d247ab800e 0x1d6600387588f4b 0xa323b5c0070ed5))))) (q (q (q (q (w 0x1c3bc428d800e 0x2fbe0038c088ef3 0x36b25fbc0071975 0x1c6d54c01800e) (w 0x1e0038dc09813 0xa0a0b0c3f302c1 0x1732605c0730492 0x8fa62cc77908be)) (q (w 0x1fa2648c75b0f2a 0x1d5441c47e78fce 0x27e41bb48398d16 0x92c31785fc993f) (w 0x8244a14ca18b7e 0x322443c4cbb937e 0xaec15886be9913 0x84c3ad878c8563))) (q (q (w 0x1e943c9823c9993 0x16142b88db6847b 0xff46ff8ad68ae3 0x14c2671c2390d0e) (w 0x339628786ff0272 0x9f225cc4b91215 0x1cb2485c2830062 0x7ac2db4cf38dca)) (q (w 0x2c060fe8b0099fb 0x2bb40ab4d158bfe 0x1ffc2b24d198262 0x120c2974d2d8f46) (w 0xac6644d439956 0x1a82664c34b069a 0x2834340873d098e 0x355642c83d110a2)))) (q (q (q (w 0x35f6147829907b1 0x1bec126847f0c01 0x36ae165868a9b4b 0x27926d6c0f9176d) (w 0x37061f583671482 0x146a6d0c6fd1b41 0x4441b34dc7820a 0xc744a54111865a)) (q (w 0x186c3108dc993ba 0x1914325872e9b97 0x374618e89dc9b9f 0x36da6ecc6fd1941) (w 0x23726f2c9b90a7a 0x27d43918df1876a 0x16c4438855f0aee 0x23f42d1870517ca))) (q (q (w 0xf84250849d0816 0x14c2404df3938a 0x3dc6f888809beb 0x22ec084815901b2) (w 0x21743e2811106ce 0x37cc4bc832d0e02 0x44637983e10a3e 0xa6c1a28b4b0835)) (q (w 0x2e2445d4345853e 0x26e423f87ef0a7a 0xd14591836d0a66 0x321c37d85070dda) (w 0x127424b864b0222 0x10d41a386490942 0x10dc2178dcf13c2 0x36bc3128dd08223)))))))) (q (q (q (q (q (q (q (w 0x273c2ed85d91372 0xa5408886071b96 0x4461a386490c8a 0x2e121a2c5a30b65) (w 0x364169436d8dfa 0x102c5f288fc970b 0x3f467c8d4c9b97 0x191c13b8d489a9b)) (q (w 0x1742fd4d498c92 0x19243238dd18bfa 0x37e629e89b89be7 0x128421a8d4d1bc9) (w 0x258c2178497093a 0x11fc6bf41118222 0x37ee09983769aff 0x382e21784351a99))) (q (q (w 0x27841da80f711b9 0x1ef4538834d1b9e 0x1bcc196823506ca 0x2712706ccf901b2) (w 0x26e40ae88ef0a72 0xf847068979025e 0x383e6f583669c1b 0x4240978979065a)) (q (w 0x1cc4ee815d0c22 0xf84706894b063a 0x275c2178437086a 0x382c4b186f30222) (w 0x3a46f8834c9c1b 0xd9c084815901b2 0x1c0442e87c50ece 0x1bcc1968dcf13c2)))) (q (q (q (w 0x5626e7c9d70c22 0x25e46f8c12501da 0xf8418e89dd1b9e 0x4442178437086a) (w 0x38343f78e0b12c6 0x574062815e885f 0x1e74135805f1b9f 0x25e411a8ad70f82)) (q (w 0x10bc4a586191be2 0xf841768e0d0fde 0x258c08889d7086a 0x1eec135442f9c16) (w 0x252c11a8ad70f77 0x181c176805f04f2 0x8d43dd83669c1b 0x4bc3f747bb865a))) (q (q (w 0x14e44dc4e13824a 0x4cc70ec9c51c2f 0x387e21a842f1712 0x1dc710c0fb02bd) (w 0x3882711c42f086a 0xf42f04e0d9c1a 0x80c104815f139e 0x18643dd826700be)) (q (w 0xd9c3e0879d1c1a 0xcb4711894b046a 0x2e240848e1f12f2 0xf8432282ed085e) (w 0x258c08889d7086a 0x2ae41a741119c16 0x2b5a217c32d046a 0x18646e447bb846a))))) (q (q (q (q (w 0x8d45864ab98c22 0x372638289fa961b 0x127425081111bc9 0x162c5b24111892e) (w 0x2c12705c73f13d2 0x7ac07e892f19f2 0x14f429c88bb190e 0x125c250849d1372)) (q (w 0x191432485db0bb2 0xa542ec85db1b5e 0x1cba706c6490c8a 0x1bcc4f089630792) (w 0x1cbe322864b0dde 0x15d41cb8ae913c1 0x7ac67e84450abe 0x26e4397853d1176))) (q (q (w 0x2ae40888e0d0d72 0x37541364ab98e96 0x8d41b989789c1b 0x4c43f74e1f845a) (w 0x18da711cdcf02ba 0x389610185db0bc6 0x1854324864504ce 0x384a713c94b13ba)) (q (w 0x1bc45d815f01f6 0xdc402f894b1372 0x8b44a5823512f2 0x38a4712826c9c53) (w 0x192432282ed1c4e 0x2ae44ee86150222 0x10fe21f894b139e 0x1c04377874913c1)))) (q (q (q (w 0x185421f879d10b2 0x252c4e78ab913ba 0x38962838d58887f 0x2de2713c55f1559) (w 0x2de6352873d09ce 0x191432585750e59 0x28341e88b789c53 0x7b4380885110b2)) (q (w 0x278438289dd0e5e 0xc9c176867d1c52 0x277430a829b052a 0x10fc4a589cf1572) (w 0x1cbe32b8778887f 0x388a55cce2913c1 0x5625bcc15f01f6 0xdaa715c0ed024e))) (q (q (w 0x23f44bc823507fe 0x38b6084812d0266 0x26e2717c23504d5 0x387a718c94b00de) (w 0x25e270fc6ff0672 0x8244b18e1f1c5e 0x387e307826d04d6 0x25e44b18209085d)) (q (w 0x388c09980d901f2 0x22ec0f5815d02be 0x183c176805f1c62 0x10be21f86f11296) (w 0xbb42178dd51c3d 0x321c4a5860f0222 0x1bc424b849d0942 0x342c1ba442f887e)))))) (q (q (q (q (q (w 0x385c217443f86e6 0x342e07d897e885f 0x2ae64f087491571 0x1bb26eac5430ef1) (w 0x192432585070dfe 0x13bc3b24e1f8672 0x282c4dc867d05da 0x125c250849d0636)) (q (w 0xc6e217831d13ba 0x277418d86131371 0x10bc55c86ef063a 0x10be0f685b68637) (w 0x2784309cd5711b9 0x127424b8de48ecb 0x36bc2ec4a0b8942 0x3644404ab98bb6))) (q (q (w 0x1fbc7098a609b5f 0x388e09784809bcb 0x38c607580f90fdd 0x38ce07a80eb02f1) (w 0x30d271ac49d0901 0x16d412b83270d72 0x49c22b807700ea 0x57c0ac852b0266)) (q (w 0x191c14a843b0872 0x282c324829b125a 0x14ae18d89d71c6a 0x95c19386b71b51) (w 0x111403b80750266 0x191c14a815f02b2 0x444324849d0536 0x44618d89d71416)))) (q (q (q (w 0x115a61ac1eb1415 0x14ac0ac8111024e 0x38d461a8a0b125a 0xbc07684568223) (w 0x24b461a811116f2 0x3872088ce351416 0xc6c4eb811108fe 0x4cc02c82568223)) (q (w 0x18142fd853304e6 0x385c4e286fb0a0e 0x282c324829b0c8e 0x446088831b13ae) (w 0x2312139c05916d5 0x1bc446e831b8376 0x18b42db89cf0aee 0xc940f486b70d72))) (q (q (w 0xbb414d82950646 0x14ae3038111131a 0x18c419481e916f1 0x28d447e852b04f2) (w 0x26e429c89c50a0e 0x22ec088829b052a 0x147c240452b9bf2 0x3b40ad4b6b893a)) (q (w 0x187c4d64c35824e 0x2dfc4e789e117e2 0x30d422b80fb1632 0x26e40db81e111ba) (w 0x2dac4e2850716f2 0xbb449682711a92 0x37e445d8111131a 0x14ac2fd8df30bfa))))) (q (q (q (q (w 0x28624d6c6490c8e 0x27845b5c9e90dde 0x13f435d874507e6 0x26e447e85870c52) (w 0x19143238e071ae2 0xc8c19282570902 0x37cc2fd89ad1296 0x191c14a852b0bfa)) (q (w 0x2634324849d0536 0x95e6fc88bb0222 0x95e12b86fb1c39 0xf5a295c13302b9) (w 0x5e24d6c05b00ae 0x15c4d681b5039a 0x104c250801500b6 0x23120dac29b053e))) (q (q (w 0x166c47e81cd837a 0x2de6088898d05da 0x176a6a4c3391265 0xa7c14d89cf1472) (w 0xdb251cc6490c8a 0xd921b6c6490c8e 0x21443e28a0d1526 0xe9c3b24da990ba)) (q (w 0x37ce4b187658752 0x348271ac5071b3d 0x10aa71bc5750a0e 0x14c271cc3f3037a) (w 0xc7c44b4e3b9522 0x32e43bc4e3d93ba 0x1c2c25482af098a 0x1a9463e86d10d9a)))) (q (q (q (w 0x184433e89fb16ea 0x275c17689a30c76 0x283440f89f304ae 0x1316088898d07da) (w 0x331c4f083a912c5 0x71c46e88bb1aae 0x277418f8897038a 0x34bc2158397098a)) (q (w 0xbb4322864b07da 0x1f5436f8111131a 0x38fe42c83d110ba 0x1d92720c12b06e1) (w 0x1d96322864b072e 0x173a293c52706d5 0x2632721c2ab055e 0x1fba722c11107da))) (q (q (w 0x2e9a723c073125e 0x271424b807708d2 0x308a724ca0b1c2e 0x33dc3f74c238aee) (w 0x86c70e8c3501fa 0x39246fc88bb0502 0xdc267bca390b86 0xf8472289790266)) (q (w 0x4444c682ed084a 0x392e30b89b89c93 0x1bfc47e8b791839 0x391445d8979037a) (w 0x21743ea84251c92 0x1d9472587011106 0x95c4eb82ed0a0e 0x263467b89630de6))))))) (q (q (q (q (q (q (w 0xdc25bcce1d0222 0x28b42124c1d827e 0x33de6bc8d58945b 0x1f1411a8c551569) (w 0x3156428881f10ba 0x28d42c38b3d11f9 0x2cf628386ff1ae2 0x25e4717848718a9)) (q (w 0x14e445d89c5167a 0x1c1417689b90a7a 0x2144506885d0f3e 0x1d144f086ef0e02) (w 0x191419184fd0d76 0xa6c14a83250c8e 0x95c4eb894b0c32 0xc96088898d16f2))) (q (q (w 0x1c025bcc3af11b9 0x30744bc4d598de2 0xf841f983ed11fa 0x38fe71f8850983b) (w 0x18cc49081b50651 0x14bc4b189cf06b6 0x38fc38086f30de2 0x9dc2cd8b2d0dbe)) (q (w 0x181c14d892d052a 0x9de0888361064a 0x95c24e81b50905 0x44414a832306c2) (w 0x1b7c1ab41b58536 0x9dc0da852e8647 0x1b2c3638ac6836b 0x6d42c38da90e02)))) (q (q (q (w 0x181c13b894b046a 0xfb412b89d7064a 0x10aa0dac111131a 0x1e743e78e2f029a) (w 0x8d41b587c113e6 0x1bbc71b89e0829b 0x71c71e42778e02 0xf44697842b098a)) (q (w 0x217442888590faa 0x1fbc0a6894b04ee 0x4b409b813d1176 0x181c17681b50212) (w 0xfb412b89d7064a 0x36a20a6c111131a 0x16d44a58587046a 0x225c35b86b9063e))) (q (q (w 0x13140db81bf13ba 0x1f541e88d2f0856 0xbb442e885110b2 0xfb412b89d7064a) (w 0x252a0dac111131a 0x64411a89dd0c66 0x1f3c4f98a0d156a 0x309446e81bb0856)) (q (w 0x27844b189cf0a0e 0x1b2c37786f30de2 0x181c17681b50e02 0xfb412b89d7064a) (w 0x36a20dac111131a 0x53447e427798ee 0x1bc136414d836a 0xca637f8e3a836b))))) (q (q (q (q (w 0x191432583391be5 0x13161cb8111131a 0xddc1b9813f082d 0x1f5460e8425098a) (w 0xbb414f829b10ba 0x25e437f8111131a 0x387c4b144c5829a 0x131438046b78de6)) (q (w 0x25e435b83250c0e 0x149a0a6ce1d029a 0x217462a8da90f8a 0x972192c23507da) (w 0x13160ae82730266 0x26e429c83511389 0xa6c12d825900ba 0xd7a12cc14d04ae))) (q (q (w 0x258c07e8de707ba 0x6dc0f088dd109e 0x185c29c89c5098a 0xbb414f829b052a) (w 0x4444c6825713ae 0x9bc1388df91176 0x4464dc814d04b2 0x120a0a6c05d1b01)) (q (w 0x6ac20b405d80ba 0x25e41168ae08357 0x1924323836d0bfa 0x966234851484af) (w 0x110a137c46f0c11 0x44414f829516a6 0xdb603c889684e3 0x1de2262c0f702b1)))) (q (q (q (w 0x32aa293c6530ca2 0x1ade0eb812d1712 0x1fba3e0c4eb0d4d 0x22ee0ae8b8911de) (w 0x2b1e10486f90695 0x252a5a9c0570905 0xcbc1a54a399472 0x2cce2bb8b32983b)) (q (w 0x5aa416c7591059 0x5ae2858341026a 0x1a92612c3e718f9 0x1d52263c4c70d02) (w 0x10926c0c7a50466 0x150c38f4da98602 0xe843904df38e0e 0x166c5964df98e12))) (q (q (w 0x387e3a48e289c3b 0x1de271dc3970e69 0x16c2404e3d854e 0x39163828b489c7f) (w 0xcac3764e499432 0x141c596810906ce 0x1e42324c6490c96 0x129c3534e4d8ed6)) (q (w 0x1c7c25386a09c9f 0xf4442989f50caa 0x1bec4eb44a790b2 0x393411f46498c92) (w 0x1ea2728c6831c9b 0x111a729c3f107ce 0x11bc4dc4e558816 0x27ea1e5c9d70796)))))) (q (q (q (q (q (w 0x3f40ac446f96ee 0x39660e284269caf 0x38a64ee87451c51 0x282c70b8de71389) (w 0x8b41e54e5b93c2 0xf2e1bc83710dfa 0x6bc0aa80f502f1 0x96c00a805500a2)) (q (w 0x282c250829f0536 0x4ac0eb8e5680ab 0x21445068bd911fa 0x263472d86ef0e02) (w 0x391c02a4e579416 0x166c35b8a151712 0xde41bb841703ae 0x395c4e286ff0266))) (q (q (w 0xa7c14d892d0672 0x393c38f40559416 0x10941ce8b5b0caa 0x21743ea89a30c76) (w 0x27d44b5885907a2 0x1c1439f868310a6 0x1bbc3808851141a 0x1c7c2af85b09c9f)) (q (w 0x1a643a68e4f0d3a 0x263442989f50e2e 0x214450687050e7e 0x393e2c386ef0e02) (w 0x1afc3f7862d0e35 0x13405384fd00ea 0xa6c32380fd02ae 0x282c0888645093a)))) (q (q (q (w 0x282c0eb829b07ae 0x8cc01088389caf 0xdac3f78335045e 0x424091812906ce) (w 0x268c19289d71cae 0x133c2c3885d0f8a 0x393c4ee87050e7e 0x282c5b788fd03ae)) (q (w 0x1c044288a0d147a 0x1544bc83ed0dde 0x29a41cce5b131a 0xa6c6b0815500e6) (w 0x6c47198a0b093a 0x104c50584a107ae 0x9ea0d8c29b053e 0x1fbc11680770436))) (q (q (w 0x424091812906d6 0x75c41c894b0362 0x282c0888b6f11fa 0x161c1f6885d0f8a) (w 0x263402a8979147a 0x1bbc3808851141a 0x1d465544139cb6 0x38c405389d702ae)) (q (w 0x252c23589ad18aa 0x75c1eb81b10a5e 0x127414d892d025a 0x1544bc8a3d0b0e) (w 0x1c044288a0d131a 0x104c4e28e5b0dde 0x315432440a79416 0x161c297846b07da))))) (q (q (q (q (w 0x104c4e2898d147a 0x2144506805512f2 0x1bbc380885d0f8a 0x2e2472341b19cb6) (w 0x27140d8894b02ba 0x2e1a0d8ca0b0826 0x20f43d2868b075a 0x38b4119875f0eaa)) (q (w 0x1c1437789a30c76 0xb441b383350666 0x841f6810906d6 0x282c09881270fde) (w 0xf5c70d894a87af 0x4c40938e310fde 0x133c42e87c50362 0x25e41f6873f147a))) (q (q (w 0x2834382898d00aa 0x396c377870110a2 0x1565058413138a 0x6dc0f08b791c21) (w 0x263405388fd00aa 0x1c0442e87d51416 0x277202ace5b0dde 0x44422383cb0e96)) (q (w 0x372a053ca0b03d6 0x36b44e741b187c2 0xe5c70989dd12ae 0x111c22080a70e96) (w 0x7ac38281110362 0x22ea053c3391416 0x29c4e28133125e 0x3432053ca0b03d6)))) (q (q (q (w 0x195432b8c0116b6 0x1c8c39088dd0ac2 0x1d2c1cb83c713ba 0xfdc1fe84470882) (w 0x4444d1863b07c2 0x282c0f587050dde 0xf5e07e8a0a8797 0x104e1eb8d511415)) (q (w 0x18ec2568b6112ad 0x1de2250c6ef1346 0x26e43908cb10cb6 0x27743a58449072e) (w 0xb445db89cf0942 0x1fbc19586d50666 0x48c094836706d6 0x16241eb84130212))) (q (q (w 0xf2c5b5873f099e 0x268c31d8b6f11fa 0x21743e287050222 0x25e450581eb1032) (w 0x207c5068055014e 0x1c0442989f510a2 0x23f21e5ce5b0dde 0xf5e2c3859b13d6)) (q (w 0x5745c48aed0fdd 0x10f45d344139416 0x4c420d87ef088e 0x24bc1eb8413025a) (w 0x29c4bc83cb138a 0x207c506805503d6 0x1c04429885113ea 0xa7c14d8e5b0dde)))))))))) (q (w 0x231202aca0b0222 0x7a447e8897060a 0x1bcc50581b703ae 0x55a053c05512c6) (w 0x34bc06c830506da 0x4243ea8a0b1102 0x21743e283ed06ce 0xdb619686f30e02)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,28317776298909169624835092882556359134184931999748),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(22,792726454290980997),(27,792726454291046533),(37,130868802688602808906743815),(42,15772065896),(46,126457663250599),(63,3166850113202627131669033295454382120826470417),(69,4462669916623847844076646281920645),(74,3189150858733424164177580376726053472253952017),(75,370272078236985594391291418254612587675654),(83,1058434430702256193),(88,549708549720457967030062203028),(91,8892123361184792559752),(97,130869245464505973024653331),(102,1491011),(105,100067639189659),(136,1925297),(166,1108003719927357575),(176,1441187618913247257),(179,2150128559605231334346751075393563),(181,100615985537171),(183,66499000599473590939918484),(185,77380144848956864553558185),(186,1153060606586618016),(189,11806208975238779346969),(197,120410953269398),(199,837758051981418645),(200,14095005887903308455991),(211,1139532766280949913),(213,8228112653018759282849),(216,115461086612211473398603863),(218,89464347903039054343864345),(230,4280113035199211888665),(243,9445602264932789985425),(248,548888),(249,222108194734179),(250,218259904036963),(251,224307217989731),(252,216060880781411),(264,10773132750418941878276),(265,10773348923201055662084),(272,99517413433477),(275,810742502202318980),(276,1026915284316102788),(277,1026919682631049348),(283,2150190453584585897409895756611588),(286,262460819745340580137078677510),(287,10847144907794660253702),(288,10847144912193109417990),(295,855784546259615879),(299,767597181965856746893675601973),(300,1026941675414061188),(301,1035923583082487942),(302,1035927981531652230),(311,13208377720165559361609),(312,9445868002050957623476),(313,91819959591047),(315,113949191274209475752812582),(324,1612349146651205670),(326,1806001728584532012),(344,8892402627796626940069),(346,633901773306272447823716139170),(352,594282856124500891624589729940),(356,886458763716739078921877053478),(359,1396146124410445839),(361,1387138925356941332),(363,128452426897000134244352014),(364,9445602261084432236694),(392,8892384591956164354210),(397,4280113035199211888669),(401,135802303979684),(402,113945095885364726040289321),(404,999917327058518166),(411,14646976032994075500562),(418,633891799077937806173617258654),(420,1387141674136010772),(424,118210789040263),(425,756688860037414952),(438,4766784728952623225316444704530485),(440,104465886920854),(444,1107989974220185750),(449,130870721258093759498174490),(456,1040449725517054102),(457,1108009767241474203),(458,75564874335441879613825181),(477,8633945525139679756445),(479,8633891475896837357725),(480,9335106447525834768546),(481,9335106447525364908189),(488,3481969),(491,14094370940836505428023),(493,9298023808193998979227),(498,11806479192865621934111),(503,1441187618040832017),(515,8633945526239057166495),(518,869282149525799048),(521,8670969631969004142738),(522,105565935550622),(524,9334921795541790883988),(529,10957658747848140128288),(532,14130498728526183006240),(535,1153042464846127249),(543,74357424264358147099312296),(549,968374537145360519),(550,62129655554115),(554,887298196832829572),(555,896305396087570564),(556,950348591616016516),(557,124804368744580),(560,1459208065542299652),(564,125358017388676),(567,945894393044345653132953960510),(571,12027664488512367419398),(573,1720497661591085087),(576,117661570228358),(577,126457663250566),(583,15053020595190753755202),(585,923326993851793540),(588,932334193106534532),(591,986377388634980484),(593,119860593524899),(595,933444573054567718107344601165),(600,129661279064764051601522700),(604,1153060606586691772),(610,87971467567254),(611,13577312602189103489072),(612,9076667379610442653865),(619,609133602644441524198700105860),(630,126035128835749417312296977),(642,1801489334743490578),(659,2292182188181463838263381710028846),(661,968374535937269896),(663,122060220711062),(666,2535603292889062655211326757535792),(684,1153043564357755033),(696,9335047910074916995096),(724,1085494515534733448),(734,140754468872411),(736,9224480048822248685746),(739,1022576255403432186992226877477),(744,210014103625815),(745,7221102365501370080754225102749720),(767,1071984270166769830),(769,1031423831812808851),(772,1612350795918647366),(774,13208332683068834390054),(777,9335178530962019942428),(782,111225787599526599590420497),(815,13429734148748914294828),(816,13429788193594314162220),(825,1135039063399366860),(826,1080994217999302828),(827,1135039063399170220),(828,1135037413527748780),(837,13503521126143398363182),(842,131957436039342),(843,131407076245678),(859,8523395679379462021273),(875,15938536382617843548210),(906,138555311210682),(908,940942028867007175288410374204),(909,15302303891),(914,1711436585126035516),(915,126035128903311656718057517),(919,20771479616327491572077834781940203566),(935,1751936540138848260),(936,1396146123605008409),(937,1769950938648330244),(938,1787965337157812228),(939,1153027620096827559),(940,1751958533056086060),(941,1823994134176776196),(942,3318039),(943,1842008532686258180),(944,99516138307731),(945,126035128903311657187844116),(946,129196978839605),(947,3547445),(948,4612077867332318527519),(949,1769972931565568044),(950,3318031),(951,3547409),(952,126035017979635242799349786),(954,3252503),(956,262470492037476332793191841836),(958,3547417),(959,3318043),(960,3547421),(961,11363716799950899027988),(962,3547423),(963,3318049),(965,3252517),(967,3186983),(969,3252519),(973,12617949347),(974,3481897),(975,3547433),(976,126941712344346214680379418),(977,14352044320389790793794),(978,1783483730447679532),(979,14499618272979467206722),(980,1819512527466643500),(981,1842030525603495980),(982,14794766178158820032578),(984,14942340130748496445506),(986,1107989974219931699),(987,3121461),(988,4828598639107266825844091419660092787478790153),(989,11437445230550093045801),(991,3137847),(992,111225344855152481960271920),(993,14094147732),(994,3547447),(995,1080990366486618164),(996,1787978535861379090),(997,13208377720165559099433),(1002,3547457),(1003,107598382910851808959569961),(1004,3318085),(1007,3252551),(1008,3318087),(1009,3514697),(1010,968382783818088601),(1011,12728730841903350251586),(1012,14610298737421724516418),(1013,15385134060406556999730),(1014,3285353),(1015,129202415255684),(1016,8117382633035467374724),(1017,80273342496875),(1019,756685010740740136),(1020,1026900988382969956),(1022,729663412976517192),(1026,12950091770787864870978),(1029,864771401797632064),(1031,1134987379439861884),(1032,1080944183911415920),(1033,963850593599782998),(1034,819735405523927094),(1035,1035908187637710950),(1036,3416421),(1037,3449189),(1038,77379812613877415105822880),(1039,3383655),(1040,3449191),(1041,3481959),(1042,138003609215111),(1045,684627416702812184),(1046,1643872141999194156),(1048,9335106449724992143505),(1053,810728206269186100),(1056,93091568025196665124397081),(1057,279807698323500495343442067494),(1058,99517749108884),(1059,657604719426961424),(1060,15237560107816880586802),(1061,80273342496840),(1062,8634116662475879710870),(1063,3837215530447645442077),(1066,3121529),(1067,118209782243481),(1071,881506399244266231986032812052),(1072,7084373967159050666048),(1074,125908846542981),(1075,940903648091924295048869347388),(1078,34156213156235533949059120),(1079,84122572750881),(1083,14094147737),(1088,468407350286786580),(1089,4280113035200017334304),(1093,8228229759254796705945),(1094,68726456606770),(1104,126459138875433),(1110,64987068539191157731655734),(1111,126034354072493372836585513),(1121,9334921796642577686697),(1122,4280113035199211896863),(1127,9445872508951737245872),(1128,1134992872366907445),(1137,107598235332395619655786537),(1143,968374535467376775),(1144,711649014467035166),(1153,15436415081),(1154,15301681193),(1155,83572547723273),(1157,1044931881915957381),(1159,886458763938104537795170590758),(1161,419247152002633912475140212974033521770502),(1163,7268841412844082880644),(1164,9445872508950931742893),(1166,8560113501852780404871),(1168,896315842521899142),(1170,8117513257767505510534),(1172,815239503753126021),(1175,968373436425642131),(1177,8412530547011920011396),(1182,139102919516314),(1183,11437373174605322534943),(1195,14020088513050473963580),(1205,114852565098911132782436397),(1206,8560329705973257527462),(1215,106113140949128),(1216,8560329705973257527465),(1226,562997785868541983),(1228,623994626029937016361509421204),(1229,1396151622304178198),(1230,77380587633869427754893516),(1231,16107995241),(1232,1153060608935755924),(1234,8855301951524280041616),(1235,1396163716932083743),(1236,1612420614974136387),(1237,63145550647122476797166260155119534116),(1239,12148088979),(1266,11806208974138932191261),(1267,846776247090651269),(1268,210015110283326),(1269,1720443783440949279),(1270,210013029818430),(1271,108313439240333),(1272,886458763716739087168616841238),(1273,3383607),(1274,3416445),(1275,3456759802112509794809503356636015011421011972),(1276,1071984270166614182),(1277,1720442135448969278),(1278,4280113035200151650336),(1279,544759509646406076895413289100),(1280,1396183508611162134),(1281,14094708639879320035353),(1282,16846127252),(1283,1153060608667254932),(1284,1396149973036736534),(1285,1925272),(1286,3383679),(1287,37783211921961260960677919),(1288,689133764974657566),(1289,8744567407048492089396),(1290,87421443293320),(1291,13208364209916567396422),(1292,25703645288),(1293,120960373399705),(1294,309521886338974364513270726688),(1295,7084252354570109820981),(1296,4501428928088392564768),(1297,120960708944025),(1298,25233784931),(1299,689133215487098910),(1300,2548021),(1301,140752254001312),(1302,1391648023146627120),(1303,968378385771675798),(1304,210015110414430),(1305,9445818455309036028061),(1306,1108003719927292057),(1307,210015110414398),(1308,1058473467928412200),(1309,1720442134173589559),(1310,1720443783441031223),(1311,3137857),(1312,2629943),(1313,84122639171612),(1314,8633945523490613698722),(1315,84122639335476),(1316,860291444891771038),(1317,1612350795985772611),(1318,210014103388211),(1319,9445872508951536042172),(1320,13577312602188096593959),(1321,12617949331),(1322,9445872513898734166197),(1323,67102504287595721726804110),(1324,1153060609606778941),(1325,3088693),(1326,14765711508),(1327,855784545856962695),(1328,1107989974219931795),(1329,4280113035200017203231),(1330,1153060609606459549),(1331,5192923326925279062997258722361504),(1332,5866771764703707332743),(1333,1720437186975481918),(1334,139102315061396),(1335,1053947328648847525),(1336,3416373),(1337,9445872508950931939516),(1338,1080989265095893016),(1339,4058707070319363227680),(1340,810736453880905780),(1341,963858841211682880),(1342,1139548159645024417),(1343,127554691555464),(1344,1153060607592603709),(1345,3449209),(1346,3088705),(1347,35062685984358542472372253),(1348,35063018201395003960590353),(1349,707149264204234888),(1350,702601128650973237),(1351,118210788843670),(1352,116010759012502),(1353,210013029646387),(1354,111225344864159680946511889),(1355,1153060607727632589),(1356,131407076188334),(1357,9445786922414660690080),(1358,968358042658701342),(1359,968374537145335958),(1360,118208439959606),(1361,2398346975799809458208),(1362,8892402629997260972208),(1363,11400650854583918886972),(1364,37783211921949166198513696),(1365,35061247115800046077214740),(1366,1711436585662906428),(1367,1711436585663037500),(1368,14020520895449146540148),(1369,125908175495301),(1370,1396151622304153638),(1371,37783211921949166332772384),(1372,71335183677961894102401192),(1373,1032535084037082625523725967380),(1374,720662262310830213),(1375,9076816018191502762162),(1376,13540387581146570522690),(1377,2271904730338006202848682145497134),(1378,10921215642752396894246),(1379,11363649245956354228265),(1380,1801492083522560018),(1381,1031427681043259565),(1382,11363716799950899028004),(1383,2398346975800010866710),(1384,100617461989524),(1385,99515734925363),(1386,6288235297788053268561628361850898),(1387,1396149973036736550),(1388,609137228241178122638452768916),(1389,210023566000190),(1390,756688860038086696),(1391,1711436585663037532),(1392,1396151622304178214),(1393,122060220457095),(1394,9335160511064878760114),(1395,633898146528692003996467200157),(1396,563013732075798588),(1397,8855464076159572877366),(1398,122060220211335),(1399,287221736446443471758726266900),(1400,1135039063399170237),(1401,7748821340808228381947603509018673),(1402,5192920853161189796119410466226348),(1403,1080989263283986504),(1404,93699942342885263777652774),(1405,9076816018191838306482),(1406,114852565098911131373248581),(1407,103366375415972),(1408,8634116660276118233255),(1409,1040423327975784488),(1410,108312969494662),(1411,8633945525140149616802),(1412,1860038327513047062),(1413,9335097462319832473764),(1414,93695551328666361425813529),(1415,1720439384924758047),(1416,1445724207648047164),(1417,8744621485983115149468),(1418,1396146124611698710),(1419,14093623317),(1420,1044961022799282309),(1421,1080950779504222263),(1422,1108003719926767639),(1423,66497856775239681491239059),(1424,14020088509750529458227),(1425,1126035161940942995),(1426,1396198901304148006),(1427,11437274089915827929119),(1428,287221736446443471758726299680),(1429,114852565098911132782731356),(1430,135254830145686),(1431,114852565098911132782338093),(1432,76169411045732989051043988),(1433,968388279832666269),(1434,14764515349),(1435,990910129414660256),(1436,14430011540),(1437,11806479192864883712025),(1438,115461086711286265140953153),(1439,1720442133703827487),(1440,4612208493165076209695),(1441,113260906135695),(1442,633896029395861152452834492561),(1443,77380587534779238151790760),(1444,1720442135448969310),(1445,127008022716563),(1446,105565935476894),(1447,13171538285660035973180),(1448,1108003719927685318),(1449,126457663250575),(1450,118210789040275),(1451,126035128867289459990429732),(1452,125908847050957),(1453,262472003526792244406432153644),(1454,8633945523490613641361),(1455,1107994922022486151),(1457,131957435981998),(1458,33551491928950896100589612),(1459,140752388227165),(1460,8781695141208258961583),(1461,68726456827966),(1462,815249399827603589),(1463,1720443782971187231),(1464,13208377720715449483334),(1465,633896029395829624506663829661),(1466,13577312604388730921008),(1467,13208422760010325221446),(1469,633898146528692006745246269599),(1470,1153039716066787487),(1471,16980263060),(1472,1153054010188095648),(1473,1153041915559805085),(1474,1387190602537803812),(1476,87971199107205),(1477,633898146528692006746655572128),(1478,1040435979809603759),(1479,140754468946108),(1480,139104999710908),(1481,633896029395852146353091379345),(1482,103366240837765),(1483,15435898921),(1484,9445872513900143747260),(1485,1053962173599064197),(1486,9076843046387410083975),(1487,1139548160853377244),(1488,115461875736729),(1489,124806717800596),(1490,8781690634858913120422),(1491,118210654806169),(1492,27649802344),(1493,8892371100950437871782),(1494,633898146528692003997742284960),(1495,1040432131183132807),(1496,9445818439364506919072),(1497,609137228573228533610041229460),(1498,37783211921961261162004511),(1499,1031423832416747653),(1500,140752387186721),(1501,1107986125795221654),(1502,626473528607483721824894992534),(1503,9445818464105330507885),(1504,13208364209916567396390),(1505,963870386419851397),(1506,1080989267109158966),(1507,66497856797758229383905413),(1508,125354929627166),(1509,77379886400854259901153439),(1510,140752253616223),(1511,9335106449725394895010),(1512,1135011022027219100),(1513,9076870068535266418886),(1514,115458654150789),(1515,135800424702085),(1516,1720443782971269151),(1517,9297978754048064987190),(1518,9298194926832661831741),(1519,1134992872836702269),(1520,16106987561),(1521,7896021713497137275014),(1522,1720443782971244575),(1523,15301746793),(1524,125356540239926),(1525,1135039062794535017),(1526,810733703222796349),(1527,14647012062339038109700),(1528,16913301621),(1529,1153054010657964239),(1530,950367834143244420),(1531,3456759802610970293228846808983953707041439748),(1532,15302295669),(1533,125356406022196),(1534,138553766936681),(1535,9445602261084499468448),(1537,120960373129285),(1538,609136625549358436973200851078),(1539,103366241173637),(1540,284377893859581743626061815833913518716677039432286214),(1541,8560113505701406646407),(1542,1130538760830238870),(1543,11806425149670160670752),(1544,1657386792460812336),(1545,1396149973036482579),(1546,1396149973036507155),(1547,1153060607593251003),(1548,125358017388709),(1549,115461677146725808306569278),(1550,11363716799951167463460),(1551,108202698242201285109932073),(1552,108202698242202934377373737),(1553,14429888669),(1554,210014103412795),(1555,120960373399685),(1556,1108007568822427783),(1557,981897982156210240),(1558,1720545485649223727),(1559,11437229051169969717255),(1560,1720442134173540383),(1561,1657386792460812368),(1562,118207768846472),(1563,11437260579116744433689),(1564,13135216812939207835715),(1565,1711506404651393084),(1566,1711436585461653564),(1567,68916889231285583149793437),(1568,1711436585663029340),(1569,968387732626989206),(1570,14020088509750529458235),(1571,14020088509750529450013),(1572,1711436585461653596),(1573,1031424932129874068),(1574,210014908588079),(1575,999917328669024391),(1576,103366375415956),(1577,13134604256868827963428),(1578,113945095885355380191453225),(1579,11437229051170506792998),(1580,266401423530833523479219857332663364526229284976967724),(1581,13208337187768711176199),(1582,13208337187768912715823),(1583,107598678076773038438522948),(1584,1139516820879220900),(1585,107598678058756989990314020),(1586,25636462686),(1587,210013029646395),(1588,210013029670971),(1589,120960709066900),(1590,1441220604597854240),(1591,89464347758918367367462917),(1592,968378385771700374),(1593,122060220710935),(1594,74356870862035935812698271),(1595,118207567093831),(1596,118203875909655),(1597,13134604256868827963460),(1598,210014103388219),(1599,968373436022988947),(1600,2271899778577775274351287710793772),(1601,15053047628335000698926),(1602,74357830281905344559374511),(1603,981902380337037398),(1604,1724914395572043808),(1605,106115154485405),(1606,122060219670551),(1607,125358419640452),(1608,252559716987521837668862312452),(1609,9445872508951535780027),(1610,609133602644441514852582883474),(1611,8634103167071704154309),(1612,8634103167071972606100),(1613,2941239),(1614,99515802632220),(1615,74357719601440899416244374),(1616,9076870067985376010409),(1617,5132058759699407531524040141357188),(1618,609136625549358428175966994566),(1619,115461875736723),(1620,138555311235258),(1621,8523395679379461947524),(1622,66498484090639526938181777),(1623,131957436063918),(1624,107599010100150317097787465),(1625,14765162643),(1626,130307430326404),(1627,12027664488512367419431),(1628,11437445232199360462895),(1629,8412679160296561352741),(1630,114852565098911132446892085),(1631,131407277514886),(1632,70729909007817702531940503),(1633,727939573918184966781059522583),(1634,515044718053547161499015979150),(1635,846776247694631065),(1636,419247151880939454853230208444748456411142),(1637,140754468610253),(1638,609124534630761649470730125462),(1639,16980148372),(1640,9445872513900143747292),(1641,1153054010657472657),(1642,67103094659984316997820566),(1643,9076834030390988685449),(1644,1044961022799061125),(1645,9076622340863711936647),(1646,107603142224867673034735684),(1647,9076798001593969991833),(1648,76473450475217251263070368),(1649,549495783079452719),(1650,122060220588179),(1651,126458804101254),(1652,9076834030390988685446),(1653,87421443252359),(1654,3103575140716210270308439706452000),(1655,14094447471785480273960),(1656,968361891083649159),(1657,1153060608667254963),(1658,846776246016852101),(1659,9076834034239615418574),(1660,87971199090823),(1661,8560320682280187363476),(1662,1153042464846127257),(1663,8412530547011919970436),(1664,8892375604550803300525),(1665,1080956276592681000),(1666,1062977070912282788),(1667,5903665252851260727429),(1668,135254360244374),(1669,106113140850821),(1671,14765711556),(1672,140754468831420),(1673,197370525368382),(1674,589330189420618157237992784041),(1675,107598678099293235598630948),(1676,8191322730618124664967),(1677,3088695),(1678,1396151622304153622),(1679,111225344864159681416273961),(1680,14765670533),(1681,887312492832915590),(1682,8117513254468970586246),(1683,11806208971389683367967),(1684,27918237800),(1685,118211392774279),(1686,32039965719552235623956508),(1687,1441187618913443888),(1688,120960373203077),(1689,4280131071041755430980),(1690,8191075032088930598975),(1691,9335137990867785351313),(1692,1396198901773951026),(1693,77380144848956864486310063),(1694,1153060608667254980),(1695,1031427680908943508),(1696,122060555944017),(1697,67103316016394208050987140),(1698,5645383802672395051063),(1699,131957436039345),(1700,8412539555860442194052),(1701,1139548159443738805),(1702,103366241026201),(1703,869282149525799060),(1705,9445872513898734166173),(1706,13909394532861196697679),(1707,1139548160517439645),(1708,25233784933),(1709,49186425787276915460773513363131277320),(1710,1108003719927685270),(1711,11437260579116945760281),(1713,14094540948),(1714,72845455238512378637287560),(1715,4280113035199211888657),(1716,19647332235249081641074710),(1717,11806208975237504303121),(1718,1108007568822427798),(1719,14130701413602044952646),(1720,122060220588185),(1721,14094540996),(1722,1396146124611641369),(1723,13758922900),(1724,1108007568553951367),(1725,1153054010657415313),(1726,864795044384989340),(1727,74357461301979076927676551),(1728,17613609726801645310645872814238875652),(1729,1139543212782297220),(1730,8560329682331811217544),(1731,11363757332347545362452),(1732,11363865449525263376434),(1733,8560081976655523029127),(1734,93091568047714663261249556),(1735,1139543212245614780),(1736,139102315061401),(1737,139102650605721),(1738,93091900318791571029073940),(1739,7932955736241568268438),(1740,1108001519562055830),(1741,140754468438164),(1742,35062685984354692638171165),(1743,16980263108),(1744,1040432131183288470),(1745,99517749035161),(1746,8560329705974398263431),(1747,1040435979809603750),(1748,11806425149670295044137),(1749,13503521126143398363185),(1750,1031423832416788613),(1751,671093523109830709),(1752,7261830578286269596025549368918022),(1753,1040457421293019305),(1754,1396180210076278806),(1755,981897982155882520),(1756,4503234731599910820776388678795406),(1757,131956831232073),(1758,114852565098911131373051949),(1759,999917328065290393),(1760,19647258425752038611853334),(1761,87421443276936),(1762,9076766473646994022553),(1763,990907379897245829),(1764,1720443784716410942),(1766,99517749076101),(1767,87971199082632),(1768,9076870068535266394247),(1769,37783211975992361860980765),(1770,2150170654704944627616125928456236),(1771,4280113035200017195037),(1772,1071983720276615337),(1773,100617462030469),(1774,11806208975238779363357),(1775,16980304020),(1776,7932924198398115102855),(1777,16980303893),(1778,74357608731798882516779140),(1779,139102650802329),(1780,4990047236500344315675665480597638),(1781,20871807080),(1782,206715971575849),(1783,116010624778388),(1784,100616052613267),(1785,14020088509751603486811),(1786,117661570228361),(1787,9445602264933595340953),(1788,14020088509751603191861),(1789,9076766458802244731033),(1790,1139548159443050557),(1791,170982246301758),(1792,1720497661390233703),(1793,1153027620231053465),(1794,135254359924889),(1795,127008022716569),(1796,138003474841748),(1797,63473172402018691619650015179443634207),(1798,4280113025852893331464),(1799,4280113033550414364694),(1800,1441187618913255455),(1801,1058446528014901380),(1802,8781695141208259084471),(1803,1925207),(1804,869295345141858454),(1805,761196308224704645),(1806,135254359924886),(1807,16980467905),(1808,87971198992517),(1809,7896134314484615553175),(1810,9076834034239615385734),(1811,1711489362825216060),(1812,16980467824),(1813,118208238657683),(1815,89464348038150891925479432),(1818,16980304068),(1819,16980304005),(1820,1441187618107940889),(1821,1153060608667254845),(1822,2150158270771006118243477641109550),(1823,117661570228375),(1824,855784545655709849),(1825,107598678058756990325727277),(1826,1720443784716410974),(1828,4612208498113550016606),(1829,15771443303),(1830,262474118076930293647676858374),(1832,2292187139941657729138747207114758),(1833,1819512527936544812),(1834,9445602261084499345567),(1836,11806208975238779346961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690538,get4 s2690538 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690538 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37940658a35082d 0x2e240ac88ef0fde 0xa7c14d80a702ba 0x282c09986ff131a) (w 0x39443a140cb9c52 0xe5c1d386128537 0x258c322864b06da 0x34ba053c0a700aa)) (q (w 0x29c4a583010eca 0x2634380885d0faa 0x258c06589790de6 0xe5c6d740a780aa) (w 0x27140538e288197 0x282a053c9e11c2e 0xcc28e436d81da 0xdb61b687ee8797))) (q (q (w 0x282c70b8b3d1389 0x1c043828851141a 0x263402a89630de6 0x614696443d814e) (w 0x1cfc21384cf0a86 0x25e41f68a3d1102 0x1c8455684af087a 0x283405387050752)) (q (w 0x214c42887d513ea 0x18ec4c6870110ba 0x1544b186f31346 0x564139836c814f) (w 0x10f650583711712 0x384c250c10110c9 0x255c2af89cf087a 0xe5c1ef89dd0e46)))) (q (q (q (w 0x6c413884410e96 0x7ac088829f052a 0x283442989f50e0a 0x387c4f0870110a2) (w 0x282c02a89630de6 0x564477836c8363 0x2714099815d1712 0x6c650581eb0362)) (q (w 0x4b41b383ff11f9 0x350a138ca0b0212 0x1d2c0ab84ff00ea 0x3642d885af1a32) (w 0x24b439188810abe 0x7ac379849d092e 0x1bec59642959416 0x5640748412853f))) (q (q (w 0x9c414a83b511ba 0xcb470b89c507ae 0x27d450681b112f2 0x217442988510f8a) (w 0x387c4f087050e02 0x258c37980a703d6 0x66a02aca0b00aa 0x13f436040a78072)) (q (w 0x18a430f8a388363 0x9c602a89b90c0e 0xa5602a86291371 0x27721b6ce4b00a9) (w 0x191c4dc8625154a 0x15430381110c8a 0x1d940df8e1087af 0x381c27e88fd112e))))) (q (q (q (q (w 0x18943e789dd0d7e 0x1bec12b89b913e6 0x19143238e17138a 0xdb44eb8a0b0222) (w 0x15430382951296 0xf5c4c6827112c6 0x44617f884e80ab 0x2d2412bc6cd0bd9)) (q (w 0xb542f642718cfa 0x9841a54295859a 0x1f143b3842515ae 0x2c3bb436d8faa) (w 0xfb43dd43d795aa 0x16ec3dc82688827 0x77c262443d8412 0x12763a28a64892f))) (q (q (w 0x28c2256c5471091 0x1c82262c4cb099a 0x1ac13644cd8cb6 0xf243a48b468a8f) (w 0x1ccc381873c8c27 0x19161f6873e8c77 0x191e10483a70691 0x19261d2820d0691)) (q (w 0x3042266c3ad0999 0x8c43bc464b8602 0x1545de476588e6 0x1fbe12a86008f73) (w 0x101420481fd0541 0x20e602a837506ee 0xd22011c02318dd 0x30c244bc205074a)))) (q (q (q (w 0xaa413648bb8e1a 0x23f6341874291bb 0x27da496c3f718cd 0x252e104832d040a) (w 0x30720f9c1f31091 0x2dc44349638742 0x26360eb88c092f3 0x268e10283b10691)) (q (w 0x17c24d6c32f1091 0x71444149b9846a 0x273e3a28964938b 0x7ce39b867d03e5) (w 0x176239bc2ad04d9 0x18b42ec49d78dc2 0x278608a8c1293bb 0xa824eec5bf13b9))) (q (q (w 0x15454d42a180aa 0x101e02a840693ef 0x2b62426c0551099 0x15457a4a0b80aa) (w 0xf0e02a83c29473 0xeea532c055160d 0x1545b943bb80aa 0x2a9602a8b7a9537)) (q (w 0x29ba56ac0551759 0x1545c54a6f80aa 0x2bd602a8bca95b3 0xf02583c055179d) (w 0x1545d943c180aa 0x2d1602a8b44967b 0x299a009c0550025 0x1545c94a6780aa)))))) (q (q (q (q (q (w 0xad602a82b4968f 0x625aec05516b9 0x15400e401980aa 0x2d8602a8c98803b) (w 0xefa5b9c055192d 0x15418843bf80aa 0x2de602a8cc08623 0x2b9a5bdc05519c1)) (q (w 0x1544184ae780aa 0x291602a8a449063 0x34525c3c0551735 0x1545804b8b80aa) (w 0x2c06199884880ab 0x2c025c9c123101d 0x76c44f4b018e12 0x1d2c56a4b9b83d6))) (q (q (w 0x2ece1768440975b 0x1a9a5dec0131075 0x1e6c5334bcb8602 0x744074a678792) (w 0x20261468808979f 0x30a600c31d1ca9 0x7b466940c382c6 0x8743198cfa82c7)) (q (w 0x7940ed88c09823 0x2ef600c8bbc9827 0x199c2ed4c1d803a 0x1fda618c6330432) (w 0x29123fbc013003a 0x319e2248445080a 0xef45838a4517fd 0x16ec2e74bff98ce)))) (q (q (q (w 0x28c6dc81b298df 0x1b441a540a38252 0x4c00c8bce992f 0x33241528424979f) (w 0xe943d44c998696 0xebc4634cc18732 0x325e64b872299a7 0x33860ff81fb06b5)) (q (w 0x33ee0f484fd1ac9 0x1ccc04280870ce9 0x7844c640858336 0x343603c815e931b) (w 0x297a68ac64f0ba9 0xc541504a5f825e 0x5b41504d51861a 0x7440f288ec82db))) (q (q (w 0x7ac0f088cc9ac3 0x104420782a09acb 0x1ccc260808c881f 0x1b9410a849d010a) (w 0x331c69f819b06be 0x2161ea80f513ce 0x4c00e8019003d 0x130615b8734893b)) (q (w 0xd2a061c3310185 0x36824f3c3a5041a 0x7a443e4cc78682 0x643fb4db983c2) (w 0x372e20282a08fef 0x26026f2c3391b41 0x8fa709cda10dd2 0x19342e74e17859a))))) (q (q (q (q (w 0x38a6062883a9c3f 0x38b60fd8c611269 0x37dc2248313080d 0xef45228af49bef) (w 0x37de3a48df7079a 0x8aa6e5c4091b95 0x38c613d82830c66 0x3282719c6830e7d)) (q (w 0x328637e8db316c6 0xd2a6fbc1d71bed 0x36ac2124e47855a 0x1d2c5734dab8e7e) (w 0x1d2c3a2899095cf 0x393e62684249c97 0x384a728c6830d45 0x198c4eb4e138c62))) (q (q (w 0xeea4ebccd10c66 0x2a6e6338a9b0616 0x4ac633c1d702b1 0x301660286009cab) (w 0x2cf272bcb630bf9 0x211619c88451072 0x132619c84c914c9 0x2c2a72dcdf50505)) (q (w 0x1a3c2fe4e5d8432 0x398627e85b69cbf 0x3342348c6910d81 0x19f45bb4e638e8a) (w 0x198c31985da96ef 0x399e09188149ccb 0x39a603981291429 0x39ae03b8073101d)))) (q (q (q (w 0x12dc2db888b0b59 0x26743968491092a 0x1cfc33d85fc9117 0x71e0e3888e9cdb) (w 0xa82737cc4d1ca1 0xd641af833b042a 0x1cbe32a872e9ce3 0x39ce2b5857b0039)) (q (w 0x1cfa73ac305110d 0x1f146da4e7785a2 0x2a6e0f28a9a9cf3 0x15ae2b58e731779) (w 0x2ef62b485791839 0x27e426d8d511cb5 0x92c6d08e13067e 0x393e1f88e4e9c27))) (q (q (w 0x2e4a728c2f71ca1 0x14845a44b938252 0x1f543b38c989cb7 0x399e0948e669ce7) (w 0x115a689cd131781 0x20b432f4b5f96be 0x1e1e3c387a8905b 0x16da73dc4db1be9)) (q (w 0x4941bb4e7d89f2 0x494097884a9cff 0x7ec0fe827c9d03 0x328417383709d07) (w 0x84a742c24b1bb2 0x3a1e1a6834f074a 0x29aa17ac2f514ed 0x397c1504a7787e6))))))) (q (q (q (q (q (q (w 0x103c1bd86e9067e 0x39944984e898dfa 0x81c4a54e6583f6 0xad616d82b49297) (w 0x10fe1b98757087d 0x217a4d1c9a31225 0x180242fc3491502 0x2f844a04a8180b2)) (q (w 0xa0c0a98e129d17 0xa0a746ce830496 0x22d253fca7f148a 0x189c45e4e8f8c42) (w 0x189c4ec4e91914a 0x15453f4e93928e 0x207c506827094ff 0x75409582d884e3))) (q (q (w 0x634040807e9d2b 0x20616e8b6880ff 0x372a0c6ce570c01 0x6442542dd9186) (w 0xc42461c01d0026 0xe146d34c939926 0xa821c3cd51070e 0x321439a8e578cd6)) (q (w 0x3a5e39886e10e22 0xa8264fc6fd193d 0x183c6374395872a 0x3a6651f8a9298df) (w 0x3a6e1f68aa3084e 0x341274ec12b02ad 0x4ac0ae4d058c5a 0x3a863ad8cc09d3f)))) (q (q (q (w 0x1ccc338840f0729 0x19bc2c2872c872b 0x12de25b899c8b0b 0x1cb2751c38507b1) (w 0x1c0c52c44b7896e 0x19c42608b0a94b3 0x19c60f08bcc8983 0xd2a585c2f71981)) (q (w 0x3a645774cc1840a 0x3a96032826a9d33 0xcb41f68a2d0699 0x3aa623e86009d4f) (w 0x399a6d6c3391b59 0x183c4714e678256 0x233e3a288ce91c7 0x192a56fc6ef15bd))) (q (q (w 0x744599464b8c4e 0x33ee03c8cfa9667 0x1e0a732c2011cc9 0x1bf464247838de6) (w 0x36f637b8dbc990b 0x2dd26f6c6ef1bd9 0x18647174b758c22 0x2cbe37b8b2e9c5f)) (q (w 0x279a595c6f11655 0x1bd468a49e78df2 0x2b9e0f28ae69a2b 0x30a042c1e10109) (w 0x1bdc65e40c381be 0x39c63cd8e70997b 0x1c9a505cce11415 0xd8445647278dee))))) (q (q (q (q (w 0x1ade2cd86b6915b 0x1cba051c0150145 0x18f4293472f8c7a 0x2cf66708b3c8a4f) (w 0xb225a0c6f31681 0x18c470942c98472 0x113e22787649c27 0x302204ac1b90129)) (q (w 0x1bac28b47658dee 0xf54081858306b2 0x2162be808487ab 0xe52051c49b0145) (w 0x6dc5e643958786 0x1cd43888e568787 0x163c53b4bcd8e62 0x1c3c2b4888a9813))) (q (q (w 0x1b64372837a9caf 0x384c26d8e3e9d57 0x1a8a709cdd91b66 0x326c2f74e3f855e) (w 0x81c1a74c9b86ca 0x3a6674c84269d5b 0x299a2d9c4f50b65 0x95c4fd4a6783d6)) (q (w 0x39c61e08e7093f7 0x251a757c9051281 0x228645089450c16 0x2532747ce8f1149) (w 0x2512758c6110c32 0x25164828eaf0c3e 0x340e5f08d031d15 0x3a2e2b485970b61)))) (q (q (q (w 0x16fc68282b71571 0x2d9e2c38b669d5f 0x3ace45a860b116d 0x305e1e08c170541) (w 0x3ad630f860b1369 0x3ad44d986171395 0x16a46fa8b8a9d6b 0x32822d4c2990d1e)) (q (w 0xe646644b8b85ce 0x4244cd428b8516 0x26ec30889b49beb 0x29c440c885e9d6f) (w 0x29c455d485f8412 0x10e02182409577 0x363a75cc70f0e59 0x3aee31686631d5e))) (q (q (w 0x29b275ec4f50b5d 0x1b0a536c0ef0a16 0xec28e4ebf8d1e 0x98e13183489d83) (w 0x3b0e0ff81fd06ed 0x1ed61a683e10f69 0x10aa762c2510541 0x66a585c4271616)) (q (w 0x177a041c0830202 0x1122763c66f08c6 0x22c215ac445056a 0x13443024ec98a72) (w 0x1bf46f44caf995e 0x87c58c4de98496 0x115c4c04ecb8b7e 0x2e2c6ec498188b6)))))) (q (q (q (q (q (w 0x117c27584b09717 0xec43d4445f8ca2 0x12cc23444b1873e 0x3b3e1f98e989d9b) (w 0x2c7a768c32f0699 0xa942164b1f81de 0x3a9a769c3a50692 0xa6a753c3a505fa)) (q (w 0x2b8408e852318d2 0x3b2214dc3ed1336 0x332c6db4ed58a76 0x2e6c7458a2b0b6e) (w 0x2b82745c575113e 0x11a2661c99b1986 0x12cc26884ff170e 0x1b843818e6c9daf))) (q (q (w 0x18943504e6d8db2 0x34de0f18d369db3 0x128c00c801d08a9 0x3b7623384631db7) (w 0x2dcc00e84590a35 0x3b7e25180190026 0xad2770c45d115d 0x8140034ee383ca)) (q (w 0x1d2477140078412 0x142476e4ee3879e 0x33419680069dcb 0xbdc648400786c2) (w 0x34bc570811d0602 0x3b9e3e287d51336 0x330e3d287931985 0x7c43a7877301cd)))) (q (q (q (w 0xff41178ad681cf 0xcc74e89fe8e9f 0x49466347738072 0x1cb419f8b1293ff) (w 0x2c4e755837b0e62 0x1d2450a8b4d07b1 0x32d444580730e66 0x36446cf8b8b08aa)) (q (w 0xdc4372833f1a42 0x1bf47618da11522 0xf664ff824b0aea 0x1e0a4d2cb4d1349) (w 0x331e40a801f074e 0xad204dc09b0165 0xac77340b38e92 0xcb437987830696))) (q (q (w 0x1f144cd81150ece 0xad608e8c2e822b 0xd9c3a0852503e5 0x1d6c1fb870d18fa) (w 0xcb415a8a0d1296 0x64009898083e7 0x28ac2de84f90946 0x18c43a285750b6e)) (q (w 0xe1c746452593fe 0x18c412585251d2e 0xe1e37e87450aea 0x128c22c84551b3d) (w 0x13e400c8013003a 0x15d42db8a2b0b7a 0x36460145258e8a 0xd224c0c85f115e))))) (q (q (q (q (w 0x320a59ac8af166a 0x3943ad4c038f56 0x11a46cf4c2f81be 0x368602089129907) (w 0x2b1a258cc2f0961 0x18b47574a2d945a 0x1b743758372985f 0x3a5e06c885e9d1b)) (q (w 0xd5a74ec31d0885 0xa4c20d4357842a 0xe9c4654eab851e 0x41c28d4eaf92d2) (w 0x74009801908b2 0x3b0e3378edd0946 0x3b726a9c5831aa5 0x275e66889d70e1e))) (q (q (w 0x1f5a773c1eb0a49 0x193428d8ee988ba 0x387c5cf4eeb8dc6 0x260456386e30daa) (w 0x260610488190aea 0xe5c6888eeb0e61 0x15d442f80d91302 0x1b8c28a49819032)) (q (w 0x214c3b389809c3f 0xc443484eeb90ba 0x2602776c3bd160e 0x14924c0c6f914e2) (w 0x299c7644eef83d2 0xfc6d14a678a76 0x3f419c8d49199e 0x19a460c835a9a93)))) (q (q (q (w 0x2dfc5038ccf0dd6 0x2c1c5e64c198aea 0x354469d82a0979b 0x198c37087111cba) (w 0x3843c14d3b8c66 0x281c3348ede9de3 0x15d407e8ef38b7a 0x3bde29c89829deb)) (q (w 0x333c3758dcd08d1 0x37362ba8a1b01fa 0x320e2ba8d211905 0x145277ccd3b13ad) (w 0x332c251801908aa 0x395c37180fb01da 0x7ac44589a10b6e 0x1c404d488b8aea))) (q (q (w 0x7ac515409b893e 0x94c23e86049343 0x36ec75b42538d26 0x36ee062810688fb) (w 0x222e2ba89a11115 0xf241ab86751a21 0xd5e2ba899d0dca 0x362233ac83109fd)) (q (w 0x1b963988517072e 0x1b024cec6e31905 0x332c4ce4d898d2e 0x34f225bc575096e) (w 0x34f62ba8edd1d86 0x6472bc4a308b1 0x29b425086e30b0a 0x15d476e8d3d1b3e)))))))) (q (q (q (q (q (q (q (w 0x2dee0f58b7a8b0b 0x10f269ec919182d 0x824629879f046a 0x3ade177842a887b) (w 0xa2204fc09f1989 0x31be3788c6f04c2 0x331275bc3f11d6d 0x99a761c0b5057a)) (q (w 0x19f463740438086 0x207c429881916ea 0x31be42c83d110a2 0x9c270fce1f0e61) (w 0x1e6c4844271846a 0x6240c283488f37 0x55603881549df7 0xb062c182c11aad))) (q (q (w 0x285a105c20b04cd 0x10b2239c67f08e6 0x1a2a33fc3ab05f2 0x1b3c4f6873d05aa) (w 0x27b603a884a8e7b 0x355e0c481851101 0x330e3a182d11985 0x1daa0b9c74702e5)) (q (w 0x37c4404efd87c6 0x25641ea88d29dff 0xb743a38e9c9e03 0x87463042dd8792) (w 0x25ec312896e9d3b 0x22dc30888bc9e07 0x261c30f89829e0b 0x3c2630f88d69e0f)))) (q (q (q (w 0x4c00c845b0bb1 0x332c26a801d1dba 0x1d1c0b986bd0b7a 0x3afa0b9c663063a) (w 0x256226acd3d061a 0x261a75fc95f0c2e 0x261a785c98f0c36 0x3b9c53c893b1dd6)) (q (w 0x229a786c7450a4a 0x3c3445288b51dd6 0x3bae3a28bf90e02 0x22aa786cee71ded) (w 0x1d147758f0d14ce 0x1c02533c8a10a76 0x26d44b786f1064a 0x299c29c89411366))) (q (q (w 0x1bc453148a19142 0x8b474d897311d6 0x1ac42d184e105d6 0x142420a83970d52) (w 0x286c0eb8d9b140e 0x161c0db851f01fa 0x15d43a28d3d083a 0x105629c895885d7)) (q (w 0x15d450380d91102 0x198c3a28d11072e 0x1aa629c896e89c3 0x1386450890309c2) (w 0x1384358ca1b1da9 0x198c2ba8b9f0dc6 0x54466644e19142 0x281c6be86d90e22))))) (q (q (q (q (w 0x198c6c78e6319e6 0x78477581d71143 0x15d40a38ee70a4a 0x13844818ed50e8a) (w 0x30642eb8a0694cf 0x15d407e8da3199e 0x281e76a83390e8a 0x2502533c4e114ce)) (q (w 0x26044494c198a72 0x11a24c0c745110e 0x366c70f866901f6 0xbfc44183971a22) (w 0x1c044298c191302 0x6dc3a2857517f2 0x784450852503d2 0x1d142ba852503ae))) (q (q (w 0x240c2708ed5083a 0x13862708a0714ce 0x22867088a59167d 0x1a84461864d1d71) (w 0x21642738ccb07a2 0x7ac4d087010b6e 0x2564458867d0de6 0x15d468185391376)) (q (w 0x26d2350cef70a76 0x138435089818a72 0x1a843a48ef68d43 0x352c37186b08d43) (w 0x1a8677b86a10aea 0x17b42e88c25089d 0x283432986510c12 0x1c044288c6f103e)))) (q (q (q (w 0x26cc37885bb0cfa 0x14e44a089bb136e 0x113e35084e11a06 0x3b742ec86e71b3d) (w 0x75c2d7859d0b2e 0x347c479864d09ce 0x28341e88c0916ea 0xc042ba885110b2)) (q (w 0x396c2f546518cfa 0x1b1c33e881f141a 0x6dc67c46b18d92 0x19343998397085a) (w 0x1ac43e7883f16ea 0x1b8c28584671096 0x25645238a1b199e 0x15d432887010de6))) (q (q (w 0x250476a89bb0602 0x18dc681844f0a72 0x113e4c086a109c2 0x3b52270c7491115) (w 0x138477b46519e1a 0x3b54328851f09c3 0x25bc137897a8ca3 0x1ac61d38ddc8d43)) (q (w 0x9be47f826f11e5 0x22843808e7910f1 0x46c58487cf10a2 0x75c1f688f30b1e) (w 0x15d43a28525036e 0x29ac4dd483f8a72 0x1f14506899b0a46 0x1bcc380885d10a2)))))) (q (q (q (q (q (w 0x2c22445c3ed0a72 0x29aa08dc58f0236 0x26ec290c6090a42 0x281e428881f141a) (w 0xfb429c86f10e02 0x14e4328883f1366 0x2966082882a907f 0x228241fc83f1da9)) (q (w 0x14940db87450aea 0x2144506885d0faa 0x23cc4d986f10e02 0x194429281d70a72) (w 0x183442548a19daa 0x2e240ac822d01da 0x75c0958e4114be 0xf841f9826f0d42))) (q (q (w 0x1bc43808851103e 0x1c0429c8a0684df 0x26ca137c6f104de 0x9be137860d8a72) (w 0x8f429382fd16e9 0x11cc5e085d108ea 0x207c50683d10c12 0xf9c33e885110b2)) (q (w 0x7c412f870107e2 0xbf637888bd1172 0x2ea440f8a0d0a41 0x22d445e86f105fa) (w 0x113c41f88a104de 0x9be29d8eb50ca2 0x39942ba8ef91cc5 0x23ca17ec7450d32)))) (q (q (q (w 0x14e44c1891b1bee 0x11d61ff844f08e7 0x11d445587491d15 0x7ac5ff447587fe) (w 0x260c4b7891b0e92 0x3b5422785218a72 0x269c239447588ea 0x1bcc380885d0f8a)) (q (w 0x3a2a239c44f0a42 0x1d245068a6b0b1e 0x11cc45588bd1752 0x9bc22782fd08ea) (w 0x1cc42544738de6 0x4ac07680fb142a 0x25bc60488f31caa 0x283429c888b1376))) (q (q (w 0x1bcc239870110a2 0x3b54227826f05fa 0x11d617e847c88e7 0x291c10e8def1435) (w 0x11cc29c852192b2 0x113c137857508ea 0xa2a137c53b1daa 0x9bc4c0428b865e)) (q (w 0x113e181854684df 0x1f1449f8ad3150d 0x1382239c70110ba 0x3b540a3851f1dd6) (w 0x22bc6fe87d688eb 0x2dfc66786e308ba 0x234a270c8190aea 0x138406c80f70c8e))))) (q (q (q (q (w 0x13864a089b312b2 0x13822a3c3f10849 0x214c3b384750a72 0x3b545fc870110ba) (w 0x148c6348cc288eb 0x266c57083ed13ce 0x26cc4db8959065a 0x97c13785e30a72)) (q (w 0x21443e28767141a 0x11d45fc870110ba 0x78446944e18ca2 0x3ec1f9815f0d62) (w 0x3a043ea88f300ee 0x1c041ec885d0256 0x246c4ac896f070e 0x3b545fc851f0a72))) (q (q (w 0x1384328847504de 0x1b8c6a58ef6870f 0x11d61c385751436 0x3426c82eb1949) (w 0x13cc65a85ad0022 0x1d142928ef5173e 0x3f46678d4904de 0x286c37386e30dba)) (q (w 0xbae23a83870aea 0x138629c858f11e5 0x6dc0eb822d1d36 0x136c1cb85af0bfa) (w 0x3b7c1ae8ed709b2 0x34232803f194a 0x1b9c37586dd01fa 0x148e31c8a1b0a12)))) (q (q (q (w 0xc043808a851a5d 0x25044d989bb0de2 0x32d439983970a72 0x333c6a4826f0a46) (w 0x15d450d86e301fa 0x1aa41758475070e 0xbae76a83871a92 0x34f223ac4751da9)) (q (w 0xb0214cc29d0532 0x13cc2d442c18dc6 0x37344518d3d09aa 0x24643188b9f0cd2) (w 0x305a26ac7450aea 0x1b8c72f8a1b1146 0x18c426a86d90dc2 0x15d448c829900aa))) (q (q (w 0x75c47940558e8a 0x1194249847319f2 0x3f46e686f1199e 0x1c6c4d9891b1e02) (w 0xe1c1a385391daa 0x21b214cc47505d6 0x163c18284ef0cf6 0x23ac444860507e6)) (q (w 0x7a44b7897b00b6 0x33e466d815b03ae 0x1194249824700e6 0x39c436e86eb0dce) (w 0x373438d8ccf19c2 0x9bc76a85751436 0x228423a82eb070e 0x3f476a42998532))))))) (q (q (q (q (q (q (w 0x16b214cc3870532 0x1a3427985fb09b2 0x2dfc77986dd0dce 0x3a62175c7450aea) (w 0x163c1f98539151a 0x2f2417580d91dee 0x14940db81e103ae 0x3b545fc8bfb1dce)) (q (w 0xa644cf860704de 0x267c137851f00aa 0x246a02ac299128a 0x15214cc9230c3e) (w 0x2f407340558a76 0x1ccc2eb835c85d7 0x11ce23385de870f 0x94e22a82530781))) (q (q (w 0x79a239c22508e5 0xef45498b5d07c2 0x1c3c28487310dca 0x161c66588c309fe) (w 0x7ac0d389a10b6e 0x79e48d85750e92 0x55c375805f1ab5 0x3684425447596fe)) (q (w 0x36407680fb112e 0x1bf4479812b08ea 0x6dc1f083f107e6 0x454216842512de) (w 0x26dc29d81f10bc6 0x260c180879f0faa 0x28340f389411376 0x1c0442e876710a2)))) (q (q (q (w 0x3aec4ac86f31a06 0x3b5402a826f0aea 0x33e422c44758a72 0x784250851714da) (w 0x11d41d388d301ee 0x1d9c50681e71306 0x1bcc380885d10a2 0x9bc75d89591a06)) (q (w 0x246c76a857500aa 0x94c1c341e78a72 0x14246678edd08ce 0x1b7437186eb0a16) (w 0x246c0f38a1b01fa 0x1542df85391daa 0x29fa0f3c57504de 0x332c27f83bd00f2))) (q (q (w 0x7ac4d085b70166 0x3aa2059c5750e92 0x142422c8edd049a 0x2dfc66786dd0a16) (w 0x94e3178ecb0b7e 0x1e0c43c8a290535 0x45637981151d4e 0x4544b78e8107b1)) (q (w 0x36407b88d3074e 0x26ec059898304a6 0x14e44db891b0a42 0x147c76a814703e2) (w 0xbf412f85750bc6 0x16fc3178e5d1d96 0x2ce0f3826f00aa 0x3b5407e8ce104a5))))) (q (q (q (q (w 0x9bc02a81e70166 0xc243ac87ae80ab 0x33e4019884a8167 0xe641a5411582be) (w 0x32443c8820f0ed6 0x4744f386f9047e 0x1d9c56b89e106ce 0x287208ec32d0f8a)) (q (w 0x1741b841e78752 0x83e42a870080bb 0x14b211fc105176d 0x32f44c542538a0e) (w 0x23bc3f9426f92c2 0x17b430b89b68537 0x1d0a184c6410c7e 0xdc419483e10b0e))) (q (q (w 0x2e2414d815c870f 0x18a44db429b8266 0x31944398a830e02 0x1bcc28385310b0e) (w 0x11d635888da87b3 0xf6609986ff07b1 0xe3463f8cf50fe5 0x24bc14d438d870a)) (q (w 0x1adc0f5841689ab 0x275412a838d09aa 0x1cfc43988210612 0xde41bb83e1045a) (w 0x190c49583391776 0xc2609986ff0c7e 0x7843ea84751315 0x23ec1f0887903d6)))) (q (q (q (w 0x1adc1b883870536 0x18fc495824b13fe 0x28fc39f43878266 0x23ec46d83f30d62) (w 0x18fc32181d703c2 0x11d62878cd6871b 0x4cc37f815d0536 0x7ac1c6898a8537)) (q (w 0xf644a483870536 0xa6e4bb830912c2 0xa6c45c853d136d 0x1a345e9429b9386) (w 0xe1e09f8b2c8613 0x79e0de83f303cd 0x39a1c6c22f1b01 0x7c43aa87e90ac2))) (q (q (w 0xf660b2877081cf 0x13562cb85670b5d 0x16ba290c59d1d79 0x176a291c59d19aa) (w 0x99c2f682030b72 0xdea2d4c79d1046 0x1d2c60045d18266 0xe345f783688c13)) (q (w 0x190619680dd01c6 0x19461fe82391a25 0x2a9457a83b90621 0x16f427f46a19762) (w 0x7642d684950936 0x26122dec5690b62 0xe240c746b780aa 0x1c3c2848b7f0aba)))))) (q (q (q (q (q (w 0x16c438787310ad2 0x19d20c7c5bd0ad2 0x16f624a849b16f6 0x1bb2088c1c50221) (w 0x1cd233ac1ff0402 0x63a335c66b079a 0x1b863a4818f8b2a 0x22cc372c53d1361)) (q (w 0x1540f586e10fe7 0x15a42de85b6907f 0x22cc370891f0e92 0x15441f86e10dca) (w 0xdcc36c8b908b7b 0x110c64983270eae 0xf243a482231b96 0x38b44188c610672))) (q (q (w 0x15d430946e18e2e 0x32d468846138dc2 0x4e441c83cd1c6a 0xd0400787490dfe) (w 0x8b470c8bcc879b 0x113c1348109138e 0x217c3bd8799029e 0x70631080e10382)) (q (w 0x15d40358ee311aa 0x250c44889bf1976 0x1d241e6895b1166 0xf36418861300aa) (w 0x141c71b810716fd 0x32ec03581c0889f 0x250c44889bf11aa 0x3b8c227895b1166)))) (q (q (q (w 0x1d2441883cd0aea 0x128a0e0c61300aa 0xf3c0f284b91456 0x247c71a844f0aea) (w 0x7041e6c7490036 0x7062de80550c26 0x16641298ce509ad 0x1bfc2838e370b0a)) (q (w 0x1d242de84d78fe6 0x16f430983cd0382 0xf3426b41c180aa 0x1542de87491d3a) (w 0x1543f944d78382 0xb7425c83568c27 0x1d2438b8e2d0792 0x10c425c801c85bb))) (q (q (w 0x4e467283750b32 0x2a6c5ff844f0682 0x1bfc71a82dd079a 0x16f43a484d70c26) (w 0xa0a0e0c1c100aa 0x1b0216ec90b00f6 0x8dc135435789b6 0x65c01a808c846f)) (q (w 0x7f476240358332 0x38ca046c5bf0c0a 0x215c48f41998802 0x250c31089be8863) (w 0x184e37f8dc489af 0x3a5416c81330b45 0x16dc27f8175160e 0x16f43a485b11456))))) (q (q (q (q (w 0x7044188b7b03d6 0xb6402a843085b3 0x18120e0c5750382 0xb6637d852d0dce) (w 0x10c626880190905 0x7425184551c69 0x128e27d8b870032 0x128c2928ccb09fd)) (q (w 0x33f42d88a2b0b2a 0x128e0f587490aea 0x1cb42d1c6d91819 0x50409c84548b7b) (w 0x1cb61da8ef08dc3 0x1d5e1d6839d16b5 0x9e40ae81ab0651 0x215c1b882db148a))) (q (q (w 0x4cc37f8377067e 0xcfc537891d0357 0x4cc1b886ff06ee 0x6ac03b8d8485b7) (w 0x215c26c848308ae 0xcfc1b88a6f0682 0xb6c09986ff06ee 0x223c09189ec8357)) (q (w 0x57c0ac8cf911e6 0xca62058a2e85b7 0x230c3bdcedd1ae5 0x20c61d98cc08f33) (w 0x20fe36c86e31835 0x21561128ba31631 0x217e22b84590a59 0x212a436c58716d5)))) (q (q (q (w 0x36d4380488b8c52 0x1f3c3e989f31506 0xebc52183589143 0x327a457c347072e) (w 0xa3c128884d05ce 0x1b4211826c91df 0x1c1c397426d85fe 0xea421244238e12)) (q (w 0x23ee10b827a8e13 0x256a304c1db0c11 0xc74741490b80aa 0x8040fe8ba49233) (w 0x7ec0ff8da2923b 0x24be3318d049247 0x39b44a4c5070ce9 0xfb43808851141a))) (q (q (w 0x1bc414c8857102a 0x7ec5b1892f0ff2 0x1bec2fe8601052e 0x4449a80551026) (w 0x7f410080170036 0x17441f6881493cf 0x7fc00d85d187c2 0x7f437d80170022)) (q (w 0x15442aa85ac93db 0x341438a86ab0d5a 0xa6431288110cea 0x212c493829d03f6) (w 0x1c5c00d80170022 0x1c1450c873e8533 0x141c14c86758dde 0x1bec2fe867b13da))))))))) (q (q (q (q (q (q (q (q (w 0x249c4f3820103fa 0x7f400b8c048533 0x14e448f46ab8402 0x212c405829913cf) (w 0xa6600d80170022 0xebc4848a4306b9 0x7ec0ff83970752 0x281e4f3884a93db)) (q (w 0x28be00d80170022 0x162c51fc4af1a59 0x2844556872113ca 0x14c43ea89f5102a) (w 0x133c42e88531ae2 0x19d45b587010b0e 0x245437789ed0e0a 0x44283851f1256))) (q (q (w 0x20fa48ac0170036 0x220450688150266 0x20ec38083a710a2 0x1fe451180d90de2) (w 0x7c763857f1ac6 0x24d46c989491946 0x141c10081fb122a 0x202c00b801b0022)) (q (w 0x174400b801b0022 0x6c40581fd03fe 0x164a100c0170022 0x11e410045d1900a) (w 0x28bc49386fb123a 0x19d2100c2990c0e 0x141c2998a1107e6 0x17cc33d86070022)))) (q (q (q (w 0x149434a48058a3e 0x2dfc29984df02a2 0x24d414b850704a6 0x249c2f9880b100a) (w 0x441008299197e 0x212c4f3801b002e 0x54600b80110036 0x80628e855f0e49)) (q (w 0x6c14bc5391095 0x14ca14cc0170022 0x1bfc0998d7119ce 0x172c10045f38a0e) (w 0x185c48d420188ba 0x36471385168b97 0x1bcc28389ed0f06 0x331c06c8b7e900b))) (q (q (w 0x205440289351b26 0x6c00885070be6 0x214c3b389f5002e 0x1bcc2e5870110ba) (w 0x202c40981510bc6 0x54600b80110036 0xd742ba857707b9 0x54448480fd1446)) (q (w 0xa740fd81ff0522 0x5c008801b1026 0x186462a870082a3 0xa4413b87008523) (w 0x54213bc23507da 0x17420a8c8a30532 0x132c3bc45cb8d0a 0x13740bc81ae900b))))) (q (q (q (q (w 0x6c29484830936 0x6ca0bcc29d002e 0x365400f41af89ba 0x4400d80d901ee) (w 0xffc3dd4529802e 0x1542518812922b 0x228c00b80110036 0x2ccc0bc491d82a2)) (q (w 0x5c24184d1165a 0x28440ea859b0a5e 0x544451801111ca 0x5620bcc51f0bc6) (w 0x1d9c1b385290212 0x185c380885d0f8a 0x5e40f583ff1236 0x1bcc19681511146))) (q (q (w 0x5e6517891d126a 0x5e440a8857140d 0x228c00b80110036 0x14a6491890882f3) (w 0x1e6e48483c90f35 0x7fc0bc8da31211 0xd9a0bcc8a303f6 0x32741ad48e59a8a)) (q (w 0x7fe0fd801703fe 0x17aa48ec3f718f9 0x2b7a495c5ed196e 0x14724a4c85313ea) (w 0x12d42d849e78aee 0x281e29e884a93db 0x28be00b801b0022 0x20aa523ca0702a1)))) (q (q (q (w 0x159c2d84a5f940e 0x389253fc59514cf 0x228a546c49b0b2a 0x193456f49239246) (w 0x248e51789229537 0x246a517c3ff186d 0x2bcc6974aa58c4a 0x2b4e377870507da)) (q (w 0x205419683ff1c1d 0x1bcc5968d710212 0x2bce2838a3511e2 0x28d42c38b4111e1) (w 0x215c40a850715e6 0x128c49389350df6 0x248c41d88a302f2 0x4414c8813154a))) (q (q (w 0x4450380170036 0x4452380170036 0x2a3a14cc0170036 0x1bec40b4923825a) (w 0x2a3e33e8674948f 0x367c4074aa58c22 0x28441ff881495e7 0x23c2584c51f0266)) (q (w 0x1bfc40a83ff1246 0xa6422c84570a66 0x14f44154b099612 0x1ff614c87fc967f) (w 0x2c26584882b0a7a 0x18042fd82e30d29 0x9c630a827096f7 0x11162228a6f0891)))))) (q (q (q (q (q (w 0x205a5c3c61b16d5 0x1a64303861116f6 0xa6424c845708b6 0x2bca523c611148e) (w 0x1bec40b867d0cea 0x2c2414c845908aa 0x2dac5794b7b948e 0x291c22c84550b0e)) (q (w 0x2dec29682991612 0x291e14c845908ae 0x1c02579c5770a29 0x2e846db49499292) (w 0x39bc3bc4b098a76 0x158c2b083a3076e 0x291c29c8c8696f7 0xa6424f84930932))) (q (q (w 0x92c31c47fd8ffa 0x28a31cc6050bf6 0x35e2051c59d03ae 0x16546bc4b918b32) (w 0x1da60df8768974b 0x11e4376855b0039 0xce45db4bb18b7e 0x1d842858392976f)) (q (w 0x131c3408a309783 0x394c47e87a897a7 0x1cbc1db872097ff 0x13f42174c018f56) (w 0x1cdc390442f8e96 0x116a17dc3b705f6 0x14c46bc81271566 0x255a373c6e70db6)))) (q (q (q (w 0x1c1456f8d5516f6 0x283442989f50c9e 0x1cde42c83d110a2 0x2ace092812f1025) (w 0x204a5bdc0fd06b1 0x2b1a602c07300ee 0x2b1e53889f51642 0x2c8653889f5192d)) (q (w 0x207c42c8a250bdd 0x1de23cbc7970f3a 0xe8c1db85610ac6 0xc2623c83088747) (w 0x3b021dbc2351629 0x19942ec479d807e 0x1bdc1d48b28944b 0x1c2618087089813))) (q (q (w 0x303641c833f0541 0x16d42b385730861 0x136476e4c178b62 0x141c65585330a9e) (w 0x137c2974c1b8df6 0x2a046524c6189b6 0x16042b780129503 0x1bec23c8b5098d3)) (q (w 0x141c2b3851696a3 0xa3c54c82b09923 0x14cc02782829533 0x1bec318847f049a) (w 0x324e2b98e7c849b 0xd2264bc5bf12d9 0x329a64fc0e1076a 0x18a40da4ca38a16))))) (q (q (q (q (w 0x6541ed819a836b 0xebc0e2842c832b 0x10b62ca8d6c87b7 0x145a652c59f1db9) (w 0x3dc4f34ca78ade 0x142c078851693cf 0xa9c1528348996f 0xec0648456997f)) (q (w 0x70c0708aee8077 0x133c39f4cc1865a 0x11450680e7147a 0x158c3e7802b01be) (w 0x109c6048aef1ad2 0x1c141968aa31552 0xebc37b83ed1982 0x145c0198bf49547))) (q (q (w 0x15dc4f38cf902be 0x6fc6b54bf583c2 0x330609385329813 0x2562661c5871a85) (w 0x12d460e4cc78c4a 0x35da666c54f09a6 0x2fb45544cd588c6 0x336e3758a3499af)) (q (w 0x22e24a857b0115 0x3882054c2e90151 0xfcc55b42e983d2 0x106e1c2841a956f) (w 0x3982673c5731839 0xbfc3b44cf383d2 0x4c4093883a99eb 0x347e0ea89529a27)))) (q (q (q (w 0x32ac09e813710bd 0x3516006810690bf 0x243a6a4cdbb191d 0x30726a5c7c51042) (w 0x63c5c08bbd1cfa 0x13cc27c8c1c9ab7 0x28cc2b585b09ad3 0x15ae2cd81d11702)) (q (w 0x16c42db85951ad1 0x28cc5c08ce69467 0x31ba519ca330ace 0x159438f4c6f8c9e) (w 0xfe4600cc010e5e 0x1eb42e888010802 0xe1a3d6c705091e 0x26e44a883878dfe))) (q (q (w 0x161c2c884cb11d2 0x8d45d985a89003 0x76c1cb838712a2 0x150c32688e90e46) (w 0x20043d68df30b16 0x21644ad896112aa 0xf8438286ef094e 0x214c4fa86190cea)) (q (w 0x28347228587103e 0x105449b8ded10a2 0x1eb64b287c712be 0x229c400c53d12b1) (w 0x259c6b5c4a319cf 0x1eb620a895b0f5a 0x1d2c51981eb19cd 0x10544ad87ad1adb))))))) (q (q (q (q (q (q (w 0x35a46bc8a8c8f5b 0x161c4a886c30dfe 0x19d45b58b0d0cf6 0x141c4af89370c32) (w 0x169c6148a8c9ae7 0x2d9c51845a79ad2 0x1b0c326867b0e3e 0x254437f85a70d8a)) (q (w 0x229c4748d7307fe 0x1d2c51981eb03b6 0x27d442e87c50e0a 0x1c044288a0d10a6) (w 0x10544ad8d6b12ce 0x24dc30c87ad17f2 0xcfc21f45a792be 0x1ac71789510dfe))) (q (q (w 0x7ac21a8439114e 0x28cc176893712be 0x169c1908311110e 0x1d2c380885d0f3e) (w 0x186420a895b1212 0x1eb45fc895f126e 0x1f2c0e0895080d7 0x2144637881f12ce)) (q (w 0x2fe403589650e02 0x24dc30c87ad12ba 0xa9468b406b92be 0x10d6378865316ea) (w 0xe3221fc47f06a1 0x352c439438d8666 0x1c522d3c73f10f2 0x194e1c986ed0ab6)))) (q (q (q (w 0x28ca20ac41512b5 0x105420e871f94f2 0x10523d6c801114e 0x23246b388e90ad6) (w 0x1c0442e87d507b6 0x1eb44a982ed0dde 0x10a621489e887b7 0x1bb22b5c77b1839)) (q (w 0x31406485310aaa 0x306c06786ec8193 0x32428b85190aa2 0x3262df86fb0a0e) (w 0x2772067c6fb0611 0x155676e83098cca 0x20ec06480cf183a 0x24dc4b28da51d96))) (q (q (w 0x3afc31486250b7e 0x2fec303890912b2 0x1eb666389648ef7 0x2e9428b8d211c51) (w 0x2d442b58567085a 0x3223e5c6fb0a0e 0x344c29940c9801e 0x1bec41d810708fe)) (q (w 0x35b41d789529467 0x2b7c2af85171486 0x1bbc32685070e42 0x1a642e18a130e0a) (w 0x284c377877b041e 0x221a5b3c6990b86 0x1e5c134806d09fa 0x2ae411a82031532))))) (q (q (q (q (w 0x1b9c23589510bb6 0x257c3bd852f1ae2 0x344c5b389370f96 0x3b742ca895908ce) (w 0x9a429e88a684d3 0x10c4297426992b2 0x176c55c82b109a6 0x2d9c6ae8c610db6)) (q (w 0x126c40088a71a26 0x119c3e5850704d2 0x9d461a426988c6 0x2522158c5db0d7e) (w 0xac43268a130dde 0x20ec07685170abe 0x1dec6308c4f09a2 0x9a428386990b86))) (q (q (w 0x119c689852f0dce 0x1acc1ed88868563 0x284c2eb827f063e 0x259a1edc6990b86) (w 0x23a4399831b0dde 0x290c2ae81710712 0x35444a9815b0a26 0x5c648482ed063a)) (q (w 0x290c44383af1cb1 0x15c0b88c91016e 0x14bc2838073104a 0x1dec4b38b6b0b0e) (w 0xfb451e85871a86 0x1f5438b8edd1212 0x1c044288a0d10ba 0x119c689877b0dde)))) (q (q (q (w 0x6ac605417184d2 0x35c445685f3029a 0x259a0a6c5070dfe 0x5344a8817105fa) (w 0x1f2c23382691a26 0x350c5718d8a82e3 0x167c4f588e88357 0x214450681ab0b0e)) (q (w 0x5cc4b386ef0e02 0x24240b88953063a 0x5344a88edd0ef6 0x1f2c23382691a26) (w 0x2b8c03983da829b 0x3b740a685951a86 0x119c689877b1212 0x1664158414d84d2))) (q (q (w 0x138c054414d829a 0x229c71b8d128153 0x2564485853d0a5e 0x337a0b8cccd09a2) (w 0x5c45de41738dfe 0x159c6b487ac82e3 0x159c5a88c1c8357 0x256429c895b0a0e)) (q (w 0x2fb45434269896a 0x1f1c33a42b18dde 0x248c4a888e907fe 0x14e4453895b1ae2) (w 0x35a426889590a7a 0x12d46668567183a 0x9a40d5817112ce 0x6ae1828d6682e3)))))) (q (q (q (q (q (w 0x9a64858d9319cd 0x19f440f8a0d08dd 0x6443648d6e8713 0xfb41c488510e02) (w 0x5cc297895108d6 0x31c227867d1a26 0x18442848595127a 0x348428b82691216)) (q (w 0x2ba2134c50902e2 0x286453543db8dde 0x254c3038a8688df 0xe5c77686bb1192) (w 0x2e640b8857d177a 0x1d0c381867b1cc6 0x198c48483ff0e82 0xbb418d44d392ce))) (q (q (w 0x1aec36088c90c0e 0x19ec73181710afa 0xfcc3a087430e06 0x134c4a881c112a6) (w 0x356a269c9670cc6 0x138e4b3890b03ae 0x14b4289c46b0bd5 0x19122ebc5010da6)) (q (w 0x38ec53146b39402 0x33e31680ce8d77 0x30740db86690d75 0x63c6ad88e912a6) (w 0x273c27184a3177a 0x242c4ae89590c3e 0x138e34c871717f2 0x16c2047c2bd011d)))) (q (q (q (w 0xe420b8c5b502e2 0x4e41bb439188fe 0x6c235dc6ff0682 0x5620d8c3210e96) (w 0x15dc46482b114f2 0x3b45bf851712ce 0x3ec5ea46d39076 0x3b463388e88dcf)) (q (w 0x141c373883b0da6 0x1b4e6b889510ef6 0x141c36986e71a25 0xf2e07d83ca8da7) (w 0x323a3cbc3ff16d5 0x15cc1e5883b01da 0x16642ca856b183a 0x254a369c5070da6))) (q (q (w 0x2fe431a827700d6 0x16644af856b12a2 0xe440c5893706a2 0x4c4039805315da) (w 0x1ae3bd85070da6 0x5a20c5c2b11191 0x2440d481a50a9a 0xeb43d4877f0eb6)) (q (w 0x221c0df83ef13fa 0xcd40c5817d05d2 0x1f143c283670666 0xfac450870110ba) (w 0x2544010896112aa 0x77c0af41698dde 0x29e40af41a981f6 0x23a43bd816901f6))))) (q (q (q (q (w 0x4246898133025a 0x38dc4b3416980d6 0x3b720b4cd1302d2 0x2ef45fc85150b2a) (w 0x9de28386ef12ce 0x1f1c49b86330299 0x1dec2f785eb046a 0x2fe43e5895f0d92)) (q (w 0x259c7318bf8829b 0x295c47442e98dde 0x1cfc4a983e107fe 0xba44b287c70322) (w 0x207c411885110ea 0x25442358057029a 0x1c3c13b8d710a5e 0x14540768edd1076))) (q (q (w 0x141c5de8d210a2e 0x1bbc4b386c702d2 0x5365fc87cb12be 0x6cc42c81911a3d) (w 0x1cfc1f083ff11d2 0x13742f5882310ea 0x1f1c2cc852f08d6 0xba213bc95f12ca)) (q (w 0x1b6437789670aea 0x357437f895104ee 0x2fe43e5814d0a0e 0x5a43bd86c70d92) (w 0x134c65a8b9e829b 0x273c71b85751c6a 0x27a43a089670e06 0x1a640a68851141a)))) (q (q (q (w 0x254a13bc95107fe 0x2d6427142e9881a 0x166c47443518afe 0x534380858704ee) (w 0xbb44bc42778ef6 0xebc4fe8425038a 0xfbe380885d0faa 0xfbc4648a4314d1)) (q (w 0x75c0ab405780ae 0x72c66b43ef81da 0x34840ab855f036e 0x15c1f7883b01f6) (w 0xbf4271405787da 0x3ec076883b189e 0x24dc02b896716fe 0x254403582e90522))) (q (q (w 0x14bc235877b029a 0x9dc29886fb12be 0x138a02bc1690a0e 0x1a644e7857519a2) (w 0x254c3a5871e8523 0xfbe07b8a8a85d3 0x259c1cb89cf171d 0xfbc464818b150e)) (q (w 0x1b6402b88e905d2 0x141c4a882770a62 0x5343bd816900d6 0x1c3c14840578d32) (w 0x9de2838351183a 0x5a40358a7902b9 0x23245f68dd68523 0xa4451a83ef11d2)))))))) (q (q (q (q (q (q (q (w 0x1bfc6ae827712ce 0x5a4035850700ae 0x10a202bc14d0ef6 0x5742c381e91cea) (w 0x2fb40dd89511ae2 0x1ac1f788c90316 0x15c4b2877b02d2 0x75c0b8406b87e6)) (q (w 0x1d3403588e90b36 0xa4438b8057083a 0x12cc134843080d7 0x75c37d85af12be) (w 0x141c4918a350b36 0x29da0b8ce350aea 0x2ea4506838918ee 0x28cc474895f07e6))) (q (q (w 0x38dc5bf80ed02e2 0x1ac4b38d930522 0x141c0a6805712ca 0x15e673877b02d2) (w 0x324a035c2ab0ba9 0x546a2414d8e96 0x5c63778aae82d3 0x16ba0c5c46718d5)) (q (w 0x1b3442141e383c6 0x9a61f6867d0b4e 0x9de40c89f50e31 0x22a148c2e70d29) (w 0x22e0f0800f01e6 0x1bdc4b586d11061 0x214c4fa885d0ece 0x9e013846081e7)))) (q (q (q (w 0x1c02174c0551379 0x1f4c5068a83161e 0x144455f43518f9e 0x134e173837a8853) (w 0x138e37e825116d2 0x3142288c1390901 0x142c376838b01e2 0xe2e19c85bf0dfa)) (q (w 0x176c15f80f106b9 0x16fc12882a10446 0x15361c5801b0672 0x153419c80c506ed) (w 0xafc1ae40c58dfa 0x138a2b5c2230bb6 0x3142b582a10a22 0x15344b685fd09b6))) (q (q (w 0x1bf400a801b0716 0x24c200ac3390b7e 0x3160fd8299125e 0x142476e8a250031) (w 0x16c1bd838f0dda 0xa8419c85f90902 0x1aac2df8c851a02 0x11521c5c68d0dfa)) (q (w 0x204a288c5dd1632 0x1444112854d852e 0x541c5860104aa 0xe2e37e86ab0b7e) (w 0x95422b82250a21 0x542df85fd0bf6 0x20422b5c6fd0d56 0x144411285a78ffa))))) (q (q (q (q (w 0x16c2718b628bab 0x16fc2ea825512da 0x1bf435580150672 0xe2e2b5838b0ad6) (w 0x2c144258ba7167d 0xe2c00a8511044a 0x14f445140158b7e 0x31448d8ca91446)) (q (w 0x141c3768015053a 0x1bf42df83390716 0x1bf423f87ee802b 0x16fc1c58015018b) (w 0xa7614c8930802b 0x12541c7866f0e29 0xe3e2868ae48717 0xce46d68e7f16bd))) (q (q (w 0x16c09a845689c7 0x894111840f06f6 0x138c76a41358672 0x18b414e85f70dfa) (w 0x1bf427187f3002a 0x54316829d0bee 0x154425f801289c7 0x5da288c18b08e6)) (q (w 0x146c2ef8581026a 0x2ec42ad84630716 0x4e43b08bc11b2e 0x2484376851108ae) (w 0x138c23f84790a0e 0xce42df86fd0bee 0x4d600a862d053a 0x291c408438b96aa)))) (q (q (q (w 0x1ca425f8af089c7 0x62c112847306ba 0x365c26f82908a23 0x50412a85370c0a) (w 0x41428842918dfa 0x14441c584e28a23 0x1bf428386ed0522 0x5431683390b7e)) (q (w 0xf4c1ae4291826a 0x94426942238446 0xce437e82a1011a 0x4d400a862d053a) (w 0x4d676a86e4811b 0x156c04682230e29 0x3c419c87611782 0x2362df86fd1646))) (q (q (w 0x4d4111ced51165 0xa4404681250717 0x134e2bf8732811b 0x2b2a148c2910715) (w 0x23021c5cdcb14ca 0x4bc5d744e3837a 0x2eda148c3390522 0x18b414885a7020a)) (q (w 0x2eba00ac08d002a 0x3b742ec408d8282 0x114422989ac8523 0x1a2c41b87a70ed6) (w 0xb2c34f84af0552 0x32f461d84cf0a86 0x1cfc2128701155a 0x1f44429886b0e82)))))) (q (q (q (q (q (w 0x1ecc5388767141a 0xea438286ef0e2e 0x133c2a18ac288a3 0x1d0439f82cb0d3a) (w 0x283442e87d5084a 0x12bc38b8c3b10a2 0xea45568705197a 0x114e42989f50dde)) (q (w 0x144607680fb0931 0x14de2b385730fed 0x29622a8c33f14dd 0x75c26a455b81e2) (w 0x1c0468d836a8ad7 0x2b022eac6ef07fe 0xf6c3908dab095e 0x1c8c2a187050dde))) (q (q (w 0x27d442e87d50e0a 0x1c044288a0d10a6 0x19d45b584cf0dde 0x55609481548bdf) (w 0xda20a4c149084d 0x1c822fbc3671c2e 0x17e61d684250552 0xfb41d78b110849)) (q (w 0xa6614c8e648bf7 0xa72302ceb11d25 0x4cc559466f9232 0xe1e2cd83868d17) (w 0x4d201dc1fb0075 0x3f42ad4135828e 0x1a562be8d368ab7 0x37e234ec10510a9)))) (q (q (q (w 0x4fc194469f8dee 0x14362868ba48653 0x31d2355c50f1981 0x10241c546d38dfe) (w 0x1bb60ea8e9e8717 0x2f3214cc2991a75 0x1bdc41847158e8e 0x1ca637d885e8e3f)) (q (w 0x300a3b0c12f1bc1 0x3384422477b8c7e 0x1a863a586a08eff 0x18e23d3c6f71641) (w 0x1bd456346398dfa 0xf601e87728f5b 0x79a21ec60f0879 0x186c39b41e78dee))) (q (q (w 0x1fe0dc807e8c1f 0x1cde4b88d2f1309 0x1dce4de861713b5 0x1f1e4ed860b13a5) (w 0x1f2e4b7861712e9 0x9ba3f7c9ef0329 0x18644ed426f8c7a 0x139627984e48ffb)) (q (w 0x2006469861711b1 0x20464de862513c5 0x253a411c0130b4d 0x2b32418c9bd0c52) (w 0x1bbc1d98171055a 0x214c4fa885d0ece 0x1c143778c00906f 0x1e8e3d187ff091e))))) (q (q (q (q (w 0x1ffe4cf831d1289 0x205241dcded1285 0x184e22b84590c26 0x1c8a421cc470e5d) (w 0x99a422c7070a86 0xed4420485598ae 0xdfc1b348418dee 0x15cc46143818702)) (q (w 0x1d14688485f8ace 0x16bc279874c90eb 0x322432248879456 0x32ca450c1c307da) (w 0x27b45be48a781de 0x14f44da48ad8b36 0x27046c988b71193 0xb542f848e980aa))) (q (q (w 0x165c53342cd859a 0x16c425a85b485ab 0x165e0f48d0c896b 0xc04134864d0b51) (w 0x9a630a867d046a 0x2fc42d4c4671671 0x1f1440f89f08c2b 0x26f2484c85d10a2)) (q (w 0xffc480490b8a7a 0x24864d78e6a9233 0x1d7a498c31d088d 0xe5c4fe4937840e) (w 0x254e29c89bc92a3 0x255637386eb16d9 0x12c416949599726 0x203a258c6f3159a)))) (q (q (q (w 0x27224adc131024e 0x257e4ad895d92a6 0x258628485671435 0x15cc4aeca2312b9) (w 0x1b2c3648c9a92cb 0x1b2e11a8c550e02 0x256c1b586151bd5 0x1b2c235852f0212)) (q (w 0x56230ac9db046a 0x3f40eb8dc312b2 0x57c4aa895e8d97 0x25f24acc0fd02b2) (w 0x35c42838b510c2a 0xfcc60483511392 0x7a42d289911136 0x253c418895903d6))) (q (q (w 0x25844b28bcf01fa 0xd46365890112ba 0x26645f887c714c5 0x2834541819113c6) (w 0x276c70887cf0fa6 0x6e45a881eb1322 0x25f447085971136 0x254c4e4859902e6)) (q (w 0x24840af4597872e 0x16646278d230b2e 0x254c4e48ba70a0e 0x15dc365890106a2) (w 0x25844b28bcf12ba 0xc46f7435181fa 0x2d7a2cbc0fd0dce 0x169619c80f901d6))))))) (q (q (q (q (q (w 0x18561cb81b71105 0x2a7a0aac1d302a9 0x2a1460446cb8672 0x34ca418c3eb0e02) (w 0x2486378860b0b76 0x10146e58a4511f5 0x196c721817091f7 0x37b24acc9f51032)) (q (w 0x14724adc8691506 0x16646df446588ca 0x2daa4afc47912bb 0x15c20a496587c2) (w 0x10562af83da80af 0xdaa4b3c55f1535 0x8d430c8c55191a 0x25b642e87c507da))) (q (q (w 0x78a4bcc05104b9 0x6bc24141e38aee 0x2d4a0d7cd19025a 0x25543f844dd89ba) (w 0x1f143cf88549333 0xed43c14855845e 0x273e5328056935b 0x17aa4f6ce091aa5)) (q (w 0xf2402b49ef8996 0x12ae2558afc8793 0x16d42b384f3190d 0x22fa4f8cc930b62) (w 0x2e4400c4a019216 0x18b46804a138a1a 0x1d1454b4a198b7e 0x28ce36e8b3c944b)))) (q (q (q (w 0x32020b7c56f02dd 0x1cfc26787791c66 0x1544d8456f93d2 0x141c63485169487) (w 0x295e3128700948f 0x295a52cc3910b4d 0x260c4c886ef10a6 0x299e5bb8b4894cb)) (q (w 0x2dfc71b80ed0b4d 0x193c3eb4a698a0e 0x147466a845d130e 0x15cc4ff80ed1276) (w 0x124c07d84648faf 0xe4453489910fae 0x207c5068a671312 0x15c3798a5710a2))) (q (q (w 0x11ac61585731436 0x14cc2168d5d0b0e 0x244437f81331ae2 0x14e44c285070c4a) (w 0x14ce34c853d1156 0x287a232c57308c9 0x261c3278719148e 0x15c28e818b08ba)) (q (w 0x119461589610ace 0x206407d8e371322 0x1f5e2838b5113ea 0x284c24f81270859) (w 0x66a523c9111856 0xe5c1da88cd1aca 0x117425e864f0e32 0x264466a851d130e))))) (q (q (q (q (w 0x15c4fa881916fe 0xe4238cc5731436 0x3b42498a698262 0x2d443eb8a470e32) (w 0x1f5e28389110df6 0x1ccc31d85871049 0x367c33e8a0d0976 0xed452b899110a2)) (q (w 0x233424986f3072e 0x3dc07680571102 0x15cc38c8a1b01b2 0x14cc4b485071222) (w 0x26143eb89891032 0x189429e88ab0a72 0x26e43d783068c77 0xb2427784850eb2))) (q (q (w 0xf443268b751db2 0x19f439987c5103e 0x217442888590aea 0xec41cf89910db2) (w 0xed45098a57072e 0x23342d386f31102 0x3f407b80ed00ae 0x1a64283898b01b2)) (q (w 0x262440c853312d2 0x22ac29c89850fae 0xc1e31d86250a7a 0x39146158587189d) (w 0x141c5bf89911922 0x23b40eb8c16890b 0x37242cc83ff0a5e 0x49c648874d1856)))) (q (w 0x214450684850b4e 0x2dfc4c886ef14ae 0x1a64283863b060e 0x262440c853312d2) (w 0x22ac29c89850fae 0x183c6250a7a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,421967749017621098016838501415330152333316),(5,1805979735667294212),(9,119860593524869),(10,127008962437301),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,10920940888539839766533),(19,1459208065542299657),(22,792726454290980997),(26,544755279439118145865691381904),(27,792726454291046533),(29,896314743211597958),(30,4462669914206844764081978162167941),(33,49187399129987718660769329979488239625),(37,130868802688602808906743815),(42,2072663),(43,1474612),(46,8486430124843791212694),(53,881448370804924729786653712429),(63,386578382959305066761281567924922548912145),(64,8560329707621518287023),(65,8117414157133615865989),(66,1139510222869733529),(69,923324795566891141),(70,1040449723704950919),(71,918838238302544004),(74,389300641935232441916208542080267184160785),(75,370272078236985594391291418254612587675654),(77,36391186522030295863961056291794813060),(79,4219253766397522424581977686638737),(81,932332544510337159),(83,66498188942734347585355909),(84,131402243891334),(88,549708549720457967030062203028),(89,277330607474187983474303238160),(91,8892123361184792559752),(97,130869245478019521155612691),(98,8560329705974398378119),(100,8523427206779433664659),(101,851262250169065525),(102,1491011),(103,1085494519158989007),(105,100067639189659),(115,20771337599837721755763337266649415684),(121,113945870693639722681868329),(136,3837215530447175655441),(138,7268737825104515448904),(141,1860034479222349855),(142,4828255632155160073100154185134072239816556584),(154,1753113),(164,96716463925156080141918229),(166,132504910045344),(168,12886237208),(170,716156463324733575),(176,1441187618913247257),(177,1153054010657742993),(179,2150128559605231334346751075393563),(180,810733705035423879),(181,100615985537171),(182,6420241645857945133211),(183,8080520668986331078804),(184,208915598770236),(185,999917328870596761),(186,1153060606586618016),(188,10939588632),(189,11806208975238779346969),(197,1031445275376517253),(198,74357793388417197140197542),(199,140754468692183),(200,14095005887903308455991),(202,5111711971772587458231506138464396),(204,1720442135448510495),(211,1139532766280949913),(212,869281050014056581),(213,4280153589037475815441),(215,4665503919204432370549478351118484),(216,1085498367919267985),(218,10920801280799883427865),(224,16980123831),(227,648557933122297881),(230,4280113035199211888665),(241,122059750613137),(243,37783433354935644281102361),(248,548888),(249,309071608111263740474642383307061949402243750525288452),(250,218259904036963),(251,224307217989731),(252,216060880781411),(255,12148039708),(256,114853413662641073013882917),(261,89464348029139843910254597),(263,25569427560),(264,10773132750418941878276),(265,10773348923201055662084),(272,99517413433477),(273,14362542104),(275,810742502202318980),(276,1026915284316102788),(277,1026919682631049348),(283,3300654586388159899674493626128887333768986628),(286,262460819745340580137078677510),(287,125906229543045),(288,10847144912193109417990),(294,72846303995932842007011463),(295,855784546259615879),(297,135254830145734),(299,13208422760010325221414),(300,1026941675414061188),(301,1035923583082487942),(302,1035927981531652230),(305,93089501958333012635713545),(308,1052319159539228631302467412009),(310,2109551357672841624852033526038545),(311,14020390286112150470763),(312,15237519568273140015145),(313,91819959591047),(315,126035128867289459990233148),(324,1612349146651205670),(325,51177630844841242232007917163149148166),(326,1806001728584532012),(328,8707908163813708087502),(330,13208337187768711503919),(331,80273342496855),(332,77380587638373577205080233),(333,7181353014),(334,1966243),(335,127008492937366),(336,102266259734690),(344,445705566861856298027951841309),(346,11437373169107428777991),(352,626470203840244957347201654932),(356,108210298305266000844955695),(358,13208337187766832455727),(359,1396146124410445839),(361,1387138925356941332),(362,140752186507423),(363,128452426897000134244352014),(364,8781690632659889864870),(365,5903647235698736742416),(366,70124191552762044587573382),(372,8322211912),(373,1033125767164584837124),(378,33248928320056223494045713),(381,517278381691273799240357174214102670778376),(382,139104396026025),(387,15385449321177572515904),(388,1085494519158907076),(392,1085473625552068770),(397,4280113035199211888669),(401,135802303979684),(402,113945095885364726040289321),(404,968380035039117471),(411,14646976032994075500562),(418,633891799077937806173617258654),(420,1387141674136010772),(424,138550613057660),(425,756688860037414952),(427,77380144848943670346965168),(438,8782570580117619737042018246213673),(440,104465886920854),(444,1107989974220185750),(448,1396149423549374486),(449,130870721258093759498174490),(451,14429905055),(452,15237519568823499931710),(453,8449478085502700003490),(454,2150098842696874520912291057254404),(455,9335160511064878801074),(456,1040449725516660871),(457,1108009767241474203),(458,5132068668962635871980456785469597),(465,309517049787010571166800003101),(475,11437445226701668032534),(477,869298643609600157),(479,815249400767201437),(480,1139514621721690274),(481,140752253083681),(484,139101174472756),(485,120956547833989),(486,76472601740335127733665878),(488,3481969),(490,16980025501),(491,421964425521710937570674693505602948218884),(492,1032478867289171909012273487901),(493,68726456811580),(498,11806479192865621934111),(503,86321931665544),(515,869299742987010207),(518,869282149525799048),(519,860288145685758111),(521,11437445232199360487465),(522,121504424329276),(524,9334921795541790883988),(525,860291444891828382),(529,37783470270965980770877486),(532,9076816018189959184531),(534,135254628819094),(535,132505916678289),(536,1035947775090065607),(538,13578406981846893895725),(542,8783169831047979680099375392399401),(543,127008022913159),(546,9445602263833949544608),(549,968374537145360519),(550,62129655554115),(551,9335020874183434502290),(552,11400650843585379811381),(553,113945870644100677342052405),(554,887298196832829572),(555,896305396087570564),(556,950348591616016516),(557,124804368744580),(559,129661463572743782413180940),(560,1459208065542299652),(562,13758529669),(564,125358017388676),(567,4280153589040026468414),(569,1062975421308903557),(570,9076834030386962129033),(571,12027664488512367419398),(573,1720497661591085087),(574,16108011625),(576,117661570228358),(577,126457663250566),(583,15053020595190753755202),(585,923326993851793540),(587,106113409425558),(588,932334193106534532),(590,981897982155915292),(591,986377388634980484),(592,125908846616709),(593,139102650900633),(595,933444573054567718107344601165),(597,14020088513050675093573),(598,124825870961239459784966194),(600,6247244621162348395399592877989894),(602,140752388202656),(603,1153060608935755985),(604,1153060606586691772),(608,77380587552798587014054061),(610,210015110160455),(611,13577312602189103489072),(612,74356059200793093166407842),(614,114852565098911131977130029),(617,1139548160517578940),(618,120410483196063),(619,1026938374059794518),(622,15436669071),(624,10603978839),(625,5829873724570430832665),(626,8892402622299001897102),(630,126035128835749417312296977),(642,1801489334743490578),(646,135254628819079),(648,932334193576419462),(649,13208765033582005379170),(656,990905728213704849),(657,8117499742019411763350),(658,16980517024),(659,279807395833728110513388732462),(660,10939998260),(661,968374535937269896),(663,122060220711062),(665,13134946572222553727040),(666,2535603292889062655211326757535792),(667,121509860671528),(675,1441187618913386543),(678,117657543164036),(680,860288146155643045),(682,8892371100950639263949),(684,1153043564357755033),(685,99515802632216),(693,120410483187865),(695,4259612494375747470105333765986047986839797804),(696,9335047910074916995096),(706,77380587539281739475484824),(715,99516071092357),(721,138003139313814),(722,74356280534699279129976981),(723,131951194325124),(724,125908510998661),(729,9445732885816738578577),(734,77380587570808036982833302),(736,9224480048822248685746),(739,1022576255403432186992226877477),(741,2251609940427009059498380134727710),(744,262472003637517751443241058334),(745,7221102365501370080754225102749720),(746,4612154423027754590230),(747,886439425257561279649062641747),(759,2535578531065630330133438769119292),(761,1035946124077375622),(763,767611684168060962188527058950),(764,940931148534693700615275003949),(765,37783211921949165862912029),(767,1071984270166769830),(769,1031423831812808851),(770,131956831748201),(772,1085473625350676639),(774,15301640279),(775,113945870693662265891635229),(777,64985740238497216365363254),(778,6973594403180871426096),(782,111225787599526599590420497),(796,72544330867513709645316279),(800,540419908405385789073630399235132445892629),(802,1720442135247331383),(803,93091014645392451370721300),(804,11363649248705133256724),(805,1657386792460492841),(808,36876296250373398803701807),(809,9298267022916855414939),(815,13429734148748914294828),(816,13429788193594314162220),(821,9445872508950931841197),(823,127556302217379),(824,1153042461423247455),(825,1135039063399366860),(826,68726859563070),(827,1135039063399170220),(828,1135037413527748780),(831,11806208965891655467037),(837,824242854582845526),(840,77380144848943670346776751),(842,1139543211775336593),(843,131407076245678),(846,127558718234757),(847,1711436585125765173),(848,8892199937772761645215),(852,12214526006),(853,1108003719121936531),(856,11806208975238309601309),(857,115463853249954483406299158),(859,139102583783488),(861,118209782268051),(869,968374537346662550),(873,7932955736241568268447),(875,15938536382617843548210),(880,7932987261437885997188),(882,14362001433),(883,115458989695109),(886,869295344068010120),(900,96718677764131257546350633),(906,9335137989766461898914),(909,15302303891),(911,11363757328498919055401),(914,1711436585126035516),(915,15385147558008279416877),(916,8523395679379462021252),(918,11363757329598631878681),(919,309519165997544756919495245870),(923,96721961640425071449702448),(926,115465919294318281243648078),(935,1396146124611772457),(936,1396146123605008409),(937,1769950938648330244),(938,1787965337157812228),(939,2535563672459985595237813312790574),(940,1751958533056086060),(941,1823994134176776196),(942,3318039),(943,1842008532686258180),(944,968374535937269895),(945,126035128903311657187844116),(946,34714098371530974360876913147404806476809793323014),(947,3547445),(948,4612077867332318519313),(949,1769972931565568044),(950,3318031),(951,3547409),(952,126035017979635242799349786),(953,138553901154409),(954,3252503),(956,262470492037476332793191841836),(957,33854018585804027250196524),(958,3547417),(959,1107986125795016852),(960,3547421),(961,1387141674270367764),(962,3547423),(963,1301598570319036460),(965,3252517),(967,3186983),(969,3252519),(971,563007134334640159),(972,1031444175529820232),(973,139101174259764),(974,14765301893),(975,3547433),(976,126941712344346214680379418),(977,63140865380790449155214814394584612910),(978,1783483730447679532),(979,15385147558008749203492),(980,1819512527466643500),(981,1842030525603495980),(982,126035128835757662777286697),(984,14942340130748496445506),(986,6247591279737933690714596791722004),(987,3121461),(988,76473819180408546650243222),(989,11437445230550093045801),(991,3137847),(992,111225344855152481960271920),(993,14094147732),(994,3547447),(995,1135033565236396137),(996,1787978535861379090),(997,126456051867702),(1002,3547457),(1003,1032511816163054621044494893120),(1004,3318085),(1007,3252551),(1008,3318087),(1009,3514697),(1010,968382783818088601),(1011,12728730841903350251586),(1012,14610298737421724516418),(1013,15385134060406556999730),(1014,3285353),(1015,41875144485144063923347094947568451728),(1016,8117382633035467374724),(1017,14362542166),(1019,981897982156013608),(1020,1026900988382969956),(1022,1135033558256918569),(1023,125357279027305),(1024,126454307037212),(1026,2150170653798176453410861072367660),(1028,1580821747216007212),(1029,864771401797632064),(1031,1134987379439861884),(1032,138554572243049),(1033,963850593599782998),(1034,819735405523927094),(1035,1035908187637710950),(1036,3416421),(1037,3449189),(1038,77379812613877415105822880),(1039,3383655),(1040,3449191),(1041,8855419053362740609158),(1045,684627416702812184),(1046,277331515939669825596911108140),(1048,35062685984355792753778705),(1051,1697925782686834733),(1052,9076667379610442629270),(1053,13872915406117206368342),(1055,1720513060794449982),(1056,11363757328498918924313),(1057,517249969260299925193938981176672327680029),(1058,14020088509750731038780),(1059,657604719426961424),(1060,15237560107816880586802),(1061,80273342496840),(1062,1040435979809554582),(1063,3837215530447645442077),(1066,130870057143776410199203876),(1067,118209782243481),(1071,14832746568),(1072,7084373967159050666048),(1074,125908846542981),(1075,940903648091924295048869347388),(1078,122603935957054),(1079,84122572750881),(1082,139104396083388),(1083,14094147737),(1088,468407350286786580),(1089,4280113035200017334304),(1091,9298158933227062427808),(1093,657599221734383657),(1094,68726456606770),(1099,11363487112520941248532),(1104,36876296074709370749034521),(1107,14765236371),(1110,1153039715865460895),(1111,6678523079537558298685),(1117,210013029621791),(1121,119860593524808),(1122,4280113035199211896863),(1124,15435874329),(1127,1139543212446818480),(1128,1134992872366907445),(1134,89464532510089730620424200),(1137,13134545706772720951337),(1138,767569071341047262697178415126),(1140,139103657238630),(1143,1044962119425319062),(1144,711649014467035166),(1149,477902588124312915239213531269),(1150,1720437186371239983),(1153,15436415081),(1154,15301681193),(1155,83572547723273),(1156,113945095885355379520225302),(1157,16912449561),(1159,886458763938104537795170590758),(1161,419247152002633912475140212974033521770502),(1162,11437445226701668032543),(1163,7268841412844082880644),(1164,1134993975837974583),(1166,210014103363639),(1168,59380540940356),(1169,118210788843673),(1170,8117513257767505510534),(1172,815239503753126021),(1173,7261909808262209505806627541467208),(1174,210013029621815),(1175,1139543212379906212),(1176,9445818439365110866080),(1177,8412530547011920011396),(1179,123615100264526885496700934),(1182,139102919516314),(1183,11437373174605322534943),(1186,15302197353),(1188,563013732344332380),(1189,51509734935509093791522631834990166022),(1192,6973391734597952716832),(1193,16912449623),(1194,815239503753060485),(1195,14020088513050473963580),(1196,126035128903318257009442861),(1197,209465354625065),(1198,968387732627185817),(1199,1040449725315604633),(1200,14698324121),(1201,11363757363134139375652),(1202,105011749912670),(1203,208923115888765),(1205,114852565098911132782436397),(1206,113949449821378075852988457),(1212,1035927981531652233),(1215,106113140949128),(1216,15435874391),(1222,88520953937948),(1226,562997785868541983),(1228,66497598529830398299545734),(1229,1396151622304178198),(1230,139105067106508),(1231,16107995241),(1232,1153042464779018393),(1233,419247152002633912475140212972383449022470),(1234,8855301951524279926928),(1235,1396163716932083743),(1236,1612420614974136387),(1237,63145550647122476797166260155119534116),(1238,11363757329598631878676),(1239,12148088979),(1244,108202919607636518030991401),(1250,35062685984358542002593809),(1255,869298643609600052),(1259,77380587593330983257620649),(1262,1085497268072390852),(1264,1396163717401862163),(1266,11806208974138932191261),(1267,13154623641),(1268,210015110283326),(1269,1720443783440949279),(1270,77380587498737247328641172),(1271,108202919607636519910367311),(1272,9445818455309640007766),(1273,3383607),(1274,3416445),(1275,1153035867172413600),(1276,1071984270166614182),(1277,945894393044345653132953894950),(1278,4280113035200151650336),(1279,1040432130579177619),(1280,16912679036),(1281,14094708639879320035353),(1282,16846127252),(1283,80273342496793),(1284,1396149973036736534),(1285,9076622342513382047892),(1286,3383679),(1287,37783211921961260960677919),(1288,689133764974657566),(1289,1108003719927660679),(1290,87421443293320),(1291,13208364209916567396422),(1292,1085494519158710445),(1293,120960373399705),(1294,309521886338974364513270726688),(1295,7084252354570109820981),(1296,4501428928088392564768),(1297,120960708944025),(1298,1139543211775754445),(1299,689133215487098910),(1300,2548021),(1301,140752254001312),(1302,250083535267882063511752671273),(1303,1396146124410314777),(1304,210015110414430),(1305,7785390790851347792020),(1306,1108003719927292057),(1307,210015110414398),(1308,633901471333153050184327233708),(1309,1720442134173589559),(1310,1720443783441031223),(1311,32947139713126520039424028),(1312,2629943),(1313,16980295752),(1314,869296994543542434),(1316,860291444891771038),(1317,1612350795985772611),(1318,210014103388211),(1319,9445872508951536042172),(1320,13577312602188096593959),(1321,12617949331),(1322,9445872513898734166197),(1323,206715971575881),(1324,72544072541029182968316036),(1325,3088693),(1326,14765711508),(1327,83572682702980),(1328,1107989974219931795),(1329,4280113035200017203231),(1330,1873635996337053760),(1331,115465624150917801633890374),(1332,1040449725516685447),(1333,1720437186975481918),(1334,16979828883),(1336,3416373),(1337,9445872508950931939516),(1338,1080989265095893016),(1341,963858841211682880),(1342,1139548159645024417),(1343,140752186957984),(1344,609136625549358428175966994583),(1345,3449209),(1347,35062685984358542472372253),(1348,35063018201395003960590353),(1350,1108011966868938886),(1351,563012082808447038),(1352,116010759012502),(1353,210013029646387),(1354,111225344864159680946511889),(1358,968358042658701342),(1360,118208439959606),(1361,37782842865465004040388637),(1362,68727060881470),(1363,11400650854583918886972),(1364,37783211921949166198513696),(1365,35061247115800046077214740),(1366,1711436585662906428),(1368,14020520895449146540148),(1370,1396151622304153638),(1371,37783211921949166198325279),(1372,71335183677961894102401192),(1373,126034501659974902867107860),(1374,720662262310830213),(1377,2271904730338006202848682145497134),(1378,10921215642752396894246),(1380,1801492083522560018),(1382,11363716799950899028004),(1383,2398346975800010866710),(1384,100617461989524),(1385,945901049773373139048831877175),(1386,77380144655275140729553056),(1387,1396149973036736550),(1388,77380144655277889642840224),(1389,210023566000190),(1390,756688860038086696),(1391,208915598770268),(1392,1396151622304178214),(1393,122060220457095),(1395,1085473625350619293),(1397,8855464076159572877366),(1398,122060220211335),(1399,287221736446443471758726266900),(1400,1135039063399170237),(1401,14094467229),(1402,9445602257235940229279),(1403,1080989263283986504),(1404,93699942342885263777652774),(1405,9076816018191838306482),(1407,103366375415972),(1408,124826203083700328024465463),(1409,1040423327975784488),(1410,108312969494662),(1411,1139516821281816738),(1412,65894205729361934612340823),(1413,1000352269977598010409617891360),(1414,93695551328666361425813529),(1417,348491185552425198702022601028300457607318),(1418,1396146124611698710),(1419,14093623317),(1420,1044961022799282309),(1421,1080950779504222263),(1422,1108003719926767639),(1423,8117414157133750182035),(1426,1396198901304148006),(1427,11437274089915827929119),(1428,287221736446443471758726299680),(1429,14020088513050473963612),(1430,135254830145686),(1431,14020088513050473570349),(1432,76169411045732989051043988),(1433,118211459932317),(1434,8458527442281703817503829112725540),(1435,990910129414660256),(1436,14430011540),(1437,11806479192864883712025),(1438,9076662876011016405140),(1439,684627416702812233),(1440,4612154444469372362783),(1441,113260906135695),(1442,77378373754332164943773841),(1443,77378373745326065200660625),(1444,1720442135448969310),(1445,127008022716563),(1446,105565935476894),(1447,13171538285660035973180),(1448,127008023134415),(1450,118210789040275),(1451,126035128867289459990429732),(1453,262472003526792244406432153644),(1454,869296994543485073),(1456,1026940575902449812),(1458,33551491928950896100589612),(1460,8781695141208258961583),(1461,68726456827966),(1463,1720443782971187231),(1464,13208377720715449483334),(1465,1026940575633998021),(1466,1657386792527913008),(1468,7748560361895811629207),(1469,103366241173657),(1470,1153039716066787487),(1471,16980263060),(1472,1153054010188095648),(1473,1153041915559805085),(1474,1387190602537803812),(1475,563012082607046718),(1476,87971199107205),(1477,8855477612801408032937),(1478,1040435979809603759),(1481,9297875169613139968124),(1482,103366240837765),(1483,15435898921),(1485,106113676853272),(1486,9076843046387410083975),(1487,1139548160853377244),(1488,115461875736729),(1489,124806717800596),(1491,118210654806169),(1493,8892371100950437871782),(1494,8892199938873548357792),(1497,869299194304921649),(1498,37783211921961261162004511),(1500,140752387186721),(1501,1107986125795221654),(1503,9445818464105330507885),(1505,963870386419851397),(1506,1080989267109158966),(1507,66497856797758229383905413),(1508,125354929627166),(1509,111225344855152482161532969),(1511,1135026966690889852),(1512,1135011022027219100),(1513,115465993139847419222679600),(1515,135800424702085),(1516,1720443782971269151),(1517,9297978754048064987190),(1518,9298194926832661831741),(1519,1134992872836702269),(1520,16106987561),(1521,7896021713497137275014),(1522,1720443782971244575),(1523,15301746793),(1524,125356540239926),(1525,1135039062794535017),(1527,14647012062339038109700),(1528,16913301621),(1529,1153054010657964239),(1530,89070979195028),(1531,3456759802610970293228846808983953707041439748),(1534,138553766936681),(1535,1000371008327802053104945807404),(1538,7895967656007152246870),(1539,103366241173637),(1540,11806208975237504294929),(1542,74356059173766546995822742),(1543,11806425149670160670752),(1544,8892362075606959333524),(1545,106113676853276),(1546,1396149973036507155),(1547,1153047963343839392),(1548,11275001896),(1551,108202698242201285109932073),(1552,108202698242202934377373737),(1553,14429888669),(1554,210014103412795),(1555,120960373399685),(1556,1108007568822427783),(1557,981897982156210240),(1558,1720545485649223727),(1559,72846488535441619373424808),(1560,1085493419445690537),(1561,1657386792460812368),(1563,11437260579116744433689),(1564,13135216812939207835715),(1565,1711506404651393084),(1566,1711436585461653564),(1567,68916889231285583149793437),(1568,1711436585663029340),(1569,968387732626989206),(1570,14020088509750529458235),(1571,14020088509750529450013),(1572,1711436585461653596),(1573,1031424932129874068),(1574,210014908588079),(1575,999917328669024391),(1577,13134604256868827963428),(1580,266401423530833523479219857332663364526229284976967724),(1581,13208337187768711176199),(1582,13208337187768912715823),(1583,107598678076773038438522948),(1585,107598678058756989990314020),(1586,25636462686),(1587,87421443293332),(1589,120960709066900),(1590,1441220604597854240),(1592,968378385771700374),(1593,122060220710935),(1595,118207567093831),(1596,118203875909655),(1597,13134604256868827963460),(1598,210014103388219),(1599,968373436022988947),(1600,2271899778577775274351287710793772),(1601,139103523455180),(1603,981902380337037398),(1604,1724914395572043808),(1605,106115154485405),(1606,122060219670551),(1607,125358419640452),(1609,140753663271072),(1610,609133602644441514852582883474),(1611,8560329707622524969126),(1612,29233467219286267020100236437038163127508077264902),(1614,99515802632220),(1615,11363757328497979400217),(1616,8855477612800871088297),(1617,13154820243),(1618,8449613206687204286623),(1619,120410617389204),(1621,8523395679379461947524),(1622,66498484090639526938181777),(1623,609139043400997663483308130470),(1624,107599010100150317097787465),(1626,130307430326404),(1627,14765432979),(1628,11437445232199360462895),(1629,8412679160296561352741),(1630,14020088513050138124341),(1631,1387137825576951828),(1633,64987363592510298475495519),(1634,515044718053547161499015979150),(1636,419247151880939454853230208444748456411142),(1637,140754468610253),(1639,16980148372),(1640,9445872513900143747292),(1641,6198808639032118452264),(1642,15369609364),(1644,1044961022799061125),(1645,1108003717846917273),(1646,107603142224867673034735684),(1649,549495783079452719),(1650,122060220588179),(1652,9076834030390988685446),(1653,87421443252359),(1654,3103575140716210270308439706452000),(1655,14094447471785480273960),(1656,968361891083649159),(1657,1153054010523197585),(1658,4612077867331848757265),(1659,9076834034239615418574),(1660,87971199090823),(1661,1085460429197680780),(1662,1153042464846127257),(1663,8412530547011919970436),(1665,16107503721),(1666,1085497268072390820),(1667,5903665252851260727429),(1668,135254360244374),(1669,106113140850821),(1671,14765711556),(1672,140754468831420),(1674,107599010140684363212816420),(1675,107598678099293235598630948),(1676,8191322730618124664967),(1678,1396151622304153622),(1680,14765670533),(1681,887312492832915590),(1682,8117513254468970586246),(1683,11806208971389683367967),(1684,27918237800),(1685,118211392774279),(1686,32039965719552235623956508),(1687,1441187618913443888),(1688,120960373203077),(1690,8191075032088930598975),(1692,1396198901773951026),(1694,77380587593326032837787810),(1695,1031427680908943508),(1696,122060555944017),(1697,67103316016394208050987140),(1699,131957436039345),(1700,68916520161278526005371012),(1702,103366241026201),(1703,869282149525799060),(1706,13909394532861196697679),(1707,3837341632337058996253),(1708,25233784933),(1710,1108003719927685270),(1711,11437260579116945760281),(1712,88521222651934),(1713,14094540948),(1714,88520954216476),(1715,4280113035199211888657),(1720,122060220588185),(1722,1396146124611641369),(1724,1108007568553951367),(1725,1153054010657415313),(1727,74357461301979076927676551),(1729,1139543212782297220),(1731,11363757332347545362452),(1732,633898146602645627224366383278),(1734,93091568047714663261249556),(1735,1139543212245614780),(1736,139102315061401),(1737,139102650605721),(1739,7932955736241568268438),(1740,1108001519562055830),(1742,35062685984354692638171165),(1743,16980263108),(1745,99517749035161),(1747,1040435979809603750),(1748,11806425149670295044137),(1750,1031424932129742981),(1751,671093523109830709),(1752,7261830578286269596025549368918022),(1753,1040457421293019305),(1754,1396180210076278806),(1755,981897982155882520),(1756,88520953921552),(1757,6641530511650326749316),(1758,14020088513049064284205),(1759,999917328065290393),(1760,19647258425752038611853334),(1763,990907379897245829),(1764,1720443784716410942),(1765,869299743725289634),(1767,87971199082632),(1768,9076870068535266394247),(1769,37783211975992361860980765),(1770,2150170654704944627616125928456236),(1772,1071983720276615337),(1773,100617462030469),(1775,16980304020),(1777,16980303893),(1778,1040432131384615062),(1779,139102650802329),(1780,70126220951341721758015622),(1781,20871807080),(1782,206716575555625),(1783,116010624778388),(1784,100616052613267),(1785,14020088509751603486811),(1786,1396198901975277621),(1789,9076766458802244731033),(1791,170982246301758),(1792,1720497661390233703),(1793,1153027620231053465),(1794,135254359924889),(1795,127008022716569),(1797,63473172402018691619650015179443634207),(1798,4280113025852893331464),(1800,1441187618913255455),(1801,72846304058985436283216034),(1802,8781695141208259084471),(1805,761196308224704645),(1806,135254359924886),(1807,1153060607593316540),(1808,87971198992517),(1809,7896134314484615553175),(1813,118208238657683),(1815,10920936392637465042952),(1816,596741507091464576815783280772),(1817,1720442135448633391),(1818,16980304068),(1819,16980304005),(1820,1441187618107940889),(1822,2150158270771006118243477641109550),(1823,111225344864159680141066285),(1825,107598678058756990325727277),(1826,1720443784716410974),(1827,93091568245876895357747245),(1828,4612208498113550016606),(1829,141303418421312),(1830,262474118076930293647676858374),(1831,14094753691269427855407),(1832,13577312604388730609711),(1833,1819512527936544812),(1834,100615985504404),(1835,65894242622850078675615876),(1839,74357830281905344559308966),(1843,716156463525953590),(1844,92919404109959),(1847,115465993126336620609208367),(1849,4828269243116819972885765104543256983550181382),(1851,1720442132025958439),(1853,131406002446473),(1856,824242854582845512),(1858,8855477612800871047318),(1859,51181200588555842052574401777100816388),(1860,4888635188480499354405059534512278),(1862,116011228913830),(1863,1026913084218613784),(1864,1080956279747059736),(1867,8458398706495536010598005502025769),(1872,2150098845719558045365482201071620),(1873,7084410015749225414812),(1874,89464347903039054343880711),(1877,105015575683230),(1878,93091567993669817861308421),(1879,7084369465202650300469),(1881,1035953268822188056),(1882,15436906601),(1883,1441187618040913952),(1889,515044718533180521813973803150),(1892,10201260056),(1894,125358352932996),(1895,287230501269316142261292228628),(1896,11363716799951167463444),(1897,96725429056282854917668884),(1898,1245271),(1901,981897982156251268),(1902,125908712800453),(1904,126037785180420023637155881),(1906,125908243038405),(1907,139104395731097),(1908,107601666449312979251273769),(1911,139104395403409),(1915,12885614656),(1917,11363613213309903577117),(1918,118780872779649556926545964),(1919,3837193013549355737107),(1921,131953610006582),(1922,1080990364607520792),(1923,125357211328576),(1924,1026906483994468380),(1925,1080989267780247616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690538 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b449181d7035d 0x39141f083ff0b0e 0x214450689891b92 0x38dc4c886ef14ae) (w 0x25a43eb830701f6 0x261431288190a66 0x6be29e88ab0a72 0x295c6f386f300ad)) (q (w 0x26140d7885314ca 0x6be29e85391156 0xe320a9c15312a9 0xce46d14307866a) (w 0x121609185a6871b 0x3be08080ef0b4d 0x327a277c45d11c5 0x35d2299c9410412))) (q (q (w 0x18ee19688411452 0x1a1c11c82c905ad 0x16c211cc3fd059e 0x27aa164c1e50aee) (w 0x1472167cd750f7e 0xb5e2af871d1dd2 0x1c660a081390b4d 0x227238ec20f02e1)) (q (w 0xed438e47af876a 0x13c1b847bf8de6 0x19ec33a47d780a2 0xc443368d88904b) (w 0x12442028dcb0812 0x25560f58ed49223 0x12444d8874b068a 0xd162b984f9092a)))) (q (q (q (w 0x1d2c1a281db1925 0x25544d843459376 0x291e76a89b092ab 0x1b6c5eb8ab904b1) (w 0x24c17880ae84b3 0x212c03989411346 0x56402f80d901da 0x42408c8b8902ba)) (q (w 0x223c27381b9012a 0x1d9c3b78cf30b6e 0x21e42af85630f0a 0x23cc2c789e9141e) (w 0xf846e5840b0546 0x26f437789b71326 0x234c56a80570382 0x246c56c839715ce))) (q (q (w 0x348474040af8e96 0x1ad42848259181a 0x26842db88c30d72 0x7045738ad917a2) (w 0xc64498891b15aa 0x241208cc74b088e 0x1c0430389031c2a 0x16d454184df09b2)) (q (w 0x217c39184f310d2 0x250438281190abe 0x2b641cb80af1262 0x26c41a28955148e) (w 0x1bbc48d89bb0e96 0x230a057c1c1137a 0x4665c08c9314fe 0x16546728d211095))))) (q (q (q (q (w 0x1bfc509885f1186 0x36c11b41b98a0e 0x53c17d8c4705da 0x1df43cf89f50d82) (w 0x252442e88530c9a 0x250448189070e02 0x22c437789b71326 0x36e38289b5111e)) (q (w 0x15c303864d0f7d 0xc746ed86c30d82 0x136c2af802101b6 0x94c2d681091096) (w 0x16646ae8b5119ca 0x26f450981b909e6 0x6dc28386ff0382 0x79446981eb03da))) (q (q (w 0x1efa06dc74b0232 0x2f4402b8697177e 0x244475a84430992 0xb720dcc31d0922) (w 0x6e412686310496 0x14520dcc6ff063a 0x15c6138c710dc2 0x21741f087670a66)) (q (w 0x6e44a2870116d6 0x1e642d689b30b0e 0x124424a84f90ae6 0x7b445888d301b6) (w 0x141c08c81eb03ca 0x246c4dd874b015e 0x2be0e089bd0dde 0x15a06dc69f0ef1)))) (q (q (q (w 0xab41a441199916 0x1de20dcc3b302e2 0x116211bc3f90802 0x93628b8cb70f3a) (w 0x26fa12cc351117d 0x1f3420142dd80aa 0x2a041c842f18ed6 0x16c0d9431988fe)) (q (w 0x100e214801c868b 0x79a214c6d11979 0x36416b41e78e0a 0x82440c8b571576) (w 0x125609e839085af 0x1eaa264c0f717e9 0x10a41a644d9875a 0x14ce4358c3c8853))) (q (q (w 0x1ad61048a711669 0x1ae635a855f0f59 0x2962361c4091719 0x27d44d546db8e32) (w 0x1eb632786f51032 0x3b3a136c3f304d9 0x11e42ff47cd837a 0xafc33c45ff8d1a)) (q (w 0x341c03884588cf3 0x2d445b0491182ae 0x121624281589237 0x36a4aac2c70239) (w 0x1d9c29940db965e 0x26ae2678ac28a67 0xdaa507c1310b4d 0xd840668367060e)))))) (q (q (q (q (q (w 0xdb6196836c860f 0xa1c1778a2d0cbd 0x133c3d88ac31066 0x28f439f8543095e) (w 0x1de429387c09067 0x1c2c34186811c86 0x1d043a186c70d9a 0x149e1b080cd125a)) (q (w 0x16da3e0ce4318b1 0x32f225bc575096e 0x21e45568c3b1066 0x334382836d10d6) (w 0x1bdc1d4832d06c2 0x24b65078caa9067 0x24b649681271955 0x329a507c12d1885))) (q (q (w 0x8043d64a2d8a12 0x8064fa864f04ee 0x121213bc3ed1065 0x74e0e98ceb1252) (w 0x9da3d6c0fd00ad 0x4c72b42778e2e 0x295e669894e9067 0x296664786eb19fd)) (q (w 0x37ba532c3011675 0x29be61381050f3a 0x235252bca571275 0x208a53bc985075e) (w 0x1742411c01d0032 0xe8c6244a798e16 0x20ca1d1c70512ae 0x1a0439748338032)))) (q (q (q (w 0x2a067268ab492af 0x22b2542c39915dd 0xd0c2014a8b83b6 0x1c843db8d868687) (w 0x100e07083b50dee 0x1bdc1d98e470e41 0x361c32087a4952f 0xcb41b080cd0e3e)) (q (w 0x2ab40c2834c8c83 0xebc37b832d1546 0x229e2bb88a69533 0x19d254dc1091411) (w 0xf1c02b46058c0a 0x2a7e76e8514878f 0x353a557cd4d00ad 0x301c02b4ab3825a))) (q (q (w 0x357c514872c9573 0x251c33e86049453 0x33c4a24605929a 0x28343594abb9206) (w 0xfb442e88510f8a 0x22946f389428d67 0x14f429c894f00ae 0x240c38086ef0de6)) (q (w 0x2b7428b4abf9282 0x25142df83198632 0x15c37987010c0e 0x2b0637d85071436) (w 0x2d442df85370631 0x181c48189450df6 0x2dfc67743198a0e 0xe442988add0b0e))))) (q (q (q (q (w 0x1f1450683670212 0x15c42e8851065a 0x239c50d8ac107fe 0x1bec5a88a350a6e) (w 0x2a1a298c50706c2 0x253c377893b14ae 0x1d2c5c04a57918e 0x295c0f583ff0c0a)) (q (w 0x4b40ac4605929e 0x15dc30288e703ae 0x2dfc1b0831914ba 0x14dc28b46058a0e) (w 0x141c56e85378c0a 0x14de28385368c0b 0xd345388853157d 0x1bdc19688c7076a))) (q (q (w 0x14dc06c835301ee 0x14de611805686a7 0x2892081c10300ad 0x1bdc3b14a2589f2) (w 0x3d607a80568ec7 0x119219ec33d00ad 0x31343524a5781f6 0x1544ef4a5d8d06)) (q (w 0x19ae3a3866a957f 0x3b4a156c2ad16e9 0x279a560c1c301c2 0xed446a8577014e) (w 0x1c8c1cb8d4d00ae 0x1bbc380885313ea 0x15d40d340a781f6 0x57a563c0a71392)))) (q (q (q (w 0x2b2e07d85750796 0x221c1ed857714ed 0x2b1c0098acb1392 0x161c2a08a1114ae) (w 0x23d40eb85430a96 0xf6a565c5890b16 0x333c4f389c914ee 0x3ec56381570066)) (q (w 0x2dfc06a80b0958f 0x16bc05185110932 0x15a058c1d70aea 0x333c0e280fd109e) (w 0x35627d84b31122 0x321c5658ac70161 0x152c2a088d501aa 0x15d42d7891f0a86))) (q (q (w 0x271c18086270b0e 0x162c47a81d70a4a 0x261448f84c90b12 0x28440ac40b18b12) (w 0x15dc4f3819b0072 0x35647a81d701ee 0x35446a83b5155d 0x272447a81d7072e)) (q (w 0x1c0431489b081ab 0x35442288691506 0x16242c589c90dde 0x15d40d380b081ab) (w 0x30aa058c58701aa 0x35624e8bcf075e 0x15a07ec21500ad 0x88402b41a786b6))))))) (q (q (q (q (q (q (w 0x8861bc8056842b 0x15a1acc35900ad 0xf1402b435b8772 0xd761ae805686f3) (w 0x41a1afc35f00ad 0x3fc02b4107868e 0x3ae075805681ff 0x15a078c0f100ad)) (q (w 0x41402b40f981f2 0x86e10d8056820b 0xf7a19cc33900ad 0xd5402b43b9868e) (w 0xcee19d805686ab 0x15a10ec21d00ad 0xd1c1134225844a 0x8ae1a3822a844f))) (q (q (w 0x15a1e2c3d300ad 0x2bfc02b43d39436 0x1276505805687bf 0x34a259cad100ad) (w 0x2e5402b40d3868e 0x282e5d080568a97 0x15a50dcba700ad 0xf0402b4ac79662)) (q (w 0x2b2e59e80568783 0x15a568cbbb00ad 0x2e8c02b4ad5968a 0x2ba61a38bd095cb) (w 0x15a3f8c7f100ad 0x31c402b4aef97c6 0x2bfe61f805695fb 0x15a38dc71b00ad)))) (q (q (q (w 0x327402b43bf877e 0x2c4669f8056961f 0x15a590cd2300ad 0x31fc02b4a5594aa) (w 0x2cc669280569647 0x15a59acde700ad 0x312c02b4b3d9b46 0x288e5118056968b)) (q (w 0x15a301c60300ad 0x26bc02b49299252 0x24ce4998056935f 0x15a5a9cddb00ad) (w 0xc8c02b4b579b8e 0x2d666d680568647 0x15a3dcc7b900ad 0x379402b477f8efe))) (q (q (w 0x2d8e608805696bf 0x15a5b3c3471c61 0x2eb402b44198832 0x216042805696db) (w 0x15a1eac3d500ad 0xd1c6174b7596f6 0x2c4e1a38b1296ef 0x16125bdc3471d45)) (q (w 0x11cc02b4585868e 0x2e3669e805688e7 0x15a457c8af00ad 0x1a8402b469d8d3a) (w 0x249649280568d43 0xf320ffc1ff00ad 0xd1c6dd43cd868e 0x113e1a3844e971f))))) (q (q (q (q (w 0x6525c8ccb700ad 0x2c2402b4195868e 0x2e5665180569613 0x3522529ca5300ad) (w 0xe2c02b4b99868e 0x9be1a3826e8717 0x15a3f7c3470fdd 0xd1c0b4455b8ab6)) (q (w 0x8fe11f805682d3 0xac200ac01500ad 0x258402b42b1868e 0x1b2e3658056868f) (w 0x15a1a8c35100ad 0x169402b49619bde 0x165e2cb80568b4b 0x15a1c6c38d00ad))) (q (q (w 0x28cc02b425984b2 0x54e0a980569467 0x15a126c24d00ad 0x286402b49999332) (w 0x74e0e980569433 0x15a52cca5900ad 0xc0c706405794de 0xbcc7524a6f8c4e)) (q (w 0x16442c5823685e7 0x27a426785d0846f 0x2f4a5d0c7050e7e 0x21641e88851141a) (w 0xfd41fd87a89747 0x2c3ad8777023e 0x36cc02d8de88017 0xfd631785bf1d0a)))) (q (q (q (w 0x26fa1fdc2050691 0x187c4e089431c26 0x1dde48f86170c52 0x5740ac80ed1809) (w 0x1c8c25780950212 0x1e144fa889102e2 0xaf443c887119f6 0xf846e589e90546)) (q (w 0x270c304893111ea 0x2b9c46a86ef132e 0x247c56c83970b0e 0x7ac3a589f10e0a) (w 0x2d9204ac1c11392 0x2ddc03689c105f6 0x15842b1837d1122 0x26fc51883110642))) (q (q (w 0x1ae450684470e46 0x19341f0879f13ea 0x2dac42e885310a2 0x2544a187010f7e) (w 0x23542c383970e0a 0x7ac57389f115b2 0x265c48f853d1166 0x7044e486ef0e96)) (q (w 0x2564e380af0eee 0x2545b681eb0fe5 0x3ab204ac9c7123e 0x24745fb42fb81c6) (w 0xdc413985108c13 0x157c053451182b2 0x386c4bf8d030796 0x1a64288868b01f6)))))) (q (q (q (q (q (w 0x2724382891f012a 0x107453d80a78382 0x235442189488797 0x265c4d082c90abe) (w 0x2352288c6ef0986 0x157c2bb8723076a 0x8b42df8cae8eef 0xc0c537826b1976)) (q (w 0x13d44d8889100da 0x10cc55787770b5e 0x2c44e086fd0a22 0x1a0c3cf89f50b0e) (w 0x21744298b6b0cfa 0x250c41d86270cea 0xf8404a86990dde 0x7044e487050812))) (q (q (w 0x16e434f87c08607 0x18e42c5864f187a 0x26c41fa88f5137e 0xf2c268840b0606) (w 0x107453d89971386 0x1a640e089c90dde 0x270434186810cf6 0x2352181c0950cfa)) (q (w 0x3014307897f01ee 0x270c6ec89ff137e 0x19ec0e089c9132e 0xf2e04a867d1382) (w 0x23541fac0f71459 0x1cbc25287bf190e 0x27d44cb89c30f46 0x1a04377870110a6)))) (q (q (q (w 0x60469645118d06 0x1dc4391834d0caa 0x14441d0832f0d3e 0x161c39d85af0606) (w 0x107453d89971386 0x1a0440c885d0ece 0x19f44e080150eee 0x1c14380885313ea)) (q (w 0x7044e480950dde 0x23d406c8e548607 0xe8419783f9069a 0x27a41f080a70a22) (w 0x1d9c20e8a7b0606 0x1c044288a0d10ba 0x540e089c90dde 0xc0e04a867d1382))) (q (q (w 0x295c28a868b1b31 0xf8405388231dba 0xc0c2a080b113d2 0x107453d80150eee) (w 0x214c4fa87050d32 0xf2c4a18851141a 0x7044e486ef0e02 0x25433e89c10dfa)) (q (w 0x235416b8118814f 0x26fc307864f187a 0x270c1e58943014e 0x214c4fa8095132e) (w 0x7044e486ef0e02 0xdfc6268e3c814f 0x1c746aa86a31be6 0x21641e8885313ea))))) (q (q (q (q (w 0x21445068a310cea 0x1c143778701094e 0xfe420087a28607 0x134409437f8ba2) (w 0x39540d98b8901da 0xdfa1e5c12b0dda 0x23d41bfc58b0b22 0x129c1f085870796)) (q (w 0x283405386751462 0x1c04429885113ea 0x29ec4cb89c30e0a 0x27243778095083a) (w 0x386c68180a78382 0x29ec04a869901f6 0x189c05343cb883a 0x5740768c051286))) (q (q (w 0x2541e5868b02b2 0x145a04ac41d14f6 0x29e28483471b5e 0x119c2858cf91025) (w 0x107453d851d0a2e 0x84c11982f28797 0x1ec4247878d0ebe 0x37c38386550846)) (q (w 0x235439387230e4a 0x157c2ba85771392 0x335441184c30796 0x1a644cb89c30b86) (w 0x214c4fa879f01b2 0x21743b3834b0056 0x220419686f30e02 0x12da179c09512e2)))) (q (q (q (w 0x26fc10089c90e92 0x36434c841d14f6 0x25c438088531102 0x22cc17980950de6) (w 0x2841878ec285e7 0x15cc03e8edd09ea 0x266438d8603172a 0x33e45fa81531026)) (q (w 0x2abc4e7897f02b2 0x29ec48f82f30f5a 0x29a179c8b3083a 0x2544b882f30ace) (w 0x28ac41140a79166 0x36720bac74902ea 0x154c0bb42f38de6 0xc3e2838a9e82ef))) (q (q (w 0xd5428d84bf0bbd 0x13621aac4630dd6 0x3ec43243cb873a 0x29c44fa84288847) (w 0x193c18144298dee 0x214a26cc67d097f 0x3841da87010ec6 0x15063828e0a8a23)) (q (w 0x1d4c3fd45538666 0x2dac2b085ca8b73 0xf6a2e5c3db0cea 0x172e1d785cb0ac6) (w 0x207c1b286d5183d 0x177e42e88510f8a 0xecc13382a902e1 0x8d42ea4639840a)))))))) (q (q (q (q (q (q (q (w 0x38dc6c18e348d47 0xe1c4be46ed90ea 0x1ada383c9011392 0x1c960e088ed070e) (w 0x63c51584b91db5 0x38dc0ed8b070e92 0x24344b48e350aea 0x1c1c392897111d6)) (q (w 0x1544de85390e4b 0x14e405747258e4a 0x10041fe87248e4f 0x3b72392c2c507e2) (w 0x141c71a8d5d085a 0x1d8e29e89828ea7 0x2be23b8c10b0bed 0x24a22f4c46b0bd2))) (q (q (w 0x1b7c0d3477783d2 0x177e11a85de8f1b 0x8ce119811706d1 0x1dea3d1c20511b9) (w 0xe9472647c18b22 0xa2e3b3828b1ce6 0x1c8c65e84af0cbd 0x25fa32fc3a90dee)) (q (w 0x1fee3d68603180a 0xf4a41dca7b155d 0x83c39148438abe 0x1c144a186ef0c52) (w 0x1fec421820f9362 0x1fee1e489c9072e 0x8fc4098a7b19f1 0x1eb43fd86eb0a16)))) (q (q (q (w 0x9b23fdc9851076 0x2904593426d837e 0x157c1e1483b93ca 0x210e2858c8e8787) (w 0x2352432cbc31711 0x21d606c80f7135a 0x15d467c84230fe1 0x30140af48dd8f5a)) (q (w 0x2fd2486c7ad0c06 0x25c2494c7ad123e 0x272434586ef150e 0x26c431488dd02b2) (w 0x250c3fd87ad123e 0x237649488d5121a 0x67446e8b5910c9 0x21941cb8aae90cb))) (q (q (w 0x23765bf89c890cb 0xbfc0368e0d0dde 0x5544d888910c52 0x80c11286eb1026) (w 0x1eb41af835914a6 0x1eb463341558ff6 0x243647a82251422 0x24a647a8a1118cd)) (q (w 0x1cac2af820f1391 0x24a4233847316ae 0xe5c4868ae512c2 0x23d43d6825f02aa) (w 0xafc395867682ab 0x119c2398b5716c6 0x2b940d3835512c2 0x28440ad420f843a))))) (q (q (q (q (w 0x2c443018c05041e 0x5563d681551286 0x30141f5832b19d9 0x180c4b881a7072e) (w 0x1eb45a2821d1622 0x55443281b70ff6 0x18a43778a86841f 0x2dfc4d888d51392)) (q (w 0xe344b0897117ea 0x5543fd87ad123e 0x22421aac20f1286 0x1fec31481e904da) (w 0x83c4a1815510ca 0x26c4136c3550406 0x29dc46e4355872e 0x1bbc4184473883a))) (q (q (w 0xf540ee89c91122 0x1eb423987fa87ab 0x26c4314826d07aa 0xd64375833912e2) (w 0x2194107894306aa 0x5563d687fb02aa 0x57a107c33d06b1 0x424472426d81ea)) (q (w 0x11c19a811e86ab 0x18642ef8ab506d6 0x1e943bd8775046a 0x11e1f6885d0f8a) (w 0x47e4df84d71ab1 0x234219ac1db0d41 0x142441943d58aee 0x1c6457e44738a16)))) (q (q (q (w 0x2e0464987f689af 0x2aec2aa87f68a13 0xd422aac903128a 0x1bcc3778603966a) (w 0x1d2c2ca85088d43 0x24e449d8d7103d6 0x14265b589eb07e6 0x128c0db82f31275)) (q (w 0xd4a3bacb350a4a 0x161c0b989390a62 0x28343ba894f0a12 0x141c463870110a2) (w 0x141c43b41738d42 0x28520b9c17306a7 0x24e437d860515da 0xe1c51a859b025a))) (q (q (w 0x141c0b988e70a13 0x1426283850882e7 0x14c43028aed19e1 0x14c453589468c0b) (w 0x2834302858707fe 0x239c350870110a2 0x14c60b9894d0a12 0x251c21f8add02b1)) (q (w 0x214440f8a0d14ce 0x161c684846b0e02 0x24e46b886ff0266 0x5cc4a686a10a62) (w 0x24ec182831a8a63 0x7a40f588c7110a 0x5cc4a6853103c2 0x5ce28488e70d42)))))) (q (q (q (q (q (w 0x155437d81330859 0x5cc4818d030632 0x5cc29e88a482e7 0x11cc28b41739282) (w 0x5cc60c89428633 0x14262c08cac82e7 0x3222298c6f31b19 0x6ec2aacbd907e6)) (q (w 0x126024823c8c0b 0x23f2350c3991da1 0xa94566477587e2 0x297452882568fef) (w 0x2144506881f0cfa 0x123a3fdc85907a2 0x24aa418c58b0b22 0x1cfc3b586cd0fba))) (q (q (w 0xb1c12b483398fa 0x11450442c7989a 0x38042eb404595ae 0x1cca2ebc67d0d9e) (w 0x1b3e38186cd19ba 0x29ca035c2af00d5 0x3aac22142af8af2 0x21962cc81348e67)) (q (w 0x38dc43bcb8f0a5d 0x21942d684d1026a 0x15d451581e51342 0x141c09a48658e92) (w 0x21962ba88650a2e 0x21da2d9c59d0b65 0xb242d6851709a2 0x22cc2cc8e370a0e)))) (q (q (q (w 0x15d44d0886500aa 0x1ffc46748658e92 0x1e6446187ff933e 0x1544d88507031e) (w 0x21de43286070e92 0xe3e49e80d3071d 0x15416e82fd138d 0x16143ff8b72910b)) (q (w 0x22142518e35031e 0x18a430f862502e6 0x21dc30388650e92 0x6c00b81428fff) (w 0x17d434785bd160e 0x10e446786c10c6a 0x1cd427c8a8b0b6e 0x16f62bc87490cd2))) (q (q (w 0x5341e7801d020d 0x141c3768a7f16fe 0x17d677387491c6e 0x1ec36082e316cd) (w 0x16f47668cb50542 0x10e40b483cd1906 0x161421783bd079e 0x1bb42fa8b7f031e)) (q (w 0x1fcc71a8e370a0e 0x15d402a866b1dce 0xb8e432874906c2 0x208c25c83971101) (w 0x141c5bf818f01b2 0x1ffc43287491c6a 0xf3602a87f305c6 0x1d24398870f02e9))))) (q (q (q (q (w 0xf342ba82e303d6 0x2dfc076809a82eb 0x23c411847316ba 0x16dc2118ccb09fe) (w 0xef41e78b07096e 0xf340f5857502ea 0x1d2443282e3053a 0x1e6c3d68418811f)) (q (w 0x320a04dc08f03d6 0xf2468886691b1e 0x23c2ba8a550dc6 0x26c3f941758e92) (w 0x284c22a409b80aa 0x38d471b84b91722 0x1b8c0ba829d0136 0x1d242ba8a550db2))) (q (q (w 0xa82047c08f0792 0x26e2488cc50142 0x2865ba86eb07a5 0x3bf20bac1d70a49) (w 0x17dc504879107d2 0x2f61968005017a 0x3dc28b85250581 0x2672160c1e10afa)) (q (w 0x15d470f87310972 0xe9c16088d485c7 0x4d429c86b71166 0x28411143bd872e) (w 0x23c2ba8135077a 0x298c47a40a1872e 0xef62928175036e 0x224408481e902b1)))) (q (q (q (w 0x271c39b83051336 0xd8444080d9077a 0x1c0442e87c50faa 0x23c4c289bf0de2) (w 0x279473488f4877b 0x21402b88d50fe2 0x1c0442e87d5077a 0x14f4378861f1166)) (q (w 0x247c4c289bf0aea 0x15e29c808f0142 0xbfc4e38eef1121 0x185417140858602) (w 0x1742050c7450a4a 0x6ec0c4818708be 0x10ac05884c711aa 0xe5c1f685270582))) (q (q (w 0x21405089c70e6e 0x1f5440c8a0d07a2 0x214c428885b10b2 0x1544e1811f10ba) (w 0xb743788361019a 0x15c0b986290d6e 0x15e29c87f3011e 0x1e7428e89171465)) (q (w 0x2161c687ad07a6 0x2b5a050c67d1529 0xff44f98a0d1cee 0x112c09c882a8163) (w 0x30941f88b5a823f 0x19f46e48e45094e 0x27d44b58851141a 0x22c20c3c70510a6))))))) (q (q (q (q (q (q (w 0x185c45841898c3e 0x47a171c8b70583 0x3a3c08fcb5f16a6 0xb8e19c82e3002a) (w 0x27ea08fc339023d 0xef633e881f141a 0x2cb2017c02f1671 0x22fa1e4c6ff10da)) (q (w 0xe0a1e7c1c112ca 0x32c43bc8167065e 0x22dc39f85bb0d0e 0x21a45a88a0d1036) (w 0x1c8c6db886b10c6 0x119428e855f0ace 0x2d4c01b8033076a 0x22e40f88a4511f6))) (q (q (w 0x102c44f840507c2 0x1c144518dcb0546 0x141c0e088bf0dea 0x59e45a88b10c3e) (w 0x10662d689670d81 0x36dc22e85670a29 0x139c27c84f30912 0xc440b189070832)) (q (w 0x19ec4fa87e3117a 0x19d4429885b0c1e 0x22740b381730e02 0x162c12982c908d6) (w 0x20ac1e785870b22 0xf2409c814106de 0x1bfc28388b10c3e 0xf8445c88a303e2)))) (q (q (q (w 0x1bd4205889f080a 0x59e0e088bf116a 0x163c29c8b87015d 0x227c1f081671166) (w 0x70445f88b50816 0xb260c488b482cf 0x22fc3a58a7516d5 0x136445e436f8b1e)) (q (w 0x7c445b8eb30e96 0x22fc45a81671172 0x19cc16143c98382 0x85c01b802d08ca) (w 0x141c12586bb0db6 0xb5c598889c805b 0x1c74429860f0abe 0xb40b987011292))) (q (q (w 0x1d2c45e843f0c9e 0x1bd445c81f10c3e 0x22c428388bf116a 0x10dc1b788b30792) (w 0x372c1f081670866 0x704205889f1146 0x2de42338718805b 0x141c5a88b2d04a6)) (q (w 0x2dac2c3858f1166 0x1bf44518ca11d22 0x1af43148824806f 0x30c431680af02e6) (w 0x1a643a583110cce 0xde45185bf006e 0x13cc37f850719ed 0x161c2c786c11166))))) (q (q (q (q (w 0x185c33a8b6b0cf6 0x1d2c1888667015e 0x59e45b88a30d32 0x59c45e8f05151d) (w 0x22fc0168037116e 0x372c205889f0382 0xf8420484051146 0xce40818358805b)) (q (w 0xe5c1d783a9113a 0xb445586ef0e46 0x14dc45940378e0a 0xea444e81679daa) (w 0x172a10bc8ab075e 0x12bc69681bb1daa 0x150c10b89fd0e3a 0x27d433a8685006e))) (q (q (w 0xb045b5870110a6 0x1bbc1f088b903e2 0x5ca01bc02d1156 0xb4408f835f158a) (w 0x1dec4598103189a 0x1e7c5068ed5113a 0xe5c1d7839d075a 0x133c42e885108a6)) (q (w 0x2dac33a87010bde 0x22ac37788b903e2 0x22ca08fc8b70e0a 0x320210bced505c6) (w 0x2ab442284af0312 0x28344fa8741197a 0x1a2421287cf0fa2 0x22e40f882870596)))) (q (q (q (w 0x6261d487050dde 0x19342e48d051169 0x5fc1c142c38406 0xb0c65e8a1d10d6) (w 0x1bbc19789630a62 0x172477d417f8752 0x109c65e8aad0cbe 0x21e443887d513ea)) (q (w 0x1eac26788350e82 0x1bbc45c817f0ef6 0xea445b88bd0e0a 0x3764164417f88a2) (w 0x1f54212826502e6 0x1c141618cbd10d6 0x15943d342658752 0x133c401874110e2))) (q (q (w 0x1dec3d5848b091a 0x22e40bf826512c6 0x22dc45e87050dde 0x11440c4867b0752) (w 0x206c6ec85d282ff 0xbe4154886902e6 0x34b2154c4250bf2 0x32f442284af099e)) (q (w 0x28344fa87a70e82 0x117415487cf0fa2 0x7c444e85770a3a 0xea438286ef1172) (w 0x26ac3a042a98cf6 0x2adc50685610ac6 0x1bbc35881bb0f9e 0xaa2171c3a90e0a)))))) (q (q (q (q (q (w 0xd2c1a486d501b2 0x103c44f82e304ca 0x19ec0c4817f0546 0x22dc37788b91146) (w 0x47c10b84510752 0x7c401688ab117a 0x65a0bfc03707c2 0x36dc20b8557070a)) (q (w 0x78c35f84df05ce 0x21ec0ca84fd010e 0x22ac0ce81bf169a 0xe1c1114087836e) (w 0x2274043889f0313 0x157c1a48efb01b2 0x2ab4176864d0586 0x27d42128427197a))) (q (q (w 0x1cfc43c88710faa 0x85c1d4845102fe 0xdc45b811f0c0e 0x1bbc38b83e1117a) (w 0xde382802d1156 0x29d47828b8b1d21 0x47e29b889c810f 0x5445988b50746)) (q (w 0x114c45b89f51daa 0x133c33e868310a6 0x21c5b586750e02 0x22e40f880370d32) (w 0xb445586ef07c2 0x21e58b8722806f 0x114a0bfc6ef1ba5 0x150c2c9419587da)))) (q (q (q (w 0xcb40708530832f 0x88e31186b8842f 0x996668829913ad 0xa6604781c112e1) (w 0x1bcc09a83d31165 0x5d43f942a994c6 0x26c431482a911ea 0x334452786e3072e)) (q (w 0xaa63a28575036e 0x25c4161c0571361 0x5cc154852485c7 0x1d142ba82e304ca) (w 0x5ca132c299130a 0xa644c282fd0552 0xbcc46a42a98a4a 0x21447a81b703c2))) (q (q (w 0x247c2ba81750a4a 0x25c44df861f083a 0xb9e4d882a900ae 0x5640af81531421) (w 0x26bc49942fd8f5a 0x165c0ce8aef028a 0x25fc17e815919f2 0x55453d80950f5a)) (q (w 0x1b9c4bf42fd883a 0xbf428387ad191e 0xd6c0bb8b228623 0x14a45908455078e) (w 0x1eb45598a1b1446 0x1eb40f58cf882ef 0x5dc233831086df 0x5de17e8a1b06de))))) (q (q (q (q (w 0x5ca17ec5870f2d 0xe2c26b4285850a 0x87610e81728623 0xdbe46087971195) (w 0x69a0bcc179124d 0x234a1c5c0eb067a 0x1cc2d343a39e12 0x83e075820e8793)) (q (w 0x57a1e7c13315a1 0xce45ba44058a96 0x56457783588813 0x7ac0bb851f19f2) (w 0x75467c84848833 0x10640ea84050832 0x57c01885a6880b 0xcec5ba441999f2))) (q (q (w 0x10140f5874b088a 0x13d4761440586be 0x8a428c8d631dba 0xb943bb8347167a) (w 0x3444e78b5d15aa 0x147c0a28aef0036 0xd6c1bc83c702ee 0x7ac0ac8cf9080a)) (q (w 0xc840d6844681a3 0x56406881d302c6 0x33e403e40d183d6 0x58e0f5897f0b2e) (w 0x26c41140d181a2 0x29643f88cd50b56 0x25fc1a3807500e2 0x10ec3a5829d02c6)))) (q (q (q (w 0xd6c1bc83c701a2 0xf22038c1eb080a 0x1d2c4bf89af0b2e 0x26bc0a2409b80e2) (w 0x7ec13a8af501a3 0x273a0a2c3790a3e 0x3420b1c66f103a 0x101a068c1770a3e)) (q (w 0x9e422380d10a52 0x57c0ac814502c6 0x7ac1bc817719f2 0x1c620280710136) (w 0x4bc2d3815312fd 0x7ac2948b6d024a 0x1eb40f5815900e2 0x1ce039817280e3))) (q (q (w 0x26e2bd84f919f9 0x29c44fa80871b0d 0x215c30940878dee 0xa040b940d1902a) (w 0x58e6ac89b2828b 0x5de09881eb02b9 0x2b5a0d6c76705a5 0x1dea0e9c7c512aa)) (q (w 0x9e63228275899e 0x26fa140c6d11526 0x189430f89c70552 0xc863928e3285cb) (w 0x38321adc4a914f1 0xac17540438086 0x2e821e4c04505d7 0x245c4f34405941a))))))))) (q (q (q (q (q (q (q (q (w 0x101e092812f003e 0x108e0e181bb113d 0x108e21184e31139 0x23c40e2807510fd) (w 0x1d443e442f9182 0x10bc0dd81bf003e 0x56467c815f024a 0x3952217c7ad036e)) (q (w 0x562217c42f0f5a 0x10ce21780f5036e 0x5442198153080d 0x10bc0be841d028e) (w 0x6dc21780f502be 0x10bc0de8166885f 0x14dc29d88f482cf 0x59e0b3842f113e))) (q (q (w 0x1044582813b049d 0xefc0b5851b0f1a 0xce42bb810303fe 0x5ae0b386dd02fa) (w 0x69c24e813b0499 0xce42bb810303fe 0x4ee0b5816702fa 0x4ec0e1853d11a5)) (q (w 0x10bc09d84230312 0x59e02a88d48277 0xaba0b5c53d11e5 0x1544b841898e8a) (w 0x93623585de83ff 0x17f44fb86ad1a09 0x1d2c0f586fb1756 0x281c451815102f2)))) (q (q (q (w 0x7f4582845b0b4e 0x14f40bc424f88aa 0x11542d3824f0c5a 0x33f459f424f9096) (w 0xabe2b985a70e96 0x1154157853d02a1 0x93c76684691096 0xabe71a824f8a9a)) (q (w 0x203c15780551025 0xefe2c189ec855f 0x28ca137c64304dd 0x1bdc4b1442380e2) (w 0x10ce0ec8520885f 0x13320ecc1d90b65 0xa7449644378dea 0x10e631e882c853b))) (q (q (w 0x22ba21dc1bd1a4d 0x1a1c32844458752 0x115637889588897 0xac222fc63f1585) (w 0x6ec17942b182fa 0xb1e16582c685e7 0x10a2242c68312ad 0x1c404244298752)) (q (w 0xf6007803c810b 0x2c2221ec6f90879 0x1c14727448988e6 0x12760ee89108917) (w 0x1a254c6c70d9d 0x7c40054007840e 0xb5e16b86b88017 0x5ca189c31302e5))))) (q (q (q (q (w 0x3f40b94315862a 0xc2e185817281fb 0x5ca18ec31d02e5 0x18bc0b944b78c66) (w 0x133631881728973 0x5ca18fc31f02e5 0x1e40b9430d861a 0x1de03b817280f3)) (q (w 0x5ca10dc21b02e5 0x9140b942438486 0x91e1238172848b 0x5ca125c24b02e5) (w 0x87c0b942198432 0x9261248172843f 0x5ca13ec27d02e5 0xa0c0b9427b84f6))) (q (q (w 0x5ce13f81728507 0x8a212dc25f04b5 0x97c113422984be 0x9fe12f8326844f) (w 0x1f2193c25f0c6d 0x18f42b7407d84be 0x1e5c0848cc284bf 0x41a26cc8f10baa)) (q (w 0x5c2083cb3915e6 0x2cfa26fc3b30f46 0x169c316884b0be6 0x41c49184d889c7) (w 0x116422b82af049e 0x205411a86070932 0x12dc316881709c6 0x286c59f44d98b4e)))) (q (q (q (w 0x1366127884b09b2 0x352271c21d0bb9 0x1074377871d0a6e 0x127c24982af0e2e) (w 0x93c2ec864d0932 0x2cfa06ac4d908b6 0x35606a880b00e2 0x17742ec82bb044d)) (q (w 0x93c22d80d50577 0xc7414140d589b2 0x146e12586008a33 0x148644580d51095) (w 0x80c16987b715bd 0x177432680d90abe 0x184c1488b390a2a 0x126424f8459055e))) (q (q (w 0x136429084e314be 0x106a22cc45b049e 0x7ac223844915d2 0xac4405831d0e96) (w 0x93c50d89e7003e 0x187c15787170b4e 0x23c422c87f91096 0x184c1b084571246)) (q (w 0x136625b85dc88b3 0x7f40bc84cd04f9 0x204a0fec14703f6 0xee222cc53908b2) (w 0x11242238385870a 0xee64f381eb0e96 0x136442581fb08b1 0x7ee22d824f0b4e)))))) (q (q (q (q (q (w 0x51c0a8831d03f9 0x202c4e2884683fb 0x1bbc176831d063e 0xed40fd87f90c3e) (w 0x169c42589e7003e 0x23c222cc2af049e 0xabc30989230562 0x14e440944d988ae)) (q (w 0x7ec3fc861f09b2 0x93c42589e7003e 0x3aaa0fdc5a703fa 0x204c309892306c2) (w 0x1d2c1dc84470a72 0x11640fd880b03d6 0x169c0fe84571096 0x7ee1578717049e))) (q (q (w 0x88c1da89e7003d 0x1bbc127870110a6 0x5e200fc1fb055e 0x1fe406a82bb0c5a) (w 0x116c12785a7003e 0x212c40981fb028e 0x7e14b81fb1116 0x124c24f84990911)) (q (w 0x1c450d81511026 0x7e0a3824f003e 0x146a06ac4b709c5 0x93c08341518dfa) (w 0xeea083c507003e 0x2a841b884410486 0x5e61b0813f0816 0x111a083c1070a99)))) (q (q (q (w 0x313405941fb863a 0x7f600f8a5e8167 0xdac19982d10501 0xfb4322843706ce) (w 0x325c3b9424f8e0a 0x9543fe428197fa 0x8640b942558492 0xcfc1bb4297862a)) (q (w 0xa5e72f82970542 0x1bf42df805b00a6 0x2ff43b982810c52 0x24d44088255137a) (w 0xabe29e88be84ab 0x24d437e85bf052d 0xa5c09982ae852f 0xee635d81fc852f))) (q (q (w 0x1dc1dc40318062 0x120414b82af0773 0x1bf42df85fd09b6 0x2ff43b982810c52) (w 0x37ea140c9bd1022 0x1c4c2ae42978dfe 0x95612a8280855f 0x1a1450b42818496)) (q (w 0xc5418682a08777 0x11661d48d8688af 0x116e33284630bc1 0x372c240805b1099) (w 0x12dc362405b82a2 0x13e4332831d0e96 0x2e402680b48903 0x2e638e89c8809b))))) (q (q (q (q (w 0x7d2244c99512a5 0x140423488490b86 0x145c3d284bd0072 0xe61cb83a10336) (w 0x7a0fac5610e5d 0x5640ae80ed0fae 0x256c39144939d02 0x57c28e80770abe)) (q (w 0x3e00780fb022a 0x7f208ac0771a15 0x127e6e7815d025e 0x12f624f87d703f9) (w 0x279c26cc53911a5 0xf8425e8d0b0066 0x14060f58df117ca 0x125c0af8033080d))) (q (q (w 0x125e0f589e701ee 0x2045b48e7b0505 0x181c5f0899f192e 0x15445f408184a2) (w 0x2042df818c84a3 0x20637e8607133e 0x127c28dc07303f9 0x124c1da800e8a43)) (q (w 0x28344c181eb0a02 0x2dac42883e107e6 0x163c3798be11bda 0x26f4382848912de) (w 0x124a007c69900aa 0x260c1f0811503d6 0x1544de8bd917ca 0x2a0c04087008927)))) (q (q (q (w 0x3c125849310e6 0x23cc02a848912de 0x147c34c86f30a72 0x26f2007c9811daa) (w 0x1bcc29c80551c92 0x3e00784e10c22 0x36da040c21f04f9 0x2e22244c5670ae6)) (q (w 0xb5a249ca090212 0xa6c1bf42d78c9e 0x2a9472284a707fe 0x283442989f50cfa) (w 0xdfe382870110a2 0x1b34270c5130a5d 0x11bc39f81090b0e 0x21743e283ff1412))) (q (q (w 0x1c044288a0d103e 0x5da280c67d0de6 0x5041b8417780e6 0x357402e45138492) (w 0x17637f85071a12 0x260a292c07902b9 0x70445441af835e 0x14a607681fc8a4f)) (q (w 0xd3a2a5cd210a2e 0x7f22a6c0dd0662 0x34a22abc1290246 0x188437883a90d72) (w 0xb5c4298dec8abb 0x118c28e45658c42 0x86c1c6456f8b02 0x36410088528af7))))))) (q (q (q (q (q (q (w 0x2c62100c8811ab2 0x15f625c85bf043e 0xd622c0cd21171d 0x30da2c1c5171562) (w 0x21443e28a0d149a 0x36d22c2c3ff10ba 0x161438086c71bfe 0x21222c2c3ff021a)) (q (w 0x163e40f8a0d0bae 0x6ca2cbc073144d 0x115a0d9c52f09ba 0x169e14b8283067e) (w 0x28345358c770711 0x16b62338a1a8b57 0x3a822d9c1b712a1 0x283412745b78226))) (q (q (w 0x214c42887c513ea 0x388424f424f90ba 0x3e410d835e893f 0x174e2838ce88b7b) (w 0xba2eac0531a11 0x13c2ea402f8066 0xee612583b8809f 0x1c6c19e821d034d)) (q (w 0xdd416f825a8bab 0x96e1a081390d76 0xdc41bb85510505 0x12ce10e84b285bf) (w 0x35e285865301ad 0x142e1f68ad30bdd 0x278465c81d31931 0xcb41b68045084a)))) (q (q (q (w 0x1d9c3e287d507d2 0x15461d08ed083a7 0x19542178937091d 0x12bc21c442f8e5e) (w 0x92c25c8c96891f 0xe743c381c88baf 0xb7c0a241c9875e 0xfc43438a36828b)) (q (w 0x28c414a880485bf 0x16ec5b2873f142e 0x8342e742958e0a 0x196c5a786f70cb6) (w 0xd5a2e7c6f70766 0xadc115435789a2 0x13341238e5e856f 0x1f1411a890e848f))) (q (q (w 0x1346428881f10ba 0x4c00c801d03f9 0x15a62bc85690bb3 0x1b603682ff1c5d) (w 0x2922bcc59917e5 0x313c49182d905c2 0x166423c84e51af6 0xb660e0896e814b)) (q (w 0x17a426842e1811e 0x21743e283ff0bbe 0xd5e1ab852c89a3 0xfe260803f044d) (w 0x41a113c1eb0891 0x4e009801d0032 0x1b0200ec24500f5 0x240203dc4f90cda))))) (q (q (q (q (w 0x9164ed897d122a 0x1762224cc930bb1 0x324c2d884f30ace 0x1762260c1eb0ab2) (w 0x22b416a84e59702 0x45429044f983b6 0x1122290c1eb1be2 0x1762224cb8114fe)) (q (w 0x1762296c2d50b3a 0x7ac5c08b830136 0x9f45248e028137 0x133418e82270a42) (w 0x7ac2608c930a5a 0x8643338d048ab3 0x1cc03b81068433 0xf7a2f0c3410bbb))) (q (q (w 0x3ac56545e981fa 0x1d6c58540eb824a 0x9240a086ca8beb 0xf161e285e88bef) (w 0xd840668c150be9 0x84c3c5882e8bd3 0x12b62a284ac8beb 0x197a2a2c07703f9)) (q (w 0x7144fe45f58bea 0x45c11d89088c03 0x149c45f461388e2 0x154421c84288a4f) (w 0x9b60f0826c8853 0x1fa41cf8eff0ea9 0xee40a246158ef2 0x16fc062824b0266)))) (q (q (q (w 0x1d8c45546238972 0x57c09185dc8c5f 0x22f431288b08247 0x18ce0dd884e8c63) (w 0xdb20eec1dd1959 0xfac1178a090b6e 0xcb43e28233164e 0x3fc5e3835c8b6f)) (q (w 0x18d619d8afa81ff 0x1d9c19688550961 0x12c6379870110ba 0x2c103802305a5) (w 0x1eec1db82350226 0xcb411987670f3e 0xc0421d400b8f8a 0x10ee5c484bc8047))) (q (q (w 0x3cc1d6813b181d 0x22a2079c85d0faa 0x1c7a25ec96900e2 0x1c445a4637865a) (w 0x197e1d08c448ca3 0x1902328c651130d 0xf8c3b387c50752 0xea41b6464187d2)) (q (w 0x1e0c1cb84d28ccb 0x358c28a80d90976 0xcac25645158afe 0x199e09b81fc895b) (w 0x6c008801703f9 0x13741a284828023 0x6e0d7898e802f 0x240447088d1150d)))))) (q (q (q (q (q (w 0xd16379897d1322 0x17d226ecbef1629 0x190433245f593ea 0x77607b81dc8c83) (w 0x31aa00fc0fb003d 0x2984083466b9dba 0x1eb46b141078e32 0x3b844e9466d8a0e)) (q (w 0x774335851d072e 0x261a0eec5d901ee 0xea450f451d8d72 0x1536109854c8cd7) (w 0x1772337c40b0a25 0x133412585a70d76 0x8ae25b822a8b4f 0x190c31f86450535))) (q (q (w 0x1a265d986a48ce7 0x1a22347c13f113d 0x3a82344c3e10e76 0x1bcc1f6836d008a) (w 0x2a12356c7c50e9e 0x4cc34746bd865e 0x1afe62d81208d1f 0x1dea2d3c0110b4d)) (q (w 0x5a42e942cb8596 0x12e42ed4169971e 0x1b1e04388708d83 0x103c150833f06e9) (w 0x168465246cf8022 0x27cc6fa85aa8db3 0x87c0b946e387da 0x13d427d85d882e7)))) (q (q (q (w 0x13ee70288ea89eb 0x1bb43a281930891 0x283451b41939bbe 0x1be65ce807c8dcf) (w 0x1762387cb4d16f5 0x1d14512818f0af2 0x16062c085168e27 0xfea292c1e90a49)) (q (w 0x62c0fe43fb8766 0x15f40fe418b81de 0x1c6628386fb1afe 0x35fa0bcc1cf02f1) (w 0x166418741cf8df6 0x351c040430f8b2a 0x1aec2fe847903fa 0x16fc1258151018a))) (q (q (w 0x164a040c4b90dfe 0x794224415188da 0x1cd65b28a3088db 0x57c0ac81270bb9) (w 0x5dc08a85288e93 0x1dce3a584488a53 0x1b3a04dc74b0135 0x5e409f83130616)) (q (w 0x2a9c6c341798dfe 0x5b401a46cf8dee 0xecc3d240358022 0x43c2f4416d8742) (w 0xa822f4c3ed1336 0x444e742a18022 0xf0600883c08def 0x245a3bbc011168d))))) (q (q (q (q (w 0x4424c47878022 0x1e6e0088b788933 0x1ee23cec0111a85 0x446e547a38022) (w 0x103e008840e8f4f 0xe523dbc0111d11 0x4438a43958022 0x1ee60088b8c8e2b)) (q (w 0x1b823ebc0111249 0x4439446e18022 0x32600880c88e53 0x12722d2c0110b49) (w 0x4419a449d8022 0x132600884c8866b 0x212203c011080d 0x4402d40858022))) (q (q (w 0xc46008831080b7 0x115a24bc011092d 0xbc14240118022 0x6c2017c4b7043e) (w 0xafc02680b50152 0x111c20587a7057a 0x1d2c27e81ed0eee 0x15d41878712809b)) (q (w 0x6c607685dc8153 0x87e096840d1566 0x9ea15ec0fb0b51 0x269423f815b0076) (w 0x7ac3b9403b8bba 0x37c07283d6857f 0x1a3405243d7865a 0x56407485dc814b)))) (q (q (q (w 0x44c3aa40e982ba 0x166c0d94117822e 0x8c4163826a881b 0x19bc09f85d28463) (w 0x9ae6128048827f 0x20aa080c1010b51 0xe1c47b44478b52 0xc3c2b985d888af)) (q (w 0x4c46ae447f8b32 0x22b421844998932 0x10c60eb892316fa 0x237a2e9c47f1ae1) (w 0x43c23b466f9b26 0x9f44bc8284821f 0x25d41c388f88ee7 0x34e06986528eef))) (q (q (w 0x17f4147869300b5 0x12e437e824b031a 0x14cc420405b8b7e 0x16fc3604533876a) (w 0x92c25c85fc8ca7 0x28fc39045fd8b7e 0x1eda360c705155a 0x1a1c17a47a78496)) (q (w 0x1d543ad87a51ca6 0x512030c06100ce 0x133412583770bc2 0x3b400f40678dfa) (w 0x5ca04cc099003f 0x13dc04f40ed896e 0x165c00f8158813f 0x2dc04c815882e7)))))))) (q (q (q (q (q (q (q (w 0x2660eb831f00f2 0xbd61f788a70bb9 0x75c72a81b1093d 0x13de09285dc86ef) (w 0x101c453849d0a2d 0x7840be849b007a 0x2a8a24dc0f713ce 0xc4c33b4597838a)) (q (w 0x127a189c2850bb6 0x10ea2edc1e900f2 0x48c07445e18256 0x7f2091c0f70396) (w 0x1c1436341cb9086 0x137233bca3d0752 0xd8406687a51c9a 0x1b1e0228e4c89bb))) (q (q (w 0x52637981490699 0x17f2153c2a71c7d 0x20402d45fd8dfa 0x2060b388e080b7) (w 0x277c322808f1315 0x59e321863f0536 0x1ab214cc2991309 0x42e3e2899b0216)) (q (w 0x1ab646583871181 0x28c462684c70ba1 0x15845d0848505e2 0x1efc28885510caa) (w 0x1d5638286f301c2 0x22ec1fc819f0705 0x283442e83a1065e 0x29aa0cfc70510a2)))) (q (q (q (w 0xc8427484eb14f2 0x283431287fb0e4a 0xab41a444e990a2 0x1c2c0a842ad997e) (w 0x28341f686450712 0x1242f641518cfa 0xa644e440498bd6 0x19f415382ac8533)) (q (w 0xab66ef8298854f 0xd344d186d10641 0xb3417844eb8de6 0x1bcc2a88aa50372) (w 0x38dc53686da859b 0x73c0fe45518a0e 0x15dc69086da8e4b 0x22fa3dbc6bb0a0e))) (q (q (w 0x1ca2293c527011e 0x166c2bb85071a62 0x1fc628380868fc7 0x38d471b86e10ea5) (w 0xc8402447f38dfe 0xc8633e86d10daa 0xed40fe81011139 0x6cc043813d026e)) (q (w 0x35e2080c7050a0e 0x1f8c077889f08f6 0x1bec4d6889d0a2e 0x1d9c2838b510912) (w 0x149c4288a0d10ba 0x3bc06c851681df 0x1c042838b510912 0x11a2077c6310de6))))) (q (q (q (q (w 0x38dc3a9883f0a2a 0x347445f81091b3e 0x3bc455819507da 0x1bec28381f1065a) (w 0x21743b387c5116e 0x1bcc3808851141a 0x348408340ef8c62 0x22a428388ab005a)) (q (w 0x114c2a888be820f 0x41c17983f3113a 0x22a41c3843f113e 0x7c4379870101de) (w 0x2d4424486fb0c62 0x14e44598507116e 0x40445a40ef8a7a 0x372418183e10c9e))) (q (q (w 0x22ac2cd81db0a4e 0x7c428086e3113e 0x214c33e85e31172 0x1bcc3808851141a) (w 0xfcc37085aa8203 0x22fc4558d9f1c6e 0xe1c44f837f0a4e 0x1c0442881011152)) (q (w 0x22cc28381f10de6 0x22f4318853901de 0x1ba404640ef8a7a 0x146413e8031018a) (w 0xc612584cd063a 0x38dc5cc870f1625 0x1fcc0c986ed0aea 0xe1c28380ef0e8a)))) (q (q (q (w 0x1b143888010811b 0x2a465a8ecd173e 0x1d1471a85751c6e 0x1c62062c60705ca) (w 0x25f2080c59b1696 0x16542ec41078502 0x2b24246873c8503 0x304c22442e58f92)) (q (w 0x197a23dc7630e96 0x1236379869f147e 0x1c4a280c6f30c81 0x164424645198aea) (w 0x1bcc1d088bb108a 0x11b63a5846c8c83 0x197e35681930e0d 0x34740228ea10291))) (q (q (w 0x38c196823907da 0x7fc4be414981ba 0x1a7e35b899083ff 0x149c23689ad1139) (w 0x1bcc380885d0ece 0x22cc45580311152 0x1ab6077853d116e 0x34c18782af0bb1)) (q (w 0x86424484810542 0x16fc12380c50a0e 0x1bec35682c9019e 0x22dc45988ab0062) (w 0x6b2062c0ef0a7a 0x1c04440885d0556 0x24bc45f40d38de6 0xd444f41ad8406)))))) (q (q (q (q (q (w 0x21ec0db81bf0312 0x15c418a831f0856 0x17fc13e82c5185a 0x8b4101889d1c9a) (w 0x22fc02283970732 0x220457082d30a62 0x7c4196819507da 0x3bc45b84cd1172)) (q (w 0x21743b387c50faa 0x1bcc3808851141a 0x1bcc35040358a7a 0xcac3478d968557) (w 0x114c01b834d07e6 0x1d9c0f886f30752 0x23445f42c590ba 0xd4454824b058a))) (q (q (w 0x22dc37d86f30e02 0xaba01ac41d0a7a 0xc3c1508edd0726 0x122410c808d9a1e) (w 0x33c2df82470a0e 0x1bec07780350592 0x31429e88b71166 0x6e40d688b4806b)) (q (w 0x1d9c4fa86490692 0x14f4077885d10a6 0x91c04641ad874a 0x141c06785bf0912) (w 0xa8c0d687010592 0x3bc37980c5006a 0x14f445988b70df6 0xa442b68714806b)))) (q (q (q (w 0x33c2df8663048e 0x1852046c6fb099a 0x12bc4228591008a 0x1efc3cb83ff0e46) (w 0x2e6c05883b501ca 0x11b42248705113a 0x1f144fa85270e96 0x1c0442e885310a2)) (q (w 0xd445c81f10de6 0x22cc45580311152 0x316077853d116e 0x33c28384890a2d) (w 0x3bc06281ad8592 0xd406c88b3116e 0x11741df40c58a7a 0x2b341d8806b113a))) (q (q (w 0x1d1c04688b5041a 0x20dc3b38819117e 0x1bcc380885d10a6 0x3bc018853d1152) (w 0x3bc45580c5035a 0x36429e88b3116e 0x377c459406b806a 0x23601a80d90a7a)) (q (w 0x171c51880bf1591 0xcac4fc834b0cf6 0x227c12584390da6 0xf9c45484af051a) (w 0x122c1ed83e107e6 0xea42298195197a 0x1a6404688bf0e0a 0x22dc26688b903e2))))) (q (q (q (q (w 0x1d9c3ea803501de 0x283442989f510ba 0x22cc379870110a2 0x34ba046c06b0a7a) (w 0x2fe1d286f30fee 0x133444f868f0f4d 0x161c34a88be818b 0x21ec1a58a9308a6)) (q (w 0x109444e81bf054a 0x3141f982f314c6 0xa8c1d280bf1152 0x1f543b38a0d011a) (w 0x1bcc380885d10a2 0x22cc45b81f101de 0x3640d6806b0a7a 0x22dc07788b3006a))) (q (q (w 0x22aa01ac5390a7a 0x23629e806b8a4e 0x184c3cb875f1061 0x37c44f8723095e) (w 0xed44d680e50f7e 0x11b43a5889d09f2 0x2174429876713ea 0x7c407786f30e02)) (q (w 0x22ac01a86171172 0x14f4459808d0e0a 0x15844188734818b 0x1bcc0b887230cb2) (w 0xa520d6c3b50e0a 0x207c40d85031962 0x21ac43188690186 0x8362dd8617035a)))) (q (q (q (w 0x20842818b650091 0x21c443980c309da 0x16ec30b820d10f2 0x12b403f40c38f56) (w 0xeec658837316ca 0x207c40d822d0092 0x218c43487810096 0x24423885bb10d6)) (q (w 0x20841dd406380c6 0x19642b088730ef2 0x18c0b88723035a 0x1eac061875b08e2) (w 0x1c1430b86f30f52 0x121c0564063876a 0x1c8c50b8c5d0306 0x1dbc4fa8821034a))) (q (q (w 0x21e443888730f0a 0x1a1c2008093146e 0xed438286170de6 0x19e42cc835680ff) (w 0xdf415040918bb2 0x1a5c06c807b00c6 0x1fc048849108ca 0x2ba4010802f116a)) (q (w 0x110c43d81fd036e 0x42409c889d03f6 0x2a343a5804d113e 0x4fc02e850708da) (w 0x22a401686ff0a26 0xc740468717018a 0x22e40f880ef1156 0x14f445980350bc6))))))) (q (q (q (q (w 0x320c41f8514809b 0x17628383ed0152 0x2144506876701de 0x14f4459899b0212) (w 0x1bcc380885d0f8a 0x18e02680350c2e 0x377c0c98e3702d1 0x1fe2f180ef00f7)) (q (w 0x1bfc29e88bf006a 0x22cc45f80631152 0xf2456640638a7a 0xfb44cd8a9908b2) (w 0x1502048c3a90de6 0x227c1f982f30c82 0x283445c81f1070e 0xea41ed84af10a2))) (q (q (w 0x214c4fa8705197a 0x24445486f30e02 0x1d9c4fa80630127 0x1c0442e88530f8a) (w 0x185c45c86f3009a 0x13629e88b3006a 0x18e37988370e01 0x1bfc09c83411071)) (q (w 0x30e2dd85ce815b 0x7f4061802f1169 0x22a40168513015a 0xc74046870500c6) (w 0xd430b80ef1156 0x134151853d1166 0x22a437f807e805f 0x1f540268767017e)))) (q (q (w 0x185c379870110ba 0x14f4459802f006a 0xfcc347837480ff 0x2a5c01b85f90656) (w 0x1bfc03f88bf0e0a 0x1d9c4fa80bf1152 0x1c0442e88530faa 0x1bcc459804d005e)) (w 0x14e401a86170a7a 0x5f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,51509734987502575441508606129801043986),(5,589386673887635209275681810220122175168536),(7,86869002608693),(8,132503634845736),(9,119860593524789),(10,127008962437172),(11,69521425910060841983803551),(12,119860593524871),(13,16107700288),(14,52896666505286962776145960),(15,10268876934),(17,96718234826095207435722777),(19,1459208065542299657),(22,869299743725125656),(23,83567783092264),(24,8892371093252379959336),(27,860288144343277592),(28,20740892877221073140836270588073813452315732126463301637226540),(29,1471368593594051141723813437283897291336755015958730809384),(30,544759511011577729990475849861),(31,42540427889220429376047691204699529257),(33,49187399159698885837442717665382965284),(34,1396149973036736519),(35,282115123793457173736582692794464687374618974457413656),(36,487302628465918862921508967378575197306920),(37,130868802688602808906743815),(39,135254359744647),(42,2072663),(43,1139536064412196919),(45,8855477612801542250536),(46,7748643116132588285822398775091253),(48,1182079707477062203604678650597793804738240521),(49,563007131717378093),(51,72846303851786316103983144),(53,83571205734424),(54,89464311009560253713162257),(56,12953264180),(57,84121834545192),(59,84121834528808),(60,84122371432488),(61,76473634974203528862695477),(62,648593671881523241),(64,117658214170652),(65,8117414157133615865989),(66,120958561230900),(67,126038264890353077132386357),(69,923324795566891141),(71,16980123703),(72,7708083265303891970632565106581528),(73,34714120921378318686143136219552644353756292808728),(74,963876435411542102),(75,370272078236985594391291418254612587675654),(76,8892046799991462830120),(77,1085485720649572505),(79,4888573283318027548572236979077265),(80,111225344837137533426475025),(81,932332544510337159),(82,9445818460257509826713),(83,529896671654371745818009370648),(84,139104396026071),(86,968380035039068307),(87,106115153920072),(88,1860053720004730927),(89,7748182559818357654923888069771280),(91,8892123361184792559752),(92,76170222364662123077484604),(94,51509735024642892240254338878251638803),(95,11807303351597162471469),(100,1040457422702567571),(101,851262250169065525),(102,1491011),(103,1085494519158989007),(104,7932789082711437377590),(105,468404601373433876),(106,8892362092100639424552),(107,76171403451717285494030483),(109,4237311749177297981555786200275051154778791982),(115,20771337599837721755763337266649415684),(116,5903665252851259973672),(117,9076662876009137332276),(118,72846230033291969760895016),(119,131951596478517),(120,10000425012),(121,113948010570021857602674729),(122,86321931657268),(124,84122639835188),(126,95118829191208),(127,66497856856305024539598900),(128,1040457422433673256),(129,10537312308),(130,10000310324),(131,76170886965371529928818728),(133,8782545821619176142285521360723972),(135,807162900397206027469699883031),(136,3837215530447175655441),(138,106113140826152),(139,14647012062339440762884),(140,106115154288692),(141,1860034479222349855),(142,4828255632155160073100154185134072239816556584),(143,968357486258257944),(145,716158662682779688),(154,1753113),(157,100609676443681),(162,74357498019799896817729576),(164,318055460950880987031226324047513350385315011644039189),(166,132504910045344),(168,562204626170375739585089633839797317853214),(169,689133765310586932),(170,1031441972680376372),(176,1441187618913247257),(177,206723487694920),(179,210015043280982),(181,10603446297),(182,14610384314609596538926),(183,8080520668986331078804),(184,208915598770236),(185,5903647236797711581214),(186,139104395452569),(187,968380033025499176),(188,7932969247039175237672),(189,11806208975238779346969),(191,4612154428526923341853),(195,62642404889800862149185412791263576129),(196,139104395829436),(197,72543998776573635515793542),(198,74357793388417197140197542),(199,140754468692183),(200,14095005887903308455991),(201,139104395911325),(202,113945870644100677341995061),(203,12913148744694349021214),(204,1720442135448510495),(207,13909408013969573290015),(211,97867541938228),(212,869281050014056581),(213,4280153589037475815441),(215,12885827648),(216,689132665798303784),(217,69521425950588288814538902),(218,10920801280799883427865),(220,14020912673427523215380),(224,16980123831),(227,648557933122297881),(228,20771337530507940514334113866155491344),(229,125354258776196),(230,4280113035199211888665),(231,8523395679382683246727),(233,71946818293842180115027956176467173423),(236,1153042464778739857),(238,38093196616316380878738499795755257648471525990441),(241,122059750613137),(243,4612172442924828844057),(248,548888),(249,309071608111263740474642383307061949402243750525288452),(250,2535581007851997329148947311476765),(251,224307217989731),(252,216060880781411),(254,9798992004),(255,117659959001142),(256,37783101295547710678949941),(261,89464348029139843910254597),(263,103364361871412),(264,10773132750418941878276),(265,10773348923201055662084),(266,95118292983860),(267,11363487113620989648921),(268,1085494519158644776),(269,90718635196456),(270,125905154768936),(271,7932969233844632199208),(272,1107989974219931700),(273,126035128835747217416822825),(274,125905155432500),(275,1153027620096835737),(276,1026915284114505769),(277,72846377589229610902921256),(280,945894399795826961959371481096),(281,11437229051169969790983),(283,32040039443471537736613919),(284,1052357243690878499665100554287),(286,262460819745340580137078677510),(287,125906027847732),(288,10847144912193109417990),(289,100617059360808),(290,767598995169893507983779209257),(291,9076883578784056729640),(292,100616522227752),(293,127005875298344),(294,113948600771251126374162473),(295,933444572685569779638280314902),(296,83571205922840),(297,135254830145734),(298,9298203948879618998377),(299,13208422760010325221414),(300,138546787024920),(301,74357424376948135702872105),(302,1035927981531652230),(303,519972228317351984283084773371408185507884),(305,93089501958333012635713545),(306,1139543211238670422),(308,1052319159539228631302467412009),(309,63472868126250883775022148526333558823),(310,86321931550772),(311,1711473419906539573),(312,15237519568273140015145),(313,91819959591047),(314,33854018585813373099032620),(315,37783064393032572460245033),(316,63473111530030778348448003184524640300),(317,792724804889280552),(318,1044931881714614312),(319,8855234388183684874281),(320,122609976590540),(321,1044931881714384936),(322,1044931881580167208),(324,1612349146651205670),(325,2654369087968549681109046117004306293529295216821600927750),(326,1806001728584532012),(328,8707908163813708087502),(330,4259929638040117430992961071562445587168575532),(331,968374537145335961),(332,117656066375744),(333,7181353014),(334,8855477608954727702660),(335,127008492937366),(336,12483674284),(339,911216960371582800420218970132),(340,1139543212245565526),(341,1387144423317872660),(342,1139492077907394624),(344,37782769078488709202173981),(346,11437373169107428777991),(347,1026924629963341877),(349,70126147164355527891656745),(350,125908511039621),(351,132505581133977),(352,83569930985496),(353,1139536064412303415),(355,14094924818162213330991),(356,125354526973976),(357,33854018585804027250221100),(358,284382463092720671253175794932228728306203994301382676),(359,4612109387032487518233),(362,140752186507423),(363,126035128889807458126962729),(364,139101173514294),(365,5903647235698736742416),(366,139103523487844),(367,1720443784045010991),(368,16980123720),(369,1139536064413089878),(370,8113946881317780055835451125817362),(371,9335137986465241940033),(372,8322211912),(373,1365185175439756402694),(376,262462633466165444101101944862),(377,468410098931458077),(378,707149264203456552),(381,93091567993669817861349381),(382,1004371443360129055),(385,37783101322573159821279298),(387,767554863178799545422083964932),(388,1085494519158907076),(389,106114751782952),(390,132503030849576),(391,125909048459479),(392,72543998754043544495751220),(393,41875550220003123967808216567165026344),(396,120960105152660),(397,4280113035199211888669),(398,132504104607784),(399,132503030603816),(400,4259929637874105913339134611381711103410405416),(401,135802303840308),(402,113945095885364726040289321),(403,131957033582633),(404,968380035039117471),(410,132504104460340),(411,14646976032994075500562),(412,12282388532),(413,12550823988),(414,12013690932),(417,9076816011044274528403),(418,623979814954499658091175149621),(419,14698094644),(420,1387141674136010772),(424,138548733771828),(425,14429692057),(426,93697396403936433434714162),(428,103366039601204),(429,2495006284217759163561221271601182),(430,846774597487591476),(431,103365100077108),(438,1072091135268264128056886992937),(439,55011954666223187994066972),(440,104465886920854),(443,824246153251299368),(444,106115557072948),(447,309520072839546484621073465375),(448,1396149423549374486),(449,130870721258093759498174490),(450,9298019304593834606645),(451,14429905055),(452,15237519568823499931710),(453,90170222338100),(454,100616321048628),(455,76473634906643487138431029),(456,1040449725516660871),(458,626473226191728011716364329117),(465,125354795409436),(475,11437445226701668032534),(476,69823399006939383589814312),(478,15237519568823499866150),(480,139100905914420),(481,140743864459297),(482,1139511322648936488),(483,106115556941876),(485,15089999660526313381934),(486,1139516818797813813),(487,9076766458802043297844),(488,3481969),(489,120960373170228),(490,1135028606494810165),(491,421964425521710937570785373972794387374086),(492,1032478867289171909012273487901),(493,68726456811580),(495,103366375276596),(498,11806479192865621934111),(503,86321931665544),(506,14698127513),(509,11363757328498583478292),(513,37783433354930146722947097),(514,8376944683357816251231234236596254),(515,824242854582845468),(516,103366375186484),(518,8486470652290621759638),(519,105015642783903),(521,11437445232199360487465),(522,121504424329276),(524,8855180337290299998354),(525,860291444891828382),(529,7785350241959946649652),(532,4650124622541221992179312994868112137010905108),(534,135254628819094),(535,28135300469020532069232304747031250388287192449030),(536,9445768913514782777497),(537,120960171892881),(538,13578406981846893895725),(539,14020088513049668362285),(540,33853944789819433645621292),(541,7010586994712637522066),(542,1072164286016540534145626316841),(543,127008022913159),(546,801724854700613693),(547,69218935957517732378886168),(548,140753663352992),(549,4501473984978004402223),(550,62129655554115),(551,9335020860989026484277),(552,11400650843585379811381),(553,113945870644100677342052405),(554,15385147564608570802221),(555,1026938924822200350),(556,11363757335096324431892),(557,1085495068914720932),(559,277332120254960645426268094510),(560,1459208065542299652),(562,13758529669),(564,125358017388676),(566,132505581133981),(567,4280153589040026468414),(569,14161658060),(570,9076834030386962129033),(571,12027664488512367419398),(573,8892298952634274119705),(574,16108011625),(575,125909048443095),(577,126457663250566),(578,37783101327077308130410554),(580,121509860540440),(581,14094753692918695297071),(582,7707625166437311091206679897219100),(583,33853944789828779494457388),(585,93697654667361212768378933),(586,1040449725516734599),(587,869295343933792284),(588,74356870952121120821756036),(589,8117499738170919690385),(590,63776629951444050058035345),(591,100616052613256),(592,125908846616709),(593,139102650900633),(595,933444573054567718107344601165),(596,881489780646695517812570234948),(597,14020088513050675093573),(600,2150192929464553828238399742648326),(601,1031424929914322984),(602,140752388202656),(603,132506789388328),(604,128108608659496),(606,819690320177823768),(607,37783101322572060175409218),(608,1153054010657743001),(610,210015110160455),(611,13577312602189103489072),(612,1286297),(614,132506789404712),(616,933473892936733721878029738015),(617,1139548160517578940),(618,120410483196063),(619,8855405533766356074548),(620,10469695516),(622,3456759802444654527050658265302535294559502340),(623,940923894979694913410975473672),(624,886432171444096440866301599842),(625,8560320698773867495464),(626,9445818453110684221600),(628,62642384599961502530856835863927971870),(629,4259861581400721725634955554731370287147941894),(631,13134969046239419998249),(634,14631444625),(635,6752197464743005823016),(636,1153054010187980959),(637,9076766458250810277918),(640,1072093856864004783066682040345),(642,1801489334743490578),(644,7564011834922329342097),(645,520014601475674345894726813681405290577975),(646,135254628819079),(648,37783211976007204663959577),(649,968378385771323432),(652,139104395968727),(653,689131016531509288),(654,8458329363413712196121535206301737),(656,106115154255912),(657,8117499742019411763350),(658,84122707042344),(659,106113073643544),(660,968380033025613864),(661,968374535937269896),(662,1153044113844863135),(663,122060220711062),(664,11363487112521276694548),(665,37783101282010522846470169),(666,2535603292889062655211326757535792),(667,14429691956),(674,689131016531525672),(675,1441187618913386543),(677,120960373170310),(678,51181200588555841609812006112860463108),(680,9335133492215624949917),(681,63473172354968809508570266264886673439),(682,4612077867333123833887),(683,87421443301508),(684,77380144826417422986846248),(685,81922609283096),(686,563005483121025065),(690,563012082606710825),(692,16980353230),(693,120410483187865),(695,125907839983764),(700,1153054010523705551),(701,824242853374230568),(702,127008962027560),(704,8117513234126059266101),(705,940897905030126268668122660916),(706,495453137306640409),(711,68626385287509873659948683947267604530),(715,37782842865465004040364049),(721,138003139313814),(722,9076694401206528942132),(723,72846303995917997055582248),(724,125908510998661),(725,124829523650764230888316990),(726,1031442522436575284),(729,6973594403180871426110),(731,71946818293835833217536451380376756228),(732,1553778156534546436),(734,846760851511083048),(736,9224480048822248685746),(741,20771337627079958775538351597521453085),(744,262472003637517751443241058334),(745,1031444175865176217),(746,81373725884456),(747,1040457421293019176),(748,14631420108),(749,100615582785576),(750,689131016530862120),(751,113945095885355379990126633),(752,7010586994713040199826),(756,53175407658180254745023892560397148164),(759,2535578531065630330133438769119292),(761,1035946124077375622),(762,567611759686290796807270489894932118282244),(763,968374534258720808),(764,940931148534693700615275003949),(765,37783211921949165862912029),(766,1071983720276615208),(768,35062685984359642319527953),(769,118207768657972),(770,4612077867333123825693),(772,34896808356522935224108601362516945464995010985988),(774,15301640279),(775,113945870693662265891635229),(777,113945095885357028787609607),(782,111225787599526599590420497),(785,74357461333504272507281448),(791,12886147136),(792,131951596740632),(793,3837215530447645433885),(794,9076816018191838306356),(795,11363757329598632009769),(796,940923894979694913410975473702),(797,4611933745546032029721),(802,1720442135247331383),(803,93091014645392451370721300),(804,11363649248705133256724),(805,1657386792460492841),(808,1026875694917255192),(809,1062976521021718568),(815,72845713290226739301302300),(816,13429788193594314162220),(818,1072093857232939668389298085929),(819,968361341193601156),(821,864776898751209525),(822,118211258556468),(823,9335133483415370596380),(824,1153042461423247455),(825,210013902258241),(826,68726859563070),(827,7748195512592842022965),(831,11806208965891655467037),(836,7464404635824395861753796676419647),(837,824242854582845526),(839,968374535332282392),(840,77380144848943670346776751),(846,127558717841460),(847,117660630089792),(849,37782769249625494236946454),(852,12214526006),(853,1108003719121936531),(856,11806208975238309601309),(857,1697917537020731414),(858,126038633730647414276530217),(859,139102583783488),(860,126035128849273409461723177),(861,118209782268051),(862,35061247124809444355211284),(863,59488591578767462103986574867522838546),(864,7707625169460215990103404607668252),(865,1040437629077045423),(867,421967749321867146498696024031951474458663),(869,968374536339898420),(871,37783433282875301598502932),(873,7932955736241568268447),(875,15938536382617843548210),(876,1031446924644360351),(877,72544072541029185182908548),(880,968382234062151812),(881,1022603456381960985033633620021),(882,14362001433),(883,227057540644926),(886,139104395911356),(891,106115557081140),(892,609136625549358398486132850729),(899,1134975281590091806),(900,96718677764131257546350633),(905,1139543211775852759),(909,15302025268),(910,563013732344332348),(911,11363757328498919055401),(914,69823657405502941157277828),(915,106115153920087),(916,1040453574142976132),(918,11363757329598631878681),(919,309519165997544756919495245870),(921,77378373745325516384477342),(923,96721961640425071449702448),(932,7932820611758058545192),(935,1396146124611772457),(936,1396146123605008409),(938,19185078967262232444893790954506424753036583966262971699798041),(939,2535563672459985595237813312790574),(940,1751958533056086060),(941,1823994134176776196),(942,3318039),(943,1842008532686258180),(944,968374535937269895),(945,12885426201),(946,34714098371530974360876913147404806476809793323014),(947,3547445),(948,4612077867332318519313),(949,1769972931565568044),(950,3318031),(951,3547409),(952,6288274916704755402248413868351494),(953,70126183859674299409661992),(954,1720437186371264559),(955,1035946118640746526),(956,262470492037476332793191841836),(957,33854018585804027250196524),(958,3547417),(959,1107986123714625588),(961,1387141674270367764),(963,887309742174822532),(965,3252517),(966,135800693096500),(967,3186983),(969,3252519),(971,563007134334640159),(972,1031444175529820232),(973,945869184801734807),(974,8191322755906690662532),(975,3547433),(976,126941712344346214680379418),(977,9335183005420361007156),(978,1783483730447679532),(980,1819512527466643500),(981,1842030525603495980),(982,10268876852),(983,5756068766864311230488),(984,14942340130748496445506),(986,6247591279737933690714596791722004),(987,8855477605104289628317),(988,9445872508950931685428),(989,11437445230550093045801),(991,563009334028967965),(992,277332120254983152427275223071),(993,14094147732),(994,3547447),(995,1135033565236396137),(996,1787978535861379090),(997,126456051867702),(998,287230501269316142261225070612),(1002,3547457),(1003,990907380098187316),(1004,3318085),(1007,3252551),(1008,3318087),(1009,127008022716573),(1010,968382783818088601),(1011,12728730841903350251586),(1012,14610298737421724516418),(1013,15385134060406556999730),(1014,3285353),(1015,41875144485144063628145144922815725621),(1016,126038449357793814227902517),(1017,139103590604983),(1024,126454307037212),(1028,1580821747216007212),(1033,963850593599782998),(1036,3416421),(1039,3383655),(1040,3449191),(1045,684627416702812184),(1048,15053020597939398524959),(1049,4259929635547814938896243256411439743036145708),(1053,19647258425753688349073437),(1055,1720513060794449982),(1058,14020088509750731038780),(1063,3837215530447645442077),(1071,14832746568),(1072,7084373967159050666048),(1075,940903648091924295048869347388),(1079,84122572750881),(1082,762635747376518423623556849717),(1088,468407350286786580),(1089,4280113035200017334304),(1091,9298158933227062427808),(1093,657599221734383657),(1094,68726456606770),(1099,11363487112520941248532),(1104,36876296074709370749034521),(1107,1286291),(1122,4280113035199211896863),(1124,15435874329),(1127,1139543212446818480),(1128,1134992872366907445),(1137,13134545706772720951337),(1140,139103657238630),(1143,1044962119425319062),(1154,15301681193),(1155,83572547723273),(1157,16912449561),(1161,419247152002633912475140212974033521770502),(1164,1134993975837974583),(1165,8523422702630050873492),(1166,210014103363639),(1168,59380540940356),(1169,118210788843673),(1173,7261909808262209505806627541467208),(1175,1139543212379906212),(1183,11437373174605322534943),(1188,563013732344332380),(1189,51509734935509093791522631834990166022),(1193,16912449623),(1198,968387732627185817),(1199,1040449725315604633),(1200,116009483796532),(1206,113949449821378075852988457),(1215,106113140949128),(1216,15435874391),(1222,88520953937948),(1226,562997785868541983),(1229,1396151622304178198),(1231,16107995241),(1235,1396163716932083743),(1236,1612420614974136387),(1238,11363757329598631878676),(1244,108202919607636518030991401),(1262,1085497268072390852),(1267,13154623641),(1268,210015110283326),(1269,1720443783440949279),(1271,108202919607636519910367311),(1273,3383607),(1274,3416445),(1278,4280113035200151650336),(1280,16912679036),(1281,14094708639879320035353),(1282,16846127252),(1284,1396149973036736534),(1285,115461875507252),(1286,3383679),(1287,968387732626989209),(1289,1108003719927660679),(1290,87421443293320),(1292,1085494519158644788),(1293,118210654576692),(1294,309521886338974364513270726688),(1296,4501428928088392564768),(1297,120960708714548),(1298,139104395968717),(1299,689133215487098910),(1300,37781219506949420338094105),(1301,140752254001312),(1302,14698127508),(1303,1396146124410314777),(1304,210015110414430),(1306,1108003719927292057),(1307,210015110414398),(1308,633901471333153050184327233708),(1309,1720442134173589559),(1310,1720443783441031223),(1313,16980295752),(1315,14362542152),(1317,1612350795985772611),(1320,13577312602188096593959),(1321,12617670708),(1323,13758570629),(1325,3088693),(1326,115465993126336620340576303),(1329,4280113035200017203231),(1330,96718677764131256136867865),(1332,1040449725516685447),(1334,16979828883),(1336,3416373),(1339,7896071240446439505981),(1341,963858841211682880),(1342,1139548159645024417),(1343,140752186957984),(1344,421967749321874574138931722802801987092486),(1345,3449209),(1348,35063018201395003960590353),(1352,116010759012502),(1355,114859316620756203868667949),(1357,1396198901773951029),(1358,968358042658701342),(1361,37782842865465004040388637),(1362,68727060881470),(1364,37783211921949166198513696),(1365,35061247115800046077214740),(1370,1396151622304153638),(1371,37783211921949166198325279),(1372,103366039478324),(1374,720662262310830213),(1375,8322375767),(1376,96725429056282854917644313),(1379,76169411045731338307141684),(1381,9076662876008936013876),(1382,11363716799950899028004),(1383,2398346975800010866710),(1384,1107986125392363572),(1385,945901049773373139048831877175),(1387,1396149973036736550),(1389,210023566000190),(1392,1396151622304178214),(1393,122060220457095),(1396,1135011021691519029),(1397,8855464076159572877366),(1398,122060220211335),(1400,1135039063399170237),(1403,1080989263283986504),(1407,68916889231285581740482612),(1408,124826203083700328024465463),(1409,1040423327975784488),(1414,93695551328666361425813529),(1415,81922609283100),(1420,1044961022799282309),(1421,1080950779504222263),(1422,1108003719926767639),(1423,8117414157133750182035),(1426,1396198901304148006),(1428,287221736446443471758726299680),(1429,14020088513050473963612),(1430,135254830145686),(1431,14020088513050473570349),(1433,118211459932317),(1434,139102650572852),(1435,990910129414660256),(1436,14430011540),(1437,11806479192864883712025),(1440,4612154444469372362783),(1441,113260906135695),(1444,1720442135448969310),(1445,127008022716563),(1446,105565935476894),(1448,127008023134415),(1450,118210789040275),(1452,1031424930250530868),(1453,262472003526792244406432153644),(1456,1026940575902449812),(1461,68726456827966),(1463,1720443782971187231),(1464,13208377720715449483334),(1471,16980263060),(1474,1387190602537803812),(1476,87971199107205),(1480,14765154356),(1481,9297875169613139968124),(1483,15435898921),(1485,106113676853272),(1486,9076843046387410083975),(1487,1139548160853377244),(1488,7748189985644614468088869446729758),(1489,13909408043659810168880),(1498,37783211921961261162004511),(1500,140752387186721),(1506,1080989267109158966),(1508,125354929627166),(1509,111225344855152482161532969),(1516,1720443782971269151),(1517,9297978754048064987190),(1518,9298194926832661831741),(1519,1134992872836702269),(1520,16106987561),(1523,15301746793),(1524,125356540239926),(1525,1135039062794535017),(1528,16913301621),(1534,138553766936681),(1535,1000371008327802053104945807404),(1540,11806208975237504294929),(1543,11806425149670160670752),(1545,106113676853276),(1547,1153047963343839392),(1552,108202698242202934377373737),(1554,210014103412795),(1556,1108007568822427783),(1561,1657386792460812368),(1564,13135216812939207835715),(1566,1711436585461653564),(1568,1711436585663029340),(1572,1711436585461653596),(1574,210014908588079),(1577,13134604256868827963428),(1583,107598678076773038438522948),(1585,107598678058756989990314020),(1586,25636462686),(1590,1441220604597854240),(1593,122060220710935),(1596,118203875909655),(1597,13134604256868827963460),(1601,139103523455180),(1603,981902380337037398),(1606,122060219670551),(1610,609133602644441514852582883474),(1612,29233467219286267020100236437038163127508077264902),(1626,130307430326404),(1630,14020088513050138124341),(1631,1387137825576951828),(1636,419247151880939454853230208444748456411142),(1639,16980148372),(1642,15369609364),(1644,1044961022799061125),(1645,1108003717846917273),(1649,549495783079452719),(1653,87421443252359),(1658,4612077867331848757265),(1660,87971199090823),(1671,14765711556),(1674,107599010140684363212816420),(1675,107598678099293235598630948),(1676,8191322730618124664967),(1678,1396151622304153622),(1680,14765670533),(1685,118211392774279),(1686,32039965719552235623956508),(1687,1441187618913443888),(1690,8191075032088930598975),(1692,1396198901773951026),(1696,122060555944017),(1706,13909394532861196697679),(1707,3837341632337058996253),(1708,25233784933),(1710,1108003719927685270),(1712,88521222651934),(1714,88520954216476),(1715,4280113035199211888657),(1722,1396146124611641369),(1724,1108007568553951367),(1736,139102315061401),(1737,139102650605721),(1743,16980263108),(1747,1040435979809603750),(1748,11806425149670295044137),(1752,7261830578286269596025549368918022),(1754,1396180210076278806),(1756,88520953921552),(1758,14020088513049064284205),(1759,999917328065290393),(1760,19647258425752038611853334),(1768,9076870068535266394247),(1770,2150170654704944627616125928456236),(1775,16980304020),(1777,16980303893),(1781,20871807080),(1782,206716575555625),(1784,100616052613267),(1793,1153027620231053465),(1795,127008022716569),(1798,4280113025852893331464),(1800,1441187618913255455),(1806,135254359924886),(1809,7896134314484615553175),(1813,118208238657683),(1815,10920936392637465042952),(1817,1720442135448633391),(1818,16980304068),(1819,16980304005),(1820,1441187618107940889),(1826,1720443784716410974),(1829,141303418421312),(1832,13577312604388730609711),(1833,1819512527936544812),(1834,100615985504404),(1843,716156463525953590),(1847,115465993126336620609208367),(1856,824242854582845512),(1859,51181200588555842052574401777100816388),(1862,116011228913830),(1867,8458398706495536010598005502025769),(1879,7084369465202650300469),(1882,15436906601),(1883,1441187618040913952),(1892,10201260056),(1898,1245271),(1902,125908712800453),(1906,125908243038405),(1915,12885614656),(1921,131953610006582),(1923,125357211328576),(1925,1080989267780247616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690538 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198c4ee8569007d 0x33c2df862d125e 0x3a5c6ef40358e8a 0x1d1401a88b50aea) (w 0x14f4380885301de 0xfe01786290de6 0x2cb2026c53d117e 0x11b42448581061e)) (q (w 0x1fe29e80ef0a0e 0x3bc23687af0445 0x1bcc29e870110a6 0x22d2046c02f0c52) (w 0x1fe29e808d00fe 0xf6c24583e7091d 0xea42f78cbd0aba 0x141c5a8807f1156))) (q (q (w 0x22dc37d804d0e0a 0x22e40f880ef0d32 0x214c4fa885d0faa 0x14f43808851141a) (w 0x13601786290de6 0x1ea03fc53d0a4d 0x22ac20988a90dfe 0x1f1407788bf00fe)) (q (w 0x18a4379870110ba 0x22cc02685e3005e 0x5943d0407b8a7a 0x8c421c832f07f2) (w 0x1efc4838723095e 0x22745cd81ed076a 0x1d2c236808d0892 0x1e7c54180ef0d32)))) (q (q (q (w 0x207c42989f510ba 0x1bcc3808851141a 0x1c14026802f0c52 0x24c455407f8a7a) (w 0x22e4026807b00fe 0x27d442e87670f8a 0x14f4459870110a6 0x13601786290de6)) (q (w 0x14f445f803f1165 0xcac369889e807f 0xd2c1f083f3045a 0xe94454842504ce) (w 0x1f143ea841305f2 0x1c0442e87670f3e 0x18a4379853d1166 0x1ac017804d040a))) (q (q (w 0xfe29e803f116e 0x39c12086851461 0x19743ca889f1062 0xdc3ad875f0da6) (w 0xcc41168dbd0e42 0x19403488a90656 0x1c7c31c87050766 0xfc1fd84df0c6e)) (q (w 0x27d4506804d050e 0x214c428879f0ece 0x1bcc459870110ba 0x18a429e88b903e2) (w 0x2362017c539005e 0xd3201fc9db11d2 0x136379832f073e 0x1961f686c715c1))))) (q (q (q (q (w 0x1a6469855112dd 0x1a94263835b1c65 0x1a0c3ba83f1039a 0x1ae17b86f31ca2) (w 0x1d8c4de83cd05b1 0x2d2c479407b805e 0x4d403fc02f089e 0x1a409a408d82fa)) (q (w 0x1a64017808d00d3 0xbcc34c8068811b 0x194046c02f011a 0x21743b387c50556) (w 0x1a2032c6f30e02 0x38c070814b0bd2 0x28341e8806b00ca 0x214442c87d50f8a))) (q (q (w 0xbc379870110ba 0x1ec4da89bd0d32 0xc44b74065805e 0x58403f40319306) (w 0x26ec3768193072e 0x21743ea8135005e 0x26f4034c6f30e02 0xbc032807b136a)) (q (w 0x2834322807a80cb 0x18fc14d870110a2 0x19637980650c86 0x1bec2df838f1db9) (w 0xc7c0f7406b9c6a 0x64c22488cf0b36 0x267c64187450a32 0x1aa03fc5070c0e)))) (q (q (q (w 0x141c5a8807f0fe6 0x26d44de841d00d7 0xbc4c9806500f6 0x19401789b080cb) (w 0x36406940658a76 0x24e0478ddf00d6 0x704035808d00d1 0x26d4049896f00f6)) (q (w 0xbc4de802f00ca 0x1a60178a4680cb 0xbec085406580ca 0x33419686f30ece) (w 0xd45f0406b86c2 0x1ac42e8701120a 0x26d437989b700f6 0x234a035c02f00ca))) (q (q (w 0x24140fe82f314da 0xe1c3f98e3711e6 0x26d4017896f087e 0x1ac032802f00f6) (w 0x196034802f137a 0xa62034c2e11305 0x1afc0a7406b80aa 0x1243ae873b00c2)) (q (w 0xc841638e530166 0x109c36886d50662 0x14c4179804d109e 0xe9c0e182171582) (w 0x1d9c3be87d501c2 0x2834339881f10ba 0x136379870110a2 0x20cc3a186cd13dd)))))) (q (q (q (q (q (w 0x1861f686730c8a 0x1ee4dd87450e61 0x18433e883f0aea 0x1e0c11c8109072e) (w 0xfb44cd80bf0292 0x1f143ea8859065a 0x19cc40f885d0ece 0x1c044288a0d0a3e)) (q (w 0x11da030c0690de6 0x2360248db10d0a 0xfcc1de883f00f5 0xe5c0a781090242) (w 0x1df41a7834d004a 0x2144506885d0ece 0xc28f86f30e02 0x1f8404640258002))) (q (q (w 0x1ee3b587910f52 0xef4046c65f1375 0xd3401281bd0842 0x411e807b0daa) (w 0x1ea43ae8575103e 0x19cc42e87670556 0x1c044288a0d0a3e 0x1bb2012c0690de6)) (q (w 0xc841a489bb072e 0x1e240128e870426 0x147c339881f0eb2 0x1a41558851141a) (w 0x1bcc380885d0ece 0xa9c0e6808c804b 0x21743b38025197e 0x1bcc380885907a2)))) (q (q (q (w 0x1a428f804d00c2 0x198449040259bc6 0x15e42ec84a508c2 0x15d44dd8745031e) (w 0x1f6441a867d0002 0x1ea43d5804900f6 0x21743b382ab0c92 0x283428f8673103e)) (q (w 0x1a4379870110a2 0x1840128de30b76 0x201a012c02f00ca 0x132c49585930fbe) (w 0x734366870b0bd6 0xb1c1f8873f0e86 0x2144506881f0d0e 0x147c01286f30e02))) (q (q (w 0x96032802f00d2 0xbc012853b1361 0x126054807e804b 0xbc034841d1376) (w 0x13603280250c22 0x18646981931375 0x14ec03dc2a9138d 0x182c308804d05ba)) (q (w 0x26ca012c065004a 0x38d2026c96f0fe6 0x214c40c804d09de 0x1c0442e87c50826) (w 0x290c03486f30c32 0xbc0328993004a 0x9401789bc804b 0x23cc0bc896e804b))))) (q (q (q (q (w 0x6e2032c9b11306 0x214c4fa885d0ece 0x24e3968754811b 0xc64d880311369) (w 0x2ce001800509b9 0x1e940fb86d70f92 0x2834058891d0f56 0x195c34d856113e6)) (q (w 0x220436787b30ece 0xed439684030a66 0x30e19687050de6 0x26c447981011365) (w 0x234c3f188f2818b 0xbc06189b51362 0x1ddc4e040c3804a 0x27a4406819681a7))) (q (q (w 0xe8450682f10f56 0x1c74428808d0d06 0x35644a483031aaa 0x34c062864f0c36) (w 0x1c144c986f30186 0x1dc2061c025005e 0x1e3c36b8505000a 0x20a441387ed03f2)) (q (w 0x2cc17240058c56 0x1e9414686d7107a 0x1432d85c50f56 0x28340588ba107ee) (w 0x1d9c257856113e6 0x100c44086cf0f66 0x264c37983b50e5a 0x26c2002c32d0e0a)))) (q (q (q (w 0xc2059c02f08f6 0x30c4dd80b3000a 0x1f0a002c02f004a 0x26c446980b38a0e) (w 0x364070802f0187 0x4f40d94005800a 0x304c2bb8b1f0316 0x260c46988f315ee)) (q (w 0x1e0c062c3971362 0x21743b386990bc6 0x2d242c38aa507c2 0x19f41818a0d0e0a) (w 0x1c04428881f1496 0x2112069c6110de6 0xb3426285d1018a 0x129c1f0858701a6))) (q (q (w 0x2d2452580930606 0x178c382867d154a 0x21743b3808d0d32 0x283440f885313ea) (w 0x1c0442c83d110a2 0x234a049c6f30c22 0x234a062c98308da 0x1d2c27c406580ca)) (q (w 0x26c4069c98311e6 0x24e04980e79376 0x1f141968ce30c11 0x1944288a0d10ba) (w 0x1c1433e8a4b165e 0x24c06e80e101c6 0x214c4fa802f004a 0x18443808851103e))))))) (q (q (q (q (q (q (w 0xbc07380050de6 0x260c057896e800b 0x1629d800480cb 0x24e255865918bd) (w 0x1601789b70009 0x1fac3e480030a99 0x1eac3d281f70f16 0x1c040cc848d0c36)) (q (w 0x27d44288879165e 0x1f142c5859114e2 0xb3c51487bd13e6 0x1bcc19683ff1aea) (w 0x1edc46940038e0a 0x16c5f38af70f7e 0x26d44c18b0312de 0x1efa02dc6991362))) (q (q (w 0x16a06ec64f0c36 0x264c00280250006 0x3144d84003805e 0xc41ff8a2900b7) (w 0x9401780031376 0x8dc5a44003800a 0x207c5068b2f1352 0x214c42884a713ea)) (q (w 0x19f43088aa50e02 0xc638286f30d32 0x1941ff8a290189 0xc4062c9bb1362) (w 0x14012802f0006 0xe29d802f136e 0x27d42c585910d81 0xfcc3e8863d1442)))) (q (q (q (w 0x1bcc0de816103ce 0x1638280e10752 0x14ec07080d90185 0x264c36040c3805e) (w 0x18f42c5859113ea 0x5840f387cd0fa2 0x71a071c3a90de6 0x25bc3a68aab09fa)) (q (w 0x166c1c385770b62 0x23cc4698b3303a2 0x1c5c37980e31362 0x97a073c3a9083a) (w 0x27d41a481b90b92 0x1af42c58a0d14e2 0x2adc3e787d1095e 0x79c1f987cd05e6))) (q (q (w 0x1c141d486f302c2 0xe1c4b740ef8386 0x2aac07789b111e6 0x1bcc4c980e70386) (w 0x14ec06183a9005e 0x1b02001c0250006 0x1f4442284cf02f6 0x19dc4358879146e)) (q (w 0x1bcc28083ed010e 0x38a061c3a90e0a 0xe1c479800501de 0x26dc4c980c312de) (w 0x25ba002c9b10a0e 0x23cc5f083871102 0x16043ce40c381a6 0x10fc5a88d21061e))))) (q (q (q (q (w 0x14444d989b50abe 0x189c2b2803112de 0xed406180c50c76 0x26dc379817d01c2) (w 0xc00289b10a0e 0x3912061c02f004a 0x26d41cb8aa50d12 0x35e452e86fb1226)) (q (w 0x7f406c84e70082 0x229c28b85af165e 0x1d9c4fa8a0d07a2 0x214442c84a1061e) (w 0x37b44d9885d10a6 0x15dc4dd8be10aca 0x30c469805b03ca 0x26dc28380051306))) (q (q (w 0xbc37989931362 0xe01287050006 0x214c379808d0851 0xa002c85d0ece) (w 0xbc45840038a76 0x31e44dc40038006 0x26fa012c271076e 0x169c017c9b10c3e)) (q (w 0x16e75a8003133e 0x136c4e38e2300cd 0x1bf42fe85d70c46 0x10b42e9408d8006) (w 0x31609986ff0187 0xc02d808d1382 0x1bf431189b080b7 0x18945f3847d0006)))) (q (q (q (w 0xa6202dc05b0d32 0x2da070c9c905ce 0x217c28b40b7863e 0x141c534801f16a2) (w 0x261a071c02f0006 0xed41d483a30136 0x3322073c99f0006 0x1d9c4fa8045152e)) (q (w 0x27a443c88710f8a 0x2ec093879d0b0e 0x7c437985dd00ee 0x1c141968003028e) (w 0x6dc55183a281df 0x406001815707de 0x2b3c3de82a50be9 0xac08081091336))) (q (q (w 0x1bcc22884590696 0x4064e68705065a 0x3bc080897f130d 0x2ff4071861f01ce) (w 0x7c5e48ddf07fe 0x141c5348b51146a 0xc37d805b17d2 0xa2a071ceb5005e)) (q (w 0x2fc5708045017a 0x218c3ea87c50162 0x194c326817110d6 0x11441a5834d0406) (w 0x7c437983ed0752 0xcb42e18003028e 0xe1411340e78e0a 0xc743a584c91c06)))))) (q (q (q (q (q (w 0x39c4c240ef8006 0x3844e1821901de 0xc4e3807b12e2 0xd0a080c05b01c6) (w 0x29a400f81fd19aa 0x15f410c85070542 0x1bec2df8247019e 0x380c20d82268217)) (q (w 0x486703831d0e96 0x11fa085c10b0005 0x4fe2be829d0b2a 0x40407180030216) (w 0x11405e8c988203 0xd343e887bd017e 0xfb41d48451010e 0xc0a381f10de6))) (q (q (w 0x262205ec705065a 0x141c05e80bf857e 0x2f600189d50b86 0x25d405e80a913b5) (w 0x38c08089c113b2 0x18944d8405b80b6 0x6a40fe40bd80b6 0x3a409381310bba)) (q (w 0x2f9c09f80bc81c7 0x2f6001805b0d32 0x2f402d869908f9 0x25c40ca870080b7) (w 0x17bc1f988f4817b 0x51c0f880670256 0x271c4e089c30006 0x7c437980bd0752)))) (q (q (q (w 0x156205ec003028e 0x1d2c08a8227056e 0x2f44c28101863a 0xc4e089c701c2) (w 0xfcc27d40bd80b6 0x51c0f8819508a6 0x42e00185a70df6 0x7c6ef87c30689)) (q (w 0xc2838a69146a 0x14c20a4c41d0df6 0x51c0f882f307ae 0x11419687670006) (w 0x1c0442e87c507da 0x42c0a4414b8de6 0xc2d386f30e02 0x2ba4113410b80b6))) (q (q (w 0x26c18e874b0242 0x282204dc0030b4e 0x23b41ff89eb163a 0x28342838003146a) (w 0x1c0442e88510f8a 0x1bcc38b809b12d2 0x26e00185a70df6 0x4864be84a312d1)) (q (w 0x7ac00f8ddf0689 0x11245348a3503c2 0x392c37d80030a0e 0x42c04d80030b4e) (w 0x381c47f409b80b6 0x51c0f8845307e6 0x22c46f410b8006 0xf8436d85d90d62))))) (q (q (q (q (w 0xdc435d842d11fe 0x92c0998e071522 0x22e37d800312be 0x22c4bd814b0cdd) (w 0x21743ea810b13c6 0x22e00186f30e02 0x42e3b083b90a55 0x217414e87c50925)) (q (w 0xffc5a087010b0e 0x381c47f810b12f6 0x263c25181eb13c6 0x16c379809b0116) (w 0x26e05e808b8006 0xfcc1ba8cdb11f1 0x53e37f813307c2 0x114c01f83a70c01))) (q (q (w 0x4cc2928895029e 0x1c04001814703e2 0x52c01f414f8de6 0x27d40a789750122) (w 0x217442987c50ece 0xc0a386f30e02 0x2fc01fc9d500b6 0xc04d80bf93b2)) (q (w 0x132446a409b817a 0x23d205ec00301ba 0x53e00182f306ee 0x3a434580771579) (w 0x2354074c1e10006 0x26fc05e8299029e 0x2f44e482e30006 0x2f604d805b137e)))) (q (q (q (w 0x30f41f98e0711ed 0x51c0f883a908a6 0x53e42989f50006 0xa5c3f2803b06e1) (w 0x4cc70386bb0a4a 0x52401dc0030496 0x107401f8701029e 0x26c34c805b0de6)) (q (w 0x7ac0854149817a 0x145a01dc0030076 0x2cac2af85070a52 0xec001896912e6) (w 0x214c4fa87050d32 0x2332085c6f30e02 0x97a0a7c98701ba 0x19541ff85610706))) (q (q (w 0x1efc47b87230302 0x7c406e83b5135a 0x21743b38003028e 0x1c145978851141a) (w 0x1bcc380885313ea 0x8408b4165865a 0xffc14e816d1412 0x235c4608587187a)) (q (w 0x381c0b288db06de 0xec001814703e2 0x27d442e87c50d32 0x214438280b110a6) (w 0x6ba010c6f30e02 0x42c01081e101c6 0x14a40ac40218006 0x24041ff8a090212)))))))) (q (q (q (q (q (q (q (w 0x6bc25181eb1c0e 0x21743e280210242 0x52402d86f30e02 0x1a6405e803b0006) (w 0x38c46c40218136 0x128c4ed81eb01ba 0x844e589890006 0x8605e809b0292)) (q (w 0x6544c2821901dd 0x38404689710e02 0x1bcc4e089c700f6 0x16c001814703e2) (w 0x1ee045803b8042 0x1ec01d80bf0005 0x1a4c71188ee8077 0x92c2fe85d7031a))) (q (q (w 0x12e4001807b8dfa 0x42417a408b8b7e 0x1f140a58d1d11aa 0xc379870110ba) (w 0x22c4b8832d00b6 0x8401d86991382 0x23541da80a68117 0x261414c84c91362)) (q (w 0x16c0458003028e 0x38c001408b8076 0x1a6409f8020811b 0x86001808b0076) (w 0xee001852112e9 0xec38087f110a5 0x23438288d9076a 0x262425181eb13b6)))) (q (q (q (w 0x16c3798021007e 0x19a010c0030116 0x155201dc0030f0e 0x2f2400f85dd10de) (w 0x19c1bb812f024a 0x41c00183a917d2 0x152a01fc4cd00aa 0x92c0338e8d025e)) (q (w 0xf842af86a90006 0x7c41d4845307b6 0xc01f8701028e 0x1544a980210de6) (w 0x6fc2aa403f8042 0xddc1d4889911fe 0xfc4bd89e30bb6 0xfe001802100aa))) (q (q (w 0x8401f853900c9 0x21ac0e9811c807f 0x26cc4db85c9197a 0x11443808acd0a72) (w 0x1bcc38281950752 0xc010814703e2 0x8402a895307da 0x53429684c080b7)) (q (w 0x82045c1eb0e96 0x404001409b9dee 0xfe01f805b0136 0x1bcc0ca899f0e01) (w 0x16e001814703e2 0xfc04dc5391375 0xc143b4403f8042 0x176c1bb889311ee))))) (q (q (q (q (w 0xc34c8bc50c36 0xfcc1bb88f6817b 0x1c74229864f15d6 0x1bcc1d480bd0e02) (w 0xc010814703e2 0x6ac48040bd8d32 0x25f42ed83771136 0x1a6437980bd17d6)) (q (w 0x2f6001802100aa 0x139c2c381d70b69 0x2b8452887751202 0x474506811b07a2) (w 0x217442888590f8a 0x2fac4e98abf0e02 0x1d3405e83ed00b6 0x51c0f886f3083a))) (q (q (w 0xc01080550d32 0x14841bb88ec80b7 0x399c0b940bd8006 0x25a447581eb022a) (w 0x3a05ec003017a 0xe205ec0bd033a 0x279c07b88510162 0x1c0410087050aee)) (q (w 0x262c4c8814f00c6 0x1a643798f0b130e 0x18e00181d7065a 0x2c630680dd09b1) (w 0x48c0588b9302e5 0x1540eb8063022a 0x3c02d80030042 0x2fac6f540638042)))) (q (q (q (w 0x2f40318995134e 0x84379805500b6 0x220201fc03f0d32 0xc06c80f711a2) (w 0xc24239879a80b7 0x175c033803b0d1a 0xee001857d0bfa 0x254c0738539136d)) (q (w 0x15401d86a900c7 0x1ea01dc03f0042 0xa42033c5bf0972 0x19340eb82d51456) (w 0xf6c38e800f0abe 0x7fc781897b0752 0x1d34001851f0de6 0x19c031841d00aa))) (q (q (w 0x16fc25c851f0076 0xc010803f00aa 0x8640778ef68077 0xec010803f00aa) (w 0x19e04d802080c7 0x6740eb855702e5 0xec0318067001e 0xc010803f0afa)) (q (w 0x5640d8815c8077 0x26b4466403f8006 0x18e00180d901ee 0xee010803b1301) (w 0xbac1a640678bc6 0xc0a386f30696 0x2c6084829e80f7 0xd9a046c1df0119)))))) (q (q (q (q (q (w 0xac41f5861300f6 0x21743b387c5065a 0xea437986170e02 0x127c27b803e817b) (w 0x355c69640bf8006 0x18f4257858d0b12 0x1c741ed8b6b13fa 0xc0a381f10de6)) (q (w 0x55a06ec3ed0752 0x229c25085dd0aae 0xc0eb80f70aee 0x27412e80ec81c7) (w 0x2dc18f85570252 0x165c44780790132 0x26dc47980e311a6 0x37475a847d0c2e))) (q (q (w 0x3bdc0338003132a 0x1544a986a90076 0x1e629c88f28077 0xfc2ab86a9132a) (w 0xc01d81eb022a 0x1e201dc05512a6 0x6dc1bb8ef70aaa 0xc05f81e10cd6)) (q (w 0xc01d85210076 0x101201dc05512a6 0x2dac42884af0a86 0x2f4380871d07b6) (w 0x51c0f886f30c2e 0xfb41d489c30006 0x6dc70840799362 0x1f541bb80bf11ea)))) (q (q (q (w 0x26c430b870110ba 0x1e44b883a90de6 0xc01d80671382 0x4541aa803e80f3) (w 0x1c0442e87c514f6 0x270437989b10c2e 0xec03c898500ce 0x25c204ec32d0006)) (q (w 0x1e44c2809d012a 0x20203cc03b0006 0x26140a5809d8992 0x26c430b80790006) (w 0x23c033803b1382 0x2de01d80791392 0x176c4e380a11121 0x1c0442c83d101c2))) (q (q (w 0x1e405b81ff0de6 0x27044d886170006 0xec14c80670076 0x17e43d5403b80f2) (w 0xfcc5318831033e 0xc0a381f10de6 0x21743ea83a90e0a 0x2ada03cc85313ea)) (q (w 0x15dc33540a18376 0x1c140318517010e 0x141c42e876710a6 0x364c02e88de80c7) (w 0x214450687670006 0x21743e2899b0212 0x16c1ea851680bb 0x1b8c022807b00ba))))) (q (q (q (q (w 0xcb41f6814b1336 0x21743b387c510a2 0x8428386f30e02 0x25ea02ec03b0a3e) (w 0x248c0ba846b16e2 0xd3417986d511d6 0x364c06c88cb1d5e 0xc02e897d1bbe)) (q (w 0x214440f885d0ece 0x147c01086f30e02 0x1e45b5405d8076 0xea439184af07e6) (w 0x27d43828cbd0de6 0x172c465407990a6 0x5c57683e107de 0x75c2cd8b370906))) (q (q (w 0x1e44758923025a 0xb7c1d487230abe 0x19cc02e87050122 0x1d9c3e2814703e2) (w 0x283442989f510ba 0x19c379870110a2 0xec28f80210006 0x377c06586ec802f)) (q (w 0x25a400d80631322 0xec3798701002e 0x1760c78430802f 0x184430b80611379) (w 0x5c01d851f0042 0xac2dc853e80c3 0x2ca411d81131556 0xe9c41d8dc10376)))) (q (q (q (w 0x51c0f886f300c2 0x185c1f6832d0006 0x5c01d851f0042 0x23cc3a2805c8057) (w 0x185c01589bd08fa 0x147c03380030042 0x5a015c0170076 0xae01580670f96)) (q (w 0x1764c486171305 0xae00b802b00ce 0xec03383531001 0x179437340618006) (w 0x184358883b0f9e 0x147c01083ed0752 0x38c47940618076 0x165c04c888e80c7))) (q (q (w 0x23cc09680631002 0x18475a847d136e 0x19c00180210c2e 0xac00b803b0a3e) (w 0x17400b80670f96 0xa00bc01700ce 0x2382015c03b011a 0x7ac01f405d8946)) (q (w 0xffc1b381090006 0x1c0442e87c5065a 0xab448040618de6 0x147c0bb821f003e) (w 0x184001841d0076 0x1d943e4816c80c3 0x18fc2f381130fd6 0xd9c02285910b16))))))) (q (q (q (q (q (q (w 0xffc5a0867515ae 0x147c001814703e2 0x8e442989f50ece 0x1f141968851103e) (w 0x1bcc380885910ba 0x2302022c03b0e0a 0xac001803b043e 0x26b406c87488057)) (q (w 0xc0f5803b0056 0x21743b38061008a 0x147c01086f30e02 0xafc4dd402b8076) (w 0x8401586170c22 0x5c001803b0a3e 0xfc09380d08043 0x5c0f58177022a))) (q (q (w 0x5e001803b0042 0x9ec0a28b4d0455 0x5c28f80e88043 0x144a015c03b0006) (w 0x1bfc00682490042 0xec00180170266 0xa5c19f80108043 0xec00182490042)) (q (w 0x19c00185f3002e 0x1772008c0170076 0x4cc37f806708ea 0x8601d8003002e) (w 0x46010819d0021 0x231443e830511bd 0x4400d86f305e6 0x1494010852b036e)))) (q (q (q (w 0xec00180170266 0x1ed44fe40118056 0x14ac0ad81b701b2 0x5c09986ff0de6) (w 0x1c0452d803b0006 0x14ac513898d074e 0x5c09986f30042 0x46008803b0006)) (q (w 0x19c21685d31d69 0xc00b81330dfe 0x17ca008c0110076 0xec033800302ee) (w 0x151a008c011002e 0x244c00bc01105de 0xc0a381f10de6 0x12a00dc011112e))) (q (q (w 0x68c0d08dbf08d6 0x10943a082610b0e 0x283400183f314c6 0x1f5400d834910a2) (w 0x1b4428f83610536 0x1c0442e8767069a 0xa00dc0110de6 0x23aa010c0b301ee)) (q (w 0x51c1a2809100f2 0x27d43b387c50006 0x2144506867310a6 0x21743ea88d1002e) (w 0x2382015c6f30e02 0x234400b82f300f2 0x1bcc380885d0faa 0x115c09980c2802f))))) (q (q (q (q (w 0x24041ed855f0d6a 0x234401586ff002e 0x19cc42980210006 0x1bcc3808851141a) (w 0x562015c51f0022 0x16dc6dc8207170a 0xbcc1f988cb1812 0x1f54001814703e2)) (q (w 0x1bcc380885d0ece 0x52c475403b8022 0x2a6c465403f9182 0xfc17983f30076) (w 0x2834339885d0f8a 0xee379870110a2 0x38d42e98cb509a5 0x10b40068d2b0032))) (q (q (w 0x7c00181330dfe 0x4cc4288a0d107e 0x1c0400183f31bbe 0x98c00d400d8de6) (w 0x3640068397084a 0x1d9c3ea83f31bbe 0x44379870110ba 0x147c010803b0056)) (q (w 0x660888010801b 0x36432387f311ed 0xec00688c11bbe 0x1c0442e87670056) (w 0x8428f80110de6 0x564029801e801b 0x75c0968923142a 0x36001800d0037)))) (q (q (q (w 0x252c386839f07b1 0x8cc1b384b10226 0x51c0f8832d07fe 0x21743e288530006) (w 0xae00886f30e02 0x214c33585d30a39 0x8400886f30e02 0x4cc37f842d001a)) (q (w 0x147c156403b8006 0xac4b4803b1322 0x262c01088cd11da 0x238c4c4403f801a) (w 0x174c21f845d130e 0x1c0442988191c6a 0x1bfc21680110de6 0xec4c880030266))) (q (q (w 0x2334476802b12d2 0x7c006898b0042 0x34d2010c03f0006 0x14c0fe87bb018e) (w 0x28540ac8b891312 0x21743e289691c0e 0x44379800d0e02 0xc0eb812d1246)) (q (w 0x841c380210b36 0x141c1c88b96801b 0x8600181310022 0x25bc01a82771379) (w 0x18a45f08b97120a 0x3400886190c4e 0x24140628002806b 0x260c01a800d0022)))))) (q (q (q (q (q (w 0x36008800d0c52 0x207c42e87c50049 0x44379870110a2 0x128c00140258cfa) (w 0x21743e28245001a 0xd600886f30e02 0xee3dd83e10819 0xfe00682bf0005)) (q (w 0x21743e2803b0021 0x3400181d5025a 0x1eec0128b1a8077 0x1bcc380885d0f8a) (w 0x118c68740458022 0x16842cf85d90afe 0xf844e889e30366 0x1f143dd843d004a))) (q (q (w 0x207c429881910ba 0x44379870110a2 0x3400181d5025a 0x9425189da804b) (w 0xfc0068003006a 0x2cdc1fa8012804b 0x252406d855f094a 0x424089852f085e)) (q (w 0x28242c385910b16 0x27ac11981eb11b2 0x27544ec802b07fe 0x51c0f8804511f2) (w 0x214c4fa800d0006 0xfc1968851141a 0x21743b387c50e9e 0x1c1400886f30e02)))) (q (q (q (w 0xec3804035804a 0xd4c46c403b8de6 0xc2838087076a 0x1c1401a803b10a6) (w 0x963798701004a 0x3420e81210005 0x25ea01dc025006b 0x23ac01d8031007e)) (q (w 0xc6012897512ee 0x1d2c1f08aa512f5 0x248c2cd8c170366 0x754096802512ea) (w 0xec00680030062 0x1f40ee805c804b 0x240423285730056 0x128c0b3801302ae))) (q (q (w 0x357414f859503d6 0x1c044288a0d10a6 0x7c37d80110de6 0xc012850714d2) (w 0x2462015c51f001a 0xac0848a090946 0x21743e2800d0006 0x23fa015c6f30e02)) (q (w 0x4c47b814d0aca 0x1e5c0f5842d08fe 0x446ae829f0b0e 0xc01286fb001a) (w 0x23fa018c02b0a0e 0x17642b28a7f0e96 0xffc15e8a5711ee 0x28240fe81eb16a2))))) (q (q (q (q (w 0x340188109024e 0x1bcc380885d0f8a 0x942838a690022 0x141c51a802b0006) (w 0xae01286fb0006 0xd2018c479141d 0xa0414e40358056 0x25cc00f82bd19aa)) (q (w 0x141c16b8a6916a2 0x44379870110a6 0x25ec0018035004a 0x10ea012c02b007e) (w 0x75420583290682 0x4c04480b48057 0x1aec23c83171686 0x13d45aa825b015a))) (q (q (w 0x5743b0807d03fa 0x440f5842d1712 0x9409986ff001a 0x94099802b0006) (w 0x3b72006c00d0006 0xaf40fe82bb0192 0x16fc30380030042 0x2e5c5f08905019e)) (q (w 0x2402006c011001a 0x4e00688f500aa 0x272010c00d0d3d 0x1f5400183eb0d62) (w 0x34379870110ba 0xe9c07b8080804b 0xfb4084836d02b2 0x4437980031336)))) (q (q (q (w 0x4c0eb87c5001a 0x21740018021004a 0x340ff86f30e02 0xa6403589528043) (w 0x86010800d083a 0xc0a380911309 0x21743b387c5001a 0x1c0442989f504de)) (q (w 0x219c46b40258de6 0x57c0fe803313ce 0x2ec06f898d19f2 0xf8c5668203000e) (w 0x116402d855d07d2 0x1f14332893f0752 0x214c4fa885d0ece 0x1c5c00886f30e02))) (q (q (w 0x9477b832d0006 0x1c0442989f504de 0x5a003c0210de6 0x1d42ab40178e2e) (w 0x33ac00f815902be 0x22240f4801711d6 0x25a426488cb0032 0x27d4001826f000e)) (q (w 0x84379870110a6 0x161c3cb88f4800f 0xc3a584c10116 0x148c47a4017801a) (w 0x1eec005810907c2 0x145c01c8473076e 0x23542b789e70aee 0x29c16b83b5137e))))))))) (q (q (q (q (q (q (q (q (w 0x1d3c3828017138e 0x1f144288853028e 0x270c0f58637065a 0x1c0442e876710ea) (w 0x26c400180110de6 0x22c479400b801a 0x14e400189bb002f 0x1c0442e87c5134e)) (q (w 0x234a012c00b0de6 0x3940f9402b8992 0x1bcc4d684b101be 0x2144001814703e2) (w 0x4419682b50ece 0xaa019c85d0f8a 0x214c16b80330a72 0x3502015c0030022))) (q (q (w 0x3194619855f0b0e 0x27d4012802b1882 0xf444288a0d10a6 0x7ac379870110b2) (w 0x15ba005c00b0006 0x2c010402581ee 0x1aa44b84007800e 0x271a003c007001a)) (q (w 0x2e006800301c2 0x824208839505b9 0x1bcc6b38e0d0026 0xdec003800d0022) (w 0xfbc448805f00a2 0x1bac34581fd093a 0x28b4502803d0dba 0x3dc4f388a71b22)))) (q (q (q (w 0x15d4001800703c2 0x3414c83011392 0x2dfa010c00b0022 0x13aa015cccf1dca) (w 0xac06c801f0082 0x1d9c35a8a0d05ba 0x214c42888910866 0x1c0400c801310ba)) (q (w 0x51c0f886f305e6 0x15d400189c30022 0x23541d3800b1392 0x2e00682990042) (w 0xa4c1bd859d082d 0x1fbc02885af051e 0x204c24e83ef09e6 0x1a2c36e86eb08e6))) (q (q (w 0x33542338517114e 0x3dc006809503c2 0x4e001857713ce 0x28aa010c55d0021) (w 0x4c28b84730e9a 0x15dc01089bf19aa 0x784005871701ee 0x1c04a898511aa)) (q (w 0x26fa009c00d0006 0x335464340218aba 0x14219856b01b2 0x122c2af856311ea) (w 0x2c1da83db05e6 0x283442e87d50b86 0x13f4379870110a2 0xc00980191122))))) (q (q (q (q (w 0x44010800d138e 0x2ffa00cc00d0016 0x1ec43b38a0d0556 0x21440c285610ba2) (w 0x2e8c32a865710ba 0x1c04441863307b6 0x51c0f886f30172 0x1c5c00689c30006)) (q (w 0xc040058013076a 0x2612005c0190022 0xc0068007012a 0x14242ec400b8016) (w 0x1544a9401382de 0x3b72010c00b0033 0x15dc24d402b945a 0xbfc29c888e8067))) (q (q (w 0x1441bd83e1084a 0xcc36e86eb07de 0x3b7428b840703fa 0x15dc4538a2d08ce) (w 0x1f5400380f713ce 0x44379870110ba 0xc01083a90016 0x1574306800b09b2)) (q (w 0x8601080110016 0x1c00184971305 0x136400585390042 0xba400540218016) (w 0x19fc6368438806b 0x122c2b18005030a 0x21743ea87bf07b6 0x1bcc3808851141a)))) (q (q (q (w 0x2bc4c183b50022 0x8401a83b50d72 0x44379870110a6 0xf9c0fa4005800e) (w 0x1efc1ed848b1746 0x2834001814703e2 0x1f5438483b510a2 0xc04379870110ba)) (q (w 0x8401a80050022 0x3c20585e08043 0x844c181eb1be2 0xc0058007000a) (w 0x290a002c00b0a72 0x440028629001a 0x18a400689b0800f 0x260a005c011000a))) (q (q (w 0x2f8413b8995002e 0x1c4de86190c4e 0x2c00880050c52 0x9418c400d8006) (w 0x234c2af803301ee 0x33d43028bb5111e 0x260c1d4800b0de6 0x189c006896f015e)) (q (w 0x143148007137a 0x1be2005c0030022 0x28b4015803d0866 0x3dc4f3857707de) (w 0x2e5c37e85bf0c0e 0x75c006896f0256 0x14314800b11e6 0x35a007c0030022)))))) (q (q (q (q (q (w 0x2e7466c81fd0682 0x16fc003860702ae 0x25bc0958b970dfa 0x2c47981d7001a) (w 0xc00880050c52 0x135435782d4800f 0xaec0518dd11dba 0x3c00380fb003e)) (q (w 0x1bf400588f303ae 0x181c5f08b970b7e 0x18a4001800d12de 0x144828011000a) (w 0x1e3424c40038022 0x141c3d6821d0baa 0x7f2002c0030b5a 0x1bec53484790d56))) (q (q (w 0x2e0018602800f 0x2cd2006c1330efd 0x1540aa400f8006 0x2e001800b06a2) (w 0x3b7415080030c69 0x2864067824701aa 0x4600186fb0b7e 0x7f200bc00b1401)) (q (w 0x2bc41898a53173a 0x194c2be84e30976 0x87437d85bf0972 0x2a4459401f8006) (w 0x4242d5402180aa 0x19f41f688510d66 0x36d464685ea804b 0x21e443987c51042)))) (q (q (q (w 0x9438081910d92 0x284c37d88b70cfa 0x22ac231830f07da 0x23c6cf85750ab6) (w 0x15445985071bbe 0x18c4015c003117a 0x8600580170042 0x22a42fb855b0965)) (q (w 0x15400588b30042 0x5a010c003002e 0x208427040338152 0x23cc3648873027a) (w 0x942c287010322 0x1bec4da847d0cfa 0x118c18781fd1426 0x1a471b857501e2))) (q (q (w 0x5c2838b7f1b3e 0xcc01ac0031376 0xce010853d0042 0x12cc11f80f103f9) (w 0xe600183390bee 0xe401dc53d12dd 0x5c52180210066 0x22c2010c0210a7a)) (q (w 0x1b6439240338016 0xd201ec50708ce 0x13400b80330152 0x22a2019c0170b86) (w 0x2c3f980a90056 0x840198629002e 0x290a010c0330a7a 0x15401088b30a7a))))) (q (q (q (q (w 0x16a2005c00b002e 0x153c6144017820a 0x1e341c585d903fa 0x1eb40028a230b5a) (w 0xc0aa88b2800b 0xc10e80048043 0x22740bf85ca800b 0x22e445b82c10a6e)) (q (w 0x4425b845b000a 0xc010821d0016 0xc33680048057 0x27d45068ad2800b) (w 0x214c42883af0faa 0x14dc380889d10ba 0xfb401588bd0c62 0x1bbc1b080cd1156))) (q (q (w 0xc0058021000a 0xa140f6801c8057 0x112434e827d0ee6 0x4425b831d0e96) (w 0x760018005043a 0x4f409b855b088d 0x227c5cd859b0366 0x22dc552837f07c2)) (q (w 0x7445e8631003e 0x8400286ef0056 0xd84066800b0e2e 0x1640ad402b8006) (w 0xacc0fe807304f6 0x282c19d83dd08ce 0x25840d384c90716 0x2c38b87ad06be)))) (q (q (q (w 0xac7648003043a 0xcc0388ec88067 0x932015c0030056 0x14dc5ee403387c2) (w 0xf6c380858712da 0xfb438b8b9716d6 0x3b7201ac0030dde 0x29a40fe80c9000e)) (q (w 0xc2d68a1b0a0e 0x288c2af8035000f 0x28201ac0030016 0x11c53b88d50abe) (w 0xccc0f481e30b5e 0x271c1b2889109e6 0x2a9411a868700da 0x161c26186751386))) (q (q (w 0x17e43cf87c516d6 0xfb4382885d0faa 0x1bbc380885313ea 0x15dc443403f8c52) (w 0xfc2858a7703c2 0x161c3ea89f5141a 0x2dac42e885310a2 0x335431487010bb2)) (q (w 0x270c4d886ef068e 0x2c38b83ed006a 0x1eb40158361019a 0xcc0d940358006) (w 0x2a74476852f03ae 0x11fc380898909a2 0x18a42d68007068e 0xd44c189850dde))))))) (q (q (q (q (q (q (w 0x1e001802b0016 0x99c195820306b9 0xb2c3bd822f156a 0x17bc2fc8397073a) (w 0x1f543e2879f13ea 0x18fc42e8853064a 0xd8406686750e02 0xc37783ed0e0a)) (q (w 0xf4c36e8dd08067 0x229c2bb84a11116 0xc5cb85bf0c0e 0xbb404f888e806b) (w 0x157c55485fb038a 0x23cc0eb859d0b5e 0xd44698bdf0c0a 0x18a45cb868d1432))) (q (q (w 0x1c5c34c84f30066 0x33541a385d90986 0xc00586ef0f5a 0xe7439786a6806b) (w 0xf442158d2f1772 0x217442c83010faa 0xcc2c385890d06 0x2f845b586750e02)) (q (w 0x1c5c37780350e9a 0x17642618361019a 0x2c3d68cd5068e 0x1c77b800307da) (w 0xebc2f740078056 0x161c29b889d12da 0x22c4314870116d6 0x22e41b080cd0d32)))) (q (q (q (w 0x22cc1f6800b0dde 0xebc08f40358006 0x37b442e87d51b52 0x2c4598035117a) (w 0x22ac76a800307da 0x1f5a003c02b000e 0x33c1298d790912 0x161c26888b70df6)) (q (w 0x1d2c27c889f0f2e 0x1bbc45886290e02 0x1c445985070016 0x31cc1b440358006) (w 0x17b42c3846b0daa 0x8d433e82711372 0x214440f885d0f8a 0xf40a1403f9bda))) (q (q (w 0xc3c5c88b2d1af2 0x1bec5a884891a1e 0x22f45f0803f116e 0x2c4598507006a) (w 0x3b54001807106c2 0xc015800700e2 0x9ec18586f6800f 0x35e45768ae30646)) (q (w 0x89458c402b8006 0x3c40d340358006 0x27cc3a8403f867a 0x158c2f287cf0ba2) (w 0x5ec51086850ac2 0x70c4508aa913fa 0xfb44da88d317be 0x26dc00885370e0a))))) (q (q (q (q (w 0xd8406687171362 0x46001800b0dde 0x444d8801d1305 0x5a008c3611376) (w 0x14f400840178006 0x46003853b000e 0x2874450869b13f9 0x1c5c1f68bdf0386)) (q (w 0x7646987050dde 0x166c0d9802b0ccd 0x2a9447983e103b6 0x7c23e89b506fe) (w 0x14dc00b801d1306 0x33438b89b10a0e 0x2c377821d06c2 0x14ec29e80030d32))) (q (q (w 0xfa008c0070022 0x172c469401d8006 0x26d429b83ed161a 0x33429e8135136e) (w 0x1c0442e87c506c2 0x7e00186ef172e 0xc3c5c88c291115 0x2f7c42f879913fa)) (q (w 0x141c06786fb07da 0x1c5c29e81350a6e 0x16fc01a800b0dde 0x28f2015c0030c5a) (w 0x1c1475b8c6d04f2 0x2c015801e806b 0xd42f1801e8057 0x217442887d5141a)))) (q (q (q (w 0x2f844fe8701075a 0x2c377802b07da 0x270429b88d8803f 0x4d429b88d28057) (w 0x70c01ac0030a7a 0x9a44da401f803e 0x1bc717802a807f 0x1a640038327007e)) (q (w 0x26c2015c0030602 0xfe00188d30a6e 0x14dc1af83970e6d 0x2c3a020c0030206) (w 0x141c01e8b39092a 0x7402088d51182 0xac01f81b50406 0x1f543cf80231676))) (q (q (w 0x37b4180885d10b2 0xd8420e800b003e 0x14ec00180070022 0x1a8c4da401d800e) (w 0x3240fe401f972e 0x1bec3cc85951852 0x5c086801f019e 0x26c4283800b01a6)) (q (w 0x7a011c53d1376 0x1b54592401f821a 0x76c1f085ed0366 0x8d4552867d0b36) (w 0x260c00f89b511e6 0x207c42e87c50c4e 0x2c0118ded10a2 0xda43ee810e803f)))))) (q (q (q (q (q (w 0x195c26286d50ed6 0xff418185f10bda 0x8d4552867d07ee 0xd8406689c31382) (w 0x207c42e87c50c4e 0x7c6f68851141a 0x7f200fc00b0046 0x217c3cc8b910a1a)) (q (w 0x141c37d8b51002e 0x744d88003003e 0x11fa008c0070022 0x4200ecb2d085a) (w 0x1c29d80070a7a 0xe400288a8800f 0x25bc1c688b0800b 0x8429c8003043a))) (q (q (w 0x1bfc5654005800a 0x1c45ac8e811362 0xc4b788b10f5a 0xf4c5ed84148023) (w 0xc38b88a9097a 0x504099882a803f 0x7c37f801d0272 0x2c28380170a6e)) (q (w 0xc00280110c52 0x1eb400640118042 0x42006c0030dfe 0x1cbc5e54011800e) (w 0x4400386a8803b 0x8e1cb84148043 0x2c2048085172e 0x14e44588003002a)))) (q (q (q (w 0x440038021000a 0x46003803b000b 0xd2010c0390269 0x23ca015c00502fa) (w 0x4ec5ef838714c6 0x1c5c34c80651362 0xe6001800b0dde 0xc00b83111305)) (q (w 0x21743ea8a651362 0x26ec00586ef0e02 0x14f40108039007e 0x1c00280110056) (w 0x1c29d8004800f 0x4400a8021172e 0xd92002c003000a 0x1e36882570e72))) (q (q (w 0xc45980711309 0x4600181a68017 0xd6200ac0030429 0xc1bc40178006) (w 0xae001835c8043 0x40a01cc00306bd 0xc078403d8006 0x11600180f88083)) (q (w 0x842023c0030209 0xc19c404b8006 0x14600183de809b 0xf02029c003158d) (w 0xc568405b8006 0x17e001833680bb 0x2bfa030c0030441 0xc38d40638006))))) (q (q (q (q (w 0x1ae0018ab880cf 0x1e8a036c0030645 0xc3bf406f8006 0x1e600187b880eb) (w 0x294a03dc0030a6d 0xc565407d8006 0x21e001855a8103 0x1692044c0030d95)) (q (w 0xc12c408b8006 0x2460018422811b 0x2c3a04ac00302a5 0xc08c40998006) (w 0x27e0018346813b 0x1eb2050c00301e9 0xc1e340a38006 0x2a60018334814f))) (q (q (w 0x1c2059c00309ad 0xc10740718006 0x2de001821a816b 0x21205dc0030275) (w 0xc07e40858006 0x2fe00183ce817b 0x16f2061c0030811 0xc13640c58006)) (q (w 0x32600180ea818f 0x160a065c0030789 0xc2fb40cf8006 0x356001857a81a3) (w 0x12f206bc0030ca1 0xc07f40d98006 0x186417e84d08007 0xe741d6827481b7)))) (q (q (q (w 0x3762f78b6b0cea 0x177a06fc117060d 0x28343a0836b18f2 0x21743e28235000e) (w 0x5a003c851103e 0xfb455240e3814e 0x1a603489bc81cb 0x1214273855f0a69)) (q (w 0x161c2c585b50b62 0xfb43828a37147a 0xe2413583bc81cf 0x38e2074ca0d0cfa) (w 0x17c44640eb8602 0x1ac0fe40098012 0x11c0fe405f80fa 0x2dc008407d8082))) (q (q (w 0x16c02f4011808e 0x103c1b882430492 0x202023c04d0196 0x440fe80410272) (w 0x4637f804d01a2 0x23447a868b008d 0x303c61e8e1101aa 0x2ec45980c3072e)) (q (w 0x214c4fa885d0faa 0x144df861b1ab2 0x11e4188a3a8083 0x1bfc040808b0a5d) (w 0x2dc05681fc80bf 0x38a040c0d1017a 0x4cc03a40ad807a 0x92c0298da680eb)))))))) (q (q (q (w 0x14e46588d9009a 0x2f600282dd13a5 0x38e002853d1365 0x14071800f1169) (w 0x22d2076c005137e 0x25742b440ef801a 0x2fc03a80790116 0x274a078c6ff0e8a)) (q (w 0x2f2076c00501da 0x23da05ec0ed0a3e 0x1ec00d88d702fe 0xfb42f18eb5000a) (w 0x35c4df88b5017a 0x27c48d40ed800a 0x3d600285070146 0x26fc45a80ed1396))) (q (w 0x161c50140ed800a 0x3b607180ec81ef 0x26fc07680ef12e5 0x155a076c0e3000a) (w 0x1de0ac815f00ee 0xebc30288f703ae 0x28c06b84c911ae 0x77c005116a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,8117414167029421940869),(2,229),(3,113949191067061485079814185),(4,14647277801657906708534),(5,117653516058648),(6,14429905049),(7,16980304025),(8,118210386386984),(9,62266616406588479379767441),(10,11611119749),(11,12617924756),(12,1015895),(13,14429708441),(14,4103507276490550161188408793711470519253319721),(15,63475320847241130275160088),(16,12953559213),(17,121508719468648),(18,113949191107594434233507895),(19,1459208065542299657),(21,103366039732372),(22,869299743725125656),(23,125358687723606),(24,1040449725315408025),(25,3002106140204028831645919347138601),(26,229401),(27,860288144343277592),(28,12617810068),(29,12214255641),(30,1286293),(31,5771952156),(32,7896030684407675756568),(33,49187399159698885837442717665382965284),(34,10268876933),(35,8276168941356044113800177635483679),(36,76473450389648306506375208),(37,1315075283132653572),(38,1499315),(39,135254359744647),(40,12617965732),(41,623979813995223900570492665884),(42,2072663),(43,1139536064412196919),(45,16980091054),(46,135252212572310),(47,8191322748212324016278),(48,135252682399894),(49,8412706204990915739805),(50,61577483518006),(51,1867923),(52,8322089024),(53,12617924741),(54,16577429668),(55,1139548706716352662),(56,1581209),(57,84121834545192),(58,1108003718115303572),(59,720663361822556200),(60,1153060609002799278),(61,1761437),(62,1220742),(63,76472970774302390058033192),(64,968380035039010856),(65,8117414157133615865989),(66,14765449369),(67,10000318488),(68,118209782268054),(69,1107994922022281365),(70,16912449560),(71,16980123703),(72,950360136958001300),(73,7708197100479039342841568797958221),(74,84122774085765),(75,370272078236985594391291418254612587675654),(76,10000318492),(77,16107044951),(78,12953510045),(79,1794201),(80,10537345173),(81,1253525),(82,9445818460257509826713),(83,12953559197),(84,16174817439),(86,12953469085),(87,106115153920072),(88,127008492937239),(89,1080982120821088388),(90,12617719955),(91,11074052136),(92,76170222364662123077484604),(93,12281454625),(94,1015908),(95,1108003718115483801),(97,12617965721),(98,103364361756712),(99,10537345160),(100,1107991073731584147),(101,139100503253032),(102,1491011),(103,114855701297622835530776692),(104,118209782013992),(105,1085485712528637982),(106,100615582687272),(107,125351036977176),(108,100059853537304),(109,113949191161637076784717855),(110,2535578531065630330133438769119278),(111,65969227100266820102851095985805058052),(112,1085485168209133654),(113,819225),(114,563012082741026871),(115,34896206304462205461749167787092864910168552767519),(116,562165247649023744225686252846745488031784),(117,11806425149668885520409),(118,819286),(119,563004934841499672),(120,1139543211305787545),(121,113948010570021857602674729),(122,15503909017),(123,14094708710797820026905),(141,1860034479222349855),(144,7932919690948250173494),(154,1753113),(168,562204626170375739585089633839797317853214),(176,1441187618913247257),(177,206723487694920),(181,10603446297),(191,4612154428526923341853),(195,62642404889800862149185412791263576129),(196,139104395829436),(199,140754468692183),(215,12885827648),(224,16980123831),(228,20771337530507940514334113866155491344),(229,125354258776196),(230,4280113035199211888665),(231,8523395679382683246727),(236,1153042464778739857),(248,548888),(254,9798992004),(255,117659959001142),(261,89464348029139843910254597),(276,1026915284114505769),(293,127005875298344),(295,933444572685569779638280314902),(296,83571205922840),(298,9298203948879618998377),(306,1139543211238670422),(313,91819959591047),(318,1044931881714614312),(319,8855234388183684874281),(321,1044931881714384936),(324,1612349146651205670),(330,4259929638040117430992961071562445587168575532),(332,117656066375744),(333,7181353014),(334,8855477608954727702660),(353,1139536064412303415),(356,125354526973976),(365,5903647235698736742416),(385,37783101322573159821279298),(390,132503030849576),(397,4280113035199211888669),(398,132504104607784),(439,55011954666223187994066972),(448,1396149423549374486),(451,14429905055),(465,125354795409436),(481,140743864459297),(485,15089999660526313381934),(488,3481969),(493,68726456811580),(498,11806479192865621934111),(522,121504424329276),(524,8855180337290299998354),(538,13578406981846893895725),(539,14020088513049668362285),(546,801724854700613693),(548,140753663352992),(549,4501473984978004402223),(550,62129655554115),(554,15385147564608570802221),(559,277332120254960645426268094510),(560,1459208065542299652),(564,125358017388676),(567,4280153589040026468414),(596,881489780646695517812570234948),(597,14020088513050675093573),(602,140752388202656),(607,37783101322572060175409218),(612,1286297),(614,132506789404712),(626,9445818453110684221600),(628,62642384599961502530856835863927971870),(652,139104395968727),(653,689131016531509288),(658,84122707042344),(659,106113073643544),(674,689131016531525672),(681,63473172354968809508570266264886673439),(682,4612077867333123833887),(692,16980353230),(700,1153054010523705551),(706,495453137306640409),(711,68626385287509873659948683947267604530),(721,138003139313814),(729,6973594403180871426110),(736,9224480048822248685746),(741,20771337627079958775538351597521453085),(748,14631420108),(759,2535578531065630330133438769119292),(770,4612077867333123825693),(775,113945870693662265891635229),(782,111225787599526599590420497),(791,12886147136),(805,1657386792460492841),(824,1153042461423247455),(826,68726859563070),(839,968374535332282392),(840,77380144848943670346776751),(859,139102583783488),(861,118209782268051),(864,7707625169460215990103404607668252),(865,1040437629077045423),(880,968382234062151812),(882,14362001433),(886,139104395911356),(899,1134975281590091806),(905,1139543211775852759),(910,563013732344332348),(915,106115153920087),(916,1040453574142976132),(921,77378373745325516384477342),(936,1396146123605008409),(939,2535563672459985595237813312790574),(940,1751958533056086060),(945,12885426201),(950,3318031),(951,3547409),(956,262470492037476332793191841836),(957,33854018585804027250196524),(969,3252519),(971,563007134334640159),(975,3547433),(978,1783483730447679532),(980,1819512527466643500),(981,1842030525603495980),(992,277332120254983152427275223071),(994,3547447),(995,1135033565236396137),(996,1787978535861379090),(1002,3547457),(1011,12728730841903350251586),(1012,14610298737421724516418),(1013,15385134060406556999730),(1028,1580821747216007212),(1036,3416421),(1039,3383655),(1048,15053020597939398524959),(1055,1720513060794449982),(1058,14020088509750731038780),(1071,14832746568),(1072,7084373967159050666048),(1089,4280113035200017334304),(1122,4280113035199211896863),(1124,15435874329),(1127,1139543212446818480),(1154,15301681193),(1157,16912449561),(1169,118210788843673),(1183,11437373174605322534943),(1188,563013732344332380),(1268,210015110283326),(1274,3416445),(1278,4280113035200151650336),(1280,16912679036),(1281,14094708639879320035353),(1286,3383679),(1294,309521886338974364513270726688),(1296,4501428928088392564768),(1298,139104395968717),(1303,1396146124410314777),(1307,210015110414398),(1308,633901471333153050184327233708),(1310,1720443783441031223),(1329,4280113035200017203231),(1339,7896071240446439505981),(1342,1139548159645024417),(1344,421967749321874574138931722802801987092486),(1345,3449209),(1348,35063018201395003960590353),(1362,68727060881470),(1364,37783211921949166198513696),(1389,210023566000190),(1397,8855464076159572877366),(1408,124826203083700328024465463),(1414,93695551328666361425813529),(1448,127008023134415),(1453,262472003526792244406432153644),(1456,1026940575902449812),(1461,68726456827966),(1463,1720443782971187231),(1476,87971199107205),(1485,106113676853272),(1487,1139548160853377244),(1488,7748189985644614468088869446729758),(1489,13909408043659810168880),(1500,140752387186721),(1506,1080989267109158966),(1508,125354929627166),(1509,111225344855152482161532969),(1516,1720443782971269151),(1517,9297978754048064987190),(1518,9298194926832661831741),(1519,1134992872836702269),(1523,15301746793),(1524,125356540239926),(1528,16913301621),(1545,106113676853276),(1552,108202698242202934377373737),(1554,210014103412795),(1564,13135216812939207835715),(1566,1711436585461653564),(1572,1711436585461653596),(1574,210014908588079),(1577,13134604256868827963428),(1585,107598678058756989990314020),(1590,1441220604597854240),(1597,13134604256868827963460),(1610,609133602644441514852582883474),(1660,87971199090823),(1671,14765711556),(1674,107599010140684363212816420),(1675,107598678099293235598630948),(1676,8191322730618124664967),(1680,14765670533),(1685,118211392774279),(1692,1396198901773951026),(1706,13909394532861196697679),(1708,25233784933),(1710,1108003719927685270),(1712,88521222651934),(1714,88520954216476),(1724,1108007568553951367),(1748,11806425149670295044137),(1770,2150170654704944627616125928456236),(1782,206716575555625),(1800,1441187618913255455),(1806,135254359924886),(1813,118208238657683),(1818,16980304068),(1819,16980304005),(1829,141303418421312),(1834,100615985504404),(1847,115465993126336620609208367),(1882,15436906601),(1883,1441187618040913952),(1892,10201260056),(1898,1245271),(1923,125357211328576),(1925,1080989267780247616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2690538 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2414019858d16d5 0x22d405180d707da 0x1405e80ed01de 0x39542aa88f68067) (w 0x25cc02680bb088a 0x28c06b80bd0066 0x14ec00280ed116a 0x6dc4fe403381da)) (q (w 0x3c03f85b2817b 0x1d1413286ed0892 0x22f203fc005083a 0x2f207cc9c7001e) (w 0x1fc22483970c42 0x3e43a282650dda 0x1bc404940bd8de2 0xf2c36040938c16))) (q (q (w 0x2dac0bf858b1062 0x214c4fa86750c7e 0x1ec46040fb8e02 0xf400b40fd91ea) (w 0x235400d889c802f 0xe5c3f5832b002e 0x2e8407e88450a92 0x283404980fb0b96)) (q (w 0x18fc342881913ea 0x19d45b5885310a2 0x16ec305844b0e02 0x1c141f686f103e2) (w 0x1ec26488b2802f 0x2274164817e81f7 0x3d446a40fd800a 0x1f9c29f40ff91b2)))) (q (q (q (w 0x158c2b0863d0b22 0x2aa450e8a210c3e 0x3fc1d781bb02fe 0xfb437881f101fa) (w 0x40607d80170e0a 0x23e207fc0ff1139 0x17ba00dc01b01ea 0x1400d89c3005e)) (q (w 0x22e416485ee8037 0x3ec07f83af03e2 0xfb405e808d002e 0x6c002803306c2) (w 0x3ec08080ff075e 0x2f404681f1002e 0x5e019836107da 0x17200dc0e11165))) (q (q (w 0x38d445486ff0dc2 0x1e400d800f1c6e 0x2342ba80f90e8a 0x25c4283801e8037) (w 0x28c72a88f4803f 0x2ec4598a7714c6 0x3ec20e801f0022 0x2f60028be880f3)) (q (w 0x1e405e8011005d 0x1e600286f1083a 0x7e4b8807b003d 0x3444f83f301f9) (w 0x105205ec07b070e 0x2f44598085088a 0x1e4310801f009a 0x5e01980170036))))) (q (q (q (q (w 0x2d42ec8d2b03f9 0x1d140c78189018a 0x5745c4851a8037 0x1e60eb812d1c56) (w 0x3863a2818f09c9 0x233c75a80a50bb1 0x6c0c7805b061a 0x3e600286070e8a)) (q (w 0x38202ec68f00b9 0x3862cd81d7144a 0x11453e827303f9 0x17c04485a300b6) (w 0x2fc03a80c90116 0x34647158544808b 0x17e05081e1018e 0x37403ac0930ef1))) (q (q (w 0x2dac62684cf0b16 0x20641f988c50cea 0x1f546368851141a 0x214c4fa843710ba) (w 0xcc38286f10e02 0xd9c04985528113 0x1f1404481a1049e 0x27d421b881910ba)) (q (w 0x28f41f6870510a6 0x1bc43808851141a 0x13cc348408b8066 0x16c3a285690e56) (w 0x19a43818b9e817f 0x15e42c385d90e82 0xc3450680bf0e26 0x6c380805b10a2)))) (q (q (q (w 0x2e7a00dc18f01f2 0x1c4c334858715b6 0x262405285690bb2 0x1c044288007141a) (w 0x23b41ff801b0c42 0x3c4070818f0242 0x1c4378808d1c96 0xcac69c8d5c800f)) (q (w 0x27c0678b610dbe 0x1f144fa85070146 0xffc380885d10a6 0x1bc403c88ed1e0e) (w 0x14003870500e2 0x1e607a89888037 0x1884380800701b6 0x2c038898f0036))) (q (q (w 0x1e01986f1002e 0x248c2358c2100f1 0x214440f800711da 0x1bc400d86210e02) (w 0x1c44c7800b0066 0x344b44007802e 0x5c0058071000e 0xd9c06087c8800f)) (q (w 0xa543f483331602 0x1c142dd809308aa 0xffc5b5858b0b22 0x27d440c885d0f8a) (w 0x2144506881f10a6 0x1cca006c6f10e02 0x3445b401b8042 0x19d433d8a39099a)))))) (q (q (q (q (q (w 0x149c38b88b903e2 0x2a400d889f07fe 0x143a58361063a 0x3252010c0050592) (w 0x1e6002850700ce 0x8bc626820b01bd 0xcc22f87e9050e 0x1ec44e409387fe)) (q (w 0x19644a48563013f 0x3404940a58de2 0x1e5c33a85910b16 0x1c1445c81f107fe) (w 0x283442e879f0f8a 0x294378870110a2 0x149c45e80210c42 0x5c00580071156))) (q (q (w 0x2e6c224400d8066 0x22f43a5800b001a 0x3600380171156 0x27d42838087019d) (w 0x18402c870110a6 0x1bfc01b83730c3e 0x3406c804d015e 0x1c45585270e0a)) (q (w 0x5c00580330de2 0x51c03f8a00800f 0xfb401986f1000e 0xe043e0400b86c2) (w 0x5845018eb705f2 0x6f408681cd0b0a 0x283442e87c50faa 0x1bc4310870110a2)))) (q (q (q (w 0x1f141f68b0d0066 0x1bc4310870110ba 0x166c479400d8066 0x3448585190a7a) (w 0xd2005c0070016 0x19d431f808b0b96 0x1c1f68361019a 0x93c0588bdc801b)) (q (w 0x161c03d800d0bde 0x1c0433a8b6b0c7e 0x3341f680330de2 0x1f2006c71706c2) (w 0x217c2c385171af2 0x70c37d8b511442 0x1ec01f8eb517be 0x1c14006861f0a0e))) (q (q (w 0xcc1f6800b0e2e 0x1702005c005000e 0x4e435d806f0496 0x32c03581fd0a1e) (w 0x1402686ff01a2 0x23ac2cd8518801b 0x1bb44858006802f 0x21743ea8161072e)) (q (w 0xcc00386f10e02 0xde1c3816a8043 0x1c0108707002e 0x92c3e340178016) (w 0x14303897d04aa 0xcc00b86210092 0x2c20e8007028e 0x313400487a4802f))))) (q (q (q (q (w 0x6f40e683e50112 0x2144506885d0faa 0x1c0442989f5086e 0x2601987050de2) (w 0xa6c00480370075 0x2600b800b000e 0x24310801117d1 0x14019841d0016)) (q (w 0x2e29e80688013 0x1dea00bc009000e 0x1b54199845500ea 0x18fc2c8858b05a2) (w 0x16143cb8751145e 0x21743e28361019a 0x1c0442989f51032 0x8638280330de2))) (q (q (w 0x34a024c07b1199 0x1c00480210a7a 0x13c0fe4017802e 0x2dc75a86fb00ce) (w 0x1d44116827d0506 0xffc51b88790f8a 0x1a45e480050c0e 0xc7400d8a390cf6)) (q (w 0x1d8c3a5808f0152 0x1884002860706c2 0x1c01980170c3e 0x14f403240178012) (w 0x2600b8009000e 0x260048135000d 0x1f4690856716c1 0x166c0e7872916a2)))) (q (q (q (w 0x26ea00bc0050a0e 0x1e00380090a7a 0x6dc0e2853905b5 0x240405183af13fa) (w 0xfb408d80551182 0xcc378870110a2 0x2f640ff4009800e 0x23200dc51f11d6)) (q (w 0x15404280c30046 0x214450680090036 0x1c01986f10e02 0x75c05180768013) (w 0x3b2426480090043 0x21840484023800e 0x36402680d5019e 0x8438288ed16de))) (q (q (w 0x1c435b808d0146 0x1c9c06c404f8a3e 0x22ac054889f16de 0x2834011804f04a2) (w 0x1c04429885113ea 0x8e00380330de2 0xe8a02cc0051791 0x24fc19584450c0a)) (q (w 0x1645ec88790f8a 0x142648055011a 0x14c1d7860480c3 0x1540518059011a) (w 0x8403084c9083a 0x14e00282c88043 0x14c03880211e0d 0x1c01980230c16))))))) (q (q (q (q (q (q (w 0x14ec0034021800a 0x15404640218042 0x8e003853b000e 0x22029ced5000d) (w 0x72a004c89f0992 0x57c67c8159012a 0x14c00280a303ae 0x28340118bd90012)) (q (w 0x84310870110a2 0x2600380330de2 0x22010c6eb00c5 0x2332004c0070a76) (w 0x260a011c89d00e2 0x262a019c8b100e2 0xca029c8b900e2 0x2600480070a72))) (q (q (w 0xc01582b90451 0xe002803d0336 0x26003853b0011 0x29c2bb80210159) (w 0x26c003402b800a 0x27c45940078012 0x3c02b803e8013 0x25c2019c08d000a)) (q (w 0x240468033001e 0xce00282c28013 0x57444a8a7d0539 0x4c40398525107e) (w 0x283405a80c503fa 0x2a245318851072e 0x1c34c86f11ab2 0x3c019403f87e6)))) (q (q (q (w 0x12a4252804680ab 0x38dc71a845d08d2 0x28343d580050aea 0xeac1cd82f71032) (w 0xc6c4298851072e 0x186c3788d5914c6 0xcc02a88b51172 0x140dd81f1000e)) (q (w 0xeac17b80e8808f 0x298c01f831b10a2 0x2fa445486f11ab2 0x11c14d897312e2) (w 0x140dd83f3000e 0x146ac88b4807f 0x10ac3e98a8300aa 0x189c0dd83f30602))) (q (q (w 0x35644b94047800e 0x10ac3e98a83008e 0x6ec01f86270602 0x23400383f30012) (w 0x3c44f4009800a 0xfe004808d11ea 0x13a4612880902a1 0xfb433e846f086a)) (q (w 0x214450688531032 0x1bc4380885907a2 0x22da023c0070c36 0x22e44588047002e) (w 0x7c40198055116a 0x1401f8009011a 0x25c400788a88013 0x27f2004c08d0012))))) (q (q (q (q (w 0xce5b583db0786 0x2dac53b855f0ce1 0x2f7201fc0b91292 0x1a6402f80c5053a) (w 0x13fa023c397000e 0x2ac47b89cb0062 0x39c5e581c90c9e 0x6dc5dc85b5096a)) (q (w 0xf4402383010856 0xeb42c387d5141a 0x21744288859073a 0xcc5b5863f0d06) (w 0x2fc45f386750e02 0x7c4003869901ca 0x1d3400283ed0e2e 0x107400386990e2e))) (q (q (w 0x1bc4327803e8063 0xfb401889bf005e 0x1a6400487170e9a 0xbe002841d000e) (w 0x140048be9003d 0xe741d68dd4803f 0x2945b586830d02 0x186c4a483030e3a)) (q (w 0x22d445c86f10c9e 0x7c1f6802f1166 0x140f880070012 0x1bfc09980448013) (w 0xbe0208006803f 0xc6004841d003e 0xe5c02d8e1100b9 0x3637f80bb001a)))) (q (q (q (w 0x23143478e1d113d 0x21743ea800d0602 0x1bfc378861b0e02 0x1c01888b3116a) (w 0x3600280090176 0x23405e802f0011 0x26d2004c009001a 0x24003853d004a)) (q (w 0x1e407b88f2801b 0x1bec0a380170a7a 0x283442e87c5001a 0x38c30d8d5910a2) (w 0x2401d80070012 0x4620e8010801b 0x1c00880eb006d 0x58a006c00d0012))) (q (q (w 0x1f4c541853d17ce 0x140048007001a 0x343728008801b 0x23c00788aa8013) (w 0x7c455400d811a 0x23400680d90382 0x2e00482990016 0x363ac87890095)) (q (w 0x3e003867d0511 0x19f44c3898b097d 0x4600280070c22 0x7e03880e31169) (w 0x2400580cd0022 0xd8c2c74011800a 0xe5c101897700da 0x30f40078d170606)))))) (q (q (q (q (q (w 0x207c008864f0b76 0x214c428881913ea 0x19f455286110e02 0x1bbc06680070e0a) (w 0x106401c400f8016 0x22ac6b280a11c56 0x4646680070d32 0x3c2c380860f0091)) (q (w 0x2434c89871316 0x2c37780cd000e 0x1400f8025800a 0x14c307809e803f) (w 0x1bbc30d870100e2 0x161c1b7402f800e 0x141c0338017192a 0x1bec038860f00f6))) (q (q (w 0x1c04004802f1192 0x7c00386ef0c36 0x2c066800f004a 0x1174687400f800a) (w 0x25242af800f18f6 0x1c0442988190c9e 0x2c377801f0c36 0x38c06b400f800e)) (q (w 0x7e0d78006802f 0x4631781470021 0x4404080990071 0x193c38e839701a2) (w 0x4600386ef0c36 0x20c00a827f0881 0x22dc05981e50d86 0x1c34c802d0046)))) (q (q (q (w 0x7c01a8071009a 0x19f4380860f0022 0xd8414d844d0606 0x25242af871d072e) (w 0x1c076861b0c9e 0x24007800b0dde 0x23540f2802a801f 0x265c30d87010c1e)) (q (w 0x1bd400489851386 0x2c003800f137e 0x2e00c8009800a 0x3e00580ef0011) (w 0x3436a80011501 0x27d42558c630b9a 0x1a0c5ad87c51032 0xeb442e88530c7e))) (q (q (w 0x1c0433a8b6b073a 0x193c30d89490e3a 0x39437787050012 0x361f6800b000e) (w 0x34007c53b001d 0x2ee400e400d8012 0xf446d4842b073a 0x1a0c2c385890faa)) (q (w 0x2dac42e88591746 0x189c6f683010cea 0x1d3400483ed001a 0x1c5c0038699083a) (w 0x764009400d8016 0x7444b7861d1112 0x28341e8803d0036 0x21642af839717b6))))) (q (q (q (q (w 0x1c044a4871d10a2 0x344b98bc515d6 0x1d343778009019a 0x1c5c0038699083a) (w 0x22006c0050016 0xa404b400f801e 0x13c423080270002 0x27a420f86a70a72)) (q (w 0x1d5c3ed87f50eda 0x314c63183cb0f52 0xeb41ce86ef1a2a 0x193c3828e6f17b2) (w 0x1c30d80090016 0x4610180508003 0x206450683d10002 0x21646aa83970ede))) (q (q (w 0x1c7442e885310a2 0x186c4a4844d0e02 0x1c14003800f0c9e 0x3405d800b0dde) (w 0x1e4c00880428003 0x30e432581870f4a 0xf441cb839d1d6e 0x220c3ea879f1032)) (q (w 0x2174429885901e6 0x43138ded0602 0x1c00683610176 0x2c37787170012) (w 0x1400b8001800a 0x2274609802a801b 0x13c3078b6f1156 0x1bbc004805301b2)))) (q (q (q (w 0x27d400380cd0016 0x3e4288a0d10a6 0x1c04007853b0011 0x1bbc003800d0c36) (w 0xa007c0010016 0x2dbc0118d610042 0x2402980d90c1e 0xe5c4288a0d019a)) (q (w 0x2c624855f187a 0x14003885313ea 0x1c6f6800d0a76 0x24000800f0016) (w 0x22ac04e889c8007 0x4029804f0c1e 0x27d4327844d0006 0x1c044288a0d10a6))) (q (q (w 0x24003800d0c36 0x2429d800b0dde 0x30c04e88aa801f 0x30e4307853b0046) (w 0xe5c31387171032 0x214c4fa800d187a 0x2c003800f1bda 0x1400480010006)) (q (w 0x40088c528003 0x27d40068c3d072e 0x189c6f688531032 0x1bbc0038003001e) (w 0x16 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h59 h60 h63 h64 h92 h100 h106 h112 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u124 := (R u60 Z3052 60)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2690538 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R u65 Z875 65) 85),(R u63 Z1573 63),Z2644⟩,⟨⟨Z262,Z3898,Z262,Z262⟩,(R Z1039 u92 92),(R Z1813 u100 100),(R u63 Z2814 63)⟩,⟨⟨(R u106 Z503 106),Z3979,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1200,Z2064,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z678,Z4066,Z678,Z678⟩,(R u21 Z1452 21),(R u106 Z2373 106),Z3458⟩⟩,⟨⟨⟨Z35,Z3787,Z35,Z35⟩,Z926,Z1609,(R u60 Z2662 60)⟩,⟨⟨Z336,Z3920,Z336,Z336⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1901 101),(R Z2880 u64 64)⟩,⟨⟨Z538,Z4001,Z538,Z538⟩,Z1228,(R u44 Z2175 44),(R Z3180 u64 64)⟩,⟨⟨Z731,Z4090,Z731,Z731⟩,Z1507,Z2426,Z3517⟩⟩,⟨⟨⟨Z88,Z3827,Z88,Z88⟩,Z962,(R Z1653 u92 92),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z421 1),Z3940,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1112 85),(R u101 Z1941 101),Z2909⟩,⟨⟨Z558,(R Z4022 u100 100),Z558,Z558⟩,(R u121 Z1277 121),Z2276,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z788,Z4126,Z788,Z788⟩,Z1533,Z2537,Z3577⟩⟩,⟨⟨⟨Z146,Z3868,Z146,Z146⟩,Z990,(R Z1734 u42 42),Z2777⟩,⟨⟨Z471,Z3959,Z471,Z471⟩,(R u85 Z1167 85),(R u101 Z1999 101),(R u121 Z2939 121)⟩,⟨⟨Z618,Z4044,Z618,Z618⟩,Z1341,Z2339,Z3328⟩,⟨⟨(R u112 Z816 112),Z4159,(R u112 Z816 112),(R u112 Z816 112)⟩,Z1553,(R Z2593 u122 122),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,Z898,Z1584,Z2648⟩,⟨⟨Z289,Z3902,Z289,Z289⟩,(R u21 Z1045 21),Z1841,(R u63 Z2826 63)⟩,⟨⟨Z512,Z3984,Z512,Z512⟩,Z1205,(R u121 (R u106 Z2096 106) 121),(R u57 Z3112 57)⟩,⟨⟨Z687,Z4072,Z687,Z687⟩,(R u85 Z1481 85),(R u63 Z2394 63),Z3488⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,Z932,(R Z1630 u64 64),(R u60 Z2667 60)⟩,⟨⟨(R Z352 u69 69),Z3924,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1080 21),(R u37 Z1908 37),Z2886⟩,⟨⟨Z543,Z4006,Z543,Z543⟩,Z1232,Z2213,Z3192⟩,⟨⟨Z749,Z4095,Z749,Z749⟩,Z1513,(R u112 Z2471 112),Z3524⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3833,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,(R Z1658 u92 92),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z440 65),Z3944,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1131 21),(R u37 Z1961 37),(R u57 Z2916 57)⟩,⟨⟨Z566,Z4028,Z566,Z566⟩,(R Z1309 u28 28),(R u37 Z2287 37),(R u112 Z3306 112)⟩,⟨⟨(R Z799 u48 48),Z4131,(R Z799 u48 48),(R Z799 u48 48)⟩,Z1539,Z2554,Z3593⟩⟩,⟨⟨⟨Z157,Z3876,Z157,Z157⟩,(R Z1013 u28 28),(R Z1761 u100 100),Z2793⟩,⟨⟨Z486,Z3964,Z486,Z486⟩,(R u85 Z1171 85),Z2017,(R u121 Z2943 121)⟩,⟨⟨(R Z643 u5 5),Z4050,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1365 u28 28) u59 59),(R u112 Z2358 112),Z3341⟩,⟨(R u112 Z821 112),Z1558,Z2613,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R u65 Z22 65),(R u65 Z22 65)⟩,Z904,Z1596,(R u60 Z2652 60)⟩,⟨⟨Z305,Z3908,Z305,Z305⟩,(R u85 Z1061 85),(R u101 Z1889 101),Z2842⟩,⟨⟨Z522,Z3988,Z522,Z522⟩,Z1217,(R u121 Z2109 121),(R u121 Z3138 121)⟩,⟨⟨Z700,Z4077,Z700,Z700⟩,(R u85 Z1490 85),(R u63 Z2402 63),Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3814,(R u65 Z64 65),(R u65 Z64 65)⟩,Z943,Z1635,Z2680⟩,⟨⟨Z386,(R Z3928 u100 100),Z386,Z386⟩,(R u85 Z1103 85),Z1931,Z2898⟩,⟨⟨Z547,Z4010,Z547,Z547⟩,(R u57 Z1245 57),(R Z2219 u108 108),(R Z3207 u122 122)⟩,⟨⟨Z773,(R Z4104 u100 100),Z773,Z773⟩,Z1517,(R u112 (R Z2484 u108 108) 112),Z3557⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,Z980,(R u37 (R u1 Z1677 1) 37),Z2765⟩,⟨⟨(R u65 Z447 65),Z3948,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1142 21),(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨⟨Z592,Z4034,Z592,Z592⟩,Z1313,(R u101 Z2310 101),Z3318⟩,⟨⟨(R u112 Z807 112),Z4144,(R u112 Z807 112),(R u112 Z807 112)⟩,Z1543,Z2565,Z3615⟩⟩,⟨⟨⟨Z172,Z3882,Z172,Z172⟩,Z1021,Z1775,Z2797⟩,⟨⟨(R u106 Z495 106),Z3968,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1188,(R Z2033 u48 48),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z660,Z4055,Z660,Z660⟩,(R Z1388 u92 92),Z2365,Z3410⟩,⟨Z830,(R u63 Z1562 63),(R Z2619 u59 59),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,Z922,(R Z1604 u127 127),(R u60 Z2656 60)⟩,⟨⟨Z331,Z3914,Z331,Z331⟩,(R u85 Z1066 85),(R u101 Z1894 101),Z2859⟩,⟨⟨Z530,(R Z3993 u100 100),Z530,Z530⟩,Z1223,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3166⟩,⟨⟨Z721,Z4084,Z721,Z721⟩,Z1501,(R u112 Z2413 112),Z3509⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,Z954,Z1646,(R (R Z2699 u100 100) u124 124)⟩,⟨⟨Z405,Z3934,Z405,Z405⟩,(R u85 Z1108 85),(R u101 Z1936 101),Z2904⟩,⟨⟨Z554,Z4018,Z554,Z554⟩,(R u121 Z1265 121),(R u60 (R u44 Z2231 44) 60),(R u63 Z3226 63)⟩,⟨⟨Z779,(R Z4109 u100 100),Z779,Z779⟩,Z1527,Z2488,Z3570⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3862,(R u65 Z128 65),(R u65 Z128 65)⟩,Z984,(R u101 (R u65 Z1703 65) 101),Z2770⟩,⟨⟨Z459,Z3954,Z459,Z459⟩,(R u85 Z1156 85),(R u101 Z1995 101),(R u121 Z2935 121)⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4038 u100 100),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2320 101),Z3323⟩,⟨⟨(R u112 Z812 112),Z4150,(R u112 Z812 112),(R u112 Z812 112)⟩,Z1547,(R Z2588 u122 122),Z3639⟩⟩,⟨⟨⟨Z184,Z3886,Z184,Z184⟩,Z1034,Z1808,Z2804⟩,⟨⟨Z499,Z3974,Z499,Z499⟩,Z1193,(R u112 Z2051 112),(R u57 Z2955 57)⟩,⟨⟨(R Z669 u69 69),Z4060,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1392 u92 92),(R u112 Z2369 112),Z3428⟩,⟨(R u21 (R u1 Z849 1) 21),(R u63 Z1569 63),Z2639,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3749,(R u1 Z5 1),(R u1 Z5 1)⟩,Z883,Z1574,Z2645⟩,⟨⟨Z284,Z3899,Z284,Z284⟩,(R Z1040 u92 92),(R Z1814 u100 100),(R u63 Z2815 63)⟩,⟨⟨(R u106 Z504 106),Z3981,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1201,(R u57 Z2083 57),Z3105⟩,⟨⟨Z680,(R Z4067 u100 100),Z680,Z680⟩,Z1470,(R u106 Z2374 106),Z3465⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3789,(R u1 Z37 1),(R u1 Z37 1)⟩,Z927,(R Z1627 u28 28),Z2663⟩,⟨⟨Z344,Z3921,Z344,Z344⟩,Z1076,(R u101 (R Z1904 u69 69) 101),(R Z2881 u64 64)⟩,⟨⟨Z539,Z4002,Z539,Z539⟩,Z1229,(R u44 Z2177 44),(R Z3181 u64 64)⟩,⟨⟨Z733,Z4092,Z733,Z733⟩,Z1510,(R Z2434 u127 127),Z3519⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3828,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,(R Z1654 u92 92),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z429,Z3941,Z429,Z429⟩,Z1128,Z1958,Z2910⟩,⟨⟨Z559,Z4024,Z559,Z559⟩,(R u121 Z1280 121),(R u37 Z2278 37),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z789,Z4127,Z789,Z789⟩,Z1536,Z2541,Z3578⟩⟩,⟨⟨⟨Z148,Z3873,Z148,Z148⟩,Z1001,(R u106 Z1755 106),Z2790⟩,⟨⟨Z473,Z3961,Z473,Z473⟩,(R u85 Z1168 85),(R u101 Z2000 101),(R u121 Z2940 121)⟩,⟨⟨Z619,Z4045,Z619,Z619⟩,Z1352,Z2349,Z3331⟩,⟨⟨(R u112 Z818 112),Z4163,(R u112 Z818 112),(R u112 Z818 112)⟩,Z1554,Z2594,Z3658⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z899,Z1585,(R u60 Z2649 60)⟩,⟨⟨Z291,Z3904,Z291,Z291⟩,(R u21 Z1046 21),(R u37 Z1873 37),Z2829⟩,⟨⟨Z515,Z3985,Z515,Z515⟩,Z1213,(R u121 (R u106 Z2100 106) 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z694,Z4073,Z694,Z694⟩,(R u85 Z1482 85),(R u63 Z2398 63),Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,(R u1 Z43 1),(R u1 Z43 1)⟩,Z934,(R (R Z1631 u28 28) u64 64),Z2670⟩,⟨⟨Z353,Z3925,Z353,Z353⟩,(R u21 Z1081 21),(R u37 Z1910 37),Z2887⟩,⟨⟨Z544,Z4007,Z544,Z544⟩,Z1235,Z2214,Z3204⟩,⟨⟨Z760,Z4096,Z760,Z760⟩,Z1514,(R u112 Z2475 112),Z3525⟩⟩,⟨⟨⟨Z113,Z3835,Z113,Z113⟩,Z971,Z1659,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z441 65),Z3945,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1133 21),(R u37 Z1969 37),(R u57 Z2918 57)⟩,⟨⟨(R u44 Z578 44),Z4029,(R u44 Z578 44),(R u44 Z578 44)⟩,(R Z1310 u28 28),(R u37 Z2290 37),(R u112 Z3310 112)⟩,⟨⟨Z804,Z4141,Z804,Z804⟩,Z1540,Z2560,Z3596⟩⟩,⟨⟨⟨Z158,Z3879,Z158,Z158⟩,(R Z1014 u28 28),Z1765,Z2794⟩,⟨⟨Z488,Z3965,Z488,Z488⟩,Z1180,Z2023,(R u121 Z2944 121)⟩,⟨⟨Z645,Z4051,Z645,Z645⟩,(R (R Z1366 u28 28) u59 59),(R u112 Z2359 112),Z3349⟩,⟨(R u112 Z822 112),Z1559,(R Z2615 u59 59),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,(R u65 Z23 65),(R u65 Z23 65)⟩,Z906,(R Z1601 u127 127),Z2653⟩,⟨⟨Z308,Z3910,Z308,Z308⟩,(R u85 Z1062 85),(R u101 Z1890 101),Z2851⟩,⟨⟨Z524,Z3990,Z524,Z524⟩,Z1219,(R u106 Z2161 106),(R u121 Z3150 121)⟩,⟨⟨Z709,(R Z4079 u100 100),Z709,Z709⟩,(R u85 Z1493 85),(R Z2404 u48 48),Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,Z944,Z1636,Z2686⟩,⟨⟨Z400,Z3930,Z400,Z400⟩,(R u85 Z1104 85),(R u101 Z1932 101),Z2900⟩,⟨⟨Z548,Z4013,Z548,Z548⟩,(R u57 Z1248 57),(R Z2220 u108 108),(R Z3209 u122 122)⟩,⟨⟨Z775,(R Z4106 u100 100),Z775,Z775⟩,Z1518,(R u112 Z2485 112),Z3563⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,Z981,(R u37 (R u1 Z1678 1) 37),Z2766⟩,⟨⟨(R u65 Z449 65),(R Z3949 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1143 21),(R u101 Z1986 101),(R u57 Z2926 57)⟩,⟨⟨Z596,Z4035,Z596,Z596⟩,(R Z1314 u28 28),(R u101 Z2311 101),Z3319⟩,⟨⟨Z808,Z4146,Z808,Z808⟩,Z1544,Z2566,Z3616⟩⟩,⟨⟨⟨Z175,Z3883,Z175,Z175⟩,Z1022,Z1782,Z2800⟩,⟨⟨Z496,(R Z3969 u100 100),Z496,Z496⟩,Z1189,(R u112 Z2045 112),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R Z665 u69 69),Z4057,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1389 u92 92),(R u112 (R u106 Z2366 106) 112),Z3412⟩,⟨(R u21 (R u1 Z836 1) 21),(R u63 Z1563 63),Z2625,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,Z923,(R Z1605 u127 127),(R u60 Z2658 60)⟩,⟨⟨Z332,Z3916,Z332,Z332⟩,(R u85 Z1068 85),(R u101 Z1895 101),Z2860⟩,⟨⟨Z531,(R Z3994 u100 100),Z531,Z531⟩,Z1225,(R (R u106 Z2168 106) u122 122),Z3175⟩,⟨⟨Z723,Z4087,Z723,Z723⟩,Z1503,(R u112 Z2415 112),Z3510⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,Z956,Z1647,Z2700⟩,⟨⟨Z406,Z3935,Z406,Z406⟩,(R u85 Z1109 85),(R u101 Z1937 101),Z2906⟩,⟨⟨Z555,Z4019,Z555,Z555⟩,(R u121 Z1268 121),(R u60 (R u44 Z2233 44) 60),(R u63 Z3231 63)⟩,⟨⟨Z780,(R Z4110 u100 100),Z780,Z780⟩,Z1529,(R u57 Z2490 57),Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R u65 Z129 65),(R u65 Z129 65)⟩,Z985,(R u101 (R u65 Z1704 65) 101),Z2771⟩,⟨⟨Z460,Z3955,Z460,Z460⟩,(R u85 Z1157 85),(R u101 Z1996 101),(R u121 Z2936 121)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4040,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2322 101),Z3325⟩,⟨⟨(R u112 Z813 112),Z4152,(R u112 Z813 112),(R u112 Z813 112)⟩,Z1548,(R Z2589 u122 122),Z3641⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3895,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1036 u92 92),Z1809,Z2806⟩,⟨⟨(R u106 Z500 106),Z3975,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1194,(R u112 Z2052 112),(R u121 Z3039 121)⟩,⟨⟨(R Z670 u69 69),Z4061,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1393,(R u112 Z2370 112),Z3433⟩,⟨(R u85 (R u65 Z862 65) 85),Z1570,Z2641,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3752,(R u1 Z9 1),(R u1 Z9 1)⟩,Z894,Z1580,Z2646⟩,⟨⟨Z287,Z3900,Z287,Z287⟩,(R Z1041 u92 92),(R u44 Z1823 44),(R u63 Z2823 63)⟩,⟨⟨(R u106 Z505 106),Z3982,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1202,(R Z2086 u42 42),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z684,Z4069,Z684,Z684⟩,(R u85 Z1475 85),Z2375,Z3467⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3792,(R u1 Z38 1),(R u1 Z38 1)⟩,Z929,(R (R Z1628 u28 28) u64 64),(R u60 Z2664 60)⟩,⟨⟨(R Z347 u69 69),Z3922,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1077 21),Z1905,(R Z2884 u64 64)⟩,⟨⟨Z541,Z4003,Z541,Z541⟩,Z1230,Z2183,(R Z3182 u64 64)⟩,⟨⟨Z745,Z4093,Z745,Z745⟩,Z1511,(R u112 Z2465 112),Z3521⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,(R u1 Z102 1),(R u1 Z102 1)⟩,Z968,(R Z1655 u92 92),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z434 65),Z3942,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1129,(R u37 Z1959 37),Z2911⟩,⟨⟨Z564,Z4026,Z564,Z564⟩,Z1282,(R u37 Z2281 37),(R u112 Z3304 112)⟩,⟨⟨Z791,Z4128,Z791,Z791⟩,Z1537,Z2542,Z3579⟩⟩,⟨⟨⟨Z151,Z3874,Z151,Z151⟩,Z1002,(R u106 Z1756 106),Z2791⟩,⟨⟨Z476,Z3962,Z476,Z476⟩,(R u85 Z1169 85),Z2009,(R u121 Z2941 121)⟩,⟨⟨Z621,Z4046,Z621,Z621⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2351 u42 42) u48 48),Z3335⟩,⟨(R u112 Z819 112),Z1556,Z2601,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R u65 Z19 65),(R u65 Z19 65)⟩,Z901,Z1587,Z2650⟩,⟨⟨(R Z296 u69 69),Z3905,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1879 37),Z2838⟩,⟨⟨Z518,Z3986,Z518,Z518⟩,Z1215,(R u121 Z2102 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z697,Z4074,Z697,Z697⟩,(R u85 Z1487 85),(R u63 Z2399 63),Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R u65 Z62 65),(R u65 Z62 65)⟩,Z936,(R (R Z1632 u28 28) u64 64),Z2674⟩,⟨⟨Z374,Z3926,Z374,Z374⟩,(R u21 Z1083 21),(R u37 Z1911 37),Z2888⟩,⟨⟨Z545,Z4008,Z545,Z545⟩,(R u57 Z1239 57),(R Z2217 u108 108),(R Z3205 u122 122)⟩,⟨⟨Z769,Z4099,Z769,Z769⟩,Z1515,(R u112 (R Z2482 u108 108) 112),Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3841,(R u65 Z115 65),(R u65 Z115 65)⟩,Z972,(R u37 (R u1 Z1666 1) 37),Z2753⟩,⟨⟨(R u65 Z443 65),Z3946,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1140 21),(R u37 Z1970 37),(R u57 Z2923 57)⟩,⟨⟨(R u44 Z583 44),Z4030,(R u44 Z583 44),(R u44 Z583 44)⟩,(R Z1311 u28 28),(R u37 Z2291 37),(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z805,Z4142,Z805,Z805⟩,Z1541,Z2562,Z3608⟩⟩,⟨⟨⟨Z160,Z3880,Z160,Z160⟩,(R Z1015 u28 28),Z1771,Z2795⟩,⟨⟨(R u106 Z489 106),Z3966,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1182,Z2024,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z647,Z4052,Z647,Z647⟩,Z1379,(R u106 Z2361 106),Z3388⟩,⟨(R u112 Z823 112),(R u63 Z1560 63),(R Z2616 u59 59),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,Z920,(R Z1602 u127 127),Z2654⟩,⟨⟨Z309,Z3911,Z309,Z309⟩,(R u85 Z1064 85),(R u101 Z1891 101),(R Z2856 u127 127)⟩,⟨⟨Z528,Z3991,Z528,Z528⟩,Z1221,(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z3155 u127 127)⟩,⟨⟨Z719,(R Z4080 u100 100),Z719,Z719⟩,Z1496,(R u112 Z2409 112),Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R u65 Z66 65),(R u65 Z66 65)⟩,Z945,Z1640,(R (R Z2697 u100 100) u124 124)⟩,⟨⟨Z403,Z3932,Z403,Z403⟩,(R u85 Z1106 85),(R u101 Z1933 101),Z2901⟩,⟨⟨Z550,Z4014,Z550,Z550⟩,(R u57 Z1251 57),(R Z2221 u108 108),(R Z3210 u122 122)⟩,⟨⟨Z776,(R Z4107 u100 100),Z776,Z776⟩,Z1519,(R u112 (R Z2486 u108 108) 112),Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,Z982,(R u101 (R u65 Z1692 65) 101),Z2767⟩,⟨⟨(R u65 Z450 65),Z3951,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1144 21),(R u101 Z1987 101),(R u57 Z2927 57)⟩,⟨⟨(R Z612 u92 92),Z4036,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1319,(R u101 Z2316 101),Z3321⟩,⟨⟨Z809,Z4148,Z809,Z809⟩,Z1545,Z2567,Z3619⟩⟩,⟨⟨⟨Z178,Z3884,Z178,Z178⟩,Z1027,Z1785,Z2802⟩,⟨⟨Z497,Z3971,Z497,Z497⟩,Z1190,(R u112 Z2046 112),(R u57 Z2951 57)⟩,⟨⟨(R Z666 u69 69),Z4058,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1390 u92 92),(R u112 (R u106 Z2367 106) 112),Z3425⟩,⟨(R u21 (R u1 Z842 1) 21),Z1565,Z2626,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,Z924,Z1606,Z2659⟩,⟨⟨Z334,Z3918,Z334,Z334⟩,(R u85 Z1069 85),(R u101 Z1896 101),Z2863⟩,⟨⟨Z532,Z3997,Z532,Z532⟩,Z1226,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3178⟩,⟨⟨Z724,Z4088,Z724,Z724⟩,Z1504,(R u112 Z2417 112),Z3512⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,Z957,Z1648,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u1 Z408 1),Z3936,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1110 85),(R u101 Z1938 101),Z2907⟩,⟨⟨Z556,Z4020,Z556,Z556⟩,(R u121 Z1271 121),(R u60 (R u44 Z2243 44) 60),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z783,(R Z4112 u100 100),Z783,Z783⟩,Z1530,Z2511,Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,Z988,Z1712,Z2773⟩,⟨⟨Z462,Z3956,Z462,Z462⟩,(R u85 Z1159 85),(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4042,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R Z1339 u122 122),Z2325,Z3326⟩,⟨⟨Z814,Z4155,Z814,Z814⟩,Z1550,(R Z2591 u122 122),Z3644⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3896,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1037 u92 92),Z1810,(R u63 Z2811 63)⟩,⟨⟨(R u106 Z501 106),Z3976,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1197,(R u112 Z2057 112),(R u121 Z3040 121)⟩,⟨⟨Z671,Z4063,Z671,Z671⟩,Z1447,(R u112 Z2371 112),Z3439⟩,⟨(R u85 (R u65 Z868 65) 85),(R u63 Z1571 63),Z2642,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R u1 Z15 1),(R u1 Z15 1)⟩,Z897,Z1582,Z2647⟩,⟨⟨Z288,Z3901,Z288,Z288⟩,(R u21 Z1044 21),(R u44 Z1827 44),(R u63 Z2824 63)⟩,⟨⟨Z506,Z3983,Z506,Z506⟩,Z1203,(R u121 (R u106 Z2093 106) 121),(R u57 Z3111 57)⟩,⟨⟨Z685,Z4071,Z685,Z685⟩,(R u85 Z1478 85),Z2382,Z3473⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R u1 Z39 1),(R u1 Z39 1)⟩,Z930,(R (R Z1629 u28 28) u64 64),(R u60 Z2665 60)⟩,⟨⟨(R Z349 u69 69),Z3923,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1078 21),(R u37 Z1907 37),(R Z2885 u64 64)⟩,⟨⟨Z542,Z4004,Z542,Z542⟩,Z1231,Z2188,(R Z3184 u64 64)⟩,⟨⟨Z747,Z4094,Z747,Z747⟩,Z1512,(R u112 Z2470 112),Z3522⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R u1 Z103 1),(R u1 Z103 1)⟩,Z969,(R Z1657 u92 92),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z437 65),Z3943,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1130 21),(R u37 Z1960 37),(R u57 Z2915 57)⟩,⟨⟨Z565,Z4027,Z565,Z565⟩,Z1288,(R u37 Z2284 37),Z3305⟩,⟨⟨Z794,Z4129,Z794,Z794⟩,Z1538,Z2548,Z3591⟩⟩,⟨⟨⟨Z152,Z3875,Z152,Z152⟩,(R Z1011 u28 28),(R u106 Z1758 106),Z2792⟩,⟨⟨(R Z481 u42 42),Z3963,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1170 85),Z2011,(R u121 Z2942 121)⟩,⟨⟨Z622,Z4048,Z622,Z622⟩,(R (R Z1364 u28 28) u59 59),(R u112 (R u106 Z2356 106) 112),Z3339⟩,⟨Z820,(R u63 Z1557 63),Z2607,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,Z1591,Z2651⟩,⟨⟨(R Z298 u69 69),(R Z3906 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1060 85),(R u37 (R Z1888 u5 5) 37),Z2839⟩,⟨⟨Z520,Z3987,Z520,Z520⟩,Z1216,(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨⟨Z698,Z4075,Z698,Z698⟩,(R u85 Z1488 85),(R u63 Z2401 63),Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,Z941,Z1634,Z2677⟩,⟨⟨Z378,Z3927,Z378,Z378⟩,(R u21 Z1085 21),(R u37 Z1913 37),Z2893⟩,⟨⟨Z546,Z4009,Z546,Z546⟩,(R u57 Z1242 57),(R Z2218 u108 108),(R Z3206 u122 122)⟩,⟨⟨Z772,Z4100,Z772,Z772⟩,Z1516,(R u112 (R Z2483 u108 108) 112),Z3545⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,Z979,(R u37 (R u1 Z1672 1) 37),Z2764⟩,⟨⟨(R u65 Z446 65),Z3947,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1141 21),(R u37 Z1972 37),(R u57 Z2924 57)⟩,⟨⟨(R Z586 u28 28),Z4032,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1312 u28 28),(R u101 Z2304 101),Z3317⟩,⟨⟨Z806,Z4143,Z806,Z806⟩,Z1542,Z2563,Z3614⟩⟩,⟨⟨⟨Z161,Z3881,Z161,Z161⟩,Z1016,Z1773,Z2796⟩,⟨⟨(R u106 Z492 106),Z3967,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1187,Z2030,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z648,(R Z4053 u100 100),Z648,Z648⟩,Z1384,(R u106 Z2362 106),Z3399⟩,⟨Z824,Z1561,(R Z2618 u59 59),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R u65 Z26 65),(R u65 Z26 65)⟩,Z921,(R Z1603 u127 127),(R u60 Z2655 60)⟩,⟨⟨(R Z326 u5 5),Z3913,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1065 85),(R u101 Z1892 101),(R Z2858 u127 127)⟩,⟨⟨Z529,Z3992,Z529,Z529⟩,Z1222,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3158⟩,⟨⟨Z720,Z4083,Z720,Z720⟩,Z1500,(R u112 Z2412 112),Z3508⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,Z946,Z1641,(R (R Z2698 u100 100) u124 124)⟩,⟨⟨Z404,Z3933,Z404,Z404⟩,(R u85 Z1107 85),(R u101 Z1934 101),Z2903⟩,⟨⟨Z551,Z4017,Z551,Z551⟩,Z1256,Z2222,(R u63 Z3225 63)⟩,⟨⟨Z777,(R Z4108 u100 100),Z777,Z777⟩,Z1520,(R u112 (R Z2487 u108 108) 112),Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,Z983,(R u101 (R u65 Z1698 65) 101),Z2768⟩,⟨⟨Z455,Z3953,Z455,Z455⟩,Z1154,(R u101 Z1988 101),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R Z613 u108 108),Z4037,(R Z613 u108 108),(R Z613 u108 108)⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2317 101),Z3322⟩,⟨⟨(R u112 Z810 112),Z4149,(R u112 Z810 112),(R u112 Z810 112)⟩,Z1546,Z2586,Z3620⟩⟩,⟨⟨⟨Z181,Z3885,Z181,Z181⟩,Z1028,Z1787,Z2803⟩,⟨⟨(R u106 Z498 106),Z3973,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1191,Z2047,(R u57 Z2953 57)⟩,⟨⟨(R Z668 u69 69),Z4059,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1391 u92 92),(R u112 (R u106 Z2368 106) 112),Z3427⟩,⟨(R u21 (R u1 Z847 1) 21),(R u63 Z1566 63),Z2630,Z3701⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3784,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z925,Z1608,(R u60 Z2661 60)⟩,⟨⟨Z335,Z3919,Z335,Z335⟩,(R u85 Z1073 85),(R u101 Z1898 101),Z2866⟩,⟨⟨Z534,Z3998,Z534,Z534⟩,Z1227,Z2170,(R Z3179 u64 64)⟩,⟨⟨Z728,Z4089,Z728,Z728⟩,Z1506,Z2421,Z3515⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R u65 Z71 65),(R u65 Z71 65)⟩,Z959,Z1652,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z415 1),Z3938,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1111 85),(R u101 Z1939 101),Z2908⟩,⟨⟨Z557,Z4021,Z557,Z557⟩,(R u121 Z1274 121),(R (R u44 (R Z2245 u42 42) 44) u48 48),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z785,Z4125,Z785,Z785⟩,Z1532,(R u121 Z2516 121),Z3575⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,Z989,Z1724,Z2776⟩,⟨⟨Z465,Z3957,Z465,Z465⟩,(R u85 Z1166 85),(R u101 Z1998 101),(R u121 Z2938 121)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4043,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R (R Z1340 u92 92) u122 122),Z2329,Z3327⟩,⟨⟨Z815,Z4158,Z815,Z815⟩,Z1551,(R Z2592 u122 122),Z3645⟩⟩,⟨⟨⟨Z261,Z3897,Z261,Z261⟩,Z1038,Z1811,Z2812⟩,⟨⟨Z502,Z3977,Z502,Z502⟩,Z1199,(R Z2060 u100 100),(R u121 Z3041 121)⟩,⟨⟨Z672,Z4065,Z672,Z672⟩,(R u21 Z1449 21),(R u106 Z2372 106),Z3447⟩,⟨(R u85 (R u65 Z873 65) 85),(R u63 Z1572 63),Z2643,Z3742⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
