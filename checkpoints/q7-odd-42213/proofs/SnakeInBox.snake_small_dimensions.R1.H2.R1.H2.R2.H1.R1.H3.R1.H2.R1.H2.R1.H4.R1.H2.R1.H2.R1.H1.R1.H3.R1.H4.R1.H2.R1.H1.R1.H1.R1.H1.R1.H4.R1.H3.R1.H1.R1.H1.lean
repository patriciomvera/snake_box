import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 57349) (lf 57349)) (lf 163831125229612) (lf 15503843527) (lf 139104127590573)) (node (node (lf 87420906365063) (lf 123157382692916) (lf 87420906365063) (lf 87420906365063)) (lf 106114751783057) (lf 62128917192781) (lf 7852564533)) (node (lf 120407194837147) (lf 136901614297257) (lf 53332555816989) (lf 3260675)) (node (lf 55528894308389) (lf 35738356211743) (lf 1153045214430625952) (lf 3375425))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (lf 15906250925) (lf 13289160840) (lf 132507191861423)) (node (node (lf 1543675923) (lf 131954281152576) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 16174948497) (lf 1024123)) (node (lf 103914654638229) (lf 16845873339) (lf 139103322218701) (lf 3490067)) (node (lf 1026919682631049348) (lf 105015911309471) (lf 125909249589412) (lf 3195211))) (node (node (node (lf 4765048839) (lf 1490998) (lf 4765048839) (lf 4765048839)) (lf 7449468943) (lf 7315497029) (lf 1153054011731837136)) (node (node (lf 10537312403) (lf 136354877866086) (lf 10537312403) (lf 10537312403)) (lf 101716973625493) (lf 14765555860) (lf 139105067180253)) (node (lf 105014032031895) (lf 68723839311917) (lf 6376054815) (lf 3375401)) (node (lf 127005875314855) (lf 106115691389089) (lf 9076870067985174806694) (lf 3211615))) (node (node (node (lf 11342520453) (lf 131951865233436) (lf 11342520453) (lf 11342520453)) (lf 62126769446959) (lf 7449731143) (lf 2056439)) (node (lf 100615985488019) (lf 105015777091751) (lf 9076798001593970114710) (lf 141304224686305)) (node (lf 88521357631633) (lf 139101174472877) (lf 6510338141) (lf 3391797)) (node (lf 10920940888539839889416) (lf 178125984538628) (lf 62129722662989) (lf 3539303)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (lf 12483674284) (lf 15503777927) (lf 1135037413527748780)) (node (node (lf 113811198697607) (lf 105565330604086) (lf 113811198697607) (lf 113811198697607)) (lf 97318390276241) (lf 12396644407632502292496) (lf 16577781975)) (node (lf 1286173) (lf 136902151184553) (lf 68725987057693) (lf 3391749)) (node (lf 10773348923201055662084) (lf 4362592287) (lf 15504023779) (lf 3506497))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 745551) (lf 131407076245678)) (node (node (lf 10134659219) (lf 125358687682646) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 5839151123) (lf 1007675)) (node (lf 8117414157133615939724) (lf 16845856923) (lf 14832738461) (lf 3277079)) (node (lf 30239321546759) (lf 1581121) (lf 61029942616103) (lf 3391821))) (node (node (node (lf 10134610055) (lf 1867876) (lf 10134610055) (lf 10134610055)) (lf 16040468655) (lf 14832771277) (lf 1153054011731607728)) (node (node (lf 12147990677) (lf 138555109113976) (lf 12147990677) (lf 12147990677)) (lf 828761849185206420) (lf 5839052823) (lf 1153060609606910172)) (node (lf 8191210140627843072142) (lf 68723570810909) (lf 123710025195679) (lf 3522857)) (node (lf 127005338427527) (lf 141300197744801) (lf 66528037642343) (lf 3490145))) (node (node (node (lf 42333143965709) (lf 105563719991326) (lf 42333143965709) (lf 42333143965709)) (lf 62126769446957) (lf 14966989007) (lf 2056419)) (node (lf 118208171532423) (lf 105015642742935) (lf 1794139) (lf 141303956250817)) (node (lf 123705863954577) (lf 139100905971869) (lf 6510223393) (lf 3522869)) (node (lf 101716168335525) (lf 1876165) (lf 68726792429645) (lf 3342701)))) (node (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (lf 3288702989) (lf 127008023044231) (lf 7584211023)) (node (node (lf 44533509398541) (lf 126456051843126) (lf 44533509398541) (lf 44533509398541)) (lf 106114751733905) (lf 132506252353743) (lf 2039929)) (node (lf 51131384569883) (lf 1116998273120764072) (lf 139103322218715) (lf 3547567)) (node (lf 99517145063557) (lf 4228309023) (lf 59930162274341) (lf 3227973))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 1794255) (lf 13577312605488510992464)) (node (node (lf 10403111059) (lf 125359358771296) (lf 10403111059) (lf 10403111059)) (lf 837769598330101906) (lf 1728659) (lf 16846119099)) (node (lf 52229017165847) (lf 35738222026781) (lf 1826911) (lf 3522847)) (node (lf 56628540137479) (lf 11806208975238779502624) (lf 13208364209916567142438) (lf 3490135))) (node (node (node (lf 13356032135) (lf 2064508) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 13758931085) (lf 958515)) (node (lf 30238650327059) (lf 34638307680295) (lf 135804653068487) (lf 1153060608667254972)) (node (lf 35736342749213) (lf 139101174472891) (lf 122610245099679) (lf 3260715)) (node (lf 1035927981531652230) (lf 106115288670369) (lf 62129454227497) (lf 3391845))) (node (node (node (lf 112710479126669) (lf 136350046027806) (lf 112710479126669) (lf 112710479126669)) (lf 62125695639569) (lf 16040714439) (lf 1859763)) (node (lf 963857191810515078) (lf 9076626847213796245654) (lf 14832853147) (lf 1157563659344281792)) (node (lf 123708011454621) (lf 9298023808194401697948) (lf 141302345474257) (lf 3473719)) (node (lf 101716705222793) (lf 125907840311429) (lf 13429788191944442740780) (lf 3285391)))) (node (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (lf 7315365933) (lf 14027366537) (lf 7449731119)) (node (node (lf 7674566190327676371080) (lf 117660629778496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855301943827363070096) (lf 16174948557) (lf 140754200477880)) (node (lf 51131384569877) (lf 94905178124558541550665754) (lf 139103053766813) (lf 3244303)) (node (lf 125906229502117) (lf 106115691405471) (lf 107598678076771388835266596) (lf 3211591))) (node (node (node (lf 1543626759) (lf 1277980) (lf 1543626759) (lf 1543626759)) (lf 3154436111) (lf 6241787981) (lf 141303419363565)) (node (node (lf 29139004465171) (lf 131956697071716) (lf 29139004465171) (lf 29139004465171)) (lf 11363716799950764785684) (lf 14765670596) (lf 14020088513050675347548)) (node (lf 86441664369572614550765582) (lf 68723570860061) (lf 6510338079) (lf 3309861)) (node (lf 100617059377319) (lf 1441187618913386528) (lf 1108016365720846502) (lf 3277145))) (node (node (node (lf 1188959098322862084) (lf 105563585773596) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 35737416622121) (lf 5436465223) (lf 811091)) (node (lf 47830836371463) (lf 1396149973036613654) (lf 999917328870719638) (lf 210014103650366)) (node (lf 53330676293663) (lf 106115557138605) (lf 1008928926708908190) (lf 3178801)) (node (lf 26940786663433) (lf 9445602264933595480224) (lf 13282196226605860044840) (lf 3359079))) (node (node (node (lf 918828892453707908) (lf 125355600674856) (lf 918828892453707908) (lf 918828892453707908)) (lf 91882494649641645491191824) (lf 16040714383) (lf 8121131109)) (node (lf 50029859676187) (lf 101717107974313) (lf 14698569883) (lf 3187075)) (node (lf 1351717) (lf 1564735) (lf 1013431976714698912) (lf 3522875)) (node (lf 828755251310133384) (lf 56630687883271) (lf 139104396091597) (lf 3441009))))) (node (node (node (node (node (lf 141838207991812) (lf 3424627) (lf 141838207991812) (lf 141838207991812)) (lf 1433773) (lf 13893165191) (lf 139104127393965)) (node (node (lf 96217938927759) (lf 125356405981236) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607919) (lf 53331750395921) (lf 16712130791)) (node (lf 120407194820755) (lf 106115288703145) (lf 68725718605853) (lf 3293443)) (node (lf 55528894341157) (lf 4362592311) (lf 1859683) (lf 3408193))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (lf 12684992677) (lf 13960265864) (lf 131407143362735)) (node (node (lf 1812111379) (lf 136352327729216) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 132506252353681) (lf 8389615707)) (node (lf 6936696433977169445004) (lf 12819325083) (lf 123709890863261) (lf 3178773)) (node (lf 1368103) (lf 105015642808479) (lf 1062975421309026468) (lf 3244363))) (node (node (node (lf 10134560903) (lf 1572928) (lf 10134560903) (lf 10134560903)) (lf 91277957943850287122137102) (lf 7315628109) (lf 1153054011731837104)) (node (node (lf 12147925139) (lf 138553901154406) (lf 12147925139) (lf 12147925139)) (lf 103915996881045) (lf 1761367) (lf 139105067049149)) (node (lf 7010483411371519295630) (lf 68723839311901) (lf 6375989279) (lf 3408169)) (node (lf 127004935774343) (lf 141300197744825) (lf 62129454243941) (lf 3318163))) (node (node (node (lf 11342585993) (lf 136349911810076) (lf 11342585993) (lf 11342585993)) (lf 35737416605737) (lf 7449862223) (lf 2023651)) (node (lf 118208171532435) (lf 105015777091735) (lf 8120967255) (lf 141304224686273)) (node (lf 106113677910173) (lf 139101174472861) (lf 53332690051105) (lf 3424565)) (node (lf 10920940892388331929608) (lf 1679557) (lf 62129722662957) (lf 3178857)))) (node (node (node (node (lf 9798992004) (lf 3408249) (lf 9798992004) (lf 9798992004)) (lf 1417261) (lf 127008023109831) (lf 1957999)) (node (node (lf 113811198828687) (lf 117659958689846) (lf 113811198828687) (lf 113811198828687)) (lf 132503030833321) (lf 15101206735) (lf 16577781943)) (node (lf 18143888236565) (lf 864792845495992488) (lf 68725718491165) (lf 3416479)) (node (lf 99517413531813) (lf 4228341815) (lf 15436906723) (lf 3522881))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 181425459019852) (lf 1974385)) (node (node (lf 10403094675) (lf 126458199326806) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 6107586579) (lf 8255135803)) (node (lf 8117414157133615890572) (lf 9224227824150620029082) (lf 16980353181) (lf 3162395)) (node (lf 56628540153895) (lf 35738356260913) (lf 13208364209916567371846) (lf 3211601))) (node (node (node (lf 11208351879) (lf 1884262) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 15906513101) (lf 1153054011597390000)) (node (lf 12147925125) (lf 846776247694688404) (lf 52232641470535) (lf 1153060609606910140)) (node (lf 8191210140077751713934) (lf 68723570745373) (lf 123710025162959) (lf 3162411)) (node (lf 127005875298439) (lf 106115557171361) (lf 62129454243881) (lf 3514795))) (node (node (node (lf 9887797121270329483268) (lf 125354929586206) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695672337) (lf 16040730831) (lf 2056403)) (node (lf 118209782210711) (lf 7010591510958326464662) (lf 6376104027) (lf 141303956119745)) (node (lf 123708011454623) (lf 139100905906333) (lf 12986944728738600452128) (lf 3359031)) (node (lf 101716705222823) (lf 1613957) (lf 68726792429613) (lf 3162479)))) (node (node (node (node (lf 2483134469) (lf 3506553) (lf 2483134469) (lf 2483134469)) (lf 7315267629) (lf 1035945575865442438) (lf 7584210991)) (node (node (lf 82208726765350394861289480) (lf 131953610063926) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 132504104607913) (lf 123709085573265) (lf 206716307144808)) (node (lf 51129505521685) (lf 1531963) (lf 123709890977949) (lf 3383707)) (node (lf 125906229469349) (lf 4228243487) (lf 107598678076773038304280644) (lf 3293509))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (lf 4228259887) (lf 14631420108) (lf 13577312605488510992432)) (node (node (lf 14161207443) (lf 126458870415456) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 14698602707) (lf 138555311210682)) (node (lf 86441664234464075638292494) (lf 68723839311931) (lf 6510338139) (lf 3178789)) (node (lf 10846928735012546469894) (lf 1441187619047702576) (lf 127008828350631) (lf 3178841))) (node (node (node (lf 7305658333200028598407) (lf 86871887822876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452239) (lf 15906611405) (lf 1007715)) (node (lf 47830836371475) (lf 1396149973036711974) (lf 122609976533143) (lf 210014909087838)) (node (lf 53328528793629) (lf 103916399665309) (lf 122609976598687) (lf 3309867)) (node (lf 1384489) (lf 7121298999747529801888) (lf 66527500738601) (lf 3424613))) (node (node (node (lf 95118293049477) (lf 138549069316126) (lf 95118293049477) (lf 95118293049477)) (lf 62126769446929) (lf 13893165199) (lf 1728691)) (node (lf 1269787) (lf 9076653869361651826838) (lf 14967070931) (lf 1157563659344150720)) (node (lf 123708011454609) (lf 9298023808194401632412) (lf 141302345474209) (lf 3506487)) (node (lf 6789194545579406164104) (lf 15369543813) (lf 139104396091621) (lf 3342703)))) (node (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (lf 11879686309) (lf 13960265924) (lf 13503521126143398363182)) (node (node (lf 7674638256168252850312) (lf 123158187999296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466419) (lf 14027432081) (lf 16712122552)) (node (lf 85837127663781805736280084) (lf 12819341499) (lf 15101305037) (lf 3293455)) (node (lf 125906229436549) (lf 106115691372719) (lf 107598678076773038304034852) (lf 3227975))) (node (node (node (lf 4764852231) (lf 1294366) (lf 4764852231) (lf 4764852231)) (lf 7449468967) (lf 7315529805) (lf 141303419363537)) (node (node (lf 29139004465157) (lf 136354743648356) (lf 29139004465157) (lf 29139004465157)) (lf 11363716796102272647188) (lf 14765670548) (lf 14020088513050675347516)) (node (lf 88521357582479) (lf 35738221977645) (lf 6376087639) (lf 3211559)) (node (lf 96218610196615) (lf 106115691421873) (lf 1071983720075411622) (lf 3178845))) (node (node (node (lf 9731907719) (lf 117658213859356) (lf 9731907719) (lf 9731907719)) (lf 26941189333009) (lf 6376005711) (lf 811059)) (node (lf 47832447049751) (lf 105015777091763) (lf 1108007568553951382) (lf 141304224751857)) (node (lf 35736342732817) (lf 106115557138589) (lf 1008928926440472734) (lf 3211569)) (node (lf 57727649128457) (lf 9445602264933327044768) (lf 13282196226605860028456) (lf 3408231))) (node (node (node (lf 17043571204103) (lf 126455112319016) (lf 17043571204103) (lf 17043571204103)) (lf 106114751783081) (lf 8781650092566125265038) (lf 8121131061)) (node (lf 10404369013426366930962) (lf 136901614297269) (lf 9224371956933029675162) (lf 3195139)) (node (lf 29140078370853) (lf 35738356244535) (lf 1153045214564941984) (lf 3211583)) (node (lf 828759099802173576) (lf 1468220762757849094) (lf 139104396091565) (lf 3457393))))) (node (node (node (node (node (lf 1106053) (lf 3539315) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 15503909063) (lf 1080994217999302828)) (node (node (lf 113810124972175) (lf 131953475846196) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849681) (lf 62128917192721) (lf 16712130775)) (node (lf 837756402579759250) (lf 136902151184565) (lf 68725987057741) (lf 3326211)) (node (lf 55528894275589) (lf 35738356146207) (lf 6913040483) (lf 3440961))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (lf 11611185293) (lf 13960249480) (lf 131957436235982)) (node (node (lf 5570207763) (lf 138551351017536) (lf 5570207763) (lf 5570207763)) (lf 3691405331) (lf 8855446076609906966672) (lf 8389615675)) (node (lf 8117288054694580748428) (lf 16845889723) (lf 139103322218653) (lf 3293461)) (node (lf 30239724216359) (lf 864796144299327662) (lf 129757741613220) (lf 3293515))) (node (node (node (lf 11208302727) (lf 1753174) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 100344827939109294114897932) (lf 1085498367919390896)) (node (node (lf 99516339626117) (lf 136355548954736) (lf 99516339626117) (lf 99516339626117)) (lf 846777897163571364) (lf 6376054855) (lf 141304224653533)) (node (lf 8191075032088930599054) (lf 33538661785629) (lf 105784551419033653416149022) (lf 3424553)) (node (lf 100617059360903) (lf 106115691323553) (lf 66527500755045) (lf 3375457))) (node (node (node (lf 756683911430455428) (lf 138548935098396) (lf 756683911430455428) (lf 756683911430455428)) (lf 26941055115281) (lf 7449731087) (lf 2023635)) (node (lf 118209782145171) (lf 135802505339063) (lf 189124053827670) (lf 141304224555201)) (node (lf 123705863954589) (lf 103915996946589) (lf 6510338081) (lf 3473717)) (node (lf 10920940892388331913224) (lf 15369609413) (lf 68727060930637) (lf 3260777)))) (node (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 118211393151111) (lf 7584211047)) (node (node (lf 783713206245908614) (lf 123157516910646) (lf 783713206245908614) (lf 783713206245908614)) (lf 106114751766673) (lf 16174948559) (lf 16577650871)) (node (lf 51129505521691) (lf 1116998273120780468) (lf 12839366271999406604316) (lf 3449251)) (node (lf 95119098552453) (lf 4228341791) (lf 1876069) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 1695949) (lf 62129856946225)) (node (node (lf 12013707411) (lf 136353804124246) (lf 12013707411) (lf 12013707411)) (lf 12550856883) (lf 1761491) (lf 16980599003)) (node (lf 1302559) (lf 1548349) (lf 139103053652125) (lf 3490077)) (node (lf 56627600613383) (lf 35738356260897) (lf 13208364209916567371814) (lf 3342673))) (node (node (node (lf 11208417415) (lf 1966192) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 14832738501) (lf 1007733)) (node (lf 810733704834072708) (lf 846777897163456660) (lf 52232641470487) (lf 1153060609606779068)) (node (lf 1318945) (lf 106115557187765) (lf 123710025162911) (lf 3195179)) (node (lf 819750800968704134) (lf 106115557105825) (lf 66527500754985) (lf 3228003))) (node (node (node (lf 86321394720901) (lf 126454441230366) (lf 86321394720901) (lf 86321394720901)) (lf 35737416572945) (lf 14027448463) (lf 2056371)) (node (lf 118209782145159) (lf 9076653869361651925158) (lf 14967087323) (lf 141303419248833)) (node (lf 106113677893777) (lf 7084401006900703232156) (lf 141302345490653) (lf 3408183)) (node (lf 101716168335497) (lf 15369543813) (lf 13429734148748914294828) (lf 3211631)))) (node (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (lf 4094009381) (lf 14027382981) (lf 7449927759)) (node (node (lf 82209907429036952849072140) (lf 136351656640566) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030800529) (lf 132505178595473) (lf 17181909238)) (node (lf 51131384602653) (lf 4228358203) (lf 16980353243) (lf 3178761)) (node (lf 125905424130181) (lf 96111964126363120197550110) (lf 107598678076773038304280612) (lf 3342661))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (lf 7449485359) (lf 1679437) (lf 13577312605488242360368)) (node (node (lf 7748434236364146507923) (lf 136354475212896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363464594523139899412) (lf 14430134419) (lf 2072701)) (node (lf 86441664369572614550798358) (lf 33539064504349) (lf 6510338135) (lf 3195173)) (node (lf 10847144907794660253702) (lf 1441187619047702560) (lf 131407143297191) (lf 3211609))) (node (node (node (lf 1122313) (lf 98966515908636) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 15906480269) (lf 1007699)) (node (lf 47832446984211) (lf 1396149973036711958) (lf 135804653068439) (lf 210014909087806)) (node (lf 35736342749201) (lf 139100906021045) (lf 1008928926708973774) (lf 3326251)) (node (lf 26940786663461) (lf 9445602264933595545776) (lf 66528037642281) (lf 3457381))) (node (node (node (lf 112710479093893) (lf 117659019165736) (lf 112710479093893) (lf 112710479093893)) (lf 91880723694654925561987088) (lf 16040845519) (lf 1126035161941164210)) (node (lf 17044376608787) (lf 9076653868811560468630) (lf 16846151899) (lf 1157563658807279808)) (node (lf 864779649745649808) (lf 9298010295745849426076) (lf 141302345375905) (lf 3522871)) (node (lf 828759099802173604) (lf 1630279) (lf 132507057823949) (lf 3375473)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3391869) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12685025453) (lf 114362498449544) (lf 132507192058063)) (node (node (lf 7674638256168252833928) (lf 125357211287616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691421747) (lf 16175079633) (lf 17181909176)) (node (lf 85837127663781805736280076) (lf 12685107379) (lf 16980386013) (lf 3457297)) (node (lf 810742502202318980) (lf 106115691372703) (lf 129757741859012) (lf 3293511))) (node (node (node (lf 2617434119) (lf 1376296) (lf 2617434119) (lf 2617434119)) (lf 4228243471) (lf 5436448781) (lf 141303419347153)) (node (node (lf 1243008891726479364) (lf 138553766936676) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 11363716799950764670996) (lf 14094467220) (lf 14020088513050675216444)) (node (lf 122606352326807) (lf 35738221977629) (lf 6376087583) (lf 3227943)) (node (lf 127005338443943) (lf 106115691421857) (lf 1108012517094375590) (lf 3293533))) (node (node (node (lf 11342520455) (lf 125354795368476) (lf 11342520455) (lf 11342520455)) (lf 62125695688745) (lf 7449747535) (lf 679987)) (node (lf 47832446984199) (lf 101717107957927) (lf 1108003719927611542) (lf 141304224751841)) (node (lf 53330676293661) (lf 139101174472885) (lf 1004422578034032798) (lf 3326257)) (node (lf 10920688686960707141640) (lf 9445602263833815416992) (lf 1941613) (lf 3424615))) (node (node (node (lf 9961593105863934074886) (lf 131952670539816) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318524493969) (lf 1712209) (lf 8389566565)) (node (lf 87421711769747) (lf 106115288719529) (lf 1810525) (lf 3227907)) (node (lf 55528357437477) (lf 4362592315) (lf 9445746397716005126304) (lf 3277119)) (node (lf 828759099802157192) (lf 1468229558850871302) (lf 132507057627309) (lf 3482023))))) (node (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 14430036103) (lf 1135039063399170220)) (node (node (lf 96217938911367) (lf 136351522422836) (lf 96217938911367) (lf 96217938911367)) (lf 106114751766697) (lf 12396716473473078771788) (lf 16712130743)) (node (lf 981871590655615122) (lf 136901614280873) (lf 53332555702301) (lf 3350935)) (node (lf 10773132750418941878276) (lf 4362592303) (lf 194620404039779) (lf 3473729))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (lf 15906218149) (lf 647245) (lf 131957436039342)) (node (node (lf 82814444134824463330082835) (lf 123159664394326) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12282405043) (lf 1728595) (lf 1007707)) (node (lf 8117414157133615939732) (lf 12550824091) (lf 16980353229) (lf 3211543)) (node (lf 56628003282983) (lf 864796144299262110) (lf 1892455) (lf 3342667))) (node (node (node (lf 13355786375) (lf 1835104) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 14027432133) (lf 9445818464107209818288)) (node (node (lf 10537312389) (lf 138554572243056) (lf 10537312389) (lf 10537312389)) (lf 846777897163571348) (lf 6376054807) (lf 141304224522429)) (node (lf 8191210140627843104918) (lf 68723570810925) (lf 123710025195735) (lf 3457321)) (node (lf 127005875364007) (lf 141300197744817) (lf 57731273498665) (lf 3408225))) (node (node (node (lf 24740957921293) (lf 100066161770526) (lf 24740957921293) (lf 24740957921293)) (lf 62125695672361) (lf 14027448519) (lf 2023603)) (node (lf 100615985488007) (lf 101717107859607) (lf 23086432342) (lf 141303956250849)) (node (lf 106113677910161) (lf 139100905971885) (lf 6510321697) (lf 3506485)) (node (lf 97318121824421) (lf 13758931077) (lf 68727060930605) (lf 3309933)))) (node (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (lf 4094042157) (lf 127007486173319) (lf 62129856897103)) (node (node (lf 927828394321764486) (lf 125356540198966) (lf 927828394321764486) (lf 927828394321764486)) (lf 132504104607917) (lf 14027448465) (lf 1117028512710705334)) (node (lf 51129237069845) (lf 1116998273120780456) (lf 15101305051) (lf 3514795)) (node (lf 125905692598437) (lf 4228309039) (lf 59930430971941) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433647) (lf 1794253) (lf 62129856913457)) (node (node (lf 14161191059) (lf 138552827412566) (lf 14161191059) (lf 14161191059)) (lf 12282388627) (lf 1794259) (lf 16980598971)) (node (lf 34636831121431) (lf 35738222026805) (lf 9298167940976811278492) (lf 3359007)) (node (lf 56628540203047) (lf 35738356162593) (lf 13208337187768711561254) (lf 3359063))) (node (node (node (lf 13355901063) (lf 2031736) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 15906480325) (lf 958563)) (node (lf 1237015) (lf 1499191) (lf 12617996332616565440534) (lf 1139548160517701820)) (node (lf 18144022470673) (lf 106115557187741) (lf 123710025097375) (lf 3244331)) (node (lf 1035923583082487942) (lf 141300197728433) (lf 66528037642341) (lf 3375461))) (node (node (node (lf 95118293082253) (lf 131951999451166) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446953) (lf 14966972615) (lf 1859795)) (node (lf 819742003734659206) (lf 9076653869361651925142) (lf 16846135515) (lf 1157563659344281824)) (node (lf 123705863938193) (lf 9298023808194401697964) (lf 123710025212065) (lf 3424567)) (node (lf 101716168319113) (lf 15369609413) (lf 13429788193594314162220) (lf 3244399)))) (node (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (lf 7315234853) (lf 14027382921) (lf 7449927727)) (node (node (lf 97316511015049) (lf 138550679928886) (lf 97316511015049) (lf 97316511015049)) (lf 8855301943827497287824) (lf 15101206733) (lf 140754200477880)) (node (lf 51129237020685) (lf 4228341787) (lf 14832853149) (lf 3178765)) (node (lf 99517413499013) (lf 106115691405495) (lf 107598678058756990325784612) (lf 3162439))) (node (node (node (lf 4764803079) (lf 1179664) (lf 4764803079) (lf 4764803079)) (lf 4228243495) (lf 5436448837) (lf 13577312604388730732592)) (node (node (lf 1220629) (lf 126459138850916) (lf 1220629) (lf 1220629)) (lf 11363716799950764785700) (lf 14832672917) (lf 68726792364093)) (node (lf 86441664369572614550798350) (lf 68723570860085) (lf 6510338127) (lf 3227941)) (node (lf 10847144912193109417990) (lf 1441187619047604256) (lf 1108016365720846534) (lf 3227993))) (node (node (node (lf 22541129293831) (lf 100066027552796) (lf 22541129293831) (lf 22541129293831)) (lf 1450033) (lf 1695823) (lf 1007667)) (node (lf 30238650327047) (lf 1396146124410372118) (lf 1108007568553951430) (lf 210014908956734)) (node (lf 53328528793617) (lf 139100906021021) (lf 1008928926708973726) (lf 3457327)) (node (lf 57727112241189) (lf 9445602264933595545760) (lf 13282196226605860044900) (lf 3539301))) (node (node (node (lf 112711552835717) (lf 123156577386536) (lf 112711552835717) (lf 112711552835717)) (lf 91882494582086001678942224) (lf 14966972559) (lf 8389599349)) (node (lf 32437673631771) (lf 106115288719541) (lf 14967070875) (lf 3162371)) (node (lf 1008894837821505680) (lf 9298023808193998979228) (lf 1153045214564942032) (lf 3391803)) (node (lf 792726454291169416) (lf 56630687948871) (lf 132507057823917) (lf 3408241)))) (node (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (lf 11879686285) (lf 114362498449544) (lf 132507192058031)) (node (node (lf 1204243) (lf 126456722931776) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 15101206673) (lf 2056315)) (node (lf 85837127663781805736230924) (lf 12685107355) (lf 15101304989) (lf 3522833)) (node (lf 1026915284316102788) (lf 106115691307167) (lf 129757741858980) (lf 3162443))) (node (node (node (lf 4764917767) (lf 1474612) (lf 4764917767) (lf 4764917767)) (lf 7449600047) (lf 6241755205) (lf 141303419347121)) (node (node (lf 99516339626131) (lf 131956831289446) (lf 99516339626131) (lf 99516339626131)) (lf 103916265447573) (lf 120960373522580) (lf 14020088513050138345532)) (node (lf 87421577519247) (lf 68723839311925) (lf 6376054863) (lf 3309863)) (node (lf 100616656707719) (lf 106115691389105) (lf 1108016365720617126) (lf 3342685))) (node (node (node (lf 9731907717) (lf 126454307012636) (lf 9731907717) (lf 9731907717)) (lf 35737416622097) (lf 6375989319) (lf 13651140117477859147826)) (node (lf 10256777031044682629126) (lf 101717107957911) (lf 1108007568553853078) (lf 141304224751809)) (node (lf 53330676293649) (lf 106115557073053) (lf 1843297) (lf 3375413)) (node (lf 10920940892388331929636) (lf 1613893) (lf 68727060930661) (lf 3457383))) (node (node (node (lf 9961593105864873598982) (lf 105565196386356) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 132503030849705) (lf 62128917192783) (lf 8389566517)) (node (lf 102815008792731) (lf 136902151184567) (lf 68725987057755) (lf 3252619)) (node (lf 29139809902597) (lf 35738356211759) (lf 1153045214564843680) (lf 3350935)) (node (lf 385069) (lf 14430101703) (lf 139104127590605) (lf 3359091))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x232e0a883810769 0xbae175866705e5 0x1b5a179c2a705dd 0x233e1c888cd8d42) (w 0x1f42468c6550dad 0x234e3fb87d1903e 0x1daa3d7c82b0f5d 0x14e446748d59056)) (q (w 0x236640f881c91af 0x236e33386710b71 0xb5246ec60d0da9 0x238636b88df8cae) (w 0x153c471c5490865 0x239e060800a91cb 0x23a625c84bb0056 0x1b24475c66b0975))) (q (q (w 0x23be14e82d491db 0x20ac41448f181b6 0x1b5c47ac81b11e7 0x7bc16348f78d7a) (w 0x199426f48f98596 0x152c1ff84d989b2 0x23ee1f584bc89bf 0x23643fb48fd8196)) (q (w 0x1c4c41486d891ff 0xe641cf82089203 0xe7e2c285aa8733 0x240e414882b1011) (w 0xec4480c9010f01 0x21c40b588a28763 0x207c3c148b5916a 0x241e184869c920b)))) (q (q (q (w 0x15da484c8190f41 0x20ac3e2490b893a 0x1ffc32f47c59052 0x1a0c34d47ff8e26) (w 0x1c4c41486d6921b 0x1d8a488c781121f 0x101c0294913901e 0x245e46a875e922b)) (q (w 0x210441e82fd1085 0x1a240e085bc9233 0x212c422883d080a 0x1f2c3e4491b9082) (w 0x247648287608f93 0x213a48fc40509b9 0x248641e88430612 0xaea491c6a10da5))) (q (q (w 0xc0c4214925801e 0xf8c25c4927907a 0x24ae20384d89253 0x1a84496c3830dad) (w 0x24c6183869c925f 0x108a499c82b0f01 0x1e041db4935893a 0x206a49bc8290e26)) (q (w 0x23543c049399056 0x24f633382c69277 0x822393c72701bd 0x8e4169493f850e) (w 0xf8c2604239847a 0x25063b582d2847b 0xaea4a1c49d0b01 0x194415a4945853a))))) (q (q (q (q (w 0x20ac3fa42b5857a 0x1a6a4a3c7d9057b 0x17cc36849498d0e 0x2536387872c9297) (w 0x10ac3a987c30f49 0x6fc178494f8402 0x30c15582c692a3 0x2556061800a92a7)) (q (w 0x2a4abc29307a9 0xd743664959880e 0x257619686cc92b7 0x1d5610087070ea9) (w 0x257e3b0881f1015 0xbba4b0c4ad0975 0x196c2cb4963855e 0x15ac3e288ce92cb))) (q (q (w 0x259e30686d88f8b 0x10ca4b4c52b0975 0x25b628b896b8a52 0x25be21084470845) (w 0x1b424b8c81f0ec1 0x1372296c52d0bf2 0x3042604973880e 0x21342e7884892eb)) (q (w 0x25e60dc82ea92ef 0x1b62499c9331051 0x24741dc497b926e 0x16662cc884892fb) (w 0x20324bfc5dd0da1 0x260e3c28981901e 0x261e1db89858d26 0x1f3c4c4c82b0fb1)))) (q (q (q (w 0x263635386d69317 0xbc24c7c6570dad 0x1d4c10049918536 0xaf615e88288ea7) (w 0x70c0fd49938daa 0x265e2388628932b 0x1b624ccc44f0c81 0xa4c324499b8c16)) (q (w 0x1b5c32b82ba933b 0x1c4c38588290ec2 0xedc3c087831053 0x17ec145864a933f) (w 0x268e49b88dc9343 0x1d8416a870b0ed9 0x269633d8945053a 0xbc24d3c509023d))) (q (q (w 0xa4c0fd49a98d1a 0x24ee49d83b49357 0x23a24d6c9131041 0x203c41048e992da) (w 0x26c64d686bc935f 0x32c4aa49b3856a 0x9bc4be82b492ab 0xe0c1da497d8302)) (q (w 0x1d843858783136b 0x1af24dbc29d0572 0x8416549b98a12 0x149c2248373084a) (w 0x10cc00583e30982 0x26ee33984af0962 0x10cc15584ef0ce9 0x12ec1f583e30016)))))) (q (q (q (q (q (w 0x26ee4aa89bb097a 0xf8c4dec0c70981 0x12c4219800b0a52 0x8f24dfc8e9095e) (w 0x12bc21989c18a52 0x271648e82b89387 0x1af24e3c4051089 0x1a8435d49c98d42)) (q (w 0x81c27a86b29397 0x273e46a881a939b 0x206c1da85670d79 0xb4c3b5882b0f02) (w 0x19fc19f86a10706 0x1af44e782d293a3 0x21024e9c6a10706 0x23da4eac83f05f6))) (q (q (w 0xe0c16948f78d42 0xe0c49d82d293af 0x2416482881c9277 0x207c3a149d9876a) (w 0x174415b81df0ec2 0x1e124edc18104de 0x15524eec745101e 0x5240a1846f09ee)) (q (w 0x155640b874a8287 0x5c05e82010e46 0xae415b815d04d2 0xe0c14e893b0766) (w 0x3fc339832a93bf 0xcb419e883911d2 0x35406d883b13be 0x1b6432684cf0c26)))) (q (q (q (w 0x20bc3d886d711a2 0x1c34387875f0f02 0x1dac3b787730e26 0xe0c29a86af05a6) (w 0x68c2af83f50dea 0xc4c14e83a900a2 0x27141dc47738c56 0x1ec6139815f016e)) (q (w 0x21423b9c7730d29 0x1dcc42686db13a2 0xc2c14e81bd0412 0x1a5434d81a31082) (w 0xea44e384010d06 0xfa42d047738566 0x20dc24d8432938b 0x95c13684af0c8a))) (q (q (w 0x159c41c83b911d2 0x1aec35e85dd0a12 0x1c2c38687831042 0x2122386c7610ec6) (w 0x1d8e0bc8181138a 0x1b6c42886a10e19 0x277e25784328e1b 0x20e421288e90936)) (q (w 0x57c0ae83e9106e 0x7741dc884900aa 0x1c34426826f13b6 0x1d8438587430f06) (w 0x17fc4ef49db856e 0x1abc1f4859d0cea 0x19fc34088511092 0x2c22789bc93c3))))) (q (q (q (q (w 0x12bc25886cf0866 0x20e435788e90a56 0xcb419f833d10a2 0x21240ae897c93c7) (w 0xa406389c51072 0x149c42684c1016e 0x1c5a4f2c3e30db6 0x98c03582010aaa)) (q (w 0xee408e825904da 0x1c2c38787830e5a 0xcac40e882501e6 0x14240ae83770d7a) (w 0x1ae18983a90212 0x1ac41c85291379 0x2c00689e510a2 0x10d4159866b0962))) (q (q (w 0x1c3415a406b87c6 0x1abc05b86f5023b 0xf8c0358675097a 0x1d8c1d486950abe) (w 0x19d2035c9e313c2 0x10cc25783138d62 0x278c4ed865700d6 0x20f4104876313c2)) (q (w 0x1dcc18081c705ba 0x16cc2da80510346 0x1004341869b0d2a 0x19fc05b811c80d7) (w 0x13bc42884bb0dea 0x157c25786750d5a 0x4763b183a90d2a 0x149c15a89b110a1)))) (q (q (q (w 0x12f425c80b709fa 0x21244be884c86ef 0x20e44e2870d02ba 0x2dc0638029056a) (w 0x95c0ee44358ec6 0x84385822d0e86 0xdc4212881d00aa 0x14a422984490d7a)) (q (w 0x214421a84c109fa 0x12c400589e500ee 0xea44ed865706ee 0xf8c3b182050566) (w 0x2124300859c80ef 0x1dc33f868110a2 0xb7408e843307c6 0x1a540d181d3039a))) (q (q (w 0x213203bc2030d36 0x126441b84c10f62 0xf8c212849b0892 0x20e40ae893a823b) (w 0x47421984af11d2 0x271414e88490d02 0x7b40e081e91082 0x1a6c0d18077107a)) (q (w 0x180c21940778d06 0x14ac33584af0d9e 0xcf4428883911d2 0x1ac03b832d067e) (w 0x10042d985b500a2 0xea44f183a480d7 0x20e425788e880ef 0xed408e815d0866))))))) (q (q (q (q (q (q (w 0x21243c0868100ee 0x7a43b589c50e26 0xc2c14e82d303da 0xde4170824b1082) (w 0x1440d182b300d6 0x1004341869b0b66 0x3244e1406b8752 0x80c10389bb11d2)) (q (w 0x20fc1678307039a 0x1441d4806b13aa 0x1004341869b0b66 0x14244d882b680d7) (w 0x20e203bc67f0692 0xa743508077137e 0x20fc42088510ec6 0x210c18282ff0dbe))) (q (q (w 0x1a54200806b1242 0x14434186910d36 0x1a8403b406b8b66 0x4760a5883a80ef) (w 0x1fb20a5c1591075 0x186c0eec42b1212 0xb860bc81de83d3 0xdc60ac8389076d)) (q (w 0xdde417880f0edd 0x1bf221ac6d705a6 0x1556001874f100e 0x16742d082270c0d) (w 0x16d61b382088b67 0x16d2301c80f0e89 0x207435e435586aa 0xa7415b45b58e16)))) (q (q (q (w 0x1c3e32985948e1b 0x250238bc2a70591 0x146427d47138e26 0x17fc2ce472d8202) (w 0x1d1632d82d28bff 0x8223b1c29d05a5 0xe921abc35706d6 0xc8e0a481450646)) (q (w 0x2d21b5c7070e09 0x88c10443a58556 0xbcc16482c70742 0x1a7c36b4705854e) (w 0x1dae0c081de8e0f 0xab4104476f8ba2 0x1ec635086b88ee7 0x19d23f6c3830ec5))) (q (q (w 0x58c41d48e98d5a 0x26c61c884349283 0xf5a4ddc6a10a72 0x177c44949bd872e) (w 0x276435e49bf911e 0x276e48e83b49387 0x88432049e18572 0x88632086090c92)) (q (w 0x7ae12281eb0399 0xee4482c9050d75 0x1aea4f1c33f0cfe 0xd7c1cc49e58bce) (w 0x279e0b183dd07b6 0x1bf637f86fd0005 0x1bfe125824507a9 0xc4a4f4c0ff028d))))) (q (q (q (q (w 0x1d543f943138966 0x27b622086b893d7 0x71c4f7c77305dd 0x27ce15382c493e3) (w 0x27c415683250ce9 0x1d224f8c1c70412 0x1c443ba47498e22 0x1da24fac2d30eeb)) (q (w 0x155410047118e22 0x27de17d87168aab 0x164a3a7c74f0401 0x1e8c21549f98ca6) (w 0xd361a682088f47 0xd4e1b283530411 0x1dba3fdc7fd0ff5 0xa4163476f84de))) (q (q (w 0x27f611182c693f7 0x27ca4ffc6571259 0xbec1794a0185f6 0x2816300859e9407) (w 0x1bde37c86f70005 0x272237cc7fd0e8d 0x1e0c3a3c70b103a 0xab41954a07936a)) (q (w 0x282e1c082d89413 0x8fc30d837d13d5 0xb5a4f5c6d30dae 0x13f425d4a0d853a) (w 0xfcc2d04a0f816e 0xe0c32889c29423 0x1af2509c6a11276 0x285e15c8a158cae)))) (q (q (q (w 0x1c2e3858761103a 0xbba395c8170e55 0xfcc26047618536 0x12c41578674903b) (w 0x30407e80b49433 0x287625882af1437 0x285a35fc6a10d7d 0x1d9e33f88250ece)) (q (w 0x49a412c82b0e81 0x2ac0a24a178202 0x276e4ed82b6828b 0x136a50fc5df0d71) (w 0xc9c33a4a21895a 0xd1c35d43278652 0x24243e043298bce 0xc7c1b747c18856))) (q (q (w 0x242613683b886df 0x18ca1a6c3590699 0xae2511c6d3057a 0xf7c2604a25922e) (w 0x28a60108424944f 0x1b5a515c4ad0979 0x1652516c5410712 0x28c615d8a2f8cb6)) (q (w 0x1e3440787690fa6 0x18ca3b4c8271042 0xa041a649939326 0x1b4a519c3db07ae) (w 0x3e44a74a358c1a 0xaf431a40f981ee 0x28e6407882e946f 0x28ee1018205074d)))))) (q (q (q (q (q (w 0x28f634185890b79 0x28fe003800501e1 0x1aec520c9af0fa5 0x29162a584d69487) (w 0x27ee15389fb1401 0x291e259854709ad 0x394524c4b509b9 0x194c35c4a4b8d1a)) (q (w 0xd3c1af8208949b 0x1aec49c87d8869f 0x19f42c285df0b5a 0xaa40cf82c486bf) (w 0x1441784939840a 0x11c43134a4f809e 0x185430b894e94a3 0x18cc4a385aa94a7))) (q (q (w 0x29562c485b8928f 0x1f74319880f0ff1 0xd7a52bc5df0b5a 0x295a1afc6a10c1a) (w 0x233a52bc5850c1a 0x234c3194a598a82 0x297630685aa94b7 0xf6c1ee839b069d)) (q (w 0x8241a789bc94bf 0x26f652f828f0506 0x16aa52fc60d0c65 0x125c2c04a618ca6) (w 0x1f4a290c52114c7 0x177436547d3901e 0x28e651c87dc94cb 0xe62161c2c30b45)))) (q (q (q (w 0x299e1eb83dd051e 0x15fa3efc7fd0fbd 0x152c2bf4a698a9a 0x144c2bd4a6b8922) (w 0x20943ec4a6d8a8e 0x20962ef86ba8fb3 0x13023eac7fd0fa9 0x1b9c34e4a6f89fa)) (q (w 0xe6412283da94e3 0xe62539c359069a 0x29d61eb83dd051a 0xe64140808304a9) (w 0x29d41ac834d14e6 0xe6c147820894e7 0x29de1eb83dd072e 0x203253cc1c705d9))) (q (q (w 0x13142d8480d935e 0xfd42d749af8da6 0x841664a7b8b0a 0x17cc3654a7d803e) (w 0x2a0602385bc94ff 0xa541c82d0da9 0x19c07c436b86d6 0x19e0a7811b023e)) (q (w 0x16f207cc54709b1 0xf5a542c5890d12 0xd32543c32d06f2 0x174c45c4a898506) (w 0x72c1784a8b8baa 0xf6c1cd834c951b 0x20c0a44a8f87ba 0x2a46040809a8107))))) (q (q (q (q (w 0xdca549c31b074d 0x66c1644373840e 0x2a5e23e857e952b 0xbc254cc24f05d9) (w 0x2a6e15382f30496 0x16b21d8c60d0761 0x2a6c5494a9d8b0a 0x102421142f385e6)) (q (w 0x27f64fe82c89527 0xbaa54fc26f0761 0x1e2a550c1a306f2 0x16142d7478b8f1a) (w 0x2a6c38282f29547 0x2132179c2a7058e 0x67a552c83704e2 0xb2425e8aa787d2))) (q (q (w 0x2aae34f86749553 0x2ab60b5839907b5 0x1b62557c04d05d9 0x203c3ee4ab19472) (w 0x2ace28e84ba8fbb 0x2ad62fa83e50b39 0x2ade1b083510411 0x2ae6101820706e9)) (q (w 0x170255dc5890b6d 0x1e343984abd8c16 0x2afe20489348e63 0x215a560c6a11459) (w 0x217a561c8970686 0x24da562c8c30686 0x29da49bcac10712 0xf72547ca8f1512)))) (q (q (q (w 0x67a563c359051e 0x280a012c025044a 0x1a1434a4a038d0e 0x2b2e342869a9593) (w 0x26524a2c67b1289 0xbec4fd499580ba 0x2b36180894893f7 0x1da2505c0db1415)) (q (w 0x59c53a47698d02 0x295e2e18a5694eb 0x29ca1afc5c306bd 0x1a2c4f84a7382ce) (w 0x1c1654d870493e3 0xa381c7030005 0x1c0400146fb8df6 0x76384801c8007))) (q (q (w 0x802053c721014d 0x1d3410047018e96 0x8063a882008e13 0xc62121c7570485) (w 0x1de418c47218eee 0x1d2e3cf842a8633 0x10aa3a6c7a10855 0x1e9c21547518f4a)) (q (w 0x11163d484448857 0x197a2c3c7cd0b0d 0x200c32f47579002 0x197e402865e8eef) (w 0x72397c82b0e5d 0x207c390401d903e 0x111640f84448e43 0x1c723abc81f0ead)))))))) (q (q (q (q (q (q (q (w 0x1ff4121471d8ffa 0x1dde40787768487 0x1c7a053c7cb014d 0x1e3418c471f8f1a) (w 0x1de640b87968633 0x1c023c6c8170fd5 0x205c3a54701902e 0x1cd640c87348e97)) (q (w 0x1c2237dc8190df5 0x20643a647099032 0x1cde40387368e9b 0x1e4239ec8070e79) (w 0x201c3cd4791900e 0x1e6e40387b68f2f 0x1f922c3c8070b0d 0x1fc4001479f8fe2))) (q (q (w 0x8063f882008007 0x1c9238dc7c30e35 0x1f0c3c947258f86 0x1e763e1879c8f27) (w 0x1c0a3d0c7c30f79 0x1f0c3a847038f86 0x1d763bf875c8ea3 0xee23bfc1811461)) (q (w 0x6042cd47a5930a 0x6044b282b68f4f 0x1ede1c489868f53 0x12c43dec3eb0015) (w 0x147425d84c10f87 0xcf419f88648f97 0xa8414f85548f9b 0x12741f484248fcb)))) (q (q (q (w 0x25c43e887a88fd7 0xfb421247a98d02 0x28bc15b47f1893a 0x209c41087110fa6) (w 0x6042e885df0d76 0x36c16a47fd8cfe 0x19f441248018702 0x201634585bc9007)) (q (w 0x1dd416a48078382 0xa741c88a59106a 0x8a4366480f81b6 0x113c33588178c0a) (w 0x147447684bb0982 0x200c08886b89033 0x20b439888d9026a 0x15041c88a59106a))) (q (q (w 0x23c2088c5df0d42 0x257c15c481f8722 0xed2412c29d0d26 0xe24415c6931306) (w 0x257e139898691db 0xb22465c9851195 0x173c44949658322 0x173c45f4983911e)) (q (w 0xd0c42a49858b8a 0x205c3644987867e 0x19dc33c88bc902f 0x19e433d8882945f) (w 0x44633e81109107 0x289614e8a2511e1 0x1652518c1c10b71 0xadc32987650faa))))) (q (q (q (q (w 0x60434085d10ffa 0xe6c1ed4acf8bbe 0x2b4e29586cc95a3 0x12fa56ac66d0d99) (w 0x195c5674ad787be 0xa416247fd8ffa 0x24e649c82a9159f 0x1f4446c8a4d0b29)) (q (w 0x89c3024a4d8cfa 0x1b34162845315b3 0x2b6e33086670d96 0x2b760d381ad0aa9) (w 0xb1c0148227033d 0x1b44366866d058a 0xaa449c82c695bf 0xa3414082089273))) (q (q (w 0x18340d585ac8503 0x14cc4c6428d8b0a 0x11fc240842a931b 0x2b8633686ce88ff) (w 0x1372571c5e10c61 0x6ac54e4ae58cd6 0x2ba613783b895cf 0x1ab42a884b30e59)) (q (w 0x12d407180b48e5b 0x2fc07e82ab15d7 0x2bbe15282d495db 0x1b32578c2f713e5) (w 0x1c1c3664af38d5e 0x1e622880788e0f 0x1b62228c1ab0b5d 0x107257ac3910a72)))) (q (q (q (w 0x32425d4af78806 0x24a257dc52b15f3 0x32c25d4afd8a4e 0x2c062a8843295ff) (w 0x161452e4b038aa6 0x2c1632b82d294bb 0x272583c1a905ad 0x2a42584c06d00be)) (q (w 0x17743184a9180b6 0x2c3635483949617 0x1b5a587c2f705dd 0x101442f4b11871a) (w 0x24ae074892a9627 0x2c5641a87310269 0x200a58bc5df0b25 0x1bbc1ee4b198d42))) (q (q (w 0x2c762568af89637 0x1af24b9c0e912e5 0x2c8619c8b1f8d4a 0x2c8e33e85df0f61) (w 0x2c9607180e90015 0x2c9e11982350da9 0xb3416582a7061d 0x9e438087589653)) (q (w 0x1a2420284d69657 0x17be10985ee965b 0x2cbe1f0836b0f29 0xbdc1634b318032) (w 0x196c2d74b33854e 0x2cde072800a966b 0x8cc1694b3981da 0x2cf61998b1e9677)))))) (q (q (q (q (q (w 0x2a7201fc03f0b5d 0x204259fc2350462 0xf401f47d58faa 0x2d0621b83e0807f) (w 0x27ca5a1c5850b25 0x166a5a2c2f706ba 0xb2a5a3c43f0886 0x1d543f44ad595aa)) (q (w 0x1aa436b45ef8bde 0x19125a5c37d1693 0x10142db4b4d8942 0x2d462c2803e969f) (w 0x1aea5a9c5dd0d91 0xed25aac5eb041e 0x27e435d4b5786fa 0x2c3e1538b0e96b3))) (q (q (w 0x7825adc02d0015 0x12b448f4b5d802e 0x2c3e3468b0e96bf 0x13625b0c3790dad) (w 0x14c426c4b63819e 0x2d9e0678b6587ea 0x1b5a03fc07f0125 0xe141db40938a6e)) (q (w 0x2da635486d4870b 0x2dae25e844d0a5d 0x2db63a887e70bd9 0x2d5a3f9c7f30c35) (w 0x71c2dc4b578666 0x27740f14b6f8c3e 0x27f455449dd876e 0x2aa647e82ab0186)))) (q (q (q (w 0x1a3420380ed09b9 0x2dce3c583b496e3 0x253a5bac9110769 0x1e141da4b779696) (w 0x2dee35786ce96f3 0x2df65928b0309b1 0x12845bfc05b0845 0x23cc4ff82d49703)) (q (w 0xedc3c089ff91aa 0xd6c0648b329707 0x1ae452085929667 0x2e1633e85e9086e) (w 0x171c57384610b5d 0x2cb25c3c1ab0b0a 0x182c3694b2d895a 0x2e2e20284229713))) (q (q (w 0x2e3606783f509b1 0x1b2a4ecc9d91391 0x13c0774b8f8d5e 0x270a5c8c4db09ae) (w 0xed24e1c5090686 0x14cc3a84905920a 0x10042df45338a6e 0x1c4c3a04b938c3a)) (q (w 0x27760d189dc8e27 0x29cc51982510699 0x822519c16714ea 0xf72539c28f0506) (w 0x19bc2de4a7582da 0xffc21944e189c2 0xb2c0128122972b 0x1e0446a82d48247))))) (q (q (q (q (w 0x2e6621b8592972f 0x2e6e1c0853913fd 0x10925cec4ad11f9 0x1a8c35c43e787ce) (w 0xffc2a984d6973f 0x13dc1f18b949743 0x2d425e8a2109ba 0x12b415580c301c6)) (q (w 0x2e8c5ce800a9747 0xe0c4ff4ba38d0a 0x2e9602f842293ff 0x16f42db824f0399) (w 0x2ea62348422974f 0x2eae21180230835 0x25ea5c1c3831705 0x12f25d6c3890a72))) (q (q (w 0x180c1704baf8186 0x2b3e56782c69763 0x1aca4d1c6a11345 0x75431944ef89de) (w 0x2ece3fd8595153a 0x2ed620380ed09b1 0x15aa5dbc4b50015 0x25cc5d14bb988fa)) (q (w 0x29e25d1c685095a 0xd4c1634a798746 0xbec34d4bbb8192 0x1a725dfc687177b) (w 0x1b7c34c4bc1860a 0x32433284ba9787 0x2f1e2358626978b 0xfea1c2c25f0709)))) (q (q (q (w 0x6c416b4bc98082 0x117422c85aa9797 0x2f360dc82ec88b3 0x10ca5e7c33f0d75) (w 0x2f4e28d8bd18a1e 0xc943594bd58972 0x2f5e374869c864b 0x15aa5ecc0dd0369)) (q (w 0x122c2bf4bdb8906 0x1d5c4164bdd8a9e 0x18343508a2297bf 0x2f8636e86989447) (w 0x104a088c0db0221 0x1a844c94be388de 0x1b8436449938bbe 0x2f9e28e84c097cb))) (q (q (w 0x2b425f4c5f30d91 0x29dc1a88ab714e6 0x2a363458a8c97d7 0x192a540c0451501) (w 0x845084bed8bea 0x2af655e86d897df 0x164a5f8c4ad16e1 0x173c43e4bf38bba)) (q (w 0x7141754bf590f2 0x1a842da882c97ef 0x14241a488f68b6b 0x2fae3718bea91ef) (w 0x2a9a5fcc4850c6d 0x236c1764aa787d6 0x17dc0cc859e91b7 0x16dc03585b897f7))))))) (q (q (q (q (q (q (w 0x2ff62c4859e80d7 0x2a625ffc5890b39 0x12b426e4a9984a2 0x2a9e55384c09803) (w 0xa9c3438aaf1405 0x300e02681ce955f 0x3016341858900d5 0x301e305860d10f6)) (q (w 0x2c5e2c2867d162d 0x18c2604c4050835 0x183451a82bd857a 0x303625684b89817) (w 0xb22607c3e90971 0x9140e74c11954e 0x14743684c1385d6 0x305e24e864a982b))) (q (q (w 0x300260cca390da9 0x170c2ca4c1b81da 0x12742bf4c1d8b0a 0x308646a8808983f) (w 0x12e2611c5890ce9 0xe0c16a4c2587d6 0x30a619f87fc984f 0x20d439883910269)) (q (w 0x1302615c8d70a72 0x26d2616c0c707d6 0x30be19e89b582ba 0x30c634987d50b25) (w 0x30ce0b7849f0af1 0x16da61ac3431391 0x1a245a74c378802 0x1a4c3a3880a9873)))) (q (q (q (w 0x30ee1f484bc8e8f 0x1a4a61ec68909b9 0x89c0ce4c3f9016 0x310e1b186d09883) (w 0x1b3248fc689123d 0x14ac3674c4586c6 0x31262c489c4988f 0x3092625c3e90b49)) (q (w 0x1f5a626c4ad0a3a 0xffc26e4c4f8e22 0x314e295896098a3 0x12f262ac6830d29) (w 0x12ea62bc4bb089a 0x2e5c1da4b6b96d6 0x316613683b6972f 0x284254bc14d152d))) (q (q (w 0x13c26d4c5b8336 0x113c3024c5d89ae 0x3a420684d898bf 0xe040ac83b6881b) (w 0x1a142568c5c98c3 0x11a4259843298c7 0x108c4b784dd09b2 0x3196022804d0d0a)) (q (w 0x18c2633c04d09b9 0x15ea469c59311a6 0x14c42bb4c6982ca 0x199434a4c6b88fa) (w 0x31be1f4859c98db 0xae2638c535125d 0xae2639c29d0cfe 0xfa45154c75867a))))) (q (q (q (q (w 0x31e629889fe98ef 0x109263dc4ad15f9 0x13c425d4c7d891a 0x198c4e244f989f2) (w 0x19843358c5c98ff 0x237432686929903 0x15344954c838706 0x321e14e82b8990b)) (q (w 0x303a644c3e90981 0x20243494c8b895a 0x323e0218422991b 0x2e3a648c4b10975) (w 0x12c461d4b8f8be6 0x32562c485a09927 0x256a64bc54f0af1 0x10142df4c998dca))) (q (q (w 0x12b44944c9b8d12 0x1c40944c9d8a36 0x27961a089e48253 0x297264fc29d184d) (w 0x8a43034a5d8b86 0x2e9c63285bc9943 0x2b2a632c4050d0a 0x33c16a4ca3860e)) (q (w 0x329e2c48c64994b 0x32a6325846b0c85 0x106a655c1a303e9 0xffc2468cad87d2) (w 0x32c63108642995f 0xed2659c4010845 0x11a420e4cb582ba 0x32e60e181f8996f)))) (q (q (q (w 0x136a65dc37905e9 0x19bc2ce4cbd8966 0x1684620859c997f 0x1092660c66f1883) (w 0x7040fc4cc3893a 0x8f628d823c83f3 0x2942662c68d05e9 0x156254cc8071532)) (q (w 0x147425c4cc789da 0x332e0e082f09993 0x15e2666c42f0ab1 0xd0c3d24ccf8a62) (w 0x334e17c82c699a3 0x136426d8411176d 0x9243134bb78d12 0x24fe13d893e99ab))) (q (q (w 0x104a66bc68b05d9 0x106c2128471008e 0x110c275842a99b3 0x2d7e3448b5e99b7) (w 0x33761c5838f129d 0x216266fc02d0339 0x8ec0d94ce186d2 0x201a671c5ab0b5e)) (q (w 0x194416a4ce58b12 0x8241ab8b7a99cf 0x516054814496f7 0x33a624584970865) (w 0x19bc33582c30d9d 0x1f963f282b88587 0x26e635083491371 0x19bc675c51b1251)))))) (q (q (q (q (q (w 0x374583818899db 0x1d4c3a787030e6e 0x33c63428a2099df 0x25424b2c0cb12c9) (w 0x2044349495181da 0xa9c4b24cf38df2 0x5441da496585f2 0x29560e38a5499eb)) (q (w 0x3232542c4051509 0x19cc1644cf791aa 0x33ee33789c499f3 0x16b25a7c589169d) (w 0x14d43694ab19562 0xc145eb4cfd8d42 0x2aa62588aa899ff 0x16f2680c3e9097d))) (q (q (w 0x7f2681c1c30812 0x17543494d05831a 0x342622584249a0f 0x1a6a685c44b0b39) (w 0xcb44bf4d0d8602 0x1154115860492ff 0x115633584be8457 0x2f0a513c0b7144d)) (q (w 0x11a42c04d0f85fe 0x344e1c483b49a23 0x241a52ac68b14a9 0x1b7c5644d158dd2) (w 0x192c23586289a2f 0xcf465a4d198c86 0x14b61b1852c9a37 0x2aba68eca391469)))) (q (q (q (w 0x1b8c2964aaf85f6 0x2a8e2e28aa28a5b 0x1aa68fc5c51539 0x1a2c53c406b8d06) (w 0x308e3418c2294f3 0x254260dc68d1835 0x172c14649518d1a 0x1e9e34087a6851b)) (q (w 0xe125aac67d16a9 0x19fc4dc438582aa 0x2a3e17b8a8e9373 0x2e124e1c15d1385) (w 0x5645d64b858872 0x320e2e48c82975b 0x2d623bfc6810efd 0x27f46084b598cfa))) (q (q (w 0xa5c10182989823 0x155c218855a852f 0x16ec33185be8533 0x156e2e38ae68aaf) (w 0x23da2ddc67b1049 0x174c45b45bf8cfe 0x2a452448258b9a 0x604340859691ef)) (q (w 0x8ac0954a498b0a 0x28401f85548457 0xaec15b8233062a 0x1c443b182d703be) (w 0x6ac14e87750e92 0x77c10782b695cf 0xa743a4871115ce 0x1c4c0ef4ae78356))))) (q (q (q (q (w 0x6ac2e38b3f047e 0x28438147138ab6 0x165c16b8019007e 0x25c43e888d50576) (w 0xa7434087430e82 0x6ac2e381810b0a 0x1c444928ae6967f 0x11041f04925853a)) (q (w 0x165c2ca801115cf 0x2cfc0f089250fae 0x171c34087530f26 0xa7438985850356) (w 0x12ac32f47138302 0x1e441f044ab8d56 0x2cba355c4410f46 0x84c38986ab0956))) (q (q (w 0x1f5c2cb85950882 0x77c5c38681124a 0x171c2d781e1006e 0xaea255c5850356) (w 0xc0434b45af830a 0x1b6c34a46978d0e 0x2cbe24f85808d57 0x1a0415d8c4f0b2d)) (q (w 0x1d163a285ac967f 0x2f1a690c2350466 0xd9c3684bc78492 0x5c42c043678bf6) (w 0x348e376849d0a3e 0xb5a692c9550975 0x200a152c0d5054a 0xa744e8470f8e1e)))) (q (q (q (w 0x3446688857a93a3 0x334a693c7d10efd 0xf406f4cd3854e 0x136206fc2d505a6) (w 0x1a4a694c043008e 0x34ae46789039206 0x253a51bca370db1 0x165c2ca84410bc6)) (q (w 0x1a242028a469a5b 0x1a9c29d86d29a5f 0x14ec29f894e8d4f 0x209c3c583b29a63) (w 0x34d634286aa9a67 0x34de4498acd1189 0x278269cc6831121 0x1b5c326898f02b2))) (q (q (w 0x6d269dc3890a72 0x16a469ec7030e7e 0x1fb405080d70476 0x16a646a853913fe) (w 0x10cc425840b1495 0xfac28a85c50016 0x30ec25e84bb1092 0x21142568afd16e2)) (q (w 0x16a44288d3f9082 0x1b64427869309c6 0x14e436b864d119a 0x1e0400b81d3016e) (w 0x34ec1da87851302 0xada2d4c1590712 0x1b5c32685a91226 0x2de41c48539131e))))))))) (q (q (q (q (q (q (q (q (w 0x331a2d4c38902b2 0x22aa489c4dd08de 0x22f25bcc8a91892 0x2de42568d3f1876) (w 0x138c2e681d70ec6 0x75e0c081790d26 0x75c45d8cfb1875 0x1934466883d0302)) (q (w 0x2dc1c485390dae 0x1e144c0878111aa 0x1e0c4b882b702f2 0x263c0ac85a9076a) (w 0xe2429c86d70c9a 0xfa445441d79a76 0x176c3cf87b88b53 0x1e6c3d14b7989ce))) (q (q (w 0x2102663c48109ce 0x301c43c4d3f959a 0x14e41c486d91a7e 0x1b6c34b8840980f) (w 0x1a44603883d1a6e 0x28405181348d2f 0x3ec39587228147 0x5ec34b40fb817a)) (q (w 0x1b5c35487010306 0x1b640ac81390482 0x139a34bc5390712 0x120c03e472b8d22) (w 0xec37e87190f46 0x1a5c3d9872b099e 0x119407d810f0ad6 0x2e6c09a81390482)))) (q (q (q (w 0x28c3d7801711a2 0x2634397885102b2 0x233436b86a90db2 0x338a01dc3890a72) (w 0x186c0c1817b0bb6 0x78a03ec7ef0e9e 0x1ccc09ac1890bae 0x17642c941398fc6)) (q (w 0x8ec09c85d78302 0x1f40ff8617046a 0x1e8c21d848300b2 0x1c5422e8b4108fe) (w 0x4da03ec7e30f1e 0x141c08787a308ca 0xdac39f807d0ad6 0x132406c86fd0e06))) (q (q (w 0x263436c898f1002 0x1b5c35486530c9a 0x5640518723017a 0x139c00b83890a72) (w 0x4d203ec6910f66 0x7fc30b82350bae 0x5ec5bc803e826b 0x4d43a7861b0306)) (q (w 0x1ee43cd87350f3e 0x10ec21b84e70f6a 0x15ac22e8cc70e96 0xe409b80fb021e) (w 0x1bdc06c803d0066 0x193401d807d0f1a 0x262400b86910ca6 0x1cbc46a81590146))))) (q (q (q (q (w 0x1b5c35486d9131a 0x180c3e483890a72 0x1e0c3c287890fa2 0xe240ac83b50f02) (w 0x5644ed81d71a76 0x14e436b864d131e 0x162451840338712 0x101417385568073)) (q (w 0x20da01dc90d16be 0x2dcc41a407d80c6 0x5641c480330147 0x89c10d86448067) (w 0x18342e18ab081f7 0x1bdc38a410f8b0a 0x6243818738826b 0x1d3c39e81b2826f))) (q (q (w 0x6ce29a86d88273 0x12d434680e509b5 0xdae0c082ba83af 0x26540fd80610015) (w 0x7ec01081f48877 0x1d2c3dd850c88cb 0xae400b81368907 0x116c3184137856e)) (q (w 0x202447986110da6 0xdb2273c8110ff6 0x27ca1b6c203040e 0x8d430d45d785f2) (w 0x176e3458cca8bb3 0x130430dc01f0839 0x1a2c01c469787d6 0xa7467b82d48e2b)))) (q (q (q (w 0x1cae0d587628e33 0x23cc397c6a111b9 0x1cfe4c086928e6b 0x294a3a5c60d1325) (w 0x1e3636a88cd0a7a 0x253a3cdccf303c9 0x864389479f8bce 0xa7439582b70716)) (q (w 0x1d044c488d512e2 0x6043a187d10b2a 0xbba3dac5c70b0a 0x77a3dcc2ed1806) (w 0x5cc2c047bb8f6a 0x167c66f859c8fc7 0x1d5e25487568fdf 0x1eda468c04d0399))) (q (q (w 0x19dc481499382a2 0x5645c14a31919a 0x2a5b9c53501b6 0xb4a5bcc02b0156) (w 0x20243ba88f3131e 0xa9c17642d3902a 0x85410c85949707 0x86628f8b1c842b)) (q (w 0x1d2a48ec91d0765 0x1a043dd474b8b86 0x1eee2e381ab0302 0x1dd40d58b3513ad) (w 0x2cd64048989102a 0x162393c6fb0e4d 0x19e43494059826a 0x61c39b874e826b)))))) (q (q (q (q (q (w 0x300e33382c49737 0x1a4c328864d0869 0x144633443585a6 0x301e34386948ca3) (w 0x1f663b587d91539 0x60460e898b0e25 0x177c3fe8347066e 0x28409b47138cfe)) (q (w 0xa7439582b905aa 0x1fb44f288030362 0x1dd4350867f067e 0x20b446c88350e22) (w 0x294a09bc3830e5e 0x7542d6498b89fe 0x26243e98bb298cf 0x161440d88211046))) (q (q (w 0x331e39a87ce9767 0x200c31983ab11b9 0x1f7c46c87f51062 0x18342ef87db1312) (w 0x17844a747db8d42 0x1a0415b4ccb8bc6 0x34cc4014cdf8302 0x1cbc49983b299e7)) (q (w 0x34ce014819c99ef 0x1b4a69bc29f056d 0x286a29bc5370c2a 0x286e25882af01c2) (w 0x34ee29d853f0f45 0x18d26a0c37d16d1 0x78a6a1c45b0c22 0x6a437e4d45846e)))) (q (q (q (w 0x9bc1d941a98e9e 0x1a8c27586b89a8f 0x352e0d582d89a93 0x353635283370d75) (w 0x28d26a7c20f129d 0x9a41d94d518d42 0x1cea6aac3411aa7 0x10e43184d578e12)) (q (w 0x202c46c85e50d72 0x6d26acc8110ff6 0x35763098d5b9aae 0x357e1c3837d0ea5) (w 0x1b626b0ca6111b9 0x31c40e4d5d9aba 0x358e32985ac903b 0x1d3a6b2c60d146a))) (q (q (w 0x8fc2d6437b86f6 0x75415b4d67846e 0x1dd438883b30ec6 0xc3944d698f16) (w 0x24940f0400381be 0x316206fc1810b0a 0x5f43a9472982be 0x1040f1417d8ea2)) (q (w 0x1aea01bc3fd006e 0xd7467041e38bd6 0xd743728ade87fb 0x1b3c34f86d2924b) (w 0x1a9635286ba98b3 0xad2670c3830da9 0xad26b5c181067a 0x78a6b6c33b0306))))) (q (q (q (q (w 0x1b844a141e38682 0x35c60ea8a9c9adf 0x155a6b9c49d0835 0xccc352499b9336) (w 0xfdc0d3894e8d4b 0x359455089669aeb 0x35de0e585bc9543 0x198434f8b6105dd)) (q (w 0xe5c1cd820896c3 0x2d726bdc2ef1af3 0x96c3a74b5d801e 0x5ec19d82b484b7) (w 0x2c463548b109afb 0x2d226bfc6130db1 0x2040294b498716 0x96e132825a9b03))) (q (q (w 0x96c118805903c1 0x34da02cc6fd0e9e 0x1640ef4231866e 0x44c04a405995ba) (w 0x1b8c44d4095822e 0x6ac2d841178dc2 0x3d406980a684b7 0x3d6334859c814f)) (q (w 0x67206ac0d515dd 0x44c1da42658c02 0xbdc42041198232 0x211c0b5883a9137) (w 0x2bbe3768a8e95bb 0x18da69bc0e705d5 0x17dc2cf4d8384de 0x17dc2d24d85831e)))) (q (q (q (w 0xe5c49f4d87831e 0x2b426c4c3dd07ae 0x36241a88ab7127e 0x36262c2859495a3) (w 0x1d4a6c5c657056d 0x1af26c6c32f0676 0x16142cb4d8b9b16 0x363e14a81fa8b2f)) (q (w 0x8226c8c5df0b35 0x219a145c27f0516 0x64c2eb4d9382d6 0xe8c1d082088baf) (w 0x6ec04380528743 0x2fc062800a9b2b 0x127432440bf9072 0xcec0c182b69b2f))) (q (q (w 0x176e15385da9b33 0x22326cdc5dd0b29 0x33646cb4d939b26 0x6fc69b4d9d8526) (w 0x368630986d49b3f 0x2c2404e82250341 0x294401c409d83ee 0xeca01cc68b19ca)) (q (w 0x272112c6d50bb2 0x26f204ec063093e 0x27a410445d98dda 0x2c9c1d949bd8742) (w 0x368e309863293d3 0x3d65f485f301e9 0x7d26d2c3ad0569 0x18a26d3c4650342))))))) (q (q (q (q (q (q (w 0xe2c3a74da9891a 0x36b653983d89b57 0xbca6d7ca510b71 0xbce15389fd1af6) (w 0x200a502c18f1409 0x18c6c748ff91fe 0x36c630f85b89b1f 0x2fa26d9c54f0865)) (q (w 0x18345304db58dc2 0x36de1fa84ce94c3 0x287a6dcc16d07a5 0x1cd440d49f993f2) (w 0x36ee5938da28e6b 0x1a726dec6131a79 0x8343194dbf8db6 0x95c0bc8caa841b))) (q (q (w 0xa8c5ef8b689957 0x17465c4bdf8d52 0x167c1f28ca09973 0x29c43318c030b42) (w 0x1e7a6e0c1930d36 0x1b7434e479f8bca 0x21541b1887e9b87 0x21fe23e8a3690ab)) (q (w 0x31a2673c77519cd 0xf942d24c698a4a 0xe1c4f44dc58bea 0x368e1308da293d3) (w 0x108421284670825 0x371e305855688cf 0x16ca6e4c4c51469 0x198c2d04dcb8cde)))) (q (q (q (w 0x373e60c8a9c9b9b 0x31c2527ca4f0015 0xbd26e8c9c911ea 0x12643254dd38746) (w 0x375e51c89669bab 0x2a826ecc4850c69 0xeda550c98911e6 0x259a6edc15f04e6)) (q (w 0x36c41044ddd8712 0xe8417a8671055a 0xd5c3664db18d16 0x2e265c4806a86af) (w 0xc8a6efc9890955 0x3786311847508f2 0x94412981431479 0x377a129c627049e))) (q (q (w 0x16543eb87cf0e92 0x377e14e85850302 0x1ee2129cde104a5 0x1aa6f0c2ed0dfe) (w 0x1c4415a4de38c16 0xad44bf877e9bcb 0x379e30e855692ff 0x16826f4c61d0c91)) (q (w 0x10ca132c59d04ca 0x1ab453983e51952 0x2a2c5fa4ca98b3a 0x2e3c3348ca89517) (w 0x212253fc5f314fe 0x17544264bf58ba6 0x65464a4ca9907a 0x20d46b24deb87da))))) (q (q (q (q (w 0x26244798d649bdb 0x47c03480669bdf 0x47e6d785bc80cf 0x369a6f8c0550839) (w 0x22da6d3c2fd0372 0x29ca6f9c8b90b92 0x10046f34b8f971e 0x17fe1f285fe9bcf)) (q (w 0x1b326f4c48d1bd1 0x17ec1044df58a32 0x1abc5b786d11bef 0x30da6fcc6cd0cd2) (w 0x171c6c44c378c3a 0x24ce499898e9b13 0x37ee1c1893b076a 0x146635685190d9d))) (q (q (w 0x1b5c369837d14a5 0x37fe479892c9bfb 0x19a43578b6f0411 0x19a434f8b889c03) (w 0x38163fb86329c07 0x15da52dca5b1839 0x38262458e078a9e 0x182c3068c051095)) (q (w 0x1cac1bb89669c17 0x94e1298c049c1b 0x112e364844b102d 0x374a4aec69f12b9) (w 0x9846c64dd3838e 0x38460bd82b69c1f 0x374a499c93313c1 0x1fec6c14dd38d16)))) (q (q (q (w 0x25c44c782b89c27 0xecc3c0878311e6 0xe0c48e82b89c2b 0x9c03c4e17853a) (w 0x2d3e3448b4e80f3 0x29222edc2f90bb5 0x19dc3d84a498b8e 0x38663738c1e8f63)) (q (w 0x2dba643c67b190d 0x84c2f74b6f8d16 0x341e33b8d068bdf 0x297a2d7c6810b5d) (w 0x170c3ed4a5f8b92 0x138634484e08fb7 0x29a194c67f0651 0x1a046cc40a78952))) (q (q (w 0x364633e8d908953 0x2f3a2ecc1710bb1 0x19f450f4bcf8cfe 0x36666e18dc0943f) (w 0x34aa568c2fd15a1 0x6bc6904d2b8cf6 0x1f662e387d89a43 0x377a5b0c66d16c1)) (q (w 0xe2c5ef4dc18b8e 0x296e2e18a5a97bf 0x2eca255c1810955 0x5bc04e4bb38b96) (w 0x36661838d98813b 0x37023dac6810f69 0x1b7462a4dc18d02 0x152428885769bbf)))))) (q (q (q (q (q (w 0x20d432d89f49c37 0x27d630689671562 0x1b3436886af1bed 0x37de31086489563) (w 0xc044204e1d891a 0x38862a08ddc9c3f 0x31a4688852111c5 0x1902471c52502ca)) (q (w 0xddc7104c6999b2 0x1be425548f191e2 0xbfc5f044ab9312 0xe0c4784d118d0e) (w 0x155c236862691e3 0x70c0298d950846 0x20c4de40538812 0x20a43a040838742))) (q (q (w 0xed2236c1810e86 0x57441c48299266 0x10240e48a3c9267 0x37c61fa8df09b2b) (w 0x315246ecd6311b9 0x18145bd4e238db6 0x21e42e2887a9c4b 0x17344254879904a)) (q (w 0x2fd441e487b907a 0x17242e6887c97eb 0x14442a4857a90fb 0x325e2458c969c4f) (w 0x212a714c4090015 0x822715c8490b8a 0x37ca579c35515e6 0x19a43664985930a)))) (q (q (q (w 0x38b612880389be7 0x6044b887d112fd 0xad40c287e492ff 0x349a3f2c6811ada) (w 0x25c46d24d2792e2 0x35b60f2874308da 0x36962e88d271c09 0x6da702c6dd0d29)) (q (w 0x1dbc0f281b7806a 0x10041f184329c5f 0x177421184250a32 0x174451b8da508fa) (w 0x1c2439d81b69b4b 0x1dbc6d2823b1c63 0xcbc19d83ad08da 0x9bc34085a7065a))) (q (q (w 0x178c6ab43ad80aa 0x1fec3b78d83036e 0x1d941be83870df2 0xcec11b8e3088db) (w 0x1ab440b46f9865e 0x177470186ce9aaf 0x1d0c3a08d2711e6 0x1c24295873b1c5e)) (q (w 0xcec19e83871072 0x25f44cf832d065e 0x9bc0c086810b4e 0x11b470a499f8ba2) (w 0x1a042d383ad056a 0x35b42e8826f0302 0x267c2b4815d1072 0x9bc0c086810a6a))))) (q (q (q (q (w 0xeb6711884d0ba2 0x21241d68ddf108d 0xeb6427883f107a 0x89c3628029154d) (w 0x271434a859d04ca 0xa45f3446d87d2 0x16241f489c504ca 0x124e249857884cb)) (q (w 0x15a628a85270865 0x1624427868308d9 0x12c44b443ad875a 0x16c6c0499f8182) (w 0x35b60e5840901ce 0x310a6d2c2ff0d31 0x343c4214c438a56 0xeb61d686831082))) (q (q (w 0x1302701c61f0c91 0xfcc5088e158052 0x2adc1e68e029c5f 0x1a2c24e89431bf2) (w 0x2cba718c6e50a3a 0xeb44274e3382e6 0x38d63458df8875b 0x2216442877f1171)) (q (w 0xed415c83790ec1 0x2b4e56988388ec3 0x221271bc4e30759 0x17ec300826f03b6) (w 0xbc41bc89f1076e 0x19ac33685dd05de 0x1a2c6f986cd0da2 0xed470783b683b7)))) (q (q (q (w 0x360c4424e0f9abe 0x17ec300847d1516 0xbc429889f10afa 0x1774335866d16c2) (w 0x1c4460a8df30d9a 0x23cc40587d1102a 0x1a2c40887fb1012 0x68c4c8457d8a3a)) (q (w 0x1d240c0876f0576 0x5fc38148858e22 0x11a404d49919b1a 0x38e606684ba96c3) (w 0x1ab42578a19184a 0x27c43008bf49c77 0x19b42be82f10d26 0x30546f986cd0cd6))) (q (q (w 0x1a2c41f867b107a 0x1a4418888430a3a 0x27c613288488afb 0xcb471ec2b50302) (w 0x20fc41e857d1c7f 0xeb471b88471082 0x184c4c8457d819e 0xecc32b86d90576)) (q (w 0x34c0978a2d0a82 0x9bc33d87b701b2 0x36644289f081a7 0x32a44268693102a) (w 0x19ec41e857d0dc2 0x211c420868b107e 0x1a4418888431c6e 0x2fd2097c0cf075a)))))))) (q (q (q (q (q (q (q (w 0x20fc33d869304ca 0x9bc1bc89dc8afb 0x32a442682ef05e2 0x1b3471a81db0cda) (w 0xc44421868b107a 0x34c41d41db8d22 0x1b840b28ca9109a 0xcb419e81db1072)) (q (w 0x33c097814d0ec2 0x1a2c41f867b107a 0x1c443c5851d1082 0x23cc40587d1102a) (w 0x38dc423857d1012 0xeb434883111086 0x180453c820881a7 0x1dfc51688491076))) (q (q (w 0x19b434f86af1952 0x30543668e350bba 0x38f2097c51d107a 0x211c2be88150e22) (w 0x20f441f83ad1c6e 0x20f406c883e83b7 0x95206cc8470d16 0xa5c1048623038e)) (q (w 0x1b403a80730866 0x40407f8141027e 0x2c06381270256 0x147406c80e701c2) (w 0x1b64268843108e 0x184c3a9879d006d 0x195436c84cf08c2 0x9bc51683890a82)))) (q (q (q (w 0x20ec0b2806c806f 0x1b84654884d006e 0xcf4197812f1072 0x35f406981db065a) (w 0x1a442d388430622 0x20fc33d8841107a 0x1f4440a87110e92 0x202447987af1016)) (q (w 0xeb471b88470afa 0x32a43bf89f0806f 0x20fc60a8e350bba 0x211c28e86e5107a) (w 0x1c443e880371c7e 0x211c2be88151016 0x38dc41f883d1082 0x91c1044037875a))) (q (q (w 0x36c424e89a080db 0x4f448540738382 0x309471440759286 0x19c433982af100e) (w 0x1b3c013845481a7 0x594063822b0256 0x2a642dc40278a3a 0x1a2c3668df30cda)) (q (w 0x9a46af40d98382 0xe840c681f8825f 0x39c070800b05c6 0x4fe7168714827b) (w 0x4be1da812f0771 0x50619a83450ea5 0x17e457e866b17c9 0x4bc0ff8d8c83b7))))) (q (q (q (q (w 0x174029412f9c1e 0x2a450e41f981ce 0x309419e800b1072 0x8ae32e84a70572) (w 0x9c123c99f0015 0x9e196833d1072 0x37ac60784b10015 0x91e0638246852f)) (q (w 0x15e421185311b6d 0x56c41b849f00c6 0x20243d782471072 0x8ac14b89770d26) (w 0x147433d81f90f96 0xfac714422b829a 0x18c4cf84250846 0x54441b8839093e))) (q (q (w 0x25dc61f431182aa 0x7e4115829712e2 0x19ec42083111076 0x14740a68d6f0a3a) (w 0x5e403e81f68457 0x1e9415a825704e6 0x7e414b802712ee 0x213428e867b0382)) (q (w 0x95c04e8836804f 0x19ec4bb87b712be 0x1f61c4884d107e 0xeb66728409052d) (w 0x1f4476833d1071 0x205438880271076 0x7041d689770d26 0x8ac28e867b1082)))) (q (q (q (w 0x20ea013c037107e 0xde41c482f500ea 0x242c06985311052 0x9c3708df9065a) (w 0x19ec42081c10d16 0xdc41f822b0a3a 0x152427d40279086 0x33b4664843316f2)) (q (w 0x1f2c2dc86690cde 0x374c64b81f90c4e 0x53418880d31076 0x33c28e81c10d16) (w 0x95c04e883880eb 0x20dc1da83b7067a 0xde440a895f0f16 0x34c4bb82f50d26))) (q (q (w 0x1a2c4268075075a 0x19ec01b88410382 0x1d6067851d107e 0x53441d83891051) (w 0xcb4263894300e6 0x1a2c03a86e11bf2 0x20fc33d80371082 0x210c01380cf0a3a)) (q (w 0x1ce14f82b8804f 0x9c03ac4e3108d 0x34c1de82ec804f 0x1b9428e80d915a2) (w 0x1a2c27188471c62 0x210401382fd0382 0x2b344274027806e 0xdc420802700fb)))))) (q (q (q (q (q (w 0x12c462280cc804f 0x147460784c10cd6 0x181201bc3e90dca 0x8245bd80ff0252) (w 0x28f204ec28904fa 0x9f404e85891b5e 0x1c1a04ec68303ee 0x1dd45128835065a)) (q (w 0x366340836a81a7 0x20da07fc6df18a9 0x20a40a6815b165e 0x131c4718839067a) (w 0xa744008c9f1076 0x138c423851d0cf6 0x309400541298706 0x32e4335899f03f3))) (q (q (w 0xcf40bc86cd1072 0x25c46438945065a 0x211c28e81290eda 0x9a470b412989c6) (w 0x2d2c6ae422b8676 0x5e4624897684fb 0x2604144c9450d26 0x19ec41a882f0e22)) (q (w 0x374263827c8623 0x9f61c18c9f0fda 0x23544b888090511 0x8ac188827d0eda) (w 0x74c09486e1109a 0x19ec27188470b4e 0x205438880d88253 0x20f4132857d1092)))) (q (q (q (w 0xc3427188470252 0x213c14e82cf1086 0x10ca094c83f004e 0x2b745ee8e270a42) (w 0x9f62af82659076 0xe4406942898dca 0x1474144881f0a82 0x213c33d80270dca)) (q (w 0x213c03a8129107e 0xcb419e8ad281a7 0xc3662a80d28253 0x4bc41c814d0139) (w 0x1c0c196833d02f2 0x1a042d782b90576 0xa5c424409d909a 0x1fb204ec063013a))) (q (q (w 0x155a097cc9f17b2 0x309400581c30812 0xcf441c852b133e 0x4bc3b689710572) (w 0x1d3c035873d0cde 0x1aa430586130456 0x169c49686d90c9a 0x74c1c18535053a)) (q (w 0x14ac68d8838825f 0x68c0318053013a 0x20dc41d80cf01ba 0x200464f87ed01aa) (w 0x1e2c3ba87111bb6 0x211c14e812f106a 0x14e42688430706 0x17446658e130ec9))))) (q (q (q (q (w 0x1d54424847f01b2 0x184c70586110456 0x263436c864d0d52 0x2761c1829d125a) (w 0x53406782531091 0x1c441db8c9f01b2 0x27441a878b0eea 0x20f41378b731076)) (q (w 0xc3436d884d00a6 0xb3c26188430706 0x211c29a883f053a 0x3fc01380d31bbe) (w 0x14ac1ab402781a6 0x2763358c0e80a7 0x33ba069c3ef0865 0x1f0a097c18102f6))) (q (q (w 0x108c21284bb0812 0x12c4540800a82f7 0x12ec26080230cde 0x2a0bdc68302f6) (w 0x19bc25884151aee 0x130425d817b07d6 0xa74097422b8d06 0x1bdc39180bc825f)) (q (w 0x604624884884a7 0x10246bb429782f2 0x131c0d18abc861b 0x210464f83830fda) (w 0x20243ba88f3061a 0x1b944218693102a 0x10cc61b881912ee 0x199433784af07c6)))) (q (q (q (w 0x2acc5f384091912 0x138c42387cb0a3a 0x9c05b884f0cf6 0x17440f24311907e) (w 0x108c1f480551092 0x1f242b5847d0836 0xee43c287890c06 0x9bc19e815d0802)) (q (w 0x20f441c8433052e 0x13f429585150a4e 0x377c423822b159a 0x1b7c4218e23109a) (w 0x11ac219422b98aa 0x111c20a85b706af 0x5ec260866f095e 0xdae341852b12d2))) (q (q (w 0x27fc36c80dd1b79 0x24ec1da878111e6 0x2ec05c833d02ba 0xe0c0e9836b1072) (w 0x8ac420830b053a 0x315434d86df1086 0x211c29a8e23109a 0x169c18886831bbe)) (q (w 0x9e41f8027016e 0x262115c507129d 0x111c1ab43118102 0xdae06e8b0686af) (w 0x25fc3d480b715ad 0x1ea451382b4875b 0x111e3aa87f2882b 0x50405c80bb0e05))))))) (q (q (q (q (q (q (w 0x115648e8cde8283 0x30ea230c29d19bd 0x131e2f983e9197e 0x2cc2267c0bb0b5d) (w 0x12e2290c2b50542 0x6222bec515095e 0x2dc4b440138026 0xc0c0c582c48b5f)) (q (w 0x222419e88568c07 0x1c445ae80d88cab 0x37046c487d70e92 0xa7434085c70302) (w 0x1a1c69c465d8356 0x15560c185548def 0x34a383c52b1889 0x3d65f480f50d5a))) (q (q (w 0x1e9a391c5150865 0x177425f876187be 0x366c5f2476d8cd6 0xeb466f866b0cb6) (w 0xeb60c087d10a3a 0xcb460a876d0d99 0x14744bf80b7075a 0x245c40f43ad8fa2)) (q (w 0x12e23b6c29d056e 0x1c441d6477f8cd6 0xad21d6c8151016 0x2dc3d38789989e) (w 0x2f9455983df0bba 0x147435684af0afa 0x2dc6f247a78302 0x7146c487cb0fae)))) (q (q (q (w 0x11dc32382550bba 0x212c3d3855d0c42 0x242c42083bd1c62 0x9f43b6849d1286) (w 0x147426185d30302 0xd445398ab7065a 0xd845398aad1092 0x36c4d2435186a2)) (q (w 0x2acc13e8841016e 0xde46bc88490302 0x19ac3578a7307aa 0xd4460a86cd0bf6) (w 0x20f4427851d1106 0xbdc567819e86a3 0x1db61ae82a7168a 0x2bcc53984911bed))) (q (q (w 0x256c35686af0866 0xd9c1ae8c150bf2 0x19cc60845f98a3a 0x2ac23d3c51d1566) (w 0x32c410447af956e 0x19a43578a050516 0x2b43e5428b8be6 0x12bc33a82b10012)) (q (w 0x187c2c5868f0d5a 0x4b44858d970aba 0xa4c26182cf04fa 0x1a3e28e87af040e) (w 0x1f0e10182931b4d 0x1ebc3e1868f1081 0xa2c07a468f8a3a 0x72420785c081eb))))) (q (q (q (q (w 0x122c2bb41c98c46 0x1f5e05480cc8517 0xd7430186051829 0x180e28e88170cda) (w 0x369224bc4970aed 0x1244703466d8d0e 0x1fce3308e048923 0x1b32403cc6d1565)) (q (w 0x2bca3f9c51d0fe6 0x6ac06f481986ce 0x9641db40df8e92 0x221606488389053) (w 0x20a2471c2571bd1 0xd743f74829870e 0x2fa44a5866906c2 0x6dc0ef43618be6))) (q (q (w 0x2152476c1e5036f 0x2c3451a43fd87fa 0x1a7c5a9485592ce 0x1dfe3bf86cc922f) (w 0x37ba0e4c1c90865 0x8043be491d8356 0x28d448b8a5e8403 0x20443fd880911e6)) (q (w 0x45408982b48efb 0x337c29087a8922f 0xfdc1cf45218302 0x8dc42a460f8c1e) (w 0x21564798def12ce 0x94a4a5c60d0d4d 0x123c659495f802e 0x107e1f4841e92ff)))) (q (q (q (w 0x132e32c84cb0b55 0x213232cc0271095 0x380a4c8c84b0b92 0x9a4d0c81904fe) (w 0x20fa4d2cc490326 0x1a4c41e8849075a 0x210a4eec1171106 0x37c44045f98bf2)) (q (w 0x22cc43b888d1162 0x20f41d6884890ef 0x277403a43ad8dc2 0x38742ae488189c6) (w 0x256c141816b0d5a 0x21dc1d6883e9163 0x1a4c40a88091312 0xeb643c84e31106))) (q (q (w 0x21e444086e10bf1 0x6ac6fd45f980ea 0xcb4420883d1096 0x250c0a6830f15be) (w 0xea428e890b0a62 0x1b8434885f9075a 0x2745f243ad80ea 0xeb42f980750a3a)) (q (w 0x138c43c89dc813b 0xfa463443ad80ea 0x1db442145f98be6 0x147404e83ad06ce) (w 0x1d4370849d0bf2 0x14740ed409d8986 0x344c4ae8a2c83b7 0x1db670d8432875b)))))) (q (q (q (q (q (w 0xeb4248c83b0922 0x2054404878b11e6 0x147442486790d26 0x2740ed83ad8dc2) (w 0x250c0a685f910f2 0x1d428e86e1093a 0x99c100409d8986 0x1df442a81a70d52)) (q (w 0x20244798def146a 0x17e66a08d748403 0x26244798dc90b55 0x2156327864d0c1a) (w 0x147413e85410ef9 0x21dc7198aa490ef 0x212433c86931086 0x21de426851d10fa))) (q (q (w 0x21dc440c6e51085 0x178c2f085f890ef 0x297c52e8a9d0d4e 0x262447987fb0c1a) (w 0x19e434988091022 0x20f4137809d10fa 0x20f443b884d1092 0x18d22fcc09d00ea)) (q (w 0x20443fd877d18d6 0x11c20d477d8c1a 0x319c3be4877884a 0x262415a82b90cb6) (w 0x1a4c40a88090e22 0x1fd2441c60d0cf6 0x1df452f869310aa 0x10f421b801c8efb)))) (q (q (q (w 0x29c22c894f00b2 0x76432b86530d52 0x28d410081ad03aa 0x15dc298891d1aca) (w 0x1fec353863108fa 0x20443a4898911e6 0x205440588091026 0x1df412e82670c1a)) (q (w 0x210c64c8036803b 0x1f742d583f50d2e 0x15dc2988a35105e 0x21543fa863108fa) (w 0x74349864d0c9e 0x1774306888307fa 0x21f43bf86c9065a 0x2dc607866b07d2))) (q (q (w 0x2204426851d1912 0x1b3c1118d32803b 0x1fec52f85dd0b46 0xacc33d86931022) (w 0x16613783e910fa 0x1fd43fc88550e7d 0x20fc16185dd14be 0x21f4426826f00b2)) (q (w 0x19bc33583e91912 0x7600e851d181e 0x17e202cc0e705e9 0x27441e8075003a) (w 0x60c696401d9096 0x2c441fc82370272 0x297454e86a712ce 0x19e43068541103e))))) (q (q (q (q (w 0x1f4440a87750b0a 0x202447989891016 0x2adc1de8bcc813b 0x1a3a053c6730cca) (w 0x250c48588b11c3a 0x45c42187af0526 0x7427186910986 0x183a0eac0750a3a)) (q (w 0x276404809d1312 0xac61280a70efd 0x274349402b95a2 0x2134424867903a6) (w 0xf8c3bf409d8512 0x27441f860306ba 0x7544c288430dca 0x27600e80750a3a))) (q (q (w 0x1db2053c33d19e9 0x7560ed849d1c12 0x27fa0eccce71069 0x259a100c54101b6) (w 0x1242161ca5d098a 0x1b840ed849d0402 0xe0c16142018a3a 0x26244798201109a)) (q (w 0x212433c86931012 0x752100c075013a 0x5d20eac6e10a3a 0x365c13f829500a6) (w 0x1b64516860b0d3e 0x242c29889430752 0x240c1c486e10a3a 0x212433c81d51076)))) (q (q (q (w 0x75603a809d003a 0x4e4665826914bd 0x183c54e86a707f2 0x262447987fb14ba) (w 0xdf430688091022 0x21340e98693070e 0x23cc16143fd8cf2 0xff464682c39312)) (q (w 0x754424884d0cf2 0x38ac04e801d0402 0x123424c8432813b 0x147407a8db483ab) (w 0x210a08bc11701eb 0x80603a83910512 0x1b9401b802b1911 0x80448c88431082))) (q (q (w 0x1d428e82b303a6 0x9f2015c01d013a 0x1b9447989670a82 0xac421884d191a) (w 0x742718075022e 0x3d2015c67b013a 0x59464b40378dc2 0x17fc71780cd0866)) (q (w 0x32242be866f0962 0x20ec28e83e9181e 0x1d401b884d1c42 0xac349880911e6) (w 0x19ec159809d003a 0x264401b88468057 0x3d667d8c0e806f 0x1d428e883f0326)))))))))) (q (q (q (q (q (w 0x7427180370056 0x7bc212401d813a 0x7600e884a8057 0x7201bc3971411) (w 0x1994681409d804e 0x2b6416541178cde 0x7241aa42018d9e 0x243c40441c98f96)) (q (w 0x1a7c44d85410722 0x326449282890d26 0x9f642488430cf2 0x26420e821f00f1) (w 0x72410040798136 0x27428e827c8133 0x12741d6809b80ea 0x14744a1814d03b6))) (q (q (w 0xd520e4c0750dc2 0x19bc1878ad516de 0xd9c55987a7154e 0x2620edc6e10a3a) (w 0x19cc33784af07c6 0x2acc5f386650cd6 0x16c03c40998a3a 0x56c41b849f0102)) (q (w 0x16203cc839029a 0x1a2c15380598396 0xedc1bc83831082 0x10244c9883b00f2) (w 0x32c064800b1072 0x20543c580990186 0x213433c826f0d26 0x740e4883d1092)))) (q (q (q (w 0x1e604d8075013a 0x266370849d1341 0x70417c868b1705 0x12c408b87bc8137) (w 0x7da08bcab317ce 0x122c66a89950582 0x70c02e84230aae 0x32c00580990812)) (q (w 0x26628e81170186 0x1d400e809d00f2 0x155c204895480f3 0x187c0ed8649048a) (w 0x242c24e88191162 0x1a4454586e11286 0x1e404e80990a3a 0x1e600e80750986))) (q (q (w 0x106a04cc0a104a5 0x30c0058ce90812 0x1d428e8aa70afa 0x2694300809d0336) (w 0x162462483e90b3a 0x276a00ec01d00f2 0x335a03ac33d02ba 0x113c100407986f2)) (q (w 0x13043358673188e 0x14ac064836915f6 0x1c2419782b6813b 0x6d469e873b030a) (w 0xb5406e84a90d02 0x1dd4388876301aa 0x203434940a1853a 0x45e0658a9481bb))))) (q (q (q (w 0x2aea0dac4ad09ad 0x3ac51041c98c3a 0x76e234861a8397 0x3ea100c2ff17ad) (w 0x80c21684990c52 0x6a60d281a881f7 0x94a10fc5dd179d 0x91637e87a30a06)) (q (w 0x209c36a862d179d 0x385c3af871111e6 0x1a8433f829d0572 0x1524287857884fb) (w 0xd562a784928513 0xd9e2ef85d10c65 0xeb61c781af1b9d 0x2b1c5338a891559))) (q (q (w 0x1274607844a87fb 0x10de25785110d5a 0x16e221ec5110aee 0xbf44bc444b85ce) (w 0x124e2a3843c8923 0x36d43e1449f8dca 0x17404782550c4a 0xf3455b81b903f6)) (w 0x10c434586cd077a 0x1b94356851112b6 0x254c17302d6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6287759921559154487902266057605124),(9,10773348923201055662093),(14,16979533911),(18,125355601207437),(19,139103724535895),(21,936856487049109669),(25,436884902009806879),(27,9224241334949502181530),(28,8855477612800871088297),(29,1121527164602867895),(31,13208337187768711176199),(41,1153060609606402205),(44,74357461157846294518292615),(51,47189460025184831154822283122685673489),(53,1121527164602957921),(54,105015844151468),(57,11363716799951167463444),(58,287231407963689860433635999773),(59,4612122896731656716317),(60,8523224525002509697087),(62,12282306680),(63,370272078236985594391291418254612587675654),(65,549700692145356836058130727057),(73,1720442134375030846),(74,673467491848248150193405566990),(76,126113435359428612),(77,1040435979809628329),(78,1139542662422372509),(80,71946534327728328561881216470743367720),(81,1724914395572043808),(83,11806208975238309601309),(95,99515802632220),(105,125908712800453),(106,1396163717401862163),(108,11363649242107862130708),(110,209465086214248),(111,8783169758511987781363855880790057),(122,15369732260),(124,1013430327111630998),(125,1085493967792218277),(127,139104932913345),(135,4169428086951623770150),(136,309519165702383328294594666525),(139,1031425481885761669),(140,11806335077677747380245),(142,8191210137328704143390),(143,9076879075184429351078),(145,4624854909797813294788254985568404),(148,9445872513888331210805),(151,51509349549918677013035279974718914564),(154,206716307046501),(155,4612194981814492127285),(156,17531416839961858464342022),(158,69822513563232643100893320),(159,8855477612801408032937),(160,2250741493063529701382),(161,554661822473859659052858130574),(162,8191075032088595030158),(165,86867928686625),(189,1121523315573915796),(190,250091091644622525645348741157),(212,17531453724441157293981700),(217,1720435537305329726),(218,135254830145734),(219,49187399129987718660769329979488239625),(228,9076883578784258318534),(229,1108007568553730207),(234,16175022289),(235,122060220588179),(236,1724942982874325014),(237,8228180210862131421317),(238,201766424133708),(241,114852565098911131977130029),(244,33854018585810625662386222),(245,833265998501306502),(252,120960373112966),(256,136905372475575),(262,111225344864161882049978405),(266,107598678058756990325727277),(268,123709488013469),(271,14020592917858610585653),(272,77380550699847784177729740),(274,63478060952963170955203656505872597052),(277,240188478467435059386320781341),(280,11363757363134139375652),(284,1396146124410445839),(286,15101173908),(289,128452426897000134244352014),(290,309513120224685469469543284740),(291,139098758226054),(297,126112335646474244),(301,108202919607636518030991401),(306,9445872500153026084894),(318,309519164374105167747145441300),(320,106115355779217),(324,1013430326641557663),(325,1153045214564942031),(326,13208377720165559099433),(331,126997150113829),(332,123160269340830),(338,1396163716931960851),(346,1387141674136010772),(350,14130714927699797540944),(353,15237519568273610039358),(361,1697908740726382630),(368,10921215642752396894246),(373,855785096552431766),(377,9076626847213997441172),(390,1108012517094252679),(392,62870046294216368882516103),(393,9076816018191838306482),(396,130870721258093759498174490),(401,549703412597448901392638066830),(402,138555311210687),(403,1108009767241474203),(404,14020088513050473570349),(422,106115557138606),(423,106115557081245),(424,2854839792378200246457136099350603374168563765),(425,103915996954781),(426,8302025738897511932049),(427,131406270963909),(431,4612194981816908087334),(432,77380587593330983257514152),(435,111225787599531549271654441),(437,11437373169107428777991),(438,864795044384989340),(439,9298023808193998979227),(440,1441205211434975263),(441,9298023808193663434908),(443,3137847),(445,14610114074992051601452),(450,1441187618040832017),(460,106115691282591),(463,13208364209916567396422),(464,105015642783903),(466,7748447747163028619411),(470,36876296250373398803701807),(472,279805582186631672750512930848),(499,114362967720069),(510,633898146196650611220726153375),(518,999917328669073543),(522,8458527442281703817503829112725540),(527,125908041646216),(533,224306412503116),(538,4464580491880165728294),(539,1153060607929049297),(541,8523224521153615020178),(542,1153060607929073883),(546,126034501605920164077404172),(547,33854018585804027250196524),(549,74357719596934551144161431),(552,108202698242201285109932073),(554,250083535267882063511752671273),(556,13208337187768711651407),(560,11363649245956488470569),(562,828759099802173573),(563,1035945575193837702),(566,76473745677185420239470760),(575,1837530776884428881),(577,3542193746400837730332),(584,7121298996998146695318),(585,1153060607929049303),(587,1153045214564942029),(591,1139534415481462977),(596,5132061240113437491637526038126753),(597,8621046651157975999391358970568708),(611,139104396026004),(613,108202919607636519708975187),(615,11363649242107862032389),(620,122060220711062),(623,123709488226454),(624,8523395679381877997718),(627,13909394532861196697679),(631,138555311235258),(636,14698111124),(652,1139540462795194525),(656,8458527407222744255625150104674310),(662,1139543210634780829),(665,222657614962764),(667,1720442134777831503),(682,250081419315593285390900969476),(683,130857387475110),(685,13208364209366676987945),(692,16980353230),(702,16980336836),(707,218259904036963),(715,107598678058758090038738980),(716,107602810183476545084489764),(724,117660965437526),(727,139102315061269),(729,9298240002969432588484),(730,1724947384545017916),(733,4464580473187998277652),(735,4612122919272450531357),(747,1031427681043259561),(748,8892344059559383851165),(749,1040432131384615062),(759,37480832969660160073408558),(767,139103590695117),(775,108203030288100962368938063),(808,1108003719927357575),(810,7084369465202650300469),(812,139100301344855),(814,3984960646211910934569),(815,15938536382617843548210),(822,140754200043703),(843,120960239321221),(850,14020088509751603241019),(853,139104933036273),(863,1711436585126035516),(891,136905774383158),(892,252559415383350816358554460169),(893,216055242866692),(894,218254266122244),(895,9445602263833815408807),(896,213858904293420),(897,222652312633348),(898,74355727132377067642077332),(899,1153060609606557853),(900,216057927548972),(901,126035128903311657187844116),(902,11363716799950899028004),(903,63145550647122476797166260155119534116),(904,3547445),(905,37783101291044110716018729),(906,1071983720276615337),(907,828762948898160788),(908,36574286156376082949251094),(909,3318031),(910,3481873),(911,3547409),(912,126035017979635242799349786),(913,139103053660364),(914,3318037),(915,3172975101312455720964),(916,11806353092076256960529),(917,11437445230550093045801),(918,1139531116677685405),(919,1720443784716410942),(920,3547423),(922,1715940185089040446),(923,3252517),(926,3252519),(930,886458763938104537795170590758),(931,4612231017760954220604),(932,3547433),(933,4612194981816908103728),(934,216060075294796),(935,217707194990636),(936,222657145061452),(937,222105241501740),(938,224854020571180),(939,126035018222850515277332499),(942,3350833),(944,107601666449312979251273769),(945,1396149973036736550),(947,15790975927630359339028),(948,115154169283443240294711316),(949,89464348029142593159110694),(951,89464680070542517336350758),(953,100617327853740),(954,3547447),(955,15532708012996233412658),(956,3187015),(964,1607818055877165076),(965,3547457),(966,7748189990480797316849609201778719),(968,3252549),(969,3318085),(971,3252551),(973,36574286156368385428193288),(974,3318087),(975,37783101318059662709833774),(976,3318109),(978,36574286156377732552196128),(980,126034354072493372836585513),(983,9445872508950931841198),(984,1711436585998581852),(986,10957829906074121445417),(987,36574286156377731746758687),(988,609136019573626447386241253544),(989,3800484172986658979881),(990,13221642374),(992,192970331111500),(994,309514329740872984489537830943),(996,3514721),(997,139103321620614),(998,1134992872366907445),(1000,3416421),(1001,3449189),(1002,3088741),(1003,810733704968315012),(1004,33249260523574189116170278),(1005,13245325257006199382081),(1006,3449191),(1007,3481959),(1009,9445746396615688069265),(1010,762601591975086493424551100422),(1013,132506520920200),(1014,1396151622304178214),(1015,8707894651362471149736),(1016,1085493419378278533),(1017,1153060609539711164),(1021,3481969),(1022,4612194980714644938793),(1023,15237560107816880586802),(1024,11437373174605322534943),(1025,14020088513050473963580),(1026,1040455772025577638),(1027,1153060609539711124),(1031,562997785868541983),(1035,77380587633869427754893516),(1038,125908846616709),(1042,1035953266741813289),(1044,1441187618040913952),(1045,36574286156377732686512160),(1083,13960249479),(1084,1035953269896061033),(1085,126455112474729),(1087,63170543534478172661202992),(1090,12147925020),(1101,106115288703030),(1114,9150310206077084893214),(1125,299616552193046385068060434461),(1126,210015110283326),(1127,1720443783440949279),(1128,819750800968704151),(1129,2353039321721917269672125079879748),(1130,3383607),(1131,1720443783642275871),(1132,3416445),(1133,74357719596914759867752614),(1134,945894393044345653132953894950),(1135,1396183508611162134),(1136,14094708639879789994006),(1137,1153054011261837361),(1138,123710025072799),(1139,86321663099012),(1140,9335160511064878760114),(1141,16846127252),(1142,6004321182859828938082193601011748),(1143,1396149973036736534),(1144,34155954825241363753639967),(1145,3383679),(1146,3137917),(1147,1108003719121903763),(1148,6936791021115222950025),(1149,14094073989),(1150,14094344325),(1151,13614260143428863828028),(1152,176478999003198),(1153,210564597842024),(1154,309521886338974364513270726688),(1155,140754200043689),(1156,11806208974137992675345),(1157,1153054010859307228),(1158,16711999672),(1160,176479804309566),(1161,609134207402548785087855706262),(1162,7932847631706153353351),(1163,11363613213309903577117),(1164,101709120978984),(1165,1017869596650553384),(1166,124825760307802113051123753),(1167,127008023134358),(1168,101712879157288),(1169,210015110414430),(1171,101716972797992),(1172,14765670605),(1173,122060220391559),(1174,1720442134173589559),(1175,1720443783441031223),(1176,140754199945385),(1177,85768417058849),(1178,132506252263560),(1179,4612077867332318527519),(1180,8412562077158187901096),(1181,2398346975799809458208),(1182,1112492474403037332),(1183,106115355779241),(1184,106113677893662),(1185,1153054010859290784),(1186,11363739315200122454036),(1187,279807698323500495343442247728),(1188,16711614647),(1189,1720437186975457367),(1190,3514653),(1191,3320765255823988736044),(1192,7932928714643804070023),(1193,103366442524819),(1194,12147925126),(1195,77380144655278989490192553),(1196,118210855846020),(1197,9445872513898734166197),(1199,166648580784930822),(1200,14765711508),(1201,9076653869361651695763),(1202,100617462030469),(1203,1720437186975481918),(1204,139102315061396),(1205,121510666289309),(1206,14832746653),(1207,13758939272),(1208,3416373),(1209,1108003719927292039),(1210,120959433678995),(1211,131956697145449),(1212,7010591510958125162646),(1213,4058707070319363227680),(1214,279804976653788186213557207060),(1215,127007485730952),(1216,3449209),(1217,8855464076159304409142),(1218,1080990369707925609),(1219,810733703222796349),(1220,3383655),(1221,309518561313305554164793163820),(1222,210013231210558),(1223,210013029646387),(1224,131956831363177),(1227,131407076188334),(1228,9445818464105330745541),(1229,14094352912690812010558),(1230,9445818464105330647209),(1231,16979828883),(1233,37783101291024319976439840),(1235,703187724824897537175839735820),(1236,7932928714643804045462),(1237,8892199939422498898056),(1238,3121461),(1239,945894393376387046459726028838),(1240,4501428922590028939295),(1241,309521886338902304169849552916),(1242,11806353092076122857501),(1243,35061247115800046077214740),(1244,1711436584387518493),(1245,4612122897831168360479),(1246,549700692219197856098387468438),(1247,8855464076159572877366),(1248,13758603412),(1249,37783433390982034291671069),(1250,15369781412),(1251,15503777878),(1252,1711436585662906428),(1253,1711436585663037500),(1254,138555311251631),(1255,3121463),(1256,4612122903329062166566),(1257,309520072064607569498224345126),(1258,136901613240372),(1259,1396151622304153638),(1260,37783211921949166332772384),(1261,287221736446443471758726299680),(1263,14161658060),(1264,287221736446443471758726266900),(1265,37783433354935644281241632),(1266,114852565098911132782436397),(1267,9445602261634255151261),(1268,14094753691269427855407),(1269,945823066384058867567972327468),(1270,114852565098911131373248581),(1271,74355948497810652302508182),(1273,846777897297813668),(1274,34155991790803048599052326),(1275,1121496924677243028),(1276,63145550647122476797166260155119796292),(1277,1121499673590669445),(1278,828761849185280148),(1279,1860038327513047062),(1280,1121499673590669476),(1281,1121500773102297238),(1283,37783211921949166198513696),(1285,11437373174605322436639),(1286,1396146124611698710),(1287,14093623317),(1288,125909249327237),(1289,37782326356633689086279712),(1290,14020088509750529458227),(1291,66499000599473590939918484),(1292,1126035161940942995),(1293,100615985537171),(1295,14020088513050473963612),(1296,135254830145686),(1297,37783101313563761341874224),(1300,114362363977861),(1301,14430011540),(1303,138553766912117),(1304,563016480854884414),(1305,9445602261634590695569),(1306,1720442135448969310),(1307,34156213156235533949059120),(1308,3137895),(1309,105565935476894),(1310,1121523316177813670),(1311,117658348609669),(1312,3121509),(1313,13171538285660035973180),(1314,9076811512392852299974),(1315,1108009218089869510),(1316,13134545706772720951337),(1317,118210789040275),(1318,126035128867289459990429732),(1319,74356280539203979342659716),(1320,131957435981998),(1321,4095641104608263618604),(1322,1071983720276615343),(1323,4612194981816907989030),(1324,1720443782971187231),(1325,287236245327382478658266857508),(1326,1612350795918647366),(1328,13208422761659592663110),(1329,1153045214430601376),(1330,1153060609606516845),(1332,9445746393866908729503),(1333,9445818456958974943392),(1334,9445746396066401747101),(1335,13154549853),(1336,136905372737720),(1337,132504104681649),(1338,77378373745326615895974033),(1339,77380144655277889710121120),(1341,13208765030283403370534),(1342,846777897163235461),(1343,9445872508951535820988),(1344,1108012517093875847),(1345,228706606759998),(1346,127008962699430),(1347,9445602261633180622909),(1350,8523224525002509566087),(1351,9445818439364641202336),(1352,7674638256169192398983),(1353,127007552766087),(1355,1153045214563803169),(1357,9076626847213997645974),(1358,13208364209916567396390),(1359,279805582186631672750512873504),(1360,1022594089789610313059901694046),(1361,13208413748962578186278),(1362,131951059410985),(1364,101167217836179),(1365,1108009767241400443),(1367,1121500773102297223),(1369,139103322128532),(1370,132506520928461),(1371,139101174472878),(1372,1135011022027219100),(1375,1085494518889906311),(1376,1720443782971269151),(1377,9297978754048064987190),(1378,9298194926832661831741),(1380,17181909207),(1381,16711868600),(1382,16711606441),(1383,846777897163571333),(1384,9445872482560169549984),(1389,633901773785977887723682726069),(1390,106113677393950),(1392,1139540462862303411),(1393,111225344864159682825683021),(1394,1130538760830238870),(1395,178128199131140),(1396,11806425149670160670752),(1397,7932901679850289528979),(1398,968373436358566035),(1399,8892344059559316725920),(1400,869298094457921700),(1402,1720435537305067551),(1403,936862535100989575),(1404,120960373399709),(1405,139102315258013),(1406,16980263117),(1407,120960373399685),(1408,1004420928229703839),(1409,122609976574111),(1410,1396183508611162150),(1412,7674638256169058181253),(1413,13577871053491706593360),(1415,7932969250889076744342),(1416,210013029621791),(1417,968383331761438748),(1418,115758115495227372037423126),(1419,107599010140684363347304516),(1420,1711436585461653564),(1421,5111781310923520682971924176175264),(1422,120960708944029),(1423,14020088509750529458235),(1424,14020088509750529450013),(1425,1711436585461653596),(1426,118208171532420),(1427,210014908588079),(1428,74960485212607560323203220),(1429,33852284393686771224117264),(1430,15503966423),(1433,106115154485405),(1434,113945095885355380191453225),(1435,968374535333134468),(1436,118209782145156),(1437,11437229051170506792998),(1438,14020088509750529499195),(1439,257522057164172478927826354196),(1440,178126320082948),(1441,107598678076773038438522948),(1443,107598678058756989990314020),(1444,210013029621815),(1446,1085498367919128721),(1447,130857387729111),(1448,13208337187768912502791),(1450,14020088513049668231213),(1451,1441220604597854240),(1452,940942028867007175288410374204),(1453,108312969494662),(1455,15503909014),(1456,67405252188283597323616392),(1457,122060220710935),(1458,118207567093831),(1459,118203875909655),(1460,210014103388219),(1461,9298167939327006572692),(1462,33853944789827131569438764),(1463,1085494518957400239),(1464,118211594346631),(1466,4501428928088392564768),(1467,945814603091556729632995000364),(1468,108312298430598),(1470,968386083359547524),(1471,114362498031751),(1472,132504439890055),(1474,37783433336941040001228877),(1475,13208332683068297371689),(1476,115461603292201560465743966),(1477,127008023117960),(1478,122060219670551),(1479,77380587593330981445533873),(1480,74357129229057802106028178),(1481,1108018014988132518),(1482,119861197504711),(1483,19647332235249081641074710),(1484,881448370804924729788667142221),(1485,17531343052985563626119172),(1486,14429888645),(1487,14020088509751603462235),(1488,1108003719927685279),(1489,136903627546783),(1490,114362498031749),(1491,74357461319984127709347974),(1492,122609439654024),(1493,13960265861),(1494,495449289687171103),(1495,115461875736723),(1496,15532901661179784798246),(1497,943345372953688209717109497897),(1498,122060220588167),(1499,1040453574142902404),(1500,12987449133546267705376),(1501,828761849185288349),(1502,136905707937973),(1503,16711606453),(1504,140754200043701),(1505,1139547611432755384),(1506,135804451463325),(1507,131957436063921),(1508,1468220762757849127),(1509,11437445226701466550279),(1511,14020088513050138124341),(1512,123709890871500),(1513,15101305038),(1514,123709152673988),(1515,136905372475576),(1517,106389051217826614702506001),(1518,1153045213557817503),(1519,4280140074941199900727),(1520,1139547611433017528),(1521,1035950524204638342),(1525,9335137974922451017888),(1526,9445818459157528420528),(1527,125909249106053),(1528,14429905031),(1529,107603142224867673034735684),(1530,125355600846953),(1531,7010591510958125006983),(1532,111225344855152483302244369),(1533,1085493419445756077),(1534,129757876101284),(1535,129757876101316),(1536,135254360244374),(1537,1112492474403037348),(1538,1121527164602982497),(1539,17181909175),(1540,127008023118020),(1541,36876406948852789460844624),(1542,14765711556),(1543,15369732306),(1545,569509848836932696514374058118),(1547,1153054011597529264),(1548,197370525368382),(1549,118210789040263),(1550,107598678099293235598630948),(1551,1153054010859307168),(1552,3088695),(1553,9224493560170953719986),(1554,14765670533),(1555,1396151622304153622),(1556,4612194980714980483113),(1557,37782510779023035134590998),(1558,14765236357),(1559,11806353092075787296797),(1560,36574286174413574290292804),(1561,1013431976714281105),(1562,14020088509750529499165),(1563,1108018014988288207),(1564,130857387704535),(1565,15369650324),(1566,1040449725517054102),(1567,228706539700328),(1568,8449626707038980866180),(1569,1153060608667033757),(1571,1139548160517439645),(1572,15504023716),(1573,15839568036),(1574,139103322169477),(1576,1108003719927685270),(1577,139102650605716),(1578,17181909223),(1579,14094540948),(1580,115461750888668854173417566),(1581,125909249466501),(1582,1108007568553951367),(1583,1080994217999245484),(1584,11806353092075787255839),(1585,136904097587335),(1586,9187519004480523124904),(1591,15839568098),(1592,14093875475599671697463),(1593,11363757332347545362452),(1594,93091568047714663261249556),(1595,15369691284),(1596,1860109246013038614),(1597,16980304077),(1598,132505044287624),(1599,16577765540),(1600,138003609215111),(1601,115466288269738199998799927),(1602,123709487833223),(1604,15369732244),(1605,15369732311),(1607,114362498080903),(1608,14765162643),(1609,15369142419),(1610,127008962543780),(1611,1013430876330262687),(1613,130857387614374),(1614,15101255885),(1615,1396151622304178198),(1616,1135039063399170237),(1617,136903627546793),(1618,1396198901773951026),(1619,9187519006129790566568),(1620,131952670613609),(1621,828755243457372197),(1622,15369633990),(1623,132506520838351),(1626,11806353092076257116189),(1627,1004416529646256264),(1629,9076622340864584368191),(1630,1108007568822427798),(1631,129757741736132),(1632,8449559153044570308740),(1633,132506252247176),(1634,7932955736241568268438),(1635,1607853794032148542),(1637,34156176249234388490338350),(1638,1008928925903593630),(1639,1013430876397371487),(1640,309521584107501446456527814685),(1641,846777347407683732),(1644,1076486769141743812),(1645,1837528577726980174),(1646,3320765255824324354092),(1647,11363649245956354228265),(1648,1720442135247331383),(1649,7261830578286269596025549368918022),(1652,15101280465),(1653,15101214925),(1656,136904097587350),(1657,309521886228262374873621823536),(1659,37783101291024319976538160),(1660,950360688592978068),(1662,1720443784515035223),(1663,136905372475573),(1664,125908847050900),(1666,6789194547778630516869),(1667,1693422187489140777),(1668,130305886814344),(1669,1031448573509214404),(1670,136905707937961),(1671,1139547611432755383),(1672,1139547610023469239),(1673,1441187618913255455),(1674,136905372475561),(1675,139104932782273),(1676,9445818463007295275182),(1678,1616859344019447902),(1679,13208413752811003355174),(1680,108210298305266000844955695),(1681,132506252222621),(1682,120960373399686),(1683,126034501659974902867107860),(1684,122060220211335),(1685,37783396443449041405517855),(1686,484581366593525060521805575663115454234660),(1687,127008694296791),(1688,3505273228957730586668),(1689,810742502202318997),(1690,139104932995287),(1691,7010591510957521100935),(1693,217709678354508),(1695,16711491638),(1696,210014103412795),(1697,13577312602189103489072),(1698,89464347858003058472853512),(1699,11806425149670295044137),(1700,14020088509751603486811),(1701,11437445230550092947478),(1702,14020088509751603191861),(1703,27203708975711765798461486),(1704,1720443784716410974),(1705,11806425149670295044141),(1706,11806479219254303899693),(1707,77380587588826833874542796),(1708,933444573054567718107344601165),(1709,30829748429675369062522886),(1711,222105711403052),(1712,945894393044345653132953960510),(1713,13208422760010325221414),(1715,13208337187768711503919),(1716,8782570580117619737042018246213673),(1717,93091014645392451370721300),(1718,1040432129908023431),(1720,886398317425758372751909134373),(1721,132506252263620),(1723,9076838540037124972679),(1724,106115691372716),(1725,74356059178275094828253334),(1727,1720437186371239983),(1728,59847953106111429574983815),(1729,111225344855152482161532969),(1730,1085493419445690537),(1731,1085493417432424617),(1732,107598678076772488547999780),(1733,940927521757207821935511511076),(1735,1085468676608802961),(1736,107599010140684363212816420),(1737,7121262956101197283358),(1738,1121523316177625223),(1739,1153054011731746992),(1740,1121522216397611177),(1742,5192893615155299808382027172421801),(1743,7010591510957722427527),(1744,1720442135448633391),(1745,13577312604388730609711),(1747,564558995337248886891071504553),(1748,1085498917272559790),(1749,1783460090746355756),(1750,77380144655278989490208928),(1753,1013432526336262303),(1756,58337681405931764137042065),(1757,115465993126336620609208367),(1759,139104932995256),(1761,139104932864184),(1762,132506520756388),(1763,127006881923183),(1765,9298240002968425955524),(1766,135805055565988),(1768,309520072249196622269337010231),(1770,1153054011597365424),(1771,1616854395545960510),(1772,111225344864159682556985361),(1773,11806425167262682431505),(1774,14093821435703147896863),(1775,139104932913377),(1776,42540285907390561996526975170991505576),(1777,1121523315975774305),(1779,132506654990502),(1780,1153054011261837488),(1782,130577196896100666317717542),(1784,114362363207689),(1786,9445872513898667016349),(1789,3468280652822214918176),(1790,945823066051981443245023961132),(1791,1860053722622074935),(1792,76473819464168312483012780),(1798,34155954856764911877791785),(1800,93091568025196665124528169),(1802,120959433744517),(1804,1121528813467713696),(1806,1153054009650970799),(1807,136901614182454),(1809,139104932995303),(1810,626470203840285498540880658589),(1813,126459139006569),(1815,125909249785989),(1820,8117513247320467193988),(1821,626472017155227952436745765020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1316607858b1c75 0x13122fcc49f1089 0x256c2fc8027095e 0x131637286ad0a22) (w 0x221c6078351102d 0x2114372895b003a 0x344426286650952 0x127c3568511085e)) (q (w 0xd441e586cc86a3 0xd4637286ad0a22 0x1b9428884370b01 0x1b94356870706a2) (w 0x10de00e884e86a3 0xffc26b449f9a22 0x2e54525800a8953 0x12b46268c7b16e2))) (q (q (w 0xd4624f884506a2 0x10ca24fc54b0515 0x1f445a1428b8516 0xef44bc8ab6898b) (w 0x152c254451185fa 0x17e65d5800a8953 0x122c1ff8bb503ae 0x174c45446038a96)) (q (w 0x127a30dc875115a 0x1b9424984330a3a 0x127e3308ae48927 0x3ba249cc7b0925) (w 0x13cc2ac464f800a 0x34c2279c4d909ba 0x1652347c3410666 0x20bc3e887dd1ae2)))) (q (q (q (w 0x35443068a23105a 0x1a9e2ef867d0b0a 0x315a364c3471c21 0x13fc21546e18ce6) (w 0xabc07280b48857 0x19cc26b4707896a 0x1a84679473f8cce 0x1fa42f8476d8706)) (q (w 0x120457145f18eaa 0x1dfe19e80328efb 0xca3d1c33d12f9 0xab453947a7867e) (w 0x1fe63dc83db0f87 0x343a0c6c18d03e5 0x9bc67b480d8d0e 0x3c605480f09033))) (q (q (w 0x5e432b821f0b49 0x87e19f82b50572 0x1d3a40fc6e718a9 0x21f61fd88558f2e) (w 0x19dc35089030da9 0x15163e085449103 0x164426084fd0d7d 0x18542a2459187be)) (q (w 0x1afe22f894e8a8b 0x298a3e0c9ad1371 0x1bb44a148838a36 0x171c35348878a36) (w 0x22b61c58b688d4f 0x16aa458c60d1759 0x2e7a459c5ad1792 0x23643d8490f89fe))))) (q (q (q (q (w 0x12ac3b249259016 0x3152255c29d0ebe 0x1bac48347658dea 0x25760b58a68920f) (w 0x6d24bcc3911c19 0x23fc31949938a96 0x177c2e1860d0d42 0x15ee287857a91ff)) (q (w 0x20a4cac50f181d 0x1834440408381d6 0x2e5a4d2c5c91343 0x189a4d6c29d067e) (w 0x27762de85b7049e 0x37b248ec5cb1239 0x27c63b887750fbe 0x29ba502c5cf1461))) (q (q (w 0x24943494a09816e 0xd2c6dd894e924b 0x287628585030672 0x3172511c54b18b9) (w 0x55449b4a258a8e 0x28b668585b2944f 0x18444914a5f8836 0x128c3f14a639a86)) (q (w 0x19bc03547e38dda 0x299e0bd84bb0c76 0x1ec42738a1d1005 0x202c46c85df0d42) (w 0x20443fd880911e6 0xc4602d8310943b 0x25c446c8a1519bd 0x24260af8908942b)))) (q (q (q (w 0x29a64b888d91b15 0xd2c281850b129d 0x102c0e44a6f8672 0x86c1138d1894f3) (w 0x6ac506421b8406 0x2a260168e14941b 0x2a2e61d83e91981 0x276a54ac5511979)) (q (w 0x12f24edc67f067e 0xb6256802d0052 0x135a3b9c7731af5 0x2a6634485b708ea) (w 0x2a9e238847509b1 0x2916344840b1489 0x2012556c585167d 0x12c45d74ab18b12))) (q (q (w 0x2af628f8c889577 0xdbe092836f0255 0x2b1e1a1815b0771 0x32f2556c1811559) (w 0x236410f4ad38a8e 0x87e40a880b0e22 0x108a56ac55101a5 0x145c25d4ad780a2)) (q (w 0x2b7e28f857895b3 0x2b8e25880c30975 0x91449784630da9 0x5c05c803d11e6) (w 0x27845cb850b0f02 0x24ec50383b513b6 0x19fc1c186a1053a 0x17f46ea42458686)))))) (q (q (q (q (q (w 0x10b4218852e93b7 0x129623484a4940f 0x23fe47f8a870e95 0xcb41bc87350d75) (w 0x23fc12b83dd07b6 0x1cd6350867d0bbe 0x16d64c385b5125d 0x198c67583e90b65)) (q (w 0x30642ad48ff8cca 0x2b960bc8a5a950f 0x287a4ecc38913b1 0x233e35088cf11ea) (w 0x29720dac6850369 0xe0c0874a1f8fb6 0x6ac5828a8695e7 0x156e2ad87e10eea))) (q (q (w 0x1544543cb9509b9 0x3ac2568c7b1442 0x2c1e36f869c960b 0x172c1c181ab13e9) (w 0x1fce36e87f293eb 0x2eda586c9ff0f01 0x140664b25964a 0x1dd43ee8744965f)) (q (w 0x2cc637586948e8b 0x18a20e5c68d0395 0x2d0a5a2c6410506 0x1f0c1ea4b4b8b86) (w 0x2d4e37486948f87 0x20ba5a2cb450c95 0x1d1636a88350e8a 0x2fb25aec3df1455)))) (q (q (q (w 0x2adc5c74b738932 0x13d433a4b7b8506 0x2b605480ad09b6 0x2ffa53cc68914f1) (w 0x13022fac0d30bea 0x14e43e244198832 0x2e0e1c888808f8b 0x2e3e61d83e91b95)) (q (w 0x35821c0c3811a95 0x2e7e306898911e6 0x259a3a3c6770e8d 0xfc5e549039206) (w 0x14e41c486d8807f 0x2dee3718b7a975b 0x31ec1f48b950835 0x2ed61fa85aa975f))) (q (q (w 0x10142c4824f0b79 0x93e31286270d12 0x2d7a2dec8df19c1 0x10b4666462581d6) (w 0x20e0b0808291bf 0x30f2467c541119d 0xe0c4154bb78822 0xabc07282f09793)) (q (w 0x100c20f4bcb8d1a 0xfa44ba441f80ba 0x2f361c88a3092eb 0x28c2262c4c50fed) (w 0x2a40054bd98a72 0x1d4a5f2cc6319e2 0x359c36a4be78476 0x2cbe0048b2e97d3))))) (q (q (q (q (w 0x2de625c8b7909f5 0x272a081c10315d5 0x2f944b049cb8cee 0x15e25f6c4ad184a) (w 0xe0c394416f82de 0x1f4446c8b589823 0x3056128862696b3 0x18342e184c50c65)) (q (w 0x306659c8b5e898b 0x28e452e4c3d87d6 0x8740364c459bba 0x195c364406d8636) (w 0x2054388867f13ca 0xc42626c80b11b2 0x19f448743118936 0x313e00883e0921f))) (q (q (w 0xe92186c68b0619 0xe9615382c705ce 0x71c52a825105e9 0x2ad42194a558d16) (w 0x20142dc847114a2 0xa9c25886750d62 0x1ac6103868b0b12 0xc8435880c30749)) (q (w 0x1a2c2588675064e 0xb2a190c2a70b12 0x6642cf82290186 0xa9c2c481c70412) (w 0x17dc60a43278642 0xbc410482c10b3e 0xa9c0548a5505ea 0x16e440284710642)))) (q (q (q (w 0xe963458589064e 0x6642cf82290595 0x17fc35684328bef 0x1ac42778d248d63) (w 0x82452a80b30cea 0x16e423883a50bee 0x241908327100a 0x2ce15385890d16)) (q (w 0x2c0cd8a110015 0x2cc2c4830d0643 0x1a2c2088d768167 0xe9625988e8864f) (w 0x136a017c0c5005d 0x11d460a40c585c6 0x166345805889b7 0x35e41a6819915e1))) (q (q (w 0x13be0768a8c8333 0x12f425c8517165d 0x81c35945f7895e 0x110c0f446b194a2) (w 0x118c27582350c5e 0xecc34989c9179e 0x202c41386d70daa 0x25c438888f30f06)) (q (w 0xcfc35086770ebe 0x118c27581e88c5f 0x1b5c36a82350c5a 0x23cc40a878b0766) (w 0x1a845e784431012 0x236433b833f1392 0x146c219462d9016 0x13f405b8a668d67))))))) (q (q (q (q (q (q (w 0x20b43888a69056a 0x211c29a88cd106a 0x2432402c67f0dce 0x9b456348e993aa) (w 0xf8c24c842494ab 0x1a4c61082d894cf 0x772546c6770722 0x1d1c35d82250886)) (q (w 0x1af427586a10cee 0x236440a878b0d42 0x1a4c40488f31016 0x220451884630cee) (w 0xecc10986ba83bb 0x8fc49142258682 0xa744d84c15919a 0x72e2a681ca9363))) (q (q (w 0x125a248c39b0921 0x1b7440344978a36 0x308633f8d4c900f 0x662259c4b31449) (w 0x1b8c53f41998736 0x1ebe37187ae944b 0x2a62364c67f0d91 0x19847004a7f8816)) (q (w 0x319e1018da69533 0xff21b0c6e306c1 0x19fc53443fd8dda 0x2ab62e38aac94d3) (w 0x37a50ac67d1429 0x173c50e40df8b8e 0x19e0a78066943b 0x7d20a7c9710a41)))) (q (q (q (w 0x18a2290c29305fa 0x882634c6090406 0x85c38649999332 0x1c4433b83471396) (w 0x31ae40588d9102a 0x1af21b9c20306e5 0x344a351c6a309d6 0x35e41764b0d961a)) (q (w 0x2cec0ef4c6d85ee 0x16cc20781c89677 0x114c257800b0866 0x162426084bd1576) (w 0xc460388310881f 0x12ac008800f167d 0x6ac3da870d03c2 0x3e0c08585053a))) (q (q (w 0x344a008c0c11921 0x248a255c3891222 0x82222dc45d08b6 0xab633882ad1b0a) (w 0x8fe11b823f0b61 0x31a222ec5490af5 0x7c41108c1708ea 0x127462a8935195a)) (q (w 0x15ee34a866519d6 0x1f7c3ba88310b79 0x7d22d8c3830fc2 0x34b4319817904ae) (w 0x182c67047b59996 0x182c11047e18b72 0x156e306855a9223 0x31a60d5860d0e89))))) (q (q (q (q (w 0x30b25dfcbbf107d 0x144c27d4c878a3e 0x12bc4ca45138202 0x30463c58c10932b) (w 0x7f2646c0611a09 0x2ae437f4c91832a 0x1c340a089448dff 0x34946994c998cf6)) (q (w 0xa9c4d44cb19a02 0x23861c888e09353 0x952659c4030845 0x161461841c5838a) (w 0x632618c6790b8a 0x6361cb8d79127e 0x1f442f582151395 0x14d460a421591b2))) (q (q (w 0x2dfe2048b7e9973 0x2d063a987931681 0x11fe2ef890f08fd 0x2ee21f3c06107cd) (w 0x304441a490f8f92 0x19bc5f78cc09773 0x2ee65dc8c7097df 0x3046376816b1285)) (q (w 0x36b2664cd311bf9 0xab41774ccd8dc6 0x18464842ad8922 0x2cd45c682d88923) (w 0x1dd41c181ab0b9a 0x1140e84b35902a 0x5be28f816e83a3 0xd745bd893914e5)))) (q (q (q (w 0x1d2459d49398526 0x20fa59dc1a50eea 0x18744554b7b869a 0x16aa5c6c5c50c92) (w 0x12746ce445f88be 0x33561ae883e9923 0x10ca4f6c43f13d9 0x1c82259c4b31446)) (q (w 0x1c8635482a30716 0xdea511c8090269 0x1c9405e80d506fe 0x5c0c487390e6e) (w 0xdee28b8a16817b 0x2a1bfca3908a1 0x298451a4725976e 0x114643e84508e6f))) (q (q (w 0xd761ae893907b9 0xf7641f8cff1099 0x239a39cc6eb0cd9 0x31c47d487d818e) (w 0x27140148c40818f 0x1ae249cc3e91876 0x9446d447698ed2 0x190e1df86430c96)) (q (w 0x177412b832d07b2 0x171c32e87bb001e 0x20f43748c551096 0x8044208bd71a2a) (w 0x199449c42018d02 0x8044248b530cc6 0x21341ee8d150566 0x34c44d889408403)))))) (q (q (q (q (q (w 0xd2419b822f1072 0x17ac2f4800f1a32 0x212432e85c70bba 0x198c33281ab1272) (w 0x1a8462a86951096 0x20f415986e90cfe 0x2f5c1e882ff1082 0x1972007c2011a2a)) (q (w 0x1a54424866114ca 0x3c4288659144a 0xf2c41e82b30dd2 0x34545eb82ff1082) (w 0x2b24422400f8402 0x20fa007c6e9001e 0x2522007c00f19fe 0x3c426420185fe))) (q (q (w 0xf762a485128797 0x3f4510866715d5 0x2a07ec0e30182 0x12b449580fd018e) (w 0x6bc690824281fb 0x8e61c782390c2e 0x13f435b87610981 0x144e201841a8487)) (q (w 0x1d5a32ec2f7107d 0x11420e42a18542 0x1072028c0510eaf 0x3234304404f809e) (w 0xa4c60b849107ce 0x1274376835105fa 0xbac37f877287cf 0x1bfe6bc868d161e)))) (q (q (q (w 0x2ae41ba831d0f71 0xdd63e18de0863b 0x2eaa06ec0dd1395 0x176437f849d09a6) (w 0x182237fc3510dda 0xf3460b47b988a6 0x10145d547bb8dda 0x180c31486488f87)) (q (w 0x265c4c94939893a 0x152c23d49418c52 0x143c2bb499787fe 0x17f44cb84330a8e) (w 0xe6c04689410c8e 0xdd40b983c51af2 0x2574346800514ee 0xf9c24e87c30dda))) (q (q (w 0x8a44a08646811b 0x1bb46bc839b0776 0x1fe21ddc68d093a 0xf6a2fec283079a) (w 0x242a1edc6ed0f76 0x1bb411487b90dfe 0x17f41ed46ff86a2 0xf6e34686ed0776)) (q (w 0x66c3f8801f0e2d 0xf6c11486ff063a 0x1764346835106ea 0x1bb41f3849d0f86) (w 0x66c1dd808c8337 0x191a046c49d0f86 0x1604314843308a6 0xefc1e084df15a6))))) (q (q (q (q (w 0x1a3437682e30736 0x20e20cdc49d0f86 0xd2406e431d8692 0x1bb449c43bb8cf6) (w 0x10ca1dfc49d0f86 0x29b453585810a46 0x2f420b8c6ed02e2 0xf06376856f092e)) (q (w 0x242c2a38c9d0865 0x5c455c83d90782 0xbdc1a883bf093a 0x5c6046819b0dda) (w 0x1aca0cdc3ff1325 0xf442bf85810a8e 0x12740cd808d02e2 0x276a046c6ed0d1a))) (q (q (w 0x30442ae4171851e 0x10bc147c4970a36 0xefe04686ed085a 0x143c260801f1985) (w 0x35ca1e0c3eb0866 0xf4460943db8802 0x5ac51f8649078a 0x1bb45f184710afe)) (q (w 0xf6c1f38005093a 0x12745d583eb0782 0x15fc27685808783 0x2341df83c0878b) (w 0x10c175408d909a 0x187443c43bf808a 0x182c32043c18442 0x177440488f31246)))) (q (q (q (w 0xf4633b80dd0d26 0x2fd434584010391 0x198401b41c990f6 0x41c2d38a7306ea) (w 0xbdc554844707aa 0xd24479883f1246 0xc54404832d0696 0x1a4c1e883790726)) (q (w 0x150433b81c91462 0x5ac56e88511072 0x127437683510abe 0x20fa0e4c4571a46) (w 0xcb41eb82f7063a 0xde440588d90d7a 0x1a8433b8a310d26 0xf0665683c087a3))) (q (q (w 0x11bc1e083d110a1 0x250c2bf84fd0a62 0x127437683510392 0x30c442441c99a46) (w 0x177442583df07d2 0x365c60b8de919b2 0x1bb421981c90526 0x70429041c9893a)) (q (w 0x182410182270c52 0xd441498d97182e 0x2bc471c43d18dda 0xf5621180650012) (w 0x214441c8bf50775 0xf542048d25107e 0x177430482270452 0xf441a884af1a46)))))))) (q (q (q (q (q (q (q (w 0x143c3f18431132a 0xdc5394229893a 0xf141148c17079a 0x242c27b84f5093a) (w 0x1822114c6ed0a1e 0x18a45a283d58406 0x1bb41a882210452 0x7244ca8431093a)) (q (w 0x23cc48889228393 0x14c430d86931012 0x143c4ca890b07a2 0x19dc24e86ed0862) (w 0x712114c351115e 0xd341e686210112 0x2aa44f9800b077a 0x20fc0bc82f715de))) (q (q (w 0x22643a8a490b2e 0x2604349899d0781 0x20fc1a486bd1042 0x2a3c27e847508de) (w 0x12743768943183e 0x1a8433b8d2310b6 0x33620e2c351115e 0x365c6f48b8d0b52)) (q (w 0xd3624e86ed0526 0xf042e684011155 0x1274376834d10ea 0x1943f58220869b) (w 0xef624e840308e2 0x22a46f380891155 0xf7c1f48065008a 0xd441de841b0846)))) (q (q (q (w 0x2492022c49d0dda 0x1774485808989fa 0xa4c6cb8c1708ea 0x1a4c40587d1008a) (w 0x22bc33b86ed069a 0x10cc0e2817306a2 0x21341e581c90452 0x2b4c2194045811a)) (q (w 0x71634686031672 0x3945258ad31729 0x71402241c98d1a 0x32741474045811a) (w 0x1bb4022842d085e 0x2ccc41f4045909a 0x71617e8956811b 0x8a61c68393129d))) (q (q (w 0xa3e5718a890015 0x2c4aa80e505e5 0x1a342568b9d16e2 0x20fc17b84e3108a) (w 0x5da179c045108e 0xe745f5864b0942 0x1b44295839714e6 0xbde3718d790bf6)) (q (w 0xbdc1718a871089 0xe5c53989db003a 0x1b2c356866b0cc2 0x1143718d790bf6) (w 0xbde1cd8ab7109a 0x20f442481811b11 0xef600f800a869b 0x1abc3608a730c8d))))) (q (q (q (q (w 0xb7c26b867508ea 0x15a42468c5107fe 0x1a3437184ad0f5e 0x28942c5868d06ea) (w 0x213437182f7038a 0xf0600e884486eb 0xf021e6c01d114d 0x138c422437586ea)) (q (w 0xf9e3468b0487a3 0x14ac1f380b1020d 0x1ebc42284f116be 0xde1598027006e) (w 0xdc10485fb0d95 0x5c421940378dc6 0x19a43568a99186e 0xbcc1ba868b006e))) (q (q (w 0x23a01bc84d0dc6 0xbd409d80490942 0x37a433882550c92 0x1a2c5b7861f038e) (w 0xd343ea8134811f 0x21e433d88491096 0x1c8a0b8c2f30277 0x191c310884518f6)) (q (w 0x128400e81710bba 0xbdc0e28283011e 0x5da0b8c84d0dc6 0x5c41e083e70a56) (w 0xdc1038ccd008a 0x5c64268a2505ee 0x5c436885dd0275 0x81c1418ccd011e)))) (q (q (q (w 0xbcc0e28a25006e 0xde17b884d0dc6 0x71c01389c70aad 0x4ec047c2b30c3e) (w 0x6b40ef413b956e 0x110414f814f0bde 0x1d2438887a919be 0x60409a88151016)) (q (w 0x21e441e88491096 0xcb435a808f0276 0x213401b8ab7045e 0x1c8c1b0408f85e6) (w 0x1b8c0478b731c3a 0x213401b8ab70506 0x11943eb84c6811f 0x2b4428881b918ce))) (q (q (w 0x2adc141808f05fa 0xbcc159803706c6 0x262a01bc84d0dc6 0x1dec1ca408f8a0a) (w 0x103c5ff413b8e12 0x31241f48c5b0582 0x53e48685890d06 0x31ba0b8c57d0865)) (q (w 0x16240358c550c72 0x7162af8764835b 0x6b60d681c78752 0x11b2141c6070fdd) (w 0x16240598683159a 0x308a0d6c841035a 0xc9c5ad82af096a 0x6b442142f38b12)))))) (q (q (q (q (q (w 0xbde17f890c835b 0x6720d6c841035a 0x2cc5ff8227005a 0x80c141434d992a) (w 0x102c21983a514a2 0x243416f82e7147a 0x112c05985890d06 0x1a0c59c83f1121a)) (q (w 0x1bd216fc34d0b12 0xb7406983a515a6 0xd3417b8c55121a 0x16dc20585b905be) (w 0x127a069c5890d06 0x1fbc179820314a2 0xb7605985890b3e 0xa0c4ee820314a1))) (q (q (w 0xb7422788470dba 0xb7c0698c55154e 0x2cc2c48683069a 0x16ca069c841035a) (w 0x67401085891a12 0x2cc141cbff044e 0x1b7445342dd992a 0xfa416e42df804e)) (q (w 0x34c0598c5505be 0x211a069c841035a 0x6b406982dd903e 0x7d2069c841159a) (w 0x90a0d6c21d0446 0x1f445268d27016e 0x44005421d8302 0x12bc6744223985a)))) (q (q (q (w 0x32428f84bb02f6 0xb7e0748bb68487 0x210a173c2b311d1 0x210a179c6990dd6) (w 0xbce17982f785fe 0x20fc1798c291079 0x34fc420868305ce 0xd361a0875485e7)) (q (w 0xbce06982f31091 0xd8642e8c2910b1 0xbce1798ddf10a1 0xdd60c089710829) (w 0xe561ba84fd1429 0x1c92179c2f31099 0x267c61283c19672 0x9c42843f18a56))) (q (q (w 0x212417b88451852 0x105669f883c881f 0x20fc42680d3081e 0x792207c84105f6) (w 0x2ba41db876f0df2 0x17440c087830e86 0x314c41c442d84de 0x112e05b80b90883)) (q (w 0x113e05b80bb0881 0x1102232c0b716b9 0x21246148851067a 0x10b423287a90883) (w 0xbec41f840f0b4e 0xbdc06988490ba2 0x34fc420883d109a 0x112c129442d816e))))) (q (q (q (q (w 0x21246148851089e 0x34fc41e884d01a6 0x57417d883f081e 0x94e42082f7085a) (w 0x1d0c3b7803503c9 0x17440c084410f52 0x2d74129826f1092 0x20f442680d3016e)) (q (w 0xbec41f840f1a7e 0x20e201ac84105ee 0xfc2129c9330f46 0x214401a8253095a) (w 0x20f442482f71852 0x20fc4268d3f01a6 0x2434207884105f6 0xcbc1be8454806b))) (q (q (w 0x23643874253853e 0xfc62ef867d0fa2 0x211a207c66f123d 0x302201ac2f3006a) (w 0x2b2461e803b0c76 0xb7401a403b806a 0xbce1ea864485bb 0x33f419f8a691059)) (q (w 0x212442282f70302 0x25b461243d5907a 0x18742058556885b 0x19bc61b896c8817) (w 0x2432063c0c7185a 0x2102220c84105ee 0x112e422803b8076 0x35b450d80c70015)))) (q (q (q (w 0x24244dc88371072 0x25c43888783104e 0x1a0c34d8301107a 0x21443d3883b067e) (w 0x20fc2208c550db6 0x210401a82dd05ce 0x19bc6f183d4818f 0x34c26084bd09fa)) (q (w 0xad405b803b05ba 0x1b6c428833f018e 0x20f414b844118aa 0xd4341869b0602) (w 0xee173883f1082 0x286c05a84f916d5 0xfac00584b101c2 0x2dc14d80590076))) (q (q (w 0xde406382b519be 0x1e9c19f88051076 0x2144424883d052e 0x20fc34d83010896) (w 0x157c069868305ce 0x315436d884105ba 0x27e201ac441006a 0x177c33e87d111b2)) (q (w 0x98405080bc8077 0x2863ba8269075e 0x10842ab83570845 0xed42b389c8816b) (w 0x20d4416878b11b2 0x19fc01a838318e2 0x2484183883f067e 0x4205ec1d30d22))))))) (q (q (q (q (q (q (w 0x2c94005855112d6 0x20e416f840b085a 0x27444e1883b0346 0x12b435083830066) (w 0x19fc19f80bd108a 0x74c3488921006a 0x214205ec307107e 0x314a05ec0bd1c46)) (q (w 0x2e439340c7848e 0x34e03a89e1002e 0x34c298864d1259 0x33c01e88f319e2) (w 0x32d449d8b970f02 0xb7c06388391266 0x12b414e80331076 0x34e01a8383108a))) (q (q (w 0xb54305837715e9 0xb7c06785571076 0x31c5db86510822 0xe0c069833d1072) (w 0x1a0c0138845095a 0x1d9401a883f053a 0x2484184855f017a 0x2f618381d30d22)) (q (w 0x206c0d188f30fc1 0x34e35089c913a6 0xecc08c80a1056d 0xa743c58711076a) (w 0x161c2f28d3a8143 0x197c58c86bb125e 0x34c0508827106a 0xa742d384a70cde)))) (q (q (q (w 0xe0c13e86a10cfe 0x133464f40a1867e 0x206c2c187750ffe 0x272406985b5104e) (w 0x28425d84fd0a3e 0x2dc350867f053a 0x20fc19f838304fa 0x258462b8bd08143)) (q (w 0x28442284ad148a 0xcfc1c1827d016e 0x1a5436e884d10a2 0x20fc05e8847103e) (w 0x1a0c3488921060e 0x28648681d3006a 0x33c36c8377193d 0xe0c26b84dd0a62))) (q (q (w 0x33c0d184e0817b 0x7a2069cc9f0fda 0x2904591424788c6 0x1a0c598884685bb) (w 0x20e41a1876c85cf 0x2124614883f0486 0x207c426826f006a 0xc2a121c0a1107a)) (q (w 0x2144121890d029e 0x210c01a82cf1bbe 0x90e17388470142 0x17b2173c29d1ad1) (w 0x1f9c0ff825908aa 0x110c231875103d2 0x2f3c49786d509d6 0xb9c41388351392))))) (q (q (q (q (w 0x19fc19f829d0d42 0x160c4798b8883d3 0x36459f875f0ca6 0x12e425d83df016e) (w 0xb9e0c08035053a 0x13f428488850975 0x28aa184c845095a 0x208405b87d30ec2)) (q (w 0x19f43508b230ed2 0x210a1abc1810bbe 0x13f417340ff81fe 0x212429885d106ae) (w 0xb3c6538b2d095a 0x2144050883d006a 0x20fc12183cb01fe 0xd5e421890d060a))) (q (q (w 0xb9c2ca84fd05b9 0x182c035866f0b06 0x1ff410e882d19fa 0x14d433f85d10bbe) (w 0xfa41418c4880d7 0xd5c422806b1092 0x2434182883f052e 0xf2c31580ff10a2)) (q (w 0x90c050883d1086 0x3fe2578ad880d7 0x1ac31586b5038d 0x16441f841c78486) (w 0xa0e46c85df16b2 0x32435c84fd02f5 0x20b441c84a111b2 0x31c418589c3106e)))) (q (q (q (w 0x24341c186a11772 0x1ac41e82430752 0x21140508035059e 0x5ee33e81c7109a) (w 0x3fc0d18de70865 0x32441d8a0b1382 0x20fc41c81610eea 0x7a44e18837106a)) (q (w 0xe0c3508bb918e2 0x1ac41e82430b4e 0xa5e42680a1006a 0xcb407980c90245) (w 0x20041da8c2b0536 0x20e441d814b01b6 0x1e2c1c186a11386 0x36e63888350eea))) (q (q (w 0x18746f381eb0c89 0x12844e08b7f0866 0xd4167837b121a 0xa145a641238192) (w 0x213409183530c3e 0x270c41c8bb9106e 0x7a441f80db0d42 0xa5c2d3883d0706)) (q (w 0x284121806b0bba 0x163433e817b006a 0x53a06dc1c7108a 0xe0c0f4883f0d6a) (w 0x20f40e380db1092 0x1ac05080350b4e 0x48e5408a9281b7 0x53e03583830069)))))) (q (q (q (q (q (w 0x1ac1d481c50485 0x11fc6c1417b8d6a 0x31920e2c5df0ba2 0x33c01a82cf081e) (w 0x78c22381a505b2 0x169c35086d50126 0x20f40a7862b006a 0x1e0447988d50142)) (q (w 0x19f43c188d9167a 0x130c0bd830900d6 0x23420d2c24301b6 0x314432881eb05e6) (w 0x10cc30e840b092a 0x20dc0648c5701fe 0x6944e187291072 0x20f434d84ad0d42))) (q (q (w 0xd405082cf0d06 0x36c03582430d6a 0x19f42c6817b029e 0x169c0f4883c834b) (w 0x53c0d2883f0c56 0xd4050806b02f6 0xc4c2fa8432834b 0x2fec30f82090552)) (q (w 0x16246028a79107e 0x169c41e884903d2 0x90c01a80a10d06 0x53c31580db00d6) (w 0x17fa06dc1a502f6 0x53e06d88510b12 0x189c6ca84af1961 0x301405086db0862)))) (q (q (q (w 0x31543628c950486 0x21441f48bff0c02 0x1d5c5d3417b81b6 0x188c238846b023e) (w 0x53c1f4817b0866 0x16246028c550db6 0xb3c341884910a2 0xd406d80a10486)) (q (w 0x1654240817c823f 0x332c32686530c6e 0x1fec4c6892d1692 0x184c30888f30fa2) (w 0x25ec3c087830f0e 0x53e1c1826f076e 0x14c429a8b2d1089 0x2742e88933029e))) (q (q (w 0xb3c41e830b109a 0x28403583a90486 0x1a6c08f858d006a 0x36c42886830d56) (w 0x10245408420806b 0x10c02680b480d7 0x32c5448cf88143 0x140c4a740b595fe)) (q (w 0x200c5378b2281b7 0x13fc35e411f8d42 0x5ee6ad89d6829f 0x47a0bec29114e9) (w 0x18342e1860f075a 0xc1c41f41a58d42 0xfa465f8c0e838f 0x2f3c35e85dd09fa))))) (q (q (q (q (w 0x1a8451a882d11b2 0x224c32a88890cfe 0x3664566883f1122 0x2c620f4c907006a) (w 0x2b34444888f0686 0x224437b8d0c83d7 0x7ac40d88f31aa2 0x14c442881e9120e)) (q (w 0x2b3444941eb806a 0x23d458c41eb83d6 0x261c142cd510487 0x217c42e8687177a) (w 0x7ac42b886110b2 0x241c298803503d2 0x4dc42541e990a2 0xaa0f5c83f006a))) (q (q (w 0xfa407a869b19d2 0x227427e88ff132a 0x20b446c8b190d7a 0x227c42c8d510692) (w 0xd441f867f03d6 0x3d642886a1120e 0x23643ee8459023d 0x20b441783ad1816)) (q (w 0x35442e185850bbe 0x227c42c889d0c1a 0x69442241eb8d42 0x20b446c88491072) (w 0x1a84496882f0fba 0x2b1458c88b6834b 0x24b441688d9034a 0x3d46cc8ca303d6)))) (q (q (q (w 0x241c29880350d42 0xae207ac1e910a2 0xa7412289c90226 0x21320d2c3430cfe) (w 0x6145a040f581ea 0xeb46058b4b1842 0x1f4430685df183a 0x236435083290cfe)) (q (w 0x210a0f4cd51105a 0x170c0f441eb920e 0x3074655874a83d3 0xe0c33e85df15e6) (w 0xa5e6a8882d0fa2 0x24c434d856d1789 0x24ba173c83f060e 0x2af2179c33f0486))) (q (q (w 0xe0c13e88b7016e 0xb9c19f82f3026e 0x2144298803503d6 0x3d669f884d01ea) (w 0x7ae6078afd102d 0x1a5433086650a3a 0x3d607a827d8dba 0x5d46cb854f0c51)) (q (w 0x2f8c49a806303e2 0x250c0908b2f06da 0x199428e84bb0d9a 0xd469a86950cc2) (w 0x486373893114e2 0x9241018609182d 0x26640f88cc28493 0x18a20f8c49d0c92))))))))) (q (q (q (q (q (q (q (q (w 0x1743f581f10492 0x19945f1846f19d6 0x48434a8ac90af6 0xf2c373803514e2) (w 0x1ed207ac0f50c56 0xa5c265853b17be 0x2a740d1867d0b0a 0x1f6c2e1860f075a)) (q (w 0x20c43fd882d0fa2 0xc1c350860d19c2 0x21044228137107e 0x2b3450f83f5036a) (w 0x3d401a884b1092 0x1a6c09b8e1e8243 0x4846cc88ff107e 0xd4425862b0d6a))) (q (q (w 0x10f424b828a8243 0x48442886dd0a3a 0x486483884301ea 0x147c42882451071) (w 0x387c2bb883f0a3a 0x29c424e8931029a 0x210c42686e71c32 0x3d648380f50242)) (q (w 0x26b2090c137111d 0x33a421241f18706 0x32ca124c3e9132a 0x234a145c43319d2) (w 0x170c306867d0b0a 0x224c448888f137e 0xb9e0ab856a852f 0x12641f2802b1b89)))) (q (q (q (w 0x10941ef8b4a8057 0x302c416847d0fa2 0x177c35085c31aa2 0x178c0c18a5a85e7) (w 0x14ac616430784d2 0xea434889208613 0x14545bc84ba8627 0xd6c41f43578d5a)) (q (w 0xc16182883e86b7 0x2f7422e88830865 0x1a721d7c16b06db 0x66a1eac6eb0626) (w 0x10bc6ab419b8d0a 0xfc62e18b1687cb 0x20fa1f2c51507c9 0x2cb443c440b959e))) (q (q (w 0x249c41f440f995e 0x10b607184d88823 0x8362f1820d0b29 0x20243ba88f30b79) (w 0x20fa217c383102a 0x32441f42198432 0x10f633f870a8193 0x20fa220ca03107d)) (q (w 0x199434d42ab8556 0x354447a89b88897 0x11564fd883e889f 0x270c0ae865713c1) (w 0x20fa22cc67f067a 0x65c41f436586ca 0x62e0c5883e832f 0x20fa158c2b30561))))) (q (q (q (q (w 0xb2441f42c5858a 0xb1e163883e8593 0x20fa17dc2fb107d 0xb2c41f435986b2) (w 0xb36166883e8597 0x20fa066c2b30199 0xafc41f40c38186 0x32e065883e857f)) (q (w 0x20fa160c2c1107d 0x64441f43038606 0x119647c883e8323 0x20fa17cc2f9107d) (w 0xaa441f42a7854e 0x64e0c9883e8553 0x672185c2b30615 0xacc0d0419d8566))) (q (q (w 0xda61b4883e8343 0x20fa236c9f3107d 0x1c1441f447f9402 0xd4e1a9883e892b) (w 0x20fa24bc9f7107d 0x27f441f44a794fa 0x138654d883e899b 0x20fa278cafb107d)) (q (w 0x2b6c41f44f595da 0x1446594883e89f3 0x20fa290c8fd107d 0x2eec41f452392aa) (w 0x15be519883e8a9f 0x20fa2bbcaaf107d 0x2e8c41f457b963a 0x161e4ad883e8b03)))) (q (q (q (w 0x20fa2c8c2b31981 0x1c5c41f45a9973a 0x16de692883e8b6b 0x20fa2deccd3107d) (w 0x300c41f45d992ca 0x17be44d883e8bc7 0x20fa05fc0bf107d 0x175c41f45db8bb6)) (q (w 0x17d649e883e8baf 0x20fa2fecc5b107d 0x26c41f45ff9782 0x180e15986588137) (w 0x9a1fec3fd107d 0xacc3eb40278566 0x27604e883e8c0f 0xdba304cae3107d))) (q (q (w 0x2aec41f436f8566 0x18464a9883e8c1f 0x20fa0ccc199107d 0xc8441f402f805e) (w 0x17de15985f68643 0x20fa30dc2b3165d 0x2cc41f4117822e 0x187e636883e8167)) (q (w 0x2fba313c9a9107d 0xd7441f46298566 0xa3e147883e86bb 0x20fa159c2b31515) (w 0x2be441f40b5816a 0x161430688b28c73 0x150c29e82288c8f 0x20244798a628453)))))) (q (q (q (q (q (w 0x353a324c8110ff6 0x18cc6a48315164e 0x202c46c80dd09ce 0x248c44088110ff6) (w 0x1a4c6ac880911e6 0x4218ac6a10cee 0xeec492883909fa 0x324c42485df0cfa)) (q (w 0x213400487cb10a2 0x1822325cc9312ee 0x19f44bb864b0112 0x324c424884d0bbe) (w 0x22600487cb10a2 0x20f43068bb30d71 0x12ec07a884b09fa 0x1a84044884f006a))) (q (q (w 0x21342ef867d0962 0x1f2c4288c931092 0x10f43c140898012 0x19bc61d464b95d2) (w 0x109402385230642 0xd32023c60f0836 0x30b447343218666 0x19460d58a12869b)) (q (w 0x3224258861b0779 0x2122124cc0f0492 0x2dc40fc46559916 0x32740e441f9895a) (w 0x12b461241f983f2 0x7c444f46598016 0x242c2bc86ed029a 0x34bc4488547093a)))) (q (q (q (w 0x3f443641f183f2 0x23bc1dd83911626 0x177c09a88150eea 0x230c0f88985117e) (w 0x32f42db8357019e 0x22dc25684b3148e 0x151c5f688c11916 0x7c60fc8d2f1122)) (q (w 0x36842c985431995 0x195c32d82a3131e 0x1dd43e888f305aa 0x4d440a880b1012) (w 0x22dc33c8985117e 0x136406789350722 0x3214694840710da 0x12e425d83df16f2))) (q (q (w 0x2fb446081f10cc2 0x13a469785471122 0x7c60fc8c8b095a 0x2a40058d290845) (w 0x152c1ff86970976 0x122e25684df0916 0x33ac24581f10865 0x309430341f1895a)) (q (w 0x10ca2dbca210917 0x309430384df16f2 0x197e64e84ad0cc2 0x321429884ad0b6e) (w 0x2e022dbcc850a46 0x5d40058683880e 0x127448585790dda 0x18242d485b70a62))))) (q (q (q (q (w 0x1de43d984e48d2f 0x18342e185b10c8e 0x232466383f089cb 0xe4427288a30926) (w 0x225446288710a86 0x33c261855f1176 0x14c4005840709b2 0x26243cc864689cb)) (q (w 0x1a4c2f088090e9a 0x150c29e86999862 0x21cc2ef8c308d67 0x18345c146bb8d66) (w 0x28bc35d886b117a 0x26142618493109a 0x76464144938b4e 0x18341c8842f0d26))) (q (q (w 0x2614435889d1172 0x1a6442641d98b4e 0x1aee33c85430a7a 0x21a4437860d085d) (w 0x124c0ec81350d76 0x101c26c80cf0986 0x169c4c285310016 0x14f433c869883b3)) (q (w 0x223c44988670a86 0x2fb4272898503b2 0x12e430483df0d2e 0x322c25684c30b52) (w 0x14c40f885a703f2 0x2a407741d98b6e 0x76430d865f1442 0x7660fc85310b6e)))) (q (q (q (w 0x12cc0778ad3150d 0x137c07c84328927 0x1a0c0ba40f9880e 0x127448585790dda) (w 0x1396179885082eb 0x13944358bcd1179 0xa5c44b44e5945e 0x21342d3898509ca)) (q (w 0x232433e82f2852f 0xf7c23e82971176 0x317c3678423109a 0x4160828205063e) (w 0x5d408284fb0515 0x101c07c84d50086 0x1a1461284b90016 0x322c25684930cc2))) (q (q (w 0x76464e81f103f2 0x151c32f8cbc820b 0x182405484df0866 0x19620bacc9d0012) (w 0x4160ba8105190a 0xe4447788d51445 0x38ac42488411076 0x3e406785a7109e)) (q (w 0x8643428c85193a 0x322c0fc81f1020a 0x4140608c2d0016 0x3e4259800a81f3) (w 0x12b40828c2d0182 0x3e625684bb193a 0x1a8447789cf0d79 0x20ec41c83910692))))))) (q (q (q (q (q (q (w 0x213c42088510cf6 0xa8c350878c820b 0x10cc0cd884e82eb 0x76607c851b0a1e) (w 0x7c6715874710a1 0x1cfc49a8465065a 0x33c071810503b2 0x66c2a584ad148a)) (q (w 0x31dc27e851f172a 0x143c21984df0152 0x3e428e851b0392 0x6ac546883a820b) (w 0x414207883d10a2 0x7642a580cf01c6 0x146c287843309be 0x72442080f90a3a))) (q (q (w 0x291442580f90a36 0x3e428d850f0866 0x261449240e3895a 0x22dc45f867d0bbe) (w 0xfc2082c8c31182 0x223c449889705ba 0x2a407180888393 0x146c287843309be)) (q (w 0x83442a408981f2 0x1f4c3fd8647115a 0x2084411898911e6 0x2c8c33e83ad1036) (w 0x1a8430685850b86 0x22ec1f48a5e81c7 0x225446288c901c6 0xef2071c4570986)))) (q (q (q (w 0x30ec0ecc41d1a52 0x7620fcc4ad07d2 0x2e0c43541d9896e 0x177c426420d917a) (w 0x1acc48142979862 0xa5c43988c70722 0x26140e48a2f041a 0xf7c0fc84c301c6)) (q (w 0x182c08284ad097a 0x2c6428049132e 0x7e40ec84bd07d6 0x291425486630d1a) (w 0x2e540cd84df0a96 0x13f4256843319d2 0x3e428d850f0a3a 0x323c07740e38112))) (q (q (w 0x137c071849d0112 0x12b4254868d07fe 0x76447d800a81df 0x3bc64283ff095a) (w 0x38c24e808901f2 0x143c28d84330a96 0x140c2a2408981f2 0x38e3a388811462)) (q (w 0xd0c071850b0e8d 0x2c0d684a681c7 0x38407383a1027a 0x70417c85db0136) (w 0x23341128d3081df 0x6c5cd40f98d42 0x2364526803b1642 0x74428403b8bbe))))) (q (q (q (q (w 0x4f61278b4e820b 0x43a0cdc6670591 0x2e5a0d6c5390722 0x6720e4c29d067a) (w 0x167425e8029044e 0x76633186651b9a 0x17b20fcc3830ab5 0x19fc35e8bcf0886)) (q (w 0x54c3e2420d867e 0xb760ea8424852f 0x358a121c2430e5d 0xbce3b887450fbe) (w 0xc7e1c187ed0c1a 0xef60d583830e89 0x18342428271146d 0xbcc39542718b96))) (q (q (w 0x5ac1fe42f38356 0xff6224852e82d7 0x103e1a485090879 0x2bda115c5010455) (w 0xf444234465891e 0x210a249c84f07a3 0xd240078d3f1ba2 0x214442788390cfe)) (q (w 0x127442288470c56 0x19430384d907a2 0x13b428a8c3b003e 0x12842468433095e) (w 0x108420d8449093a 0x2102007c4fd07d2 0x214441c8077053a 0x211427680cd03ae)))) (q (q (q (w 0x5e42f9852f0052 0x37342ce8ab51876 0x157c1f486630cca 0x124430382ac80ef) (w 0xfa46c382fd1af2 0x1f0463942ad8526 0xd2405b82ad1082 0x1a4299856a855b)) (q (w 0x1c243ad82770122 0x8cc10883170ea6 0xee422c89a70236 0x21ec15688431266) (w 0x202c4a686930b9a 0x103c3b387830f8e 0x13f431583491096 0x5c2034c0b70cf6))) (q (q (w 0x24665783e918f6 0x101441c806910a2 0x138c03b884518ee 0x14741e64069801e) (w 0x46e034884680ef 0x1920b8c6ed1921 0x18a40b98c3b003e 0xfa45f181710afe)) (q (w 0x19637687eb093a 0x18400f86291875 0xde408e417187d2 0x56c12f83b500ce) (w 0x21ec0318837158e 0x10f4349894d0f06 0x194421821f0ece 0xf6c23784730692)))))) (q (q (q (q (q (w 0x214441c80b708ae 0x324c05580a90866 0x265428d81710016 0xfa403b811b0fd6) (w 0x1a433d800f09fa 0x19e044884680cb 0x213a032c06900ca 0x10942d2863d1592)) (q (w 0x31dc1f4801f0052 0x1a45f2884e80d3 0xac0ce406998ee 0x213c6e2869b01f6) (w 0xff46e284250042 0x1a427684d10a5e 0xfa404484050122 0x213a015c065001e))) (q (q (w 0x76434a406580ca 0x1a61f480f50dce 0x281c2f986db0c81 0x104c20b847100d2) (w 0xac032803508ce 0x14ba007c3e9001e 0x19bc02e8ab50fd6 0x17dc61d84c70566)) (q (w 0xfa400780050c36 0x12c471780cc800b 0x1425c84c10cde 0x31f4219400587d2) (w 0x16440058ab500ba 0x2074008866f095e 0x3e00283e90972 0x1644005848d083d)))) (q (q (q (w 0xae1f484b10866 0x196219848d0a25 0x19401588e71875 0x1400785290a2e) (w 0x5c416e402b87d2 0x1400785170056 0x183c005400587d2 0x21da007c3e9000a)) (q (w 0x1482015c0650932 0x3a032c5fd0cde 0x1403283e90056 0x31744ca8492801f) (w 0x183c032800b0cc6 0xfa400284b909da 0x1692034c00f095e 0x1a5434d863d0582))) (q (q (w 0x2c43b866300d2 0x12bc61d860f00ca 0x1a61f48005001e 0x124c2038d290841) (w 0x1674160863d0d3a 0x13b443b8069138a 0x12bc0058c3b0972 0x183c032800f132a)) (q (w 0x1912002c3e9000a 0xf0c321400f8c42 0x1a60608c9280cb 0x192a03bc05b08c9) (w 0x19741754091867e 0x30c00540a98332 0x11a055cc770b52 0x3ee1f4899519d2))))) (q (q (q (q (w 0x2c4208dc49d15bd 0x19ec63a411d8a72 0x5ce28f863882e3 0x28e56083890145) (w 0x9a415b82170c65 0x10409c41d98676 0x4e61c38d7e8083 0x1c2432987991165)) (q (w 0x23ba108cb690daa 0x1b3a10bc763007a 0x87e34f865317e6 0x1834179839104c9) (w 0xf2c2ff884b0b96 0x213c01a80f5107a 0x1b942af8845003a 0x1c32742338112))) (q (q (w 0x1e043268dfe84bf 0x9a668e8a5c84cb 0x25da156c951166d 0x34c2159c9910166) (w 0x35446ac8d41070e 0x2024479860d0e5e 0x1a8440588d913ca 0x7140b2884685bb)) (q (w 0x16f4012883d0256 0x20e427e80c90596 0x2c8c6d1832d0642 0x21242ef8b19143a) (w 0x20ec16e884b0166 0x236447987fb1582 0x1a4c40588091022 0xa9c421862b0566)))) (q (q (q (w 0x313c0f240258cee 0x2d1c2cd80f90756 0x20543a4878b0d6e 0x23cc40588d90fa2) (w 0xccc33b86931012 0x23b20e2c3210f2a 0x1ec42f480f90756 0x5e441e873d038a)) (q (w 0xccc16585bd0e9e 0x1e2c15382cf065a 0x202447988150e92 0x1a4c40588d903c6) (w 0x14320e2c6a10cee 0x1e844f5842909c6 0x17a41be8d5f1a62 0x7143a380dd03ba))) (q (q (w 0x78c2d381090192 0x2cc424880b11b2 0x1a4c40488f30d42 0x10ca0e2c8430cee) (w 0x5a4159c23d0512 0x148c52a88370946 0x26c02c8457107a 0xde46af88470ea2)) (q (w 0x77428485030a16 0x71441c83430e8e 0x1e2c2d3884d054e 0x202c46c81e3102a) (w 0x20ec35080b31092 0x1a4c40488f31582 0x20e202cc8430cee 0xedc1a1814d0236)))))))) (q (q (q (q (q (q (w 0x2c9c4f488470a62 0x1641c38cb9182a 0x2054404878b11e6 0x1a8433b88430d26) (w 0x184421d4059909a 0x289c0518257065a 0x20ec6c7883702aa 0x2fd417c81c101de)) (q (w 0x213442180b300b2 0x9641d580f880b3 0x202c46c88150f16 0x26e199880911e6) (w 0x313c0d383210f29 0x27b404d81e503be 0x16f40bc883d0b2e 0xd0c41c80c90596))) (q (q (w 0x1d2435082a7065a 0x202c46c87d1102a 0x28e64b82b28137 0x211c41c849d0192) (w 0x248c6fe808f0a06 0xecc0a6837d1a62 0x27a4560883b0772 0x3be27e86a11086)) (q (w 0x5845848a910015 0x5a466740f99436 0x142428188471bfa 0x1a8425080f91072) (w 0x2d5c66440f989fa 0x716350815b0a06 0x153c00583a31b3d 0x17640e288391436)))) (q (q (q (w 0x20dc136883d05f2 0x17a4077825701f2 0x26c0f880dd13d2 0x8544798ac11076) (w 0x205440588090f16 0x212471585850d26 0x19dc1538843000a 0x213442588510d42)) (q (w 0x2144012885100b2 0x147154025803a 0x176c2ec82ac80b3 0x2cc5fa809b85f2) (w 0x26a077c2a700b2 0x16a460c409b854e 0x14545ca8a4a81f3 0xa3c62b83eb0016))) (q (q (w 0x12b415382cb1456 0x7162918025108a 0x162c0efc3f31671 0x1b0c219867518a2) (w 0x28ac25d8c570a2a 0x148c0e284ad0d1a 0x9442280f9054e 0x3e6012884517e2)) (q (w 0x18344c488f311b9 0x7463b8844838b 0x7c4406884e83e3 0x74645884483e3) (w 0x310c36f884f0a56 0x211210acd790c02 0x213c303801d18a2 0x10cc2d1880d0052))))) (q (q (q (q (w 0x19ac3568527096e 0x1b2c36886610cd2 0x76c30340298c02 0x15a45ca8c5109ae) (w 0x31ec1f48c8b0afa 0x74422868d095a 0x85401486df109e 0x2adc6bc819903e2)) (q (w 0x7c51540298736 0x11a41f5841d03b7 0x2e5462884d71672 0x1a3429385150ad2) (w 0x7c600e8845095a 0x2f2c42581a3021d 0x12e4612800b187a 0x21140f884ad16e2))) (q (q (w 0x21340f8c539003a 0xf0c36f86e3109e 0x20ec1a8884706f2 0x8560148849073a) (w 0xd4442381f1006d 0x31441f2843283e3 0x12b463d82e30c56 0x21140f880370d1a)) (q (w 0x854406884f003a 0x20ec1bc80291092 0x28844224029873a 0x2fd451885310a82) (w 0xbf417182e5109e 0xe7441d837905fe 0x1120f8c02910a2 0x2244228541140a)))) (q (q (q (w 0x21241ce883b06f2 0x10ea10ac02910a2 0x96671581c11796 0x2f2c00580610319) (w 0x137453d884a831b 0x6340d182e90382 0x1a34256825916e2 0xe5c49f84e3108a)) (q (w 0x20bc3ee81f11092 0x8544238539119a 0x21441bc839d1076 0x2fd4518418d8052) (w 0x8544238539031a 0xe7441d8379109e 0x636336802910a2 0x28c20f8c4e3109d))) (q (q (w 0x7c442386ed12ee 0x105210ac851109e 0x212c42682598d4e 0x150410a80350dd2) (w 0x8564248851059e 0x211c426853904b1 0xd437586e91096 0x2245ec884684b3)) (q (w 0x9644278e2b108a 0x21440c68379042a 0xb3c1ce883b0052 0x18ec20d426d9092) (w 0x101437782e91936 0x9b4044891f187a 0x85442284ad04b2 0xb3c1bc8849031a)))))) (q (q (q (q (q (w 0xa4428839d1076 0xe4683883c831b 0x20bc4c08005109a 0xd44278539119a) (w 0x28840ef8bd4842b 0x150442284ad148a 0xe46548a310a62 0xe601a884f0d16)) (q (w 0x211c01c862b0089 0xe601a884f042a 0x1442689911341 0xe44258739109e) (w 0x20ec0148851031a 0x77e1bc839b073a 0x20dc62584851615 0x1a444c886ef02fa))) (q (q (w 0x14e446688310ff6 0x21343068851108e 0xbf40c7807d1096 0x5b44a48b1a80fb) (w 0xbfc683884e82db 0x9c441b828102da 0x20e4426807d107a 0x233441789810b7e)) (q (w 0x212c42888470a72 0x16fc41c834f000a 0xe40ef88470a72 0xe6c1bc818d0332) (w 0xe7441d8d79072e 0x312014c02910a2 0xb1c34684ad0a62 0x16406488451462)))) (q (q (q (w 0xcfc41c82a7004a 0xde435e832d0686 0x1a8401488430cee 0x169c02c4039909a) (w 0x211410c884680b3 0xccc41c8025011e 0x1f64218343067e 0x38c13b8d6b0049)) (q (w 0x120c0a8815b0232 0x336c5b685630eba 0x20ac06e83b30886 0x185401c84eb00fa) (w 0x23644408617044a 0x2054405878b0e22 0x169c02c8a310d26 0xa4421867706f2))) (q (q (w 0x20f201cc84d0d42 0x8ec04d851105c2 0x111c42280c9164e 0x1d2447980251072) (w 0xcb41a183330682 0x118c40a88090c5a 0x28c4440869303ba 0x1a8442186770d22)) (q (w 0x3bc422407d9096 0xa5441b409b804a 0xad424e80950c8a 0x120c3d58bf5090e) (w 0x1d342c6858f108e 0x17742218b6d0ac2 0x1b5c5e789c90d46 0x1e1c47988d90e3a))))) (q (q (q (w 0x18641d987810f06 0x19dc0ff82350482 0x182c19f884d0d42 0x163c5fe8848812b) (w 0xc62062c1790bba 0x2f3c48288270216 0xa7c1188171018a 0x245a071c33f0cee)) (q (w 0x2f3c4e4820d0b1e 0x20b43c588d9076a 0x118c3f486d7106a 0x19dc07184470eaa) (w 0x18bc19f884b0d42 0x159408d884681c7 0x53447986d70a62 0x3145e789051036))) (q (q (w 0x3be19f86a10cee 0x29a41da85670a19 0x1b5c41a882d0f16 0x109c21484630f7e) (w 0x3bc11884470eaa 0x1a8433b80e31072 0x25419f884b109a 0x1c542cc40e38c5e)) (w 0x84c410883d0fa6 0x42e1d9822504c6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6287759921559154487902266057605124),(2,1974501),(7,8892393607403165581487),(8,14765236371),(9,10773348923201055662093),(14,16979533911),(18,864791741889962036),(19,139103723774005),(20,12953575607),(21,132505782485127),(22,14429757573),(23,59243416400315122732539956),(25,436884902009806879),(26,2040039),(27,1139516820878729328),(28,7047480463616455344231),(29,4649875534353193502930478685753496272143450141),(31,886458763716739102561779728391),(32,21460573363691889757585447),(34,1013416031312355440),(35,125908041629748),(39,936856484767137927),(40,114362363994247),(41,1153060609606402205),(44,132499272179815),(50,8892393619496854085817),(51,1761376),(52,15369216147),(53,1108012517094359175),(54,12819341489),(57,11363716799951167463444),(58,287231407963689860433635999773),(59,113812608000135),(60,8523224525002509697087),(62,475424288054064410407937556542),(63,370272078236985594391291418254612587675654),(65,67103315912816914783772817),(68,1843415),(70,106115154288692),(71,37783027504065619404734508),(72,309519165370242854677112946708),(73,1720442134375030846),(74,51177813438535061091260899432367300655),(76,126113435359428612),(77,8892195435269893988404),(78,1139542662422175796),(80,1040451373978804359),(81,8302025739447267745940),(83,11806208975238309601309),(84,8449478081103512387636),(85,125908510883892),(86,74357276821027540949966995),(89,127008962437172),(90,120958628175924),(94,609131486839735665730242666549),(95,81922609283100),(97,10000425012),(98,127000908734501),(99,139102650605702),(100,10537312308),(101,10000310324),(102,702643465285042229),(105,767592648014341266775235551285),(106,1396163717401862163),(108,11363649242107862130708),(109,309513120224685489812387758109),(110,4612231017761222754364),(111,1072164277162103378765041541161),(113,20771641883033472731938428850574630956),(119,40047678998389989939152462522901504037),(120,963857191810539654),(122,16711950505),(124,1139516271122915380),(125,15369773108),(126,122060220391581),(127,14698127508),(129,8080642276071874658451),(130,8322490455),(133,239474170673135609193935277949419439106322340189151268),(135,4169428086951623770150),(136,309519165702383328294594666525),(139,1031425481684066356),(142,210013230948383),(143,114852565058370487449927709),(144,564555668651120852798290796597),(145,1108012517094457479),(148,9445872513888331210805),(151,51509349549918677013035279974718914564),(154,206716307046501),(155,4612194981814492127285),(156,1720437186371264559),(157,19345137664825822487609374),(158,1080990919531618510),(159,8855477612801408032937),(160,2250741493063529701382),(161,554661822473859659052858130574),(162,8191075032088595030158),(165,86867928686625),(167,114852565098911131708907580),(181,8892344059559383654452),(183,1013431975908974737),(185,123709152272436),(186,7748189984737403486445896762490911),(189,51509653803394799106256667446553673734),(197,95119098552372),(200,92919806599220),(201,125905424130100),(203,95118829854772),(205,1112490274037334068),(206,774711505958502453),(208,1026915284114505781),(210,114859316620724867921518621),(212,17531453724441157293981700),(214,34155954888309350722748447),(217,1720435537305329726),(218,136904097587398),(219,49187399129987718660769329979488239625),(226,15237519568823499866150),(227,136901614182452),(228,19647332212729982784610326),(229,123709488029855),(232,1035927981531652233),(234,16175022289),(235,122060220588179),(236,61150735075500300195430143892107182125),(237,118210654445701),(238,309521583959927514208957612092),(241,114852565098911131977130029),(244,37783101291044113333280821),(245,9445872513900076564690),(248,16643792983),(252,4169428086949677555753),(256,16711688375),(264,63477898173746084743678832717932642348),(267,1396149973036736519),(268,123709487816756),(269,1153054011194450085),(270,1032479775680835256239520129065),(271,7221164283057729681927172636057668),(272,77380550699847784177729740),(273,14765236358),(274,940931148534693700615275003949),(276,427883750270271519),(277,29319882571365127322697757),(280,11363757363134139375652),(281,139103321989175),(284,1052357243690878499665100554287),(286,15101173908),(287,13208337187766832455727),(289,4612194981816908103740),(290,4611978782643293782045),(291,33854018585813375246762030),(292,1031448024491196469),(295,1080995317578129614),(297,3726535069304258691113),(301,108202919607636518030991401),(303,100066162565253),(306,1445719808124919863),(308,4501514517374651056198),(318,139104932987105),(321,126035977494082992298827836),(322,4612194981816908365884),(324,1013430326641557663),(325,1013429776617111687),(326,13208377720165559099433),(327,120957353115700),(331,37782510945682611237019677),(332,123160269340830),(336,126035018222850515277357075),(338,1396163716931960851),(339,12282388532),(340,12550823988),(341,12013690932),(344,837769598262722613),(346,1387141674136010772),(350,14130714927699797540944),(351,103916265185332),(352,101715899752500),(353,15237519568273610039358),(354,846777896962129972),(355,846777896961998900),(356,828760198978109492),(357,846774597487591476),(358,846777896022474804),(361,1697908740726382630),(366,933444572833193273475675643969),(367,1040449725516734599),(371,106389051217826614903824401),(373,855785096552431766),(379,136901614297152),(380,101717107875892),(381,136901614297140),(385,106115288604724),(386,136902151184436),(387,287236245327359959558202499117),(388,16979828869),(389,864792845495894069),(390,127008761110663),(392,7563885733583007129735),(393,136902151184424),(394,4612231016112089563240),(398,85770296074293),(399,34155991790787105210671142),(400,1842040971433844782),(401,549703412597448901392638066830),(402,138555311210687),(403,1040455773166428295),(404,14020088513050473570349),(422,120956816367750),(423,106115557081245),(424,139103321989303),(425,103915527053364),(426,8302025738897511932049),(427,1139532766213980294),(428,106115557072948),(429,106115556941876),(430,77380587593311189632024628),(431,4612194981816908087334),(432,564558692109422070631152033820),(434,103915459944500),(435,111225787599531549271654441),(436,139100905775156),(437,11437373169107428777991),(438,140752589160607),(439,5111711971772292256281481385705525),(440,1441205211434975263),(441,1135012671898640540),(442,126038633730647414276530217),(443,3137847),(445,8080520668986331078804),(447,115758484614792717451845673),(448,93695551342177160307925014),(450,1441187618040832017),(458,126035128849273409461723177),(460,106115691282591),(463,13208364209916567396422),(464,105015642783903),(466,9335160511064878801074),(470,36876296250373398803701807),(471,140752589430943),(472,279805582186631672750512930848),(477,4612231013362907389981),(478,36876296250373396387782697),(479,855785096552194183),(480,8523364151434700537988),(482,1153045214363517088),(485,16711688304),(490,136904298733608),(494,9224385467181551575197),(499,139102650818719),(504,13134644792563942072388),(517,846777896961876020),(518,999917328669073543),(520,101709120962600),(522,16710549544),(524,120960306020489),(533,15053106167432971141196),(534,999917328065093779),(535,1697917537020731414),(538,4464580491880165728294),(539,16980574295),(544,1121500773102043188),(546,126034501605920164077404172),(547,33854018585804027250196524),(549,16711835832),(551,37783101291041914310008861),(552,3991974965117418987556907012616739429971992582),(554,1121499673590276148),(557,210015110176847),(558,1153045214363123871),(559,108202919607636519910367311),(560,11363649245956488470569),(563,1035945575193837702),(566,846777897297674292),(575,1121499673590530100),(577,3542193746400837730332),(581,8117513234125992140853),(586,74355727132364972410175540),(587,1121496923536261172),(591,138003139313814),(594,8855446084306689687696),(597,4501428928088258117663),(610,35063018219430295808540720),(613,108202919607636519708975187),(614,828760199582089268),(615,11363649242107862032389),(620,122060220711062),(621,131957436178623),(624,9076626847213594787892),(627,13909394532861196697679),(631,8523364137141049639047),(632,139102315061300),(633,74357203016031898994720918),(634,968361341596360756),(636,633901773785977887723682725940),(652,1139540462795194525),(656,14093951028),(657,10000318516),(662,1139543210634780829),(665,222657614962764),(667,1720442134777831503),(679,828760199649271860),(682,250081419315593285390900969476),(683,130857387475110),(692,16980353230),(695,9445602261633114185780),(699,1121500773101920308),(701,120960708747316),(702,16980336836),(704,136903627366452),(707,9445872513898734166068),(715,107598678058758090038738980),(724,14429495348),(727,139102315061269),(728,1616852743728062486),(729,9298240002969432588484),(730,828762947757178932),(733,4464580473187998277652),(747,1031427681043161140),(753,1112492474402897972),(759,106115287662644),(760,37480722248663321169739820),(762,1112492474402766900),(764,114362498039942),(769,139095066730549),(771,702644564997996597),(772,14765154356),(775,13154541620),(776,103366442246196),(783,74356059173768746019110964),(786,127008022913183),(787,7932928714642998607924),(790,113945870729688861471391797),(791,93394131796240165501386805),(796,120960373202996),(803,886463599752063460756744224846),(804,13909408043659810168880),(808,309516143055693821953406476320),(810,14765711460),(839,37782437136186119910039598),(849,14020088509750731038780),(850,14020088509751603241019),(851,4612194981816908365865),(853,139104933036273),(856,9298289548613520146631),(863,28715308972093318854197292),(868,11363757328498919055401),(880,13758783636),(893,216055242866692),(894,218254266122244),(896,213858904293420),(897,222652312633348),(899,968374535534575763),(900,216057927548972),(902,11363716799950899028004),(904,3547445),(905,37783101291044110716018729),(908,36574286156376082949251094),(909,3318031),(911,3547409),(912,1878034033922203674),(918,1139531116677685405),(919,1720443784716410942),(920,3547423),(922,633883637574033570398586331237),(923,115465624150917801633890374),(924,136904298733751),(926,3252519),(927,122060220711091),(931,563016480854868028),(932,3547433),(933,4612194981816908103728),(935,217707194990636),(936,222657145061452),(937,222105241501740),(938,224854020571180),(945,1396149973036736550),(949,89464348029142593159110694),(953,74356059178275094559817878),(954,3547447),(955,15532708012996233412658),(958,111225344864159682825822285),(959,436884901539864605),(964,1607818055877165076),(965,3547457),(968,3252549),(969,3318085),(971,3252551),(973,36574286156368385428193288),(974,3318087),(975,37783101318059662709833774),(978,36574286156377732552196128),(979,563003284097769503),(983,1139543211641413806),(987,36574286156377731746758687),(988,1135037413527888044),(990,13221642374),(996,3514721),(998,1134992872366907445),(1000,3416421),(1001,3449189),(1004,33249260523574189116170278),(1006,3449191),(1007,3481959),(1010,762601591975086493424551100422),(1014,1396151622304178214),(1017,139104932864188),(1021,3481969),(1022,4612194980714644938793),(1023,15237560107816880586802),(1027,139104932864148),(1030,139104932602039),(1031,562997785868541983),(1036,37783101291024319976538153),(1042,1035953266741813289),(1044,1441187618040913952),(1045,36574286156377732686512160),(1083,13960249479),(1086,10537312390),(1087,63170543534478172661202992),(1088,563016481257619518),(1091,1085491219013312672),(1110,210014103363639),(1112,4169428084750654242847),(1113,886463599641382996314285588558),(1114,9150310206077084893214),(1125,299616552193046385068060434461),(1126,210015110283326),(1127,37783101282031965806452767),(1129,2353039321721917269672125079879748),(1130,3383607),(1131,1720443783642275871),(1132,3416445),(1133,74357719596914759867752614),(1135,123160269267102),(1136,14094708639879320035350),(1137,1153054011261837361),(1138,123710025072799),(1141,16846127252),(1143,1396149973036736534),(1144,34155954825241363753639967),(1145,3383679),(1147,1108003719121903763),(1151,1135042911891398881),(1152,176478999003198),(1153,36574286196931572561330238),(1154,309521886338974364513270726688),(1159,15828247720897538654240),(1161,609134207402548785087855706262),(1162,7932847631706153353351),(1163,11363613213309903577117),(1164,101709120978984),(1165,1017869596650553384),(1166,15237519568273140015145),(1167,127008023134358),(1168,101712879157288),(1169,210015110414430),(1170,4612231017761222754396),(1172,14765670605),(1173,122060220391559),(1174,1720442134173589559),(1175,1720443783441031223),(1177,85768417058849),(1178,132506252263560),(1179,4612077867332318527519),(1185,1153054010859290784),(1186,11363739315200122454036),(1187,279807698323500495343442247728),(1188,16711614647),(1189,1720437186975457367),(1191,3320765255823988736044),(1196,118210855846020),(1199,166648580784930822),(1200,14765711508),(1201,9076653869361651695763),(1203,1720437186975481918),(1204,139102315061396),(1206,14832746653),(1207,13758939272),(1208,3416373),(1209,1108003719927292039),(1210,125908846616723),(1211,131956697145449),(1212,34155954856761063452778527),(1214,279804976653788186213557207060),(1215,127007485730952),(1216,3449209),(1217,8855464076159304409142),(1220,3383655),(1222,210013231210558),(1223,210013029646387),(1224,131956831363177),(1226,15369773275),(1229,14094352912690812010558),(1231,16979828883),(1233,37783101291024319976439840),(1234,563016481458937918),(1237,8892199939422498898056),(1239,945894393376387046459726028838),(1241,309521886338902304169849552916),(1242,11806353092076122857501),(1243,35061247115800046077214740),(1244,1711436584387518493),(1245,4612122897831168360479),(1246,549700692219197856098387468438),(1247,8855464076159572877366),(1248,13758603412),(1249,37783433390982034291671069),(1252,1711436585662906428),(1253,1711436585998581820),(1254,138555311251631),(1257,309520072064607569498224345126),(1258,136901613240372),(1259,1396151622304153638),(1260,37783211921949166198325279),(1263,14161658060),(1265,37783433354935644281241632),(1267,9445602261634255151261),(1268,14094753691269427855407),(1270,14020088513050675093573),(1271,74355948497810652302508182),(1272,11474383777786751598630),(1274,4169428083101386858537),(1279,1860038327513047062),(1283,1135030266232430748),(1284,13154099221),(1286,11437445226701668032534),(1287,14093623317),(1288,125909249327237),(1292,1126035161940942995),(1293,100615985537171),(1294,13909408048058460839965),(1295,4612194981816908169281),(1296,135254830145686),(1298,1139543212245393596),(1300,114362363977861),(1302,9298240002969432629444),(1304,563016480854884414),(1306,1720442135448969310),(1307,34156213156235533949059120),(1308,3137895),(1309,105565935476894),(1313,13171538285660035973180),(1314,1040455223410835663),(1316,13134545706772720951337),(1317,118210789040275),(1319,74356280539203979342659716),(1321,4095641104608263618604),(1322,11806479192864413949969),(1323,4612194981816907989030),(1324,1720443782971187231),(1325,287236245327382478658266857508),(1326,1612350795918647366),(1331,16174915720),(1332,15385147558008749203492),(1336,136905372737720),(1343,1040455773166649551),(1345,228706606759998),(1346,127008962699430),(1354,1108005919286091926),(1355,1153045214563803169),(1359,279805582186631672750512873504),(1360,1022594089789610313059901694046),(1361,13208413748962578186278),(1362,131951059410985),(1365,1108009767241400443),(1366,31133566403653505653219348),(1368,1040457421293019302),(1369,139103322128532),(1374,125909182161044),(1375,1085494518889906311),(1376,1720443782971269151),(1377,9297978754048064987190),(1378,9298194926832661831741),(1380,17181909207),(1381,16711868600),(1382,16711606441),(1386,8449613206687204286623),(1387,114360417583239),(1390,106113677393950),(1392,1139540462862303411),(1394,408555275982403930960687833136),(1395,178128199131140),(1396,11806425149670160670752),(1401,34155954888307702126534694),(1402,1720435537305067551),(1406,16980263117),(1408,1004420928229703839),(1409,122609976574111),(1411,139104932602040),(1414,28412155107919584207036438),(1418,115758115495227372037423126),(1420,1711436585461653564),(1423,14020088509750529458235),(1424,14020088509750529450013),(1425,1711436585461653596),(1427,210014908588079),(1429,33852284393686771224117264),(1430,15503966423),(1434,933473892936810283072366239785),(1436,118209782145156),(1437,130870057143776410199203876),(1441,107598678076773038438522948),(1443,107598678058756989990314020),(1447,130857387729111),(1448,13208337187768912502791),(1450,14020088513049668231213),(1451,1441220604597854240),(1453,108312969494662),(1455,15503909014),(1456,67405252188283597323616392),(1457,122060220710935),(1458,118207567093831),(1459,118203875909655),(1461,9298167939327006572692),(1464,118211594346631),(1466,4501428928088392564768),(1467,945814603091556729632995000364),(1469,106115557081140),(1470,968386083359547524),(1472,132504439890055),(1474,37783433336941040001228877),(1475,13208332683068297371689),(1477,127008023117960),(1479,1135039062862299284),(1480,74357129229057802106028178),(1481,1108018014988132518),(1482,119861197504711),(1484,881448370804924729788667142221),(1487,15237519568823499931710),(1488,1108003719927685279),(1490,114362498031749),(1492,122609439654024),(1493,13960265861),(1494,1720435537305149471),(1495,1139536614437609680),(1496,15532901661179784798246),(1497,943345372953688209717109497897),(1498,13208765033582005379170),(1503,16711606324),(1505,1139547611432755384),(1507,131957436063921),(1508,36574286156377732552253472),(1509,968375087236694163),(1511,14020088513050138124341),(1513,15101305038),(1517,106389051217826614702506001),(1520,1139547611433017528),(1523,1819515276245696551),(1524,945894393376387046459726118959),(1526,136904097628375),(1531,7010591510958125006983),(1532,111225344855152483302244369),(1536,135254360244374),(1539,17181909175),(1541,36876406948852789460844624),(1542,14765711556),(1549,118210789040263),(1554,14765670533),(1555,1396151622304153622),(1556,4612194980714980483113),(1558,14765236357),(1559,11806353092075787296797),(1561,1013431976714281105),(1562,14020088509750529499165),(1563,1108018014988288207),(1564,130857387704535),(1566,127008023027895),(1567,228706539700328),(1570,34155954888307702462160927),(1571,1139548160517439645),(1572,15504023716),(1573,15839568036),(1574,113945870693639722681868329),(1575,178125984538633),(1576,1108003719927685270),(1579,14094540948),(1580,115461750888668854173417566),(1584,11806353092075787255839),(1585,136904097587335),(1588,36876406930837838443765801),(1589,13909408048054568132653),(1593,11363757332347545362452),(1595,15369691284),(1596,1860109246013038614),(1597,16980304077),(1599,16577765540),(1600,138003609215111),(1603,15100780677),(1605,15369732311),(1611,1013430876330262687),(1612,762607636235218156049880293382),(1615,1396151622304178198),(1616,1135039063399170237),(1618,1396198901773951026),(1620,131952670613609),(1622,15369633990),(1627,1004416529646256264),(1629,9076622340864584368191),(1633,132506252247176),(1634,7932955736241568268438),(1635,1607853794032148542),(1637,34156176249234388490338350),(1640,309521584107501446456527814685),(1642,139101174472756),(1646,3320765255824324354092),(1648,1720442135247331383),(1649,7261830578286269596025549368918022),(1652,15101280465),(1653,15101214925),(1656,136904097587350),(1662,1720443784515035223),(1667,1693422187489140777),(1675,139104932782273),(1678,1616859344019447902),(1679,13208413752811003355174),(1681,132506252222621),(1685,37783396443449041405517855),(1687,127008694296791),(1688,3505273228957730586668),(1690,139104932995287),(1691,7010591510957521100935),(1696,210014103412795),(1698,89464347858003058472853512),(1699,11806425149670295044137),(1700,14020088509751603486811),(1704,1720443784716410974),(1705,11806425149670295044141),(1706,11806479219254303899693),(1708,933444573054567718107344601165),(1711,222105711403052),(1713,13208422760010325221414),(1715,13208337187768711503919),(1728,59847953106111429574983815),(1729,111225344855152482161532969),(1732,107598678076772488547999780),(1736,107599010140684363212816420),(1737,7121262956101197283358),(1744,1720442135448633391),(1749,1783460090746355756),(1753,1013432526336262303),(1756,58337681405931764137042065),(1757,115465993126336620609208367),(1759,139104932995256),(1761,139104932864184),(1763,127006881923183),(1766,135805055565988),(1768,309520072249196622269337010231),(1771,1616854395545960510),(1772,111225344864159682556985361),(1773,11806425167262682431505),(1774,14093821435703147896863),(1779,132506654990502),(1780,1153054011261837488),(1784,114362363207689),(1786,9445872513898667016349),(1789,3468280652822214918176),(1798,34155954856764911877791785),(1806,1153054009650970799),(1810,626470203840285498540880658589),(1813,126459139006569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8c22184630905 0x236453486d7179e 0x42c3c0878311e6 0x20e428f84c107be) (w 0x182c19f86a10cee 0x91c36b410b908e 0x276447985030a16 0x19dc05381510f02)) (q (w 0x42a053c33f0d42 0xadc15a865b016e 0x1e9c053883901de 0x38c10583a11076) (w 0xcfc4258677012a 0x213403e809b0c5e 0xe41bc80291086 0x13dc18d8126812b))) (q (q (w 0x11d41288433074e 0x128c038816f0c8a 0x55451d883706de 0x1c60a68843025a) (w 0x1c441d849d0145 0x245c42380b71072 0x31427e8567056a 0x272412b814d0bba)) (q (w 0x23641d983b5179e 0x1b5441a882d0f16 0x26c19f862f012a 0x213401c884b00fa) (w 0x210c33b86b506f2 0x32a201cc6a10052 0x1c64bb8991027e 0x8644a78505108d)))) (q (q (q (w 0x2c8c41c86a51a92 0x2114424811f0bbe 0x236401280b31aaa 0x202c316884b0f16) (w 0x118c3068613102a 0x1c451888810d26 0x19dc1bc80390c56 0x1af201cc0291086)) (q (w 0x9840204071941e 0x2562eb883c80fb 0x213441b8aa51bb1 0x29fc1278c388137) (w 0x22e045847a8147 0x29e11983511115 0x3c2059c2bd0da9 0x15dc220800b01c2))) (q (q (w 0x38e58a86d6818b 0x20f2077c1d50839 0xd6c166410b83fa 0x46e33882c68233) (w 0xd7208fc1931079 0x129420e41278dc6 0x165a09fc4d311be 0x28e412d416d8fa2)) (q (w 0x5be30685cb1aa2 0x337206fc98901bd 0x1c463941718a7e 0x1c633f897111b2) (w 0x3d607a87fd1079 0xae28a84b70055 0x2e520bec9ab1079 0x101c2568c7b06ae))))) (q (q (q (q (w 0x63e2318446831b 0x64e32b898f19c2 0x2620ccc1b70f35 0x26610b8017802e) (w 0x6de41c81511075 0x214a0a5c14b108d 0x211a0acc15d02b2 0x86442241d59266)) (q (w 0xea4096814b004a 0x39c5fb41df9076 0x12fc0cd83a316b6 0x147c064854f1436) (w 0x21120fec665054e 0x7f40ef4025804a 0x1254073828e83fb 0xa9c28f80c90592))) (q (q (w 0x211a0fec1fd03be 0x13842a7415f82be 0x52c153868d01d6 0xea401241fd83fa) (w 0x252442741fd83fa 0x920fec1fd03ff 0x7541d481cb8396 0x7f60ff81fd036e)) (q (w 0xea40ea81cb109d 0xb2a0e5c1fd05f6 0x2c1a989bd032e 0x524025824d017e) (w 0x331427a81090a9a 0xba0ffc0eb054e 0x114c226822d012e 0x2c219812b032e)))) (q (q (q (w 0x4041b2806f017e 0x51c041804b010a 0x331427a81090292 0x15ea017c0eb054e) (w 0x15442a984330a52 0x7fc0af8837005e 0x213c012814d0072 0x72c1d481fd05f6)) (q (w 0x9407c8850804b 0x7f417d83a9109e 0x213c0ef81b6804b 0x960fe82fb004a) (w 0x222a017cacd1079 0x1a3465d4083803a 0x25e2a9840c810b 0xc4205fc15f106d))) (q (q (w 0x19fc11840f982c2 0x4ae0b483548203 0x2e3a0a3c00511fd 0x19f40f1415f800a) (w 0x72e153861e832f 0x2b20efc6170759 0x1a0418340ad815e 0x78e35089e8815f)) (q (w 0x26ba0fec64d043d 0x5fc09741ff9ac6 0x5fe2e18646825f 0x20f2105c21d0729) (w 0x62c41e420d850e 0x84e13d883c8317 0x20f210ac2911079 0xc0441e42178526)))))) (q (q (q (q (q (w 0x87617e883c8433 0x20f210fc3031079 0x79c41e422d852a 0x8c613f883c83cf) (w 0x20f2031c0631079 0x64441e405d80ba 0x8d617c883c8323 0x20f20dcc1b91079)) (q (w 0x6f441e41bb8376 0x70e0e1883c837b 0x20f20e0c1c11079 0x18441e4195832a) (w 0x7b60f6883c80c3 0x20f20f7c1ef1079 0x71c41e41bf837e 0x7d60fa883c838f))) (q (q (w 0x20f20f9c1f31079 0x7dc41e41fb83f6 0x7360e981cc83ef 0x67a0e7c1d3039d) (w 0x74c0ce419f83a6 0x9060e9830e833b 0xa620e9c1d30615 0x19f401d413f827e)) (q (w 0x1684113819c8077 0x185c5f4419d8b3a 0xd3a113c8f31312 0xbac1e982478372) (w 0x93610e80eb073a 0x64a128c1c70d35 0xb5416c82a30476 0x1a841c18ce1032e)))) (q (q (q (w 0x8b40e081f68327 0x7bc5e5800a845b 0x14c451041ef8042 0x98610e817c84b3) (w 0x98e35683631be9 0x31ca136c0351095 0x2dc41a64271867e 0x9ee256852b12d2)) (q (w 0x96208cc0c90231 0x177c1054259819e 0x194c5da84d884ff 0x240c36a80cf0a62) (w 0x20543ba839111de 0x1a4c40488f31312 0x354a140c60d0cf6 0xd4442042878676))) (q (q (w 0x11ac09185f88523 0x1a245a78589049e 0x25b46164123880a 0xcfc1ca8c3e849f) (w 0x341a149c5d30cf2 0x9fe2e9827f1016 0xa5620481c30aad 0x4d405b82831015)) (q (w 0x65450842838b76 0x10c60041958b12 0x198c5164043880e 0xa661f4869b008e) (w 0x14c426e83f502dd 0x12b43428c6301d2 0xa8e189869a853f 0x23cc4b38b65173d))))) (q (q (q (q (w 0x2cd429882d2855b 0x23cc0c942b38356 0x202c404877511b2 0x306c0054193902a) (w 0xb424b42b5949e 0x375c52e402d8196 0x300467883f50a62 0x86434d42bd8d0a)) (q (w 0x9a44ef8aaa85c3 0x50c1fa840305b6 0x58407c80811b02 0x23cc1968c588103) (w 0x50e3a1874106ea 0x76a0b0c66f0339 0x92c0e740238046 0xabc0728bcb05de))) (q (q (w 0x92e08f85b483b7 0x1daa16dc5d30ed5 0xb8e12e83670476 0xb9600d80191289) (w 0x2ac2039c33700e5 0x1b40fa42e98382 0x6ac18f406d85da 0x58425c42eb8b96)) (q (w 0x359c35f416187d2 0x294c36a839f1246 0x1652179c6a10b0a 0xbe633f85eb0306) (w 0x19fc1a385eb1486 0x78402b8b2a85fb 0x326405c81a90ed6 0x36459d8345066a)))) (q (q (q (w 0x133c3a484610302 0x72a02bc29d0e22 0x6a61ac8b7b0372 0x37e40a80df1011) (w 0x6e602e81bf04c1 0x72e15780cd0dc1 0x1572180c45d1b65 0xf14110830108ea)) (q (w 0x189a180c8870afe 0xc0e11a81bf01da 0x2142183c0251081 0x9cc6ec42918522) (w 0xc3e10a8db88617 0x18c187824703f5 0xbd210ac21d042a 0x70c0fb424781c2))) (q (q (w 0x941378cd08623 0x210442888431072 0xe0442143178baa 0x9457443199096) (w 0x20543c58c4d0682 0xc7e19b8b1e8637 0xcee59c89630015 0x21a21a9cc7b10a1)) (q (w 0x5660ac885902a6 0x112420c834d0c0d 0x108420d80a100c2 0x2861f1840516be) (w 0x20ea1a6c4e90865 0x84c0ab877301d6 0xc3c1e98837041a 0x2464420868d0052))))))) (q (q (q (q (q (q (w 0x263a0abc843029a 0xb82042c29b010a 0x34d4427429b8d1a 0x8141038e24861f) (w 0x11a421983a50562 0xa6c203858b0846 0x440218c7b1916 0x1a1401a8bed018e)) (q (w 0x4627e884f061e 0x3094581818d16f9 0x218c3bf887118f6 0x63600884fd095a) (w 0x2b6219858b0159 0x3346288c7b1916 0x26da102c4ad0c0e 0x81e19e89b504ca))) (q (q (w 0x12b44b08c250409 0x634132c0350d0a 0x20b2008c4fd0022 0x2a0c6c92d00e2) (w 0x215c43380c112e6 0x634158c4ad0d0a 0x2584612802f0a62 0x1a8419f84ad17da)) (q (w 0x213c27e85090f4e 0xc3e1d089ee831b 0x46008818d10a1 0x6360c087891491) (w 0x1e9c41d855315a9 0x2dc425818d1092 0x2fb4606896107be 0x13f44278035067e)))) (q (q (q (w 0x9b4427418d8022 0x13f405b896086ab 0xd6614e8aac86af 0xbac4588b710561) (w 0x224a158c4ad04de 0x322c5b888b906b2 0x309443e83df0562 0x4242568c0d12c2)) (q (w 0xfa445e42b189fa 0x1f34606815d12fa 0xac427e88c710ca 0xd6427e826486b3) (w 0x63400883570562 0x2142008c355109e 0x63442780111a6a 0x240ed401180ce))) (q (q (w 0x20620c6c685006a 0x76e426883b0712 0x314464583e30159 0x25846128607019a) (w 0x1a1401a84ad181a 0x99624584ba815b 0x18ac158c3cb1085 0x210a1acc01106af)) (q (w 0x2ca1aec0111a2e 0xc4c5e140b38c1a 0xfc4645889c8627 0xf7c51a882d0fa2) (w 0x1a845f68c0d0a62 0x13f445288a1113e 0x1952008c0350022 0x212c428884d0d4e))))) (q (q (q (q (w 0x14c41ac835d006a 0x1a1415184fd17da 0x461ac835d0022 0x12e46128c3d0409) (w 0x81634684ad12c2 0x932008c011109d 0x11dc5b0424d82c6 0x3ce079813286b3)) (q (w 0x4ce11983511129 0x251a1aec4fd17d9 0x16942d085dd0b06 0x2eac21283f50042) (w 0x14e44bc402187da 0x834109830e86cb 0x874346824d01d6 0xcdc1a3874e849b))) (q (q (w 0x10c41ff80ee861f 0x3be127806107d6 0x2dc45d0824f0015 0x93e256868d1436) (w 0xa1b3c29d01b1 0xe14e80b90176 0x6c43ba871104e2 0x27244e98151104e)) (q (w 0xa7419e8383048a 0xe641eb41518cfe 0x35c06886fc86df 0x35e0e181fa81a3) (w 0x379c3ba8ca509e5 0x26ec46b81a3106a 0xdd61c884050d12 0x279c0b1820d06dd)))) (q (q (q (w 0xe0604b800a86df 0xfd406785b114b9 0x1a141c180bd057a 0x210205ec60d095a) (w 0xc4c4214137826e 0xa8c37a42bd8d0a 0xaf4151c6851592 0x11a40da42bd8112)) (q (w 0x15f42b48baf172a 0x12b457e83e91916 0x213c05e88490627 0x31c2b480ac817b) (w 0x12b434289731742 0xaf405e8354815b 0x2f642782a3109e 0x3114087832f00f9))) (q (q (w 0x14e41c480331162 0x2b44478867015e 0xa6c448860d0626 0x213c14d888d006a) (w 0x213c15e80bd0546 0x74a03ec84d0112 0x2f634d86950dbe 0x235448e82591419)) (q (w 0x1a1405e8850818f 0x2f603e82cf109e 0x206c43e89b91071 0x1a1463b80c7053e) (w 0xd9441d87131092 0x213442780351096 0x74a05ec0bd00fa 0x1a1456586950dd6)))))) (q (q (q (q (q (w 0x1f442780bd108e 0xbfc56540bd859e 0x213c05e88431082 0x1a5418986f4817b) (w 0x31e1d4855f0d0a 0x20ec61480ad10a1 0x31c13688b11092 0x213c03e884d04de)) (q (w 0x1b74423407d817a 0x1bd2056c6850d2a 0x1a1434a80ad0112 0x213c05e807d0752) (w 0x7d40e8810a80fb 0x27340e78cc4815b 0x3340e58a19064a 0x10cc5b58a67003e))) (q (q (w 0x2e841278cf1152a 0x142c58d3501d6 0x1a6c0e98b71006a 0x12b431583cb0d0a) (w 0x1c340d88016817b 0x54413889d3193e 0x2f41708841053a 0xd442586850986)) (q (w 0x1af441387110eea 0x157c350833f0cfe 0x34d442887a71076 0x19c31583cb1086) (w 0x46427807d0022 0x5e21f843911a5 0x1a841fb853f04d1 0x5e221801680fb)))) (q (q (q (w 0x2f62c481c10b71 0x1bb424e80050601 0x321c50d800a818f 0xdbc109834e8217) (w 0x2f9c36c415193ce 0xf435488f30e06 0x1e040c281830172 0x81c6fd81c916ea)) (q (w 0x57419e8c2f00ea 0xf63408383053a 0x1a846e8856716e9 0x2f1c0fd4075867e) (w 0x4cc45141858846 0x56c12241339192 0xadc0a082ba82b7 0x72600888448283))) (q (q (w 0x1a54330866503d5 0xe0c4808c2e8397 0x180c46141d18c1a 0x210a0f5c84f006a) (w 0x213c490869d0dbe 0x193468e41d183a2 0x4bc264814104b6 0xe2c16b836b054a)) (q (w 0x38344f8875f071e 0x172c14e860d123a 0x744428412f8356 0x72429a81eb025e) (w 0x210a097c84d1082 0x213c0e8c851101a 0x12040ec894e83d7 0xdf432b864d07ee))))) (q (q (q (q (w 0x252c51a87370c6a 0x212c2e583b10c1a 0x25c43fd85350272 0x1e0c3c3898911e6) (w 0xd41378ae90f02 0x7ac426802f067a 0x5740e84139909e 0x724427812f0272)) (q (w 0x9b429a844e825f 0x210209cc84f109a 0x4e409741d1848a 0x4be42388390392) (w 0x4e62a08d930e69 0x26244798d310e6d 0x278c3c085e70bca 0xdf4350826f15d2))) (q (q (w 0x21420e4c819070e 0x4bc0ecc84f04fa 0x81e1ea884283d7 0x51c34a4245909e) (w 0x1bac3898849028f 0x9b435a88431082 0x916426884f048a 0x91442787391085)) (q (w 0x212a122c1eb025e 0x7ac4278035026e 0x213c017884d048a 0x57c0a2800a826f) (w 0x146c43b802108e6 0x106c2b6857317a6 0x51c0ed824919d2 0x9bc35a899507d2)))) (q (q (q (w 0xd24424860d0b96 0x4bc427826d1852 0x8609b81eb048a 0x11cc00f81450199) (w 0x32b4212815f0866 0x33a42b685730a36 0x26541f481470492 0x86010884c803f)) (q (w 0x336119835110ad 0xf54389814710b9 0xd442f873910ae 0x213c06688650dd6) (w 0x6dc1fa81c8819b 0xfa400f8ce90836 0x1ad4008885b132a 0x3341b08859067e))) (q (q (w 0x4dc2e581eb025e 0xd4010885f10c2 0x1dc219401f909e 0x1b7c0e540218afa) (w 0x213c00f88510a56 0x123c21940cd9086 0x12e43378a2c825f 0x6ca09bc3e9084a)) (q (w 0xa741c18c2706ee 0x297442441458c1a 0x846c083e907ea 0x275c41b81a301f2) (w 0x1e2c3ba87dd1bb6 0x6cc0678835105e 0x23c41c181451076 0x174420829d0c1a)))))))) (q (q (q (q (q (q (q (w 0x9b4295802f0446 0x211c427801f108a 0x3e642880cd0022 0x26a0a2cc2d02c1) (w 0x1f4455087f70102 0x313c02a8a490f9e 0x1d3c0a1879103ca 0x68c0d385dd0bc2)) (q (w 0x94c05787d914b6 0x1a1c07386810302 0x172c30688411092 0x211c0a2858b0446) (w 0x14ac175826f0022 0x20ec4278035003e 0x211c13785351162 0x211406680f906aa))) (q (q (w 0x76442688510022 0x18402e800a80ab 0x119c201896c8103 0x1a404081370842) (w 0x211a034c03507d2 0x2be00888450a6a 0x9b442481e91081 0x15435a8069005e)) (q (w 0x2bc008884f003e 0x1a1c17b869a815f 0x132450640cd9082 0x172c0d5816f13e2) (w 0x213c29a80cd04da 0x444238055108a 0x1dc05f40cd815e 0x57c05b887d0122)))) (q (q (q (w 0x51427e896d0a52 0x30a435a884907d2 0x15400f80af019a 0x1ce44204077909a) (w 0x51442487131086 0x213c02a826d040e 0x24600f80770a3e 0x4401780690241)) (q (w 0x3d442586b5003e 0x154048833f00ee 0x2122034c84f006a 0xcfc07a8069028a) (w 0x147c42780550122 0x7e426801f00ee 0x7da02ac1d314e1 0x80c11881bb0342))) (q (q (w 0x267c02980810016 0x2142029c0050612 0x1c32034c88d1b86 0x1de14e82b912be) (w 0x24641d87a710a1 0x20e2057c0051091 0x1a5401e866100a6 0xf6427801f0db6)) (q (w 0x1aac34e868703a5 0x18ac1e588510db6 0x26da029c84f003e 0x2acc4a180b7029a) (w 0x213c373851d0252 0x1c454140bf803e 0x88419f86a10c16 0x199467580bf10a2))))) (q (q (q (q (w 0x127434083830cc2 0x210c0578695000a 0x18ac1e588470dce 0x152038c84f003e) (w 0x213c00f862b0796 0x2fe603884080ab 0x3364278357003d 0xf41c1807510a1)) (q (w 0x14d405784150d02 0x213c066801f108e 0x1c201ec011108a 0x1a7410c88410abe) (w 0x213c00f803d0dce 0x362400c8ae6807b 0x26cc41087d31492 0x357c04787931392))) (q (q (w 0x20b467e88cd06fa 0x16142e3839505fa 0x19fc350833f0302 0x7c29a8053015e) (w 0x33401e8011108a 0x4642780351096 0x211c3738c0700a9 0xf400f884f0022)) (q (w 0x13fc27387508023 0x2c8c2ef87530a0a 0x202c46c86a1066e 0xf634580bc803f) (w 0x14e12e8d451b41 0x19ec0398a09063d 0x236440a87110022 0x29c44c40559016)))) (q (q (q (w 0x16ac02085ac80e3 0x1c603888ae80eb 0x23e148823310a1 0x7bc193867109dd) (w 0x85c10e826103ea 0x17ac4e540a78382 0x225a05ec011068e 0x26438640838106)) (q (w 0xe0c64f81a504e2 0x26619f80110cf6 0x2ddc4a7856316ad 0x336350853709fe) (w 0x4207ac58505f9 0x8dc44040f989c6 0x1d2459382db0476 0x1a4c40488f3102a))) (q (q (w 0x48635080110cf6 0x18c2038c071114d 0x4433d85e11732 0x20443fd880b0fa2) (w 0x1d6c2428274826f 0x17c438486310c66 0x6544ba800a8287 0x267c1c08432828b)) (q (w 0x51e3968c7b01de 0x154c2a880a10865 0x292c09140a1965a 0x68c298899a82bf) (w 0x1dd41c187ed01a6 0x34e40488f3102a 0x4ba0b0ca190015 0x154c0a4412f8936)))))) (q (q (q (q (q (w 0x5265a7813d08f2 0x117a038c01d00e1 0x338410886d90ca6 0x18541fd416f8706) (w 0x1e7403a8ce30367 0x726384873b0ea6 0x185c0d38d630da5 0x74e282842a834f)) (q (w 0x23ac4ef83dd0865 0x76628f823d192e 0x76e4f685e91685 0x442ef85cf0775) (w 0xca41148a3483cb 0x20246ac88d911e6 0x17244d286931016 0x1a84008867b0c1a))) (q (q (w 0x5960b281d883d3 0x223a0afc40502bd 0x174c412886b0c4a 0x2334080813a83b3) (w 0x217429881810242 0x1c44075824f1442 0x76440488f3102a 0x1d420f5c68d0022)) (q (w 0x1d4c2f4898d0126 0x48410581010276 0x7ac43580938302 0x2054388880b0d42) (w 0x440ec880911e6 0x7ac049888e83d7 0x2054388880b0d42 0x440ec880911e6)))) (q (q (q (w 0x1ff4171801e8127 0x20443fd88150e92 0x202c46c83290baa 0x67200fc6a10022) (w 0x67662485891452 0x76636486570651 0x1e2c47982270199 0x3d428288151012)) (q (w 0x38ac2c287470d26 0x2bc00280a11096 0x1ad4426867b0122 0x22442380110d42) (w 0x28471586928123 0x336008867b000a 0x20e44dc88211302 0x1ffc052807683d7))) (q (q (w 0x1dd43888989007e 0x205440485850b76 0x284066884b1c56 0x210414e80af000a) (w 0x19ec0f58109049a 0x211c00886a1109a 0x29604888430112 0x29c420829d06e9)) (q (w 0xbca053c83b108e 0x23644c488f3029e 0x202c40485e9071a 0x1a4c07a80dd1462) (w 0x19ec053884b1c56 0x211c41d85390d42 0x213400280af0022 0x29404888430112))))) (q (q (q (q (w 0x1264246834c8123 0x17742f4864505e6 0x74c45986b90c16 0xc3c3aa85370f2e) (w 0x161446c898911e6 0x38ac405880903be 0x28406688411096 0x2114350867b049a)) (q (w 0x20e419b83470022 0xcfc42182170692 0x1c1a052c005015e 0x2d4403d80c101e6) (w 0x8540e4800b106e 0xe4c39889890372 0x2024420815706f2 0x1a4c6958a31102a))) (q (q (w 0x29c4258e2b0b0a 0x1405788430cf6 0x211c41d853901de 0x211c0528011108a) (w 0xcfc19b8347065a 0x213404883491072 0x2f2203dc8450112 0xf9c05088411c56)) (q (w 0x754008867b000a 0x51c42380331076 0x211c42880331076 0x2114426807b0112) (w 0xc0c18daa8067 0xfc38682390dfa 0x1c444c480bb0172 0x20442c285bb0eea)))) (q (q (q (w 0x212c71588151012 0x2bc00280a1019a 0xa7400888450cf6 0x21044268839025a) (w 0x21440198843006e 0x192001c01100f6 0xf646f483990bf6 0x1cb40b181510866)) (q (w 0x2114001852d06c6 0xcc42186e3042e 0xe426807b10a2 0x2d7c6f4856904c9) (w 0x4742aa4065895a 0x23cc0d781b10e1a 0xb4c05d80b90e22 0x1a4c2dd88151012))) (q (q (w 0x14032884b1c56 0x14e433d8839015e 0x10ca048c0110722 0x14ac13187af1c3a) (w 0x244052c52d0dc6 0x1b8c42080031076 0xcc4218217006e 0x22442388510022)) (q (w 0xe422884d00f6 0x68c68f81b31545 0x1bf404f808103ee 0x1c243a781790f32) (w 0xfc26782390282 0x16143ba87111312 0x38ac40a88091022 0x19ec05080cd1096))))))) (q (q (q (q (q (q (w 0x212410b8011108a 0x28941a28335053a 0xdc420832d109a 0xc41c833d1086) (w 0xce008807b10a2 0x23bc26780d10e9d 0xb4c3ba8711035e 0x212c7158693102a)) (q (w 0x20ec29c839100ca 0x2104424829d0066 0x85c01b86e3144a 0xcd419e83451086) (w 0x2144008867b1072 0x213403d8089108e 0xce001832d108a 0x1ab428c863d0251))) (q (q (w 0x2564211848d0866 0xd4c077899f0102 0x292032c32d10a2 0xcc0328843042e) (w 0x213403d88510006 0x2844c84003908a 0x20844c086930067 0x44422867b1372)) (q (w 0x2a032c0030c56 0x2e542a98097085a 0x12f428a856907d6 0x16ea03dc4ad12c2) (w 0x210403d80b70066 0x194428835307ce 0x444228089108e 0x19641c80030c56)))) (q (q (q (w 0x18ac42280330021 0x15a40fe40338006 0x5fc1f084570a6e 0x1c442678585026e) (w 0x262440587d1102a 0x19ec349880911e6 0x1112048c60d0022 0x120428382e50bba)) (q (w 0x50c0c480131896 0x1e3c3cc80911092 0x8e438087090e66 0x5e4050884b0c1a) (w 0x1c444c487fb128a 0x202c40488110eea 0xa740198693102a 0xf9c03d8841016e))) (q (q (w 0x44422867b06a6 0x23c42388510006 0xcd419e83451086 0x20e4032832d0692) (w 0xce04488448027 0x212442585890145 0xc31581e503d2 0x20e4009883b095a)) (q (w 0x4bc09f4065908a 0x2e54628841d09ae 0x14542b4806107d6 0x8741028b710676) (w 0xc315868d0052 0x2144256877f1086 0xcc423806506a6 0x211441c80131076))))) (q (q (q (q (w 0x20244bb869280c3 0x23bc30388d518ee 0xe4433d80cf04be 0x19641d80111082) (w 0x2d7c42589910501 0x18ac030884100ca 0x2114009883b0006 0x24a421940138022)) (q (w 0x3f42a9855112da 0x21140098061895a 0xe444bb87188123 0x291442080cf027a) (w 0x20425a8a4b123e 0x34bc2028ce91716 0xc31580110cf6 0x27e42280911076))) (q (q (w 0x1046198385106d 0x37745cf81c50a62 0x23cc1c48d41050e 0x202429288430f16) (w 0x1a4c428808f102a 0x264430681e90502 0x211433d809f1096 0x4c001862b0022)) (q (w 0x1e2020c0911076 0x23cc5d686d91232 0x25dc30586931012 0x70455886710aae) (w 0x18ac33d88411236 0x10442385390006 0x169c00880911076 0x1d8a03cc845080a)))) (q (q (q (w 0x182c0d18af506ee 0x23e1c88b4f150a 0x23cc0d18dc715e9 0x25dc349880905a6) (w 0x101403c8391011e 0x14e4001862b0cf6 0x24441d8041108e 0x210203cc011108a)) (q (w 0x240c428839104f6 0x1e4425899103d2 0x19ec02088470a72 0xc3158011108a) (w 0xe048883b0026 0x1ef2009c2af048d 0x1060408cc3157e 0x1a2c0e080390025))) (q (q (w 0x1e653384328027 0x20dc144806312fe 0x12740e8815b029a 0x214402080131082) (w 0x2460088003004e 0x59204fcadd018d 0x210c04888390182 0x104013812d013e)) (q (w 0x24642380030986 0x1bc03181a10459 0x5540db8125106e 0x2f4c07880b1029a) (w 0xbd41c4833f16ea 0xe415788431bce 0x2104022868b0382 0x24441d8541101e)))))) (q (q (q (q (q (w 0x1402080070012 0x18ac00884c3108e 0xc01388510d42 0x1e001801109c6) (w 0xbcc039811316ad 0x26008867b0a06 0x59401880b70fc9 0x17a400488390216)) (q (w 0x78c4e48bcf1076 0x1144218ac1067e 0x236440a87110f16 0xbe440488f31312) (w 0x19ec349880b0fa2 0x4408286a10b0a 0xcfc0d280768013 0x296401f809f1086))) (q (q (w 0xa840048841053a 0x41400e862b0d42 0x1c443ba80af0b0a 0x262440588d9102a) (w 0x164349880911e6 0x4433d84c3108e 0x138c003884b0006 0x582003c0110006)) (q (w 0x6544ca830d0d62 0x1a2c2c4803d05d2 0x182c48c88da8013 0x177c06e8315067e) (w 0x19ec004884912ee 0x41401c82cf003a 0x1c42680110006 0x1d2004c1c10d16)))) (q (q (q (w 0x167402a85831ace 0x17742ef884907d2 0x1a843068329062a 0xb3c082884d134a) (w 0x262440588d91096 0x244c886931012 0x44001867b000e 0x21dc0a282488013)) (q (w 0x26542d98ce90a36 0xc00e858907d2 0xa5443e40278022 0xc5441d860b02ca) (w 0x202441c88f314b2 0x177c14186930692 0x19ec013884912ee 0x440828007109a))) (q (q (w 0x9e00488410006 0x252c6358d5902e1 0x2694350860d1aa2 0x1a4c40488f3020a) (w 0x264401ec0110cf6 0x2442080271096 0x21340088003108e 0xe00180f9000e)) (q (w 0x24745068b6704b5 0xe52003c84b0c1a 0x210c4058d23063a 0x2bc2e982930d26) (w 0x211408280030cf6 0x26423801100ce 0x265467483e90339 0x24426827f1092))))) (q (q (q (q (w 0x19c42281050006 0x8fa013c8470022 0xb7409d80531be2 0x19ec35081e9134a) (w 0x23cc4c487490baa 0x202c46c81d91012 0x265467488150e22 0x9fc42483e900aa)) (q (w 0x414004884d1a0e 0x440338003108a 0xf4013884b108e 0x21342ea80271096) (w 0xc03388450012 0xb9c13c40098022 0x1d24223819908b6 0x1c043ac88130f92))) (q (q (w 0x2f409087090e76 0x1c44080880b11b2 0x14e44918181102a 0x1a4c40488f30012) (w 0x44001867b0ba6 0x68c0728084804f 0x640f0800b01b2 0x29241f08c4f001a)) (q (w 0x17a435b8539004e 0xe541058b710126 0x1f443a484ad0526 0x244dc880911e6) (w 0x40409087550f2a 0x2f40c088150e22 0x174c349880b11b2 0x44001867b1092)))) (q (q (q (w 0x2e84219400d859e 0x58c25689c106f6 0xcb4421883b0d12 0x26446b884b016e) (w 0x210406f89450e1a 0x244dc8839001a 0x205438887750302 0x2024479880b11b2)) (q (w 0x19ec42485d30d26 0x3600888450006 0x263c41c85af0575 0x20ec1c485390efe) (w 0x19ec01b83e71086 0x6625680110012 0x25a406980571071 0x251442580b7080a))) (q (q (w 0x12b400c884101be 0x23cc40a87110302 0x19ec2e986931012 0x3442880110006) (w 0x213400288451092 0x36004801109c6 0x66006862b02bd 0x7a429880fd1075)) (q (w 0x1a8400c884b146a 0x7c424880911e6 0x202c46c89b91072 0x342ea867b0d26) (w 0x7e00880090006 0x9e46b80611075 0x26e441c801f1082 0x23cc40588d90012))))))))) (q (q (q (q (q (q (q (q (w 0x175433d86931012 0x7e0018011001a 0x15f42ac8023196d 0x2cb41f38a4b0782) (w 0x157c20284ad187a 0x8e00f88510012 0x26c2be812f0835 0x297430683df07ea)) (q (w 0x2124011884b1492 0x202c3e8862b0012 0x20443fd88091312 0x342ea867b0d26) (w 0x7c42880030022 0x4bc5d2800a8047 0x15f40108b9511ee 0x26c63d8c7707d2))) (q (q (w 0x18ac00c884b0c1a 0x19ec34988110ff6 0x8c001800d0baa 0x211400f88510d1a) (w 0x19200cc0110012 0x31ec5af896900f6 0x2144006862b095a 0x2dc00c8845003e)) (q (w 0x1a4c40a871106ce 0x4400685d50cf6 0x7e00c88410006 0x59c07483790291) (w 0x210c04d81cd0ec6 0x20ec30586230346 0x2d3c542813d01a6 0x101400f8849011e)))) (q (q (q (w 0x20543ba862b0012 0x211434988110ff6 0x4400685d50cf6 0x1c00c88410006) (w 0x1dd44c480191082 0x211434988151012 0x4400685d50cf6 0x138c00440038006)) (q (w 0x1ea001c0110006 0xda4623400798f6 0x28b402340098006 0x36001858907d2) (w 0x322c09e80c9140d 0x46001808918ee 0x2ac203805d0841 0xab200cc00307d2))) (q (q (w 0xe0c404842f019e 0x64422401f8c1a 0x8e428801d0033 0xda427886730595) (w 0x1b201bc0030192 0xa9c08f83e91b9a 0xf60018095046a 0x18341c88539146d)) (q (w 0x20dc425883b090a 0x17540918097154a 0x211c06185690042 0x322c1f480ab109a) (w 0x2bc1a9808918ee 0xfe00188510b1a 0x2ac344858900d5 0x17542e688bf07d2))))) (q (q (q (q (w 0xfc01140478006 0x21045b880aa8047 0x8c01fc003095a 0x14ac47580088047) (w 0x7401188448013 0xc128401d90a2 0x101c02184208047 0xc34283e90156)) (q (w 0x1560c682b480a7 0x14c00ec01d109d 0xc064800880af 0x71c63f869a8013) (w 0x210202cc003023e 0x212c29a89f5177e 0x1fca032c003006a 0xc4038dc3057e))) (q (q (w 0x210c1828b0680cf 0x164002884d00ca 0x740338847108a 0x76001805710a2) (w 0x15e423800301f5 0x6600c884f09c6 0x1661a1815d0ca1 0x212a032c60d0779)) (q (w 0x3442540118022 0x196c5b182d6801b 0x96c2d6853107ea 0x1dd40d5860d123a) (w 0x341c4048989102a 0x1442680470022 0x4600e86b5108a 0x17540d5860d03fd)))) (q (q (q (w 0x341c40488f31312 0x44002884d001a 0x7435a8019109e 0xaac06182c8801b) (w 0xc10f81188023 0x4600180108033 0xf2023c50900b1 0x8d41258523037e)) (q (w 0x211201ec0031082 0x360a01fc00d007e 0x3442040598f3e 0xc0648abc80cf) (w 0xefc02780a880d7 0x17bc08b800b00a2 0x183c674806b062e 0xe41f48995109a))) (q (q (w 0x16342718847015e 0xf400e86770d6a 0x340338003054e 0x12aa006c84f007e) (w 0x14c006403d8a72 0x212c032884c807f 0x18fc056404f9082 0x3241f783731942)) (q (w 0x198c0cd8dcd0b3e 0x71c01185e30d3a 0xd400e86b5023e 0x2112011c003001a) (w 0x1ad414c403f807e 0xea40114051803a 0x14e00181728047 0x15c29a89f51099)))))) (q (q (q (q (q (w 0x212c0028023007e 0x8e420800d006a 0x1ad414c83051085 0x14001800d003a) (w 0x144006401d8046 0x1a1c02a40238006 0xfe00182fb054e 0x3417d80050045)) (q (w 0xa5a002c003003a 0xe0c159400d8a12 0x8e4ac8422803b 0x14602d805f0015) (w 0xb2202ac0030589 0xc16340578006 0x17e001830480b7 0xb32032c0030595))) (q (q (w 0xc06440678006 0x1b600180c280d7 0x32a037c003057d 0xc16040738006) (w 0x1de00182aa80eb 0xa9a03dc003030d 0xc15440858006 0x23e0018cd48113)) (q (w 0x11b2048c0030821 0xc23f40938006 0x2660018440812b 0x125a04fc00313a9) (w 0xc22a40a18006 0x2960018b7a8147 0x13c2053c0030999 0xc27c40a98006)))) (q (q (q (w 0x2b600185208157 0x15da057c0030a9d 0xc20540b18006 0x2e60018580816f) (w 0x16a205dc0030b0d 0xc29140bd8006 0x30e00185e28183 0x17d2063c0030bdd)) (q (w 0xc04e40c98006 0x32e0018608813b 0x2efa066c0030c21 0xc09340d18006) (w 0x366001828e81a7 0x18e2046c0030119 0xc17d40df8006 0x3c6001856e81df))) (q (q (w 0xd6a05ac0030169 0xc0b540f38006 0xee001803a81eb 0x87a07cc003038d) (w 0xc06240fb8006 0x3f6001811a818b 0x92080c0030321 0xc11a40258006)) (q (w 0x44e001818a8217 0x6a208bc0030605 0xc01641198006 0xe0018306805b) (w 0x63a08dc05d0845 0x28c444083330682 0x3e4538411d83ba 0x48607d80f4823f))))) (q (q (q (q (w 0x2692091c0f300b5 0x9743a941258706 0xdcc0e7412784ce 0x25a425688448253) (w 0x2f6c13b412d80d6 0x18543a8875b0456 0x5bc3a98709131a 0x262447987c9035e)) (q (w 0x204c169820f0662 0x1edc29c88cb1012 0x20e41c18679026a 0x2124715883b0482) (w 0x4b40ac8841109e 0x7ea097c0050b4e 0xcb40d180cd0102 0x232c12b801d05a6))) (q (q (w 0x19e43db81350a72 0x38ac41d88390706 0x4bc420884f1092 0x142d3812d02b2) (w 0x1d4188401d9086 0x32c25d800b0102 0x2e4c0f68b8a80eb 0x95c03a8569091a)) (q (w 0x33c4ff878106e2 0x744258689123e 0x2f429c8841095a 0x1d6120883b1086) (w 0x37c4b688e306e1 0x20d471588390f16 0x1a8446b8a311386 0x14e403a88510de6)))) (q (q (q (w 0x212441d83830cf2 0x12b44208843109e 0x19f461a4075800a 0x25b407e8c36825b) (w 0xcb4344806b01be 0x270c01e8e2b1072 0x19e425686a11462 0xf600285391092)) (q (w 0x95c2e9805d01ad 0x33463081350016 0x27fc19687811012 0x212c48f80cf161a) (w 0x2f401e8851003a 0x20ec1c1814b0a72 0x2104421884f1092 0x213400284ad00ea))) (q (q (w 0x2a00ec847108a 0x2c0201ec0bd1256 0x1b4060803d012e 0x20e2003c00718f6) (w 0x214435089c300c2 0xe0c4248679000e 0x21144278841000a 0x76423801d1086)) (q (w 0x12ec072891303ad 0x2f45b880c10016 0x2a030c4ad0d1a 0x2daa03ac0cd016e) (w 0xf9c12789730182 0x12b4075868d152a 0x40402b406180c2 0x18400e405780e6))))))) (q (q (q (q (q (q (w 0x2f4005401d908a 0x2cb40678c78816f 0x202400f884b16be 0x21243158977026a) (w 0x213c00e8841000a 0x21140308843108a 0x6ec02181fa803b 0x2c04482090426)) (q (w 0x404066805b0192 0x1ac00c80f30226 0x5dc069401981f6 0x7e00289771702) (w 0x2ec36786e30c09 0x15a2021c005011e 0x44c02184b7196e 0x136424f80c90186))) (q (q (w 0x3344ac80811802 0x18605e80fb011e 0x952044c0fb02f9 0x156410484750426) (w 0x10c35686af1902 0x83408981f28177 0x9ac5fc40d381f6 0x20dc3fd8ccb129e)) (q (w 0x20c407b8457045e 0x38c2ac820906b2 0x1b441e483c70dae 0x1a7c35686af1902) (w 0x140428380430176 0x14e4047884909fa 0x14069883b02a6 0x84c0bb83d281af)))) (q (q (q (w 0xcac25b82090042 0x2e4439f8c810192 0x1340698959095a 0x20405e800b00c2) (w 0x23c0668515020e 0x15a45d4800701f6 0x1244ac80070176 0x2c030804d01a6)) (q (w 0x23c0668081017a 0x243c20e402181f6 0x1b3c4b384b71066 0x2e44640884b0192) (w 0x2c4ac84ad165a 0x20ec29c80cd017a 0x5b441640bb800e 0x170436b81791096))) (q (q (w 0xf7c334869f00aa 0x19e425c804315c2 0x10e002808f1092 0x136c0218ba90ad1) (w 0x35c01080bb09aa 0x22442680d30c0a 0x184067804d0092 0x14e41c88153003e)) (q (w 0x2044ac800b1076 0x12b41a980bd000e 0x23c06680191072 0x1442080fb10a2) (w 0x2c0808066803f 0x7a010c0cd0182 0x21440478021022e 0x204011401f81f6))))) (q (q (q (q (w 0x236435e832d019a 0x235c006882d08fa 0x3605e85090d42 0x25c2a8896f0865) (w 0x840408959007a 0x40a011c0bd019a 0x3040058b6b00ee 0x21c48a403d895a)) (q (w 0xf402e80e90376 0x6407d8023014a 0x8e05e801f0d6a 0x1a3408b811900e9) (w 0x20ea021c0fb010a 0x19e407d8023001a 0x7c00c88391092 0x7400280431082))) (q (q (w 0x660358122801b 0x2a2006c00d108d 0x9c428401f895a 0x20244798839003e) (w 0x212433c85d30d26 0x2d7c425401f800a 0x238421a80cf0356 0x20543ba85390722)) (q (w 0x8e349880911e6 0x174c01180071075 0x1e00288490cf2 0x2e1c2c281a708a1) (w 0x24ac16f85311096 0x12b405e803d0062 0x1a4c40488f31312 0x2c842f586790ba6)))) (q (q (q (w 0x214435085090d72 0x424011883b000e 0x1a4c40588d9003e 0x1442485d30cf2) (w 0x3b407280b6800f 0x214346802905de 0x740038841018e 0x213c4228847001a)) (q (w 0x1c07c8aca800f 0xddc18c400d908a 0x27c428883b125e 0x14c456580351086) (w 0x3405c8b95036a 0x1ac62b80ff0152 0x37c4b68c51019e 0x760038685095a))) (q (q (w 0x212c41c80471081 0xfc01a884310a2 0x7e003800d017a 0x1a1400f86ab1099) (w 0x7600383cb003a 0x1a14042802d0569 0x8e51d819e803f 0x212a00ec01d108d)) (q (w 0x14421884903f2 0x7e0c6801e804f 0xd401340299082 0xb404f8028805b) (w 0xa6003800d003a 0x1a9c52b8533024d 0x22b407886df10a2 0x20c441d877d0136)))))) (q (q (q (q (q (w 0x26243ef81ad0fea 0x171c146860d0356 0x17c315884904da 0x7c447402d800a) (w 0x34014802d00be 0xc6002801d000e 0x14c45d9835d0d71 0x1a8433e86a7137e)) (q (w 0x14306862b112e 0xb402f8031003e 0x3400e80291a2e 0x7c4484031800e) (w 0xa402f802d0062 0x740068007006a 0x331c6c44007908e 0x1c422400d86f2))) (q (q (w 0x1c21b8850800f 0x7e0f88006803b 0xa608581bf1a6d 0x214442680f91b7d) (w 0x1234007402d803e 0x29c118896d0f72 0x1403580af01be 0xc62848838801f)) (q (w 0x14424812d1071 0x24bc41688d9007b 0x3c01880070a6a 0x1a6c33286b50cce) (w 0x7c426884301f2 0x344420400f805a 0x3e007801f005b 0x275c264837f131d)))) (q (q (q (w 0xc60d5838305b2 0x2401b85fb033d 0x1404e80050612 0xde00288488013) (w 0xcb4032821b033d 0x19943338dfb015a 0x212c36d86ab0356 0x5740028035109a)) (q (w 0x2629a80091072 0x1984037802b0d99 0x213436d86ab1b7e 0x36fc426402b8182) (w 0x21440158009013e 0x2600f800f000e 0x16c0cf86c70169 0x3bc04280a1014e))) (q (q (w 0x210a01fc005180e 0x171c01840098012 0x14424884b0b0a 0xd449788350eea) (w 0x3c0038535005a 0x264218009003e 0x2600483cb003d 0x7ec211825710fd)) (q (w 0x20dc52e806307ea 0x1fd4417830b0fba 0x2bcc16189670346 0xd429a884b0c1a) (w 0x170c421838301f2 0x2400f803704da 0xd40048027000e 0x39c011400f803e))))) (q (q (q (q (w 0x68c19682f1012a 0x3141bc810f153e 0x1a1c01f80730182 0x21044258003010a) (w 0xd429a84c31086 0x1420a8037013e 0x24003800f10a2 0x3c05f4003803e)) (q (w 0x18ac00186b50dea 0x2f0a001c01f0012 0x214404786df0156 0x74002805f0c56) (w 0x82007c0030012 0xcb41fa847d0236 0xa142e182691816 0x212413685df0d4e))) (q (q (w 0x17c00286a10a6a 0x24003800f003e 0x592001c8470006 0x19e40ed400780d6) (w 0xcc00140098b8a 0x474004894e801f 0x28c459384630a7a 0x1f441c487b71102)) (q (w 0x1e2c5ab880911e6 0x202c46c8197102a 0xdc35086790d26 0xb540048174803b) (w 0x1dd400e81310326 0x23640cb87d1102a 0x24bc1c186a11016 0x19e4349880911e6)))) (q (q (q (w 0x1144204009806e 0x7e0038002803b 0xbcc011c10d0e41 0xd0c285882b03ba) (w 0x89400f8839007a 0x1e2c46c898911e6 0x202c404883b0a76 0x1a4c0048a31102a)) (q (w 0x21041c180370cf2 0x41435080910216 0x7b449a4009801e 0x32c5e98de70802) (w 0xc0048e2b0082 0x2b040414009800a 0x20ea016c4c310ce 0x23cc0828ac1003e))) (q (q (w 0x34c200fc6931012 0xe0c497882b0046 0xd0c0f1850b1016 0x202447988150f16) (w 0x4c42540238d26 0x2d5c014800b05e6 0x214012803900ae 0x142c28180231082)) (q (w 0x20ec00f8839007a 0x4143508ac1032e 0x236440a878b0012 0x202447989891016) (w 0x3c01b86790d26 0x20ec52c801c8027 0x4c08288430242 0x19e4349880911e6)))))))) (q (q (q (q (q (w 0x4e0078003006e 0x18746f381e70c89 0x440538bd30f72 0x10403b806d0196) (w 0x41471586b5093a 0xc0048013000a 0x3a004c84f001e 0xa2403c4011820a)) (q (w 0x32c0b4812b00a2 0xf452a84fd106e 0xc24e80071072 0x202c46c88150f16) (w 0x23cc0088ac11076 0x19e42e986931012 0x4e004800f006e 0x130c2af807110a1))) (q (q (w 0x76009800f0006 0x7e12086ed075d 0x20ec00f80f51085 0x23cc001884114b2) (w 0x242e986931012 0x7400780370cf2 0x11442140098026 0x213c00980090006)) (q (w 0x4e001811f0013 0xef200ec02b1565 0x214411086a10c16 0x19942e38ceb003a) (w 0x127434a809f1096 0x1b9c01a803714e2 0x1400980030012 0x4c15880088027)))) (q (q (q (w 0x4a403a4009909a 0x21401a80b105da 0x1ea009c68701de 0x14a00ec7010e66) (w 0x6c00e401f8ce6 0x196c000817a8047 0x27b45a38593003a 0x34c43ba87d111b2)) (q (w 0xd0440a880b0c26 0x1a4c4408a310666 0x177c2e7892501ba 0x49433b86a1001e) (w 0xdc1c180110012 0xccc54b8058803b 0x1e2c3fd8d47076e 0x192430985310a76))) (q (q (w 0x220451888151022 0x742ea8d0704de 0x1bc400780030706 0x1ad4004862b0752) (w 0xb200ec6910022 0x2b0c479806b02ca 0x26fc34980dd1012 0x3c001801d1306)) (q (w 0x1ad4004862b0cee 0x1fa00ec0050022 0xf846278001002a 0x23341d586370912) (w 0x1a3c3ca87ad0e36 0x36445a383210ea6 0xccc33b80030abe 0x1a846dd8ac10682))))) (q (q (q (q (w 0x173c00780110bbe 0x5e404940018012 0x1f4447987fb0002 0x2044273832d0e3e) (w 0x37440a880b1012 0x177c2e789250d26 0x1a84004810b006e 0x7401280110cee)) (q (w 0x20e403580648003 0x1d3c39e819902f2 0xd0c199882905ba 0x1e943c58749065a) (w 0x341c13788150636 0x21401280010baa 0x3c004801d059e 0x20e2000c0110cee))) (q (q (w 0x287452c883b000e 0x4400780031082 0x1a4c40488f30012 0x19dc00480370b9e) (w 0x23441c40078022 0x1c0008a1d1086 0x2401b85cf0d26 0x62000c0110cee)) (q (w 0x4544674007803e 0x4600780090222 0x213a00ac0f9109d 0xc00080151b86) (w 0x10240c28294802b 0x174004862b0386 0x1eac00d86fa8033 0x122406a83f10b2a)))) (q (q (w 0x9cc5c287750fa2 0x1d2c0598835105a 0xc2af838319c2 0x1f42ef867d0d42) (w 0x287c1fc85850c1a 0xdc420800f0012 0x213a00ac01510a2 0x170c00a401b8002)) (w 0xdc004801b04da 0xc2258052802b 0xd4013809e803b 0x1f8012))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121),(1,224),(2,229),(3,123708011643037),(4,112),(6,3874249754370308615472945585004580),(7,86),(8,4612140915528548212765),(9,76171513979065939705167913),(10,12214345768),(11,287236245327364463160044789837),(12,127005942145064),(13,248),(14,16711614621),(15,136902084075561),(16,103366442139688),(17,2545911916242026168357),(18,12281454625),(23,16711606312),(26,2040039),(27,100),(29,69288544861295081010376518256036216861),(39,72544035498873866246692905),(45,103366442500244),(46,9195020328),(47,16711688377),(52,9187307311102673289270),(62,4612194981816908308559),(66,1499315),(69,71939277558301698171461791),(74,136901815623844),(76,136901949841558),(80,136901479923860),(81,136901815623813),(82,12953559214),(88,136901949841543),(89,36876406948852789460729918),(96,1220742),(97,135802304004260),(98,9187442423493500772484),(108,14765301894),(109,309513120224685489812387758109),(119,16711622839),(124,16711622696),(125,12953526312),(153,1117016410968490048),(156,2854758113975118337730461121134025912439463990),(221,96218475716648),(222,127005338427432),(229,1153060609539834076),(231,1035923583015108649),(239,4501473984978004402223),(250,828759099600830504),(253,828759099600601128),(256,16711688375),(281,139103321989175),(286,15101173908),(288,1116998273120780329),(289,4612194981816908103740),(310,2039910),(322,4612194981816908365884),(325,1013429776617111687),(401,549703412597448901392638066830),(431,4612194981816908087334),(438,140752589160607),(441,1135012671898640540),(490,136904298733608),(610,35063018219430295808540720),(613,108202919607636519708975187),(851,4612194981816908365865),(919,1720443784716410942),(955,15532708012996233412658),(1086,10537312390),(1114,9150310206077084893214),(1138,123710025072799),(1145,3383679),(1154,309521886338974364513270726688),(1179,4612077867332318527519),(1220,3383655),(1233,37783101291024319976439840),(1323,4612194981816907989030),(1324,1720443782971187231),(1325,287236245327382478658266857508),(1378,9298194926832661831741),(1387,114360417583239),(1394,408555275982403930960687833136),(1396,11806425149670160670752),(1420,1711436585461653564),(1425,1711436585461653596),(1450,14020088513049668231213),(1474,37783433336941040001228877),(1496,15532901661179784798246),(1497,943345372953688209717109497897),(1513,15101305038),(1520,1139547611433017528),(1588,36876406930837838443765801),(1653,15101214925),(1688,3505273228957730586668),(1761,139104932864184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x370c42886a1009d 0x18ac00d8035003e 0x542e880030752 0x72a00ac0370012) (w 0x2431582410dba 0x370a00fc0030a3a 0xc428813301f2 0x8c52d40278002)) (q (w 0x8e004860d098a 0x20b45c280db0075 0xf4c1bc872f0166 0xd2c45a802304ae) (w 0x157c19680110672 0x19f445180fb0006 0x1614007807d0bbe 0x2445d85c303be))) (q (q (w 0x225400a80270d42 0x1dda014c0050002 0x208416889890996 0x90c142835f1036) (w 0x1614014802b9632 0x3c004860d0b86 0x22ec33e88950d42 0x1400a80270002)) (q (w 0xcb400c80208053 0x1c43180291182 0xc00a88a301f6 0x3640fa402d8002) (w 0x1004311808a8063 0xc4472857117a6 0x3040de8003047a 0x6401080a5079e)))) (q (q (q (w 0x296445a887106da 0xb458c881b11e6 0x1c43180291182 0x9c00480030abe) (w 0x3ec00788951176 0x1400a80011146 0x15040088284800f 0xc8a008c00f0012)) (q (w 0x12c0dd828b0a92 0x19940fd8ceb009a 0x1c07c869b00ba 0x95c57240198006) (w 0x183401080190186 0x2444e85df0cfa 0x3e434d8015004e 0x3a00cc005000e))) (q (q (w 0x19f430686a10056 0xa62c280090b86 0x1a740fd857515ad 0x95c00c80f900ba) (w 0xce41a580210046 0x444348029065a 0x742e1885903be 0x1a8444e867d0bbe)) (q (w 0xc07c8009004e 0xf540028015000e 0x227a008c0070006 0xd400a801107aa) (w 0x2222008c003000e 0x54001801107aa 0x7c6e14007800e 0xc42881330466))))) (q (q (q (q (w 0x4600380150002 0x2c8c5aa80171a61 0x77c5d98a570716 0x6ac3538c690b0a) (w 0x174433e85df0c1a 0x1c007884904da 0x6c00480110d42 0x4e43534011800a)) (q (w 0x17c375889100d2 0x2254444888f006a 0x157c00a80070022 0x400780090006) (w 0x2f844284001800a 0x6c34380ef0006 0xbc00d40038002 0x2ec405040078002))) (q (q (w 0xdcc574887d0f0a 0x38400580a3065a 0x68c0e78a5710d6 0xde404c80b105da) (w 0xd404285cb1346 0x1ad400d868701de 0x2413789370752 0x94001800f000e)) (q (w 0x2412005c0050002 0x740098ac506f2 0x1c35086b501de 0x19f400080250752) (w 0xd400588b70bbe 0x1400180090036 0x4100801a8017 0x5e400680c48023)))) (q (w 0xcb404a80a300b6 0x130c3068bb31632 0x6c0778085001e 0x177c33e80070002) (w 0x240058011113a 0x4444f80050006 0xd80350016 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h44 h59 h63 h64 h76 h100 h106 h116 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z1797 100),Z2797⟩,⟨⟨Z331,Z4041,Z331,Z331⟩,Z1216,Z2025,(R u57 Z2955 57)⟩,⟨Z648,Z1429,Z2333,Z3323⟩,⟨Z898,Z1559,(R Z2487 u108 108),Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1106 85),(R (R (R u100 Z1868 100) u108 108) u116 116),Z2842⟩,⟨⟨(R u1 Z408 1),Z4075,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1245 57),(R u100 Z2056 100),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z709,(R u85 Z1482 85),Z2369,Z3408⟩,⟨(R Z934 u81 81),Z1591,(R (R Z2591 u116 116) u122 122),Z3663⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3924 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1145 21),(R u37 Z1911 37),(R Z2906 u116 116)⟩,⟨⟨(R u106 Z492 106),Z4151,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1328,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3192⟩,⟨Z762,Z1515,(R u63 Z2401 63),Z3508⟩,⟨Z971,Z1638,Z2646,Z3752⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3957,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1191,(R u37 Z1970 37),(R u121 Z2935 121)⟩,⟨Z550,Z1372,Z2222,Z3304⟩,⟨Z805,Z1541,(R u44 Z2436 44),Z3564⟩,⟨(R Z1013 u28 28),(R (R (R Z1734 u33 33) u36 36) u42 42),Z2765,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z1801 100),(R Z2804 u117 117)⟩,⟨⟨Z345,Z4050,Z345,Z345⟩,Z1220,(R Z2033 u36 36),(R u121 Z3039 121)⟩,⟨Z671,Z1438,Z2345,Z3330⟩,⟨(R Z906 u17 17),(R u63 Z1563 63),(R u121 Z2516 121),Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),(R u37 Z1879 37),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R u65 Z434 65),Z4125,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1268 121),(R u57 Z2080 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z721,(R u85 Z1493 85),(R u106 Z2373 106),Z3427⟩,⟨Z944,Z1606,Z2601,Z3672⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3932 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1159 85),(R u101 Z1933 101),(R Z2910 u116 116)⟩,⟨⟨(R u106 Z504 106),Z4165,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1338 u122 122),(R u44 Z2179 44),(R Z3205 u122 122)⟩,⟨Z775,Z1519,Z2412,Z3515⟩,⟨Z981,Z1642,Z2652,Z3762⟩⟩,⟨⟨⟨Z262,Z3966,Z262,Z262⟩,Z1197,(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨Z556,Z1384,Z2276,Z3308⟩,⟨Z812,Z1545,(R u44 Z2453 44),Z3570⟩,⟨Z1017,(R u106 (R u100 Z1752 100) 106),Z2770,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1079 21),Z1811,(R u63 Z2814 63)⟩,⟨⟨Z369,Z4058,Z369,Z369⟩,Z1225,Z2045,Z3052⟩,⟨Z681,(R Z1446 u76 76),Z2358,Z3339⟩,⟨Z923,(R u63 Z1572 63),Z2560,Z3635⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,(R u21 Z1130 21),(R u101 Z1895 101),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z443 65),Z4133,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1282 u81 81),(R u121 (R u106 Z2100 106) 121),(R u121 Z3150 121)⟩,⟨Z731,Z1503,Z2382,Z3467⟩,⟨Z956,(R Z1627 u28 28),(R Z2619 u59 59),Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3938 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),(R u101 Z1938 101),(R u57 Z2918 57)⟩,⟨Z524,Z1352,Z2213,(R Z3210 u122 122)⟩,⟨Z780,Z1530,Z2421,Z3522⟩,⟨(R Z988 u81 81),Z1649,Z2660,Z3776⟩⟩,⟨⟨⟨Z288,Z3978,Z288,Z288⟩,Z1201,(R u101 Z1996 101),(R u121 Z2943 121)⟩,⟨(R Z560 u76 76),Z1391,(R u101 Z2311 101),(R Z3312 u127 127)⟩,⟨Z819,Z1549,Z2475,Z3577⟩,⟨Z1032,Z1757,(R Z2778 u53 53),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1085 21),(R u100 Z1857 100),(R u63 Z2826 63)⟩,⟨⟨Z401,Z4069,Z401,Z401⟩,Z1234,(R u100 Z2049 100),(R (R Z3101 u108 108) u122 122)⟩,⟨Z690,Z1470,Z2365,Z3385⟩,⟨Z927,Z1582,Z2566,Z3644⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3918 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1141 21),(R u37 Z1907 37),Z2887⟩,⟨⟨Z465,Z4144,Z465,Z465⟩,(R Z1311 u28 28),(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z3179 u64 64)⟩,⟨Z749,Z1510,(R u63 Z2392 63),Z3495⟩,⟨Z967,(R (R Z1632 u28 28) u64 64),(R Z2642 u116 116),Z3729⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3946,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1187,(R u37 Z1959 37),(R u57 Z2926 57)⟩,⟨Z530,(R (R Z1366 u28 28) u59 59),(R Z2218 u108 108),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z787,Z1537,(R Z2432 u127 127),Z3545⟩,⟨Z995,Z1656,(R Z2672 u36 36),Z3784⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4026,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1206,(R u101 Z2000 101),(R u57 Z2948 57)⟩,⟨Z622,Z1422,(R u101 Z2320 101),Z3318⟩,⟨Z883,Z1553,(R Z2483 u108 108),Z3596⟩,⟨(R Z1039 u116 116),Z1785,Z2793,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3837,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1060 85),(R u100 Z1798 100),Z2799⟩,⟨⟨Z334,Z4042,Z334,Z334⟩,Z1217,Z2026,(R u121 Z3027 121)⟩,⟨Z657,Z1431,Z2339,Z3325⟩,⟨Z901,(R u63 Z1560 63),Z2488,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1107 85),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2851⟩,⟨⟨(R u1 Z411 1),Z4076,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1248 57),Z2057,(R u57 Z3111 57)⟩,⟨Z718,(R u85 Z1487 85),Z2370,Z3412⟩,⟨Z936,Z1596,(R Z2592 u122 122),Z3665⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3925 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1154,(R u37 Z1913 37),(R Z2907 u116 116)⟩,⟨⟨(R u106 Z495 106),Z4152,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1331,Z2170,Z3194⟩,⟨Z771,Z1516,(R u63 Z2402 63),Z3509⟩,⟨Z972,Z1639,Z2648,Z3756⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3958,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1193,(R u37 Z1972 37),(R u121 Z2936 121)⟩,⟨Z551,Z1373,(R u44 Z2229 44),Z3305⟩,⟨Z806,Z1542,Z2439,Z3566⟩,⟨(R Z1014 u28 28),(R u106 (R u100 Z1749 100) 106),Z2766,Z3793⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3859,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1076,Z1808,Z2806⟩,⟨⟨Z346,Z4055,Z346,Z346⟩,Z1221,(R u100 Z2042 100),(R u121 Z3040 121)⟩,⟨Z672,(R Z1441 u76 76),Z2349,Z3331⟩,⟨Z920,(R u63 Z1566 63),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2859⟩,⟨⟨(R u65 Z437 65),Z4126,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1271 121),(R u57 Z2083 57),(R u57 Z3124 57)⟩,⟨Z723,Z1496,(R u106 Z2374 106),Z3441⟩,⟨Z945,Z1608,(R Z2615 u59 59),Z3690⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3933 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),(R u101 Z1934 101),(R Z2911 u116 116)⟩,⟨(R u106 Z505 106),(R Z1339 u122 122),Z2181,(R Z3206 u122 122)⟩,⟨Z776,Z1520,Z2413,Z3517⟩,⟨Z982,Z1644,Z2654,Z3763⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3973,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1198,(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨Z557,Z1388,(R u37 Z2278 37),Z3309⟩,⟨Z813,Z1546,(R Z2459 u64 64),Z3572⟩,⟨Z1020,(R u106 (R u100 Z1753 100) 106),Z2771,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3863,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1080 21),(R Z1817 u97 97),(R u63 Z2815 63)⟩,⟨⟨Z374,Z4061,Z374,Z374⟩,Z1226,Z2046,(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨Z684,Z1447,Z2359,Z3341⟩,⟨Z924,(R u63 Z1573 63),Z2562,Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1131 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z447 65),Z4134,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,(R u121 Z2102 121),(R (R Z3155 u117 117) u127 127)⟩,⟨Z746,Z1504,(R u63 Z2385 63),Z3488⟩,⟨(R Z957 u17 17),(R (R Z1628 u28 28) u64 64),Z2636,Z3725⟩⟩,⟨⟨⟨Z139,Z3940,Z139,Z139⟩,(R u85 Z1171 85),(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨Z525,(R (R Z1363 u28 28) u59 59),Z2214,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z781,Z1532,Z2426,Z3524⟩,⟨Z989,Z1653,Z2662,Z3778⟩⟩,⟨⟨⟨Z290,Z3979,Z290,Z290⟩,Z1202,(R u101 Z1997 101),(R u121 Z2944 121)⟩,⟨Z618,Z1392,(R u101 Z2313 101),(R Z3313 u127 127)⟩,⟨Z823,Z1550,Z2477,Z3578⟩,⟨Z1036,(R u106 Z1758 106),Z2790,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1103 85),(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z2829 u53 53)⟩,⟨⟨Z404,Z4070,Z404,Z404⟩,Z1235,(R u100 Z2050 100),(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨Z694,(R u85 Z1475 85),(R u106 Z2366 106),Z3388⟩,⟨Z929,Z1584,Z2567,Z3645⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3919 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1142 21),(R u37 Z1908 37),Z2893⟩,⟨⟨Z476,Z4145,Z476,Z476⟩,(R Z1312 u28 28),(R (R (R u106 Z2166 106) u108 108) u122 122),(R Z3180 u64 64)⟩,⟨Z755,Z1511,(R u63 Z2394 63),Z3500⟩,⟨Z968,Z1634,(R Z2643 u116 116),Z3742⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3951,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1188,(R u37 Z1960 37),(R u57 Z2927 57)⟩,⟨Z531,Z1368,(R Z2219 u108 108),Z3301⟩,⟨Z791,Z1538,(R Z2433 u127 127),Z3546⟩,⟨Z1008,Z1657,(R Z2673 u36 36),Z3786⟩⟩,⟨⟨⟨Z305,Z4027,Z305,Z305⟩,Z1213,Z2009,(R u57 Z2950 57)⟩,⟨(R Z643 u5 5),Z1424,Z2325,Z3319⟩,⟨Z894,Z1554,(R Z2484 u108 108),Z3608⟩,⟨(R Z1040 u116 116),(R (R Z1787 u33 33) u36 36),Z2794,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3841,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),(R u100 Z1799 100),(R Z2802 u117 117)⟩,⟨⟨Z335,Z4046,Z335,Z335⟩,Z1218,Z2031,(R u121 Z3028 121)⟩,⟨(R Z665 u69 69),Z1433,Z2343,Z3327⟩,⟨Z903,Z1561,(R u57 Z2490 57),Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1108 85),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R Z2853 u117 117) u127 127)⟩,⟨⟨(R u1 Z415 1),Z4077,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1251 57),Z2061,(R u57 Z3112 57)⟩,⟨Z719,(R u85 Z1488 85),Z2371,Z3418⟩,⟨Z941,(R Z1601 u127 127),(R (R Z2593 u116 116) u122 122),Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3930 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),Z1931,(R Z2908 u116 116)⟩,⟨⟨Z502,Z4162,Z502,Z502⟩,(R Z1336 u122 122),(R u44 Z2175 44),Z3198⟩,⟨Z772,Z1517,Z2404,Z3510⟩,⟨Z979,Z1640,Z2649,Z3758⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3959,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1194,(R u37 Z1974 37),(R u121 Z2937 121)⟩,⟨Z554,Z1374,(R u44 (R (R Z2244 u36 36) u42 42) 44),Z3306⟩,⟨Z807,Z1543,(R u44 Z2442 44),Z3568⟩,⟨(R Z1015 u28 28),(R u100 Z1750 100),Z2767,Z3797⟩⟩⟩,⟨⟨⟨⟨Z35,Z3860,Z35,Z35⟩,(R u21 Z1077 21),Z1809,(R u63 Z2811 63)⟩,⟨⟨(R Z347 u69 69),Z4056,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1222,(R u100 Z2043 100),(R u121 Z3041 121)⟩,⟨Z675,(R Z1443 u76 76),(R Z2351 u42 42),Z3333⟩,⟨Z921,(R u63 Z1569 63),Z2541,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,(R u101 Z1889 101),Z2863⟩,⟨⟨(R u65 Z440 65),Z4130,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1274 121),(R u121 (R u106 Z2093 106) 121),(R u121 Z3137 121)⟩,⟨Z724,Z1500,Z2375,Z3456⟩,⟨Z946,Z1609,(R Z2616 u59 59),Z3696⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3936 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),(R u101 Z1936 101),(R u57 Z2915 57)⟩,⟨(R Z506 u76 76),(R Z1340 u122 122),Z2183,(R Z3207 u122 122)⟩,⟨Z777,Z1527,Z2415,Z3519⟩,⟨(R Z983 u81 81),Z1646,Z2656,Z3769⟩⟩,⟨⟨⟨Z284,Z3974,Z284,Z284⟩,Z1199,(R u101 Z1988 101),(R u121 Z2941 121)⟩,⟨Z558,Z1389,(R u101 Z2304 101),Z3310⟩,⟨Z817,Z1547,Z2464,Z3574⟩,⟨Z1023,(R u100 Z1754 100),(R Z2776 u53 53),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1081 21),(R u100 Z1845 100),(R u63 Z2823 63)⟩,⟨⟨Z377,Z4062,Z377,Z377⟩,Z1227,Z2047,(R (R (R Z3099 u108 108) u116 116) u122 122)⟩,⟨Z687,(R u21 Z1449 21),(R u106 Z2361 106),Z3351⟩,⟨Z925,Z1574,Z2563,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1133 21),Z1905,(R Z2884 u64 64)⟩,⟨⟨Z455,Z4138,Z455,Z455⟩,(R Z1309 u28 28),(R u121 Z2106 121),Z3158⟩,⟨Z747,Z1506,(R u63 Z2388 63),Z3489⟩,⟨(R Z959 u17 17),(R (R Z1629 u28 28) u64 64),Z2639,Z3726⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,Z1180,(R u101 Z1941 101),(R u57 Z2924 57)⟩,⟨Z528,(R (R Z1364 u28 28) u59 59),Z2215,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z785,Z1533,(R Z2429 u127 127),Z3525⟩,⟨Z990,Z1654,Z2665,Z3780⟩⟩,⟨⟨⟨Z291,Z4024,Z291,Z291⟩,Z1203,(R u101 Z1998 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z619,Z1393,(R u101 Z2316 101),(R Z3314 u127 127)⟩,⟨(R Z824 u76 76),Z1551,Z2481,Z3579⟩,⟨(R Z1037 u116 116),Z1765,Z2791,Z3826⟩⟩⟩,⟨⟨⟨⟨Z61,Z3874,Z61,Z61⟩,(R u85 Z1104 85),(R (R u100 Z1866 100) u108 108),Z2838⟩,⟨⟨Z405,Z4071,Z405,Z405⟩,(R u57 Z1239 57),(R u100 Z2054 100),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨Z695,(R u85 Z1478 85),(R u106 Z2367 106),Z3395⟩,⟨(R Z930 u81 81),Z1585,(R (R Z2588 u116 116) u122 122),Z3649⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3922 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1143 21),(R u37 Z1909 37),Z2899⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4146,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R Z1314 u28 28),(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z3181 u64 64)⟩,⟨Z757,Z1512,(R u63 Z2398 63),Z3501⟩,⟨Z969,Z1635,(R Z2644 u116 116),Z3747⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3953,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1189,(R u37 Z1961 37),(R u57 Z2928 57)⟩,⟨Z532,Z1369,(R Z2220 u108 108),Z3302⟩,⟨Z793,Z1539,(R Z2434 u127 127),Z3551⟩,⟨(R Z1010 u28 28),Z1658,Z2753,Z3787⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4030,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1214,Z2011,(R u57 Z2951 57)⟩,⟨Z645,Z1425,Z2329,Z3321⟩,⟨Z896,(R u63 Z1557 63),Z2485,Z3610⟩,⟨(R Z1041 u116 116),(R (R Z1788 u33 33) u36 36),Z2795,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R u100 Z1800 100),(R Z2803 u117 117)⟩,⟨⟨Z343,Z4047,Z343,Z343⟩,Z1219,(R Z2032 u36 36),(R u121 Z3029 121)⟩,⟨(R Z666 u69 69),Z1435,Z2344,Z3328⟩,⟨(R Z904 u17 17),(R u63 Z1562 63),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1109 85),(R u37 Z1873 37),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z429,Z4124,Z429,Z429⟩,(R u121 Z1265 121),Z2064,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z720,(R u85 Z1490 85),(R u106 Z2372 106),Z3424⟩,⟨Z943,(R Z1603 u127 127),Z2594,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3931 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),(R u101 Z1932 101),Z2909⟩,⟨⟨(R u106 Z503 106),Z4163,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1337 u122 122),(R u44 Z2177 44),Z3200⟩,⟨Z773,Z1518,Z2409,Z3512⟩,⟨Z980,Z1641,Z2651,Z3759⟩⟩,⟨⟨⟨Z261,Z3965,Z261,Z261⟩,Z1195,(R u101 Z1985 101),(R u121 Z2938 121)⟩,⟨Z555,Z1375,(R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44),Z3307⟩,⟨Z811,Z1544,(R u44 Z2448 44),Z3569⟩,⟨Z1016,(R u100 Z1751 100),Z2768,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1078 21),Z1810,Z2812⟩,⟨⟨(R Z348 u69 69),Z4057,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1223,(R u100 Z2044 100),(R Z3050 u127 127)⟩,⟨Z678,(R Z1445 u76 76),(R u106 Z2356 106),Z3337⟩,⟨Z922,(R u63 Z1571 63),Z2554,Z3632⟩⟩,⟨⟨⟨Z87,Z3883,Z87,Z87⟩,Z1129,(R u101 Z1891 101),Z2866⟩,⟨⟨(R u65 Z441 65),Z4131,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1277 121),(R u121 (R u106 Z2096 106) 121),(R u121 Z3138 121)⟩,⟨Z730,Z1501,Z2379,Z3460⟩,⟨Z954,Z1614,(R Z2618 u59 59),Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3937 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),(R u101 Z1937 101),(R u57 Z2916 57)⟩,⟨Z512,Z1341,(R Z2196 u59 59),(R Z3209 u122 122)⟩,⟨Z779,Z1529,Z2417,Z3521⟩,⟨(R Z985 u81 81),Z1647,Z2658,Z3775⟩⟩,⟨⟨⟨Z287,Z3977,Z287,Z287⟩,Z1200,(R u101 Z1995 101),(R u121 Z2942 121)⟩,⟨(R Z559 u76 76),Z1390,(R u101 Z2310 101),(R Z3311 u127 127)⟩,⟨Z818,Z1548,Z2465,Z3575⟩,⟨Z1029,(R u106 Z1755 106),(R Z2777 u53 53),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1083 21),(R u100 Z1851 100),(R u63 Z2824 63)⟩,⟨⟨Z385,Z4063,Z385,Z385⟩,Z1233,(R u100 Z2048 100),(R (R Z3100 u116 116) u122 122)⟩,⟨Z689,(R u21 Z1461 21),(R u106 Z2362 106),Z3372⟩,⟨Z926,Z1580,Z2565,Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3895 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1140 21),(R u37 Z1906 37),(R Z2885 u64 64)⟩,⟨⟨Z459,Z4141,Z459,Z459⟩,(R Z1310 u28 28),(R u106 Z2161 106),Z3178⟩,⟨Z748,Z1507,(R u63 Z2390 63),Z3491⟩,⟨(R Z962 u17 17),(R (R Z1631 u28 28) u64 64),(R Z2641 u116 116),Z3727⟩⟩,⟨⟨⟨Z147,Z3945,Z147,Z147⟩,Z1182,Z1958,(R u57 Z2925 57)⟩,⟨Z529,(R (R Z1365 u28 28) u59 59),(R Z2217 u108 108),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z786,Z1536,(R Z2431 u127 127),Z3540⟩,⟨Z993,Z1655,(R Z2668 u36 36),Z3783⟩⟩,⟨⟨⟨Z292,Z4025,Z292,Z292⟩,Z1205,(R u101 Z1999 101),(R u57 Z2947 57)⟩,⟨Z621,Z1421,(R u101 Z2317 101),Z3317⟩,⟨(R Z825 u76 76),Z1552,(R Z2482 u108 108),Z3591⟩,⟨(R Z1038 u116 116),Z1782,Z2792,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1105 85),(R (R u100 Z1867 100) u116 116),Z2839⟩,⟨⟨Z406,Z4072,Z406,Z406⟩,(R u57 Z1242 57),(R u100 Z2055 100),Z3105⟩,⟨Z697,(R u85 Z1481 85),(R u106 Z2368 106),Z3399⟩,⟨(R Z932 u81 81),Z1587,(R (R Z2589 u116 116) u122 122),Z3661⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3923 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1144 21),(R u37 Z1910 37),Z2900⟩,⟨⟨Z491,Z4150,Z491,Z491⟩,Z1326,(R (R u106 Z2168 106) u122 122),(R Z3182 u64 64)⟩,⟨Z761,Z1513,(R u63 Z2399 63),Z3505⟩,⟨Z970,Z1637,(R Z2645 u116 116),Z3749⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3954,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1190,(R u37 Z1969 37),(R (R u57 Z2929 57) u59 59)⟩,⟨(R Z534 u12 12),Z1370,(R Z2221 u108 108),Z3303⟩,⟨Z797,Z1540,Z2435,Z3563⟩,⟨(R Z1011 u28 28),Z1712,Z2764,Z3789⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4035,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1215,Z2019,(R u57 Z2953 57)⟩,⟨Z647,Z1427,Z2332,Z3322⟩,⟨Z897,Z1558,(R Z2486 u108 108),Z3613⟩,⟨(R u21 Z1044 21),(R u100 Z1796 100),Z2796,Z3833⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
