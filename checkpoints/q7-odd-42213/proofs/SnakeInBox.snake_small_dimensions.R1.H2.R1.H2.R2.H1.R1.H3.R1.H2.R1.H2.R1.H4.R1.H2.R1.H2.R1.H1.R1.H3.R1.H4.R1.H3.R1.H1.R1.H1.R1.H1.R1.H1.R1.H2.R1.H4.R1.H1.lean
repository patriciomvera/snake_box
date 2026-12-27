import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2752600 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (node (lf 3288719399) (lf 138553498501216) (lf 3288719399) (lf 3288719399)) (lf 6375989319) (lf 130307497500845)) (node (node (lf 95118293049477) (lf 3457393) (lf 95118293049477) (lf 95118293049477)) (lf 9002857885867424759972) (lf 1540282755446358038) (lf 2007251)) (node (node (lf 1515657) (lf 12080021534) (lf 1515657) (lf 1515657)) (lf 139100906021045) (lf 69825498701911) (lf 139105067049149)) (node (node (lf 56628540203047) (lf 139650057355316) (lf 56628540203047) (lf 56628540203047)) (lf 56630151028807) (lf 9076870068535266164902) (lf 3391763))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 16040452239) (lf 2031851) (lf 16040452239) (lf 16040452239)) (lf 53331750412361) (lf 110621361574202983892762670)) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (lf 105015642841239) (lf 1843401) (lf 16712114357)) (node (node (lf 990895282651824268) (lf 11275624488) (lf 990895282651824268) (lf 990895282651824268)) (lf 4228309023) (lf 6510338141) (lf 14093884496544365527102)) (node (node (lf 8486322024707295297670) (lf 14362894422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 57729259987013) (lf 128108608659625) (lf 3227943))) (node (node (node (lf 1543577607) (lf 3490145) (lf 1543577607) (lf 1543577607)) (lf 132503030833297) (lf 132506252353741) (lf 62129722695729)) (node (node (lf 46732801187861) (lf 98965710602256) (lf 46732801187861) (lf 46732801187861)) (lf 136901614280873) (lf 1810525) (lf 16712114361)) (node (node (lf 1368227) (lf 2031651) (lf 1368227) (lf 1368227)) (lf 499761) (lf 59930162520133) (lf 141304359002353)) (node (node (lf 128104447385737) (lf 123158724870216) (lf 128104447385737) (lf 128104447385737)) (lf 647245) (lf 9150666052579048063176) (lf 3391797))) (node (node (node (lf 7305658333200028598407) (lf 3457383) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6863008549520194945170) (lf 14430134419) (lf 9445818464107210014928)) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 123709890977949) (lf 17114816699)) (node (node (lf 125905692598437) (lf 131952670539816) (lf 125905692598437) (lf 125905692598437)) (lf 55530236715013) (lf 9003074085041038983332) (lf 3252619)) (node (node (lf 3288703013) (lf 138552693194836) (lf 3288703013) (lf 3288703013)) (lf 6241755205) (lf 62129722662957) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 7449468967) (lf 15772450916) (lf 7449468967) (lf 7449468967)) (lf 7449731087) (lf 9298226494919463764140)) (node (node (lf 9961593097067841052678) (lf 3359091) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 9002857885867424645268) (lf 14430036119) (lf 2023635)) (node (node (lf 10404369013426501156891) (lf 13422362654) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139100905971869) (lf 69825364451415) (lf 139104127525053)) (node (node (lf 88859811120685952352403462) (lf 117659958689846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 56630687948871) (lf 57731273498697) (lf 3277079))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (node (lf 7583703087) (lf 16644964464) (lf 7583703087) (lf 7583703087)) (lf 62127843418185) (lf 140203907735759)) (node (node (lf 82814444134824463330082835) (lf 3539325) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 9076653869361651925158) (lf 1794139) (lf 16443547861)) (node (node (lf 253969) (lf 1597603) (lf 253969) (lf 253969)) (lf 8523341855) (lf 15101321425) (lf 141304358887647)) (node (node (lf 57727112224777) (lf 15302418532) (lf 57727112224777) (lf 57727112224777)) (lf 57729796874309) (lf 136904835915977) (lf 3408169))) (node (node (node (lf 4764917767) (lf 3228003) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 8855446076609906966728) (lf 13577312605488242360368)) (node (node (lf 10537312403) (lf 116557896908816) (lf 10537312403) (lf 10537312403)) (lf 4228358203) (lf 51133398294557) (lf 2056315)) (node (node (lf 29140078370853) (lf 17046986878) (lf 29140078370853) (lf 29140078370853)) (lf 680003) (lf 59930162274341) (lf 141304358904033)) (node (node (lf 8560118009301034123400) (lf 131954818023496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1695949) (lf 9150666052578913616040) (lf 3522869))) (node (node (node (lf 40134926016521) (lf 3195245) (lf 40134926016521) (lf 40134926016521)) (lf 29140480991253) (lf 51132995510293) (lf 9445818464106941382832)) (node (node (lf 47832447049751) (lf 117658213859356) (lf 47832447049751) (lf 47832447049751)) (lf 68723570860085) (lf 123709890863261) (lf 68727732019293)) (node (node (lf 99517413499013) (lf 100067638165556) (lf 99517413499013) (lf 99517413499013)) (lf 97926681079912863791333380) (lf 13208364209916567371846) (lf 3350935)) (node (node (lf 7315234853) (lf 126458199326806) (lf 7315234853) (lf 7315234853)) (lf 14832771277) (lf 68726792429613) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (node (lf 12819243183) (lf 139653278580836) (lf 12819243183) (lf 12819243183)) (lf 16040730831) (lf 62129856897071)) (node (node (lf 1140973577) (lf 3252619) (lf 1140973577) (lf 1140973577)) (lf 1396149973036711974) (lf 16711950551) (lf 2056371)) (node (node (lf 119859250946194) (lf 15301640222) (lf 119859250946194) (lf 119859250946194)) (lf 1135011022429913244) (lf 69825364418591) (lf 9445872513899808129212)) (node (node (lf 100616656707719) (lf 12214689846) (lf 100616656707719) (lf 100616656707719)) (lf 127008023060679) (lf 57731273269289) (lf 3211553))) (node (node (node (lf 10000375941) (lf 3277149) (lf 10000375941) (lf 10000375941)) (node (lf 7583703081) (lf 17047683198) (lf 7583703081) (lf 7583703081)) (lf 53331750363153) (lf 131407143362735)) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (lf 9076653868811560468630) (lf 8255168603) (lf 16712130791)) (node (node (lf 6509797393) (lf 14362632278) (lf 6509797393) (lf 6509797393)) (lf 69823216672815) (lf 17248821457) (lf 140203773386943)) (node (node (lf 10920940888539839889416) (lf 16107724912) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 12101532526851584983048) (lf 132506789388457) (lf 3522857))) (node (node (node (lf 11208302727) (lf 3391845) (lf 11208302727) (lf 11208302727)) (lf 3959873587) (lf 6107603027) (lf 132507192107217)) (node (node (lf 10537312389) (lf 126453501706256) (lf 10537312389) (lf 10537312389)) (lf 12819341499) (lf 53332555767837) (lf 8523833435)) (node (node (lf 55528088969221) (lf 13087604776) (lf 55528088969221) (lf 55528088969221)) (lf 1728707) (lf 13134568224772871192612) (lf 141303956250849)) (node (node (lf 1433773) (lf 117661971955796) (lf 1433773) (lf 1433773)) (lf 1794255) (lf 1007723) (lf 3473719))) (node (node (node (lf 9731907717) (lf 3211631) (lf 9731907717) (lf 9731907717)) (lf 1387137825643986964) (lf 1531274456545656852) (lf 1007667)) (node (node (lf 12282159239) (lf 10469859356) (lf 12282159239) (lf 12282159239)) (lf 4094009373) (lf 139103053652125) (lf 1711436586065690716)) (node (node (lf 8412490009117514285188) (lf 117659824472116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125908377247941) (lf 131407277777095) (lf 3514795)) (node (node (lf 11879686285) (lf 138552827412566) (lf 11879686285) (lf 11879686285)) (lf 13758931085) (lf 139104396091621) (lf 3342663)))) (node (node (node (node (lf 873787397950718084) (lf 3490133) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419407) (lf 138553901154406) (lf 11745419407) (lf 11745419407)) (lf 13893165199) (lf 69826438291503)) (node (node (lf 7674638247921714299016) (lf 3277179) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11437260579116744491030) (lf 16711950549) (lf 9224480056518695862450)) (node (node (lf 846763051944411276) (lf 16107044894) (lf 846763051944411276) (lf 846763051944411276)) (lf 4228341815) (lf 1008928926708973774) (lf 1720444884832075870)) (node (node (lf 127005875364007) (lf 139650191573046) (lf 127005875364007) (lf 127005875364007)) (lf 127008023044231) (lf 62129453998121) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3342687) (lf 13221666949) (lf 13221666949)) (lf 132503030849705) (lf 132505178595529) (lf 1974385)) (node (node (lf 1220629) (lf 85771570872336) (lf 1220629) (lf 1220629)) (lf 12416639145) (lf 14832853147) (lf 17114783927)) (node (node (lf 303139) (lf 15436374118) (lf 303139) (lf 303139)) (lf 140200551833775) (lf 106993846205060452603936802) (lf 9445881521099197104318)) (node (node (lf 92919941079177) (lf 16913031292) (lf 92919941079177) (lf 92919941079177)) (lf 13490512069) (lf 136905372803273) (lf 3309867))) (node (node (node (lf 13355835527) (lf 3539301) (lf 13355835527) (lf 13355835527)) (lf 12148170899) (lf 6107586579) (lf 132507057856721)) (node (node (lf 14295670933) (lf 10469228572) (lf 14295670933) (lf 14295670933)) (lf 16845889723) (lf 51132995575837) (lf 17114833147)) (node (node (lf 88255274378863047984037892) (lf 123156577386536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55530505183301) (lf 9003074085041039229092) (lf 3162371)) (node (node (lf 1532079) (lf 14227955796) (lf 1532079) (lf 1532079)) (lf 1679437) (lf 2056427) (lf 3350935))) (node (node (node (lf 86321394720901) (lf 3342703) (lf 86321394720901) (lf 86321394720901)) (lf 103916265447589) (lf 14832803989) (lf 1666398938913718322)) (node (node (lf 1237141) (lf 139648446742556) (lf 1237141) (lf 1237141)) (lf 68723570810925) (lf 1826911) (lf 1711436585126035516)) (node (node (lf 56628003282983) (lf 12080472116) (lf 56628003282983) (lf 56628003282983)) (lf 7822338331541218279556) (lf 9076870068535266394310) (lf 3211529)) (node (node (lf 15906218149) (lf 15033262176) (lf 15906218149) (lf 15906218149)) (lf 1695823) (lf 139104396091565) (lf 3457353))))) (node (node (node (node (node (lf 155655) (lf 3244363) (lf 155655) (lf 155655)) (node (lf 4228259887) (lf 139653010145376) (lf 4228259887) (lf 4228259887)) (lf 7449731143) (lf 139104127393965)) (node (node (lf 112710479093893) (lf 3482023) (lf 112710479093893) (lf 112710479093893)) (lf 9002857885867424759956) (lf 1540278906820018198) (lf 2007219)) (node (node (lf 101165137297544) (lf 12214255646) (lf 101165137297544) (lf 101165137297544)) (lf 139100906021021) (lf 53332690001951) (lf 141304224653501)) (node (node (lf 56628540137479) (lf 13087719478) (lf 56628540137479) (lf 56628540137479)) (lf 56630687899719) (lf 9076870067985174806694) (lf 3178773))) (node (node (node (lf 2483200005) (lf 3473751) (lf 2483200005) (lf 2483200005)) (node (lf 1450033) (lf 16912449643) (lf 1450033) (lf 1450033)) (lf 62127843434569) (lf 140203907735783)) (node (node (lf 1543675923) (lf 3441021) (lf 1543675923) (lf 1543675923)) (lf 100617327796375) (lf 2040033) (lf 16980549861)) (node (node (lf 6375596055) (lf 12080930868) (lf 6375596055) (lf 6375596055)) (lf 8523341879) (lf 6510338129) (lf 141304358985967)) (node (node (lf 1384489) (lf 15033172035) (lf 1384489) (lf 1384489)) (lf 40136939708425) (lf 136905372803303) (lf 3309863))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (lf 132503030800529) (lf 123709085556881) (lf 13577312605488510992464)) (node (node (lf 46732801122309) (lf 100065222246416) (lf 46732801122309) (lf 46732801122309)) (lf 16711622837) (lf 53332555817045) (lf 17249018089)) (node (node (lf 1466531) (lf 2031779) (lf 1466531) (lf 1466531)) (lf 175926021685296) (lf 59930162520101) (lf 141304359002337)) (node (node (lf 6789194545579406164104) (lf 125357748158536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 745549) (lf 8855486620552901755048) (lf 3424565))) (node (node (node (lf 1122313) (lf 3506535) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 14698569875) (lf 9445818464107210014896)) (node (node (lf 47830836371475) (lf 13087506460) (lf 47830836371475) (lf 47830836371475)) (lf 4094124085) (lf 139103053766813) (lf 16846119099)) (node (node (lf 99517145063557) (lf 16644374568) (lf 99517145063557) (lf 99517145063557)) (lf 55531042086981) (lf 1892455) (lf 3260675)) (node (node (lf 4094042157) (lf 139652204838996) (lf 4094042157) (lf 4094042157)) (lf 7315497029) (lf 68727060930637) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1335429) (lf 1335429)) (node (lf 7449600047) (lf 131956697071716) (lf 7449600047) (lf 7449600047)) (lf 100949364644900102929432590) (lf 1957999)) (node (node (lf 113809185431687) (lf 3391859) (lf 113809185431687) (lf 113809185431687)) (lf 1499191) (lf 122609976533143) (lf 2023603)) (node (node (lf 102814874558611) (lf 14227767326) (lf 102814874558611) (lf 102814874558611)) (lf 139100905906333) (lf 52232909938719) (lf 9445872513900345131228)) (node (node (lf 100617059377319) (lf 123157516910646) (lf 100617059377319) (lf 100617059377319)) (lf 56630687883271) (lf 57731273498665) (lf 3162395))) (node (node (node (lf 10000343173) (lf 3440987) (lf 10000343173) (lf 10000343173)) (node (lf 3288703017) (lf 138554572243056) (lf 3288703017) (lf 3288703017)) (lf 44535388905489) (lf 140203907735727)) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (lf 9076653869361651925142) (lf 6376104027) (lf 16443547829)) (node (node (lf 6509813777) (lf 13423108168) (lf 6509813777) (lf 6509813777)) (lf 34638576148511) (lf 17248821471) (lf 141304358887615)) (node (node (lf 10920688686960707141640) (lf 15436636262) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 44535120437257) (lf 136904835915945) (lf 3424553))) (node (node (node (lf 4765048839) (lf 3309923) (lf 4765048839) (lf 4765048839)) (lf 3691421747) (lf 8855446076609906933904) (lf 13577312604388730732592)) (node (node (lf 12147925139) (lf 117657408552976) (lf 12147925139) (lf 12147925139)) (lf 8254890043) (lf 68725718605853) (lf 8523849851)) (node (node (lf 55528357437477) (lf 98967321215016) (lf 55528357437477) (lf 55528357437477)) (lf 811075) (lf 13134568226422340206660) (lf 141304224751857)) (node (node (lf 8560118009301034107016) (lf 16644636744) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1679555) (lf 893035) (lf 3359031))) (node (node (node (lf 9740061023700435124228) (lf 3244397) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 33538661720085) (lf 1531274456545771588) (lf 9445818463007429755056)) (node (node (lf 47832446984199) (lf 123155772080156) (lf 47832446984199) (lf 47832446984199)) (lf 4094074925) (lf 139103322218653) (lf 68727732019261)) (node (node (lf 125906229502117) (lf 13087703092) (lf 125906229502117) (lf 125906229502117)) (lf 125907840344261) (lf 13208364209916567371814) (lf 3416479)) (node (node (lf 7315365933) (lf 15772336214) (lf 7315365933) (lf 7315365933)) (lf 15906513101) (lf 110016382146554406048989228) (lf 3260741)))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 11879702671) (lf 15435915366) (lf 11879702671) (lf 11879702671)) (lf 14027448463) (lf 69826572574799)) (node (node (lf 97316510998665) (lf 3449251) (lf 97316510998665) (lf 97316510998665)) (lf 1396149973036711958) (lf 1843415) (lf 1859795)) (node (node (lf 1286173) (lf 15435874334) (lf 1286173) (lf 1286173)) (lf 1135011022429847708) (lf 105785658228184424664121374) (lf 9335178535360133824700)) (node (node (lf 127005875314855) (lf 131953610063926) (lf 127005875314855) (lf 127005875314855)) (lf 127007083520135) (lf 62129454227529) (lf 3293473))) (node (node (node (lf 11074117765) (lf 3342685) (lf 11074117765) (lf 11074117765)) (node (lf 62125695639569) (lf 139654889193596) (lf 62125695639569) (lf 62125695639569)) (lf 62127843385361) (lf 140203773255855)) (node (node (lf 14161207443) (lf 3473791) (lf 14161207443) (lf 14161207443)) (lf 101717107974313) (lf 104576584825608357357961242) (lf 16712130775)) (node (node (lf 794653) (lf 15033172003) (lf 794653) (lf 794653)) (lf 69823216672799) (lf 1153045214564942032) (lf 9445881521099734106334)) (node (node (lf 10920940892388331929608) (lf 2031683) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 12101532530700077023240) (lf 136904835899593) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3424613) (lf 13355786375) (lf 13355786375)) (lf 3691405331) (lf 5704933395) (lf 132507192107185)) (node (node (lf 12147990677) (lf 16644177936) (lf 12147990677) (lf 12147990677)) (lf 12685107355) (lf 68725987057741) (lf 8523833403)) (node (node (lf 55528894341157) (lf 109962437656616) (lf 55528894341157) (lf 55528894341157)) (lf 1859779) (lf 13134568226422339960868) (lf 1157564759124410608)) (node (node (lf 1417379) (lf 123159530176596) (lf 1417379) (lf 1417379)) (lf 1925327) (lf 1941739) (lf 3506487))) (node (node (node (lf 11342520453) (lf 3244399) (lf 11342520453) (lf 11342520453)) (lf 11363464594523139899412) (lf 14832804051) (lf 811091)) (node (node (lf 14429905047) (lf 131951865233436) (lf 14429905047) (lf 14429905047)) (lf 8389107757) (lf 9298167940976811344076) (lf 1711436586065690684)) (node (node (lf 8412526040113556504708) (lf 123157382692916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 125907840311429) (lf 128108608413863) (lf 3547567)) (node (node (lf 15906250925) (lf 139652339056726) (lf 15906250925) (lf 15906250925)) (lf 15906611405) (lf 132507057823949) (lf 3375433)))) (node (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 16040452263) (lf 139653412798566) (lf 16040452263) (lf 16040452263)) (lf 16040845519) (lf 69826438094895)) (node (node (lf 936845489248256140) (lf 3309947) (lf 936845489248256140) (lf 936845489248256140)) (lf 105015777091763) (lf 1843413) (lf 16980582645)) (node (node (lf 990878240020267148) (lf 2031646) (lf 990878240020267148) (lf 990878240020267148)) (lf 4228341791) (lf 1144037465621479638) (lf 1720444884832075838)) (node (node (lf 127005875298439) (lf 13423370312) (lf 127005875298439) (lf 127005875298439)) (lf 7896134315035445444742) (lf 132506789404901) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (lf 132503030849681) (lf 132506252353743) (lf 62129856946257)) (node (node (lf 46731190509587) (lf 9663922192) (lf 46731190509587) (lf 46731190509587)) (lf 136901614297257) (lf 14967070931) (lf 16577781943)) (node (node (lf 319523) (lf 1335403) (lf 319523) (lf 319523)) (lf 105015844192430) (lf 15504023779) (lf 9445881518900173848766)) (node (node (lf 128104447402149) (lf 17047249022) (lf 128104447402149) (lf 128104447402149)) (lf 13490512009) (lf 136905372803241) (lf 3326251))) (node (node (node (lf 11208417415) (lf 3359079) (lf 11208417415) (lf 11208417415)) (lf 12550856883) (lf 14698586323) (lf 141303419347121)) (node (node (lf 99516339626117) (lf 10940022812) (lf 99516339626117) (lf 99516339626117)) (lf 12550824091) (lf 68725718556701) (lf 16980599003)) (node (node (lf 88255274414894044026257412) (lf 125355600674856) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 42336097181701) (lf 8707908163813707907236) (lf 3187075)) (node (node (lf 1532067) (lf 15772319828) (lf 1532067) (lf 1532067)) (lf 5436448837) (lf 1941613) (lf 3375425))) (node (node (node (lf 95117487743109) (lf 3375473) (lf 95117487743109) (lf 95117487743109)) (lf 101716973625493) (lf 1761367) (lf 2023669)) (node (node (lf 1237129) (lf 286750) (lf 1237129) (lf 1237129)) (lf 68723570810909) (lf 53332690034775) (lf 141304224768237)) (node (node (lf 30239321546759) (lf 131953475846196) (lf 30239321546759) (lf 30239321546759)) (lf 8412670170696942895236) (lf 9076870068535266394278) (lf 3227913)) (node (node (lf 15906349229) (lf 15772418144) (lf 15906349229) (lf 15906349229)) (lf 5436465223) (lf 132507057627309) (lf 3490121))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3260747) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7449485359) (lf 126459138850916) (lf 7449485359) (lf 7449485359)) (lf 5302181903) (lf 8855504637150434525356)) (node (node (lf 112711552966797) (lf 3506545) (lf 112711552966797) (lf 112711552966797)) (lf 9002839869819446395028) (lf 1540282755446259734) (lf 2056439)) (node (node (lf 10404224882845128286226) (lf 548894) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996946589) (lf 69825498701903) (lf 139104664527069)) (node (node (lf 88858040197222780681601030) (lf 109963377180726) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 47833655336967) (lf 1908841) (lf 3227925))) (node (node (node (lf 4630683653) (lf 3490135) (lf 4630683653) (lf 4630683653)) (node (lf 3288719401) (lf 17046683755) (lf 3288719401) (lf 3288719401)) (lf 62128917192783) (lf 132507192058063)) (node (node (lf 1812111379) (lf 3473789) (lf 1812111379) (lf 1812111379)) (lf 105015642742935) (lf 2040009) (lf 16980549845)) (node (node (lf 253981) (lf 12215148598) (lf 253981) (lf 253981)) (lf 4228243487) (lf 1585320401457348688) (lf 141304358985919)) (node (node (lf 26940786663461) (lf 15033983072) (lf 26940786663461) (lf 26940786663461)) (lf 57729796874311) (lf 132506789404873) (lf 3326247))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (lf 1080961229026328744) (lf 132506252353737) (lf 13577312605488510992432)) (node (node (lf 10182836931262867980292) (lf 13087408144) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16711622825) (lf 68725987057755) (lf 17249018041)) (node (node (lf 1859747) (lf 16912449571) (lf 1859747) (lf 1859747)) (lf 565315) (lf 59930430971941) (lf 141304358969585)) (node (node (lf 8560118009301034123428) (lf 126457259802696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 745551) (lf 9150634525732254580904) (lf 3473717))) (node (node (node (lf 40134925950983) (lf 3539303) (lf 40134925950983) (lf 40134925950983)) (lf 33538661834789) (lf 8043744303020015894674) (lf 8892402629997261095088)) (node (node (lf 47832446984211) (lf 109961632350236) (lf 47832446984211) (lf 47832446984211)) (lf 4094124061) (lf 123709890928797) (lf 9372081034554964132026)) (node (node (lf 125906229469349) (lf 138549740404776) (lf 125906229469349) (lf 125906229469349)) (lf 55531042021381) (lf 61029942616103) (lf 3293443)) (node (node (lf 7315267629) (lf 123159664394326) (lf 7315267629) (lf 7315267629)) (lf 7315628109) (lf 68727060930605) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122137102) (lf 16644866148) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14027448519) (lf 69826572574823)) (node (node (lf 113261375783055) (lf 3506547) (lf 113261375783055) (lf 113261375783055)) (lf 34638307680279) (lf 9076798001593970114710) (lf 2056419)) (node (node (lf 120407060603027) (lf 14362001438) (lf 120407060603027) (lf 120407060603027)) (lf 851282596235411612) (lf 69825364418639) (lf 9445872513900345131196)) (node (node (lf 96218610196615) (lf 125356540198966) (lf 96218610196615) (lf 96218610196615)) (lf 98531217785703672605851654) (lf 62129454243913) (lf 3293467))) (node (node (node (lf 11074084997) (lf 3490139) (lf 11074084997) (lf 11074084997)) (node (lf 62125695672361) (lf 139654083887216) (lf 62125695672361) (lf 62125695672361)) (lf 62128917192781) (lf 140203773452495)) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (lf 9076626847213796245654) (lf 8255152219) (lf 16443416757)) (node (node (lf 794655) (lf 14227767331) (lf 794655) (lf 794655)) (lf 69823216705591) (lf 15101305041) (lf 141304358756543)) (node (node (lf 10920940892388331929636) (lf 1597547) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 12101532530700077023300) (lf 128108608430249) (lf 3457321))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (lf 3959857203) (lf 8855446076609772716176) (lf 132507192107241)) (node (node (lf 99516339626131) (lf 123154966773776) (lf 99516339626131) (lf 99516339626131)) (lf 8254906427) (lf 53332555767885) (lf 8389615707)) (node (node (lf 29139809902597) (lf 100066832859176) (lf 29139809902597) (lf 29139809902597)) (lf 1614019) (lf 13134568226422340206628) (lf 141304224751841)) (node (node (lf 385069) (lf 138551887888456) (lf 385069) (lf 385069)) (lf 1794253) (lf 909419) (lf 3408183))) (node (node (node (lf 9731907719) (lf 3309933) (lf 9731907719) (lf 9731907719)) (lf 1387141674136125476) (lf 1531274456545771540) (lf 1007715)) (node (node (lf 10256632915856606773254) (lf 125354795368476) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 4094074909) (lf 139103053717709) (lf 68727731888189)) (node (node (lf 125906229436549) (lf 109963242962996) (lf 125906229436549) (lf 125906229436549)) (lf 125908377215173) (lf 13208337187768711561254) (lf 3449251)) (node (node (lf 11879686309) (lf 131955757547606) (lf 11879686309) (lf 11879686309)) (lf 14832738501) (lf 110016824881924623630434348) (lf 3293509)))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 16040468655) (lf 131956831289446) (lf 16040468655) (lf 16040468655)) (lf 14966972615) (lf 69826572574767)) (node (node (lf 792713258540826760) (lf 3187075) (lf 792713258540826760) (lf 792713258540826760)) (lf 1396146124410372118) (lf 1761481) (lf 1859763)) (node (node (lf 33537051025429) (lf 876574) (lf 33537051025429) (lf 33537051025429)) (lf 1135011022027194524) (lf 140202833862875) (lf 9445872510601273245884)) (node (node (lf 127004935774343) (lf 16644489270) (lf 127004935774343) (lf 127004935774343)) (lf 127008023109831) (lf 62129454227497) (lf 3326241))) (node (node (node (lf 13221601413) (lf 3211615) (lf 13221601413) (lf 13221601413)) (lf 7583703057) (lf 101553901283135817486237712) (lf 8855513644349823500462)) (node (node (lf 14161240211) (lf 3506559) (lf 14161240211) (lf 14161240211)) (lf 12416639157) (lf 14967087323) (lf 16712130743)) (node (node (lf 794641) (lf 15033720928) (lf 794641) (lf 794641)) (lf 69823216607263) (lf 1859683) (lf 9445881521099734106302)) (node (node (lf 10920940892388331913224) (lf 2031811) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 12101532530700077006856) (lf 136904835899561) (lf 3195179))) (node (node (node (lf 10134610055) (lf 3457381) (lf 10134610055) (lf 10134610055)) (lf 12282405043) (lf 6107619411) (lf 141303419363505)) (node (node (lf 14295474325) (lf 138548129792016) (lf 14295474325) (lf 14295474325)) (lf 16845873339) (lf 68725987057693) (lf 8255135803)) (node (node (lf 55528894275589) (lf 116559507521576) (lf 55528894275589) (lf 55528894275589)) (lf 1613893) (lf 130307766132901) (lf 1157564759124345056)) (node (node (lf 1532077) (lf 125358553464916) (lf 1532077) (lf 1532077)) (lf 1794243) (lf 1958123) (lf 3522871))) (node (node (node (lf 11342585993) (lf 3285391) (lf 11342585993) (lf 11342585993)) (lf 1387141674136010772) (lf 117112149942421) (lf 811059)) (node (node (lf 118209782145171) (lf 16644276252) (lf 118209782145171) (lf 118209782145171)) (lf 8389107741) (lf 8265136760400524181660) (lf 1711436586065559612)) (node (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (lf 125908377182341) (lf 127008828350631) (lf 3383707)) (node (node (lf 12684992677) (lf 125359358771296) (lf 12684992677) (lf 12684992677)) (lf 15906480269) (lf 132507057823917) (lf 3408201)))) (node (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 12819226767) (lf 16107044971) (lf 12819226767) (lf 12819226767)) (lf 16040714383) (lf 110620845065368920025317422)) (node (node (lf 936845489248256136) (lf 3375485) (lf 936845489248256136) (lf 936845489248256136)) (lf 105015777091751) (lf 2040021) (lf 16712114405)) (node (node (lf 990895282651873428) (lf 16912449566) (lf 990895282651873428) (lf 990895282651873428)) (lf 8523341883) (lf 1144037465621446862) (lf 1720444884831944766)) (node (node (lf 6715398561535624495238) (lf 14227767363) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1646665) (lf 136904835916005) (lf 3326245))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318390276241) (lf 123709085573265) (lf 62129856946225)) (node (node (lf 46732801122323) (lf 10939924496) (lf 46732801122323) (lf 46732801122323)) (lf 16711622839) (lf 14698569883) (lf 16577650871)) (node (node (lf 811043) (lf 1925283) (lf 811043) (lf 811043)) (lf 139650796044462) (lf 8634112179769926238370) (lf 9408965512754617893054)) (node (node (lf 101716705222823) (lf 116561655005256) (lf 101716705222823) (lf 101716705222823)) (lf 14027399365) (lf 132506789159081) (lf 3457327))) (node (node (node (lf 13355901063) (lf 3408231) (lf 13355901063) (lf 13355901063)) (lf 12282388627) (lf 14295916691) (lf 132507057660081)) (node (node (lf 117110136348821) (lf 92369446043676) (lf 117110136348821) (lf 117110136348821)) (lf 16845856923) (lf 105181121531399715726917660) (lf 16980598971)) (node (node (lf 99517413531813) (lf 126455112319016) (lf 99517413531813) (lf 99517413531813)) (lf 55531042054213) (lf 9003056068993060733092) (lf 3195139)) (node (node (lf 1053944579064430754) (lf 131955623329876) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 6241787981) (lf 68727060930661) (lf 3408193))) (node (node (node (lf 95118293082253) (lf 3408241) (lf 95118293082253) (lf 95118293082253)) (lf 103915996881045) (lf 52232641372183) (lf 2056437)) (node (node (lf 1220745) (lf 1335326) (lf 1220745) (lf 1220745)) (lf 68723570745373) (lf 69825498701915) (lf 141304224768221)) (node (node (lf 56628540153895) (lf 16644472884) (lf 56628540153895) (lf 56628540153895)) (lf 1630279) (lf 8781695141208057757862) (lf 3326217)) (node (node (lf 15906218125) (lf 131956428636256) (lf 15906218125) (lf 15906218125)) (lf 6376005711) (lf 139104127590605) (lf 3539273))))) (node (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (node (lf 4228243495) (lf 15301697636) (lf 4228243495) (lf 4228243495)) (lf 7449862223) (lf 9298240007368015970476)) (node (node (lf 918828892453707908) (lf 3539313) (lf 918828892453707908) (lf 918828892453707908)) (lf 9002857884217955877012) (lf 14967038151) (lf 2023651)) (node (node (lf 10404368998033204142098) (lf 1597470) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100905971885) (lf 69825498701855) (lf 139104664527037)) (node (node (lf 88859811084653856798556166) (lf 116560447045686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56629748359175) (lf 62129454243941) (lf 3211543))) (node (node (node (lf 4630814725) (lf 3539287) (lf 4630814725) (lf 4630814725)) (node (lf 62125695688745) (lf 17047576702) (lf 62125695688745) (lf 62125695688745)) (lf 53331750395977) (lf 132507192058031)) (node (node (lf 1812127763) (lf 3506557) (lf 1812127763) (lf 1812127763)) (lf 7010591510958326464662) (lf 1117015867253227720) (lf 16980549813)) (node (node (lf 6509813789) (lf 1335363) (lf 6509813789) (lf 6509813789)) (lf 8523341871) (lf 15101321437) (lf 141304358953199)) (node (node (lf 22542605918217) (lf 15301640259) (lf 22542605918217) (lf 22542605918217)) (lf 44535120453641) (lf 132506789404841) (lf 3375401))) (node (node (node (lf 2617434119) (lf 3195235) (lf 2617434119) (lf 2617434119)) (lf 1080961229026328720) (lf 132506252353681) (lf 111225344864161882050265136)) (node (node (lf 10182981046450943836164) (lf 109960827043856) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1531963) (lf 68725718605909) (lf 9445854497302812360888)) (node (node (lf 1351717) (lf 16912769148) (lf 1351717) (lf 1351717)) (lf 581699) (lf 57731139018789) (lf 141304358969569)) (node (node (lf 8560118005452542083208) (lf 13422649416) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12175328519692063703106) (lf 9150666052579047833768) (lf 3506485))) (node (node (node (lf 40134925950981) (lf 3178861) (lf 40134925950981) (lf 40134925950981)) (lf 33538661834773) (lf 1744981) (lf 9445818464107209818288)) (node (node (lf 47830836371463) (lf 116558702215196) (lf 47830836371463) (lf 47830836371463)) (lf 8389107771) (lf 139103322218701) (lf 2072701)) (node (node (lf 125905424130181) (lf 139649252048936) (lf 125905424130181) (lf 125905424130181)) (lf 97926090784102505085681668) (lf 61029808136231) (lf 3326211)) (node (node (lf 4094009381) (lf 125358687682646) (lf 4094009381) (lf 4094009381)) (lf 14027432133) (lf 68726792429645) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 11879702695) (lf 138553766936676) (lf 11879702695) (lf 11879702695)) (lf 14966989007) (lf 62129856897103)) (node (node (lf 113261375774854) (lf 3539315) (lf 113261375774854) (lf 113261375774854)) (lf 34638307581975) (lf 1761493) (lf 2056403)) (node (node (lf 120409073885339) (lf 15033171998) (lf 120409073885339) (lf 120409073885339)) (lf 1135011022429913260) (lf 52232641437727) (lf 9445872513900345000124)) (node (node (lf 127005338443943) (lf 126456051843126) (lf 127005338443943) (lf 127005338443943)) (lf 127007486189767) (lf 62129454243881) (lf 3326235))) (node (node (node (lf 13221568645) (lf 3178845) (lf 13221568645) (lf 13221568645)) (node (lf 7583703085) (lf 16913465468) (lf 7583703085) (lf 7583703085)) (lf 62128917192777) (lf 140203773452463)) (node (node (lf 10403111059) (lf 3408255) (lf 10403111059) (lf 10403111059)) (lf 9076653869361651826838) (lf 6376087635) (lf 17114800375)) (node (node (lf 237585) (lf 14228414548) (lf 237585) (lf 237585)) (lf 69823216705567) (lf 17248821469) (lf 140204578824383)) (node (node (lf 89464347790445215167578120) (lf 16107044931) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 12101424440460528091144) (lf 136905372803301) (lf 3506473))) (node (node (node (lf 10134560903) (lf 3375461) (lf 10134560903) (lf 10134560903)) (lf 3557187603) (lf 5839167571) (lf 141303419363565)) (node (node (lf 117110136283283) (lf 125353990062096) (lf 117110136283283) (lf 117110136283283)) (lf 94905178124558541550665754) (lf 68725987057749) (lf 8389615675)) (node (node (lf 55528894308389) (lf 11274838056) (lf 55528894308389) (lf 55528894308389)) (lf 1630403) (lf 13134550210374361710628) (lf 141304224686305)) (node (node (lf 10994736881380318609442) (lf 139651399532616) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1695939) (lf 876643) (lf 3424567))) (node (node (node (lf 11342520455) (lf 3342701) (lf 11342520455) (lf 11342520455)) (lf 1387141674136125460) (lf 1531270608053633044) (lf 1007699)) (node (node (lf 12282159251) (lf 126454307012636) (lf 12282159251) (lf 12282159251)) (lf 8389107765) (lf 121510330736797) (lf 68726792364093)) (node (node (lf 6641602578041397330052) (lf 116560312827956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125907571875973) (lf 13208364209916567142438) (lf 3482023)) (node (node (lf 12685025453) (lf 16644751446) (lf 12685025453) (lf 12685025453)) (lf 15906480325) (lf 110016824868412175078228012) (lf 3211591)))) (node (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (node (lf 12819226791) (lf 16644882534) (lf 12819226791) (lf 12819226791)) (lf 16040714439) (lf 69826438291535)) (node (node (lf 936828446616682632) (lf 3219847) (lf 936828446616682632) (lf 936828446616682632)) (lf 1396149973036613654) (lf 2040023) (lf 1728691)) (node (node (lf 6241624093) (lf 1925150) (lf 6241624093) (lf 6241624093)) (lf 1564735) (lf 140202833862863) (lf 2089087)) (node (node (lf 100617059360903) (lf 138550679928886) (lf 100617059360903) (lf 100617059360903)) (lf 127007486173319) (lf 57731139051561) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (lf 97318524493969) (lf 101553901350691461298487312) (lf 9372026984762365821102)) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136901614297269) (lf 14832853203) (lf 17114783975)) (node (node (lf 1297089471254331408) (lf 15302156388) (lf 1297089471254331408) (lf 1297089471254331408)) (lf 140200551866551) (lf 6913040483) (lf 9445881521099733975230)) (node (node (lf 97318121824421) (lf 16912449603) (lf 97318121824421) (lf 97318121824421)) (lf 114912455614661) (lf 128108474212521) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3506533) (lf 11208351879) (lf 11208351879)) (lf 12550840499) (lf 5839151123) (lf 141303419347177)) (node (node (lf 12147925125) (lf 139647641436176) (lf 12147925125) (lf 12147925125)) (lf 12819325083) (lf 68725718556749) (lf 114248139091603012690067514)) (node (node (lf 88253503491431971867082756) (lf 117659019165736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 46734412161093) (lf 9003074085041039229124) (lf 1157563659344281824)) (node (node (lf 1433763) (lf 126458065109076) (lf 1433763) (lf 1433763)) (lf 1053962173398220994) (lf 1925347) (lf 3391803))) (node (node (node (lf 13490266249) (lf 3309935) (lf 13490266249) (lf 13490266249)) (lf 103915996995749) (lf 14832804037) (lf 679987)) (node (node (lf 963870385950048390) (lf 138548935098396) (lf 963870385950048390) (lf 963870385950048390)) (lf 33538661785629) (lf 9298154428528259072156) (lf 14020088513050138345532)) (node (node (lf 30239724216359) (lf 126455917625396) (lf 30239724216359) (lf 30239724216359)) (lf 8412670172896167502018) (lf 131407143297191) (lf 3178761)) (node (node (lf 11611185293) (lf 126458870415456) (lf 11611185293) (lf 11611185293)) (lf 8707854109071898083468) (lf 139104396091597) (lf 3424585)))) (node (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (node (lf 16040583343) (lf 2031723) (lf 16040583343) (lf 16040583343)) (lf 1712209) (lf 110621361578709332567638062)) (node (node (lf 936845489248239752) (lf 3391869) (lf 936845489248239752) (lf 936845489248239752)) (lf 101717107859607) (lf 16711950537) (lf 16712114389)) (node (node (lf 990895282651873420) (lf 17046683678) (lf 990895282651873420) (lf 990895282651873420)) (lf 4228309039) (lf 1843297) (lf 1720444884026638398)) (node (node (lf 8486285992611741450374) (lf 14228676692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 44535120453701) (lf 128108608659657) (lf 3211559))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (lf 132503030833321) (lf 132505178579145) (lf 62129722695761)) (node (node (lf 46731190509573) (lf 92368640737296) (lf 46731190509573) (lf 46731190509573)) (lf 12416622761) (lf 9224371956933029675162) (lf 17249018101)) (node (node (lf 1351843) (lf 16107462768) (lf 1351843) (lf 1351843)) (lf 516157) (lf 1876069) (lf 141304359002361)) (node (node (lf 128104447402121) (lf 117661166649416) (lf 128104447402121) (lf 128104447402121)) (lf 13490495625) (lf 136904835670185) (lf 3375413))) (node (node (node (lf 13356032135) (lf 3424615) (lf 13356032135) (lf 13356032135)) (lf 12550824083) (lf 14698602707) (lf 141303419314353)) (node (node (lf 117110136283269) (lf 98966515908636) (lf 117110136283269) (lf 117110136283269)) (lf 9224227824150620029082) (lf 139103322218715) (lf 17114816731)) (node (node (lf 95119098552453) (lf 11275165736) (lf 95119098552453) (lf 95119098552453)) (lf 46734143692805) (lf 9003074083391570215076) (lf 3227907)) (node (node (lf 1417261) (lf 16644735060) (lf 1417261) (lf 1417261)) (lf 7315529805) (lf 62129722662989) (lf 3440961))) (node (node (node (lf 112710479126669) (lf 3441009) (lf 112710479126669) (lf 112710479126669)) (lf 6936804533563976614036) (lf 1540282755446358086) (lf 2007267)) (node (node (lf 1515669) (lf 11274616862) (lf 1515669) (lf 1515669)) (lf 103916399665309) (lf 53332690001999) (lf 139105067180221)) (node (node (lf 56627600613383) (lf 138550545711156) (lf 56627600613383) (lf 56627600613383)) (lf 47834058006599) (lf 9076843046387410583718) (lf 3244303)) (node (node (lf 1433647) (lf 16644833376) (lf 1433647) (lf 1433647)) (lf 7449747535) (lf 139104127590573) (lf 3162443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11fa36bc5d10dad 0x13fc23f4a358706 0x1a2c1574a378712 0x1a0c14442a7854e) (w 0x5a4182827f84fe 0x95415542af81b6 0x36c0b1827e9473 0x28f6365871c9477)) (q (w 0x113c2404a3f8666 0x7d40fb81189483 0x1bc4337846a9487 0x1dbc4518817148b) (w 0x154c42988550eda 0x291e2ee835d0b26 0x2142524c66f0e39 0x293643e8a4b9142))) (q (q (w 0x1c4638a867d0e21 0x1fcc38ac8ad1039 0x15b433a8294949f 0x1dbc3b888610fa6) (w 0x5f42428823104a 0x1f2a3b7c3830b22 0x141c51f4a51915a 0x2956450889e94a7)) (q (w 0x86c1584a57907a 0xc2c0ee83390e6a 0x158252cc7110606 0xa422adc55b0cfe) (w 0x5640e7833102ee 0x1d6c3b087970f6e 0x158600287590ebe 0x296e34586950af5)))) (q (q (q (w 0xcea52ec60d0e35 0x297e39987390d72 0x2986344868f0e65 0x46c09082d30221) (w 0x1c74338829294c7 0x1db43b888b10fa6 0x1202532c821104a 0x92c1494a678cee)) (q (w 0x1b643854a6981d2 0x29b6227846c94d7 0x29be06580d70031 0x2274538c8ad1155) (w 0x144437a871d14e7 0x3a42414a758d96 0x29942404a77889e 0x29e622780e90a22))) (q (q (w 0x1bc453dca5510f9 0x1cfc5354a7d8c86 0x25f44bf89810d36 0x25fc2f8897494d7) (w 0x1a9c5174a7f92f6 0x1a143854a818d42 0x2a1629b85689507 0x2a1e24e84a51379)) (q (w 0x2a2625284a31381 0x27fc545c4a11395 0x2042547ca89151b 0x2a4e40e8a91915a) (w 0x200254ac8a10fb9 0x1b643874a97912e 0x2a6e456883a9533 0x19e254eca9308dd))))) (q (q (q (q (w 0x258a444c7751112 0x1f0a54fc2bf0586 0x220c4114aa19126 0x29443df4aa390c2) (w 0x2a9e339854e954b 0x20f4554c8a11025 0x2a6e54d881c9557 0x1f02420c8431081)) (q (w 0x224c40a4aad952a 0x2ac63378718955f 0x12844874ab388fe 0xb144be4ab59212) (w 0x1c3255bca9f1296 0xc8c38e4ab98db2 0x2af645687da9577 0x227255fc7431531))) (q (q (w 0x1e1c0764ac1915a 0x2b0e0ae81dc8f0f 0x2b1646f80d911cd 0x2392563c68b0505) (w 0x2b2e47a8ac9894a 0x25f2566c0d30205 0xa42567c96d094a 0x22b443d4ad18f96)) (q (w 0x25fa56ac85b15a7 0x1c4256bc6a10d36 0x1a443864ad98be2 0x1ee441b880695b7) (w 0x25f256ec1cf078e 0xa0a56fc6a70d36 0x10245594ae184b2 0x57413f4405880a)))) (q (q (q (w 0x2ace170870e8813 0x1da43dd4ae38982 0x1ae415547bb839e 0x2b9e524847e95cb) (w 0x182574c191054d 0x19d42a74aeb8322 0xc24353870e95db 0x34c06a896e95df)) (q (w 0x1a0c15640d5958a 0x2bc60f681dc958b 0x62579c8a10f81 0x26524dac943136a) (w 0x1c4257ac2b9058a 0x1f1a57bc4f10bee 0x9c457cc8191086 0x92c57ec46f15f7))) (q (q (w 0x125425289ee95ff 0x272c24b89be892b 0x220c40b4495892a 0x153c2378b0190aa) (w 0x64c35d85809607 0x2c1e1848282960b 0x22aa584c33703b9 0x210c40c4abd957a)) (q (w 0x1abc39f86c69617 0x2c3e16086c6961b 0x2c4609f8141038d 0x1c72589c8ad10b5) (w 0x1a5c1564b158da2 0x130438746898d12 0x2c6635c82ac962f 0x73a58dc67708dd)))))) (q (q (q (q (q (w 0x2b4c4554b1d8f72 0x2c7e2758aee95a7 0x296652c86830e15 0x62590ca490901) (w 0xab2483c8fd120e 0x5040a189250d7a 0x9543538b068d7b 0x3c40778018960f)) (q (w 0x2c964dd89991647 0x2c9e1ca838f137d 0x1d52594c8931145 0x23a2595c6090cca) (w 0x4b44864b2d8266 0x2cc626086f4965f 0x2cce3658a731575 0x1bd41488a511139))) (q (q (w 0x25a259ac6cb0646 0xa4259bc2bd0586 0x32400c4b398646 0x2a5444f4b3b81a2) (w 0x1f0445087a8952b 0x8c42ca826d035a 0xfbc3034b3d829e 0x2d063718698967f)) (q (w 0x2d0e37a87731151 0x18741e38a9710e1 0x22c44128ae6952f 0x1f3c3e9876d0ee2) (w 0x2b9e19185010522 0x22c45a2c8931041 0x2aec5a4c47f168f 0x140457386710cee)))) (q (q (q (w 0x2d2e44987f695cf 0x1b643994b4d907e 0x22c444987ce969f 0x2d4638e82910f9f) (w 0x1edc5a9c8910ebd 0x7e43034b55800a 0x72a5abc5570aba 0x2d6630381f303f2)) (q (w 0x9c25adc30703b9 0x20743e0847f0cee 0x1e9c3d487750ed6 0x1eaa5aec14f035a) (w 0x2d7e43f87ab9126 0x176c0a3864b035a 0x2d6a5b0c5570aba 0x2d8e1418b5b8602))) (q (q (w 0xf1c0028b531005 0x1a6439282aa96a7 0x295c37a4b6584ba 0x2b0e561828494af) (w 0x9b25b3c37516ad 0x19b42a64b698496 0x2db612a828496d7 0x1fd25b7c50108fd)) (q (w 0xeb45b8c8131142 0x2dd6031809c96e7 0x155a568c77515a1 0x17f42ac4b778bfa) (w 0x2dee33a829096f3 0x7725bec24b0521 0x23a5bfc3030616 0x53c2a74b818432))))) (q (q (q (q (w 0x1d9e3b487669707 0x2cfa3b4c259016d 0x72c2ae81f30cb6 0x196e16081650ab2) (w 0x11ac59fc6730a95 0x2e163b5881310a2 0x1a625c3c0cd0031 0x21042924b8984b6)) (q (w 0x2e3638a889c9717 0x1f4c5c7c8431049 0x1dd440e847e9723 0x2b860668ae09727) (w 0x6b25caca3b0032 0x2e662ca8b97829e 0x2c1a5cdc25b03b9 0xcfc51e4b9d81b6))) (q (q (w 0x1db444e88b10dea 0x11fc40e88210eea 0x2e7e26786cb089e 0x2df25d0c14f148d) (w 0x3042364ba38646 0x165c2a74ba589a2 0xbbc1374ba7829e 0x26342ee89929753)) (q (w 0x2eb6227847e9757 0x2ebe3ba87cb16f9 0x2ec633481f30cc1 0x1b1c33e84870e65) (w 0x121e243873a9767 0x2ed63308bb10c11 0x2ede10781bd0339 0x9125dcc6e103b9)))) (q (q (q (w 0x8c40d941bd837a 0xecc3fd87710f5e 0xa525ddc599085e 0x17943794bbd9722) (w 0x1fea5e0c2ef177f 0x2f163d78bc39086 0x11aa5e3c1b30766 0x1a845874bc986ba)) (q (w 0x2f2e55788a2961f 0x176c1aa86f108e2 0x11b25e6c5590aba 0x228c40c86f50cde) (w 0x1f0c3e3876d0ee2 0x1d843af80048ee3 0x1f0e34e8bcc8ec3 0x2f3e3b6881508d9))) (q (q (w 0x1bd413788a30cee 0x1a742ab4bd18ee2 0x53c3e189e697a7 0x2a4c5b747c3828e) (w 0x19825eac44f08da 0xfac3044bd7883e 0x2e7a5ecc6630cd2 0x17744e44b9f8a02)) (q (w 0x117c5a04bdb9386 0x25b41ae89749683 0x2f7e3dd887897bb 0x2f864c6835d1309) (w 0xaaa5f1c3e30de1 0x2f960a081991736 0x23025f3c2550501 0x1dcc3d84be98862))))))) (q (q (q (q (q (q (w 0x1f563b987d48f63 0x7725f5c2590031 0x16641d94bed831e 0x1dcc3e44bef885e) (w 0x2d565aa81ce8f93 0x2f9a5f8c7f50759 0xfbc1bc4bf382d6 0x196c2ac855d005e)) (q (w 0x2db25fac6a102ca 0x1dc41374b6d856e 0x11c25fcc67117ef 0x164c217835d16e6) (w 0x2fee4e78a2d1422 0x1cf23dbc7b7039d 0x19c43648291062e 0x1db43e588a30de2))) (q (q (w 0x1db640888150eea 0x1bc43bacbcb08d9 0x2ffe336854a97fb 0xf1a600c5971415) (w 0xbfc0ee4c039006 0x58c5f54c05860a 0x2b0a5f5c2890506 0x2b0e2ec869105aa)) (q (w 0x227c235866f0de9 0x2202603c76b1026 0x164c1d648819106 0x1cfc5084c0986ba) (w 0x1d145154c0b941e 0x1d2c5164c0d8e7e 0x1562606cc0d1466 0xec1bc4c0f8c02)))) (q (q (q (w 0x304e52587f49823 0x9c260ac2311731 0x305e3e088131636 0x221a60cca4b0f51) (w 0x1dce3f1864b0ee6 0xa0a60dc0370505 0x220c3fc4c1d83ea 0x30865b8846e983f)) (q (w 0x2f9a611c0790241 0x112404f4c25856e 0x30a615b8a38984f 0x11ba615c5ff0ab1) (w 0x30be2ae8c2d86aa 0x11aa618c6710e39 0x1d640024c33899a 0xb045ca47598eb6))) (q (q (w 0x2b5c0a78a0e8eb7 0x204c2364b958d3a 0xdc5c3476b8ed6 0xadc6028c250506) (w 0x2cc34c4b8784aa 0x30de44187ac986b 0x240261ccbbd0905 0x2ac5b24c3b8a06)) (q (w 0xa0c01b8019015a 0x2d9612a82b7184a 0x2e1a5dcc5d91771 0xa5a5c3c1410332) (w 0x1b6439a4c3d8642 0x2ede0a08bb6987f 0x28b4620c44f16dd 0x13444704c4393da))))) (q (q (q (q (w 0x187418e8bde988b 0x311e38c871d0416 0x2e22624c12d123d 0x27b2625c1dd0df6) (w 0x2d6c5f54c4d885e 0x1a6c0a0818f0582 0x67412a8b62989f 0xdd42ae4b638282)) (q (w 0x640b68b2a98a3 0x314e33b84829657 0x1a4412c873d1655 0x1a84363828304fe) (w 0x2d0e5a187e29657 0x5040c78c050eb5 0xbbc379475b8d42 0x315e03e809a98ab))) (q (q (w 0x1f6a3c5c8950f15 0x31345934baf975e 0x7543044b27872a 0x17643a286650dca) (w 0x27403f8448989b 0x4cc46f4c59812a 0x18c03488c118b2 0xe441ca896d1776)) (q (w 0x25ec4c08ae712e2 0x6743a5873f0432 0xb1455b8bb712fe 0x5d415e8b370586) (w 0x147c02f837d0282 0xeb41aa8b609183 0x3024118859912ea 0x22b40c987f31296)))) (q (q (q (w 0x10bc573881d12d2 0x113c4bd898116de 0x25fc4b8874b0e7e 0xdf40ba8acf12de) (w 0x15cc24b849d0aea 0x2744614b6195ae 0x25345dd806300d2 0x230e57389851326)) (q (w 0x18c034809d11ad 0x30344e789671776 0x27446548c39186 0x27b45dd806300d2) (w 0x125c461849512ae 0x66439f874b094a 0x5d46278b63041e 0x106420683d306fa))) (q (q (w 0x29bc25284970736 0x230e1a7805f0282 0x18c034809d11a9 0x6744b2820f1776) (w 0x23da46ac14102ea 0x23543ad8b638266 0x273402f834f06fa 0x23545738c0c91ab)) (q (w 0x23561be8175132e 0x28e434c80ef08c9 0x7d40ee82d105aa 0x9540cc8b6d0506) (w 0x29bc46189f111aa 0xf44206841916c2 0x125c252839b07a6 0xd3c35881411182)))))) (q (q (q (q (q (w 0x127456b857500be 0x2d3c57389809183 0xe6c4bf8971082a 0x125c2528b370586) (w 0x1ac40ba88c10d8e 0x15cc02f834f06fa 0x1fca460cad70aee 0x13445ea48c3915a)) (q (w 0x23dc5b0c0c111ab 0x27c42798a33023a 0xb5437082dd13c2 0x28aa627c51f0dba) (w 0x154c21785db0cc2 0x22b43f9884f075a 0xd742cb8c41103a 0x25945078a33172a))) (q (q (w 0x1ccc4f089f1139a 0x19f435f869b0d3a 0x31763f98c0898b7 0x317e42188570aa5) (w 0xeb4620842f1819 0x2eea630c7f5103e 0x1d7c2f6800500ca 0x7ac44a889110ce)) (q (w 0xf1c13687ff1006 0x30c26184cd0cea 0x11ac5d38553017a 0x1f044098851182e) (w 0xd742cb8c611142 0x2594507844f172a 0x26dc51189f1139a 0x1a6c34e89e1128a)))) (q (q (q (w 0x310460a8c0c8ebf 0x210c44187af1046 0x165c1d687fb0ff2 0x4b448e47c186ba) (w 0x1fee03880968ff3 0x156461584651895 0xddc1bc803b0012 0x2423286989007)) (q (w 0x17fc0ee816f04b6 0x1bee2ab855d0df6 0x302c4f38b6111d9 0x23cc21787c090a3) (w 0x2fea3e0c8dd1596 0x1f0406084d111aa 0x23560348bba8f83 0x255c24a89ed1196))) (q (q (w 0x1ec42887c11197 0x1a6462781dd0102 0xa401881030546 0xa615e814102ea) (w 0x1bf434c825b0221 0x2dfc59d81190242 0xc602f834f0282 0xc403dc7c110a1)) (q (w 0x119401487fb1196 0x1d2c20c840d0012 0xf2440186fb0e7e 0xdf41fc875f0ff2) (w 0x17c1cd83d102ea 0x98c0c98199092e 0xd3c2b985751182 0x3052014c1410d62))))) (q (q (q (q (w 0x2c9c4f38c09178a 0xdf424a895713da 0xa8e09688fe8063 0x4b448446fd9776) (w 0x214609689188f83 0x40c03187c10dfa 0x2c8c018807b1676 0x1cfc40186fb0052)) (q (w 0x98c0a087f90e96 0x1d7c1e883c90332 0x17c1a7839b07f2 0x23040c98575092e) (w 0x15cc358817506fa 0x3840814029857a 0x220c41184850063 0x2e645ae87ad0172))) (q (q (w 0x8c428089d500c6 0x278c37d8bbb0b32 0x1d2c39f880313ba 0x2a1c4f089d112aa) (w 0xf441fc875f0052 0x5d424b839b0792 0x17c1a7837d0282 0x64c0cc82bd04c6)) (q (w 0x1ac42b985751182 0x10542068c5a8053 0xa436384970736 0x17c1a7837d0d62) (w 0xaf40c985770ae6 0x1ee34d87f88053 0xa41e984970735 0x17c1a7849d094a)))) (q (q (q (w 0x1bee45687a68053 0x4b448146fd8f96 0xdf40ba8ae70ebf 0x125c01487cb965e) (w 0x23063a586689007 0x247a4a2c33314f1 0x247a4dbcb7d0642 0x210c41289e194ee)) (q (w 0x26641be89b70fa6 0x1cfc62449b793e6 0x28b446a88d6950f 0x4044b388c1013a) (w 0x2d3c1628bb7139e 0x10644018a870d8e 0x125c1cd8415081a 0xd3c1be86b102ea))) (q (q (w 0xa42bb857300be 0xa603d87f9094a 0x1ee17d80c117ed 0x200e1be817515cd) (w 0x4f4496835d174d 0x20340e785eb086a 0x225c41b87b510d2 0x18ec30e887110ee)) (q (w 0xba4095833507fe 0x1c642e583df03d6 0x1bc437a85250e3a 0x227441d884f1162) (w 0x207441088ad1126 0x1ed628386cb090a 0x1bc2406c3290e39 0x125c48648698bba)))))))) (q (q (q (q (q (q (q (w 0x2f7a543c50110ef 0x82c33c861d027a 0x18ec174826707fe 0x1c6451e85cb03d6) (w 0x223437886f50a4a 0x210c44e883b1162 0x208441288ad1126 0x113c6208bd5103a)) (q (w 0xe6a565c4cf0d96 0x105424b8b23894a 0x2a1c565887696bb 0x21de014837d0ac6) (w 0x21dc543c49d1215 0xb7416d869890ef 0x2d862808aca85b7 0x187243bc12d10ed))) (q (q (w 0x21c43dc81cf1782 0x225c41b8335065e 0x20044038719147a 0x224c1e3889d1162) (w 0x208426984c5115a 0x1b2c24287b5103a 0x2b2c496899d13b2 0x21dc62443358a0e)) (q (w 0x1ee6074891e8f6b 0x113c1be81751872 0x266412589e313e6 0x24b654d852490ef) (w 0x3844cec0630205 0x12145f780b913b3 0x204c40e87f714da 0x20fc45088ad1126)))) (q (q (q (w 0x10bc292883d1076 0x2b2e5a2847e907f 0x1fea5cac2190129 0xb4c1874b9980f2) (w 0x48408d81ef176f 0x1afc61a4bc18136 0x7745dc810304be 0x5041078093037a)) (q (w 0xcdc39e40938e8a 0x5040ec86e1033a 0x24445d088fe837b 0x2f4c049809d00ea) (w 0xde45e0807d0c0e 0x50459d8b990032 0x119c3a282630dce 0x4cc26788d9073a))) (q (q (w 0x97e03980188127 0x106427980931175 0xf4c1e483d1081a 0x17c1a7839d0736) (w 0x4d423386e70a3e 0x2cee25289088127 0x15d43da812d0126 0x246401486b10ae6)) (q (w 0x24e09687b50e8a 0x1ed614c8b910905 0x24e0968093150d 0x1274543c12d1215) (w 0x1bcc44188a49783 0x2cf460a86710f5a 0x24a3d6c5dd05de 0x4b44804093892e))))) (q (q (q (q (w 0x2fde453886897bf 0xc4a049c09317bd 0x2d940de8bfb83ea 0x5045c3819316da) (w 0x15d402f834f0d62 0x97a5b2c6a10aee 0x97e14281cb04b2 0x23545dd8b751191)) (q (w 0x2b9c4f1874513ba 0x63c0cc8955130e 0x239a464c175041e 0x5044648c050266) (w 0x106420683d306fa 0x274402f834f0736 0x129424e89bd092e 0x85c59548c98126))) (q (q (w 0x640ce8169041e 0x9fc141825904aa 0x5a6350814117d6 0x113c4f98b351311) (w 0xd54449881508d6 0x182437c855d1146 0x1cf43aa86650bb6 0x1b9c124869104ee)) (q (w 0x291c4f3427785c2 0x120a304c49513da 0x207c304844f0062 0x313437a889f1142) (w 0x1a64016816d0d92 0x1274373801908ca 0x29bc1428147099e 0x27844cc40318d42)))) (q (q (q (w 0x294c4864665973e 0x22bc33289f31312 0x1be444f88a1103e 0x2d5c5e987450bb6) (w 0xc4004837902e2 0x63c0cc8277050a 0x5d40e8820f042e 0x1a8424e857506fa)) (q (w 0x232426782e107a2 0xf2420a840d02d2 0x125c252839b07a6 0x1b14049814114de) (w 0x15cc2bb851f0dce 0xa4358834f00be 0x2f9405984648063 0x77416a82d10d32))) (q (q (w 0x50412a8b6d03ea 0x1a842ba834f0d62 0x199609988f884ef 0x20563a28b2d173e) (w 0x7740fa81ef04bd 0x20543aa873d05a2 0x301413b819d1586 0x10340b488c90062)) (q (w 0xf4c1e483d1082a 0x29bc35084a50736 0x125c362849d0126 0xd3c1be86b10282) (w 0x147c2bb857300be 0xc52018c0290dce 0x2602049c31103aa 0x5a60ba87cb136e)))))) (q (q (q (q (q (w 0x5a60b487cb13c5 0x12545938c0913cd 0x1fd440f8c431882 0x1b2c37a889f1142) (w 0x5a212fc4cf06fa 0x12941cd84150e66 0x1274363867d092e 0x5040ce82c5161e)) (q (w 0x15cc02f834f0d62 0x252a0b4c0310aee 0x2d84567897b107e 0x1f0a13bc4cf0a02) (w 0x25c4304895704d6 0x158c365825f04ee 0x97e267849706fa 0x28445168ba112cd))) (q (q (w 0x133c12f8981139e 0x19cc5b7425f894a 0x224c42788210a9a 0x9de45588b1115a) (w 0xaac07083351215 0x1b2c13b871d062e 0x14042ee8597029e 0x27544f189dd12aa)) (q (w 0x97c4b789d1137a 0x10542068733176a 0xe6c1e983c907f2 0x1a743508497094a) (w 0x1274363867d0d06 0x1ac42b18193057a 0x15cc02f834f06fa 0xa437385770aea)))) (q (q (q (w 0x1b2c55d42778062 0x156218ac5010623 0x200c4c343359822 0x125c4e84609893a) (w 0x182624e86090d8b 0x121c39d84151645 0x18244f14487869e 0x2e7c4654609893a)) (q (w 0x1f0e24b8101013a 0x1b1c34e86a104bd 0xe6c20686690f86 0xdf43588497094a) (w 0x182410c8175069e 0x63c02f8217090e 0xc413b8169041e 0x1ac42b985750aee))) (q (q (w 0x1b0412f47c38052 0x260212fc69d0d42 0x97c36382c310ee 0x12941cd840d0cd2) (w 0x121c30487c3092e 0x83c10b818f093a 0xa4018827702d2 0x15cc02f834f0d62)) (q (w 0x280a014c5770aea 0x10541cd40318946 0x2ecc33e84a50e66 0x6720b4c34f0d8e) (w 0x85c0b482bd058a 0x17c0a08031090e 0x97e552826e82d3 0x9de35082b70d8d))))) (q (q (q (q (w 0x15dc2b986b102d1 0xfbc2ac41698052 0xa401844878aba 0x6cc5e283b08c13) (w 0x1f0e2ed86448d83 0x1f2e37c8bcb08d5 0x2d745b2480386ba 0x17c1a7814114de)) (q (w 0x18243a389fb0e7e 0x6ca40ac02902d2 0x10cc034864b16be 0x176c0f98099119a) (w 0xd40ee803b0ab2 0x2d5c0de8379005e 0xf2420a840d0832 0x1294547839b0b32))) (q (q (w 0x1eb44fa869d092e 0x66424e881512e6 0xd3c358814102ea 0x15dc2ba857300be) (w 0x68c39f8a0113f6 0xa43a289fd0462 0x6f60b486090e8e 0xf245ab86070669)) (q (w 0x125c24e84a50736 0xd0a19ac69d069e 0xbbc4878321175e 0x8c4500817512e6) (w 0x1ec40d647ad93fa 0x1bcc0a388a9102b 0xb8434886c9050a 0x10342ee8b2b0e7a)))) (q (q (q (w 0x16644fa83c9082a 0x129454783350736 0x1a8453782c3092e 0x74410782170f5a) (w 0x5d40de898b033a 0x17c1a786b10282 0x27ec2bb85750ae6 0x8c40d1873f1402)) (q (w 0x1d1c014874513fa 0x243a0dec1690c12 0xe7454743358642 0x136c03d47ad8052) (w 0x2086074890e80f7 0x113c0ba824b1872 0xd743b6846a907f 0x23ac4fa84db0bba))) (q (q (w 0x20fc4b9875b17ea 0x5d424e89d3089e 0x15d42b9837d0d62 0x27ec3a289fd0aee) (w 0x64c4c5873f1402 0x10544e081bd12b2 0x1d1c4f287ad0736 0xd3c01481690c12)) (q (w 0x494487416980be 0x125c0b441bd91d6 0x15ce456884e82d3 0x15322bac5111019) (w 0x2f2c37a46098cea 0xbec06084db14da 0x19a41f586628eb7 0x15a433687208edb))))))) (q (q (q (q (q (q (w 0x203630687188f5b 0x22aa41fc4db08d9 0x2b4c32448778ae6 0x232644988b0913f) (w 0x1ac42d187510d8d 0x7440ea833c9197 0x167429d857e91ab 0x18bc0ee496f8d62)) (q (w 0x26de5b883b492e3 0x1bcc4e8cb2910a5 0x306c61249d58aa6 0x2a4c23649e184aa) (w 0xd542af4a539482 0x2a96560885a94df 0x136c3bac7750de9 0x120a561c6cb1583))) (q (q (w 0x2c9e2b78b239546 0x75412b81710501 0x2cae450885c9653 0x2cb602e805f0559) (w 0x18da5aec14704fd 0x304c1d84b5f882e 0x185c30c8adc96c3 0x2dd6339856c96cb)) (q (w 0x15ea5c3ca4f0761 0x224c43f4ba18a76 0x2ece42f8645175f 0x15aa5e2c87b0c91) (w 0x2a4c2414bb39766 0x2fae227838314da 0x191251fc511147d 0x218c2b64bf5949a)))) (q (q (q (w 0x209641286751086 0x1ed2605c66d0ad1 0x1bda3dac483104a 0x224c42948259796) (w 0x3036580854a90a7 0x217a608c5db0e19 0x2a4445548c99192 0x218644188609157)) (q (w 0x15b4409cb2b1025 0x113c5ee846e9523 0x3cc35e4b2b873a 0x1bee37d885a8d7b) (w 0x50410780f1033d 0x1bca60bc2a90556 0x17744ea4c1b8bba 0x317c40c49d586ba))) (q (q (w 0x215644188549033 0xa1414182d117f5 0x310e069827e97f7 0x192c3fbcbaf0fed) (w 0x2ebe0348433076a 0x2e438786910505 0x312e235846f0982 0x51c3488c110aa5)) (q (w 0xaa2144c2890506 0x2dd42414c118332 0x313e5a38a40989b 0x15ba5aec0b916b9) (w 0x17c438646fb8df6 0x275c22789e898b7 0x27b41c189c893d3 0x15ce2b9881c98bf))))) (q (q (q (q (w 0xe0c1ae84830a9e 0x844578481d8a6e 0x14446278a3e95e3 0x20fc47a4a3f81d2) (w 0x15fa630c0b901a6 0x29ec3254c6380a6 0x1a3439a4c658de2 0x19fc34a828098cf)) (q (w 0xed2635c55918d3 0x1a541424c6d8866 0x1d9c0024c6f8cfe 0x31c60f9855e8ecf) (w 0xab2639c0690769 0xe0c3da4c758336 0x27cc4e7844f18ef 0x24624f1c99913c6))) (q (q (w 0xcf263cc99301d2 0xca453a4c7b85a2 0x2c2619c8b0894eb 0x1be263ec4db0de9) (w 0x28344ef85dd09b6 0x1aac0b6828498ff 0x320e30587349903 0x31fe35586ad18fd)) (q (w 0x1cd4642c21b0551 0x321e35c86d90672 0x95451c82170559 0x322e29b856a9913) (w 0x28e2608c6bb1821 0x322463d4c8d8d76 0x30741424c7b9472 0x2400380f6983b)))) (q (q (q (w 0x323e61083b081ef 0x32460ba8317054d 0x1a62649c60b0e79 0x136c53a4c9585aa) (w 0x1f943f14c9785ea 0x1f96219864a8fc7 0x15b264ccb091471 0x120264dc3830a6e)) (q (w 0x14442ba8c9d968e 0x31ec1414c9f8d96 0x1ae464c4c7b84aa 0x328636586f49933) (w 0x328e3068383164d 0x329612a8c8716b5 0xec2653c0ad0d31 0xd7442dc85b1186))) (q (q (w 0x16c15448c39936 0x217e449885e9953 0x155a35ec28b0d79 0x20fa449c5f306d6) (w 0x113c5294cab8182 0x32b6305858294a7 0x32be23f8383142d 0x2b2e45885111595)) (q (w 0x11aa658c6cb13a9 0x1b2c38d48199032 0x32d636585749967 0x1cec39b862b1771) (w 0xa4c18b8736996f 0x265a65cc6710d92 0x157a65dc91d01d2 0x32fe3858cbd8d1a)))))) (q (q (q (q (q (w 0x1ce639c86850e75 0x1cee48980e9131d 0x33064e6835d141d 0x330e01981f702e1) (w 0x330a5c0c0571701 0x50c1304cc3827e 0x17662ec86e484c3 0x14f231ac5d50c69)) (q (w 0xd3c1cd453d86a6 0xdde1a683768737 0xde2232c35108c9 0xd341bd4379869a) (w 0x6760a0819c86f7 0x67a0d0c1410341 0x175431b419f8282 0x18162e986048c6f))) (q (q (w 0x5c2303c5d30c0d 0x4fc0b74171827e 0x5ce09f817282df 0x30a2372c6a11849) (w 0x1a845b64c258d6a 0x9de35a827696db 0x2d7a578c13f15e1 0x172c2f74b5f8baa)) (q (w 0x17b62e585ec8bdf 0x6122f5c5cb0bd5 0x4ec0c441858276 0x4ee09d81868313) (w 0xe320c3c34506d1 0x4e40ab4369868e 0xe362e6861e82af 0x18821b3c34506cd)))) (q (q (q (w 0x173430e461f8b9a 0x14e62e785388c3b 0x56a0acc13902b1 0x2524592415b8272) (w 0x2c963518b788c43 0x27825bcc6a31855 0x1aa462849e1856e 0x30ae2c48c9a9853)) (q (w 0x32fa61ec0e91879 0x1aec5f24c518d46 0x174e2e98b5897cb 0x32c2594c1db1651) (w 0x14342024b598b26 0x2d9e3548b66880b 0x27525d7c233175d 0x1a8463f49d58b26))) (q (q (w 0x326e2c68ca298ff 0x196a5b2c5cd16c9 0x1b6452c465b8d42 0x312e3538c4a94b3) (w 0x1582144c6a70511 0x1d9400241398272 0x1d763ae80048ac3 0x2a2002c7630009)) (q (w 0x1ecc0e740a98f02 0x8363de820c839f 0xf1a167c7d7059d 0x20041e347638ffe) (w 0x1e0640283c68ecb 0xf1a3d9c807078d 0x202c20543c79012 0x1ef641484b28817))))) (q (q (q (q (w 0x12ca3ebc82d0965 0x212429c44b39056 0x200642685388fff 0x14e2402c8470a71) (w 0x222c33c45399096 0x20264478678900f 0x1b5a33cc88d0cf1 0x226c36b480b9132)) (q (w 0x102e456840a8daf 0xb3a054c8a10151 0x22843de42cf9142 0x201e45088068f7b) (w 0x1f5a106c8830419 0x22540e747d79086 0x1d8e44a8762839f 0x1d923aec8970eb9))) (q (q (w 0x225c4024765912e 0x1dee448877a900b 0x1e623c2c8910f09 0x22443d047999122) (w 0x1fa644887e88f43 0x1faa3ffc8910ffd 0x21d400247eb90ea 0x1e0643a8780800b)) (q (w 0x1e4a3c6c8370f19 0x20dc3f64793906e 0x158641b85608fdb 0x1e723d9c8370f65) (w 0x1f643c7479d8fb2 0x1e963ec87a48f1f 0x1e523bec7d90ef9 0xf3c00c47958fb2)))) (q (q (q (w 0xd461a88018879f 0x621a6c34d0031 0xd3c00c47d9935a 0xd4e1a98018869f) (w 0x621e5c3cb0031 0x254400c43d587aa 0x20ae4d480189053 0x62416c99b0031)) (q (w 0x26e400c4837933e 0x211e4dd80189087 0x62424c9b10031 0x260c00c484b9342) (w 0x21d64d58018909b 0x62441c9a50031 0x231400c488b92d6 0x664718018911b))) (q (q (w 0xf5a00bc01707ad 0x341eb488f9252 0x4e00983d6801b 0x14f21ebc93d111d) (w 0x24ec3ec453d828a 0xd4e0a283528fb3 0x2002447c6a113c1 0x4f429c4801827a)) (q (w 0x201609e88048a73 0x20a209ec13d0ffd 0x24dc41547ff9242 0x20ae495882c9053) (w 0x210a416c92f106d 0x25244234837928e 0x211e49f88489087 0x2132424c9311095))))))))) (q (q (q (q (q (q (q (q (w 0x24e443a484b924a 0x21d649a8882909b 0x2232441c9231115 0x236c00c488b917a) (w 0x22365f282a68033 0x2a02448c599175d 0x16d432d489598fe 0x225e35c8a588cb7)) (q (w 0x154a40ec5891039 0x2bb41364899829e 0x9345aa489b829e 0x9bc0a688a1849e) (w 0xb40b848ad84ea 0x23161428c1d117b 0x226e5798a4b1135 0x3400980171369))) (q (q (w 0x3bc1a648e39442 0x3bc4da492981e2 0x1824136493d81e2 0x22a445187c910a6) (w 0x53c2ca85dd0de6 0xc8407482928c13 0x25ae35d857e92a3 0x1f5414949838326)) (q (w 0xaa24cfc8b71337 0x110433049a197f6 0x145c00949a58be6 0x7ec38749a98a2a) (w 0x84412349ab8c0a 0x71c0f68172935b 0x307418982829363 0x2b924dcc6910dc2)))) (q (q (q (w 0x17743f249bb9612 0xf8c56e47e5846a 0x15342a785cb03ca 0x25b41c1897693c3) (w 0x1cdc10f833a94b3 0x1d82576c6d9169e 0x12042428457070a 0x143c28587b2975f)) (q (w 0x25ec306897697cb 0x28441ae89ce98ff 0xca419089989947 0x32fe12589509963) (w 0x954662c1630509 0x19f44dc4cc78d4e 0xbbc17a88de9373 0x1a240c883509993))) (q (q (w 0x26ae4d5870a8d13 0x71c154833715e1 0x188c2d38a5b0392 0x29a2665c1930d72) (w 0x97e190824b04be 0x1532666ca651481 0x19b43e28ccf90aa 0x53c2ca860904da)) (q (w 0x182630486710bba 0xa02668c6d31575 0x2ca412b8037806e 0x334e3f383669653) (w 0x335613f8cc30241 0x29542a6866d0de1 0x11445a94cd79496 0x10bc1da4b5388a6))))) (q (q (q (q (w 0x336e3d881b499b3 0x19cc13f81470a9d 0x3376238846b0172 0x337266fc1f90c09) (w 0x337a66ecaa91496 0x1c34387828107e6 0x9ba66fc6850d16 0x2c6e5798aa91636)) (q (w 0x2d525e8cbf917a1 0x1cda5fcc17902fe 0x2ca41414ce18db2 0x13f458a4b2984ae) (w 0x109421683c689fb 0x29e0538106884b 0x1cca083c17d1915 0x1912216c60b09f2))) (q (q (w 0xf1a58ac5cb0b9a 0x21b42f74ce38986 0x148423645ef8f66 0x339e129829299cb) (w 0x28322a0c541100d 0x130c2354ce98b2a 0x33b6190891a99d7 0x21a677c3291235)) (q (w 0x5f42b6408787e2 0x1c7a679c53719e3 0x1c3a67ac3330a0e 0x1fdc1da4cf787e6) (w 0x14dc30685688fef 0x33ee0bd829499f3 0x289c00680131085 0x33fe2ed864299fb)))) (q (q (q (w 0x288a197c32f0e39 0x288e2e585d10de6 0x335a680c6cb1835 0x1bc2681c5dd099e) (w 0x1b3c37a4d058ba2 0x80c102871a9a0f 0xd241a2846a9a13 0x1d8c43385ec9a17)) (q (w 0x7942f64d0d8b96 0x34462e7854c9a1f 0x5042ea821b16b5 0x345633a856c9a27) (w 0x341268bc2030521 0xb9c6834d058b96 0x346e024856c9a33 0x322e10282011915))) (q (q (w 0x346a68ec4070ad1 0x188c3344d1b808e 0x348629b854a9a3f 0x348e1e283c30869) (w 0x34961f083e50aa5 0x349e2e885cd0e31 0x34a618e86d30e39 0x346a695c3e50a95)) (q (w 0x176c3854d2d8a6e 0x34462e58d109a5f 0xd32698cbff0de5 0x14dc4444d338076) (w 0x5c00988289a6b 0x188c3ab4d37801a 0x34ca69cc7370e7a 0xf7c5c24d33827e)))))) (q (q (q (q (q (w 0x21cc30e4d3b87b6 0x172c2e7854a9a7b 0x35063148b4e9a7f 0x1a9c18385f91571) (w 0xf6c1ef8a449a87 0x351643c861c87b7 0x2c726a3c6cd0de9 0x15ea6a4c2250456)) (q (w 0x350a6a5c6270332 0x4c4244d438e82 0x27ae4f58017001a 0x1c725a6cb4d0769) (w 0x1cf26a6c7db14e2 0x34a456e4d4f8d1a 0x3546228846a9a53 0x152a60ccc190361))) (q (q (w 0x100c2b649d193a2 0x5f429b858b020e 0x35561988b1c9aa7 0x238a6abc60b0e31) (w 0x5c221cc439087e 0xadc3508be7111e 0x356e31385809ab3 0x1ace35985a30912)) (q (w 0x7745ad85f90e19 0x1ccc346857a9abb 0x357e2d187450c46 0xa4399868d0af1) (w 0x1d142d18d5f0c46 0x35863ea88649abf 0x33aa6b1caa908dd 0x2b443d34ceb88a2)))) (q (q (q (w 0x289c00b8cfc95a3 0x33f64448810944f 0x2bda6b2c8b70e3d 0x2ae26b3c74b0612) (w 0x16646004d698e7e 0x176c2608b849803 0x35ae36c8d690e1e 0x35b60a1813f0501)) (q (w 0x301a5a6cb4d0a49 0x2e1266eccdd05c2 0x152a6b7c4cf0bba 0x29441494d719496) (w 0x86c0ce4d738fb6 0x14f26bac57f0af2 0xdc141453d8bae 0x175e10f8634806f))) (q (q (w 0x238267bccf71ad1 0x35de26084d115de 0x2ed26bcc6cb0e31 0x1fc0904d7b8c52) (w 0xadc6528d589afb 0x37460282829aff 0x1c340fc86e481bb 0x1cfc36c8ca51afe)) (q (w 0x18da6bfc2b70d42 0x133c5234d818822 0x34761c08d1c9b07 0x36161ac85e70a95) (w 0x361e42b8b0b08d5 0x362618f81810521 0x246a6c5c1830529 0xfec2b44d8d824a))))) (q (q (q (q (w 0xdf41d64d8f87fe 0x364e438838c9b23 0x15e40b4c1690af5 0xe6a6cac6af0e2e) (w 0x122e02e84150916 0xa0a6cbc0af0221 0x1ae461f4d9981a6 0x36763a7870a9b37)) (q (w 0x1c2a6cfc4650d31 0x22d438f4da18be2 0x369635d8c749b47 0x1f926d3c8810c91) (w 0xe6a3fbc4330fee 0x176c2ad4da9881a 0x318e0288c629b57 0x1202656ccad0e3d))) (q (q (w 0x274437c4dad8cde 0x15a24e8c2ef0bba 0x1c7a6d7c60f0702 0xca42838db18c1a) (w 0x36d60748a409b67 0xe0c51a842d0ad1 0x36de637855c885b 0x1f9e3ac87e7030d)) (q (w 0x36e61428c1d02e1 0x100c30a86d315b9 0x29c423f871f0e3a 0x2dd451a4dbb8e2a) (w 0x17d40b5855896eb 0x36fe35886c69b7b 0x26726e0c7151481 0x168c3634dc38172)))) (q (q (q (w 0xd7440c4dc58d62 0x15e4014857a9033 0x18345c78da28053 0x2a4c5e44da3946a) (w 0x14ec2ac4dc7946a 0x372e2d786c69b93 0xea42b64dcd8e8a 0x20ec37a85250cda)) (q (w 0x1c5452a8c0710c2 0x113c51a881f1046 0x2f4a1d4c383099e 0x176c6e7c59d0a76) (w 0x321610f8c849ba3 0x30926e9c19b12dd 0x32a612a86b51952 0x30aa6e5c74b1b95))) (q (q (w 0x16c0cf4dd59626 0x167429d80289baf 0x16743634dd98d62 0x7a46864ddb8d62) (w 0xdfc202840a9bbb 0x101653887150c26 0x1214205caa30ad1 0x17c45418dca9bbf)) (q (w 0x2b4c3214a838d3a 0x378e3578ce09bc3 0x1ce439b8c851771 0xd745814de59612) (w 0x37a629b85891bcf 0x11ba6f5c7f30765 0xc145f94ded981a 0x37be2278c9a97e7))))))) (q (q (q (q (q (q (w 0x12be25584af08d9 0x37c634e853b0d31 0xc4a304c2ef0c11 0x133c6854df383f6) (w 0x14041918a649a17 0x120c07489049beb 0x37626fbc349068e 0x128c4d14df98c16)) (q (w 0x9ba482c905025a 0x1c545b74dfb95f2 0x37fe22385329bfb 0x24144d94e018e9e) (w 0xe3e1c78578920b 0x9fa701c6b70c5a 0x1cca702c2bf02ca 0x298a703c6b70c46))) (q (q (w 0x145c39c40838106 0x382e03183b09c13 0x5ba706c0c104dd 0x266c4134e0f83f2) (w 0x205640a88589c23 0xa0a709c7c910b1 0x1d40814e158586 0x378e39f8de29c2f)) (q (w 0x373270ac6a11c29 0x182c2b44dcd8d3a 0xb7416b87369c33 0x2e3c45a831085bb) (w 0x38761bc855c9c37 0xc8c1494e1f964a 0x1192711c24b1c43 0x9e42ac4e25893a)))) (q (q (q (w 0x1ccc2eb87369c4f 0x5f457345d78d5e 0x36863518da095cf 0x181a714c24b100d) (w 0x14ec2ae4e2b83fa 0x316e3518c5a9c5b 0x2efa6fdcdfb08dd 0x10cc3244bbf85e6)) (q (w 0x7ec3034e2f846a 0x38ce11886489c63 0x359271ac2ef0df1 0x51c2ad4d658faa) (w 0x17160d185c49c6f 0x372a71cc195038d 0x5d40d94dcb8d3a 0x38f612e82ac9c77))) (q (q (w 0x1a4c2ae8e0f0aad 0x64c0e346938d02 0xd0a720c1671c7f 0x107c2994e43862e) (w 0x2e40814e4589f2 0x39263a78ad89c8f 0x34be2a584c11a5d 0x1b1a725c269100d)) (q (w 0xab2726c69b0e96 0x1ab41424e4f8326 0x88c1a14e5181b2 0x168c7264e53862e) (w 0x95435582849cab 0x59406582849caf 0x145c6a04e598d56 0x396e0fb816e9a83))))) (q (q (q (q (w 0x2de231810d016d 0x395a086c2b30505 0x35ea72ec2b302ca 0x35ee3a483c90876) (w 0x4c00680171059 0x35c41649db93b6 0x1fc08d4e5f8196 0x28c5aa4e6189d2)) (q (w 0xa446c482950632 0x2cd42908b509cc7 0x18da59ac3230d96 0x95c1404b51842a) (w 0x8e43314e6582ca 0x399e3888b7f0c4e 0x39a60c782390391 0x15e2735c6bb0551))) (q (q (w 0x69c1d84e6d8d6e 0x2e22737cc2b0706 0x1adc2c04b898d76 0xcc456e4e718c46) (w 0xec0b74e73865a 0x15645e981f51ceb 0x17c456c870b0d1a 0x8240c24e778e96)) (q (w 0x260a73cc5690ada 0x16346d74e7b8a76 0x4d409688ba9b5f 0x2f406187669cfb) (w 0x3a062678c069cff 0x7726cdcb091b35 0x1c3c38581fb05a2 0x2286450826e9d07)))) (q (q (q (w 0x39ea742c0d71839 0x33ec0ac4e7b8b42 0x1edc2b0879901d6 0x7a437c4cfb963a) (w 0x88420e863483d3 0xbe40f4826c9d0f 0xc3a0f4ca5515e6 0xda2744c1d103b2)) (q (w 0x128c4994e8b87f6 0x1f4c5c78a409267 0x3a3e53480e91d1b 0x23ee499812d11f5) (w 0x2072499c7db0685 0x1304529481d889e 0x329e16c8ca69d23 0x15b2591cb230ad9))) (q (q (w 0x23ec4a04e938706 0x1ab406f8cc491f7 0x25061ae854e81bf 0x331615980d7198d) (w 0x3a560b1802b038d 0x2725d0c1991741 0x2ac42404e97888e 0x3a660b58b789563)) (q (w 0x3a6e31186b7187d 0x16de0b285b718d5 0x16ec635c7450d8d 0x3a7e1f783789d3b) (w 0x3a8635787470d8d 0x3a8e36585010e31 0x29b2752c8af1575 0x63c6ad4ea7899e)))))) (q (q (q (q (q (w 0x3aa620b839a9ab7 0x1bc0814eab8af6 0x188c6ca4ead81e2 0x3ac612d82a89d5f) (w 0x3ace1fa81fd0c09 0x3ad60818077094d 0x3ade35a82bd0d8d 0x219275cc4eb0e1d)) (q (w 0x1b444034ebb8f92 0x2e8635d8ba09d7b 0x188c363867f1b29 0x11b275fc7450b46) (w 0x168c7574ec195f2 0x3b0e01d83789d5f 0x4f229cc34b0a71 0xd2c400413d8696))) (q (q (w 0xd2e1a588049003 0x35a2402c3f51c55 0xadc6544d698d36 0x38ae3a08e9a9953) (w 0x3afa06cc0d91cbd 0xacc6634e5f8d6e 0x357e35b8d5e998f 0x2fca014c6b10051)) (q (w 0x1ac46f84bf38d56 0x2a0e3a58a829be3 0x3992734c5a71cd1 0xafc72c4e658d56) (w 0x356e2d38d5a9cb3 0x33e274dc2b91d59 0x164c3f24cf98b0e 0x26e636c89b88fcb)))) (q (q (q (w 0x35ea67bc6d919ed 0x1aac2db43d387a6 0x337e33d8cde8b6f 0x3722f7c5cb0bdd) (w 0x1a7473b40dd8d5a 0x35763538d5c8d5b 0x10123fbc5930fed 0x1ae46f244058a1a)) (q (w 0x34e635b8d389af7 0x35aa6f2c5a71ccd 0xf242254d6b8e7e 0xf4428e444b889a) (w 0x1a1c2c0444d8a36 0x1abc6e6451b8afa 0x15f612c8e588a3b 0x33da083c58b020d))) (q (q (w 0xf7469d45818e7e 0x1ab62d786ac99ef 0x368a1edc4d707b5 0x108c2024d3b8a02) (w 0x35ae34d8d6a880b 0x2d4c73f8ce308d5 0xec4213842100ca 0x338e47d80c3075a)) (q (w 0x373626184cd078d 0x11ba5c1c5371705 0x19ec2164e599c96 0x10b642e881f0cfa) (w 0x399e3888eb30241 0x19ec31685170e65 0x346c5aa4e778cfa 0x9b410182c90146))))) (q (q (q (q (w 0x2df414a81ad04e2 0x92c3ea87b10f92 0x9b2101c8fb02fa 0x1f2410181ad03c6) (w 0x78e0be824b0f62 0x322c1058ad10359 0x80e083817d0b16 0x9468d80a30ac1)) (q (w 0x2944138854f052a 0x1ea43d38af31496 0x53c29b89050496 0x2b4647d817d0b16) (w 0x1f240f1801d04e1 0x20220f1c9050496 0x15841b386cd08a6 0xe8c1f1863d1a1e))) (q (q (w 0x153c2a689e10042 0x6b402281e310b2 0x1fb44338ad10362 0x354c4828b1d039e) (w 0x14dc0be858b0ada 0x17340a7824b0406 0x2022010c8fb020e 0x2022101c6d508b2)) (q (w 0x1fa4367836716a6 0x23ec1f18c031a1a 0x1d642288cd286cf 0xd9c36a82031012) (w 0xf8c31e81e50042 0x21642a7854d0746 0x17346a9890503c6 0x6c402281ad020e)))) (q (q (q (w 0x14dc0be858b0ada 0x2d9409e402191f6 0x7ac10582c90f6e 0x34143788a3d0e32) (w 0x295440387bd116a 0x294520881f171e 0x113c482825301ca 0xb243db40a591f6)) (q (w 0x28f438c81eb0416 0x295445a8d050de2 0x3ac241881f171e 0x1e0c3c28759070a) (w 0x3552083c8fb120a 0x1bc451e81eb0592 0x2e3c52a88b51a0a 0x1eda0f1c8fb103e))) (q (q (w 0x227469386f103d6 0xcc44038889115e 0x80e47d828d0592 0xf1c06281150fad) (w 0x29544038d0504ce 0x80c38e88af116a 0x11fc1bf83831002 0x1d842b0876703c6)) (q (w 0x23ec083890501d6 0x12cc08a8104820f 0x219c2f586130f66 0x7ac1648331039e) (w 0x34143788a3d0e32 0x78c52a88b50f1a 0x290440f8b8f168a 0x113c48280a5020e)))))))) (q (q (q (q (q (q (q (w 0xd5c1af835d147e 0x200444440a591f6 0xe0c072828d0ece 0x11fc2408a3d070a) (w 0x23ec482871514e2 0x1bd4052846c820b 0xd7c082889d1022 0x1872052c44f06ba)) (q (w 0x1eec43c88010bba 0xb2419881eb0cf2 0x1bd41bf8383051a 0x28f438c8d270de2) (w 0x29c4453847f0902 0x11ac4088b0b0e2a 0x29647d844f014a 0x11aa082c15504e1))) (q (q (w 0x113c1ae8107936e 0x73e47d87e6822b 0x37fa0f1c743169d 0xaec36341eb8e92) (w 0x2be413a42038d6a 0x1304170846d051b 0xa2198c70b0e1a 0x138c57743678c4a)) (q (w 0x16ec72644518db6 0x11664098c2a88a7 0x2154259ce6f0a9d 0x204440b8b13183e) (w 0x18f629b844f1792 0x3b0a33cc3ef0e21 0x155c3c6c55907da 0x37323dec5f11506)))) (q (q (q (w 0x23ec5e4846f1cfe 0x1f9e2dd82028faf 0x1fa61388e130a9d 0x19dc37a8bcb107d) (w 0x2dec2b547ed8ce2 0x15a61c185689027 0x282469b48678a6e 0x1b6435c8698936f)) (q (w 0x17e4183871093c3 0x137c27389b695a3 0x7ec7418cb696ab 0x26dc28a8b4f0c56) (w 0x2d5455f870b0bee 0x1b6449b8a091a82 0x2dee2758e669413 0x71a645c2bf1b31))) (q (q (w 0x144a669c06f0322 0x120a41ac765106a 0x94c14a4d0f8706 0x2f8c2354d3781ca) (w 0x2f8e52a8aa909ae 0x3126a9c2090c3d 0x355647d87590f06 0x27ca6ccc2bf1d69)) (q (w 0x247a283c5070a06 0x141e283890d0a02 0x1a626ffc62f0a35 0x2c82393c7270e46) (w 0x384e07485110666 0x23625b5cb6b1835 0x22e2098c8bb0262 0x4ae09881270256))))) (q (q (q (q (w 0x1adc2c185d512e1 0x92c1778b348263 0x22e639f8b4e8bab 0x133c2928a9b1481) (w 0x3940758d5492e3 0x3ab62758712966b 0x3ace10082090c91 0x190c32481e50bdd)) (q (w 0x43612a810c83cb 0xc8c1258d730685 0x227e44f871e9ae7 0x15341f185e115b9) (w 0x1c6275fc8fb0a9e 0xda2762c6d10a12 0x143456e4ec78fe2 0x1c2a764c8fb0a12))) (q (q (w 0x311a765c9ab0bfe 0x23ec5b24c4791f6 0x22b647d88ac96cb 0x1d625fcc8fb17f1) (w 0x23ec002475991f6 0x1d7647d875c800b 0x1d9a5a9c8fb16a5 0x23ec3b0476791f6)) (q (w 0x158647d85608ec3 0x1eea58ec8fb1639 0x23ec3db47bb91f6 0x2ebe47d8bae8f6f) (w 0x2b72694c8fb1a51 0x23ec6a44add91f6 0x36ee47d8dba9a93 0x39ca731c8fb1cc5)))) (q (q (q (w 0x23ec4504e7391f6 0x39fe47d8e7e9143 0x146247dc8fb19f5 0x123c4f74cfb896a) (w 0x6440e44ecd893a 0x16d45024ecf80de 0x1d44684ed18b56 0x277624e89dc9da7)) (q (w 0x26d276ac74b0fcd 0xab276bc0c901a2 0x38fc52d8073127a 0x4ea76cc6bb0326) (w 0x61276dc5610f46 0x28c68d85610f46 0x3b7e1c3856c9dbb 0xe1430e876110e5))) (q (q (w 0x3b8651a8b6f0806 0x1b12771c0e70901 0x317c50a46c59d9a 0x3b362dd85ab0b7e) (w 0x15ea772ca5b0559 0x3b9e29d81930b42 0xf1a774c0750385 0x62c0ee4eeb9cfe)) (q (w 0x1a1434886dd055a 0x5642b0879a9ddb 0x1b1c35789989ddf 0x1abc45c4ef18406) (w 0x3b5634d8ed49de7 0x227a77ac50d0e3d 0x10bc3244ef7885e 0x379e29b8de69df3)))))) (q (q (q (q (q (w 0x3bee35786b11435 0x5c006801310e9 0x10fc3304efd93f6 0x1d9c1e3443f8bee) (w 0x28c02483fb1dff 0x2904292802506c6 0x2104236846b08fe 0x22c445a8aa9168a)) (q (w 0x3c06280844f115e 0x3c0e210837f0759 0x2b7233cc3ed0cf1 0xb40e24f058bce) (w 0x19c403d4f078392 0x7ec0904f098eb6 0x5045f64f0b83fa 0x152a786c51b17db))) (q (q (w 0xad46444b6196c2 0x9bc0118eee9e1f 0x9ac2a94eef84da 0xe1473f88009e23) (w 0x1d743c34f138706 0x7440ec830c8f0f 0x2f9e1598be69e2b 0x300a78bc0a31aa9)) (q (w 0x187278cc4ff09f6 0x62c5cd4205840a 0x1ad415382ab1737 0x2e6c4dd4f1b8576) (w 0xad46404b9b854e 0x2c2439e4f1d81ae 0x38361768e0c9e3f 0x393a790c3571dfd)))) (q (q (q (w 0xacc06f4e4f8d76 0x3c8e0a78d8281bf 0xe6a792c6bb1dcd 0x166c2bd4f2780a6) (w 0x6d44ec82929e53 0x3cb607487b49e57 0x29636585010149 0x3bfa797c17d16f9)) (q (w 0x2972798c0e501d6 0x179456e4f338d96 0xaa46eb82aa9e6b 0x205640a854c9baf) (w 0x18f279bcaa31469 0xe0c1d64f3986ba 0x3b1e3b38ec69e77 0x155a79ec03906f1))) (q (q (w 0x40a73ac5591cea 0x3942404f3f81a2 0x11ac0128b349e83 0x245e0968916804b) (w 0x3d0e2808df50909 0x355426484d91805 0x9541544d558ec2 0x245c25189fa9e8b)) (q (w 0x29c45248a34922f 0x2ab41a149fb8e2a 0xa140698312955b 0xd745c14f478502) (w 0x2dd61c18b749707 0x31361c580eb1899 0x3d2636684c70de1 0xa0268acd150521))))) (q (q (q (q (w 0x6b27a5c67b0d16 0x184456e4f4d97f2 0x3d462c8863c9e9f 0x3bba7a9c92d1759) (w 0x3cbc13782930146 0x2efc60d81830496 0x1f5436582ef1746 0x22bc52a88b70f92)) (q (w 0x2e8a7aac3231e66 0x15843d14f5782ea 0x3d6e0a382749eb3 0x3d7621785010a49) (w 0x15a27afc44f08d5 0x304c1d64ad595aa 0x2b727b1c54b1ec3 0x177c56e4f658d9a))) (q (q (w 0x299c4cf4f678bc2 0x3da61888a65133f 0x1bc47b5cbcb1791 0x2d265a4880c9edb) (w 0x3dbe3f182e10685 0x22c4339885f0ad1 0xe0c306880d1692 0x3dc60a7826c9693)) (q (w 0x9b27b9c35d08dd 0x185c38c4f75849a 0x131c6a845058a0a 0x15b27bbc35d1aa3) (w 0x15846a44f7997f2 0x5441b2854e9ef7 0x177c67b864a9efb 0x1edc0bd876099ef)))) (q (q (q (w 0x3e06118864a9eff 0x28e27c1c2310685 0x1741cd4f858566 0xbcc11783429f0f) (w 0x1d5e3ab87349f13 0x192a7c5c0450ec1 0xc7458e4f8d87ba 0x302c52e4f8f864e)) (q (w 0x1aec2c14c0b8c1a 0x3e4e3cf813a9f23 0x3e5613a81491159 0x2882749c1751d25) (w 0x19b42b54917922e 0x3e5e306880d1443 0x254279fc0731e7d 0x140c533c0e914ce))) (q (q (w 0x3e6e07587609f33 0x6961a181a516f9 0xde2626c1831899 0x51c0e14f9d805e) (w 0x10bc2924f9f82ea 0x2f241ae8aa69f43 0x3e8e0618760954f 0x19227d2c14b1639)) (q (w 0x20a27d3c40707fa 0x31f2066c0db019a 0xc2475c40db85ea 0x34ac2354c7d8e9e) (w 0x100c6bc4d2b86c6 0x13726bcc50d08fe 0x13727d4c7811062 0x3a2c23f43c5878a))))))) (q (q (q (q (q (q (w 0xf1c7bb83689f57 0x1fc63b383698fe2 0x6c40da82010311 0x2aa42278ce49eef) (w 0x3eb602581b099cb 0x28727d7c6cf0de5 0x8d43254fb18c86 0x1aec35c8a1a9f67)) (q (w 0x174462a4fb5855a 0x159c38f4fb78b96 0x3eee1b18c329f73 0x3ef6175815304e9) (w 0x9547da81411931 0x13727dfc917056a 0x32c43a4fc1824a 0x3a1460e819b1f87))) (q (q (w 0xad412a8fbf1f6a 0x33527e2c9f71406 0x94458e4fc7860a 0x34c15a8b069f93) (w 0x3f3615a8b189f97 0x3eba7e7c6d91b41 0xdfc77f4fd185ce 0x3f2c4cc4fd386be)) (q (w 0xb2c4444fd591f2 0x3e5c6488db08597 0x3f5e0cd857e9923 0x2fc26484d91dfd) (w 0x7401181b48993 0x3f6612a8fcc89b3 0x3f6e2e885cf1111 0xfee1fd84030c85)))) (q (q (q (w 0x3f760a482eb04e9 0xcba6dacdb51201 0x1b441e3432f8da6 0x1c7c38e84031fbf) (w 0x3c4c36888889fc3 0x113c1ae83571fa6 0x52409c4fe3817a 0x20027f2c14f0496)) (q (w 0x39b27f3c7670fe2 0x3fa62cd86230a76 0x1d8c3f5837f030d 0xf8426e882f1062) (w 0xe0c3d98538830f 0x1ae4158453986fe 0x8b411387b68fd7 0x135c2638c02905f))) (q (q (w 0xbac1718f4c9fd7 0x3dd61748f749e9b 0xc6e18d83250f6d 0x2222192c3c10789) (w 0x73a1e2c7b70daa 0x73e236846f07c2 0x1b5635187090abd 0xb3614882cd1111)) (q (w 0x3f02147c28f0685 0x3142384c7811062 0x39243a782e11eb6 0xe147e948318be2) (w 0x39c73f4e4986ae 0xd5c72483c70906 0x280a7adc0bd089e 0x1147d64fc18a0e))))) (q (q (q (q (w 0x11c02081b0808b 0x3e32022c0450906 0x390a7c6cfa907ca 0xcc72d4e4385c2) (w 0x3e9c2558f8c9cb7 0x3eb613288889f1b 0x3f4e0a181410551 0xbde0a482f704e9)) (q (w 0x1c3c47784eb13ed 0x1b6439b867b0d6e 0x349425584dc9fdb 0x14ec3118f2889bb) (w 0x3b42414f298d6e 0xf1c3c484010a1e 0x24142278e7f000a 0xec2002c0bd0186))) (q (q (w 0x4da076c38500ca 0x15ba3c4cb1d0f26 0x3c441b4fef82fa 0x3fce34685569fe3) (w 0x78a05dc0bb0991 0x339a7fac6b70c5e 0x17fc0b74ce781ca 0x77648b81dc9fef)) (q (w 0x2d9a44bc917112d 0x245c4464b67922e 0x196e48b865a911b 0x2dfa5ecc91717b1) (w 0x245c6024b7f922e 0x2d5e48b8b56980b 0x2bc25dac9171769 0x245c5844af1922e)))) (q (q (q (w 0x2d6e48b8b5a9613 0x3262652c9171949 0x245c4dd4c99922e 0x332e48b8cca9377) (w 0x4a006c9170019 0x245c00b4013922e 0x26a648b89a8802f 0x3726aec9171ab9)) (q (w 0x245c6bf40dd922e 0x35ee48b8d7a9aff 0x366a741c9171d05 0x245c6f24d9b922e) (w 0x3c6e48b8f1a9bcb 0x3c3278fc9171e3d 0x245c5f64f0d922e 0x2e6e48b8b9a97db))) (q (q (w 0x222248bc9171dd9 0x9441664eed84a2 0x19d41058290859b 0x5f47f7856d071a) (w 0xb2e12882ca9ff3 0x3fee48280a30f0d 0x2c72776c6cf1dd9 0x321478f4ffd863e)) (q (w 0x2b7419588349fff 0x51c140432b9ce6 0x5c4254e738492 0x4944755001801a) (w 0x3e962b08fa4a007 0xeb2802caa91791 0x343a1fec40107fa 0x1aac6db50079526)))))) (q (q (q (q (q (w 0x15626dbc1650b62 0x40262d881610bea 0x262a805c1e91ddd 0x17d42ad500d94d2) (w 0x20d2807c5b102c2 0x12c633684b11a3a 0x40461bc80730395 0xf061e083c30a25)) (q (w 0xf0e3538ca50219 0x1a8c0f186511ccd 0x1b6438787110cf6 0x393c31a50138a66) (w 0x1c44208865101f2 0x19ec56350158a66 0x405e68d8e78958f 0x9b280cc0790079))) (q (q (w 0x188c5da501b8ce2 0x8bc2f0864aa03b 0x408603a88c6a03f 0xd0a716c5a11c59) (w 0x7861368eef03c2 0x3bbe17182eb1639 0x120a80dd01b0de9 0x5c4835023870a)) (q (w 0xa12812c013001a 0x153a813c143027e 0x49448850298a6e 0x1b6435c8ffea057) (w 0x40b607590229fff 0x2d6a809cb7f2025 0x4348138c1d1ffe 0x154a7ffc6a704aa)))) (q (q (q (w 0x594716502f8bba 0x2fcc7e350318d56 0x2c24602840897e7 0x6447e644098672) (w 0x3f3607489009f8f 0x404a819cc3b12e5 0x2aa421650138e86 0x2dfc80a9012a06b)) (q (w 0xce4741868303c6 0x1ae43a186d90e6e 0x3c457450158572 0x324068887495d3) (w 0x8e411f81dca06f 0x20e473f846ea073 0x12ac41a851307c2 0x408e07390228a27))) (q (q (w 0x40ee355816517cd 0x28ec0e182111809 0xaa4310807302c6 0x252435d81931c9e) (w 0x39e281ec99904aa 0x11ec2834e798a6e 0x2dce5b9846ea07f 0x4b4820c0c31ff5)) (q (w 0x30fc20d8518a087 0x2c245cd504599c2 0x23747e5894a9737 0x4c00c5047929a) (w 0x2492824c00d002e 0x2c660a181411632 0x222a7e3c2551f8d 0x1d403988cf0afa))))) (q (q (q (q (w 0x20844c5504b80de 0x24245e48910a09b 0x11142de8668a09f 0x3fc67f88996888b) (w 0x4146175815304d9 0x13ac3a18f0b112d 0x415612e8e4ea0a7 0x2dfa809cff52025)) (q (w 0x14ec55f857f031e 0x1adc27586a30b42 0x354c18f8b7ca0af 0x13ac8094d538c3e) (w 0x40060099000a027 0x393a82cc3651dfd 0x1ee44cc505b84aa 0x393c34a89828f73))) (q (q (w 0x77282fc5ad20bb 0x40e40e4506185be 0x63403781c2a0c7 0x419e104813aa0cb) (w 0x3c82834c6bb1e1d 0x1e9409d4f2186be 0x41b6288890ea0d7 0x2972837c6150e35)) (q (w 0x70a838c5690cda 0x71a839cb5b0422 0x3af283ac1950b42 0x14dc69550779002) (w 0x3b9a83cca4b1552 0x3b9e35d8e7b16be 0x393c1dd825b20c5 0x417e2de819320be)))) (q (q (q (w 0x81638d82050685 0x1d3c831c43b0a65 0xdf473d8912a0f7 0xd0a83ec4831a1e) (w 0x1d847f54d099a12 0x11bc23580bd0186 0x42065c3847ea0ff 0x420e0a18e4f1271)) (q (w 0x4172840c3832101 0x2004403505d8b4e 0x17c43518ff2a10b 0x3b1a7f9cda10b62) (w 0x7e40ee508787f6 0x6143d08c02a113 0x9bc0f38158830b 0x419c38f41e784e2))) (q (q (w 0x1d9c83b506796fa 0x41de1af835d1e42 0x4052842c7672109 0x414c5cd508b89d6) (w 0x136c17d8824a0a7 0x9544d048259956 0x4236251891a9343 0x4fc4918b6d1285)) (q (w 0x343c5518c2aa11f 0x3aae755857ea123 0x232c48c50938b56 0x242440e8b591226) (w 0x51c48882e101c2 0x39741418c7b093e 0x1ad43508b6d04aa 0x425638b891b1202)))))))))) (q (q (q (q (q (q (w 0x243a84bc4a312f9 0x14042889099a11a 0x77405782dea137 0x28ec33e815d136a) (w 0x644602810d04fe 0x10247c282a90316 0x28ee12a8a310d72 0xdf403185dd16c1)) (q (w 0x3c340e48a2d0a6a 0x286c2d588cb0af6 0x328c50889cf103a 0xaa407083390422) (w 0xbfc0c58c89190a 0x307424f8147180a 0x1ad43508b6d0506 0x427612a8e5d1476))) (q (q (w 0x2a14551caa31a1d 0x427e1ce897714b2 0x4276847909d212d 0x307451987471af5) (w 0x2a0412a8b071476 0x13ac19c8e82a143 0x2b5c6f187430db2 0x42844be898112fe)) (q (w 0x3f0256bd08f213a 0x30140c582a90672 0x28ec35a86a10506 0xf4431a4fc184aa) (w 0x427634c873d08ca 0x42862ad88050079 0x11ec56b8fc12065 0x2c2256bc4f9211e)))) (q (q (q (w 0x1ae415481c303de 0x217452a88949f83 0x1d24305856b1452 0x285c39b873d0a6e) (w 0x3f040ba8193054a 0x1cc0b1828504fe 0x39745068255127a 0x301c42e48958d72)) (q (w 0x285c0ba8c2b06ba 0x128482d82ad1396 0x28bc26d82f5112a 0x283435c89b91ffe) (w 0x397412a8a3111ea 0x2cc42148958172 0xb5429e8ea10d32 0x309465481930376))) (q (q (w 0x39745fd89a10626 0x1a8460e82830d6a 0xc4e5b6816304aa 0x246a44ac4a31129) (w 0x428e4ff8ea18a06 0x2e4145862118f5 0x14f461a909ca14b 0x26843a28c850326)) (q (w 0x32645848d7b1e3e 0x58c85289b91ffe 0x1ad43508b6d183a 0x95472e88952146) (w 0x13e405c847b08ce 0x268484b90329343 0x2e4847909b15ae 0x2c1c84a8a2e9343))))) (q (q (q (q (w 0x331464f8a2e95af 0x30d6070893d1236 0x272c1ae899d2101 0x30d482d8a170942) (w 0x321672e8a0d089e 0x11ec2338c351b32 0x331605c89a1089e 0x19b42a784a51981)) (q (w 0xc5c51e871d141e 0x2c1c602818b0552 0xa0c35a8e5d211e 0x2db40a382550d42) (w 0x33042a74b078172 0x4cc4874d7b941e 0x4cc00c4d9991b2 0x128c07880ef10ea))) (q (q (w 0x292c45a8b071fff 0x384520881f171e 0x1a845b68c7b02c6 0x268405c8cc50d6a) (w 0x2c1e84b89a18e2e 0x2c1c5efcbdf12e5 0xce431049a19342 0x30140c58c890552)) (q (w 0x1a845b6828302c6 0x9541458a3b0d6a 0x285c8488a8e8c43 0x9fc7e081750326) (w 0x38449e807302c6 0x3974506851f04aa 0x14dc81a8bc8960f 0x307450b872d1396)))) (q (q (q (w 0x2e6c82d8ae50942 0x283447a84db160e 0x113c37383131462 0x1cb605c8e5d04aa) (w 0x28c4583c93d1931 0x42943a683c2998b 0x58c66286b50626 0x1cb45408c1d050a)) (q (w 0xc4e12a80b9112a 0xf0e47a813313fd 0x14f434c80b306a1 0x2c2465482a90326) (w 0x58c85289b91932 0x1ad43508b6d183a 0x397431083130786 0x2f7a189c0b904aa))) (q (q (w 0x268418983c3a12e 0x25ea189c0b9211e 0xd7484046218bba 0x40c4e5851100c6) (w 0x283422784a115ae 0x3ad482d8a171cba 0x113c23d8467186a 0x2256288891a8e5b)) (q (w 0x1cb21f0c3e11f51 0x1444846472d81a6 0x23d409989ff190a 0x2b5e13e90729343) (w 0x28340a38de71515 0x28bc56b903b17ce 0xab433d891b192e 0x285c0378ae90322)))))) (q (q (q (q (w 0x35c065905b136a 0x250c12a844f186a 0x2b0256bc13313fe 0x2682560c6cb05ea) (w 0xc4c39688f515ae 0x250c0698a3a8e5b 0x363447a472d8e5a 0x210a396c72d1343)) (q (w 0xce47f88907193e 0xaa407080ef01e2 0x30140b1818b1912 0x3f2c645908f16da) (w 0x1ad412a828b01a6 0x184c75f4a3b8d42 0x2b5e33686d10c2a 0x28ee396844f1475))) (q (q (w 0x2f7e5b681631ffd 0x2f9e2888c4f0ae9 0x3e43968a3b17bd 0x30d619e8fd297bf) (w 0x4cc627c4a31df9 0x641ea83cb079e 0x64463d80d70196 0x1c5c5ef82ad0282)) (q (w 0x1cb435086b504aa 0x2d6c5fd4c859476 0x1b2469a4c978506 0x1a644db87ed1022) (w 0x20dc26d883f0abe 0xf2c1e7834d109a 0x1a2400c835307aa 0xab40c88141089e)))) (q (w 0x7740fd80cb01ae 0xb8413e82d116b6 0xab40a08c9720b6 0x1a8461286b51912) (w 0x1984aa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,465523892145839736004465362548655567052806),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,338952644197071636083433308333642642792468),(16,59488956659663841706005026728650768388),(18,462799306899207946952516221462738133770261),(20,9187550532977523703905),(24,139654687866976),(27,9002857885867424759941),(34,846840451219166216171825692679),(61,562996686222671901),(65,66498963782544987180384389),(67,887303695062114436),(73,138551150149788),(82,314474552489432276285918879799),(83,10404368998033204142103),(84,126033542186047456325828627),(91,8080475631340185878675),(93,262471398990104467994314973190),(102,8412530535465772695652),(106,81919253839900),(108,99515802632276),(109,1711436586065502237),(110,64382089111547529435299997),(111,7859137233649826865285),(118,99135754523020228232028167),(123,117659959222405),(130,11363649242107861958661),(131,257519336601526065335468851208),(134,9002857885317668872340),(138,257522056942897136030431387656),(149,10470162529),(152,631419243840446821342454792354),(156,28318010464902690997973752619012672195767316824068),(157,10847144907794660253702),(158,218259904036963),(171,10773132750418941878276),(172,10773348923201055662084),(173,10773348927599370608644),(180,616568497283720817802066059390),(183,810742502202318980),(184,1026915284316102788),(185,1026919682631049348),(194,17614096554156082120619037040904036358),(195,1382790498649770401601173323471359296974061572),(196,10847144912193109417990),(206,819750800968704134),(207,1035923583082487942),(208,1035927981531652230),(210,792375319181330021054232731685),(222,15033663584),(231,56494218272293882079899336603882012676),(238,102266259734690),(240,435612606965043339685143058709363996901382),(241,9408979023553500029150),(242,500916249433740747871160036878566971506754),(243,762659319474213650280250245124),(244,15385147558008279416877),(245,9408924968812025708689),(257,9445854496202495025321),(258,63478060952964682481458105457817665596),(262,128452426897000134244352014),(303,3210003715043230998548),(304,837769598330101906),(315,1153058409375260853),(319,846777897163456660),(324,59155838735741777352989303377482260548),(326,1535760461839237140),(327,11806186453391546572823),(337,11275083816),(339,855785096552431766),(343,828761848849604741),(357,15237452002731642806327),(358,124833028297934009629335590),(359,126035017979635242799349786),(365,9076897086833086128283),(366,9445881518899099820187),(379,11363433064927097757716),(392,1720444885033271351),(393,455617249048735229557155987477),(394,14093884498192760496183),(397,1783483730783207455),(402,12839492374438441771036),(405,144295676237479092629783422816950273032236),(407,1720444882952609823),(408,42540427933790804630471768255534235668),(410,123151745278007),(421,216060880781411),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(435,75264524646616316440600673),(436,4549814825290597219311190835733957231352758278),(443,1026937276964864197),(444,954875284611965060),(445,1026937276696404100),(454,13503584177088541343790),(455,74357719601440902302261449),(461,963883583378350214),(468,2535556245424471096730552237522982),(480,12913288357932668919838),(481,1474612),(482,8377615646859404097766704512614444),(483,15053020595190753755202),(485,923326993851793540),(487,932334193106534532),(489,77078319244940828349309135),(490,986377388634980484),(491,119860593524899),(493,14021056788617746849869),(496,2515281263158786803703399991230492),(509,13577312604388730724423),(510,12101532538946816909380),(514,15237582624165011775561),(516,5172487397643522999219932435292308),(517,12654961887705280823366),(530,123314603042287727034376258),(534,69125048709097630798008525841526046793),(540,1117025213370474697),(543,77380587593335931865243849),(546,77380144857960215047700649),(549,1080987069898621072),(550,139653010940118),(552,1153060607526084765),(553,9335174032860353331369),(556,12581143384562709635110),(562,981902380739747986),(579,9003056068993060806820),(581,122608969900183),(586,704584),(599,1531276106215890964),(600,3992004913288940323454209287984094064637657118),(601,487343506729484181095382454188539709521961),(612,2150165700526935801809428260470790),(620,10920940892388331790341),(622,59157704398011392666285937046048768028),(638,1720444883154198590),(642,14093884496543895789647),(643,139652338819167),(649,31058314884524870678572741831332925412393342976006),(653,1071984270166769830),(654,1148554810352246968),(668,2150183035919168982243682177048642),(670,15436906723),(672,126035018191326966817792050),(685,1062977070777794724),(688,1823994134176776196),(692,108202919607636519910301769),(697,2924887),(698,1720444884831887391),(702,125906229469331),(704,9408979025203169960124),(731,71335072871375771826299049),(738,9150634525732254580777),(745,623994324093810174514053849224),(746,4686035998005652791334),(747,633902378359608698477062373582),(748,1144052860663316666),(757,13429734148748914294828),(758,13429788193594314162220),(759,307042076661112988414421516332),(770,1080994217999302828),(771,1135039063399170220),(772,563012082606710825),(782,13503521126143398363182),(783,13503584176538181550126),(784,8855247872040303894580),(794,1080995317645164718),(795,1144046262788145326),(798,2109625644956638050465994297081897),(813,636377351706831180215142916232),(818,139648446742625),(828,1153060606586691772),(841,70126147096801536703266948),(854,76473745654667421699965096),(857,75264524642103917297320087),(862,118209849516195),(864,257513593650417505646485487624),(866,16710811732),(874,76473007717346079250292900),(875,14905536733288342437946),(882,1121499673590669476),(893,10957861432924001845286),(894,2548009),(900,2515281263158786803703400460992543),(904,1153060608667254972),(906,3383639),(915,77682892848727232232439986),(918,5030493198955106014969566266564660),(924,1153061708313116862),(925,1035927976699158551),(939,5172638446277990208757447295500478),(940,1751936540138848260),(941,4612235505416387600413),(942,1769950938648330244),(943,12214607926),(944,1787965337157812228),(945,14352044320389790793794),(946,14499618272979467206722),(947,1842008532686258180),(948,7748447747163028619411),(949,1878051627853299732),(950,9445818464106941358256),(951,31133308234815862091358230),(952,11400650838089163833364),(953,11843318661460032880688),(954,37783433282889047305846804),(957,3252489),(958,3350793),(960,14794766178158820032578),(962,3252501),(963,19949268407121976427069444),(964,262472304688200871703243620368),(965,3186971),(966,4949492321115697447302158857339077),(967,3350811),(969,3318049),(970,3350817),(972,3252517),(974,3350821),(976,3252519),(978,3350823),(981,3449129),(982,7748766872050519959116362566647870),(984,3547433),(985,14942340130748496445506),(986,2109625640725028670359478737354774),(987,1783483730447679532),(988,1144014369366663191),(989,1842030525603495980),(990,42041886290876859258736515480427233464),(992,13422567496),(993,13577871053491706593328),(996,3547445),(997,37782916774054983438467132),(999,3137847),(1002,3547447),(1003,3791270980257251462960290220463081835398078470),(1004,80273342496875),(1009,3547457),(1010,13577366650332836864017),(1011,9445854496203099005097),(1012,257522057164172478927826354196),(1013,9408695262138332397718),(1014,37782326446705681365180436),(1016,31058303734153268455932658215818346623107611017220),(1019,37783101282021519170609160),(1020,16912449633),(1021,936828446616682629),(1023,756685010740740136),(1024,224307217989731),(1025,309517654545131344502293340220),(1026,138554573168781),(1027,1878068121400131634),(1028,1945622115810689074),(1029,14757962780698666025018),(1030,14093884496544566927454),(1033,886458763938104537795170590758),(1034,267426484283635801780595769380),(1036,267426484283608800526548410404),(1038,31133566489239492302766102),(1040,1008859098928046103),(1042,37783433354946641343717405),(1044,1026900988382969956),(1045,900800198816596040),(1046,954843394345042004),(1047,14610330271413866733609),(1048,6247608628430823146992894694826004),(1050,2555846082366163931527589801771038),(1051,1134987379439861884),(1055,12544348966810663755796),(1056,3514721),(1057,1143994578694602878),(1059,1080944183911415920),(1060,963850593599782998),(1061,819735405523927094),(1062,1035908187637710950),(1064,16107044961),(1065,3449189),(1066,3481957),(1069,13245230659421577183240),(1071,3449191),(1072,3481959),(1075,108202919607636520111628361),(1076,14020088513050473963612),(1082,1008886589873487968),(1083,3137893),(1088,3481969),(1089,810728206269186100),(1092,1860053722890649650),(1093,657604719426961424),(1094,8523251547150365327510),(1095,1121499673590669445),(1096,4169450589554852831249),(1097,73753367372096930460573897),(1098,136347965448279),(1099,5192928284428129117191315299475606),(1100,107598382910851808959569961),(1101,126034354072493372836585513),(1103,314470926191642825358326612016),(1104,51177427936563469212387987540404125700),(1109,3137877),(1110,51177427936563469212387987541813526534),(1116,9408979025203304448222),(1118,1026915284316102793),(1120,76473745654672370307825840),(1121,2109625644956453574011460675485704),(1122,604183654732200676539210301577),(1124,3137895),(1125,9187577559523090243768),(1130,17047216301),(1137,136354073264332),(1149,28317776298909169624835092882556359134184931999748),(1154,67),(1155,80273342496798),(1163,626473526762809309505936179350),(1172,887309742778802308),(1174,1544788004811014224),(1177,226503556562992),(1182,136351724003460),(1184,107598235323386772274618404),(1186,572004987136565279),(1192,1396163716932059167),(1205,8560329705973257527462),(1207,1121523316177813670),(1208,37782510954693660796125206),(1217,8560329705973257527465),(1229,1950092727203282966),(1230,101165137297417),(1231,115767265224433358701256726),(1232,2031772),(1234,77380144857964065217847501),(1236,1148541615004549255),(1237,633901773896676373164203933900),(1238,1080968925809049744),(1240,4706083584322330999130647692378244),(1242,136349240836228),(1243,1026940575633997924),(1244,9408969982265559056532),(1245,77075810226508334890238102),(1256,309519165813126866775161995317),(1258,309521886228262385869476298788),(1260,101165002055689),(1261,981901280825409620),(1262,136905304703060),(1264,77078356151936474907336882),(1265,345762445940926792379030900379508436942870),(1268,1035945576267300947),(1269,981902380337037398),(1277,124826276812127629019258942),(1284,5192928284428498160191070814347364),(1296,13208422760010325221414),(1297,208924121587772),(1299,1144034165945630846),(1306,12618036868861838114889),(1307,12618036870511105556559),(1308,9076653869361651949718),(1309,3732416507836414851368113240973364),(1310,1720444885033271358),(1311,4686035992510107934751),(1312,1540282755446382614),(1313,779213455781740692),(1314,114860497212369227316109380),(1315,37783101282031965672382500),(1316,1720444882952806462),(1317,3416421),(1318,3023205),(1319,2810185),(1320,3383607),(1321,3468402264857574031380),(1322,3416445),(1323,1589839396126556220),(1324,8486403092793753395252),(1325,1071984270166614182),(1326,14093884496544566927422),(1327,77380661420844622678540462),(1328,1153061708313116883),(1329,8117549263472565567628),(1330,12655038443398636167190),(1331,12618969113984703586335),(1332,11437373172956055117855),(1333,8707854093673433104436),(1334,1531274456680013844),(1335,9003074083391569952837),(1336,3383679),(1337,3137917),(1338,4686035995259021262879),(1339,12617964806318856790047),(1340,4685864854623212724255),(1341,3121521),(1342,309521886228302930912586989648),(1343,8744567407048492089396),(1344,16443154556),(1345,9335174030110769250488),(1346,13208364209916567396422),(1347,14227873876),(1348,16710893640),(1349,16644841544),(1350,16643784776),(1351,786504),(1352,12581147889262586806310),(1353,2810197),(1354,3121473),(1355,2271904730338006202848682145497134),(1356,9445881522748867182780),(1357,2892119),(1358,1544781406935744532),(1359,12416622632),(1360,3449141),(1361,13245226163519336554518),(1362,3121511),(1363,881516070503235680685217357860),(1364,3416405),(1365,2892117),(1366,169878707732528),(1367,3449173),(1368,115465033918161135642271766),(1369,9445872513900344999997),(1370,6443040798),(1371,12415565864),(1372,9445881522748867313852),(1373,1720444884831944759),(1374,3137857),(1375,9408979022453115945148),(1376,4686035991410394767380),(1377,38388006841633956014825492),(1378,9076901567341157204118),(1379,1112492474403037332),(1380,136899667230748),(1381,14130777965448451899423),(1382,828761847775805576),(1383,12080185396),(1384,9445872508950931742893),(1385,3137905),(1386,111527465611576750140743753),(1387,484583194484865646760964419487036030271524),(1388,9445872508951536042172),(1389,9445872510601272983731),(1390,262470492037476332793191841836),(1391,16980549684),(1392,9002857885867424587923),(1393,9445872513900343959613),(1394,9408695262688423854230),(1395,38387195238940657773371433),(1396,855785096552456327),(1397,59848580340445931772117127),(1398,77380661434359819607163062),(1399,9445872513898734067869),(1400,105015844151461),(1401,3416373),(1402,12416524342),(1403,9445872508949925167261),(1404,2793781),(1405,1535756613347213332),(1406,25692699239112873404039188),(1407,25692699239113973116993556),(1408,2924885),(1409,257522057164249056065618214932),(1410,8781695141206178586793),(1411,631424380225586124581655298180),(1412,1148522920622260386),(1413,3514709),(1414,9408979025203170181304),(1415,9445854497302006636713),(1416,1044936279962443912),(1417,3383655),(1418,1657386792460812336),(1419,9445872513900344737885),(1420,1148519070989205558),(1421,15384967400829514850324),(1422,1819512527466643500),(1423,9445872513899069612189),(1424,115465033918152339079282710),(1425,257522661627167870579594543126),(1426,9335097462319832735908),(1427,272378244514514778272773226518),(1428,73752887558569537844977832),(1429,841868142126996347231526092820),(1430,9076694401758298259591),(1431,14362091606),(1432,1711489362825265212),(1433,1715941285405900855),(1434,215421516141055859897210675204),(1435,136901613240372),(1436,1396185707164614694),(1437,16710696990),(1438,34155880916661281571020838),(1439,13134568226422340083780),(1440,74357940935341591244529842),(1441,1445724208050700348),(1442,3449175),(1443,3137879),(1444,314473646385417427664969064521),(1445,3449161),(1446,257520848090887012944982867976),(1447,9445881522749001547998),(1448,1144046262788145329),(1449,262468981064678267941168398340),(1450,9335079445721964462180),(1451,623995533130310267332200071364),(1452,314474553079768617940953825316),(1453,1139514621721690274),(1454,846777897162416149),(1455,1144046262788087982),(1456,267426484283635815526437519368),(1457,138548935098465),(1458,314470321470415540720478142508),(1459,623994323909329235074650570885),(1460,1387141674270367780),(1461,7708197100478707265419444872511524),(1462,1121496924677243028),(1463,12618144956902162448454),(1464,2793801),(1465,257517220870652264244409040916),(1466,886468435123296017398301794342),(1467,76473561146694288360972484),(1468,9335097462319832473764),(1469,633901773527669425846952894612),(1470,1396149973036736550),(1471,1139514621251829917),(1472,13825794191),(1473,881444743842984925567394422825),(1474,126034501659974905484714052),(1475,12654934849062871531528),(1476,75566866777478066511241399),(1477,1932097572764876880),(1478,3121495),(1479,3514711),(1480,2810167),(1481,1860038328989663302),(1482,6494042135699504857224),(1483,89464348029142593159110694),(1484,936835043887792261),(1485,77075810226505036154028182),(1486,9334881264245931221125),(1487,4686035998007800537158),(1488,8781695141208258961583),(1489,1396185707164639270),(1490,12544222866021097578525),(1491,107598124629397786098835497),(1492,1387177408264028180),(1493,8855464076159572877366),(1494,1540282755446382662),(1495,983027757818548728225922727940),(1496,9445818464106941382829),(1497,279807698323500495343442067494),(1498,633901471333153050184327495884),(1499,1135011022027194523),(1500,1148555905367113890),(1501,34155733401264832295256072),(1502,1544764912113598486),(1503,1711436586065731629),(1504,16710901844),(1505,3514697),(1506,15200626083974682902576),(1507,257515709381291302889053274120),(1508,12544240884268099321929),(1509,3121493),(1510,40546159957512829663711936759556907028),(1511,1896066026362781716),(1512,4612100396326377136148),(1513,9187541525778134745284),(1514,38386973855493776128655380),(1515,9445818464107210014801),(1516,633901471333153050184327233708),(1517,8855464086055177527368),(1518,8412616116498780954676),(1519,3732416507836414824346515476750388),(1520,8412616117598292582454),(1521,15385147574503101579341),(1522,122407650373614628820762655),(1523,4686022481711225626646),(1524,6641476438213530296372),(1525,31133234447846165530722324),(1526,1040433780048076967),(1527,99136086609449551411879944),(1528,15348159487672958107716),(1529,544749234625593171526932471956),(1530,13171484235866900856880),(1531,15790975944126590918748),(1532,2150190453584585897409895756611588),(1533,623995531322313148935049543828),(1534,37783433354950489835978772),(1535,13134635782615975370820),(1536,1080989261941514281),(1537,14610298737421724516418),(1538,851279847053607069),(1539,15385147558010427047996),(1540,99136086627470547662479430),(1541,945894393560867997995703517246),(1542,12581165904211053658180),(1543,73753035317191154129543332),(1544,8523251547150365376687),(1545,2924873),(1546,10920981453922841731110),(1547,609136019573626447386241278120),(1548,13171443665532405186568),(1549,14020088513050473963580),(1550,9002839869819446468756),(1551,3481929),(1552,1481731012152557588),(1553,8117414155483744444549),(1554,1121500773102297238),(1555,4868332964281207634662663339999368),(1556,8560320698775009263749),(1557,13208332683068834390054),(1558,1531332180906229780),(1559,6896623450106886374054148761600020),(1560,1720444882952634419),(1561,12544222866021097775172),(1562,76775866181383915736252579),(1563,3481897),(1564,26297162157928486757777430),(1565,810701265616691252),(1566,1396163716931960863),(1567,9445881522749001547966),(1568,12618144956902162473030),(1569,846777897163456669),(1570,6715317457704702353462),(1571,7748194942241286634894017040072748),(1572,17046683745),(1573,6896653167013176954001666823831620),(1574,108211478896886720403791879),(1575,1121516167808778336),(1576,77380587570812985120686244),(1577,1540278906014556182),(1578,1711436586065690677),(1579,7674638263315883761806),(1580,4868332964281059952613237246247048),(1581,9445872513900143747260),(1582,124523528839377760331309126),(1583,8855401035659521876039),(1584,102767845067537494347259986),(1585,9076843046387410083975),(1586,309521886228293921513503588400),(1587,9445881518900173889726),(1588,1022420481855627428),(1589,77078208587000982171091128),(1590,99136086640974748669059080),(1591,1022418282630906004),(1592,73752924623199418436657316),(1593,99135754491495030840434705),(1594,74357461130824696753995911),(1595,2109625640725028683870277619466262),(1596,1080963973643952151),(1597,628947897897719350262158770324),(1598,76473782561672965406498973),(1599,8855473082259450224692),(1600,8449437547608159715461),(1601,9445881521099733713007),(1602,3732416507836414716260124419858484),(1603,77380661434325732129390767),(1604,9076626847213997645974),(1605,9002857884217955917981),(1606,8523251547150365401238),(1607,257517220870620737397615394824),(1608,63477898356985088577031112086896042078),(1609,9408965512753543889007),(1610,74357940935336641697374386),(1611,4949380892003280824072167729889428),(1612,77075810226509984157679766),(1613,314470925933311840535187865622),(1614,1724930340168548374),(1615,4686035992509906411542),(1616,1711437685778513980),(1617,9371972920119111884869),(1618,633902378470018916152197423266),(1619,609140252142192199291855085715),(1620,1121500773102297223),(1621,12544348966810663952413),(1622,7748489604918071411913246125047870),(1623,103372308197990951555842121),(1624,139650191056927),(1625,1720444885033402430),(1626,1720444885033213983),(1627,633902378211998707192077582498),(1628,767600205018338591858888204310),(1629,1135007169977704471),(1630,9261364533069014925476),(1631,1396163716932083743),(1632,9298185943824139460677),(1633,125355601207437),(1635,9334876759545986842757),(1636,98966516506685),(1637,77077913371508819166044296),(1638,38386863152510234679238678),(1639,15680218908594258329636),(1640,1720444882952609847),(1641,8560118013149324804231),(1642,564567155771016743521914953876),(1643,126035128867289459990429732),(1644,99136086640987943144554504),(1645,15975348768584749056008),(1646,8458220421365709078737456965787716),(1647,633901773785977887723682726069),(1648,9445881522749001416894),(1649,31060567259791251540050830394205915729809016954901),(1650,15385021458870262472724),(1651,1396163717401862163),(1652,1117018059497611305),(1653,1531277205727518788),(1654,16643514423),(1655,16644038719),(1656,108202698242201285109932073),(1657,108202698242202934377373737),(1658,14093884489946423025695),(1659,1032553218108844285700589854768),(1660,13208440776058035019846),(1661,1008928926910300366),(1662,1535794549719973938),(1663,13577871053491706593360),(1664,14020097521898996146236),(1665,1032479775865302696979031826468),(1666,208915598762076),(1667,1711436584052031547),(1668,115464222261428487344062511),(1669,1531292599292960835),(1670,307042983687519092713074475052),(1671,12618036865013211799574),(1672,1603340298196131876),(1673,1139542110049312935),(1674,886458763716739087169086742566),(1675,11437229051170506792998),(1676,208915598639163),(1677,13208337187768711176199),(1678,108202698242201286787850313),(1679,77380661380308928101482672),(1680,13134568226422474448964),(1681,12396716470724299653136),(1682,13134550210374026240036),(1683,210015244607582),(1684,63473212927221098099327446318045315116),(1685,881516070503235683983752314957),(1686,13208337187768912502791),(1687,59155838735760517916455815964602900548),(1688,940942028867007175288410374204),(1689,108312969494662),(1691,1396163716931960851),(1692,631425591586668718407550746814),(1693,314470925933356879280844906558),(1694,14610325770565971460142),(1695,1603340298196131908),(1696,77380661434359820882550991),(1697,1148557009375109293),(1698,15053047628335000698926),(1699,1711436584052285500),(1700,1819512527466668073),(1701,74357830281905344559374511),(1702,1445725307562344510),(1703,9408947493957323702462),(1704,1531292598890307652),(1705,906265805156997957200971751477),(1706,17614157418716658088526419101206233092),(1707,1720506457818873950),(1708,75264044833085625088704680),(1709,9076883578782177681577),(1710,633901773896662832675353378978),(1711,9408961006405741690977),(1712,2941239),(1713,1878047779361161236),(1714,1400689310483333182),(1715,9335174030109158318237),(1716,1148557009912430780),(1717,8458396230616527526634116325482564),(1718,1098981675520925859),(1719,1032479775865302696979031826500),(1720,15385071003414905503812),(1721,4685743240939995267094),(1722,609136625549358428175966994566),(1723,5192923331759285186911614091829302),(1724,115465033918169381509677135),(1725,7221161809595945476750652371279908),(1726,8117490733720443977873),(1727,631425893781140035533712720034),(1728,1144046262788169902),(1729,37783101282034714451451940),(1730,107599010100150317097787465),(1731,1607835650211070020),(1732,1396172513025081391),(1733,11437445226701466550279),(1735,13208337187768711651407),(1736,12101960385859286540356),(1737,14462814868921438027822),(1738,9408961004756541432034),(1739,119859250946199),(1740,15033663518),(1741,77380661434355418943291554),(1742,76473782561672966145056988),(1743,5071211541165059919798140304507026),(1744,9445872513900143747292),(1745,314470925933343368481962795070),(1746,8523224525002509566087),(1747,15680241429891131244592),(1748,963885232645791878),(1749,1044961020786016365),(1750,1540298698834763798),(1751,13208377720165357969481),(1752,14093884491596093440062),(1753,14093884491596093464607),(1754,103369798828303529309298740),(1755,72846230123373860933148820),(1756,604183654732200676539210301572),(1757,4605276765716465124106420426129301742576713772),(1758,73753367372096930460377261),(1759,9445854496202495418552),(1760,1860038328989687830),(1761,101165136257033),(1762,9445854496203099398328),(1763,255046176938135870873455444041),(1764,9003074085041173471396),(1765,9335174032860353700024),(1766,123314344747336099095494722),(1767,1121526065091354820),(1768,1121523316177797229),(1769,9187519006128649724039),(1770,15237474531176885067814),(1771,609136019573626447386241253544),(1772,1121527164602982497),(1773,9445854496202428293304),(1774,307042983687519092713074475045),(1775,272378244514564324466885181462),(1776,14130714927699797540944),(1777,1148557009912316094),(1778,5192923329041194566386265514852509),(1779,257522661737839327822798422036),(1780,31133566480230643780583444),(1781,15200585535083281694728),(1782,267426484283635822124312592404),(1783,314470925933311842184455307286),(1784,9224493560170953719986),(1785,1135037410910355612),(1786,12655038445049581330454),(1787,188022327369783),(1788,1121523316177100897),(1789,25692699239116721896177684),(1790,15237582615368918777926),(1791,9408884439712303276198),(1792,9335137992517187502225),(1793,9408884439714182586569),(1794,1031427680908943508),(1795,9445881521099398504670),(1796,9445881514501254799550),(1797,12101681162681919782980),(1798,1387155418031472669),(1799,1067452079008948356),(1800,1544768760739938326),(1801,14094852773211485429791),(1802,1121499673456427156),(1803,828755250236260497),(1804,13208945174268498165830),(1805,1544804499565822007),(1806,4949482416688578056024804088381572),(1807,5132053814589191047197133896974468),(1808,1396185707164614678),(1809,1396185707164639254),(1810,1121516168345706642),(1811,604186074354943536045479108789),(1812,15385134050509878386741),(1813,1148557009375518910),(1814,9003051565391419875492),(1815,13577312605488242302993),(1816,1135039063399170237),(1817,13577312605488242360361),(1818,1711436585126035509),(1819,1062977070777794597),(1820,70126220762165797121491079),(1821,10921224649951651635208),(1822,9076626847212990808211),(1823,70126220762173494038659208),(1824,574474002143936741095100186757),(1825,175934679785520),(1826,1153045214429700177),(1827,101165137199125),(1828,2150158273491421285300415744196626),(1829,126035018141776923609833493),(1830,9335174032860353724600),(1831,8523224525002509721750),(1832,959367887847833764),(1833,175934679687228),(1834,9335174032860353716408),(1835,8449437548707872800916),(1836,8458606640825314068308624958464037),(1837,98967322140813),(1839,1148554810352263352),(1840,8301958157414907936913),(1841,421967749342159458715783104809592705564676),(1842,8449455565305607004329),(1843,633901773527669423098173825172),(1844,8892371076208741654664),(1845,8523251547150365376678),(1846,9408911461862038323398),(1847,59489605699247644798192750719882567717),(1848,9408924972660920205478),(1849,9002857885867423719461),(1850,604186074354943536044875022504),(1851,9445881518349948297423),(1852,7261830578286269609536348251029510),(1853,1040457421293019305),(1854,1179745),(1855,15089819494550180372486),(1856,15385147560759206117436),(1857,633901773896676362166604251298),(1858,9002839869819446468741),(1859,131957436235919),(1860,138551150149807),(1861,12027736547755672788998),(1862,1400671166997897238),(1863,28412966877252667945951263),(1864,8153884266779054882836),(1865,108205022536460922799185993),(1866,70124486754712069675851909),(1867,8892344050210917433480),(1868,9335097462319832539309),(1869,100616656552071),(1870,77078208587000982170697897),(1871,1067469673342738564),(1872,136345952182359),(1873,14093884498193632993367),(1874,1873567272162541623),(1875,12544348973408069525524),(1876,1076477972109123718),(1877,609136625549358436973267959942),(1878,76473782561670216627486877),(1879,1148554810352263394),(1880,9076653871010986516646),(1881,13577312602188096593959),(1883,1153058410180968631),(1884,77380587633871626576560285),(1885,2941237),(1886,15385156568508619440178),(1887,3969686470582679748221268326546125840978395172),(1888,1391662868097286164),(1889,954875284611965093),(1890,1720444884026613847),(1891,252563344724350999821138575364),(1892,2576128491667288936085707345477676),(1893,633901773896676373163666931885),(1894,9187528005079620517959),(1895,8560118013149794607239),(1896,1121524411662123108),(1897,1035920832222511120),(1898,1139547611097129129),(1899,136349979156614),(1900,614090199132145369668367229092),(1901,252559716987521837668862312452),(1902,3991974965117418938032051443494425045818843140),(1903,108202698242201285311119367),(1904,31241013747733101957821688735509081228391831715844),(1905,12617996332616565121031),(1906,609138438975003848568770707606),(1907,76775645023141753464930473),(1908,6789194545579406164113),(1909,2150158272886700134584118252052486),(1910,15237573608719084118071),(1911,1819512527668027438),(1912,633900564749441755664700391478),(1913,1148557009912447198),(1914,14093884489945752133694),(1915,2576145827361938038853907807453232),(1916,111225344864159682557190192),(1917,136905774579814),(1918,1008926177124515936),(1919,262470492037476332790507159556),(1920,63639366426696328461942222926344003650),(1921,99135754568063921825587268),(1922,20771398479259925572409333558976823340),(1923,8560118009301034123397),(1924,562997787881807901),(1925,1067474069576982676),(1926,71939646596761015184359593),(1927,1107986125795221654),(1928,881445952805698018997334089749),(1929,2028486098790218399601680219283477),(1930,103915929854108),(1931,19949194611138482535448580),(1932,119687567288493311217205314),(1933,75262642858011976906588310),(1934,1031424932129947781),(1935,631424986976139917556459077794),(1936,2150158272886700121074969509773318),(1937,309519165702428380786294431785),(1938,1071983720276615337),(1939,963883583378350217),(1940,1148550411634647206),(1941,421999320150137565339776738615256376746020),(1942,2109625640725028670359478737354783),(1943,11437445230550093045801),(1944,2150158273491163044391432973639684),(1945,14093884498193834369086),(1946,20771479616327491572077834781940203566),(1947,13245226167367962869833),(1948,257522661737870855769774694441),(1949,99135754595085519656919108),(1950,954875284611965077),(1951,828755250706038917),(1952,12617996332616565317651),(1953,4685909891719534927894),(1954,9076653869361651949734),(1955,623995531137845708197954158756),(1956,1711436585126027349),(1957,1112492474403037348),(1958,3300654586388159899675400504979053442463055876),(1959,18777597050402363529304283675741339692),(1960,255046176864326375480163336233),(1961,29319919527919615061131334),(1962,38388006967746290856157237),(1963,1396207702229049397),(1964,1328598175166021636),(1965,3813571723627890767800320986483685151341797397),(1966,106390158108042179981795401),(1967,1531274456680013892),(1968,13171443686975231017028),(1969,267426484283635819374929559620),(1970,2535605765745535260714062871642156),(1971,2292182188181463838263381710028846),(1972,38388006882169101574660118),(1973,14056873898312282554441),(1974,309521886043794948981476966473),(1975,238056951496752),(1976,11363649245956354228265),(1977,12544240880419607224340),(1978,1387177408666705956),(1979,6004321182859828938078344638955526),(1980,3991977687542609296293890848450006720660520964),(1981,262463237744567271133242507268),(1982,107598235323386772274356229),(1983,17613609726801645310645872814238875652),(1984,13577312604388730732585),(1985,1441214007326769193),(1986,9076653868811761819798),(1987,963883583378350231),(1988,1441220607819104301),(1989,14647034586384019038212),(1990,500916249433730844350698202408922258997276),(1991,1819524075560099884),(1992,8781690634857772146854),(1993,14462706746241732370438),(1994,6247244621162532862840330308976646),(1995,945894393560867997995703713830),(1996,12618969115633971027999),(1997,119989097627488584571437060),(1998,954875284611965065),(1999,6789194545577391874085),(2000,12987016787982040137801),(2001,119989023840511190087385094),(2002,17614319630945720442027993338986151940),(2003,13577312602189103489072),(2004,2515281263158786803703400460992540),(2005,6937391252185562132846348513902598),(2006,124826092322162294972129317),(2007,1711436585125773371),(2008,111230030337156604477898832),(2009,13577312604388730732561),(2010,55617340012335922936791142),(2011,208915598762037),(2012,115457101710114251841454119),(2013,12544240887016878391373),(2014,1387164214124453908),(2015,77075773324009688204820582),(2016,42372976196676532995588376372647837832),(2017,8264956578477043122272),(2018,604182445769487558366634754144),(2019,9408663735840825065607),(2020,14905446623357811671084),(2021,139100503318685),(2022,810695765373911063),(2023,9445881522748665929948),(2024,208915598770235),(2025,1107989974287311011),(2026,9372085499664435429404),(2027,74357498236005667501957255),(2028,1148518522441482390),(2029,227056332455986),(2030,1387137825308483604),(2031,123315119627687931564097602),(2032,8276168942867201469388755357417534),(2033,37726427255218218923819748748294928732881879736326),(2034,3456788386828252150479121295447848218536230916),(2035,31058303734153268415367839008515005775213108445188),(2036,1148550411634647238),(2037,119688268305299409180672066),(2038,5192928284427612473252007362953244),(2039,108202919607636518030991401),(2041,77380587593330983257538729),(2042,9408979015306290380975),(2043,76473302878739515617616004),(2044,498232874412924257371370953789574434185257),(2045,1992383480595245744132),(2046,14905446627756328017964),(2048,981897982156128310),(2049,123155772080159),(2050,15385039471619370270793),(2051,12581143376865792696342),(2052,9003096601389706879145),(2053,4650124622540897424097776536909538433135951878),(2054,767590530917881425898661912607),(2055,1085493417432424617),(2056,4706043976286440924878184731975844),(2057,631425893117043759520488333460),(2058,5172640914601323059109800831107229),(2059,7261830578286269596025549368918039),(2060,59243416400319521383055493),(2061,114859316620739711664037924),(2062,5192928284126082183797983338430668),(2063,13577312602189506150445),(2064,900812843401150480),(2065,12617964804669790478343),(2066,119860593524766),(2067,1098979476296196244),(2068,13134550211474074664996),(2069,15301640221),(2070,12617964804669790674951),(2071,107599010140684363212816420),(2072,1040457421158785193),(2075,1008892638194090080),(2076,1085469776657326242),(2077,1031427681043259561),(2078,628943362212272988060533112886),(2079,139644487065687),(2080,25691666153878105062809606),(2081,29319587315370806590218246),(2082,633902378470275643323539177662),(2083,9334809135724735299612),(2084,981897982155915292),(2085,815244450481340432),(2086,1008906378532282391),(2087,102767107283311600119463966),(2088,1387164214124494893),(2089,42374274372402552339819033733354406036),(2090,8523224525001905586323),(2091,5172640916414970065475021000949917),(2092,17614319690375003757757909580850020358),(2093,8523224525002711048342),(2094,72846303919357355160314006),(2095,596756921818055917915549745302),(2096,619027450555899340452879679642),(2097,9445818456959444811983),(2098,6789194548878142374023),(2099,520002970203373528736757681221962320642054),(2100,1040432131384664214),(2101,15089896044747857125382),(2102,1008876141962584151),(2103,14093884496544566591535),(2104,63477898215838766420811390550945636414),(2106,69823915520285844989608071),(2107,38091802664553436955885051710210602767118512570374),(2108,126034354081518715711144013),(2109,9335137992517187502287),(2110,6937151116301455627880314767130646),(2111,56494725384528362084999568864028565510),(2112,257522661479593917990119702536),(2113,6789226070776596316262),(2114,69288483986830379564173899543330471940),(2115,500914421643819639707609004409288189329412),(2116,1067455377946484898),(2117,631425892895669298397084663965),(2119,100616253898804),(2120,31133566489237843035340822),(2121,5050929127632399317604550258770054),(2123,15100969012),(2124,786462),(2127,38218955984923233087388565466427850774),(2128,5111761501465224958596606862622853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752600,get4 s2752600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e6c0ee8ca71085 0x1b9481d815d0a7a 0x64464b8019111e 0x309464482ad0282) (w 0x28ec6428bdf20b6 0xc4c39686b50d42 0x4b44b9401984aa 0xf0a189c9010946)) (q (w 0x1d3475c40198032 0x1cb679381c88d13 0x105c0ee823f20be 0x296c4c1821f16be) (w 0x96c34a82a70b56 0x25ca51dc6b5055a 0x2b2c65a4bdf8946 0x25d422c8b2a9597))) (q (q (w 0x19b429a8bcc984b 0x36fa642c56d179b 0x37e44bb4c898b56 0x2de2406c80d0e32) (w 0xacc4be4ca782c2 0x6600c8cc58576 0x28a43f28a7b1835 0x34d611b823911a6)) (q (w 0x5d40c79091142d 0x39767b58ca09b1b 0x246a75ac2f509b6 0x290275cc995147e) (w 0x6475c4e1b9c36 0x3c9e313857a9d73 0x238a7f8c4e111c5 0x382a7ffc43d0886)))) (q (q (q (w 0x5d441181c3183e 0x20748488d0f028e 0x2f642d38a170706 0x113c3a4862b0472) (w 0x234a705c35d0a7e 0x70c819c7e500ea 0x275445281471102 0xda269acc1b1a6a)) (q (w 0x343c09d84010f4a 0xa642418a41205a 0x215c3ea87151616 0x19b42a58859109e) (w 0x40d61ae844f0ce2 0x135c81a8d8d1a69 0x382c51485dd1006 0xb84602830503fe))) (q (q (w 0x1b9c4a181a3089e 0x6dc245851a9a6b 0x169c5dc8bd91c0e 0x250c3a48e0b0c46) (w 0x51c40e8a170a7e 0x324a0dbc9cb01c2 0x7745dc864505ae 0x30f25ecc1ff0452)) (q (w 0x13e43d28bd90276 0x2904816840106d2 0x2c2c43e811d0906 0x130426b87d50e2a) (w 0x216442788571496 0x28a42ee902f148e 0x51c0ae881d036e 0xc8469a8ac704fe))))) (q (q (q (q (w 0x68c227891b01a6 0x1b9c4a18995120a 0x272c1ae80e11462 0x6de75c80190942) (w 0x1da4705810b03b9 0x28a413f868102ba 0x9643fb8d351916 0x26d446980e90642)) (q (w 0x1cc03780751236 0x1b9c069810300c6 0x28c44e5835d1286 0x265448281b70942) (w 0x72a085ceb90032 0x4b448d41b78472 0x42c3fbc9ff06d3 0x2f662588bac8217))) (q (q (w 0x23d2085c10b1341 0xd8c7d44c938266 0x20747cf90909a6b 0x8e42278e69142e) (w 0x3c346d486689b1b 0x70440e8a170c4e 0x9640658285028e 0x3634039806f136a)) (q (w 0x11ec5ad83010472 0x29020e0c9cb1286 0x7226c6c5011bea 0x1dc2de84451a26) (w 0x250c5ad81c10472 0x1b245f341c18e9e 0x70455f870f1462 0x23d2222c74f15a2)))) (q (q (q (w 0x11142758ad1824a 0x401c5e4444581d2 0xc245684be7889e 0x34ac3844da99236) (w 0x1c7c33684ad0c26 0x2aa452588b50aea 0x1444520881f171e 0x113c2608abf1462)) (q (w 0x2b5a256c9ff145e 0x15d4197871f028e 0x2e452588b504fe 0x2904529881f171e) (w 0x75457647098a22 0x139c47186050a2e 0x2afc55c8cdf09be 0x12b43848a310e86))) (q (q (w 0x28bc540853f120a 0x265448d832101d2 0x11146d48a2913fe 0x246c5178a8113fe) (w 0x111648d812d132a 0x185414c906b1b99 0x1c7c6188db10c26 0x640858444895b)) (q (w 0xfbc11c90108217 0x31bc6db8c050ab2 0x1aac25080d304fe 0x11164a185b102ca) (w 0x4ec40387cd0531 0x40b42418d0f0a72 0x22d4799813c8a73 0x14e440f8b8f100e)))))) (q (q (q (q (q (w 0x386a29cc6cb0f42 0xc8c29c8feb0a1a 0x14e626384d7089e 0xdf450b818f0261) (w 0x250c2278a771a1e 0x412c11b81c28e13 0x4a4506816511a6 0x1f54190829902ea)) (q (w 0x28c448d8709104e 0x9240ff85390e13 0x31bc60282ff060a 0x34c4e5827f050a) (w 0x1aac4a181a30942 0x136c47a8a0d02ca 0x136c47a84451452 0x28344ca890508ce))) (q (q (w 0xd2c7c9444593fe 0x222414c902d1a1e 0x22a444e87d50e2a 0x1c2436583231942) (w 0xa1463781ff0492 0x301417f83051396 0x68c22784a101a6 0x28340b286ab1286)) (q (w 0xd2e4ca89a105c2 0x176c5f585b71395 0x229c83a86f9142e 0x26d458582f500de) (w 0x34c06b8c6111ea 0x15f41a58e050172 0x11145068165089e 0x3a448d434b93fe)))) (q (q (q (w 0xda44ca834b088b 0x37aa1a5c10b0032 0x310a29cc40506fe 0x1d3c6d045b78612) (w 0x5942db89a08e13 0x1562540ca2f141a 0x77256bc5f10b62 0x2de40ee4c438bfe)) (q (w 0x31861f6837896f3 0x42e085834b1501 0x2d6c7328c6916f1 0xd2e0e381cb041e) (w 0x1bd2540c0e51e41 0x384c48e4b799ed6 0x2ea48ec71514e2 0x2f24237902d1dea))) (q (q (w 0x21845548b8f1166 0x183467c885d10c6 0x42a431c3230706 0x17a47824cdf8946) (w 0x200c0ff86cd0d9e 0x9fc1708c0516f2 0x113c75a4da981a6 0x16ec3a28ef09b6f)) (q (w 0x2ffe5ff88689bd7 0x2eae29f89931756 0x397c81e8501188d 0x19b429b85e9131e) (w 0x36a40a3854f0aa6 0x22bc492810b120a 0x18e466e87f51e06 0x215458588a71756))))) (q (q (q (q (w 0x133c2278bc9102e 0x37ac4cc4e0b8032 0x2eac70588e11b6e 0x205c5858855114e) (w 0x2f844c584cf1792 0x642278997130a 0x337c29f810b0d42 0x6de2dd81b6932f)) (q (w 0x243c052c4cf0149 0x2eae51f8909147e 0x36526dbc99719be 0x2f626f5c5ab0c5e) (w 0x1c54589888914ee 0x14dc1c1854b109e 0x200c26b8deb13ee 0x280c74e89fd0bba))) (q (q (w 0x3c0a5ecc35d089e 0x133c7408da90fea 0x31bc227835d17b2 0x409c13f8c0505c2) (w 0x1a8414282490d16 0x1f044e04da981a6 0x42c4828da91c17 0x14dc6f589f69b53)) (q (w 0x1a5412b888903ba 0x275417082830492 0x1abc74e89fd204e 0x8dc0e44e138d42) (w 0x23342d5818f00ea 0x30145ec87e50a7a 0x27f406990270a7e 0x1a8450186af1d3a)))) (q (q (q (w 0x95c5ec81dc9c37 0x1bb470d82830d2a 0x292c43e8e130ce2 0x27f4523902f109e) (w 0x113c50186af1d3a 0xd7435080d3204e 0x16ec31380288ddb 0x28525ecca2d1436)) (q (w 0x7745ec8e9d1bd6 0x3bec170828304ae 0x19b429a853716f2 0x2f2440b88550a9e) (w 0xd7437684cf1b06 0x1a840699027089e 0x290428189088ddb 0x2f662358365166a))) (q (q (w 0x21a45fe88a3155e 0x207c2678113089e 0x2f642364e139a06 0x19b42a688571616) (w 0x2f6c681881f1c26 0x1abc74e84cf1392 0x57437689cf1382 0x44c6db8da9028e)) (q (w 0x42c3508905089e 0x15364cb8cdf0a7e 0x113c0528eb511d5 0x239409989c08ddb) (w 0x2ffa376c6ed17b3 0x205c5858855114e 0x136c4fe8bc90bba 0x280c47586af1d3a))))))) (q (q (q (q (q (q (w 0x1d44454bdb86ba 0x10c476681cb00de 0x6c00f81150762 0x1e740ee815703de) (w 0x153c56e83c703fe 0x1b3c2ee85e90bce 0x2de4401866d0d9a 0xa14170825704b2)) (q (w 0x68c23d902704fe 0x215408586a1120a 0x3c0c2278bc9102e 0xd742678cdd0fea) (w 0x72c03788429a07 0x36a62dd8e9d2072 0x285403785ab1c71 0x222429b8da9108e))) (q (q (w 0x3d2c140824904ae 0x2de443482e11ada 0x2c2c45388110d42 0x90c46b48699792) (w 0x65450a48d79d3a 0x72c0e388d7108e 0xe0c7668efb01fa 0x7c08a83b10862)) (q (w 0x17742f4879d02ae 0x152c6c2854f078e 0x35c434866d0d9a 0x68c23d8d030196) (w 0x215408586a1120a 0x3c0c2278bc9102e 0xd742678cdd0fea 0x3a7417a88f882af)))) (q (q (q (w 0x10c417a88f28863 0x19b429b8b791df6 0x55c0a38a470a9e 0x133c5e4881710aa) (w 0x1a84227835d17b6 0x31343b341578216 0x2f62218ca37078e 0x337c2a686ed02ae)) (q (w 0x1bc41b4157932e 0x16ac50c454d80e6 0x1d545158b0f1a76 0x964191854d036e) (w 0x9fc1428c050d16 0x34c50089470d42 0x32ec52046ed8e2e 0x140455d88b1168a))) (q (q (w 0x35ec48e884e8f3b 0x51c29f879d0cda 0x28044e6844f0dda 0x1e760118b348ddb) (w 0x1c54237854f1a1e 0x1fd43f98aa91496 0x113c29b8383075a 0x31bc6f58c0490d3)) (q (w 0x95c64548d784fe 0x3d8248ecc0503ba 0x14d46ff8d7b06fa 0x57448e8deb031e) (w 0x28642d588d7028e 0x3a74515842f10d2 0x34c3768a330d5e 0x251c35089050226))))) (q (q (q (q (w 0x280429f8cc1139a 0x265c0ab8a0116c6 0x55e085801919be 0x133c1aa85db0f95) (w 0xb844c5855d0ab2 0x59470284a318de 0x1a84227898d0b6a 0xfbc30346ed81a6)) (q (w 0x14743e5c55d0ab2 0x235e4fa8a030b6a 0x265e6d48073036d 0x233a523ce8117e1) (w 0x72a467c237026a 0x86c10b87350d86 0x419441480730386 0x9643488a11119e))) (q (q (w 0x9fc60282850d16 0x233e35080d3204e 0x265c46785b50f95 0xc14345825911ae) (w 0x31bc1428c0505fe 0x1a84069902704fe 0x235e0968910919f 0x27d24cbc5031221)) (q (w 0x233c0b28b6391ae 0x6437684a31756 0x37ca376c1570216 0x31bc142855904ae) (w 0x5942da86a11c0a 0x5d41c18c84919f 0x2c4c83a81c7131e 0x20fc425881100de)))) (q (q (q (w 0x136c46780b901ae 0x23842da81650afa 0x1a842278985131a 0x2f6e09989f49757) (w 0x233c5f8c8ed0946 0x32ee74f8558990b 0x23aa5edcbdb11d9 0x2b044724cc19582)) (q (w 0x2b062278cc1014a 0x196c1c185350ad9 0x1b1c58989f702ea 0x1abc4089075038e) (w 0x21d4501883f00de 0x1a8422789c111d6 0x3a4c50d483f8b6a 0x210c0379075038e))) (q (q (w 0x21c1f380969983 0x91c2ed855b06f2 0x15c17081ef0df2 0x71c6348353031a) (w 0x1b1c07e865b0396 0x32c35086af0a3a 0x273a02bc5b501ae 0x229c5e680571982)) (q (w 0x11b44088b0b1626 0x16d4560883f099e 0x32c06b84a317b6 0x113c2338c850172) (w 0x55c3768bab0d42 0x2fc202bc0190216 0x42c376805702ca 0x301413f405782ae)))))) (q (q (q (q (q (w 0x14d432d408781a6 0x1abc58986c70ada 0x2f542368a331022 0xe0c2518a0109a2) (w 0x35c41b90751432 0x21c47b88cf0172 0x72c0e38175041e 0x16d40b2857d0a9a)) (q (w 0x15c4a389cd141e 0x42c350844f02ae 0x262a02bc10b094a 0x218a0abc8e10266) (w 0x23ac4fb89fd06ba 0x23ba2a6c44f1382 0x33e46ee46ed8266 0x33ac2a7854b1e06))) (q (q (w 0x292c83c8c1f10c2 0x28d440f88231552 0xd7437685370706 0x239241fc501089e) (w 0x153441f88638266 0x213a2a6c90502ae 0x175c2a584f91726 0x26ac38583c90bb6)) (q (w 0x20845f3483f8e7e 0x14dc1c1883f0982 0x27044fb8a0306ba 0x1a841428691089e) (w 0x134441f88f89043 0x377241fc44f0982 0x152c27d863b084e 0x28dc43383ad0a9e)))) (q (q (q (w 0x2c4c60f8855175a 0x2f2440888170e2a 0x1bb429b8383107e 0x20fe373844f06ba) (w 0x15340ab882110c6 0x1b9c48285bb0b56 0xa1425186910b6e 0x1bc84948cf8d42)) (q (w 0x273a47bc18f038e 0x23dc2a68821107e 0x393436381570e7e 0x1a2c34884a3119e) (w 0x9fc637828516b6 0x1a84482847b204e 0x15e2410c5b70dce 0xd3c1e7835316a2))) (q (q (w 0x2c440e581c7032a 0x114c2a685ab01fa 0x35c06585b70dce 0x6dc5ad48cf8e2e) (w 0x15342dd80fd1622 0x1b9c46786b11e96 0x1bb44fb41b78b6e 0x18ec45c8a2c919f)) (q (w 0x2eb41d6860b09f2 0x14dc1c188670a96 0x2c4c60f8855119e 0x11bc40888170e2a) (w 0x2e45ec844f06ba 0x71c0ca884291ef 0x16ac36380fd0e7e 0x16dc350845311ee))))) (q (q (q (q (w 0x419247bc0d70196 0xc045ad883f2072 0x273c50188431292 0x1a1435786b11e96) (w 0x35c25181b711ee 0x1a8448288210196 0x13ec54041b78b6e 0x28d451b8d0f075a)) (q (w 0x2086227902d0706 0x281241fc5b717e1 0x20fa47bced11c72 0x304c60441b7836e) (w 0x20fe29b83830a9e 0x26ae10a806f0391 0x63c34a857b2126 0x283e184891d1916))) (q (q (w 0x20fc4c785ab02ae 0x2f844c58993085e 0x128c350847b130a 0x2c04625483f88a6) (w 0x4d44684a338512 0x1bc36181c9046e 0x9644268a33031a 0x233c184891d1916)) (q (w 0x4fc350844f13ee 0x23461ae816302ba 0x2f241fe801d1aa9 0x2f0c5858bad0762) (w 0x3ac42788570e2a 0x379c40e854f01ca 0xd7422785370706 0x42c48288d107fb)))) (q (q (q (w 0x3afa468c14700ae 0x2d1436986d1146e 0x22bc45888071496 0x322c38f81ff0492) (w 0x18341918309123a 0x2414227854d0a02 0x5740a3813f0dce 0x18146b4454d8a6e)) (q (w 0x361c2a7491d8b02 0x247418488629503 0x20fc350854d139e 0x6dc09f814702ba) (w 0x114c4e484a31382 0x20fc25188d1138a 0x6dc09f814702ba 0x153600c810b00ae))) (q (q (w 0x57409f86a1141d 0x40b426448d18b56 0x153c4278715080a 0x21d429a80a11606) (w 0xd74227847b2126 0x8dc09788cc8143 0x16ac050806f0392 0x1c6c305857a8143)) (q (w 0x19b429a8a710993 0x2845e48a811022 0x113c1808b5b17da 0x58c0ae8147027e) (w 0x23ac22989fd06ba 0x280c191847b11a2 0x1a842d586c70e7e 0x26ac52d40a18946)))))))) (q (q (q (q (q (q (q (w 0x9640ee8bed10ea 0x1a84050828304ae 0x128c0b1815d027e 0x2aac5e440a18b56) (w 0x283e09988f29357 0x292c6dd887d203d 0x1fcc6c84ac1909e 0x178429a8dbb0afe)) (q (w 0xc8c56085530a9e 0xd7422784cd0986 0x3d72560c42f0a02 0x2d465e48b019556) (w 0x2fb42278a0f1582 0x2b060ae81470602 0x854318872d0afd 0x95c01481dd17da))) (q (q (w 0x199456082830d2a 0x114c0ae813f0142 0x1a842d586c70e7e 0x23445ec847b11a2) (w 0x11ec251883f0a9a 0x5740a3813f120a 0x640858057036e 0x2c4c76e8c2a8143)) (q (w 0x20742a780bf109e 0x263c47085371bce 0x2fe1ae8905089e 0x23bc251813313ed) (w 0x24140d180bf07fa 0x42c35881470032 0x2b1c5ad81ff0612 0x242205fc13f00ae)))) (q (q (q (w 0xc2405f88e5024a 0x15c0db80a1158e 0x3d72050c0190216 0x23bc4fb8a1509a2) (w 0x65426440bf9436 0x132650188750646 0x199401485011aad 0x20f405f85ab0992)) (q (w 0x14d44088aa914e2 0x379c581846f0cda 0x2f64229844f06ba 0x128c229883f123a) (w 0x379c46740bf8d42 0x2fc5ec86b1089e 0x34c065827d0946 0x51c09f80a10172))) (q (q (w 0x15c0db816302ba 0x2442050c0190216 0x28145088d3b0666 0x11ec18488d1123a) (w 0x27d44e1815d0d42 0x2fe2298a0b0946 0x9f67ae8a9b16dd 0x23b2093c1271221)) (q (w 0x128c4fa8127017e 0xc245f840bf889e 0x34c5f84127958e 0x2844c680bf024e) (w 0x15c0858019036e 0x31bc38185588143 0x2c441a5412784fe 0xd4c70f41b782ca))))) (q (q (q (q (w 0x15f40db807300de 0x119c05085b502ca 0x129402b810b0d42 0x182c5eb40578216) (w 0x2861c18867075a 0x42e40d86751335 0xa4a1a5c04b1d8d 0x2d1c52e44c98f9a)) (q (w 0xc24519454d9a1e 0x156401c8e9e8ccb 0x1a2c14287038aba 0x60c3da468b8d0e) (w 0x8540e2483f8716 0x9fc0148b5b1a26 0x1cfc587421598de 0xc9c51e499b8d5e))) (q (q (w 0x95c0ae81dc9537 0x2b06602828304fe 0x2e4e1918a79121d 0x2eae38a8b130861) (w 0x15aa1dfc3bf0cb5 0x3cd232dc6110302 0x2f7c4be4bcd8bc6 0x25dc217882097af)) (q (w 0x25f42dd85ab12f6 0x182c77c897a97b3 0x83c0d080291d5e 0x2fc60e381cb0446) (w 0x360c4bb8eaf12f5 0x25da609c97d07fa 0x2fc40ba81951856 0x2fa408a4195838e)))) (q (q (q (w 0x6525f4c06300ea 0x26044be8c13028e 0x2f644408b13014a 0x204438a8817183e) (w 0x24144b4844f1792 0x15c2678be90032 0x3a74310854a832b 0x21540ca867f0a6a)) (q (w 0x2f244c088170d5e 0x113c5eb84cf014a 0x25b400c896912fa 0x65602b8bdd12ea) (w 0x7b4849800702e5 0x29645c38d0e82e7 0x722310c96d12ee 0x19fc33d81c702e6))) (q (q (w 0x1384274801682e7 0x15c0ca897e970f 0x190c1148bcc832b 0x13ec6ec860b1df2) (w 0x20842928d1912ee 0x220441e88a71e06 0x2aa45858715183e 0x113c2358811102e)) (q (w 0x2f5e21784cf12fa 0x4d4062800300d5 0x1dec3c283b30266 0x2fac4118f19183e) (w 0x133c2278d0f12e2 0x1d8478c8f528007 0x296400180e501d6 0xe267896d12ee)))))) (q (q (q (q (q (w 0x2e417081211991 0x2aa452a8a6d0df2 0x20141f9864310fa 0x373c3058b570bb6) (w 0xd7c0018dd90a76 0x10bc5eb835506ae 0x2944c0851d12f6 0x68c2518973099e)) (q (w 0x25fc00c8969120a 0x65434e85b512da 0x11aa001c05712fa 0x26c40e440c5981a) (w 0x2c2c3368bf6832b 0x1dee2ee846b018a 0xc1ce8057159d 0x71c2dd897a8007))) (q (q (w 0x51c0ba80630c76 0x424431083ad0a96 0x2f7429b881d213e 0x25b44be844f12ea) (w 0x425a310ca5912ee 0xe14256478580ae 0x25ec21783231812 0x2f2431086b108a6)) (q (w 0x2aa45258c1f116a 0x207c4118b8f0faa 0x68c2278a41104e 0xc00c8969120a) (w 0x14044b6897512fa 0x12b602b878512e6 0x307c5e48f031b99 0x207c41187671552)))) (q (q (q (w 0xff451a9081003e 0x3f342564621889e 0x12b600c805712d2 0x25c620287f31e05) (w 0x21a43fa84d12009 0x25dc52c842f1812 0x1cfc74e8c8912f6 0x2f7425689810d5e)) (q (w 0x25a4482844f12da 0x25f4001869b0032 0x15c4ba878512e6 0x12b602b897d094a) (w 0x2b5c5e9816718c1 0x29fc5418dcb0d0e 0x14fc34d86e712f6 0x182c0f248698b6a))) (q (q (w 0x296426684c31bb2 0x220441d83ad1eba 0x25f44118715183e 0x25b44b8842f0a7e) (w 0x14046da896883cb 0x31fc2b4497f9302 0x182c67f49b192ee 0x19b44d88dd91b9e)) (q (w 0x220445a8355101a 0x208c5c781e510c2 0x24144c0850112fe 0x21a421786390dce) (w 0x7964b6846712fa 0x792406c69b1619 0x12b42da880d094a 0x25cc001801912fa))))) (q (q (q (q (w 0x11aa001c0570f0a 0x29e448d41e59a5e 0x1e164ca84ad8646 0x6600182c10032) (w 0xc434c1a3156d 0x192c1ff86448007 0x2f24549902c87ff 0x42c2a7497f889e)) (q (w 0x229c378410b88d6 0x11ac0628b0b0cda 0x246a4d8c5e706c6 0x2d5a53cc44f193e) (w 0x22d43d64a7f86f2 0x11fc4118b8f10c2 0x2a4e1c4850d0c2e 0x1f9c586c4a313f9))) (q (q (w 0x2f66251898a97af 0x16d40b2868b161d 0x2842ed80c48d17 0x2044589835d0a6e) (w 0x113c5e48817183e 0x312c18381c097d3 0x1444520881f1552 0xd4a0e0c44f1236)) (q (w 0x6dc56b807300de 0xc1e0b2857d0b62 0x26822bece07142d 0x3fc25f8c6d918fa) (w 0x145c4714bf789d2 0x95c0ee4c0d8a2a 0x199606986649827 0x1a2e35082c10d15)))) (q (q (q (w 0x3962625c35d0189 0x343c40e881f1552 0x31a629b835d089e 0x201c23782690a9d) (w 0x379a134caa91496 0x31f61e381471cfe 0x18c6c781750386 0xec41d68c2b1a36)) (q (w 0x31a413487f510ba 0x2de429b84d7098e 0x272c50b835d0706 0x113c2de85a70cbe) (w 0x71a2dec9b30006 0x18c6c7817518fa 0xec41d68c2b1a36 0xe0c13487f510ba))) (q (q (w 0xc227853718d2 0x40b483f465f86ba 0x1f4c2868aa9171e 0xc8c1498ccd0f9a) (w 0x29e45184c7d8496 0x40e43964a798e92 0x417412d8a5b082e 0x2bfa396c1931c9e)) (q (w 0x1d8473f8c7f82aa 0x131c26b8feb078e 0xc445a38bac990b 0x3214660c50d06fe) (w 0x2654664c0e501d6 0x285c53c80e10e5a 0x2de426b84c70cbe 0x113c23d89cb06ba))))))) (q (q (q (q (q (q (w 0x1b2c2de89431366 0xc17787491462 0x31f22deca0d0942 0x113c6644c7d889e) (w 0xc9c6844cc986ba 0x9d47de81551142 0x1f74457881b0f92 0x29e46648af499bb)) (q (w 0x26cc22789cb16f2 0x1d2451886cb05de 0x11bc58d8cdc94f3 0xc2508a7899bb) (w 0x3f9a2deca0d0b7a 0x152c1fd8385017a 0x214c440848308de 0x228c4528715155e))) (q (q (w 0x306c6348155113a 0x200c26b835d13aa 0x1fc24eac44f0bba 0x343c24183fb070a) (w 0x292c38a8b0b10fa 0x2f4061884f10ae 0x27543368ded0a96 0x113c1ae880309ae)) (q (w 0x147c54747f18bba 0xbbc4d987f113ab 0x2e470b4a798006 0xd743f2846f11a6) (w 0x228c557844f13aa 0x337e07088a51102 0x2e443e90330205 0xd742a58ded1496)))) (q (q (q (w 0x19b42ee844f13aa 0x29e40708cdf18aa 0x29e651485dd0006 0x12c05e80c3210d) (w 0xa5413784830a6e 0x1f2438a88891102 0x22a444e88a50faa 0x92c2ee844f1836)) (q (w 0xc7c1fd832a9837 0xa4c82884831482 0x1f2438a887d19bf 0x21644278a4b0faa) (w 0x113c4e8854b09ae 0x1b34336824b0bba 0x274617787f11836 0x1f2438a888119bd))) (q (q (w 0x22a444e88a50faa 0x20d266fc24b089e 0x22042418a4107f6 0x9bc3df87c50e2a) (w 0x337c71a846904be 0x306c36689d106c6 0x1774177844f0fe2 0x2f0c60449d18496)) (q (w 0x321442b842306fe 0x113c1ae88030a96 0x274260dc5dd05de 0x26cc28f8af5088a) (w 0x1d4c53c80030e2e 0x28bc50685bd1452 0x337e1be847e8b7b 0x146a2dec4a30b79))))) (q (q (q (q (w 0x64c51d4cff8c16 0x2c0c7d688109a07 0xe246ef4d0988de 0x2d1465743898a1a) (w 0x32d407088b10e5a 0x250c23d8c9f0a22 0x16c4227891b1396 0xd546d54caf8942)) (q (w 0x1c5c65787529a27 0x2c9a3a9ca2f0b7a 0x108c31d907f0086 0x1bd423483ad0762) (w 0x2aa41c182ef18aa 0x208c60f881f14aa 0x482657c44f1a1e 0x3c7c0e1808103de))) (q (q (w 0x15a42b6860b02ea 0xe0c35c86c90cda 0x355609488d29a5f 0x11bc1aa803d00f2) (w 0x14ac6978caf007b 0x32ac47a80d10a5e 0x207c4118aa910c2 0x24f4687807302ce)) (q (w 0x250c4d9844f01c2 0x1d2448d8a290006 0x38f44da4d2f942e 0x40c74d8073037e) (w 0x4441e683789aaf 0x1a0c34a811f0abe 0xab40f981ef03e2 0x3244da81910386)))) (q (q (q (w 0x7c6068816103aa 0x23d42978d5701fa 0x16846978b9b024a 0x246c35c894308ce) (w 0x1cc7204d7b9396 0x35ec4e5893d1a5e 0x7c60f881029a5f 0x7c26bdc0751aa9)) (q (w 0x49447a8d7b0a5e 0x34bc5cd891b08ce 0x2752697c6b91286 0x34be6978d87873a) (w 0xe6a6c8cdaf1e41 0x34bc5184da98c5a 0xae451785bd0ea6 0x300c687813c8ea7))) (q (q (w 0x14342848807171e 0x33343e687d306ae 0x92c227829318fa 0x41fa09ec3230d96) (w 0x60c55488611b5e 0x30e440f88230cda 0x113c1c18d0f195e 0x21846c84c7d8496)) (q (w 0x208c33686cd0306 0x343c6578c7d1872 0x2f4125844f0706 0x34be579900a98fb) (w 0x2e3c3ed902303c1 0x1f343e98a5115e6 0x97c4a88321017a 0x23ea6c8c24b089e)))))) (q (q (q (q (q (w 0xa4c1368d19063e 0x1f543e48a5503d2 0x92c1778827103e 0x1f8c3e481e09b57) (w 0x32842638f2083c3 0x78440d88a920fe 0x4f407580e51982 0x92c177844f0646)) (q (w 0x2a86550887e827b 0x209c40f87c92015 0x272c6c8891a9b5f 0xbbc4d9853f0346) (w 0x1d4c6c38003132a 0x424a2dec5bd145e 0x1ad429d87538326 0x11bc5e58c549b0f))) (q (q (w 0x15742ac83550bb6 0x16f625185bc9797 0x15a418b866d0a99 0x208c0ba8861054e) (w 0x18342278d0f1bde 0x1fd478183c68a9b 0x25fc74086cd1cfe 0x133c4d8835d16f2)) (q (w 0x152471a497f889e 0x2bcc52a8e8104da 0x36d612584cf05de 0x5d40c98c2b142d) (w 0x203c09a84349b6f 0x28dc27d8e7f0a4a 0x2f42278431189a 0x10041a544358186)))) (q (q (q (w 0x113c2418a41052a 0x2eb474585248697 0x16f43fb4dbb9e32 0x377e64f890e9bbb) (w 0x2e345204def9406 0x4b448f8b8d9942 0x11ec6f784cf0a0e 0x39744cc4def889e)) (q (w 0x25fc5084df3931a 0x113c6f980a517a2 0x2e326f9c4cf05de 0x37ba5c6c4cf0a02) (w 0x38400182ef0e8a 0x384e25289c09c0b 0xc48282ef0fe2 0x2cea70bc9f513fa))) (q (q (w 0x4b448889190fe2 0x386e482800305de 0x387e2d585bf1389 0x38140708e1b1c2d) (w 0x27d44e889fc9c0b 0x92c1a549d19316 0x37742de8e048697 0x385e1778dee9c0b)) (q (w 0x135c263865f151d 0x11b270dc905058a 0x270455780771c8e 0x386c6508b791146) (w 0x280c68186cb13ee 0x113c23d893513ea 0x386e162800305de 0x2b742b482091855))))) (q (q (q (q (w 0x21746818f031436 0x3a042f489490fea 0x19b436586cd0d9e 0x11ec5bc835d1006) (w 0x38e622784cf1362 0x1244519041179d 0x113c5cf812d1942 0x2a42024c4cf05de)) (q (w 0x12944e74a9182ea 0xb144828e39179f 0x385c70d80491422 0x16ec00182ef0516) (w 0x9b42a186f29c2f 0x150e5798a55100e 0x2704664ccc916f1 0x88c0ba81c900ee))) (q (q (w 0x1f341a18b390526 0x1b2c19185430fba 0x262c4fa8a030496 0x386e48282ef089e) (w 0x2e346508b330091 0xbbc6f98bcf0a02 0x386c26789050006 0xc3aa85bb1c2e)) (q (w 0x38146ee82c50b7a 0xa9c3958a5a9667 0x41fa70bc1931c9e 0x10442b84231616) (w 0xe0c5b0854b1ec6 0x1b0c70b89f70a6e 0xb14001844f06ba 0x1d144fe85dd120a)))) (q (q (q (w 0x27d44fe8a8f0fe2 0x1d14482800305de 0xc3f8891896c3 0x38e62df89088fe3) (w 0x13ec002838b1225 0x2abc2418a4108da 0x38d444e88a30e2a 0x38e470b89190bba)) (q (w 0xc177812d0fe2 0xa2c3a28905058a 0x113c5b084cf1362 0x3b3480b8a148fe3) (w 0x405a720c1a30b56 0x390470b8a1518be 0x217478183c70f4a 0x3a0433686cd0fea))) (q (q (w 0xe741ae8b790ef6 0xa2c3a281a308f6 0x1e9622784cf1362 0x244a71cc12d1c71) (w 0x2f409687871a5a 0x228c5898aaf08da 0x1dec71a8365113a 0x38e470b88510bba)) (q (w 0xbbc22787f10f4a 0x1d1448282c50006 0x235c5b084cf0516 0x1fd460447a596c2) (w 0x32142a1842306fe 0x306c1ae88030cda 0x177412582ef089e 0x274407280eb151e))))))))) (q (q (q (q (q (q (q (q (w 0xc4c589f513fa 0x12948274543920a 0x177471a88a3155e 0x133c001844f1232) (w 0x274652a8e348fe3 0x1fc646b812d0fe1 0x1c5c3a287a50a86 0x37742de8e051666)) (q (w 0xbbc0248b8c8f4b 0x2cce596834e8093 0x28025b0c44f1b8d 0x306e2de8b8d8ff2) (w 0x16ac70b47a58f4a 0x120c68d9042990b 0x2aa438a8b1308de 0xe0c60487f50fe6))) (q (q (w 0x14dc227835d085e 0x3c0c5278a409a37 0x39fc3b08dcd1e32 0x34b626680bd0186) (w 0x2e9457ccaf91c19 0x2a7451a4ba58496 0x2dca6e3c44f06ba 0x113c1ae842f0706)) (q (w 0x37be0708dee96e7 0x19b429a8caf1795 0x208c0ba88610ada 0x59c1c18d0f038e) (w 0x3bc6c3887513ee 0x129407d8a8f01e2 0xaec001844f08f6 0x3844d1869d0b6a)))) (q (q (q (w 0xbbc6f7851d13fa 0x37743d282bb0006 0x370c8404bcb8b7a 0x370e227846920da) (w 0x3c6a6f7ca75121d 0x1c741aa8317201e 0x2e3c55488b508de 0x370c836847f103e)) (q (w 0x113c54783831bde 0x1b2c49a82bb05de 0x1d545018d0313ee 0x370e49a82bb08f6) (w 0x19b41d880430ad9 0x208c6578c1f10c2 0xe0c227902301ce 0x390652783ac9c0b))) (q (q (w 0xf1c287842308fe 0x131c2348e050ece 0x2f41c1844f09ae 0x10a40024e598186) (w 0x38143fa881f075a 0x39641c182ef180e 0x176c4e840058a16 0xd547ad855b103e)) (q (w 0x3964287850b000a 0x27466898e34800b 0x11fc40f8a55180e 0x113c4878e59000a) (w 0x268c145800305de 0xe0c49a8b9b02c2 0xab4548846e800b 0x156c34a853506aa))))) (q (q (q (q (w 0x12e408c4a918ab2 0x18040fd8f0b09e6 0x23ac81b8a91100a 0xe0c002890f024a) (w 0x113c2338a8f19a6 0x24d45cd816113fa 0x370c28e8c8513ee 0xaec35a80031796)) (q (w 0x37743d2869d0b6a 0x274474040058b7a 0x241c40f816714aa 0x3c4077890920fa) (w 0x38409685b5094a 0x274622782ef099e 0x12940788d871225 0xfbc03985d29523))) (q (q (w 0x15742ac834d0ba7 0x2f2e669869504ba 0x176c2b68aa51c69 0xd542ae855b0a6a) (w 0x24242178383148e 0x133c17789131232 0xa2c58c8b9b02c2 0x2f2c1568175025a)) (q (w 0x2c645cd8c8502c2 0x16d42528c490a3a 0x274415d86b50d3a 0xa2c0248ddd0f4a) (w 0x243a002c003000a 0x68c25289c11b22 0x3774001853f05de 0x16f44c589050f4a)))) (q (q (q (w 0x83c0d045bd800a 0x27460e581c70343 0x22da523c0491331 0xc8c18a804703c2) (w 0x2f412585d51b1a 0x247c26782ef17a2 0x24140d18a47025a 0x36bc3fa88208bab)) (q (w 0x10bc63e80eb1a5e 0x68c48c89091226 0x2f4405e812d0496 0x208600184cf05de) (w 0x25bc3e681750529 0x120c816837d1a5e 0x92c177853f1b56 0x190c2f18f18954b))) (q (q (w 0x1d8441e887d0a4a 0x10bc55280eb1a5e 0x376430589191212 0x2f4405e80c31042) (w 0x12943af824b025a 0x68c22785d50e8a 0x241400182ef0a7e 0x377400285bd099e)) (q (w 0x3a3a002cc1b0f4a 0x1e9628185bd8642 0x1eec7908dcd08d5 0xbac1718d8909fa) (w 0x7843ea8aa9116a 0x3ac413881f171e 0x3d0c6208a9301ca 0x92c0d1844f0646)))))) (q (q (q (q (q (w 0x38fa552c3830006 0x184c56e4bcb8b42 0x135c2638adc9837 0x1dee1ae877a98fb) (w 0x28d2689c25d1369 0x4082496c42f125a 0x3742697c103094a 0x19b42054d9186aa)) (q (w 0x102e5a48383146a 0x32426d5c60d0a02 0x208c5c78861116a 0xdfc724907e9923) (w 0x131c5548b4508fe 0x38c07388af1162 0x327c65a851114ea 0x12844e5891b1b5f))) (q (q (w 0x28bc17789b3089e 0x4f26e1c9ff0006 0x1b2c177844f1992 0x3746374854a9993) (w 0x14dc1ae8c6917ce 0x113c687881f1496 0x15bc5dc8c829bbb 0x5d40c582a5047e)) (q (w 0x16c40b381c70396 0x208c4308ddd141a 0x332c50b83831a1e 0x38435c8943089e) (w 0x207c554803c9907 0x26cc2278caf1a1e 0x298a01ec75b11ea 0x145429380818102)))) (q (q (q (w 0x1ae439a87331612 0x32bc3058568995f 0x218401e86c90cda 0x343c47a882301a2) (w 0x59c5e58a17024a 0x320c5148a79141a 0xae44a18003089e 0x1cc48d80ef01c2)) (q (w 0x28bc0028a8f127a 0xf66e18a3113fe 0x16c40a38de71419 0x26d40c88ecf0386) (w 0x3cfc08180b90192 0x332c50b812511ea 0x250c5cd823f089e 0x216c6db4c838572))) (q (q (w 0x11041bc485b86ba 0x17d4807866b195f 0x6fc1c1885b141a 0x97472782ad142e) (w 0x18c039806f136a 0x1ae4233823f1906 0xae448d89431736 0x1a54638485b873a)) (q (w 0x64415681c30d06 0x32427489b506f2 0x23d479f810303e2 0x246c15c8467024a) (w 0x28346bd8161073a 0x250c5cd86b914f2 0x28bc42d891b0572 0x144ff8dc31462))))) (q (q (q (q (w 0xf64ff803d1516 0x2e3c7ad902320fd 0x1f4c287850b1552 0xc845348e8f0f9a) (w 0x7c6177844f04be 0x26cc001885b9236 0xf45478995145e 0x216e4d9885a807b)) (q (w 0x29a66508a730629 0x1d743b087ef1b75 0x217421a834b01d6 0x26c43e6881f107a) (w 0x30c05e844f1b6a 0xd2e17784cf17a2 0xf221acfab0a49 0x2aac292403d86d2))) (q (q (w 0x145447149b188da 0x1d4e35a875294f3 0xf2555c5351d5d 0x1a741014c838946) (w 0x39643bd4ccb8b6a 0x2e444a84d7b889e 0x318c0b94db594ee 0x1ad415d81930ea6)) (q (w 0x5ce2d58c890cfe 0x5ca6ddc60d10cd 0x197a0b9cccb0576 0x2de44fb84d7098e) (w 0x241422786cb0092 0x2fa2024c00305de 0x1245018a1b099e 0x197e09689128093)))) (q (q (q (w 0x37441344dc393ee 0x2fa429b842d1496 0xd740b980491b86 0x98c227847b073a) (w 0x16ec00182bb0516 0x12601e80050fce 0x2a3c216c4a50f81 0x2d8c01e80490fcf)) (q (w 0x126002803d1996 0x27dc50a84cf0ef5 0x17746bd8dec97d3 0xd7422789fd121e) (w 0x140c48c4d7b8a6e 0x133c68d8b611ba3 0x241414580031af6 0x5cc705844f17d2))) (q (q (w 0x14001826308f6 0xf42528049007a 0x28144cb892c97d3 0x133c25289c302e6) (w 0x1245f489f51416 0xc131844f08f6 0x320c002803d1996 0x265e19b8af08093)) (q (w 0xf041348b130961 0xec484087f50fe6 0x39fc723883900c6 0x38466480eb1bf6) (w 0xe0c12581f10a6e 0x27dc162835d1bba 0x68c22789c11316 0x7c600182ef120a))))))) (q (q (q (q (q (q (w 0x133c177897f17a1 0x263c2dd80a08783 0x1fd442e83c11326 0x1dec4018e810bb6) (w 0xf4002844f06ba 0x133c00182ef120a 0xd2c31c87f08143 0x7c4050834b930a)) (q (w 0x14fc482803d0006 0x150a050c03d094a 0xb1470d87171cbe 0x7c62d5853f0006) (w 0x264c258c2c51cbd 0x113c3bd8df30782 0x133c29f8003120a 0x241400181f10696))) (q (q (w 0xf405084a50a7e 0x1abc09e8a028143 0xb1425286c71382 0x27d44c585b50d3a) (w 0x1b1a09ec9050346 0x1abc0f8c5b50d3a 0xd2e523898d058a 0x24421e0c5d50005)) (q (w 0x208416285438a3a 0x4b4482803d0782 0xf4050813d0696 0xf42528003000a) (w 0x37cc72f87f08697 0xd2c1628c890d3a 0xf4050813d120a 0x270a09ec003000a)))) (q (q (q (w 0xb142528c890d3a 0x14050834b027a 0x160248c83007a 0x160028c831719) (w 0xf62dd85ab1429 0x712024c7a11e31 0x424a050c13f0282 0xeec0e4413d8d62)) (q (w 0x27d21a5c1931306 0x12944e143bb8946 0x184c6958fa88783 0x15d438f866d0da2) (w 0x2aa452588b51792 0xca4520881f171e 0x355c070891b0a22 0xc22780b90182))) (q (q (w 0x17564d980050dce 0x182c72786950b05 0x11fc38f80e106fa 0x246c28883291482) (w 0x11bc408871514e2 0x170435d81930baa 0x272c1ae853f089e 0x1d3c51487431462)) (q (w 0x36c22e0c00513fe 0x15d22eacdbb1192 0x292c45a854f0cda 0x38fc40f8b8f028e) (w 0xd7407080fb1482 0x344c727477b8a22 0x3a6c3bd87f19e7e 0x208605c80c111ea))))) (q (q (q (q (w 0x11fc38f837d19fd 0x11bc408871514e2 0x175450b81931042 0x170448d85110652) (w 0x1d0c3a78a311452 0x14001844f13fe 0x17061b489cb06ba 0x28c22eacd1b142d)) (q (w 0x143a184ad895a 0x1e9448d482193fe 0x23266108cd89073 0x2654410c8391041) (w 0x11fa2e0c0030b82 0xa9a4bfc3831922 0x64c7928ee7043e 0x28a4518897f142e))) (q (q (w 0x22d46d88a1692ff 0x1cc0b38b8f1796 0x25fc070893d1482 0x28a448d85110652) (w 0x113c3a1874f1462 0x2fa609689fe948f 0x291e4e58a470fed 0x307c09c801f0761)) (q (w 0x205c17582e30faa 0x2bfc2378dfb1036 0x1e7c8334c218496 0x1efc3ae8a5114e2) (w 0x92c57f827106be 0x291c3c24c838646 0x33262e08005141a 0x27fa021c0430765)))) (q (q (q (w 0x28c43a188399072 0x283452389951992 0x170600280030b82 0x612523c4a10fed) (w 0xe24762838b040e 0x41e467c8db11f2e 0x68c22785370c1a 0x22d44118861103e)) (q (w 0x3afa0c2ca41171e 0x1b4c32d8b1d02a6 0x292c40388610f66 0x207c41184cd0986) (w 0x113c5208a530712 0x183429b824b0a02 0x414368843082a7 0x41e44038b4510be))) (q (q (w 0x22dc45788b10f92 0x92c280844f1b62 0x54e0a980e50a6e 0x9c40e7802708dd) (w 0x9ba0e7caf31552 0xc64171883f1cfe 0x201c1e387811016 0x1b9c2278af320f2)) (q (w 0x14dc001824b000a 0xe267468950840f 0x1b5c2a044318a06 0xb8c3d9864b08d6) (w 0xd0c67b85230a42 0x294444087db1552 0x150612582930fa2 0xc6418f8fbb15b9)))))) (q (q (q (q (q (w 0x2bcc55490510a82 0x81c26445418496 0x246a103c0030496 0x1e063e686d792a2) (w 0x238a403c0e90861 0x1e2c3cb480b8bfa 0xb8c0ac84c30212 0x407280a905d6)) (q (w 0x73c137827108da 0x2e941258af31552 0x291c2e04001889e 0x4263b983428153) (w 0x3b6c45988811d65 0x1e7c1918ba320ce 0x307c02145c18eba 0x40b41c288231872))) (q (q (w 0x1dce2618e488087 0xc054882115e9 0x11bc69a846c8153 0x1e2e5798aa91c1a) (w 0x61a410c36320b1 0x11bc2368483004e 0x2aa45c78e0d04e2 0xa4c3e687d315e6)) (q (w 0x22ba013c24b089e 0x354c32141879d7a 0x2e1429b87cd10fa 0xf1c2ef8363018a) (w 0x2e1643c8dcd084a 0x37f25d2c36518fd 0x1c7c83388110ace 0x31fe2278f0108d6)))) (q (q (q (w 0x292c2f68f110685 0x22bc0e682010fc6 0x2a4c8338edb116e 0x2e8c63f84cd1b9a) (w 0x1437381a3089e 0x1e7c73f886f0646 0x30c6c680eb0eba 0x3f82100c003017a)) (q (w 0x22dc2358c41099a 0x1f4c3ea8aa9171e 0x33aa63fc44f0f9a 0x31fc10084fd1156) (w 0x36340758e7f0646 0x2e445b742018006 0x3c045498fe120ce 0xc0d1844f078e))) (q (q (w 0x2e467088a409157 0x10d429b81810789 0x1c5441e829120a2 0x204455487d50f92) (w 0x419a1e2c24b1036 0x29c4620871f0ace 0x1d745d1879f0e2a 0x206c40881550faa)) (q (w 0xc8c227846f15fe 0x5566c680e501d6 0x28c21e2c3c508d9 0x342466e4435912a) (w 0x93c41086750ce2 0x11bc1f0846c8acf 0x1e7e2b08f8e87c3 0x13e44a190150869))))) (q (q (q (q (w 0xc84103482189d6 0x2f2425583250a26 0x143738003089e 0x28c48098a17200e) (w 0x250c4d98005089e 0x81e47a89ff09f2 0x1ac10282351ae5 0x13741da866d04d6)) (q (w 0x1f6c45b8bc91a56 0x2aa45259079183e 0x1f343e88a510faa 0x142419183c70526) (w 0x21e43bb82070a1a 0x10c73f87591066 0xd7441089950496 0x13ac2998a8f083e))) (q (q (w 0x2f406080c311ea 0xc0d1844f0172 0x2a44d980050dce 0x23d2021c9ff09f2) (w 0x246c102c1252116 0x250c00288951462 0x1322103c9ff09f2 0x143428483230f16)) (q (w 0x3fb2264c24b089e 0x1c541498d0f062e 0x206c40882e10faa 0x2a3c1ae846f1bf6) (w 0x1376125844f0226 0x26542648a311342 0x1b9c0018043040e 0x13e405489b3000a)))) (q (q (q (w 0x137c27388e28087 0x144e2228994840f 0x10c091c1231235 0x60c1c58c388087) (w 0x10e75080429993 0x1ac66cc1291235 0xed41c287590eee 0x29044118c1f075a)) (q (w 0x2f402189b30346 0xd74299841f0186 0x23d400284eb151e 0x2a44ff80030182) (w 0x1fc48408a1699bb 0xe6c2c14ceb80c6 0x19ec33f83f9142e 0x34ac0f28fa916ca))) (q (q (w 0x19b436890510c16 0x15d4618871f0d92 0x1b9c001847b065e 0xd7405489b3000a) (w 0xca422789cb1792 0x3c1c329851a99ef 0x169c6f2893d0916 0x246a329c9430fe2)) (q (w 0x12844e58db719ee 0x22d471189951d36 0x1f245548a4b10c2 0x207c4118b8f0faa) (w 0x2e45188a41104e 0x33de4ff80030182 0x33e607780831279 0x13ac4a182b920a6)))))))) (q (q (q (q (w 0x2654125838899ff 0x145448d88e319fe 0x23d466e8cf70a2e 0x1400180b90182) (w 0x2a2a1c4c9ff0086 0x207c554846f06ba 0x81266ec44f1482 0x3372102c91b1286)) (q (w 0xe264ff80430712 0x2e4226ec4dd11e9 0x40a66ec24b19da 0x33ae15c8e9b19d6) (w 0x2e4021844f0a26 0x272c1ae80c111ea 0x27fc1c480e10942 0x1a546564ced8006))) (q (q (w 0x285c18b86bb1c9e 0x36dc1be8383054e 0x1c545898a7108fe 0x113c1ae846f1022) (w 0xae45458cad9462 0x27fc021851301c2 0x238a021cced0712 0x225c28b85150c06)) (q (w 0xae45cd84eb202a 0x246c56886039286 0xe2407089ff0152 0xe2428980050086) (w 0xe2673f8dcc8087 0x2e2a021c3690085 0x13f409a88b51a46 0xd741b184691156)))) (q (q (q (w 0x39fc40783230402 0x2f406185610f46 0x1f3c2e042018006 0x373421286131dea) (w 0xc8c00181a30986 0xc647fe45138ece 0x33b66da891a9157 0x28c48098a170706)) (q (w 0x2654547824b112a 0x2e406088f51042 0x27fc4a180050006 0x3f0455c482189f2) (w 0x2c2415082a50bfe 0x144451886b919c2 0x24f448d807302ce 0x1a8c4a1899515ea))) (w 0x2a189f2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,38091501592240599280801997147843420200528418865158),(1,6235476935654773530676),(2,9297920179767735935061),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,448185376023136811059285499956),(16,59488956659663841706005026728650768388),(18,462799306899207946952516221462738133770261),(19,11327819764938919069062154810039243028025653248020),(20,9187550532977523703905),(24,139654687866976),(27,9002857885867424759941),(30,1121524411662205030),(33,74959636293042664544854101),(34,846840451219166216171825692679),(36,89162190343223924555874370),(43,455616644585834438787806699572),(61,562996686222671901),(64,66498963638429799104528517),(65,66498963782544987180384389),(67,6789217066326187851933),(73,138551150149788),(80,1044936280432255139),(82,38388006895679902000422967),(83,10404368998033204142103),(84,77682634256467102534393941),(91,8080475631340185878675),(93,262471398990104467994314973190),(95,23112771417947855561697743139509727121811893297207),(98,267426484283635825972804730948),(102,8412530535465772695652),(106,81919253839900),(108,99515802632276),(109,1711436586065502237),(110,64382089111547529435299997),(111,7859137233649826865285),(118,99135754523020228232028167),(123,117659959222405),(130,11363649242107861958661),(131,257519336601526065335468851208),(132,34156139369251541321482288),(133,484579372508112752506939652381696938246166),(134,9002857885317668872340),(138,257522056942897136030431387656),(145,16643776535),(147,5213205739551393018541605312037012),(149,10470162529),(152,631419243840446821342454792354),(156,28318010464902690997973752619012672195767316824068),(157,10847144907794660253702),(158,616563963369094323334083297414),(169,95043005503199350957757562276294054639478736142376980),(170,1416234810301726839448864548010525579949703188),(171,123157517402166),(172,10773348923201055662084),(173,10773348927599370608644),(180,616568497283720817802066059390),(183,810742502202318980),(184,1026915284316102788),(185,633900564269745353751992369321),(194,15438527295453012996929889141149188011068028796950),(195,14130777971496369930290),(196,10847144912193109417990),(202,574473093789347041394067308676),(206,819750800968704134),(207,1035923583082487942),(208,1035927981732978822),(210,792375319181330021054232731685),(219,76473118411300978417803400),(222,15033663584),(224,1569464773578759884412165738078471590743486344568922210326),(231,567607605098280528745254893184366885879814),(238,102266259734690),(240,71946493676245762537683182017566621702),(241,9408979023553500029150),(242,3969995471897891329294467802600914741323513924),(243,762659319474213650280250245124),(244,15385147558008279416877),(245,9408924968812025708689),(248,9445854497301805334697),(256,126472415593200709871543765550798671426455017523159046),(257,9445854496202495025321),(258,77078356169950324466311337),(259,1139547060267884750),(262,128452426897000134244352014),(266,344407132251449542494082802584599095574625),(303,3210003715043230998548),(304,837769598330101906),(308,8458066893528130193255825274339381),(315,1153058409375260853),(318,314470925711973432398193434694),(319,846777897163456660),(324,59155838735741777352989303377482260548),(326,1535760461839237140),(327,11806186453391546572823),(336,5192923331156556217033719622066230),(337,11275083816),(339,855785096552431766),(343,828761848849604741),(357,15237452002731642806327),(358,124833028297934009629335590),(359,126035017979635242799349786),(365,9076897086833086128283),(366,9445881518899099820187),(379,11363433064927097757716),(387,76473561187226682188538025),(392,1720444885033271351),(393,16711581748),(394,14093884498192760496183),(397,1783483730783207455),(402,12839492374438441771036),(405,144295676237479092629783422816950273032236),(407,1720444882952609823),(408,42540427933790804630471768255534235668),(410,123151745278007),(421,574474002033332838397203841193),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(435,75264524646616316440600673),(436,2031713),(443,1026937276964864197),(444,954875284611965060),(445,1026937276696404100),(452,2150175606465360032561456377667590),(454,13503584177088541343790),(455,74357719601440902302261449),(461,963883583378350214),(468,2535556245424471096730552237522982),(477,136904499298400),(479,5213203265182361028333447765467305),(480,136904499298376),(481,1474612),(482,162921322505978981997982500989601355084114123609752053992288059398),(483,15053020595190753755202),(485,923326993851793540),(487,932334193106534532),(489,77078319244940828349309135),(490,986377388634980484),(491,119860593524899),(493,14021056788617746849869),(496,462804624196584106184806590227570263031828),(509,13577312604388730724423),(510,144297005627761391776149135434725418500132),(511,13577312604388730724400),(514,15237582624165011775561),(516,5172487397643522999219932435292308),(517,2576145827361938065875506511364169),(530,123314603042287727034376258),(534,16710901832),(536,29319661241959791200559126),(538,139654620504151),(540,1117025213370474697),(543,77380587593335931865243849),(546,136345280765975),(549,1080987069898621072),(550,139653010940118),(552,1153060607526084765),(553,9335174032860353331369),(556,12581143384562709635110),(562,981902380739747986),(579,9003056068993060806820),(581,122608969900183),(586,704584),(598,1144050650633117751),(599,1531276106215890964),(600,1148554810352263337),(601,487343506729484181095382454188539709521961),(612,11602052036812857837147773500882048111835760214036),(620,10920940892388331790341),(622,191585238111962933170287292093003200170873410677817364),(638,1720444883154198590),(642,14093884496543895789647),(643,139652338819167),(649,8487420138543874601787671455984418376228881537776564547141636),(653,1071984270166769830),(654,1148554810352246968),(668,314470925970205327583498280968),(670,15436906723),(672,1405339059646360406103522490614321802371097382494733945109125643239446),(673,9408961006402586574878),(678,250478231186890200533357226637399238975510),(685,1062977070777794724),(688,1823994134176776196),(691,11601851327383812004452774037599338331528522530822),(692,108202919607636519910301769),(697,2924887),(698,1720444884831887391),(702,77380661420850121512042598),(704,9408979025203169960124),(731,1139511872942538909),(734,3468379745757912539167),(736,231981141806540903350385107145433200226019478029254660),(738,9150634525732254580777),(745,623994324093810170665763152005),(746,337598325582619579356779717508103577976885),(747,633902378359608698477062373582),(748,1144052860663316666),(757,13429734148748914294828),(758,13429788193594314162220),(759,307042076661112988414421516332),(769,5192928284428571861567082935328918),(770,1080994217999302828),(771,1135039063399170220),(772,563012082606710825),(782,13503521126143398363182),(783,13503584176538181550126),(784,649855940775864581857919540781276209951488083643489992710),(794,1080995317645164718),(795,1144046262788145326),(798,2109625644956638050465994297081897),(809,191585055368496877402678428774544251483644044783100038),(813,108203030288100962167349295),(815,15435874401),(818,42540427770363675948642656753667424324),(828,1153060606586691772),(836,76473782584192612810850461),(837,77380439965325850861543593),(841,70126147096801536703266948),(854,76473745654667421699965096),(857,75264524642103917297320087),(862,118209849516195),(864,257513593650417505646485487624),(866,16710811732),(874,76473007717346079250292900),(875,1396252229765619762),(882,1121499673590669476),(886,126454307012705),(893,10957861432924001845286),(894,2548009),(897,604184865318429938479321612437),(900,9335178533710396661980),(904,1153060608667254972),(906,3383639),(915,77682892848727232232439986),(918,40047699464041620919487005549399392406),(924,1153061708313116862),(925,1035927976699158551),(937,616563963369094323335022846086),(939,5172638446277990208757447295500478),(940,1751936540138848260),(941,4612235505416387600413),(942,1769950938648330244),(943,12214607926),(944,1787965337157812228),(945,14352044320389790793794),(946,14499618272979467206722),(947,1842008532686258180),(948,7748447747163028619411),(949,1878051627853299732),(950,9445818464106941358256),(951,31133308234815862091358230),(952,11400650838089163833364),(953,17614238568164834107939210088591933458),(954,37783433282889047305846804),(957,21194349727846754173241685805711617260359990714399),(958,3350793),(960,1873633790266892338),(962,1116992771669549141),(963,19949268407121976427069444),(964,262472304688200871703243620368),(965,38091769213435473229577181088898287817836544278548),(966,4949492321115697447302158857339077),(967,3350811),(969,3318049),(970,3350817),(972,3252517),(974,215421516141055864845348560917),(975,314468808947960346194156240900),(976,3252519),(978,3579060210200169848863),(981,3449129),(982,7748766872050519959116362566647870),(984,3547433),(985,14942340130748496445506),(986,2109625640725028670359478737354774),(987,1783483730447679532),(988,1144014369366663191),(989,1842030525603495980),(990,42041886290876859258736515480427233464),(992,13422567496),(993,13577871053491706593328),(996,3547445),(997,623995533130310267332199809188),(999,3137847),(1002,3547447),(1003,3791270980257251462960290220463081835398078470),(1004,80273342496875),(1009,3547457),(1010,13577366650332836864017),(1011,2039880),(1012,257522057164172478927826354196),(1013,9408695262138332397718),(1014,37782326446705681365180436),(1016,614088081740857431960998559878),(1019,2031840),(1020,16912449633),(1021,936828446616682629),(1023,756685010740740136),(1024,224307217989731),(1025,309517654545131344502293340220),(1026,138554573168781),(1027,3579060210200169824287),(1028,1945622115810689074),(1029,9335169524312118608078),(1030,1148557009912398008),(1033,886458763938104537795170590758),(1034,267426484283635801780595769380),(1036,267426484283608800526548410404),(1038,31133566489239492302766102),(1040,5030456037479264298624635808423957),(1042,37783433354946641343717405),(1044,1026900988382969956),(1045,900800198816596040),(1046,954843394345042004),(1047,14610330271413866733609),(1048,6247608628430823146992894694826004),(1050,2555846082366163931527589801771038),(1051,1134987379439861884),(1052,9150593914710929104949),(1055,257522661221316971963724513287),(1056,3514721),(1057,1143994578694602878),(1059,1080944183911415920),(1060,963850593599782998),(1061,819735405523927094),(1062,1035908187637710950),(1064,16107044961),(1065,3449189),(1066,3481957),(1069,614056042328513177039824937013),(1071,3449191),(1072,3481959),(1073,109961632555080),(1075,108202919607636520111628361),(1076,12416524340),(1082,1008886589873487968),(1083,3137893),(1088,3481969),(1089,810728206269186100),(1092,1860053722890649650),(1093,657604719426961424),(1094,8523251547150365327510),(1095,1121499673590669445),(1096,4169450589554852831249),(1097,73753367372096930460573897),(1098,136347965448279),(1099,5192928284428129117191315299475606),(1100,107598382910851808959569961),(1101,126034354072493372836585513),(1103,314470926191642825358326612016),(1104,51177427936563469212387987540404125700),(1109,1819512527802261548),(1110,51177427936563469212387987541813526534),(1116,9408979025203304448222),(1118,1026915284316102793),(1120,76473745654672370307825840),(1121,2109625644956453574011460675485704),(1122,604183654732200676539210301577),(1124,2292169806060397558485812705918984),(1125,9187577559523090243768),(1127,126458870857830),(1128,344407132535403286012850879467721116131485),(1130,17047216301),(1131,15301640289),(1137,136354073264332),(1147,5050884547584003509403190175776868),(1149,28317776298909169624835092882556359134184931999748),(1154,67),(1155,80273342496798),(1163,626473526762809309505936179350),(1166,631425893781212124466986320044),(1172,887309742778802308),(1174,279805582297442758076450619465),(1177,226503556562992),(1182,136351724003460),(1184,107598235323386772274618404),(1186,572004987136565279),(1192,1396163716932059167),(1205,8560329705973257527462),(1207,1121523316177813670),(1208,314470925970250367428062683204),(1215,23204104111741826751649819499074473498609623646281),(1217,8560329705973257527465),(1227,1148522920622301349),(1229,9408979025202364457129),(1230,101165137297417),(1231,115767265224433358701256726),(1232,2031772),(1234,77380144857964065217847501),(1236,1148541615004549255),(1237,13023856230184547663945),(1238,1080968925809049744),(1240,29319919527918515348176916),(1242,136349240836228),(1243,1026940575633997924),(1244,9408969982265559056532),(1245,77075810226508334890238102),(1256,574473698252265855907775185030),(1258,1843272),(1260,101165002055689),(1261,981901280825409620),(1262,136905304703060),(1264,77078356151936474907336882),(1265,345762445940926792379030900379508436942870),(1268,1035945576267300947),(1269,981902380337037398),(1277,124826276812127629019258942),(1284,5192928284428498160191070814347364),(1287,131951865233505),(1296,13208422760010325221414),(1297,208924121587772),(1299,1144034165945630846),(1305,348491184375956306681301282789338605305924),(1306,12618036868861838114889),(1307,12618036870511105556559),(1308,9076653869361651949718),(1309,42208039758155370701052577470511071382),(1310,1720444885033271358),(1311,4686035992510107934751),(1312,1540282755446382614),(1313,779213455781740692),(1314,114860497212369227316109380),(1315,2031817),(1316,1720444882952806462),(1317,3416421),(1318,3023205),(1319,2810185),(1320,3383607),(1321,3468402264857574031380),(1322,3416445),(1323,1589839396126556220),(1324,8486403092793753395252),(1325,1071984270166614182),(1326,14093884496544566927422),(1327,77380661420844622678540462),(1328,1153061708313116883),(1329,8117549263472565567628),(1330,12655038443398636167190),(1331,12618969113984703586335),(1332,38388006895682650913603639),(1333,8707854093673433104436),(1334,1531274456680013844),(1335,9003074083391569952837),(1336,3383679),(1337,3137917),(1338,4686035995259021262879),(1339,12617964806318856790047),(1340,9408956494009484296396),(1341,3121521),(1342,309521886228302930912586989648),(1343,41875631369449486008200261808541991044),(1344,257522057164280582913217036324),(1345,9335174030110769250488),(1346,13208364209916567396422),(1347,14227873876),(1348,16710893640),(1349,16644841544),(1350,16643784776),(1351,786504),(1352,616563358463323029618379505694),(1353,38387232159450403762200638),(1354,3121473),(1355,2271904730338006202848682145497134),(1356,9445881522748867182780),(1357,1720444885033271343),(1358,1544781406935744532),(1359,12416622632),(1360,3023157),(1361,13245226163519336554518),(1362,1884585850332614061993997495377808508320235575),(1363,881516070503235680685217357860),(1364,3416405),(1365,1148554810352263267),(1366,169878707732528),(1367,3449173),(1368,115465033918161135642271766),(1369,9445872513900344999997),(1370,6443040798),(1371,12415565864),(1372,9445881522748867313852),(1373,1720444884831944759),(1374,3137857),(1375,9408979022453115945148),(1376,604170356437472921030434726036),(1377,38388006841633956014825492),(1378,9076901567341157204118),(1379,1112492474403037332),(1380,136899667230748),(1381,4686035992509906731039),(1382,828761847775805576),(1383,12080185396),(1384,16644276255),(1385,3137905),(1386,111527465611576750140743753),(1387,76473561187226685007012004),(1388,9445872508951536042172),(1389,9445872510601272983731),(1390,262470492037476332793191841836),(1391,16980549684),(1392,9002857885867424587923),(1393,9445872513900343959613),(1394,9408695262688423854230),(1395,38387195238940657773371433),(1396,855785096552456327),(1397,59848580340445931772117127),(1398,77380661434359819607163062),(1399,9445872513898734067869),(1400,105015844151461),(1401,3416373),(1402,12416524342),(1403,9445872508949925167261),(1404,1535774205734699037),(1405,1535756613347213332),(1406,25692699239112873404039188),(1407,25692699239113973116993556),(1408,103065612104101949751353417),(1409,257522057164249056065618214932),(1410,8781695141206178586793),(1411,631424380225586124581655298180),(1412,1148522920622260386),(1413,3514709),(1414,136905304703072),(1415,9445854497302006636713),(1416,1044936279962443912),(1417,3383655),(1418,1657386792460812336),(1419,9445872513900344737885),(1420,1148519070989205558),(1421,15384967400829514850324),(1422,1819512527466643500),(1423,9445872513899069612189),(1424,115465033918152339079282710),(1425,257522661627167870579594543126),(1426,9335097462319832735908),(1427,272378244514514778272773226518),(1428,73752887558569537844977832),(1429,841868142126996347231526092820),(1430,9076694401758298259591),(1431,14362091606),(1432,1711489362825265212),(1433,609126650177158998776142250116),(1434,215421516141055859897210675204),(1435,136901613240372),(1436,1396185707164614694),(1437,16710696990),(1438,34155880916661281571020838),(1439,13134568226422340083780),(1440,74357940935341591244529842),(1441,1445724208050700348),(1442,3449175),(1443,3137879),(1444,314473646385417427664969064521),(1445,3449161),(1446,257520848090887012944982867976),(1447,9445881522749001547998),(1448,2576145824641596667782114608562249),(1449,262468981064678267941168398340),(1450,9335079445721964462180),(1451,623995533130310267332200071364),(1452,314474553079768617940953825316),(1453,1139514621721690274),(1454,846777897162416149),(1455,1144046262788087982),(1456,31133566520768538924982345),(1457,15302656100),(1458,314470321470415540720478142508),(1459,623994323909329235074650570885),(1460,1387141674270367780),(1461,7708197100478707265419444872511524),(1462,1121496924677243028),(1463,12618144956902162448454),(1464,2793801),(1465,2292169807874376651279807306866708),(1466,886468435123296017398301794342),(1467,76473561146694288360972484),(1468,309521885785499995704404811836),(1469,633901773527669425846952894612),(1470,1396149973036736550),(1471,1139514621251829917),(1472,13825794191),(1473,881444743842984925567394422825),(1474,305313356617406677584125194999881606724252498112471093),(1475,1013431426018943123),(1476,75566866777478066511241399),(1477,1932097572764876880),(1478,16913268860),(1479,3514711),(1480,28412966877252667945926678),(1481,8264713354956952477751),(1482,6494042135699504857224),(1483,89464348029142593159110694),(1484,936835043887792261),(1485,77075810226505036154028182),(1486,9334881264245931221125),(1487,4686035998007800537158),(1488,8781695141208258961583),(1489,1396185707164639270),(1490,30528513261087326856183813),(1491,107598124629397786098835497),(1492,1387177408264028180),(1493,37726193094674034116331834788630563544042649567236),(1494,1540282755446382662),(1495,983027757818548728225922727940),(1496,9445818464106941382829),(1497,279807698323500495343442067494),(1498,633901471333153050184327495884),(1499,1135011022027194523),(1500,1148555905367113890),(1501,34155733401264832295256072),(1502,1544764912113598486),(1503,1711436586065731629),(1504,16710901844),(1505,3514697),(1506,15200626083974682902576),(1507,257515709381291302889053274120),(1508,12544240884268099321929),(1509,69823915520293541906776200),(1510,2535581007852476998544656895000622),(1511,139654687866952),(1512,4612100396326377136148),(1513,9187541525778134745284),(1514,38386973855493776128655380),(1515,77380440032863900272558176),(1516,136901412257846),(1517,125359359230052),(1518,8412616116498780954676),(1519,136901278040116),(1520,8412616117598292582454),(1521,15385147574503101579341),(1522,122407650373614628820762655),(1523,31133566511758590756855830),(1524,16644833311),(1525,31133234447846165530722324),(1526,1040433780048076967),(1527,99136086609449551411879944),(1528,77078356169960771102187701),(1529,544749234625593171526932471956),(1530,13171484235866900856880),(1531,1117016417478754461),(1532,2150190453584585897409895756611588),(1533,623995531322313148935049543828),(1534,37783433354950489835978772),(1535,7708197100478707265419444872773700),(1536,1080989261941514281),(1537,14610298737421724516418),(1538,851279847053607069),(1539,15385147558010427047996),(1540,99136086627470547662479430),(1541,945894393560867997995703517246),(1542,1148554259522642124),(1543,73753035317191154129543332),(1544,8523251547150365376687),(1545,815249950523097250),(1546,10920981453922841731110),(1547,609136019573626447386241278120),(1548,13171443665532405186568),(1549,21103786620225480697436294949256937516),(1550,9002839869819446468756),(1551,3481929),(1552,778587062877608558429643360521732633450510416026926202886),(1553,8117414155483744444549),(1554,4624835079179773564950567679475732),(1555,4868332964281207634662663339999368),(1556,8560320698775009263749),(1557,13208332683068834390054),(1558,1531332180906229780),(1559,6896623450106886374054148761600020),(1560,1720444882952634419),(1561,12544222866021097775172),(1562,76775866181383915736252579),(1563,3481897),(1564,26297162157928486757777430),(1565,810701265616691252),(1566,1396163716931960863),(1567,9445881522749001547966),(1568,12618144956902162473030),(1569,9335119980315284979874),(1570,6715317457704702353462),(1571,7748194942241286634894017040072748),(1572,17046683745),(1573,267426484283635825972804730953),(1574,108211478896886720403791879),(1575,1121516167808778336),(1576,77380587570812985120686244),(1577,1540278906014556182),(1578,1711436586065690677),(1579,7674638263315883761806),(1580,4868332964281059952613237246247048),(1581,9445872513900143747260),(1582,124523528839377760331309126),(1583,8855401035659521876039),(1584,995412079304810628),(1585,9076843046387410083975),(1586,309521886228293921513503588400),(1587,9445881518900173889726),(1588,302088503152122026567689216022),(1589,77078208587000982171091128),(1590,99136086640974748669059080),(1591,1022418282630906004),(1592,73752924623199418436657316),(1593,99135754491495030840434705),(1594,74357461130824696753995911),(1595,2109625640725028683870277619466262),(1596,1080963973643952151),(1597,628947897897719350262158770324),(1598,2535563671855448907461402672087084),(1599,555392499129436203248796644688209918836798),(1600,8449437547608159715461),(1601,95042000586993349821140093904272599985261002130341894),(1602,636378258401204875296668721302),(1603,77380661434325732129390767),(1604,9445854496202427924649),(1605,9002857884217955917981),(1606,8523251547150365401238),(1607,257517220870620737397615394824),(1608,6957322111300870817965749740298334),(1609,16644276321),(1610,74357940935336641697374386),(1611,4949380892003280824072167729889428),(1612,77075810226509984157679766),(1613,314470925933311840535187865622),(1614,1724930340168548374),(1615,4686035992509906411542),(1616,1711437685778513980),(1617,9371972920119111884869),(1618,633902378470018916152197423266),(1619,9335097462319832473769),(1620,1121500773102297223),(1621,12544348966810663952413),(1622,2832532230897330712410396944071829557476925460),(1623,72846082621492610465308804),(1624,139650191056927),(1625,1720444885033402430),(1626,1720444885033213983),(1627,633902378211998707192077582498),(1628,767600205018338591858888204310),(1629,4949482416688578056022604863799428),(1630,9261364533069014925476),(1631,1396163716932083743),(1632,38388006850642805812437047),(1633,125355601207437),(1634,101717107875892),(1635,9334876759545986842757),(1636,31133049957870936080433159),(1637,1153058409173934249),(1638,38386863152510234679238678),(1639,15680218908594258329636),(1640,1720444882952609847),(1641,8560118013149324804231),(1642,564567155771016743521914953876),(1643,126035128867289459990429732),(1644,2031633),(1645,15975348768584749056008),(1646,74956869195852766744322070),(1647,1540340480276619346),(1648,9445881522749001416894),(1649,31060567259791251540050830394205915729809016954901),(1650,15385021458870262472724),(1651,1396163717401862163),(1652,1117018059497611305),(1653,2765541519393509517196551261656498027966832708),(1654,9149976920461461086258),(1655,16644038719),(1656,108202698242201285109932073),(1657,108202698242202934377373737),(1658,14093884489946423025695),(1660,614084758449331175631401181332),(1661,1008928926910300366),(1662,1535794549719973938),(1664,14020097521898996146236),(1665,5152348603290450525030832210722966),(1666,208915598762076),(1667,1711436584052031547),(1669,1531292599292960835),(1670,307042983687519092713074475052),(1671,12618036865013211799574),(1672,1603340298196131876),(1674,886458763716739087169086742566),(1675,11437229051170506792998),(1676,208915598639163),(1678,108202698242201286787850313),(1679,77380661380308928101482672),(1680,13134568226422474448964),(1682,13134550210374026240036),(1683,210015244607582),(1684,63473212927221098099327446318045315116),(1686,9683608118112567831058002734686511118485280694278),(1687,75262421434020601570852880),(1688,940942028867007175288410374204),(1689,108312969494662),(1691,1396163716931960851),(1692,631425591586668718407550746814),(1693,314470925933356879280844906558),(1694,14610325770565971460142),(1695,1603340298196131908),(1696,77380661434359820882550991),(1697,1148557009375109293),(1698,15053047628335000698926),(1699,1711436584052285500),(1700,1819512527466668073),(1701,74357830281905344559374511),(1702,1445725307562344510),(1703,9408947493957323702462),(1704,1531292598890307652),(1706,16644177951),(1708,75264044833085625088704680),(1709,9076883578782177681577),(1710,633901773896662832675353378978),(1711,9408961006405741690977),(1712,2941239),(1713,1878047779361161236),(1714,1400689310483333182),(1715,9335174030109158318237),(1716,1148557009912430780),(1717,8458396230616527526634116325482564),(1718,1098981675520925859),(1719,1032479775865302696979031826500),(1720,15385071003414905503812),(1722,609136625549358428175966994566),(1723,5192923331759285186911614091829302),(1724,115465033918169381509677135),(1726,8117490733720443977873),(1727,631425893781140035533712720034),(1728,1144046262788169902),(1729,37783101282034714451451940),(1730,107599010100150317097787465),(1731,616563963479774787777280155782),(1732,1396172513025081391),(1733,11437445226701466550279),(1734,4685909891720541560854),(1735,13208337187768711651407),(1736,1121523316177084485),(1737,14462814868921438027822),(1738,9408961004756541432034),(1739,119859250946199),(1740,15033663518),(1741,77380661434355418943291554),(1742,76473782561672966145056988),(1743,5071211541165059919798140304507026),(1744,9445872513900143747292),(1745,314470925933343368481962795070),(1746,8523224525002509566087),(1747,15680241429891131244592),(1748,77077839584549018143350918),(1749,314470925970277394523921989705),(1750,1540298698834763798),(1751,172884213733421723996520405304915253436447),(1752,14093884491596093440062),(1753,14093884491596093464607),(1754,3210116313280386842655),(1756,604183654732200676539210301572),(1758,73753367372096930460377261),(1759,9445854496202495418552),(1760,1860038328989687830),(1761,15436873830),(1762,9445854496203099398328),(1763,31133566520765790011596820),(1764,9003074085041173471396),(1765,9335174032860353700024),(1766,123314344747336099095494722),(1767,1121526065091354820),(1768,1080925489730412631),(1769,9187519006128649724039),(1770,15237474531176885067814),(1771,609136019573626447386241253544),(1772,1121527164602982497),(1773,9445854496202428293304),(1775,67704531934416691828244502),(1776,14130714927699797540944),(1777,1148557009912316094),(1778,5192923329041194566386265514852509),(1780,31133566480230643780583444),(1781,9408961000907847622825),(1782,267426484283635822124312592404),(1783,67704531934416692163829820),(1784,9224493560170953719986),(1786,12655038445049581330454),(1787,188022327369783),(1788,1121523316177100897),(1789,25692699239116721896177684),(1791,9408884439712303276198),(1792,9335137992517187502225),(1793,9408884439714182586569),(1795,9445881521099398504670),(1796,9445881514501254799550),(1798,1387155418031472669),(1799,1067452079008948356),(1801,136904230830152),(1802,1121499673456427156),(1803,636378257774015576790543966358),(1804,13208945174268498165830),(1806,4949482416688578056024804088381572),(1807,1121524411662123080),(1808,1396185707164614678),(1809,1396185707164639254),(1810,1121516168345706642),(1811,604186074354943536045479108789),(1812,15385134050509878386741),(1813,1148557009375518910),(1814,9003051565391419875492),(1815,13577312605488242302993),(1816,1135039063399170237),(1817,13577312605488242360361),(1818,1711436585126035509),(1819,1062977070777794597),(1820,1121524411662082120),(1821,10921224649951651635208),(1822,9076626847212990808211),(1823,70126220762173494038659208),(1824,12654934852911363571780),(1825,175934679785520),(1826,1153045214429700177),(1827,101165137199125),(1828,2150158273491421285300415744196626),(1829,126035018141776923609833493),(1830,9335174032860353724600),(1831,8523224525002509721750),(1832,959367887847833764),(1833,175934679687228),(1834,9335174032860353716408),(1835,8449437548707872800916),(1837,98967322140813),(1839,1148554810352263352),(1840,8301958157414907936913),(1841,421967749342159458715783104809592705564676),(1843,633901773527669423098173825172),(1845,8523251547150365376678),(1846,9408911461862038323398),(1847,59489605699247644798192750719882567717),(1848,9408924972660920205478),(1849,9002857885867423719461),(1850,604186074354943536044875022504),(1851,9445881518349948297423),(1852,7261830578286269609536348251029510),(1853,1040457421293019305),(1854,1179745),(1855,15089819494550180372486),(1856,15385147560759206117436),(1857,633901773896676362166604251298),(1858,9002839869819446468741),(1859,131957436235919),(1860,138551150149807),(1863,28412966877252667945951263),(1864,8153884266779054882836),(1866,70124486754712069675851909),(1867,8892344050210917433480),(1868,9335097462319832539309),(1869,100616656552071),(1870,77078208587000982170697897),(1872,136345952182359),(1873,14093884498193632993367),(1874,1873567272162541623),(1875,12544348973408069525524),(1876,1076477972109123718),(1877,609136625549358436973267959942),(1878,76473782561670216627486877),(1879,1148554810352263394),(1880,9076653871010986516646),(1881,13577312602188096593959),(1883,1153058410180968631),(1885,2941237),(1888,1391662868097286164),(1889,954875284611965093),(1890,1720444884026613847),(1892,2576128491667288936085707345477676),(1893,633901773896676373163666931885),(1897,1035920832222511120),(1898,1139547611097129129),(1899,136349979156614),(1900,614090199132145369668367229092),(1902,3991974965117418938032051443494425045818843140),(1903,108202698242201285311119367),(1904,31241013747733101957821688735509081228391831715844),(1905,12617996332616565121031),(1906,609138438975003848568770707606),(1907,76775645023141753464930473),(1908,6789194545579406164113),(1909,2150158272886700134584118252052486),(1910,15237573608719084118071),(1911,1819512527668027438),(1912,633900564749441755664700391478),(1913,1148557009912447198),(1915,2576145827361938038853907807453232),(1916,111225344864159682557190192),(1917,136905774579814),(1918,1008926177124515936),(1919,262470492037476332790507159556),(1921,99135754568063921825587268),(1923,8560118009301034123397),(1924,562997787881807901),(1925,1067474069576982676),(1927,1107986125795221654),(1929,2028486098790218399601680219283477),(1930,103915929854108),(1931,19949194611138482535448580),(1932,119687567288493311217205314),(1934,1031424932129947781),(1935,631424986976139917556459077794),(1936,2150158272886700121074969509773318),(1937,309519165702428380786294431785),(1938,1071983720276615337),(1939,74357830281905344559308966),(1940,1148550411634647206),(1941,421999320150137565339776738615256376746020),(1942,2109625640725028670359478737354783),(1943,11437445230550093045801),(1944,2150158273491163044391432973639684),(1945,14093884498193834369086),(1947,13245226167367962869833),(1948,257522661737870855769774694441),(1949,99135754595085519656919108),(1950,954875284611965077),(1951,828755250706038917),(1952,12617996332616565317651),(1954,9076653869361651949734),(1955,623995531137845708197954158756),(1956,1711436585126027349),(1958,3300654586388159899675400504979053442463055876),(1959,18777597050402363529304283675741339692),(1960,255046176864326375480163336233),(1962,38388006967746290856157237),(1963,1396207702229049397),(1964,1328598175166021636),(1966,106390158108042179981795401),(1967,1531274456680013892),(1969,267426484283635819374929559620),(1970,2535605765745535260714062871642156),(1971,2292182188181463838263381710028846),(1972,38388006882169101574660118),(1974,309521886043794948981476966473),(1975,238056951496752),(1976,11363649245956354228265),(1977,12544240880419607224340),(1978,1387177408666705956),(1979,6004321182859828938078344638955526),(1980,3991977687542609296293890848450006720660520964),(1981,262463237744567271133242507268),(1982,107598235323386772274356229),(1983,17613609726801645310645872814238875652),(1984,13577312604388730732585),(1985,1441214007326769193),(1986,9076653868811761819798),(1987,963883583378350231),(1988,1441220607819104301),(1989,14647034586384019038212),(1990,500916249433730844350698202408922258997276),(1991,1819524075560099884),(1992,8781690634857772146854),(1994,6247244621162532862840330308976646),(1996,12618969115633971027999),(1997,119989097627488584571437060),(1998,954875284611965065),(2000,12987016787982040137801),(2001,119989023840511190087385094),(2002,17614319630945720442027993338986151940),(2003,13577312602189103489072),(2004,2515281263158786803703400460992540),(2007,1711436585125773371),(2008,111230030337156604477898832),(2009,13577312604388730732561),(2010,55617340012335922936791142),(2011,208915598762037),(2012,115457101710114251841454119),(2015,77075773324009688204820582),(2016,42372976196676532995588376372647837832),(2017,8264956578477043122272),(2018,604182445769487558366634754144),(2019,9408663735840825065607),(2020,14905446623357811671084),(2021,139100503318685),(2022,810695765373911063),(2023,9445881522748665929948),(2024,208915598770235),(2025,1107989974287311011),(2026,9372085499664435429404),(2027,74357498236005667501957255),(2028,1148518522441482390),(2029,227056332455986),(2030,1387137825308483604),(2031,123315119627687931564097602),(2032,8276168942867201469388755357417534),(2033,37726427255218218923819748748294928732881879736326),(2034,3456788386828252150479121295447848218536230916),(2036,1148550411634647238),(2037,119688268305299409180672066),(2039,108202919607636518030991401),(2041,77380587593330983257538729),(2042,9408979015306290380975),(2043,76473302878739515617616004),(2044,498232874412924257371370953789574434185257),(2045,1992383480595245744132),(2047,1117016417277452433),(2048,981897982156128310),(2049,123155772080159),(2052,9003096601389706879145),(2054,767590530917881425898661912607),(2057,631425893117043759520488333460),(2059,7261830578286269596025549368918039),(2060,59243416400319521383055493),(2061,114859316620739711664037924),(2062,5192928284126082183797983338430668),(2065,12617964804669790478343),(2066,119860593524766),(2067,1098979476296196244),(2068,13134550211474074664996),(2069,15301640221),(2070,12617964804669790674951),(2071,107599010140684363212816420),(2072,1040457421158785193),(2075,1008892638194090080),(2079,139644487065687),(2080,25691666153878105062809606),(2082,633902378470275643323539177662),(2083,9334809135724735299612),(2084,981897982155915292),(2086,1008906378532282391),(2087,102767107283311600119463966),(2088,1387164214124494893),(2090,8523224525001905586323),(2091,5172640916414970065475021000949917),(2093,8523224525002711048342),(2096,619027450555899340452879679642),(2097,9445818456959444811983),(2100,1040432131384664214),(2102,1008876141962584151),(2103,14093884496544566591535),(2104,63477898215838766420811390550945636414),(2107,38091802664553436955885051710210602767118512570374),(2109,9335137992517187502287),(2113,6789226070776596316262),(2114,69288483986830379564173899543330471940),(2116,1067455377946484898),(2117,631425892895669298397084663965),(2119,100616253898804),(2120,31133566489237843035340822),(2124,786462),(2128,5111761501465224958596606862622853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33de2848323004d 0x9e2858321004d 0x1b9c1508cff9236 0x285a150ca0d1366) (w 0x139c5f588e30c5a 0x74474184c109be 0x1ae45cd81e319c2 0x12844e584350db2)) (q (w 0x265427c86a31286 0x10c50680a915ea 0x2dfc55f4d09800a 0x33fc6844d1389d6) (w 0x1b9c00188210542 0x1402180a91366 0x13e410242a193fe 0xa842228995086a))) (q (q (w 0x2b5a102c9ff000a 0xa8635187090d1a 0x10d6194860d0f59 0x1c2c28b85151015) (w 0x10d451886d92116 0x13ac1c182a11452 0x250c06088f5151e 0x2f2c50b89ff0d46)) (q (w 0x36c221ac99515ea 0x303467047ad8652 0x1eb451886b91612 0x314451485fd0bfe) (w 0x11bc26083550542 0x2aa44a1844f14a6 0x29045c788b5103e 0x2e3c43088b5086a)))) (q (q (q (w 0x2f2c50b8a411046 0x24f448d807302ce 0x10d657a899513fe 0x3fcc50b854d1451) (w 0x33ac74d83550fe2 0x128447a89cb09d6 0x265422780b90182 0x182c792454d95ea)) (q (w 0x28a43d68a170e3e 0x11bc26083551fe6 0x2aa445a854d14a6 0xca4520881f171e) (w 0x3a422a6c995089e 0x17fc47a870b0182 0x28c436c8b9b0c06 0x250c21a891b0a9a))) (q (q (w 0x2bd44ca89ff0d46 0xa840b08916886b 0x153635185f11b3a 0x1eb638b897f1515) (w 0x285c23f83831395 0x204431287150942 0x30421d846d0cc2 0x137c27388f511c6)) (q (w 0x17c42a684c109d6 0x250c22787ad0b62 0x11fc1c18a8e8f5b 0x1c540f1862d142e) (w 0x11b447188110a2e 0x30426084df09ce 0x180c2ff88f50e16 0x28c436c86b91736))))) (q (q (q (q (w 0x2bd421a80e10f5a 0x1a8c4a1844f132a 0x3b0470641e393fe 0x130427588f50182) (w 0x78c2228cdc886b 0x28340548003040a 0x10e1b480050086 0x17fc2718b092089)) (q (w 0x280a054cab90e1e 0x143a6873f20da 0x132467b41e38086 0x3c46c389f4840b) (w 0x27dc2d58d030ef6 0x243c4e083291b46 0x24d4227847b094a 0x1d2c4fe82bb1406))) (q (q (w 0x10c002874d0e7e 0x2e4c50141e383c6 0x78c4c5874d0e7e 0x78e00280430e9a) (w 0x10c0f1873f207d 0x1d2c42844c9800a 0x180e0f180050086 0xd7460483851a59)) (q (w 0x113c484904f085e 0x2a44081477b8a7e 0x1dec03a8dab1222 0x11ec25288bb1212) (w 0xc05c8905089e 0x208c60f881f1552 0x2904301812d026a 0x10c16281e30992)))) (q (q (q (w 0x1dee0f1812d1206 0x244a3d6c3850759 0x242447e8dab1a06 0x113c25287f188f6) (w 0x202e48182c501c2 0x202a410c2bb1a05 0x1cfc428880b825a 0x78c00280430e96)) (q (w 0x24423bdc77b122f 0x24246d5835d1522 0x12943f8844f08f6 0x4b448182bb089e) (w 0x14021873f0c06 0x207c554846f03c6 0x1dec22784c91482 0x31240f14603922e))) (q (q (w 0x10c002873f0c06 0x209c3ea8e228c07 0xc30184c91482 0x143a58c788ef7) (w 0x10c301877b0516 0x1f3483b8c7e8fe3 0x10bc6d585390b82 0x1ac73f824b089e)) (q (w 0x241407287590eee 0x132409a877b01d6 0x68c301832303c6 0x2e469780030186) (w 0x4d402182c501c2 0x14e63bd81e30fe2 0xb8c00f87d50271 0x37ec464881b05d6)))))) (q (q (q (q (q (w 0x320c125846f02aa 0x3943f881e31b56 0x1dec07585390992 0x68c00189050c06) (w 0x1dac3e6401f889e 0x7c1af85c10a26 0x68c227842f1b56 0x3ac48284c903c6)) (q (w 0xc301877b01ca 0x22ba00fc5390fe2 0x113c6d88153039e 0x242209cc3230496) (w 0x3a402184a5003e 0x71a00fc6030ef6 0x206c0a387d51eae 0x247a0a9c46f15fe))) (q (q (w 0x92c00f81cf900e 0x1439f80030c06 0x2f5a00fc1e30086 0x128c4fb41e38d36) (w 0x144e1628c890993 0x144429cc4a3121d 0x3ea22e0c0430a02 0x1fcc1d6846b0852)) (q (w 0x3a429c46039022 0x2f6412583231722 0x7c021800503c6 0x102a3b5c5c10006) (w 0x1a6c289440b8c1a 0x14227840b0ef7 0x1dac2e0801f0086 0x263a48bca8f0fe3)))) (q (q (q (w 0x240a01ec03d0406 0x25fe09689191daa 0x3ac1008aa50e75 0x32244bf828b1b1a) (w 0x14021869b058a 0x245c2e08905003e 0x92c40389088403 0x272476a897f930a)) (q (w 0xc0028043094a 0x1f5a100c201122e 0x208c5548c1f0f5a 0x1eb61ae844f103e) (w 0x25c43d6880b1481 0x263c6658a0506ba 0x170400189050e2e 0x1a6c00f82c51912))) (q (q (w 0x36ac21780050086 0x202e2278201122e 0x202c145873b1b19 0x80448b844f1b56) (w 0x1a6c00f82c51912 0x2422405c0050086 0x29045c788b51b66 0x271409a8d2f01c2)) (q (w 0xb142528c891016 0x7c00280430d36 0x80448b85c10172 0xeb4215806a8403) (w 0x1fd43bb83c70762 0x2e943c587590ece 0x92c4828f211842 0x81407580e508fa))))) (q (q (q (q (w 0x68c227850d0a12 0x80400286e70006 0x1d9c4004205920a 0x3b546658a0a8857) (w 0x17046e3803c8b83 0xe7434d847b02e6 0x26342608da08b83 0x1a141c18dc717aa)) (q (w 0x1a6c64486c7007a 0xb144c985bb0a02 0x7c00182630b82 0x140400280430402) (w 0xd740aa403d8ed6 0x1a1c56b45c18a02 0x1a6c50282c503e2 0x1e2e1628c888eef))) (q (q (w 0x28523bbc69b0eee 0x320c0a387770f16 0x3ac07285c1154a 0x68c227803d1b1a) (w 0x80400f869b0006 0x14040028043120a 0x12944c2403d8ed6 0x3b5425289c88eef)) (q (w 0x10c01e880b8eee 0x12944e24a53800a 0xf1a552c78b1523 0xd8c3f78dcd078a) (w 0x5543ae87670ec2 0xc8c280844f174a 0x5566c680e501d6 0x22bc5d18fb91759)))) (q (q (q (w 0x55400087cd103e 0x8040d1844f1526 0xc8c01e8501120a 0x3634075824b100e) (w 0x2a9452980030ed6 0x14021869b007a 0x322432f4001803e 0x14021869b058a)) (q (w 0x43f88dab003e 0x96c19e403d889e 0x64457582ad043a 0x3cfc064882b15d2) (w 0x310403a837d1a5e 0x38409a8c91118e 0x16fc70f818511ca 0x1ad466582030782))) (q (q (w 0x1a6c48287770576 0x1c5c00f80050086 0x4cc280803d0002 0x4e45524155922e) (w 0x14046c680eb01ca 0x554482803d122e 0x1a6c00182010002 0x600f80050086)) (q (w 0x79201ec1e317b1 0x207c3648aa91496 0xd742278d0f18d2 0x1b240f241398a6e) (w 0x5565548a4b04d2 0x30ac54286111db9 0x14dc09c815510ba 0x30c1c1844f06ba))))))) (q (q (q (q (q (q (w 0x2f6466583ba830b 0x1a6c0d1818503c7 0x80601e877b120a 0x2174604863b1509) (w 0x14dc6f681550fea 0x8040f1826986ba 0x113c3bd8383007a 0x10c001803d8d36)) (q (w 0x244a0f1c01f000a 0x5cc32f42018a06 0x263a0b9c39d08f6 0x5ce34d81730f16) (w 0x55440f8dd11469 0x113c1ae8537030a 0x332c46b43c58346 0x371c5b98dd08ed7))) (q (q (w 0x1a6c76a876b078a 0x9a21e2c26302e6 0x7c44c9898d030a 0x266435782c51d3a) (w 0x68c2278905078a 0x98c0b983830d36 0x10c00181e302e7 0x78e000801f000a)) (q (w 0x1ddc5478e390405 0x7c00280430d36 0x182c45c41e383c6 0x21745d6886709f2) (w 0x14dc1ae8155103e 0xe0c357869b089e 0x128c0f889f484d3 0x2a3c13486af058a)))) (q (q (q (w 0x286a1e2c77b0062 0x3224489476b8f16 0x92c403869b058a 0x7c0f18001078a) (w 0x1dee00180050086 0xf140e7c24b039d 0x10c00f800103c6 0x24423c5c003000a)) (q (w 0x201c35782c503e2 0x1dec3c582690496 0x1400081e3078a 0x2cec00f80430006) (w 0x10c00283c5100e 0x78c1258001003e 0xd740aa40018006 0x109c02440058a6e))) (q (q (w 0x21741d68a35202e 0x7e00287f5103e 0x14040748c9d19e9 0x5560a38c2e8093) (w 0x12021e2c14d1fc9 0x3ac664477b977a 0x1fbe25189588f17 0x1fc60a7835d15f9)) (q (w 0x231e4fb8ddb13e9 0x2dbc236877308dd 0x1efc3e387151616 0xb2c1e24773889e) (w 0xb2e40d88110faa 0x41dc79088af09f9 0x11b21e2cdcd08d6 0x10ac165491795f6))))) (q (q (q (q (w 0x1f241378271029a 0x2262165c24b1036 0x130423487110bb6 0x5ec1c28c388857) (w 0x1054206853294a7 0x36fc35a898e950b 0x26ac2924aa58d8e 0x373441e8f5c9357)) (q (w 0xe143eb8e7f1552 0x10bc4b887ad16de 0x31b256bc35d089e 0x2c042364aeb80d2) (w 0x16bc5024afb889e 0x1ad44c24b018b46 0x264a59dc6c7094a 0x26325b9c98d0b5e))) (q (q (w 0x367a2d9c9850b66 0xb325d2c0150286 0x106c67042cd94a2 0x2d425dec6d90e6a) (w 0xd745194b51889e 0x168c58089771467 0x307c43084b29797 0x14dc40f88231496)) (q (w 0x25cc4ba8bdd16de 0xe0c1ce844f1296 0x38542aa8ada8967 0x18f256dc69b04fe) (w 0x2f5e1ce897517ba 0x309a4f1c0e913c5 0x13d40f981fd07a2 0x2ae42c0870f123a)))) (q (q (q (w 0x7f636c869b08ce 0x13d41e884b50bad 0x16043878adb01a6 0x167436c82c30d36) (w 0x13e479b8fee9843 0x1b6439a8ce10c16 0x3aa46ba4c278706 0x31a633a8b02985f)) (q (w 0x5d44b747f18fe2 0x30dc23f81b106fa 0x31b63df87c50e2a 0x3ddc0da87a1105d) (w 0x53c1ae87f0905f 0xd161a28f208fe3 0x31fe28883331721 0x281c648c35d1bd9))) (q (q (w 0x332610d8634993b 0x1ef266ec4a512a5 0x7d40b747bd8d36 0xec45278bac99d7) (w 0x10e4312866099eb 0x10e6271870511c6 0x1dea382c0e918fd 0x1c123bdc0eb02f6)) (q (w 0x185456e47058496 0x155c7fb855c98ff 0x164c5144cf78d46 0x5b42ae4cff941a) (w 0x1dc5884d0386de 0x2c46317857a80ef 0xdbe1b781671c59 0x82684c83d0a49)))))) (q (q (q (q (q (w 0x292c61b88611efa 0x53c29b87cd0fa2 0x1c1448d4d1b8496 0x34009882a9a47) (w 0x165c3f84d2b802e 0x7745f68b109a5b 0xdac5bb4b118d6e 0x2dde25089fe86d7)) (q (w 0x1c3a5f6c5f91b35 0x12945234d2f89c6 0x18941eb81dc9a6b 0x1b6c36e80290c4e) (w 0x17de2fb85f90d1a 0x289e3118625144d 0x352c38885f903b9 0x354e387868d0dba))) (q (q (w 0x130438885f70e1d 0x2a3c15e897e9aaf 0x34d44e5896d1b7e 0x168c2d289ca9ae7) (w 0x198a6b9cd731af7 0x26526cec5f903de 0x246c6ce8d9b1d1e 0x188c71584f9062e)) (q (w 0x367e4a186d91c0e 0x1d2c6d8c74f0fed 0x36de35d8ee49b67 0x35ca6ddcd231329) (w 0x2fb43884d739b66 0x238c10b84b5033a 0x39b421f857b0726 0x188c7158d9f1c06)))) (q (q (q (w 0x6764a187411c0e 0x1a0433e810f097d 0xe3e312838e887f 0x17e40ee844d087d) (w 0x2bdc21c88e30e22 0x11ec28f813311ea 0x352c1c7869b1286 0x272c547867b0cfe)) (q (w 0x2b7c6dd8d7b0d36 0x198a21cc69b1462 0x2dfc3138f27041e 0x1c1c5bb813311ea) (w 0x19fc33d8d7b0872 0x36c434d89cb1286 0x1a6c56f89cb033a 0x35cc33d867d0cfe))) (q (q (w 0x1a6c75b419d9af6 0x18ac6cd44398e96 0x2422226cb7f0616 0x2a3c09684390b72) (w 0x346c4a88908896b 0x162c25289850496 0x67425a8a910782 0x19346cd419d959e)) (q (w 0x2a340ce8368896b 0xda4546419d833a 0x16e60f6866a897f 0xef673a8559077a) (w 0x1e342d7853b1b9e 0x1a062d7853b1b9e 0x316c73a81f50ab1 0x17c435186850d0e))))) (q (q (q (q (w 0x372a383c5af0e96 0x2f4a3c6c707057a 0x6721dec5af077a 0xc6447d419d8f1a) (w 0x1f547978d891a6e 0x245c40d8149029a 0x5f4125844f08da 0x2a24252897e8f1b)) (q (w 0x15620cecacf033a 0x81a2dcce750b72 0x81e7e786b91a82 0x245e73a81ed0ab1) (w 0x1c4a0cec19d097d 0x1c624bfc6db09c6 0x2b3e305881114e2 0x2534125880711fd))) (q (q (w 0x67466e8962900f 0x12d62fc84b4833b 0x19d4127824d1ef1 0x2c4c5f6c26f16ef) (w 0x29b440d88110f92 0x13041708149029a 0x12d43858ab90662 0x2c0450883830db2)) (q (w 0x34b45038937134e 0x16143a5869b089e 0x1fd45858ce29a37 0x2e0c002838310ae) (w 0x284450d8a251946 0x3506482839d089e 0x24dc49c84f916c1 0x193425a84c11172)))) (q (q (q (w 0x168c35a8d690e1e 0x1b6434d874b1d6e 0x1a6425d84649ae7 0x12d445c80150286) (w 0x1ad43a5869b0c9a 0x3ce44764d7b8db2 0x138c5d24d9f91de 0x1c2c2608d9f089a)) (q (w 0x350436c8d731af6 0x161435a8d1b0182 0x1d2c75b85a30a7a 0x2e96233847b0d36) (w 0x1c7438c831d16c9 0x1b4c5b285689a37 0x22d47ee8d1b0cda 0x133426187c910c2))) (q (q (w 0x2f544138823171e 0x269c5808383146a 0x14042c2844f1a5a 0x20660a78818934f) (w 0x28d440f80051221 0x2e94280812d1226 0x3adc2d18585089e 0x29aa5d2c69b0e96)) (q (w 0x2f5c4c084c11af6 0x14f45d289770966 0x119c75b85850b46 0x1a6c0ce86e708f6) (w 0x2442535c51f0e96 0x34b45d2c98d0f4a 0x165c40c4d73889e 0x176c2fb8b171af7)))))))) (q (q (q (q (q (q (q (w 0xa26cfc74b0d36 0x1a3436d8af7144e 0x367c55c870d11f2 0x1d2c34d844f174a) (w 0x2a62513cd730182 0x165c6bd8d410982 0x1a6c2ed8ba5089e 0x350254ccd730e96)) (q (w 0x2a6455c8a110b2e 0x35cc3a5869b144e 0x1f5c1258990944f 0x2c2c78180ed04da) (w 0x216442b87f50f92 0x53c1ae85531136 0x36c6482844f0b2e 0x1f24540867504d9))) (q (q (w 0x1f5c3b3881b1b9a 0x172c3fa8f0301da 0x53c1ae8db11136 0x30c482844f0b2e) (w 0xb845d28a81817a 0x2a646b44ba59ae6 0x289c2c285a31a82 0x1d2c34d8d73174a)) (q (w 0x2f245678028944f 0x1c34260868d0d92 0x1d2c34d8d9f0e22 0x28d47818c469533) (w 0x29c47ed8bc30d92 0x213c42b870f0e2a 0x113c6bd85530982 0xd740a785970a02)))) (q (q (q (w 0x20445388aba959f 0x1b245b08bc9131e 0x176c388870d0982 0xbac54c8acf959e) (w 0x165c3f88a8104ce 0x1d2c34d8639089e 0xb2c5364a998a02 0x5dc7704d41889e)) (q (w 0x1c545388b390e3e 0xf1440d88110faa 0xfe46a080c31cfe 0x1c3c26084e3136e) (w 0x1a6c31c85630bee 0x92c3bd8323140e 0x23b457b844f0a02 0x3634072874b0266))) (q (q (w 0x17de1c18ae6878b 0x25fc3468367136d 0x17dc50283c50e1a 0x2a644c688ed15ee) (w 0x4cc482874b0d36 0xbac5674367944e 0x14042278a8104ce 0x2dcc2fb8b00878b)) (q (w 0xd9c2d189a7078a 0x289c3a5869b0c72 0x2aac4bb4367974a 0x130461d8a35018a) (w 0x35ac38785db103e 0x1a6c22786d91ad2 0x5d428d40c58e96 0x1c7c1be8b390c16))))) (q (q (q (q (w 0x1c545388b6f1862 0x140440d88110faa 0x355c5e443c58646 0x12cc4bb85a3078a) (w 0x1a6c22780c51302 0x2f744ba851f0e96 0xdf47b140c5873a 0x198c738841f0bb6)) (q (w 0x77410882171182 0x38ac29a8d9d05a2 0x1d2c2d18eaf0c46 0x30943ce9090842f) (w 0x2f5c0be83fd09a2 0x25e4482844f12ee 0x12ce4ba859712d2 0x14d40ba8c1903c9))) (q (q (w 0xdf4014851b0d1a 0x5445bf8cf50c4e 0x4cc59a88df003a 0x14046c683c51656) (w 0x12cc2d182171302 0x2f744b48597018a 0x24141b3892312ea 0x6741ce844f14d6)) (q (w 0x2afa00ec74b0d36 0x12d46b440c589d6 0x1a6c49a8eb71406 0x41020f2c4a30e96) (w 0x207c076847f0a22 0xe0c09c80050fea 0xd7421c85a30992 0x1a6c22785970fe2)))) (q (q (q (w 0x7721b3c28b0e96 0x12ce34686dd1a96 0x7960f283670775 0xc9403483dd086d) (w 0xe0c31e83b1075a 0x20cc21c85a30992 0x24140768e7f101e 0xd7444d80c10fea)) (q (w 0x1b9c22785970fe2 0x7941dd82e10c72 0x176c2608d7a83cb 0x1a6c36c8d690e1e) (w 0x262c382890e86cf 0x1d2c1b380310cc7 0x1e760f284a3089e 0x280c134821713ed))) (q (q (w 0x128c1ae874b126a 0x6742cb801d0f3a 0x2e9c29a8f26842f 0x27dc42a86b10b46) (w 0x9b401081750f8a 0x23ac1258ba316fe 0x1f340a789351316 0xb8444d885d0f52)) (q (w 0x1e7410b84a30b2e 0x1fc41ae80c10186 0x740f2844f0b2e 0x1abc5044021833a) (w 0x244210bc74b0d36 0x85c508879d8e0a 0x794010898d13ea 0x745ef801d033a)))))) (q (q (q (q (q (w 0x156433c8ec2803b 0x1a6c62d868d17a6 0x862d785f10e96 0x7964c787a51225) (w 0x92c28180ed0f0d 0x9bc51a8355049e 0x1f2438a8c1f0ab6 0x204440b8147029a)) (q (w 0x11b41988beb1036 0x198210bc591089e 0x2bb43159001081e 0x2dfc18184f109c6) (w 0x17c4492899911c2 0x15b475d826c8607 0x155c2ad8535028e 0x2c4c51b8ff8881f))) (q (q (w 0x206c40887d50e2a 0x21e4207835508d6 0x92c0be878b1cfe 0x17c431c844f0606) (w 0x1d2c34d85af0982 0xc0e060890505c2 0xc0c09685f71205 0x7942c88383042e)) (q (w 0x13042f88eb7120a 0xb843a5869b0b5e 0x119c1ce80210e02 0x1a6c2d78eb683cb) (w 0x36d448742178e96 0x27dc4c583830496 0x1a040f282170946 0x1c1c34d85f10d5a)))) (q (q (q (w 0x1ed20f2c4670e96 0x260461383171f9a 0x5f425189730bee 0x29642c8843912d2) (w 0x1c1c34081e512ee 0x742f885af0d5a 0x6741ce844f08ce 0x7a00ec74b0d36)) (q (w 0x25741c181390a6e 0x113c75b85850b46 0x253c4af874b0d36 0x201c3f7828b06ba) (w 0xe0c6da88fe803f 0x252c00f87ee8273 0x25741258138803f 0x1ab410b8681129a))) (q (q (w 0x252c00f895b0be2 0x119c34d874b003a 0x3b43eb401d833a 0x113c5e18b0b1e06) (w 0x3e4200fc35d0b2e 0x5dc1d6899506fa 0x17b45cb842702ea 0x158443787b71a92)) (q (w 0x18940228e7f0ec2 0x205c4718715183e 0x1c445e484e31022 0x18e43738af70856) (w 0x30447a80bd0186 0x14d43d7844f1a5a 0x154c2ed8b83142e 0xb8c17090510b2e))))) (q (q (q (q (w 0x215c5d3867504da 0x26cc00f87c706ba 0x3c0a09cc14f143e 0x311c30d8ee1149e) (w 0x1d0451885010e32 0x19d433690510272 0x1f1c42b8ba71706 0x287c31c801f116a)) (q (w 0x30c1ae85971366 0x4e62278d2d017a 0x207c28d851119bd 0x6643138a311236) (w 0xb845bf844d1136 0x15e20f2c74f1286 0x238c312907b082a 0x19fc6a581dd021e))) (q (q (w 0x1c446a9811d0bf2 0x1d3c4a181e515ee 0x160a0f2c6bb09d6 0x238c0ee84150332) (w 0x1a3436d86dd0a66 0x1c3c2fc86590c9a 0x1d3c4a18af70e22 0x187210bc6bb09d6)) (q (w 0x13e4390847f06fe 0x35247008f8f0da6 0x1a45cb88d30456 0x21e43d18f770312) (w 0x22bc0768e7f0ac2 0x28c43d487f5103e 0x2dfc226889b03fe 0x26cc50f863905c2)))) (q (q (q (w 0xd740a785971286 0x13ac3a780bd0186 0x30447a813913fe 0xc0e145844f1a5a) (w 0x2e5c0ee82c71a91 0x15842c181750332 0x1c5423f804506fa 0x216442784f90f62)) (q (w 0x193433f88990a66 0x85c2ed85f90cb2 0x1aec0f283030e22 0x165c4a189b3143e) (w 0x30c05c835d029e 0x27fc275874f017a 0x34b406088f50272 0x1e020f2c563089e))) (q (q (w 0xd742cb82e11136 0x1f5436b42178496 0x1c442ed889910b2 0x7944ca824b042e) (w 0x13ac3a7835d0b2e 0x30447a813913fe 0xeb20f2c44f1a5a 0x1c545e1847f1c8a)) (q (w 0xe0c5c1884f10ae 0x1d3c27581e5142e 0x30447a813913fe 0x113c2cb835d1a5a) (w 0x2aa46718b1a8273 0x7964118c1f103e 0x34a210bc01d0fed 0x2f547ee84cd0986))))))) (q (q (q (q (q (q (w 0x19c428243038a02 0x15a2181c30304de 0x3b450b88ad0c32 0x15641aa85850b36) (w 0xbdc13a81470abe 0x205c3e48b13183e 0xbb4236881b1022 0x28c433a88f50182)) (q (w 0x1a34260843509d6 0x113c62d8ad91572 0x17c435189b3143e 0xbde3a78139141a) (w 0x29b4257850d1f51 0x1f1c38a8b0b08fe 0xd541ab88310f7e 0x103e28f86e7089e))) (q (q (w 0x206c03287c91f29 0x113c207846f191e 0x240198a62881f 0x1b6c2f88c5102de) (w 0x10563a784eb1b42 0x10e61c1889508fd 0x203c4198325086d 0xeb473f806907ba)) (q (w 0x307c23580ed0762 0x10e440f88231552 0x103c05c841506aa 0x16142cd8a170706) (w 0x7fc518868d1cea 0xc2c5bf8fcf1b42 0x1b9c227811309d6 0x250c4d98a1f0c72)))) (q (q (q (w 0x4e450685f10d46 0xbdc170874f0a3e 0x744be8963042e 0x166c6e44325833a) (w 0x16441c18f7887bb 0x53458983dd142e 0xcc440881470292 0x11b433a824f049a)) (q (w 0x113c26084350e02 0x17c435189b3143e 0xbdc3a78139141a 0x323c0338bf88663) (w 0x19d4127824d0ada 0x2c6c6fd838310ba 0x15641aa8a170b0a 0x77c0fa8c5107ba))) (q (q (w 0x368434686dd061a 0x26cc50f844f0662 0x4e450685f10d46 0x30417b82e10e9e) (w 0x85c192897d11ea 0x760ce801d12c6 0x28446cd862f16fd 0x92c0a7898d126e)) (q (w 0xb84185826f04ea 0x1ec438a80448273 0xc8c820419d9cfe 0xbde09988ec842f) (w 0x912186c635187d 0x91604f80970426 0x1d34192cc491405 0x21dc68843318e7e))))) (q (q (q (q (w 0x10b4709440f9a4e 0x305437e8b7c882b 0x2902216c31f02ee 0x2bcc38a87dd051e) (w 0x3bbc1368b3d0f7e 0x8c4227877b0ac2 0xa3e216824b029e 0x5ec2a087a91829)) (q (w 0x13ec5c28e7f01d6 0x1b9c227828f09fe 0x8c448280bd0186 0x21444fe417b8b2a) (w 0x208a21bc74d085b 0x109424086131b4e 0x113c73f90411b9a 0x10962618501120a))) (q (q (w 0x10e63d4881f0089 0x22c43d88b450089 0x185460d4045916e 0xb8c33680450e32) (w 0x292c44d854f05d6 0x130c09684250872 0x8c42278469099a 0x16540a7840f051e)) (q (w 0x30c05e89050a02 0x10963ee8342881f 0x2a2226c6dd1885 0x13c438540a98db2) (w 0xc8c48144af8bfa 0x14161ef85ee89e3 0x2222a0ce330c8a 0x30dc10681ab0122)))) (q (q (q (w 0x18540bb8ba30fa2 0x15843b08eef0efe 0x6b2044c3230462 0x313432d8f7d1f4a) (w 0x264c3d289188123 0x1a6c2ce8eb70357 0x1c3c1708bec841b 0x29b423784c106be)) (q (w 0x1f2455488611fba 0x28d4413881f1046 0x83450a85910706 0x28744d78a2d0db2) (w 0x113c696869b1416 0x4e458b8a6c841b 0x221c43e87c91552 0x13045c587c68a9f))) (q (q (w 0x176c6b4870b0272 0x23b436c854f0c96 0x113c696869b1422 0x10bc09982310b32) (w 0x33dc0038c2e8273 0x21f4554846f06aa 0x376475b860b1c66 0x1ac409c859d0a76)) (q (w 0xe7434d844f08f6 0x197a09cc42f0b32 0x113c43d8715146a 0x17bc3e48fdc8a9f) (w 0x183c26684c3104e 0x34b4373892d146a 0x197c2a9c905089e 0x4e42a7864b0c92)))))) (q (q (q (q (q (w 0x8342cc842f0462 0x1947ac81888273 0x221460a81b51d66 0x53c0bd801f0f5e) (w 0x2f40618a11144a 0x8c42178599120a 0x149458a8388803f 0x20f443e80ed1e06)) (q (w 0xd9c170889b0fea 0x1664482844f06ba 0x30fa0c4c231085e 0x176c3058d691c86) (w 0x7c0c488d6841b 0x38a44c8401f8ac6 0x39fc7898dcd0ba2 0x11a40768f03075a))) (q (q (w 0x22145a588410a4a 0x182c719887d10fe 0x14fc2ce8dd91d6e 0x241434d844f003e) (w 0x390200fc42f0b32 0x24b41c18a3508d2 0x197c0c4c42f089e 0x4e44288599003e)) (q (w 0x38cc672887c803f 0x3c8209cc8b90c16 0x11ac0da8065122a 0x2aa41a1852104d6) (w 0x221c43e87e30f62 0x378c30583171c66 0x1abc09c43899172 0x10bc2cc84f9207e)))) (q (q (q (w 0x40fc35783888273 0x8c409c80bd120a 0x140c6e88599085e 0x7c27c84ff09f6) (w 0x2c3400fc2a3089e 0xe2600f80308273 0x24446cd825f1319 0x1a240e8862f05c2)) (q (w 0x24dc36c869b1a26 0x113c696902a8a43 0x34b44fa852111da 0xde43494521889e) (w 0x16740a1800b1be2 0x2dfc6978efc8a9f 0x1a6c257854f1a26 0x3654317862d0db2))) (q (q (w 0x191a2a7c59d0a76 0x373c23f85db073e 0x1f141aa87151102 0x92c7068dfb0f7e) (w 0x3adc475898b05da 0x153c251859d089e 0x167429d8d950c16 0xe7434d84670a42)) (q (w 0x4032290c2310b32 0x30fc6cd890f062e 0xc2c44d862f0f9a 0xd741b382e116fe) (w 0x1ac422789f5126a 0x128c47545ed8946 0x186e06085ed0bf3 0x30430d854f0bf1))))) (q (q (q (q (w 0x7c1ce84670a42 0x14861c481390b32 0x27d449b8b551d05 0x137c27390488c37) (w 0x17b447588db1d06 0x113c30d8d2d0182 0x29b22f6c6d90d36 0x262c260824b15f2)) (q (w 0x24d44758eb71d06 0x378c36c84a30d36 0x153c35888b90c5e 0x186e2ce8467073a) (w 0x153c30d80c10bf1 0x378c316862f0bda 0xe2429084f91172 0x119c35881390b32))) (q (q (w 0x1c4209cc01f073a 0x11365bf870f089a 0x148647c8125123d 0x22b4032817f0365) (w 0x113438781ff05c2 0x2aa47ee8a6d0982 0x209c40f87b10f92 0x17fc584898a8a9f)) (q (w 0x2dfc2608d690f1a 0x22e46f1821f1d06 0xe0c2a7847f09f2 0x268c49a89f913ee) (w 0x1abc36c869b13ea 0x8c4251844f1a5a 0x2dda2f6cb0d0b32 0x21847ee8e0d06be)))) (q (q (q (w 0x207c41187c91636 0x3a0a30dc2ed104e 0x87c1e483d109ea 0x13e445c8de30bae) (w 0x16641c1861b08fe 0x24d44fc88eb13ee 0x113c23389fd1346 0x13d635786d90d36)) (q (w 0x13d2186cbbd0619 0x2a227ac5ed0946 0x3cbc4c5833916fe 0x24d4357869b062e) (w 0x108c79086028153 0x1c2c0bf85db0c8e 0x182c25484e30ade 0x2a45de8c3f1dfa))) (q (q (w 0x218444089f5095e 0x208c38a87d5000a 0x113c23d8827103e 0x1abc36c869b0dce) (w 0x27f4118859913f2 0x2c2482640058706 0xd9c6b489f50bfe 0x378c2eb863316fe)) (q (w 0x28d468784f91172 0x113c49a89f7000a 0x2f406086af0db2 0x17e427a84a3120a) (w 0x4e41c484f50182 0x7c3f74005803e 0x34b446b4005800a 0x4b4278401f889e))))))))) (q (q (q (q (q (q (q (q (w 0x16642178231113e 0x376475b860b0356 0x7c054c5010b3a 0x102c50541398d36) (w 0x2aca0bfcc01140a 0x7fc68d83030d92 0x1f2445a844d1fba 0x2e3c26084cd0986)) (q (w 0xe0c51a8bd5104e 0x113c49f8a1d142a 0x3f7456e43038a02 0x197a1b3c7c9080a) (w 0x241418185991b56 0x1a6c696850102fe 0x16646d5417f889e 0x4e40bf88f311de))) (q (q (w 0x198a09cc44f0266 0x27d42ce817f9d6e 0x22047ee85408607 0x8c440d88170f92) (w 0x27dc836840a8713 0x27f42cc830309c7 0x34b4002869b0272 0xf8209cc4a3089e)) (q (w 0xc0e28685090712 0x173c58a8ad51425 0x103c5a844f18b9a 0x3f8c1259040881f) (w 0x1c54096846b1482 0x20f441d83851552 0x24142278f5d04fa 0x293c5b7427d8a02)))) (q (q (q (w 0xf1c73f838501da 0x11a426684c312e2 0x113c2078a0704fa 0x3f8227ac599120a) (w 0x41042f085df0636 0x290444c8e7f0ec2 0x29c442a843908fe 0x204440b8aa90e2a)) (q (w 0xd740a78599089e 0x2f448280c3051e 0x108c2028c5c8637 0xb84215454186fe) (w 0x2902215ca4b1136 0x1ea440f81b513b2 0xaf418d8bc90856 0x2e4227828f1316))) (q (q (w 0x166448280bd0186 0xd740a789f90462 0x13d483684f513ea 0x2a40bf442b885a) (w 0x4e434d842b0b3a 0x7945b740a9800a 0x7fc73f8eef070a 0x11344b883c70f66)) (q (w 0x130423484cd0986 0x36ac13e893911de 0x2414060844f09ea 0x138c2cc823109e2) (w 0x113c054842d0b32 0x128c09c80050d36 0x1f24082806a8153 0x10440d877d0ace))))) (q (q (q (q (w 0x11bc09a8dcd1482 0xd742a087ad1192 0x10bc280844f0b26 0x201a082cafb0986) (w 0x4e64ad859d1d6e 0x253c4af8959020a 0x2a434d84a312c2 0x36ac3f74105800a)) (q (w 0x4140bfc95d0b1a 0x140548961089e 0x4e42c98ad6820b 0x25844a7895f12b2) (w 0x4140bf869b0946 0x113c00280a912c2 0x3be42a9864a800b 0x113c51a88231102))) (q (q (w 0x2a621782310b32 0x130c0768f031dd5 0x2fba082c469099a 0x13ec7908e4900ca) (w 0x414235852509fe 0x22145548b4b1082 0x1664227887d10fe 0x1209cc0bd085e)) (q (w 0xc9c1b3417f886e 0x227c443887b063a 0x140411885991df2 0x29c469341e5885e) (w 0x166477c81e510f6 0x7a0f2c5010462 0x130c0f2860b1bb2 0x244c4828afb099a)))) (q (q (q (w 0x113c2cc8dab025a 0x101476283e0803f 0x21f443d8aa914e2 0x336c40d41e5889e) (w 0x51c04f846f00c6 0x39d448b807d06aa 0x176c4668dcf0ab2 0x38cc3228e2f083e)) (q (w 0x1b9c227811303ca 0x268c11885990d36 0x79629d859d13f2 0x3f741ab8ec515b9) (w 0x1f2458d8a71080a 0x21f443d831d064e 0x1664324889f110e 0x31b413a431d8462))) (q (q (w 0xd541d5855d028e 0x3b12193c53b0b3a 0x11bc58d8389115e 0x1b9c18e8423064e) (w 0x113c69685990d36 0x19145508274863b 0x373c2ae85db028e 0x14241c4846f06aa)) (q (w 0x23ac176831d0a1a 0x166434d86e703ca 0x16744fc89a30462 0x34b400f89f50a76) (w 0x5540d641e5889e 0x209c40f87b11552 0x554836847e82ab 0x15e42bd837d02ea)))))) (q (q (q (q (q (w 0x167429d81e50c16 0x8c42cc869b0d62 0x1d34198801f13ea 0x7c271844f1a5a) (w 0x1664198874d089e 0x1fcc0a4819c803f 0x184c2f783c70ffa 0x192c26684c3020a)) (q (w 0x113c09c827d1c66 0x241411885990dce 0x2c52082c40f085e 0x14040828d2715a6) (w 0x3492082c2310b32 0x38ca09cc5df17ea 0x22040da847f074e 0x22c445987b1168a))) (q (q (w 0x4e47d48ec5116e 0x3e0209cc2310b32 0x177c2148d25149a 0x15d448741558b32) (w 0x3bbc2b08045033b 0xd0a0f2c14f13f2 0x226c3ee84390f3e 0x27e411885e103ca)) (q (w 0x15d482041e5829e 0x1c5453884391482 0x79444c884f1496 0x18540aa8fa90da2) (w 0xa3c18d8bc90272 0x30c2cc86e7089e 0x53c4fc8905017a 0x304082854106ba)))) (q (q (q (w 0x7963a6810520da 0x108c20286131789 0x17bc0ef8e7484fb 0x38cc32284290bb6) (w 0x85a18ec2310b32 0x290438f83850652 0x21ec38a8a7108fe 0x2414373844f063a)) (q (w 0x85e2cc823104fa 0x180c0d980651e41 0x11fc41387150f62 0x15e42bd837d02ea) (w 0x1b9c22782170c16 0x41448280bd0182 0x14ec2cc823104fa 0xe9c71d896e842f))) (q (q (w 0x220423f8e3306fa 0x22c445987b1168a 0x8c42cc8ec5116e 0x2e3c45a819c863b) (w 0x182c2bc837d08fe 0x14ec10b86d1063a 0x102c4fb86b10b3a 0x27e42cc869b089e)) (q (w 0x794836810513ea 0xcc40bf801f020a 0x256200fc0050e9a 0x143a6817f8546) (w 0x8347c04005803e 0x205c3f188811c66 0x1abc39f82311036 0x6764d4839a803f))))) (q (q (q (q (w 0x1ff478b87b109b1 0xd7408a83b50176 0x1f9c00283128177 0x18bc5d04005803a) (w 0x7960028368822b 0x2a3a106c60f1e9d 0x524136421783ca 0xc761358f4c8627)) (q (w 0xc0a193c0d11845 0x27fa181c6e7089e 0xbb447a81e5018a 0x34b450686a305c2) (w 0x113c10b897d12c6 0x4002198c0051462 0x145c28a8d9b04be 0x7447fa862f1236))) (q (q (w 0x1a8c4a18d13095e 0x29e21b3c7430db2 0x17f47418737177a 0x250c55f870b1e2a) (w 0xe263a186d90d46 0x1a6428b862d14c1 0x137c273824911c6 0x1d0c1b38389086a)) (q (w 0x14ec19881e513fe 0x34b450686a30d6e 0x113c10b897d12c6 0x7960028a310db2) (w 0x285c5148ea10151 0x343c0918a348153 0x250c4d98a1f0a9e 0x113c6968a0d0d46)))) (q (q (q (w 0x27fc4d087430db2 0x28c40f28a170152 0x7451485990462 0x1410b897d12c6) (w 0x130c63f8ef68153 0x140457d833f099a 0x48e17182eb04fa 0x1aec76b80ff18e9)) (q (w 0x2d4087846483cb 0xcc40f2811c8663 0x11ec233825b1712 0x79647a89ff09d6) (w 0x2d605a84bd08c9 0x205c21488811f01 0xcc62cc83e115ba 0x22c42c18b4519bd))) (q (q (w 0x1b4447185750c62 0x7fc0cc83310952 0x26cc50f86e7089e 0x1aec118859904fa) (w 0x4740788ed68663 0x7745c480b503ca 0x176c2ff85fd0662 0x250c23d84671d5a)) (q (w 0x27fc29d84eb0d46 0x99441741e591ea 0x3b8c07183a320ee 0x2d142378a4108fe) (w 0x22bc45887b11552 0x7943648575116e 0xb8413e8a0d1236 0x48c17182eb05da))))))) (q (q (q (q (q (q (w 0x16642278d2d0152 0x28a44b18231042e 0x287c4d9897d003a 0x7961458563000a) (w 0xd5c2148c73026d 0x3bbc7648c1f0f26 0xc0c1f08615102e 0x9f437385110a12)) (q (w 0x48c17182eb05da 0x8c42cc844f1a5a 0x41dc3688ea484cb 0x394165846f07c2) (w 0x92c191877b199a 0x1b9c2b181e5132a 0x34b409182ed04fa 0x9941188599089e))) (q (q (w 0x7451482170152 0x287c4d9897d12c6 0x102c50b4123800a 0x287c22782650246) (w 0x85c2cc897d1366 0x1451480a912c6 0x30c41374123803a 0x1f6c3ee8a7115e6)) (q (w 0x28a41188cef0686 0x25f44b180a90246 0xb7a091c005003a 0x79612d8b89016a) (w 0x1405488950245 0x27fc3a18b7a8153 0x2e429f891b025a 0x2fa2091c0c111ea)))) (q (q (q (w 0x996351891b018a 0x30447a8123141a 0x13e480942cb85c2 0x5ec14789ff05bf) (w 0x2e44a189b3143e 0x30447a80bd0186 0xb2c518417b9462 0x7400280a912fa)) (q (w 0x15d40228560851f 0x3ea430a86d11dde 0xc6c5e481550272 0x113c506891b0a22) (w 0x30c4d98a1f0dce 0x166413e826b017a 0x258c51481050462 0x1c5430141398182))) (q (q (w 0x15841ab83852046 0x7fc2548eef15ba 0x17fc12e81dd0222 0x1b9c22787130d32) (w 0xb6c17182eb05c2 0x119c23d80b50d46 0x22bc022908482ab 0x246c0aa86c90aea)) (q (w 0x1aec09c853f0a76 0x250c4d98a1f089e 0x9ac13380bd0186 0x474118859904fa) (w 0x4144ff84eb05c2 0x23d405c89631452 0x294a022c5630182 0x1c14044813981d6))))) (q (q (q (q (w 0x8c42cc827d089e 0xc745fc86fa8113 0x11450b83830c1a 0xb8c1478089132a) (w 0x287c133826b05d6 0x85c2cc82311366 0x30c00e8a2912c6 0x144be80a9017a)) (q (w 0x296c24587ea808b 0x18bc0cc8dff0e7a 0x48c1858b7f1612 0x23d44a185c9141a) (w 0x22635b86d90182 0x48e61f8743094d 0xc2c5bf8b090c5e 0x119c04482650d6e))) (q (q (w 0x23d41ce894308f6 0x12bc47140898182 0x1d0c80985170a2a 0x5ec50686a31072) (w 0x2e451489631286 0x265436c80c111ea 0x85c0548a310112 0x226002801d12fa)) (q (w 0x27fc26087431ccd 0x28341ae85d50c7a 0x55650b8a290b32 0x5ee2cc8ea10311) (w 0x3160aa86a30189 0x33e444087c3112d 0x145451a88e31046 0x33845de860b09f2)))) (q (q (q (w 0x3141858b091b36 0x5ec4ff874309d6 0x16641188943089e 0x30447a80b91452) (w 0x31635c828b142e 0x3144ca824b19d9 0x28c40448a170706 0x2a410b8963003a)) (q (w 0x2c72044c00512fa 0x158430a826d0292 0x3b8c197871f1862 0x1f7438a8a7115e6) (w 0x144419483430fb6 0x30c05e891b0462 0x287c4d989631452 0x22400e8045089e))) (q (q (w 0x116002897d0152 0x37a062c69b0b01 0x95478e40df84aa 0x5ee15c8ae882ab) (w 0x334a132c2b320b5 0x1aac68142678572 0xa3e35d8d4a84d7 0x12ba165c5a5071d)) (q (w 0xd245a942e38d46 0xc0e35c8f1e85d7 0x1e1a185c5971705 0x241478b431b920a) (w 0xcbe38b8fbe863b 0x3212198c69b1239 0x409c560433f8576 0xd9e2cc8aea8693)))))) (q (q (q (q (q (w 0x12d2183c2bf060d 0x1a8c22643898cae 0xe8e26d87ec871f 0x10221a3c3471c91) (w 0x16b41a543ab8566 0xf862e58bcc8697 0x20fa204c5cb1ecd 0x16bc3de440f81d6)) (q (w 0x8362e6820c8857 0x2d2221ac2b91db1 0x409c64b44378b1a 0x102e2c6840a8873) (w 0x39ba226c5a70e59 0xb0410a44a98b12 0xef634e83bc842b 0x2b82257cb151f19))) (q (q (w 0x219a25ac6a70612 0x1a8c18344bd8b12 0x130e1ae8f50860f 0x395210ac5ab0429) (w 0x16a440644df8d62 0x138e26f8a2d1392 0x210c0e8833d1951 0x2e745948d7f1ab2)) (q (w 0xadc1848d6d096a 0x2cb46e9433d8d36 0xcf42ce880d1086 0xadc3588b9d096a) (w 0x3e458c433d84aa 0x14846bf84b5a11e 0xcf415b828b04c6 0x23e40998a0289cf)))) (q (q (q (w 0x167413b880d0e9a 0x1419e82b709ce 0x138e16184e2867b 0x16dc6b481f90661) (w 0x270443183318612 0x1a6c1618dbf0b52 0x138c25186390e7e 0xb0c40644e3979e)) (q (w 0x138c5e784e78b3a 0x13d67cc891e89c7 0x1f5438a84a31406 0x328c237881b1022) (w 0x2664271839d089e 0x1f5438a84f48a43 0x182c719888710f6 0x28b42178dd90b32))) (q (q (w 0xb0c25184df1406 0x13d627189990a42 0x24620fec0fd03f9 0x20443ea87151f32) (w 0x27f41ae846f1036 0x137c2518a0b1326 0xbda290c44f0586 0x113c217801f1ee6)) (q (w 0x7f414445418b32 0xcc4251873f073a 0x299a0fec35d0586 0xc04576890f09f2) (w 0x21541b388cd03fa 0x205c3ea8715183e 0xd747b9881b1022 0xcc40ab854113ea))))) (q (q (q (q (w 0x18e42cc82c30946 0x1cfc358844f0a42 0x7f627184f509ce 0x2372144c2c31cbd) (w 0xb0c33287ef0266 0xd7414489610b26 0x256a144c73f089e 0x7f44b3828909ce)) (q (w 0x7f6002833d09c6 0x280c14581331fa9 0x12d2144c9cf093e 0x17fc6b4433d8516) (w 0xcf46bf8ca51612 0x98c39f8c871bae 0xcf612a86b5056e 0x323c40881a71ba9))) (q (q (w 0x28446518f731bd2 0x16441c1839d089e 0x1344283892c86cf 0x28b42518fd51406) (w 0x259c14483671b96 0xadc35a833d1436 0x14227847b0516 0x34c563428983fa)) (q (w 0x1a1c21543678612 0x32c44f1442b9b96 0x164448f899908f6 0x26640be8bcf073a) (w 0x12d62338a1b12ce 0x242271c4f915d9 0x2c4c16688551a6e 0x205c3ea87b10e2a)))) (q (q (q (w 0x5f4227881b1022 0x30f448440918a6e 0xb360be881b0faa 0x13042688aef11c9) (w 0x113c166846c89cf 0x33744c284e7138a 0x1cfc36c8a8f094a 0x140fe8289096a)) (q (w 0xc04271892c859b 0x26345b9851d1842 0x20344c58d770986 0x119c4c78b370946) (w 0x1b643578263089e 0x3e6448944e38e7e 0x206c40887d50e2a 0x139e2278a051ee6))) (q (q (w 0x147461083090dd9 0x128c40689f709ce 0x139e39f84670586 0x116622784591ee5) (w 0x24b227ac13311b5 0x87c5a7891909f2 0x13d618484f516b6 0xc2427a84d111b1)) (q (w 0x2034488851d1842 0xc5c3da80e90586 0x113c233851f184e 0x16441c1873f0d5e) (w 0x13d6273817d08b2 0x14e4290c3211e59 0x5f41c1859109ea 0x12d422784e309ce)))))))) (q (q (q (q (w 0x12d4251817e896b 0x140fe8289059a 0x3f2c0998ac882ff 0x24220fec005151e) (w 0x7f43bb8289928a 0x25620fec4a502fe 0xb3682384a30266 0x27f225ac94511fd)) (q (w 0x4b446c44e3941e 0x6f47e584e78266 0x1d7c4c544f59f96 0x150625184f50a73) (w 0x2f2c51985f713e9 0x34c1b38e4d0b0a 0x1d2c131844f0612 0x119c1ce82c30856))) (q (q (w 0x5f422c8bda8a9f 0x10ac26f854f119e 0x11661ce84670586 0x23246e680670ecd) (w 0x24622a9c35d16a2 0x7e43864567928a 0xa401686c302e2 0x3bdc070860b0206)) (q (w 0xc8c34d85011b1a 0x1f543d88f2a805b 0xb44fa8f731036 0x1a4434a85670462) (w 0x16dc70a81470492 0xc8c227830901a6 0x150422c8c010586 0x154e2278552805b)))) (q (q (w 0x3ac07285cd05ee 0xc8c2808d8d1dee 0x32422b3c23104fa 0x185433686d10812) (w 0x2044538871f0e3a 0x19c77f44099ee6 0x302464785758852 0x3dcc40b8c1f06ba)) (w 0xb03 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,761166618121920597),(1,6235476935654773530676),(2,9335173996571569872981),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,448185376023136811059285499956),(14,9335137967774550909013),(15,844352185148803739824725557289),(16,76473745654667421163258044),(18,462799306899207946952516221462738133770261),(19,11327819764938919170474202828297563621463530061844),(20,9187550532977523703905),(22,189339823288573247760071346173213260347341125382905876),(24,139654687866976),(27,9002857885867424759941),(30,348491185613146131029134051706605989707829),(33,9150346227178059522133),(34,1139509673046237269),(36,38387453493357690512400415),(43,455616644585834438787806699572),(59,1044945626817962147),(61,562996686222671901),(64,66498963638429799104528517),(65,66498963782544987180384389),(67,6789217066326187851933),(68,9334863241597392969813),(72,3802430881593700079612417180358555956094042153),(73,138551150149788),(80,1044936280432255139),(82,38388006895679902000422967),(83,10404368998033204142103),(84,9334863241594775707668),(90,117661972979867),(91,8080475631340185878675),(93,5323619865338026030197039250430000306553136726025581937885190),(95,23112771417947855561697743139509727121811893297207),(98,1148557009912176828),(102,8412530535465772695652),(106,81919253839900),(108,99515802632276),(109,1711436586065502237),(110,64382089111547529435299997),(111,959367338091946117),(118,99135754523020228232028167),(123,117659959222405),(130,42039411512521396782464651396487913493),(131,257519336601526065335468851208),(132,34156139369251541321482288),(133,484579372508112752506939652381696938246166),(134,9002857885317668872340),(138,9408884439714383716527),(145,5172640921553532046691295253037246),(147,5213205739551393018541605312037012),(149,10470162529),(152,631419243840446821342454792354),(156,26297162171439285639913479),(157,10847144907794660253702),(158,616563963369094323334083297414),(169,315812612174597928253437436930488829124628),(170,125906363785349),(171,123157517402166),(172,10773348923201055662084),(173,10773348927599370608644),(180,616568497283720817802066059390),(183,810742502202318980),(184,1026915284316102788),(185,2854839792542893159862446100720372893388030005),(189,104465886945415),(191,76473745325848015126831124),(194,1569464773211923589773926769429026628117574601090802188309),(195,14130777971496369930290),(196,2292169807874229063816418748342293),(202,574473093789347041394067308676),(206,631417430341109003547737391303),(207,1035923583082487942),(208,1035927981732978822),(210,792375319181330021054232731685),(213,72542264296177071177769013),(219,76473118411300978417803400),(222,15033663584),(224,1569464773578759884412165738078471590743486344568922210326),(231,76771438561932525716299829),(238,102266259734690),(240,71946493676245762537683182017566621702),(241,6235476935654773530678),(242,41543324348218522390642658449754120375),(243,762659319474213650280250245124),(244,15385147558008279416877),(245,9408924968812025708689),(248,9445854497301805334697),(254,76473745325826574515765268),(256,1035883995898568791),(257,9445854496202495025321),(258,28082517539450735519250116037787066423),(259,633902378470284659869381042359),(262,279808000370424893023302664236),(266,5132066193685581301933579888132193),(267,9334863241594775707720),(290,72543223797123918272233608),(303,3210003715043230998548),(304,837769598330101906),(306,1040432131384615062),(307,1044935730206638215),(308,348491518001472786079252937666670958813237),(309,8560320698774204096645),(315,1153058409375260853),(318,38387564205347329960124464),(319,846777897163456660),(324,7379269634470957350967),(326,1535760461839237140),(327,8892375605650314944687),(336,76473450452716847795347620),(337,11275083816),(339,855785096552431766),(343,828761848849604741),(357,9076883578784056991945),(358,9335173989966849409064),(359,126035017979635242799349786),(365,9076897086833086128283),(366,9445881518899099820187),(367,631425893117043726534803882079),(369,9445872513899338244253),(373,32039670540121858879045636),(379,125354795368545),(385,77078245444448234050519202),(387,1139543212245295273),(389,107598198429891477224464425),(390,633902378470275652120437309614),(392,1720444885033271351),(393,11363464594523139973161),(394,14093884498192760496183),(397,1992383480595044417540),(398,1918587497101152796676),(402,17047486590),(403,990895282651799685),(405,144295676237479092629783422816950273032236),(407,9408663735841026392166),(408,631425893781194103468454224029),(410,123151745278007),(414,77078356174456670255489192),(415,77682892871240829436764310),(418,262470492295739760873408970758),(419,262470492369558262365773406226),(420,73751264213558706180432020),(421,69823804916390844010201257),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(435,1139546507760279709),(436,2031713),(437,76473561146694288360972489),(439,9003051565391755419781),(443,1026937276964864197),(444,954875284611965060),(445,1026937276696404100),(452,77078356138431724882682018),(454,13503584177088541343790),(455,77380587539282836839481501),(461,963883583378350214),(465,4612068857384486019092),(468,2535556245424471096730552237522982),(469,631407152995754114171500994708),(477,136904499298400),(478,5192913425520880274340167749632168),(479,5213203265182361028333447765467305),(480,136904499298376),(481,1474612),(482,844345233013134768511977668663),(483,15053020595190753755202),(485,923326993851793540),(487,932334193106534532),(489,77078319244940828349309135),(490,986377388634980484),(491,119860593524899),(493,14021056788617746849869),(494,9003096605238333579428),(496,309519165997544756919495245870),(509,13577312604388730724423),(510,144297005627761391776149135434725418500132),(511,13577312604388730724400),(514,15237582624165011775561),(516,11601929379992006942763407827220005828927754289172),(517,38387564200847579160395849),(519,31435871731117794429165575),(522,16711942216),(530,228702579818544),(533,76473745654667421163258040),(534,16107962480),(536,29319661241959791200559126),(538,74962182511248214003622052),(539,38387896287281850478157897),(540,604172472168369241219746988180),(543,9039904516195933970589),(546,136345280765975),(549,1080987069898621072),(550,4888632707463113293633383715586198),(552,1153060607526084765),(553,9335174032860353331369),(556,2821383228899114163058367354197910566312681492),(562,981902380739747986),(579,9003056068993060806820),(581,122608969900183),(586,704584),(596,7261914757906635710466344683380773),(598,1144050650633117751),(599,61147003104702867452716371966354128924),(600,1148554810352263337),(601,5132071149981424160061995609325730),(602,6198678013753545908264),(606,13208364209366677250121),(607,2031688),(609,31133566511758590756855849),(612,136904633532512),(620,10920940892388331790341),(622,191585238111962933170287292093003200170873410677817364),(623,1139547611097522360),(625,131956428996720),(627,1278049),(632,69517404073944176476626992),(634,139103254798517),(638,1720444883154198590),(642,307042076661112990063823175724),(643,139652338819167),(649,9445854496198266503264),(653,1071984270166769830),(654,1148554810352246968),(656,257522661221316976361771155487),(668,15033876534),(670,15436906723),(672,139104932503606),(673,9408961006402586574878),(678,42041723994456992720608713744097493142),(679,2821383228899114163067435773593559979419689001),(681,778592301082209080323026197972950817927403381052548464646),(685,1062977070777794724),(688,1823994134176776196),(691,20828137962973071823895535472999306225979327062036),(692,108202919607636519910301769),(697,2924887),(698,153825243944825769812522872142641324171270),(702,77380661420850121512042598),(704,692767312589129939540321173791569684545326329446990495750),(729,9187527987482803634230),(731,1139511872942538909),(732,42540245369819033059736523455644205224),(734,3468379745757912539167),(736,172880225866892682815704587143637203484692),(738,9150634525732254580777),(745,623994324093810170665763152005),(748,1144052860663316666),(757,13429734148748914294828),(763,38387195238940657974698025),(770,1080994217999302828),(771,1135039063399170220),(772,563012082606710825),(782,13503521126143398363182),(783,13503584176538181550126),(784,649855940775864581857919540781276209951488083643489992710),(794,1080995317645164718),(795,1144046262788145326),(809,191585055368496877402678428774544251483644044783100038),(815,15435874401),(818,42540427770363675948642656753667424324),(837,77380439965325850861543593),(854,76473745654667421699965096),(857,75264524642103917297320087),(862,118209849516195),(864,257513593650417505646485487624),(866,16710811732),(874,76473007717346079250292900),(882,1121499673590669476),(886,126454307012705),(897,604184865318429938479321612437),(898,4685864854622742945823),(900,9335178533710396661980),(906,3383639),(915,77682892848727232232439986),(924,1153061708313116862),(925,1035927976699158551),(937,616563963369094323335022846086),(939,5172638446277990208757447295500478),(940,1751936540138848260),(941,4612235505416387600413),(942,1769950938648330244),(943,12214607926),(944,1787965337157812228),(945,14352044320389790793794),(946,14499618272979467206722),(948,7748447747163028619411),(949,77380624522856170609688678),(950,9445818464106941358256),(951,31133308234815862091358230),(952,11400650838089163833364),(953,51344007465684647342795976970734829586),(954,37783433282889047305846804),(955,136901412061238),(962,1116992771669549141),(964,262472304688200871703243620368),(965,3800421137435417001991),(967,3350811),(969,3318049),(970,3350817),(972,3252517),(974,68913457641436382381924405),(976,3252519),(981,3449129),(984,3547433),(985,14942340130748496445506),(987,1783483730447679532),(988,1144014369366663191),(989,1842030525603495980),(992,13422567496),(996,3547445),(997,623995533130310267332199809188),(999,3137847),(1002,3547447),(1004,80273342496875),(1009,3547457),(1010,13577366650332836864017),(1011,2039880),(1012,257522057164172478927826354196),(1019,2031840),(1020,16912449633),(1021,936828446616682629),(1023,756685010740740136),(1024,224307217989731),(1025,309517654545131344502293340220),(1026,138554573168781),(1028,1945622115810689074),(1029,9335173990520497700918),(1030,1148557009912398008),(1033,886458763938104537795170590758),(1034,267426484283635801780595769380),(1036,2190757759251323293913484578168873),(1038,31133566489239492302766102),(1040,628948804112603823305607364758),(1042,37783433354946641343717405),(1044,1026900988382969956),(1045,900800198816596040),(1046,954843394345042004),(1050,2555846082366163931527589801771038),(1051,1134987379439861884),(1057,1143994578694602878),(1059,1080944183911415920),(1060,963850593599782998),(1061,819735405523927094),(1062,1035908187637710950),(1064,16107044961),(1065,3449189),(1066,3481957),(1069,614056042328513177039824937013),(1071,3449191),(1072,3481959),(1073,109961632555080),(1076,12416524340),(1082,1008886589873487968),(1088,3481969),(1089,810728206269186100),(1092,1860053722890649650),(1093,657604719426961424),(1094,8523251547150365327510),(1095,1121499673590669445),(1096,4169450589554852831249),(1097,73753367372096930460573897),(1101,126034354072493372836585513),(1103,314470926191642825358326612016),(1104,51177427936563469212387987540404125700),(1109,1819512527802261548),(1118,1026915284316102793),(1121,2109625644956453574011460675485704),(1122,604183654732200676539210301577),(1123,633900564749405726863184920672),(1125,9187577559523090243768),(1127,126458870857830),(1128,344407132535403286012850879467721116131485),(1130,17047216301),(1131,15301640289),(1137,136354073264332),(1147,5050884547584003509403190175776868),(1149,28317776298909169624835092882556359134184931999748),(1154,67),(1155,80273342496798),(1163,604186074354943536044875063464),(1172,887309742778802308),(1174,279805582297442758076450619465),(1177,226503556562992),(1182,136351724003460),(1184,107598235323386772274618404),(1186,572004987136565279),(1192,1396163716932059167),(1205,8560329705973257527462),(1207,1121523316177813670),(1217,8560329705973257527465),(1227,1148522920622301349),(1229,9408979025202364457129),(1230,101165137297417),(1231,115767265224433358701256726),(1232,2031772),(1234,77380144857964065217847501),(1237,250093207855174734044971270217),(1238,1080968925809049744),(1240,29319919527918515348176916),(1242,136349240836228),(1243,1026940575633997924),(1244,9408969982265559056532),(1245,77075810226508334890238102),(1256,574473698252265855907775185030),(1258,1843272),(1261,981901280825409620),(1262,136905304703060),(1264,77078356151936474907336882),(1268,1035945576267300947),(1269,981902380337037398),(1277,124826276812127629019258942),(1296,13208422760010325221414),(1297,208924121587772),(1306,12618036868861838114889),(1307,12618036870511105556559),(1308,9076653869361651949718),(1309,42208039758155370701052577470511071382),(1310,1720444885033271358),(1311,4686035992510107934751),(1312,1540282755446382614),(1313,779213455781740692),(1314,114860497212369227316109380),(1315,2031817),(1316,1720444882952806462),(1317,3416421),(1320,3383607),(1322,3416445),(1323,1589839396126556220),(1325,1071984270166614182),(1326,14093884496544566927422),(1327,77380661420844622678540462),(1329,8117549263472565567628),(1330,12655038443398636167190),(1332,38388006895682650913603639),(1335,9003074083391569952837),(1336,3383679),(1337,3137917),(1338,4686035995259021262879),(1339,12617964806318856790047),(1341,3121521),(1342,309521886228302930912586989648),(1343,41875631369449486008200261808541991044),(1345,9335174030110769250488),(1346,1153045214430617799),(1347,14227873876),(1348,16710893640),(1349,16644841544),(1350,16643784776),(1351,786504),(1352,136904633532488),(1353,38387232159450403762200638),(1354,3121473),(1355,2271904730338006202848682145497134),(1357,1720444885033271343),(1358,1544781406935744532),(1359,12416622632),(1361,13245226163519336554518),(1362,77380440032890839313989686),(1363,881516070503235680685217357860),(1364,3416405),(1366,169878707732528),(1367,3449173),(1368,115465033918161135642271766),(1370,6443040798),(1371,12415565864),(1372,9445881522748867313852),(1373,1720444884831944759),(1374,3137857),(1377,38388006841633956014825492),(1378,9076901567341157204118),(1381,4686035992509906731039),(1382,828761847775805576),(1384,16644276255),(1388,9445872508951536042172),(1389,5192923331458935516126291172958356),(1390,262470492037476332793191841836),(1391,16980549684),(1393,9445872513900343959613),(1394,9408695262688423854230),(1398,77380661434359819607163062),(1400,105015844151461),(1401,3416373),(1402,12416524342),(1406,25692699239112873404039188),(1407,25692699239113973116993556),(1408,1121528814003601508),(1409,257522057164249056065618214932),(1410,8781695141206178586793),(1411,631424380225586124581655298180),(1412,1148522920622260386),(1413,3514709),(1415,9445854497302006636713),(1416,631419546256495266526410383522),(1417,3383655),(1422,1819512527466643500),(1423,9445872513899069612189),(1424,115465033918152339079282710),(1425,257522661627167870579594543126),(1426,9335097462319832735908),(1427,272378244514514778272773226518),(1428,73752887558569537844977832),(1430,9076694401758298259591),(1431,14362091606),(1432,1711489362825265212),(1433,609126650177158998776142250116),(1434,215421516141055859897210675204),(1436,1396185707164614694),(1437,77380440032890839313743926),(1439,13134568226422340083780),(1440,74357940935341591244529842),(1441,1445724208050700348),(1442,3449175),(1443,3137879),(1445,3449161),(1446,257520848090887012944982867976),(1447,9445881522749001547998),(1451,623995533130310267332200071364),(1452,314474553079768617940953825316),(1453,1139514621721690274),(1454,846777897162416149),(1455,1144046262788087982),(1456,31133566520768538924982345),(1457,15302656100),(1458,314470321470415540720478142508),(1459,623994323909329235074650570885),(1460,1387141674270367780),(1461,7708197100478707265419444872511524),(1462,1121496924677243028),(1463,12618144956902162448454),(1464,2793801),(1466,886468435123296017398301794342),(1468,309521885785499995704404811836),(1472,13825794191),(1475,1013431426018943123),(1476,75566866777478066511241399),(1478,16913268860),(1479,3514711),(1480,28412966877252667945926678),(1481,8264713354956952477751),(1482,6494042135699504857224),(1483,89464348029142593159110694),(1484,936835043887792261),(1485,77075810226505036154028182),(1487,4686035998007800537158),(1488,8781695141208258961583),(1489,1396185707164639270),(1492,1387177408264028180),(1493,37726193094674034116331834788630563544042649567236),(1494,1540282755446382662),(1495,983027757818548728225922727940),(1496,9445818464106941382829),(1497,279807698323500495343442067494),(1498,633901471333153050184327495884),(1499,1135011022027194523),(1500,1148555905367113890),(1501,34155733401264832295256072),(1503,1711436586065731629),(1504,16710901844),(1505,3514697),(1507,257515709381291302889053274120),(1508,12544240884268099321929),(1511,139654687866952),(1512,4612100396326377136148),(1513,9187541525778134745284),(1514,38386973855493776128655380),(1516,136901412257846),(1520,8412616117598292582454),(1521,15385147574503101579341),(1522,122407650373614628820762655),(1523,31133566511758590756855830),(1525,31133234447846165530722324),(1528,77078356169960771102187701),(1529,544749234625593171526932471956),(1531,1117016417478754461),(1532,2150190453584585897409895756611588),(1533,623995531322313148935049543828),(1534,37783433354950489835978772),(1535,7708197100478707265419444872773700),(1536,1080989261941514281),(1537,14610298737421724516418),(1538,851279847053607069),(1539,15385147558010427047996),(1541,945894393560867997995703517246),(1542,1148554259522642124),(1543,73753035317191154129543332),(1544,8523251547150365376687),(1545,815249950523097250),(1547,609136019573626447386241278120),(1550,9002839869819446468756),(1551,3481929),(1556,8560320698775009263749),(1557,13208332683068834390054),(1558,1531332180906229780),(1559,40878608940755437874414784485063458950),(1561,12544222866021097775172),(1562,76775866181383915736252579),(1563,3481897),(1564,26297162157928486757777430),(1566,1396163716931960863),(1568,12618144956902162473030),(1570,6715317457704702353462),(1572,17046683745),(1573,267426484283635825972804730953),(1575,1121516167808778336),(1577,1540278906014556182),(1578,1711436586065690677),(1579,7674638263315883761806),(1580,4868332964281059952613237246247048),(1583,8855401035659521876039),(1584,995412079304810628),(1585,9076843046387410083975),(1586,309521886228293921513503588400),(1587,9445881518900173889726),(1588,257522056684620191652565516308),(1589,77078208587000982171091128),(1591,1022418282630906004),(1592,73752924623199418436657316),(1593,99135754491495030840434705),(1595,2109625640725028683870277619466262),(1596,1080963973643952151),(1597,628947897897719350262158770324),(1598,2535563671855448907461402672087084),(1600,8449437547608159715461),(1601,95042000586993349821140093904272599985261002130341894),(1603,77380661434325732129390767),(1604,9445854496202427924649),(1605,9002857884217955917981),(1606,8523251547150365401238),(1608,267426484283635822124312633364),(1609,16644276321),(1610,74357940935336641697374386),(1612,77075810226509984157679766),(1613,314470925933311840535187865622),(1614,4624656817023669537657511744184340),(1615,4686035992509906411542),(1616,1711437685778513980),(1617,9371972920119111884869),(1618,633902378470018916152197423266),(1619,9335097462319832473769),(1621,12544348966810663952413),(1622,2832532230897330712410396944071829557476925460),(1623,72846082621492610465308804),(1625,1720444885033402430),(1626,1720444885033213983),(1627,633902378211998707192077582498),(1628,767600205018338591858888204310),(1629,4949482416688578056022604863799428),(1630,9261364533069014925476),(1631,1396163716932083743),(1632,38388006850642805812437047),(1633,125355601207437),(1634,101717107875892),(1635,9334876759545986842757),(1636,1080995317645164711),(1637,1153058409173934249),(1638,38386863152510234679238678),(1639,15680218908594258329636),(1640,1720444882952609847),(1642,564567155771016743521914953876),(1643,126035128867289459990429732),(1644,2031633),(1651,1396163717401862163),(1652,1117018059497611305),(1653,851279296895164548),(1654,9149976920461461086258),(1656,108202698242201285109932073),(1657,108202698242202934377373737),(1661,1008928926910300366),(1662,1535794549719973938),(1663,1117024664284897353),(1664,14020097521898996146236),(1666,208915598762076),(1667,1711436584052031547),(1668,1873550777609060432),(1669,1531292599292960835),(1670,307042983687519092713074475052),(1671,12618036865013211799574),(1672,1603340298196131876),(1674,886458763716739087169086742566),(1675,11437229051170506792998),(1676,208915598639163),(1678,108202698242201286787850313),(1679,77380661380308928101482672),(1680,13134568226422474448964),(1681,9150157065547074166837),(1683,210015244607582),(1685,981897982156275784),(1688,940942028867007175288410374204),(1689,108312969494662),(1690,201),(1691,1396163716931960851),(1692,631425591586668718407550746814),(1693,314470925933356879280844906558),(1694,14610325770565971460142),(1695,1603340298196131908),(1697,1148557009375109293),(1698,15053047628335000698926),(1699,1711436584052285500),(1702,1445725307562344510),(1703,9408947493957323702462),(1704,1531292598890307652),(1706,16644177951),(1709,9076883578782177681577),(1710,633901773896662832675353378978),(1711,9408961006405741690977),(1712,2941239),(1713,1878047779361161236),(1714,1400689310483333182),(1715,9335174030109158318237),(1716,1148557009912430780),(1719,1032479775865302696979031826500),(1720,15385071003414905503812),(1722,609136625549358428175966994566),(1723,5192923331759285186911614091829302),(1724,115465033918169381509677135),(1726,8117490733720443977873),(1727,631425893781140035533712720034),(1728,1144046262788169902),(1729,37783101282034714451451940),(1730,107599010100150317097787465),(1731,616563963479774787777280155782),(1732,1396172513025081391),(1733,11437445226701466550279),(1734,4685909891720541560854),(1735,13208337187768711651407),(1736,1121523316177084485),(1737,14462814868921438027822),(1738,9408961004756541432034),(1739,119859250946199),(1740,15033663518),(1744,9445872513900143747292),(1745,314470925933343368481962795070),(1746,8523224525002509566087),(1748,77077839584549018143350918),(1749,314470925970277394523921989705),(1750,1540298698834763798),(1751,172884213733421723996520405304915253436447),(1754,3210116313280386842655),(1755,71939646596753318401589398),(1756,604183654732200676539210301572),(1758,73753367372096930460377261),(1759,9445854496202495418552),(1760,1860038328989687830),(1761,15436873830),(1762,9445854496203099398328),(1767,1121526065091354820),(1769,9187519006128649724039),(1771,609136019573626447386241253544),(1772,1121527164602982497),(1773,9445854496202428293304),(1775,67704531934416691828244502),(1776,14130714927699797540944),(1778,5192923329041194566386265514852509),(1780,31133566480230643780583444),(1781,9408961000907847622825),(1783,67704531934416692163829820),(1784,9224493560170953719986),(1786,12655038445049581330454),(1787,188022327369783),(1788,1121523316177100897),(1795,9445881521099398504670),(1796,9445881514501254799550),(1799,1067452079008948356),(1801,136904230830152),(1802,1121499673456427156),(1803,636378257774015576790543966358),(1804,13208945174268498165830),(1806,4949482416688578056024804088381572),(1808,1396185707164614678),(1809,1396185707164639254),(1810,1121516168345706642),(1811,604186074354943536045479108789),(1812,15385134050509878386741),(1813,1148557009375518910),(1814,9003051565391419875492),(1816,1135039063399170237),(1817,13577312605488242360361),(1818,1711436585126035509),(1819,1062977070777794597),(1822,9076626847212990808211),(1823,70126220762173494038659208),(1827,101165137199125),(1829,126035018141776923609833493),(1830,9335174032860353724600),(1831,8523224525002509721750),(1832,959367887847833764),(1833,175934679687228),(1835,8449437548707872800916),(1837,98967322140813),(1839,1148554810352263352),(1840,8301958157414907936913),(1841,421967749342159458715783104809592705564676),(1845,8523251547150365376678),(1846,9408911461862038323398),(1849,9002857885867423719461),(1850,604186074354943536044875022504),(1851,9445881518349948297423),(1852,7261830578286269609536348251029510),(1853,1040457421293019305),(1854,1179745),(1855,15089819494550180372486),(1856,15385147560759206117436),(1857,633901773896676362166604251298),(1858,9002839869819446468741),(1859,131957436235919),(1860,138551150149807),(1866,70124486754712069675851909),(1867,8892344050210917433480),(1868,9335097462319832539309),(1869,100616656552071),(1873,14093884498193632993367),(1875,12544348973408069525524),(1877,609136625549358436973267959942),(1879,1148554810352263394),(1880,9076653871010986516646),(1892,2576128491667288936085707345477676),(1893,633901773896676373163666931885),(1897,1035920832222511120),(1898,1139547611097129129),(1899,136349979156614),(1903,108202698242201285311119367),(1907,76775645023141753464930473),(1908,6789194545579406164113),(1909,2150158272886700134584118252052486),(1910,15237573608719084118071),(1911,1819512527668027438),(1912,633900564749441755664700391478),(1913,1148557009912447198),(1915,2576145827361938038853907807453232),(1916,111225344864159682557190192),(1917,136905774579814),(1918,1008926177124515936),(1921,99135754568063921825587268),(1923,8560118009301034123397),(1924,562997787881807901),(1925,1067474069576982676),(1927,1107986125795221654),(1932,119687567288493311217205314),(1937,309519165702428380786294431785),(1938,1071983720276615337),(1939,74357830281905344559308966),(1940,1148550411634647206),(1943,11437445230550093045801),(1944,2150158273491163044391432973639684),(1945,14093884498193834369086),(1949,99135754595085519656919108),(1950,954875284611965077),(1952,12617996332616565317651),(1954,9076653869361651949734),(1955,623995531137845708197954158756),(1956,1711436585126027349),(1962,38388006967746290856157237),(1964,1328598175166021636),(1967,1531274456680013892),(1969,267426484283635819374929559620),(1970,2535605765745535260714062871642156),(1972,38388006882169101574660118),(1974,309521886043794948981476966473),(1975,238056951496752),(1976,11363649245956354228265),(1977,12544240880419607224340),(1978,1387177408666705956),(1981,262463237744567271133242507268),(1982,107598235323386772274356229),(1983,17613609726801645310645872814238875652),(1984,13577312604388730732585),(1985,1441214007326769193),(1986,9076653868811761819798),(1987,963883583378350231),(1988,1441220607819104301),(1989,14647034586384019038212),(1997,119989097627488584571437060),(1998,954875284611965065),(2000,12987016787982040137801),(2001,119989023840511190087385094),(2003,13577312602189103489072),(2007,1711436585125773371),(2008,111230030337156604477898832),(2009,13577312604388730732561),(2010,55617340012335922936791142),(2011,208915598762037),(2016,42372976196676532995588376372647837832),(2017,8264956578477043122272),(2018,604182445769487558366634754144),(2019,9408663735840825065607),(2020,14905446623357811671084),(2021,139100503318685),(2024,208915598770235),(2025,1107989974287311011),(2027,74357498236005667501957255),(2028,1148518522441482390),(2029,227056332455986),(2031,123315119627687931564097602),(2036,1148550411634647238),(2037,119688268305299409180672066),(2039,108202919607636518030991401),(2041,77380587593330983257538729),(2045,1992383480595245744132),(2047,1117016417277452433),(2049,123155772080159),(2052,9003096601389706879145),(2057,631425893117043759520488333460),(2059,7261830578286269596025549368918039),(2060,59243416400319521383055493),(2061,114859316620739711664037924),(2062,5192928284126082183797983338430668),(2065,12617964804669790478343),(2066,119860593524766),(2067,1098979476296196244),(2068,13134550211474074664996),(2070,12617964804669790674951),(2071,107599010140684363212816420),(2072,1040457421158785193),(2075,1008892638194090080),(2082,633902378470275643323539177662),(2087,102767107283311600119463966),(2088,1387164214124494893),(2090,8523224525001905586323),(2091,5172640916414970065475021000949917),(2096,619027450555899340452879679642),(2097,9445818456959444811983),(2100,1040432131384664214),(2103,14093884496544566591535),(2104,63477898215838766420811390550945636414),(2113,6789226070776596316262),(2116,1067455377946484898),(2124,786462),(2128,5111761501465224958596606862622853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752600 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f40858e730525 0x45c20485090b02 0x339c81682e105ca 0x1f5438a88550686) (w 0x206c40888170fc6 0x27d4475835d1ee6 0x8c413e856713f2 0x113c600802d09c6)) (q (w 0xb0c19189050d36 0x3bda016c54108b2 0x8c448785011bf2 0x1922085c9190b32) (w 0x205c44086450a0a 0xd0c178811708e2 0x45c6b187dc822f 0xc8c085802c822f))) (q (q (w 0xb62a08459128a 0xb964fe85f71429 0x281407580e50aa5 0x3dca178c5f71b1a) (w 0xbc44fa89f70122 0x113c600827d09e2 0x244a048c2e50462 0x11c2178c9450bee)) (q (w 0x2aa443d8117095e 0x39442e8b13068a 0x183464d856f0a12 0x5f41c1840f1b46) (w 0x13c429f82f113ee 0x8c4048859904fa 0x1b9c22c802d05ca 0x15041918905089e)))) (q (q (q (w 0x164450a402d8946 0x98c16640918b32 0x7f401684b5005a 0x2f3a016c00502fe) (w 0x1d2c7784117901a 0x20bfc69b0b76 0x2a442c381fd938e 0xb3640583c1094a)) (q (w 0x45e16685b5022d 0x7f62c285bf03f9 0x156a166c2c50059 0x173c64e42e586f2) (w 0x21e0c0010b96 0x164c00044099a7e 0x11665128a2d081f 0x2034238c5850811))) (q (q (w 0x3dcc40b885508b2 0x361a257c44f06ba 0x286c278c82101e2 0x28b450880010b1a) (w 0x11ec4a48a251332 0x281c0004505873a 0x20340f885850a83 0x12bc28286af0e7e)) (q (w 0x22a9c2c502fe 0x1d2c512876b0b12 0x1a6c16284af101a 0x2154238802d0fce) (w 0x113c1ae8f73102e 0xc2238c7e7005a 0xb144068981039e 0xc601687e70aa6))))) (q (q (q (q (w 0xc42c285b50a81 0xf02018c02d08e2 0xf0622785850b6a 0x208428080e11481) (w 0x285449f899313fa 0x2a9438a874b0e9a 0x3dcc2c485931022 0xf0434d844f08f6)) (q (w 0x10ac21644718e2e 0x13c2257c467073a 0x197c278cd870022 0x163423d839d0e2e) (w 0x12bc2c684f10992 0xb14238847b16c6 0x128c29c8717073a 0x13c46d58a12895f))) (q (q (w 0x128c5038a1d13f2 0x173c4c88c911daa 0x11ec25780010b96 0x12be38b839d089e) (w 0x13264bb84df12f5 0x1704289874b13f9 0x1a6c2c485930992 0x68c25782c5120a)) (q (w 0x3dcc40b88550812 0x281229cc44f06ba 0x27f22a0c4df0856 0x119c26485410356) (w 0x7820d5c28b073a 0x1e2c5ea80e515c6 0x31041258b91104e 0xeec4ba86850a02)))) (q (q (q (w 0x119c3a5842b08a6 0x24140d1869b089e 0x159438f43bb8646 0x2e3c3ea88b51746) (w 0x27f42808c41104e 0x6ac1c183bb12f6 0x14e42578323073a 0xeee47b88288357)) (q (w 0x38b22a0c79d12e9 0xf1622783c5185a 0xd7c3ac879703cd 0x284c769877302a6) (w 0x3946418147078a 0x92c5c8813501d6 0xc8c48281a3089e 0x12448041e78a02))) (q (q (w 0x25dc024cdd90c16 0xf04227854103ce 0xde4017815283cf 0x119c7168b2506aa) (w 0x14241a241538a76 0x1014673902d175a 0xe843df8a510e2a 0x54c0a38aff04e2)) (q (w 0x27e44b989f70496 0x6ac2c681e713ea 0xe7434d844f059a 0x14e425783230782) (w 0x54e01687e70062 0x38a428088af1a4d 0x17442e7897913f2 0x12bc22781530002)))))) (q (q (q (q (q (w 0x128c01687e70062 0x162477d84528063 0x54e512800108b2 0x59434580fd024d) (w 0x49e160869b036e 0x233a0d5c1531421 0x51c2db88f309be 0x18740e68d0d0aa2)) (q (w 0x1494266876510e2 0x1c7c1bf83a50cda 0x2dbc27e8d271576 0xd7437385010266) (w 0x20f440b885514e2 0xc8c2c985891552 0x3dcc40887151bee 0x137c4fe41e7889e))) (q (q (w 0x16242c981e713ee 0xe7409381ab08e2 0xf044cd82c108ce 0x3dcc40b88550812) (w 0xeea0f3c44f06ba 0x85406b80cb01fa 0xb0450286b1017e 0x79c5b140bf926e)) (q (w 0xf04233839d024e 0xb43f380310946 0x1a1434882b0805b 0x79e01687f68063) (w 0x32b440880e11b81 0x79c545844f1ee6 0x1444054899515ea 0x9c6016891b1462)))) (q (q (q (w 0x39ec22684171f0d 0xd547f942cd9e4a 0x2aa4236846f0982 0xb3450b8a35103e) (w 0x11ec3a784a11396 0x26542888943089e 0x9c450680a915ea 0x25f448d8a310e0a)) (q (w 0x5ea166c1e7005a 0x3b9c318839b043e 0x102c50b8f251cf6 0xb3451484a11396) (w 0x26541388a0d03ce 0x11ec51885110e0a 0x246c054897d089e 0x1745cd417b805a))) (q (q (w 0x3c1c4cb843484e3 0x64c3118e2b127a 0x272c2c48a17089a 0x250c1038a0d0942) (w 0x2bd44ca87430b0a 0x18b4138839a840f 0x14ec7928e7b194e 0x16342c98a17141a)) (q (w 0x81c51484a11396 0x16144a1899515ea 0x13e426e8026840f 0x97c07485bd05da) (w 0x79c28f8743040e 0x2a4021891b02f6 0x287c373847b12fa 0x324a013c02d1366))))) (q (q (q (q (w 0x3f2c4d040a99f96 0x5ee013802d132a 0x5ee0bd802d0959 0x40c40db8b251f39) (w 0x7020dbc53b02ca 0x35842b641e7888a 0x10a4033810684e3 0xeb42ba83b0859b)) (q (w 0xd740f342ed8b32 0x1a9c3a78307141a 0xeee016836883cf 0xa0455c8b292111) (w 0xa0615a8c87194a 0x26821e0c58f0359 0x27fc3a186d9163e 0xb4013817b0776))) (q (q (w 0x28340db8a16804f 0xe742c285930b1a 0x1a9c12a8280805b 0x6de218891e82f7) (w 0xa065018b931315 0xeee7e5812d1b31 0x6da1e2c4f50009 0x23e41848e150492)) (q (w 0x2e44cc87b90266 0x130c3328c44836f 0x263c4c68be10b22 0x1992202c44f130a) (w 0x39344e183650b0a 0x44c1b3854f063a 0x10ac3a58263089e 0xd9607584670586)))) (q (q (q (w 0xd9443185f70dd9 0x10ac26f874b080a 0x18821b2c4670586 0x256c075835d0b12) (w 0x257c4a9895d129a 0x98c48280a306ca 0xb0c21584df0a02 0x3634202436588ce)) (q (w 0x10246c6894c8813 0x1d2c26f842b06ca 0x31e21b2c2c308ce 0x1c4c2608b4d085e) (w 0x19c348817103f2 0xc7470a801b06be 0x2e408983090b6e 0x3ac16182630d36))) (q (q (w 0x19c18e44099802 0x10bc48281330176 0x9f42e682f70462 0x138c2178231113e) (w 0x3ac1318c010812 0xa242808323199a 0x253205dc3650ebe 0x2ee05d827d896a)) (q (w 0x2514484810b05e1 0x2ec13e875f0646 0xf1414081b706ca 0x1601384a5000a) (w 0x85c00e81051451 0x764b1802712fa 0x28c400e80a90f09 0x4092002c00513fe))))))) (q (q (q (q (q (q (w 0x1cfc3578b4f0c52 0x119200ec4f90a06 0x1a640b880a98012 0x745c88249050e) (w 0x11446b39045062e 0x1b64233847b0612 0x350c39f86af0d4e 0x5c400d8b34803b)) (q (w 0x2e408985b7003a 0x14f46a1890504c6 0xff200dc2c309be 0x23944778b350046) (w 0x7648288f111da 0x2ee35383011651 0x242448884d10985 0x98c074801d0e76))) (q (q (w 0x5c425d80a8803b 0x2e4412482850d32 0x1cd427c8317003a 0x6c6ae862b15da) (w 0x350c26f84050a7a 0x161436c846708f6 0x5ec25286af0d8e 0x1cfc05c86a7204e)) (q (w 0x9fa00dc2c30176 0x2d6c0ee8ab903f2 0x413a00ec6a7204e 0x10bc00f88d909a2) (w 0x1614074890918f2 0x1a9c39f86af0d8e 0x40a00fc44f02ae 0xa14462817101ee)))) (q (q (q (w 0x7c18b8b910492 0x18bc576873509f2 0x170c0ab801d03a2 0x5ec05d801b0662) (w 0x1abc36386d908f6 0x2e435390270e7e 0x2bb200dc2c3094a 0x263a00ec73f0d5e)) (q (w 0x35dc4c985b3125a 0x62463c401f889e 0x1dbc37640a98e76 0x13e400f88630152) (w 0xc041848ca5003a 0x14fc28e8adb0b3a 0x409c2c284a50036 0x9c05c82c30d8e))) (q (q (w 0x1c5c04486a70db2 0xa8c002873f0d5e 0x3074583401b86d2 0x250c15a825502aa) (w 0x7e290890e803b 0x16144fb838302fa 0x129436384df1382 0x1a6c4ac844f0586)) (q (w 0x35fc4c5873f0d5e 0xcc40de40a9926a 0x6c4ff80a90586 0x2a600287170112) (w 0x1cfc19e859d04ed 0x16743168d948177 0xe0c00f41058a76 0x231c2c2817d151e))))) (q (q (q (q (w 0x2ec4c582c30d8e 0x113c04480a90a7e 0x1abc34d89590e2e 0x1400d89ff0e7e) (w 0xbb200dc4a3000b 0x164463b401f868a 0xb4419d408982fa 0x1f544308d148153)) (q (w 0x2b4205dc8271046 0x246c00286d9163e 0x2b42085c01b008a 0x28c44a289951f96) (w 0x11400d891b0216 0x28c47e587848217 0x6c002810b0e86 0x288452e4005808a))) (q (q (w 0x6c00289a0808b 0x18646b28d88800b 0x3bbc0f0401b8646 0x16140b9803c8217) (w 0x1a6c6448ef1022e 0x54c282403d858a 0x5fc01e873f139e 0x20344e7403d858a)) (q (w 0x1634516411383fa 0x1dac0d580010856 0x44c34d8467144a 0x9a45034117858a) (w 0x7c42c280011426 0x322408b86af101a 0x44e16281130d36 0x44c39f81cf1405)))) (q (q (q (w 0xf62528005007a 0x44e16281fd1675 0x16244c9842b16c5 0x264428080010816) (w 0x119c1018aa51316 0x284a08bc69b089e 0x78c5b18a1d030a 0x45c2c285b50b76)) (q (w 0x24140d180270226 0x1a6c00282c51912 0x6c08588268227 0x281c00dc50116de) (w 0x92c3c5832313ea 0x162448a80008217 0x6c4fe4153800a 0x92c3c58323143a))) (q (q (w 0x16344fc82048037 0x10ac00d8d3b1b46 0x1e2c2b081530216 0x68c22784670706) (w 0x2f44828005058a 0xc8c12580270186 0x242448981130e0a 0x1a6c64481130e0a)) (q (w 0xf42528005058a 0x11ec27889028037 0xf438b84a5000a 0x13c44c5410b9226) (w 0x2d8c085812d13ee 0x1423d842d0b26 0x1d2c01e8717094a 0x10b2085c4150036)))))) (q (q (q (q (q (w 0x6c3a5810b0b1a 0x3784693410b882a 0x27e450e8501085e 0x44e0f185cb0b9a) (w 0xf400284150216 0x22ea00dc01b0e96 0x4d4070810300ea 0x1c1448782c51b1a)) (q (w 0x6c01380b9000a 0x13c44ba401b807a 0x25ec2c6859312ee 0x1614406896d1daa) (w 0x16244ba403d858a 0x25b431c842b0992 0x25dc02489748217 0x42c4bd858d0b26))) (q (q (w 0x20344c0803d12d2 0x25e4001896d0b0a 0x11ec252801b12e6 0x14162844f08ce) (w 0xeec4fe401b8946 0x1d2c08985931326 0x49c0d58b63022e 0x266c20a8467073a)) (q (w 0xf6002801b0582 0x23b4024c5890005 0x42e09988f111de 0x27e4289804913e9) (w 0x137c72683670216 0xb04131869b0e96 0x42e233839d024e 0x28542db836711a1)))) (q (q (q (w 0x11ec1ce810b09c6 0x234410a41138582 0x15c50988f10d62 0x2fc08985930266) (w 0x2e434d902704c6 0xe74093803d004e 0x1054160846708f6 0x282a02bc0050036)) (q (w 0x15c69d8a1d0092 0xf41918263089e 0xe7409381ab0216 0x266c20a82c108ce) (w 0x6201ec0050036 0x27e44fe89f50b26 0x49c0d5810b007a 0xb0413184671336))) (q (q (w 0x10541ce80050036 0xe0c1ae8f628033 0x28745098a07085e 0x42e585cf13f2) (w 0x16142d585b50b76 0x128c00284150032 0x1eea00dc7f70033 0x6a01ec22f0452)) (q (w 0x348c57a404993aa 0x285a02bc019000a 0x246c2c485bd05be 0x250c05c8709141a) (w 0x23d42758a1f0086 0x1457a801b0182 0x28c436c8049004e 0x2c4205fc01900ae))))) (q (q (q (q (w 0xe3c29d8ecb03b2 0x283450b86a305c6 0x2fc51485930b1a 0x15c51886d90e86) (w 0x10c2c289430092 0x23d42758a1f000a 0x6c00c80270182 0x3c1c32e85328093)) (q (w 0x11340c9893d0ca6 0x1d3c27589431bca 0xa8401d893c80af 0x1624506854d1fe6) (w 0x250c74d8057142e 0x12844e584eb0b0a 0x1b642be40578e9e 0x36d451884f90706))) (q (q (w 0x92c48d87050b7a 0x11ec3a78057132a 0x12844e58a1f0086 0x6c06088f50092) (w 0x6401380b9000a 0x3b9c318839a8093 0x81c74d8e7b1e4a 0x285c2c98a0d132a)) (q (w 0x348c4e58a290b1a 0x10c00d84a10092 0x9c05c8005143e 0x15e00c897d08f6) (w 0x415c17185170339 0x28c436c87432026 0x16345068a1700ae 0x272c0248a290b26)))) (q (q (q (w 0x25f406088f50942 0x250c01380b908f6 0x6450f80050086 0x68c54f40278036) (w 0x992024c027000a 0x79c0e0899501c2 0xd743a786a71462 0x1244ea8589142e)) (q (w 0x283450f80430036 0x640138005060e 0x9c353801b17e2 0xb454540578032) (w 0x9c02480571452 0x1423380430036 0xde2002c019143e 0xaaa00cc3b707ce))) (q (q (w 0x39d200dc6870d2a 0x9e29d83dd03ea 0xd22016c2b91735 0x96c588404381a6) (w 0x64c5848e6b0d2a 0x15e10f8ee68093 0x14ec3a585f10779 0x50c0a082ac817f)) (q (w 0x17f41b8855e8217 0x420c51d41138d4a 0x64c2b182bb067e 0x1d4c02e8982822f) (w 0x8440ee41278b56 0xd4c1a7898282a7 0x15e02b8f2482af 0xf5c00980170699)))))))) (q (q (q (q (q (q (q (w 0xa9a0b9c37506e2 0x100c69e417b8336 0x5fe2428ab1175e 0x29220c2c05d054d) (w 0x5fc55884810416 0x53c0a488fa82ff 0x16ac08b82028313 0x37d43e78b20822f)) (q (w 0x67628083231c46 0x5fe38a8a7102fd 0x626482824b0311 0x6ae1e483cd0a31) (w 0x6de28484550901 0x24143ac8783018d 0x70622b8f40818f 0x22fa0e7c49b13fd))) (q (q (w 0x41520f0c231046a 0x26b20f1c2b901de 0x1eec6a241e791aa 0x7f624e81ce83e3) (w 0x277a102c795026d 0x846002820783fa 0x3dc210ac5db14dd 0x128c1084217955a)) (q (w 0x7f600281fd13a6 0x9e2f8859b004d 0x2f4a108c45b0d31 0x19cc138422988ee) (w 0x381a117cc39052a 0x5f461542698a2a 0x9f62d08b1084e3 0x2b64356868d1c4d)))) (q (q (q (w 0x16bc2f88da11506 0x27242c789c48503 0x13e424240918122 0x29944cf8b208513) (w 0x272150c33301d2 0x8ec0ee409d8446 0x10dc337840a8477 0x89c1168adc8583)) (q (w 0x1c64105861c844f 0x156c29d85c68417 0xd542ed81470abe 0x1a4639864b036a) (w 0x222a119c39d0466 0x4409f81411dd2 0x3e6a16fc0150016 0x12f450942e381ca))) (q (q (w 0x17347d842f18b9a 0x8246c942f78b96 0xbc425e8c2b0eca 0xfac1f385568413) (w 0xf7c68642f18892 0x362a183cd21075a 0x22ac3db856105c6 0x3d6480b43098632)) (q (w 0x2c4c5389070863b 0x1aec7a243318c1a 0x1fda199c1930566 0x61c27e433d893a) (w 0x126c19e418788aa 0xc6e1c2831a86cb 0xc1a150c5110541 0x1c7c5498b6506b2))))) (q (q (q (q (w 0x16241c18cd11492 0x27ec42787f30582 0xd641b08f3086cf 0x217c25e8617060e) (w 0x213c82883671162 0xb044fd87bf0fe6 0x1404191819d030e 0x162429b83830496)) (q (w 0x164c1ae8d6e830f 0x8dc5ca81c2833b 0x2c03c8163010e 0x13ca15fc2bf00ea) (w 0x4641f4852d0972 0xbda183c09f0242 0x3bc217bca1d085e 0x16ac15d833f158a))) (q (q (w 0x1cac6df433f8326 0xd6652d8683054e 0xd743f486771605 0x18121b0c14f0b2e) (w 0x3142aa81f90712 0x9dc65286e51ad2 0xd9e3a18e8283f3 0x3dfa1b8c35d1a7d)) (q (w 0x132c063437582ee 0x24143b08c031fd6 0x28043a88a2a818f 0xe3e2cc8ef88713) (w 0x19121dbc3e30bd5 0xe6a1ddc5dd0b2a 0xab43128489165a 0x2bf21dec57b0afe)))) (q (q (q (w 0x2521e2c14d06be 0xd7469043d7811e 0x15640fb8e7487bb 0x24c4002892e83ef) (w 0x27ac00289da87bf 0xfae35e83de87c7 0x3b221fec58d1e75 0x15e2201c2f305ce)) (q (w 0x1016358853b0b3a 0x113c1ee85731469 0x3fa402f8f288813 0xbe617c83128817) (w 0x8ca189c12d120d 0x2a1c4e942338866 0x16742ae44158946 0x223410f8db68857))) (q (q (w 0xd0a218c1d10332 0x16ac71f443585de 0x1cc0ab44378576 0xae40c981c704ce) (w 0x1c5c19f444d83c6 0x15fa228c6bb1042 0x2f4a229c141028a 0x16bc34e855d1c1e)) (q (w 0x126424883de88ab 0x115e2dd80a087bf 0x50c0e986a11e8d 0x91a22cc1db027e) (w 0x74c0e289d100ea 0x75c0a0813f0022 0x11c619088fc848f 0x8d6111823505bd)))))) (q (q (q (q (q (w 0x24dc34e859d0f95 0x4fc0e986e70c12 0x9c20e9c93f028a 0x24ca16fcf2f1ac2) (w 0x14040c389fb05de 0x128c22b89350446 0xc8c16f8921058a 0x30d216fc93b124e)) (q (w 0x5442586b5057a 0x76c0eb80110016 0xb7c252892a83b7 0x116400280d885bf) (w 0x50c35082c3050a 0x125c498813f0022 0xf7c19e882c81b3 0x440058015000a))) (q (q (w 0x252416f81da8287 0x36444184971262 0xb7e00a800b0022 0x21741048d1d1469) (w 0x226c26b84c7103e 0x113c00087ff0986 0x20ac497858906ba 0x251c17784a5093a)) (q (w 0x220c49d89270286 0x18e400a800b0022 0xb7c38b85370ac6 0x50e06c84971262) (w 0x15ec31284a50735 0x24e435885a30afe 0x125c0a281410286 0xde20a1c0111286)))) (q (q (q (w 0x2c25282df893a 0x16bc2ae855907de 0x24dc0a2869d027e 0x20a20a1c9430286) (w 0x16d449a882b030e 0xb1412383df0b7e 0x125c49885631276 0x76c7aa89470516)) (q (w 0x36444189270e2e 0x5400580111286 0x1120c3c143127e 0x1f443ea8861116e) (w 0x1ffc0be8f2f0b1e 0x18340ed8323030e 0x4406c88830e2e 0x50c49f80150016))) (q (q (w 0x13e45ba40459286 0x10d44a38ef3030f 0x20ac1c1856f0c16 0x21845c787db094a) (w 0x3cbc3e887d314a2 0x11442184971262 0x5f44a180d91106 0x2c00a82310b1e)) (q (w 0x76e0a1893f0022 0xc36357873f0619 0x5343db82e3045d 0x1e9c3df81ad05f2) (w 0x5f4125893b124e 0xf7e1c18319063e 0x15bc30581870e71 0x61e1c187151626))))) (q (q (q (q (w 0xf845d584d318c9 0x28d45dd84fb00ce 0x19b43398935085e 0x15bc2b687470c1e) (w 0x1c5458981871a6e 0x20ac1c183df14a2 0xc641868947094a 0x8c40ed8317063e)) (q (w 0x249c0eb817d0b1e 0x158c0a1893f1276 0x11442184971262 0x544a180d91106) (w 0x3d920c3c0110016 0x362482886f31f5e 0x2bcc52a84290846 0x1f6c3ee810914a2))) (q (q (w 0x249c17784350bba 0x20b20ebc24b1276 0x251c00281db893a 0x20a423881d7061b) (w 0x16142df85b51056 0x24841628235048e 0x125c498828b030e 0x50c49f80d91106)) (q (w 0x2c00880150ac6 0x12741f541879286 0x1f8c21a41d7857a 0x113c1c18483104e) (w 0x411887fe846b 0x1294415858d046a 0x2c00a849d125e 0x3f4c18b893b0022)))) (q (q (q (w 0x251c15e810b01c2 0x1abc0c3884b03ae 0x125c49880451086 0x444a180d91106) (w 0x50c49f80150016 0xb142d58076808b 0x5140a08011027a 0x1ffc0e9830c80ef)) (q (w 0x50c022893900ee 0x125c49880d91106 0x4400580151286 0x5040088eaa808b) (w 0xe041d64011828a 0x4a444540779b1e 0x2f47d140d9920e 0x51409f84868217))) (q (q (w 0x133c0ce8d088287 0x178c5224145885e 0x19b4667418786ae 0xfc41f3809e833b) (w 0x2a141cd41d386f2 0x124c1898efc83af 0x1141e583cf07aa 0x91e26386f4846b)) (q (w 0x18da0c3c4d7030d 0x86e2bf85790436 0x205a186c4cf0a49 0x6762368bfd033a) (w 0xf5469584a51369 0xf7e02283cb079e 0x21344db90310ffd 0xf542c685930b32))))))) (q (q (q (q (q (q (w 0x1141e583cf069a 0xc0ed43eb87be 0x27ac1f582630fb2 0xf541e583cf046a) (w 0x140c4834457808a 0x11b62678459925a 0x8d44f583df089e 0x1141ea83cb079e)) (q (w 0x20dc416884d189e 0xf5411a849d07c6 0x11c602283cf0796 0x176c2ee8dcf136d) (w 0x30746ec817088ef 0x29f405c860b16da 0x1a84267842f17fa 0x11dc6278255056e))) (q (q (w 0x95434c86c908e2 0xd441a683530d6a 0x113c22b83eb0d42 0x20dc1ef89eb105a) (w 0xf5411a849d07c6 0xd4602283cf0796 0x3db4238c4cf189d 0x35d42ce8829089e)) (q (w 0xd441a783530d62 0xf8c41b847708ae 0x27ac24e882d069a 0xf541e583cf046a) (w 0x11aa243c3df008a 0x152c42b8b0b08e2 0x20a41ae84870cda 0x1ac423b8d750b3a)))) (q (q (q (w 0xfac1a7834d06a6 0xf7c4f5844f08ae 0xf5411a83e3106e 0x20b402283cf0796) (w 0x20da1a8c351093a 0x127441683e308e2 0xf541e783cb046a 0x116477e43e3808a)) (q (w 0x21341f1844f0946 0xf7c41689eb06a2 0xf3c1ea8235093a 0x1ffa1a8c0450796) (w 0xf3c62743e38002 0xfae02283d50796 0xf7c002846d106d 0xf3c11a89eb089e))) (q (q (w 0xfac02283d50796 0x1f6430483e287d7 0x8d44f58005106e 0x1141ea83cb079e) (w 0xd4444183df0b26 0x1a742ce8b5686a3 0xfac4268351136e 0x141a683530c72)) (q (w 0xf2c1e7823513d6 0x31c21a8c04507aa 0xd440ed43cb83da 0x1b7c10841db936a) (w 0xd462cc8a288423 0x11ac1eacb7107f9 0x19b462543df889e 0xfae37883e38cde))))) (q (q (q (q (w 0x21221fec0f11f8d 0x406a22bc0ef01e2 0x19dc3ba445994aa 0x9ce3b882730ce2) (w 0x1bd222ccaf308b1 0x193c6e7446d8cda 0x5f429b881488e3 0x27c209809488ef)) (q (w 0x121e2f985568827 0x8ba1e0c2310781 0x10d2117c17d0706 0x14ec4b544998462) (w 0x2ac0578118895b 0x12be25c8110815f 0x1be225ac4070719 0x48217ec2fd0bca))) (q (q (w 0x351a08dc11b176e 0x108c2148c03018e 0x14ec21544298ec2 0x5a4202442b8d3a) (w 0xc3a0b4c53b1df6 0x4841fb82d30c02 0x13a403f8e610886 0xc3e3a48d1e85a7)) (q (w 0x20e1e684e90105 0xf72110c221011d 0x3db2221c8a310a6 0x19b46b844bb87c6) (w 0x17743218a7d10fa 0x132633b8bc8897b 0x12242188b5f1b6d 0x1f5442f88128863)))) (q (q (q (w 0x15642e9855c8997 0x161c69044cd82ce 0x295c29244d18bba 0x1abc633802889a7) (w 0x138e05a82da89bb 0x22c2275c25106e9 0x132e38d88b70996 0x8b62cc822d0c95)) (q (w 0x75a278c69d1bb5 0x14ec202857b00be 0x17e358849f0b3a 0xe6a110c41d0441) (w 0x252202cfe90816 0x193c387440b80e2 0x8c23744f58e26 0x30ca27ec15b06be))) (q (q (w 0x82c38e450386ae 0x112e22583f68417 0x1cdc741821f169d 0x295469845058db2) (w 0x87c31b45139496 0x2406880828a73 0x32c0b58e568a7b 0x329a2a0c2b5065e)) (q (w 0xde22a5c53b0b42 0x3dca2a6c03507e2 0x2aa41ae85dd167e 0x7bc0a9454f9496) (w 0x15460e1815385a2 0xacc2d58e9516d9 0x8222a9c1630326 0x1bc0ca42098ac6)))))) (q (q (q (q (q (w 0x2c3c33f813d000e 0x129424b86b11b7e 0xe4c7eb413d8b56 0x14e42bd41958d76) (w 0x794141829d1612 0x1da22aac2550d76 0xa7e12a8283053e 0x6645d0821f0561)) (q (w 0x224c2aa45658d76 0x105c16880170736 0x14ec35d896b0562 0x5400786ab04aa) (w 0x118422e868f03aa 0x155623180b3015a 0x954168829d0505 0x181c165801685a3))) (q (q (w 0x15641f783790597 0x323418082790aba 0x1aac29d86bb03ca 0x117434781d50012) (w 0x9e623180b308c2 0x9e416885550af5 0x1aac29d86bb015a 0x5c449839a84f3)) (q (w 0xac420b8b5f01ea 0x1b8c007896b0af6 0x9e434c8bb905b2 0x1aac35d853b04aa) (w 0x7660ea81d9002a 0x15742ac83ef0595 0x2ac646827b0e06 0xb640ec829f019e)))) (q (q (q (w 0xb6c36e82d50dc6 0x1aec0ea82790d32 0x33e35582550a76 0x15640fd80cb050d) (w 0x14ec0cc81dd02d6 0x33c00a86ab04aa 0x15642fa853883b3 0x1a640ee827b0e5e)) (q (w 0x2b42b282b1055a 0x5435582550156 0x15ec4b58417019e 0x2b635d853b03b2) (w 0x5ac2ac81fb050d 0x1b6c00b42798d56 0x32d4487427b86d6 0x2d5a165c9e5053f))) (q (q (w 0x9ec2ec83cd0772 0x3d4059839b0d32 0x77408a8f270aca 0x15ec20b80ad04f2) (w 0x5406781d912d6 0x95429d86bb001e 0x1c0c64040158d56 0x2b6355816d04d6)) (q (w 0x15fc10d819b079d 0x14ec35d80ad1666 0x3252059c01504aa 0xf4414381dd08ca) (w 0x15641cd87030bea 0x1aac003816d04d6 0x13d46308556819f 0x18dc5ad85f10966))))) (q (q (q (q (w 0x15ec02e83970aca 0x1aec0ca819b12d6 0x14ec74c86ab04aa 0x17c41a6855683b3) (w 0xad405680b303b2 0x1aac12a853b008a 0xc040ee40ad802a 0xdcc13c82870c0e)) (q (w 0x33c2ae85590e06 0x66c1a7816d04d6 0x15ec2bc8ba10282 0x1aac12a853b0d76) (w 0x2d6c83040b3802a 0x1b643178b09016a 0x14ec74c80ad13c2 0x2b605986ab04aa))) (q (q (w 0x5b4699819506f1 0xf343038b570ab2 0x1aec5dc869908ca 0x5435582550a76) (w 0x2b60598623015a 0xe438181950699 0x14ec0b582790aba 0x2d600a86ab04aa)) (q (w 0x66c4b582b51659 0x33e12a853b0d76 0x50632782771369 0xd3410d81d98aae) (w 0x1aec067834f079e 0x2cc00a86ab0a76 0x2b60aa80b5015a 0x1741a7826b0735)))) (q (q (q (w 0x664318856512d6 0x5412a853b015a 0x36f2056c0450166 0x121c00940b38d56) (w 0xb6434c845b02e6 0x15dc1cd805d0562 0x2cc0ee86ab04aa 0x2b4022853b051e)) (q (w 0xd32067c6250d76 0x50213dc55d1852 0x15fc0cd827b02da 0x14ec3558015019e) (w 0x155c35d80ad008a 0x15fc0cd827b1a66 0x54355853b019e 0x33e35d80ad008a))) (q (q (w 0x66c1a7816d04f5 0x1aac29d857b0af2 0x1aec0568045002a 0xb460ed88468283) (w 0x9ee355827b02da 0x5ac13c84750ab9 0x2d7c3978b090d32 0x25ac02e85650562)) (q (w 0x95429d827b0336 0x2b402280150d56 0x76213cc1410d76 0x33c0ca826b06da) (w 0x14ec056814104f2 0x123c056c0150d56 0x1aec1cc8fd6819f 0xc0431286068283))))))))) (q (q (q (q (q (q (q (q (w 0xdcc1438559001a 0x14ec1a680391a66 0x5b411a40398d56 0x7745a080390aba) (w 0x15e42298199016a 0x1aac12a86bb0afe 0x2b40a080cf002a 0x1bfc30340398a76)) (q (w 0x77434c81991e4e 0xa1c0068b4108be 0x15742ac870306e6 0x1aec05a834f02da) (w 0x33c00a86ab04aa 0xe541c8853b0282 0x387200ac0ad0072 0x54005813f0286))) (q (q (w 0x2b406780390722 0x1c4a005c6ab0a76 0x844009401589da 0x3c46d240398c5a) (w 0x2d612a82b5015b 0x166c05a815505a1 0x150463d400b8016 0x1aec2b182b501de)) (q (w 0x31ea05ac00b0d56 0x33e12a8c1d1376 0x2e05a80cb0015 0x2d6386852f0e25) (w 0x1c341f68ceb0da9 0x1a8c398872b0a0a 0x5209fc5fd0db2 0xe64232811319d6)))) (q (q (q (w 0x2c242a5813f0b06 0x14ec35d89e10562 0x1b64351819b0016 0x5425341418bfa) (w 0xfb41b34015816a 0x33ac089855f094e 0x4fc2bd859d002a 0x1aec19c8b090a96)) (q (w 0x1b64351800b0a76 0x15c409140b58bfa 0x14ec2ac81130b3a 0x52091c5fd0d46) (w 0x9f2062c6d9018a 0x48c0628ceb03ea 0x1aec1cc8393016a 0x1a8c0cd800b0a76))) (q (q (w 0x1ca424640b58bfa 0x5636c870d002a 0x44c2af81d30119 0x18400a8ceb03de) (w 0x18bc09f82a70202 0x25bc2c181310b3e 0x96c05a857f1cf6 0x14ec35d81410d2e)) (q (w 0x17f4351819b0016 0xac200ac0f10026 0x243a030c6990e5e 0x4ac046c8cd0252) (w 0xa6c081806d016b 0x31428c8d38818b 0x11cc27780610d22 0x1aec2c1801308f2))))) (q (q (q (q (w 0x18624d848f0336 0x3164ac8e3313f9 0x184088811f1341 0x33ac72d816f03aa) (w 0x2c35481730abe 0x66c29d896f1cf6 0xb44022801501e2 0x1ec06083a280c3)) (q (w 0x298c52a8b308227 0x2c2421a80850fba 0x3ed415880ff062e 0xbbc38b82490ce2) (w 0x8c05e8428823f 0x2204137826d1c66 0x1f743f08af314aa 0x2fdc531402385de))) (q (q (w 0x234c4ff807f01fe 0xa9c48d8129025a 0x47c0118435062e 0x8c4177811311ea) (w 0x4c01f80450ac6 0x26cc2c1860b0b0a 0x272c73d8963143e 0x14ec35d857f0b3e)) (q (w 0x25bc4be8a2f1452 0x25bc4ef800b0336 0x5407880610336 0xac2011c2d1008a) (w 0x774584825b01e2 0x160c31780230c02 0x4c0cd853b0d76 0x2d2011c04505a2)))) (q (q (q (w 0x112a030c49b012a 0x180403084ef18b2 0x2c72d816f03da 0x16402983930026) (w 0x126c0b982d10046 0x2c24018875680b3 0x157c2ae86010ae2 0x5cc24e849b00b2)) (q (w 0x66c29d86bb0d52 0x17402280150026 0x2cb202cc2d10046 0x1aec15e859d06b2) (w 0x14ca030c05d0336 0x18042ab801907da 0x1a0c58487310e56 0x1740228b2d054e))) (q (q (w 0xe641c98061094e 0x1aec29d819b0af6 0x258c1a889ca8033 0x28bc03d88f4812b) (w 0x33ac09089df12fa 0x155c2ac81f707da 0x1a0c12d81dd0c02 0x1ee005853b0492)) (q (w 0x23d45fb808514c5 0x25f451789ef1e12 0x1ec1588b0913be 0x1aec08a801901fe) (w 0x54009819b0016 0x164253805d008a 0x8c1c980610732 0xb4c469401985a2)))))) (q (q (q (q (q (w 0xeb41d9835500d2 0x53405c80bd0852 0x29545a5826d04de 0x24143ee87df15e6) (w 0x1ee51782ef143e 0xc439e852b0e69 0x23d408f807a816b 0x27bc1188f09086a)) (q (w 0x258c4e58a29145e 0x11435d856313be 0x2c253809512fa 0x642b880b5062e) (w 0xfc35d8059094e 0x11400a80130336 0x1741c9839906fa 0x56168802300c2))) (q (q (w 0x1684016816104cd 0x114011805d002a 0x144f7401585a2 0xfc46e7401993be) (w 0x96c578402387ea 0xfe2ce8168805b 0x1b243368e190e79 0x1ee146846e80b3)) (q (w 0xbd41a18a951941 0x3cc22b40958646 0xfe2b1803e816b 0xa02013c6a3004d) (w 0x1cfc0fc41158d3a 0x48e1458450823f 0x44a041c0090105 0x17340f8411385f6)))) (q (q (q (w 0x76355801c8257 0xcfa09fc58d0661 0x409c06741418d62 0x50e2c58476819f) (w 0xf120b4c591045d 0x1aec1de416d8186 0x74e0d1823282e7 0x27c04b8213011d)) (q (w 0x11642ed8e3683b3 0x29541aa84691c6a 0x7d409041f185de 0x46a0face5b0236) (w 0xb420fbc8051e16 0x9a20fcc25d06de 0x2da108c7490dbe 0x2c2465b40b784ba))) (q (q (w 0x8be5848eb08427 0x84a119c17718f9 0x2c22109c0450d72 0xacc1a44235808a) (w 0x1aec4c18d5b0cfe 0x2ee4107857a84cf 0xb42134c6b70d1a 0x59465d426b801a)) (q (w 0x9e629d86ab2062 0x21e41e385090415 0x17ec1fb420b9fbe 0x9f668b81ac84f7) (w 0x1a5412d900903b9 0x4ae164812a8503 0xa362278a9d1a1d 0xd1214dc44f1ee5))))) (q (q (q (q (w 0x2bf2158c5090a1a 0x1f8c0d242b398d2 0xd2c0b941a58faa 0x128c51742c98326) (w 0xb660038a7e85a7 0xc2216dc39b1ae9 0x6ac5da42fb9b12 0xb4e1698b8c8357)) (q (w 0xc061c580eb1645 0xc263a2862309b9 0x19cc6c28f7d05d5 0x8342b442eb8b2e) (w 0x15aa198c5e3041b 0x3db20bcc61102f2 0xa4a19fc5e709ae 0xd26528871518a6))) (q (q (w 0x1cca11dc2410475 0x136c04a434b8cfa 0xd3622183ea812b 0xd461e483d109e5) (w 0x19d433b8aa319e1 0x133c7af435982d2 0xdae082840486cf 0x1c5423583a11759)) (q (w 0x149441e883b1552 0x122473d436d889e 0x50638b828b0282 0x1132140c6830501) (w 0x168402485a102c2 0x7745dc8b888093 0x8b62f2822c86df 0x5dc3ea87b104f9)))) (q (q (q (w 0xe2e28b906284fb 0x2ce29d859b0165 0xe4635b86df0e6d 0x1b4c128832d059d) (w 0x1f240d28b68859f 0x39ac0248056834b 0x94c27540498326 0x36e406582d080af)) (q (w 0xe4e311803e865b 0xe56028804f054d 0x32ba1cbc2491b49 0xefc13c43998076) (w 0x9e62ce853b2062 0xb221d1c75f17b1 0x332c32a80a10502 0x14ec2ce828f0576))) (q (q (w 0x66c0c28dd28143 0x66e24e8414830b 0x22bc0968ea3123d 0x193c5e983551d02) (w 0xa430582bd09e2 0xbbc29d8eaf0b3a 0x2cba140c00b0786 0xb4c0cd8281092e)) (q (w 0xee6233819a8503 0xaf4030875509e1 0x186140851f1ba6 0x13c4155872b0ea9) (w 0x147c35882bd01de 0x9742ce853b0052 0x186140806105a2 0x39d208bc127022d))))))) (q (q (q (q (q (q (w 0x38941b743bd8c0e 0x373c300869d0436 0xe6c2bf819906e6 0x167435880070792) (w 0xf3414080450a76 0x86e0308009092e 0x167429d82210051 0x104422443bf800e)) (q (w 0xf141df8098878b 0x147c2ce853b0052 0x26fc0f0838e8133 0x11ac22789ed12ae) (w 0x38d443e88a3155e 0x105417784cf1d02 0x7cc04c849705a6 0x156421b85db0c0e))) (q (q (w 0xd54699802f006a 0x1a7410d8b5716ce 0xa4305800b0786 0x24140859d0a76) (w 0xd62528061000e 0x39ec08b81410861 0x14ec34e82bb0326 0x1459740618b3a)) (q (w 0xd424b84150133 0x8201ac49d0746 0x860058ed5004e 0xe42013c4a31401) (w 0xfcc0fb41418a2a 0x2c34e8dcf16ae 0x2b920f0c59d0a76 0x11449482d104ba)))) (q (q (q (w 0xc1c44888cc8437 0x15640f981fb0bb6 0xdcc01d802f077a 0x7841aa854d0436) (w 0x23ac3958185206e 0x27943aa8f091b2a 0x1054278895913fa 0x2a24251849d094a)) (q (w 0x14ec34e8027057a 0x125c00583c30b3a 0x2792017c3a3006a 0x127420a803b800a) (w 0xd424b802f0946 0x2fc1148020805f 0x14ec3a585f1022a 0xb2a010c00b0b3a))) (q (q (w 0x315444e8a71092e 0x2fe1e18a030d96 0x2fa08ac6e303c9 0x2c6e785db0946) (w 0x84013853b1d5e 0x15641cc85b8817f 0x14b4328805e830b 0x4520f0c7510922)) (q (w 0x106c2bf800d053a 0x14cc02f81d70126 0x14ec34e86b10236 0x84003800b0b3a) (w 0xde479e854d1196 0x17d40ee81e10be6 0xa3c0058751030a 0x12442ce849f0022))))) (q (q (q (q (w 0x17e358869d0a76 0x24e37184b71be1 0x13dc5c482d50231 0x138c02f809308ca) (w 0x3cf41bc825b0012 0x6142fa85f303ba 0x12443a8854d0022 0x2c34e86b1093e)) (q (w 0x8429d859d051e 0x11ac22789e48023 0x32844518aaf092e 0x29c414f405f85de) (w 0x447578a03113a 0xee429d8021004e 0x2e40fa4093817e 0x176c2ac814700f6))) (q (q (w 0x2794227809318aa 0x1b2c177859d0d3a 0x17c260811311d6 0x14ec7578a0313a6) (w 0x2fc1aa83b90022 0x2c1e18021004e 0xd41d1802f092e 0x1240ca81f88023)) (q (w 0x3c94050804500c2 0x16741d180110576 0x49a008c69d0a76 0x1a0c4c18e4f0912) (w 0x8615d85ab0cfe 0x1a544c18489022d 0x385c39582a9005f 0x80c0c982bb0d62)))) (q (q (q (w 0xbc15340358b56 0x64c15d86b10552 0xcc3fd402f8b56 0x3c40e4815703ce) (w 0x393c22681e301f6 0x360420e89830d2a 0xd410f853916be 0x16ac0c982bb008a)) (q (w 0xd62528021005e 0x724019809703cd 0x11340f180fb1666 0x242a024c193008a) (w 0x244448f890916b2 0x113c64f405f9232 0x26f44df89cf00c3 0xaec35880488127))) (q (q (w 0xe6c20c840d005e 0x12942d580210912 0x78c1a7402180ba 0x57c226402f808a) (w 0x1a340108303005e 0x36dc52d848b00ba 0x129401a8b050af6 0x11435882bb0326)) (q (w 0x164c25d40218b56 0x44c4402f8bba 0x264424e8497130e 0xd42c98984806b) (w 0x844c68993094a 0x125c4c440218022 0x126267802e806b 0x1dda050c6090785)))))) (q (q (q (q (q (w 0xb4c22784cf005e 0x2f64008898d000a 0x261a01ac0351326 0x34c201ac035093a) (w 0x205c5858855114e 0x36940ed40bf8536 0x95406b80cb016a 0x45617987ba816b)) (q (w 0x45e0708c9f1221 0xa0c0a382e116b1 0x95415b86a116da 0x55e19c8c10824f) (w 0x2a9a0c2c4a30859 0x2c2c3e28855099e 0xaf401a41958f8e 0x270c30489cc83af))) (q (q (w 0x3cc05a80ce83b7 0x78e002819a83c3 0xb4a0edc9bf03b6 0x66c46b8f230132) (w 0x440c2849703b6 0xd8433982b283b7 0xa8c25281da83cb 0x360c0cd41db8042)) (q (w 0x35c4b28b6d028e 0x2b4196895303c6 0x256c12a86a1094a 0xbc50841e792ae) (w 0x38402f809314ea 0xb845b680cf028e 0xb4c44780d7099e 0x10540f1832d089e)))) (q (q (q (w 0x1a8435884a5015a 0xf0c24e8b2f04aa 0x51c05c819c80bf 0x95435086e50506) (w 0x182c11383ba8127 0xfec27c84fb0e7a 0xb1c68884831482 0x26e40a381dd01c2)) (q (w 0x2db460e80cf0872 0x3a9c23580b906c6 0x2abc42988811a16 0x227445188a50e2a) (w 0x24c1708c050df2 0x95435085950bba 0x1ac446b84cf089e 0xb4c12a8157008a))) (q (q (w 0x79c0228d7f0336 0x135466b887c8127 0x301421788e91f02 0x2db414189bf028e) (w 0x16542ee80b5094a 0x55c04989e713e2 0x9540f3805f1afe 0x125c0ed83c30d42)) (q (w 0x84022801103ae 0x2daa02fc185006a 0x24e2ee8a4b14aa 0x182c1d382890e79) (w 0x21f40d783bb1f02 0x5d404987a9103e 0x2ee45b682a9028e 0x3a1406b82e11612))))) (q (q (q (q (w 0x3f1419680e1111e 0x1143588563015a 0x27d42ee86a10b2a 0x8c412a81570e2e) (w 0x24e4f28e1312b2 0xcb420a80d7024d 0x16a44e080ad093a 0x1a844fa875504ee)) (q (w 0x24c50186e704aa 0x141b289d28127 0x24e4f280931402 0x1a84049847b03c1) (w 0x25644fa80a10d62 0x28624b89e48127 0x24e0498a01000a 0x24c05ac49d13a5))) (q (q (w 0x440108035030a 0x462010c05f0946 0xaf4010405f895e 0xcfc1054021806a) (w 0x280c73f86cb1af2 0x207c4578e5f01da 0x1ec44d82bd0fea 0xb4c227835d05de)) (q (w 0x268c31c8563000a 0x2d42cb814f13f2 0x2794010898b13ea 0xd65448011092e) (w 0x127420a844f1bbd 0x125c09189e501c2 0x280c76a8027126a 0xd44ac82bb1cbe)))) (q (q (q (w 0xb2201ac0211316 0x1ee0c9857b0caa 0x2c1408680ab1665 0xccc12a865502a6) (w 0x2d14242409384ca 0x32d4288837d1162 0x3d45fd89e504ce 0x72402783530156)) (q (w 0x384487807b0126 0x64c199855304ca 0x18e41c48255126a 0x280c35886a109be) (w 0x168c13b82b71cbe 0x4407c8db8809f 0x13c15b86a104aa 0x844c580350786))) (q (q (w 0x136c6f789e4809f 0x23ac24e8415092e 0x9dc1c48e5f1406 0xb8426f86390b46) (w 0x113c20a407b856e 0x243c4f28c9f093a 0x1ec60281990d66 0x24d4070804f111e)) (q (w 0x9dc1c48e5f1406 0xadc26f86390b46 0x844c580350786 0x369406b8fc2809f) (w 0xadc35086b1019e 0xd41e1804f04aa 0x26aa01ac4a31316 0xbaa027c44f0a02)))))))) (q (q (q (q (q (w 0x307c42a83b500ca 0xd203dc35d0b2e 0x64c09e40938ebe 0x2ae04980110576) (w 0x3a8c1778459115d 0x270c4e78495029e 0x13247b840f592a6 0x2abc751895713ce)) (q (w 0x227445187c914e2 0xbbc2678ca11152 0x2e5c7ba8f7a821b 0x1ea43fa819501da) (w 0x259c7408597029e 0x28445128ca313e6 0x2f4405e80c3021a 0x241407a84cf05de))) (q (q (w 0x12940b98175099e 0x9dc1e18011082a 0x3abc34180ab0126 0xd433f80290c16) (w 0x1a7c16980210b46 0x125c04982bd0d36 0x165c0a781e48053 0xaf46e240ab86ba)) (q (w 0xa601080930052 0x3a8c54d812b0de9 0x2c2c53888a7147a 0x3db45e485e91022) (w 0x1404027844f0842 0xd2027c4cf0d96 0xd2076c497165e 0x1d2c16940f58f82)))) (q (q (q (w 0x5fa086c0210052 0xe1444e80c31ff6 0x133c5cf86f517a2 0x158c482849d082a) (w 0x3b428080210c72 0xbbc01a812d0d96 0xd40968909021a 0x45c06680ce8247)) (q (w 0x113c027813311da 0x158c24e80ad082a 0xd407686390022 0x24c15b8255021a) (w 0x1ac409183c30d42 0x4625280f50042 0x1d140088c490069 0x9b2008c0210052))) (q (q (w 0x41778e350a8a 0x206c58587c9114e 0x128c19240219792 0xd61ed8adc8053) (w 0xb4a027c24b1751 0x29fa049c0051d4e 0x2c72066c37908aa 0x1f2413e8eed05f2)) (q (w 0x92c4a08859109e 0x2ffa076c14f0b2e 0x3d62ee8a4b14aa 0x37aa086c2c30785) (w 0x844e441178d2a 0xb1472f8a1d1416 0x92c267844f094a 0x16ac3588b0f0786))))) (q (q (q (q (w 0x8616284f10022 0x16ac29d84cd04f1 0x1d1442841238d7e 0x12c44ee40218042) (w 0x1b3426940218042 0xf8c4124127898a 0x4ae2c985dd09b6 0x4f60148a3f121d)) (q (w 0x27f44f282c51cbe 0x5ce0cd80110946 0x13c4547840f13e9 0x5fe16289f90336) (w 0x66c0008593151d 0xe14775418593f2 0x36d412f850b0a1e 0x243c12589050b7a))) (q (q (w 0x29fc1e183d905de 0x133409184a5151e 0x6144fa869d0a76 0x66c23385ab0022) (w 0x27940bf82c513f2 0x128c0b986390dce 0x1425189e482e7 0x5ce0cd8173004e)) (q (w 0x270c3cc8f1906d9 0x301c22c81f102b2 0xbbc5e880c3120a 0x13fc1f0417f899e) (w 0x20f421a8525063e 0x190431f817f0fba 0x1b342f285dd0bc6 0x1bd468c86f90002)))) (q (q (q (w 0x133c0d189051a0a 0x42c78c417f85de 0x10bc281902d06da 0x151c1aa842b1386) (w 0x9b4000846b028e 0x1f2438a8fdb155e 0x5fc454889d1146 0x2f4453480290042)) (q (w 0x16ac482824b05de 0x66c2278011099e 0x242401789108003 0x84091844f099e) (w 0x119c53480291cbe 0x4409686e7058a 0xf0c587819b099e 0x1ac40b984a50002))) (w 0x17f8b56 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,616563962409660928281436414005),(1,6235476935654773530676),(2,16979255381),(5,127008962437301),(6,119860593524869),(8,16711999542),(9,119860593524871),(10,5172608729973948614067075218030724),(11,119860593524883),(12,139104865665236),(13,1022421581367271574),(14,9408956496205822992532),(15,3657476037802967030885190633887544271446360070),(16,631424684190971889982510997591),(17,1121523316177870989),(18,462799306899207946952516221462738133770261),(19,138555176222816),(20,17047691390),(22,860288146155643045),(23,37783101282031965672456265),(24,1130507972356915350),(26,4237604392511168465614293986215336967884095532),(27,9002857885867424759941),(28,42374132442593672772134381995492262023),(29,1139533865389129813),(30,1842034377115516977),(31,1121527164602982526),(33,9002839869819178000541),(34,163),(36,37783101282034714451525705),(39,1387177408398270484),(43,262463237633895815541051154436),(44,7261734061884462672133291944763462),(47,66800088347235828980924556),(48,4686035992510107738134),(59,886464203882927368394676707396),(61,70617772839747929048583966434475450409),(64,66498963638429799104528517),(65,1013422626637512837),(67,6789217066326187851933),(68,255041945254959779763485745174),(70,15033565280),(72,1080990367828746281),(73,1531277205459083284),(74,4686035991408582983709),(76,139102583005269),(78,936828446616649777),(80,136904230830166),(82,38388006895679902000422967),(83,10404368998033204142103),(84,105016045519022),(85,3726625148993387438100),(86,1040432681274720391),(87,846763051743076492),(89,1085494519158710445),(90,136904230830164),(91,8080498149338322731155),(93,103669226418631032005124134),(95,20771378191898561652948453116225224724),(98,911196412728114770315634802768),(99,2535563671855190644012429787316228),(102,2810232856798471728055941458417890683988017284),(103,74357940746170613403664532),(106,81919253839900),(108,80274013601924),(109,1711436586065502237),(110,64382089111547529435299997),(111,959367338091946117),(118,549917076281856207764159095735243283800105),(122,126035128889807458127282244),(123,117659959222405),(130,1148554809681158351),(131,257519336601526065335468851208),(132,34156139369251541321482288),(133,14647097636781151133702),(134,16711622708),(137,68725181423645),(138,15089999660526044921902),(139,9408961000904693506217),(141,76170444013856571673182348),(143,77078356174431381488050338),(145,42706561148377226274705094098139127977),(147,4612122919274396909628),(149,309519165702374335941498544157),(152,631419243840446821342454792354),(156,26297162171439285639913479),(157,10847144907794660253702),(158,628948803853948538072578302007),(159,124826276857168573095288894),(160,9445881510652964200638),(161,32644797613767974040444964),(162,37783101282034715055530057),(169,105016045478050),(170,125906363785349),(171,9408879910273146044591),(172,10773348923201055662084),(173,10773348927599370608644),(180,31133049917338539434254358),(182,25692699261630871540932613),(183,810742502202318980),(184,1026915284316102788),(185,1121523315170943072),(188,108203030288100962167283753),(189,8523251547150365147271),(191,75264155630635957317460028),(195,114860497212371975625351241),(196,421967749017621098016838501415330152333316),(205,2039892),(207,1035923583082487942),(208,1035927981732978822),(210,15975159623998408925225),(213,42540407629096466736005217650109759696),(219,1540300897656692758),(222,15033663584),(224,1540282755446136851),(231,16644743264),(233,4103783616181501415117512190918450743311933457),(236,7674773355910401163398),(238,102266259734690),(244,15385147558008279416877),(245,9408924968812025708689),(248,1032512118910716580204273639445),(251,76171182140351088638009492),(254,16979329111),(256,1035883995898568791),(258,1842025026166161424),(259,16643784788),(260,487305287043602413890328299680920874065986),(262,3991987215448883082576913226881419789734461484),(264,1148550411634614491),(265,9445881516150320717996),(266,9003042556540749717573),(267,30527664611779644701933609),(272,16040190086),(278,111225787599515054718165033),(279,631423775873361286408464285858),(281,170158797617887948389775857175276518973479),(282,140200551833772),(285,1085469776657268881),(290,72543223797123918272233608),(291,14020088513048997437500),(304,837769598330101906),(306,1040432131384615062),(308,631425288912419899384035377314),(309,8855419053362740609158),(312,108202661339699891323461673),(313,37782326446705681499455508),(317,72845898136035275568423052),(319,846777897163456660),(326,31133049971391631775154196),(333,12544240881519320178708),(336,69824827285535),(337,11275083816),(339,855785096552431766),(343,828761848849604741),(344,2576128491667288976621953020477446),(351,815244451823886469),(352,4685981958111276752969),(358,18777455038867376406279992088407121925),(359,15385156547615750807578),(360,131951194325124),(361,2064508),(364,41875631369449486008200261808541991047),(365,40878466961410820634118651451989622918),(366,9445881518899099820187),(367,1121508470824673412),(369,14647106643980540108804),(370,584377824689800799288105926788),(374,3657476037802967013552518815928230494878187526),(376,4949502224636011730346007116497096),(379,13577884560991651110985),(380,11363757328498919055401),(381,421967749342211455522458759613479662010372),(382,14020088508101261893661),(384,257522661627167870578587910151),(388,77078208564476386293039201),(389,107598198429891477224464425),(390,12987070831177568526416),(391,77077913376038260135559344),(392,1720444885033271351),(393,80273342496865),(394,14093884498192760496183),(397,215423632351545004155738406916),(398,3991974965117418947939198830384207515460091908),(403,990895282651799685),(405,144295676237479092629783422816950273032236),(407,9408663735841026392166),(408,32702493085679603648086193128502408789881203933228),(409,1040435979809628329),(410,123151745278007),(414,1835221),(418,262470492295739760873408970758),(419,262470492369558262365773406226),(420,15237402456538739040278),(421,9445881518900643741918),(422,309517654655861357337215934537),(424,1135030266232471759),(428,257522661221276443965124845590),(434,213),(435,12544348973408069525572),(436,2031713),(437,77078208564475836403204296),(439,5172618633494152180603390147264674),(440,13134563722822712729673),(442,2150098843603716459575852614696964),(443,1026937276964864197),(444,954875284611965060),(445,1026937276696404100),(453,9445881516150522347727),(454,13503584177088541343790),(457,9408961006405741748350),(458,855785096552194183),(459,8523224525000630394931),(468,2535556245424471096730552237522982),(469,631407152995754114171500994708),(475,13429734148748914237484),(480,10920981455021548027940),(481,1474612),(483,15053020595190753755202),(485,9003042556542897758381),(487,932334193106534532),(489,77078319244940828349309135),(490,103065095550226391246643268),(491,62266173747773407411372166),(494,107598382910852910686052425),(495,279805582112943788293202976836),(501,940872212773717115899065573449),(509,13577312604388730724423),(510,1148518522441506951),(511,13577312604388730724400),(513,2576175536713622981926657091674158),(516,267426484357436314166170918985),(517,792713258540826757),(521,932341889620869256),(522,16711843924),(530,228702579818544),(533,1121523316177797284),(534,16107962480),(543,9039904516195933970589),(546,136345280765975),(556,15385147558008749203492),(562,981902380739747986),(566,1711436584522055740),(568,77682671474287549171409092),(588,11806479219254102499369),(596,7261914757906635710466344683380773),(598,8560329707622524969126),(599,121508518387858),(602,13503584177088541483054),(606,309519166034501308107826266180),(607,2031688),(609,31133566511758590756855849),(613,314473646274736963220564008998),(616,13134644792563942072388),(620,10920940892388331790341),(627,1278049),(632,1153058409308528824),(638,6896742252450792412416171626037285),(641,12544222866021097775177),(643,139652338819167),(649,126035128867289459990233148),(653,1071984270166769830),(654,1148554810352246968),(656,257522661221316976361771155487),(670,123708816728197),(673,9408961006402586574878),(678,116561655931021),(679,1032479775865302696978226421780),(680,472950223541155074972583215240),(685,1062977070777794724),(688,1823994134176776196),(738,9150634525732254580777),(757,13429734148748914294828),(772,563012082606710825),(783,13503584176538181550126),(794,1080995317645164718),(815,15435874401),(864,257513593650417505646485487624),(866,16710811732),(897,604184865318429938479321612437),(906,3383639),(915,77682892848727232232439986),(924,1153061708313116862),(941,4612235505416387600413),(942,1769950938648330244),(943,12214607926),(945,14352044320389790793794),(946,14499618272979467206722),(950,9445818464106941358256),(962,1116992771669549141),(964,262472304688200871703243620368),(965,3800421137435417001991),(967,3350811),(969,3318049),(972,3252517),(976,3252519),(981,3449129),(984,3547433),(985,14942340130748496445506),(987,1783483730447679532),(992,13422567496),(996,3547445),(1002,3547447),(1009,3547457),(1010,13577366650332836864017),(1019,2031840),(1020,16912449633),(1024,224307217989731),(1025,309517654545131344502293340220),(1028,1945622115810689074),(1036,2190757759251323293913484578168873),(1038,31133566489239492302766102),(1050,2555846082366163931527589801771038),(1064,16107044961),(1069,614056042328513177039824937013),(1072,3481959),(1076,12416524340),(1082,1008886589873487968),(1088,3481969),(1092,1860053722890649650),(1096,4169450589554852831249),(1104,51177427936563469212387987540404125700),(1109,1819512527802261548),(1118,1026915284316102793),(1121,2109625644956453574011460675485704),(1130,17047216301),(1131,15301640289),(1137,136354073264332),(1154,67),(1155,80273342496798),(1163,604186074354943536044875063464),(1174,279805582297442758076450619465),(1182,136351724003460),(1184,107598235323386772274618404),(1186,572004987136565279),(1192,1396163716932059167),(1230,101165137297417),(1232,2031772),(1234,77380144857964065217847501),(1237,250093207855174734044971270217),(1240,29319919527918515348176916),(1242,136349240836228),(1245,77075810226508334890238102),(1268,1035945576267300947),(1297,208924121587772),(1306,12618036868861838114889),(1307,12618036870511105556559),(1308,9076653869361651949718),(1312,1540282755446382614),(1313,779213455781740692),(1315,2031817),(1317,3416421),(1320,3383607),(1322,3416445),(1325,1071984270166614182),(1327,77380661420844622678540462),(1329,8117549263472565567628),(1332,38388006895682650913603639),(1336,3383679),(1337,3137917),(1339,12617964806318856790047),(1341,3121521),(1343,41875631369449486008200261808541991044),(1347,14227873876),(1350,16643784776),(1351,786504),(1355,2271904730338006202848682145497134),(1364,3416405),(1370,6443040798),(1371,12415565864),(1373,1720444884831944759),(1374,3137857),(1377,38388006841633956014825492),(1381,4686035992509906731039),(1382,828761847775805576),(1384,16644276255),(1390,262470492037476332793191841836),(1391,16980549684),(1394,9408695262688423854230),(1400,105015844151461),(1401,3416373),(1408,1121528814003601508),(1412,1148522920622260386),(1413,3514709),(1415,9445854497302006636713),(1417,3383655),(1422,1819512527466643500),(1424,115465033918152339079282710),(1427,272378244514514778272773226518),(1431,14362091606),(1434,215421516141055859897210675204),(1436,1396185707164614694),(1441,1445724208050700348),(1443,3137879),(1453,1139514621721690274),(1454,846777897162416149),(1456,31133566520768538924982345),(1460,1387141674270367780),(1462,1121496924677243028),(1468,309521885785499995704404811836),(1472,13825794191),(1475,1013431426018943123),(1479,3514711),(1482,6494042135699504857224),(1484,936835043887792261),(1487,4686035998007800537158),(1494,1540282755446382662),(1496,9445818464106941382829),(1497,279807698323500495343442067494),(1500,1148555905367113890),(1501,34155733401264832295256072),(1503,1711436586065731629),(1504,16710901844),(1505,3514697),(1507,257515709381291302889053274120),(1508,12544240884268099321929),(1512,4612100396326377136148),(1521,15385147574503101579341),(1522,122407650373614628820762655),(1523,31133566511758590756855830),(1525,31133234447846165530722324),(1529,544749234625593171526932471956),(1531,1117016417478754461),(1532,2150190453584585897409895756611588),(1534,37783433354950489835978772),(1537,14610298737421724516418),(1538,851279847053607069),(1539,15385147558010427047996),(1541,945894393560867997995703517246),(1542,1148554259522642124),(1543,73753035317191154129543332),(1545,815249950523097250),(1547,609136019573626447386241278120),(1550,9002839869819446468756),(1551,3481929),(1559,40878608940755437874414784485063458950),(1563,3481897),(1566,1396163716931960863),(1572,17046683745),(1578,1711436586065690677),(1579,7674638263315883761806),(1583,8855401035659521876039),(1585,9076843046387410083975),(1589,77078208587000982171091128),(1591,1022418282630906004),(1597,628947897897719350262158770324),(1598,2535563671855448907461402672087084),(1605,9002857884217955917981),(1606,8523251547150365401238),(1612,77075810226509984157679766),(1615,4686035992509906411542),(1616,1711437685778513980),(1621,12544348966810663952413),(1625,1720444885033402430),(1626,1720444885033213983),(1628,767600205018338591858888204310),(1630,9261364533069014925476),(1631,1396163716932083743),(1632,38388006850642805812437047),(1633,125355601207437),(1634,101717107875892),(1635,9334876759545986842757),(1636,1080995317645164711),(1642,564567155771016743521914953876),(1644,2031633),(1651,1396163717401862163),(1652,1117018059497611305),(1654,9149976920461461086258),(1656,108202698242201285109932073),(1657,108202698242202934377373737),(1661,1008928926910300366),(1662,1535794549719973938),(1663,1117024664284897353),(1664,14020097521898996146236),(1667,1711436584052031547),(1671,12618036865013211799574),(1690,201),(1691,1396163716931960851),(1692,631425591586668718407550746814),(1702,1445725307562344510),(1703,9408947493957323702462),(1704,1531292598890307652),(1706,16644177951),(1711,9408961006405741690977),(1712,2941239),(1726,8117490733720443977873),(1732,1396172513025081391),(1734,4685909891720541560854),(1736,1121523316177084485),(1739,119859250946199),(1748,77077839584549018143350918),(1750,1540298698834763798),(1751,172884213733421723996520405304915253436447),(1754,3210116313280386842655),(1755,71939646596753318401589398),(1761,15436873830),(1771,609136019573626447386241253544),(1772,1121527164602982497),(1780,31133566480230643780583444),(1784,9224493560170953719986),(1795,9445881521099398504670),(1796,9445881514501254799550),(1802,1121499673456427156),(1808,1396185707164614678),(1816,1135039063399170237),(1817,13577312605488242360361),(1818,1711436585126035509),(1822,9076626847212990808211),(1827,101165137199125),(1829,126035018141776923609833493),(1832,959367887847833764),(1833,175934679687228),(1839,1148554810352263352),(1841,421967749342159458715783104809592705564676),(1845,8523251547150365376678),(1846,9408911461862038323398),(1851,9445881518349948297423),(1852,7261830578286269609536348251029510),(1854,1179745),(1855,15089819494550180372486),(1856,15385147560759206117436),(1859,131957436235919),(1860,138551150149807),(1867,8892344050210917433480),(1875,12544348973408069525524),(1879,1148554810352263394),(1899,136349979156614),(1903,108202698242201285311119367),(1909,2150158272886700134584118252052486),(1910,15237573608719084118071),(1921,99135754568063921825587268),(1924,562997787881807901),(1927,1107986125795221654),(1932,119687567288493311217205314),(1943,11437445230550093045801),(1945,14093884498193834369086),(1956,1711436585126027349),(1972,38388006882169101574660118),(1975,238056951496752),(1976,11363649245956354228265),(1982,107598235323386772274356229),(1984,13577312604388730732585),(1985,1441214007326769193),(1986,9076653868811761819798),(1988,1441220607819104301),(1989,14647034586384019038212),(2000,12987016787982040137801),(2003,13577312602189103489072),(2009,13577312604388730732561),(2010,55617340012335922936791142),(2011,208915598762037),(2016,42372976196676532995588376372647837832),(2020,14905446623357811671084),(2021,139100503318685),(2024,208915598770235),(2025,1107989974287311011),(2028,1148518522441482390),(2037,119688268305299409180672066),(2039,108202919607636518030991401),(2047,1117016417277452433),(2049,123155772080159),(2059,7261830578286269596025549368918039),(2060,59243416400319521383055493),(2061,114859316620739711664037924),(2062,5192928284126082183797983338430668),(2065,12617964804669790478343),(2068,13134550211474074664996),(2070,12617964804669790674951),(2071,107599010140684363212816420),(2075,1008892638194090080),(2100,1040432131384664214),(2103,14093884496544566591535),(2124,786462),(2128,5111761501465224958596606862622853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752600 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b402181171915 0x397c0108123005e 0x119c00880a50052 0x113c26786e7058a) (w 0x1ac458786a10336 0xb8417a89090b56 0x4b400083c302fe 0x5cc5978173094a)) (q (w 0xb4c04c81728003 0x3a9a000c19b0002 0xbbc5548d8d004a 0x241418a8a69115e) (w 0x2010c4cf089e 0xec4e94001892e 0x301c6c886f8804b 0x15c14b403b94aa))) (q (q (w 0x3822021c9050526 0xd9448540998c5a 0x128c19a4117800a 0xfbc16c41238022) (w 0x414215855905b6 0x1a7429d859d06d6 0x3dc413689f5028e 0x144ac828b0d62)) (q (w 0x4412589d313ca 0x14d407689f4820b 0x12644fe8eaf0726 0x29443ee8ce70ac2) (w 0x4e408287bf15e6 0x27e4482824b02da 0x113c008871712b2 0x274c4f28005004e)))) (q (q (q (w 0x17741ae851281db 0x17941288232820b 0x19144a88c3d0846 0xec305890f018a) (w 0x220408289f5007e 0x1f6c3ee87e114a2 0x27f411885991f06 0x3b41e182c31cbe)) (q (w 0x444ac89f9120a 0x274c00280270e2e 0x19c1ba403b93ca 0xfe6738291036a) (w 0x11ac09b86ef1121 0xdd458e835f0f26 0x339c4a8829102ee 0xbcc17a844f120a))) (q (q (w 0x2f9409b40c585ce 0xdd458e81c10f26 0x6b4033806902ee 0x1f4c61b8b8f036a) (w 0x29540c380c50fa2 0x166417a89051552 0x1a611882f305ce 0x1a43e687a9007d)) (q (w 0x51c12482310b32 0x397c13f8e1513fa 0xf0c47582c301a6 0xbbc17a82f305ce) (w 0x14013803b05c2 0x2a3c24e89e513a6 0x48c4828497094a 0x44000895913f2))))) (q (q (q (q (w 0x125c4f28011027a 0x17aa01dc49d13a6 0x21b40e68225042e 0xf9420387b3152e) (w 0x1bcc188871b0956 0x28400280b4807f 0xfa01dc03b004e 0x22a445b8ca11446)) (q (w 0x92c48286cb034a 0x128c01d403f85de 0x27c30089168077 0x5ac6074069848a) (w 0x101c03d88a48143 0x51402484bd07d6 0x166426785dd06ba 0x113c024407b885e))) (q (q (w 0x31616f842a8093 0xa43df8a710629 0xe412582ef04da 0x5ac13083c3019a) (w 0x4414586b103aa 0x14ec34e86e70002 0x3c01d8dd90b3a 0x11c453f4039828e)) (q (w 0xb0c278849d06f2 0x4062803902de 0x167429d869d0dce 0x1c9a01cc03b1bb2) (w 0xf0a062c62f1826 0x1a473e40cd9c2a 0xf2417880230002 0x167401d851f0d3a)))) (q (q (q (w 0x28406240238a76 0x13c424e875508ca 0xe41e680230586 0x30bc007800718c6) (w 0x4414586b1094a 0x1b9c022851f0002 0x37642ce853b0d3a 0x24c06a40238076)) (q (w 0x37c416a8e150172 0x1c01c83cd08ca 0x30bc12b8133001e 0x2cc252849d03ba) (w 0x414586b104c6 0x3764313859d008a 0xa418a88af1552 0x4401d853b1d5e))) (q (q (w 0x4b401f88fe801f 0xa4191800f0786 0x14ec01186391d5e 0xec00080110ac6) (w 0x3e01d88d70dce 0x8e486812d0075 0xc24014400f801e 0xec00883170646)) (q (w 0x1ec48540398b46 0x245447f8909093a 0xec00784a5025a 0x2a1c01d40698002) (w 0x254c0d2884480f7 0x6aa050c9ab0a4a 0x133c22780a1083e 0x357c31184f900f6)))))) (q (q (q (q (q (w 0x1b9c28f80010e8a 0x8c007853f0076 0xbbc01c85a30022 0x2552007c49d094a) (w 0xa401f8a69099e 0x442b1849d001e 0x8c373803b0002 0x6177803900d2)) (q (w 0x397c01480211215 0x41e182c3093a 0x4b409980230022 0x1a409689190076) (w 0xea000c4970076 0x45a000c0010ff2 0x2cbc000803b025a 0x9aa000c4970076))) (q (q (w 0x2e1c270800f8026 0x5c007401189d2 0x108c1fd83ac801f 0x2d72011c87d0fea) (w 0x4142a7902f05c2 0xe62c9835d1496 0x302a01dc17d0781 0xf0a01fc8b710ca)) (q (w 0x1e2c0854037806e 0x1ee06983c280d3 0xf0a050c2ef17a1 0x19f465e40b384b2) (w 0x34e10283c6818b 0xf0a06ac3050785 0xa141e140ed82ba 0x48e15783c2822f)))) (q (q (q (w 0xf0a09eca390785 0xadc1e141458506 0x5ce14383c282bb 0xf0a0bfc27f0785) (w 0x35c1e140cb8196 0x61635083c281af 0xf0a0cac6ab0785 0xad41e1416382c6)) (q (w 0x69612a83c2833b 0xf0a0d5c2570785 0x5941e141af85fe 0x5ae0b583c282cb) (w 0xf0a0b7c26302dd 0x2db41e141c1980a 0x75e60e83c2839b 0xf0a0edcb5b0785))) (q (q (w 0x32641e141e198f6 0x79663783c283c7 0xf0a0f3ccc70785 0x33541e140dd81ba) (w 0x7d672883c283e7 0xf0a0fcc2631d11 0x3c3c1e140df81be 0x5560aa83c283f7)) (q (w 0xf0a101cf850785 0xcbc1e142059f96 0x85e7ec83c28417 0xf0a10dcc8d0785) (w 0x41a41e1421f84ca 0x89e5f983c2844b 0xf0a114c3ab0785 0x741e14087810e))))) (q (q (q (q (w 0x8ce19983c2803b 0xf0a122c2bf0785 0x2b341e1411f823e 0x46e131811a84ab) (w 0xf0a12bc3fd0785 0x2c1e140cf819e 0x7de13181f68017 0x275a01cc0390785)) (q (w 0x28c212cc9df0002 0x34480c425f8f0a 0x19ac1f3855a84c3 0xd8c07a42638be6) (w 0x29547a48c7d15ba 0x8a411940f58bba 0x6ac0d7817284cb 0x7960f2855c835f))) (q (q (w 0x7aa08ac2e70229 0x5fa0f5c51509c2 0xb4a133c0d710d2 0x17c090426b800a) (w 0x9b625189ee80bf 0x9b61368b2f13c9 0x133c2c685dd0699 0xf3422481d884ef)) (q (w 0x34403c8a6307a2 0x3a02003c009000e 0x133c05082ef03e2 0x19d40bc88a08013) (w 0x9d41378149029a 0x7663438d4e82f3 0x47a0f8cb090e69 0x5ac0b9411f82ba)))) (q (q (q (w 0x2564251896282bb 0x10bc186416b8546 0x9f6211864284f3 0x9fe1ab84270759) (w 0x9aa140cf0904d5 0x152422c40218042 0x133c1778e351d02 0x126c00c428394aa)) (q (w 0x271c1b88a06850b 0xa26150891a850f 0xaa2052c0a504d5 0x29cc65a428b8aa2) (w 0x1b34123428f9a02 0x5e45fc8ede848f 0x19d4126824f029a 0x5e62c8826f04ea))) (q (q (w 0x15fa126c58907b9 0x285a127c57b1b52 0x9d64f78a310582 0x126c4f7806113bd) (w 0xbbc6d740618926 0x10cc7d9429d889e 0x12e02583b0853f 0x512150c1cb02d5)) (q (w 0x5aa151c67f0d2a 0x2cc08b416582ca 0x358467842af8196 0xad624987f68567) (w 0x51215bc36704d5 0x277a0a2c67d0d22 0x1bc0b542bb882a 0xafe0be8bc680df))))))) (q (q (q (q (q (q (w 0x5aa160c5f50ccd 0x6740f141c7838e 0x163450b42c381e6 0x76c0c5828a858f) (w 0x2b7c0f380370056 0xae0b18cc5034a 0x3f4c154818b0381 0x102a01bccc5034a)) (q (w 0x3bc10c890700f2 0xdc60b82a901e2 0x75c06781c11612 0x1ec48d8185019a) (w 0x6940ce88d91176 0x4b409a80450d72 0x2bc02f40cd8266 0x17e0ea80d500fa))) (q (q (w 0x23ac001849311d1 0x2432057c8e711e2 0x245448580030926 0x16140578125121e) (w 0x3b40e581f5010e 0x6740d281d1047a 0x136c5f340af80ea 0xb4c4888ab51216)) (q (w 0x241c015815501be 0x1ae40928913121a 0x3bc07082c304ae 0x67406680af03c6) (w 0x73447a402b808a 0x3a5a06fc24502c6 0x21d41e782431702 0x37a0e5c07505a2)))) (q (q (q (w 0x3bc01581cb01ae 0x2bc58481e30552 0x33402286b9034a 0x23d2015c257033a) (w 0x7347e082a5006e 0x58c03982670206 0x67435c81a501ae 0x8a40c288f4806f)) (q (w 0x1ae4101819d019e 0xdc06c80ef0196 0x49445d403784ae 0x1140158037025e) (w 0x33409290988057 0x2be079826c806f 0x20741bb814704c1 0x745478a0d0106))) (q (q (w 0x26d446989df142e 0x128c25088f5015e 0x4a424d80f901f6 0x38406680372132) (w 0x375a00ec0ef01e2 0x2c2460b82a9172a 0x1ec03c805f00e2 0x7447588cd10ea)) (q (w 0x1ae40d280f101de 0x4264094819d008a 0x76066802b006e 0x1ec47584a311e9) (w 0x85c0cf80510206 0xac01b801d03f6 0x7635c80cd033a 0x774293852f05b9))))) (q (q (q (q (w 0x48c01981f30232 0x55c16880870382 0x1140ce80ad00f6 0x7400586b9034a) (w 0x365c0ea81f08057 0x7046618119028a 0x11403d8157010e 0x2c35c81a5033a)) (q (w 0x214220827a8067 0x8443a48032806f 0xae00e802b0c46 0x8cc022807b0451) (w 0xae077801d0056 0xac00e800115a1 0xae00e80011236 0x46469c8337095d))) (q (q (w 0x7cc1a88cc319f6 0x70406e8087028a 0x81403d815704ca 0x6940ce804501de) (w 0x3cc00e800b0002 0x139c0de400b8056 0x2e005802b0067 0x315c015ce7d0119)) (q (w 0x12e45c084f307d2 0x89c5788a4306a2 0x81403d80dd010e 0x89410f81a50066) (w 0x67410d8217008a 0x158c005820b03aa 0x39dc5c34033803a 0x290c270852f0222)))) (q (q (q (w 0x1ec0438227019e 0x8940ce821f0d72 0x158c10581d5008a 0x17c00089a080bf) (w 0x2e00e800b0066 0x22f2019c4a31341 0x65404388d50372 0x7840fd813d055a)) (q (w 0x1ec022819d034a 0x113c5a38a3480bf 0xaec50b8511196a 0x9b448d8a31151e) (w 0x1aec249849b0a3e 0xb4c00584a300be 0x17e07d8033040a 0x128c48d80611461))) (q (q (w 0xb4c02f810301c2 0x2c019820500f6 0x113c4e94033833a 0x814013849d193e) (w 0x4b447589ff1406 0x9e019800b024a 0x51c484881d1221 0x12940aa8913082a)) (q (w 0x241c000849d039a 0x38407c80271236 0x3cc13680ef01e2 0x17e1898874804f) (w 0x1860c286b503c1 0x139a041c033121d 0x18448d408580f6 0x6740138083010a)))))) (q (q (q (q (q (w 0x1844ff40838016 0x49409688eb00f6 0x67401980270106 0x2e7c135400b8016) (w 0xce3a4838a804f 0x9aa030c07104c1 0x162420440838eb6 0x2360ca81e4810b)) (q (w 0x412056c1830601 0x330413540af8b26 0x33635b824e8197 0x62206bc3a904d5) (w 0xb140b540d9829a 0x9343748e4a81bb 0x5ac001853717ce 0x208c4308c1f0952))) (q (q (w 0xa341ce853f050e 0x343c40f8a4b2052 0xd741358589089e 0x37e2dd816a8007) (w 0x5aa079c23d02d5 0x57c0b54105847e 0x3b6076816a8223 0x5aa08cc5b502d5)) (q (w 0x16840b541238b62 0x4f62d3816a825f 0x5aa0a2c24302d5 0x8dc0b5414d8472) (w 0x1d603a816a82af 0x5aa039c07302d5 0x6fc0b5415f8572 0x60e0c5816a82c7)))) (q (q (q (w 0x5aa0c4c18d02d5 0x64c0b5418b831e 0x5860b0816a831b 0x5aa0b3c16702d5) (w 0x6ec0b5418f8372 0x6460c8816a8327 0x5aa0cec1c502d5 0x7240b541a58386)) (q (w 0x67e0d1819e82d7 0x5ba0b8c1a302e1 0x68c2e3416f8346 0x6e631c81d28347) (w 0x17e4da84a300bd 0x31aa0ddc27f0411 0x5340ee41bd8d5e 0x12c0d841bf820a))) (q (q (w 0x12e3fa87a900ca 0x406a0d8c4cf1c69 0x206c58587c9114e 0x58c71e805e8387) (w 0x58e0af807300de 0x5c009800d00bd 0x4e307827c801b 0x5e04f804d0135)) (q (w 0x17a026c0670365 0x126204dc0f101de 0xc6406c41c58fb6 0xa4469b8d890076) (w 0x1efc3e28a51186e 0x33c206cc17d0496 0x1f2458988a908da 0xacc79741c98f7e))))) (q (q (q (q (w 0x7360b281168397 0x12740ba88c313a5 0x21d4077825d055a 0x374031806f00e6) (w 0x27dc2c486b50706 0x6840e341d38002 0x18ec62a41a18542 0x15b459383ad0cda)) (q (w 0x71c850817506aa 0x11ec07b816702aa 0x307c40f8a550706 0x384687882310c2) (w 0x32fc0e640f78b1a 0x2c607780b11316 0x262c0e38cbf02c9 0x2c402f80f100b6))) (q (q (w 0x280c28e89fd01ee 0x1f5445a890f196a 0x209c5c781190d3a 0x3e40018d0f13ea) (w 0x44fb80e101f6 0x11ec01289c101ba 0x12744e9844f04d6 0xec41aa808c80b7)) (q (w 0x5d40e3806301fa 0x27f40b2858d0a42 0x307c08c851d197e 0x208c4fa8a030faa) (w 0x29dc0018c9f104e 0x27041c180dd01d2 0x113c135800113ee 0xaa046c49d13a6)))) (q (q (q (w 0x16c06e810300ea 0x64481b90028163 0x37405880fd038e 0x464487808d1316) (w 0xab4016816a8163 0x60c0ee402d854e 0x26ec584825b054e 0x3dc0b080b081ef)) (q (w 0x9ac2278acb1406 0x27041c1849d13a6 0x2344c5800113ee 0x24d406e805b121e) (w 0x30c589831c8163 0x3b44a08de9109e 0x5562c48537028e 0x73606f81050541))) (q (q (w 0x2f943d18b131cf1 0xbc042884f09ae 0x7344fe85dd09a2 0xd7407380e302aa) (w 0x27d42c481d30006 0x2b2c50180f70162 0x268c487808d1316 0xe0c06e89f9126a)) (q (w 0x9ac00089f71382 0x16c24e89d3089e 0x1dc063405b894a 0x292c0258b131786) (w 0x2f426b884f10ae 0x130c185835d0186 0x12744e980ab04d6 0x27042c889f9029e)))))))) (q (q (q (q (q (q (q (w 0x27dc29b805b094a 0x1ec067404b8002 0xc26d80e111d6 0x127450089d30986) (w 0x44fb8935023e 0x1abc25289c100b6 0x1de025810d030a 0xa6c7be84db1669)) (q (w 0x164413584c30006 0x21745258aa90a6e 0x1dc4c580b504e2 0x44fb89a30096) (w 0x12e25289c100b6 0x101c2ed8feb0ded 0x14d45d68fef0ab2 0x2ec52a88610cda))) (q (q (w 0x51c3e687d10396 0xbe45b48e631156 0xbbc125817d009e 0x12d47f7407784d6) (w 0x1c545898d89175a 0x92c3df80d914a2 0x29440e289fc810b 0x1dc73188ab0b5e)) (q (w 0x1584042804f05f2 0x4e417180e510e6 0x268c125816d02d2 0x1a741c1859113f2) (w 0x9ac00089f702fa 0x19b45df404f889e 0x218401d856d09fa 0x1f445548a55186e)))) (q (q (q (w 0x1de0be85910f9a 0x1ec405c899d0365 0x2efc7f588a917fa 0x15b47f7866d0c1e) (w 0x2162f2823102fa 0x61c7a480131805 0x2c4c5548a5510f6 0xbec2f2808510ba)) (q (w 0x15843cd80770522 0x5f41c1859105c6 0x394070826b089e 0x19c360401382d2) (w 0x2efc27e407786be 0x1ec45548a550076 0x1584432885d0f36 0x19c433a825319e2))) (q (q (w 0x1dc135844f0026 0x16441c1817d0462 0x2b433a878a8027 0x43428e89fd0026) (w 0x12744e9844f009e 0x27042c889f91346 0x44fb805b094a 0x4e02589f50e2e)) (q (w 0x4c4c580010039 0x9bc1ca8e46803b 0xaac1538249033e 0x1f8c3e48499062e) (w 0x38c00f403b85de 0x91c7d388352046 0x22a42418a35030e 0x1ff440d8827110e))))) (q (q (q (q (w 0xe0c2c889f91346 0x267200fc44f04d6 0x5d40cb81b3206e 0x8c401d8339054e) (w 0x16437a403b8f62 0x1c260835119f6 0x208c0388a5510c2 0x26c687802b103e)) (q (w 0x126401d831701c2 0x44c475801f0fc6 0x9ac227801d05de 0x164423d89d3004a) (w 0x27dc25289c10706 0x8c435787170002 0x262c15e851d13fa 0x16c02589f50026))) (q (q (w 0x2b2c4874007893a 0x12744e9826b089e 0x27dc25289c10706 0x4e0038a030002) (w 0x760c6813d02d5 0x7e24184010901 0x27fa012c6b9045d 0x4bc25640138026)) (q (w 0xb9c3c4402b831a 0xb40e3403b85ea 0x12e06f81bc805b 0x1440ee80ed0541) (w 0x19ec1a5404f8312 0x16e2cd89a480a3 0x188c1878bb104d1 0x2640a0800e80ef)))) (q (q (q (w 0x19a416085c4801f 0x672042c43b0c52 0x10ec006404f809e 0x266039805e811b) (w 0x2b612e80ab80de 0x2792058c2f7138d 0xf41e340b58026 0x13c04c82a0807b)) (q (w 0x1ec04381af029a 0x2adc0ca82af0246 0x17d4172404f82ca 0xffc01a864a8133) (w 0x178c37c40359e92 0x2ee7f582471806 0x72027c045009d 0x3bc19b80ab037e))) (q (q (w 0x296c0af8db71cd6 0x76311813d031a 0x1c0c1f78e3102fd 0x5940ca85590aba) (w 0xb2063c53b025e 0x12b4066805300ba 0x63435b853b025e 0x354410a8f4880a7)) (q (w 0x57202eca551552 0x315a066c19501aa 0x126400540cf83da 0x3a041db86f881ab) (w 0x341a06cc4cf14aa 0x16c00640e385d2 0x3631187490422 0x355202dc0010cbd)))))) (q (q (q (q (q (w 0x125c15a40e780ea 0x286426789d681db 0x1a4466487348227 0x77208fcae5054e) (w 0x1145dc412f808a 0x53602281c08283 0x21a098c0450261 0x1140a94087808a)) (q (w 0x556022836e82a7 0x720aec0450475 0x1140df401d808a 0x1de022807682d3) (w 0x9207bc04501ed 0x52406c4025808a 0x18bc097404588b2 0x42c52a80ba8293))) (q (q (w 0x6cc1c383810f52 0x2ee11882ef1776 0x295438a8dad0de9 0x5ae7d0883d1076) (w 0x5020b6c34507bd 0x18b456e873d03fe 0x1cf20c4c6b707f2 0x1b7c08781498292)) (q (w 0x287c4d9818911c6 0x353406a410f8d6e 0x2b401640d58d96 0x1aec09e818d055a) (w 0x14c67f40ad82be 0x62651489cb058e 0x53e5e4814f0385 0x9aa0c6c369039d)))) (q (q (q (w 0x272c0c689df10b6 0x3b44ca89ef143e 0xda44ff84a1033b 0x6fe1b48206837b) (w 0xbf471a8331142d 0x2c4c45380530312 0x20445858a0d1462 0x2b0c33686cd0d9e)) (q (w 0x136c0418cab0256 0x6f40af89b30182 0xbbc4e5844f1452 0x3b44f781bf04d6) (w 0x28341be802a8107 0x14441478acb04ea 0x113c0de8a311236 0x3b44f7826b05de))) (q (q (w 0x10cc1ea846e8057 0x3cc1e588d306aa 0x14c0b08a17034a 0x3064f789cb089e) (w 0x28341ae85dd017d 0xab434186950182 0x40c05c8ed70322 0x1ae44f7826b1396)) (q (w 0xbbc073815f01ee 0xac07689ef04d6 0x50205fc1bd1396 0x1cf426086df0102) (w 0x2c9c02c860b0dea 0x1ae40ba8183054a 0x94097405981c2 0x4a446980f302ae))))) (q (q (q (q (w 0x29544308059034a 0xe0c687881f1046 0x113c0298167142e 0x246c4f789cb04d6) (w 0x44408d405381c2 0x1304469806100f2 0x1774017887d053e 0x14c5068377015e)) (q (w 0x1cc29e80d1181a 0x246c05f893d01de 0x20c47a802b0312 0x113c002826b05de) (w 0x27bc4e581bf08ce 0x57c1b489ff01da 0x27fc2508a29037a 0x37a4506402b86d2))) (q (q (w 0x113c565891a80a7 0xe0c0c689df04d6 0xac02cc0ad142e 0x272c07689ef037a) (w 0x48c0a3805280c3 0x3b5c0c8802d034a 0x49447a81030172 0x1ae407b891b020a)) (q (w 0x2b450b80611462 0x113c01581bd02be 0x27bc4e5818d13be 0x414109402d81da) (w 0x59c29e82a1181a 0x49450688f50246 0x1d2400e8a170006 0x24f448d8c9f1462)))) (q (q (q (w 0xda44ff802d01c2 0x113c01581bd02be 0x272c0c689df04d6 0x16200ec0ed13de) (w 0xac00e80ab01de 0x272c07689ef037a 0x14e1318098805b 0xf4c5fb803711c5)) (q (w 0x3b5c05b805306f6 0x4140c7812511ea 0x3dc0b182ad1236 0xb451887490d72) (w 0x1bc03980ef04ba 0x63400c801d0156 0x57c1b489ff01da 0x27fc250802b037a))) (q (q (w 0xe0c15f401d86d2 0x166c40c8a0c8057 0x199c33485db0b0a 0x27bc227801d0c4a) (w 0x1644015402d81da 0xb601680848057 0x144406a81fd145d 0x6741b4801d0652)) (q (w 0x246c07689ef1462 0x26cc14e40379452 0x28c413589cb143e 0x14e48d80ed13de) (w 0x1cf453f83c90c69 0xa9c3488683032e 0x3b5c07f801b15ca 0x29fa00dc6b901a2))))))) (q (q (q (q (q (q (w 0xc9c39e81d90cfa 0x1661e481f90c66 0xde42ad80cf02dd 0x67c01840619732) (w 0x184743808b0e7a 0x1ae41e4843d00b2 0x15340b7855a80b3 0x7440fc811b064e)) (q (w 0x15645c080ce80c3 0x14c433e80310282 0x18d439c873d03b2 0x6c0fb805900c2) (w 0x283435c800508ce 0x4a446981a30c12 0xa0447a826b1236 0x27bc0df819d006e))) (q (q (w 0xda44ff8a2901da 0x143c775401b803a 0x28d40bc8187048e 0x2bcc5548a552046) (w 0x1f6c3ee87151626 0xc5c11a8f8303be 0x16613582ef089e 0x27c09081ef0235)) (q (w 0x1fc08f810101fe 0x303428b852b0a52 0x4a446980590036 0x28a450f89b3142e) (w 0xa0447a86b9000a 0x27fc01b89cb003a 0x27bc0df819d06d2 0x5ea00dc91b01da)))) (q (q (q (w 0x104a030ced701fe 0x55403e812103de 0xc457281990202 0x1cf433e868f0d22) (w 0x522040c6b90c5a 0x238c2af80c5087e 0x153403c807f02de 0x4a446984670236)) (q (w 0x246c3048a0d0a76 0x7dc51486b904d6 0x23d4002819d006e 0x27bc0df801d0502) (w 0x2e0462b408381da 0x1ce439e85310062 0x3ffc29940318d72 0x22e36f8723010b))) (q (q (w 0x23e62b8017011d 0xc404587370a62 0x74403e812103de 0x234c03080810106) (w 0x1824506853b0252 0x23d4135891b0036 0x67401b86b90502 0x28a407689ef037e)) (q (w 0xc600e836913fe 0x3b5c07f839704dd 0x5d47da40618172 0x18c080825d0366) (w 0x18e1e8841314c6 0x20636f87250109 0x297a041c07d011d 0x107c2988e330c16))))) (q (q (q (q (w 0x54c03180810106 0x1eac44080610242 0x1f743ef87e115e6 0x8d419c8f8300fa) (w 0x16640188317066e 0x234c2b182310e2e 0xbbc48d801b0252 0xdc14088f504d6)) (q (w 0x3b44f781bf033a 0xda44ff89cb1452 0x7bc0414031803a 0x186090811b03f2) (w 0x1fc03080c90029 0x145c28a85290a7a 0x4a44698031181a 0x182450680050036))) (q (q (w 0x27fc01b828111ea 0x9ac514819d06d2 0x7407689ef037e 0x7bc1eb40159236) (w 0x7e4531811b07a2 0x4a4469832700f2 0x3bc07880f901f6 0x23d40028015127a)) (q (w 0x27bc0df819d0502 0x29fa00ac91b01da 0x19f4346841d1732 0x4a439b873911a6) (w 0x26cc50b81a300b2 0x1ae40028467143e 0x67401b8609141a 0x4448d826b1452)))) (q (q (q (w 0x7414088f509d2 0x3b44f789cb037e 0x54297852d0a4e 0x3e0a00dc36913fe) (w 0x1ccc18b86c91686 0x14bc00d862d001e 0x130400884e90a4e 0xbbc35c8a29002a)) (q (w 0xdc00e828111ea 0x9ac0ce836913fe 0x3e07689ef037e 0x460c6805313bd) (w 0x561a18abd1965 0x9040ae8b810049 0x3fc07e8017012e 0x238c03f80611dae))) (q (q (w 0x3364469844703d6 0x4407682850066 0x27fc0ce800f1342 0x904016401786d2) (w 0x10ec1098cd911a6 0x13a45fb89df181a 0x1d2400b84c109ca 0x67400789a10022)) (q (w 0x741b489ff1396 0x3e1b489ff0942 0x127400740118946 0x6e02d800e802f) (w 0x3b4136826b150d 0x9b4135801713a6 0x7600784a301da 0x967db8a7b0161)))))) (q (q (q (q (q (w 0x2faa016c0010401 0x113c12582e300d2 0x1c541a3847e8063 0x20f441d80a31d02) (w 0x9e40b581271362 0x27a44e2842f005a 0x4509811313ae 0xbbc00b86e7001e)) (q (w 0x3b413680b5003a 0x229c2f281b0805b 0x24c1398b0b02b2 0x832019c4cf05de) (w 0x1bd407185e50cda 0x208c52a88610362 0xd5c2c682ef103e 0x24b427d842f07be))) (q (q (w 0x405a01bc4cf089e 0x295458986f50cda 0x1041d987f50fe6 0xcc73f80371a1e) (w 0xf1c3cc87a10062 0xd7c27d84ff1e32 0x133c1ef892d06ae 0x10bc0128415089e)) (q (w 0x2414177858d0706 0x7400b800f0f82 0xb4076826d016a 0x3c13b84148067) (w 0xcc3e0801d002e 0xb607680b5005a 0x5e00780170829 0x5b402080470175)))) (q (q (q (w 0x28dc68780bd09f6 0x133c01b80a1125a 0x24142178017089e 0x24401280ed04da) (w 0x6c00e800f0002 0x3b405a802d0f82 0x74252800e803b 0x1ac21383ae803b)) (q (w 0x4d427d8f19068a 0x1fd440f8a35146e 0x963ae8779089e 0x9414181e901b1) (w 0x1e2c73f810b10de 0x2f4177844f0496 0x7421640258186 0x21ac02287cc803b))) (q (q (w 0x72401882f91cc6 0x113c125878b02fa 0x130c05080c305de 0x46008801c805b) (w 0x28200ec4a30169 0x286c5128383004a 0x4431c800f0002 0x29413584cf120a)) (q (w 0xc600b80ed04da 0x13fc5898c1f0375 0xe0c012403389f6 0x3c0008a05140e) (w 0x133c48280110c72 0x96076826d04d6 0x1514781902d1dd5 0x207c2e886cd0bce))))) (q (q (q (q (w 0x2de440181c30fea 0x941ae8bc90506 0xc428e82ef0142 0x2414008800f01ba) (w 0x9b413584cf089e 0xb2012c01701da 0x286c51283830b22 0x4431c800f0002)) (q (w 0x29413584cf120a 0x70a016c0ed04da 0x140c0838295034e 0x3c64291847d068e) (w 0xbbc3e6810b09f6 0x241426780a1017a 0x113c12580250272 0x3b4136801704d6))) (q (q (w 0xadc3668cfc8063 0x1494213839f1806 0x284085837f0062 0x4e4482826b099e) (w 0x5c227824b004a 0xc641e80ed04da 0xc45d6827f1e31 0x9ac26780a10216)) (q (w 0x92c0128139120a 0x3b41368017089e 0x2222018c81f0fea 0x13e423e88111972) (w 0xe941d08525056e 0xde13584cf089e 0x140c1d781a90385 0x13fc78c8523068a)))) (q (q (q (w 0xc401b8bad09f6 0x1f343fa881f107a 0x1d1431c80451002 0xbbc01686af0022) (w 0x42c43580bd1cfe 0x241413584cf0142 0x113c12580250272 0x284c076826d002e)) (q (w 0x3fba016c00f0002 0x16446c48a37071a 0x1f3440f885d0706 0x21cc0a78045005a) (w 0xbbc050810b10d6 0x92c05280250272 0x113c48280110c72 0x3b4136826b099e))) (q (q (w 0x141c06b4025802e 0x1a5404d82ad02ea 0x176c2ad855702ce 0x29546038e3506aa) (w 0x1a7413582ef099e 0x1ad400880df01ba 0x6c1c180271332 0x9400b80ed04da)) (q (w 0x141c51a402d801e 0x113c508802d103e 0x9b400d8383004e 0x150a016c0ed002e) (w 0x3c008802d01ba 0x2174104402d825a 0x3a0427d84ff0bce 0xb41ae8b611006))))))))) (q (q (q (q (q (q (q (w 0xbbc00d8383004e 0x113c48280110c72 0x3b4136826b099e 0xc6c520401b802e) (w 0x207c2808027025a 0xaf428e80091436 0x44c78b01140a 0x53c0128011001e)) (q (w 0x30c05e844f05de 0x9b413584cf0142 0x2600b801b01da 0xe0c0968027123d) (w 0x3b413680170012 0x147415e89028013 0x240128011001e 0x53c0968911025a))) (q (q (w 0x9ac267801b05de 0x3b41368017089e 0x2600780ed003a 0x4a008c1330041) (w 0x3c00484a50f82 0x3c25180ed04da 0x191420f809c8013 0x108c01e400f8c86)) (q (w 0x232009c6430c8a 0x1dc70340178882 0x355200dc43b0a2e 0x6c0064021828a) (w 0x1d2480e400d8e92 0x2e004800a8037 0xa5c14981771f91 0x24143d9832b004b)))) (q (q (q (w 0x6dc590804306b6 0xc61c18358805b 0x68201bc009156d 0x2a1a01ec05f00e6) (w 0x3941a2404186ca 0xf7c27f84fb00ca 0x113c496802b0062 0x10bc2cc826b099e)) (q (w 0x11625283688057 0x66c28e80111891 0xda4086849704da 0xe0c01340478012) (w 0x11c4c789851332 0x125c136851d0336 0xda40228001021a 0xaa013c8510012))) (q (q (w 0xae4848913122a 0x71c107808709cd 0xabc01e806f0542 0x40ca81650232) (w 0x11e0048369021a 0x8c424b802b04d9 0x9c1b48001008e 0x1d7c0208045025a)) (q (w 0xae135826c804f 0x274c020c4a313bd 0x45a022c02706ca 0x240b940478012) (w 0x166004817e80a7 0x61202dc0090165 0x240ca40618012 0x19600481aa80c7))))) (q (q (q (q (w 0x532034c00902b5 0x240eb406b8012 0x1de004825480e7 0xe203cc00900f5) (w 0x240d740398012 0x1fe004816480f7 0xaba040c0090545 0x2402740838012)) (q (w 0x21600480c6809f 0x27fa004c0090199 0x124c4ff4087892e 0x114135826d092e) (w 0x128c514408b804e 0x21c05a408d93fa 0x272c2228bea810f 0x9b447a84db0942))) (q (q (w 0x2e404384a30926 0xa840b48065008e 0x13c041803d00de 0x158c0138063006e) (w 0x22c022812300fe 0x13e0138086807b 0x1644018c4450061 0x9b401384a3151e)) (q (w 0xf601e804f0926 0xf601e80270119 0x9c4fb800113fd 0x3412f4065807a) (w 0x9b42518a170b36 0x19401e80450926 0xd9401b8084801b 0x28540008a28808b)))) (q (q (q (w 0x2652006c03d001a 0x3401ec98b0946 0x124c027400d804e 0x1e3c0538e2080cb) (w 0xf1c12882e7059e 0x19c459c406f95ba 0x2944191817720de 0x16c02f408394e2)) (q (w 0x17e0138a8e80b7 0x3e2406d818700dd 0x204445781810faa 0x132c01f87db113a) (w 0xe0c09f85091e66 0x9d419180cb0c1a 0x1143658a17058e 0x277c50f82d3128a))) (q (q (w 0x24141b2826d0032 0x19438b800d0c72 0x13c251805f073a 0x21603289ee807f) (w 0x2aec63e82b108d5 0x1b2c2278a710106 0xb9c07280eb0196 0x1343ae408b85e6)) (q (w 0x4dc01d879102ee 0x1e9c3f9887b0372 0x1664013890500c6 0xee179800d0462) (w 0x11f41588c1f05d9 0x22c55d88170a12 0x287c482803b14e2 0x17c06586cb128a)))))) (q (q (q (q (q (w 0xfc0068231012a 0x277c032801905a6 0x21407280eb06ca 0x2efc123806e8077) (w 0x18545288a5517c6 0x3e0c00a87db0fba 0x8c404a83230d96 0x61c0dc80d2802b)) (q (w 0x1e9c3f9881110f6 0x9c4828063113a 0x100a026c00d0b32 0x10c0168c7d059a) (w 0x294438a8a710106 0xec7b48509009a 0x25400a82e705e6 0x251419182310196))) (q (q (w 0x277c50f82d3089e 0x24141b280850032 0xfc2cc8065004e 0x13a00ac05f001a) (w 0x5600a802d8946 0x33b201dc0271519 0x18c03c80470492 0x285c1c1803700fe)) (q (w 0x26841ce8005008a 0x21401d800d0c72 0x16016836513be 0x2b72016c5990061) (w 0x3e240bb82510a16 0x30f41498a41003e 0x294438a87e1030e 0x1e9c61b8aa914aa)))) (q (q (q (w 0x3a4135844f0f52 0x1bac01a401f8642 0x20245548a551102 0x20043e687d10faa) (w 0xb9c08a804300ae 0x5dc11883431f12 0x10c1d3822c8063 0x1f8452883491102)) (q (w 0x6b403380310fb6 0x8c4135844f036a 0x7c19080e90b32 0x6cc03380688063) (w 0x2b743b181770f2e 0x2aa452a805d030e 0x25446da87cd06fe 0xb8417380530492))) (q (q (w 0x18c29f83431f12 0xc842cc823104d6 0x24140068005003e 0x240984035828e) (w 0xa4c1be81750492 0x1f6c5288349187a 0xc40a3807b006a 0x18c29f80e90642)) (q (w 0x14ec002800d120a 0x1e40168a171236 0x28c450f800d000a 0x544ef80850076) (w 0x125c002c9a106ca 0x14013801c8013 0x9c01e40058012 0x1fda002c00b000a))))) (q (q (q (q (w 0x1446b4009892e 0x26004826c801b 0x283200ac49704d9 0x2c4ca401d800a) (w 0x263c5b08984804f 0xb60058005131a 0x9e01382890011 0x9a018c07302e1)) (q (w 0xac20a4035893a 0x1294013403b88f6 0x133c008802c807b 0x140401d803d082a) (w 0xd401380010012 0x462498009810e 0x9b2013c49b0011 0x2c12f40118022))) (q (q (w 0x9c4ef80110e2e 0x1401880468023 0x442518008804f 0x4615a89ee8013) (w 0x126c4ef84450005 0x4400e836913fe 0x2c52389cb132a 0x5c3b6801a8007)) (q (w 0x4f431187490422 0x8448d401b800a 0x27fc5188a170036 0x63400c800306d2) (w 0x66004801108f6 0x764040818b0151 0x88200dce6d0a36 0x3e305800f00aa)))) (q (q (q (w 0x16404081930b05 0xa641288012803b 0x1ac0ff813b0c3e 0x13e4007801b003a) (w 0xc8453b8a4106fa 0x1d403b891b01c2 0x1e84438807911a6 0x1d9447a902d0fca)) (q (w 0x1f3440f887d1fd6 0x8c26384d709b6 0x287c482802f0072 0x26545188a170d6e) (w 0x28a42ee8037089e 0x33fc008847b0056 0x291c4e5835d0032 0xc0c68259141a))) (q (q (w 0xe00580050012 0xa007c0090052 0x1b140014011802a 0x4c5e080068027) (w 0x4e001800f0946 0x205c2c4803316c1 0x2f2450a8c5f1022 0x133c00687c10092)) (q (w 0x11ec003826b089e 0x241400080130022 0x18406e84a30096 0x24001800f094a) (w 0x1b402d80268007 0x1e001810100e2 0x102007c33d0575 0x2812007c00f0936))))))) (q (q (q (q (w 0x33a42ca858f0002 0x28c2008c0050006 0x3e2c67940098012 0x1ea442e8d370366) (w 0x54407a87b70f9a 0x184430781430296 0x177429b817d1766 0x4600780030022)) (q (w 0x447e88eed1139 0x1774118844f0a6e 0x2902008c00f0006 0x207c26b802517ca) (w 0x176c28988030f9a 0x88c11583410cce 0xc84227859706ba 0x4e001800f01d2))) (q (q (w 0x1c0ae821d1d2d 0x1ce402886e10676 0x188c3fb87491c0e 0x3dbc41340078012) (w 0x30342938a411afa 0x234c009800709f2 0x84431180170252 0xc840748089142e)) (q (w 0xac4d98a0d143e 0x265425f89ef089e 0x1fdc0048749056a 0x14001800f00f2) (w 0x136402140079236 0x21f417987d50a9e 0x165c7c08109110e 0x3c00185dd0462)))) (q (q (q (w 0x4bc16b810e8027 0x35f408e81ff00fa 0xbcc17381150242 0x5603c8a1f05c2) (w 0x3c11880af0849 0x35f460640198006 0xf1c00c82e1002a 0x3a400f80130846)) (q (w 0x131c26b84c10642 0x4450b844f005e 0x1e450f8a0d1366 0x246c0028003001e) (w 0xac2ee889111a6 0x3c4f78a0d06ba 0x1c51480050006 0xad400487f7132a))) (q (q (w 0x1cd2003c00b097e 0x1d2400b86671ca6 0x1f7435b82110c46 0x1b242ed8a171452) (w 0x200c261802f180e 0x23d417a84db16f2 0x27bc015844f000e 0x283425f835d056a)) (q (w 0xc00787f70012 0x130c4844005800a 0x2d4267812d001a 0x34d4076802b04da) (w 0x46e18003001e 0x128c0024001800a 0x2 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h58 h59 h64 h76 h79 h108 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752600 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1130 21),Z4139,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u37 Z1969 37),Z2798⟩,⟨⟨Z290,Z3829,Z290,Z290⟩,Z1336,(R (R Z2193 u44 44) u59 59),(R u121 Z2933 121)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z3964 u79 79),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,Z1533,Z2388,Z3194⟩,⟨⟨Z954,Z4049,Z954,Z954⟩,Z1771,Z2645,Z3403⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1171 85),(R Z4157 u60 60),(R u85 Z1171 85),(R u85 Z1171 85)⟩,Z2016,Z2832⟩,⟨⟨Z406,Z3875,Z406,Z406⟩,Z1379,(R u108 (R u76 Z2267 76) 108),(R u121 Z2976 121)⟩,⟨⟨(R Z723 u80 80),Z3982,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u32 Z1559 32),(R u16 Z2439 16),(R Z3237 u59 59)⟩,⟨⟨Z988,Z4084,Z988,Z988⟩,Z1821,Z2677,Z3501⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1224,Z2051,Z2872⟩,⟨⟨Z478,Z3901,Z478,Z478⟩,Z1435,Z2329,(R u108 Z3094 108)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4011 u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u32 (R u16 Z1620 16) 32),Z2547,Z3292⟩,⟨⟨Z1031,Z4105,Z1031,Z1031⟩,(R u37 Z1873 37),Z2694,Z3564⟩⟩,⟨⟨⟨Z139,Z3789,Z139,Z139⟩,Z1282,(R u121 Z2106 121),Z2906⟩,⟨⟨Z512,Z3945,Z512,Z512⟩,Z1500,Z2359,(R u121 Z3144 121)⟩,⟨⟨Z922,Z4030,Z922,Z922⟩,Z1728,Z2593,Z3322⟩,⟨⟨(R u21 Z1077 21),Z4122,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u37 Z1910 37),Z2766,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1142 21),Z4143,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u37 Z1974 37),Z2804⟩,⟨⟨(R Z322 u5 5),Z3833,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1340,(R u108 Z2205 108),(R u121 Z2937 121)⟩,⟨⟨(R Z642 u5 5),(R Z3969 u79 79),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1545,Z2394,Z3204⟩,⟨⟨Z962,Z4055,Z962,Z962⟩,Z1782,Z2650,Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1191 32),(R Z4162 u60 60),(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2023,Z2840⟩,⟨⟨Z429,Z3879,Z429,Z429⟩,Z1389,Z2276,(R u121 Z2980 121)⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z3992,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,(R u32 Z1563 32),(R u108 Z2466 108),Z3245⟩,⟨⟨Z1005,Z4088,Z1005,Z1005⟩,Z1830,Z2681,Z3509⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3769,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,Z2058,(R Z2884 u64 64)⟩,⟨⟨(R u76 Z486 76),Z3907,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u21 Z1449 21),Z2336,Z3105⟩,⟨⟨Z894,Z4016,Z894,Z894⟩,(R u37 (R u1 Z1677 1) 37),Z2560,Z3298⟩,⟨⟨Z1040,Z4110,Z1040,Z1040⟩,(R u101 Z1889 101),Z2699,Z3570⟩⟩,⟨⟨⟨Z160,Z3811,Z160,Z160⟩,Z1296,Z2135,Z2910⟩,⟨⟨Z531,Z3951,Z531,Z531⟩,Z1507,Z2370,Z3166⟩,⟨⟨Z926,Z4034,Z926,Z926⟩,Z1735,(R Z2615 u59 59),Z3328⟩,⟨⟨(R u21 Z1083 21),Z4126,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1933 101),Z2771,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1157 85),Z4147,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u101 Z1987 101),Z2813⟩,⟨⟨(R u16 Z358 16),Z3854,(R u16 Z358 16),(R u16 Z358 16)⟩,(R (R Z1363 u28 28) u59 59),(R u108 Z2255 108),(R u121 Z2941 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R Z3973 u79 79),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R Z1549 u96 96),Z2401,Z3208⟩,⟨⟨Z970,Z4059,Z970,Z970⟩,Z1799,Z2657,Z3470⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z1200 32),(R Z4166 u60 60),(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2029,Z2851⟩,⟨⟨(R u65 Z446 65),Z3883,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1393,(R u37 Z2290 37),(R u121 Z3027 121)⟩,⟨⟨(R u16 Z792 16),Z3998,(R u16 Z792 16),(R u16 Z792 16)⟩,Z1571,(R u108 Z2478 108),Z3257⟩,⟨⟨(R Z1013 u28 28),Z4096,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R Z1842 u44 44),Z2686,Z3515⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3776,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1248 57),(R u57 Z2070 57),Z2888⟩,⟨⟨(R u76 Z496 76),Z3911,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u85 Z1475 85),Z2342,(R u57 Z3117 57)⟩,⟨⟨Z899,Z4021,Z899,Z899⟩,(R u101 (R u65 Z1703 65) 101),(R Z2566 u58 58),Z3307⟩,⟨⟨(R u85 Z1060 85),Z4114,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37),Z3577⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3820,(R u76 Z178 76),(R u76 Z178 76)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2143 u44 44) u58 58),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z546 76),Z3955,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u32 Z1514 32),Z2375,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z932,Z4040,Z932,Z932⟩,Z1755,Z2626,Z3337⟩,⟨⟨(R u85 Z1105 85),Z4131,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u101 Z1938 101),Z2790,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3713,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1167 85),Z4152,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u101 Z1997 101),Z2824⟩,⟨⟨Z402,Z3870,Z402,Z402⟩,(R Z1367 u59 59),(R u108 Z2261 108),(R u121 Z2945 121)⟩,⟨⟨(R Z718 u80 80),(R Z3977 u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,(R u32 Z1554 32),(R Z2430 u79 79),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z980,Z4064,Z980,Z980⟩,Z1811,Z2666,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1215,Z2043,Z2859⟩,⟨⟨Z459,Z3896,Z459,Z459⟩,(R u76 Z1428 76),(R u101 Z2311 101),(R u121 Z3038 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4004,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1597,Z2511,Z3261⟩,⟨⟨Z1018,Z4100,Z1018,Z1018⟩,(R u108 Z1846 108),Z2690,Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3783,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1271 121),(R u57 Z2083 57),Z2897⟩,⟨⟨(R u76 Z501 76),(R Z3940 u79 79),(R u76 Z501 76),(R u76 Z501 76)⟩,(R u85 Z1488 85),Z2347,(R u121 Z3132 121)⟩,⟨⟨Z906,Z4025,Z906,Z906⟩,Z1724,Z2589,Z3317⟩,⟨⟨(R u85 Z1066 85),Z4118,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1905,(R u101 (R u85 Z2746 85) 101),Z3613⟩⟩,⟨⟨⟨Z284,Z3825,Z284,Z284⟩,Z1325,(R u108 Z2156 108),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z3960,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,Z1518,Z2382,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z943,Z4044,Z943,Z943⟩,Z1760,Z2641,Z3352⟩,⟨⟨(R u85 Z1109 85),Z4135,(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z1958,Z2794,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1131 21),Z4140,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u37 Z1970 37),Z2799⟩,⟨⟨Z291,Z3830,Z291,Z291⟩,Z1337,(R (R Z2194 u44 44) u59 59),(R u121 Z2934 121)⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z3965 u79 79),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,Z1536,Z2389,Z3199⟩,⟨⟨Z956,Z4052,Z956,Z956⟩,Z1773,Z2646,Z3412⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1182,Z4158,Z1182,Z1182⟩,Z2017,Z2837⟩,⟨⟨(R u1 Z408 1),Z3876,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1381,(R u108 (R u76 Z2268 76) 108),(R u121 Z2977 121)⟩,⟨⟨(R u16 Z731 16),Z3984,(R u16 Z731 16),(R u16 Z731 16)⟩,(R u32 Z1560 32),(R u16 Z2444 16),Z3239⟩,⟨⟨Z989,Z4085,Z989,Z989⟩,Z1822,Z2678,Z3505⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1227,Z2052,(R Z2880 u64 64)⟩,⟨⟨Z479,Z3902,Z479,Z479⟩,(R u76 Z1436 76),Z2330,(R u108 Z3095 108)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4012 u60 60),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2548,Z3293⟩,⟨⟨Z1036,Z4106,Z1036,Z1036⟩,(R u37 Z1875 37),Z2696,Z3566⟩⟩,⟨⟨⟨Z141,Z3791,Z141,Z141⟩,Z1288,(R u121 Z2109 121),Z2907⟩,⟨⟨Z525,Z3948,Z525,Z525⟩,(R u32 Z1501 32),Z2365,(R u121 Z3150 121)⟩,⟨⟨Z923,(R Z4031 u60 60),Z923,Z923⟩,Z1729,Z2594,Z3323⟩,⟨⟨(R u21 Z1078 21),Z4123,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u37 Z1911 37),Z2767,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1144 21),Z4144,(R u21 Z1144 21),(R u21 Z1144 21)⟩,Z1983,Z2806⟩,⟨⟨Z333,Z3835,Z333,Z333⟩,Z1341,Z2214,(R u121 Z2938 121)⟩,⟨⟨Z650,(R Z3970 u79 79),Z650,Z650⟩,Z1546,Z2395,Z3205⟩,⟨⟨Z967,Z4056,Z967,Z967⟩,Z1785,Z2651,Z3441⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u32 Z1193 32),Z4163,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2024,Z2841⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1390,(R u37 Z2278 37),(R u121 Z2981 121)⟩,⟨⟨(R u16 Z786 16),Z3994,(R u16 Z786 16),(R u16 Z786 16)⟩,Z1565,(R u108 Z2467 108),Z3246⟩,⟨⟨(R Z1010 u28 28),Z4090,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1831,Z2682,Z3510⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1239 57),Z2062,(R Z2885 u64 64)⟩,⟨⟨(R u76 Z488 76),Z3908,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u21 Z1456 21),Z2339,(R u57 Z3106 57)⟩,⟨⟨Z896,Z4017,Z896,Z896⟩,(R u37 (R u1 Z1678 1) 37),(R Z2562 u58 58),Z3301⟩,⟨⟨Z1041,(R Z4111 u60 60),Z1041,Z1041⟩,(R u101 Z1890 101),(R u37 (R u21 Z2710 21) 37),Z3572⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3813,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1305,(R (R Z2138 u44 44) u58 58),Z2911⟩,⟨⟨Z532,Z3952,Z532,Z532⟩,(R u32 Z1511 32),Z2371,Z3167⟩,⟨⟨Z927,Z4037,Z927,Z927⟩,Z1750,(R Z2616 u59 59),Z3331⟩,⟨⟨(R u21 Z1085 21),Z4128,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1934 101),Z2776,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1158 85),Z4148,(R u85 Z1158 85),(R u85 Z1158 85)⟩,(R u101 Z1988 101),Z2814⟩,⟨⟨Z391,Z3861,Z391,Z391⟩,(R (R Z1364 u28 28) u59 59),(R u108 (R u76 Z2256 76) 108),(R u121 Z2942 121)⟩,⟨⟨Z671,(R Z3974 u79 79),Z671,Z671⟩,(R Z1550 u96 96),Z2406,Z3209⟩,⟨⟨Z971,Z4061,Z971,Z971⟩,Z1801,Z2659,Z3473⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3749,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1201,Z4167,Z1201,Z1201⟩,Z2030,Z2852⟩,⟨⟨(R u65 Z447 65),Z3884,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1422,Z2299,(R u121 Z3028 121)⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z3999,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,Z1572,(R Z2485 u80 80),Z3258⟩,⟨⟨(R Z1014 u28 28),(R Z4097 u60 60),(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R Z1843 u44 44),Z2687,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3778,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1251 57),(R u57 Z2074 57),Z2889⟩,⟨⟨(R u76 Z497 76),(R Z3915 u60 60),(R u76 Z497 76),(R u76 Z497 76)⟩,(R u85 Z1481 85),Z2343,(R u57 Z3118 57)⟩,⟨⟨Z901,Z4022,Z901,Z901⟩,(R u101 (R u65 Z1704 65) 101),(R Z2567 u58 58),(R Z3312 u96 96)⟩,⟨⟨(R u85 Z1061 85),Z4115,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u101 Z1896 101),(R u101 (R u85 Z2736 85) 101),Z3578⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3821,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1313 u58 58),(R u108 Z2144 108),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z548 76),Z3957,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u32 Z1515 32),Z2376,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z934,Z4041,Z934,Z934⟩,Z1757,Z2630,Z3339⟩,⟨⟨(R u85 Z1106 85),Z4132,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1939 101),Z2791,Z3652⟩⟩⟩,⟨⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨(R u85 Z1168 85),Z4153,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u101 Z1998 101),Z2826⟩,⟨⟨(R Z403 u80 80),Z3871,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1368,(R u108 (R u76 Z2262 76) 108),(R u121 Z2973 121)⟩,⟨⟨(R Z719 u80 80),(R (R Z3978 u60 60) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u32 Z1556 32),(R Z2431 u79 79),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z982,Z4080,Z982,Z982⟩,Z1813,Z2674,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1218,Z2045,Z2862⟩,⟨⟨Z466,(R Z3897 u79 79),Z466,Z466⟩,Z1429,(R u101 Z2313 101),(R u121 Z3040 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4007,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R Z1600 u79 79) u96 96),(R u121 Z2516 121),Z3262⟩,⟨⟨Z1019,Z4102,Z1019,Z1019⟩,(R u108 Z1853 108),Z2691,Z3525⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3784,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1274 121),(R u121 Z2096 121),Z2900⟩,⟨⟨Z502,Z3942,Z502,Z502⟩,(R u85 Z1490 85),Z2348,(R u121 Z3137 121)⟩,⟨⟨Z908,Z4026,Z908,Z908⟩,Z1725,Z2590,Z3318⟩,⟨⟨(R u85 Z1069 85),Z4119,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 Z1906 37),Z2753,Z3614⟩⟩,⟨⟨⟨Z285,Z3826,Z285,Z285⟩,Z1328,Z2170,(R u121 Z2930 121)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z3961 u79 79),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,Z1519,Z2383,Z3186⟩,⟨⟨Z944,Z4046,Z944,Z944⟩,Z1762,Z2642,Z3353⟩,⟨⟨(R u85 Z1111 85),Z4136,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u37 Z1959 37),Z2795,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3666,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1133 21),Z4141,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u37 Z1971 37),Z2802⟩,⟨⟨Z293,Z3831,Z293,Z293⟩,Z1338,(R (R Z2195 u44 44) u59 59),(R u121 Z2935 121)⟩,⟨⟨(R Z639 u5 5),(R Z3967 u79 79),(R Z639 u5 5),(R Z639 u5 5)⟩,Z1543,Z2390,Z3201⟩,⟨⟨Z957,Z4053,Z957,Z957⟩,Z1774,Z2647,Z3415⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1187 32),Z4160,(R u32 Z1187 32),(R u32 Z1187 32)⟩,Z2019,Z2838⟩,⟨⟨(R u1 Z411 1),Z3877,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1384,(R u108 (R u76 Z2269 76) 108),(R u121 Z2978 121)⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z3986,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,(R u32 Z1561 32),(R (R Z2456 u44 44) u64 64),Z3241⟩,⟨⟨Z990,Z4086,Z990,Z990⟩,Z1824,Z2679,Z3506⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1230 u96 96),Z2054,(R Z2881 u64 64)⟩,⟨⟨(R Z480 u12 12),Z3905,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u76 Z1440 76),Z2332,(R u108 Z3097 108)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4013,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u37 (R u1 Z1666 1) 37),Z2554,Z3295⟩,⟨⟨Z1037,Z4107,Z1037,Z1037⟩,(R u37 Z1879 37),Z2697,Z3568⟩⟩,⟨⟨⟨Z151,Z3792,Z151,Z151⟩,Z1293,Z2112,Z2908⟩,⟨⟨Z528,Z3949,Z528,Z528⟩,(R u32 Z1503 32),Z2368,Z3155⟩,⟨⟨Z924,Z4032,Z924,Z924⟩,Z1732,Z2601,Z3325⟩,⟨⟨(R u21 Z1080 21),Z4124,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u37 Z1913 37),Z2768,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1154,(R Z4145 u60 60),Z1154,Z1154⟩,(R u101 Z1985 101),Z2811⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3840,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1353,Z2222,(R u121 Z2939 121)⟩,⟨⟨Z651,(R Z3971 u79 79),Z651,Z651⟩,(R Z1547 u96 96),Z2399,Z3206⟩,⟨⟨Z968,Z4057,Z968,Z968⟩,Z1788,Z2653,Z3447⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1195,Z4164,Z1195,Z1195⟩,Z2025,Z2849⟩,⟨⟨(R u65 Z441 65),Z3881,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1391,(R u37 Z2284 37),(R u121 Z2982 121)⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z3995,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,Z1566,(R u108 Z2472 108),Z3247⟩,⟨⟨(R Z1011 u28 28),Z4093,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R Z1839 u44 44),Z2683,Z3512⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1242 57),Z2063,Z2886⟩,⟨⟨Z491,Z3909,Z491,Z491⟩,(R u21 Z1462 21),Z2340,(R u57 Z3111 57)⟩,⟨⟨Z897,Z4018,Z897,Z897⟩,(R u101 (R u65 Z1692 65) 101),(R Z2563 u58 58),Z3302⟩,⟨⟨(R u21 Z1044 21),Z4112,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 Z1891 101),(R u37 (R u21 Z2716 21) 37),Z3574⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3816,(R u76 Z172 76),(R u76 Z172 76)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2140 u44 44) u58 58),(R u57 Z2923 57)⟩,⟨⟨(R Z533 u12 12),Z3953,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u32 Z1512 32),Z2372,Z3168⟩,⟨⟨Z929,Z4038,Z929,Z929⟩,Z1752,(R Z2618 u59 59),Z3333⟩,⟨⟨(R u85 Z1103 85),Z4129,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 Z1936 101),Z2777,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1159 85),Z4150,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 Z1995 101),Z2815⟩,⟨⟨(R Z400 u80 80),Z3866,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1365 u28 28) u59 59),(R u108 (R u76 Z2258 76) 108),(R u121 Z2943 121)⟩,⟨⟨Z677,(R Z3975 u79 79),Z677,Z677⟩,(R Z1552 u96 96),Z2411,Z3210⟩,⟨⟨Z972,(R Z4062 u60 60),Z972,Z972⟩,Z1808,Z2660,Z3475⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3752,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1202 32),Z2034,Z2855⟩,⟨⟨(R u65 Z450 65),Z3885,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u76 Z1423 76),(R u101 Z2304 101),(R u121 Z3029 121)⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z4000,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,Z1573,Z2488,Z3259⟩,⟨⟨(R Z1015 u28 28),(R Z4098 u60 60),(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R Z1844 u44 44),Z2688,Z3519⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3780,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1265 121),(R u57 Z2076 57),Z2894⟩,⟨⟨(R u76 Z498 76),Z3916,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u85 Z1482 85),Z2345,(R u57 Z3124 57)⟩,⟨⟨Z903,Z4023,Z903,Z903⟩,Z1712,Z2580,(R Z3314 u96 96)⟩,⟨⟨(R u85 Z1062 85),Z4116,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 Z1898 101),(R u101 (R u85 Z2742 85) 101),Z3579⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3823,(R u76 Z184 76),(R u76 Z184 76)⟩,(R (R Z1314 u28 28) u58 58),Z2152,(R u57 Z2927 57)⟩,⟨⟨Z554,(R Z3958 u60 60),Z554,Z554⟩,(R u32 Z1516 32),Z2377,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z936,Z4042,Z936,Z936⟩,Z1758,Z2636,Z3341⟩,⟨⟨(R u85 Z1107 85),Z4133,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1941 101),Z2792,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1169 85),Z4154,(R u85 Z1169 85),(R u85 Z1169 85)⟩,(R u101 Z2000 101),Z2829⟩,⟨⟨(R Z404 u80 80),Z3873,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1372,(R u108 (R u76 Z2265 76) 108),(R u121 Z2974 121)⟩,⟨⟨(R Z720 u80 80),(R Z3979 u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u32 Z1557 32),(R Z2433 u79 79),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z983,Z4081,Z983,Z983⟩,Z1818,Z2675,Z3496⟩⟩,⟨⟨⟨Z87,Z3759,Z87,Z87⟩,Z1220,Z2046,Z2863⟩,⟨⟨Z469,Z3899,Z469,Z469⟩,(R u76 Z1430 76),(R u101 Z2320 101),(R u121 Z3041 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4008,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R (R Z1603 u79 79) u96 96),Z2537,Z3263⟩,⟨⟨Z1020,Z4103,Z1020,Z1020⟩,(R u108 Z1855 108),Z2692,Z3540⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3786,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1277 121),(R u121 Z2100 121),Z2901⟩,⟨⟨Z504,Z3943,Z504,Z504⟩,(R u85 Z1493 85),Z2353,(R u121 Z3138 121)⟩,⟨⟨Z920,Z4027,Z920,Z920⟩,Z1726,Z2591,Z3319⟩,⟨⟨(R u85 (R Z1075 u69 69) 85),Z4120,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u37 Z1907 37),Z2764,Z3615⟩⟩,⟨⟨⟨Z287,Z3827,Z287,Z287⟩,Z1331,Z2188,(R u121 Z2931 121)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z3962 u79 79),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,Z1520,Z2385,Z3187⟩,⟨⟨Z945,(R Z4047 u60 60),Z945,Z945⟩,Z1765,Z2643,Z3359⟩,⟨⟨(R u85 Z1112 85),Z4137,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u37 Z1960 37),Z2796,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1140 21),Z4142,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u37 Z1972 37),Z2803⟩,⟨⟨(R Z298 u69 69),Z3832,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1339,(R u108 Z2201 108),(R u121 Z2936 121)⟩,⟨⟨(R Z640 u5 5),(R Z3968 u79 79),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1544,Z2392,Z3202⟩,⟨⟨Z959,Z4054,Z959,Z959⟩,Z1775,Z2648,Z3424⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1189,Z4161,Z1189,Z1189⟩,Z2022,Z2839⟩,⟨⟨(R u1 Z417 1),Z3878,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1388,(R u108 Z2270 108),(R u121 Z2979 121)⟩,⟨⟨(R u16 Z781 16),Z3991,(R u16 Z781 16),(R u16 Z781 16)⟩,(R u32 Z1562 32),(R u108 Z2462 108),Z3242⟩,⟨⟨Z992,Z4087,Z992,Z992⟩,Z1825,Z2680,Z3508⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1232 u96 96),Z2057,Z2882⟩,⟨⟨(R Z481 u12 12),Z3906,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1447,Z2335,Z3100⟩,⟨⟨Z883,Z4014,Z883,Z883⟩,(R u37 (R u1 Z1672 1) 37),Z2557,Z3296⟩,⟨⟨Z1039,Z4108,Z1039,Z1039⟩,(R u37 (R Z1888 u5 5) 37),Z2698,Z3569⟩⟩,⟨⟨⟨Z157,Z3810,Z157,Z157⟩,Z1294,Z2117,Z2909⟩,⟨⟨Z530,Z3950,Z530,Z530⟩,(R u32 Z1504 32),Z2369,Z3158⟩,⟨⟨Z925,Z4033,Z925,Z925⟩,Z1734,Z2613,Z3327⟩,⟨⟨(R u21 Z1081 21),Z4125,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1932 101),Z2770,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1156 85),Z4146,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u101 Z1986 101),Z2812⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3841,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1358,(R u108 (R u76 Z2253 76) 108),(R u121 Z2940 121)⟩,⟨⟨Z654,(R Z3972 u79 79),Z654,Z654⟩,(R Z1548 u96 96),Z2400,Z3207⟩,⟨⟨Z969,Z4058,Z969,Z969⟩,Z1797,Z2654,Z3449⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3742,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1197 32),(R Z4165 u60 60),(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2028,Z2850⟩,⟨⟨(R u65 Z443 65),Z3882,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1392,(R u37 Z2287 37),(R u121 Z3026 121)⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z3996,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,Z1569,(R u108 Z2473 108),Z3252⟩,⟨⟨Z1012,Z4095,Z1012,Z1012⟩,(R Z1840 u44 44),Z2684,Z3514⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3775,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1245 57),(R u57 Z2067 57),Z2887⟩,⟨⟨Z495,Z3910,Z495,Z495⟩,Z1470,Z2341,(R u57 Z3112 57)⟩,⟨⟨Z898,Z4020,Z898,Z898⟩,(R u101 (R u65 Z1698 65) 101),(R Z2565 u58 58),Z3304⟩,⟨⟨(R u21 (R Z1059 u5 5) 21),Z4113,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37),Z3575⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3817,(R u76 Z175 76),(R u76 Z175 76)⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z541 76),Z3954,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u32 Z1513 32),Z2373,Z3178⟩,⟨⟨Z930,Z4039,Z930,Z930⟩,Z1754,(R Z2619 u59 59),Z3335⟩,⟨⟨(R u85 Z1104 85),(R Z4130 u60 60),(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1937 101),Z2778,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1166 85),(R Z4151 u60 60),(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u101 Z1996 101),Z2823⟩,⟨⟨(R Z401 u80 80),Z3868,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1366 u28 28) u59 59),(R u108 (R u76 Z2259 76) 108),(R u121 Z2944 121)⟩,⟨⟨(R u16 Z687 16),(R Z3976 u79 79),(R u16 Z687 16),(R u16 Z687 16)⟩,Z1553,Z2416,Z3211⟩,⟨⟨Z979,Z4063,Z979,Z979⟩,Z1810,Z2663,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1214,Z2035,Z2856⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,Z1424,(R u101 Z2307 101),(R u121 Z3036 121)⟩,⟨⟨(R u16 (R Z799 u12 12) 16),Z4002,(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,Z1592,(R u57 Z2490 57),Z3260⟩,⟨⟨Z1016,Z4099,Z1016,Z1016⟩,Z1845,Z2689,Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3782,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1268 121),(R u57 Z2080 57),Z2896⟩,⟨⟨(R u76 Z499 76),Z3917,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u85 Z1487 85),Z2346,Z3129⟩,⟨⟨Z904,Z4024,Z904,Z904⟩,Z1723,Z2588,(R Z3316 u96 96)⟩,⟨⟨(R u85 Z1065 85),Z4117,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2745 85) 101),Z3591⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3824,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1319,(R u108 Z2154 108),(R u57 Z2928 57)⟩,⟨⟨(R Z564 u79 79),Z3959,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1517,Z2380,(R Z3183 u58 58)⟩,⟨⟨Z941,Z4043,Z941,Z941⟩,Z1759,Z2639,Z3351⟩,⟨⟨(R u85 Z1108 85),Z4134,(R u85 Z1108 85),(R u85 Z1108 85)⟩,Z1957,Z2793,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1170 85),(R Z4156 u60 60),(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z2011,Z2830⟩,⟨⟨(R Z405 u80 80),Z3874,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1375,(R u108 Z2266 108),(R u121 Z2975 121)⟩,⟨⟨(R Z721 u80 80),(R Z3980 u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u32 Z1558 32),Z2435,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z985,Z4082,Z985,Z985⟩,Z1819,Z2676,Z3500⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,Z1221,Z2049,Z2871⟩,⟨⟨Z477,Z3900,Z477,Z477⟩,(R u76 Z1434 76),Z2325,(R u108 Z3090 108)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4010,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u32 (R u16 Z1609 16) 32),Z2541,Z3291⟩,⟨⟨Z1025,Z4104,Z1025,Z1025⟩,(R u108 Z1859 108),Z2693,Z3563⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3787,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1280 121),(R u121 Z2102 121),Z2903⟩,⟨⟨Z505,Z3944,Z505,Z505⟩,Z1496,Z2358,(R u121 Z3143 121)⟩,⟨⟨Z921,Z4028,Z921,Z921⟩,Z1727,Z2592,Z3321⟩,⟨⟨Z1076,(R Z4121 u60 60),Z1076,Z1076⟩,(R u37 Z1908 37),Z2765,Z3616⟩⟩,⟨⟨⟨Z288,Z3828,Z288,Z288⟩,Z1335,(R (R Z2191 u44 44) u59 59),(R u121 Z2932 121)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z3963 u79 79),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,Z1532,Z2387,Z3193⟩,⟨⟨Z946,Z4048,Z946,Z946⟩,Z1770,Z2644,Z3385⟩,⟨⟨Z1129,(R Z4138 u60 60),Z1129,Z1129⟩,(R u37 Z1961 37),Z2797,Z3661⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
