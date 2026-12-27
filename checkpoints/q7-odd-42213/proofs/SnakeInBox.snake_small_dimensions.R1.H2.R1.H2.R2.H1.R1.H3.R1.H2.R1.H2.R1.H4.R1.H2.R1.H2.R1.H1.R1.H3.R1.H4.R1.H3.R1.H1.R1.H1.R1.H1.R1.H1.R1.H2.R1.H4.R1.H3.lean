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
private def s2751606 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125355600674856) (lf 57349) (lf 57349)) (lf 1053944579064430754) (lf 16040714439) (lf 8855513644349823500462)) (node (node (lf 95117487743109) (lf 138552827412566) (lf 95117487743109) (lf 95117487743109)) (lf 33538661720085) (lf 1117015867253227720) (lf 9335178535360133824700)) (node (lf 1237129) (lf 139100905971885) (lf 1008928926708973774) (lf 3326257)) (node (lf 125905424130181) (lf 12027736550504854511622) (lf 128108608659657) (lf 123155772080156))) (node (node (node (lf 1089541) (lf 116560447045686) (lf 1089541) (lf 1089541)) (lf 8707709976289488437388) (lf 101553901350691461298487312) (lf 9445818463007429755056)) (node (node (lf 1812111379) (lf 15435915366) (lf 1812111379) (lf 1812111379)) (lf 4161200166) (lf 53332555767837) (lf 9408965512754617893054)) (node (lf 6241361941) (lf 34638576148511) (lf 59380608049188) (lf 3260747)) (node (lf 88858040197222780681601030) (lf 13490512069) (lf 1941739) (lf 14362001438))) (node (node (node (lf 2617319431) (lf 1597547) (lf 2617319431) (lf 2617319431)) (lf 11745419407) (lf 696339) (lf 16443547861)) (node (lf 14295408787) (lf 12416622761) (lf 123709890863261) (lf 3318163)) (node (lf 253981) (lf 1614019) (lf 57181517430822) (lf 3162479)) (node (lf 26940786663461) (lf 1679437) (lf 132507057823949) (lf 1597475))) (node (node (node (lf 40133315338245) (lf 123159530176596) (lf 40133315338245) (lf 40133315338245)) (lf 7583703057) (lf 15101255893) (lf 16846119099)) (node (lf 30238650327047) (lf 33539064504349) (lf 69825498701855) (lf 3326241)) (node (lf 1859747) (lf 125908377247941) (lf 62129454243913) (lf 116557896908816)) (node (lf 6789194545579406164104) (lf 15906480269) (lf 69826572574767) (lf 1925283)))) (node (node (node (node (lf 286727) (lf 139649252048936) (lf 286727) (lf 286727)) (lf 7315267629) (lf 16040714383) (lf 62129856946225)) (node (node (lf 112711552966797) (lf 15033262176) (lf 112711552966797) (lf 112711552966797)) (lf 32988905898004) (lf 6376087579) (lf 8523726942)) (node (lf 1515657) (lf 1135011022429913260) (lf 6510338129) (lf 3350935)) (node (lf 6641602578041397330052) (lf 127008023109831) (lf 128108608430249) (lf 131951865233436))) (node (node (node (lf 2483200005) (lf 126456051843126) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 132505178595473) (lf 2007219)) (node (node (lf 801725406134829203) (lf 139653412798566) (lf 801725406134829203) (lf 801725406134829203)) (lf 101717107859607) (lf 51132995575837) (lf 141304224751841)) (node (lf 846763051944411276) (lf 69823216672815) (lf 128108474179749) (lf 3211601)) (node (lf 96218610196615) (lf 13490495625) (lf 1941613) (lf 876574))) (node (node (node (lf 4765048839) (lf 17047249022) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 6241820741) (lf 17114783975)) (node (lf 12147990677) (lf 34088887476250) (lf 139103053717661) (lf 3211529)) (node (lf 794655) (lf 46734412161093) (lf 9076870068535266394310) (lf 3309935)) (node (lf 57727649128485) (lf 6241755205) (lf 132507057627309) (lf 14227767331))) (node (node (node (lf 9740205138888510980100) (lf 15772319828) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 132503030849681) (lf 16711950551) (lf 8389492828)) (node (lf 10256632915856606773254) (lf 8389107765) (lf 69825364418639) (lf 3309861)) (node (lf 29139809902597) (lf 7822338331541218279556) (lf 57731273269289) (lf 126453501706256)) (node (lf 8560118009301034123400) (lf 6376005711) (lf 110621361578709332567638062) (lf 16644333688)))) (node (node (node (node (lf 1335429) (lf 116560312827956) (lf 1335429) (lf 1335429)) (lf 11879686309) (lf 62128917192783) (lf 508967238281003056)) (node (node (lf 113261375774854) (lf 138553498501216) (lf 113261375774854) (lf 113261375774854)) (lf 6936804533563976614036) (lf 14967070875) (lf 141304358887647)) (node (lf 120407060603027) (lf 4228341791) (lf 17248821469) (lf 3342661)) (node (lf 30239724216359) (lf 1646665) (lf 132506789159081) (lf 286750))) (node (node (node (lf 11074117765) (lf 138550679928886) (lf 11074117765) (lf 11074117765)) (lf 4228243471) (lf 123709085556881) (lf 2056419)) (node (node (lf 29139004465157) (lf 136355548954736) (lf 29139004465157) (lf 29139004465157)) (lf 9076653869361651925158) (lf 105181121517887267174711324) (lf 1157563659344281824)) (node (lf 8117414155484147122316) (lf 140200551833775) (lf 8707908163813707907236) (lf 3342685)) (node (lf 127004935774343) (lf 1695949) (lf 68727060930637) (lf 16912449566))) (node (node (node (lf 10134610055) (lf 125357748158536) (lf 10134610055) (lf 10134610055)) (lf 3288719377) (lf 1098999269653250196) (lf 16577781943)) (node (lf 14295670933) (lf 16845873339) (lf 9298167940976408625308) (lf 3326229)) (node (lf 794641) (lf 55530236715013) (lf 9076870068535266164902) (lf 3219847)) (node (lf 468400752277356552) (lf 14027432133) (lf 8855504637150434525356) (lf 15033172003))) (node (node (node (lf 9731907717) (lf 139652204838996) (lf 9731907717) (lf 9731907717)) (lf 132503030800529) (lf 15101239497) (lf 141304224768189)) (node (lf 12282159239) (lf 68723570810925) (lf 105785658228184424664121374) (lf 3309863)) (node (lf 55528894275589) (lf 47834058006599) (lf 66527500738633) (lf 10940022812)) (node (lf 385059) (lf 7449862223) (lf 132507192058031) (lf 17046986878)))) (node (node (node (node (lf 1597575) (lf 131953475846196) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 62127843385361) (lf 9445818464107210014896)) (node (node (lf 936845489248256140) (lf 131956697071716) (lf 936845489248256140) (lf 936845489248256140)) (lf 9002857884217955877012) (lf 68725987057755) (lf 9445881521099734106302)) (node (lf 1286173) (lf 8523341879) (lf 8634112179769926238370) (lf 3342663)) (node (lf 56628540153895) (lf 468414498119122952) (lf 9150666052579047833768) (lf 12214255646))) (node (node (node (lf 13221798021) (lf 14362894422) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 132506252353681) (lf 16712114357)) (node (node (lf 10182981046450943836164) (lf 139654889193596) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 9076653868811560468630) (lf 121510733455517) (lf 3227907)) (node (lf 6375596059) (lf 516157) (lf 1892455) (lf 3195245)) (node (lf 6715398561535624495238) (lf 1794255) (lf 110016382146554406048989228) (lf 12080021539))) (node (node (node (lf 13356032135) (lf 136352864600136) (lf 13356032135) (lf 13356032135)) (lf 7583703085) (lf 5839052823) (lf 16980599003)) (node (lf 1237015) (lf 16845856923) (lf 53332690001999) (lf 3326231)) (node (lf 319523) (lf 11953940565911115702276) (lf 66527500755045) (lf 10939924496)) (node (lf 101716705222823) (lf 14832738501) (lf 69826572574823) (lf 15435874339))) (node (node (node (lf 13490069641) (lf 14362173526) (lf 13490069641) (lf 13490069641)) (lf 12550856883) (lf 2040021) (lf 9445872513900345131228)) (node (lf 118209782145159) (lf 103916399665309) (lf 140202833862871) (lf 3260715)) (node (lf 99517413531813) (lf 47833655336967) (lf 66528037642281) (lf 13087506460)) (node (lf 1532077) (lf 14966989007) (lf 140203773452495) (lf 109962437656616))))) (node (node (node (node (node (lf 155653) (lf 126455112319016) (lf 155653) (lf 155653)) (lf 1417261) (lf 13893165199) (lf 9372026984762365821102)) (node (node (lf 95118293082253) (lf 139652339056726) (lf 95118293082253) (lf 95118293082253)) (lf 4026966052) (lf 1794139) (lf 9445872510601273245884)) (node (lf 1515671) (lf 139100905971869) (lf 1843297) (lf 3277117)) (node (lf 99517413499013) (lf 127007486189767) (lf 128108608659625) (lf 125354795368476))) (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 123709085573321) (lf 2023669)) (node (node (lf 172051) (lf 131956831289446) (lf 172051) (lf 172051)) (lf 4161200150) (lf 68725987057741) (lf 141304359002353)) (node (lf 6241624093) (lf 69823216705591) (lf 57181383196708) (lf 3293515)) (node (lf 88859811084653856798556166) (lf 15638012103) (lf 1958123) (lf 15033171998))) (node (node (node (lf 4764803079) (lf 16107724912) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 745559) (lf 16443547829)) (node (lf 99516339626131) (lf 16711622837) (lf 139103322218653) (lf 3326211)) (node (lf 6509813789) (lf 1630403) (lf 495453140528185382) (lf 3211631)) (node (lf 22542605918217) (lf 5436448837) (lf 132507057823917) (lf 1597603))) (node (node (node (lf 40134925950981) (lf 125358553464916) (lf 40134925950981) (lf 40134925950981)) (lf 91882494582086001678942224) (lf 14430150857) (lf 9372081034554964132026)) (node (lf 47830836371463) (lf 68723570860085) (lf 69825364451415) (lf 3178789)) (node (lf 1351717) (lf 125907840311429) (lf 62129454243881) (lf 117657408552976)) (node (lf 8560118009301034123428) (lf 8707854109071898083468) (lf 69826438291535) (lf 16107044899)))) (node (node (node (node (lf 1161947396767268868) (lf 100067638165556) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 4094009381) (lf 1712209) (lf 62129856716849)) (node (node (lf 918828891648401540) (lf 15772418144) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716973740197) (lf 14967087323) (lf 8523726910)) (node (lf 101165137297544) (lf 1135011022429847708) (lf 6510321745) (lf 3178821)) (node (lf 8412490009117514285188) (lf 127007486173319) (lf 132506789388489) (lf 136349911810076))) (node (node (node (lf 4630683653) (lf 12214689846) (lf 4630683653) (lf 4630683653)) (lf 4228243495) (lf 123709085556937) (lf 2056439)) (node (node (lf 1220629) (lf 16107044971) (lf 1220629) (lf 1220629)) (lf 105015642742935) (lf 68725718556701) (lf 141304224686305)) (node (lf 990878240020267148) (lf 69823216672799) (lf 130307497435301) (lf 3178845)) (node (lf 127005338443943) (lf 647245) (lf 68727060930661) (lf 1925150))) (node (node (node (lf 10134560903) (lf 116561655005256) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 6241820693) (lf 17114783959)) (node (lf 14295474325) (lf 12819341499) (lf 139103053652125) (lf 3178773)) (node (lf 237585) (lf 55530505183301) (lf 9076870068535266394278) (lf 3342703)) (node (lf 468400752277372964) (lf 7315497029) (lf 139104127590605) (lf 14228414548))) (node (node (node (lf 9731907719) (lf 131955623329876) (lf 9731907719) (lf 9731907719)) (lf 97318390276241) (lf 1843415) (lf 8389492796)) (node (lf 10256777031044682629126) (lf 8389107757) (lf 52232641437727) (lf 3326245)) (node (lf 55528894308389) (lf 8412634141899923931268) (lf 66528037642341) (lf 138548129792016)) (node (lf 8560118009301034107016) (lf 7449747535) (lf 110621361574202983892762670) (lf 16912449571)))) (node (node (node (node (lf 1597573) (lf 117659824472116) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 53331750395977) (lf 508967238012370992)) (node (node (lf 5435957257) (lf 139653010145376) (lf 5435957257) (lf 5435957257)) (lf 9002857885867424759972) (lf 1126021967399051418) (lf 140204578824383)) (node (lf 120409073885339) (lf 8523341883) (lf 17248821457) (lf 3162439)) (node (lf 25841275035655) (lf 40136939708425) (lf 9150666052579048063176) (lf 1335326))) (node (node (node (lf 13221601413) (lf 139650191573046) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 132505178579089) (lf 2056371)) (node (node (lf 46732801187861) (lf 138554572243056) (lf 46732801187861) (lf 46732801187861)) (lf 9076653869361651925142) (lf 139103322218715) (lf 3162371)) (node (lf 990895282651824268) (lf 105015844192430) (lf 9003056068993060733092) (lf 3211615)) (node (lf 100617059360903) (lf 1679555) (lf 68727060930605) (lf 17046683678))) (node (node (node (lf 11208351879) (lf 126457259802696) (lf 11208351879) (lf 11208351879)) (lf 7583703087) (lf 1761367) (lf 16577650871)) (node (lf 99516339626117) (lf 12819325083) (lf 1826911) (lf 3211543)) (node (lf 1297089471254331408) (lf 55531042086981) (lf 9076870067985174806694) (lf 85771570872336)) (node (lf 97318121824421) (lf 14832771277) (lf 9298240007368015970476) (lf 15033720928))) (node (node (node (lf 92918464454789) (lf 123159664394326) (lf 92918464454789) (lf 92918464454789)) (lf 12282405043) (lf 16711950549) (lf 139105067180221)) (node (lf 14429642887) (lf 68723570810909) (lf 105785658223678075989245982) (lf 3162411)) (node (lf 88253503491431971867082756) (lf 56630151028807) (lf 66527500738601) (lf 92369446043676)) (node (lf 10994736881380318609442) (lf 7449731087) (lf 140203907735759) (lf 98967321215016)))) (node (node (node (node (lf 1335443) (lf 139650057355316) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 62128917192721) (lf 8892402629997261095088)) (node (node (lf 936845489248256136) (lf 136354743648356) (lf 936845489248256136) (lf 936845489248256136)) (lf 9002857885867424645268) (lf 68725718605909) (lf 9445881521099733975230)) (node (lf 1946378261) (lf 4228243487) (lf 1876069) (lf 3162443)) (node (lf 56627600613383) (lf 468418346611163144) (lf 9150666052578913616040) (lf 1597470))) (node (node (node (lf 7231862348606289805445) (lf 15033983072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702671) (lf 8855446076609906966728) (lf 16980549861)) (node (lf 10182981059645083369476) (lf 101717107974313) (lf 139103053766813) (lf 3252619)) (node (lf 4228112407) (lf 516145) (lf 61029808136231) (lf 3244397)) (node (lf 8486285992611741450374) (lf 1925327) (lf 110016824881924623630434348) (lf 12080930868))) (node (node (node (lf 7305658333200028598407) (lf 138551887888456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670225) (lf 52232641372183) (lf 16980598971)) (node (lf 30238650327059) (lf 1548349) (lf 69825498701911) (lf 3195163)) (node (lf 1351843) (lf 125907840344261) (lf 57731273498697) (lf 100065222246416)) (node (lf 128104447402121) (lf 15906480325) (lf 62129856897103) (lf 15436374118))) (node (node (node (lf 13490266249) (lf 15772336214) (lf 13490266249) (lf 13490266249)) (lf 12282388627) (lf 1843401) (lf 9445872513900345131196)) (node (lf 963870385950048390) (lf 139100906021045) (lf 140202833862863) (lf 3309867)) (node (lf 125905692598437) (lf 56629748359175) (lf 62129453998121) (lf 109961632350236)) (node (lf 1433763) (lf 16040730831) (lf 140203773452463) (lf 116559507521576))))) (node (node (node (node (node (lf 286725) (lf 131952670539816) (lf 286725) (lf 286725)) (lf 3288703013) (lf 16040845519) (lf 1974385)) (node (node (lf 112710479126669) (lf 125359358771296) (lf 112710479126669) (lf 112710479126669)) (lf 4026966036) (lf 6376104027) (lf 2089087)) (node (lf 1220745) (lf 139100905906333) (lf 53332690051153) (lf 3211583)) (node (lf 125906229502117) (lf 127008023060679) (lf 132506789404873) (lf 126454307012636))) (node (node (node (lf 2483101701) (lf 123157516910646) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 132505178595529) (lf 2056437)) (node (node (lf 10134659219) (lf 136354877866086) (lf 10134659219) (lf 10134659219)) (lf 3691298838) (lf 68725987057693) (lf 141304359002337)) (node (lf 103914386186381) (lf 69823216705567) (lf 486445941139210276) (lf 3342667)) (node (lf 88859811120685952352403462) (lf 14027399365) (lf 1925347) (lf 15301640222))) (node (node (node (lf 2617434119) (lf 16644595832) (lf 2617434119) (lf 2617434119)) (lf 12819226767) (lf 712723) (lf 16443416757)) (node (lf 117110136283283) (lf 1116994424628740264) (lf 139103053717709) (lf 3350935)) (node (lf 253969) (lf 1859779) (lf 135805726957799) (lf 3244399)) (node (lf 26940786663433) (lf 6241787981) (lf 139104396091597) (lf 13422362659))) (node (node (node (lf 40134926016521) (lf 126458065109076) (lf 40134926016521) (lf 40134926016521)) (lf 97318524493969) (lf 1761493) (lf 2072701)) (node (lf 47832447049751) (lf 4094074925) (lf 52232909938719) (lf 3195173)) (node (lf 29140078370853) (lf 125908377182341) (lf 66527500755017) (lf 123154966773776)) (node (lf 8560081976655523119240) (lf 1695823) (lf 69826438291503) (lf 16107462768)))) (node (node (node (node (lf 1106053) (lf 13087703092) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 53331750412361) (lf 62129722499121)) (node (node (lf 113809185431687) (lf 131956428636256) (lf 113809185431687) (lf 113809185431687)) (lf 103916265447589) (lf 16846135515) (lf 8523595838)) (node (lf 10404368998033204142098) (lf 1564735) (lf 53332622934096) (lf 3227973)) (node (lf 8412526040113556504708) (lf 127008023044231) (lf 132506789388457) (lf 138548935098396))) (node (node (node (lf 4630814725) (lf 131953610063926) (lf 4630814725) (lf 4630814725)) (lf 3154436111) (lf 132505178579145) (lf 2023651)) (node (node (lf 29139004465171) (lf 16912449643) (lf 29139004465171) (lf 29139004465171)) (lf 135801968320663) (lf 105180088500219139439820828) (lf 1157564759124410592)) (node (lf 990895282651873428) (lf 96114251522628260181950494) (lf 9003074085041039229124) (lf 3277149)) (node (lf 100616656707719) (lf 745551) (lf 62129722662989) (lf 16107044894))) (node (node (node (lf 11208302727) (lf 117661166649416) (lf 11208302727) (lf 11208302727)) (lf 3288719401) (lf 51132995510293) (lf 17114783927)) (node (lf 12147925125) (lf 12685107379) (lf 9298167940976811344076) (lf 3277077)) (node (lf 6509797393) (lf 55531042054213) (lf 8781695141208057757862) (lf 3252619)) (node (lf 468396903785332744) (lf 7315628109) (lf 139104127590573) (lf 14362001443))) (node (node (node (lf 92918464454791) (lf 136353669906516) (lf 92918464454791) (lf 92918464454791)) (lf 132503030833321) (lf 1761481) (lf 8389361724)) (node (lf 12282159251) (lf 8389107741) (lf 69825364418591) (lf 3211559)) (node (lf 55528088969221) (lf 8412670170696942895236) (lf 62129454227529) (lf 10469228572)) (node (lf 368675) (lf 6375989319) (lf 140203907735783) (lf 16912769148)))) (node (node (node (node (lf 1204359) (lf 123157382692916) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 62127843418185) (lf 508966138500743216)) (node (node (lf 792713258540826760) (lf 126459138850916) (lf 792713258540826760) (lf 792713258540826760)) (lf 9002857885867424759956) (lf 1810525) (lf 140203773386943)) (node (lf 119859250954395) (lf 4228309039) (lf 1153045214564942032) (lf 3211591)) (node (lf 56628003282983) (lf 44535120453641) (lf 9150666052579048063144) (lf 11274616862))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (lf 4058562945784431820814) (lf 132506252353737) (lf 1859763)) (node (node (lf 46732801122309) (lf 139654083887216) (lf 46732801122309) (lf 46732801122309)) (lf 9076626847213796245654) (lf 123709890977949) (lf 3187075)) (node (lf 2080595991) (lf 139650796044462) (lf 9003074083391570215076) (lf 3318163)) (node (lf 127005875364007) (lf 1794253) (lf 68726792429645) (lf 11274616867))) (node (node (node (lf 11208417415) (lf 13422649416) (lf 11208417415) (lf 11208417415)) (lf 3288703017) (lf 6376054855) (lf 2039929)) (node (lf 117110136348821) (lf 16845889723) (lf 53332690034775) (lf 3277079)) (node (lf 1335331) (lf 55531042021381) (lf 1908841) (lf 9663922192)) (node (lf 92919941079177) (lf 15906513101) (lf 9298226494919463764140) (lf 15301640227))) (node (node (node (lf 11342520453) (lf 125358687682646) (lf 11342520453) (lf 11342520453)) (lf 12550840499) (lf 1843413) (lf 141304224653501)) (node (lf 14429905047) (lf 68723570745373) (lf 123710025195735) (lf 3195179)) (node (lf 88255274378863047984037892) (lf 43435608825863) (lf 57731139051561) (lf 98966515908636)) (node (lf 1433773) (lf 4058707078566841466894) (lf 140203907735727) (lf 100066832859176)))) (node (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 101553310987325458780586000) (lf 9445818464107209818288)) (node (node (lf 936845489248239752) (lf 138553766936676) (lf 936845489248239752) (lf 936845489248239752)) (lf 1499191) (lf 53332555767885) (lf 9445881521099197104318)) (node (lf 6241361947) (lf 8523341871) (lf 59930162274341) (lf 3195211)) (node (lf 56628540203047) (lf 468418346611146760) (lf 893035) (lf 13422362654))) (node (node (node (lf 1105927) (lf 15302418532) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 712789) (lf 16980549845)) (node (lf 10537312403) (lf 12416639157) (lf 139103322218709) (lf 3260675)) (node (lf 6375596055) (lf 499761) (lf 60480119693382) (lf 3309933)) (node (lf 8486322024707295297670) (lf 1794243) (lf 110016824868412175078228012) (lf 12214255651))) (node (node (node (lf 1122313) (lf 139651399532616) (lf 1122313) (lf 1122313)) (lf 7583703081) (lf 51682885550102) (lf 17114816731)) (node (lf 47830836371475) (lf 4094124085) (lf 53332690001951) (lf 3211553)) (node (lf 1368227) (lf 125908377215173) (lf 57731273498665) (lf 13087408144)) (node (lf 101716705222821) (lf 13758931085) (lf 62129856897071) (lf 1925155))) (node (node (node (lf 1155085) (lf 131955757547606) (lf 1155085) (lf 1155085)) (lf 12550824083) (lf 2040033) (lf 9445872513900345000124)) (node (lf 1237141) (lf 139100906021021) (lf 140202699612375) (lf 3326251)) (node (lf 99517145063557) (lf 56630687948871) (lf 66527500509225) (lf 116558702215196)) (node (lf 1532079) (lf 14027448463) (lf 131407143362735) (lf 117659019165736))))) (node (node (node (node (node (lf 155655) (lf 138549740404776) (lf 155655) (lf 155655)) (lf 4094042157) (lf 14966972559) (lf 62129856946257)) (node (node (lf 112710479093893) (lf 126458870415456) (lf 112710479093893) (lf 112710479093893)) (lf 3557064724) (lf 778331) (lf 69826438225983)) (node (lf 1515669) (lf 851282596235411612) (lf 6510338141) (lf 3277119)) (node (lf 125906229436549) (lf 127007083520135) (lf 132506789404841) (lf 10469859356))) (node (node (node (lf 4630585349) (lf 125356540198966) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 132506252353743) (lf 2007267)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 34088551759894) (lf 68725718556749) (lf 141304358904033)) (node (lf 121508719730843) (lf 34638307647519) (lf 130307766132933) (lf 3178833)) (node (lf 100617059377319) (lf 15638012101) (lf 2056427) (lf 15435874334))) (node (node (node (lf 4764917767) (lf 16913031292) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 1744981) (lf 16712130743)) (node (lf 10537312389) (lf 4228358203) (lf 121510330736797) (lf 3178761)) (node (lf 6509813777) (lf 1613893) (lf 131407143297191) (lf 3285391)) (node (lf 26940786647049) (lf 7315529805) (lf 139104396091565) (lf 13423108168))) (node (node (node (lf 9740061023700435124228) (lf 14227955796) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 132503030849705) (lf 15101255881) (lf 68726792364093)) (node (lf 47832446984199) (lf 4094074909) (lf 69825364451359) (lf 3227941)) (node (lf 55528357437477) (lf 8412670172896167502018) (lf 66527500754985) (lf 125353990062096)) (node (lf 8560118005452542083208) (lf 5436465223) (lf 110620845065368920025317422) (lf 16643981347)))) (node (node (node (node (lf 1204357) (lf 109963242962996) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 62127843434569) (lf 508967238281003088)) (node (node (lf 113811198713999) (lf 136354475212896) (lf 113811198713999) (lf 113811198713999)) (lf 101716973625493) (lf 14832853147) (lf 69826371108926)) (node (lf 102814874558611) (lf 4228341815) (lf 15101321437) (lf 3293509)) (node (lf 1368103) (lf 7896134315035445444742) (lf 128108474212521) (lf 139648446742556))) (node (node (node (lf 11074084997) (lf 136351656640566) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 132506252353741) (lf 2023603)) (node (node (lf 46732801122323) (lf 17046683755) (lf 46732801122323) (lf 46732801122323)) (lf 7010591510958326464662) (lf 105181121531399715726917660) (lf 1157564758855909600)) (node (lf 990895282651873420) (lf 140200551866551) (lf 9003074085041039229092) (lf 3293533)) (node (lf 127005875314855) (lf 1486246157188972620) (lf 62129722662957) (lf 16643981342))) (node (node (node (lf 13355786375) (lf 123158724870216) (lf 13355786375) (lf 13355786375)) (lf 62125695688745) (lf 50583239688212) (lf 16577781975)) (node (lf 14295408773) (lf 12685107355) (lf 9298167940976811344028) (lf 3293461)) (node (lf 794653) (lf 46734143692805) (lf 9076843046387410583718) (lf 3187075)) (node (lf 468400752277372936) (lf 3984911095072614285324) (lf 139104127393965) (lf 14362632278))) (node (node (node (lf 11342520455) (lf 138552693194836) (lf 11342520455) (lf 11342520455)) (lf 132503030833297) (lf 2040023) (lf 68726725247036)) (node (lf 14429642899) (lf 33538661785629) (lf 69825364353055) (lf 3227943)) (node (lf 55528894341157) (lf 1630279) (lf 62129454227497) (lf 10469269532)) (node (lf 483373) (lf 7449731143) (lf 132507192058063) (lf 17046683683)))) (node (node (node (node (lf 1335431) (lf 126455917625396) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 62128917192777) (lf 9445818464107210014928)) (node (node (lf 936828446616682632) (lf 15301697636) (lf 936828446616682632) (lf 936828446616682632)) (lf 9002839869819446395028) (lf 53332555817045) (lf 9445881521099734106334)) (node (lf 119859250946194) (lf 4228309023) (lf 15504023779) (lf 3227975)) (node (lf 30239321546759) (lf 468418346611163204) (lf 9150634525732254580904) (lf 12080021534))) (node (node (node (lf 13221666949) (lf 14228676692) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 132505178546321) (lf 1126035163149254834)) (node (node (lf 10182836931262867980292) (lf 139654620758136) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 9076653869361651826838) (lf 139103053766869) (lf 3195139)) (node (lf 4228112411) (lf 4228358193) (lf 9003074085041038983332) (lf 3178861)) (node (lf 127005875298439) (lf 1695939) (lf 68726792429613) (lf 11275624488))) (node (node (node (lf 13355901063) (lf 131954818023496) (lf 13355901063) (lf 13355901063)) (lf 62125695672361) (lf 6376054807) (lf 17114833147)) (node (lf 117110136283269) (lf 12550824091) (lf 69825498701915) (lf 3293463)) (node (lf 303139) (lf 11953940561512800755716) (lf 62129454243941) (lf 9663963152)) (node (lf 128104447402149) (lf 14027432077) (lf 1957999) (lf 15302156388))) (node (node (node (lf 11342585993) (lf 126458199326806) (lf 11342585993) (lf 11342585993)) (lf 12148170899) (lf 1745097) (lf 139104127525053)) (node (lf 118209782145171) (lf 95509714816837451367415836) (lf 140202833862875) (lf 3244331)) (node (lf 88255274414894044026257412) (lf 56630687899719) (lf 66528037642313) (lf 100066027552796)) (node (lf 1417379) (lf 14027448519) (lf 132507191861423) (lf 13087604776)))) (node (node (node (node (lf 873787397950718084) (lf 109963377180726) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218125) (lf 101553901283135817486237712) (lf 9445818464106941382832)) (node (node (lf 1543675923) (lf 139653278580836) (lf 1543675923) (lf 1543675923)) (lf 34638307581975) (lf 68725987057749) (lf 9445881518900173848766)) (node (lf 4093878293) (lf 8523341855) (lf 59380608049220) (lf 3244363)) (node (lf 56628540137479) (lf 114912455614661) (lf 909419) (lf 14227767326))) (node (node (node (lf 1543577607) (lf 15436636262) (lf 1543577607) (lf 1543577607)) (lf 12819226791) (lf 745557) (lf 16980549813)) (node (lf 12147925139) (lf 12416639145) (lf 139103322218701) (lf 3293443)) (node (lf 6375858207) (lf 4161241136) (lf 60480119693350) (lf 3342701)) (node (lf 1384489) (lf 1053962173398220994) (lf 139104396091621) (lf 12215148598))) (node (node (node (lf 40134925950983) (lf 117661971955796) (lf 40134925950983) (lf 40134925950983)) (lf 62125695639569) (lf 1108007568553853078) (lf 17114816699)) (node (lf 47832446984211) (lf 8389107771) (lf 69825498701903) (lf 3293473)) (node (lf 1466531) (lf 125907571875973) (lf 66528037642343) (lf 109960827043856)) (node (lf 128105521160357) (lf 15906611405) (lf 69826572574799) (lf 1335403))) (node (node (node (lf 86321394720901) (lf 136353804124246) (lf 86321394720901) (lf 86321394720901)) (lf 1482805) (lf 2040009) (lf 9445872513899808129212)) (node (lf 12416376969) (lf 103915996946589) (lf 140202699579599) (lf 3244337)) (node (lf 125906229469349) (lf 56630687883271) (lf 132506789404901) (lf 117658213859356)) (node (lf 1532067) (lf 14966972615) (lf 140203773255855) (lf 123156577386536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xabe157862f056d 0xa4614886290535 0x60e069818305fe 0xa4214dc2730565) (w 0x1a3215bc0d302fa 0x86409448bb8656 0x7f408b48bd842e 0x1a0c312867e917f)) (q (w 0x1a0e1bb845c8cff 0xae2460c4e11175 0x80419886990486 0x230e33f82fd060a) (w 0x14c629886270a6d 0x14de19481910541 0x1b8c37b817503e6 0x1acc35c86b50d76))) (q (q (w 0x18d42a548c58016 0x176434548c78c5e 0x4cc16781169193 0x39415148cb8256) (w 0x18f432b8678919b 0x21bc2df8862919f 0x18ac33c48d190d6 0x11fe23f884a91a7)) (q (w 0x16fc46748d588f2 0x201440488071002 0x1d4438e48078ff6 0x236632b867c91af) (w 0x236e427847710c1 0x237623d84751095 0x157c30948db91b6 0x213c236887291bf)))) (q (q (q (w 0x238e23d884c91c3 0x238647088e588d6 0x153a473c5bf0a59 0x195c33d48e9870a) (w 0x207c23b882091d7 0x23be18c868c91db 0x2212478c6a511b1 0x1d4436d48f38ab2)) (q (w 0x23d636980e88db7 0x23de3ba80d10ef9 0xa8247cc0c90215 0x1a02116c231045a) (w 0x16fc33f423187c2 0x1b0636086d691f7 0xebc37d87350e45 0x9dc14a46d783e6))) (q (q (w 0x1a2247fc0c511fb 0x5e414843f387e6 0x7cc36286fc9203 0x240e32682b28dfb) (w 0x19f2482c1ad055d 0x2042483c3030c7e 0x23de47b80c90196 0x1fce3f982bf1015)) (q (w 0x1fcc16082bd0fe9 0x1b6636286d88fe7 0x7a405c2110401 0x19fa422c7e9108a) (w 0x242e26589098b8a 0x1542486c27b003d 0xa52487c1af0ca2 0x35431e89118606))))) (q (q (q (q (w 0x245619782009227 0x245e0ad815d03cd 0x124a48cc5a90cfd 0x193415a491b8cb2) (w 0x1bee37d81f2923b 0xad248fc4c3120d 0x6bc3288387121a 0x24863148678921b)) (q (w 0x44424948c39186 0x1e4c3cd801e8223 0x248e07980ef0f37 0x194c15a49258f42) (w 0x9cc31f8910924f 0x24a6252866c9223 0x1dfa246c48d0c6d 0x5043d0492b829e))) (q (q (w 0x1e82497c77f125b 0xc6415049318292 0x24d60b582829267 0x18da49bc35d0a65) (w 0x235c3a149398cc2 0x24f62f3893b875e 0x1a5a49fc1630395 0x1d3435c49418cae)) (q (w 0x251600586f71287 0x14b4299821b0ba5 0xbec1808200928f 0x2c4a1871e9293) (w 0xb40e64943875e 0x25363a6871e9297 0x14ba4a7c5cb0a59 0xc1410049518b96)))) (q (q (q (w 0x904048495385fa 0x255e0b5852292ab 0x2a2361c6c50d85 0x197431b46c584ee) (w 0x30e06188fc92b3 0x15bc47ec16b0395 0x257613c820092b7 0xa124afc6590c6d)) (q (w 0x85430b496185d2 0x185c2ea89638c3e 0x259e32f820092cb 0x25a62bd84170735) (w 0xba44b5c5b30cd5 0x25be304866a92db 0x14bc4b8c5a90cd1 0x1aec35c800a92e7))) (q (q (w 0x1aee37e874a8d73 0x25d6413834d103d 0xaca4bbc3cb0cd1 0x25760ae81b512ba) (w 0x18da4bcc2730525 0x257413c897b85aa 0x25f60da815d0402 0x7ca4bfc1ab0401)) (q (w 0x6144bc4945928a 0x260e1a6844e9303 0xeba37bc6f703e5 0xbe4100471f8e3e) (w 0x15b41cb498585fe 0x18cc14c4987869a 0x262e0fc83329313 0xa524adc25d12b5)))))) (q (q (q (q (q (w 0x1fc099498d842e 0x26462e6852e931f 0x1ace35a86b30015 0x259a35ac0d908b9) (w 0xc7c3d049678b4e 0x265618b82a69327 0x1a6249fc93f0a65 0xc4c35d49978cae)) (q (w 0x1a2434682330bce 0x26660a487b28d77 0x19aa4cdc3650a65 0x20c04c499d85d2) (w 0x26861378098933f 0x268e3fe84db1011 0x10ea4d2c27b0c6d 0x269e04a809b010a))) (q (q (w 0x18da409c43d1025 0x10f444049a985a2 0x17c4b449ab90de 0x26b60a487b092d3) (w 0xcd24d7c071012d 0x5243ca49b1821e 0x26d60a4879c9367 0x1e624dbc1490f59)) (q (w 0x2cc14249b98292 0xa824dec2f31377 0xc7c34649bf862e 0x270e2d586689383) (w 0x271621e846f0f41 0x27164e284790f3d 0xb5e16c82d70c6d 0x220a4e2c1491389)))) (q (q (q (w 0x42a4e3c871087a 0x235c39949c980ba 0x252279c4f3075e 0x1fc4d748d78482) (w 0xb3e1678308935f 0x11e4184c1490f3d 0x27360a487969397 0xb6c4e7c49f0cd9)) (q (w 0x274e0a7878e93a3 0x217a4eac4db11dd 0xf6c29749d788de 0x106430a49d98a66) (w 0x27762d4852e93b7 0x1e8a4efc317067d 0x3943d149e1862e 0x279621e886093c7))) (q (q (w 0x27a643989e788f2 0x1e044f5c1410f45 0x27be4df87a293db 0x18624e0c4ed1381) (w 0xa4a1eac61f07aa 0x85433d86330422 0x27ce2ec868893e3 0x27d60fa81f90669)) (q (w 0x148a4fbc5fb0401 0x12ac33649f9869a 0x9d40c5829293f7 0x16415a49fd83f2) (w 0x58c14849ff80ae 0x280e20086029403 0x1b5a502c2190265 0x152a503c5e30bca))))) (q (q (q (q (w 0x13b445d4a098a2e 0x8dc07881ba9417 0x283615882b302ba 0x154a507c5ab0cd5) (w 0x284e2eb8a1186de 0x28560c780d90569 0xe7250bc0c90521 0x6d41584a198832)) (q (w 0x15f42b388529437 0xaac02a81b8943b 0x16fc33d4a1f847e 0x21f41bb88569443) (w 0x202e11c880a9447 0x154a512c04f0a9d 0x154c2cc4a278a2e 0x189c31a82929453))) (q (q (w 0x189c31a82969457 0x28be3278552945b 0x152a361c6c30015 0x1941ce4a318c92) (w 0x15e42b988989467 0x28de0db82b4946b 0x1eb251cc4ed0f3d 0x150a51dc82d01ca)) (q (w 0xb2c19a4a3d86ee 0x17d42f681ba947f 0x290632686990562 0x19ba48ac3311229) (w 0x61c14b4a438956 0x90c1584a458c86 0x195c1988699148f 0x8fc15a4a498c9a)))) (q (q (q (w 0x286a525c2730536 0x194414d4a1b8ca2 0xa6c5258a3e949b 0x26364c68296947f) (w 0x293e007800d01f5 0x2802528c5d90c21 0x175c3504a0185b6 0x295648a829a94a7)) (q (w 0x4ca52bc4390139 0xddc2a04a598062 0x9cc51f829494b7 0x29563268a54947f) (w 0x29761398a491291 0x14b252fc0550561 0x1522530c5c106b6 0xbb43bb4a638a2e))) (q (q (w 0x17d44b34a659062 0x1e12533c69f0d36 0x1dea534c8a705da 0x1c32535c85b05da) (w 0x16c41ab83af129a 0x15e442b43578b56 0x18c429a494d8afa 0x1a7a537c67914db)) (q (w 0x62a34ec69d0c56 0x255234fc0310432 0x57450f495580a6 0x1a7e0ad869e943f) (w 0x1802331c5a70cc5 0xd1428c46018b46 0xe3e1a1838e8a33 0xda21b3c34106cd))))))) (q (q (q (q (q (q (w 0xd041b543698682 0xdb61a0836c86d7 0x6f20dcc15d0371 0x5740dd41bd82ba) (w 0x180e2d186028377 0x174a2e8c5a10ba1 0x16842ea45d38b42 0x62e0ad818a8b43)) (q (w 0x6320c4c15b0311 0x56c405418d82b6 0x202e2d18a028bab 0x16ea2dec59d0b79) (w 0x16742dc45bb8b3a 0x6860ac81a08b73 0x68a0d2c1590349 0x55c0b941a382b2))) (q (q (w 0x17a62cf85e882e7 0x179a2f5c59f0bd5 0x55c0ba45e78b3e 0x5de0ab817682eb) (w 0x24da4a8c63b12a1 0x18ec4c849378c82 0x266e320899a9323 0x2652501c55b14b5)) (q (w 0x18ec537499581ca 0x27c618089f094df 0x27f24aec65112b9 0xd0c48641ff83fe) (w 0xfce27483f2921b 0x281a1abc59d06ad 0x19444be49fd8b3e 0x230e32b88c292fb)))) (q (q (q (w 0x2a462c1571189 0x1adc00546bf8d7e 0x2e35e800a8d6f 0x7ca35ec6f303e5) (w 0x1be40f946f38dea 0x1bd638d83ae83e7 0xeba37cc71d075d 0x1c8c1d7471b8e42)) (q (w 0xebe39283ae8e3b 0x1d02389c74f0e25 0x1d3c35e47218e9e 0x1bd63a786f48d7b) (w 0x1ce2372c7510dc9 0x1d4435b47238ea2 0x1bce3a886f28d6f 0x1b9a37cc7510df1))) (q (q (w 0x1d3437746e78e9a 0x1c363a6870c8ddf 0x2a38bc74d0e2d 0x1d1c0f9400b8e8e) (w 0x1c6e3a3871a83e7 0x1b7a367c7350d9d 0x1cd438746df8e6a 0x1c9639a872e8e1f)) (q (w 0x1c7235fc7350d7d 0x1c24375471d8e6a 0x1b4638486d08dd7 0x1c02370c7090dc1) (w 0xedc00f47018e12 0xd061a0801e876f 0x7a384c7c1003d 0xd0c00f472f9082))))) (q (q (q (q (w 0xd161a2801e8687 0x7a1d9c3b3003d 0x1fdc00f43bd877a 0x1ce641e801e8e6b) (w 0x7a3a0c835003d 0x211c00f4747906e 0x1d3e424801e8e9b 0x7a3a8c843003d)) (q (w 0x207400f47c19072 0x207641f801e8fef 0x7a41ac83b003d 0x1d7400f480d901a) (w 0x7e3bc801e8ebb 0xefa00ec01d077d 0x4c1df47798f86 0x6600c83be8027))) (q (q (w 0x14621dfc7e10ef1 0x554384451982c2 0x1cbe3ef872e8e13 0x1cd21a2c1610689) (w 0x1f5c39c47358f6e 0x1d063e387408e73 0x1d323a3c7cb0e8d 0x1fc43a7474d8fda)) (q (w 0x1d463f287508e9f 0x1fda3bcc7cf0f81 0x1f6c40e47c18f7e 0x1f863e988348f87) (w 0x1d723fbc7bb1019 0x1dc400f47598eb2 0x1d7631f89f0803f 0x22fa3b8c95d055d)))) (q (q (q (w 0x1934461480d802a 0x20d60b58286903b 0x1e3241bc16b0a49 0x214241cc2e705d2) (w 0x62a41dc57d0ae6 0xa5c4c6883d805e 0x3c40768340907f 0x210e18b88cc9083)) (q (w 0x6bc423c6510a9d 0x170421786169093 0x230e10e867c917f 0x276a4aec9151205) (w 0x18624f8c2610b56 0xcca503c5870bda 0x195c4a0869b048e 0x11141bc86b894e3))) (q (q (w 0x139438e4a7388ba 0xd3442e4a7589d6 0xc5c4194a77913e 0x5f414b4a79863e) (w 0x29f631f827314f7 0x29fe42e8571113d 0x2a063d285710f39 0x2a0e2b5857710a1)) (q (w 0x152a4edc57713b5 0x1142542c5ed035e 0x91404a4a87868e 0xd41494a898472) (w 0x7fe0ff8275006b 0x2a2e148869f0265 0x250e220843f1285 0x148a546c4170739)))))) (q (q (q (q (q (w 0x113c055829102c6 0x6540cd8944951f 0x2a4632b869a832b 0x7fe13a81ff0529) (w 0x14fa549c4d70d19 0x134c34b4a958332 0x167c3084a978bae 0x55c0e54a998b3a)) (q (w 0x1cf42de4a9b82b2 0x15bc44d4a9d8e3a 0x192c5484a9f8af2 0x2a8e1ef85d09543) (w 0x1c0a552c65b0cf9 0x150217bc2f703e6 0xc5c3d047038332 0x2aa61ef867c954f))) (q (q (w 0x1a32555c1970549 0x14843ea4aad864a 0x16ac28f4aaf82ae 0x167433588ac9563) (w 0xf74019836a9567 0x191406a813308a2 0x2ade32586a0956b 0x2ae611382290d15)) (q (w 0x167437a87370b75 0x2af60b181cc9577 0x107c55fc6f50e4d 0x2b0610485ba883f) (w 0x2a82561c6a31281 0x8941534ac58d46 0x16743344ac7844e 0x16d41a9851e9593)))) (q (q (q (w 0x2b3616f866c9597 0x14f2567c0470a81 0x1145674ad187e2 0x2b061e38ac0959f) (w 0x19f2569c5ed0c3d 0x1a2256ac2990c66 0xc4c3464ad78b3e 0x2b5631f8ad495b3)) (q (w 0x152256dc4370c35 0x17b42c28add870a 0x2b862ce852095bf 0x2b8e2db82070cd5) (w 0x432572c0390681 0xa40e6410d8db6 0x1a842f686b08db7 0xc343464ae78d36))) (q (q (w 0x2b960ad8ae495d3 0x2bae1e183c70a3d 0x1a323a2c7450bcd 0x13243b64aed89be) (w 0x2bc62f9894095df 0x18fc18085c711d5 0x7fe0ff820095e7 0x2bd63a984c90ed5)) (q (w 0x18fc46cc6a311b1 0x2be61e3866895ef 0x2bee38e873d0b71 0x1d2c2f34afd841e) (w 0x20c2e3822095ff 0x1a8450f845e9603 0x2c0e2d48620943f 0x2c1612682550df5))))) (q (q (q (q (w 0x2c1e2f881b50a95 0x1de2584c6a315e5 0x21ec00e80130032 0x1c1e383832c9617) (w 0x1a82586c38508bd 0x245434d4b0f8c62 0x2c4632b86a315e6 0x7fa589cad90dad)) (q (w 0x196c34041ff9292 0x2a541f78540962b 0xf5258bc1990aba 0x1a2258cc5850bda) (w 0x196c33d4b1b8bae 0x2c7e1a38398963b 0x1c72590c01915c9 0x1c7a591c4df09ae))) (q (q (w 0x1a3a592c4df09ae 0x16ac30a4b278bae 0x2cae20086a09653 0x2cb60af815b0525) (w 0x117a597c633052d 0x2cce06c8b3186de 0x19b259ac49f1061 0x7a59bca8f05b6)) (q (w 0x26259cc0d501ae 0x31459c409984d2 0x14662d285189673 0x72a01ac0350529) (w 0x91c30045a58332 0x25962f989649677 0x233a59ec0850265 0xa5259fc5c5098a)))) (q (q (q (w 0x2b425a0c0d5130a 0x16d428f4ad186e6 0x16d43344b438696 0xc540ce82a0968b) (w 0x2d260cf82a4968f 0x2d2e1f583e70a79 0xac25a6c7430bd1 0x9cc5a081a70662)) (q (w 0x2d461068172969f 0x2a1256fc64b15bd 0x175c29f4a858b0e 0x2d56053811696a7) (w 0x133e26883b5099d 0xa52268c0e70345 0x19344cb4b578192 0x2d6e2df867896b3))) (q (q (w 0x28da5aec34d166d 0xd341cc4a378ca2 0x2d862d4853096bf 0x283a512c04d1449) (w 0x16a428f4b6385d2 0x20042b5880496cb 0x176c1b9853c9003 0x2da62ec868e96cf)) (q (w 0x2dae3fc85651005 0x2db601c85290315 0x15025b7c6450529 0x3641578b71831e) (w 0x15943468683061a 0x6142974b7386ee 0x15dc4024b758b86 0x2dde05589c8900b)))))))) (q (q (q (q (q (q (q (w 0xeba5bcc5170a5d 0x2df62068b7b8da2 0x2dfe06380710215 0x280a523c247148d) (w 0x18025c0c2b1031e 0x1540dd4b83880a 0x2e1e1068aba970b 0xdc41f9c3f307e9)) (q (w 0xbfc4c043f58bbe 0x2e260ac82a09303 0xa4414a827715c9 0x25bc3454b8b88a2) (w 0x2e3621c851492df 0x17e45c7c3830a91 0x5fc1484b918c92 0x17b434b4b938582))) (q (q (w 0x21c4654b958c92 0x17cc27d869c810f 0x2e662fc8552972f 0x1a025cdc52b08a1) (w 0x5d25cec63d0992 0xb0c14a4b9f8dce 0xb4c34d4ba18c72 0xc6434542d985b2)) (q (w 0x2e9618c88c89747 0x14ba5d3c491022d 0xda42994ba98b7e 0x2eb62fd83329757) (w 0x1a6a5d7c3190545 0x24ca59dc6971676 0x2ac1424bb18332 0x2ed617382849767)))) (q (q (q (w 0x1b125adc63b16b5 0x2c725dbc0ef017e 0x8e430e4b1d8b7e 0x2eee10f85d29773) (w 0x246a5dec5170a65 0x18ec51044f589ea 0x288618c833e9237 0x184a4b5c2eb12d5)) (q (w 0x174a5dfc2610832 0x9743094bc1843a 0x2f1617482829787 0x2f1e21980850139) (w 0x246a5e4c30311f5 0x18625e5c6570606 0x18625e6c62107f6 0x6fc2cb4bcf8bee))) (q (q (w 0x2f4e2f9861e97a3 0x18525eac27b0569 0x2f663408bd78b52 0x195c2df86a30cf1) (w 0x6bc15a4bdb8c76 0x344322829697bb 0x2f8624a868097bf 0x2f8e1398643052d)) (q (w 0x190c0bf80bf052d 0x2bc627d8af097cb 0x2f8a5f3c6ef0349 0x25925f4c2bb02fe) (w 0x259635383b1084e 0x64009801d0e8d 0x31c3a34beb90d2 0x27c4a24bed817a))))) (q (q (q (q (w 0xa845a382a5061e 0x2fc6283868c97df 0x180a5f9c3190cda 0x9d41494bf5847a) (w 0x99c0f44bf782fe 0x19441584bf98356 0x2ff6324854897f7 0x2ffe2f686490aa1)) (q (w 0x300619183290dad 0x682601c0390311 0x301629e8541045e 0x2d9a603c5171091) (w 0x5243aa4b678ac2 0x254c58a4c0982a2 0x2d43614c0b8402 0x3143624c0d815e))) (q (q (w 0x13d625984f4981f 0x30462b285771145 0x8025acc91516b1 0x19e410e8c138596) (w 0xbcc4944c158cfa 0x42c03c848085e7 0x301e2c18c069253 0x180260bc20d0cdd)) (q (w 0xa0a60cc2490812 0x1a3260bc2f1182e 0x210c3c84c1b89b6 0x307e23e87d0983b) (w 0x1e42610c1571789 0x307e60f8c238292 0x1f52612c1490fa1 0x159c2ac87b517d2)))) (q (q (q (w 0x30a612e8a9a984f 0x1c22615c36f08b9 0x3345224c2d81da 0x9cc07880ed0e12) (w 0x30c60ac8a5a985f 0x1f22619c5ab0a41 0x16ac5574c3588f2 0x19b261cc7d5186f)) (q (w 0x3243b78c3b85da 0x1a1461c8c2f147e 0x176429f4c39857a 0x27fc0dd4c3d8fb2) (w 0x1f8c22f857f0b1a 0x127c3468c3909a6 0x292c15a87d1061a 0x1f34329846b0536))) (q (q (w 0x190c2aa8273087a 0x19b261cc2bd185e 0x31062288c3f892a 0xa542948c4385b6) (w 0x30e43e480d117be 0x14a615e82730c86 0x19140688c430529 0x1f3423687c49873)) (q (w 0x30e43e4843d069a 0x14a43ea8523068e 0x15541398157057a 0x191406b8a7a8a53) (w 0x75c48a82b09887 0x1f740aa8297131a 0x311615d864d04e6 0x311e3b781410f21)))))) (q (q (q (q (q (w 0x1f740aa82bb169e 0x191429487ef0c9a 0x312606a8c46969f 0x263452a891514bd) (w 0x9cc3ee81551892 0x310252fc6450c9a 0xa5c4c682db16da 0x297c38480c5052a)) (q (w 0x191429487ef04e6 0x297e3e482bd169e 0x1f425a7c4770f91 0x29043538b6d829e) (w 0x6d45a089670ede 0x24542cd85970562 0x1f740aa898d148a 0x343268c1f04e6))) (q (q (w 0x191452f80d7188a 0x2d3c29487ef0f92 0x1c843634a41857a 0x96c1f780690bd2) (w 0x73429f85410e43 0x18142c287d91536 0x55c004800502b2 0x297e1c8855503e2)) (q (w 0x297c5a7cc290fc5 0x1f8a52fc5290aaa 0x163c2c887d5186e 0x297e2aa8a5f0f6a) (w 0xad406681ad0e11 0x9cc6178be917ca 0x30de0ab89f897d3 0x1dbc61dc4ab1875)))) (q (q (q (w 0x190c6178a551302 0x297c3e28c370faa 0x1fbc2aa87dd02aa 0x14a615e8a410a52) (w 0x30dc3e285891879 0x1f32520c55502b2 0x30dc61887c908ca 0x161c3ea87c50fb2)) (q (w 0x297e2aa858d0b22 0x244e489814f0edd 0x14a43f582bb04e6 0x3126250876e9883) (w 0x1c240d680f10569 0x193462280bf019a 0x14a43f5863f04e6 0x160c61e4c458576))) (q (q (w 0x31143f78a410faa 0x297c3f18c410f92 0x113a520c55502b2 0x28fc05580c91892) (w 0x30c41c987cd0ca6 0x15fc3e287d90a82 0x1fac31f858b185e 0x73434282bd0a52)) (q (w 0x9743f1815702b2 0x29043da85551536 0x16ec39186c88727 0x148c61b83cb00d2) (w 0xe4c391c7d5155e 0x2a6c0e6825d04b6 0x55c004800502b2 0x29043da852903da))))) (q (q (q (q (w 0x244c3e443938aaa 0x14a43f582730726 0x246c0ff4393857a 0x1a8c52e8a4915e6) (w 0x18fc13987dd02aa 0x6dc2ca41ff8cae 0x3c452a82b5030a 0xa5414980bf0e12)) (q (w 0x9cc3ee8155006a 0x7fc326863f183e 0x244e29487eb057a 0x30bc15881b50b29) (w 0xc044a48a55122a 0x1fbc32681ff1226 0x1f740aa82bd0726 0x14a43f58c1f04e6))) (q (q (w 0x2d4c30e41ff9482 0x1439143938fb2 0x7b60f681570012 0x7b42df857f0725) (w 0x1d5c21c84750f92 0x2a6c0e6824b04b6 0x55c0ac86050d56 0x1f4429487eb0aaa)) (q (w 0x7b62aa8b4f03fe 0x280c3e484610f99 0x1f543e287d9186e 0x5642c685910b0e) (w 0x7fe0ff87d10aaa 0x1f8c2aa81591879 0x7b43da8c450fde 0xaec0668a7c8727)))) (q (q (q (w 0xad432883928b2b 0x1c240d680f103fe 0x165415d8273017e 0x14a43f581ed0f6a) (w 0x7fc4888c4683ff 0x1fac0f687b50576 0x3c461641ed8a52 0xe4e21e87c883ff)) (q (w 0x14a632987cd01a2 0x30c43e2807b0215 0x309c32987cd0576 0x1f9c29486510fb2) (w 0x33453d4529983e 0x9cc311852903fe 0x310c1c945298576 0x9cc07a81ff0f9a))) (q (q (w 0x84c60943938576 0x5f403a829103d6 0x1f12391c7dd02aa 0x84c5ae81eb00f6) (w 0x1fac3b7830b0956 0x1f2431f89850596 0x5545ef82970522 0xa6c52581ed0fba)) (q (w 0xad40d787d90ab2 0x2fa43ea82730726 0x307c3f382bb0a52 0x80416980a89227) (w 0x1c8c384891302f2 0x292c0f687dd02aa 0xe4c15a81ad0536 0x1c8e15d852904e6))))))) (q (q (q (q (q (q (w 0x2fc489c0cd0e11 0xad40d687231483 0xaec13985290726 0x10f40a488da8727) (w 0x3643c884ed0d06 0x1f3432687ef055e 0x14a632887d90ca6 0x56415689c90399)) (q (w 0x309c1c987b502ae 0x307c3f386510fb2 0x1c8e276868c855b 0xab4294830d0f22) (w 0x193432987ef0f9a 0xcc439187ee855b 0x9743904529861a 0x734618853f0a82))) (q (q (w 0x140ac89c11536 0x1f640f881570012 0x15cc29482b1036a 0x3d43e68c2f0faa) (w 0xe4c3da8a4b0f22 0xab41398c1f0fce 0x260da8a08800b 0x154405280571225)) (q (w 0x19440da8a471496 0x7c600281ed04e6 0x16a156cadb0f89 0x7342a0805d06de) (w 0x7fc38482af048a 0x55c0ac80bf019a 0x7c43ec8567000a 0xe4c3da8c1f0fce)))) (q (q (q (w 0x16c0d98a4080b7 0x1f42002c2bd000a 0x1a24233879109c2 0x2b7c2a487ef0bae) (w 0x1f5428b8651070a 0x1f142b387d90ae6 0x16e2bc87e30afa 0x136c3e484710fa1)) (q (w 0x17b43f78689087a 0x198400e41f18bae 0x6142e087090402 0xd7449b852d030e) (w 0x1f740aa843d0f92 0x15e43f18643000a 0x15241c1854b036e 0x7b42b987d50a2e))) (q (q (w 0x1f642be87c50ca2 0x1ed460f87e70ace 0x19440f886370726 0x1f142b387d90a2e) (w 0x1f342bc87e30afa 0x15cc3ea864300b6 0x1f9c0f683930f6a 0x26a002c273183e)) (q (w 0x1d5c5b6805b8872 0x1dbc12e825b0fc6 0x92c52080c900a6 0x5640e6805d1536) (w 0xe4c3da800502ae 0x42c15e8273056a 0x55c0ac81cd00ba 0xaf41c987b5000a))))) (q (q (q (q (w 0x1ab42df87d480a7 0x186c2d4847b0a42 0x96c3ab84370c3e 0x1f142eb85d90fc6) (w 0x1f343ec8c310a7e 0x193432986510fde 0x2a6c12581ed00a6 0x140ab8159183e)) (q (w 0xab2029c3930f6a 0x56429f8c310bae 0x18643538c2482ab 0x1fbc0aa87d90bda) (w 0x96c4e087e30eae 0x14842d4824b04ba 0x3d43ea87910f9a 0x55c15e8053185e))) (q (q (w 0x1ed40028a9b03da 0x145c56f40058726 0x5562bc8c2880a7 0x5662f68649132d) (w 0x1ef45c483170f21 0x145c56e4005800a 0x7c61e5839683db 0x1a22156c3db06d1)) (q (w 0x15c459b438389b6 0x10041c74393869a 0x1bc08545298a96 0x9ec38446ad81e2) (w 0x1ab408582b500ea 0x30c2384c651035e 0x30843dc47218aca 0x87c2e84723800a)))) (q (q (q (w 0x55c143475787c2 0x19f23c8c0050f72 0x13243b747d58986 0x1f7616d82e70cfa) (w 0x1ee2489c43d1869 0x1f7631e80050fba 0x1fbc26d83390d19 0x1fac3ee86570fdf)) (q (w 0xa0c21e87c90e46 0x1f7600287b902ae 0x1f243ee84750fa1 0x11d43e447dd887a) (w 0x1fc60449c9887a 0x1c843ec870903fe 0x132423b81330f8a 0x1c8c3f582e70ede))) (q (q (w 0x1e44055843d0f92 0x27243e8828305b6 0x143dc89130fce 0x30743de82bf02ae) (w 0x1f8c35187ee83ff 0xa0c0ff87b502aa 0x55c3ee89c90fa2 0x244c3f387230fd6)) (q (w 0x22002c0050f72 0xe41b440098ca2 0x55e2e3867e82ab 0x7fe2e2842f0c41) (w 0x1f34611846b0fa1 0xf845dd4005800a 0x1c863068ac08e13 0x14fa0acc6a302b1)))))) (q (q (q (q (q (w 0x156456747238ab2 0x1e463248a848edf 0x2c723dac6431301 0x1a8c5e547b98c76) (w 0x1f162c38bf88f7b 0x2f923e4c64317ed 0xafc35647cd8582 0x1f462b689f08d5b)) (q (w 0x14823ecc64b1619 0x129c5a247dd8ab2 0xeee1dd89648fc7 0x2a723f3c3b91019) (w 0x193458847eb8b3a 0x20363228b408fdf 0x2ac2489c6451715 0x192c50f49658ad6))) (q (q (w 0xfd627483f49303 0x15424e4c64915cd 0x1f322a6c54d0c5a 0x157454a455184ee) (w 0x27c62538af88f9b 0x22521fac40f07e9 0xeba504c5670ae6 0x2f2250fc497093a)) (q (w 0x2e6c56a4a418986 0x35418184c90cfe 0x292600e8b20948f 0x7741d2861f0bee) (w 0x62c2e8836b03be 0xa54100803907b6 0x19640ad821b08a2 0x19fc2d386330cb6)))) (q (q (q (w 0x354181890715aa 0x2daa01cc63d0992 0x1d5c09941df943a 0x1a5a2d3c67f074b) (w 0x189431185f909f6 0x27c56789448bef 0xa1c1418227058e 0x66415082a50396)) (q (w 0x81c1414227800a 0x89e0cc82270396 0x89e1138023050d 0x25023abc171050d) (w 0x1a9c5c649458d4a 0x29ee0cc82a494bf 0x62c098800f022d 0x12ec48341318d3e))) (q (q (w 0xf640aa4a7d8cb2 0x2a6e16382a0950b 0x14f254ec2290a7d 0x2a1c1cb4aaf86ee) (w 0x2b061608b56950f 0x2b6e03781ad03cd 0x13c256ec5731011 0x147a278c6f90e66)) (q (w 0x117a399c34b0b5a 0x37c1524ae78c96 0x2c3611785ea95e7 0x1435986cb016d) (w 0x138426e88829623 0x1e8426d87b2963b 0x15c442b4b1d963a 0x1f82541ca831132))))) (q (q (q (q (w 0x5343b64b2181da 0x51c3a9414d8eaa 0x27da0a1c14d0286 0x19242a981478b46) (w 0x168e1748bf2829b 0x14524fbc4c30d01 0x184a59bc42f0982 0x1faa5a0c225045e)) (q (w 0x2d1630786130412 0x3aa5a7c2eb0cd9 0x2d4e15182a1008a 0x1b5a5abc4e30d11) (w 0x2d7600284e309d2 0x11425b5c571072d 0x1435d4b6d8c4e 0x27f600289fc8d77))) (q (q (w 0x1aca0cac0050329 0x1400546b3800a 0x1ade00286b68017 0x1b0a4a1c0051285) (w 0x1435c46c3800a 0x1afe00286be8d73 0x1bf237dc0050df5 0x1437b46fd800a)) (q (w 0x1af600286bc8def 0x7ca379c0050de5 0x1453941f3800a 0x2c4e0028b1294e7) (w 0x2c1236bc0050dad 0x1417b4b05800a 0x2e260028bee85ef 0x30325c5c0051801)))) (q (q (q (w 0x122c2804005800a 0x2e6e232887e971b 0xd2c28f4bbb88f2 0x178c4514bc98dae) (w 0x1bc40d14bcb8bbe 0x1c6c3964be58d7e 0x7b62c081ec97d3 0x275e32a8bbb13ad)) (q (w 0x152a5f7c8c70569 0x2fce28b81af0b06 0x2fde43a816b0ff9 0x2fe610d82110c35) (w 0x1ba2600c6b30d8d 0x682606c1750d7e 0x184a0d0c6f70dde 0x643f04c13882e))) (q (q (w 0x3076445801d0026 0xe5a60fc6c3075d 0x1882610c40d06e2 0xbc0f14c238b7e) (w 0x18cc4904c2583d2 0x87c10e81329243 0x25fe0ae897e984f 0x12b2525c2bd1495)) (q (w 0x3032614c6f50e56 0x303614182850052 0x177c34483e90c1d 0x23d635b88f4985b) (w 0x25e2617c16f0505 0x27c5884c318576 0x136426a871e986b 0x30f611485e6986f))))))))) (q (q (q (q (q (q (q (q (w 0x291606682bd1489 0x26ea620c9150d41 0xd2460f4c4585ce 0x2f763288bdc983f) (w 0x2842621c2bb1885 0x19445f94a11831e 0x3126027838e988f 0x742625c57f0a95)) (q (w 0x1642a44c4d82d6 0x3d415a4c4f8a96 0x314e0cc82a098a3 0x73a62ac5b30dad) (w 0x2e141594c578332 0xddc1cb4b858562 0x316e324869898b3 0x1ad615c836f0d69))) (q (q (w 0x14b262ec6510aa6 0x21a2601c52f1806 0x3c41c74869887a 0x318623d838e98bf) (w 0x1eaa43dc46b10f5 0x82c37947ab8292 0xa042274c638dda 0x319e13982b098cb)) (q (w 0x31a6105820f0a41 0x31ae16e82e50df9 0x18a41584c6d943e 0x222c23a886898df) (w 0x14ba434c88b10f6 0x1b0c38c487b8c82 0x31c617586d69117 0x255a3d5c7ab10d1)))) (q (q (q (w 0x30040344869869a 0xdfe1bf854080d3 0x19a2600c6e70ded 0x1bf43a54c738936) (w 0x31de2ee86d698eb 0xa2263cc6bf0de1 0xb6c19f4c7b82c6 0x31fe24c850c98fb)) (q (w 0x2dca640c49f0725 0x2d4428f4b7389b6 0x178c3444b518a46 0x1af439b4c8389be) (w 0x321e35f8b04990b 0x59e0b3825503a1 0x148a55fcabf0841 0x1a2a1aac16d06aa))) (q (q (w 0x65c35c4c898626 0x1852646c6f71917 0x97419f4c8f84ba 0x324e171866a9923) (w 0xa6a64ac3c70b79 0x15c1c74c978576 0x25961a689649933 0xbac64dc259067d)) (q (w 0x327e1a58396993b 0x1852650c6f30dd9 0xf143074ca3878a 0x68a652c5b10cd2) (w 0xc4c37d4ca19942 0x97463e4ca7863a 0x30ae615814c98fb 0x1bda654c0e70d71))))) (q (q (q (q (w 0x7041504cab861e 0x67c1bf4cad867e 0x2d4c00586d486ff 0x32c61a7844e995f) (w 0x732659c20f0c29 0x2a3a113c16b044e 0x2d435c4cb5869a 0xfc41f48612996f)) (q (w 0x32ee0b681d09973 0xcfa65ec02d03a1 0x1a945484cbf823e 0x1aac18187d49983) (w 0x1c6c39684ae8fab 0x330e1d684ae8e5b 0x19aa662c49b0cd9 0x1aac5204cc78b6e))) (q (q (w 0x227c44988b51483 0x20b43de88329993 0x22aa665c8270eee 0x195c3c74ccd8c1e) (w 0x333e47d8b5b0606 0x22a2668c2610c29 0x334e15a86510c9a 0xa2266ac59d1339)) (q (w 0x331a66bc16b05ce 0x57452a4cd985d6 0x1eac15e827319a6 0x336e17f8a8a99a7) (w 0x244606482bd1221 0x2472593cb270a99 0xb7c3354cdd857a 0x338612e8a9899bf)))) (q (q (q (w 0x32f25f3cbe70ded 0x6dc2a74cbd804e 0x1b6e01186da99c7 0x3396011802903a1) (w 0x183a673c27319b9 0xa22674c3e707de 0x1a3a675c16505ca 0x5944624ced8bc2)) (q (w 0x145c5fe48c582d6 0x22b2677c57f0bda 0xae2678cab305d2 0x126c38f4cf38c9a) (w 0xb8c1414cf5894e 0xc4418d86f699ef 0x330e1d58cc299f3 0x33ee09d81350591))) (q (q (w 0x33f631d86770a69 0x33fe05a8169050d 0x2232680c3cb0cdd 0x29ba681c6a50d46) (w 0x16fc47d82db18f6 0x26c64d880a894df 0x121439683cd1945 0x5741584c7b9972)) (q (w 0xbbc1444ca382be 0x17b462d42ef82ca 0x145c2f68c4a9973 0x17c1cc4c4b8c92) (w 0x1b7c0a94d0586f2 0x3c43f046df8df6 0x3426318852c9a0f 0xa8a685c57f0a59)))))) (q (q (q (q (q (w 0x2f0c4594d0d81be 0x342e28b8d0a9a1f 0x2072100c7ab0401 0x1eac3b8481d8f56) (w 0x25f63d5897c8ee3 0x26124a9c7ab12a5 0x1eac4a349858f56 0x17563d585d4928f)) (q (w 0x252248ac7ab1229 0x1eac52e49498f56 0x29563d58a5494bb 0x4a4aec7ab12b9) (w 0x1eac00c40138f56 0x763d5801c8033 0x20323f7c7ab0fdd 0x1eac60a480d8f56))) (q (q (w 0x2d663d58b58982b 0x2922605c7ab1815 0x1eac6204a498f56 0x1eae3d5897e9883) (w 0x5da456cac91159 0x3b4683497f841a 0x23d604f88f49a23 0x1fc43f28c4b0fb5)) (q (w 0x72a689c15d0fae 0xaf414a4d1592fe 0x2214412864304e6 0x346618a86fa9a2f) (w 0x28062908a010cdd 0x346e022803f039d 0x1a041f08c270ba1 0x1f0268ec13315ee)))) (q (q (q (w 0x2f0a68fc013003a 0x5043c04d218bb2 0x34963d189111a47 0x18fc68e4d27904a) (w 0x280268ec3030cae 0xfa41cb4a018b56 0xfc1cd43ed87da 0x18bc13a8a709a53)) (q (w 0x30165678c049a57 0x2ef201dc07f0075 0x81419f4bbd8b06 0x1bea696c283181a) (w 0x1dda697c2dd05ca 0x743cd4d31829e 0xa5a699c0190026 0xa5a69ac15f02b6))) (q (q (w 0x1e9269bc63f1a56 0x210c3d94d398282 0x20c04285d09a77 0x307269ec1330d02) (w 0x171c485867f0976 0x1e0448a85f312a6 0xcc468187d3111a 0x5f46888a549a7f)) (q (w 0x336a6a0c7d302f2 0x261448047b58f6a 0x3372480c331122a 0x3c44824cdb835a) (w 0x2f406387e0920b 0x99c136820099bb 0x351637181749a87 0x30c6321817f1861))))) (q (q (q (q (w 0x34f26a3c4531639 0xa54148863302fe 0x22a6a4c63f0606 0x1f5469e868107c2) (w 0x4cc148863302f2 0x32415b8ac11726 0x1f5631f82c10606 0x2a444cb84050a01)) (q (w 0x1a8c2e3881c8a03 0x7400c801e903b 0x24743df4ac18026 0xe723dfc15f02ba) (w 0x9cc66d491d8816 0x350418082929727 0xb043e9827314aa 0x2946834cdb8c7e))) (q (q (w 0x350466d8595052e 0x165631f82c104e6 0x2d6a617c2e5185d 0x336e32b888d1a06) (w 0x1862683c27b17b9 0x34f62c385ed04da 0x347a6a0c2bf0f31 0x17743094d1f8032)) (q (w 0x35361398bdc9a97 0x353e5ee86351091 0x8ac0d14d518b12 0x22c31982309aa7) (w 0x4cc14a8d4902f2 0x22e15b863f0522 0x292a118c5a90a49 0xd3c60f42b78ca2)))) (q (q (q (w 0x35262f0868a983f 0x1944603880b17e5 0x3556106828297e7 0x355e3458c3d067d) (w 0x1aac6acc4270a29 0x357660387a69ab7 0x18426afcab9067d 0x161c6a74d618bc2)) (q (w 0x16fc31d8d089a9f 0x3542684cb5b0b1a 0xf141cb490d921a 0x35461a6851e878b) (w 0x14a42a74d63912e 0x3596405854a8a53 0xac40f082131229 0x27043d74d678c9a))) (q (q (w 0x8c0158a8c9ad3 0x27364e688149ad7 0x2052529c4d314a5 0x31240f44d6d8292) (w 0x35c60bd89909adf 0x1eba6b9c5f10a95 0x6a40f44d758292 0x35d44474d7784ce)) (q (w 0x39607287ae9af3 0x2d6a50bc303142d 0x16342974d7b8d56 0x17341004d7d8b7e) (w 0x28ac4c882009aff 0x7ac11b89490f92 0x26d442747c983ce 0x19be535866e9323))))))) (q (q (q (q (q (q (w 0x2214535c1490f49 0x3244c282909b03 0x1ddc0a788249b07 0x361e0a787849b0b) (w 0x1d926c4c14f0ef5 0x175c2a54d8b8296 0x53c3c44d8d8d16 0x5fc48b87c89b1f)) (q (w 0x358655c8d608f93 0x14cc29780370559 0x18b43178297055b 0x364e18e868c9b23) (w 0xa4413a81790401 0x16c462a4d95852a 0x12d4260801c98ab 0x3666117868a9b2f))) (q (q (w 0x366e30a83eb0c21 0xd126cec47d1119 0x1f246be807500de 0x367e0bf85510b1a) (w 0x36862fc86491289 0x22da6d1c5171af9 0x350c6b74d699ad2 0x353c13c88c70802)) (q (w 0x357a5eec1af17ba 0x11341424d4f863a 0x2d861a38b609abf 0x273a6b7c5f9071d) (w 0x27043d14da585d2 0xd0a6d4c8931b4f 0x26b44484dab93fe 0x133424781289b5b)))) (q (q (q (w 0x36c642187a29b5f 0x1b5a0dec2370379 0x16e26d9c4a70936 0x2e7c67c4c85990a) (w 0x36d60a487a6973f 0x106c3094db7910e 0x9e40a388c68837 0x1b94364414797f6)) (q (w 0x34661878d189b73 0x2f3a5b4c31f16d1 0x36ee17e89531a86 0x36ec3dc8d431799) (w 0xe725e6c58d0b7e 0x10543964dbb80ce 0x36fe421879c9b7b 0x347e25984bf1a3d))) (q (q (w 0x1f926e0c9530cf9 0x68a6bec15b1afa 0x5a44624c6398c6 0x370e0188128918b) (w 0x195c34c84051521 0x262634f89889b8b 0x371e0ac85c71229 0x37261af81870a65)) (q (w 0x372e3ff85731109 0x20025d4c63b1751 0x25343fc4801946a 0x2b7656e889e946b) (w 0x1f1e3e3807b122d 0x368a48bc5fb0a95 0x226d1c64302fe 0x35942a74dcd847a))))) (q (q (q (q (w 0x4c00c87409acb 0x171c69e4dcf803a 0x8043d589169a7b 0xd6c4a749178c92) (w 0x37462e38200929f 0x2fba6e9c1b512a5 0x44c2494bef8ca2 0x17bc5c741138c4a)) (q (w 0x2e3e11b86188927 0x254c18285f516b1 0x375e2ae85209bab 0x14ba5c7c243171d) (w 0x1a026eccc03042e 0x27f26edc6590976 0x377634686890626 0x2de26efc4c311e1))) (q (q (w 0x17ec4a94b798afe 0x17ec5ac4de196b2 0x37861828de09bc7 0x265a6f2c14f0f05) (w 0x26644494de78c02 0x37ae35f8d2e9bd3 0x35fa6f6c9b71119 0x132c33c4d7f8cb6)) (q (w 0x29e43cc4def8b96 0x19f46bf867e94f3 0x37146f34d7f92a6 0x37c616583069bcf) (w 0x254c10085cf0cfd 0x37d62bd8c129be7 0x226fbc9b30ffd 0x176c63b4df98bf6)))) (q (q (q (w 0x37ee0b2828298ef 0x73a4c7c0c7131d 0x18ec6ef4dfd80be 0x2fb60658bec9bff) (w 0x310a573c4fd15cd 0x193c0f64c4384e6 0x29161398a4483db 0x3532482c2bf1209)) (q (w 0xafc56d4d4d8576 0x2bc63528af095b7 0x1cca4abc55d12ad 0x190c52347338ada) (w 0x7fe35581fe948f 0x35f2670c57919c1 0x190c6e44d7d82c2 0x2c1e3288b069b93))) (q (q (w 0x37ba249c5850925 0x157c5284def8c76 0x315e2b38c5694a3 0x21a2620c64d1881) (w 0x193c22f4e018aea 0x334e3428cd29c07 0x36526cfc2c11b3d 0x1a8c6ea4d95965a)) (q (w 0x35fe31d8d7e9bab 0x2402695c2731a55 0x7dc40e49018576 0x20763118d9083ef) (w 0x31da62ac59d18a9 0x67454e4c778b3e 0x22e181808a953b 0x1aea5eec58717b9)))))) (q (q (q (q (q (w 0x2a6463d46bb95ae 0x18fc18180c298f7 0xe9c6bb85d08187 0x8041ed836b0752) (w 0x86c0c58b2d04ea 0x11442958913001a 0x132414a86330d02 0xc0c06a82910c7e)) (q (w 0xe65238038874f 0x2aba1d4c63b1af9 0x130c3ea452b8ab6 0x244e31d8d9e8fab) (w 0x271a500c56b1401 0x5243b64a4788a6 0x20926bbc14f165b 0x2ec43d34d7d9372))) (q (q (w 0x19fc32d8dd09b23 0x2f6a6cfc9530cfa 0x2da268fcaf11a3e 0x18cc15c4dd189da) (w 0x18c43404e058c56 0x2f742008c989c0f 0x239a5eecc47180e 0x2aa447548e78b16)) (q (w 0x32662b181ca9553 0x1f322f5cc750bd5 0x86c09847cd8bae 0x29f433f8ad50cb6) (w 0x1246248812a8263 0xc0c2618131120d 0x4cc4c489f68263 0xc0c261863f074a)))) (q (q (q (w 0x358a098c1310d56 0x94c37e49078b3a 0x25246ca498984b2 0x29f62b987a493ef) (w 0x2b563ff85791119 0x31d6584891502b1 0x20164a688051469 0xe7e1cf83d106d1)) (q (w 0x145c5bc82171805 0x56469e8914946b 0x5843c84d3d8d46 0x23cc44347919a7a) (w 0x312c0e98a0691e7 0x16fc31d8b790d46 0x21044868bdc83a7 0x2d46f54841857e))) (q (q (w 0x281e16d8282921b 0x27da5eecdb11049 0x27de03d87c50c7e 0x18fc4a48aa50401) (w 0x15c42ac8852954b 0x21442b288949a7b 0x358e23d8d3d9a7a 0x5843f885ed1461)) (q (w 0x189c33e4a3182ba 0x9e448b4d958c62 0x6bc48a8bfb0c6a 0x2fce1238bf29c13) (w 0x382e0f782dd1819 0x214a706c70f1a31 0x692707c8570abe 0xdbc58f41a58082))))) (q (q (q (q (w 0x384621e879e963f 0x18f432b88c3119d 0x1aac35188929187 0x385618e8d489c27) (w 0x2faa70bc1690d7d 0x24da70cc4b3097e 0x63249bc5170b02 0x86e0f18c250436)) (q (w 0x8020f9c1f30e0d 0x131456047078472 0x2bbc33e4c25896e 0x266a70ec6571c37) (w 0x1ad270fc5170302 0xc342eb854d118e 0x194426d868d0d12 0x12f4261877c8d6b))) (q (q (w 0xd141a188489c43 0x2fce5f98c469093 0x1c7a711cd2f0509 0x389653984430e66) (w 0x2f62713c4450d7d 0x2fea5ecc2db067a 0x175c18685530c6a 0x1174344868d06de)) (q (w 0x12422e4e298ca2 0x24ca715c0e7054a 0x1ae2268cbaf09a2 0x13246e04e2d80c6) (w 0x18c46c64dc18c7a 0x641c74d8d8c56 0xd842a7854b0802 0x196c32c84510f56)))) (q (q (q (w 0x160c28b863d0c56 0x18cc58d8c5c8c57 0xd023d5cae90c62 0xd841df8019003a) (w 0x6d46cf436186ca 0x2c6e0d786b4877f 0xefa62ec1b51afd 0x161c58d43bf82ba)) (q (w 0x29cc1f787449c5f 0xd623a2c45d0d12 0x364c3a2470b8e16 0x19f41df87aa94e7) (w 0x27043cf43bf8992 0x230c6f18dc09c63 0x726f1c6570992 0x375448541118222))) (q (q (w 0x1e043e98de29c67 0x9741298be49c6b 0x2ebc510893301ce 0x1bdc37784d09c6f) (w 0x2ae40e081a289a3 0x2e41738cbf0506 0x1acc35b86cb0dda 0x2e271cc9330632)) (q (w 0xa0a71dc6b30d96 0x25a271ece3b0052 0x111471d496986f2 0x39062bd8ce49c7f) (w 0x39044b4814f1c7d 0x2ed43c04e4184ba 0x39160a0879a9c87 0x341e15f80ed1a0d)))))))) (q (q (q (q (q (q (q (w 0x1f82723c4751b51 0x7a724c0c1019e 0x32c7214e4b976a 0xa471b4e4d8156) (w 0x2ebc06f82850506 0x149e29384509c6f 0x2bfa555c0e71555 0xa471c4aff8dfa)) (q (w 0x21c271cc2850506 0x38c2727c43d1c62 0x391c7274e31887a 0x1b8637081529c9f) (w 0x2de2728ca0b0f3d 0x13242d34e538c76 0x57462e4e558196 0x1db4264867d0f56))) (q (q (w 0x374a3d5c4db0c7a 0x11dc2cd86b502ba 0x31760df876d1caa 0x53c62e8935104d) (w 0x31760a485391c6e 0x317662e89351131 0xe3a6e9c2db1269 0x28c42a9858507fe)) (q (w 0x38de00b815d02c2 0x28d62df857f1469 0x18da72bc19914b5 0x18da72cc15f02c2) (w 0x230c28c8307059a 0x56428084b717b6 0x1872166c6570c7a 0x1dda72dc5c70426)))) (q (q (q (w 0x37041664e5d85ce 0x265c25b85f50cfa 0xb3632b863d0a02 0x262a1fcc3f91cb5) (w 0x19641b0450183ea 0x20da4c5cb5b1a12 0x19fc2d48451068e 0x11440558a6e9a13)) (q (w 0x101430e4a6f8c7a 0xb326adc4271ab6 0x397e3e9864d122a 0x19345ac83f91281) (w 0x13dc5ca43f98be6 0x11441a3851e9cc3 0x233c2d4863d01a2 0x233646687a29cc7))) (q (q (w 0x6645014e65861a 0x221c73281589ccf 0x9a46c54e659cce 0x399442784250c3a) (w 0x398c25b8677183a 0x25242fa8b59104a 0x2cfc01c87810fa6 0x11dc42744259612)) (q (w 0x17cc5ac88251cca 0x1ffc44287d31612 0x2cfc57b84b7183a 0x22146e587ff084a) (w 0xd442914425911e 0x280a33bc57502da 0x28561bb845d142a 0x230c2298e5f17b9))))) (q (q (q (q (w 0x213c03d87c495ef 0x398c442857111e6 0x230c57b82c1154a 0x27b23e2c8850fa6) (w 0x224c3e28aa58992 0x12dc2628c1c8f8b 0x8026c5c98b15ef 0x196c6b88d43179e)) (q (w 0x262c2c685bf0c62 0x2f3e6088e0e9317 0x362a608c5d70a79 0x2aea5e6c7d3179a) (w 0x24d43ee834b18d2 0xd2e2b8816b12ae 0x89a4abc4fb1b41 0x258c48a42278332))) (q (q (w 0x109621288149b17 0x1f742d48dd311d5 0x18f46c08df702d6 0x19f426487848fbb) (w 0x200c49a82db05ce 0xb9c70d4da18c7a 0x18f43ca893505b6 0x372e42187a50cae)) (q (w 0x39726d0c6571b41 0x19f42e384c916b2 0x195c31e82db11d6 0x383c49a8df69c1f) (w 0x19245ca85ed1c6e 0x195c34284531b42 0x37926d0c7dd1b96 0x1f5c44a88271bc6)))) (q (q (q (w 0x1f746e58da1110a 0x36860a7876c8fbb 0x210c6e5c7970072 0x383e0a48dca9bc7) (w 0x109632a87dd084a 0x1f760b58ae1044d 0x14ac22185e30695 0x1e3c2648d088697)) (q (w 0x24d405582db05ce 0x18f44048add106a 0x27043ca4add93aa 0x2b841a589b495c3) (w 0xd2e30286651332 0x18f43cc83bf0ed9 0x36d449a82db0292 0x26644d9814f09b6))) (q (q (w 0x393c2128add0696 0x383c1a5cd81084a 0x205401c89ec877f 0x19f21a5c34b077e) (w 0xefe32b863d1ba6 0x10966eb81c10e45 0xd2a56ecce51c7d 0x1b6c5c4434b88ee)) (q (w 0x3640c78e049a13 0x1a0c52d830d0fea 0x200c3fc868d11de 0x77c22988071346) (w 0x296c0e182828feb 0x22a442e83770732 0x200e21487548ff3 0x35fa403c2690ea9)))))) (q (q (q (q (q (w 0x187418388070f26 0x175c0a888031cb6 0x1fe426d81490d12 0xd741b081df0fea) (w 0x9fc51a8a6f068e 0x181431e843d0cca 0x196c2df8bdb0a36 0x23ec16d8b5b0cb2)) (q (w 0x206c0a78cce860f 0x27043cb435d97b6 0x36823fac30706ba 0xd743fa80391382) (w 0x53c5774307860e 0xd2c183835d8292 0x18145528cda860f 0x8021a5c3070696))) (q (q (w 0xd2c6d4426984d2 0x24d440d4307860e 0x1dca1a5c89f1012 0x24d440c47739caa) (w 0x20641df88b48feb 0x32c3bd43bf9132 0x105c31e845108ee 0x8742e88c8f07b6)) (q (w 0xd2a1dfc3bf0b52 0xb6c40083bf119e 0xefe01c876c8697 0x5240a787950696) (w 0x20621a5c35d060e 0x22643c489350072 0x24d462e889486bb 0x19545e185d90f2e)))) (q (q (q (w 0xb6c0a7835d0292 0x1fe623b880e8ba3 0x1fe63fc893514d5 0xd743fc84170ba1) (w 0x200416d89b3029e 0xd2c0a4814f077e 0x53c3b9434b860e 0x174672a878886bb)) (q (w 0x38743b9ce550f1d 0x200e31e8149029e 0x105c19c83bf0ff1 0x19fc2d48c8f0d1a) (w 0x2bbc0a7814909b6 0x200c0a4814f0ba2 0xc1c400834b06ba 0x6645798e3a8697))) (q (q (w 0x66414286db1556 0x741a28cfc86bb 0x12dc00c801306c2 0x10f447644c5898a) (w 0x38ac70b82828ba3 0x26da3fccd19088a 0x37ec3fc4801860e 0x265c32687988ff3)) (q (w 0x233c2d486110bae 0x1fe4577825d0f66 0x15e419f830d1532 0x1eca3fcc79704ba) (w 0x14245e185d70d3a 0x53c0a487f909a6 0x9742bc833f061a 0x53c0a483bf05b6))))) (q (q (q (q (w 0x294464a86128ff3 0x390414248038bb2 0x1e9c49b879c900f 0x1bf439f8803100e) (w 0x1994141816302ca 0x2b6454c851b087a 0xd2c3fc831d09b6 0x1e5412e8579067e)) (q (w 0x1e5c16d88010292 0x5240a783bf0292 0x7ce11981f2877f 0x18f433e86570f65) (w 0xefc0a4814f15de 0x17443d587a68ff3 0x176464788ef082e 0x52433f86890b52))) (q (q (w 0x2bbc0a784db0af2 0x1fe44d98149029e 0xd2e1a583bf1002 0x27aa1dfc0d108a1) (w 0xd7441245d18696 0x175c62d8b59110e 0x205419f8611061a 0x16a42e887810072)) (q (w 0x1f4c21e88cf1186 0x97432b82db15aa 0x1ffc183888d1126 0xc1e1a58aa50696) (w 0xc1c1aec6851c8d 0x2a9433e43078696 0xc1c31e88930cae 0x940bb43078696)))) (q (q (q (w 0xd2c1ae83068ba3 0xd2e0688d16860f 0x1eae26480d51a39 0x42a3fccbe90961) (w 0xd44546480180d6 0xe945ce480380c6 0xdf429e48078992 0x10456e48958bb6)) (q (w 0x5ac41a88fd03a2 0xc0c2648ab49187 0x2c1446187970eda 0x107c1c887b315b2) (w 0x1c740a4850d02a2 0x15cc21e86650ff2 0x1a8c302814f1366 0x1dea20fc503060e))) (q (q (w 0x11dc55a48cf88ee 0x107e221841e91db 0x147a4d1cad7115d 0x143251ac3cd0792) (w 0x15cc20f8a3515d6 0xc1c35189a31366 0x230c47b441f8a06 0x28d62b98371150e)) (q (w 0x233c3cb830311d9 0x1c945828a351186 0x199428684950962 0x26cc2b9863d087a) (w 0x2b641d683ab1346 0xc1c35189990292 0x230e20f814f0a06 0x266446183eb0d11))))))) (q (q (q (q (q (q (w 0x140c18386a3083e 0x1eac16d87f4883f 0x195c3c480cb100e 0x1e5c68e88ce8feb) (w 0x110c3fc48c391ee 0x23b6286843d0cca 0x206251acce11155 0x323c41b87890f56)) (q (w 0x143447683cd0792 0x233a476ca350ae6 0x2ac41a4a51900e 0x230c49a82db14a2) (w 0x2bbc461c657087a 0x23b44db84170292 0x140c18386550d5e 0x23b64d9814f083e))) (q (q (w 0x1b0a528c47710ad 0x230c4b48803088a 0x125425887310fea 0x10f433281490a1a) (w 0xeb61d683ab0ae6 0xeb4206841114a1 0x53c20f86af11da 0x26cc28183070caa)) (q (w 0x114c3518b1c875b 0x2d046978934883f 0x1eac3cb47f592b6 0x1c743d687f50eda) (w 0x1abc26e84d509b2 0x53c20f8a350caa 0x140c1838573075a 0x16b464747ab9366)))) (q (q (q (w 0x107c26e87ab0f5a 0xc1c4d98573075a 0x29ac1d685090a06 0x1eae0658806875b) (w 0x1a3434482330bcd 0x1fd623b88048bcf 0x14d429885170b31 0x7441a385a902c6)) (q (w 0x97c0328a330c2a 0x11643a248038722 0xe74543806306ee 0xd1c34686890466) (w 0x11dc42e474588a2 0x23b60b18b789187 0x25a61bb8c0508b9 0x1aca519c0cb0ed9))) (q (q (w 0xe6c013844500be 0x12c41b88c210e56 0x116453944b18ff2 0x1eca22cc3770f1e) (w 0x32c351863d0e8a 0xe5c1ce806308b2 0x199428684b10792 0x26cc0a78149087a)) (q (w 0x140c18386a31346 0x1e1447681d088b3 0x3a23a2c377072a 0x11142f388ef159e) (w 0x2b64582874508ba 0x1d163a489a30f1e 0x7440b18b790f4d 0xe543d98ad9160a))))) (q (q (q (q (w 0x268c2df863d06ee 0x34147168398872b 0xe542228451068e 0x1c7c36a87450196) (w 0x1034209871d0e36 0x53c0a4863d08b2 0x268c1d685bf1366 0x110c28183070d46)) (q (w 0x1c6c36a8744872b 0xf9420984430e3a 0x12542648c250a1a 0x53c0a4863d072a) (w 0x268c1d685bf1366 0x1e7428183070d46 0x5243d684770292 0xf3422184b0872b))) (q (q (w 0x199420b850d191e 0x1e7222cc14f087a 0x1c6e0a484b188ee 0x26cc1ca8ce108b2) (w 0xc0c2cc8c02872b 0x2e743168649060a 0x175c2d4830d0d42 0x2f0c6478bd9067e)) (q (w 0x13243ca87ad04ba 0x134c31e83910eda 0x142420f86af0cae 0xeb40a4814f072a) (w 0x12c428183070caa 0x2b8440443958292 0xeb628183070d46 0x11dc1d6857d1369)))) (q (q (q (w 0xe561ca87f5072a 0x48c1d6c1210509 0x11660588756883f 0x19f416d8e3d0509) (w 0x18f40a7876d0992 0x210c222843d0cae 0x210c3d986a31c56 0x1a8c69d45999bc6)) (q (w 0x8bc26845998b32 0x24cc18c82e50d1e 0x134656b8ad91c72 0xb322ccc8ef0b31) (w 0x1e4c3d987990c9a 0xcc42648d9e8e8b 0x1e4c3cc87450eda 0x53c3d986a30c7a))) (q (q (w 0x140c229827f0292 0x1a8c6e547458b32 0x1d163a281490f66 0x42c3d380d90d05) (w 0x1dc15f8e2f0196 0x52460487990eda 0x38bc3d34795829e 0x1b0407447f58f32)) (q (w 0x117402284450de2 0x1fd41bb8a5b12d2 0xe540df87450292 0x166638d80e98b32) (w 0x3892378c0211c49 0x35ac71d474586e2 0x195c35787728feb 0xa1426882db17b2)))))) (q (q (q (q (q (w 0x140c32a863d087a 0x12542228395037e 0x22c3b647738a1a 0x1fd43b987970582) (w 0x10f4543837706f2 0x105c2868495088a 0x52431e814f0f5a 0x388a1bcc3950b32)) (q (w 0x1d5c3b986bf168e 0x392c3c18787007a 0x33c06080cb11ee 0x1eb420b83790156) (w 0x166421e8445029e 0x35041ca40c18292 0x1e6c06c86f0819f 0x1dc3568d070216))) (q (q (w 0x1ea43cc87a50f4e 0xddc1b880cf1812 0x12541ca863d150e 0x1eb451984170a1a) (w 0x16640a480c1029e 0x2f6c3d940c18e36 0x9c4351861e819f 0x2bd43c784290be6)) (q (w 0x199406784c9184a 0x5240a888ef0b1a 0x33e0a780c1072a 0x195c2d486af0cfd) (w 0xb6c19e8bd90c2a 0x1fd42868285092a 0x10f471587ad082e 0x111428186550c7a)))) (q (q (q (w 0xde60a780cf0292 0x1324045c2c10115 0x1f222ccc7891032 0x1e1403b82c10b06) (w 0x1e5a378c7530eea 0x2a1c1bb86f10116 0x166420b850d092a 0x5240a8837911ee)) (q (w 0x18f421e814f019e 0x1e62045c0c1072a 0x2a1c1b783771aba 0x143424a876d0196) (w 0x3a40a487ad082e 0xe5431e808b029e 0x32a2045c71b0182 0x14ac45040c181be))) (q (q (w 0x167c66640cf8b3e 0x8bc5a640df8b3a 0x33c2958a030df2 0xe5c0138358819f) (w 0x2c3415240e98736 0x2d14074845b06ee 0x30dc37c870d0e86 0x105c26a84d909b6)) (q (w 0x116e18786f286f3 0x1666074870d186d 0x1e9c1bb8c9f019d 0x195c30286a3172a) (w 0x164c0c781e48de3 0x1d4e1c885391406 0xa8c68680e71c75 0x19242fd86a1061a))))) (q (q (q (q (w 0xa40b187530f4e 0x254c142828304ca 0x1324065880717b2 0x53c604876d00ee) (w 0x1e943c986f10f5a 0xe5432a863d087a 0x135426c84db09a6 0x195c045850909ba)) (q (w 0xb041d3876c8ea7 0x13743b9c797029e 0x1d4e3a983950116 0x38fa3bac2c1074d) (w 0x1f4099478786fe 0x16a448b83cf05fa 0x2ef42978d71068e 0x1e1c3d385170b06))) (q (q (w 0xa14141802902c6 0x2f6c3d6837917b2 0x53c3b684c90196 0x10f433287a90f26) (w 0x142426e83950c7a 0x146c32b808b0a0e 0x111435b407d8ea6 0xe6c01380670d92)) (q (w 0x9e1bb837f072e 0x13741ca807d0ee5 0x1f60458d470116 0x9942ff8249134d) (w 0x1dc18289531882 0x1bc4604876d0f56 0x140c3cc87a50f26 0x134c0a786570722)))) (q (q (q (w 0x137426a84d909b6 0x60401d43798a12 0x3b43cd836586ca 0xafc35680770216) (w 0x1db406587991812 0x13741ca8379029e 0x114c58e807d0116 0x22c26e84b10116)) (q (w 0x203c3ba877a80fb 0xde62bb885c8117 0x2e721bfc5770f39 0xb9c3c784c90c56) (w 0x275414180ab05b6 0x145c6b88453050e 0xf3e1ca807d0aaa 0x27da26ec62d1b89))) (q (q (w 0xb041c880d10f8e 0x18ae23b8d3c8bff 0x13245ed89d51185 0x111426846f1919e) (w 0x2f6c45484db1c56 0x10f43c288170992 0x1bc2268c395037e 0x18ac0a784d10aca)) (q (w 0x159438d44d180fa 0x244c26846f19052 0x1f41ca862b0de2 0x524540807c89a3) (w 0x1bc41c884b08de3 0x275440d46f18292 0x11dc5bc8163079e 0x18f437881d30b7e)))))))))) (q (q (q (q (q (q (w 0x13440a48799072a 0xf3e2b8878283a7 0xb042ff83a70116 0x74c6d1827f0aaa) (w 0x1f41ca814f09a2 0x74e1bc88b48117 0xde63bd85770f11 0x1eb2268c477179d)) (q (w 0x52423b837f86fe 0x14b2045c07d0116 0x145c70f83a91082 0x18ac03e45ff8b7e) (w 0x131410b8df08c57 0x23ac26482cd07f2 0x18f432686a317b6 0xb3630283a90b7e))) (q (q (w 0xfe6454856510b9 0x22c1ca829d0f29 0xb341fc89b509b6 0x140c1ca808b0c56) (w 0xb3623b807d08a6 0x25246a181a703c5 0xaec0bf8c3105f6 0xe5431583a9059a)) (q (w 0x1814045807d0aaa 0x155458d8a7e859b 0xb343c8807d08ee 0xb342ff83950116) (w 0xe5431e84530c0a 0xb36045807d0aaa 0x131616684d100f9 0x5c482891517e5)))) (q (q (q (w 0x10046b88477071e 0x1bc46238c070a2e 0x155404582cd098a 0x1f6229839500fa) (w 0xc1c045cda71c25 0x1a0a166c47500fa 0xe5619f813b027e 0x184420a844318ed)) (q (w 0xb9434085a9191e 0x9741ca82db05ba 0x223432b863d0f46 0x1e8a262c07d110e) (w 0x13243c082e7072a 0x221c446825d098a 0x1ffc427881500fa 0x195403e83070d5e))) (q (q (w 0x1e8a166c2cd100a 0x349c0cc84c5932a 0x221c3ff82cd00fa 0xb3623b847500fa) (w 0x1f142ffc07d1b4d 0x22e03e808b00fa 0x1ada315c07d1b61 0x11143b786ed08b2)) (q (w 0x370434189690f02 0x2d6434b81f509a6 0x195c3e9852b0bae 0x236c03e88250c9a) (w 0x6fc21e8595102a 0x1e8a22cc07d104a 0x18ac22c88931ba2 0x2214166808b111a))))) (q (q (q (q (w 0x1e0222cc07d11e6 0x1ccc27846f1900e 0xc5c14f86830886 0x22544448a03119a) (w 0x2214446843d11b6 0x1f404586af0d0a 0x134c34144f18caa 0xabc35080d90ea7)) (q (w 0x85410d476f8c9a 0x1e0426489530d02 0x245419887a30282 0x280c2eb818f0ede) (w 0x18f42c9884f0a56 0x22143e982cd0caa 0x165423b807d0cae 0x1abc2788825057e))) (q (q (w 0x23cc045865508b2 0x22e23a82cd00fa 0x27b210acc791809 0x35ea10dce13179a) (w 0x18141d484bd1316 0x278210dce130436 0x304435043a980fa 0x33e4377896909a6)) (q (w 0xc341bb839504b2 0x185420a8a7488b3 0x2e7437785a912d2 0xb94697878119f2) (w 0x116416d833705ce 0x209432687a30636 0x1f444481bf0752 0x1f446643378cae)))) (q (q (q (w 0x3b41b287e08753 0x5143b280770216 0x5043c08e49057e 0x2e721b2c9050f46) (w 0x1e8c0a08781060a 0x20941b289150b9a 0x11dc42783370752 0x1f4c44688930cae)) (q (w 0xb34045807d0436 0x1f410d84d108ea 0x11d42ff808b059a 0xb041d389ec8117) (w 0x1f4166808b102a 0xc14110408b88ea 0x11d4443421b8106 0x1bc2045c08b00fa))) (q (q (w 0x393414182db05ce 0xe3a110c88502d6 0xb362a4854b00b2 0x2052110c6570441) (w 0x18ac41282211a4a 0x1ffc18388931c26 0x1a14727422180fa 0x88603e8221066f)) (q (w 0x11721b2c07d13d5 0xcfc09d813f0e8a 0x221444487ab05b6 0x2b9422843a980fa) (w 0x213c1d4824b03c2 0x1f84010807508ee 0x1e4468187a30d5a 0x38d415f81af1a0e)))))) (w 0x1324065862b104a 0x224c32b83650f02 0x22c03e82210c7a 0x88623a807d066e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1842018980395655174),(4,8781695141208258961583),(5,220453289377796),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(19,257522661221307970811783872528),(26,9002857885867424759941),(28,1153060607123431581),(29,59243416400319521383055493),(41,9408924972111030313161),(45,8892344050210917433480),(52,2656412220204165152772),(62,1139527811834060887),(67,66498963782544987180384389),(69,1139537163857109079),(76,8892267488467496321164),(96,1787976884513071108),(97,1139511872942481555),(103,38217860739756093822885803305158148169),(111,131948576833616),(114,1116958684124471319),(116,802216581217963559589350285382),(134,14499546182396724600850),(136,75566055071188231870718099),(137,9039904516195933970589),(152,76472970819332340091953300),(161,10470162529),(163,5172588922931881048809895034667170),(166,631419243840446821342454792354),(170,954875284611965093),(171,9445872508950931800237),(172,1148557009375518910),(179,468429889603969032),(185,10773132750418941878276),(186,10773348923201055662084),(187,10773348927599370608644),(193,828761848849604741),(196,810742502202318980),(197,1026915284316102788),(198,1026919682631049348),(202,262474420308376188456381071364),(208,262460819745340580137078677510),(209,10847144907794660253702),(210,10847144912193109417993),(220,819750800968704134),(221,1035923583082487942),(222,1035927981732978822),(233,9372026963314640625769),(239,1035937876733272169),(246,1071983720276877513),(248,4021858626415561875526),(249,311994441502403637526588129310),(251,631425893485956101556803969174),(255,9335137996365679403184),(256,102266259734690),(266,2109625635586060784199745228816388),(269,76473265746556739388678289),(272,1139536064345481303),(275,32040371606481295364235305),(278,3691372559),(280,1067410293070004260),(308,8892168410377017901201),(328,846777897163456660),(333,9076653869361651949718),(342,604184865318429938479321612437),(343,855785096552431766),(347,1040432131384664214),(358,609138438975003871660595593416),(359,1135011022027194523),(363,1108019663919866011),(364,9445881518899099820187),(375,238715522013962260),(377,68725986730013),(379,307041168527758110209454997532),(387,77380587516760990008942679),(388,14227873876),(416,887298196832829572),(417,896305396087570564),(418,124804368744580),(421,67707705058170876512174134),(426,468429892288323589),(427,309519165997544756919897989124),(430,117106511970391),(432,1031444175731146949),(434,9335061424719673352221),(435,1026937276964864197),(436,954875284611965060),(437,1026932878649892996),(438,1026937276696404100),(444,8855337961076086874140),(447,1080973869852729374),(449,69826371133527),(455,963883583378350214),(457,455616642962588512646844817481),(458,3800421132487950204959),(463,954878033323925636),(466,72544293960510362747117716),(467,1139527816062607517),(470,51131317657629),(471,1837526928123871308),(473,923326993851793540),(475,932334193106534532),(477,77078319244940828349309135),(478,986377388634980484),(479,1098999269653250229),(482,3837341644433029382212),(487,8412417925680925843484),(490,9445818464106941358256),(502,468426593351049284),(505,38387453479846891496267846),(506,572019280922140745),(508,9371981927318366920809),(525,4169459613798484017169),(527,6241558557),(530,36574064813484140019458089),(557,14499618258134516482092),(575,136903425425480),(582,9076897086833824587954),(584,8228238769199542075532),(585,9076883578784056991945),(600,14294777886),(610,1008859098928046118),(615,1135030266232471708),(622,9445881522747726225598),(633,311992929939422362203222278174),(634,1139534415481462938),(640,12819284141),(652,15436906723),(659,73753219802647940008943764),(660,609136625549358436973267959942),(661,495452590638293065),(664,1062977070777794724),(667,69822679736361),(678,1071984270166769830),(680,125906229469331),(716,144297005566904261862805316873531551195206),(720,1135037413527748780),(721,572025878662799413),(722,3837386668332997222436),(723,633901773527669423098173825172),(732,13429734148748914294828),(733,13429788193594314162220),(734,13429788191944442740780),(744,10773348927599370608649),(745,1135039063399170220),(746,105015844151461),(755,13503588680687564865614),(756,13503584177088541343790),(757,311994441502579288907440308268),(763,9445881518349948297423),(768,1080995317645164718),(769,1144046262788145326),(789,9335061424719673352247),(817,1144052860663316666),(823,76169706035981390422179912),(827,55530236485637),(831,1153060608667254972),(833,463922444504735766),(846,1153061708313116862),(847,125355601207437),(857,213856219611140),(858,70126220757660545743331415),(859,216055242866692),(860,218254266122244),(861,4685977453961893494828),(862,1751958533056086060),(863,222652312633348),(864,3318039),(865,224851335888900),(866,815236205016940691),(871,3318037),(872,3350805),(875,32039854985043497118449708),(876,3350807),(877,468396903785209861),(879,262472304688200871703243620368),(880,1842025026166161424),(882,3219749),(883,3252517),(885,3350821),(887,3252519),(889,1769972931565568044),(890,1751958535203831884),(891,1783483730447679532),(892,1769972933713313868),(893,1819512527466643500),(894,1842030525603495980),(896,3350833),(897,468430990793433129),(899,860289795288826018),(900,138554573168781),(901,14315123807345938309124),(902,3252549),(903,3318085),(905,3187015),(907,3252551),(909,14294982728),(910,1824016129241759820),(911,1783483732595425356),(912,1639378441399312433),(913,544996034964398118),(914,3318109),(918,307041169819187842248950251548),(919,80273342496875),(921,62129185595465),(922,756685010740740136),(924,1026900988382969956),(928,900800198816596040),(931,954843394345042004),(934,1134987379439861884),(935,1143994578694602878),(936,1080944183911415920),(937,1004359347591520278),(939,55528894136325),(940,657604719426961424),(942,9445872477612233072813),(952,8523251547150365327510),(956,963850593599782998),(973,80273342496798),(986,544749234625593171526932471956),(988,9445872508951535780027),(990,9408979020804116619421),(991,1148519070989205558),(992,819735405523927094),(993,1035908187637710950),(998,1076416942568824873),(1000,563012082606874641),(1002,1139534412930949277),(1004,9408879931166014644374),(1006,3837386693622234521641),(1008,1008886589873487968),(1009,68726255427661),(1011,113811198795911),(1013,37480722248671019093557292),(1015,77078356138423475190014114),(1017,101708449873960),(1019,810728206269186100),(1024,828744804741554311),(1025,337600654307787727883238638994327031062545),(1029,1144046262788087982),(1030,64382089111547529435299997),(1033,117659824463924),(1038,611612505554079163135789801636),(1050,55528894308372),(1051,3984965149812410720297),(1052,138548934582325),(1053,1026930674324283433),(1054,1026915284316102793),(1055,604183654732200676539210301577),(1057,5838921759),(1058,1116972980930379896),(1059,8560329705973257527462),(1060,574474000446768720772995268740),(1076,3837377677628094717993),(1085,8707908163813708046500),(1093,179771359150084),(1098,508963939410436175),(1110,16912310364),(1117,69825297047583),(1118,779213455781740692),(1119,77380144857964065217847501),(1120,69825498374175),(1121,139652271947848),(1122,2576128480483544409433133333757958),(1123,1071984270166614182),(1124,69826572509246),(1125,8117549263472565567628),(1126,1008859098928103479),(1128,8744711522236567945300),(1129,9445872512251077689564),(1130,16710795336),(1131,6494042135699504857224),(1132,9408979022454189686972),(1133,6443139144),(1134,15100182600),(1135,4464621033075656753200),(1136,6443155528),(1137,123709420126280),(1138,15100198984),(1139,76473561187226685007274180),(1140,74357498236005668642955430),(1141,9445881522748867313852),(1143,8523595831),(1144,9408979022453115945148),(1145,8486529217774857560160),(1146,1992383480595245744132),(1147,81919253839900),(1148,828761847775805576),(1149,9445872508951536042172),(1150,3837377660034230853670),(1151,9002970478057333629075),(1152,631407152995754114171500994708),(1153,9408695262688423854230),(1155,1026879545892577353),(1156,9445872508950931939516),(1157,9445872508949925167261),(1158,262468980252908922211569647622),(1159,8781695141206178586793),(1160,139100503318685),(1162,1148522920622260386),(1164,1153060607593250925),(1165,9445872513900143747260),(1166,941309501624582152),(1167,9445872513899069612189),(1168,1153060608667254963),(1169,118207634505758),(1170,83021986971678),(1171,7932928714643804045462),(1172,614085967227608363417577095313),(1173,117658213949526),(1174,14362001437),(1175,14362574934),(1176,14362091606),(1177,8523276326),(1178,55529364168745),(1179,1040457422299799716),(1180,9076897086833690108082),(1181,1652879343401680972),(1182,277332120402588647808677019694),(1183,4949482416688577983912224267509798),(1184,9445881522749001547998),(1185,3911092592480805240836),(1186,9408979023553500029150),(1187,623995533130310267332200071364),(1188,1139514621721690274),(1189,3837233538248413872133),(1190,1080973869852729385),(1191,76473561146694288360972489),(1192,9335097462319832735908),(1193,1139514621251829917),(1194,13825794191),(1195,1148557008704381135),(1196,9408947497255791452338),(1197,508962286787174438),(1198,77075810226508334890238102),(1199,9335160520960953245874),(1200,8389042196),(1201,9445818464106941382829),(1202,4612231016111485395017),(1203,1148555905367113890),(1205,8389533741),(1206,68727060471853),(1207,4686036006802215632945),(1208,15905824860),(1209,73753035317191151377686620),(1210,8412616117598292582454),(1211,68725651382341),(1212,9002857885867559002276),(1213,9076897086831811059890),(1214,604184562976105403250623438998),(1215,10773389486384832880644),(1216,631424986680919950935784226983),(1217,454914145604149268),(1218,851279847053607069),(1219,4169419070955336572998),(1220,1842034377115516977),(1222,9002839869819446468756),(1223,990895282651799685),(1224,15034024008),(1225,117656267702335),(1227,9445881522749001547966),(1228,17046683745),(1229,8560320698775009263749),(1230,8389492789),(1231,7674638263315883761806),(1232,8892267487367984693388),(1233,17046528094),(1234,9224480056518695641235),(1235,4868332964281059952613237246247048),(1236,9076897086831676842162),(1237,138552828133500),(1238,16912449633),(1239,936835043887792261),(1240,628931272732684381089340489875),(1241,11275083816),(1242,13422567496),(1243,16107044961),(1244,12214607926),(1245,46733271146525),(1246,68725181423645),(1247,3691298847),(1248,8523538463),(1249,68727060865116),(1250,2039905),(1251,139652339761278),(1252,631425591586668718407550746814),(1253,16710901844),(1254,15033860148),(1255,68725986992188),(1256,103912238227541),(1257,139648446742625),(1258,69825498636343),(1259,16710811732),(1260,9003056068993060806820),(1261,4464621031974131597329),(1262,9003056068993060470893),(1263,32989040214047),(1264,123151745278007),(1265,1008859098928046103),(1266,123159530176599),(1267,136904230830167),(1268,136904231796832),(1269,15033171997),(1270,15033663584),(1271,123151745212454),(1272,68725181653069),(1273,69826572509278),(1274,17047216301),(1276,468429892288585764),(1277,68725181480989),(1278,38387490413869084560539692),(1279,9076694401758298259591),(1280,455616643811156765432519368796),(1281,463926292795432998),(1282,8117414164280978415764),(1283,12684009508),(1284,1035953266741813289),(1285,69824827285535),(1286,609136019573626447386241278120),(1287,68727060865084),(1288,9076870067985173766183),(1289,9076838540034976899143),(1290,4989928379747691696418005302566985),(1291,1139511872942538909),(1292,4169432575156343152648),(1293,8523251547150365376687),(1294,1035937873579024425),(1295,15053020599040051159118),(1296,69823015346224),(1297,8855401035659521876039),(1298,9076843046387410083975),(1299,9076870067985376133286),(1300,41211057936378048911392574108870181030),(1301,1022420481855627428),(1302,1022418282630906004),(1303,8781690634858913120422),(1304,1085495069048594558),(1306,131949516382249),(1307,8523224525002509566087),(1308,954832946366963796),(1309,1080963973643952151),(1310,4058752127208035786790),(1311,628947897897719350262158770324),(1312,9335137994716411764893),(1313,563009332753956893),(1314,125906363785349),(1315,139652204838999),(1316,981897982156251301),(1317,1107986125795221654),(1318,8523251547150365401238),(1319,117659959222405),(1321,9408965512751395758175),(1322,77075810226509984157679766),(1323,8892344050210917417096),(1324,8117414159882394960005),(1325,468430991934431270),(1326,633902378470018916152197423266),(1327,9408924968812025708689),(1328,73753367372096930460573897),(1329,9076870068535266418886),(1330,1135007172124975158),(1331,633902378211998707192077582498),(1332,1135033560404377661),(1333,15301640289),(1334,9261364533069014925476),(1336,77380661434359819607163062),(1339,9371972920119111884869),(1340,139650191056950),(1341,56628540153878),(1342,1026887242540720158),(1343,9371972920119112179817),(1344,1026930674324283422),(1345,1080989268317249641),(1346,995412079304810661),(1347,604181237950323944080475234374),(1348,860283745827127432),(1349,564567155771016743521914953876),(1350,4169432588350818648072),(1351,465521072037195040879723323460),(1352,9445881522749001416894),(1353,69825498669118),(1354,495453140528062505),(1355,9445881521099733065823),(1357,33539064520742),(1358,468430989786751023),(1359,1117018059497611305),(1360,9445881522747390746814),(1361,1080994217999442092),(1362,1139533865859850336),(1363,117653516050487),(1364,77380661434362020106969276),(1365,47832447131655),(1366,69825297080351),(1367,495453140528324681),(1368,563012082808430660),(1369,16912310332),(1371,9408965508355497582782),(1372,8523227183),(1373,37480832969667857997201452),(1374,743151115872550920),(1375,277330608876325199904686833680),(1376,981897982155915292),(1377,9408979023553701462238),(1378,9408979020803647135934),(1379,30239858483222),(1380,8389484636),(1381,563007134804648013),(1382,8389361723),(1383,57181517045767),(1384,468430992471351369),(1385,77380661380308928101482672),(1388,8523595835),(1389,1044935730206638215),(1391,9408924972110828986569),(1393,68726255132717),(1394,108312969494662),(1395,1148538315932745878),(1396,12818833502),(1397,57181383303245),(1398,69825498570814),(1400,9408979023553701355727),(1401,47832447107091),(1403,9335061429123894853728),(1404,68725651415117),(1405,277331515939669833294834925612),(1406,277331515939669833294834925629),(1407,277332120402588641210264829996),(1408,626470504595802700874704461969),(1409,9445818460806795624557),(1410,1819512527466668073),(1411,8892375605650314944687),(1412,1148557009375109293),(1413,981902380337037398),(1415,9408947493957323702462),(1416,1918587496001439842308),(1417,314468809981099630207420448812),(1418,9335151509363249086651),(1419,463926292258414633),(1420,77380661380308376600780976),(1423,896324634721984520),(1424,8264965586775809491040),(1425,14942434715138039472204),(1426,14610393321811267543116),(1427,70126220825214540153864254),(1428,4612194982366664065072),(1429,77078245480477032680317118),(1430,10469777436),(1431,9261364504478491115668),(1432,1108007568553459783),(1433,1108007568552812567),(1434,9297978721614351212598),(1435,9445818456959444689053),(1436,959366236432547868),(1437,633902378359595187678180262094),(1438,8117490733720443977873),(1439,9445881522748665798861),(1440,508963937866604583),(1441,563007134804582473),(1442,2515298598550983041090666382344268),(1443,6912663599),(1444,56628539998215),(1445,57181517520975),(1447,8389361709),(1448,88255422209536210590040068),(1449,10256777048639016255506),(1450,119859250946199),(1451,69826371084375),(1452,77380661434355418943291554),(1453,9445872513900143747292),(1454,314468810017979606455237853228),(1455,3837377677628094857224),(1456,1044961018638082117),(1457,68727060865077),(1458,130299108040772),(1459,62129319829577),(1460,572019281996005407),(1461,4464566973385440542788),(1462,1022438075987951764),(1463,7859159753297432559764),(1464,91816201084998),(1465,455617247499285297356117565513),(1466,73753367372096930460377261),(1467,101165136257033),(1468,9003096605238333579428),(1469,1247555376938336332),(1470,83722024154955344087973961),(1471,828748653166469253),(1472,4989943235330579381096770515427401),(1473,1080995317645303982),(1474,609136019573626447386241253544),(1475,37480832969667857997201445),(1476,262474420197695722363648262148),(1477,314468809833471633321831620652),(1478,1008928926910300366),(1479,9445818463007429484711),(1480,9408884439714182586569),(1481,9408663735840825065607),(1482,9445881521099398504670),(1483,9445881516150522241214),(1484,77078097838972647616594086),(1485,136353737015382),(1486,9335178530960543547549),(1487,262473513798478917671705632772),(1488,1121499673456427156),(1489,8523726903),(1490,69826572509239),(1491,122608030015634),(1492,9335137996365948010660),(1493,4949482416688578056024804088381572),(1494,9408915964909225197750),(1495,8523276310),(1496,69825901027369),(1497,9999712309),(1498,3557007380),(1499,118209647952019),(1500,77380144857966262831538351),(1501,14295171158),(1503,508967238012313617),(1504,1135039063399170237),(1505,508967238012370985),(1506,8389042212),(1507,8892253978219175354504),(1508,17946728136036408230335954462821433388),(1509,1080990362929848399),(1511,1080990367828877417),(1512,9150634525732254580777),(1513,77380661380308926557970608),(1514,9076626847212990808211),(1515,1067415241073754160),(1516,626473226745130295440045637693),(1517,1148557009375502556),(1518,123157516910679),(1519,959367887847833764),(1520,9335178535360133562461),(1521,8449437548707872800916),(1522,30829305680793252013326340),(1523,262474118076966323544475885574),(1525,981901280825409620),(1526,86321663098964),(1527,71939646596753318401589398),(1528,69825498685502),(1530,1144046262788145329),(1531,8412679160296561352741),(1532,8892402627796626940069),(1533,8523251547150365376678),(1534,9408911461862038323398),(1535,9408924972660920205478),(1536,1319612968828518444),(1538,88859885128351824077979671),(1540,1179745),(1541,626471413061253001856599474333),(1542,30225359338369546704797702),(1543,959366236768223379),(1545,4169459613798484222000),(1546,633901773896676362166604251298),(1547,68725651185709),(1548,131957436235919),(1549,69825498636350),(1550,1008926177124515936),(1551,262470492295739760873408970758),(1552,3837359664329499680836),(1553,77380587593332633129058480),(1555,1067474069576982676),(1556,262472305979671137239970709532),(1557,42373828161867756138708394333491093526),(1558,572019282331631695),(1559,6778429485),(1560,1031427681043259561),(1561,563012082808430628),(1562,1918587497101152796676),(1563,14610298741271156154444),(1564,7859195782094451523709),(1565,8389304349),(1566,13503521126143398363185),(1567,14832083004),(1568,77078245444448234050519202),(1569,959367338091946117),(1570,5704687645),(1572,963883583378350217),(1573,1148550411634647206),(1574,3837377660034230853640),(1575,9076870068535266394247),(1576,9076766459352336187558),(1577,56629010030633),(1578,37783101318059662709833774),(1579,4464575966839121977352),(1580,3837386685927331012676),(1583,7896134315035445354647),(1584,1013427577728589958),(1585,2150187976193350061137708989063174),(1586,3394583752918373408805),(1587,9076653869361651949734),(1588,57181383139373),(1589,1842030525804879918),(1590,262472608211103519599451611182),(1591,9076901570639759335590),(1592,309517049676330112222100930606),(1593,68726725238869),(1594,77078356138428422992339106),(1595,34156250045217882449068076),(1596,162179173105668),(1597,307043285734533586578026397724),(1598,103911432634409),(1599,563003286044237904),(1600,455616642962588512647180361801),(1601,69825901371471),(1602,277331515939669825596911108140),(1603,32038674262799146375233540),(1604,8523726907),(1605,14646962515047495122948),(1606,2150079035656061487387155575750660),(1607,508966138500743209),(1608,62126568210473),(1609,68726724976693),(1610,13429788191944442781740),(1611,9076653868811761819798),(1612,4169428057811008667684),(1613,62126568210477),(1614,68727060545581),(1616,262474118076930293647676858374),(1617,1107989974287311011),(1618,563012083211108429),(1619,1819524075560099884),(1621,14610298722576773791788),(1622,279256165937127461),(1623,25994192765694140628385796),(1624,414377899861377029),(1625,4169432579004164341805),(1626,465521072037195040879723323465),(1627,14647097629632178044934),(1628,9445881521099398504638),(1629,3837377657284981751813),(1630,468412297619251205),(1631,34088081924117),(1632,9408979023552627589310),(1633,12839492374438441771036),(1634,68725584339004),(1635,68726255222829),(1636,628950011193492294045159686240),(1637,626452672681483754541674840092),(1640,508966138500743185),(1641,9408663735841026392166),(1642,8389484597),(1643,454892702174257172),(1644,8389435437),(1646,1008892638194090080),(1647,8389492795),(1648,66528037658665),(1649,74357498236005667501957255),(1650,468400752277233669),(1651,1148518522441482390),(1652,508966138500735047),(1653,29140078370836),(1654,572019281391763503),(1655,1148550411634647238),(1656,16912310325),(1657,9408695262138332397718),(1658,14610384314611744284750),(1659,68723436593188),(1660,1783483730783207455),(1661,32989308510231),(1663,46732801286149),(1664,563000536124137532),(1665,1157565308946219104),(1666,3837314620635906121735),(1667,127005875314835),(1668,2150192940647117619141323096498182),(1669,9003096605238333579460),(1670,47832917008403),(1671,76171181631383852504711209),(1672,1008906931979452512),(1673,734156016010969188),(1674,5922733506630612869701197491388420),(1676,1819512527802261548),(1677,468400752277250055),(1679,631425893670518143178331570230),(1680,4685981958661636489257),(1681,123155772080159),(1684,3837283095438648598535),(1685,9445881522747390468275),(1686,30225433156875986736922630),(1687,1819512527668027438),(1688,100066027905078),(1689,119860593524766),(1690,1098979476296196244),(1691,5192928284427612446227116366004372),(1692,15301640221),(1694,1035953272043544681),(1695,5172640918832637084132904761294876),(1698,14315123785353289572356),(1700,69826572173359),(1701,4169432591649823129647),(1702,1040432131384615062),(1703,8523317295),(1704,486445941139349577),(1705,10847144917140509089798),(1706,59927410679853),(1707,110621398472192530305237052),(1708,9445818456959444811983),(1709,633901773564598942793538855088),(1711,418881499220639797),(1712,572019282331631663),(1713,1035953273721266281),(1714,628947897750361596845895303334),(1715,42372976196676532995588376372647837832),(1716,139654620708951),(1718,123157382332447),(1719,77077839584549018143350918),(1720,9335097462319832473769),(1721,74357830281905344559308966),(1722,16643981409),(1723,1278049),(1724,16644833400),(1725,9335178533710396661980),(1726,15033876534),(1727,77380587539282836839481501),(1729,6789217066326187851933),(1730,123157517402166),(1731,126454307012705),(1732,109961632555080),(1733,5192928280801425499380663983726754),(1734,9261310487120478986302),(1735,131951865233505),(1736,1035897736974901278),(1737,8523595823),(1738,1153060608063275196),(1739,1013431426018943123),(1740,69823149498407),(1741,508966138500735024),(1742,136905304703072),(1746,68725986992181),(1747,123153825923159),(1749,609126650177158998776142250116),(1750,16913268860),(1751,5111721884058794669231065498026124),(1752,123151745474615),(1753,309517049787042102961060036652),(1754,15435874401),(1755,15436873830),(1756,2400521),(1757,5354813651073422274213364413546500),(1758,20605326109423714648438051064443904028),(1759,109957001838647),(1761,6936718951975306297477),(1762,9445881522749001294014),(1763,77078356138431724748464290),(1764,8560320698774204096645),(1766,8560329707621518287023),(1767,981897982156275784),(1769,103910627254313),(1770,77078356138405333248000157),(1771,486445391383175204),(1772,604186074354943536045479067816),(1773,9335151509363181977757),(1774,4685936917166932197420),(1775,9408979022453115682973),(1776,633902378470208070085325897885),(1778,125354795368545),(1779,633902378470275652120437309614),(1780,17047486590),(1781,32038784961280735921094660),(1782,16107962480),(1783,9445872513899338244253),(1785,633901772789696058665725083805),(1786,4169459609948582707241),(1787,15033761832),(1788,9408884439714383716527),(1789,32988905971753),(1790,3837251556495415623687),(1791,9408979014206778474653),(1792,454910296507981865),(1793,1040453574143295638),(1794,1130507972356915350),(1795,9335151509363719110844),(1796,631419546256306113692793381026),(1797,3689614556259667820550),(1798,1463728157239992364),(1800,14227791902),(1802,8523751471),(1804,9335065932723455115348),(1808,1139534415614607388),(1809,1819512527131099156),(1811,222656943144964),(1812,571983915489803958286568579094),(1813,51682885427207),(1816,14228119639),(1817,633902378470253114877692625053),(1821,3099179116718851145732),(1823,3210111786588733227012),(1825,1008892084880842772),(1826,80273342496797),(1827,139652271702103),(1831,17046437975),(1832,954832945830068279),(1833,9335137998565105508516),(1835,3837386685926861103145),(1836,137455464251555),(1840,77380661420846272550281435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751606,get4 s2751606 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751606 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x319a19bc31d067d 0xaee0d782bb0ca2 0xd0a1d4c6751bb1 0x152c2a4898f036e) (w 0x18444ed85d70eca 0x145c1d486810b52 0xea63ff857d0fa6 0x6d409f813b1855)) (q (w 0xc144a982fd067e 0x27c71d42fd85b6 0x884293868088b3 0x1e8a264c6570c7a) (w 0x1e041d484c905fa 0x20944d287d306ca 0xc1c681825d0c56 0x192411085170ffe))) (q (q (w 0x1f472386570c7a 0xd943c042fd8116 0x1f455282fd0196 0x9cc338863685fb) (w 0x18f4412834b0ca2 0xbf46d885170a36 0x22c1108307109e 0xafc70442fd80fa)) (q (w 0x1f4c723862b104a 0x145c2c18d7100fa 0x11d417e808b0442 0x22e6ba807d88ee) (w 0xa0a110c4731149 0x1bb40b886f305ba 0x39c61781a317ca 0xbf61508d0d0546)))) (q (q (q (w 0x90c2a384010c01 0x1a6c34e8e0508be 0xd3455843078c9a 0x7821b2c56d0697) (w 0x5f46c1826511ae 0xb0403b801100fe 0x22240a487a88753 0x22ac20b80de8993)) (q (w 0x21e423584c881bf 0x167c2b3853e8993 0x13c62f78a6289a3 0x2672293c1911919) (w 0x5043cc453f8b52 0x3d415c45958eee 0x16ac2b786108bff 0x152402c81b88adf))) (q (q (w 0x5043cf46018a96 0x1e7a338c77d0c57 0x1bc642f86ad9086 0x31ba3a2c1410ef9) (w 0x10f43a3476f8c46 0x1f3c3bac07d0ee7 0x1e1e00d8011002e 0x1e461b785d71451)) (q (w 0x21d23cac43d0f95 0x1eae3fe887f0ae6 0x1f16585843d17d5 0x234a3e3c64b1289) (w 0x177c34747c98c46 0x158462c47f589be 0x17e41c48bfc8ac3 0x192c27c8cc08ff3))))) (q (q (q (q (w 0x1a0432b86ae900b 0x16462548078cfe 0xbc46fd405999de 0x203e24c83ae9013) (w 0x20563368acd18e1 0x13a4164811d1851 0x1a345ae89d509c6 0x1a2c3a7411d887a)) (q (w 0x1e6a40bc5d70bda 0x10f441048198292 0x1064401481b9046 0x1bf439f85bc9007) (w 0x210618488608b7b 0x91c5f748cf88fa 0x1dc60fa81b50ee2 0x1172469c2e9067d))) (q (q (w 0x2122476c53d152e 0x6bc0f38adb00ea 0x2182424cd07057e 0x153a482c43d00fa) (w 0xe14489c15d02c2 0x152a48bc7cf0c9e 0x17fc1868345102e 0x25a60af815d0ca2)) (q (w 0x262e4a18acf0549 0x26560b0815d145d 0x1e524d2c3170f25 0x1fa423787cf08f2) (w 0x10f423c87468f2b 0x27de2df8e528fd3 0x25a43e08319102d 0x152c00b80110036)))) (q (q (q (w 0x1fc40ae81610c9e 0x152c2a781fb1016 0x5843ba87790c9e 0x5c008801b02ba) (w 0x11ac3e941fb8fda 0x7941258c13102f 0x1de40ae815b00ee 0x15dc5df87590eea)) (q (w 0x25a600b80110036 0x1cd412e8df5102d 0x443ba877912d2 0x17b43f280170036) (w 0x193c2a585d703f6 0x5743f687750ef2 0x5c008874102c2 0x26943e041fb8036))) (q (q (w 0x57c00d830d0bfe 0x57432780170022 0xe5c5b087d68bff 0x56c20b83650c1e) (w 0x153c1b7846b0fa6 0x17fc3458a310fca 0x193c2a585d70f96 0x1f942bb815d02c2)) (q (w 0x152c2eb868b1462 0x17fc0ae81610c9e 0x5c008874108ca 0x7ee3ed81fb0036) (w 0x5840ae80170a51 0x1f04505879a8a53 0x14a432486510fe2 0x443ed81fb0f9e)))))) (q (q (q (q (q (w 0x1e4a0fdc01b002e 0x191414c45299382 0xba417687bb11ee 0x1d1c0ad815f05b6) (w 0x17fe00b801b0022 0x6c3ba866d0fd9 0xf124b4c011002e 0x183407443c58792)) (q (w 0x191454349a58b56 0x53c28587bb11ee 0x1a9c39a87d3126a 0x1d4468985870c3a) (w 0x92c33585a9134a 0x10f42ff8747067e 0xf1438f870d092a 0x19242a9836f0886))) (q (q (w 0x5740b087db0e9e 0x5c3ba87ed0aaa 0x1eee3ef80110036 0x11724d2c3110f25) (w 0x1eec3cd813f0276 0x154c1b783f712d2 0x5840ae874f0c92 0x1dd43f685ff0fb6)) (q (w 0x10f4008801b002e 0x7ec3a0852907ca 0x4ee00b80110036 0x2ae410483cd0239) (w 0x19b418c8a210cd6 0x192432887f10f82 0x17fc09d838f0aa6 0x1f3c3ba843d0fda)))) (q (q (q (w 0x1f6c3ef816102ba 0x47600d80170022 0x1f1a09dc3cd1851 0x52440b413f89f2) (w 0x47608e87bb8f26 0x14d41b0865d1cb1 0x1cd412e86110b52 0x4400d85830c82)) (q (w 0x15540b0815b002e 0xd84507873886c3 0x6c2f685f90fca 0x15142eb80170022) (w 0xd8429487f086c3 0x10f43f687470bfe 0x4743dd87cf0eea 0x5c008801b03f6))) (q (q (w 0x9742b7411d8fb6 0x1ce43f2873503f7 0x6c2c085850b12 0x1d1a1b0c0170022) (w 0x245c294c43d08ee 0x5c008801b06c2 0x151618f879286c3 0x4741b0c3610fb5)) (q (w 0x1dd423687788adf 0x6c2eb856f0fda 0x15be08e80170022 0x24ea3e3c3851329) (w 0x19ac5078c3d0b6a 0x138c49b8739067e 0x1a343a385ff09d2 0xd843ef815b087a))))) (q (q (q (q (w 0x1dd43f687db0a8a 0x1f3c008801b002e 0x154a1b0c7db0f8e 0x1d3c324854b0746) (w 0x1f6c08e856f06c2 0x4400d816102ba 0x6c294411d802e 0x21ea1b0c0170022)) (q (w 0x1f4a1d1c16102b6 0x2c4c26d854588ea 0x14ac2db85e50bc6 0xf342d483a30e72) (w 0x1f7c336866b0886 0x1fb421e87470bfe 0x4400d80170eea 0x7140f287b68adf))) (q (q (w 0x186c205839b00ba 0x102e0ae815b0496 0xcb4568829f0d05 0x1bcc3a587050bd2) (w 0xe5419f89a50dfa 0x16ac2db87510816 0x17fc1bb87df0b52 0x8bc2eb856f087a)) (q (w 0x1fb42b2852b1406 0x4400d80170eea 0x1fb421e85ff0cd6 0x4400d80170eea) (w 0xcb62d4866a853f 0x1d1c14f87d70746 0x1dd43f6843d0bfe 0xa7e008801b002e)))) (q (q (q (w 0x5c3ba866b0fd9 0x1e4a1d1c0110036 0x163439a81c5072a 0xe5c14f86070ea2) (w 0x16a429a83470732 0x5840ad85ff0746 0x10f43a387d70c82 0x1fb408e856506ee)) (q (w 0x1e541b087410eea 0x71600d80170022 0x14f21cac5050a89 0x15021d1c3770aca) (w 0x15941bb83a3038a 0x1e5408e83610e82 0x71600b80110036 0x1d1c2ff83950cd9))) (q (q (w 0x5c3ba87ed087a 0x33a1cac0110036 0xe5422185b71626 0x14e43ef8b4b0cd6) (w 0x8bc5a1843d0bfe 0x1fb42b2852b1406 0x4400d80170eea 0x57c1608bde872b)) (q (w 0x1474335415f82b6 0x57c3fb83970506 0x164c30283950b2e 0xa7c29c86550a36) (w 0x10f42ff874706ee 0xd843a08565038a 0x6c3ba87ed023a 0x4763ca80170022))))))) (q (q (q (q (q (q (w 0x57e5a58373072d 0x7163cd81450eb1 0xa7e32b86a31235 0x5c00887bb0ef1) (w 0x172c1d240178036 0xd8626588d90d02 0xe5605780b5195d 0x98a00bc11d002d)) (q (w 0x32da08ec1450dfe 0x56c4ec43a3815e 0xc8c345416182c2 0x14762d886688817) (w 0x151618c896f1441 0x15be24a89190a3d 0xef423588191839 0x5c2dac3b3076e))) (q (q (w 0x1476253851c8bff 0x249423584e11839 0xedc1a183bd08be 0x1432270c4530766) (w 0x14a458546ff893e 0xef41d983b70bfe 0xedc1de8dcf002e 0x2c2a294c0170766)) (q (w 0xef4382c5ff0ee6 0x1cd600b83b70766 0x12542528b3908a1 0x1fa458547418c8a) (w 0xef41d983b70bfe 0x127c334474b802e 0x14d410b8a048eb3 0x391400f4773984e)))) (q (q (q (w 0x15240d7859a803f 0x11d460e47938aa6 0x14323dbc4990f2b 0x30743ddc41709aa) (w 0x10f43a387b708ea 0x17fc58587750e9a 0x5c1de83b3076e 0x1ede294874b108a)) (q (w 0x30dc386845501d1 0x270c334850d0b62 0x1d342bb843d0e5e 0xedc2ff8b0b0eea) (w 0x211400b83bd0766 0x115629484170e96 0x11741a880c10f81 0x141c1b88c210f26))) (q (q (w 0x31dc37b86d70f86 0x185464985d70452 0x190439c85ab0c1e 0x25b45f684510c46) (w 0x1d0425287f71582 0x105c22a84950946 0xd0439783450c0a 0x10f43a383910686)) (q (w 0x2c2c3ba874d0aee 0xef41d983b70bfe 0x14a43a58845002e 0x10f43a387950f6e) (w 0xecc1db85ff1616 0xefa1dec017077a 0x33b437d43bf8c8a 0xbd43354451994e))))) (q (q (q (q (w 0x1de217ac6fd18aa 0x2e4a22ac0bf019a 0x3c43bc452981e2 0x3445b7460f81da) (w 0x23841a6885e8e1b 0xe4a397c50308ea 0x1ac3bc44ab8956 0x1d43bc473980e2)) (q (w 0x127c45c474180de 0x13c61c484f08e97 0xff604e83fd0129 0x234a3bac25d1931) (w 0x145c423479584ba 0x29405381288f6f 0x1f062478116814f 0x1f0e43884751bd1))) (q (q (w 0x4ae09582cf0265 0x36f2167c3c306b1 0x1a9c56943c3881e 0xed426080868f8f) (w 0x9261248090810f 0x18523ebc37b0731 0x2a212bc57b04ae 0x193c27840a984fa)) (q (w 0x1f6e2e08d0a89e3 0x30d2124c4090491 0x1641c74047808e 0x149c152440999de) (w 0xd2422747df8882 0x1fa603880948fcb 0x2b0a3f6cacf1691 0x17cc27f87f18c96)))) (q (q (q (w 0x13c62bf84f08fef 0xe0240bc3810731 0x21161cb839d0086 0x137c43dc40d0a19) (w 0x9ec07b82b4922f 0x197459d49378ca6 0x25be3518b3e92d3 0x1a6c60a82471281)) (q (w 0x91c30149958cae 0x26962b68bbe8c07 0x276600780c7010d 0x334c05f818517c5) (w 0xf741b44a05857a 0x18cc15843dd8066 0x1d1a514c64d0d42 0x1c1a3a3c0f101da))) (q (q (w 0x784383c2cb0426 0x28c622186d6945f 0x2caa067c539019d 0x1af2519c38f07fe) (w 0x338a528c31b0622 0x1b12531c651070e 0x29be13982950552 0x6d400482470571)) (q (w 0x124c00e42478ca2 0x29841c74a738ba6 0x100440580f7003a 0x54423854b0572) (w 0x18dc4b382d50cc2 0x190c328851704e6 0x7f60fc81fd0036 0x14cc29783db14e5)))))) (q (q (q (q (q (w 0x294526828f055a 0xb540fe8a6f018a 0xb5c32d82d10cc2 0x145c32881f90c6e) (w 0xa620fec64304e6 0x614297821d017e 0x9cc28b81b50402 0xb560fe801b0c86)) (q (w 0x1a4c29785c30c05 0xad431b8201051e 0x9cc05282470572 0x10040fe801b0c86) (w 0x145c16a854b108e 0x87414c40a58ca2 0x87632181850a5e 0xa3e4a786590039))) (q (q (w 0x198c1da83a1128d 0x3dc1c78637051e 0x8046fc8d73048e 0x152c20080a5043a) (w 0x6c0fe82d5108e 0x9cc28b8651002a 0x26a410040158c86 0x14bc15685c30532)) (q (w 0x6e32181871b92 0x802052c3830fc1 0x87414c85d305f6 0x14cc29782ad06c6) (w 0xd0c0c38dc90036 0x1524004815d036e 0x9cc28b86510a96 0x18da004c0150c86)))) (q (q (q (w 0x9cc28b865112ce 0x298c1a0401b8c86 0x8742998037055a 0x190c1398517030a) (w 0xaf44ff415d802a 0x145c32881b7108e 0x13b43cd41fd84e6 0x7f43bc874f0d12)) (q (w 0x6c00485d7002a 0xe3a00dca4502ba 0x211c02b83431b92 0x6c0da85fd048e) (w 0x2400a82730a2e 0x190c5ba4009802e 0x15c4bd82b88037 0x190c1398547071e))) (q (q (w 0x145c583801b0402 0x7f62f78651002e 0x190c28b82bd12f9 0x14cc4cd8340843b) (w 0x1d341548c38851f 0x61c57285bf043a 0x7f42a781b7051e 0x6c3218273002a)) (q (w 0x194400480170a2e 0x6dc1478ae50a5a 0x190c28b81fd0a9e 0x19440048017002a) (w 0xd0c0c3828e83fb 0x145c2a58549036e 0x2400b80150c86 0xef43a8421d8ca2))))) (q (q (q (q (w 0x190c14781870553 0x202c3498636851f 0x211c02b82470572 0x9cc28b828f036e) (w 0x2400b80150c86 0x292123c21d0ca2 0x37243e1877908e2 0x91c0fe85ed14c6)) (q (w 0x24223821d0bae 0x1194004c0150a2e 0x19441c68ce2814b 0xbec2f785d283fb) (w 0xd8c14c852f0026 0x145c1a0803715ca 0x134c27040378c86 0x14cc0c385fe843b))) (q (q (w 0x5741008939006e 0x153c2a48913036a 0x5432182730ca2 0x145c00481fd014a) (w 0x35cc33985d2806f 0x24e41008637036a 0xab41b182990026 0xd0c0c385330a5e)) (q (w 0x190c139865102ba 0x145c0fe80a5002a 0x2401b8389070a 0x56c0b08baa802b) (w 0xdc1c280150022 0x190c28b8009014a 0x46218809a8013 0xaf400ac0f1146d)))) (q (q (q (w 0x2914154403784e6 0x26004857f006e 0xaf40768a05147d 0x2432186510a72) (w 0x26344ae8a3e806f 0x2fc00440a584e6 0x5143d14009806e 0x56e0a180378eca)) (q (w 0x576436843d10fd 0x6dc328838b1731 0xfc4242893c82c3 0x1a3434582290c12) (w 0xf343328ab3067e 0x91e174866d133a 0xa92147c2790ba9 0x2a144fb42b98082))) (q (q (w 0x24ea16ac5bf1a16 0x19b43358d57079a 0x1a341f8866d090a 0x354c15242d78d16) (w 0x1a944ca43418546 0x19aa1b1c4c30c76 0x826175833f0412 0xfac2dc8351072d)) (q (w 0xd462cf871d07ea 0xf1433483c703e1 0xfac69486b883e3 0x110c22286d706a2) (w 0x2d7439f868908ba 0xd4637d86fd0dee 0x38621c5c2330d11 0x12f457b438f897a)))))))) (q (q (q (q (q (q (q (w 0xef607a860e8743 0x253a1e3c64511fd 0x11ac39743f58c76 0x11c62658df28863) (w 0x16f2242c57116bd 0x3c04344e18b3a 0x13b62cf8afe810f 0xd822dec6ab1ab5)) (q (w 0x34d405243618cae 0x17be3288792814b 0x89a2ffc55d0fb9 0x6fc40142278aba) (w 0x25c11d80908abb 0x15944534091813a 0x10d43e3409790b6 0x207c2b288288477))) (q (q (w 0xba4226866c8c1f 0x1c24613812a8cc3 0x19ce1ad87da8cc7 0x186c2a582370c01) (w 0x1a9c32e8e608c03 0x1cbe2b387a68d27 0x1ec23a6c91514cd 0x1d323a8c8311416)) (q (w 0x5c48a474d8c9a 0x259c11b854a8f27 0x1e1211bc6490c62 0x22ca3edc77b0aca) (w 0xaa23eec85b0aee 0x355433548038026 0x12b4334480b85e2 0x1cac1d78c5505ea)))) (q (q (q (w 0x10f443142f58dea 0xf8a395c875095b 0x4ca044c0890b92 0x14ca1f1c4c30606) (w 0x1f82423c58106be 0xa8a077c0ef01e6 0x160447448ff858e 0x1802474c64f0a2e)) (q (w 0x15240c3817f073e 0x342c5bc85170c9e 0x2621cfc6430afe 0x1f443240998872) (w 0x194c4144601887a 0x24ee23588769227 0x11844324947887a 0x1f4110494f928e))) (q (q (w 0x251c432894f10ee 0x47c090866c8443 0xfac1f48688823f 0x8ac11985428243) (w 0xe6c167839887d3 0xfae2ba8c4c859f 0x1faa4a3ca330299 0xfc15c494f99d6)) (q (w 0x26b423a88908573 0x25f63128b2e92f7 0x10f4440846b1b59 0x307a4bdc97b10de) (w 0x266e227843f0882 0x249a4d4c3ef0735 0x156428f492784e6 0x113c1e6894293ff))))) (q (q (q (q (w 0x129c55f4a05869a 0x1b645a94a378936 0x10fc22083af1716 0x87c1f085a094c3) (w 0xf8626d8d92843f 0x294e2868a530c25 0x1a5a134c26f04d1 0xee42664a6f8c4a)) (q (w 0x16e463943b18762 0x2de2539c73f075e 0x20c4d04a758c82 0x1b963728d149343) (w 0x1fca542c441016d 0x2a5e0df87f3853a 0x151e22f85470d41 0x35b254cc6570d61))) (q (q (w 0x1a02409c81308d6 0x204c3cb4aa58c52 0x204e5a583ae8f2f 0x1e5c40884751399) (w 0x128c57c850c8f2f 0xa9459985409023 0x2ac618a86bc939b 0x261a12bc5b304ad)) (q (w 0xee44b44ab59662 0x2afe495887292d3 0xa8c18f813d0d19 0x1c1c30e4ac1863e) (w 0x13ec2f984270d3a 0x246c25984bf1616 0x195c3e78d7b0b7e 0x2b0e27d8d589237)))) (q (q (q (w 0x25da568c15910ed 0x13ec58543c98792 0xe340a6497789ee 0x145c2bf801a829b) (w 0x192432e869a95a7 0xc8e19182c895ab 0x2e468683151955 0x5d437486e70d9e)) (q (w 0x38ac71f4ad78052 0x12b603e84ac95b7 0x184a56eccad0505 0x2f7a509c3971426) (w 0x25a2570c273057a 0x2a7411a4aef89fa 0xca411685e5033a 0x67455c8234953b))) (q (q (w 0x676194822d0bca 0x8b603e843d10d5 0xaa211ac2e30cd9 0x2d4257ac0f901ee) (w 0x13e43a646e98dd2 0x2be61ef85a095ef 0x2bfe3bf843d0ef9 0x2c3643b843d10c9)) (q (w 0xa22424c5871091 0xa26178866b041a 0x2c6e24f84a50ef9 0x21ca300c60110ed) (w 0x12b443a4905920a 0x2cae49c801c963b 0x10ea597c479119d 0x10f449843fb87f6)))))) (q (q (q (q (q (w 0x21ca59cc8cf1667 0x11f44f44b3b887a 0x271459fc46f13d3 0xf5e1eb83fa938b) (w 0x1bf21fdc4c30cfd 0xcc450d4b4985d6 0x286e21e8b2e8663 0x24d25a6c7c10251)) (q (w 0x27044394b5f85d2 0x2dbe67b8c8696c3 0xd4635d837106a1 0x1e5a35dc9f10dad) (w 0x89417e42c38586 0x2dd62b68cb485fb 0xa1c1cac0450729 0x2e2e18c8baf1266))) (q (q (w 0x1e824f4cb3313d1 0xe541504b93887a 0x2e660a483958546 0xa0c14380e11219) (w 0x380a486cb8b175e 0x17aa5d5cbaf01b2 0x2f225dec319062a 0x743824bbf98d2)) (q (w 0x12fc25e80130032 0x1c161748adc897b 0x2cfa5d0cba10f2d 0xcfa5e4c7a10292) (w 0x132c4654bcd844a 0x2fae0a2876497d3 0x200a5f9c2ed0efd 0x365c25a88038032)))) (q (q (q (w 0x744014c038982 0x17e427f89409007 0x304654d82f6980f 0x200a60ac5df18a9) (w 0x3592612c4bb0996 0x14e40c78ca10446 0x9f613e8b2a984f 0x200a595c1410efd)) (q (w 0x1bd4385442b8856 0xbb41d6866c8e17 0x1dd60cc8774875b 0x3a2558c30f1561) (w 0x1432615c5ab0b62 0x1e5a61bc41109b2 0xca417a4035806a 0x1a2c2058ca509d2))) (q (q (w 0x19a217acb570d12 0x127c0f889cf15fa 0x8ea205c4df09ae 0x3543cb423b8b0a) (w 0x17d45dc869881ab 0x326064879695fb 0x29b213bc2770f2d 0x2ae43094a6d8c4a)) (q (w 0x1b841d74ab98bc2 0xbfe17f87968dc3 0x1e5a0bcc1790f2d 0xa5c3cb42938526) (w 0x60e0c18796852f 0x1e5a14dc29b0f2d 0x3443cb4295852a 0xa6614c879681a3))))) (q (q (q (q (w 0x1e5a148c2910f2d 0x2fc3cb40d381a6 0x3160628796817f 0x1e5a066c0cd0f2d) (w 0x18e43cb40d781ae 0x18fe31f87968c73 0x1e5a322c6450f2d 0xb043cb46438c86)) (q (w 0x5f60be87968583 0x1e5a15ec2bd0f2d 0xa2c3cb427384e6 0x9d613a87968517) (w 0x1e5a17cc2f90f2d 0x5fc3cb42fb85f6 0x6160c2879682ff 0xb120c3c1870f2d))) (q (q (w 0x9fc0c442c584fe 0x63613f818c8313 0x1e5a146c28d0f2d 0xc043cb43038606) (w 0x25e64bc87968603 0x1e5a4c2c9850f2d 0x26343cb475d8eba 0x25264a48796931b)) (q (w 0x1e5a51fca3f0f2d 0x29543cb4a5d94ba 0x28ae515879694ab 0x1e5a516ca2d0f2d) (w 0x20fc3cb4a8f951e 0x1fbe3f78796907f 0x1e5a584cb090f2d 0x247c3cb480d901a)))) (q (q (q (w 0x2a2e5458796923f 0x1e5a5abcbb70f2d 0x30e43cb47bd8f7a 0x2ee65ef8796976f) (w 0x1e5a362c6c50f2d 0x2f8c3cb4bdf981e 0x15462a8879697c7 0x1e5a520ca410f2d)) (q (w 0xe43cb43938726 0x303e62187968073 0x1e5a525ca4b0f2d 0x32043cb4a45948a) (w 0x30f666587969873 0x1e5a621ccc90f2d 0x24443cb4c47992e 0x313666987969223))) (q (q (w 0x1e5a62ccce70f2d 0x29343cb4a019402 0x316e6958796949b 0x1e5a62ecd4d0f2d) (w 0x30c43cb42b7856e 0x1f563ea87969863 0x1e5a3dac7b50f2d 0x360c3cb49019202)) (q (w 0x207640e879698cf 0x1e5a634cd370f2d 0xe9c3cb4a17942e 0x4c60988796874f) (w 0x1e5a061c0c30f2d 0xaec3cb4c6f98ea 0xea61d487968577 0x1e5a47cc8f90f2d))))))) (q (q (q (q (q (q (w 0x9fc095470d8e1a 0xefe1df87968257 0x1e5a294c5290f2d 0x2943cb43c7878e) (w 0x6e00d8796814b 0x198a004c0090f2d 0xe7c3cb427f84fe 0xf8e1f18796873f)) (q (w 0x1e5a331c9270f2d 0x12ac3cb492792fa 0x25f657087968957 0x1e5a22ac4550f2d) (w 0x2dd43cb4ad395a6 0x15e412f81d08f2f 0x211e28b884695c3 0x1bea1abccbd06ad))) (q (q (w 0x1b540758321064e 0xa12190c00b0d7e 0x1e442984327816a 0x184c1cd8627031e) (w 0x73c1a381630b52 0x2b844ed84190aba 0x195412f80651432 0x6fc2bb83910c0a)) (q (w 0x73c508839a80cb 0x18841e8853084bf 0x2a6434e43d18b82 0x153236ac6490d42) (w 0x17e448786311302 0x1e461c484ff0ff2 0x1e7a487c07d1c21 0x9d431b49819726)))) (q (q (q (w 0x108c21549db8cbe 0x10ae6d989c28847 0xa62508c9010575 0x2d2217cc27505f2) (w 0x37f435f4a1985be 0x30044bf4a998a4e 0xbd2570c5ab0b66 0xb0414842f58706)) (q (w 0x13f434b4b49819a 0xa5a5bac64b0cba 0xc82600c6230c5e 0x110415282a10fda) (w 0x2d365a681328643 0x4d609a81370545 0x4de0cb80e10549 0x15d62ba80631975))) (q (q (w 0xd6c2e0858b0a59 0x31c05e83b28b17 0x113c1e58a608767 0x19542ae887c8797) (w 0xb94650455d8afa 0x16e2530ce0b1a5a 0x19b44ce8c71879a 0x26fc3d04c7585d2)) (q (w 0x1d8c0a287a098ef 0x1dfc1fd88809903 0xfee16d82e705d2 0x21ca643c47d10fd) (w 0x321e6438c8d9262 0x24264bcab11a89 0x232c1dc83b50876 0x3c00680c700fe))))) (q (q (q (q (w 0x326652283bc8877 0x18664cb87070c31 0x1ff41398a7b1045 0x32960b18296993f) (w 0x329e18180c90529 0x8ce11782330541 0x32a62bc824f0c26 0x2002655c4751919)) (q (w 0x514151876301b2 0x9dc4118779062e 0xa4414a818704e6 0x32459548018c86) (w 0x2382400c2db1002 0x20043d04b2b8292 0x42c064877e9003 0x1e842a887410282))) (q (q (w 0x11545f180fa996b 0x208c12589de81f7 0x3ec02a80f103c2 0x15443a087a1196a) (w 0x21ca02ac80102fe 0x92c0a4887d00b6 0x51419f8c910ec6 0x1440258925062e)) (q (w 0x80c3ef400d801a 0xc3c18c8883128e 0x1ff43e78879061a 0x63c64f887704ea) (w 0x21dc42382a3054a 0x217c3bc8021193e 0x28b4600892701b2 0x208c0068455052e)))) (q (q (q (w 0x32ac40080550ffa 0x115414b82770c86 0x20043218823001a 0x220a006c0550ffa) (w 0x324443e8c4b1582 0x340c38925062e 0x66443b818f1002 0x1543fe8c991046)) (q (w 0x249418b80d9054e 0x3264411800d030e 0x73413b8ca4801b 0x12e085805d0e72) (w 0x363444082d51af5 0x15fc625888305ae 0x21dc12e833b10fa 0x58c0c7819903a2))) (q (q (w 0x9dc2be82970096 0x17403c8739109a 0x190c43c810b1252 0x3440080550ffa) (w 0x14664386551956 0x320402880c9125d 0x23e402e81ce80a3 0x52c157877f031e)) (q (w 0x1e612d833f061a 0x974122809910f9 0x4940c781d1055e 0x17439c86c5130a) (w 0x24a414a804b02c6 0x1f3c0648be30216 0x1e43b182730c86 0x208c00488770ace)))))) (q (q (q (q (q (w 0x1543fe800d00a2 0x321c32a8cab1002 0x314c276404b925e 0x5ac63840518632) (w 0x1560f78cf71926 0x2c3a03cc24f1a95 0x1f449840998c5a 0x49648a869881f7)) (q (w 0x2e5a0f7c47703bd 0x10c36144558d4e 0x18b623a8df68aa3 0x1af4591838b1525) (w 0x245c39b873d15f6 0x2cf21c5c6670b72 0x343469645b9898e 0xa0c10686108d8b))) (q (q (w 0xa1212cc2e504b2 0x11ac3ff473985ba 0x83c1c547419366 0x127c3348811058e) (w 0x1fea107c68d139e 0x1d043fe862d087a 0x1fc0698132858f 0x18b635585148717)) (q (w 0xa0a37fc4170dfd 0x3cc0854741840a 0x104c1cb40f380d6 0xfc464447df8692) (w 0xeba3fdcafb190a 0x266a3fec4e709de 0x3dc22f47ff807a 0x11415140f78ca6)))) (q (q (q (w 0xf646d748018542 0x222a1ecc4cf07ba 0x21142208043016a 0xd243ef844f151a) (w 0xe8c4cd44cf882e 0x242c57e8952908b 0x10aa445c42d0b8a 0x25ac66f8d61185a)) (q (w 0x105c1e1442b8b56 0x1b240a880668787 0x184a47cc0af0d6e 0x281414283ef067a) (w 0x23e42b68417072e 0x15b420b83970086 0x184e05a87568adb 0x2a341cb804311f1))) (q (q (w 0xfb443d4757882e 0x23e663289f890f7 0xa14174843f1575 0x112c3368aba924b) (w 0x8344928281087e 0x251e1c08484924b 0x1c545a88001004a 0x10fc1d786f90dd6)) (q (w 0xf9c242471593f2 0x14644ed43e7873a 0x1fbc31f85ed14e2 0x26ce27c864b027e) (w 0x37f2259c4b30979 0x12fc48444bd8afa 0x241e4838854897f 0x1bea0c3c18706d1))))) (q (q (q (q (w 0x15bc54743699532 0x282c4c0456f869a 0x2bfc2b7862a9213 0x5742b882c10faa) (w 0x15be23a847d0e56 0x24263528909138d 0x1a2c46485df0e29 0x1f543cb8aff0952)) (q (w 0x21e443e834d0582 0x271c18c890910be 0x6fc395815d0ae2 0x15bc35486a50d56) (w 0x5044c044a988ea 0x1aa623987ae8adf 0x11ce3c5847315fd 0x1e2e2548303125d))) (q (q (w 0x1aa60a086a91301 0x1e2c3548141121d 0x2bfc03e84728d53 0x12a4181878b0d52) (w 0x11d423e815c88e7 0x1aa623a885e8953 0x36ea3c5c879140a 0xe5419f81450e42)) (q (w 0x1bdc35b830f0d92 0x141d180af0e7e 0x1e2c140847510be 0x27fc291815f02e2) (w 0x19945a387ed0862 0x15c42398c2f037e 0x1c862548879163a 0x12602080490909)))) (q (q (q (w 0x1245f283151799 0x51403384848e7f 0x1b2466183950702 0x23e438c8731062a) (w 0x1cfc0028be50d6e 0x184c0578c770092 0x10c43328503188a 0x8c434046c98ae2)) (q (w 0x1bb418a845a8463 0x1c04f83410546 0x6fc36486a8800f 0x21f422889c68683) (w 0x1aac35283ed0e4a 0xf341fd872d095e 0x113c21f851f0b52 0xa1416e847510be))) (q (q (w 0x140c2188341176a 0x15c42398c2f0cca 0x1c8443c84a9163a 0x1f442189808683) (w 0xd06254834107db 0x10c64ab838f11e1 0x1ab2098c0c90261 0x38041634451887a)) (q (w 0x116c098892e88b7 0xd0458e845110be 0x149a098c4750952 0x40c22f434185ba) (w 0x19ec551867c8207 0x116e51782b088a3 0x4842f184e907e5 0xfce61882c68243))))))))) (q (q (q (q (q (q (q (q (w 0x11ce16f8d5f1599 0x12a62c2843717f1 0x1542257c55b1aa1 0x147e1ce83970046) (w 0xe5c01180431621 0xc641234023873a 0x154659a8820848f 0x153a2adc1491301)) (q (w 0x20c233dc54b1ade 0xf64099467d8cd2 0x11ac4e0887e87b3 0x1d8421e87628d93) (w 0x6fc4e287aa8e43 0x1cb620c8cd08e4b 0x19e2398c5711aa1 0x1a3239fc6570d4a))) (q (q (w 0x1aac48d88831326 0x1e5e261892e8f17 0x10bc31684d30f15 0x16f41348c808c5b) (w 0x196432d862d1616 0x16fc35587cf16b6 0xaf441145bd8f2e 0x311442f462d8096)) (q (w 0x2444497478b88ea 0x16f442681311046 0xad403a83bc8f2f 0x2fdc15f81a708b6) (w 0x2484141895302c6 0x1f3c1fd867f0f92 0x58c424445b8986 0x20dc2928601058e)))) (q (q (q (w 0x1dfc22d85a9095e 0x1aac3e787970f16 0xd3409888230ae2 0x21d4426847510be) (w 0x149623d8c870b7a 0xa520f5c1eb058d 0xb1a3c5c6270c6a 0x9dc14b417f82fe)) (q (w 0xf3c3bd4797817e 0x1eae07a8a4a879f 0x321c3e4c46b1af1 0x189431982948fab) (w 0x1be03782c6906f 0x1872424c477103d 0x79c16348f98b86 0xbf617e82a083cf))) (q (q (w 0x24264428571109d 0x246e07a82bd14a9 0x2c2a497c3f109d9 0x11621efc48b07be) (w 0xa8c40084598052 0xac40d389848917 0x276e54b82731946 0x9043cd807f0fd1)) (q (w 0x283415880f101da 0x1e4c52a824193b6 0x193413982ff130a 0x11b43ce47e9857a) (w 0x10f461c87a113bf 0x1c34321879f0f4a 0xaf413987e9052a 0x90214ac0c90eaa))))) (q (q (q (q (w 0x26340528985122a 0xa543d786391742 0x1d5448880c912f6 0x193413982bd0eda) (w 0x53c0a48151002e 0x20c0538b4c8483 0x1dfa053c1f905fe 0x1df43c0843d08d6)) (q (w 0xbfe23587a0852b 0x5043d1879f087a 0x5e45dc8c67052a 0x1fa615e827303ea) (w 0x1e843cd8c0f1c21 0x3b448d85290282 0xaf412087e914aa 0xea457f479b802e))) (q (q (w 0x9c44aa805a8753 0x1dc15487e1076e 0x16c60783a880b7 0x295415880ed0f36) (w 0x9cc3f489151236 0xaf412080170c9a 0x276c57f405b8a52 0x42c6b380f50556)) (q (w 0x5f460780751692 0xaf43268273019a 0x24043228afe8557 0x193462382bd014a) (w 0xea4235815a8753 0x3b462380bf1202 0x14a432682ab038a 0x52c0a08754838b)))) (q (q (q (w 0x16e00b805b038a 0x11ac0e2c4751301 0x9040a082ab8f46 0xede23a87468753) (w 0xac45c286a7171d 0x21c48a887d0b42 0x21d405389650b2e 0x12c595877910be)) (q (w 0x19341398763190e 0x3f407680f1057a 0x2bfc488897b08f6 0xaac0a2847d08ea) (w 0xea400b824100b6 0x24545c0408781ea 0xedc522818310c6 0x9cc586843d11b6))) (q (q (w 0x11d457f82bd0c9a 0x10f4436452981ea 0x5c29480868b2f 0x2e12043c2410752) (w 0x245450682b111ae 0x32403f80a700e2 0x21c3c087650fc2 0x193413980f101da)) (q (w 0xaac0a282bd002e 0x21e120805b0752 0x42c06480d10529 0x292c62c81bb009a) (w 0xaf402d83a9010e 0xb6202dc64d0482 0x4a4100850f0a22 0x26140c180311516)))))) (q (q (q (q (q (w 0x32419882a918ce 0x9cc00b82bd002a 0x21e02d80090c9a 0x20dc5aa81f90249) (w 0x319c4c2869f0252 0xaf400b80c90662 0x1a9c004864d04e6 0x16c04385ed0d26)) (q (w 0x5c0648900810f 0x3b402d80870576 0x50423a8afe810f 0x21e07a81c5010e) (w 0x4a44e4832f0f81 0x2a2c1d8869f171a 0x26144068c67106e 0x244406483311422))) (q (q (w 0x9cc15e801701da 0x3d402d8009138a 0x35dc4f64183810e 0x21e0c180870377) (w 0x267c01bcc09006d 0x123c4aa84cd07a6 0x1ed42ea88bd0762 0x2444064880d18ce)) (q (w 0xadc62e82730376 0xaf45268c59002e 0x14e40438c4d03f2 0x17dc6cb418380b6) (w 0x22f425a8511022e 0x32463387b5014a 0xadc15e8c5d0c9a 0x14e462681f9002e)))) (q (q (q (w 0x2bfc0a081c48377 0x29432281c588d6 0x60c0dd82bd0c9a 0x7a14ac05b010e) (w 0x6ec14a80cd017e 0x21c15e80150306 0x71200fc27300b6 0x75441e418388ea)) (q (w 0xad43218c6713ea 0x9cc51f8a4b0536 0x6ee0648017057a 0x271c346843d1471) (w 0xaf4139883f0096 0x26020e2c46b08ea 0x11d403b8721028a 0x77c0e841d588d6))) (q (q (w 0x714025833b1ad2 0x58c0ea82c7107e 0x6ec31186511802 0x9cc23e847b08d6) (w 0x60c06482bd003e 0x10f41db41c580ba 0xaf4522800d03ab 0x7541de400d81ea)) (q (w 0x71608081c483ab 0x232c21c83b90121 0x1c8424a887d00fe 0x5142b883930856) (w 0x1e8443a885f11c2 0x7544e38e310992 0x24444bd8503003e 0x3407680f101ea))))) (q (q (q (q (w 0x3240e284750216 0x22da006c2bd0306 0x11f400687af0d92 0x2704449400d803e) (w 0x246006801f0292 0x321c0488a1b0f5d 0x2d84449409181ea 0x3407a801f0292)) (q (w 0x25f45728bb68307 0x243c4bd843d0f3e 0x3b404881830f42 0xaf413980f501e2) (w 0x292c633815a8123 0x42c038802f1802 0x3400b82bd019a 0x191c51f402f8122))) (q (q (w 0x343d1415b8c72 0x7160648d768307 0x7420efcd770305 0xb1c0f78c1b0676) (w 0x7be02e80770f42 0x1da43af8b730ec5 0x1194085815103de 0x58c22387c308ee)) (q (w 0x9cc40682b712fa 0x7c04881df002e 0x1ebc0c181c5057a 0x2440c181c502b6) (w 0x1a320f7c01f057a 0xc344d8874f043a 0x24a43298a4b0536 0x42c00b827300d6)))) (q (q (q (w 0x7bc01b82bd02b6 0x7c0c181c503be 0xbe0178091001a 0x42c0dd865316c1) (w 0x5243c088930192 0x34048802f0282 0x2bfa00fc01f057a 0xf7a017c77f00fa)) (q (w 0x1a8c3f788eb1b8a 0x18fc326879311b2 0x12fa048cb090f0e 0x195c554415b8d56) (w 0x208c03e881a8307 0x13f427f88028377 0x77e5368680838b 0x2b720f7c3b517d1))) (q (q (w 0x156c482421d867a 0xe54400899a852b 0xaae31d88e68537 0xb1a15bca05095d) (w 0x10d421142bb8b22 0xcc627c897685b3 0x2bba1d4c5571129 0x1a9c56143b18c96)) (q (w 0xede3248c06876b 0xb521dcc63f194d 0xc1458042d58c76 0xf7e3538af6860b) (w 0x492211c59f0bd5 0x167464241258c9a 0x1e62b180788857 0x17ba247c9c51391))))))) (q (q (q (q (q (q (w 0x15a472b44bf938a 0x143e2cf893c899b 0x2ef2288c59d15f5 0x271436a45298b3e) (w 0x158e2f08c148aaf 0x19ea2b4c59d15c1 0x19242a345918c92 0x168624f8a368a8f)) (q (w 0xf9a2eac6a30c31 0x1a944d943e78ae2 0x4861be81208bd7 0x25722b5c56b1865) (w 0x17be139829d0f7e 0xb1a135c26b058d 0x5e4163426d84da 0x16362c682c682f3))) (q (q (w 0xb1a2c1c583058d 0x161c163458f8b1e 0x16262c482c68b0f 0xb1a138c271058d) (w 0x994163426784ce 0x7660ec82c684cb 0xb1a03bc077058d 0x1d4163407b80f6)) (q (w 0x1ce03982c680eb 0xb1a036c06d058d 0xafc163417d82fa 0x76e0ed82c6857f) (w 0xb1a0d3c1a7058d 0x6ac16341a98352 0x6c60d882c68357 0xb1a0d7c1af058d)))) (q (q (q (w 0x604163417b82f6 0x7760ee82c68303 0xb1a0ebc1d7058d 0xb0416341ad835a) (w 0x78e0f182c68583 0xb1a0f0c1e1058d 0x79416341e983d2 0x6e60df81b883cb)) (q (w 0x6220c5c1bf0315 0x6fc2cd4189837e 0x6fe0df82c4858f 0x14ca162c43d05e9) (w 0x249217ac64302fe 0x129471d459b82be 0x1f82252c0a30cda 0x6e22fbc81908ea))) (q (q (w 0xaf43864619847e 0x2df4011463984e6 0x5b405182ed016e 0x27e421f8983139e) (w 0x28e3f1849f069a 0x152205bc5f70e69 0xaa42f680170686 0xaa42c3874f068a)) (q (w 0xd0e32085348553 0xaa63a786490551 0x295a1a2c45307d9 0x24dc05b453584e2) (w 0x79a2a4c2bf00ea 0x31422fbc2bf00f6 0x272323c653057e 0x1ce040826b00e6))))) (q (q (q (q (w 0x2da040c6450531 0x2ae436b409d835a 0x128c26f85050cf7 0x9b4133820089bf) (w 0x69c11c82ae8d3f 0x304c19e82848473 0x1b1c389838107de 0x105c1ce804300ce)) (q (w 0x1b8c00181748087 0xb9436086bd01d6 0xa141438d2f05ba 0xa841ca82a3033e) (w 0x76c5ea80b681d7 0x76e15f807500de 0x2da1c0c6a31c65 0x4e00e80190026))) (q (q (w 0xd0a00ec0310311 0x2ba4157403196da 0xd0e0d78e2901b2 0xaba360c07d1095) (w 0x326a364c1ad01f2 0x3b405b46d585ca 0x22344f08c908e1b 0x2a608780a88e27)) (q (w 0x19fa39ac1af0c8d 0x6c42a6474787a6 0x3b46d541b1870e 0x18743e682ba870f) (w 0x9c401b474f8c42 0x7a413c869e8f0f 0x335a3cdc2bf0c8e 0x2e2c0bf47b58166)))) (q (q (q (w 0x337472147bf82c6 0x36c6f547cd8156 0x3340be82908fd3 0x15260d785489033) (w 0x20f632282bd147d 0x6f60f581bd03cd 0x348a41fc077006d 0x7a245ec1ad19ba)) (q (w 0xa3e15782b5051e 0x9e415781a70401 0x7aa46bc95d122a 0x5fc5f148d984da) (w 0x2dc0768bd491cf 0xb5a480c06f00ea 0x2332487c3190a8a 0x18e44f248cd862a))) (q (q (w 0x244603b810a8c73 0x9343b280d90582 0x249619f814b158e 0x18e631c88cd1049) (w 0x2492466c0d113c9 0x1e0400f8825062a 0x233431c82db130a 0x34b231cc2230fa6)) (q (w 0xcfc6868b4705fa 0xbf618a8add1002 0x23360d7858703d1 0x6040d68b2111ad) (w 0x16340f581e902f6 0x23344438723110a 0x944446876500ee 0x92c114822504a6)))))) (q (q (q (q (q (w 0x1e8a112c2bf0fa6 0x894128c33f0636 0x934128422585d2 0xba417e8825044a) (w 0x241444888890c72 0x224c4f3888f08a6 0xac14342519b4e 0xb8c142402d805a)) (q (w 0x18e63a98a2885fb 0x161c2f681af17dd 0xa1407184588e47 0xba43d181410506) (w 0x10f46d3889318b2 0x223c22989051122 0xddc5b880d913ce 0x224c06c8723110e))) (q (q (w 0x221a3a9c2bf1b4e 0x24960c781af14b6 0x1be437983c51599 0x17a43c987430406) (w 0x175c22183f10c72 0x17a61bb853d0d06 0x2ffc4638075070d 0x161c2f688cd0e46)) (q (w 0x1d4c49285e9110e 0x241444888890fa6 0x94422989e7111e 0x369c449864d0c0a) (w 0xe1e21e88db057e 0x5ec0c0870d11ad 0x1594427807b03d6 0x6bc0d6888711e6)))) (q (q (q (w 0x6062aa82bf0fa6 0x15540c0890103d1 0x223c32682bf070e 0x6066d3889313ce) (w 0x2f721c3cc4b1109 0x3a20c0c7870302 0x221c50e8b4b06fa 0x29d438e870f109e)) (q (w 0x16a41e6873d08ee 0x19b463a8163110a 0x2f144048935133a 0x181444488610886) (w 0x241444882e90302 0x10f422989e7111e 0x63c262882486fb 0x22144438c4b0012))) (q (q (w 0x369c44985730ace 0x13164f3888f0302 0x2e05d800b0d99 0x18e657986db1556) (w 0x312c004818f104a 0x10f40c08da71126 0x18e2366c37d098a 0x344405246398332)) (q (w 0x209432682bd148a 0x224c36688870c72 0x191405581811b4e 0xdf4262843d10c2) (w 0x1b3600f88248c73 0xae415381671a31 0x1b2c36786b301ce 0x2a05dcaf30176))))) (q (q (q (q (w 0x2e05d8197088a 0xae0b6802b0a45 0x2214015800b0d99 0xdf4262843d0c72) (w 0x236a005c1811112 0x336418785270cee 0x222422282a50546 0x10f422989051122)) (q (w 0x1b340c089e7111e 0x95468c82a08057 0xb7c17585268177 0x1b344f1802a82cf) (w 0x25fc175866a8057 0x1b8c05d81cb02ee 0x2aac44486b30d7e 0x114c482889115e6))) (q (q (w 0x221a0b6c9e7111e 0x5de1b7837719de 0x15fc0c78abd0a65 0x5b215ccc4b0a2e) (w 0xae444381991296 0x19140c08399068e 0x11dc42781770d9a 0x2214262843d10c2)) (q (w 0x5de6d388930056 0x63c0cc8c4b110d 0x5dc031816d0573 0xac4428477109e) (w 0x131421e88610d9a 0x25840c08da71126 0x223c48288910016 0x389a005c45313ce)))) (q (q (q (w 0x1bec38883591a0a 0x25ac12888890dfa 0x16c42bc843d11b6 0x2414448800b111a) (w 0xae22989e7111e 0x1e5401583110f45 0x223422989051122 0x5a44f3888f0016)) (q (w 0x241444882e90cd6 0x2f1422989e7111e 0x223c22989051122 0x160c3db402b93ce) (w 0x2f14448416d835e 0x279c4478453120a 0x163c492884e82ef 0xafc0f581e10aaa))) (q (q (w 0x1d9403b824b104a 0x606005888d04c2 0x1b8c55888010d89 0x6044b0802902ea) (w 0x22441748889040a 0x279c4478453120a 0x2214015817702c6 0x1e8c0108b9e82eb)) (q (w 0x222407880ed0fc2 0x1a6c5c186988043 0xabc0fa8633035e 0x25ac01088d71206) (w 0x36c4412864d057e 0x5dc0ba88d3061a 0x369c44987d30056 0x2c358888d1122)))))))) (q (q (q (q (q (q (q (w 0x279c229888f120a 0xbb416f86de8043 0x5d600f8bdc8057 0x2d8c0ba40218042) (w 0x2244005888d0042 0x279c4478453120a 0x5d614781e68043 0x5de18e85e50d15)) (q (w 0x171430b85d50e8d 0x2e542f684fd183a 0xedc32b86490fa6 0x94628b82aa8303) (w 0x2bf2147c4fd1839 0x60c33c894907a6 0x60e31f86570b8a 0x2a8416587b90a31))) (q (q (w 0x2e5462d8a7112be 0x246c0c18c1d09fa 0x195c3e9863f1612 0x2244482864b0fee) (w 0xc7649a88848557 0x12dc430435985ce 0x34fc1ac8bdb188a 0xc344438c53104a)) (q (w 0x13f45ba8aa1172a 0xd6632b89050c0a 0x30744b78c4510c1 0xdf648287f706b2) (w 0x242c6f782db0639 0xd6460e837d0f02 0x24143fb86570556 0x161c0c042ab9122)))) (q (q (q (w 0x2dd469f8aa08303 0x1f4c1c08c1d09fa 0xc763c087f70c0a 0x12ec53881131329) (w 0x213a089c64b09fa 0x1cec21685bb095e 0x254c1428afd0746 0x1714485886105b6)) (q (w 0x44c60e83c112de 0xc7441287ed185e 0x195c30287d30f02 0x604443864b0fee) (w 0x60644889050556 0x25bc1d0828f1329 0x192c3fb87d30c7a 0x22144f58180851f))) (q (q (w 0x1e042fa89528303 0xa7c622858d0baa 0x192c3e981810b7e 0x241414788610556) (w 0xa7c28c41819122 0x148c0af8b86851f 0x17b40d8431d895e 0x5e40f541b18576)) (q (w 0x1360d4804d0402 0xaee2c381ab1ae5 0x14b45d481ff02a9 0x2d6c16886310d3e) (w 0x18ec2df801711f6 0x55c3a641ff8b1a 0x16fc004839e82af 0x170c136862085a3))))) (q (q (q (q (w 0x20e44dd43598b1a 0x5fc298437d8f1a 0x188c53743a18b1a 0xf4e2bf88be876f) (w 0x1f1c216c963046d 0x23e45e844b78bda 0x131621385f30c3e 0x1872026c04d03c5)) (q (w 0x2520f1c42f0b92 0x237c125809b07ae 0x35da1ebc5d71832 0x235c01b826b0436) (w 0x22f40f0421b802e 0x86c3d1803704d6 0x76c08585cd02f6 0x35f415f80f511ae))) (q (q (w 0x1ac42c9864b002e 0x5ec29741db8caa 0x2da10dc63b0b9a 0x16ee037858f80ea) (w 0x8641fe89550129 0x1dc13581eb03d2 0x5c07a88d7006e 0x2566be81db057e)) (q (w 0xa520edc27b0b75 0x25632a86b1012a 0x25242e1c17912f1 0x192c07a8a4b0bde) (w 0x2922e4c2c10c7e 0x2722f7c0ed017e 0x17bc0528c59019a 0x78204ec2c10c9a)))) (q (q (q (w 0x2152036c1ad00da 0x3e433140a581be 0x170a06fc7f3035a 0x3e631f87f30602) (w 0x9ac04183fd1005 0x35dc01b847100ee 0x235c0fc81f5002e 0x5c4dc82bf01ea)) (q (w 0x117a180c0950762 0x307427f89410802 0x1e8c0a0878108e2 0x3d446b81f503f2) (w 0xec41808825057e 0xa5404a80170c96 0xc066d287b0852b 0x170e18484718292))) (q (q (w 0x2d9c36b45ef852a 0xdc05589108be7 0x147466285f305fa 0xba411288d70406) (w 0x209444882bf01ea 0x2184443884f111a 0x5c22984c90bde 0x36941844225852a)) (q (w 0x8443945ef9356 0xa5411285ef0be7 0x3e41f98450844b 0x84c0f5429594ba) (w 0x2d5c05b80751032 0x190c6338593022a 0x37c04e81f902f2 0x5c07a891b0f56)))))) (q (q (q (q (q (w 0xec46be864b0582 0x25611280950caa 0x25406fc01f1035 0x18fc14a4095844a) (w 0x4563f980170cae 0x261a109c989075d 0x304c15080eb0a76 0x105c0a4833d0672)) (q (w 0x11343ab4225968e 0xc3419d8a53052b 0x8941428327072a 0x1eb43ce87a7082e) (w 0x29432584530292 0xada112c657179e 0x3ac1a6861302be 0xc2215bc395168e))) (q (q (w 0x113428f4225844a 0x81c65943b1815e 0x170c1128094840f 0x10fc1e1839c844b) (w 0xb4143844f004a 0x34bc67d43f3816a 0x36c35c86bf0dee 0xc5c0cf82a30daa)) (q (w 0x31141f98b47137e 0x2d8c06d8c0c88a3 0x67c15186d505d2 0x1e8c4df831708a2) (w 0x2184443884f111a 0x2545e782251112 0x164a112c6550902 0x12060f081e902fe)))) (q (q (q (w 0x125440383030ed9 0xcec30a8a530b52 0x195c3258655061a 0x147e0a784170c7e) (w 0x30c0798819016d 0x1db43aa80c90606 0x25ec0a8814f0582 0x249c34b40f38292)) (q (w 0x32403b83d702fe 0x1e9c3b687550f4a 0x1bfc269814f0582 0xb0461c864b082e) (w 0x1ac40a487ad02a2 0x3ce32a80f30cca 0x2a3438e80250dd1 0x27e42d68b67087e))) (q (q (w 0x12c43a84af069a 0xb04079887710fa 0x26d45e7843d014a 0xa8a079c2250612) (w 0x1e04064810b01b2 0x5143b280770282 0x3cc3d182c1062e 0x273a04ac095044a)) (q (w 0xbec14740f38672 0x13f462d8a710c6e 0x172435181830026 0x5c32b87f70c7e) (w 0x1dc0f542258c96 0x16340bf828f84e2 0xf5e61c88270eb6 0xe040fb84bb1a65))))) (q (q (q (q (w 0xafc07a88d71aee 0x52400b87f70f32 0x1e720fbc1490f42 0x25ec160824107ae) (w 0x5440a481f70602 0x2720fbc095087a 0xafc32188e701fa 0x9065e38012813b)) (q (w 0x35da180c27100ee 0xa7c2ea85f512a6 0xf5e325858d0b7e 0x17408982710481) (w 0xc741ce87850ed2 0x1994302849d0a16 0x9061a687f70d46 0x346435f87ed0f4d))) (q (q (w 0x9044c18395015e 0x1e943098c2f087e 0x5240a78151053a 0xf5c483843d07ae) (w 0x10f404a80170f42 0xc02120c1f70292 0x1dec3af87f70226 0xc063518017109a)) (q (w 0xc0412082250f41 0x10f40fb829d012a 0x9060a4814f02a2 0x2744148430188e2) (w 0xb043d2831d82fe 0x16a41a383a087af 0x1d6422787830743 0x127c1eb80ab0192)))) (q (q (q (w 0xf5c61c879c87af 0x904180897b0582 0x90604a814f0292 0x2ea418684dd0025) (w 0x58c5cc8def0976 0x311414182850fb6 0x1a8c21e86570aaa 0x34f414f82db17b6)) (q (w 0xb04112804a8603 0xc0669e843d0602 0x2ac3ac83a1089d 0x127c6d282c1063a) (w 0x90469e8301012e 0x1dea0fbc09503ee 0x90600b881f0702 0xf62180c1830025))) (q (q (w 0x273c22782db0156 0xc7624f834707ba 0x99c026858f03d5 0x16340648c6705f2) (w 0x5fc16086430f2e 0x7de0fb8308809b 0x9cc48a8b810959 0x2c24160864d013a)) (q (w 0x224435181808743 0x20fc5d9810a87af 0x10f443982bf01ea 0x67c69643d985d2) (w 0x1e8c0cfc9bf062e 0x258405782e90a36 0x1f8c2cd84ae89bb 0x2f1426e8885069a))))))) (q (q (q (q (q (w 0x18141eb83d9104a 0x319c3c043d98aca 0x1eac44281790956 0x192c3e9809d1236) (w 0x1344f644dd8582 0x5145a9458f8fa6 0x2d4419f800304c6 0x1b643808d190446)) (q (w 0xebc38e8c670dd6 0x57c2db81630cce 0x12bc4fc83930f02 0x12ac1a687e3087e) (w 0x1374412858f110a 0xf64160822512f6 0x21cc3e988890c0a 0x213c4438565087a))) (q (q (w 0xe04a81f710c2 0x1a941b18def0661 0x16a422d40958cae 0x2bfc04a8b1d095e) (w 0x193435287a10282 0x5c235881b1356 0x1e820fbc003087a 0x11ac43e887908a2)) (q (w 0xc21e8bcf03ee 0x7dc2358b0c83ef 0x1b43bc41f78006 0x42c0bd826b017a) (w 0x1dc15f88d716fe 0x144c198896882f7 0x1254465812b00e6 0x3f44ec807f0cda)))) (q (q (q (w 0x1c840bd80ed03aa 0x10f400b87a1028a 0x26f457f82e90cca 0x25b464b40738c9a) (w 0x2d1c057819f01d6 0x1cc40d8bc512c2 0x21f45868a0f10ea 0xba41938cd508d6)) (q (w 0x1ce0fb8003087a 0xc039843d11c9 0x5ee160804a80e7 0x1a9408a881b0262) (w 0xc21e846b1356 0x11ac00141f780e6 0x25940bd8874844b 0x7dc112843d10fa))) (q (q (w 0x11ac426407380e6 0x1ce0398003087a 0x3034602817118f1 0x38c46b82030506) (w 0x23b43cf80d901ba 0xfb4410864d057e 0x217c1bb86a50cae 0x26745b38c5481bb)) (q (w 0xddc1f483110886 0x26743048aae82e3 0x21bc3cf817111a6 0x219442f801701ba) (w 0x5c64258bcf10d6 0x14ac50185dd0341 0x23b4256879f01c6 0xfb46ef86230c76))))) (q (w 0x21bc3be86a50cae 0xba417282e705ba 0x219c5e7817105b6 0x212c42f837710d6) (w 0x454410417190ca 0x45642f86a507da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,77077507511629394467561512),(2,1842018980395655174),(3,32040297603300881323958291),(4,127008962437172),(5,132506184319063),(6,15100993588),(8,8301958167859664371848),(9,14631420108),(10,1040432681274720391),(11,163),(12,119860593524871),(13,8892375604550803234868),(14,774709855079800873),(15,1499188),(16,15033172055),(17,257515709381282297887949234194),(19,257522661221307970811783872528),(21,309517049897614463419134754832),(22,4630945797),(23,1139528363938881564),(24,71335072956957909446852756),(26,9002857885867223064628),(27,1835152),(28,1153060607123234868),(29,59243416400319521383055493),(33,10323015091251149789876655807146341079948722307076),(35,2619671861042086060036),(36,4464566976134219358215),(37,1031441974760751156),(38,8892362056913650090024),(40,2576143351783131516643354649919529),(41,9408924972111030313161),(42,110016861775403971802210345),(44,1148550411634647175),(45,140203169079348),(50,74357387060083135437152273),(52,2656412220204165152772),(54,55617340003327623834951720),(55,9195020328),(57,631421964071177964935715659816),(58,9195003944),(59,9731907624),(60,508963388110790697),(61,13490004008),(62,139102516093015),(64,7859159749997756579892),(67,140200014700596),(68,72845898136035275568423069),(69,1139547059461562455),(72,5172640919436731045547946879402036),(74,631425893670464097779551805526),(75,9298194951023394496617),(76,1148548762098712766),(78,1148543811342204968),(81,2535563675180585292790830895366185),(82,1080973868913197153),(83,6383280597668063223860),(84,842259452048605331),(91,9798992004),(93,14905446623357677412390),(95,10000425012),(96,1787976884513071108),(97,1139511871331786804),(98,117107988783156),(100,10537312308),(102,10000310324),(103,2555860939762476901350322098241609),(104,14295408692),(105,86321663090740),(106,117108525670452),(107,117107988668468),(110,190836766273688131671674552542335772947624250592108584),(111,117661971693620),(114,1116958684124471319),(116,802216581217963559589350285382),(117,144296839413377551044219908672108206817310),(119,1008924524165496928),(121,68725986992191),(123,999917328065290387),(124,1139511322648936488),(125,1139528367764086881),(129,1108007568553853113),(134,14499546182396724600850),(136,75566055071188231870718099),(137,633902378470154041183381504157),(138,42374274409553146151923256738449883176),(142,119687788433222472697184287),(143,8388845589),(144,69825901289551),(146,77380661420844620061180066),(149,76170443977819527712964661),(152,9335079445721493610551),(154,3691241499),(155,30239321481223),(157,269902968640626434002379194396),(159,1148557009174143191),(161,10470162529),(163,5172588922931881048809895034667170),(166,5172586445541567549735895783719047),(170,954875284611965093),(171,5192928284428313593659594359890082),(172,1148557009375518910),(173,1139543211977056444),(174,136353804877944),(175,468430991397560388),(176,9408879933364500881543),(179,309517048606315353912587206660),(182,1040457421293019176),(184,347127895764742126751745502080149649530920),(185,10773132750418941878276),(186,609136623815170812868958421032),(187,8523669551),(188,95118829191208),(189,1031441968183803944),(190,90718635196456),(191,125905154768936),(192,5192928280800908504110005765275701),(193,633902378470275652668515172404),(194,125905692565556),(195,69218825511269061469970484),(196,774709854475821097),(197,1026915284114505769),(198,1026915284114505781),(202,262474420308376188456381071364),(206,69825901027375),(207,255045873452135718322981560338),(208,262460819745340580137078677510),(209,10847144907794660253702),(210,10847144912193109417993),(211,100617059360808),(212,96218475716648),(213,127005338427432),(214,100616522227752),(215,127005875298344),(216,9408924972109150609448),(220,819750800901324841),(221,1139528365683712054),(222,574473698252265853157117050920),(223,1116994424627699753),(226,1148549861341847756),(233,9372026963314640625769),(234,123707340284036),(235,128104313167912),(236,101716705206312),(237,100617327550504),(238,101716705189928),(239,626471413061293559543624073380),(240,6789194543930004275240),(241,77380144857960215316136109),(242,8560081975006121230376),(243,8560118003803140194344),(244,8560118009300832550952),(245,8560118009300698333224),(246,1071983720276877513),(247,9334975825542240157836),(248,563007133193936966),(249,311994441502403637526588129310),(253,563012083211083817),(254,8560329705974398378119),(255,5192923329040936284947638702899240),(256,102266259734690),(259,508963937866719277),(260,8389115949),(263,2576175538527417598276564371021897),(265,34156065519223753127968817),(266,2109625635586060784199745228816388),(269,9335097462319832473640),(270,279253417023905833),(271,138554371768461),(272,139103657795686),(274,77077507471096997821227048),(275,3911173669917072728105),(278,1139542655241158743),(280,5132068673496107718014827326111780),(281,7449534511),(282,68725651234869),(283,631425288912419899384035377314),(284,6789226075175448133672),(285,9408924972110761762992),(288,631425893485888556901463408668),(291,572025878998343733),(292,16040190086),(296,9335137995816191992004),(299,4612194969170645196841),(300,508967238012149805),(303,40878588655868438485289975538365308936),(306,97318524297256),(307,132503030849576),(308,1085469776657268881),(310,132503030833192),(312,132503030603816),(313,12282388532),(314,12550823988),(315,12013690932),(318,74357940935334443680751763),(319,76171182140351087094431797),(324,68723033874452),(325,101716839407668),(326,103916265316404),(327,8892375579807630630952),(328,846777896022474804),(329,9002857885867223318580),(330,18777455051249194761435463142500114436),(331,9002839868169239298100),(332,9002857882567748780084),(333,17614137138785050578427537208484732958),(335,1148557009375502524),(340,8523053361275547402280),(341,633902378027454651380615872553),(342,604184865318429938479321612437),(343,855785096552431766),(347,1182081070102317080330771601946636114634981382),(348,631422266265793366462084489255),(349,9076883578784056729640),(350,12416639028),(351,12416639016),(352,12415565864),(353,16711622708),(354,314474553079809161884552847415),(355,9150666052578913615913),(358,609138438975003871660595593416),(359,802216581217963555740656402436),(360,626470506440724837014913581108),(362,76473450461726246140805320),(363,38388006963244342912204860),(364,123709689569481),(375,238715522013962260),(377,68725986730013),(378,8560320698773867495464),(379,307041168527758110209454997532),(380,9002853371271070253108),(381,139100906020916),(382,68723436593172),(383,15100198942),(384,5192928284428498146667626071605300),(385,139100905775156),(386,76473450213997476484194449),(387,633902377990552206066352316566),(388,14227873876),(398,5111721881338268821698138855972949),(400,2150192940648261501929174795075588),(401,571990141984759834),(403,46733271146501),(406,15905824828),(408,1148541615004549206),(411,69823015288879),(416,2150086463296555454085836904218628),(417,69822255308792517060386856),(418,139096341798967),(421,4612194982366664106057),(424,11601918236425885986234161526010847453475324149804),(426,468429892288323589),(427,20771479616326887109168025268530839593),(428,9445818459157528158248),(430,117106511970391),(432,77078356151924928558637204),(433,631425893670464097783578378397),(434,563012082606973001),(435,1026937276964864197),(436,144297005019182631150448742424893144055812),(437,1026932878649892996),(438,1026937276696404100),(444,8855337961076086874140),(446,1134992876326527029),(447,1080973869852729374),(448,77078356138414129341022365),(449,69826371133527),(451,77077913371530808257183840),(453,8117414155483543019572),(455,1139534415615606868),(457,455599717853449878307902922804),(458,25995041347460474903707669),(463,4888650045273899197649841059971124),(464,347130055983237780197513974207500142411816),(465,1787975784867209222),(466,72544293960510362747117716),(467,1139527816062410804),(468,508963389520404559),(470,8389042205),(471,1837526928123871308),(472,1012666387638228292889693560853),(473,923326994590113926),(474,1148550411231920335),(475,1153061708783010014),(476,1139511872741154868),(477,77078319244940828349309135),(478,100615448461398),(479,120960574849076),(481,307043285808307049324398321692),(482,468425493705203782),(483,959370087072161844),(484,8389238853),(485,172881555277442533867509609373592983945236),(487,8412616103307057635356),(488,77380144830940816575168676),(489,77380144857963515462033613),(490,9445818464106941358256),(491,631422266080875579509436055605),(494,116561655931021),(495,77077913344504263832076450),(496,69825498636335),(497,9335065897534787518516),(499,36573732668494825799581704),(500,468430990793498671),(501,3726571094802407170056),(502,1139528361589792823),(505,2515298597342057153912695135895557),(506,9335097462319832735945),(508,9371981927318366920809),(509,77379960331966627763953717),(510,932341889620869256),(516,77077913371533560258347208),(517,172884213855163229082985106357522704965702),(525,4169459613798484017169),(527,6241558557),(529,38085258954455229361668140),(530,36574064813484140019458089),(533,33853944789819433645621292),(534,42540468501084985392467753092034994338),(536,77078356151939224693080148),(541,594278926820349149864434663557),(554,1148550411231813822),(556,3099219652964123844614),(568,138544975355957),(569,562996687296487477),(575,136903425425480),(576,41210936217150139612369968049456316456),(578,4464566976134219612168),(581,3099332257799154663445),(582,9076897086833824587954),(583,77078319285472674971369662),(584,8228238769199542075532),(585,9076883578784056991945),(594,37782510909642816819871748),(596,72846562322402519974977681),(597,455599717853449874458806747165),(598,1139536058171293783),(599,486445391383535689),(600,14294777886),(601,139103322218702),(603,5192928283823850728894325843427490),(606,4464440855001540378631),(607,594283158466672309414565298359),(610,348491517900040969106030820321029466202153),(612,876630),(614,463918595274367017),(615,153824911881255357140351893032896446406709),(616,544994385696464934),(623,172884213875445638686526087308729267994668),(624,37480722248663321169739820),(630,33854018585804027250196524),(632,1085494519158989007),(633,311992929939422362203222278174),(634,1139534415481462938),(640,12819284141),(647,33854018585810625662386222),(648,33853944789827131569438764),(652,15436906723),(654,68727060734029),(655,23295503715937174371699214289666147320772908449822),(658,1139543211977130070),(659,262460819782225059435908317188),(660,33551454981412405790564396),(661,495452590638293065),(664,1062977070777794724),(666,8892344033168151609384),(667,69822679736361),(671,15905824821),(674,572025879736582199),(675,631424986422665533903313625238),(676,8523364136588206456872),(678,1071984270166769830),(680,9298113876332685008950),(683,77077876509571710413684926),(685,14363033697),(686,4949502223728763490358987644542993),(688,4169428079254102941764),(689,38388006967750691788636218),(692,309519165997400627436425879556),(693,563016481458921508),(694,1260140484443277444373002236983227773513441284),(695,14363033629),(698,454903697760395269),(705,128108608659496),(707,132506789404712),(708,128108608430120),(709,9003096601389707141321),(710,132506789388328),(711,8892362090994416910376),(712,631419546256495281921452195974),(714,12215091254),(715,136353669906519),(716,144297005566904261862805316873531551195206),(720,309518863655422903468123865104),(721,572025878662799413),(722,3837386668332997222436),(723,633901773527669423098173825172),(730,968362990125498500),(732,7859236316688510255249),(733,9799016488),(734,9335137994716412035158),(744,10773348927599370608649),(745,1135039063399170220),(746,5172640920948884669455339540160674),(755,13503588680687564865614),(756,190830463079496144479296466868762679557274151145553942),(757,631425893485992153446385729588),(761,15034138720),(763,8560194574342788775976),(767,463926290647785513),(768,1139537163924217958),(769,1144046262788145343),(775,8486403093895547002934),(777,55531041890309),(780,860287595594170409),(789,14227767325),(790,1031441968183820340),(799,16980549684),(801,16443547700),(802,16443416628),(803,968374537145335848),(816,562996687296438293),(823,76169706035981390422179912),(824,14228357204),(825,9003096602489420095689),(829,21103786607845475841690705882465648684),(830,1135007168904003638),(831,1153060608667254972),(833,463922444504735766),(841,1148550411634614491),(846,1153061708313116862),(847,1085469776657268776),(852,123709420126292),(854,116554071703607),(857,213856219611140),(858,70126220757660545743331415),(859,216055242866692),(860,218254266122244),(861,2535563670948754556267826742935596),(862,1751958533056086060),(863,222652312633348),(864,9334953287748799856712),(865,224851335888900),(868,7932955736791659372584),(870,123151745204276),(872,3350805),(874,62126568153133),(875,32039854985043497118449708),(880,262472305868936625200916824080),(882,7971256876599431582519869871276036),(883,3252517),(887,3252519),(888,117661971939383),(889,1769972931565568044),(890,1751958535203831884),(891,1783483730447679532),(892,1769972933713313868),(894,1842030525603495980),(895,4612194978517903646793),(897,468430990793433129),(898,562984041973194793),(899,105016045478050),(900,138554573168781),(901,262473514794783262530454724612),(903,3318085),(905,8855446014477700882473),(906,11053788213384889786734847766756200356974057390120),(907,3252551),(909,14294982728),(910,1824016129241759820),(911,1783483732595425356),(912,117661972430864),(914,1026938369831780393),(917,125358688600164),(918,508966138500685841),(919,1035894441795461150),(920,544994935318421577),(921,62129185595465),(922,1040449723704950824),(924,3959857172),(927,9408979022453854183644),(928,32988906004525),(930,116558702215199),(933,9372080965826292457557),(934,77380661380303427321823394),(935,5192893616968061289941071225987127),(936,1135007170179334231),(939,18777455051246776467051858116984610820),(940,68726725288021),(942,9445872477611964604468),(951,1103486374659940518),(952,8560329682882506645654),(953,604183958513357732669514031252),(954,508963386433019940),(963,132506184982568),(965,1022420481855356980),(968,9408884439713444389047),(969,140200551833772),(970,563012079989465129),(971,1098979475155214388),(973,596757224566015142690764685352),(986,454910295165706269),(987,8560329707622524969126),(988,9445872508951535780027),(989,4169401060405856100425),(990,9408979020804116422708),(991,567026410868623620380370993182),(992,121508518387858),(993,17046683732),(994,981902380739707084),(995,77077913376038260135559344),(996,16644759672),(998,1008888239140634677),(1000,563012082606874641),(1002,16643981398),(1003,3837386678229943779335),(1004,9408879931166014644374),(1005,8486403079601895841820),(1006,9298239987019668201577),(1007,3837359663229853835334),(1009,68726255427661),(1010,414377900130246676),(1011,113811198795911),(1012,2150086463296555463087537526980612),(1013,37480722248671019093557292),(1015,77078356138423475189858356),(1016,9408979020804720935127),(1017,101717106917416),(1018,572019281593229374),(1019,1148557009375387855),(1020,9408884439714182652111),(1021,21103766332864117257644812964867719212),(1022,15053115179580162408479),(1023,40805157536115261268631572),(1024,4161200135),(1025,131956026753228),(1026,1148557008301646014),(1027,626472622282310627746025013436),(1028,68723033874473),(1029,8389042221),(1030,64382089098034530724585524),(1031,123315045764145496264917068),(1032,68725987065933),(1033,123314344778866794380795980),(1034,37782842987081437110960174),(1035,6612323053149397508778612607746054),(1036,846777893941313576),(1037,117661972742198),(1038,611612505554079163135789662260),(1050,55528894308372),(1051,1130506872912248884),(1053,1026930674324283433),(1054,76775866302980553704636468),(1056,15034122324),(1057,5838921759),(1058,982956431121395484359771201542),(1059,9003051565391755378821),(1060,117110202761270),(1076,3837377677628094717993),(1085,3837359667078278750276),(1093,42540468506039465927891830389152694429),(1098,508963939410436175),(1110,16912310364),(1117,69825297047583),(1120,69825498374175),(1121,139652271947848),(1122,2576128480483544409433133333757958),(1123,1071984270166614182),(1124,69826572509246),(1126,72846303856306410151280680),(1127,16711843924),(1128,8744711522236567945300),(1129,68723637919792),(1130,16710795336),(1131,77075810226505035684167720),(1132,72846340749789059206938664),(1133,6443139144),(1134,15100182600),(1136,6443155528),(1137,123709420126280),(1140,1040457422434017446),(1141,9445881522748867313852),(1142,5192928283521803164900275335512086),(1143,8523595831),(1144,9408979022453115945148),(1146,1992383480595245744132),(1147,81919253839900),(1150,3837377660034230853670),(1151,33539064520726),(1154,1139533865389334624),(1155,1026930673384751189),(1156,8412724213887370338400),(1157,9445872508949925167261),(1158,2576128488947131960393757058433042),(1159,4686036002956609290295),(1161,1112515566226948150),(1162,1148522920622260386),(1163,572010485164662857),(1164,1153060607593250925),(1166,941309501624582152),(1167,9445872513899069415476),(1168,1153060608667254963),(1169,118207634505758),(1171,1130504672546816052),(1172,614085967227608363417577095313),(1173,117658213949526),(1174,14362001437),(1175,33854018585813373099032620),(1176,14362091606),(1177,8523276326),(1178,55529364168745),(1179,968375087236694163),(1180,9076897086833690108082),(1181,126458937524310),(1183,4949482416688577983912224267509798),(1185,3911092592480805240836),(1186,9408979023553500029150),(1187,54168495252367660237337110322134188038),(1188,1139514621251829812),(1190,1080973869852729385),(1191,2515288692007837601090940189351956),(1192,9335097462319832735908),(1193,1139514621251829917),(1194,13825794191),(1195,1148557008704381135),(1196,9408947497255791452338),(1197,508962286787174438),(1198,77075810226508334890238102),(1199,9335160520960953245874),(1200,8389042196),(1201,9445818464106941382829),(1203,1148555905367113890),(1205,8389533741),(1208,15905824860),(1209,73753035317191151377686620),(1210,8412616117598292582454),(1213,2064508),(1216,14363033630),(1217,454914145604149268),(1218,851275997957562420),(1219,4169419070955336572998),(1221,2150192940648224576927375594668036),(1222,9002839868169843277876),(1223,990895282651799685),(1224,15034024008),(1225,117656267702335),(1227,9445881522749001547966),(1228,17046683745),(1229,32039928803546089866297350),(1230,8389492789),(1232,8892267487368790024334),(1233,17046528094),(1234,508967237810987025),(1235,4868332964281059952613237246247048),(1236,4095645602710534299656),(1237,138552828133500),(1238,16912449633),(1239,936835043887792261),(1242,13422567496),(1243,16107044961),(1244,12214607926),(1246,68725181423645),(1247,3691298847),(1248,8523538463),(1249,68727060865116),(1250,249),(1251,139652339761278),(1253,16710901844),(1254,74357129228999522687311910),(1255,68725986992188),(1257,139648446742625),(1258,69825498636343),(1259,16710811732),(1260,123708816728197),(1262,9003056068993060470893),(1263,14428995614),(1264,123151745278007),(1267,136904230830167),(1268,16711860309),(1271,123151745212454),(1272,68725181653069),(1273,69826572509278),(1274,17047216301),(1275,1139543212379906212),(1276,468429892288585764),(1277,68725181480989),(1278,38387490413869084560539692),(1280,455606669324576698553827295284),(1281,463926292795432998),(1283,12684009508),(1284,1035953266741813289),(1285,69824827285535),(1287,68727060865084),(1289,40878446666603678975598469288791932976),(1290,4989928379747691696418005302566985),(1291,1139511871801630772),(1292,1842040974185308206),(1294,1035937873579024425),(1295,15053020599040051159118),(1296,69823015346224),(1297,8855401035659521876039),(1298,9076843046387410083975),(1299,9076870067985376133286),(1301,1022420481855488052),(1302,1022418281489924148),(1304,32039744304579054861140012),(1305,631424986976031819071848169606),(1306,131949516382249),(1309,1080963973643952151),(1310,4058752127208035786790),(1312,9335137994716411568180),(1313,563009332753956893),(1315,139652204838999),(1316,981897982156251301),(1319,117659959222405),(1320,1751958533391613983),(1321,42374213577169033840686215347518963760),(1323,8892344050210917417096),(1324,8117414159882394960005),(1327,9408924968812025708689),(1328,17614339997536455949200827289299992582),(1329,8560329705973458854023),(1330,1135007172124975158),(1331,633902378211998707192077582498),(1332,1135033560404377661),(1333,15301640289),(1337,8275532637153536987399143838810156),(1339,9371972920119111884869),(1340,139650191056950),(1341,56628540153878),(1342,1026887242540720158),(1343,9371972920119112179817),(1344,1026930674324283422),(1345,1080989268317249641),(1346,10182985563245180526596),(1347,604181237950323944080475234374),(1348,860283745827127432),(1350,4169432588350818648072),(1351,465521069196382937781298036788),(1352,9445881522749001416894),(1353,69825498669118),(1354,495453140528062505),(1357,33539064520742),(1358,572014334193360943),(1359,1117018059497611305),(1362,9335178530961013309619),(1363,117653516050487),(1365,47832447131655),(1366,69825297080351),(1367,495453140528324681),(1368,1751958533391704108),(1369,16912310332),(1370,4990022472861050969603798968434761),(1371,9408965508355497582782),(1375,123159664885846),(1376,8523276319),(1378,9408979020803647135934),(1380,8389484636),(1381,563007134804648013),(1382,8389361723),(1383,57181517045767),(1384,77078356138419077612617814),(1385,1085494519158644788),(1386,9445881510652762874046),(1387,17614299400537456790225941803330404373),(1388,8523595835),(1389,28412966872745218215682052),(1390,279256165937225769),(1391,9408924972110828986569),(1393,68726255132717),(1394,108312969494662),(1395,1148538315932745878),(1397,57181383303245),(1398,69825498570814),(1400,9408979023553701355727),(1402,1080982120351064196),(1404,1135037413527888044),(1406,633902378359595188228338614447),(1407,117661972529180),(1409,9445818460806795624557),(1410,1819512527466668073),(1411,8892375605650314944687),(1414,126458200227942),(1416,1918587496001439842308),(1417,314468809981099630207420448812),(1418,9335151509363249086651),(1419,463926292258414633),(1420,77380661380308376600780976),(1421,954848891298914397),(1423,896324634721984520),(1426,14610393321811267543116),(1427,70126220825214540153864254),(1428,4612194982366664065072),(1430,10469777436),(1431,2039892),(1432,1108007568553459783),(1433,14362091605),(1435,9445818456959444689053),(1436,136903560691809),(1437,123159664394325),(1438,8117490733720443977873),(1439,2039904),(1440,508963937866604583),(1441,563007134804582473),(1442,2515298598550983041090666382344268),(1443,6912663599),(1445,57181517520975),(1447,8389361709),(1448,88255422209536210590040068),(1449,10256777048639016255506),(1451,118207835955252),(1452,77380661434355418943291554),(1454,314468810017979606455237853228),(1455,68726255165481),(1457,68727060865077),(1458,130299108040772),(1460,572019281996005407),(1461,4464566973385440542788),(1462,1022438075987951764),(1463,2535563659764862379092122265501700),(1465,455617247499285297356117565513),(1466,1153061708313092311),(1467,101165136257033),(1468,9003096605238333579428),(1469,1247555376938336332),(1471,828748653166469253),(1476,262474420197695722363648262148),(1477,38386567995581362793119774),(1480,9408884439714182586569),(1481,14361993246),(1482,9445881521099398504670),(1485,136353737015382),(1486,9335178530960543547549),(1489,8523726903),(1490,69826572509239),(1491,122608030015634),(1492,9335137996365948010660),(1493,8523395679381877678135),(1494,9408915964909225197750),(1495,8523276310),(1496,69825901027369),(1497,9999712309),(1498,3557007380),(1500,959367887646392372),(1501,14295171158),(1503,17946728136036408230335954463022858286),(1504,1135039063399170237),(1505,508967238012370985),(1506,8389042212),(1507,8892253978219175354504),(1508,16711860310),(1509,1080990362929848399),(1511,1080990367828877417),(1512,9150634525732254580777),(1513,77380661380308926557970608),(1515,1067415241073754160),(1516,626473226745130295440045637693),(1517,1148557009375502556),(1519,959351393092788276),(1520,9335178535360133562461),(1522,30829305680793252013326340),(1523,262474118076966323544475885574),(1525,123154966773791),(1526,86321663098964),(1527,71939646596753318401589398),(1528,69825498685502),(1529,963856090553565245),(1530,1144046262788145329),(1533,8523251547150365376678),(1534,9408911461862038323398),(1535,9408924972660920205478),(1536,1112490274037334068),(1537,1080987620459790493),(1540,1179745),(1541,626471413061253001856599474333),(1542,30225359338369546704797702),(1544,2515281252579283758371413082554396),(1545,4169459613798484222000),(1547,68725651185709),(1548,131957436235919),(1549,69825498636350),(1551,262470492295739760873408970758),(1552,3837359664329499680836),(1553,77380587593332633129058480),(1554,1139542661952815261),(1555,2832529517943985306995213925517512490407485446),(1556,262472305979671137239970709532),(1557,6571810230749138825169523169632326),(1559,6778429485),(1562,1918587497101152796676),(1563,508960090381541455),(1564,455599717853449881056681992244),(1565,8389304349),(1566,626452670652278849438684184604),(1567,14832083004),(1568,77078245444448234050519202),(1569,628950010307908959221265989684),(1570,5704687645),(1572,963883583378350217),(1573,1148550411634647206),(1575,9076870068535266394247),(1577,56629010030633),(1578,37783101318059662709833774),(1579,4464575966839121977352),(1581,9445881522747390451764),(1583,7896134315035445354647),(1584,1013427577728589958),(1585,2150187976193350061137708989063174),(1587,6789185535631103860788),(1588,5192928284427612446227115225022516),(1589,1842030525804879918),(1590,262472608211103519599451611182),(1591,77078356138428422992183348),(1593,68726725238869),(1597,307043285734533586578026397724),(1598,103911432634409),(1599,563003286044237904),(1600,14362476630),(1601,69825901371471),(1603,14362280022),(1605,14646962515047495122948),(1606,15034138710),(1607,508966138500743209),(1608,62126568210473),(1609,68726724976693),(1610,13429788191944442781740),(1611,262473513798528459466831339524),(1614,68727060545581),(1616,262474118076930293647676858374),(1620,4464621016579760840745),(1622,279256165937127461),(1623,25994192765694140628385796),(1624,414377899861377029),(1628,9445881521099398504638),(1630,468412297619251205),(1631,34088081924117),(1634,68725584339004),(1635,68726255222829),(1642,8389484597),(1646,1008892638194090080),(1647,8389492795),(1648,66528037658665),(1650,468400752277233669),(1652,508966138500735047),(1653,29140078370836),(1655,1148550411634647238),(1656,16912310325),(1657,9408695262138332397718),(1658,14610384314611744284750),(1659,68723436593188),(1660,1783483730783207455),(1663,46732801286149),(1664,563000536124137532),(1666,3837314620635906121735),(1668,2150192940647117619141323096498182),(1669,9003096605238333579460),(1671,76171181631383852504711209),(1676,1819512527802261548),(1677,468400752277250055),(1679,631425893670518143178331570230),(1680,4685981958661636489257),(1681,123155772080159),(1687,1819512527668027438),(1688,100066027905078),(1692,15301640221),(1694,1035953272043544681),(1700,69826572173359),(1703,8523317295),(1713,1035953273721266281),(1714,628947897750361596845895303334),(1721,74357830281905344559308966),(1722,16643981409),(1723,1278049),(1724,16644833400),(1726,15033876534),(1727,77380587539282836839481501),(1730,123157517402166),(1731,126454307012705),(1732,109961632555080),(1733,5192928280801425499380663983726754),(1735,131951865233505),(1736,1035897736974901278),(1738,1153060608063275196),(1740,69823149498407),(1741,508966138500735024),(1742,136905304703072),(1746,68725986992181),(1750,16913268860),(1754,15435874401),(1755,15436873830),(1756,2400521),(1759,109957001838647),(1761,6936718951975306297477),(1763,77078356138431724748464290),(1766,8560329707621518287023),(1769,103910627254313),(1770,77078356138405333248000157),(1771,486445391383175204),(1773,9335151509363181977757),(1774,4685936917166932197420),(1776,633902378470208070085325897885),(1778,125354795368545),(1779,633902378470275652120437309614),(1780,17047486590),(1781,32038784961280735921094660),(1782,16107962480),(1783,9445872513899338244253),(1786,4169459609948582707241),(1789,32988905971753),(1791,9408979014206778474653),(1792,454910296507981865),(1795,9335151509363719110844),(1798,1463728157239992364),(1800,14227791902),(1802,8523751471),(1808,1139534415614607388),(1809,1819512527131099156),(1821,3099179116718851145732),(1823,3210111786588733227012),(1831,17046437975),(1832,954832945830068279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751606 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cb461585b31c19 0x181c33541f78832 0x219c29e81f7004e 0x28f20fbc84b06ee) (w 0x1dc3058481031e 0x92c1308761004e 0x208416081f7067e 0x21944358655003e)) (q (w 0xc0b8811510de 0x1cc425822510be 0x110c5df41f7979e 0x14ac1d485ab0bba) (w 0xb0447b829084c7 0xb6c131886302fe 0x21bc0fb82ed05be 0x89442f8171022a))) (q (q (w 0x212c433886510d6 0x1ce0018bcf00e6 0x89408ac5251355 0x5c6001843d00e6) (w 0x1fdc2e384b30cfd 0xb4c27a41f78d4e 0x7dc2fa80130402 0x201409f87f702b6)) (q (w 0x7de260801282b7 0xe5410283a30239 0x2f14174833f1002 0x18141428b47154e) (w 0x14d2102c43d05d2 0x51439080770106 0x98e00b86a70e9a 0x235c1ac836d0111)))) (q (q (q (w 0x10bc26089d903aa 0xafc3d082630662 0x206c57f80170d4e 0x89458689bd040a) (w 0xc21e807302e2 0x20c468f85ea8113 0x2f4a0b8c0170c96 0x5fc1e88013084e)) (q (w 0x24720eac6a70b1a 0x249c5a88afd004a 0x3243738c671802 0x16a457f8cf502c6) (w 0x12ac1c9852302be 0x21d44d5834d095e 0x1a9c160817b0a4a 0x10f42b288790f9e))) (q (q (w 0x8162de813082bf 0x894586815f1099 0x1cc001843d0112 0xb7411781a08113) (w 0x38c2958a0305ca 0x2f6c47684ad01ba 0x195c1d08af1071e 0xddc2b288670f96)) (q (w 0x20843cf864d10be 0x13ac06740dd8d4e 0x218c50a8b4309ca 0x19343428273013a) (w 0x38c10a409d857e 0xa40c7822f0bd2 0x2f141428aaf0a82 0x21bc04e82e9088a))))) (q (q (q (q (w 0x208415f879f01ba 0x159443386050d0a 0x217c356885f06ee 0x2244258865044a) (w 0x4a001c00300e6 0x1a8c3fb81131116 0xa039c64b0cae 0x98420d408988da)) (q (w 0x13f425d8156813b 0x1fdc1c08dd50026 0x1fdc25940dd8d46 0x10f459988728227) (w 0x57e21e887c82af 0x10f44d5829f10e9 0x55a0d0c2db05d2 0x50457f40898112))) (q (q (w 0xe23d8002842b 0x141c60b40898112 0xc0448840844b 0x2b5c1128ada8007) (w 0x2264b08bc50052 0x2522112c4fd1005 0x2bd41588035034e 0x1fcc07c895d0f26)) (q (w 0xd631f864b04e6 0x236207ccc5b12bd 0x1aec30a426182f2 0x290a131cc731b36) (w 0x247a135caff17e6 0x5c02642b18cae 0xd6613381ea809b 0x1cc21b6c4fd0025)))) (q (q (q (w 0x25d43098a8d0ada 0x20ac4168825104e 0x1d5c0214381903e 0xfcc20b834d130e) (w 0x5240a8879d0f4a 0x251a1c9c9b7120e 0x1b1c5a08067081e 0x1b0c3598be50e32)) (q (w 0x51402482a301b6 0x184c3d189bf062e 0x213c442888d0093 0x31146d283928743) (w 0x160c22985390727 0x114c29c83a10aaa 0x160c1c085830aaa 0x25540f243818aaa))) (q (q (w 0xa0c03b89a702c6 0x105c6128bd91812 0x1e743b686570c76 0x31146d281490f62) (w 0x153c1c6824883cb 0x302a124c9550a96 0x185460485a904ca 0x18ec10d8417184a)) (q (w 0x5243d8879d0eda 0x7941258c451b4a 0x5c1c085170ff2 0xdfa0f2c9b70006) (w 0x2ad20f2c1e50292 0x2a0c1c94265882e 0xc229853903ca 0x77431d89dc83cb)))))) (q (q (q (q (q (w 0x94c08588910c22 0x29844d387cd05d2 0x1dc2eb838d181a 0x152c2a780d901b6) (w 0x1b5415188010eca 0x26fc18b8145031e 0x222429c87a30492 0x146c446884f0aee)) (q (w 0x192428b87f90a2e 0x22120eecc450f02 0x22342bb81dd0092 0xe046be81e5109e) (w 0x12622980030a72 0x12602485f31666 0x3d415f854902e9 0x160c28b81fd035e))) (q (q (w 0x10a0f2c64903bb 0x105c08589870156 0x1e943ce8613069a 0x16ec4db814902a2) (w 0x114c07a82bf126e 0x6bc29c81e51506 0x10ec3b240438006 0x261c61282a90832)) (q (w 0x213c1b78389071a 0x6bc15f8937111a 0x117c34a84be83cb 0x504448878103ca) (w 0x22142dd87a316c6 0x77449b82af0c6a 0x223407a82bf0c8e 0x6bc32486850086)))) (q (q (q (w 0x5d2021c0490006 0x16445128057057e 0x192428b85830f6e 0x10c0ab4049835e) (w 0x7964008c0c8087 0x2382124c46b0085 0x112c33642538aee 0x80c64b81e486ff)) (q (w 0x9fc29883dd0256 0x2ecc33680af092a 0xba44b08163064e 0x160c04a89ab178a) (w 0xc32480170a36 0x311457f843d10f2 0x25612480431036 0x21d40988b631355))) (q (q (w 0x206c426887d012a 0x256021843d0492 0xef20f2c0490005 0xafc15a83a5018e) (w 0x3784478867f0c52 0x1a9401789570966 0x21d45b189ab188a 0x6bc124887d03ca)) (q (w 0x5c021843d012a 0x11b4017c0030c92 0x1e4c0a3404382ae 0xafc2fb81e90422) (w 0x2560d7858900f6 0xbe021847b005d 0xf52021c2d517b5 0x1a8c5ba80130f0e))))) (q (q (q (q (w 0x161c2f68dad0fee 0xdfc4b041478006 0xbc0a381e585d2 0x371c2ea88ea828f) (w 0x8462f686490d46 0xcbc2dd869f1199 0xafc5f78bfb01da 0x17b42c381af118e)) (q (w 0x51e0a3815681db 0x12dc3fc842f0025 0x1a9c27c8b950c62 0x9b40f142498d26) (w 0x18c434b81250662 0x17b432481af0a96 0x26aa092c6a70b0e 0x10f4426820503ca))) (q (q (w 0x32020f2c0170492 0x208c0f2823b04e2 0x51c124843d024a 0x5c001802f0b0e) (w 0x75c0a682a8805f 0x20643c5827502f2 0x3241dc80c3142e 0x51e16086850606)) (q (w 0x5c01a80031b0a 0x19d4148414d805e 0x145c0bf852f055a 0x17ec62741d78c7e) (w 0x9d40bc82a90402 0x30c50b88190f16 0x1a1418180c90772 0x3614061c2c10c92)))) (q (q (q (w 0x5c4bd8035029a 0x209a01ac02f0006 0x209440f814d9872 0x796139873482f3) (w 0xab41ed8bc10521 0x5fc321852f0a66 0x5e4136c5170b06 0xc33282c103ca)) (q (w 0x25ca01ac035005e 0x5e628b817f0c86 0x4a01ac46d0069 0x1fdc351818316ea) (w 0x80413a829684ff 0x5fc32182bb055a 0x161c00b851715a6 0x209440f814d06ff))) (q (q (w 0x25ec160846d03ca 0x5c32485ed04fe 0xd6001802f006a 0xab44a8822518d1) (w 0x160c0bf81d70ff2 0xa4a0a6c63f0a2e 0x51c6bb41d784ea 0x5c001802f12f6)) (q (w 0x5cc6dc8066828f 0xdd41f785af134a 0x103c012898719d2 0x1c52033c34d07ce) (w 0xd344fc80670e66 0x19e446884f110a 0x241c2298539028e 0x11b44bd814d1506))))))) (q (q (q (q (q (q (w 0xbc01a829d0582 0x30c6bb41478006 0x19c00b8003005e 0x5345418907028e) (w 0x14e4160846d12f6 0xa74229802f0006 0x160c0bc4067806a 0x3245008a6a8187)) (q (w 0x16ac33741478582 0xb040a38de51872 0x1c520a3c49f0cca 0x22645a1834d10f6) (w 0x114c541814710ae 0x11b4332849f115a 0xbc00185390186 0x2b520a3c067093e))) (q (q (w 0x7d40fc84fd0666 0x1fe41ed85d31006 0x5fc321852f05ea 0xbc00185170b06) (w 0x19c33286b1053a 0x221201ac0350caa 0x19c427803506ca 0xd62368147111a)) (q (w 0x17b4033c27f12f5 0x30e44da41478c92 0x127c06182c114d6 0xbc00b814708da) (w 0x163a061c003006a 0x26143c54147805e 0x17b45ff8bfd0356 0x6ac0f4414d8b0e)))) (q (q (q (w 0x2d5a0b9c58704ce 0x8040be82a9021e 0x174130817318ce 0x5341b7838d090a) (w 0xb0425587810192 0x9fc44885870d0a 0x51c44286490bda 0xc0178035109e)) (q (w 0xd623680c3002e 0x9f415440c38ab6 0x211c15d8b910402 0x2b4c0bf86430ce6) (w 0x161c32486850a2e 0x30c2f9410f8362 0x30e2358035806a 0x1a94158856f0efd))) (q (q (w 0x51e01a843d005e 0x53621e802f02f5 0x53443a836511c5 0x30c0a389ab10fa) (w 0xc02061c035087a 0xdfa0a3c6a715e2 0x312c0ea810f03b2 0x43e3498649002e)) (q (w 0x16a421e812f04d5 0xb2c353842f0c2e 0x2be465c821f05a6 0x258c25b86170d3e) (w 0xeec009842f07aa 0x9240a389ab021e 0x17b42c386930d4e 0xc32480170186))))) (q (q (q (q (w 0x2104017c035005e 0x122c55886ca806b 0x5bc00380290172 0x18a400a8bec800f) (w 0x1a946f084310b4e 0x5431d8430802b 0x1e7c10a86a51bc2 0x5c15f89570966)) (q (w 0xbc01a800308d6 0x13c02b8174802b 0x145c2c187b70b22 0x218a014c1af0c92) (w 0x54437802916c6 0x5c15f809508d6 0xc017886b006a 0x208423586f0802b))) (q (q (w 0x560178035002a 0x1f12014c46b0069 0x3b4410404f89ee 0x161c124885f1086) (w 0xc01a80150f3e 0xad200ac02f002e 0x9cc3f981af010e 0x5600a80030c92)) (q (w 0x1bc201ac3db1781 0xbc00a88210052 0x105412c84e0802b 0x2adc2eb8bc30c22) (w 0x199418683110636 0x1faa014c25d0cae 0x184420a840f087e 0x380412e86651786)))) (q (q (q (w 0x66c25e402f8daa 0x17345f0884480af 0x17742ed8c410dee 0xbc16d82dd0bae) (w 0x5c0148c910daa 0x15c31d8e010cae 0xa12014c01504ba 0x21e67c802f8746)) (q (w 0x1a0416d833f1bf6 0x1e0204ac25d0cae 0x172c04a81410996 0xa427f84fd1006) (w 0x3804442863b00ae 0x2094446884f04ba 0x10f42648149110e 0x2112014c015143a))) (q (q (w 0x176c63586f7143e 0x37d420b805700f2 0x1b543d382dd04ba 0x195c350830d1922) (w 0x37d42eb843d0992 0xe8c675409584ba 0x176c061c7eb0e3e 0x125c24e8e0100ae)) (q (w 0x254269850d0f4e 0x97420b8df50c2a 0x192c21e84c90cca 0x1e8c3d6879d143a) (w 0xa623680150052 0x176c24b849d0185 0x37d402b861514a6 0x25612e84171c02)))))) (q (q (q (q (q (w 0xa621e80291919 0x15c04340c388e2 0x1e8c3ca846d109e 0x97459d896b05d2) (w 0x2224443888d1122 0xa600a80290186 0x1e74629830d0129 0x15e432b86650f4e)) (q (w 0x13841d58422812b 0x52451a80948187 0x54014846d0c96 0x5243d681491302) (w 0x221c0cc89ee812b 0x540148095021f 0x315a0a3c471012b 0x9744b080d916ee))) (q (q (w 0x221c446889114f6 0xa740df8095028e 0xa600a86550052 0x134c3d886ff0f39) (w 0x51e2358028812b 0x184464885a907f5 0x251454885d7061a 0x1c820a6c6a504ba)) (q (w 0x51467980ff0022 0x16a439f89210ede 0x8f42eb8c190c22 0x9746f389970486) (w 0x12cc19889810d4a 0x159c326814d09f6 0x4643e8015161a 0x245464885cf07f5)))) (q (q (q (w 0x5341988011061a 0x159c43e80170d4a 0x463268015161a 0x2f0c23d840f1099) (w 0xc441318c550bb6 0x9742b388790636 0x1e84662843d10fa 0x1e5421e8015161a)) (q (w 0x444d582e912d6 0x51c014843d10fa 0x460a3881b002a 0x258416d8dff1355) (w 0x940b28b89050a 0x1dd443a8aff007e 0x29ec2ff8c4518ae 0x21e412e80110332))) (q (q (w 0x10f40a38b0d10fa 0x33ca008c0150052 0x16a440386290a8e 0x184461289530053) (w 0x155c2eb85f90bf6 0x32440a0830d0f02 0x195c2bc80170caa 0x184207fc01504ba)) (q (w 0x19542ab85d70052 0xe3457340298cae 0x4bc66e80bd022e 0xcbc48a80830266) (w 0x4a2014c0f50052 0x145c3e0816119ba 0xb1c07b832f0106 0x1e441c485571882))))) (q (q (q (q (w 0xdc0148c250bf2 0x3fc16d82e70f02 0x4400b86550292 0x35f432b80f50af2) (w 0x1e8a014c01504ba 0xc342ab85d71bea 0x1e9207bc25d1922 0x3fe403863b1c02)) (q (w 0x3fc612838908bd 0x105c64785a90eda 0x15e400886490caa 0xb9c16d801501ea) (w 0x4401480f70f46 0xa64c880151afa 0x1cdc5e18c950c21 0x5942ab86bd0bae))) (q (q (w 0xa0c186831b0622 0x45e12e8c91126a 0x2462014c46d0051 0x17ec348861112a6) (w 0x2ac0f7412f8bae 0x4ca0a3c27b050a 0x6d40db895319ba 0x214612814719e6)) (q (w 0x50401b830d0f02 0x289c44241619922 0x3374700838d036e 0x5bc59e8bea82df) (w 0x1e04612812f11c2 0x5240b082db05ce 0x15e40088649002e 0x4c6be80f508a6)))) (q (q (q (w 0x97401484ff09fa 0xecc59e4161802a 0x33cc0da81b712a6 0x30241868085028e) (w 0x16a407f41479922 0x1e8c32a8417191e 0xb6c4ef80ff8af2 0x31143b68c25028e)) (q (w 0x4400b81610f46 0x4c6be80f5002a 0x36b401484ff09fa 0x1ac418683068053) (w 0x3d432a86650f2a 0x5242368094828f 0x17c1ba839a812b 0x11b44278161881e))) (q (q (w 0xc4467c86d7005e 0x331404a87a30636 0x15e4174896b0f2a 0xf0433284530992) (w 0x51c27f84fd0026 0xa600a8d7d0052 0xb7465480c3191d 0x3dc20b8df505ca)) (q (w 0x192429c868504ca 0x52412e80290022 0x11b43ce80150af2 0x263c3aa40958292) (w 0x17ec04e8c2512a6 0xc342ab85d70bf2 0x36449182a30eda 0x31140088017012a)))))))) (q (q (q (q (q (q (q (w 0x542bc81490052 0xda204ac1490f62 0xa8c36a82dd01b6 0x26fc18b81170322) (w 0x1e8c12e8a350af2 0x44236884f07e6 0x542bc8c45146a 0x1e8a04ac029012a)) (q (w 0x2763ca831701e6 0x25600a8029012a 0xa0c187816509c1 0x323c16d8c91126a) (w 0xf0420b80ff1952 0xd02061c5790292 0x184c4ad8c2f015e 0x1e7207bc835126a))) (q (q (w 0x309409780c303da 0x5243d8876d0f4a 0x311412e8011002e 0x3dc27e84ff0026) (w 0x30e00a8579146a 0x172c18b8c7d0d01 0x1e8c32b8c250c76 0x30c4488781110a)) (q (w 0x13f427f8013188a 0x27400a8a3501ee 0xa60148015012a 0x444573838d016d) (w 0x256401865d1006 0x1eb401481491119 0x1fa456e40298052 0x26fc18b81910546)))) (q (q (q (w 0x11ac014409d826e 0x145c2c083f48053 0x10f40148c8c8187 0x18ec2e5873e81ef) (w 0x2bc0a2806881ff 0x21a441a81d10082 0x21d40b5861312b6 0x15e40a6833101fe)) (q (w 0x12cc3d0825d087a 0x19244ab8015087a 0xbc0b088e281ff 0xc4467c826318aa) (w 0x25ac4698cc50636 0xba412e88790af2 0x3dc00880ff1356 0x1e840148015087a))) (q (q (w 0xa40af8029087a 0x2a6c2ee82f68023 0x1dd40cc8a950416 0x52464888870282) (w 0x3242014c579062e 0x147c0a7820d1822 0x66420b8079191e 0xa43d3879d0eea)) (q (w 0x7c6be8579146a 0x11b4008897b002a 0x28d46be80290f46 0xa60088015003e) (w 0x4403cc01f1af9 0xa9c61a899a81ef 0x97c0c7806300be 0x40c3c540ff8aa6))))) (q (q (q (q (w 0xf9427f838901fe 0x376c3408803092a 0x16a418180c906c2 0x175c0a78d770a3e) (w 0x192c20b8c13191e 0x52451a863f0cae 0x277c4bd857904ba 0xa407b80150292)) (q (w 0x3bc04a40ff8022 0x3241b08c250716 0x58c17c40958c7e 0x63c11f82010396) (w 0x154c28b82c681df 0x155c28080ef0a9a 0x192c04a85f90712 0x71423680c90c7e))) (q (q (w 0xb6c3c080c906c2 0x1e8c18b8c910282 0x18fc00b8655006e 0x542bc825d003e) (w 0xa407f80f70022 0x6644e6402992f6 0x942b48262812b 0x2a543ba8c570bba)) (q (w 0x3be2bc8c9d04ba 0x1d64227860d06ad 0x3de2bc8417093e 0x13ca07fc01f1371) (w 0xfc42d88111890e 0x127c5e18c8f0a1a 0x104421f80f6822f 0xa8c68d8c3481ef)))) (q (q (q (w 0x3cc08b80f719ca 0x1a1412e814f0292 0x127c2bc8ac908a6 0xa400a801101fe) (w 0x324416f80ee81ef 0x3bc19c871281df 0x45e444801f104a 0x34e0698a590531)) (q (w 0x540088117110d 0x7a08bc0f70052 0x2eb434b412f8022 0x4de3198275091e) (w 0x18c15180db02cd 0x22140c788e9109e 0x15e42b581cb03a2 0x51e18b825d1112))) (q (q (w 0xedc44285d703f5 0x58c0a3414d8c86 0x324406482db0532 0x50418b81370f02) (w 0x20940a686650c96 0x195435887a3002a 0x45c01486650022 0x3ba08bc0f7025e)) (q (w 0x222400f8825062e 0x2e9a097c7a3110e 0x221209bc27504ee 0x4dc14c86431386) (w 0x4a424a814702c6 0x32404282db167a 0xc5c01b87811922 0x71400f88250282)))))) (q (q (q (q (q (w 0x3dc08b812f0f46 0x11ac00a80110052 0x3de13a89388053 0x37b208bc6a50561) (w 0x208a014c46b0052 0x10f40148011003e 0x4be01481568253 0x1b8209bcce51961)) (q (w 0x323c6cd89f10126 0xc5c19c8569198a 0x3bc012830f062a 0x15e412e877518ae) (w 0x1be4207825681df 0x1940a986dd0de6 0xc3c18a831710ea 0x21e46488cc5141e))) (q (q (w 0x72a0a3c51d087a 0x64437381cf0ba2 0x31cc6cd82630e3e 0x36c0b382a0829b) (w 0x58612e81370546 0x15e428e834b0299 0x64437286dc829b 0x584032802b02a6)) (q (w 0x16ac3338875026e 0xce417582df029a 0x97421e8879028e 0x2a9c64840658af2) (w 0x29220a3c015087a 0x14b4145835b12b2 0x300c09987090a5e 0x12c28b85811722)))) (q (q (q (w 0x192406481170c86 0x73c049841c829b 0x98c37a81910e4e 0x2b2c6398c8f1b36) (w 0xb7c0a688750b56 0x21340a382db05d6 0x3bc43b864900ca 0x4408c81171356)) (q (w 0x15e4094850310f2 0xa421e812f04ba 0x10f44964011802a 0xa4008877f0052) (w 0x46014815f087a 0x19623580299082 0xd8c6f784fb009d 0xa43528065002e))) (q (q (w 0x374c33f404f8cae 0x5ac2bc85210b52 0x1df4710804f10c6 0x5443586a50282) (w 0x44014879f0c9a 0x2082027c029001a 0x217c02780ef8d5a 0x44437801100ca)) (q (w 0x11140b480b8809f 0x29445e286cb050a 0x1e7c3ca896b05d2 0x21ac032885f10ce) (w 0x18ac00a804f0022 0x34014404f8022 0x19442f80ef009e 0x3394142400d8022))))) (q (q (q (q (w 0x22440ac88868023 0x13e56889aa8053 0x3450e815910b5 0x2272077c0150afa) (w 0x15cc0068a0902b2 0x5241554117802a 0x25ec3518015001a 0x3743b64129801a)) (q (w 0x5c3d087b10f32 0x51e02987a6825f 0x343d1814f025d 0x213a094c129087a) (w 0x54e02b814d88da 0x12f41f5818f070d 0x221c236884f00be 0x524404808702a6))) (q (q (w 0x4a41748015001a 0x22120a9c4530992 0x17ca0afc84f00a6 0x209a0a9c14902a6) (w 0x3694094416180a6 0x20a2094c1530f46 0x20ea0a9c81f02c2 0x4a407f416188da)) (q (w 0x59e2c5801281ff 0x1b320b7c72f0029 0x69207fc12901fe 0x5ac47e81d10456) (w 0x1bdc19c802e8253 0xfc26881cb02ca 0xc3c62b8a7b0332 0x5643d84179862a)))) (q (q (q (w 0x3400a81790f4e 0x5e607f8317061a 0x159c0778147022d 0xdb2077c00d002a) (w 0x1a8c56287f70306 0x5e44bd81178c96 0xc34006801701de 0x3be07980ff062e)) (q (w 0x66458b83551315 0x3bc18b8b9281e7 0x339422740ef81fe 0x159c0c04147997a) (w 0xa443986a3022e 0x3400b843d1122 0x129c2154029802a 0x3fa0bcc66d0cd6))) (q (q (w 0x17ca077c0ef13c2 0x3fe427888500a6 0x159c2be8573110e 0x3ba0c0c00d002a) (w 0x3408a81a588d6 0x113a0d8c0ef087a 0x5e20dbc34d150a 0xc6c188800d0c0a)) (q (w 0x71621e87a10672 0x23f4094819b010d 0x33e43778339003e 0x543d088230992) (w 0x10f40d881a5038a 0x8ec2c2842c810f 0x10d435385ed1972 0x21c18b82fe8253))))))) (q (q (q (q (q (q (w 0x59a043c0ef087a 0x287431286310cba 0x13e4124869b1412 0x1a9c00a80170c96) (w 0x59e2aa800d08aa 0x59c58681291099 0x5400b85670afa 0x13e45334129801a)) (q (w 0x4aa0b3c6a70c96 0x33ac26080850156 0x50400f872115fe 0xcc400a8525028a) (w 0x59c353874d0f42 0x10f409480870406 0x5c006830d01de 0x214553881a810b))) (q (q (w 0x4a4043820302ce 0x5c18680ef087a 0x5240974085801a 0x7a077c14f010f) (w 0x3bc095c82507ae 0xba403c40ef801a 0x21419f80ef025f 0x314c3d340ef887a)) (q (w 0xa40a4897b02b2 0xa600a8085001a 0x59e3d280a30f39 0x1f6433485a9073e) (w 0x36404a87a70bda 0x52424f88ad0546 0x199414e864b001a 0x5419f802905d2)))) (q (q (q (w 0x22120d2c0ef010a 0x6c60e589f90572 0x6c40b180c90531 0x18943198adf109e) (w 0x221c2f6848f0132 0x340d2878118a6 0xbb4174866505b6 0x21400a833f0052)) (q (w 0x14443ac409981de 0x277c21f80a3081a 0x52424f87a90a1a 0x28e1e0833f05d2) (w 0xa8c06d85270541 0x32459e8495028e 0x28c44487810f46 0x13fc27e80370026))) (q (q (w 0xbb416f809909a6 0xcfc16d802905d2 0x54042800d0c0a 0x3746bb402981de) (w 0x4ac0a487b10f32 0xcfa01bc00d002e 0x17c60f4099825e 0x21404c803681df)) (q (w 0x175c54a87a6806f 0x195c00a87f1172a 0x4a04cc00d0d46 0x26427e8d771216) (w 0x26600686a30fee 0x4ae62580590c31 0x2543d387d902ce 0xba414e864b001a))))) (q (q (q (q (w 0x2644bd849f115a 0x5419f82db0292 0x4a04ac0d9010a 0x134c27f84fd0146) (w 0x2644bd82a3012a 0xa400686050292 0x21400a833f05b6 0x1a8c4484095806e)) (q (w 0x36c15140a38556 0x213c111857506d2 0x4b4169846d0402 0x213a097c88905b6) (w 0x3842368b111306 0x12540a382a301b6 0x221c0958885025e 0x5c28080c918a6))) (q (q (w 0xb7c174829d0052 0x3405182ed0f02 0xdc0428015067e 0x323404a87a3012a) (w 0x2643cc4029887a 0x7c4bd8c8d0292 0xb6c17582e50146 0x2140068015067e)) (q (w 0x11ac014c029087a 0x3421e8115006f 0xdc06f40958052 0x256042809511a6) (w 0x2c3204cc5250019 0x342eb85ed152a 0x10fc5bd40df802a 0x12544268147036e)))) (q (q (q (w 0xf941da87e30926 0x2e543e288750c62 0x2c3432486930256 0x1a9c59b869d18a6) (w 0x234c43c829d001a 0x2644d58bf305da 0xdc06f843d067e 0x2140148095002a)) (q (w 0x1c840648b3c812b 0xcc43d084c1028a 0x26ac5f988d3012a 0xcfc01b82db0132) (w 0xa621e80850052 0x5401485671b6d 0x14c021885a806f 0x2b7c3138210812b))) (q (q (w 0x5c04a883b113a 0x15cc2be8555001a 0x240b04099802a 0xdc0af80991b4a) (w 0x15f42b3800d02a6 0xde00a80290ae6 0x21400681a1067d 0x4be00a80290ae6)) (q (w 0x10f44d58c6f1045 0x4bc03c4147802e 0x4ac4134037806e 0x312c0c782a080f3) (w 0x4bc53e8014825f 0x214006814902de 0xde01b80290302 0x159c58684671439)))))) (q (q (q (q (q (w 0x21601b8029002a 0x1e442682d91b15 0x2142f682490d26 0x15cc2be8555002e) (w 0x4a400686a7002a 0x1e601b8029087a 0x924097c12b10e9 0x4a403c829d010a)) (q (w 0x15542b98037087a 0x3400a80170052 0xde62280868053 0x3400a843d0146) (w 0x71c1b9839880f3 0x11cc67b83cd0a22 0x331412a8cdf159a 0x954126817905d2))) (q (q (w 0x221c0a6808585d2 0x1e428d86051b4a 0x1e600a8029001a 0x1a14418814f1879) (w 0x28c02d851b0c0a 0x21e03c8015001a 0x2092094c33d139d 0x1e4043812900b6)) (q (w 0x1cc40f40798052 0x209c41887771c02 0x227406e878280e7 0x10f401b800c810f) (w 0x4c34a80f881bb 0x45c31f818304fe 0x3e64bd86a30fee 0x5400b80a301ba)))) (q (q (q (w 0x1e428c864b001a 0x16c5af888481bb 0x5406e8129104a 0x24d203cc0790052) (w 0x1cac04880dd867a 0x53c3bf8dd5053e 0x3401480171356 0x21cc0948015087a)) (q (w 0xa421e80791036 0x2463518c2280f3 0x10dc0488129114d 0x2874443825b0ed2) (w 0x1e42aa85671412 0xa4125800d002a 0xa419d8c5280f3 0x2743d34091802a))) (q (q (w 0x5467f80911142 0x9fc2fa89488123 0x25ec08bc64b053e 0x24600680170122) (w 0x2743d382270f49 0x22820b0c01519fe 0x16742cf8897084a 0x3e400a802902c2)) (q (w 0x5c32580910a32 0x2ac4944091801a 0x6fc53d828501b2 0x3e616d829d0caa) (w 0xa7c07c87bd157d 0xa400a825b0ec6 0xc8207cc00d087a 0x66407c887506aa))))) (q (q (q (q (w 0x24443b88791356 0x5403c802904aa 0x4a40144091887a 0x1e4048810f01f3) (w 0x281c08b4079802a 0x10f44538877053e 0x72450481810252 0x5400b80790ace)) (q (w 0x2203cc029001a 0x14c0218831006e 0xde21e8079001a 0x26ac021c63b0421) (w 0x5c2bf80371036 0x1d9a01bc079001a 0x1874120843310d2 0x2dd400985c51632))) (q (q (w 0x92c00a86a30fee 0x14e00685ed0052 0x311402980dd1139 0x5401b807904b6) (w 0x192400b80670052 0x14e00680790bda 0x21a418284a91099 0x21d448a814f15fe)) (q (w 0x13c4d581470ec6 0x96c01b80531036 0xa41258015002e 0x3403c85ed0a72) (w 0x3400a80a3087a 0x9fc186821c806f 0x14e2f6864902b2 0xa4006801712f6)))) (q (q (q (w 0x24c400a803700f2 0x3400a80a3087a 0x2dba033c0f9006f 0x19841cc81c700be) (w 0xba41938285015e 0x33bc004815f06de 0x7a004c8890a36 0xa4004888516be)) (q (w 0x1e40068015006e 0x2621e806710e6 0x10fc40a81c707cd 0x1f8c126834d13f2) (w 0xba44f08cac8123 0x209400a8037178a 0x123a051c0670012 0x1704009865d09fa))) (q (q (w 0x17b4278812b073e 0x2ec1f3871c81bb 0x148c1a681c1038e 0x126c3f18889069a) (w 0x22144128029029a 0x21cc00480a301ba 0x1e401b8665087a 0x3e60338015001a)) (q (w 0x221407c80910299 0x21cc00480a301ba 0xdc33280671112 0x1e40148015087a) (w 0x2640a94009801a 0x15cc2be8539001a 0x10c43a4037802a 0x5c01b88231356))))))))) (q (q (q (q (q (q (q (q (w 0x542b98555001a 0x254029889c806f 0x4bc0274043802e 0xdc14e80430a72) (w 0x15f403c800d087a 0x5401480090ae6 0x15cc07f80290252 0x5403c80090afa)) (q (w 0x347c4134009801a 0x297c3b540379062 0x7da021c4f917b6 0x10c089837d096a) (w 0x1a9c1258655098a 0xf7c014801504b6 0x11b400b8009001a 0x10c69c80868087))) (q (q (w 0x243258037002e 0x192c01b805b001a 0x227201bc009001a 0x17b4124813f0afe) (w 0x240068017006e 0x21d42de89aa806f 0x2421e800d006e 0x5c43da8072806f)) (q (w 0x380442d40438a36 0x24d416d815b08ce 0x12bc5e88b02809f 0x25ea029c51b0722) (w 0x5c021804f0fde 0x13e401b8015001a 0x10f400681150012 0x11ac00440378012)))) (q (q (q (w 0x1d3c1a98b648087 0x213411d8b0d01e6 0x814392872b0872 0x21e44d587210b7a) (w 0xa4125825b0086 0x2400686a7087a 0x12a01bc037002a 0x14c43a8085057a)) (q (w 0x238c12586050caa 0x10e401b86a7087a 0xa400a825b0e42 0x240218b0d001a) (w 0xdcc684899a809f 0x1454381849506f6 0x37c30e40678332 0x21d403383310b82))) (q (q (w 0x954353824b00a6 0x1c8421c843d10f2 0x34014825b0caa 0x13c40d8b0d002a) (w 0x10f447080430012 0xf9a027c0090a06 0x1f8c1a686d700ba 0x21d46398cdf14ae)) (q (w 0x21342bf85a9043e 0x17b411d87c70c3a 0x1994353824b009e 0x21e412a824d006e) (w 0x10c3908439087a 0x24014801504b6 0x1f1c5864037801a 0x10e401b85550ace))))) (q (q (q (q (w 0x5412d80430e42 0x24014824b001a 0x2443083090013 0x19fc6ea87448053) (w 0x218c0b58dd70b52 0x2bc43cf838f17b6 0x1a9c004801710de 0x193400a800d0052)) (q (w 0x10e2358028806f 0x340148c3f14bd 0x13e00481450ec2 0x2f1414281691c75) (w 0x236c341844501c6 0x140c02784d30282 0xdc17480150052 0x10c3cf800910be))) (q (q (w 0xde02d800910ca 0x4c0f187070cfd 0x5646e38b59071e 0x17b432686a715e2) (w 0x14fc30e40438d26 0x13e2f6874d04de 0x4c1e9893510c5 0x1d8421c804f09f6)) (q (w 0x5435382e9028a 0x21bc3cf86930bda 0xa441080370086 0x7c0048017001a) (w 0x217a006c0091042 0x34014846b1086 0x26004879f0012 0x1c3c074400d88ca)))) (q (q (q (w 0xa63688710802b 0xde4388c450f1d 0x18d422f84050aa5 0x193c07a81af0c8e) (w 0x31143c440438712 0x1e6c49b85ba809f 0x42a029c587035e 0xa6a02dc2bf01ea)) (q (w 0x16340c640678632 0x344cc40738f36 0xcf45eb867e80f3 0xa54142408585b6) (w 0x1eb43d88085064e 0x21e28584950292 0x2dfc02d80bd0b69 0x24600b82bf00ee))) (q (q (w 0x343578da5010d 0xa12043c5030caa 0xe5415b823318c6 0x24cc18c80450d1e) (w 0x11656c8baf1716 0x6b403689f500e5 0x3d45bf80910d92 0x1e6403b8271057e)) (q (w 0x21c00b800d0eaa 0x114c28389a3008a 0x1160a88149001a 0x16c04880ab0ffd) (w 0x1d543cc807701ea 0x5440a4845300ce 0x114c2648045122e 0x8cc347404580f2)))))) (q (q (q (q (q (w 0xb435b406d8652 0x2d4c1ca86d3089e 0x26d2039c4411002 0x1166bb8309008a) (w 0x2a043d3864f03b9 0x5243ce85650f32 0xaec6054087808a 0xb5431d85bf0436)) (q (w 0x25610d8c0a8123 0x193c28b80911171 0xfe40e98a7f1b4a 0x5c0228555001a) (w 0x36543278c268123 0x19543578bcf0fba 0x2ea204cc555001a 0x25c31d85bf1c0e))) (q (q (w 0x1a2204bc5551a7a 0x14e4650822f0a0e 0xb6c16e8099012e 0x125414281630416) (w 0x200403983951716 0xc642d181491266 0x140c22980910992 0xda048c087008a)) (q (w 0x27da04bc091001a 0xf3c3ed878d0f7e 0x31142d1814906f2 0x21c0488453012e) (w 0x3482022c309008a 0x5243d687a7082e 0x1e40a4879d008a 0x2f0c0f98794810f)))) (q (q (q (w 0x177c226894e8123 0x9746478bc31426 0x35fc0da85170a36 0x193c24a8497093a) (w 0x25e00b8665082e 0x175c02f825d04bd 0x135c5928b45108a 0x14e448b850d099e)) (q (w 0x26620b85170a36 0x3432a86af012d 0x114c26480990a06 0x1e44dc86650c9e) (w 0x253a04bc087008a 0x287c24b849d0762 0x323c04cc5df0132 0x369420b851b1a1e))) (q (q (w 0x114c2648045012e 0x26dc03c80870c9e 0x21a45354097936a 0x1a2051c045012e) (w 0x5440e880410882 0x184c0b5825d12b6 0x25c051885710a2 0xec46754041808a)) (q (w 0x323c04c8bc280d3 0x19ea04bc51b082e 0xa1421f84cf05c2 0x128405982ef122e) (w 0x369404b4099882e 0xdc22984c90c9e 0x3402280870082 0x25c4348782812f))))) (q (q (q (q (w 0x11400680370132 0x21c29c84530992 0xde020804f0082 0x10401b8c450ef5) (w 0x27f40348a1e806f 0x1a2424e84970bc6 0x1062838ad90a16 0xa144cd833d00ad)) (q (w 0xe6c1bd8c1e809f 0x2ac085805d073a 0x77a027c441009e 0x18c41ee8773003a) (w 0x7631d86810266 0x1a61cb80ef0735 0x13c034836f0205 0x110426984d70a12))) (q (q (w 0x15c422404f922e 0x10fc38e871f160a 0x13c56c850d0826 0x4ca027c041122e) (w 0x7f41ee89530766 0x145c2bf8d0b160e 0x15e00b85c50c76 0x18ec02b81551a15)) (q (w 0x179a02bc9f70b7e 0x127424b871d0e92 0xe5a043c4c90a0e 0x21c34483ef0892) (w 0x1a2043c5070a16 0x134c26b85091662 0x15a034c0f50ca6 0x594589405785aa)))) (q (q (q (w 0x12f402f819303a2 0x1c7438f8b05108a 0x1434209843f15b2 0x21c220891700d2) (w 0x114c2648045009e 0x194c03c80370c0a 0x73201bc9b901ea 0x26d2027c05f0336)) (q (w 0x5941b44037806e 0xa14141830f015e 0x16a433f82db1922 0x105c12e86151952) (w 0x125467f88b51172 0x140c32a86af093e 0x1a418c8bf080d3 0x1eca034c00d014a))) (q (q (w 0x33fc00688af013a 0x21e022803700f3 0x70c287850b1351 0x141c5c580410d1e) (w 0x132418c81491266 0x1a430280870a6e 0x125c01b804508a6 0x245c0334041893a)) (q (w 0x114c03c84c90292 0x10601b80450082 0xc6456e88011bd5 0x217422080678a6e) (w 0x10467f8855001a 0x19a01bc045006e 0x24d421540418992 0x93c6fa40679012))))))) (q (q (q (q (q (q (w 0x145c04a40698bc2 0x1e600b85870b7e 0x2a92029c01700a5 0x8a427640878c66) (w 0x25e2c1852e812b 0x1f2204cc221110d 0x127c435409d88de 0x1d2c43840a39166)) (q (w 0x131c25c80128167 0x10fc1a48510817b 0x80206ec44f0cd2 0x5c4b340df802e) (w 0x3be00b898481c7 0x2032079c0171291 0x5c62040f9802e 0x40e00b823681ff))) (q (q (w 0x3b2087c01704d1 0x5c34f40ed802e 0x45600b81248227 0x7fa00bc017022d) (w 0x45e26184610d56 0x2b605680b1195d 0x1ae2029c2bf00a5 0x3fa058c0e101b6)) (q (w 0x190404b40e181c6 0x160c2a540978a2e 0x19aa071c517035e 0xd0a07fc66d0276) (w 0x76c0ba4125857e 0x19442c381af056a 0x304151412f857e 0x4ee23a888e8183)))) (q (q (q (w 0x11d4436413f9aea 0x21fc21e8d75111e 0x53623c8147813a 0x2ce20a9c47710b5) (w 0x5344308147013a 0x2740a38bc9087a 0x2da04ec14708fa 0x14142cc4147807a)) (q (w 0x135426c80ce829b 0x38e32880e282ab 0x1eea0acc601114d 0xdc4074415b8932) (w 0x586327891282bf 0x2ab419281390591 0x150a0b2c2e30273 0x1a2a0b3c37b0336))) (q (q (w 0xa244fe86d707d2 0x1594090844303e2 0x5ae04e82fd06ee 0x46c05084890219) (w 0x2b643768285026a 0x32840d182dd0646 0xc6436a88011c2a 0x1f9436b40a19266)) (q (w 0x1a3427384ef18f6 0x11442f410d9c2a 0x220a08dc09d10c2 0x244388893006e) (w 0x344194135813a 0x3443b416f9046 0x6bc35a41719152 0x6061788cc682f3))))) (q (q (q (q (w 0x152c2a68b1f16d9 0x1e8400687b28307 0x21cc00688928327 0x6860dd88308337) (w 0x2ebc477813d0729 0x1d0451041a38632 0x15c41a841a585ca 0x11620d8c42b16ba)) (q (w 0x258414188010346 0xba418c8baf075a 0x19b41e2814c836f 0x159421e83770d06) (w 0x34041cb414d813a 0x3fa0ddc4130946 0x484221816b023e 0x6c207fc2e9087a))) (q (q (w 0x19b46a78313079a 0x204a08fc2d70cd6 0xddc21e80e90886 0x52074c6fd0e22) (w 0x154288873d1696 0x8d464983c50886 0xddc04e857d087a 0x9341f4833e802b)) (q (w 0x3a41e2866c80ab 0xddc04e857d002a 0x2644534015926a 0x227c00688748133) (w 0x21f400688b481d3 0x63c2698b2682d7 0x6c618c89331756 0x212a07dc0fb0139)))) (q (q (q (w 0x156a0dfc84d087a 0x244e340fb81f6 0x214408b88568383 0x1b0442641178ef6) (w 0x158c26f86688387 0x716345868d1526 0x71e426800d10b9 0x7263c7800d0efd)) (q (w 0x203a0e7c00910e1 0x16a401841d38946 0x33dc649849502c6 0x135463f4031846a) (w 0x21342b8887483ab 0x274541805303b3 0x77e1c888e083b7 0x358c44341db83b6))) (q (q (w 0x31820edc09d03b6 0x17cc43e812f01e2 0x38c0b681dd0802 0x24ec44340f18ca2) (w 0x7a2078c1db01e2 0x11dc03d800917ea 0x5b40ee8401109a 0x27432881af01c6)) (q (w 0x94c078407b857e 0x91c44140f1813a 0x66c1238824825f 0x17cc292888083b7) (w 0x77c23581d883c7 0x2740ef8909013a 0x20a4123809883b3 0x4bc0f141df82e2)))))) (q (q (q (q (q (w 0x11b4004887d1046 0x25a0f2c09d08ee 0xba41418163065a 0x7b4004812e83db) (w 0x27443e882303c6 0x76a097c0f103b2 0x3c404e812f08d6 0x119416a868083b7)) (q (w 0x58c32d828305b6 0x16fc10d89f701be 0x223444882bb0c76 0x4bc32781db08d6) (w 0x3c42aa851703ca 0x3c404e81df03b2 0xb5a078c09d04a6 0x21e408a88831326))) (q (q (w 0x456174887d10ee 0x220c097c4750011 0x454411824703b3 0x17cc43e81e3013a) (w 0x5040568bb4822b 0x452056c3191002 0x1ff403641db88d6 0x1e8c06d8be50d86)) (q (w 0xd345b5861315d6 0xe14232884f0236 0x2ebc0d8880106de 0x161c44483191266) (w 0x14c41280f10336 0x2234442809d110e 0x632029c11503b6 0x8e408581e1018e)))) (q (q (q (w 0x9e413d83350b76 0xafc15782b513ea 0xec0a2872080db 0x27641b389f902c6) (w 0x1b41de80fd0202 0x213423a885f0f42 0x6bc496877f08f6 0x17cc43a86850ca2)) (q (w 0x208c09888e08077 0x17cc5b188810076 0x17cc04e81d910ea 0xee02980f110ee) (w 0x1f3402d40c788d6 0x16ec30184bf071a 0x191c49b82af0c6a 0x6bc07a846d0086))) (q (q (w 0x2740068605057e 0x10c05088248087 0x221c444803b00a6 0xee04e80c70336) (w 0x17f41c88c5f0ee1 0x38c0b6807b1aca 0x160c15f8651035e 0x21e405040438a2e)) (q (w 0x21dc34280431046 0x76401d81db0c0a 0x1e2021c46b013a 0x22342328d7305aa) (w 0x2843c0818f0c76 0x6dc05689331122 0x11b428b85831112 0x193c0ee88250336))))) (q (q (q (q (w 0x10c01d85f3110e 0x11d4010403b813a 0x1a14727803a8087 0x1e607687c280a7) (w 0x1ec43d287d10f39 0x11d40e7407b8eaa 0x8404e843d00a6 0x37340f440538076)) (q (w 0x5b46b284011892 0xafc32881af01c6 0x12602485170b06 0x64a050c4651261) (w 0x28402940c78292 0x1e402440e38a72 0x14e44dc80528093 0x38c229804901db))) (q (q (w 0x5e43cc4049888e 0x14c2c180490292 0x1eb2024c0e30a72 0x5243d887a516c6) (w 0x14c22380ed00f2 0x274071807d0a72 0x2d8c08f40798092 0x207c0d082e90302)) (q (w 0x1e426d8125104e 0x14c67884530092 0x274071807d0a72 0xbcc044404988ee) (w 0x2f141798961000e 0x210c67887b100a6 0x274223853900fa 0x52402940078092)))) (q (q (q (w 0x27429c80070326 0xa0c22c8284800f 0xc6460d80e280f3 0x12429c8053000e) (w 0x1260738078800f 0x14a044c0b30cd9 0x38e00385390ab6 0x1c071846d0089)) (q (w 0x1e04e853900a6 0x21ca071c4750be5 0x36d402940e788ea 0x283c0aa40ed800e) (w 0x2b3c03c40f18d06 0x111c4da8b4301e2 0x2e2078c14f05d2 0x401f82cf0052))) (q (q (w 0xa1403c8029813e 0x26d401fc377029a 0x53c174844701e2 0x1e42b289b480f3) (w 0x3b404e807d19e2 0x1f44d6407981c6 0x11dc03c80e3013a 0x1e4073893100f3)) (q (w 0x4842db8a3080f3 0x2b64307881f007e 0x275417480ed133a 0xbcc67883e11022) (w 0x1f4223800709b6 0x30a201fc079013a 0xf3427484e3083e 0x19ac336868d0b3a)))))))) (q (q (q (q (q (w 0x27e223831905d2 0x27c41580ff103d 0x1d4403c803f00a6 0x11dc04e807d00f2) (w 0x2745b989b4807f 0x1e407680e3057e 0x213201fc477007e 0xfc498405388ee)) (q (w 0x291a01fc03f01ce 0x274003803f0006 0x27e01f855a80f3 0x1e405cc9c11301) (w 0x68c1424079807e 0x59410486fc81db 0x1e84078c31f0ffa 0x353c33684a710f2))) (q (q (w 0xc441885f05d2 0x2740038079007e 0x1684049839881fb 0x1422683b106f6) (w 0x37742f18289075e 0x159407e868913e6 0x129c24d847b109a 0x21cc43b88790cda)) (q (w 0x220c42f82e9139e 0x274003803f0006 0xc7c464400580f2 0x27c0f1887d1302) (w 0x1e44418877000a 0x274003803f0006 0x1a32002c4650007 0x19b41e6831f01e2)))) (q (q (q (w 0xa1201fc99d05d2 0x1e7c1ca807318da 0x13240ce8ba30bc6 0x1e9c001831908a6) (w 0x26e400380050292 0x2740018453018e 0x1ce2368002800f 0x941cc853b1745)) (q (w 0x9669786bf005a 0xb6001846b1121 0x3b203cc46b10c1 0x45a049c00308a6) (w 0x9435f884f0c26 0x24cc05680931a5e 0x36c48683191002 0xec54e84c9175e))) (q (q (w 0x2da2012c00308a6 0xb403c8025027a 0xec5d7800500e6 0x960018453000e) (w 0x388c016c4410d7d 0x1e41ca80eb0c26 0xc6454e8801004a 0x1324003803b000a)) (q (w 0x2092012c00308a6 0x94001807988d6 0x11ac0cd4025800e 0x114c01280070127) (w 0x1e62012c09d0006 0xec0db8177007e 0x3354003800308a6 0x2c408e409f804a))))) (q (q (w 0xa8c4698b6315c6 0x2d1c1748317033e 0x64c4b080b5015e 0x9404f887102de) (w 0x114c00280070076 0x1604e8003001a 0xc04e84650089 0x96001846d000f)) (q (w 0x1401d856511c1 0x940018453013a 0x5d42c6806c800b 0x3402d8cdd035a) (w 0x3d432982bf013a 0x12c003000a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14361731112),(2,12214247464),(3,109957672771624),(4,17114497145),(5,132506184319063),(6,17114521721),(8,3837193012449508663301),(9,14631420108),(10,170159794802600680485907881787829818589225),(11,9408979020804116897844),(12,119860593524871),(13,8892375604550803234868),(14,344404972195081936977151843401985480368169),(15,1499188),(16,15033172055),(17,257515709381282297887949234194),(18,72846045480266344385912872),(19,257522661221307970811783872528),(20,2109618212177766551954836844355591),(21,309517049897614463419134754832),(22,222656808927236),(23,1787975785337233414),(24,69218862368699819735081013),(26,1135039063399112893),(27,532378297340395715772730220597),(28,1153060607123234868),(29,459419944321720360),(31,4686036002953320841247),(32,38386567860472273654923268),(33,14294974551),(35,2619671861042086060036),(36,26297235899868785523523607),(37,1031441974760751156),(38,1085493414814187560),(39,3837386678228132069383),(40,2576143351783131516643354649919529),(41,117662039064648),(42,3837386676580139786281),(43,5132046386646723830472231307632797),(44,1148550411634647175),(50,1148549860804952185),(51,2535578531971291488020699713749033),(52,4685981954811332255785),(55,9195020328),(57,13489315880),(58,9195003944),(59,9731907624),(60,118209714585654),(61,9298185943825481867294),(62,139102516093015),(64,7859159749997756579892),(66,77380587498691611622768701),(67,1139540462862303411),(68,76776087659374500832354364),(69,1139547059461562455),(72,1405117107468385360544114548128701626787897374),(73,968343197238165590),(74,33854018585804027250221100),(75,8707903660213207859240),(76,126452159529056),(78,120),(80,14294982742),(81,9298239993615932465245),(82,1080973868913197153),(83,6383280597668063223860),(84,842259452048605331),(88,1787959290716413956),(89,9372081013107238641757),(91,9798992004),(92,117661972291671),(93,14905446623357677412390),(94,121510330744989),(95,10000425012),(96,1787976884983095300),(97,1139537714687353033),(98,117107988783156),(99,69277353517142),(100,10537312308),(102,10000310324),(103,2555860939762476901350322098241609),(104,14295408692),(105,73752592410659408877494324),(106,117108525670452),(107,117107988668468),(110,2535578529251798802299129919012884),(111,12483674284),(112,9408911456361258533036),(113,14363041888),(114,1116958684124471319),(115,117662039146582),(116,1026889992394014806),(119,103915527053364),(121,139100905914420),(123,9076897086833690107956),(124,7859141735599918260276),(125,16980295777),(129,77078282337941882249027756),(134,778600532898859799128952287420436168638447047660936593428),(135,132503634845841),(136,38085074455493694263492638),(137,132503634845736),(148,68725986992177),(149,77077913371533558714646569),(151,17114603641),(154,67707668218695688320106549),(155,31435465893736024822325253),(156,69823015378975),(157,136353737015392),(159,16644743288),(161,10470162529),(163,9798975495),(166,2535563674878316944400125694279702),(169,138552760303688),(171,15034138709),(172,1035945570361876582),(173,4612194978517702336585),(174,136353804877944),(175,6571758233337668178636997730598985),(176,135804115271734),(179,4058752127207096000519),(181,1080933187922559062),(183,819724409534857270),(184,1035897191648772182),(185,8892371076208741384232),(187,8523669551),(189,1031441968183803944),(190,90718635196456),(191,125905154768936),(193,334877398289169072139296025474582815776776),(194,125905692565556),(195,69218825511269061469970484),(196,774709854475821097),(197,1026915284114505769),(201,69277353426974),(202,262474420308376188456381071364),(205,1008875593884500054),(208,963870384137904182),(210,69822679785517),(211,100617059360808),(212,96218475716648),(213,127005338427432),(220,819750800901324841),(221,37782769222615993248432188),(222,574473698252265853157117050920),(223,117661972889672),(224,117661972283513),(225,9335016381576574042184),(226,2576175538829649071194618026475564),(227,900789202827526216),(228,702630819223224348),(231,116556689252436),(233,15053106172381042024526),(234,563003285842878544),(235,9002857887516893413428),(241,1085485166262747222),(243,8560118003803140194344),(245,8560118009300698333224),(248,563007133193936966),(259,508963937866719277),(260,8389115949),(263,2576175538527417598276564371021897),(265,34156065519223753127968817),(278,1139542655241158743),(280,5132068673496107718014827326111780),(296,9335137995816191992004),(299,4612194969170645196841),(304,72846340749789057327202344),(310,5111761501162993575770337231405096),(312,132503030603816),(314,12550823988),(315,12013690932),(325,101716839407668),(326,103916265316404),(327,8892375579807630630952),(328,846777896022474804),(329,9002857885867223318580),(331,9002839868169239298100),(332,9002857882567748780084),(351,12416639016),(352,12415565864),(353,16711622708),(354,314474553079809161884552847415),(358,609138438975003871660595593416),(360,626470506440724837014913581108),(362,76473450461726246140805320),(363,38388006963244342912204860),(379,307041168527758110209454997532),(380,9002853371271070253108),(381,139100906020916),(385,139100905775156),(388,14227873876),(398,5111721881338268821698138855972949),(411,69823015288879),(418,139096341798967),(428,72846340749790158718566440),(430,117106511970391),(437,1026932878649892996),(447,4990069519421162123987203521937448),(449,69826371133527),(463,4888650045273899197649841059971124),(465,1787975784867209222),(467,1139527816062410804),(479,120960574849076),(481,307043285808307049324398321692),(483,959370087072161844),(484,8389238853),(485,172881555277442533867509609373592983945236),(494,116561655931021),(496,69825498636335),(497,9335065897534787518516),(502,1139528361589792823),(510,932341889620869256),(516,77077913371533560258347208),(517,172884213855163229082985106357522704965702),(575,136903425425480),(582,9076897086833824587954),(583,77078319285472674971369662),(584,8228238769199542075532),(585,9076883578784056991945),(594,37782510909642816819871748),(600,14294777886),(606,4464440855001540378631),(612,876630),(614,463918595274367017),(616,544994385696464934),(630,33854018585804027250196524),(632,1085494519158989007),(640,12819284141),(648,33853944789827131569438764),(654,68727060734029),(658,1139543211977130070),(660,33551454981412405790564396),(667,69822679736361),(674,572025879736582199),(680,9298113876332685008950),(686,4949502223728763490358987644542993),(688,4169428079254102941764),(689,38388006967750691788636218),(695,14363033629),(705,128108608659496),(707,132506789404712),(710,132506789388328),(714,12215091254),(715,136353669906519),(721,572025878662799413),(722,3837386668332997222436),(732,7859236316688510255249),(733,9799016488),(734,9335137994716412035158),(761,15034138720),(790,1031441968183820340),(799,16980549684),(801,16443547700),(802,16443416628),(824,14228357204),(830,1135007168904003638),(852,123709420126292),(874,62126568153133),(875,32039854985043497118449708),(889,1769972931565568044),(891,1783483730447679532),(895,4612194978517903646793),(898,562984041973194793),(901,262473514794783262530454724612),(903,3318085),(907,3252551),(909,14294982728),(910,1824016129241759820),(911,1783483732595425356),(917,125358688600164),(924,3959857172),(942,9445872477611964604468),(971,1098979475155214388),(988,9445872508951535780027),(992,121508518387858),(993,17046683732),(994,981902380739707084),(1002,16643981398),(1003,3837386678229943779335),(1007,3837359663229853835334),(1011,113811198795911),(1013,37480722248671019093557292),(1018,572019281593229374),(1021,21103766332864117257644812964867719212),(1029,8389042221),(1032,68725987065933),(1035,6612323053149397508778612607746054),(1036,846777893941313576),(1037,117661972742198),(1038,611612505554079163135789662260),(1051,1130506872912248884),(1053,1026930674324283433),(1054,76775866302980553704636468),(1056,15034122324),(1057,5838921759),(1060,117110202761270),(1098,508963939410436175),(1117,69825297047583),(1120,69825498374175),(1121,139652271947848),(1122,2576128480483544409433133333757958),(1124,69826572509246),(1127,16711843924),(1128,8744711522236567945300),(1130,16710795336),(1133,6443139144),(1134,15100182600),(1136,6443155528),(1142,5192928283521803164900275335512086),(1143,8523595831),(1146,1992383480595245744132),(1151,33539064520726),(1154,1139533865389334624),(1159,4686036002956609290295),(1163,572010485164662857),(1171,1130504672546816052),(1173,117658213949526),(1175,33854018585813373099032620),(1176,14362091606),(1177,8523276326),(1178,55529364168745),(1179,968375087236694163),(1183,4949482416688577983912224267509798),(1185,3911092592480805240836),(1190,1080973869852729385),(1200,8389042196),(1205,8389533741),(1208,15905824860),(1213,2064508),(1216,14363033630),(1217,454914145604149268),(1222,9002839868169843277876),(1223,990895282651799685),(1228,17046683745),(1229,32039928803546089866297350),(1230,8389492789),(1232,8892267487368790024334),(1237,138552828133500),(1239,936835043887792261),(1242,13422567496),(1244,12214607926),(1250,249),(1251,139652339761278),(1253,16710901844),(1254,74357129228999522687311910),(1257,139648446742625),(1258,69825498636343),(1259,16710811732),(1267,136904230830167),(1268,16711860309),(1272,68725181653069),(1275,1139543212379906212),(1277,68725181480989),(1280,455606669324576698553827295284),(1285,69824827285535),(1289,40878446666603678975598469288791932976),(1291,1139511871801630772),(1292,1842040974185308206),(1294,1035937873579024425),(1296,69823015346224),(1297,8855401035659521876039),(1301,1022420481855488052),(1302,1022418281489924148),(1305,631424986976031819071848169606),(1306,131949516382249),(1309,1080963973643952151),(1312,9335137994716411568180),(1315,139652204838999),(1319,117659959222405),(1329,8560329705973458854023),(1330,1135007172124975158),(1332,1135033560404377661),(1333,15301640289),(1337,8275532637153536987399143838810156),(1339,9371972920119111884869),(1340,139650191056950),(1341,56628540153878),(1343,9371972920119112179817),(1344,1026930674324283422),(1345,1080989268317249641),(1347,604181237950323944080475234374),(1348,860283745827127432),(1350,4169432588350818648072),(1351,465521069196382937781298036788),(1353,69825498669118),(1357,33539064520742),(1359,1117018059497611305),(1365,47832447131655),(1366,69825297080351),(1369,16912310332),(1376,8523276319),(1380,8389484636),(1382,8389361723),(1385,1085494519158644788),(1388,8523595835),(1390,279256165937225769),(1394,108312969494662),(1398,69825498570814),(1407,117661972529180),(1414,126458200227942),(1418,9335151509363249086651),(1421,954848891298914397),(1428,4612194982366664065072),(1430,10469777436),(1431,2039892),(1438,8117490733720443977873),(1439,2039904),(1441,563007134804582473),(1447,8389361709),(1455,68726255165481),(1468,9003096605238333579428),(1485,136353737015382),(1486,9335178530960543547549),(1489,8523726903),(1490,69826572509239),(1492,9335137996365948010660),(1496,69825901027369),(1500,959367887646392372),(1501,14295171158),(1505,508967238012370985),(1506,8389042212),(1507,8892253978219175354504),(1508,16711860310),(1509,1080990362929848399),(1511,1080990367828877417),(1516,626473226745130295440045637693),(1519,959351393092788276),(1523,262474118076966323544475885574),(1528,69825498685502),(1529,963856090553565245),(1536,1112490274037334068),(1540,1179745),(1549,69825498636350),(1552,3837359664329499680836),(1562,1918587497101152796676),(1563,508960090381541455),(1564,455599717853449881056681992244),(1565,8389304349),(1569,628950010307908959221265989684),(1570,5704687645),(1573,1148550411634647206),(1575,9076870068535266394247),(1597,307043285734533586578026397724),(1601,69825901371471),(1603,14362280022),(1605,14646962515047495122948),(1606,15034138710),(1607,508966138500743209),(1608,62126568210473),(1614,68727060545581),(1630,468412297619251205),(1631,34088081924117),(1634,68725584339004),(1646,1008892638194090080),(1647,8389492795),(1648,66528037658665),(1650,468400752277233669),(1653,29140078370836),(1655,1148550411634647238),(1656,16912310325),(1663,46732801286149),(1666,3837314620635906121735),(1669,9003096605238333579460),(1676,1819512527802261548),(1681,123155772080159),(1688,100066027905078),(1700,69826572173359),(1703,8523317295),(1722,16643981409),(1723,1278049),(1724,16644833400),(1726,15033876534),(1731,126454307012705),(1732,109961632555080),(1735,131951865233505),(1736,1035897736974901278),(1740,69823149498407),(1742,136905304703072),(1746,68725986992181),(1754,15435874401),(1759,109957001838647),(1761,6936718951975306297477),(1773,9335151509363181977757),(1780,17047486590),(1782,16107962480),(1786,4169459609948582707241),(1792,454910296507981865),(1800,14227791902),(1823,3210111786588733227012),(1832,954832945830068279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751606 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2a415981a70669 0x116329827b126e 0x1cc003846b0049 0x41402240258006) (w 0xafc04e800d0b76 0x16001800501ea 0x1401288c91119 0x1c01d846b063e)) (q (w 0x16001845300e6 0xc002846b1a45 0x1e8a002c073000e 0x1cc003800508d6) (w 0x1c04940058006 0xc229809d08da 0xdc1844003800a 0x33fc2208040800b))) (q (q (w 0x20940cd846510c2 0x1e04e800308a6 0x16232846d0009 0x62003c09d000e) (w 0xcda012c99b07ca 0x27201bc003049a 0x4344464005800a 0x46400e803b8b7e)) (q (w 0x22446758739063e 0xc4308e01110a 0x1b5c11784bc803b 0x10fc1f289430d16) (w 0x113c09b80130692 0x7424a84cb0976 0xb6c174833d1122 0x33ac39c831f10c2)))) (q (q (q (w 0x1324142809d0006 0x11b409a800511c2 0x2f9a00ec45308ca 0x7440ca805f1b32) (w 0xb7419e82810396 0xc7c00184c905ca 0x1f5a020c0b5015e 0xd24210404580be)) (q (w 0x59c022839b0bc6 0xbc394805f06f6 0x221c09c86f70de6 0x2234448888500ae) (w 0x324401f8255126a 0x740208037067e 0xa74264831f028a 0xc2368135000e))) (q (q (w 0x14430845311c2 0x7600287a308ca 0x64214808d0135 0x22342df8bc71bb6) (w 0x6631d824b04ba 0xacc32d81b30669 0xec0438681056a 0x224431d8739188a)) (q (w 0x38044428ceb12c2 0xbe3d1831f0006 0x125426584bb0049 0x640174025807a) (w 0x22440128e01110a 0x1e040558cdd12c2 0xc0a28765188a 0x41c14282db0f46))))) (q (q (q (q (w 0x1e0400e80ab020a 0x144708861188a 0x1324232846d026a 0x114c003865301ea) (w 0x16235809d001a 0x1e0c981410391 0x114c23689b511c1 0x27400180050afa)) (q (w 0x1e8403e87b0800b 0x241200cc005013a 0x210c440814908ea 0x68400c809d000a) (w 0x168c00ec09d000a 0xbe18b8192804b 0xde001809d0e0a 0x25845e281690949))) (q (q (w 0xdc0018aab05d2 0x7600e8447004a 0xc4c24c856300cd 0x136c336866b1022) (w 0xc1f08c1b0706 0x24d4001402585d2 0x38c00e89b8806f 0x5242f9401d800a)) (q (w 0x140f1887c8077 0xa1c22088c4807b 0x2b7416e86f70746 0x6944998319032e) (w 0x271c29b887910be 0x1400e881b0012 0x3842022c09d0006 0x271c40d80451416)))) (q (q (q (w 0x7404e80050012 0x660a48018803b 0x11600285f310be 0x6600280190be5) (w 0x11602280050d51 0x43202bc00502ae 0xb7423d81bf0082 0xa7418f8c910daa)) (q (w 0x9740e08879003a 0x140c01e8003013a 0x1402b8045088e 0x1402284471302) (w 0x1402284470ade 0x17cc00289308083 0x1e82022c475000a 0x1041748d4f007e))) (q (q (w 0x11400489c710f2 0x6201fc005013a 0x30242f9401988ea 0xa447a4041800a) (w 0x544b0825519ca 0xa741bb814d00aa 0xba40a4843d003a 0x38200ac003007e)) (q (w 0x6d41ff84031342 0x10246258cef0852 0x1ecc3d380298bda 0x543d68477000a) (w 0x9428d871b0292 0x7400285f30032 0x27401f807d19e2 0xdc53540158082)))))) (q (q (q (q (q (w 0x17cc00c82e9002a 0x142f98b2d000a 0xde5af8002802b 0x441a38d051c7d) (w 0x105c04887390062 0x9421e80cb0962 0x974678801d053a 0x5403e814912d6)) (q (w 0x27401f80050be6 0x35dc00c82e90006 0x5243d280050be6 0x6400285f3006e) (w 0x142f9814f08ea 0x1405c401188ea 0x10f4008800910e2 0x70a008c09d007e))) (q (q (w 0x442be800508ee 0x562238003013a 0xb341f2880b09d9 0x230455688490ca2) (w 0x159c2bc8555000a 0x136c23b8a1d0a2e 0x1141c185d707c2 0x442be801502a6)) (q (w 0x15f42588003013a 0x660088003013a 0xa440f80490549 0x53c0a8877b0ebe) (w 0x230c625818f05d2 0x11dc4a68a1d0032 0x54c0228447000a 0x274008857d002a)))) (q (q (q (w 0x11dc41d40158006 0xc04e8011002a 0x5422388da802b 0x27400180110afa) (w 0x666d2885e802b 0xc008857d037d 0x96002809d002a 0x1a02014c00501f5)) (q (w 0x85c13d8659091a 0xd7c0c48ae50f8a 0x234412889f70926 0x15cc2bc843d045a) (w 0x544d580c30c76 0x7428b8a630ca2 0x159c0028159004a 0x442aa809d0006))) (q (q (w 0x74014803c803b 0x442bc80051356 0x7600a809d0006 0x6600280150032) (w 0xba44ce8ad900cd 0x21c426d83e11022 0xc00e80110af2 0x6404e80150012)) (q (w 0x9200cc01d1b4a 0x1400c85f308f6 0x442b980150e56 0xe04e8003000a) (w 0x78a002c0f51079 0x11944bd807d1262 0x1abc01c892a8023 0x5600185030d0a))))) (q (q (q (q (w 0x24ac00183031739 0x16a400a88830cae 0x15f432a8417191e 0x111c03e887d0386) (w 0x5ec00880e3002b 0x119423b897b00fa 0x11e46ba40118006 0x46232801101c6)) (q (w 0x7a00cc00301ed 0xbec3dc401d8006 0xc0bd40258006 0x13400d830a8053) (w 0x39a00dc0030b1a 0xd72018c0a108ca 0xb12018c03113aa 0x115c15140378bb2))) (q (q (w 0xd429940398d1a 0x19943218583012e 0xd6001817f0022 0x119423a871b0be5) (w 0x288c51d88ec807b 0x249c60088b51146 0x9d400d8035179e 0x28b414886651772)) (q (w 0x11dc16080d102fe 0xc008846502f6 0xe6c030870a807f 0x22542b080270376) (w 0x56c6da841706ee 0x2f3c559803d007e 0x11dc14e84470a36 0x11d42f982db02f6)))) (q (q (q (w 0x9d400d803508ca 0xa4400886651772 0xb04068817f145a 0x6c3588d750006) (w 0x28b414885f304ea 0x119423a82c11772 0xc4008866502fe 0x66a00dc00301a2)) (q (w 0x12c201ac0c708ea 0xc401a803d9086 0x19a450c81d2807f 0x88c30d85a90cd6) (w 0xfdc51981b90206 0x4ac32485ed07ca 0x10246778c4b00b2 0x1ea4001857f15a6))) (q (q (w 0x210c26687a70f66 0xd42298477053a 0x346406040418022 0x2a3438f871d00c6) (w 0x125454340459842 0x32f43858c3706e2 0x95c64785b1008a 0x1eb412e841702b6)) (q (w 0x111c321851b1086 0x15f402080a501a2 0x6c01a8477007e 0x10c00180110062) (w 0xea008c031006a 0x4409f401b88a6 0x16c4387815e8023 0x2f0c6478d190a52))))))) (q (q (q (q (q (q (w 0xa5a018c30f04ae 0xda01ac277018a 0xc01a40378abe 0xee001862c806b) (w 0xc32980d10009 0x118401d800d1afa 0x17ca002c0110076 0x1400884531372)) (q (w 0x20ba002c01d08ea 0xc0028011003e 0xc160400588f2 0x7ac13881428023) (w 0x1342c6817f00de 0x1d40de401f8006 0xdfc00f803b816e 0x190c3cb846d103a))) (q (q (w 0xc2c6817f000a 0x37a00fc0290022 0x1d740d480f303ae 0xc03781eb03ce) (w 0x79c0d580f2807f 0x2dc01d80751032 0xfe0018797007e 0xc646c788c91b0d)) (q (w 0xfc2c189d31a62 0x5fc321897b142e 0x140c00f86af0022 0x30ec3c7403f8006) (w 0x15442a280a28083 0x224021c6650cda 0x14064829105b6 0x363a024c0030cca)))) (q (q (q (w 0x19b45328a69174a 0x10443840558cca 0x140248b1b00aa 0x1401f866504da) (w 0x7c008846d02fe 0x35d201fc0030052 0x7c01f800500ca 0x159c2d2401f8052)) (q (w 0x21c45d88864807f 0x2d3c64180508083 0x64c5668ba302ee 0x25ec0208149093e) (w 0xa8a024c0050c0a 0x102c1e58051808e 0x19a448b813705d6 0x214c487831911de))) (q (q (w 0x2b240a4804902e2 0x2874020849f0252 0x25ec0a786050a36 0x25c2024c003000a) (w 0x2e8c2eb839f0a0e 0x156001800511de 0x72418e89711a15 0x12402a88710166)) (q (w 0x25ec0a785030c86 0x8a024c003000a 0x14444f883490882 0x83c17584d701ba) (w 0x19f433689170afa 0x1544415816f103e 0x146c0a780491042 0xc4bd8605000a))))) (q (q (q (q (w 0x15600f846d1aea 0x2e8a02bc1491b21 0x1402b82d10bae 0xbc15040578006) (w 0x2c5406f402f8332 0x2b4c2f8828d00b3 0x190c16a82d113ee 0x16e00185bf000a)) (q (w 0x16c02b802f02e1 0x1546ba846d1372 0x246ba4055803e 0x12202ac055000a) (w 0x126002846d0012 0x285c6c38bb1005d 0xc2df864316f2 0x13c031802c805f))) (q (q (w 0x73405d8bb1038e 0x1040cc803f09a2 0xb66da8a1d0012 0xb442f880f300b1) (w 0x58c0c2802d05aa 0x190c02485bf005e 0x26e4001846d000a 0x24c400f80551aea)) (q (w 0xbe2368930805b 0x4dc205805101b9 0x21ac051812910ae 0x2bb410482df038a) (w 0x146c18c88ef0086 0x25344bd814f146a 0x44201fc003000a 0x52437f851d07e2)))) (q (q (q (w 0x22d40e3825d1bea 0x244bd803f10e2 0xc2201fc005146a 0x63c5094041800a) (w 0x145c32783491536 0x81c3d387eb05ee 0x97464887f5191e 0x1eb420b80691192)) (q (w 0xc64549851b0f3a 0x11c1e540438006 0x12543ef88ff026e 0x81c04287eb05ee) (w 0x199420b8069191e 0x10a023c00304ba 0x28d40a486650232 0xbc01f8041129a))) (q (q (w 0x11a021c01f005a 0x1e24023cc910fea 0x1040218d89029e 0xfc28186af0a36) (w 0xc645498a350292 0x2400f802f129a 0x106063802d000a 0x5240a78a93008d)) (q (w 0x6fc42f887d0632 0x28d401f80410382 0x7c28d802f129a 0xb400280090d5e) (w 0x7e6ba89b90a06 0x33405f81471335 0x3ca016c0030156 0xec515806f06b2)))))) (q (q (q (q (q (w 0x1e5c2c689f71752 0xbe001817f0c86 0x114c00289d51035 0x7c0028009148e) (w 0x14467401f9aea 0xb0c237804b087a 0x321a00fc003003e 0x2ec4026403f887a)) (q (w 0x1060018005039e 0x7ac138814b0ec1 0xb043cb803b00de 0x14e4321817f0b1a) (w 0xc00280410efa 0x10600281cf1762 0x1df40a5828f0ec1 0x140bf82c1009a))) (q (q (w 0xfb429240438006 0x9406f85f105a2 0x2b4c002897b0d56 0xf7449f40478006) (w 0x25427681330322 0xfc416d82df05d6 0x15f434582d70d1a 0x219c32188db0722)) (q (w 0x15fc28b81cf0632 0x1400f886b10ca 0x342a024c0030192 0x19a42d48b79030e) (w 0x12424a84c108f6 0x219400f88610c86 0x19c4001800510d6 0x21942bf8043008e)))) (q (q (q (w 0x218423e886d0082 0x10600f800510d6 0xbe00182c1005d 0xa5a021c0030525) (w 0xc14c40498006 0x13e00182908097 0x35a028c00301a9 0xc13b40558006)) (q (w 0x166001863e80af 0x190a02dc0030c89 0xc145405f8006 0x196001827480c3) (w 0xc0a033c0030519 0xc07740698006 0x1ce001898c80db 0xbda042c003151d))) (q (q (w 0xc07c40878006 0x2360018bde8113 0x30d2048c0031481 0xc61c40958006) (w 0x2760018c42812f 0x285a04fc0031401 0xc1df40a38006 0x2ae00183c68153)) (q (w 0xf8a056c003073d 0xc56940af8006 0x2d600183a68167 0x34205cc0030191) (w 0xc17c40bb8006 0x3060018c00817f 0x8a061c00302fd 0xc05340238006))))) (q (q (q (q (w 0x3160018836814f 0x1e5a064c00302f9 0xc02640cb8006 0x33600182d0809b) (w 0x202068c00304c1 0xc13640818006 0x5e001801681ab 0x2882001c00301a5)) (q (w 0x11ac44640d38246 0x25ec00f8029005e 0x35e5d88041087a 0x1a06dc46b10f9) (w 0x11bc00b88b7013a 0x7c21e851b03c6 0x5e06b804112f6 0x22340b5847d1161))) (q (q (w 0x7c21e80d7002e 0x27ec3c040178082 0x11ac21e8028813b 0x19402182db013a) (w 0xec03781eb0226 0x17c008804d0196 0x16340618539003e 0x66a01dc0170082)) (q (w 0x11bc44740439762 0x7c2f9800b0086 0x2ec44e340438076 0x39453d409d8012) (w 0x1404e8c8708fa 0xee01d804308d6 0x28643358cc50ff5 0x3044e6404394e6)))) (q (q (q (w 0x129c0f8802d0a76 0x17945e582090086 0xc64346868b09a6 0x22c442b8bcf02d6) (w 0x146c229846f08da 0x4406188ab0a72 0x5c020843d0052 0x2ec445a40178076)) (q (w 0x22c2016c0050012 0xec00b802d1b3a 0x175c3454017803e 0x37a016c005019a) (w 0x4c27680190446 0x2b42d485c119be 0x23bc10485d707e2 0xc64016897b0d16))) (q (q (w 0x13c4327888f0336 0x2c4e285170166 0x17c443888d0be6 0x2e00b801f000a) (w 0x37a00cc0470131 0x1405980ad0be2 0xec00c88a48077 0x1aac2de802508d2)) (q (w 0x7c4bd843d0b7e 0xb7c175892e8033 0x9616b868d0d16 0x313c01282230371) (w 0x1a2c2eb859f0a96 0x11e235800a8077 0xb6c0e581630095 0x9416b824d0322)))))))) (q (q (q (q (q (q (q (w 0x11ec00540258632 0x2fcc05c80248133 0x15f401d82d70c5e 0x15fc18c8099109a) (w 0x21dc4e388790a2e 0x2421e80470052 0x2c00c800500be 0xfa00bc041002e)) (q (w 0x5c005804108d6 0x1400880d4802f 0x5c21e80da8033 0x27ea005c0410016) (w 0x1344bd877714ca 0x20b40028821005e 0x110401140178016 0x129c1e489f101ba))) (q (q (w 0x1a3410485e30086 0x25ec0bb8a790d16 0x20ac28d81190122 0x11b440f857d0d0a) (w 0x11a441780051042 0x2c00f8825105a 0x960058595002e 0xc7c01d802d12f5)) (q (w 0x58428b857f0f32 0x20b400b80251052 0x11f441740178016 0x1400b881a804b) (w 0x2401240178016 0x2c41280171066 0x2382005c01f000a 0x2b043d14017803e)))) (q (q (q (w 0x11ac016c01f004b 0xee03280de805f 0x21c10384151285 0x2f0a01fc5e10bbe) (w 0x1062bd840f0bbe 0x266a021c3191a91 0x1104645404798f6 0x205a026c0b1054e)) (q (w 0x1340008063069e 0x139c2cf871f0e2e 0xcac45d868b09de 0x19602b80b68003) (w 0x217a043c9e902b9 0x246002802f1ca2 0x5e048843d002d 0x219c01b80191619))) (q (q (w 0x141a2843d1356 0x5c1c8800b0c0a 0x140ae802f0052 0x66016847d005e) (w 0xa665f80d31335 0x1c7c4c081370099 0x1f9c3e284830786 0x15c5ec80b7082a)) (q (w 0x2fc02580df0c66 0x263c020857b10f2 0x1d8c0578083167a 0x4b4302805f0aba) (w 0x324416d89ab0986 0x64005825d0172 0x2bfc42f8319002e 0xde002802f005a))))) (q (q (q (q (w 0x18c04a804711dd 0x7c01b816303a2 0x97449981970082 0x6400b800b0af6) (w 0x14017885f10f2 0xa618c8028808f 0x23fc0e88063007d 0xdc02381631746)) (q (w 0x324449981970052 0x974020857b0632 0x217c43c80190016 0xa600b8005005e) (w 0x327428e80010055 0x2e940218c910052 0x21e443f83190aba 0x7c002805f10be))) (q (q (w 0x642bd802f0c0a 0x23ba000c0170016 0x26ac16280390d0e 0x1421e834510ce) (w 0x2c00c857b005e 0x140008597002e 0x423e802c8003 0x2e0e7886c8003)) (q (w 0x220a00bc19b111d 0x2a00cc87f0012 0x11ac4414029887a 0x5c00080050012) (w 0x5a015c001003e 0x21fc00f802d88d6 0x2c21e80010056 0x2cfa000c001000a)))) (q (q (q (w 0x5a000c001003e 0x403c40178042 0x4002881b003e 0x7040434001803a) (w 0x2842328872800b 0x1424011401f9082 0x2fc44c184410d1a 0x5243d2834d0632)) (q (w 0x11b43ce814f0002 0x7e00f81490f32 0x524000846d1501 0x1254118401f803e) (w 0x28c04280c502c6 0x8e02c80b900d2 0x35e400f80251049 0x13a00fcc8d003a))) (q (q (w 0x2ac05b80550192 0x2f24237801e804b 0x11bc5e4401f803e 0x52400e87988057) (w 0xde4ea801e805f 0x5cc068803b0111 0x7441340398b0e 0xdc017403b8002)) (q (w 0xde00e881a805f 0x62a01fc0730315 0x8400f40419b86 0x86235801f805e) (w 0x1e82017c475003d 0xbc01080371582 0x10f423a8e508043 0x11d401b8021003e)))))) (q (q (q (q (q (w 0x7e010801f08a6 0xc04082190315 0x4028805b0266 0x4020804a8007) (w 0x401f80488043 0x442180e8805f 0x444d87a5003e 0x5a01bc001104e)) (q (w 0x4423a80b51aee 0x5a01fc01f12f6 0x2c002846b0292 0x243d9801f007e) (w 0x10f43ea801f007e 0x1600f803f0016 0x6201fc01f018d 0x66c23a804188d6))) (q (q (w 0x35d401fc01f007e 0x7c01f887f005a 0x10f423b800a807f 0xfc6df801f007e) (w 0x105c22180ce8087 0x2d0c0a88027081a 0x5a013c01f0ab2 0x10c013804788ea)) (q (w 0xfc21e800b000a 0x5a002c01f006e 0x2c013c4751372 0x7c002803f087a) (w 0x11d401440059aea 0x7c01f8005002e 0x31c00b4005803a 0x220c232800a8053)))) (q (q (q (w 0x8c0034037803e 0xdc2368a7f14ee 0x7c0088883113e 0x25c04940078002) (w 0x1194005846d038e 0x220c44f80071172 0x1e000801f0022 0x1c21e801f0f85)) (q (w 0x2423a8028800f 0x22011c01f000e 0x60a014c00708ee 0x6ac093879d1502) (w 0x2dc0368101011a 0x17403a806f004a 0x442c385ed0072 0x432480090176))) (q (q (w 0x13641b8845c804b 0x128c085821301b2 0x27c66f80771652 0x16ac03d841702b6) (w 0x443ce87a50f5a 0x940008a83014a 0xa44bd80050f4e 0x8c03e88430176)) (q (w 0x210c3b680070012 0x1c00480470046 0x1c0048027003e 0x4bc00b4005803e) (w 0x7c0038005029e 0xb4003cd75000b 0x4600f800510fe 0x57400280070275))))) (q (q (q (q (w 0x74002801108a6 0x12003c02b000b 0x272c4f3401193ae 0x16002847d0022) (w 0x16002843d000d 0x7c42e847710e1 0x7c23f800a800f 0x3423188588023)) (q (w 0x1c008803d00a6 0x235400f80171372 0x2662003c8dd003a 0x7c6f44011803e) (w 0x9600689308047 0xdac0198491091d 0x2f400980a90cba 0x37a009c0010176))) (q (q (w 0xff404d8083011e 0x43c5e380130852 0x1ac01a80b6804f 0xa602d810900e2) (w 0xdac21480bd0151 0x2a24122807f0136 0xa45e380270666 0x2ec02d80bf021e)) (q (w 0x10a44d740298002 0x62c2478013080e 0x19c0fc865f0b72 0x1405d810b004e) (w 0x19401740138002 0x14084807100d6 0xb4c00787c0804f 0x140401080030316)))) (q (q (q (w 0x42c009806100ce 0x400280bb00b6 0x293c053818a8007 0x1d5401480270006) (w 0x1db43d380bb02a2 0x3402d8843099a 0x9403e814f0722 0x40028655002e)) (q (w 0x195400b89b9003e 0xe0118007003e 0x11e43d7801b1775 0x2a001c01d0006) (w 0x7c001800f919e 0x11f400540039bda 0xe0018475003e 0x400289c5153d))) (q (q (w 0x7c00880168027 0x4074889a8023 0x3400a401d803e 0x18144bd8b9b000a) (w 0xc00b80110116 0x7c4bd80070722 0x2ca400e400d88f2 0x5c20b825d0026)) (q (w 0x1c2a00ac01f000a 0x324465e8667186e 0x13342d88031008a 0x95c5948615104e) (w 0x97400981d519c2 0x140038003082e 0x6c3d740018002 0x5c00680150002))))))) (q (q (q (w 0x600f80070006 0x9740098b290075 0x140038003082e 0x3400b8001053a) (w 0x7c0078479003e 0x7c23a800a8003 0x111c000cb2f0002 0x7c21e80408007)) (q (w 0x1600880030002 0xc00280091af1 0x10f400c400588d6 0x7c0018001000a) (w 0xc4f4846f0007 0x2 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h41 h44 h58 h59 h64 h76 h79 h108 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2751606 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4026,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1996 101),Z2855⟩,⟨⟨Z285,Z4131,Z285,Z285⟩,Z1305,(R u108 Z2270 108),Z3209⟩,⟨(R u108 (R u76 Z600 76) 108),Z1544,(R Z2430 u79 79),Z3551⟩,⟨Z925,(R Z1791 u33 33),Z2676,Z3952⟩⟩,⟨⟨⟨Z35,Z4054,Z35,Z35⟩,Z1128,Z2035,Z2911⟩,⟨⟨(R u1 Z411 1),Z4148,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2342,Z3263⟩,⟨(R u16 Z684 16),Z1565,(R (R (R Z2563 u49 49) u58 58) u178 178),Z3666⟩,⟨Z957,(R u108 Z1846 108),(R u101 (R u85 Z2736 85) 101),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4093,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1167 85),(R u57 (R u41 Z2074 41) 57),(R u121 Z2980 121)⟩,⟨(R u76 Z489 76),(R u76 Z1434 76),Z2370,Z3326⟩,⟨(R u32 (R u16 Z780 16) 32),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2618 u49 49) u59 59) u179 179),Z3818⟩,⟨Z990,Z1905,Z2791,Z3990⟩⟩,⟨⟨⟨Z154,Z4115,Z154,Z154⟩,(R u32 Z1202 32),(R u108 Z2250 108),(R u121 Z3150 121)⟩,⟨Z529,Z1506,Z2392,Z3475⟩,⟨(R u85 (R u65 Z875 65) 85),Z1755,Z2653,Z3907⟩,⟨Z1036,(R u101 Z1941 101),Z2815,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4033,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1080 21),(R u101 Z2000 101),Z2863⟩,⟨⟨Z293,Z4135,Z293,Z293⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2291 37),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u108 (R u76 Z611 76) 108),(R Z1548 u96 96),(R u16 Z2444 16),Z3613⟩,⟨Z930,Z1808,Z2683,Z3957⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4058,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1133 21),Z2047,(R u121 Z2934 121)⟩,⟨⟨(R Z455 u105 105),Z4153,(R Z455 u105 105),(R Z455 u105 105)⟩,Z1375,Z2347,Z3302⟩,⟨(R Z718 u80 80),Z1571,Z2583,Z3690⟩,⟨Z968,(R u108 Z1859 108),Z2753,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4102,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),(R u41 Z2122 41),(R u121 Z3036 121)⟩,⟨(R u76 Z497 76),(R (R (R Z1470 u25 25) u61 61) u157 157),Z2374,Z3352⟩,⟨(R u32 (R u16 Z787 16) 32),Z1723,Z2641,Z3824⟩,⟨Z1002,(R u37 Z1910 37),Z2795,Z3995⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4119,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1218,(R u108 Z2255 108),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z533 u12 12),(R u32 Z1513 32),Z2399,Z3495⟩,⟨Z897,Z1760,Z2657,Z3911⟩,⟨Z1040,(R u37 Z1960 37),Z2830,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4039,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1103 85),Z2019,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4139,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1335,(R u101 Z2317 101),Z3245⟩,⟨Z651,(R u32 Z1556 32),(R u108 Z2473 108),Z3641⟩,⟨Z941,Z1818,Z2692,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4063,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1143 21),Z2052,(R u121 Z2939 121)⟩,⟨⟨Z476,Z4162,Z476,Z476⟩,Z1389,Z2354,(R Z3316 u96 96)⟩,⟨Z722,Z1597,Z2590,Z3749⟩,⟨Z972,(R u101 Z1889 101),Z2767,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4106,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1190 32),(R Z2168 u105 105),(R u121 Z3040 121)⟩,⟨(R u76 Z501 76),(R u85 Z1482 85),Z2381,Z3420⟩,⟨(R u32 (R u16 Z797 16) 32),Z1728,Z2645,Z3868⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1932 101),Z2802,Z3999⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4123,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1227,(R u108 Z2260 108),Z3188⟩,⟨(R u76 Z546 76),Z1518,Z2406,Z3505⟩,⟨Z903,Z1770,Z2661,Z3942⟩,⟨(R u21 Z1049 21),(R u37 Z1972 37),Z2839,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4046,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),Z2030,Z2907⟩,⟨⟨(R Z403 u80 80),Z4144,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1339,Z2332,Z3259⟩,⟨Z671,(R u32 Z1560 32),Z2537,Z3651⟩,⟨Z945,(R (R Z1842 u44 44) u164 164),Z2698,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),Z2057,(R u121 Z2976 121)⟩,⟨⟨(R Z481 u12 12),Z4167,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1393,Z2362,Z3321⟩,⟨(R u16 Z728 16),(R u32 (R u16 Z1609 16) 32),Z2594,Z3811⟩,⟨Z983,(R u101 Z1895 101),Z2776,Z3983⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4111,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1197 32),(R u41 Z2185 41),(R u121 Z3137 121)⟩,⟨Z512,(R u85 Z1493 85),Z2387,Z3430⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1737 u33 33),Z2649,Z3899⟩,⟨Z1020,(R u101 Z1936 101),Z2811,Z4003⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4127,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u121 Z1274 121),(R u108 (R u76 Z2265 76) 108),Z3205⟩,⟨Z558,Z1532,Z2414,Z3522⟩,⟨Z920,Z1774,Z2665,Z3948⟩,⟨(R u85 Z1062 85),(R u101 Z1986 101),Z2849,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4027,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1076,(R u101 Z1997 101),Z2856⟩,⟨⟨Z287,Z4132,Z287,Z287⟩,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2276,Z3210⟩,⟨(R u108 (R u76 Z601 76) 108),Z1545,Z2435,Z3602⟩,⟨Z926,Z1797,Z2677,Z3953⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4055,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,Z2042,(R u121 Z2930 121)⟩,⟨⟨(R u41 (R u1 Z415 1) 41),Z4150,(R u41 (R u1 Z415 1) 41),(R u41 (R u1 Z415 1) 41)⟩,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z2343,Z3292⟩,⟨(R u16 Z687 16),Z1566,(R (R (R Z2565 u49 49) u58 58) u178 178),Z3668⟩,⟨Z959,(R u108 Z1852 108),(R u101 (R u85 Z2742 85) 101),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4096,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),(R u57 (R u41 Z2076 41) 57),(R u121 Z2981 121)⟩,⟨Z491,(R u76 Z1436 76),Z2371,Z3327⟩,⟨(R u16 Z781 16),(R u101 (R u65 Z1698 65) 101),(R (R Z2619 u59 59) u179 179),Z3820⟩,⟨Z992,(R u37 Z1906 37),Z2792,Z3992⟩⟩,⟨⟨⟨Z157,Z4116,Z157,Z157⟩,Z1205,(R u108 Z2251 108),Z3155⟩,⟨Z530,Z1507,Z2394,Z3488⟩,⟨Z883,Z1757,Z2654,Z3908⟩,⟨Z1037,Z1957,Z2823,Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4034,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u21 Z1081 21),Z2011,Z2869⟩,⟨⟨(R Z296 u69 69),Z4136,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1316,(R u101 Z2304 101),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R (R u76 Z612 76) u80 80),(R Z1550 u96 96),(R u16 Z2450 16),Z3632⟩,⟨Z932,Z1810,Z2685,Z3958⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4059,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1140 21),Z2048,(R u121 Z2935 121)⟩,⟨⟨Z459,Z4154,Z459,Z459⟩,Z1384,Z2348,Z3304⟩,⟨(R Z719 u80 80),Z1572,Z2586,Z3742⟩,⟨Z969,(R u37 Z1873 37),Z2764,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4103,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1182,(R u41 Z2124 41),(R u121 Z3037 121)⟩,⟨(R u76 Z498 76),(R u85 Z1475 85),Z2375,Z3412⟩,⟨(R u32 (R u16 Z791 16) 32),Z1724,Z2642,Z3825⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1911 37),Z2796,Z3996⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4120,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1220,(R u108 (R u76 Z2256 76) 108),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z534 u12 12),(R u32 Z1515 32),Z2400,Z3496⟩,⟨Z898,Z1761,Z2658,Z3916⟩,⟨Z1041,(R u37 Z1961 37),Z2832,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4040,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1104 85),Z2022,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u16 Z371 16),Z4140,(R u16 Z371 16),(R u16 Z371 16)⟩,Z1336,(R Z2325 u105 105),Z3252⟩,⟨Z654,(R u32 Z1557 32),(R u108 Z2478 108),Z3642⟩,⟨Z942,Z1822,Z2694,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),Z2053,(R u121 Z2941 121)⟩,⟨⟨Z478,Z4163,Z478,Z478⟩,Z1390,Z2358,Z3317⟩,⟨(R Z723 u80 80),(R (R Z1600 u79 79) u96 96),Z2591,Z3752⟩,⟨Z979,(R u101 Z1890 101),Z2768,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4107,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1191 32),Z2170,(R u121 Z3041 121)⟩,⟨Z502,(R u85 Z1487 85),Z2382,Z3424⟩,⟨(R u16 (R Z799 u12 12) 16),Z1729,Z2646,Z3896⟩,⟨Z1016,(R u101 Z1933 101),Z2803,Z4000⟩⟩,⟨⟨⟨Z179,Z4124,Z179,Z179⟩,(R u121 Z1265 121),(R u108 Z2261 108),Z3193⟩,⟨(R u76 Z547 76),Z1519,Z2408,Z3517⟩,⟨Z904,Z1771,Z2662,Z3943⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1974 37),Z2840,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4049,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1109 85),Z2031,Z2908⟩,⟨⟨(R Z404 u80 80),Z4145,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1340,Z2335,Z3260⟩,⟨(R u16 Z672 16),(R u32 Z1561 32),Z2541,Z3661⟩,⟨Z946,(R (R Z1843 u44 44) u164 164),Z2699,(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z87,Z4086,Z87,Z87⟩,(R u85 Z1158 85),Z2058,(R u121 Z2977 121)⟩,⟨(R Z483 u12 12),Z1422,Z2365,Z3322⟩,⟨(R u16 Z730 16),(R u32 (R u16 Z1614 16) 32),Z2613,Z3813⟩,⟨Z985,(R u101 Z1896 101),Z2777,Z3984⟩⟩,⟨⟨⟨Z139,Z4112,Z139,Z139⟩,(R u32 Z1199 32),Z2188,(R u121 Z3138 121)⟩,⟨Z524,Z1500,Z2388,Z3443⟩,⟨(R u85 (R u65 Z862 65) 85),Z1750,Z2650,Z3902⟩,⟨Z1025,(R u101 Z1937 101),Z2812,Z4004⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4128,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u121 Z1277 121),(R u108 (R u76 Z2267 76) 108),Z3206⟩,⟨(R Z564 u79 79),Z1533,Z2416,Z3524⟩,⟨Z922,Z1775,Z2666,Z3949⟩,⟨(R u85 Z1065 85),(R u101 Z1987 101),Z2850,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4030,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1077 21),(R u101 Z1998 101),Z2859⟩,⟨⟨Z288,Z4133,Z288,Z288⟩,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3211⟩,⟨(R u108 (R u76 Z606 76) 108),Z1546,Z2437,Z3608⟩,⟨Z927,Z1799,Z2679,Z3954⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4056,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),Z2043,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z434 65),Z4151,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2345,Z3293⟩,⟨Z705,Z1569,(R (R Z2567 u58 58) u178 178),Z3670⟩,⟨Z962,(R u108 Z1855 108),(R u101 (R u85 Z2745 85) 101),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4098,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1169 85),(R u57 (R u41 Z2080 41) 57),(R u121 Z2982 121)⟩,⟨Z495,(R Z1442 u96 96),Z2372,Z3328⟩,⟨(R u32 (R u16 Z785 16) 32),(R u101 (R u65 Z1704 65) 101),Z2625,Z3821⟩,⟨Z995,(R u37 Z1907 37),Z2793,Z3993⟩⟩,⟨⟨⟨Z160,Z4117,Z160,Z160⟩,Z1214,(R u108 (R u76 Z2253 76) 108),Z3158⟩,⟨Z531,(R u32 Z1511 32),Z2395,Z3489⟩,⟨Z894,Z1758,Z2655,Z3909⟩,⟨Z1038,Z1958,Z2824,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4037,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),Z2016,Z2875⟩,⟨⟨Z333,Z4137,Z333,Z333⟩,Z1325,(R u101 Z2310 101),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z640 u5 5),Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3635⟩,⟨Z934,Z1811,Z2686,Z3959⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4061,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1141 21),Z2049,(R u121 Z2936 121)⟩,⟨⟨Z465,Z4158,Z465,Z465⟩,Z1387,Z2351,(R Z3313 u96 96)⟩,⟨(R Z720 u80 80),Z1579,Z2588,Z3746⟩,⟨Z970,(R u37 Z1879 37),Z2765,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4104,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1187 32),Z2135,(R u121 Z3038 121)⟩,⟨(R u76 Z499 76),(R u85 Z1478 85),Z2376,Z3417⟩,⟨(R u16 Z792 16),Z1726,Z2643,Z3854⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1913 37),Z2797,Z3997⟩⟩,⟨⟨⟨Z173,Z4121,Z173,Z173⟩,Z1221,(R u108 (R u76 Z2258 76) 108),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u76 Z541 76),(R u32 Z1516 32),Z2401,Z3500⟩,⟨Z899,Z1762,Z2659,(R Z3940 u79 79)⟩,⟨(R u21 Z1045 21),(R u37 Z1969 37),Z2837,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),Z2023,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z400 u80 80),Z4141,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1337,Z2329,Z3257⟩,⟨(R (R Z668 u69 69) u79 79),(R u32 Z1558 32),(R Z2485 u80 80),Z3644⟩,⟨Z943,Z1825,Z2695,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4080,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1154 u151 151),Z2054,(R u121 Z2943 121)⟩,⟨⟨Z479,Z4164,Z479,Z479⟩,Z1391,Z2359,Z3318⟩,⟨(R u16 Z725 16),(R (R Z1603 u79 79) u96 96),Z2592,Z3756⟩,⟨Z980,(R u101 Z1891 101),Z2770,Z3981⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4108,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1193 32),(R u41 Z2181 41),Z3052⟩,⟨Z504,(R u85 Z1488 85),Z2383,Z3427⟩,⟨Z830,Z1732,Z2647,(R Z3897 u79 79)⟩,⟨Z1018,(R u101 Z1934 101),Z2804,Z4001⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4125,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u121 Z1268 121),(R u108 (R u76 Z2262 76) 108),Z3199⟩,⟨(R u76 Z548 76),Z1520,Z2409,Z3519⟩,⟨Z906,Z1772,Z2663,Z3944⟩,⟨(R u85 Z1060 85),(R Z1983 u167 167),Z2841,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1111 85),Z2033,Z2909⟩,⟨⟨(R Z405 u80 80),Z4146,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1341,Z2340,Z3261⟩,⟨(R u16 Z675 16),(R u32 Z1562 32),Z2560,Z3663⟩,⟨Z954,(R (R Z1844 u44 44) u164 164),(R u37 (R u21 Z2710 21) 37),(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z88,Z4088,Z88,Z88⟩,(R u85 Z1159 85),(R u57 (R u41 Z2067 41) 57),(R u121 Z2978 121)⟩,⟨(R u76 Z486 76),(R u76 Z1423 76),Z2367,Z3323⟩,⟨(R u16 Z731 16),(R u32 (R u16 Z1620 16) 32),(R (R (R Z2615 u49 49) u59 59) u179 179),Z3816⟩,⟨Z988,(R u101 Z1898 101),Z2778,Z3985⟩⟩,⟨⟨⟨Z141,Z4113,Z141,Z141⟩,(R u32 Z1200 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨Z525,(R u32 Z1501 32),Z2389,Z3470⟩,⟨(R u85 (R u65 Z868 65) 85),Z1752,Z2651,Z3905⟩,⟨Z1026,(R u101 Z1938 101),Z2813,Z4006⟩⟩,⟨⟨⟨Z247,Z4129,Z247,Z247⟩,(R u121 Z1280 121),(R u108 (R u76 Z2268 76) 108),Z3207⟩,⟨(R u108 (R u76 Z595 76) 108),Z1536,Z2420,Z3525⟩,⟨Z923,Z1782,Z2667,Z3950⟩,⟨(R u85 Z1066 85),(R u101 Z1988 101),Z2851,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4032,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1078 21),(R u101 Z1999 101),Z2862⟩,⟨⟨Z291,Z4134,Z291,Z291⟩,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u41 (R u37 Z2287 37) 41),Z3231⟩,⟨(R u108 (R u76 Z607 76) 108),(R Z1547 u96 96),(R u16 Z2439 16),Z3610⟩,⟨Z929,Z1801,Z2680,Z3955⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4057,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),Z2045,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z443 65),Z4152,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2346,Z3298⟩,⟨Z707,Z1570,Z2579,Z3689⟩,⟨Z967,(R u108 Z1858 108),(R u101 (R u85 Z2746 85) 101),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4100,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),Z2117,(R u121 Z3029 121)⟩,⟨(R u76 Z496 76),(R u21 Z1449 21),Z2373,Z3351⟩,⟨(R u16 Z786 16),Z1712,Z2639,Z3823⟩,⟨Z1001,(R u37 Z1908 37),Z2794,Z3994⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4118,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1215,(R u108 Z2254 108),Z3178⟩,⟨Z532,(R u32 Z1512 32),Z2398,Z3491⟩,⟨Z896,Z1759,Z2656,Z3910⟩,⟨Z1039,(R u37 Z1959 37),Z2829,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4038,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1085 21),Z2017,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z336,Z4138,Z336,Z336⟩,Z1328,(R u101 Z2311 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z650,(R u32 Z1554 32),(R u108 Z2462 108),Z3639⟩,⟨Z936,Z1813,Z2689,Z3960⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4062,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),Z2051,(R u121 Z2938 121)⟩,⟨⟨Z469,Z4160,Z469,Z469⟩,Z1388,Z2353,(R Z3315 u96 96)⟩,⟨(R Z721 u80 80),Z1592,Z2589,Z3747⟩,⟨Z971,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2766,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4105,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1189,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨(R u76 Z500 76),(R u85 Z1481 85),Z2378,Z3418⟩,⟨(R u32 (R u16 Z793 16) 32),Z1727,Z2644,Z3866⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z1931 u166 166),Z2799,Z3998⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4122,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1224,(R u108 (R u76 Z2259 76) 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z542 76),Z1517,Z2402,Z3501⟩,⟨Z901,Z1765,Z2660,Z3941⟩,⟨(R u21 Z1046 21),(R u37 Z1970 37),Z2838,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1107 85),Z2028,Z2906⟩,⟨⟨(R Z401 u80 80),Z4142,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1338,Z2330,Z3258⟩,⟨(R (R Z670 u69 69) u79 79),(R u32 Z1559 32),(R u121 Z2516 121),Z3645⟩,⟨Z944,(R (R Z1839 u44 44) u164 164),Z2697,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4082,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),Z2056,(R u121 (R Z2945 u105 105) 121)⟩,⟨⟨(R Z480 u12 12),Z4166,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1392,Z2361,Z3319⟩,⟨(R u16 Z727 16),(R u32 Z1608 32),Z2593,Z3810⟩,⟨Z982,(R u101 Z1894 101),Z2771,Z3982⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4110,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1195,(R u41 Z2183 41),(R u121 Z3132 121)⟩,⟨Z505,(R u85 Z1490 85),Z2385,Z3428⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1735 u33 33),Z2648,Z3898⟩,⟨Z1019,(R u101 Z1935 101),Z2806,Z4002⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4126,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u121 Z1271 121),(R u108 (R u76 Z2264 76) 108),Z3204⟩,⟨Z554,Z1525,Z2411,Z3521⟩,⟨Z908,Z1773,Z2664,Z3945⟩,⟨(R u85 Z1061 85),(R u101 Z1985 101),Z2842,Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4053,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1112 85),Z2034,Z2910⟩,⟨⟨(R u1 Z408 1),Z4147,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1358,Z2341,Z3262⟩,⟨(R u16 Z683 16),(R u32 Z1563 32),(R (R (R Z2562 u49 49) u58 58) u178 178),Z3665⟩,⟨Z956,Z1845,(R u37 (R u21 Z2716 21) 37),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4090,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1166 85),(R u57 (R u41 Z2070 41) 57),(R u121 Z2979 121)⟩,⟨(R u76 Z488 76),(R u76 Z1428 76),Z2369,Z3325⟩,⟨(R u16 Z734 16),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z2616 u49 49) u59 59) u179 179),Z3817⟩,⟨Z989,(R u101 (R Z1904 u69 69) 101),Z2790,Z3986⟩⟩,⟨⟨⟨Z151,Z4114,Z151,Z151⟩,Z1201,(R Z2222 u105 105),(R u121 Z3144 121)⟩,⟨Z528,(R u32 Z1504 32),Z2390,Z3473⟩,⟨(R u85 (R u65 Z873 65) 85),Z1754,Z2652,Z3906⟩,⟨Z1030,(R u101 Z1939 101),Z2814,Z4007⟩⟩,⟨⟨⟨Z284,Z4130,Z284,Z284⟩,Z1288,(R u108 (R u76 Z2269 76) 108),Z3208⟩,⟨(R u76 Z599 76),Z1543,Z2425,Z3547⟩,⟨Z924,Z1785,Z2674,Z3951⟩,⟨(R u85 Z1069 85),(R u101 Z1995 101),Z2852,Z4025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
