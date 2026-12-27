import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2512152 : Store4 := (node (node (node (node (node (lf 155653) (lf 12013838485) (lf 123710025162959) (lf 1572928)) (node (lf 13892968591) (lf 12953575599) (lf 1080992019110232232) (lf 13892968591)) (node (lf 12819112091) (lf 114912455614661) (lf 17114816731) (lf 12819112091)) (node (lf 12483674284) (lf 132506252353737) (lf 3244331) (lf 12483674284))) (node (node (lf 10000375941) (lf 7010591510958326464662) (lf 53332622934048) (lf 109963377180726)) (node (lf 10268876947) (lf 35738289045536) (lf 13503521126143398363182) (lf 10268876947)) (node (lf 15101075617) (lf 7315529805) (lf 8523726942) (lf 15101075617)) (node (lf 4228259887) (lf 120960776175764) (lf 3162443) (lf 4228259887))) (node (node (lf 13356032135) (lf 864792845495894168) (lf 1892455) (lf 139651399532616)) (node (lf 10268893331) (lf 13490495621) (lf 508967238281003088) (lf 10268893331)) (node (lf 1368103) (lf 7449731143) (lf 17248952545) (lf 1368103)) (node (lf 8781505959783715618958) (lf 123709622509769) (lf 3211631) (lf 8781505959783715618958))) (node (node (lf 92919001325703) (lf 1548461) (lf 7584161895) (lf 92919001325703)) (node (lf 13745439023113) (lf 118210990497927) (lf 2056419) (lf 13745439023113)) (node (lf 1035923583082487942) (lf 62128917192783) (lf 3326217) (lf 1035923583082487942)) (node (lf 132504104607919) (lf 15101305037) (lf 123154966773776) (lf 132504104607919)))) (node (node (node (lf 9798992004) (lf 12684927125) (lf 15101321423) (lf 1884262)) (node (lf 7674638247921714299016) (lf 140200551866551) (lf 1974509) (lf 7674638247921714299016)) (node (lf 999903581619536014) (lf 8560226109437932765320) (lf 17249034429) (lf 999903581619536014)) (node (lf 7315267629) (lf 1761491) (lf 3244337) (lf 7315267629))) (node (node (lf 13221666949) (lf 9076653869361651826838) (lf 8302034753247350751392) (lf 131953610063926)) (node (lf 10268876933) (lf 7121298999747529801888) (lf 140203907735759) (lf 10268876933)) (node (lf 123708011454609) (lf 14027432133) (lf 141304358887615) (lf 123708011454609)) (node (lf 7449468967) (lf 6308945942) (lf 3293515) (lf 7449468967))) (node (node (lf 40133852209159) (lf 16845889723) (lf 60480119693350) (lf 131956428636256)) (node (lf 12282175639) (lf 1630279) (lf 132507192107217) (lf 12282175639)) (node (lf 10846928735012546469894) (lf 14027448519) (lf 3162371) (lf 10846928735012546469894)) (node (lf 62126769446959) (lf 14564270233) (lf 3309935) (lf 62126769446959))) (node (node (lf 110512261111941) (lf 35738356211759) (lf 57731273269289) (lf 110512261111941)) (node (lf 17593863929864) (lf 127007486173319) (lf 1859763) (lf 17593863929864)) (node (lf 468400752277372936) (lf 62128917192777) (lf 3277079) (lf 468400752277372936)) (node (lf 132503030833321) (lf 1826911) (lf 1245208) (lf 132503030833321)))) (node (node (node (lf 4630585349) (lf 103366039732372) (lf 17114587355) (lf 105564391079976)) (node (lf 1543675923) (lf 17114325175) (lf 16175177901) (lf 1543675923)) (node (lf 53330676293649) (lf 745551) (lf 17248919741) (lf 53330676293649)) (node (lf 7315365933) (lf 14430134419) (lf 3326271) (lf 7315365933))) (node (node (lf 4764917767) (lf 12416639129) (lf 1892579) (lf 123158187999296)) (node (lf 30238247673875) (lf 9445602264933327044768) (lf 140203773452463) (lf 30238247673875)) (node (lf 160531650748420) (lf 14832738501) (lf 9445881521099734106302) (lf 160531650748420)) (node (lf 11879702695) (lf 8191327264458147414166) (lf 3277149) (lf 11879702695))) (node (node (lf 40134925950981) (lf 1548349) (lf 131407143297191) (lf 139654083887216)) (node (lf 12282159251) (lf 47833655336967) (lf 9445818464107210014896) (lf 12282159251)) (node (lf 96218610196615) (lf 16040714439) (lf 3252619) (lf 96218610196615)) (node (lf 62126769446953) (lf 14698569883) (lf 3219847) (lf 62126769446953))) (node (node (lf 7379454317793297612932) (lf 69823216672815) (lf 7047028777) (lf 7379454317793297612932)) (node (lf 7969822186296669536392) (lf 1035941177416278150) (lf 17114783959) (lf 7969822186296669536392)) (node (lf 8560081976655523119240) (lf 101553310987325458780586000) (lf 3178789) (lf 8560081976655523119240)) (node (lf 132504104607913) (lf 69825498701911) (lf 109961363914776) (lf 132504104607913)))) (node (node (node (lf 2508919334607006007301) (lf 4161200166) (lf 17114587343) (lf 126455112319016)) (node (lf 14161240211) (lf 35738356162593) (lf 69826572574823) (lf 14161240211)) (node (lf 12953329817) (lf 14631420108) (lf 140754267373756) (lf 12953329817)) (node (lf 15906218149) (lf 120960776290500) (lf 3342661) (lf 15906218149))) (node (node (lf 11208351879) (lf 12953526441) (lf 129757943185572) (lf 117661166649416)) (node (lf 47832447000599) (lf 178125984538628) (lf 1144046262788145326) (lf 47832447000599)) (node (lf 1384613) (lf 5436465223) (lf 9408965512754617893054) (lf 1384613)) (node (lf 11745419407) (lf 9076798001593970114710) (lf 3195245) (lf 11745419407))) (node (node (lf 40134926082057) (lf 1548475) (lf 9076843046387410583718) (lf 40134926082057)) (node (lf 14429642887) (lf 118211393167559) (lf 2056439) (lf 14429642887)) (node (lf 127004935774343) (lf 8781650092566125265038) (lf 3350935) (lf 127004935774343)) (node (lf 106114751783081) (lf 191321265094732) (lf 100065222246416) (lf 106114751783081))) (node (node (lf 13892722831) (lf 140200686117051) (lf 132506789404841) (lf 13892722831)) (node (lf 14698373275) (lf 468418346611163204) (lf 16577650871) (lf 14698373275)) (node (lf 385069) (lf 132505178595473) (lf 3309863) (lf 385069)) (node (lf 1466515) (lf 12913288357382577635406) (lf 131951596797976) (lf 1466515))))) (node (node (node (node (lf 155655) (lf 12685090981) (lf 140202833862871) (lf 1638472)) (node (lf 44532435656713) (lf 140200686117039) (lf 1941613) (lf 44532435656713)) (node (lf 855771900466610318) (lf 128107132035271) (lf 17114816699) (lf 855771900466610318)) (node (lf 1417261) (lf 123709085524113) (lf 3309867) (lf 1417261))) (node (node (lf 11074117765) (lf 9076653869361651925158) (lf 53332622835744) (lf 117659958689846)) (node (lf 10268876947) (lf 35738154827808) (lf 13503584176538181550126) (lf 10268876947)) (node (lf 106113677861009) (lf 6241755205) (lf 8523726910) (lf 106113677861009)) (node (lf 7449485359) (lf 1761367) (lf 3195211) (lf 7449485359))) (node (node (lf 7305658333200028598407) (lf 4228358203) (lf 57731273252903) (lf 123159664394326)) (node (lf 100615582834835) (lf 13490495621) (lf 508967238281003056) (lf 100615582834835)) (node (lf 56628540153895) (lf 5302181903) (lf 17248952513) (lf 56628540153895)) (node (lf 1450033) (lf 123709622509721) (lf 3244399) (lf 1450033))) (node (node (lf 110511187370119) (lf 1564735) (lf 62129454243913) (lf 110511187370119)) (node (lf 17593863946260) (lf 127007083520135) (lf 2056403) (lf 17593863946260)) (node (lf 1384489) (lf 53331750395977) (lf 3178773) (lf 1384489)) (node (lf 132503030849681) (lf 1843421) (lf 126453501706256) (lf 132503030849681)))) (node (node (node (lf 1089541) (lf 103366442500260) (lf 17114603743) (lf 1966192)) (node (lf 7674638256168252850316) (lf 17114325179) (lf 16175177933) (lf 7674638256168252850316)) (node (lf 1318945) (lf 8560262138234951729288) (lf 16846266589) (lf 1318945)) (node (lf 4094009381) (lf 1794259) (lf 3178813) (lf 4094009381))) (node (node (lf 13221798021) (lf 9076653868811560468630) (lf 9445746397716005191840) (lf 139650191573046)) (node (lf 1253525) (lf 9445602264933595545776) (lf 140203907735727) (lf 1253525)) (node (lf 1008911880453030032) (lf 14832771277) (lf 140204578824415) (lf 1008911880453030032)) (node (lf 4228243471) (lf 5839044630) (lf 3342667) (lf 4228243471))) (node (node (lf 40134925950983) (lf 12550824091) (lf 57181517430822) (lf 139653010145376)) (node (lf 14429659287) (lf 47834058006599) (lf 141303419347177) (lf 14429659287)) (node (lf 10847144907794660253702) (lf 14966989007) (lf 3187075) (lf 10847144907794660253702)) (node (lf 35737416605737) (lf 1008925627905540248) (lf 3342703) (lf 35737416605737))) (node (node (lf 92919001391241) (lf 69823350956087) (lf 7584161865) (lf 92919001391241)) (node (lf 6789122479188201341064) (lf 127008023044231) (lf 1728691) (lf 6789122479188201341064)) (node (lf 468400752277356552) (lf 53331750363153) (lf 3178785) (lf 468400752277356552)) (node (lf 106114751766673) (lf 53332690034775) (lf 92369177608216) (lf 106114751766673)))) (node (node (node (lf 2483200005) (lf 103366442385556) (lf 140202699579599) (lf 109962437656616)) (node (lf 10134659219) (lf 17114325167) (lf 1941709) (lf 10134659219)) (node (lf 1297071879269580816) (lf 181425459019852) (lf 17248788669) (lf 1297071879269580816)) (node (lf 11879686285) (lf 14161584277) (lf 3350935) (lf 11879686285))) (node (node (lf 10134560903) (lf 106115288719529) (lf 15906709669) (lf 126456722931776)) (node (lf 47830433718291) (lf 9445602263833815416992) (lf 131407143362735) (lf 47830433718291)) (node (lf 11611218085) (lf 13758931085) (lf 9445881521099733975230) (lf 11611218085)) (node (lf 12819243183) (lf 9076798002144061571222) (lf 3211615) (lf 12819243183))) (node (node (lf 22541666230281) (lf 173726931304492) (lf 9076870068535266394310) (lf 22541666230281)) (node (lf 14429642899) (lf 56630687883271) (lf 8892402629997261095088) (lf 14429642899)) (node (lf 127005338443943) (lf 13893165199) (lf 3260675) (lf 127005338443943)) (node (lf 62125695639569) (lf 16846119067) (lf 83572547584016) (lf 62125695639569))) (node (node (lf 112161729912964) (lf 11732696719070832541742) (lf 16175145191) (lf 112161729912964)) (node (lf 7969822190145161576584) (lf 1646665) (lf 17114783927) (lf 7969822190145161576584)) (node (lf 8560118005452542083208) (lf 123709085573321) (lf 3162407) (lf 8560118005452542083208)) (node (lf 8855301943827497320616) (lf 69825498701903) (lf 117657945423896) (lf 8855301943827497320616)))) (node (node (node (lf 9463472261) (lf 4161200150) (lf 1843297) (lf 131952670539816)) (node (lf 7748434236364146507923) (lf 35738221944865) (lf 62129856897103) (lf 7748434236364146507923)) (node (lf 15100813465) (lf 1679437) (lf 137454792966332) (lf 15100813465)) (node (lf 12684992653) (lf 120960776290452) (lf 3227975) (lf 12684992653))) (node (node (lf 13355835527) (lf 12953526425) (lf 127558517031076) (lf 123158724870216)) (node (lf 47832446984211) (lf 13758963909) (lf 1974385) (lf 47832446984211)) (node (lf 11342749829) (lf 6376005711) (lf 17249067249) (lf 11342749829)) (node (lf 16040452263) (lf 15101272279) (lf 3260781) (lf 16040452263))) (node (node (lf 79790579942186610048679940) (lf 12953559213) (lf 9076870068535266164902) (lf 79790579942186610048679940)) (node (lf 14429905047) (lf 127007486189767) (lf 2023651) (lf 14429905047)) (node (lf 127005875364007) (lf 1712209) (lf 3178761) (lf 127005875364007)) (node (lf 97318524493969) (lf 15101305051) (lf 105562780467216) (lf 97318524493969))) (node (node (lf 11745222791) (lf 106115691372719) (lf 16175145161) (lf 11745222791)) (node (lf 119859250946194) (lf 468414498119122952) (lf 2089211) (lf 119859250946194)) (node (lf 483373) (lf 123709085556937) (lf 3326247) (lf 483373)) (node (lf 12550856883) (lf 123710025195735) (lf 139648178307096) (lf 12550856883))))) (node (node (node (node (lf 141838207991812) (lf 12685090965) (lf 15101321431) (lf 1753174)) (node (lf 6493974569610265067656) (lf 17114341567) (lf 62129722466349) (lf 6493974569610265067656)) (node (lf 999887088542466190) (lf 8560262142083443769540) (lf 16846119099) (lf 999887088542466190)) (node (lf 3288703013) (lf 8855446076609906966728) (lf 3326251) (lf 3288703013))) (node (node (lf 13221601413) (lf 9076653869361651925142) (lf 53332488618016) (lf 123157516910646)) (node (lf 1220755) (lf 106115691421873) (lf 132507192058063) (lf 1220755)) (node (lf 123705863905425) (lf 7315497029) (lf 8523595838) (lf 123705863905425)) (node (lf 4228243495) (lf 52232641372183) (lf 3244363) (lf 4228243495))) (node (node (lf 1122313) (lf 12819341499) (lf 61029808136231) (lf 131955757547606)) (node (lf 118207768879251) (lf 1679557) (lf 508967238012370992) (lf 118207768879251)) (node (lf 56627600613383) (lf 7449862223) (lf 17248821441) (lf 56627600613383)) (node (lf 35737416622121) (lf 15101272265) (lf 3260783) (lf 35737416622121))) (node (node (lf 110512261111943) (lf 35738356244535) (lf 7047274569) (lf 110512261111943)) (node (lf 13745371906056) (lf 127008023109831) (lf 2056371) (lf 13745371906056)) (node (lf 468400752277372964) (lf 62127843418185) (lf 3326229) (lf 468400752277372964)) (node (lf 106114751766697) (lf 15101305037) (lf 131951059927056) (lf 106114751766697)))) (node (node (node (lf 1409359877) (lf 103366442500244) (lf 140202699612375) (lf 2080894)) (node (lf 7674638256168252850312) (lf 12819292335) (lf 16175177901) (lf 7674638256168252850312)) (node (lf 53328528744465) (lf 8560262142083443753096) (lf 16846266557) (lf 53328528744465)) (node (lf 7315234853) (lf 1728659) (lf 3277117) (lf 7315234853))) (node (node (lf 2617319431) (lf 12953526455) (lf 9445746397716005126304) (lf 109964048269376)) (node (lf 1220741) (lf 9445602264933595545760) (lf 132507191861423) (lf 1220741)) (node (lf 1351717) (lf 15906513101) (lf 140204578824383) (lf 1351717)) (node (lf 7449600047) (lf 51682885550102) (lf 3211601) (lf 7449600047))) (node (node (lf 22541666164741) (lf 16845856923) (lf 495453140528185382) (lf 131956831289446)) (node (lf 118207768879239) (lf 56630151028807) (lf 141303419347121) (lf 118207768879239)) (node (lf 10847144912193109417990) (lf 16040730831) (lf 3195139) (lf 10847144912193109417990)) (node (lf 62125695672361) (lf 6376104027) (lf 3252619) (lf 62125695672361))) (node (node (lf 110511187435657) (lf 69823350956079) (lf 7584161833) (lf 110511187435657)) (node (lf 7969714099905612644488) (lf 1035945575865450695) (lf 1126035161941164210) (lf 7969714099905612644488)) (node (lf 6789194545579406164104) (lf 62127843385361) (lf 3211553) (lf 6789194545579406164104)) (node (lf 132504104607917) (lf 69825498701915) (lf 100065759117336) (lf 132504104607917)))) (node (node (node (lf 4630683653) (lf 1499191) (lf 14967038159) (lf 117659019165736)) (node (lf 10403094675) (lf 9371810785588751548590) (lf 1941677) (lf 10403094675)) (node (lf 1297089471455625232) (lf 1794253) (lf 140754267504860) (lf 1297089471455625232)) (node (lf 15906250925) (lf 14564237461) (lf 3178821) (lf 15906250925))) (node (node (lf 11208302727) (lf 106115288719513) (lf 15906414757) (lf 131954281152576)) (node (lf 30238247673863) (lf 1613893) (lf 140203773255855) (lf 30238247673863)) (node (lf 11611218085) (lf 15906611405) (lf 9445881521099197104318) (lf 11611218085)) (node (lf 16040468655) (lf 9076770979996205891734) (lf 3277151) (lf 16040468655))) (node (node (lf 40133852274697) (lf 12953559227) (lf 9076870068535266394278) (lf 40133852274697)) (node (lf 118209782145171) (lf 12027736546106405347334) (lf 9445818464107209818288) (lf 118209782145171)) (node (lf 100616656707719) (lf 16040845519) (lf 3293443) (lf 100616656707719)) (node (lf 62126769446929) (lf 9224371956933029675162) (lf 1179664) (lf 62126769446929))) (node (node (lf 9731956871) (lf 106115691405495) (lf 15638257865) (lf 9731956871)) (node (lf 12550627475) (lf 57729796874311) (lf 16577781975) (lf 12550627475)) (node (lf 8560118009301034123400) (lf 114912858284177) (lf 3211559) (lf 8560118009301034123400)) (node (lf 1499315) (lf 69825364451415) (lf 123155503644696) (lf 1499315)))) (node (node (node (lf 10000343173) (lf 3691298838) (lf 53332689952801) (lf 139649252048936)) (node (lf 1220629) (lf 35738289143856) (lf 69826572574799) (lf 1220629)) (node (lf 12953329809) (lf 5436448837) (lf 140753327849660) (lf 12953329809)) (node (lf 15906349229) (lf 118761350267028) (lf 3293511) (lf 15906349229))) (node (node (lf 11208417415) (lf 12416524441) (lf 129757540286628) (lf 126457259802696)) (node (lf 47832446984199) (lf 13758963909) (lf 62129856946257) (lf 47832446984199)) (node (lf 1417381) (lf 7449747535) (lf 17249067233) (lf 1417381)) (node (lf 16040583343) (lf 14564384969) (lf 3309933) (lf 16040583343))) (node (node (lf 79791760533807327459983364) (lf 1581245) (lf 9076870067985174806694) (lf 79791760533807327459983364)) (node (lf 118209782145159) (lf 113812943986823) (lf 2023635) (lf 118209782145159)) (node (lf 127005338427527) (lf 53331750412361) (lf 3211529) (lf 127005338427527)) (node (lf 132503030849705) (lf 15101305051) (lf 109960827043856) (lf 132503030849705))) (node (node (lf 13892706439) (lf 12953575607) (lf 16175145129) (lf 13892706439)) (node (lf 10805797015) (lf 468418346611163144) (lf 2056411) (lf 10805797015)) (node (lf 163831125229612) (lf 114912724066449) (lf 3162411) (lf 163831125229612)) (node (lf 12282388627) (lf 140202833862875) (lf 1376296) (lf 12282388627))))) (node (node (node (node (lf 1204359) (lf 12416491669) (lf 140202833862863) (lf 1835104)) (node (lf 7674566190327676371080) (lf 12819325111) (lf 200118431744044) (lf 7674566190327676371080)) (node (lf 999903581619568782) (lf 7969930299079227113608) (lf 17249034477) (lf 999903581619568782)) (node (lf 4094042157) (lf 8855378520966094717072) (lf 3178801) (lf 4094042157))) (node (node (lf 11074183301) (lf 9076626847213796245654) (lf 9445746397716005191888) (lf 126456051843126)) (node (lf 10268876933) (lf 141300197728433) (lf 132507192058031) (lf 10268876933)) (node (lf 123708011454617) (lf 7315628109) (lf 69826371108926) (lf 123708011454617)) (node (lf 3154436111) (lf 6308945990) (lf 3260747) (lf 3154436111))) (node (node (lf 22541666164743) (lf 12819325083) (lf 60480119693382) (lf 126458870415456)) (node (lf 10268893319) (lf 1613957) (lf 508966138500743216) (lf 10268893319)) (node (lf 56628540203047) (lf 4058707078566841466894) (lf 1157564758318907584) (lf 56628540203047)) (node (lf 62125695688745) (lf 15101272217) (lf 3285391) (lf 62125695688745))) (node (node (lf 92919001325701) (lf 69823350956091) (lf 7047274537) (lf 92919001325701)) (node (lf 17593863946248) (lf 118211393151111) (lf 1859795) (lf 17593863946248)) (node (lf 468396903785332744) (lf 62128917192781) (lf 3162391) (lf 468396903785332744)) (node (lf 97318390276241) (lf 1810637) (lf 139647641436176) (lf 97318390276241)))) (node (node (node (lf 2483101701) (lf 101167016476820) (lf 14967070935) (lf 100066832859176)) (node (lf 1204243) (lf 140200551833775) (lf 16175177933) (lf 1204243)) (node (lf 53330676293657) (lf 745549) (lf 17248919773) (lf 53330676293657)) (node (lf 4094009357) (lf 14698602707) (lf 3211583) (lf 4094009357))) (node (node (lf 2617434119) (lf 12416639145) (lf 9445746396616225063072) (lf 117660629778496)) (node (lf 1237015) (lf 9445602264933595480224) (lf 140203773452495) (lf 1237015)) (node (lf 24741763391493) (lf 14027432077) (lf 9445881521099734106334) (lf 24741763391493)) (node (lf 4058562945784431820814) (lf 9076798002144061571270) (lf 3178845) (lf 4058562945784431820814))) (node (node (lf 40133852209157) (lf 9224227824150620029082) (lf 128108608413863) (lf 139653412798566)) (node (lf 118209782161559) (lf 56630687899719) (lf 132507057660081) (lf 118209782161559)) (node (lf 100617059377319) (lf 14966972615) (lf 3227907) (lf 100617059377319)) (node (lf 62126769446957) (lf 16846135515) (lf 3187075) (lf 62126769446957))) (node (node (lf 110512261243017) (lf 69823216705591) (lf 62129453998121) (lf 110512261243017)) (node (lf 7969822190145161576596) (lf 963883583378350214) (lf 17114783975) (lf 7969822190145161576596)) (node (lf 8560118009301034123428) (lf 62128917192721) (lf 3326241) (lf 8560118009301034123428)) (node (lf 106114751733905) (lf 53332690001999) (lf 105563317338136) (lf 106114751733905)))) (node (node (node (lf 4630814725) (lf 34638307581975) (lf 17114587351) (lf 123156577386536)) (node (lf 14161191059) (lf 1581121) (lf 1957999) (lf 14161191059)) (node (lf 10805780625) (lf 1794255) (lf 140754267504828) (lf 10805780625)) (node (lf 12684992677) (lf 14832672917) (lf 3195205) (lf 12684992677))) (node (node (lf 13355786375) (lf 101717107875993) (lf 129757943185604) (lf 139650862661696)) (node (lf 47830433718279) (lf 178125984563269) (lf 1080995317645164718) (lf 47830433718279)) (node (lf 11342749829) (lf 14832738445) (lf 9445881518900173848766) (lf 11342749829)) (node (lf 12819226791) (lf 9076798002144061472918) (lf 3318163) (lf 12819226791))) (node (node (lf 40134926016521) (lf 12953559227) (lf 8781695141208057757862) (lf 40134926016521)) (node (lf 12282159239) (lf 12027736550504854511622) (lf 9445818464106941382832) (lf 12282159239)) (node (lf 127005875314855) (lf 16040714383) (lf 3326211) (lf 127005875314855)) (node (lf 91880723694654925561987088) (lf 1810525) (lf 92368640737296) (lf 91880723694654925561987088))) (node (node (lf 11745239183) (lf 12953575611) (lf 15638257833) (lf 11745239183)) (node (lf 14698111123) (lf 44535120453641) (lf 16577781943) (lf 14698111123)) (node (lf 8560118009301034107016) (lf 132506252353743) (lf 3227943) (lf 8560118009301034107016)) (node (lf 1532083) (lf 69825364418639) (lf 126454038577176) (lf 1532083)))) (node (node (node (lf 13221568645) (lf 34088551759894) (lf 53332622934096) (lf 105565330604086)) (node (lf 151734014066692) (lf 35738289143840) (lf 69826438291503) (lf 151734014066692)) (node (lf 15100813457) (lf 6241787981) (lf 2089087) (lf 15100813457)) (node (lf 1433647) (lf 120960373522580) (lf 3342663) (lf 1433647))) (node (node (lf 13355901063) (lf 106115288604825) (lf 129757942939812) (lf 131954818023496)) (node (lf 10256632912558071889926) (lf 1646789) (lf 62129856716849) (lf 10256632912558071889926)) (node (lf 1351813) (lf 6375989319) (lf 17249067201) (lf 1351813)) (node (lf 16040452239) (lf 14564384921) (lf 3342701) (lf 16040452239))) (node (node (lf 79791760605864921497911300) (lf 12953559213) (lf 1908841) (lf 79791760605864921497911300)) (node (lf 1253401) (lf 127008023060679) (lf 2023603) (lf 1253401)) (node (lf 127005875298439) (lf 62127843434569) (lf 3227913) (lf 127005875298439)) (node (lf 106114751783057) (lf 1810651) (lf 117657408552976) (lf 106114751783057))) (node (node (lf 113811198697607) (lf 140200686117047) (lf 15638012073) (lf 113811198697607)) (node (lf 10805797007) (lf 468418346611146760) (lf 2056379) (lf 10805797007)) (node (lf 1433773) (lf 132506252353741) (lf 3195179) (lf 1433773)) (node (lf 12550824083) (lf 15101321435) (lf 1490998) (lf 12550824083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18a2329c2cf074d 0x8a232ac62708c2 0x892110c22109be 0xa0c0c0422983ea) (w 0x8ec106427984f2 0x13c420983ae8caf 0x137c27484548cb3 0x197624c85228cb7)) (q (w 0x13ac1c981390421 0x1374271852e8cbf 0x10241ff83188cc3 0x1454271839a8cc7) (w 0x199e27d85148ccb 0x32c334c4f10765 0x19b606380088cd7 0x13741db466f8182))) (q (q (w 0x100416c83b18762 0x2b4160839c876f 0x7f40fd80fa8ce3 0x8f411d86108ce7) (w 0x9dc14081808ceb 0x3ce08c80f28503 0x19de27d853f0a31 0x168a33cc0ab0735)) (q (w 0x171c2dd467b8ba2 0x19f627d85188b77 0x17ec33fc25d0ced 0x98428c46818bde) (w 0x602341c53d09f6 0x118426246858526 0x13cc14882248d0f 0x184411b861e8d13)))) (q (q (q (w 0x8d411f860e8d17 0x8e42f7468b8d16 0xe62346c6750bd6 0x13ec28b42bb8576) (w 0x1a4617083b08d1f 0x1492349c3c90c41 0x14f433e469584d6 0x1a6609981808d2f)) (q (w 0x60234dc4df0419 0x69c10c469d83ca 0x120c28d41a78356 0x122428e41ab87ae) (w 0x1a8627285168d3f 0xc4c2c185b70b51 0xd0c1d346a382fa 0x1a9612e85188687))) (q (q (w 0x464353c2850561 0x5f42ac85848d53 0x1aae1c4839a8b0b 0x882356c4f30449) (w 0xaaa357c27d02aa 0x1ac612e813304f2 0x19aa359c4ff0301 0x8dc2ff466b882e)) (q (w 0xb841da46b58bfa 0x1ae613582a08d6f 0x60235dc14f0441 0x13f41ea42898512) (w 0x1afe1f284268d7b 0x89a2c1c58302f9 0xb6c31c46c189f2 0x42c15146c385ca))))) (q (q (q (q (w 0x1b1e13582188d8b 0x10ea364c1d50545 0x141427646cb857e 0x1b3627d852e8a0b) (w 0xe7a367c2610301 0x83c10984eb0a26 0x1b3e12c86ce8a27 0xe9a368c4e50a71)) (q (w 0x124c21b46d387e2 0x41412382948dab 0x15642ab42958212 0x26e0fc809a8aaf) (w 0x83414381970301 0x15660fa8229041e 0x109236bc2630a49 0x140c0c046d986d2))) (q (q (w 0x1b6e23781688a07 0x108a36ec0af01cd 0x153c00246df86de 0xe3c282454f8aa2) (w 0x15462c285ca8a0b 0x1532370c0af01c5 0x128400285c10ba2 0x17f402c86028dc7)) (q (w 0x1b9e0fa820a8dcb 0xbf2374c1530301 0x164237c36908de 0x1bb61b482f88dd7) (w 0xbea2c0c58102f9 0x169418946ef80b2 0x1bc612a81808b4b 0x10e20cbc1970419)))) (q (q (q (w 0x43c30046f3892a 0x152c2a480048deb 0x152e05a80e68a93 0x87a37bc4fb0a61) (w 0x99c2a846f984c6 0x148429281ad0942 0x1bee163843a8aa3 0x13b237ec2910a71)) (q (w 0x182a0fec38d03fa 0xcbc1c246ff83a2 0xeca042c08d010a 0x92c276432f8712) (w 0x19ec2d9424b849a 0x1bc2126c3f90626 0xe241ce425b84b6 0x16ce02c86da870b))) (q (q (w 0x148233dc0770119 0x10041d746db8932 0x165e2e885968de3 0x1c0601f8041044d) (w 0x1152381c3510971 0xdec21747058862 0x82421e470787ca 0xacc0f582808e13)) (q (w 0x56c111470b855a 0x1c3e1dd832e8e1b 0x1c4623884670c79 0xeaa389c4890a2d) (w 0xdc22c4715859e 0x1c66055839c8e2f 0x83a38dc4e90415 0xe2438c471d89d2)))))) (q (q (q (q (q (w 0x1c86196842e8e3f 0x11622abc5570009 0x1c8e218847309ea 0x131a392c05705fd) (w 0xa3c144472786da 0xa3e09f820e8513 0x7d411481b7044d 0x136427f8181036f)) (q (w 0x1cae16483a68e53 0x19a20cbc197041d 0x126426146698806 0x8a614482288e5b) (w 0x8a22acc1b70ab1 0x66428e422989e6 0x174c0e985f88333 0x1cc603c83588e5f))) (q (q (w 0x1cce32681d30bc5 0x1cd631f81d30bb9 0xe6a39bc36d0ba5 0x6d437b473987c6) (w 0x10c4229473b84b6 0x11c4236863e8e7b 0x7d406486888e7f 0x1454270843c8d13)) (q (w 0x60414585328e83 0x136429b45038a06 0xf041db45358a6a 0x14de1188688876f) (w 0x1aba344c3bf0e3d 0x47438546af81ae 0xd0e1fb83428e17 0x12153c2a70e75)))) (q (q (q (w 0x153400245558aaa 0x162a980048a9b 0x5f22a9c57d02f9 0x1684189417d8afe) (w 0x15fe2d183128afb 0xc4a2d0c5a70625 0x16ac18945a38b52 0x159e2e785668627)) (q (w 0x154a2b9c5cf0ae5 0x173c2be45538b9e 0x169e2e885b88afb 0x5f22a6c5d10a99) (w 0x17442bf417d8ba2 0x157e2e6855e8aff 0x166a2bbc5cd0aed 0x171c2e2459b8b9a))) (q (q (w 0x162e380048b53 0x16722d0c5c70b41 0x16dc2aa459d8b6e 0x168e2db85a28aab) (w 0x15ea2c8c5930b21 0x164c2b0457b8b26 0x15962c985648ac3 0x1aba2b7c5930add)) (q (w 0xa9415342338466 0xa9e11c86b0854b 0x55c2c9c4f708b1 0x16de14486ac8b57) (w 0x16e605180a90011 0x222e2c137041d 0xddc21345c782aa 0x19e41c680088b9b))))) (q (q (q (q (w 0x174623587268b9f 0x96c15282830561 0x125c2914283855a 0x1b62152c4e108ba) (w 0x9c10546ad821e 0x1abe1b482fe804f 0x147428c81950d65 0x1ac627d8532832b)) (q (w 0x94a359c4970985 0x6022c5c5530b16 0x153a0f5c1eb03be 0xfb4292471f8162) (w 0xd841b383128e4f 0x10940d584c686c3 0x1cee0e882a28357 0x121a3a1c53f0c19))) (q (q (w 0x86a2dec5a30b7a 0x5340b247458162 0x1d2627886b08e8f 0x1d2e13e82850c55) (w 0x14643a6c4fb0c19 0x1d4611686e68e9f 0x14623a9c04502d5 0x34c004475589fe)) (q (w 0x1d223acc0d90eaf 0x1d2629f8417050a 0xf62199c33300e5 0x112a2d7c57d0b5e) (w 0xcd428c475b8286 0xaee1f382ba8ebb 0xaba3afc40d0631 0x8b41124761850a)))) (q (q (q (w 0x1d9612e86008ec7 0x39238fc0b50e3d 0x1640734767813e 0x1a4606c86908ed3) (w 0x1ada3b5c263055d 0x13c429c46b781b2 0x6840d185228edb 0x8440fa82408343)) (q (w 0x154c2c3476f8426 0x13d416f83ae8aa7 0xb6616c831885bf 0x161e0fa822d0419) (w 0x27e2a48563013d 0x1ac22b1c53b0d99 0x35400447718522 0x9742c3477381ba))) (q (q (w 0x1dde36782108eeb 0x1de6116825d0dcd 0x1dee27c80db0455 0x14623bec4910501) (w 0x14923bfc21109ca 0x14fc31a478184ce 0x150c32847838a76 0x182a3c1c7830c6e)) (q (w 0xe241cf47858a76 0x1e2602c82fc8f0f 0xfcc211833d0a41 0x1d8e0fa8762867b) (w 0x22048c091013d 0x164074402b8056 0x1e361b582fe8f17 0x152a3c7c0a50011))))))) (q (q (q (q (q (q (w 0x4c0b34047808e 0x1e4615a87868a97 0x8aa3c9c0ad0011 0xfcc292479582be) (w 0x984248868e8f2f 0x19f629d867c8f33 0x1e6e0e281cb0b05 0x11523cec26d0541)) (q (w 0xaaa3cfc4a702b6 0x14ca3d0c22d04f6 0x14ec3cc87a38512 0xe241dc479989f6) (w 0x1e9e14381808f4b 0xb7a3d4c14302cd 0x145a16fc3bd0712 0x124428b47ab89fe))) (q (q (w 0x16923d6c1810d9e 0xfe21f6c3f307da 0x105418c43f3879a 0x6022d2c40f07f3) (w 0x108a0f6c1ed03c2 0xb241dc47af86d6 0x1e4a3d9c0af0f63 0xe2433847b581b2)) (q (w 0x1e4e05287928f6f 0x8323dcc26b0435 0x6f425b4027804e 0x1ef61c880088f77) (w 0x1efe24783e70ccd 0x842386c28d0e19 0x1543c647c1872e 0x7a40ee81808f1b)))) (q (q (q (w 0x1f0e0a7822283d3 0x2fa3e2c3db0631 0x1eba002c0050ad2 0x6c0394569821a) (w 0xa7a00dc08b011a 0xcdc03947af84d6 0x21c04681930042 0x18e03180088043)) (q (w 0xe8219bc5410a29 0x122428a47c787c6 0x9fc27982828f93 0xa0e01a871684ff) (w 0x9fa38bc0af0751 0x14fc37b427f8a7e 0x1f361b484228f97 0xb3624d82cd088d))) (q (q (w 0x18623e7c2790559 0xbe23e8c61308ca 0x146a3e9c2b5059e 0x118439647d5892a) (w 0x123409e84388e5b 0x1f66235861a8faf 0x223edc4310871 0xed23eec0d101ae)) (q (w 0xafc1d047df8712 0x1f8e0a082208fc3 0x223f2c1c30985 0x8941118093007a) (w 0x2cc05b8556807b 0x89618983a9016f 0x12741658343068d 0xd1e1c483988687))))) (q (q (q (q (w 0x12761e282bf0731 0x14723f3c3c50fc1 0x2e41d547e987c6 0x1fb621884ec8fd7) (w 0x1fbe1cc80290735 0x84c10681f90055 0x1fc608780e28057 0x14d23f9c11b0855)) (q (w 0x6fc08447f58956 0xf1c33c47f78a6a 0x1fe609f82108cf3 0x13bc25782db08a5) (w 0x8f409c82128ff7 0xe241df866a8ffb 0x1ffe23882fa8cd7 0xe7a400c4f50769))) (q (q (w 0xafc1ce4803886a 0x201e2058534900b 0x12a4404c4190a69 0x13ec12f85169017) (w 0xd3c1da480d892a 0x1ac075434f8766 0xcc41ce480f822e 0xb9432c43318736)) (q (w 0xebc01f83b28cb3 0x36417383b09023 0x205606c83b89027 0x14ca40bc4890871) (w 0x39a297c52f0f76 0xef415d47bb8172 0x50410f48198712 0xb9e17383b89037)))) (q (q (q (w 0x1462154c2810551 0x1c8428e481d89c6 0x1a4620286908e43 0x1f8240fc05301d1) (w 0x12243d547e18156 0x20861c688048f57 0x1af2411c4310875 0x151435246bd87f6)) (q (w 0x209e135829c904b 0xcb41cc84e30a29 0xdb426243298652 0x744262432d83aa) (w 0xafc21884369053 0x20b625684d09057 0x1f82417c2f1075d 0xefc35547e18792))) (q (q (w 0xafc1a346ab8156 0x20c61c783b2868f 0x2082419c4e7086d 0x120c26348218146) (w 0xa4411548358a36 0xfa41ad842c906f 0x20ee2a0869e9073 0x145241ec4f90455)) (q (w 0x20fe27d84890a76 0xe6237ec4f30df9 0x14f4333484187c6 0x55c113466787c6) (w 0x2116055820e9087 0x83a197c4f9065d 0x284107484783ea 0x13cc41b40a18272)))))) (q (q (q (q (q (w 0x3d607a824e906f 0x211a127c22f0419 0x20da424c22f0272 0x111c0a084970da2) (w 0xbac3de46d18896 0xece27a83b10766 0x1ef609c81f70415 0x88a34ec1d90d39)) (q (w 0x13bc229483789ee 0x16ae21885aa88a7 0xb32398c3750e61 0x29404d42cd88c6) (w 0xe3c35e409b871a 0x1f540c0438f87ba 0x118e14682870d9e 0xc62123c24701f5))) (q (q (w 0x146a1bdc37306f6 0x1af627384e30e12 0x1c26232846b0c99 0x14540ce82450301) (w 0x32411042458a32 0x91e12381049097 0x12da2d5c4770b55 0xb5225bc1bf06ae)) (q (w 0xfc41d4484d8672 0x171605685c4909f 0x1c323dbc3bd0f6d 0xf24338470d89ee) (w 0x1c160ad87048ce3 0x1aaa2cdc59b0b85 0x13ac10745c387c6 0x214e09e86f290a3)))) (q (q (q (w 0x201242ac1190559 0x146a42bc389077a 0xa8c1eb848304a2 0xdbc0888425098e) (w 0xfa429a485983aa 0x464154485b892e 0x8e412a87bc8553 0x217615f839e84ab)) (q (w 0x17e02f856106c1 0x19ea2b0c23f10a9 0x207439c41db83b6 0x10ba33dc3c707c6) (w 0xfc4210481d8696 0xf6618f83d890ab 0x1c82382c4f70e09 0xeec39c43e587ca))) (q (q (w 0xf0434847218712 0x203629f880c8d23 0x20821a3c3bd068d 0xcac19448218792) (w 0x28611e80a08653 0xa9a3dac0930f69 0x13cc3cc42a78a7e 0xa9626c82a48f33)) (q (w 0x116a1a1c3f70685 0x2821fbc45709b6 0xd7c1a140a183f2 0x115e09987788687) (w 0x14743bf84e31005 0x1c443e8445b8a32 0x1f4606d861e8eff 0xeaa42fc53d0d99))))) (q (q (q (q (w 0x1dc2430c2cf0166 0x90c10c477189e6 0x21960d1844890c7 0x111a433c0610011) (w 0x2e40724869859e 0x1244130851c90d7 0x21be05d821c90db 0x4c2438c1a90945)) (q (w 0x2e410e4131830a 0xac634e82b0830b 0x21ce20c84110631 0xaa243ac4b10a71) (w 0x974109813303b2 0x7dc0c0823b0156 0x8ec1098133041a 0x10aa154c0ab04ba))) (q (q (w 0xeec420481d903a 0x13140c485bc90ef 0x7d412748798982 0xcc01b83b0849f) (w 0xfd61fa852090f7 0x1dc2082c11f0209 0x139c1cf487d8a7a 0x108c18f842090ff)) (q (w 0x15542bc814a9103 0xf642d085b09107 0xd0416886e287b3 0x11522d0c6530da6) (w 0x16c6218815708ee 0x5222adc5490ab5 0x1312371c5810aee 0x50c10e488586d2)))) (q (q (q (w 0x17e439b85f0910f 0x222611881b68e6f 0x26604c83d101f5 0x1b9a197c0cf065d) (w 0xbac22c43d1845e 0x68e0d184a09117 0x29e0538231051d 0xe82147c4f71085)) (q (w 0xe8616080a90792 0xe7a421c22f0b89 0x13dc2d8488d815a 0x223e02c886a8b63) (w 0x5a240ac2eb1029 0xb241fb48918286 0x225605d83a89127 0x5a23e5c4ef0f95))) (q (q (w 0x254004489780ae 0x2e43dc40298052 0x21de1c48876812b 0x1b1a425c2371095) (w 0x156c02e46c78286 0xb4c05e83aa8ab7 0x226608782a085a7 0x82a403c263100d)) (q (w 0x1640b5489b89be 0x227e02082f0913b 0x22861b483f1083d 0xae201dc03b05e1) (w 0x148a2abc5570b32 0xce41d348a384ce 0x14e02983708673 0x1302452c05905fd)))))))) (q (q (q (q (q (q (q (w 0x1602453c4c50312 0xb410e455f8abe 0xcfc17c48a98172 0x36c387433f8676) (w 0x102c43e470f89f2 0x22ae3ba85fe90fb 0x1f22456c13f0011 0x4c40b4474d8e9a)) (q (w 0x62c0b5413182ce 0x148c222821e915f 0x12c414986f6843f 0x14dc30646f789de) (w 0x57c22c45378bfe 0x1b5e36b82ac9163 0x9d613a827b0301 0x5aa2a5c00d0a95))) (q (q (w 0x12009c00d0026 0xa343d340058062 0x22ce24a843c8f4f 0x121a3bac7750bd9) (w 0x11ec21f48b5864e 0x13f418c48b78912 0x15042a186309173 0x22f62a2864a9177)) (q (w 0x22fe29f853d0c61 0x22f645f88bd0c6d 0xeaa45fc7710c3d 0x13bc30440bb8176) (w 0x230e27084369183 0x231627784b110bd 0x131a463c473086d 0x10c446348c983a2)))) (q (q (q (w 0x1d1e0c58746918f 0x130425181c7098d 0x1f8e3f18166838f 0x592465c0d70441) (w 0x45415148cd842e 0x1e8e27987a2822b 0x233e300811d0ba9 0x7640f2825b0f9d)) (q (w 0x1a72353c6a70f9f 0x84c10682a703ee 0x1f3c35442a784ba 0x1aa611f853f0232) (w 0x1fd2353c53f0d4d 0x1fd636787cf8526 0x31c03e82470211 0x208e23b8822848f))) (q (q (w 0x10fa468c0d10011 0xc62469c47d0912 0xa4c35848d58926 0x235e10786cf09be) (w 0x14d425bc4b70211 0x140c0c084ef0516 0x1fde14987f691b3 0x21d246dc2930a69)) (q (w 0x236243ac4ef0526 0x45c2ea47f78fee 0x14ec3fa867c91b3 0x1fd609c88228cfb) (w 0x18023e1c2890f85 0x21f430746a98d52 0x1a9e353861e9047 0x13521e8c13907a1))))) (q (q (q (q (w 0x96436781e90956 0x123c28a85170656 0x1ec021432b89f6 0x21cc33e404382a2) (w 0x1b7a195c53b0656 0x284004448f8222 0x10a46ec06100ce 0x7d4147404380c2)) (q (w 0x6960d2814a851f 0x232a3bac7750bdd 0x79414048cb82aa 0x5b20f2c5610566) (w 0x212a030c15100c2 0x1aec36741518f4e 0xddc216456184c6 0x122446146bb8a82))) (q (q (w 0x131a425c7c908fa 0xc7c17c48c3831a 0x32408d80ee863f 0x46e367820c81df) (w 0x115246fc1350de5 0x12b426a48e1894e 0x23962a087c891c7 0x239e244847d0871)) (q (w 0x602474c4950301 0x1b3c3de871b0de6 0x5de0b981770362 0x1bce09c806f08fe) (w 0x219a3dec8d70425 0x4e40bb406780ce 0x84c0fb869882ef 0x12d429c4699841a)))) (q (q (q (w 0x11f4033817691af 0x10c447340678142 0x23b609c889a91d7 0xfda359c6b308a9) (w 0x14a411048ef892e 0x10ea0abc1570b62 0x1c04004452989b6 0x23c6146822a8e03)) (q (w 0x23ba061c0c3044d 0x79c0b648ef8592 0x4d60358151026a 0xac20a8c2ef08b9) (w 0x79412f82570502 0x125434741e58232 0xac60d9819483cf 0x1c92479c1c302d5))) (q (q (w 0x203413c48f586d6 0x1ac247cc53311ef 0x14c627d853106aa 0x140a40fc10d103d) (w 0x1ac414986cf03ce 0x145c3be82aa83cf 0xb0c09f843a8a07 0x145e39f86128587)) (q (w 0x1df62fe846d0c15 0x19420f2c23f03c9 0x1f2a47dc61d08da 0x12c422a47cb8962) (w 0x17ac23685f88963 0x23ae09c88ea91fb 0x237c34e86e902dd 0x1a7621882550272)))))) (q (q (q (q (q (w 0x182a3bec5430ef9 0x11b432648ff8a86 0x11ac30549018c32 0x40c1ff86729207) (w 0x9e43e543ff8212 0x9d212fc25b04be 0x1eac0f6427988ae 0x60437484b088af)) (q (w 0xaf436a44b189de 0x19ce0af8008857b 0x1342248c4910301 0x23ba0ddc1bb0362) (w 0xa2c34244d18282 0x1b5623987da8d0b 0x198a3e5c8730ee1 0x23c2331c42b0e0e))) (q (q (w 0x12dc37e470782b6 0x1c1a148c2910192 0xba422c44b789ee 0x1ec0df81508e0f) (w 0x94199407b8102 0x6fe0fa884282a3 0x29a197c3bf065d 0x8bc14740a783ea)) (q (w 0xa9e11c82a6851f 0x2242199c4f70f3d 0x8f4379479f88ce 0x19e11e80668de7) (w 0x4d2003c007048d 0x11dc34e4135846e 0x1ee0dc807a846f 0xce2123c14710c9)))) (q (q (q (w 0x8d413f43398676 0x1e18b8006846b 0x91211bc239046d 0x1eb213fc6b1118a) (w 0x13fc248433b8516 0x239a248c5190a3a 0x1394115469d8272 0x166c25047db89b2)) (q (w 0x166e3ae868e8943 0x1d7636781330dcd 0x182a421c10f0bd1 0x50c326486586d2) (w 0x106414988d69123 0x6ce0d98534918b 0x186a34cc6cf0d31 0x145a46bc46108ce))) (q (q (w 0x149a28bc73f0fb2 0xfc4369821909a2 0x136447044d184d6 0x1f6629d860c8e7f) (w 0x125c11582630a4d 0x2bc22c83f709d2 0x13dc36983a90592 0x141d443f787e2)) (q (w 0x161f884d10da6 0x1d5636787550301 0x1822473c4e10a31 0x18fa477c60b08c2) (w 0x18f2478c5f900de 0xe9a482c63f08c2 0x532426c59d109a 0xf9c18c402d805a))))) (q (q (q (q (w 0x97c33b490787be 0xabc0ef819484bf 0x12f625e852083bf 0x192a0e2c1c50f39) (w 0x18323cec5410a76 0x42243ec60710fa 0x11d4365490980f2 0xd2c046490b8862)) (q (w 0x10f21a5c0790212 0x77a486c493058a 0xaca487c54507c6 0x1bea156c2ad0562) (w 0x2209dc4310276 0x102c13f406980d2 0x9fe27d84ef0a7a 0x20d2158c0d7096d))) (q (q (w 0x1faa14dc2510536 0x206c29184971126 0x2e41d442b38172 0x130241ac3f11037) (w 0x1cac2d5489388d6 0x244616283188e57 0x1682489c10f053d 0x8941fa872704da)) (q (w 0x17fa112c3f106ba 0xf8c13f45a190fa 0x9400f808690fb 0x960c685bc803f) (w 0x10bc241835b1191 0x7542eb49158a2a 0xba448841d583a2 0x225a48bc4fd054a)))) (q (q (q (w 0x12dc0c0489783a6 0x146c03d88e89233 0x8ac3ed81fb07fe 0x24620fdc43109ee) (w 0x146424a84e509fe 0x11d418543ff8a3a 0xf2415f806d05b6 0xf5c48388a10c06)) (q (w 0x23a62ea80c907fe 0xafc23d88331009 0xe2c1cc48338912 0xf7c33b491987be) (w 0x12ac254825b0632 0x12ac43985348957 0xaaa255c7bf050a 0x17a248dc1f10472))) (q (q (w 0x2bc05c87f70232 0x95430d8143043a 0x12d4326880d0302 0x14c4314853509de) (w 0xf9c18c87cb0832 0xa14255867f07be 0x8e4099820a8233 0x1f2e3e0843c84ab)) (q (w 0x140c14084e504a9 0x9740f882391236 0x140e08c860c84ab 0x1eb418c828b1015) (w 0x212c27e89108517 0x138c1cc47ad8f92 0x1aec1aa84d4901b 0x7b447146bb86ee))))))) (q (q (q (q (q (q (w 0x195a0f6c25704b6 0x10643e746578156 0x238e1f1874c9097 0x602248c25b0921) (w 0x13fc46f81e9105a 0x20b623e848909c2 0x232e3d388cb0011 0xaea3d6c82d0f59)) (q (w 0x125c40442bb8792 0x97411c88ec9013 0x23b61f1867e905b 0x24761f1838b0cf1) (w 0x20720c2c1430309 0x19e2093c3c7024e 0xf1c213834d0cc2 0xba422e434d880e))) (q (q (w 0x24120aec4b302ba 0x139410542e98e12 0x97411c86a50272 0xf141b984268967) (w 0x24741a6831886e7 0x199c20388d4869b 0x19864368754880f 0xa2a03ec07d06b1)) (q (w 0x21cc33e87cf07be 0x140a145c7bf09f6 0x140e31b83598976 0x5fe0bf81e30035) (w 0xc62281c28b0a05 0x212c19d467d8716 0x183448384fb1016 0xd0425082d48677)))) (q (q (q (w 0x86436984450352 0x213c13580bd0a4e 0x12ac45f40bd87e2 0xd063b2869e8433) (w 0x13520f6c1ed120d 0x7b4290849708ae 0x6a0f6c3f10912 0x18020cdc08b0336)) (q (w 0xf5c20f835b03da 0x7b628183f10682 0xa8c1ad81c309a9 0x8241cf43418846) (w 0x222433044a18e82 0x43c2ff85e90cde 0x148434a84970682 0x1d3425082c707e2))) (q (q (w 0x1a7c26c84e304a2 0xcec1a0c4890f92 0xde40f1819a8677 0x241c2ea86cf0102) (w 0xf5c42a810b0222 0x5fc0c0408187ce 0x1f2c1bc8079027a 0x42c08889070baa)) (q (w 0x1eac27084e510aa 0xf9c19d80810e26 0x12240f6834107ae 0x21cc46d40818c0e) (w 0x42c3b0419b896a 0x48e09181de83c7 0x45c02287bb0bdd 0x176c03c808b0112))))) (q (q (q (q (w 0x22e212835b06de 0x7b62fc86df0ba5 0x38c40f80b90bb1 0x77a0f6c3f103da) (w 0x8b40f6833b823a 0xe7c15f83ca8683 0x4342ea44ab8736 0x6b426144b58bd2)) (q (w 0x1d1a281c5bd0d46 0xc4426858b0af2 0x182a293c6d30752 0xa2429845d38102) (w 0x1f9415746a389e6 0x175c29a811d092e 0x1094210836f07d2 0x70c40484c28baf))) (q (q (w 0x235c2eb81e30e8f 0x241c29884ef0c32 0x1a3c33b848307ae 0x186c308861d11ee) (w 0x23dc3a382ae83c7 0x14643478483120e 0x18d22ebc10b09f6 0x176208cc0810232)) (q (w 0xabc08e8733030a 0x195c26185e90386 0x14d426f84ef092e 0xdbc3d182850d62) (w 0x120c210842507d2 0x14641eb868f092a 0x78c08c846d09f6 0x1dba32bc0810eca)))) (q (q (q (w 0x1374056813f0ce2 0x18b404581e700e6 0x66c1f4836903e6 0x1a8c30f8421084a) (w 0x124c24a86570632 0x14641ef83d70d1e 0x2043b2811909f6 0x46423685d680e7)) (q (w 0x1cc040876503c6 0x137c3fc866e8117 0x2ac43981e70fee 0x42c04586f50bd2) (w 0x1a3c24a849300e6 0x1ce30687650102 0x22e15f83c90731 0x9d405286730445))) (q (q (w 0x48c2ee411989ee 0x22e28c84e30116 0x7b2091c33b0bc5 0xaac0f581950e1a) (w 0x48c255809d0682 0x1b6c29282630116 0x146427184e509fe 0x1f3421086df07ae)) (q (w 0x2041d185fd0ba6 0x22e3b2807307e2 0x1462091c15f106d 0xb243694195901a) (w 0x78e036819b860e 0x131c29281c30ed5 0x22841eb851d0906 0x17620f5c3f106d2)))))) (q (q (q (q (q (w 0x107c1ad836f03c6 0x188415f819507ae 0x1b5a0cac3f10d26 0x78e08583f10476) (w 0x98c08681df0bc5 0x42c36d85250bee 0x240ae831883db 0xcee05280ad0557)) (q (w 0x138c27e87550956 0x7b424a849309b2 0xe8c28e851911ce 0x20430581e307e2) (w 0x7b604580730eca 0xc2400d804511e5 0x11d416d812d027a 0xc6415f80791216))) (q (q (w 0x1b6c30488350be2 0x8b42ff810b07e2 0x12d420f870b06b6 0x7b41eb83df07ce) (w 0x78c2fe846d03d6 0x1cc1f880810c16 0x1ce045810b0eca 0x1802045c6f50bdd)) (q (w 0x1cec2fe407380e6 0x78e2e9825100e6 0x156c2c083691185 0x594437800f0a9e) (w 0x18240a1879f05a6 0x14dc0cf86f704ca 0x96430685e90302 0xa74087811104c2)))) (q (q (q (w 0x7ae23681d104a2 0x32425b86db0c11 0xfc42ff86cf03ea 0x17f40e881eb104e) (w 0x1cc2e9825103c6 0x1cc0f1810f0bd2 0x7cc0da81b283c7 0x130c42d84208367)) (q (w 0x1a3c28c848307ae 0xa84131860d09f6 0xd6c00d41eb83a2 0x120c24a81b31192) (w 0x183403c868f0832 0xa5c1f389070baa 0x7ac08581110e9e 0x78c03980810bfa))) (q (q (w 0x1fec483401b8ba6 0x13ec48085190862 0x117c47d88d70a2e 0x6e0f180810036) (w 0x1d5426c84fd0675 0x206218851908b6 0x9ac25e872d0a4d 0x7143e682a10846)) (q (w 0x11b43c081d10e76 0x23a430441b387e2 0x1a541b485e9032a 0x148424184991192) (w 0xfc4236848f0a3a 0x3b20cac1b3021e 0xf2403680210e2e 0x17a4301837500f2))))) (q (q (q (q (w 0xf5c48385d51142 0x6cc085810f032a 0x6c1f885fd091e 0x181c03981e30ba6) (w 0x6c2a186008037 0x1d0c30040738836 0x6a0cac3f101db 0x182a0d9c41b0e86)) (q (w 0xfc43ec41c580e6 0x5fe03b817e83c7 0x15420f5c3f10c19 0x89432980130396) (w 0x43c211833d0f16 0x7b61f883a90166 0x11bc17c80510571 0x5e42de422586d2))) (q (q (w 0x89416781c70946 0x15f42bf85950b82 0x108a0e3c36910f2 0xcee039822590ca) (w 0xf2418284750c11 0xc221a0c603057e 0x242c23a812d0ea6 0x1340b44309857e)) (q (w 0x17dc05c80b7029a 0x167c1a086030612 0x12fc42682d50af2 0xc419d860b0db6) (w 0xe9c1d481ad0592 0xcf41ec872707ea 0x1084211835b01da 0x106c00d85fd00e6)))) (q (q (q (w 0x1ce20d801b032a 0x6c03981951101 0x143c3f040738836 0x240415f8431086e) (w 0x18ca076c45f0a2e 0x150c244862d1056 0x7d41168118832b 0x20d431441198b0e)) (q (w 0x97416188530232 0x2404076843111fa 0x1e0c0ca85170c6a 0x117c236846708e2) (w 0x106c00d85fd00e6 0x3b611d80ea80e7 0x5f402881cd02d1 0x225c08941198a9a))) (q (q (w 0x85c13781190ada 0x1140764119912a 0xae4076c6af0156 0x165c2b380bf0002) (w 0x42c089856d0ad6 0x1202000c0af01be 0x4b421e843f0862 0x131c0b582b50906)) (q (w 0xbcc0e980570e4a 0x16bc19180ec817f 0xd0c1d480af0216 0x2076c369083e) (w 0x1c9c1fa81ad0232 0xb4405f80ed061e 0xda430683a70752 0x17f406f807311fe))))))))) (q (q (q (q (q (q (q (q (w 0x106c00d85430a7e 0x106c00d853f03d6 0x23fc00d40018c02 0x1d8c2ff40ed8836) (w 0x16bc26e872704c6 0x2e415a83230732 0xea405785e9114a 0x107c1eb860d0686)) (q (w 0x6c29f85fd06d2 0xbcc20d83a30796 0x6c29f80ed03d6 0x4045841b0002) (w 0xdd40cd400180e6 0x1f842ea890700da 0x1f82089c3c9057e 0x44c1b7841f07ae))) (q (q (w 0x14fc30681c50c06 0xfc4000841b0036 0x106c00d853f0c1a 0x466273843c8227) (w 0x48a089c1130c01 0x17fc3c98201040e 0x4f441a88ab0502 0x17a436d86091216)) (q (w 0x430180ed0366 0x6c29f81eb0226 0x1cc089808b0836 0x106c3be801a8003) (w 0x11c40ca863480e7 0x1cc308846d08ce 0x106c00d800108be 0x1ce09686d48003)))) (q (q (q (w 0xe9c1648063060d 0x108c1eb835b0742 0x20841e482bf0842 0x106c3c2801a80c7) (w 0x72c45782a28117 0xbdc2fe860d0aa2 0x41ae83a70ca6 0x7ac04586030846)) (q (w 0x1f34301408b8116 0x23242fe40ed8116 0xda421285af064e 0x3b41f783eb0c06) (w 0xe72045c0010116 0x21c01080230232 0x1c03c806d0012 0x143c48385d506ea))) (q (q (w 0x182c42c88d90fc2 0xfc430684fb0a76 0xf24410806307d2 0x106c00d808b057e) (w 0x7b430640238002 0x18e2f486031102 0x138443f82090a35 0xafc23d88b7086e)) (q (w 0xf5c29d848900c6 0x6c2fe860b0842 0x18e00080230836 0x3c0c5855f00b9) (w 0x17dc222816902ca 0x3e16485f10612 0x62c02680130031 0x5f42a682b7031e))))) (q (q (q (q (w 0x2e4139858f0b2e 0x130c0d6800f0166 0xea41d384830062 0xa8412882430a36) (w 0x13ec2fe81d10e76 0x1f341b785470a3e 0xf5c1ad80630976 0x6c21084231102)) (q (w 0x8c00082970836 0x4e0f1860a801f 0x594261814310e1 0x6442c885c904e6) (w 0xd842d181790316 0x6ac1b382430a06 0x151c150825109f6 0x4c25d81d10e76))) (q (q (w 0xfc41f783eb0bfa 0xa5c20d801b001e 0xb2c1d3400f8002 0x19cc1fb40138b5e) (w 0x142ff82c7011e 0x11cc21884d1086e 0x16167860d0c12 0xc8c17c82ff00a2)) (q (w 0x3c087841f0026 0x14ec24485fd0002 0x5aa00cc41b0036 0xb3c17b860900e6) (w 0x18343c0879b074e 0x641ae83630b46 0x14ec24485fd0002 0x5aa00cc41b0036)))) (q (q (q (w 0x15440288299025e 0x43c30680050a4a 0x122432983a70622 0x17f4000800f0032) (w 0x180c20d801b0a76 0xf240558832800b 0x9ca002c60b000a 0x22d40bd818d119a)) (q (w 0x17042e585a70b22 0x6b41d486530946 0xa6c009829d0622 0x107c46483d7064e) (w 0x4e0e88369110a 0x13ec00987e10c05 0xa5c25d85470a3e 0x17f4002841b0036))) (q (q (w 0x231200cc001001e 0x20140c981f309ba 0xf24010808d010e 0x180c03c837500da) (w 0x4c00c89070baa 0x12ec2a3851f09f6 0x106c00d85fd000a 0x3c088810b052e)) (q (w 0x3c08785e90002 0x50437c40058002 0x10c4277845d0a72 0xb241d282cf0c12) (w 0xc9437e82f90bfe 0x20a446481c7092e 0xfc41f485fd0c16 0x151c27d83eb07de)))))) (q (q (q (q (q (w 0x3c002841d03c6 0x106c00d8001052e 0x50c437855a8027 0x2c30482d30f3e) (w 0x1c00482db0bfe 0x125c48387310dfa 0x74441488210fc2 0x17f430586030baa)) (q (w 0x78c2a3801309f6 0x42c14b841b0036 0xfa40008111021e 0x17a40078005083a) (w 0x16000800f021e 0x11c4304882b0c05 0x1422f85fd08ce 0x80442e40078912))) (q (q (w 0x1fec287867d09da 0x13bc48582bd086e 0x240415f84fb0862 0x1c46b85170a8e) (w 0x414b841b0036 0x1242000c00508be 0xd6c1eb84d7094e 0x162a184230842)) (q (w 0x1e000854303c9 0x76a005c54306b1 0x8f434c400f822e 0x6634a86008027) (w 0x3c2009c0ab0025 0xe8411e85cf018e 0x23c431f80ab0792 0x324407402181be)))) (q (q (q (w 0x1832011c5ff0baa 0xf5c003883f0032 0x1e3e6860b0842 0x1ff200cc0670001) (w 0xc600080ab0eca 0x1ac11e847702ed 0xb3c026c5d50c12 0xc408883a700bb)) (q (w 0x182a003c001000e 0x1cac30440318032 0x8d430686db00c7 0x42c01885ff0c02) (w 0x40038019044a 0x2a405185c68063 0x1ad42ea8023026a 0x1ae08881630bfe))) (q (q (w 0x1c00c82250062 0x11fc18640078002 0x6615f83c900de 0x108c018c35b0c06) (w 0x19b407940738002 0xf24410806f0742 0x107a043c23f0c06 0xc62018c3d70062)) (q (w 0x641be891906ea 0x22e2ea82bf0792 0x1804088808d8c06 0x40398031010e) (w 0x19bc0214007800e 0x2314163800905da 0x1a6426f851310ea 0x28427d820f0f7a))))) (q (q (q (q (w 0x19d431b81390156 0x1f4c289403182c6 0x8f443a87bd0c9a 0x13ec05580130272) (w 0xc8c02e82f88087 0x10c42c84250b5e 0xbcc154803100ce 0xfac1d183e907e2)) (q (w 0x13ec000800707de 0x179446e800e8087 0xd6c1b4836b0026 0x3c021860c801f) (w 0x1c1f8800100ce 0xfa429d8218801f 0x157405d854c8087 0xbe417e801100b6))) (q (q (w 0x44402682cf05a6 0x58c1d182a90062 0xfc41f480df0002 0x1c007841d05e6) (w 0x1dc406481568023 0x1a2c02186a70522 0x1c1f4800102c6 0x13ec008800f0216)) (q (w 0x44007800100d6 0x3e00383f10c1a 0xaf2008c6a90001 0x14ec145403189ce) (w 0x2426f85c48087 0xc6406080c7118a 0x8f41ef83e701e2 0x13ec01080ab0026)))) (q (q (q (w 0x4c42c808a8027 0x10c30183c900de 0x4427d800f0002 0x1e00383f10c1a) (w 0x3e26083270b5d 0x38c04e82a70c01 0x7bc2ea40118172 0x1804142853f055e)) (q (w 0x44085810d0eca 0x4600380010bd2 0x27a009c0070bd1 0xcaa010c00d112a) (w 0x182c29d880b120e 0x3404f874504c6 0x2e43f880e71152 0x13600080110026))) (q (q (w 0x125c22288c10a71 0x3e007842480b7 0x16c007836900bd 0x21bc3a283ab04c6) (w 0xfac0268859013e 0x3401083e907de 0x2e43f880e71152 0x13ec00081630026)) (q (w 0x1c00888430022 0x362a18254800f 0x1c0f5881b0025 0x9843e186ce800f) (w 0x3e27981f5045e 0x17fa008c06500d1 0x3c1e84021800e 0x6dc3ae8228809b))))))) (q (q (q (q (q (q (w 0x2bc01084f3045e 0x18a202dc0010752 0x1c000861f001a 0x9e42a1891a80bb) (w 0x17e000860104ba 0x18d4032c25d07a1 0x17602e800100be 0x18da02fc0650001)) (q (w 0x16c02e805f0db6 0x1584489405d8042 0x5d202fc22f04a2 0x151c26584cd0b8e) (w 0x3a428c851b008a 0x27405281330e52 0x6fc02f824f0dce 0x8414b841b045e))) (q (q (w 0x10841d483d7015e 0x4c000805b00ba 0x1d2c41686b080b7 0x13430f405d8a7e) (w 0x19431b404d80ba 0x1361f4804d0c56 0x16da02ec47f0d95 0x1b9c04e81330dc2)) (q (w 0x8bc0fa800f049e 0x4c0008021001f 0x29409988ca80cb 0x1f7402f824f0dce) (w 0x194315822f037e 0x402d83f1009a 0x18c003c013000e 0xa3a026c0010042)))) (q (q (q (w 0xfc4007864f0fba 0x401081bf009a 0x1e4a003c0070026 0x1d9412786f50466) (w 0x4c003810f0042 0xbd41d340078002 0x193c1f880bd0846 0x97438d400f8c4e)) (q (w 0x19c09c869d0bde 0x22da009c1630d1a 0x19c09c85f1057e 0x8600384650002) (w 0x234c15f884f0c81 0x119400080b90272 0x860218021000e 0x188409c82bf11a5))) (q (q (w 0x1c00084650042 0x7c41f880048043 0x4e0098000800b 0x2e41a800b0c6d) (w 0x187c31580050c4d 0x402180130016 0x16010800708be 0x10c47584bb001d)) (q (w 0x1401080070002 0x8e438d805c800b 0x18d4005c13904ba 0x3e220846105d2) (w 0x3c319800b05d1 0x3e11b86348017 0x3c23582370c59 0x400581391216))))) (q (q (q (q (w 0x3e002800b800e 0x862fb84610bf1 0x2e410e84430759 0x79c2888210809b) (w 0x1fc4328805b813a 0x118402683e907e2 0x117c15f8529087e 0x1bcc01080b909d2)) (q (w 0x4174813900ba 0x16c327404d800e 0x206c1f483f10fe2 0x1bcc01080b9009a) (w 0x17421f852909d2 0x1c22f82e9057e 0x5da026c0010272 0x16e11e80a110ce))) (q (q (w 0x16c2f8405f8bf2 0x16e22f805f08d6 0x9640fb865f09d9 0x17e27d84ef0962) (w 0x17c32040638ca2 0x16c41a806308d6 0x10c409d890b10a6 0x409c804d0fea)) (q (w 0x1882026c00708be 0x18a43fa846b057e 0x14007804d0caa 0x187a002c0070002) (w 0x10c3068835001a 0x2006c0010026 0x182423285e9011a 0x1c002810f0222)))) (q (q (q (w 0x3600088eb001a 0xd2418c80310575 0x1bc00c89190616 0x1a007c2bf0792) (w 0x240c301401391de 0x2e006800a8033 0x117c174800f0041 0x4ec485805a8043)) (q (w 0x2c08780210272 0x117c0008005001a 0x11943204005800e 0x53c0b7400b8c9e) (w 0xf4412c86cf03d2 0x117c000822f0272 0x1e0098005000e 0xa3a006c1391215))) (q (q (w 0xd4400682ef007e 0x1400385b10b56 0x1e72000c3a30002 0x185c31288bb0d8e) (w 0x1600086470036 0x187c31981850bdd 0x1fa412e86790c22 0x122419b84e30a82)) (q (w 0x1aea003c00507c6 0x209c14f81c30216 0x1bba006c54104d6 0x18842f68013859e) (w 0x2444006860f0c4e 0x238c33c84a1056a 0x13f424e877f000e 0x1fa419b825109c6)))))) (q (q (q (q (q (w 0x122400283e30a82 0x1e0008606800b 0x1f6c25681b109a9 0x21b43ee86610f4e) (w 0x1284163891106ee 0x20ec47284e309fa 0x15041f180050912 0x4843084005800e)) (q (w 0x6e3f58822801b 0xd32018c3e90ca5 0x10e1f186670926 0x18dc36d83e90fe5) (w 0x1361f183c70086 0xfa40068263020d 0x126436d807f0a46 0x187418c87930eaa))) (q (q (w 0x4a4157400d87c6 0x148c0e1872f04c6 0x16e34084990e5a 0x42c21d82070559) (w 0x239c009878b056a 0x243a031c09d04ba 0x148c39a82630252 0x18c32084990e5a)) (q (w 0x29407d800d00b6 0x116c24984950c16 0x13f427f867f0902 0x19e412e87e90906) (w 0x1c1f1882509c6 0x1d8a006c0050a2e 0x39431380af04ea 0x116c24a809d111e)))) (q (q (q (w 0x186431e85f700b2 0x13642718679001a 0xf8c12e88250fd2 0xff4203400d800e) (w 0xf8c27d86830f46 0x18e08f842c80b7 0x16c31b86db07d2 0x187c1ad836d0bb6)) (q (w 0x1342f781850f12 0x18cc31a862d059e 0x1428b800d0c22 0x21a2006c00707c6) (w 0x18d4316804d8932 0x342a288bd0c66 0x1c00285170002 0x245419488b8801b))) (q (q (w 0x16e1f1881d085e 0xfa4057810503a9 0x3ec488872d00fe 0xb1c00486530e2a) (w 0x187412c86cf0906 0x19943e3838d0716 0xf1c33c80430cf6 0xf8c30d85eb0156)) (q (w 0x2114118862880cb 0x1f1c27586c7086a 0xf1c33c86650ca2 0xf8c2fc80ab0086) (w 0x944362805a80d3 0x74405583c70cf6 0xa7424b880680b7 0x1a5c24182510986))))) (q (q (q (q (w 0xf8c02d85fb0cce 0x644362405b83a2 0xc841ad85bd085a 0x1cb441483f507d2) (w 0x16c24c83430db6 0xf8c032806903a2 0x1a6026861c80cb 0x6e167861b0036)) (q (w 0x1cb40b583f50049 0x16840e8835f0932 0x4c3c4831d0c16 0x19400d818500b2) (w 0x145c3018001059e 0x6e0068007000a 0x2102012c0690c35 0x120c15a843709ce))) (q (q (w 0x10a2032c8c905f2 0xdb42f381250062 0xf8c1e3806506b6 0x5c2ab4031859e) (w 0x16cc0b58365028a 0x218402c80130f12 0xc42fd4013859e 0xc632881d10026)) (q (w 0x16f42b781910229 0xfd441483210626 0x12643968013065a 0xc430581d10686) (w 0x14f428b8001004a 0xa8c041816a8027 0x16b40c8818d06e2 0xc8419c857f0b7a)))) (q (q (q (w 0x7441fa872d1052 0x184c31f86410932 0x400d853d0026 0x1c00284810a2e) (w 0x1d02006c609001a 0x23244528483056a 0x16b4029816a8027 0xce42de857f031a)) (q (w 0xfd439684c50642 0xdec186401b8932 0x23b402185ee804b 0x17ec09383188063) (w 0xfa436d40438c6e 0x13041ad842700a7 0xc402180658932 0x235c28a84830926))) (q (q (w 0x138c1e282bf1232 0xc630583e3093a 0xc4021c5450c01 0x101c1b983188063) (w 0x124c1e282bf1232 0xf8c24e84e30a2a 0x1a4032860c80d3 0x235c28a84830c16)) (q (w 0xf8c24e84e3078a 0x47c029842880cb 0x6c0e985db0706 0x1942a288bd0c6a) (w 0x235c17980010062 0x1f200dc3e3078a 0xc6424b82dd0812 0x120c24980090986)))))))) (q (q (q (q (q (q (q (w 0x7441bd86bd015a 0x24641c6801b0c16 0xf1415f849d0fce 0x235c2fe800707c6) (w 0x16304800d000a 0x15141e281210cc5 0x87c3f5400d87c6 0xbea00dc0b904d6)) (q (w 0x1eb44724015802a 0x1cb2018c54107c6 0x15d40e7857f090a 0x113401781490dc6) (w 0xfd416783430756 0x14e13682670932 0xc431d800f0be9 0x3e22f802108ca))) (q (q (w 0x14e400481b500c1 0xc641cf8411058e 0x8614988c5120e 0x13ac010804d0c95) (w 0x83c34c84df09ca 0x18ec324871d121a 0x19c09c80ab047a 0x3c2fa80a10de6)) (q (w 0x2142010c001000a 0x2ac09c8679047a 0x14e029865c80c3 0x1401083e300c1) (w 0x1962a284b280c3 0x13041ad80630e6d 0xa4c2058535092e 0x172031c5f905e6)))) (q (q (q (w 0x1d5202ec49d09ce 0x14f4341848300c6 0x1341f185fb0cce 0x984465404d8bf2) (w 0x6fc1e8822f014a 0x1342f840639092 0xc4030813900ba 0x4007802107c6)) (q (w 0xb3c3f5400f800a 0x194031861e8043 0x1c1f182cf0fd6 0x17609c805c809b) (w 0xf8c02680650c5a 0x136002800f000e 0x8600080210b41 0x8402ec05d0c05))) (q (q (w 0x172010c00707c6 0x8400d860b00a6 0x1c01883e302c6 0x3e007804d000a) (w 0x24641c680110049 0xba41e282bf093a 0xf8c018800f08be 0x163048005000e)) (q (w 0x11741ab8355020d 0x86c07d814104c6 0x13a40fc81f7043a 0x9ac159400f89be) (w 0x17a4372886a8023 0x863ee84b68037 0x960fa82050e19 0x1d52018c8390751))))) (q (q (q (q (w 0x21f430e404d8332 0xf8c13f860c80a7 0x17ec29e805a80bb 0x136367804c80b7) (w 0x18602c86ff02d5 0x16e2f5805b0bf1 0x14c2d0888f0c05 0x14e002800100b6)) (q (w 0x139427588030a35 0x1ddc21a851a80b7 0x2418c815d0d9e 0xe341c582c5058e) (w 0x1f1c26e84e309d6 0x10c41e380ab0cf2 0x16c106406387c6 0x10c22d405b8ede))) (q (q (w 0x19e00383e30eca 0x1a6308888f0bdd 0x147424984950101 0x274034854504ba) (w 0x1c03183e300ce 0xfa40834067800a 0xb1c1cf80990752 0x39c004810b00d3)) (q (w 0xa3405780d101ae 0x13dc0fa807b096e 0x1b3c308861f00b2 0xe8c22d825d04b2) (w 0x18c3ba83e30862 0x1ae0038067000a 0x1aa037c2c70879 0x132021c0070086)))) (q (q (q (w 0x1de4116803d04f6 0x184430784f703ea 0x12541558180807b 0x136427f84fd0926) (w 0x10c412e88250a3a 0x12dc36783fe809b 0x1640fa80e5015e 0xf402685ef0c3e)) (q (w 0x141c21e403d813a 0x1361318463122e 0x89c115806b840e 0x13dc0fa815f01ae) (w 0x151445e861f0012 0x10c05280ad007a 0x18c1f184310002 0x60338005000e))) (q (q (w 0x2418c815d0ea9 0x2940568493092a 0x116c28e84d909fa 0x18b42a2825d104a) (w 0xf8c00284310002 0x6ec39f4001800e 0x10c447284730912 0x17437f8826807b)) (q (w 0x1c00080050bfa 0x10c2a0803c8087 0xf8c00282510d9e 0x854120805b000e) (w 0x414b806307c6 0x22021c005000e 0x2bc06880d700d2 0x42c131807b096e)))))) (q (q (q (q (q (w 0x13dc0fa82a3053a 0xe8c2fc85ed03a2 0xf403185fd0862 0x4002800707c6) (w 0x4c085803080b7 0x74410180af0546 0x7d4305870d096e 0x145c2fe805b0bfe)) (q (w 0x10c00283e3007a 0x4367825904a2 0x4fc0374013800e 0x183c0fa80208063) (w 0xf615880088043 0x17fc27b81f503fa 0x4c28885090062 0x10c00284310d9e))) (q (q (w 0x7f43ca80088027 0x60427f82870fba 0x183c01084f703ea 0xf2010c0050862) (w 0xb42ba854d011e 0xb62f68441033e 0x146c24184330d65 0x504016818109fe)) (q (w 0x5ac0b280510096 0x17b40e884f703ea 0x20ec00284310bf2 0x4fc010812d07c6) (w 0x84030802d827a 0x145c096813d027e 0x10c009883b0ede 0x414b806307c6)))) (q (q (q (w 0x6a009c005000e 0x4c04e800500c6 0x942ff401b800e 0x8aa010c0050d9e) (w 0x57c06b83ff009a 0xb400484f703ea 0x2b405284310bda 0x20ec28b809d00a6)) (q (w 0x18c009801b0042 0x1c1f18001000a 0x89c03581fa804b 0xffc0af84f703ea) (w 0x42c05787930bfe 0x17f402c878b01ca 0x20ec28b8053004a 0x4c04e801b0042))) (q (q (w 0x18c1f184310746 0x180c00280070002 0x24440ac87068003 0x13741c6838b0012) (w 0x4ec21887390f8e 0x4e1e380ab08ee 0xa0c32d81b502e1 0x7dc00486e90302)) (q (w 0x180200dc4df03f2 0x1c00083e300ca 0x17a4008860c8043 0x2124008c5ff08ee) (w 0x1c02f80210026 0x423b88df0fea 0x13b2012c0050862 0x10e4286801109ee))))) (q (q (q (q (w 0x11dc46f81390036 0xf44008401b8862 0x17c01283930036 0x10c43fa88df0276) (w 0x1c000801308ee 0xc12000c021000a 0x294004837b05c6 0xf8c1e287e71232)) (q (w 0xafc23a813f000e 0x600280011216 0xeba002c1110ba9 0x1cf2003c3890776) (w 0x1b243224011894a 0x20c445685288027 0x1a441d883010606 0x18bc00985de8037))) (q (q (w 0x42c00083810036 0x3dc1288427023e 0x1464215812101fa 0x602009c4fd07ba) (w 0xec427a889f0382 0x132430283171062 0x3fc0098387099e 0xc5c07c80fd0202)) (q (w 0x10ac08f8001062a 0x145428c819d084e 0x1812009c4fd07ba 0x4e0008013071e) (w 0xbf200dc0010c5d 0x1812010c0e70f66 0x10411540258002 0x4e1fd8012805b)))) (q (q (q (w 0xf625782e508a5 0x147428d84fb0a8d 0x13fc12b80f48083 0x12e1b680be8087) (w 0x1362c285bf090d 0x1b52028c4130ebd 0xc8c18f40538912 0x1761a482f080b7)) (q (w 0x148a02fc55303ad 0x16a42da406184de 0x13b41e9831880c7 0x42032c43105ca) (w 0x122c21b401185ca 0x1a602c87a880cf 0xfa4035c0590041 0x13d417286f080df))) (q (q (w 0x1ee238889c80e7 0x244203ec31d0571 0x3141da407f881e 0x20e44188628103) (w 0x21e0f0825b08ad 0xee2008c4f50021 0x153a045c0db09f2 0xeba046c04f0092)) (q (w 0x21a047c389077e 0x23dc29840878a86 0x13c447c409989e2 0x14fc04c409f8a7e) (w 0x28648387ee8133 0x12a420984f10ac5 0x4623980108147 0x1eba054c2eb1001))))))) (q (q (q (q (q (q (w 0xa41ea40b3821e 0x61c15040298732 0x2ee280852e8173 0x1b3205ec2c70f0d) (w 0x13ec2998245037a 0x36417340bf8a76 0x31e135865c8183 0x22c206bc1bd0971)) (q (w 0x8aa071c4f705c6 0x13dc0ad8705037a 0xe3427f84ec81db 0x3ce0fa843109ee) (w 0x10c40ad88530301 0x123406b40f581e6 0x604103852d0872 0x3b4115822709da))) (q (q (w 0x3cc0fa8093012e 0x3d422a859306a2 0x842049c4f70862 0x25e09e8439033a) (w 0x25c0c080d101d9 0x7d421880f30126 0x38c16180088127 0x2444033831881a3)) (q (w 0x8ac12484ed0716 0x7d422882ef007e 0x10c419987d70302 0x22b2033c4a509ee) (w 0x1bec00440e382be 0x38e0af80e301e7 0x10c4049806708b2 0x4fc079406789ee)))) (q (q (q (w 0x38c22a40f38012 0x38e27b80930862 0x4f404b83930875 0x1c0c296828909da) (w 0x164c01f80ed0456 0x7d421880f302be 0x25e07184f70126 0x38c04b80d100cd)) (q (w 0x3ca033c0930862 0x1ffa049c4310126 0xbac458409780b2 0x10c4033809309ee) (w 0x19c239860a80cf 0x8b413e88368127 0x2dc1d540d183ea 0x1e2400b807d0b32))) (q (q (w 0x1ee0e8809700f6 0x29c11880c30e01 0x25c31c40a783ea 0x234205bc6150be6) (w 0x4f43d3822b007e 0x17a2061c1f5027e 0x117c2fe860300f6 0x29c164847708ea)) (q (w 0x24c27b8067089e 0xc017876680f7 0x159426181a9029a 0x16542cc84830ae6) (w 0x4b400b807d087a 0xad42d9889d0f12 0x18e405b81d100b2 0x85403d86150be6))))) (q (q (q (q (w 0x11d422f84310882 0x13dc05382c908ee 0xe0498067089e 0x6a017c0c30879) (w 0x19c22780d10006 0xf3c19a83188007 0xba00dc0bd0062 0x26c03282c50926)) (q (w 0x13b400d800901aa 0xbac17283890f26 0x10c427b844f0006 0xe7a001c06703ea) (w 0xfe41c482c507ce 0x35404d83b907a6 0x7d41c484ed0006 0xc200dc4f70862))) (q (q (w 0x35a017c0bd0a16 0x117441e83550a56 0x13dc06e815f0772 0xbe056802e8063) (w 0xbc00480a50035 0x13dc1c484ed0062 0x19c23981f50862 0x98410840038006)) (q (w 0xc012401b827a 0x96c09e87508007 0x11dc2fe402f84ea 0x19609e88b28063) (w 0x19e10d81a50439 0x10a03dc4050e1d 0xe44040404384ee 0xbe13d802e80fb)))) (q (q (q (w 0x3a034c46900d1 0x58c025400f862e 0x20606680088097 0x24e27884031021) (w 0x1b0204dc4670eb5 0xe4433440a783ea 0xc6205bc3c3018a 0x146427e82a50d86)) (q (w 0x151c21283d700b6 0xb5c0d184bb06c2 0x15fc2ce85cb0636 0x52c2ba85790af6) (w 0x218c45187970282 0x147c14b841b0b16 0x61c393809504a2 0x1ae40d087b9016a))) (q (q (w 0x110408780b304d6 0xf9418c40958c12 0x28c48340b3903a 0x13cc36840a3817e) (w 0x2ee18b80ba817b 0x1304262818900bd 0xee1a9803a80bf 0x2fe12e83e30d3d)) (q (w 0x30e21884730fad 0x2a2068c5410d7d 0x103405d40d5819a 0x35e38f83ec8177) (w 0x6ba071c6910011 0x69c24f81470342 0x34c1db40ed84e2 0xae015838481eb)))))) (q (q (q (q (q (w 0x88207bc4150115 0x22019c0350066 0x364054401d803a 0x7e40528210806b) (w 0x20604083b28153 0x20604080c50765 0x31625784130d99 0xe6a07cc90704bd)) (q (w 0xa627e83df0052 0x34207ec9110731 0x244446340d186fe 0x17442ef40ff8912) (w 0x151405941018c8a 0xeec1c480fc8167 0x41627887a481fb 0xf841ed80f50631))) (q (q (w 0x21ec00e40f5868e 0x38a00ec397060e 0x100400e839d0582 0xf0418c837b05b2) (w 0xd1c1f083db0712 0x137c107401d81ea 0x3d60a1860881c7 0x1c62083c3890049)) (q (w 0x41e15f81070792 0x1e3a016c03f0059 0x224a01fc8570f6e 0xd7c260411386d2) (w 0x2e605c829e822b 0x1fa208cc2310ab1 0x47e2a2825d092a 0x70c00081010c71)))) (q (q (q (w 0x47c14082af03be 0x120c00680b30776 0x1a9427e825d0fd2 0x2fc090854507c6) (w 0x1a4304400d8a8a 0x2c405a85488167 0x2d63d3877a8163 0xdc3ef825d0d35)) (q (w 0x2ac11d80cd01e2 0x4e42fe40bf877e 0xefc05f802a81e3 0x181412e823b0156) (w 0x5cc2fe402b8002 0x206401482d8817f 0x181a014c2e10712 0x2ac08d41019086))) (q (q (w 0x8c40fa8033051a 0xcc05580ea8067 0xce06482310216 0x65c09687a70fc5) (w 0x3ba08dc1f5108e 0x8c401985b9078e 0x11c408d40338c0e 0x8c03685fd0c06)) (q (w 0x1140888215000a 0xcc055810b01d6 0x92002c2310192 0x16002810100f6) (w 0x10a011c4fb0b35 0x1054409403383fe 0x1b627880ba8087 0x27a05dc4ef0189))))) (q (w 0x4cc2fe409f89f6 0x3260ec85fc818b 0x17f2075c1ef0bf9 0x11fc2fe40ef88fa) (w 0x44623c85fc8217 0x17f208dc2390bf9 0x4dc2fe411f83ba 0x48e11785fc8243)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,87),(1,1892535),(2,12281454625),(3,1108009218291196102),(5,1144040762612105321),(6,1843393),(7,69823103926602493841563670),(8,132506655056079),(9,1153045214363582679),(10,3837251568588701106181),(12,16107765865),(13,11946795156),(14,15101255881),(15,7674732831760427630725),(16,40878264097695863098152565067800059912),(17,140754602795196),(18,214),(19,103366442500229),(20,999917878962102471),(21,1581209),(22,9076694405056833142919),(23,12953575607),(24,15638257704),(25,12953542803),(26,1040450275608510599),(29,126457260597391),(30,9408884439714182652111),(31,14430052486),(32,8855500128052712046780),(33,118761685901447),(35,247720521641435143),(37,8854946119317981569041),(38,490934144717930540),(40,140202699579596),(41,16175128740),(45,468425493705203782),(46,1035942826683719814),(47,2292184663456304618860934349520912),(48,69826370822199),(49,3006815),(50,15168209069),(51,10847144912742462439430),(52,3800358072196287201305),(53,40878264097695863098152565068404097049),(54,9445881515601102069975),(55,40878122108417200277344613688752209945),(57,8523409190731657134287),(61,15101255863),(62,9076770979995400216723),(63,122609976590533),(64,8523395679932774555780),(65,2068956826090948387987620001529860),(66,4868332964281059952614886513688712),(67,16174817457),(69,999917328870719671),(70,1787969185918369801),(71,1108007568553853081),(72,12645793054724),(73,9408852906269715611783),(74,314468205813369246121342599193),(75,328801260268757017),(76,140202162643137),(77,56629546901545),(79,140202632470721),(80,118761350348933),(81,1148553161084747991),(83,968375087236694166),(84,12617810067),(88,1751930493294796804),(89,8485831066918513311769),(90,968374537145385126),(91,1148541614467260563),(92,35738289020960),(93,1153061707843297487),(94,631416522429119541329540210758),(95,8560118003803140194344),(96,9076798001593970188423),(97,16175128749),(98,11611185192),(99,572019281995767863),(100,106114751782952),(104,1085491220154351821),(106,8523368657784918974599),(107,314466089934835922396606816260),(113,135802035404948),(117,106114751537192),(118,69825901027375),(119,16175145000),(120,1351720),(121,127558516621446),(122,126447528517671),(123,968389382498730167),(124,140203236376769),(126,1013430877068910798),(127,132506655080654),(128,123155503390753),(130,1148539965200187542),(131,1646745),(133,15638011944),(136,132506789404712),(137,508967238280945737),(138,4169459615997977288777),(140,1107986123915968660),(141,12953526312),(143,132503030849576),(144,11074052136),(145,12416639016),(152,10773366935950163247108),(168,13221855373),(191,8892267504412428337297),(213,619026843325644613372061548576),(291,468430989786751023),(293,1108009767241474203),(294,4649007398023202455628),(320,12953575596),(321,9076843046387410083975),(324,140200551833772),(330,628940642424331266672850813070),(358,62129319829577),(367,127008492937417),(372,131956832010345),(407,122060220588185),(408,118761350340756),(415,468426593351049284),(419,14765711561),(421,62568921720526574835605640),(423,9076770979996205965462),(450,118761685811348),(472,999917878962077846),(505,12913288357382778961998),(642,9076816018191838306482),(660,135805256892580),(677,468396903785209861),(682,222652312633348),(692,436900845800595473),(699,3252519),(704,217707194990636),(705,222105241501740),(709,33538997338156),(722,14967038156),(727,51133331128396),(729,4169292949822187552793),(731,9408668240540568223894),(733,3285357),(737,15101255833),(742,77380144799411771899838671),(812,9408879927867479834831),(814,69826572509246),(821,17114521753),(834,17114325164),(835,508967237945262128),(836,14430011545),(847,140753663393980),(848,140753327587507),(853,14765711513),(854,4169401060404647960601),(855,4169432588350818648072),(859,9076770979996205916295),(860,571992890495336480),(867,572013781887410217),(871,1548462),(874,132506990731428),(876,508960090381426720),(877,69826572509278),(878,83015275585544),(883,103366442541220),(885,4169401049959085973529),(886,4169432588350818664516),(890,105559626096665),(893,127558516768901),(895,131945757810729),(900,131956831232073),(904,126457259827241),(905,140754267545788),(909,124807187726500),(910,124806919127188),(911,1787959290313760772),(912,15101255828),(913,1085494518219325606),(925,508942496047636512),(930,34088551653395),(932,17114521793),(939,118207634522244),(940,14429642884),(941,468430990793433129),(945,1107991623957405846),(946,1548352),(948,328785314934104086),(950,9408965508355497582782),(953,118209782145156),(963,120960709066900),(965,328785314934104084),(966,3837359656632179695633),(968,120960708673605),(969,1220742),(972,140203907596471),(976,9445602263833748308143),(979,12819292332),(981,140753663131835),(984,9076798001593969721415),(986,14429642901),(992,995403832162140324),(994,123709890871500),(997,8707881137815346888868),(998,508960090515644448),(1000,968379483134885942),(1002,137453718962349),(1007,1108004270018969750),(1014,1126035162276708530),(1020,103366039601285),(1032,9076798002144061571207),(1034,9076838537839242788999),(1035,132506722255012),(1036,14430085321),(1047,4990042282019735149658621567631494),(1054,7932955736241568268438),(1059,101167352021140),(1071,1148553160883445982),(1073,33539064520742),(1083,15101255876),(1091,56628540153878),(1093,74357498236005668642668679),(1094,120960373522565),(1096,8855473044871222468647),(1100,436884902143983641),(1101,135802304004260),(1103,1035941177416278183),(1107,508967238012370989),(1123,132506990731460),(1127,10805051408),(1136,74357830281905344559308966),(1146,3837359656632179826705),(1155,1810638),(1156,8191286718314249896081),(1158,15168282788),(1160,14631420101),(1161,436884902144081945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2512152,get4 s2512152 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2512152 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x17f2093c14f0bf9 0x5642fe412982a6 0x4ce0aa85fc825f 0x17f209ac23d0bf9) (w 0x58c0b0413782da 0x1c60b180708273 0x1d8a025c4bb0095 0x3c421d402f805e)) (q (w 0x3bc269413b81de 0x45624d8114828b 0xc421881210df5 0x51e16386888243) (w 0x4d40fc80f1041d 0x52e07888468293 0x2382064c0c90301 0x3e2088c1110252))) (q (q (w 0x50c22440bb8176 0x4a620085cc81f3 0x53607780f1087d 0x13c42018093105d) (w 0xe6c19887c4829f 0x31421c41538f26 0x3143734155892a 0x4cc06e80a6818b)) (q (w 0x98406240a78246 0x3c409b40c58246 0x229c193804c8267 0x9a429c84970982) (w 0x1361f4826304ca 0x4de08780050bd9 0x1b3a03ec07d0011 0x1dcc1118027024e)))) (q (q (q (w 0x48c06285b70512 0xc62013c4f103ea 0x14fc04c806d0046 0x18c1f9402384ba) (w 0x1d6a031c3450946 0x1b605783b10592 0x121a04cc1b90271 0x644129858d0b76)) (q (w 0x125c34384c30642 0xa8413182430eda 0x3160e8846d0e76 0x221a093c1f70a09) (w 0x1fe2036c46700da 0x7d406e87730f26 0x3842b8813081bb 0x262058c54b0162))) (q (q (w 0xb3412640398072 0xba424b84c1064e 0x1f5204cc3cd06d2 0x2643b6868504c2) (w 0x1ab43e683d707d2 0x187c31085ed026e 0x147c31486250c4e 0x38627d866b0746)) (q (w 0x162c02d844510c5 0x120c08a84c10b5e 0xa8412881c90082 0xf34026829f0172) (w 0x13ec3e6842507ae 0x17dc080804186d2 0x19a026c4f10bf2 0x229c2c085770e3e))))) (q (q (q (q (w 0x9941348539092e 0x20c2c1405b84c6 0x226405c85550392 0x13c02d87451226) (w 0xda402080210092 0x43c27d838909e2 0xbdc36e81048083 0x10430540498592)) (q (w 0xba433580e1009a 0x10630384170c06 0x6ac2c4824703ad 0x1d143678183011a) (w 0x1db413182930d0a 0xfa401080550132 0xe8c28f87cd0db2 0x38427d838909e2))) (q (q (w 0x18d431683690c66 0x19ac02085ef0c62 0x18c42f786f505d2 0x17a2020c66b0082) (w 0xa41d7404d8cd6 0x13c440c80510053 0x104028c3bd0712 0x13c40514027804e)) (q (w 0x24402480148083 0x13c407380e90042 0xdc09940158712 0x217a01bc2f1113e) (w 0xeec0a7800706a2 0x9e1c484f1004e 0xb243c987910dd9 0x144011802680b7)))) (q (q (q (w 0x20432c80a08047 0x2ea013c389077e 0x9c2f440518a7e 0x13040e48062804f) (w 0x1ab43e68369098e 0x22340044063821e 0xee419f80d3056a 0xf34193805b049a)) (q (w 0x1ab43e6806307ae 0x2054220851f0746 0x43c01184f10712 0x181c01182df0c06) (w 0x136300860b009a 0x13602680510045 0xeec049807302a5 0x4bc44540518712))) (q (q (w 0x1fb40fc800900b7 0xf421d89110a02 0x117c09080f10862 0x13c40118051009a) (w 0x1aa011c0410712 0x1d241b4861f021e 0x13c431486210bda 0x1f441dc403d8712)) (q (w 0x1bac03582c9021e 0x1b4326404d86d2 0xb2415a86ed0c52 0x13c41df808f0d12) (w 0x1462f4802308e2 0x1ac05883691121 0xe2427887690f16 0xf437a802308e2)))))) (q (q (q (q (q (w 0x8c238805101be 0x43c023801480a3 0x56011805908e2 0x18d41b486f500d5) (w 0x9c06f803d002a 0x11c41c484f100a2 0x5630180410046 0x2bc00d82890179)) (q (w 0x1ac073809d0092 0x18d432680050f16 0x17a402c8003009a 0xcbc10a838909e2) (w 0x104011847103ea 0x18fc062863c804f 0x13ec3cc8003000a 0x8c00a80270c5a))) (q (q (w 0xef40144003813e 0x181c1c484f10006 0x49400f80088007 0x26c2fb85e3016e) (w 0xd4c17d80570bfe 0xe1415a80970692 0xcc418c80730592 0x24c3c9839b07b6)) (q (w 0xe241dd84f1000e 0x180c011800308e2 0xc03d8003003a 0x2ac1984003882e) (w 0x1832002c389077e 0x12240a240078006 0x760188438802b 0xc6200fc41500fd)))) (q (q (q (w 0x150406880130252 0x8e0a1864e8027 0x13d440a81210011 0x13d440a40278712) (w 0xfec20080fc8053 0x60403b8084807b 0x2414080330696 0xc4218812102aa)) (q (w 0xe441e403381d6 0xe601d808b09d6 0xeec1f1803d0025 0xee01c81088027) (w 0xea01ec06100bd 0x3341a7403b81b6 0x10c400e40418012 0x1140698032803b))) (q (q (w 0x9c01488cf0baa 0xad400f878d0d5e 0x6401884310876 0xbcc30586010c12) (w 0x5c35740198712 0xfa40104017809e 0x1bc3e640218ad2 0x18ba013c36908e2)) (q (w 0xb243ef4033801a 0xad40728097015e 0xeec3908877013a 0x22022c4f500b2) (w 0xdac01040478052 0x1c3024021821a 0x188c001862a800f 0x50416487228093))))) (q (q (q (q (w 0x4b415a8167012e 0x11c42448053118e 0xc317404d80b2 0x154010404f8c6e) (w 0x190c001864a8043 0x14e00880fe80a3 0x192a019c0330c85 0xce0198003001a)) (q (w 0x15632280030ca1 0x13a02bc4151211 0x1b5432740338066 0x4d438e8816809f) (w 0x182202fc0f101de 0xe8c00385ff0d8e 0x1e40bf829480c3 0x32c1bc801f022e))) (q (q (w 0x18431688f50bb6 0x2ac029805f0e22 0xf7c00281070056 0x1a2415a86ab120e) (w 0x38c02040058006 0x2ac07881350292 0x1060a38389077e 0x189432586c70c8d)) (q (w 0x170c02980050c62 0x241c020800307be 0x1f2002c02b0d56 0x14e27a80d505ca) (w 0x18cc02fc49901f1 0x18430f86350c6e 0x1401587110006 0x241c0298041020e)))) (q (q (q (w 0xefc1c481470d56 0x13e40678118800b 0x1601280ab000a 0x4ec48881270301) (w 0x10c406180110222 0x197404a401189ea 0x14a435b402b84d6 0xafc01f83bd0216)) (q (w 0x17a2020c0f10712 0x1e4c0a54053800a 0x180a030c123014e 0x14343f640638082) (w 0x146a033c1f90152 0x40414f406b8f82 0x944009876504d6 0x205c27084e900d6))) (q (q (w 0x3c4244814d01de 0xd6c24b801480db 0xee416482f9088e 0x13c005801f0eb2) (w 0x1ac367811f00da 0x138427482b5058e 0x4440b814d09b6 0xe24078848901de)) (q (w 0x182a005c0410006 0x31c30440118056 0xeec3c9860b006a 0xe2400886070e42) (w 0x19c02d80f28023 0x1c2427a8431003a 0x561c480f108be 0x540008011000d))))))) (q (q (q (q (q (w 0x14c03180050016 0x3b41b4803c8023 0x8400c860b0932 0x180412e811b1136) (w 0x541c480f10836 0xdc03280c8802b 0x204406083b9072a 0x1041c485a501b2)) (q (w 0x7dc38d890d1136 0x84c05680090416 0x3c412e80a90236 0x4bc14180be8033) (w 0x2b400480190062 0x2a438d889b0426 0x3c4318825d0236 0x6400686008033))) (q (q (w 0x18c002800b002a 0x4003801100a6 0x2c03085fe8017 0x241a005c0010c0a) (w 0xd1c01f83bd0086 0x35c36d40118c06 0x7c0234015910e 0x1d5a00cc389058e)) (q (w 0x7620a80570052 0x6c40a880890255 0xb402e80710272 0x7c045803b0072) (w 0x36c27c8389058e 0xae0fa80b50f4e 0x241c07b82c90895 0x2d40a0802b0f0e)))) (q (q (q (w 0x1c440fa83890036 0x103c12580fa8037 0x3d4058402b8206 0x11c4087878b0ed2) (w 0x1f2c09680b2805b 0x1a7c38986a109c2 0xb4300854304ba 0x1400d402d8912)) (q (w 0xa5c026841b05e6 0x14c087878b013a 0x17fc304800b0022 0x44029804d005a) (w 0x27400d40318016 0x187c31986f50f16 0x134016841b05e6 0x13541bc85d88037))) (q (q (w 0x4f40c084ad0f42 0x138448380210f96 0x1c4c350851d09b2 0x150c043825d0f56) (w 0x6a01ac4890712 0x13401680350062 0x2c2388053000a 0x1bfc35c40058022)) (q (w 0xc9400a401b821e 0x126435780170226 0x11c402c80690c16 0x2bc0078210802b) (w 0x241c00e8057027e 0xaa007c3890f0e 0x1e4c1dc801780ea 0xa0400780a50f6a))))) (q (q (q (q (w 0x47416482b500ca 0x182c2ea86eb0d5e 0x182427a84310042 0x6c3008765002a) (w 0x5623880590712 0x43c27c80270c15 0x6e00a83890bfe 0x187c27c86f5004d)) (q (w 0xba00ec3890c6a 0x9742ff80dd09f2 0x1c00a801b003a 0x440298001000a) (w 0x4c30340058016 0x19743044007800a 0x9ac30380450c16 0x56238805e8027))) (q (q (w 0x6404b80d30f61 0x13d41c482b5003e 0x2bc00b80288033 0x29405680e50012) (w 0x2627a8389013a 0x3c3c382e5120d 0x6403282810012 0x47400a86470862)) (q (w 0x974324804b0bc2 0x1640098601001a 0x2c008847100a6 0x17fa004c007000a) (w 0x14004860700f6 0x16cc01180488013 0x1440e8807b008a 0x1c00480550066)))) (w 0xc0088053000a 0x12800b0002 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h59 h60 h64 h78 h79 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u90 := (R (R (R Z3944 u14 14) u26 26) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u106 := (R (R (R Z3950 u14 14) u42 42) u78 78)
  have u114 := (R (R (R Z3953 u14 14) u50 50) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u126 := (R (R (R Z3959 u14 14) u62 62) u78 78)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2512152 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u90 Z1322 90),Z2413,(R (R Z3946 u14 14) u78 78)⟩,⟨(R u79 Z346 79),(R u79 Z1587 79),(R Z2698 u124 124),(R u79 Z346 79)⟩,⟨(R u79 Z753 79),Z1845,(R u121 Z3143 121),(R u79 Z753 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2054,Z3521,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z66 65),Z1388,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4053⟩,⟨(R u90 Z488 90),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2829 u53 53),(R u90 Z488 90)⟩,⟨(R u79 Z813 79),(R u37 Z1908 37),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u79 Z813 79)⟩,⟨(R u21 Z1131 21),(R (R u106 Z2169 106) u122 122),Z3661,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1445 u124 124),Z2594,Z4113⟩,⟨(R u79 Z539 79),(R u106 Z1753 106),(R (R Z2880 u64 64) u184 184),(R u79 Z539 79)⟩,⟨Z936,(R u37 Z1970 37),(R u126 Z3304 126),Z936⟩,⟨Z1180,Z2254,Z3820,Z1180⟩⟩,⟨⟨Z175,(R u126 (R u90 Z1544 90) 126),(R u60 Z2652 60),Z175⟩,⟨Z567,Z1800,(R u121 Z2939 121),Z567⟩,⟨(R Z985 u81 81),Z2019,Z3359,(R Z985 u81 81)⟩,⟨Z1217,(R u106 Z2366 106),Z3909,Z1217⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u90 Z1331 90),(R u79 Z2417 79),(R (R Z3954 u14 14) u78 78)⟩,⟨Z402,Z1592,(R u126 (R u114 Z2790 114) 126),Z402⟩,⟨(R u79 Z775 79),Z1867,(R u126 Z3188 126),(R u79 Z775 79)⟩,⟨(R u21 Z1080 21),(R u121 (R u106 Z2093 106) 121),Z3547,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1392,Z2483,Z4061⟩,⟨(R u106 Z500 106),Z1653,Z2840,(R u106 Z500 106)⟩,⟨Z823,(R u101 Z1932 101),Z3246,Z823⟩,⟨(R u21 Z1142 21),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3668,(R u21 Z1142 21)⟩⟩,⟨⟨Z150,(R u85 Z1488 85),(R (R (R Z2616 u49 49) u59 59) u179 179),Z4137⟩,⟨(R u79 Z544 79),Z1765,Z2888,(R u79 Z544 79)⟩,⟨(R Z957 u17 17),(R u101 Z1985 101),Z3317,(R Z957 u17 17)⟩,⟨Z1191,(R u106 Z2264 106),Z3824,Z1191⟩⟩,⟨⟨Z183,Z1558,Z2657,Z183⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1810,(R u121 Z2943 121),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2028,Z3427,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1221,Z2382,(R (R Z3918 u14 14) u78 78),Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u90 Z1339 90) u122 122),(R u79 Z2424 79),Z4019⟩,⟨(R u1 Z408 1),(R u79 Z1598 79),(R u126 Z2794 126),(R u1 Z408 1)⟩,⟨Z797,(R u37 Z1879 37),(R u126 Z3199 126),Z797⟩,⟨(R u21 Z1085 21),(R u121 Z2106 121),Z3612,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u90 Z1423 90),(R u121 (R u114 Z2516 114) 121),Z4070⟩,⟨Z515,Z1657,Z2850,Z515⟩,⟨(R (R (R Z908 u17 17) u26 26) u50 50),(R u101 Z1936 101),Z3259,(R (R (R Z908 u17 17) u26 26) u50 50)⟩,⟨(R u85 Z1156 85),Z2218,Z3746,(R u85 Z1156 85)⟩⟩,⟨⟨Z157,Z1500,Z2639,Z4164⟩,⟨(R u79 Z550 79),Z1774,Z2907,(R u79 Z550 79)⟩,⟨Z968,(R u101 Z1996 101),Z3322,Z968⟩,⟨Z1200,(R u101 Z2320 101),Z3868,Z1200⟩⟩,⟨⟨Z191,Z1571,(R u60 Z2667 60),Z191⟩,⟨Z615,(R Z1814 u97 97),(R u121 Z3037 121),Z615⟩,⟨Z1038,Z2033,Z3488,Z1038⟩,⟨Z1226,Z2388,Z3928,Z1226⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R u79 Z2428 79),Z4027⟩,⟨(R u65 Z450 65),Z1614,Z2811,(R u65 Z450 65)⟩,⟨(R u79 Z809 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u126 (R Z3207 u122 122) 126),(R u79 Z809 79)⟩,⟨(R u85 Z1109 85),(R (R u106 Z2164 106) u122 122),Z3641,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u90 Z1431 90),(R (R u114 Z2589 114) u122 122),Z4104⟩,⟨Z522,(R (R (R Z1737 u33 33) u42 42) u50 50),(R Z2856 u117 117),Z522⟩,⟨(R u114 (R u90 Z924 90) 114),(R u37 Z1959 37),Z3263,(R u114 (R u90 Z924 90) 114)⟩,⟨(R u85 Z1167 85),Z2222,Z3811,(R u85 Z1167 85)⟩⟩,⟨⟨Z161,(R u126 (R u90 Z1533 90) 126),Z2644,Z161⟩,⟨(R u79 Z556 79),Z1796,(R u121 Z2935 121),(R u79 Z556 79)⟩,⟨Z972,Z2009,Z3328,Z972⟩,⟨Z1213,(R (R (R Z2354 u14 14) u42 42) u62 62),Z3902,Z1213⟩⟩,⟨⟨(R u79 Z335 79),Z1583,Z2680,(R u79 Z335 79)⟩,⟨(R u79 Z660 79),(R (R Z1839 u44 44) u164 164),(R u121 Z3041 121),(R u79 Z660 79)⟩,⟨(R u21 Z1044 21),Z2047,Z3505,(R u21 Z1044 21)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z2408 u15 15),Z3936,(R u121 (R u90 Z1271 90) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u90 Z1325 90),Z2414,(R (R Z3949 u14 14) u78 78)⟩,⟨Z371,Z1588,Z2753,Z371⟩,⟨(R u79 Z771 79),Z1850,(R u121 Z3144 121),(R u79 Z771 79)⟩,⟨Z1076,Z2055,Z3524,Z1076⟩⟩,⟨⟨(R u65 Z67 65),Z1389,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4055⟩,⟨(R u106 Z489 106),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2832 u53 53),(R u106 Z489 106)⟩,⟨Z820,(R u37 Z1910 37),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z820⟩,⟨(R u21 Z1133 21),Z2170,Z3663,(R u21 Z1133 21)⟩⟩,⟨⟨Z139,(R u21 Z1449 21),Z2604,Z4124⟩,⟨Z541,(R u114 Z1754 114),(R (R Z2881 u64 64) u184 184),Z541⟩,⟨Z945,(R u37 Z1971 37),(R u126 Z3305 126),Z945⟩,⟨Z1182,Z2256,Z3821,Z1182⟩⟩,⟨⟨Z176,Z1553,Z2653,Z176⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1801,(R u121 Z2940 121),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z989,Z2022,Z3412,Z989⟩,⟨Z1218,(R u126 (R u106 Z2367 106) 126),Z3911,Z1218⟩⟩⟩,⟨⟨⟨Z35,(R (R u90 Z1336 90) u122 122),(R u79 Z2418 79),(R (R Z3957 u14 14) u78 78)⟩,⟨Z403,(R u79 Z1595 79),(R u114 Z2791 114),Z403⟩,⟨Z777,Z1868,(R u126 Z3192 126),Z777⟩,⟨(R u21 Z1081 21),(R u121 (R u106 Z2096 106) 121),Z3598,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1393,Z2484,Z4064⟩,⟨(R u106 (R u90 Z501 90) 106),Z1654,Z2841,(R u106 (R u90 Z501 90) 106)⟩,⟨(R Z829 u78 78),(R u101 Z1933 101),Z3251,(R Z829 u78 78)⟩,⟨(R u21 Z1143 21),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3670,(R u21 Z1143 21)⟩⟩,⟨⟨Z151,(R u85 Z1490 85),(R (R (R Z2618 u49 49) u59 59) u179 179),Z4140⟩,⟨(R u79 Z545 79),Z1770,Z2896,(R u79 Z545 79)⟩,⟨(R Z959 u17 17),(R u101 Z1986 101),Z3318,(R Z959 u17 17)⟩,⟨Z1193,(R Z2274 u124 124),Z3825,Z1193⟩⟩,⟨⟨Z184,Z1560,(R u60 Z2664 60),Z184⟩,⟨Z612,Z1811,(R u121 Z2944 121),Z612⟩,⟨(R (R Z1015 u28 28) u148 148),Z2029,Z3469,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1222,Z2383,Z3922,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u90 Z1340 90) u122 122),Z2425,Z4022⟩,⟨(R u65 Z434 65),(R u79 Z1599 79),(R u126 (R u114 Z2796 114) 126),(R u65 Z434 65)⟩,⟨(R (R Z798 u14 14) u15 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u126 Z3200 126),(R (R Z798 u14 14) u15 15)⟩,⟨(R u85 Z1105 85),(R u106 Z2152 106),Z3613,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1425,(R u114 Z2580 114),Z4072⟩,⟨Z516,Z1658,Z2851,Z516⟩,⟨(R u90 Z920 90),(R u101 Z1938 101),Z3260,(R u90 Z920 90)⟩,⟨(R u85 Z1157 85),Z2219,Z3752,(R u85 Z1157 85)⟩⟩,⟨⟨Z158,(R (R (R Z1525 u14 14) u26 26) u62 62),Z2641,Z158⟩,⟨(R u79 Z551 79),Z1785,Z2908,(R u79 Z551 79)⟩,⟨Z969,(R u101 Z1997 101),Z3323,Z969⟩,⟨Z1201,(R u101 Z2322 101),Z3895,Z1201⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1579 u15 15),(R u114 Z2674 114),(R (R Z298 u69 69) u78 78)⟩,⟨Z616,Z1818,(R u121 Z3038 121),Z616⟩,⟨Z1039,Z2042,Z3498,Z1039⟩,⟨Z1230,Z2390,Z3930,Z1230⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z2435,Z4030⟩,⟨Z455,Z1620,Z2812,Z455⟩,⟨(R u79 Z810 79),Z1905,(R u126 (R Z3209 u122 122) 126),(R u79 Z810 79)⟩,⟨(R u85 Z1110 85),(R (R u106 Z2166 106) u122 122),Z3645,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u90 Z1432 90),(R (R u114 Z2591 114) u122 122),Z4105⟩,⟨Z528,(R u106 Z1749 106),Z2859,Z528⟩,⟨(R u114 Z925 114),(R u37 Z1960 37),(R u126 Z3292 126),(R u114 Z925 114)⟩,⟨(R u85 Z1168 85),(R u106 Z2250 106),Z3814,(R u85 Z1168 85)⟩⟩,⟨⟨Z162,(R u90 Z1537 90),Z2645,Z162⟩,⟨(R u79 Z557 79),Z1797,(R u121 Z2936 121),(R u79 Z557 79)⟩,⟨Z980,Z2011,Z3351,Z980⟩,⟨Z1214,(R u106 Z2356 106),Z3903,Z1214⟩⟩,⟨⟨(R u79 Z343 79),Z1584,(R u114 Z2685 114),(R u79 Z343 79)⟩,⟨(R (R Z669 u69 69) u78 78),(R (R Z1842 u44 44) u164 164),(R u126 (R u121 Z3132 121) 126),(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1046 21),Z2048,Z3506,(R u21 Z1046 21)⟩,⟨(R u121 Z1274 121),Z2409,Z3939,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u90 Z1326 90),(R u79 Z2415 79),(R (R Z3951 u14 14) u78 78)⟩,⟨Z400,(R u79 Z1589 79),Z2769,Z400⟩,⟨(R u79 Z772 79),Z1865,(R u121 Z3150 121),(R u79 Z772 79)⟩,⟨(R u21 Z1077 21),Z2058,Z3525,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1390,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4056⟩,⟨(R u106 (R u90 Z495 90) 106),Z1634,Z2838,(R u106 (R u90 Z495 90) 106)⟩,⟨Z821,(R u37 Z1911 37),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z821⟩,⟨(R u21 Z1140 21),Z2188,Z3665,(R u21 Z1140 21)⟩⟩,⟨⟨Z141,(R u85 Z1475 85),Z2613,Z4129⟩,⟨Z542,(R u114 (R u106 Z1755 106) 114),(R (R Z2884 u64 64) u184 184),Z542⟩,⟨Z946,(R u37 Z1972 37),(R u126 Z3306 126),Z946⟩,⟨Z1187,(R u106 Z2260 106),Z3822,Z1187⟩⟩,⟨⟨Z177,Z1554,(R u60 Z2655 60),Z177⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1808,(R u121 Z2941 121),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2023,Z3420,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1219,(R u126 Z2369 126),Z3914,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u90 Z1337 90) u122 122),Z2420,(R (R Z3960 u14 14) u78 78)⟩,⟨Z404,(R u79 Z1596 79),(R u114 Z2792 114),Z404⟩,⟨Z795,Z1870,(R u126 Z3193 126),Z795⟩,⟨(R u21 Z1083 21),(R u121 (R u106 Z2100 106) 121),Z3602,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u90 Z1421 90),Z2485,Z4067⟩,⟨(R u106 (R u90 Z505 90) 106),Z1655,Z2842,(R u106 (R u90 Z505 90) 106)⟩,⟨Z883,(R u101 Z1934 101),Z3252,Z883⟩,⟨(R u21 Z1144 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3690,(R u21 Z1144 21)⟩⟩,⟨⟨Z155,(R u85 Z1493 85),(R (R Z2619 u59 59) u179 179),Z4150⟩,⟨Z547,Z1771,Z2900,Z547⟩,⟨(R Z962 u17 17),(R u101 Z1987 101),Z3319,(R Z962 u17 17)⟩,⟨Z1195,(R u37 Z2278 37),Z3854,Z1195⟩⟩,⟨⟨Z185,Z1562,(R u60 Z2665 60),Z185⟩,⟨Z613,(R Z1812 u97 97),(R (R u121 Z2945 121) u122 122),Z613⟩,⟨Z1036,Z2030,Z3470,Z1036⟩,⟨Z1223,Z2385,Z3924,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1341,(R u79 Z2426 79),Z4024⟩,⟨(R u65 Z437 65),Z1601,(R u126 (R u114 Z2797 114) 126),(R u65 Z437 65)⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1891 101),(R u126 (R Z3205 u122 122) 126),(R (R Z799 u14 14) u15 15)⟩,⟨(R u85 Z1106 85),(R u106 Z2158 106),Z3632,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1426,(R u114 Z2586 114),Z4075⟩,⟨Z520,Z1712,Z2852,Z520⟩,⟨(R u114 Z922 114),(R u101 Z1939 101),Z3261,(R u114 Z922 114)⟩,⟨(R u85 Z1159 85),Z2220,Z3754,(R u85 Z1159 85)⟩⟩,⟨⟨Z159,(R u90 Z1527 90),Z2642,Z159⟩,⟨Z554,(R Z1788 u33 33),Z2909,Z554⟩,⟨Z970,(R u101 Z1998 101),Z3325,Z970⟩,⟨Z1202,Z2325,(R (R Z3896 u14 14) u78 78),Z1202⟩⟩,⟨⟨(R u79 Z331 79),Z1580,(R u114 Z2676 114),(R u79 Z331 79)⟩,⟨(R u79 Z656 79),Z1824,(R u121 Z3039 121),(R u79 Z656 79)⟩,⟨Z1040,Z2044,Z3500,Z1040⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2394,Z3931,(R u121 (R u90 Z1265 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2444,Z4033⟩,⟨Z459,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2814,Z459⟩,⟨(R u79 Z811 79),(R u37 Z1906 37),(R u126 (R Z3210 u122 122) 126),(R u79 Z811 79)⟩,⟨(R u85 Z1111 85),(R (R u106 Z2167 106) u122 122),Z3649,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u90 Z1434 90),(R (R u114 Z2592 114) u122 122),Z4107⟩,⟨Z532,(R u114 Z1750 114),Z2862,Z532⟩,⟨(R u114 (R u90 Z927 90) 114),(R u37 Z1961 37),(R u126 Z3293 126),(R u114 (R u90 Z927 90) 114)⟩,⟨(R u85 Z1170 85),(R u106 Z2251 106),Z3816,(R u85 Z1170 85)⟩⟩,⟨⟨Z163,(R u126 (R u90 Z1539 90) 126),Z2646,Z163⟩,⟨Z558,Z1798,(R u121 Z2937 121),Z558⟩,⟨Z981,Z2016,Z3352,Z981⟩,⟨Z1215,(R u126 Z2358 126),Z3906,Z1215⟩⟩,⟨⟨(R u79 Z344 79),(R u79 Z1585 79),(R u114 Z2686 114),(R u79 Z344 79)⟩,⟨(R u79 Z751 79),(R (R Z1843 u44 44) u164 164),(R u126 (R u121 Z3137 121) 126),(R u79 Z751 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2050,Z3517,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1277 121),Z2411,(R (R Z3943 u14 14) u78 78),(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 Z1328 90),Z2416,(R (R Z3952 u14 14) u78 78)⟩,⟨Z401,(R u79 Z1591 79),(R (R (R Z2778 u50 50) u53 53) u62 62),Z401⟩,⟨(R u79 Z774 79),Z1866,(R u126 Z3186 126),(R u79 Z774 79)⟩,⟨(R u21 Z1078 21),Z2060,Z3545,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1391,Z2482,Z4058⟩,⟨(R u90 Z499 90),Z1647,Z2839,(R u90 Z499 90)⟩,⟨Z822,(R u37 Z1913 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z822⟩,⟨(R u21 Z1141 21),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3666,(R u21 Z1141 21)⟩⟩,⟨⟨Z149,(R u85 Z1487 85),(R (R (R Z2615 u49 49) u59 59) u179 179),Z4134⟩,⟨(R u79 Z543 79),(R u114 (R u106 Z1758 106) 114),(R (R Z2885 u64 64) u184 184),(R u79 Z543 79)⟩,⟨Z954,(R Z1983 u167 167),(R Z3315 u124 124),Z954⟩,⟨Z1189,(R u106 Z2262 106),Z3823,Z1189⟩⟩,⟨⟨Z181,Z1557,(R u60 Z2656 60),Z181⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1809,(R u121 Z2942 121),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2025,Z3422,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1220,(R u126 (R u106 Z2372 106) 126),Z3917,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u90 Z1338 90) u122 122),(R u79 Z2421 79),Z4018⟩,⟨Z406,Z1597,(R u126 Z2793 126),Z406⟩,⟨Z796,(R u37 Z1875 37),(R u126 Z3198 126),Z796⟩,⟨(R u21 Z1084 21),(R u121 Z2102 121),Z3608,(R u21 Z1084 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u90 Z1422 90),Z2487,Z4069⟩,⟨Z512,Z1656,Z2849,Z512⟩,⟨Z895,(R u101 Z1935 101),Z3258,Z895⟩,⟨(R Z1154 u151 151),Z2217,Z3742,(R Z1154 u151 151)⟩⟩,⟨⟨Z156,Z1496,Z2630,Z4153⟩,⟨Z548,Z1773,Z2901,Z548⟩,⟨Z967,(R u101 Z1995 101),Z3321,Z967⟩,⟨Z1197,(R u101 Z2310 101),Z3866,Z1197⟩⟩,⟨⟨Z187,Z1566,Z2666,Z187⟩,⟨Z614,(R Z1813 u97 97),(R u121 Z3036 121),Z614⟩,⟨Z1037,Z2031,Z3475,Z1037⟩,⟨Z1225,Z2387,Z3925,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1358,(R u79 Z2427 79),Z4025⟩,⟨(R u65 Z441 65),Z1606,Z2806,(R u65 Z441 65)⟩,⟨(R u79 Z808 79),(R u101 Z1895 101),(R u126 (R Z3206 u122 122) 126),(R u79 Z808 79)⟩,⟨(R u85 Z1107 85),(R u106 Z2161 106),Z3633,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1428,(R (R u114 Z2588 114) u122 122),Z4078⟩,⟨Z521,(R (R (R Z1733 u33 33) u42 42) u50 50),(R Z2855 u117 117),Z521⟩,⟨(R u90 Z923 90),(R u101 Z1940 101),Z3262,(R u90 Z923 90)⟩,⟨(R u85 Z1166 85),Z2221,Z3756,(R u85 Z1166 85)⟩⟩,⟨⟨Z160,(R u126 Z1530 126),Z2643,Z160⟩,⟨(R u79 Z555 79),(R Z1791 u33 33),Z2910,(R u79 Z555 79)⟩,⟨Z971,(R u101 Z2000 101),Z3327,Z971⟩,⟨Z1203,Z2329,Z3900,Z1203⟩⟩,⟨⟨(R u79 Z334 79),(R u79 Z1582 79),(R u114 Z2677 114),(R u79 Z334 79)⟩,⟨(R u79 Z657 79),Z1825,(R u121 Z3040 121),(R u79 Z657 79)⟩,⟨Z1041,Z2045,Z3501,Z1041⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2399,Z3933,(R u121 (R u90 Z1268 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4050⟩,⟨(R (R (R Z484 u14 14) u26 26) u42 42),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2824,(R (R (R Z484 u14 14) u26 26) u42 42)⟩,⟨(R u79 Z812 79),(R u37 Z1907 37),Z3211,(R u79 Z812 79)⟩,⟨Z1129,(R (R u106 Z2168 106) u122 122),Z3651,Z1129⟩⟩,⟨⟨(R u65 Z129 65),Z1437,(R (R u114 Z2593 114) u122 122),Z4110⟩,⟨(R Z533 u15 15),(R u114 (R u106 Z1752 106) 114),Z2869,(R Z533 u15 15)⟩,⟨(R u114 (R u90 Z929 90) 114),(R u37 Z1969 37),(R u126 Z3294 126),(R u114 (R u90 Z929 90) 114)⟩,⟨(R u85 Z1171 85),(R u106 Z2253 106),Z3817,(R u85 Z1171 85)⟩⟩,⟨⟨Z164,(R u126 Z1541 126),Z2647,Z164⟩,⟨Z565,Z1799,(R u121 Z2938 121),Z565⟩,⟨Z982,Z2017,Z3353,Z982⟩,⟨Z1216,(R u126 (R u106 Z2361 106) 126),Z3908,Z1216⟩⟩,⟨⟨Z345,Z1586,(R u114 Z2689 114),Z345⟩,⟨(R u79 Z752 79),(R (R Z1844 u44 44) u164 164),(R u126 (R u121 Z3138 121) 126),(R u79 Z752 79)⟩,⟨(R u85 Z1060 85),Z2051,Z3519,(R u85 Z1060 85)⟩,⟨(R u121 Z1280 121),(R u79 Z2412 79),(R (R Z3945 u14 14) u78 78),(R u121 Z1280 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
