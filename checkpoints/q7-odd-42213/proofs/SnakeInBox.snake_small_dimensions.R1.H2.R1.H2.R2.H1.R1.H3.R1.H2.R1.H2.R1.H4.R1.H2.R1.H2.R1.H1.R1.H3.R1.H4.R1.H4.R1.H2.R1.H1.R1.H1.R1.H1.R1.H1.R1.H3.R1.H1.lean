import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1964642 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98967321215016) (lf 57349) (lf 57349)) (lf 26940786663433) (lf 98530627489893313900199942) (lf 132506789404901)) (node (node (lf 918820095555379332) (lf 138552827412566) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226767) (lf 15906611405) (lf 811091)) (node (lf 100615985504407) (lf 9076653869361651925158) (lf 972894631594852500) (lf 3318163)) (node (lf 15100797081) (lf 34638576148511) (lf 53332690034775) (lf 3211615))) (node (node (node (lf 4630683653) (lf 105565330604086) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034107016) (lf 44535120453701) (lf 1007723)) (node (node (lf 1543675923) (lf 16107044971) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 14966972615) (lf 16577781943)) (node (lf 12416393367) (lf 4228358203) (lf 123709622509781) (lf 3244315)) (node (lf 417827) (lf 4362592305) (lf 122610245099679) (lf 3252619))) (node (node (node (lf 4764917767) (lf 123158187999296) (lf 4764917767) (lf 4764917767)) (lf 4094009381) (lf 8560262142083443753096) (lf 139104127590605)) (node (lf 46731190509573) (lf 3959873587) (lf 123709085556937) (lf 139105067180221)) (node (lf 837756402579759250) (lf 35738222026781) (lf 14967087323) (lf 3260715)) (node (lf 125906229469349) (lf 1728707) (lf 106993846205060452603936802) (lf 12215058486))) (node (node (node (lf 110510650499207) (lf 16913031292) (lf 110510650499207) (lf 110510650499207)) (lf 4228259887) (lf 1053962173398220994) (lf 1076488969238724782)) (node (lf 6641530511650192507012) (lf 103915996881045) (lf 14698586323) (lf 1040481)) (node (lf 1302559) (lf 106115557138589) (lf 123709890978005) (lf 3227975)) (node (lf 88858040197222780681601030) (lf 125907571875973) (lf 1044961022799544484) (lf 105563585773596)))) (node (node (node (node (lf 1106053) (lf 123156577386536) (lf 1106053) (lf 1106053)) (lf 26391030841352) (lf 113812943986823) (lf 132506789404841)) (node (node (lf 43432789811215) (lf 15033262176) (lf 43432789811215) (lf 43432789811215)) (lf 1450033) (lf 1695823) (lf 2056439)) (node (lf 118209782161559) (lf 9076653868811560468630) (lf 52232641372183) (lf 3211529)) (node (lf 12953297049) (lf 69823216672799) (lf 69825498701855) (lf 3195235))) (node (node (node (lf 11074084997) (lf 123157516910646) (lf 11074084997) (lf 11074084997)) (lf 483375) (lf 43985364631560) (lf 2056427)) (node (node (lf 3025491222364862709779) (lf 1032299) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132503030833321) (lf 14966972559) (lf 8389615675)) (node (lf 14563877013) (lf 4228341787) (lf 123709622509721) (lf 3227941)) (node (lf 55528357437477) (lf 12953575609) (lf 1008928926440472734) (lf 3342715))) (node (node (node (lf 13355786375) (lf 15772155968) (lf 13355786375) (lf 13355786375)) (lf 7315234829) (lf 745551) (lf 9298226494919463764140)) (node (lf 99516071190675) (lf 12550840499) (lf 123709085524113) (lf 139105000063164)) (node (lf 33537051025429) (lf 35738221977629) (lf 1810525) (lf 3277107)) (node (lf 1026915284316102788) (lf 55530505183301) (lf 59930162520101) (lf 13423018056))) (node (node (node (lf 92919001325701) (lf 123158724870216) (lf 92919001325701) (lf 92919001325701)) (lf 3154436111) (lf 7315529805) (lf 508967238280806448)) (node (lf 1237015) (lf 846776247694688404) (lf 1744981) (lf 1024065)) (node (lf 423372451913875470) (lf 139100905971885) (lf 123709890928845) (lf 3195211)) (node (lf 127005338443943) (lf 125908377182341) (lf 56631493189671) (lf 10470015004)))) (node (node (node (node (lf 1597575) (lf 117659824472116) (lf 1597575) (lf 1597575)) (lf 128104447402149) (lf 118211393151111) (lf 128108474212521)) (node (node (lf 783713206245908614) (lf 15033417824) (lf 783713206245908614) (lf 783713206245908614)) (lf 35737416605737) (lf 6375989319) (lf 2056419)) (node (lf 118208171532423) (lf 106115288719529) (lf 51682885550102) (lf 3244303)) (node (lf 12953264273) (lf 106115691405471) (lf 52232641437727) (lf 3244397))) (node (node (node (lf 11074183301) (lf 131953610063926) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 114912455614601) (lf 110016824881924623630434348)) (node (node (lf 12013723795) (lf 16912466044) (lf 12013723795) (lf 12013723795)) (lf 132503030800529) (lf 53331750395921) (lf 114248139091603012690067514)) (node (lf 32437673631771) (lf 4501284810151336230938) (lf 119311307448473) (lf 3211559)) (node (lf 55528894341157) (lf 12953526449) (lf 53332622934096) (lf 123154966773776))) (node (node (node (lf 13356032135) (lf 13423370312) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 1695949) (lf 110621361578709332567834702)) (node (lf 99516339658901) (lf 1482805) (lf 8855378520966094717072) (lf 8523833407)) (node (lf 51131384569877) (lf 95509714830349899919687708) (lf 51133398294557) (lf 3326269)) (node (lf 30239724216359) (lf 55531042086981) (lf 59380406698020) (lf 15302066276))) (node (node (node (lf 110512261177481) (lf 123159530176596) (lf 110512261177481) (lf 110512261177481)) (lf 7449468943) (lf 7315628109) (lf 1085498367919587536)) (node (lf 30238650327047) (lf 30239992635415) (lf 46734747664404) (lf 14167666970339222224960)) (node (lf 12819095707) (lf 1564735) (lf 139103322218653) (lf 3342667)) (node (lf 100617059360903) (lf 8412670172895966150788) (lf 56631426072614) (lf 117658348077086)))) (node (node (node (node (lf 1409359877) (lf 12080472116) (lf 1409359877) (lf 1409359877)) (lf 6789194545579406164104) (lf 7896134315035445444742) (lf 1049465172316979368)) (node (node (lf 360314359609671692) (lf 15301853284) (lf 360314359609671692) (lf 360314359609671692)) (lf 62126769446953) (lf 14027448519) (lf 1859763)) (node (lf 7895918115861830975622) (lf 106115288703129) (lf 9076798002144061571222) (lf 3227927)) (node (lf 864778000343957648) (lf 105015911309471) (lf 123710025195679) (lf 3244399))) (node (node (node (lf 1105927) (lf 13087801408) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 7969930299079227113608) (lf 132507057823917)) (node (lf 29139004465171) (lf 1466419) (lf 123709085573321) (lf 8389615709)) (node (lf 10404369013426501148690) (lf 16845873339) (lf 8255152219) (lf 3326247)) (node (lf 99517413531813) (lf 680003) (lf 15101305041) (lf 10604445726))) (node (node (node (lf 40134925950983) (lf 15033983072) (lf 40134925950983) (lf 40134925950983)) (lf 15906218125) (lf 1794255) (lf 132507192058063)) (node (lf 117110136316053) (lf 29140413874196) (lf 6107603027) (lf 572024230268092478)) (node (lf 12684861595) (lf 139101174472891) (lf 68725718556749) (lf 3227973)) (node (lf 56628540153895) (lf 125907840344261) (lf 128108474179749) (lf 16107372656))) (node (node (node (lf 24740957921293) (lf 14228111444) (lf 24740957921293) (lf 24740957921293)) (lf 16040468655) (lf 15906513101) (lf 1085498367650955440)) (node (lf 10256632915856606773254) (lf 30239925518358) (lf 119311307415701) (lf 3227907)) (node (lf 12953313437) (lf 35738356211743) (lf 139103053652125) (lf 3195229)) (node (lf 1035927981531652230) (lf 56630687899719) (lf 8781695141208057757862) (lf 10604232734))))) (node (node (node (node (node (lf 155653) (lf 100066832859176) (lf 155653) (lf 155653)) (lf 26940786647049) (lf 98531217785703672605851654) (lf 128108608659657)) (node (node (lf 918828892453732493) (lf 14362329174) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040583343) (lf 14832738445) (lf 811059)) (node (lf 118208171548823) (lf 9076653869361651925142) (lf 990909030104334484) (lf 3326211)) (node (lf 12953313425) (lf 69823216705591) (lf 53332690001999) (lf 3277151))) (node (node (node (lf 4630814725) (lf 13087719478) (lf 4630814725) (lf 4630814725)) (lf 385069) (lf 40136939708425) (lf 1941739)) (node (node (lf 3422724115) (lf 16108052592) (lf 3422724115) (lf 3422724115)) (lf 132504104607919) (lf 16040714439) (lf 16577650871)) (node (lf 14563877015) (lf 4094124083) (lf 119311441764553) (lf 3277083)) (node (lf 811043) (lf 4362575921) (lf 122609976598687) (lf 3187075))) (node (node (node (lf 4765048839) (lf 125357211287616) (lf 4765048839) (lf 4765048839)) (lf 3020201997) (lf 647245) (lf 139104127590573)) (node (lf 46732801187861) (lf 3691405331) (lf 132505178579145) (lf 139105067049149)) (node (lf 981871590655615122) (lf 33539064504349) (lf 14832853147) (lf 3309867)) (node (lf 125906229502117) (lf 1859779) (lf 15504023779) (lf 12886147136))) (node (node (node (lf 92919001325703) (lf 1032259) (lf 92919001325703) (lf 92919001325703)) (lf 3288719375) (lf 1679437) (lf 1974385)) (node (lf 7822122132367603810436) (lf 846777897163571364) (lf 14295916691) (lf 1040449)) (node (lf 34636696870935) (lf 139101174472885) (lf 139103322218715) (lf 3293511)) (node (lf 88859811120685952352403462) (lf 125908377247941) (lf 1062975421309026468) (lf 123155772080156)))) (node (node (node (node (lf 1204357) (lf 11275321384) (lf 1204357) (lf 1204357)) (lf 26391030824968) (lf 127008023060679) (lf 128108608430249)) (node (node (lf 9961593105863934074886) (lf 15772418144) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416622121) (lf 5436465223) (lf 2023651)) (node (lf 100615985488019) (lf 106115288719541) (lf 51682885648454) (lf 3227913)) (node (lf 15100780697) (lf 69823216607263) (lf 69825364451415) (lf 3309923))) (node (node (node (lf 13221568645) (lf 125356540198966) (lf 13221568645) (lf 13221568645)) (lf 876603) (lf 43985364615176) (lf 1941613)) (node (node (lf 10134659219) (lf 1925246) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 16040714383) (lf 8523833435)) (node (lf 14563877001) (lf 8254906427) (lf 119311441666201) (lf 3309861)) (node (lf 29139809902597) (lf 12953575601) (lf 1004422578034032798) (lf 3342721))) (node (node (node (lf 10134610055) (lf 131954281152576) (lf 10134610055) (lf 10134610055)) (lf 3984766962290204639244) (lf 876623) (lf 1957999)) (node (lf 117108257235091) (lf 12148170899) (lf 132505178546321) (lf 139104999932092)) (node (lf 51129237069845) (lf 35738221912093) (lf 53332555817045) (lf 3309875)) (node (lf 1026919682362613892) (lf 55531042054213) (lf 55531981545509) (lf 14228324436))) (node (node (node (lf 110511187370117) (lf 138551887888456) (lf 110511187370117) (lf 110511187370117)) (lf 7449468967) (lf 6241755205) (lf 132507192107241)) (node (lf 30238650327059) (lf 846777897163456660) (lf 51132995510293) (lf 925793)) (node (lf 423372451913842702) (lf 139100905971869) (lf 139103322218709) (lf 3244363)) (node (lf 100616656707719) (lf 8412670172896167502018) (lf 61029808136231) (lf 98966650126366)))) (node (node (node (node (lf 1597587) (lf 123157382692916) (lf 1597587) (lf 1597587)) (lf 101716705222821) (lf 127007486173319) (lf 132506789159081)) (node (node (lf 927828394321764486) (lf 15301697636) (lf 927828394321764486) (lf 927828394321764486)) (lf 26941055115281) (lf 7449731143) (lf 2056403)) (node (lf 118209782210711) (lf 106115288719513) (lf 135804653068439) (lf 3326223)) (node (lf 15100747921) (lf 106115691372719) (lf 69825364418591) (lf 3309933))) (node (node (node (lf 13221666949) (lf 138550679928886) (lf 13221666949) (lf 13221666949)) (lf 1532079) (lf 119311039013061) (lf 110016824868412175078228012)) (node (lf 12013756563) (lf 132504104607889) (lf 53331750363153) (lf 16980599003)) (node (lf 50029859676187) (lf 12819341499) (lf 123709622395033) (lf 3227943)) (node (lf 55528894275589) (lf 869299194305118384) (lf 15101321437) (lf 138548129792016))) (node (node (node (lf 7305658333200028598407) (lf 14228676692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992677) (lf 1679555) (lf 110620845065368920025317422)) (node (lf 117108525703317) (lf 29140480991253) (lf 8855446076609906966672) (lf 69827243663455)) (node (lf 270231922305826828) (lf 95509714830349899919622172) (lf 53332555767885) (lf 3326271)) (node (lf 25841275035655) (lf 55531042021381) (lf 55531914428452) (lf 15436284006))) (node (node (node (lf 110512261243017) (lf 15772319828) (lf 110512261243017) (lf 110512261243017)) (lf 4058562945784431820814) (lf 6241755149) (lf 1085498367919587504)) (node (lf 47830836371463) (lf 34638307581975) (lf 50583239688212) (lf 3162371)) (node (lf 10671546511) (lf 35738356244535) (lf 139103053717709) (lf 3178833)) (node (lf 127005875364007) (lf 1630279) (lf 60480052314150) (lf 123155906297886)))) (node (node (node (node (lf 4630585349) (lf 131953475846196) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123428) (lf 8486430125394151096454) (lf 893035)) (node (node (lf 11879456905) (lf 131956831289446) (lf 11879456905) (lf 11879456905)) (lf 62125695639569) (lf 14966989007) (lf 1728691)) (node (lf 7896026205551422750854) (lf 101716973658265) (lf 9076770979996205891734) (lf 3277079)) (node (lf 1008893188419813520) (lf 864796144299262110) (lf 123710025162959) (lf 3285391))) (node (node (node (lf 1543577607) (lf 109964048269376) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 8560226109437932765320) (lf 139104396091597)) (node (lf 46731190509587) (lf 3691421747) (lf 132505178595529) (lf 8389369917)) (node (lf 120407194820755) (lf 9224227824150620029082) (lf 6376087635) (lf 3162411)) (node (lf 95119098552453) (lf 811075) (lf 1013431976714764496) (lf 1245219))) (node (node (node (lf 40134926016521) (lf 15302418532) (lf 40134926016521) (lf 40134926016521)) (lf 8707709976289488437388) (lf 1925327) (lf 132507192058031)) (node (lf 117108525670533) (lf 32988905898004) (lf 5704933395) (lf 1040509)) (node (lf 14832345243) (lf 139100906021045) (lf 51132995575837) (lf 3293509)) (node (lf 56627600613383) (lf 112713432342661) (lf 130307497435301) (lf 16912679036))) (node (node (node (lf 9887797121270329483268) (lf 123159664394326) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226791) (lf 14832738501) (lf 1085497268139327664)) (node (lf 10256777031044682629126) (lf 34088551759894) (lf 121510330671253) (lf 3252619)) (node (lf 15100797085) (lf 35738356146207) (lf 8265136760400524181660) (lf 3277149)) (node (lf 1384489) (lf 47833655336967) (lf 9076843046387410583718) (lf 12885426211))))) (node (node (node (node (node (lf 155655) (lf 105564391079976) (lf 155655) (lf 155655)) (lf 26391030841380) (lf 118211393167559) (lf 128108608659625)) (node (node (lf 918828892453707908) (lf 125359358771296) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452239) (lf 15906480269) (lf 679987)) (node (lf 100615582834823) (lf 9076626847213796245654) (lf 990910679573102740) (lf 3350935)) (node (lf 15100797073) (lf 34638307647519) (lf 69825498701911) (lf 3318163))) (node (node (node (lf 9463472261) (lf 109963377180726) (lf 9463472261) (lf 9463472261)) (lf 483373) (lf 43985364631620) (lf 1958123)) (node (node (lf 1812127763) (lf 16912449643) (lf 1812127763) (lf 1812127763)) (lf 132503030849681) (lf 13893165199) (lf 2056315)) (node (lf 10268876937) (lf 8254890043) (lf 119311441764505) (lf 3178789)) (node (lf 1351717) (lf 35738289143856) (lf 1008928926708973726) (lf 3219847))) (node (node (node (lf 10134560903) (lf 126456722931776) (lf 10134560903) (lf 10134560903)) (lf 7315234853) (lf 745549) (lf 8855504637150434525356)) (node (lf 46732801122309) (lf 92484965266054652776169490) (lf 132506252353741) (lf 139104127525053)) (node (lf 981886983952629915) (lf 68723570860061) (lf 16846151899) (lf 3326251)) (node (lf 125906229436549) (lf 1613893) (lf 1053968771944571074) (lf 1245251))) (node (node (node (lf 110511187370119) (lf 1597566) (lf 110511187370119) (lf 110511187370119)) (lf 7449485359) (lf 5436448837) (lf 7584210993)) (node (lf 7822230220957885309074) (lf 846777897163571348) (lf 14698602707) (lf 1024113)) (node (lf 34636696838159) (lf 139101174472877) (lf 139103053766869) (lf 3342663)) (node (lf 100617059377319) (lf 117111747289221) (lf 1062977070777794724) (lf 125354795368476)))) (node (node (node (node (lf 1597573) (lf 100067638165556) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 118210990497927) (lf 132506789388489)) (node (node (lf 9961593105864873598982) (lf 131956428636256) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 26941189333009) (lf 6376005711) (lf 2023635)) (node (lf 118208171532435) (lf 101717107974313) (lf 51682885648406) (lf 3244301)) (node (lf 15100780689) (lf 96114251527134608856825886) (lf 52232909938719) (lf 3342691))) (node (node (node (lf 10000375941) (lf 126456051843126) (lf 10000375941) (lf 10000375941)) (lf 10994736881380318609442) (lf 114912455614661) (lf 62129722662957)) (node (node (lf 10403094675) (lf 138554572243056) (lf 10403094675) (lf 10403094675)) (lf 132503030833297) (lf 8781650092566125265038) (lf 8523833403)) (node (lf 7969822186296669536392) (lf 3959840795) (lf 123709622493385) (lf 3326245)) (node (lf 55528894308389) (lf 12953559225) (lf 1843297) (lf 85771570872336))) (node (node (node (lf 11208417415) (lf 138551351017536) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 876635) (lf 62129856897071)) (node (lf 117108525670547) (lf 12550856883) (lf 132506252353681) (lf 1139548160517701820)) (node (lf 51131384569883) (lf 33538661785629) (lf 53332555816989) (lf 3178813)) (node (lf 1026919682631049348) (lf 46734143692805) (lf 59930162274341) (lf 14362542166))) (node (node (node (lf 110512261111941) (lf 13422805064) (lf 110512261111941) (lf 110512261111941)) (lf 4228243471) (lf 7315497029) (lf 132507192107217)) (node (lf 47830836371475) (lf 1499191) (lf 50583239802948) (lf 925761)) (node (lf 10671579287) (lf 139100905906333) (lf 123709890928797) (lf 3260747)) (node (lf 127005875314855) (lf 7822338331541218279556) (lf 60480052543558) (lf 100066161770526)))) (node (node (node (node (lf 106662426886276) (lf 125356405981236) (lf 106662426886276) (lf 106662426886276)) (lf 97318121808009) (lf 127008023044231) (lf 1080992019110461640)) (node (node (lf 927837191354318991) (lf 15772450916) (lf 927837191354318991) (lf 927837191354318991)) (lf 62125695672361) (lf 5302181903) (lf 2056371)) (node (lf 118209782145159) (lf 101717107875993) (lf 9076798002144061571270) (lf 3178773)) (node (lf 15101075609) (lf 106115691372703) (lf 105785658228184424664121374) (lf 3342701))) (node (node (node (lf 13221798021) (lf 12214845494) (lf 13221798021) (lf 13221798021)) (lf 1925295) (lf 119311039013001) (lf 139104396091621)) (node (lf 7748434236364146507923) (lf 7084346957107568115856) (lf 101553901350691461298487368) (lf 16980598971)) (node (lf 10404368998033204142098) (lf 12685107379) (lf 1008925627905638552) (lf 3260711)) (node (lf 88255274378863047984037892) (lf 565315) (lf 15101321433) (lf 9664708624))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 1794253) (lf 110621361578709332567638062)) (node (lf 99516071190661) (lf 32988906012708) (lf 1728595) (lf 69827243532351)) (node (lf 414364153013288972) (lf 95509714830349899516968988) (lf 68725987057749) (lf 3350935)) (node (lf 56628003282983) (lf 97926681079912863791333380) (lf 59380406452260) (lf 1245291))) (node (node (node (lf 6198790635083801870468) (lf 131955623329876) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702695) (lf 14027432133) (lf 8892402629997261095088)) (node (lf 47832447049751) (lf 34088551858214) (lf 121510599237829) (lf 3187075)) (node (lf 122608365592719) (lf 35738356244511) (lf 121510330736797) (lf 3342673)) (node (lf 819750800968704134) (lf 47834058006599) (lf 9076870068535266394310) (lf 10604077086)))) (node (node (node (node (lf 4630618117) (lf 138550545711156) (lf 4630618117) (lf 4630618117)) (lf 8560118005452542083208) (lf 8486466157489704943750) (lf 909419)) (node (node (lf 7674638247921714299016) (lf 138553901154406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 91882494649641645491191824) (lf 16040730831) (lf 1126035161941164210)) (node (lf 10268893333) (lf 106115288604825) (lf 9076798002144061472918) (lf 3293463)) (node (lf 303139) (lf 860289795624386718) (lf 123710025162911) (lf 3309935))) (node (node (node (lf 4764803079) (lf 116561118134336) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 8560262138234951729288) (lf 139104396091565)) (node (lf 46732801122323) (lf 3959857203) (lf 132506252353743) (lf 563017030879117372)) (node (lf 120409073901723) (lf 1548349) (lf 8255135771) (lf 3195179)) (node (lf 125905692598437) (lf 1614019) (lf 1859683) (lf 11275534376))) (node (node (node (lf 9740205138888510980100) (lf 15436636262) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1433647) (lf 1794243) (lf 132507191861423)) (node (lf 117110136348821) (lf 103916265447589) (lf 5839151123) (lf 8523849825)) (node (lf 12684861589) (lf 139100906021021) (lf 68725718556701) (lf 3342661)) (node (lf 56628540203047) (lf 125908377215173) (lf 1062977070778040516) (lf 1245310))) (node (node (node (lf 95117487743109) (lf 15772336214) (lf 95117487743109) (lf 95117487743109)) (lf 11745419407) (lf 15906480325) (lf 1007715)) (node (lf 100615582834835) (lf 105015642742935) (lf 990910679573217476) (lf 3260675)) (node (lf 10671562897) (lf 69823350956079) (lf 9298167940976811278492) (lf 3293533)) (node (lf 26940786663461) (lf 56630687948871) (lf 9076870068535266164902) (lf 15033172003))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109962437656616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542538801160) (lf 127007486189767) (lf 132506789404873)) (node (node (lf 25840603766799) (lf 126458870415456) (lf 25840603766799) (lf 25840603766799)) (lf 8781505959783715618958) (lf 8707854109071898083468) (lf 67076786634802)) (node (lf 118207768879239) (lf 9076653869361651826838) (lf 1761367) (lf 3178761)) (node (lf 15101075615) (lf 69823216672815) (lf 53332690001951) (lf 3162467))) (node (node (node (lf 10000343173) (lf 116560447045686) (lf 10000343173) (lf 10000343173)) (lf 876589) (lf 40136872591368) (lf 1925347)) (node (node (lf 3422740499) (lf 16913358972) (lf 3422740499) (lf 3422740499)) (lf 106114751766697) (lf 16040845519) (lf 8389615707)) (node (lf 12416393365) (lf 4228341811) (lf 123709622509769) (lf 3195173)) (node (lf 29140078370853) (lf 12953575613) (lf 1008928926708908190) (lf 3309947))) (node (node (node (lf 11208302727) (lf 12885778496) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 876621) (lf 9298240007368015970476)) (node (lf 10182836931262867980292) (lf 12282405043) (lf 132506252353737) (lf 139105000063196)) (node (lf 1286173) (lf 35738221977645) (lf 9224371956933029675162) (lf 3178801)) (node (lf 810742502202318980) (lf 46734412161093) (lf 1876069) (lf 1597592))) (node (node (node (lf 110512261111943) (lf 117661166649416) (lf 110512261111943) (lf 110512261111943)) (lf 4228243495) (lf 6241787981) (lf 7584194609)) (node (lf 7822230220957885309060) (lf 828761849185206420) (lf 14430134419) (lf 1024097)) (node (lf 423372451913875478) (lf 139101174472861) (lf 121510733455517) (lf 3162443)) (node (lf 96218610196615) (lf 125907840311429) (lf 1892455) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 127008023109831) (lf 132506789388457)) (node (node (lf 113809185431687) (lf 138553498501216) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688745) (lf 7449747535) (lf 2023603)) (node (lf 118209782145171) (lf 101717107974297) (lf 47834259308566) (lf 3211535)) (node (lf 15101075613) (lf 106115691405495) (lf 69825364418639) (lf 3178861))) (node (node (node (lf 11074117765) (lf 12214689846) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 128107132035271) (lf 68726792429645)) (node (node (lf 10403111059) (lf 16107159664) (lf 10403111059) (lf 10403111059)) (lf 132504104607913) (lf 1712209) (lf 8255135803)) (node (lf 17044376608787) (lf 8254873627) (lf 123709622493337) (lf 3162407)) (node (lf 55528088969221) (lf 12953559217) (lf 6510338141) (lf 105562780467216))) (node (node (node (lf 13355901063) (lf 12885934144) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 12175328519692063703106) (lf 69826438291503)) (node (lf 117110136283283) (lf 12282388627) (lf 8265082710607389065360) (lf 139104060407996)) (node (lf 51129237020685) (lf 68723570810909) (lf 68725718605909) (lf 3244349)) (node (lf 1368103) (lf 55530236715013) (lf 59380406698052) (lf 15033630816))) (node (node (node (lf 92919001391241) (lf 117661971955796) (lf 92919001391241) (lf 92919001391241)) (lf 7449600047) (lf 5167947789) (lf 132507057660081)) (node (lf 47832446984211) (lf 34638307680279) (lf 50583239802900) (lf 794689)) (node (lf 10671579279) (lf 7084401006900703232156) (lf 139103322218701) (lf 3293515)) (node (lf 127004935774343) (lf 8412634141899923931268) (lf 60480052543526) (lf 105563719991326)))) (node (node (node (node (lf 1089541) (lf 126455917625396) (lf 1089541) (lf 1089541)) (lf 128105521160357) (lf 8486466157489772093634) (lf 1080992019110461608)) (node (node (lf 1187857) (lf 138553766936676) (lf 1187857) (lf 1187857)) (lf 35737416572945) (lf 7449862223) (lf 1859795)) (node (lf 6715326495144419672198) (lf 106115288703145) (lf 8191327264458147414166) (lf 3211543)) (node (lf 15101075601) (lf 106115691307167) (lf 123710025195735) (lf 3211631))) (node (node (node (lf 7231862348606289805445) (lf 12885450816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128655344124076) (lf 8560262142083443769540) (lf 132507057823949)) (node (lf 1220629) (lf 8855234388183685070992) (lf 101553901283135817486237712) (lf 2072701)) (node (lf 10404369013426366930962) (lf 12685107355) (lf 6376104027) (lf 3309863)) (node (lf 88255274414894044026257412) (lf 581699) (lf 15101305049) (lf 10470227996))) (node (node (node (lf 22541129293831) (lf 15033172035) (lf 22541129293831) (lf 22541129293831)) (lf 15906349229) (lf 1695939) (lf 110621361574202983892762670)) (node (lf 117108257235077) (lf 32988906012692) (lf 5839167571) (lf 69826438225983)) (node (lf 10537361557) (lf 106115557187765) (lf 53332555767837) (lf 3178821)) (node (lf 30239321546759) (lf 117111747322053) (lf 130307766132901) (lf 1925272))) (node (node (node (lf 7379382255801213173892) (lf 138552693194836) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819243183) (lf 14832771277) (lf 1085498367919390896)) (node (lf 47832446984199) (lf 34088551858198) (lf 121510599237781) (lf 3195139)) (node (lf 10671595673) (lf 35738356211759) (lf 139103053717661) (lf 3178845)) (node (lf 1035923583082487942) (lf 56630151028807) (lf 9076870068535266394278) (lf 138549069316126)))) (node (node (node (node (lf 2483200005) (lf 12080627764) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123400) (lf 1646665) (lf 876643)) (node (node (lf 1204243) (lf 15436071014) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 14027448463) (lf 16577781975)) (node (lf 10268893321) (lf 864792845495894168) (lf 9076798001593970114710) (lf 3162395)) (node (lf 319523) (lf 1581121) (lf 123710025097375) (lf 3342703))) (node (node (node (lf 2617434119) (lf 117660629778496) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 8560262142083443769480) (lf 132507057627309)) (node (lf 29139004465157) (lf 3557187603) (lf 132505178595473) (lf 139105067180253)) (node (lf 120409073868947) (lf 35738222026805) (lf 4501428942933745877018) (lf 3244331)) (node (lf 99517145063557) (lf 1630403) (lf 6913040483) (lf 12080840756))) (node (node (node (lf 92918464454791) (lf 16107724912) (lf 92918464454791) (lf 92918464454791)) (lf 3288719399) (lf 1925339) (lf 131407143362735)) (node (lf 117110136283269) (lf 103916265447573) (lf 14430150867) (lf 1040497)) (node (lf 14832345237) (lf 106115557138605) (lf 105181121531399715726917660) (lf 3211591)) (node (lf 56628540137479) (lf 117111478853765) (lf 1062977070778040484) (lf 86871887822876))) (node (node (node (lf 774704907479523460) (lf 131955757547606) (lf 774704907479523460) (lf 774704907479523460)) (lf 16040452263) (lf 13758931085) (lf 1007667)) (node (lf 118207768879251) (lf 7010591510958326464662) (lf 990910679573217428) (lf 3293443)) (node (lf 12953313433) (lf 69823350956063) (lf 1826911) (lf 3342685)) (node (lf 22542605918217) (lf 56630687883271) (lf 9076870067985174806694) (lf 1032227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142a358c6210d61 0x160c28548b387f2 0x1a3c18348b587fa 0xb1c18142ff85fe) (w 0x22de26b850c860f 0x8b41c381d105e9 0x1bec392873f036a 0x1c37986f90dea)) (q (w 0x1a3c34c85f69173 0x214047809c9177 0xcc1f7408588c2 0x1b1c27e84ff0c6a) (w 0x502047c4e10d66 0x55e0ab88bd815a 0x13fa45fc6850a19 0xbda460c6c70d26))) (q (q (w 0x231607a88c38576 0x145e28b868d0a39 0x140228ec59b080a 0x232606f88c787be) (w 0x205239ac79b0e69 0x207640d881d0c6a 0x1fda465c6890d8d 0x223c42688cd830e)) (q (w 0xc6c18c8804919f 0xe441cb823691a3 0xe5e2df85ec8723 0x1fca469c0d909fd) (w 0x16ea46ac19502fe 0x135c28548d7898e 0x21a4295887a91b3 0x14a4299886691b7)))) (q (q (q (w 0x2354420486791b6 0x23760c087ee91b7 0x14a46fc8db032a 0x1a042e948e1881a) (w 0x239630885dc91c7 0x239e40283151041 0x239c189831d1005 0x1ef418887c29007)) (q (w 0x4e2401c8030f82 0x146a29ec53d065e 0x167428c48e78816 0x23ae1eb84fc91d3) (w 0x23b641d85331081 0x23be43685331121 0x3e2478c40d0a2d 0x1a3c17248f38e2e))) (q (q (w 0x23de153823691eb 0x23e6136826905e9 0xb6247dc3d70a09 0x18ac36648fd8576) (w 0x18d436748ff8a92 0x1c06380871c9203 0x200238ec6950d91 0x2006468880f063a)) (q (w 0x234640f80d910f1 0x113c3a187850edd 0x7ac1824903845a 0x33c16582e4920b) (w 0x242615783b2920f 0x1b2a485c40d0029 0x1c143a2490d86c6 0x137c27f4745845a))))) (q (q (q (q (w 0x2446028821c921f 0x174a489c1eb05fd 0xdac36549158d06 0x246635a8236922f) (w 0x13fa38cc7a10e31 0x11d421f491b8aee 0x18ec367491d887a 0xb92490c579123f)) (q (w 0x79417f492386d6 0x249e0ca880e924b 0xefc48549299026 0x21ec0ca883e9217) (w 0x24b615782209257 0x24be0c581891081 0x1b3a0bbc1770fe5 0x167428b49318c56))) (q (q (w 0x24d631a86709267 0x24de346869b0609 0x16ea49cc6b30a8d 0x1a14278493b8ade) (w 0x1d0e3a1822c927b 0x88249fc4a30cc1 0x19ea4a0c2a70372 0x87a4a1c63d0552)) (q (w 0x46c11b804d053e 0x2c64a080b10592 0x52491c2c71245 0x87a4a0c10501fa) (w 0x20d24a2c613055e 0x23ea4a0c8651282 0xf742f048fb8aea 0x252634282d6928f)))) (q (q (q (w 0x1cfc4a5c7a10df1 0xda411b494d800e 0x252c3b5494f86b6 0xb524a5c44f000e) (w 0x1e843b549518576 0x255615d82f492a7 0xdb61ae836d046d 0x2d2381c7050e05)) (q (w 0x1a042e747058596 0x8da4acc4ed12af 0xb9c172839904a6 0x8121ccc2c7060e) (w 0x30c277495b835a 0xf2c41d495d8aae 0xf2c276495f9086 0x1bec37c800692c3))) (q (q (w 0x9ec13a83b28df3 0xb6434284ee8df7 0x19e423c864892c7 0x12bc33c49658ce6) (w 0x20ac1e5882492cf 0x25ae16382e292d3 0x8b24b6c1e9046d 0x1cfc116494d929a)) (q (w 0x25be34182f48e7f 0x8da3b5c76b089d 0x94c172497186ae 0x25d632185de92e7) (w 0x1bce37a86f3000d 0xbea37ac2cd0675 0xaec17c497786f2 0x25ee1f485e092f3)))))) (q (q (q (q (q (w 0x1c7a4bec1ad040d 0xfa4282471f8f46 0x260626f851892ff 0x25c24c1c0e90a1d) (w 0x137c280497186be 0x261e34185d0930b 0x1574277498985b2 0x4c409989029317)) (q (w 0x185e2638616931b 0x263e11782310735 0x46600580090231 0x14524c8c59b0a29) (w 0x146a4c9c4e50b2e 0x2656351810f09ce 0x16d628f85b50a35 0x265e1b188a712e1))) (q (q (w 0xb8a4ccc95f09e1 0x266e11882c90392 0x267602780510609 0x7da4cfc6810be1) (w 0x1a6c49b830304f6 0x268e31586c89343 0xc124d2c0871319 0xb924d3c1cf01d2)) (q (w 0x2dc36589a98d2a 0x26ae27684f10a92 0x1f724d6c99f0a1d 0x1b6c3ed49af8db6) (w 0x15ac2b880e29363 0x26ce004800f0d96 0x1f624dac5211301 0xa417549b78dbe)))) (q (q (q (w 0x26c43ee49b9804e 0x26f631a86c89377 0x1402453c6c9114d 0x1a6417149bf81b2) (w 0x270e1e2842a9383 0x26fa4e2c69905cd 0x1c0c00349c789be 0x27262cb85168e07)) (q (w 0x10aa4e5c2830ced 0x1b7c45849cd80b6 0xe6e199839a939f 0xc024e8c1c505cd) (w 0x9ec18249d384fe 0x8dc4eac2c7060e 0x21324ebc6890d6a 0x16fc2f749d98db6))) (q (q (w 0xc1c4ea839a93b7 0xe6e36f884a860f 0xe6a4b9c97305cd 0x2408d49dd8c6a) (w 0x16fc2f849df8016 0xc1a4f1c3f913c3 0xb1c17289d50732 0x279612a86ce860f)) (q (w 0xb9c28083dd0391 0x27a626b898a93cf 0x8da4f5c56b09fd 0x262a4f6c36506b2) (w 0x170c2fa498b8186 0x113c4a9875893df 0x1bb4457475987aa 0x3d441949538dc6))))) (q (q (q (q (w 0x1a442f149f18fee 0x273a4fac6c713e7 0xb2c08d49cf8dca 0x1894330411b858e) (w 0x10761df841c8cc3 0x106a20bc3bf082d 0xf0c2e2441b877e 0x10661df84188b8b)) (q (w 0xfc21f5c3bd07d5 0xef41f643f1877a 0xfbe1de83ee87db 0x191228ec5270a39) (w 0x188c32346458c46 0x192631186488c8f 0x271a49fc625127d 0x186c31949c78a4a))) (q (q (w 0x18c630d86308c67 0x78a0f0c19f03c1 0x684162419f833e 0x78e1da83d48343) (w 0x100a162c3b70801 0x187432a43b7876e 0x100630e865687ab 0x194a201c61d0ca1)) (q (w 0x187c2e046518c3a 0x6d60ce81b48b83 0x25da0dbc19d036d 0x1a344d0465381ea) (w 0x23e22e808e8cab 0x2121ccc9d50731 0xc5c05840858022 0x6760ce88b88163)))) (q (q (q (w 0x1a32bc6ff000d 0x1bf400346f78dee 0x1bf639d822c800f 0x8b237fc73d0459) (w 0x1d240d0422d8e82 0x6863a581a08e77 0x113a39ec767089d 0x1db422747418ed2)) (q (w 0x1d2e3b7844e8e93 0x1702227c771089d 0x1e242e047678f1a 0x1db63c585c08ed3) (w 0x1ac22e0c7870b81 0x1e9c358476f8f52 0x1cbe3d1872e8d63 0x1cf237ec7a30df9))) (q (q (w 0x1e8c2e0473d8f46 0x1c9e3d287268b83 0x1bda3b8c7a50ef1 0x1e9437f46f78f4a) (w 0x1d063d287408dff 0x1c2a3b4c7a50ed1 0x1e84394470b8f42 0x1cce3d087328e53)) (q (w 0x1a3b0c7a10ec1 0x1e6c11640078f36 0x1d263cd8748845b 0x1d8a3adc7850eb5) (w 0x1e143be47638f0a 0x195e3c286568ef3 0x1d4a3a5c7850e95 0x1d5438947538eaa))))))) (q (q (q (q (q (q (w 0x1cb63aa872c8e27 0x1d4239cc7550e71 0x115c00a47518eaa 0xf061e0801488af) (w 0x521dec3bd0029 0xf0c00a43bf877e 0x114e22980148787 0x5222ec45d0029)) (q (w 0x214400a475590b6 0x1e1642980148efb 0x523c3c8390029 0x219400a478990c2) (w 0x1e3642f80148f17 0x523cdc8550029 0x217400a47a19046 0x1e963e380148f47))) (q (q (w 0x118200ac8590029 0x3423040138026 0x460088460801b 0x1db2230c1a30ecd) (w 0x68c2e047678346 0x68e0d187688b83 0x212047c455011d 0xb1c05840858012)) (q (w 0x1da60d689888163 0xb523b6c1ad0ba9 0x25323d3c1ad122a 0xb5c0d582bf057a) (w 0xf7422047a985b6 0x7223e3c4c70c1a 0x208e17389730052 0x20e61bc80f505ed)))) (q (q (q (w 0x7b4428c6a10bf5 0x191412b86ca90a7 0x21661c488c490ab 0x216e2638613087d) (w 0x186c11f846d1205 0x1d2a42ec5d10ba6 0x21b242fc5910b1a 0x20d2430c8990796)) (q (w 0xb9a1bfc37f06f2 0x22e61638865837e 0x1ba448ac6e31161 0x215642a86c692ef) (w 0x5aa4c4c4bd0b75 0x5ac0448167134a 0x5ae1e285028113 0xb244d0c03105c5))) (q (q (w 0x13644a5499b9336 0x6942e9494b89b6 0x13b405b868105d6 0x95432249a589e6) (w 0x1b2436582e30902 0xb5a240c6890d1e 0x94448c49f7927a 0x2532128c6cf0d96)) (q (w 0x72248cc1d503b6 0xb8c172803104aa 0x27e636786cb0d2a 0x266e164899b05c9) (w 0x146a052c0a50269 0x7644ed41358d26 0x27f616182f693f7 0x24c24ffc0b709e1))))) (q (q (q (q (w 0xe543fc4a018a92 0x1ad43654a03906a 0x281e0ec85f0940b 0x23aa504c4090871) (w 0x4c3c34a0b8ae6 0xbe2506c00d0022 0x443c54a0f83ae 0xc0a508c8ab001a)) (q (w 0x4543c54a138616 0x23c608888f0942b 0x145a50bc0b709fd 0xed42764a198b46) (w 0x1e3c3184a1b8772 0x81a50ec61b0e7a 0x1bf43a34a1f834a 0x842ea429d853a))) (q (q (w 0x28861c182f48e8f 0x288e34f840b0a29 0x2882512c23f0c61 0xc2c1724a218582) (w 0x148c28c4a27858e 0x187c2e84a2989be 0x189413f894e9457 0x28b634185f08c4b)) (q (w 0x28be130825f05f5 0x2562518c26105e9 0x17c2317c62f07a2 0x97c4ed4a338082) (w 0xd8c1744a3584ca 0x28e62df85d0946f 0x13bc27983d11295 0x265c1754a1b9436)))) (q (q (q (w 0xd8c1b087e69477 0x28fe1b18a26947b 0x22c2519c03f1465 0x290e3708a418dce) (w 0x173a1c6c32b0719 0x6bc3a34a458b7e 0x291e4a782e88e8f 0x2926185836312d5)) (q (w 0x292e23584710ba9 0x293617486950d95 0x1d143ca4a4f86c6 0x173a528c61b144a) (w 0x102c2fa4a5388e2 0x295e1a0815294ab 0x284a515c61b1455 0xd41de4a13858e))) (q (q (w 0x296e0f9830894b3 0x226252ec63d0391 0x7c1034a5f8dc2 0x4c008875494c3) (w 0x148c4734a63801a 0x1a8c5094a6589be 0x29a6370884e94cf 0x21e2535c6e110d9)) (q (w 0xa8c11b4a6d8dc2 0x29c603d815494df 0x29a2506c8491419 0x6942ea4a698dde) (w 0x1194234895894e7 0x1bbc373884c88d3 0x1ed415988ae92b3 0x186c30f85ce8567)))))) (q (q (q (q (q (w 0x4e609c81548c37 0x29d6280847b0af9 0x1d0a53bc013077d 0x17da53cc28b0522) (w 0x1e6a53dc65b03e6 0x21f4009800d0022 0xc2c1c983b290fb 0xc2c1ca83b294fb)) (q (w 0x2a06370888294ff 0xb2c067897313cd 0x45428d49e79192 0x14fa541c6a3081a) (w 0x13642764a858292 0x2a262df85d2950f 0x17c2545c1d9040d 0x7642df89fb0926))) (q (q (w 0x148c26f8a22951b 0x17d413f82369447 0x18f434886b50bf6 0x10fa547c6cf0d96) (w 0x192c36c4a918816 0x140423d83ee9527 0x2c0678a9589fe 0x2a6635a86c8952f)) (q (w 0x3400880130ef9 0x2a6e32d85fc8efb 0x296254ec63d0d91 0x341f74a9f8022) (w 0x22ac0098a109543 0x2a8e0e783049423 0x29ba552c5730021 0x1a541734a6f8556)))) (q (q (q (w 0x10142068a76954f 0x4c008878c94ef 0xfc421e4aa99146 0x24742694aab923a) (w 0x189c2e244d3887e 0x10fc01584368b8b 0x24761f884368c4f 0xb92556c0cf0a01)) (q (w 0x3a417d49a19342 0xcf44d14aaf8a2e 0x103408a85169347 0x2ace27383c09563) (w 0x1b244d08a5d05c5 0xfba55ac6890d1e 0x77417a4ab788fa 0x77c17c4ab986ee))) (q (q (w 0x123c24585ec9577 0x2af60d282e6891f 0x202a55fc1e50601 0x16cc3654ac18dc6) (w 0x2b162b585049587 0x109a563c6350d8d 0x40c4744ac98796 0x18dc33d48e98a52)) (q (w 0x2b36370880a9597 0xbfa567c1090a31 0x24dc28d41f183e2 0x1941e04ad18212) (w 0x2b56250841a95a7 0x3d445b4ad78a32 0x120655a848095b3 0x78a55ac9c50bc1))))) (q (q (q (q (w 0x72256dc6f30eae 0x2b76173897392e6 0x177a4cfc99f1165 0xa0c4e94adf8b86) (w 0x2b8626f851a93a7 0x7da571c4af0ced 0x73c17f4ae5809a 0x2ba61228a1c95cf)) (q (w 0x13f2575c3f90851 0xf2c2e94aed89be 0x14b41ee84fc95df 0xbfc13a81f695e3) (w 0x2bd62b586ce95e7 0x2b8257bc4c70cf5 0xf2c2794af9822a 0x166c25c85ba95f7))) (q (q (w 0x14dc29d84ee95fb 0x13f401984fe8a77 0xb941658a5895ff 0x1b844314b0185d6) (w 0x2c0c0ca88569607 0x234e29788d29607 0x2c1626385270b75 0x14123e2cb030f89)) (q (w 0x218a581c0db07be 0x1f163e288370dc6 0x295241bc4070be9 0x30c16b4a558d3e) (w 0x6240bf8142960f 0x2c2e34f851a9613 0x1b3a586c255038d 0x1cc0964b0f86ce)))) (q (q (q (w 0x239e34f88e69623 0x2c4e0e0831705d5 0x14022edc5db0a05 0x189c48e4b1587ba) (w 0x1464250851a923b 0x146c25085a6962f 0x13fc23d85009633 0x29d653a84fe9637)) (q (w 0x13e28a804f0a31 0x145a58ec47d0c89 0x18d42ef4b1f8822 0x2c8e026851a9643) (w 0x2c9631a863b07dd 0x2c9e031831d043d 0x282e26f85231415 0x137c29280d31235))) (q (q (w 0x2cae25d84409653 0x1b2a596c6930d95 0x13a597c141066e 0x23c2598c6890d26) (w 0xaec16b48f18b3a 0x2cd6157867a9667 0x2cde06c83dd0a09 0x32416584e70169)) (q (w 0x138c27f4b3981fe 0x2a6631a8a989677 0x191a58fc107163d 0x138c58a464784b2) (w 0x24e62cb8938967b 0x1b1a59fc04f077d 0x11e427e8b418d26 0x102c2fe4b4388ea)))))))) (q (q (q (q (q (q (q (w 0x1cc4114b458d3e 0x2d261b58900968f 0x2d2e33d849d0ce5 0x12ec30683dd086d) (w 0x19743394b4d880a 0x2d460fd8618969f 0x145c032849b0871 0x106c28a4b53820e)) (q (w 0x2c6c2be84590a82 0x2cde2988b3696ab 0x243e06c8525121d 0x1462576c3dd15d9) (w 0x1a5c2ee4b5789ca 0x178458685dc96b3 0x131c2204b0d8d2e 0x2cf60658b3c96b7))) (q (q (w 0xc125aec56b09f9 0x3641734b5f83da 0xac019812c96c3 0x11c0248ad08057) (w 0x11542d340478d46 0x2606351898095a3 0xb9a5b1c0d9147d 0x3241734b65858e)) (q (w 0x2d1c0964b678382 0xc340e08b64968f 0x189c23e83f096cb 0x22fc17c4b69886e) (w 0x34009878496d7 0x2aca3c2c8730022 0x1a7c28b8519082a 0xdcc050894c90e7)))) (q (q (q (w 0x253617a8ab905f2 0x2ace0e082c905c5 0x87a47bc29f11ed 0xc0255cc1e90542) (w 0x12420e4b6d8d42 0x2dbe21b84410946 0x2dc601984fb07e1 0x240a532c69f14c9)) (q (w 0x71a5b9c383070e 0xdac3f04b75806a 0x17c413581e096ef 0x170c42941e18bda) (w 0x2f4062870296f3 0x4400987a496f7 0x24e25bec7d7001a 0x4249cc56309ca))) (q (q (w 0xbda5bfc4b90982 0xccc11b4b81917e 0x2e0e36586c704ae 0x2aa6451800d1551) (w 0x2e1601780250431 0x2e1e08485290a2d 0x1b225bcc60516f1 0x23aa5c4c69106ce)) (q (w 0x283c0da48eb8ad2 0x1cfc32b872901ee 0x10c2874b8b8e86 0xeda5c6c0f705f2) (w 0x1d2c3584b8f8916 0x2e4e084851a9723 0x2412432c0df10c9 0x1b843ff4905822a))))) (q (q (q (q (w 0x1fec37187fe972b 0xc3406a88b88ff7 0x22e629888c88fff 0x243a3fdc1950ff5) (w 0x1fec3dd4b978ad6 0x1fee0e189748f77 0x2e6626f85231629 0x1eee3dd8b950ff9)) (q (w 0x279a3fec1e91535 0xd5c55949e789c6 0xcf44984a9b862e 0x15ac59689ea972b) (w 0x1aac3434b2d8a5e 0x280619e8a009737 0x19cc33d849d0cc1 0x2e7e02a8206973b))) (q (q (w 0x19ea5d0c03507d9 0x27aa5d1c63b098a 0x24825d2c4df0a42 0xeec3b3492186ce) (w 0x11861dd84608ecf 0x68a2e0c3bb0b81 0x121432341a38776 0x191e23d8b708777)) (q (w 0x2bb2478c52711e1 0x14c459e4aed8a46 0x1f1e29687c6967b 0x2be25a1c4771685) (w 0x1a8c4824af98d46 0x2ae63048ab8920b 0x2d9a5a6c5231699 0x18243fe4b678636)))) (q (q (q (w 0x23e2b2808e8ffb 0x39a5b8c52715f9 0x16a2072c0e50016 0x17f2073c5a508b2) (w 0x2d9a2d2c5f90d16 0x138c54b45a98596 0x17f62ac862e8bf3 0x2922234c46708d1)) (q (w 0x154c227462f8372 0x6b42e94a978a96 0x15c45a44b678b7e 0x293434985da9693) (w 0xdac2bb86cb0d9e 0x4c54f45db81ba 0x10cc33c865d153f 0x19141f782170426))) (q (q (w 0x8dc01a847d0392 0x95427f850305ca 0x1a4c34a86b50d66 0x245c52686cf0c52) (w 0x84e2bb80dd06d6 0x1e9c4b08a010ed9 0x10ce2308686842f 0x2b6a0d9c1b305b1)) (q (w 0xab433d46298f76 0x15c43f049178c7a 0x2b6e23e86ce9403 0xbd25d3c47b1741) (w 0x17ba190c3210646 0x994130896f92de 0xd42ec83ee9753 0x3644df85d99636)))))) (q (q (q (q (q (w 0x2eb61fc85ec9757 0x1b6c4574baf8b7e 0x22124e7c9cf115a 0x22545314bb194be) (w 0x18f41b486ce912b 0x131c29685ba94c7 0x1bac56388ae9767 0x18c0f5821c976b)) (q (w 0x41c07f878a976f 0x2eee37588ae9773 0x70c23b89cb046d 0x29bc171857b0766) (w 0x18d454c86950d66 0x272e1b18901137a 0x23444e5886109e5 0x16b445580b701b2))) (q (q (w 0x22c416886eb115e 0x1bbc42783190dce 0x18ac51c88989397 0x69434a86c9137a) (w 0xc644e582eb05ca 0xd8c20f86eb115e 0x1b9c45886ef109e 0x25c0b085ad0336)) (q (w 0x62430487b5113e 0x1bac4578b270322 0xecc1c887f90fba 0x8dc0f388f7062e) (w 0x1e2c45582c90372 0x165204bc2cb037e 0x22a44e5c7410f02 0xfe42874b2790c6)))) (q (q (q (w 0x3bc16182f8977b 0x1bcc38a80c6977f 0x8ec0db40c78f76 0x3644b98b608e2b) (w 0x243c2928b5492e7 0x278c43d4bc181b2 0x73c0f488871782 0x21a44b888f70432)) (q (w 0x1a3c034888b110a 0xbac1b083630592 0x1a6c45c80d9037e 0x2d525e0c31910ca) (w 0x277c10c897103d2 0x29d40bf83af08be 0x1a40048aff025a 0xd841b182c70d1e))) (q (q (w 0x22e406c81bf05d6 0x2d5618c88650d36 0x13d401b84830105 0x220436e888289eb) (w 0x2f161fc84249787 0x2f1e43586dd10d9 0x2f1444e86dd113d 0x19dc2578bc3178e)) (q (w 0x1b760f4827f0c2a 0x117c5e1c6db1421 0x1b744b8899708b6 0xf141f483e50c92) (w 0x86411084f50a06 0xd7c0348191075e 0x6fc175836106c6 0x219434d88b901b2))))) (q (q (q (q (w 0xeea1f2c5250632 0x25ec2f180370c1e 0xf945e043bb87d2 0x27141b18b550776) (w 0x2403481bf05d6 0x140a1ddc31901b2 0x11741de83e58afa 0x1b6c5dd445b88a6)) (q (w 0x16242c3888289eb 0x1fc42c287f88b13 0x1bac45645898b12 0x228a27ac4f50c93) (w 0x1b8445846dd8dd6 0x228e1b18a428fe3 0x2a921f2c3ef07c9 0x104c27a890d0aca))) (q (q (w 0x87c30a85ff077e 0xa7c1d982830256 0x2c4c29882350df6 0xb2c34c86950d1e) (w 0x8d618c80d905ca 0xeec11a86dd046d 0xbac0dc82e50592 0x8d618c80d91146)) (q (w 0x1a5431186e7114d 0x364451831905ca 0x114422c83e48c47 0xf9622d8053082e) (w 0x1524370809710d9 0xa0455c83e5121a 0x1bec0c481230256 0xabc31182370766)))) (q (q (q (w 0xb2c16481b9046a 0xb9417586950d36 0xc6406c88a31626 0x25e29285310776) (w 0x14c2c983f30a21 0x48c0f382811122 0x5fc3f980f50766 0x5447b823700c6)) (q (w 0xb2c16488290372 0x3641728a2705d6 0x21ec44583bb0632 0x224211ac0970a4a) (w 0xf9644782c98db6 0x8d404b841786c6 0x8d60f38218812f 0x794311c12305fd))) (q (q (w 0x105c17246dd8726 0x105e18c80d90596 0x2514451c6df1119 0xbac34d80b11756) (w 0x41c026888b05ca 0x18c096817f1122 0x5404b831901b2 0x223a058c3bb082e)) (q (w 0x2c41b184178db6 0x107426940b19122 0x23dc11a823689a7 0x29d422d845f00c6) (w 0xd5c1b0869b0596 0xbac173835f06c6 0x25c1dd831901b2 0xd7e1e0845a846b))))))) (q (q (q (q (q (q (w 0x9fc0f4896509a5 0x29d422f8459046e 0xd7c27185f901fe 0x7041dd836306ae) (w 0x624108820d0372 0x83c096804d0322 0x25c18c80d9046a 0x2c044e3811a841b)) (q (w 0x5fc026820d05ca 0xc6406c820f025a 0x273a08dc235012e 0x2c6c0e083ef128a) (w 0x14041de80630236 0xb9416580970d36 0x36411a83bb0632 0x18c4a286450d92))) (q (q (w 0x2c6c28083bd07de 0xb9434a869b0596 0x25c1dd831901b2 0x46c11a81b90382) (w 0xd8c52180b0812f 0x3dc0634097812e 0xc4417f40b181de 0x14845ae411b872a)) (q (w 0x1340288516841b 0x1140248516846b 0x11b4316890286bf 0xeee3dd85d30ba2) (w 0x116e34f840b1325 0x240a22fc765076d 0x134e3dd858b0b1e 0x229e42a86430d8d)))) (q (q (q (w 0x1ea2456c7bb1319 0x1eec48c47a98f76 0x21763dd885c9233 0x1a379c7bb0de5) (w 0x1eec37b40078f76 0x252e3dd894a8def 0x1be2381c7bb0e05 0x1eec32b46f98f76)) (q (w 0x1d0e3dd87428caf 0x1d12044c7bb0111 0x1eec39f47458f76 0x1bf63dd86fc8e7f) (w 0x8b237fc7bb0dfd 0x1eec50d422d8f76 0x240e3dd890292cb 0xa724b8c7bb14f1))) (q (q (w 0x1eec528429d8f76 0x25363dd894c931b 0x2dea4c9c7bb16e5 0x1eec5c549978f76) (w 0x27162a085a68f77 0x18c250dc6570e85 0x16fc5b385d108da 0x79411b4a51835a)) (q (w 0x1a2434a86b5060a 0x1c1e379870694eb 0x1a1c4b285391721 0x29e62df8aee92cb) (w 0x4c00680110029 0x1c0c2274aa59116 0xbe434185ee9573 0x2dc2774b1b83b2))))) (q (q (q (q (w 0x1a8c087851896ab 0x18d433d4b7389ce 0x2e2e23d8ada96f7 0x1b2436786b30af5) (w 0x2eae0d682d89723 0x2f0610f80290435 0x27525e2c6950d8d 0xd7c47049d5861e)) (q (w 0xc0a11ac107046a 0x1a6c34681090626 0x2606084898091c3 0x21ce439841b0a2d) (w 0x2f1e2c783f50a15 0xfe41fd899708c1 0x23ce37b88f29793 0x2f2e117823306dd))) (q (q (w 0x31a4b5c30d12d5 0x16043b54bcd8142 0xc3c4e84bcf8b06 0x96404149d181aa) (w 0x9661a48b068107 0x2ec583c3c71571 0x135c4f484ed0182 0x2d7a5e8c3fb07ea)) (q (w 0x14c42824b5f8d42 0x258a5e9c3df01ae 0x12420c4bd5835a 0x2f5e0d6820a8833) (w 0x2f663b58761076d 0x25525edc1090609 0x1b844554bdd83b2 0x2f860ec820897bf)))) (q (q (q (w 0xc0a5f1c6e11549 0x25ca572c30115ca 0x65404b48b99172 0x117e381845e97cb) (w 0x17725f3c03307d9 0x14325f4c5df16ea 0x32c0964beb81de 0x2b41df4bed81fe)) (q (w 0xc3c4b940338066 0x137c1064973858e 0x15ac26f8afe841b 0x24de49b851897df) (w 0x2fc612082470ba1 0xb1616287030ec9 0x21225f9c1ab0415 0xfe44cf48498dc6))) (q (q (w 0x1c1e383805c933f 0x26b61ff80f71359 0x28b60ec8a2d05e9 0x2c8a5fac10905fd) (w 0x14420d4b2380a2 0x2fe60d282da97ef 0x13c25fdc1ad05a9 0xc40e34bfd8796)) (q (w 0x6bc1e985d297ff 0x76c1ff89e09803 0x1cfc0eb86f883b7 0x301602187029807) (w 0x1f5a587c571161d 0x36c4bf47d7832a 0x222c3eb884881b7 0x19f42f747d79156)))))) (q (q (q (q (q (w 0x1f5e5ef87d69093 0x222e133826f0bdd 0xb52455c0d70259 0x2c424bfc95503fa) (w 0xf2c4714b118a56 0xf4021820891c7 0x1045e64bdf876e 0x1f1426b88b70a16)) (q (w 0x640d7820a980f 0x302e31484ec9813 0x13b2606c32d0a7d 0x1a1a529c3d114a6) (w 0x8ae310822b0e76 0x276c4f0849307a9 0x1e7c5128a3903fa 0x1a1a39dca350f2a))) (q (q (w 0x1dec2af49e18a72 0x131c29a4c0f8e92 0x157a29ac43d0876 0x187c1154c118892) (w 0x30561e884ec9827 0x305e3818a97089e 0x27ec5df861d1571 0x61c3f64c1983b2)) (q (w 0x2dda60ec8211837 0x30340d04b7786c6 0x28fc41a4c0d8cfe 0x20d43508a12983f) (w 0x280e4278a03113e 0x2a3a193c3270341 0x181c18485f50c4a 0x211442582c70d42)))) (q (q (q (w 0x18963eb895f1042 0x20944188607151d 0x27e4344830b105a 0x16f43128363121a) (w 0x1b7c1b883270d0e 0x142c1f982d10db2 0x1692193c7d709ae 0x253c30381f30cb6)) (q (w 0x1f5c36f86cb1096 0x213436d884e8c4b 0x82c12f819e905b 0x2e3c2d84a13840e) (w 0x292401880e2951f 0x163c4274c21947e 0x143c0748a029847 0x280e248858f0b22))) (q (q (w 0x27e2021c043040d 0x8940d04c2586c6 0x18345bd4c27836e 0x22445a488ae96f7) (w 0x27743674b499132 0x824111819e93bb 0x30a65098715036e 0x22c25a4cb490fd1)) (q (w 0x1b7c4184c2b8dd2 0x30be39c8a12985b 0x1a1a618c6e9109d 0x1cac6144c338d62) (w 0x30d637b86570e62 0x7645f08715040d 0x30de32b845f0e56 0x8225a4cb491161))))) (q (q (q (q (w 0x18a261cc2070e2a 0x82261dc01b0846 0xd2416d4c3d84d6 0x1f8437187e8987f) (w 0x310e371881e9883 0x1b8440f4c45901e 0x31262c2881e988f 0x1f0a29ac6070a69)) (q (w 0x62c3f04c4b8dc6 0x1b8c627c841189b 0x2372628c5511896 0x1a943124c5381da) (w 0x171c1f98821064e 0x211424983cb1076 0xc9e26b850b07fa 0xc9c312cad911b9))) (q (q (w 0x314c32b8703089e 0x3a43e28841109a 0xf4c26b850b0082 0x22dc23585490dc6) (w 0x3156371880e864f 0x314462586db064e 0xc9e26b84f109de 0x22443ee818b1881)) (q (w 0xc9c3ee4c418aa2 0x28e40fe83a498a3 0x1bb41ea863113b6 0x89411483410656) (w 0x16fc427868712ca 0x1e5c05383b70abe 0x1c0c3b087770f1e 0x113c3b5873d0e82)))) (q (q (q (w 0x104277846b0f8a 0x135c27883cb07a6 0x27544a789f88f2f 0x20d444f830f0d42) (w 0x131c21b49658fae 0x6043fc4c578c0e 0x22c262dc0ed18b3 0x22dc2a480e912ca)) (q (w 0x2b6462c4c5d8b8e 0x31443cb83fd18ba 0x22dc19384ef1882 0xc9c44884d70a16) (w 0x22ba3cbc327103e 0x218444f8c4198ae 0xf2c2e383c511de 0x22443748c4c98bb))) (q (q (w 0xc9c628879713d2 0x193c1608742864f 0x28e44fd86870352 0x18ec3ec47978b7e) (w 0x117c24486df16fa 0x1f0407786570f2e 0x1a94359830b0c56 0x243461287dd0d9e)) (q (w 0x1f143df87db06c6 0x223a3cbc5c70082 0x171c18c8195184a 0x142c45b87971252) (w 0xe7c1e583d309ae 0x314649787e28f2f 0x1f7462fc39f032a 0xc9c3cb89e90db6))))))))) (q (q (q (q (q (q (q (q (w 0x135c27884ef0a92 0x8ac60c845e864f 0x187c34380a7000e 0xc9c310844b089a) (w 0x11ac3e283d30796 0x142c02084ef09e2 0x30a2115c8b709ae 0x1cf43b587250e66)) (q (w 0x113637187dc864f 0x1ce438180ef1851 0x26da396c44f0e5a 0x31861b189b79202) (w 0x1f443df85491362 0x13bc22687c30fba 0x314c314444d89ae 0x344187892298a7))) (q (q (w 0x1a1c1788c3881a3 0x195c230872b1247 0x34441080ef0e06 0x135c29c85510fc2) (w 0x108c1fc872d101e 0x11ac4268c5307ea 0x1ce4614472d8082 0x17062e084610e4a)) (q (w 0x1f14371872d1081 0x1cb626b850b116e 0x1a2436f8ac71095 0x73c18782c7060a) (w 0x314e31288208e73 0x2104421884d0e72 0x81c37180e9101e 0x1524396801b0046)))) (q (q (q (w 0x18a2396c6db116e 0x11ac3e2804118b6 0x14e41934c5b9122 0x30d405385c10d0e) (w 0x1cac29c8922864f 0x1c0c32b844f08c2 0x108c1fc832701de 0x1f1426b8c5b07ea)) (q (w 0x2d22193c04108d6 0xdd40b445c18aa2 0x157c07c808b115a 0x240c3bb87190e26) (w 0x1f1439e876b089e 0x17a461784608117 0x4c40b445e9840e 0x1c042af80f906ea))) (q (q (w 0x1cc439b87710dfe 0x22c24a83fd1426 0x81c12f80410b82 0x82c14c8291052e) (w 0x21b44778c408117 0x7644488299113e 0x81c427881f0116 0xf3400d80230416)) (q (w 0xf1445b83270006 0x135c28583f308d6 0x8c103408b8e5a 0x30ec1fc81d90c52) (w 0xf341fa8ab88533 0x1cb4618808a864f 0x113426b84ef09e2 0xd8c480408b8456))))) (q (q (q (q (w 0x2214447888d0b83 0x152436f8929032a 0x1a2448646ff873e 0x20d416383051162) (w 0x2242380c81f0632 0x654448471998b2 0x1fa237fc6ff0e5b 0x1bfc36d839f125e)) (q (w 0x113404586ff13d2 0x22e11584d709de 0x211a115c6e31151 0x2224115844d832a) (w 0x2082045c08b0faa 0x8ae42687e101a2 0x1bfe1fe81d51205 0x3463f480d11069))) (q (q (w 0x1f9a3b8c3250d0d 0x6243f447778312 0x1b843ee85570fcf 0x135c277808b14d2) (w 0x1b7c480888c8117 0x8ae11587c29247 0x275a4f4c7e70fb9 0xe4c11b49d78fae)) (q (w 0x30be3eb8303071e 0x1b3c526862b14e5 0x15442ad8ab8949b 0xc3c6294a738182) (w 0x30d637188410f86 0x82a530c01914c1 0x2112620c019003e 0xc1c53986a107fa)))) (q (q (q (w 0x2dc3e288210456 0x18943eb86b7108e 0x10404580a101d2 0x30d445b84d70a16) (w 0x1b8c4ec87c31082 0x30d606887dc8c4b 0x26402e4c5392ee 0x67c4b8820900bb)) (q (w 0xff40b4837b06ea 0x29cc245849507ea 0x1c38487311826 0x52c47986f70cae) (w 0x1f1462980c1029e 0x135c28580410142 0x187c343414b916e 0xff4230461f8c42))) (q (q (w 0x1a1c539873f0352 0xbcc358861f040a 0xe941b9837705de 0x15742a8815109ae) (w 0x30432b86f90e06 0x1f720a8c0410142 0x52c56c86218e32 0x52e0458625109e)) (q (w 0xd8c6308a4d0fa1 0x189418c89aa8c4b 0x1ac626b862586c6 0x1ac44d886db0eed) (w 0x22c2758549016e 0x1892358c2d10296 0x135c2758549016e 0x223c0ca87da8c4b)))))) (q (q (q (q (q (w 0x52c358855d0c4a 0x2e7a312c2d10116 0x23b45a3812d0e72 0x69442283f91076) (w 0xb1c18382e70d42 0x1ac63eb8821061e 0x4b44e880650f0d 0x1c1441d88ed168e)) (q (w 0xd6c422814507f2 0x158c172868d0d42 0x1ac418782c7060e 0x58437188411042) (w 0x142c02080e911e6 0x5863eb81470f8a 0x1aac36c86df0ca1 0x237442043078892))) (q (q (w 0x312c0b08ad90ca3 0x1f142858041179a 0x28431284ed0042 0xb4404580b7116e) (w 0x27620b0c6e309ae 0x5860b086258dc6 0x28fc3e081951051 0xa36146873e8d57)) (q (w 0x1f3c358c1870f71 0x5843558ad90e0b 0x2354168808b016e 0x22c05b86ab15b2) (w 0x105a384c16105a2 0x1c2439cc9b1032a 0xd1c16d416182c2 0x58462a4709834e)))) (q (q (q (w 0x69c11e82da9363 0x284c0d289f493b3 0x266421183f90c6a 0x26661e284d71076) (w 0x294402a823f0415 0x10e442281ad0ed2 0x14cc2638c5703c6 0x1b7c4258999083e)) (q (w 0x152435b83f30dc6 0x13bc278846b078a 0x1cc438187950eba 0x135c28580410dee) (w 0x1b8c4234999916e 0x26663e28998949b 0xcf437189dd1085 0xafc16c82d7035a))) (q (q (w 0x135c27785491332 0x8a41c183069333 0x18a414c819d064e 0x1c0c0d681a70f3e) (w 0x10415d80ef11fa 0x13c423588b70a16 0x2102183c4d709de 0x1f1418389990dc6)) (q (w 0xcf44ee4999949a 0xf4c37182db1086 0x13c42a489990356 0x17fa4ccc4d709de) (w 0x30c62749dd8cb6 0x312c4d889990dc6 0x26c649487be9333 0x14cc263860d086d))))) (q (q (q (q (w 0xe7c0b089b0949b 0x91c31841619332 0x91e0d6876905b6 0xc9c1b385510f6d) (w 0x91c3e881e31202 0x1d743ca86df0fb2 0x142c02087c50e06 0x15243ea86b7116e)) (q (w 0x135c27784f108d6 0x1ac607686b094a3 0xb6c3e8833d136d 0x1ac452881ab07a6) (w 0x13bc2a484f1116e 0x6ac18346b189ae 0x63c3db430791fa 0x1ac635880c3136f))) (q (q (w 0xe2c36c82651879 0x69c34382bd0e7e 0xc9c50984610a72 0x91c3148c3b07f2) (w 0x13bc278846b0dbe 0x1cc438187950df2 0x135c28580410dee 0x1043e288f3116e)) (q (w 0x294645b84d70a16 0x284a5cfc313185d 0x1c1a61ec42307f2 0x313e1058c4b8132) (w 0x5844cc81950d61 0xb6415f8a508d63 0x135c27881ad07a6 0x248e19e892298a7)))) (q (q (q (w 0x6ac52882bf05ae 0x221426b84ef0a92 0x294635b888918a6 0x2214528892305b5) (w 0x152444486b718a6 0x1f1418384d709de 0x30c62843079112 0x58435887cf060e)) (q (w 0xd4a0b0c999073e 0x1ce431243078aa2 0x8ac407416182c2 0x1efc51f87c08457) (w 0x1bfc3998a128d63 0x1d6239cc2070e7e 0x582491c8b51166 0x18d445741618dc2))) (q (q (w 0x26661e2889913ea 0xa3c104826b0cd1 0x29444cc88b094a3 0x1a1c31982bd0e86) (w 0x10843b385390a9e 0x30ec31483f9064e 0x135c0d281ad034e 0x1e5432b846b0a92)) (q (w 0x5340b449998e06 0x1d0c1a9826904ce 0x2fc4376866712b6 0x1aec3148769048e) (w 0xb6c61e8683057a 0x1d3c398899905b2 0x1be437b86570f2a 0x11ac3e288f30e06))))))) (q (q (q (q (q (q (w 0x142c02084ef09e2 0x1f720a6c8b709ae 0x2666427874f8e5a 0x22c444c890112a6) (w 0xb5c0d6833d0d76 0x31462a482bf05b2 0x1bf439c874d060d 0x1aec4ec825f0746)) (q (w 0xb6c103820b057a 0x5340d5801b05b2 0x3144020846b0f8a 0x135c27784f10a16) (w 0x1d9a0a6c8a9116e 0xc1e1fa83f90e96 0xfd4183874b1865 0x5840a6808a8d77))) (q (q (w 0x22645638952829b 0x62c3f2474d9162 0x1fa23f2c8850fa2 0x30c3ee88910316) (w 0x100410186689867 0x11c423382290856 0x14e4378855f0ede 0xfe45e486870d72)) (q (w 0x1dfc06184d707ea 0xb4c27587ab0f3e 0x8a6396884e8407 0x1ae614a828f0e7d) (w 0x153e2ac854f0ed5 0x1792146c2930519 0x1cfa149c6350c1a 0x1abc378863314a2)))) (q (q (q (w 0xf1c3b586870d4e 0xfd421184211792 0x156616981a709ae 0x532500ca011081) (w 0x81a528c1611866 0x1cfc146825f0e0e 0x284a619c7c50df2 0x52c40f4c518e0e)) (q (w 0x58c0aa414b82c2 0xd2c1218163874a 0x2462629c1b70e2a 0x5941d2834b0682) (w 0x82c10287070132 0x4c40aa41658f8a 0x117c0b283a312e2 0x18a4221846508de))) (q (q (w 0x1cac6098c53187a 0x1bdc32b80070e62 0x13b40108bcd11e6 0xe7c52887c50296) (w 0x142c020814d0142 0x1cfa0b2c8b709ae 0x8221bac37506f6 0x5a404382690e0e)) (q (w 0xe941a081490e7e 0x21e3e286f906ea 0x25c414b813114e1 0x25841e880870746) (w 0x1c34609814b09da 0x23cc37c8657000e 0x1f1400f81a9179a 0x534050839f14a2))))) (q (q (q (q (w 0x22dc26b850b0082 0x29440a5434182ca 0x1e40b14375873e 0x82c04387070696) (w 0x3142043c0a10f8a 0x1cc404382970e76 0x2f3447987030dee 0x13b44b0802107a2)) (q (w 0x5941a08a2b06ea 0x22dc050850b0082 0x1f1426b86e90dda 0x21e528814d02c2) (w 0x212c4218a4d1075 0x1af20a6c8410f86 0x315a0b1c6a9068a 0x212c41d884511da))) (q (q (w 0x26620b2c8410f86 0x3042043c08702c2 0x9a40b443418886 0x9840b4426984ce) (w 0x98e134820504c6 0xd163e28c4b0411 0x276c137827102d1 0x1124099845f1232)) (q (w 0x9c63e286f90e7e 0x27821a5c6af0d0d 0x6b423583270ece 0x187c47e84ef09e2) (w 0xdd61fc84d70576 0x119c4aa81ff0855 0x14e43b7855f06e6 0x135c0d68bc90d0e)))) (q (q (q (w 0xdee275877f0576 0xcfc10281d10e7d 0xaec16a83a3068e 0x74447c8272867f) (w 0x1abc3dd897106ee 0x13b434383c7064e 0x100c1ba837b1792 0x135c30f83f507f2)) (q (w 0x964381879f0cae 0xd1e0d381ad0576 0x13bc278846b0c51 0x100e0ec894c86f7) (w 0x117c22183411815 0x69c1a3837b0806 0x1bb412c833f035a 0x135c15d861f0dd2))) (q (q (w 0xcfe381877f0df2 0x1dba101c1ad0405 0x22c21a3c539064a 0xd1c3438bc9042e) (w 0x13ac2a7820305aa 0x135c15d861f0f8a 0xc9439f420387ea 0xb5434381d1047a)) (q (w 0x15643b382070416 0x80c27689610846 0xaec30f83f906ea 0x1e5432b86f909ae) (w 0x1f1419f87030f56 0x23f40d6837a8407 0x1edc0bc87b8842f 0x1b142f1417991aa)))))) (q (q (q (q (q (w 0x3d40bc884e86eb 0x80c10b80c3067e 0x135c3e280ef01ee 0x3140d588fc82f3) (w 0x85e136808c8407 0x5e2136c7c5189d 0x170c1ba41798406 0x22c44a9889f137a)) (q (w 0x1a1c352874d1132 0x82433482f10de2 0x13b41e284230842 0x89c122840114e6) (w 0x6940db87150446 0x1c0c3d5879f09ae 0x195c3b383f50e56 0xcfe1fc80f701de))) (q (q (w 0xbc4276861f14e5 0xdd610582050846 0xbc40aa853d0d0d 0x108c1e3820700f6) (w 0xe8c14b814b09da 0x1c8438680f5073e 0xfe432b87670df2 0x301c1fa833f06ea)) (q (w 0x142c0b081790116 0x21c45b80ef01ee 0x222203dc4d70f8a 0x113a1bdc7d5089a) (w 0xb041e386870d5e 0xdec539873f09da 0x1be403d86f1051e 0x195c3b387030f56)))) (q (q (q (w 0xfd419f837507f2 0x5840bc808b180e 0x22dc07780f70a16 0x1ee26b87c5010e) (w 0x1ec14882950de1 0x22c603833f06ea 0x1c0c3d5816102f2 0x22dc07787c501ee)) (q (w 0x135c043850b07ea 0x1a1c3538bd080f7 0x108c61c82f10c3e 0x1d9c03d855d09da) (w 0x5840bc808b180e 0x1f1407786570e56 0x142c1fc88b701ee 0x29ca03dc4d7010e))) (q (q (w 0x1ec1e589610c36 0x3dc07787c507ea 0x142c0bc808b180e 0x21c0b088b709ae) (w 0x19a40a886f080f7 0x124c314863309da 0x76422f8b8f0886 0x1d9426b81b7040a)) (q (w 0x1cac38187ab0f2a 0xcfe07b80ef0cae 0x13b431484450271 0x1c8407a84d702a2) (w 0x1f1407b80ef0df2 0x18a423283448273 0x23453981d909da 0x135c28580f508be))))) (q (q (q (q (w 0x3bc37c8711180e 0xdd63e288b701ee 0xdd424584930cd1 0x91412181390de2) (w 0x3dc38187ab0482 0x89c111822501de 0x135c2858c07067e 0x1a1a09cc7c5116e)) (q (w 0x117c3b384490ede 0x4e410281d905e2 0x135c285833f044a 0x3bc32b8703180e) (w 0x4e645b80f70f8a 0x89614b829b0de1 0x5e40a5c39f0295 0x21c45b84d70a16))) (q (q (w 0x18a4276899902c2 0x8943838c370886 0x142c0bc808b0272 0x1c0c3d5816109ae) (w 0x22dc07b87c501de 0x212209cc07b010e 0x90411186bd07aa 0x1c1c1468205036e)) (q (w 0x117c61b816303b2 0x18a4221844708da 0x4e4372855d09da 0x142c0bc808b180e) (w 0x1e7c37c816109ae 0x3bc32b872b0e06 0x21c45b80f70f8a 0x5241d2413980f6)))) (q (q (q (w 0x100c33f82ef0a7e 0x1cfc160834a836f 0x113c0db86f10c9a 0x187452981a914e6) (w 0x7644fd85bf040a 0x1c0c3d586f908be 0x9cc39f41b78f8a 0x88e16082ef05e2)) (q (w 0x27c43ed817d0f65 0xfcc62e87dc82fb 0x224426b850b07fa 0x1ec09c81b7044f) (w 0x13b437680ef01ee 0x5e40458c0702a2 0x1f140b088b70a16 0x207a0a8c4d7010e))) (q (q (w 0x213c352817d121a 0x172427686870a92 0x135c383820b0b9a 0x262121c8b70f8a) (w 0x1e5c4274099829e 0x22dc26b850b02f2 0x1df20a7c161010e 0x16dc2b1856f0872)) (q (w 0x1f3a122c7d70b72 0x53c122829b91b6 0x17341058055119e 0x90c04c84ed078a) (w 0x1bc4334862d0446 0x122c249849502a2 0xbb40db84890896 0x22c60383f301ea)))))))) (q (q (q (q (q (q (q (w 0x58426b850b02f2 0x3dc38187ab0df2 0x21c45b80ef0f8a 0x27ea04cc13900f6) (w 0x1c0c3cf845f07aa 0x7f411385d482a3 0x28944b882c105ea 0xa2c0a884430896)) (q (w 0x135c28586ed0742 0x4e403d87950cae 0x1f1407b87030132 0x58404388b701de) (w 0x7f61958686836f 0x23545be422385ea 0x5f42b1856f141a 0x21c45b80f505da))) (q (q (w 0x3d414d837b029e 0x207a0a7c087116e 0x152442781a5149e 0x5f40a784ed0baa) (w 0x199c4fd845f0912 0x8940db86f10cca 0x22c05b82ed0132 0x58426b850b02f2)) (q (w 0x1f1407b87030f56 0x1ec04388b701de 0x2a1435e40998272 0x306410286a70b9a) (w 0x53e285845f03b2 0x17340e881630e7d 0x58e10582090352 0x1f243e985350fb1)))) (q (q (q (w 0x5940b1805511aa 0x13a40a7844b07fa 0x142c1f980f50a0e 0x22dc07b80ef0df2) (w 0x13b41e285fd0f8a 0x53e26b8c070aba 0x58e22f8a3502a1 0x5940bec8d50fb9)) (q (w 0xf140a7816307fa 0x1ba4372855d09da 0x3d403d81390132 0x5e40458c0707e6) (w 0x3bc0b084d70a16 0x1f1404388b701ee 0xbd4194815480f7 0x1c1c14682c10642))) (q (q (w 0x11bc22f8c3703b2 0x1be427586290886 0x52c27640998f8a 0x5e4045807b0042) (w 0x21c0b088b70a16 0x5843ee822909ae 0x21e0be884e80f7 0xafc35d877105ad)) (q (w 0x13c426b8307064e 0x152c2a98a97132e 0x16c209cc3f509ae 0x4e4276814b8842) (w 0x142c02087c51152 0x4e637384d7116e 0x53e3148c3b17e5 0x187c34389230ecd))))) (q (q (q (q (w 0x69c3a88353064a 0xb5c16c875d0eb6 0x58e00182bf03c6 0xaf412f88a90e71) (w 0x80c4ec82d9040e 0x18a461d814f0356 0x1f1427586ef02c6 0x135c285804112ba)) (q (w 0x154c2a58139116e 0x814131819e829f 0x4de15e82d3026e 0x1dbc197832b02d1) (w 0x23cc09b81638d0e 0x1bdc39886f90e42 0x226209bc7c50142 0x1a1c35288b1176a))) (q (q (w 0x12543b381370576 0x28432b8549116a 0x4de3e2850b0082 0xaf4169828d18a1) (w 0x1f1437b87310df2 0x195c3b388f302c6 0x25fa0b1c7c50142 0x1a1c3b783470656)) (q (w 0x4dc3b381630576 0x22a454b88b5092a 0x28406289970cae 0x1f142a5814f09e2) (w 0x135c285804112ba 0x212a09bc139116e 0x16c20a7c83b0526 0x3140b1c62908ca)))) (q (q (q (w 0x4dc27784ed0142 0x135c28580410f8a 0x58403d8139116e 0x1ea09bc07b0dce) (w 0x26ac3bb41398dde 0x213c51e87dd0632 0x22c27584d7103e 0x155c2aa8139026e)) (q (w 0x142a09cc16100f6 0x4e426b84ed0296 0x1f140b1414b80f6 0x142c01080410296) (w 0x135c45b80a109da 0x4e409b808b00f6 0x4e660f881e826f 0x5840a5c9e9109d))) (q (q (w 0x135c03d86ef12ba 0xcc4377835482c7 0x67c07a82f3014a 0x1e5438f872f0ea2) (w 0x104512898d0f1e 0x16fc375823f04be 0x1d1c10386830cfa 0x6400f8c091802)) (q (w 0x152c2a98557180e 0x58c045813700f6 0x29626b850b116e 0x9c403c8bf102a9) (w 0x303409986870d5e 0x2e3c22784b70b7e 0x23cc60985b10916 0x1dd43b280070cae)))))) (q (q (q (q (q (w 0x1e63e280410e06 0x1f5c4078a471099 0x5a618c82ea8267 0x1043818765151d) (w 0x258427683d30f8a 0x22c050850b014a 0x135c03d813702c6 0xc6451d4179916e)) (q (w 0xae409987dd103e 0x81412e82f5034a 0x27ec0ec815104de 0x1e40bc88b50e76) (w 0x1bbc4b080b702c2 0x1c0c60383d100f6 0x4dc05284ed07a6 0x1f1426b850b0082))) (q (q (w 0x58c04588b70142 0x1ec373807b0dd6 0x1ee09c88b080f3 0x240419e8bf913e9) (w 0x2264457808b8c6a 0x13c42a483c51162 0xc9a052c4d709de 0x2242099c3c707f6)) (q (w 0x1f743f4818b0dde 0x4e605281378186 0x1e4c2c187790681 0x292c3188a1d0692) (w 0x1da429d870905b6 0x5460d684d709de 0x10a0b0c1810fbd 0xec1034043807a)))) (q (q (q (w 0x10e021850f007e 0x22442c18581182e 0x2f43ee87e90316 0x28ac0a880c3018a) (w 0x1f1426b8139035a 0x62c0b0413980f2 0x5440bb87e282a3 0x5860bd87b882a3)) (q (w 0x58e0a887cf0f6e 0x305209cc6e30271 0x210a0bbc44f1496 0x22c3e88885032a) (w 0x5f6061814a82f3 0x235442540a5814a 0xf1446781790fb2 0x5e627784f10a92))) (q (q (w 0x164c0bc80c302c5 0x29626b80a50b0a 0xafc12386f90f21 0x13c416c8a4b07a6) (w 0x5f40b1c1ad09de 0x4e405281ad0086 0x5e626b87c500f2 0x5e42c5858f02ed)) (q (w 0x28ac0218163132e 0x135c09c80a5035a 0x1bb4052c0790f8a 0x58e0ca87dc8273) (w 0x4e405286eb1331 0x5de02c84288273 0x5e60d3834d05b5 0x29605286df0271))))) (q (q (q (q (w 0x117a09cc2bf0e05 0x10ca0bec2f903b2 0xbe417b81d90daa 0x5f6284817c833f) (w 0x52a0a7c14f1085 0x135c4c586db0dd2 0x3e428740a5814a 0x113c38d84910b22)) (q (w 0x1f1426b8997000e 0x109a05ec0bd018a 0x17ca0dbc3fb00b2 0x108c614420383b2) (w 0x29c112c50f177a 0x1c02113c1e30e06 0x8a642787dd1282 0x1d243bd81530abd))) (q (q (w 0xcb419185af0f8a 0x89c001801d0342 0x113c39587370eae 0x14ec3e2874b0e7a) (w 0x135c27784f108d6 0x6c39a8a128343 0x3e4479871b0046 0x164428785ed014e)) (q (w 0x1f140d08491092e 0x68626b84f10d06 0x5da113c72b184d 0x1d2c0f18491091a) (w 0x402182270eb6 0x14ec23581a1000a 0x1f1426b84ef09e2 0x1fd20bbc0a500f2)))) (q (q (q (w 0x1b1c2c989d70202 0x240431a88a906d2 0x1b7c45441a1861e 0x13bc2a481a11142) (w 0x1f54452882f09ae 0x29403c88191126 0x3b4054417782ee 0x22b452b40a9825e)) (q (w 0x82c0ea829112e2 0x6c00e8a13040e 0x165405487030046 0x113c60787370f02) (w 0x4be235874b0e82 0x1f7441a830f13ad 0x254c113ca63158e 0x89e11388ae8487))) (q (q (w 0x22c407482431131 0x4bc248850f103e 0x260a097c5490f8a 0x27d40d289d7187a) (w 0xf1431a8a63158e 0x1b8c0974243861e 0x14ec0bb861f014a 0x135c27784f100f2)) (q (w 0x78c3ad872a825f 0xec01f84291872 0x4248848d0a1e 0x30e401f850e8077) (w 0x1d6439583fb00b2 0xee000803b0e96 0x6c10381cf0451 0x2a438180170046))))))) (q (q (q (q (q (q (w 0xc0a0f1c7c50b2a 0x4041898bc50d12 0x1fac40786c7072a 0x8a63df880d103a) (w 0x1f0c42182431095 0x90c46a8c208487 0x20c42e088208487 0x1b7c11482431056)) (q (w 0x13a43818759013e 0x164c0a3874b0e6e 0x303c3a0878103c6 0x187c235803b089e) (w 0x14ec27785490f8a 0x243204fc4d709e2 0x53411486870d4a 0x143c1f986df0bd2))) (q (q (w 0x8c1e6801b01f2 0x1c5c1e2809f0006 0x1d043c081e30b26 0x11ac01d844f181e) (w 0x13bc2a487c50c3e 0x233c26b84f10a76 0x303c3c081e30b26 0x4bc2a48741089e)) (q (w 0x14ec277846b0076 0x2940bb861f09e2 0x27e26b87c500f2 0x17cc3ee81cf0e01) (w 0x207c0748a031846 0x124424b858f0a1e 0x11ac01d812f013e 0x13bc278853b0a92)))) (q (q (q (w 0x1e43e284d70c3e 0x13ba04fc177014a 0x27c26b80f98b5e 0xffc5ef409f80f2) (w 0x6dc07987150a1e 0x2ec0608a730086 0x1d04607872b0ebe 0x4be27584d70e96)) (q (w 0x224c41781a11141 0x2d242ad812f0faa 0x164429b85490f8a 0x89a097c81f0dda) (w 0x1f7441a87f90202 0x207c09786ed1132 0xec55c412f8a92 0x235a0a6c58d0b22))) (q (q (w 0x22bc0bbc86d11de 0x5341e387dd1122 0x1f1426b8b490176 0x6862bf88a90042) (w 0x28439587370449 0x53442f803b0eb2 0x78e2c685910042 0x293450884a30ce1)) (q (w 0x158c31a860d098e 0x226444888af10da 0x78c23183c70fba 0x1f1426b88a90342) (w 0x207c37683c51162 0x135c458812f09da 0x1aac427412f8c42 0x22c409781a1903e))))) (q (q (q (q (w 0x694021412f816e 0x89634885dc83c7 0x4ba113c0bb14e5 0x19443e142298dc6) (w 0x2dc4d886ab0487 0x91e55e8042848b 0x4bc2c982290489 0x223c0c087f68453)) (q (w 0x4bc2c982290fb6 0x4be04f80a500f2 0x2082114ca3f109d 0x8a43e087ed02fe) (w 0x161c05b8c490dde 0x4bc2c288b10b0a 0x27e0528079013e 0x764161832717b1))) (q (q (w 0x164432988390a1e 0x2a2097c4d701ea 0x1a1a054c14d0586 0x310c493414d8daa) (w 0x91640982298f7e 0xc1e68299076d 0x303c3a080a90ebe 0x164428788a90076)) (q (w 0x11ac29d80f50b26 0xe26b84ef09e2 0x18d4054c6010bb9 0x226444f88af0b86) (w 0x124424b82030dda 0x3bc4fe425f964e 0xf14371825e84c7 0xb0c0a6826284bf)))) (q (q (q (w 0x210c31a884a829b 0x143a138c90d0d8e 0x6c10383b705e2 0x1a1c3818023079a) (w 0x163c26b8767029a 0x8c00d82068517 0x9c2148cbbf0e06 0x8c00d820b052a)) (q (w 0x1a94356870309a6 0x7643b3828b029a 0x113c3af829103a2 0x135c01d874b0e82) (w 0x1fd2149c58f0f8a 0x1f5414dc8890302 0x97c3108293057b 0x11ac2a4853b048a))) (q (q (w 0xc26b84ef09e2 0x8f40a942458f8a 0x8c00d801d0416 0x1ab429e870309a6) (w 0x7643b3828b029a 0x1d7c391829103a2 0x1d2c3a08749089e 0xec458858f181e)) (q (w 0x11ac0018245114a 0x135c27784f10a76 0x4cc22f40038f8a 0x64215401b8042) (w 0x13b41138b48803b 0x1bb440f88a90036 0x194c13181d703b2 0x3d428787c506f2)))))) (q (q (q (q (w 0x654427403b89ae 0xc01d899882a7 0xee2c685910b26 0x75c122c03d1871) (w 0x75c122850e84bf 0x91639386f701ee 0xeda145c643038d 0xec3104293878e)) (q (w 0xafe03c80a5013e 0x170c05442c38dc6 0x205c40e881b0153 0x1f5c11b42d3902a) (w 0x2163eb8084846f 0xe62177c7d70721 0x1f5c1b642f38fae 0xc8e3eb89ec8643))) (q (q (w 0x32193c7d7129d 0x1f5c128400d8fae 0x463eb801084a3 0x2a82009c7d70025) (w 0x1f5c53743298fae 0xcb63eb8a768657 0x23da197c7d71705 0x1f5c5bf433f8fae)) (q (w 0xd1e3eb8a9e8683 0x29d21a5c7d712d9 0x8ec14e43538fae 0xb043948a2f051a) (w 0x2e34021825f17be 0x9143af801b0266 0x1d2a1aac02109ae 0x5343b387630526)))) (q (w 0x135c15e8355000a 0x14242c7858b0f8a 0xb0439486b88527 0x1d7c5c6825f17be) (w 0x91400d813306d3 0xa4a1b6c02109ae 0xc01d89990dbe 0x527)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,20605062413339763938176569416853299220),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,1008886589873487968),(13,1182078345683406502083690742530483288358928390),(14,360328106927628293),(21,7969880750134456926341),(25,896324638145159302),(29,20605062413339763938176569416853299231),(33,391858250309730311),(35,65289927187904617560219783),(39,9076798002144061571207),(46,5354754227532762356317451918032900),(60,756656420283916329),(61,7121109814474292248628),(65,1067465272343003277),(66,4422080338314117699579800034803847),(67,69275675525150),(68,17614177678839714107991178324350255121),(69,76473450452714097404715028),(71,9335137989218249908424),(75,8265100717857529208985),(76,649852945975998589972577936236794425991811275880671526916),(79,50779459666752502504013865),(82,756652571858739241),(84,1085497268072390852),(88,215421516141055859897210675204),(94,17614197995917986568899581996653780998),(99,19949194611137382822494212),(104,9334867736950682861596),(109,8449599696438547423365),(114,954862087519273109),(115,123160269340830),(124,436901396362182676),(140,963857191877664901),(141,7121267464103569645718),(151,9683507755230271207883646823065028551208243290118),(153,2150158273491421285300415744196626),(154,9261373529272213880982),(155,567500286655373333),(156,15089733919010300411908),(165,8456241180),(166,38387010762492722228420627),(167,626456904327851912151236673600),(168,84119082221596),(169,123705326813248),(171,102265185853589),(176,123705595461662),(177,15101075582),(178,490283500006225889233883168832),(180,7121289988698641997972),(181,990909030103941189),(187,596755109204251860158613553224),(188,238715522013962260),(190,1059403828155326554010059437311517514371481604),(206,1416241616446957777358985134688689933623803908),(207,8275537585286510760625446454632470),(208,76470018894377447229669428),(209,216060880781411),(217,454892702778163205),(218,10773348923201055662084),(219,391853304319385607),(237,463926292795170823),(240,88859848212345678522023942),(241,743141772775202823),(248,7010591510958125006983),(254,441397847687389234),(257,495452588557656105),(262,1139534415213011140),(265,1139536064345972893),(267,9961593115210722435078),(273,3615931166055800913958),(274,1130533264413204676),(275,262471398990104467994314973190),(276,15100969012),(277,7084108205846258155548),(278,1806001728584532012),(282,67103352950436192794558599),(283,12483674284),(289,105559559241758),(290,65300353749320709673618128591149744132),(291,455616644918064973952743448583),(296,1139531664621707438),(300,382841706011574301),(303,722987208707837831306771750916),(305,47832917008403),(308,423364206113579034),(310,13293740410195258238602796942019837956),(312,76473782453553581416808512),(325,76473302878739515617616004),(326,14610298719827592028177),(328,1012661248817965633038679588870),(329,11327775163448522109227919757045548821921321615401),(332,140212952286131782259967586644992033177606),(333,84119820959774),(334,277330607695589446404865884176),(345,869292043318198288),(350,7181434910),(351,415985938938448576210212134953),(353,415985333590077034011120115753),(354,212949263467218831024366600196),(356,15033409632),(361,59244006547491298290204724),(375,106115691282591),(377,74355727132377067642077332),(383,855785096552431766),(387,2150183035919168982243682177048642),(400,139100905914525),(401,139101174472878),(403,139100905971886),(404,8412697195593711812805),(405,132504104681649),(406,8043748802220925706372),(407,1139548159443722414),(415,106115355779241),(416,1013429776953188487),(418,13293740410195258312389773236858044420),(419,981897982156251301),(421,1040433780048076967),(425,76473819184913245789298838),(426,377482864333606050731276487983804197140076208552158083300385230069778),(431,999917878961578119),(436,2403037574400028968074884412021271025879452638282615152644),(438,5675149823233483444237856043423438831780565513443676094898194),(445,7181434944),(447,100059920719903),(454,96114251792847536963043358),(459,60480052568134),(461,131954281275456),(475,12027736546106405347334),(477,18777495625973433720823837405930176548),(478,108311694327940),(479,109411205955716),(480,116008275722372),(481,124804368744580),(490,13503584177088541343790),(498,16913268832),(501,1026937276964864197),(502,954875284611965060),(503,1026932878649892996),(504,1026937276964839556),(523,138553498525792),(524,963883583378350217),(525,1035941177416278150),(526,1035945575865442438),(551,15053020595190753755202),(553,112709740839044),(555,113809252466820),(557,8523409192380991725769),(558,120406322233476),(559,252563344724350999821138575364),(560,224307217989731),(564,55531042119757),(576,76473671809121789301661864),(583,56631426162767),(617,2576128491667288936085707345477676),(634,16913399905),(651,999917878962077846),(654,1013428127551529110),(670,1270082716897075218),(708,117658348167263),(722,1071984270166769830),(724,1031423831812808851),(730,9076811512392852226198),(738,15436906723),(748,576945348160505239364827390100),(749,1139536614101786781),(764,8412688192242479177875),(779,70428415521770479946375336),(783,7181320242),(785,8006742713086497833113),(786,16913006719),(787,8560262142083443769477),(788,247610980104290664207699984388),(791,9334921796642577686697),(802,1080994217999302828),(803,125359158239381),(804,138554572243041),(808,864775247537635358),(809,391848905400434719),(810,69521019982603231002017926),(811,1823994134176776196),(816,131407076245678),(853,9334921795540850835510),(856,9334921779597931888692),(861,11510708184479510129546303910325294441523952697394),(878,65591346986069033110282393),(889,1751936540138848260),(890,9224227824150620070042),(892,1787965337157812228),(893,869298094524981415),(894,1751958533056086060),(895,144296839210555928168030771995941166981159),(897,1842008532686258180),(898,106113073414174),(899,21763099804354644795244548),(901,3252489),(905,3350799),(906,10773348927599706152964),(908,84121096028190),(910,139104060145843),(916,3252517),(918,106113140768864),(921,3252519),(926,14352044320389790793794),(927,1783483730447679532),(929,1819512527466643500),(930,1842030525603495980),(933,14942340130748496445506),(935,12953043040),(936,3350845),(937,3350847),(938,1026900988382969956),(944,3252551),(945,3318087),(947,222108194734179),(948,486444288650321940),(949,14610298737421724516418),(950,486444289657053225),(951,15053110685878018850874),(952,441397847553171506),(962,981901280825409620),(963,864771401797632064),(964,1134987379439861884),(965,80273342496894),(966,1080944183911415920),(973,963850593599782998),(976,819735405523927094),(977,1035908187637710950),(978,83572682702980),(979,454900949786730537),(980,2150098844208105591415721020260358),(994,67),(995,8892362091552025682056),(1010,125351037239324),(1011,106113140768796),(1016,16912449633),(1021,9335097462319832539309),(1022,9076883578782177681577),(1023,824258248953766021),(1024,833250047998459944),(1025,101709120978984),(1041,68915560935102388437680265),(1046,16913006656),(1051,74357719601440902302261449),(1052,391848905400533023),(1064,8560329705973257527462),(1065,8560329705973257527465),(1066,9335178533160573698252),(1068,572004985123282975),(1069,72846082639502610793832584),(1070,2048766033420227578026672261546020),(1071,122407650373614628820762655),(1072,1026930674659663941),(1074,7859141737249454235781),(1075,977365238222078024),(1081,549710667369995835210221011076),(1086,981902380337037398),(1093,56631426015279),(1098,1026940575633997924),(1105,131956428759136),(1107,9335178533160036696237),(1109,65289853400911829846261893),(1113,463922444504809545),(1115,51682885672982),(1116,4624916815565338378304592417194137),(1117,1071984270166614182),(1118,837756402579759253),(1119,51682885394454),(1120,9335115471769868869780),(1121,34088551882774),(1122,391847256133115935),(1123,7969952822025367224453),(1124,7969952822025367494789),(1125,139104798736604),(1126,1135030814108516382),(1127,1134975282261262366),(1128,689132665060360244),(1129,8302025742199402438809),(1130,106113140523038),(1132,51682885673030),(1134,1013415479542808606),(1135,84119082500126),(1136,7933050317332106633369),(1137,454910297179234340),(1138,8707894651363880632489),(1139,8523368657784919367830),(1140,9076811512392851906713),(1141,8302007727800893153481),(1143,977365240235425864),(1144,1013428127148531847),(1146,1112492474403037332),(1148,30239925592079),(1149,7969952819276588228756),(1150,30240126828564),(1151,1139548157295566941),(1152,1139543212245614780),(1153,262470492037476332793191841836),(1154,7932928714643804070023),(1155,959370087072440467),(1156,8892199942722308997289),(1157,968384434159108228),(1158,1139548159443738805),(1159,990910129817165977),(1160,70125040170545079710187655),(1161,7010591510957722353799),(1162,16912449601),(1163,9335137996364538290321),(1165,9335025395928627650708),(1166,574473094970082798742581878982),(1167,1139543211641512124),(1168,1139543210634780829),(1170,7010591510958125162646),(1172,810732052009189428),(1173,963854439339966528),(1174,72846340790327503502999688),(1175,86321931223104),(1176,139102986403949),(1177,8302007728899599098006),(1178,9335137999664684245200),(1179,609133602681357522099328303254),(1180,1139534415481462938),(1181,9335065933273479381197),(1182,46733808001044),(1183,131407076188334),(1184,689133764974985270),(1185,9335137996364538290345),(1186,72845197092194933510815880),(1187,8560320698775009566884),(1188,45633759518740),(1189,262468981064678267941168398340),(1192,32989040255012),(1193,1966145),(1194,34088551882790),(1195,59380406575172),(1196,16913006689),(1197,454892702644117542),(1198,436895898602479645),(1199,8412616123095850721344),(1200,454914145604223049),(1201,414377898519330836),(1202,42041460300835924439139583161654886454),(1203,1085498367650693201),(1204,8412616117598292582454),(1205,846777347407683748),(1207,495452588020785190),(1209,68916630855267512113897604),(1210,9335097462319832473764),(1211,2064449),(1212,30240126844950),(1213,8560320698775009263749),(1214,454892702174330888),(1216,8191327264458348617881),(1218,972895731307806868),(1219,59380406312996),(1220,8892344075504718643407),(1223,105565935476894),(1224,74357239914028594649227462),(1225,2576128490155799620174094440783916),(1226,972895730301067411),(1228,8456503360),(1229,8412562077158187901096),(1230,9076694401758298259591),(1231,463922444504735782),(1232,846777897163571333),(1233,139104999022653),(1234,56826302738913760392159300),(1235,9076626847213795205143),(1236,1130506872912519316),(1237,76471494895158853034983492),(1238,463918594066268167),(1239,1245309),(1240,98962489475124),(1241,76473782476075430529114247),(1242,9076811516241478590614),(1243,123708011380764),(1244,846777897163235461),(1245,2064536),(1246,1139548160853319868),(1247,7969952822025031950489),(1248,1022420481855627428),(1249,108307264643080),(1250,1008928926910234782),(1251,968391031027835033),(1252,8302021240249378193558),(1253,2555846082366163931527589801771038),(1254,360328106927792145),(1255,2064624),(1256,8449433044008532385925),(1257,9076874545743393079471),(1258,9076622342514455814294),(1261,60480052568102),(1262,74357830277398994273820838),(1263,963870386419851397),(1265,463926292795432998),(1266,1139531664621674661),(1267,65289853477490068022427795),(1268,12953042972),(1269,9335065929974743187604),(1271,9076870068535266418886),(1273,1130533264211607716),(1274,9335115476717939490980),(1275,382843355748802580),(1276,76472970796818191319736488),(1279,81919321194564),(1280,9335047902374241239068),(1282,139102986404027),(1283,463924642386993193),(1284,65289669037080275546341511),(1285,1139528917520589001),(1286,981897982156210240),(1287,247725470047715335),(1288,119860593524862),(1290,7932924193449842868350),(1291,990910679573217301),(1292,7969961827575153287318),(1293,262463237744553761983627837444),(1295,90712461066248),(1296,69822948237350),(1297,1040453574143418569),(1299,869298094457921684),(1300,9076798001594171465878),(1302,463909248687333417),(1303,30239858483222),(1304,247725470584791078),(1305,56631425687559),(1307,9334921795542864658580),(1308,59380540940324),(1311,1139516820879220884),(1312,16912466017),(1313,2064481),(1314,59380540940356),(1316,1139516820879220900),(1317,55531578957860),(1319,9335043399330074755220),(1321,454917444139106381),(1322,8781695141208057897161),(1324,108312969494662),(1325,74357461157846294518423702),(1326,76473450488747290592059524),(1327,15301640289),(1328,22542538678277),(1329,1139543211641315501),(1330,1040449725718405270),(1331,7932969250889076744342),(1332,1572961),(1333,13422567496),(1334,14227873876),(1337,2150165700526935801809428260470790),(1340,463926292661215268),(1341,74357830281905344559374511),(1342,7121289989799294664879),(1343,7121289989799294664863),(1344,14362091606),(1345,7969961829224622252167),(1347,50583642480708),(1348,56631627382820),(1349,463901000940683272),(1350,463926292258414633),(1352,70126220906306276918108296),(1353,1076430138117963838),(1354,68916741670855888258367620),(1356,1139543212245352635),(1357,1031430430090764457),(1358,1139548160852983981),(1361,9076626847213796114471),(1362,1008926177124515936),(1363,1130504673687797908),(1364,1080983771162443888),(1365,574473094970082794893887996036),(1366,7969952822025031950483),(1367,67103352950434537419497510),(1368,8191327264457543311495),(1369,8449455565305607004329),(1370,70126147029240945290018964),(1371,1067478469435760772),(1372,262470492037476332790507159556),(1373,463901001544548359),(1375,74355948497810652570968233),(1376,11274821672),(1377,1139548159779528892),(1378,9335065929974743072916),(1379,1139548160853319900),(1380,454910296508121096),(1381,8892375604549595537584),(1382,11275083816),(1383,74357129233564152391721113),(1384,1008928925903593630),(1385,7785431306752970793092),(1386,1035950523265114246),(1387,4990042280206309504225034221305990),(1388,423386199433338911),(1389,1139531665762721980),(1390,68915560935102388437680260),(1391,1062977070912282788),(1392,9076770979996407218326),(1393,1085498367919128657),(1394,609136019573626447386241253544),(1395,855785096552300583),(1396,307042983687519092713074475045),(1397,463918595744276488),(1398,1031445275377049801),(1399,454917444139032612),(1400,8449622216635707965641),(1401,569509848836932696514374058118),(1402,1139540463198052540),(1403,8892393620598513279152),(1404,7969961830873688367239),(1405,454914145604149268),(1406,8302025743849005637833),(1407,990910679573217413),(1408,7268863942938726662278),(1409,8117540287063193264261),(1410,8892344075504718635209),(1411,17614096571487847391846150224063021060),(1412,981890832041975954),(1413,8523368657784919343254),(1414,70126147096801536703266948),(1415,1139540463197888669),(1416,64987179224159199817810068),(1417,8449478083853298245780),(1418,8449581680390569533588),(1419,9076770979996205965462),(1420,4990027427041568971481623584555158),(1421,495452587550908438),(1422,1080994217999245484),(1423,8191327264457945718919),(1424,9335137996365948010660),(1425,9076770979996205637767),(1426,9335137999112780685444),(1428,1139528917520195737),(1429,72846340893922941463986312),(1430,9335065928323797557396),(1431,76473782453540939986329746),(1432,1130525566757953671),(1433,32989040254996),(1434,8892393620597372362921),(1435,8449599694788474871961),(1436,968373436022988947),(1437,990910679572709523),(1438,1031441426146336915),(1439,609133602681357536394053042308),(1440,139104060408019),(1441,1139529467276435661),(1442,8781695141207319584934),(1443,4624924240484863793642370216673428),(1445,1085497268139319472),(1446,8892362086054467592393),(1447,8892393620597305114799),(1448,1049465172316979241),(1449,534855084371945943980223701127),(1450,81919790981202),(1451,9076798003793396162710),(1452,1062977070777917636),(1453,72846340934460285912645768),(1454,9335065929974743187652),(1455,8523224525002509721750),(1456,7859141737249454194841),(1457,9335011874132817518745),(1458,1031424932129874068),(1459,463926291520200745),(1460,586853704731496090487578239174),(1461,423386197419933718),(1462,8523251547150365376678),(1463,591805464962424588981524570308),(1464,1013430876867518665),(1465,999917878961954963),(1466,887308094182588581),(1467,1139514621720789020),(1468,1040457421293019305),(1469,9335137994715271078064),(1470,119860593524888),(1472,423386197889835030),(1474,6789194545579405975685),(1475,8302034750497363517593),(1476,1139540463332106397),(1477,139101979844796),(1478,391858251249369095),(1480,76473265962750964663812252),(1481,74356907868128918665355417),(1482,139102985756733),(1483,9335065929424987136153),(1484,1031442526463664276),(1485,572011034853392434),(1486,8892393620598848618670),(1487,74356059173768746019004566),(1488,954875284611965093),(1489,9335137996365679403184),(1490,1139534415213011092),(1491,995412079304810661),(1492,463901001477644326),(1493,454892702778335252),(1494,495452590436966473),(1495,495452590638293065),(1496,15302656100),(1497,8892344075504718618825),(1499,70124486763719268796407943),(1500,968358042658701438),(1501,16107159649),(1503,47832447107091),(1504,8560118009301034123397),(1505,119860593524861),(1506,139104060407987),(1507,572004986935435337),(1509,864795044384989340),(1511,119687567288493311217205314),(1513,990909029500002437),(1514,3726656680787848798228),(1515,454892702644117512),(1516,2150187984958800258232302042628102),(1517,74356870835014338048475289),(1518,463904850171043881),(1519,98531217785703672605704233),(1520,463901001410486280),(1521,1008926177124515967),(1522,959372835650085017),(1523,954875284611965077),(1524,71335183677961894102401192),(1525,423386199232012307),(1526,65289927318509556509859976),(1527,9335065929974877429893),(1530,7932955736791659626649),(1531,1035941177416278183),(1533,454896551270432809),(1534,454910297112125460),(1535,810742502202318997),(1536,454917444138770437),(1537,17613609726801645310645872814238875652),(1538,15089756444154457636868),(1543,2515281263158786803703400460992540),(1548,140213118500505720982149428001397092171780),(1549,1013416031244697630),(1550,1013409976011898910),(1552,626461740068109465145184551058),(1554,76472970796820940098805928),(1557,16912465985),(1558,131953610186806),(1559,74356059178275094828253334),(1560,12885934205),(1561,17613731421257453758138504710075760644),(1562,1139510219983208476),(1564,88255274414892394825711620),(1567,292763115253374996),(1568,26391030702085),(1570,12886376500),(1571,12080390196),(1574,1013415479542808604),(1579,72846304040972138493558980),(1580,123705326813214),(1583,106113140523036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1964642,get4 s1964642 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1964642 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafe0fd86b7057d 0x212a00ec4670039 0x240417287d90632 0x1b7c13887e50d2a) (w 0x26c415e8a7316ee 0x1f1428780a101ee 0xc05b82c30076 0x1e415f858f014a)) (q (w 0x1adc04f84ed0a92 0x1a1a1bac4d703f6 0x1d0c0d186ad0582 0x28bc14a875f0ec6) (w 0xa560008c41076e 0xa54122836908bd 0x303c00e80c6852b 0x763e281b7044e))) (q (q (w 0x24042eb85fb1135 0x1a4434a82e90d9e 0x1f940e782710d12 0x7c060820716ee) (w 0x661f980b70032 0x1ca4517823b0e7d 0x10c12f8bdf0582 0x91422f875f171a)) (q (w 0x1f1400e82950032 0x152415f858f0b16 0xdd428484d709da 0xc01d82c3057a) (w 0x1e405286b7013e 0x7fc125401983f6 0xd441db842b0402 0x119c3a887450ec6)))) (q (q (q (w 0xe0c3b3847308e2 0x534607819f03a2 0x2ec0518bbf04c6 0x1f1415e8019000a) (w 0x29400182c30076 0x13b415f858f0b16 0x142426b86b7013e 0x26c40fd807906ea)) (q (w 0x7ec35b82c3014a 0x804510828c8033 0x763e286f90e0e 0x14f4619823d02a9) (w 0x30e417886870d5a 0x1c3918715003a 0x3063e286f30e4a 0x7440ff808d04d9))) (q (q (w 0x53634386d505ea 0x8140d28a37029d 0x5520cfc2b905e2 0x14f4105819d0482) (w 0x67c343814d0d5a 0xf1c23786df0182 0x2dc15e844f08ca 0x1c8c38184eb078a)) (q (w 0x1f1401080a1000e 0x30436f82d28183 0x914381870f08c2 0x143c05080f70162) (w 0x641e280210526 0xec00187c509ae 0x1adc16180a5013e 0x1e415f858f0b16))))) (q (q (q (q (w 0x1b5c101401983f6 0xba415c817d05ea 0x8140d2814f06c6 0x113c1e3801d0dbe) (w 0x2dc161803b057a 0xf1415f858f0b16 0x1bcc3928c390522 0x7645df87c5135a)) (q (w 0x29400180210032 0x7ec35b809f00f2 0x1adc16180a51362 0xaf4113401d83f6) (w 0x742768a61018e 0x640ec8bbf135a 0xc01d82bf0b1e 0x1f14052807909ae))) (q (q (w 0xe0fd86b7013e 0x1a1a00cc2c10445 0x643b7828d033e 0x1c0c35b8c390e0e) (w 0x1f1437987250df2 0x14f41928154803b 0x7417886870ede 0x1c39187030d6e)) (q (w 0xf1c23786eb0f8a 0x6c230844f0a1e 0x160c2c380c70e06 0x1e400185810b0a) (w 0x8427583c5016e 0x1f1405286b7013e 0xd5200dc4d703f6 0x6c07b850f06da)))) (q (q (q (w 0x27c3e280a509ae 0xc2c085830d6e 0x161445481fb00f2 0x6e0fd80790006) (w 0x68c3a9838d0d0d 0x1aea00ec75f0eca 0xedc1e3830703fa 0x143c30f81d1003a)) (q (w 0x3bc0518bbf04c6 0x135c40f801b000a 0x1adc04f87c5014a 0x16042c285830b0e) (w 0x6e0fd80790006 0xf54341826f05e9 0x760ec82030be2 0x26417d82170689))) (q (q (w 0x11bc375801d0a12 0x161c2278465078e 0xc2c085850b06 0xa443cf80c700f2) (w 0x26b426b82450e1e 0x76405287c5177e 0x7ec35b809f0042 0x187414c8202803b)) (q (w 0x2efc4d6801d088e 0x27c3e2801b03b2 0x13b200dc1fb0d6e 0xc26b801b0b5e) (w 0x135c07c81fb00f2 0x6e0fd80790006 0x6a00ec2c10ee1 0x2904001c0030dde)))))) (q (q (q (q (q (w 0x6e0fd80790b0a 0x1f02010c3b70a1d 0xbca04cc30b0632 0x1c12060c1010d42) (w 0x6c4cc40c791aa 0xec46740f98db6 0x1e400d80f9013e 0x6e00181fb014a)) (q (w 0x2564161403b8dd2 0xc00d839f0076 0x1b6c4cc400383f6 0x272a00dc6e90dce) (w 0xee4c989030702 0x21a04fc1930f5d 0x1aac40940f98b1a 0x161403d414d911e))) (q (q (w 0x1aac40f407b8456 0x82a0a7c22b1162 0x217412484b500ba 0x2340d48a390776) (w 0x1ab44ed81d50dfe 0x1dcc2df86870da6 0x1cf45ec870b0e26 0x164c2c5876b089e)) (q (w 0x143c248807b029e 0x2dc05d80a30142 0x29426b800509de 0x6c0fd80790f8a) (w 0xc1e883cb07a6 0x6941b182ea80bb 0x207c021884f0132 0x16145e788b10df2)))) (q (q (q (w 0x684458407b8f8a 0xc3c060408d80f6 0x1f0c41087ef108a 0x1be40ed80c7101e) (w 0x164c2c5858f0ed6 0xf4402e807b011a 0x1f14052807907a6 0x2dc00d800303f6)) (q (w 0x135c27684d709de 0x3bc60c802080bb 0x9843a14021800a 0xb0417d81a917be) (w 0x75c02181db0a1e 0x8437c80f7171a 0x16045e7874b0ec2 0x162c04340218b06))) (q (q (w 0x7642488bd90b1a 0x140778bbf0a1e 0x1daa002c7c509ae 0x1f1404385910b1a) (w 0x3e401d407b87a2 0x6a42488bdf04c2 0x10c0ed850f05f6 0x1d8437c80f703ae)) (q (w 0xf4c010800500f6 0x258427683d10f8a 0x1e402e800309ae 0xe1c269403b83f6) (w 0x10c16082fb0352 0x1be407b8b8d03ae 0xec2c5858f0ed6 0xf4c1e88021000a))))) (q (q (q (q (w 0x135c02e896109da 0xc0fd87c500f2 0x7ec03c85af000b 0xee11384f08043) (w 0x171c18c8c251161 0x142a487dd0006 0x29440f81fb0036 0x300460c400583f6)) (q (w 0x16fc54681db14a6 0x17600187c509ae 0x31a002c005109d 0x1e400285930042) (w 0x164c46e407b83f6 0x7ec3e18079000a 0x16010807b1082 0x6c45840218dde))) (q (q (w 0xc3c0808b4680f7 0x14cc41a87f9058e 0x21e448886d0fba 0x2ec17381e30df1) (w 0x20d461a82c7061e 0x16442c6876b0fba 0x171c03c87c5010e 0x13bc05b89610042)) (q (w 0x7ec27683d107a6 0x207c03d800309ae 0x1437181fb014a 0x10f42f38616810f) (w 0x2361f98bd90872 0x143c1cb80e912c9 0x171c0fd8491092e 0x30d42ad89ca8143)))) (q (q (q (w 0x89a051c5370f8a 0x1f1426b80b7048e 0x143c021808c8177 0xb9c41180e9034a) (w 0x143a021c1fb168e 0x19437c80ed011a 0x32406a878b0072 0x7ec477886d0086)) (q (w 0xf141e983cb0ed6 0x3442ad80bb09e2 0xb1c18780a10146 0x135c03d8891106a) (w 0x14dc00185c70f8a 0x8404385490fba 0x29440f81fb00f2 0xe600286e303f6))) (q (q (w 0x272c5ec81d70ca5 0xe401087c500ba 0x1427683d112c2 0x1e4248800309ae) (w 0x4c3c4404383f6 0xdcc116878280bb 0x20e417b859506ee 0x6a427886830162)) (q (w 0x292c1e88a53035e 0x1f1405284d7181e 0x84002801b0006 0x7ec03c85370072) (w 0x6e01088908007 0x8626084b91421 0x3400980110f45 0x6c62c87dc80f7))))))) (q (q (q (q (q (q (w 0x1634021850e8037 0x1e426b801b01ea 0x13c2021c03903f6 0x75c2ad8a73025e) (w 0xde4329800304c6 0x143e284d70b22 0x1e402185370072 0x14371801b03f6)) (q (w 0xa6a002c8a90007 0x1f5400285850b26 0xe0fd80790006 0x1b9444740058f7a) (w 0xe615d8b8c8037 0x10e039861316b5 0x131c5ad86470b75 0x183c55a40798c26))) (q (q (w 0x18e42ef40878382 0x202a046c60f037a 0x30c62f40a18006 0x1622052c9290147) (w 0x2c6396850702fe 0x1205dc84f0fba 0x2ea060c30f061a 0x301428740f98dde)) (q (w 0xde407a865304c6 0x172080c9cb089e 0x216a02ec00d0022 0x53e299812f80e6) (w 0x55630786350bc9 0x1c620bec3fb0a1d 0x163438c419d8b22 0x135c41a819d0202)))) (q (q (q (w 0xf4c07c87c50176 0x10a0cec7dd07a2 0x14cc03c40438a66 0x135c0ce84ec80f3) (w 0x22640438952833b 0x2dc1e2880b0636 0x135c0ce84ef09da 0x21e3ee80bb0006)) (q (w 0x258443088ef168d 0x135c5b2889909da 0x2d54060c2c70182 0x1bbc05087ff1282) (w 0x135c3ee808705da 0x30c3df40878176 0x3dc0be40a18f6e 0x3e40c588908177))) (q (q (w 0x1f7440f80c30fd2 0x21e04384d709de 0x21a07cc61315ed 0x184c10f419d8b5e) (w 0x14cc096419f8562 0xf3427841a180e6 0x2ec29b8101044e 0x244a05dc55b09ae)) (q (w 0xaa411b4101820a 0x65462641058542 0x5f6079817c8347 0x13c416b83cd0271) (w 0x113c26b817d017a 0x25aa05ec7c50b22 0x63c44841398382 0x21c2ae87e90aaa))))) (q (q (q (q (w 0x2de444f417d9862 0x2c6058884e835f 0x1e603980790341 0xf5403c8bad10d9) (w 0xc9c44c825d0b7e 0x298c1a986cb158e 0x15242bf86ed12a6 0x25045af889f0162)) (q (w 0x202c16383150ffe 0x1e742c888350006 0x22440c087f910be 0x22c4068855b033a) (w 0x218c04387dd02fa 0x2f40bb895280f3 0x1fe43f4855b0692 0x15242bf81810316))) (q (q (w 0x207c0ce88910a6e 0x21c3ee80b100f2 0x21b41f9812e80f3 0x22bc05d850f11de) (w 0x1fa42c880f50dda 0x6040c5884f0ff2 0x202c04384d7032a 0x1f7403c88630006)) (q (w 0x224203cc19d1122 0x94c36740878302 0x131c30986788163 0xfd4099803a8177) (w 0x2d7a01dc55109ae 0x2f63c38845059e 0x29f4097c38f046d 0x18bc1b182af0766)))) (q (q (q (w 0x1b9c37588b1115e 0x22da099c8350622 0x4cc405417780f2 0x1fe2099c81f0006) (w 0x5dc09980f502fe 0x65442787dd1122 0x1fa2099c84f0fba 0x213c26b818912ba)) (q (w 0x5f61e98ab882ef 0x4cc3ee81771121 0x4ce42787dd032a 0x107c1fc81af10c1) (w 0xb1c5af417787e6 0x1f743778086833b 0x4cc45b80f50ff2 0x1bbc060408780f2))) (q (q (w 0x1ffc4a080b70266 0x1f74001880b106a 0x13ac2e940c1810e 0x67444f85bf0182) (w 0xb9c44c8941034a 0x20d41638b650ffe 0x1f7418d80b7010e 0x13ba060c0031016)) (q (w 0x2502060c0c109ae 0x20d4001880b0ffe 0x155c06888b0835f 0x53c4a940d18dce) (w 0x135c28583f3036f 0xc405813310da 0x1f7404380d11122 0x2362060c0c100f2)))))) (q (q (q (q (q (w 0x67444f80c107f2 0xc6c0438835035e 0x1f74001880b00f2 0x3063778132810f) (w 0x4cc0438137103d 0x2d7c34c885281a3 0x3040db8890826f 0xfcc3ee80031016)) (q (w 0x1e426b81330a16 0x6942f040c190da 0x20d430285c311fa 0xfe40bb8861113e) (w 0x13c41e280c1083e 0x21c40f850b01a2 0xc26b80791016 0x1b840ca880880f3))) (q (q (w 0x16142c988d4810f 0x21e04388048183 0x34603c8003000a 0x4ce3e186b10fb5) (w 0x1e20bbc62b0ba1 0x1b6c03c41af8dc2 0x75606387c2836f 0x223a0edcc1b1051)) (q (w 0x2ea0f1c829147e 0x7f6157861316de 0x1e40d78593018d 0x806150839a83ff) (w 0x31a0ffc1ff0f85 0x26a4486421795b2 0x16fc0bb422386c6 0x6741a987d30d92)))) (q (q (q (w 0x4e40d280ab0fa2 0x63c524862f1842 0x1f3c3ed87c106c6 0x344099831709d2) (w 0x1f42099c1b7035e 0x85c099413982fa 0x1efc3e181ff035e 0x184419f82208267)) (q (w 0x1e20bec1c11536 0x552060c1330182 0x5561e2895f0382 0x161409980c10ca1) (w 0x78a060c0790b26 0x1b8446a86db15b2 0xe4c09741e3832a 0x7fe3178101025f))) (q (q (w 0x223c0ff8ad91051 0x6dc37088d5002a 0x6540f180c901aa 0xc40080d100f2) (w 0x8620f1c0c10266 0x5520ffc1e700c6 0x21120aac3c50086 0x208441d819d1166)) (q (w 0x22dc07480f50342 0x1b8442081810fde 0x26aa0cec07909ae 0x135c36f884b02aa) (w 0x79c100821882ab 0x21040aa82e1064e 0x35409287870dc2 0x6dc426819d0192))))) (q (q (q (q (w 0x4cc40080d100f2 0x3060f180c10006 0x732068c6e11251 0x55610c821f0c1e) (w 0x1e409980c101a1 0x3461e68b068183 0x302099c4611735 0x1fba060c0790dc6)) (q (w 0x61c422419d91aa 0x161437188de8343 0x1f3a0f1c0790b26 0x58616880a102c2) (w 0x1a64425860910a5 0x6840f68b5f0236 0x1f0a08dc3f307f2 0x1b8c03c41a1830e))) (q (q (w 0x8060d087ce83cf 0x164c2c281e703a9 0x68a0eac1e300f2 0x1e437180c10186) (w 0x1a843fe832e83c7 0x212c422898f06a6 0x1b7c37183150c4a 0x85e37181a283cf)) (q (w 0xc540f381010179 0x182409b40bd8dc6 0x5c0ca80bc826f 0x156c2a8876b0df2) (w 0xfe40ce80ed042e 0x1f142a4811b07ea 0x1b7c37185ad062a 0x5e02080e907e6)))) (q (q (q (w 0x65441d814f1095 0x78c2784017802e 0x29427840bd89ae 0x2f437186e11082) (w 0x304168807909ae 0x46e3708828817b 0x676050818f0f85 0x1b8c27881e385a2)) (q (w 0x2f4060807909ae 0x2f605e81af0f9e 0x1b8c1f98017116d 0x18d411240178dbe) (w 0x142a0d7cac70c1e 0x75403c84d7002e 0x18d41fe8138802f 0x1ee457b87d301da))) (q (q (w 0x80415781370c26 0xed43ed87d90f92 0x1041f980e90b5a 0x6bc3e840ed8622) (w 0x15241e587db0fb2 0x4e603c86df078a 0x79e5e081cd0435 0x26dc2a880ed0a15)) (q (w 0x22dc3e1846b09ae 0x1e437186df0272 0x7540db80bd002e 0xe3c12a8236802f) (w 0x79419183b30d9e 0x1cc30989450442 0x6bc5d883cb10d2 0x223c420888d055e)))))))) (q (q (q (q (q (q (q (w 0xc5437186df0dc2 0xf142a481b700f2 0x1f3a076c017017a 0x5c07681398dc2) (w 0x6bc418401780f2 0x1e420f89690dbe 0x20cc05e83c50a92 0x30b2076c1b7002e)) (q (w 0x2f41e280790086 0x46c00b80ed104a 0xb5a021c01700f2 0x10c3e040bd867a) (w 0x30c10b4017802e 0x30400b807909de 0x12ec330404389ae 0x210405284ee81db))) (q (q (w 0x135c02186e30dc2 0x5c06082d100f2 0x1f3c0f184ee8087 0x1e402186e30dc2) (w 0x5e26b80c1002e 0x5c00286e3010d 0x4ca001c0790006 0xf341e580d10e06)) (q (w 0x5440ce87ce800b 0x8c2e58628802f 0x10e27882d908d6 0x58200bc0c3002d) (w 0xec00284f102a2 0xe415d8bc707f2 0x1b8442c87c509ae 0x22dc07788d900f2)))) (q (q (q (w 0x1600180c103aa 0x59200bc2d1002d 0x1cfc4aa81dd018e 0x1a1c00e86f90da2) (w 0x10c1e280230482 0x5c27882d905ae 0xfcc3e282bb09ae 0x216426b8039000a)) (q (w 0x1e437086df0dc6 0x75445b80ef11b2 0x13ba002c0030182 0x1b8c3708005002e) (w 0x1e4060800310b2 0x1b841bd400389ae 0x22a400180058dc6 0xf6c21c40038006))) (q (q (w 0x106410f40178982 0x8e0de8974803b 0x17da01cc071033d 0x197433b403b8cb6) (w 0x18d430785de8087 0x1e6321823680e3 0x2442043c975046d 0x296039814f0c26)) (q (w 0xc9c55989c1010d 0x70410e822104ea 0x1a403183c2810f 0x16a4307808700e2) (w 0x277c01540718382 0x21e2a0857a8057 0x22ec25181050039 0x7b45af8137059a))))) (q (q (q (q (w 0x3061fd8ab8803b 0xefa077c68b0bc1 0x130c33d4133933a 0x5461b883a4826f) (w 0xd741908105169d 0x2a640828b4a82c3 0x586307863502c2 0x19041ec82250d8d)) (q (w 0x18f409783b282cb 0x1fa20cec311055e 0x12cc4e6419f8186 0x6f60d685d0836f) (w 0x16dc4fc41d58b7e 0xed406841e386c6 0xc0437d8ae481a3 0x5e60bc87a88403))) (q (q (w 0x85e16d8b950ed1 0x1b2a112c6590b49 0x18f417742278d66 0x19e2115c6c90766) (w 0xd945c5422d8cb2 0x177c01a8b7507da 0x170c31a86010bba 0x177414585e08477)) (q (w 0xf840e285e0847b 0xd1c25d867a8483 0x1774359832b07b2 0x196c19142458bbe) (w 0x1cc08f801c848f 0x2db200ec1ed043e 0xcfc10f4249859a 0x2a6434882448497)))) (q (q (q (w 0x1bd2122c635137a 0x1834122425f8d6a 0x98e317812e848b 0x2212136c4c716f5) (w 0x9be4468869048a 0x21b2138c04500ed 0x79a145c899048a 0x22a0f3c31103ca)) (q (w 0x91c339428d8a92 0xa4e54c832a8523 0x2db2112c4070449 0xa5608283350666) (w 0x213a116c4bb0459 0x284214cc84b0dbe 0x18f411b429b8cb2 0x1ad453d86cf057b))) (q (q (w 0x20da15fc6cb0d22 0x9d433942c18cb2 0xb4e32e86708587 0x8da161c27f0585) (w 0xb6634886b514f6 0x16ea170c60115bd 0x1e2178c4b90b3e 0x15e436340798d6a)) (q (w 0x1a445f442f38c82 0x11e442a43078d8e 0x1b2c03c86ce861b 0xc3436340798642) (w 0x190c0588974861b 0x1e62b880788163 0x116a041c4850105 0x14944c043258a4e)))))) (q (q (q (q (q (w 0xd1616389d0866b 0x4021a8c52117dd 0x181c1124101862a 0xd4e18a8bb6844b) (w 0x2fb211ac52b0469 0x1a8453d43558a4a 0xb0630382c086bb 0x24da1b4c3b91295)) (q (w 0xc5c0be436d8d46 0x1c618d807082fb 0x84a1b9c1dd1751 0x15c44fc42138bb6) (w 0x158c2dd436b86d6 0x95436443758b32 0x1b3c35a82bc86ef 0x197433c42bd8d96))) (q (q (w 0x12e4006437b8976 0x196c19343838982 0xfb42628b8b0ce2 0x170c17085dd038a) (w 0x266a1c6c6350c02 0x67c40f439186b6 0x203c06187e0872f 0x1acc1608a108733)) (q (w 0x11d41f6439b8d12 0x1a6418143a1885a 0x94c5f443a38d16 0x8da129c5c305c2) (w 0xf0a1dbc327140a 0xee60088013001a 0xef21ddc6910d95 0x6b410b43cd80c6)))) (q (q (q (w 0x18d41298900842f 0x138c48d43d18c02 0xc428243e1819a 0x251a1f6c3e912f6) (w 0x7321fdc5c30c06 0xff610d8bc104aa 0x19ea13bc277046d 0x1d0a1ffc2af033a)) (q (w 0xfba200c343069a 0x16b4063440388ea 0x4400983bc880f 0x140a1f1c3e907c6) (w 0x3419480130782 0xf2406043298022 0x2faa060c42b0852 0x7444aa43c989ba))) (q (q (w 0x12ac0294419870e 0x52209c4130bfe 0x283a215c0cb01ae 0xa5400e40f781ee) (w 0x18240f68315057e 0x2fea14ac6a10ad6 0x221431581ad130e 0x5aa15fcac70d8e)) (q (w 0x85c3d3816b816e 0x18d40de88848867 0x2dc28241bd8c56 0x1824157801c8887) (w 0x2fc32b401d8626 0xfbc5ae44458172 0x11162228400888f 0x7c2224c2bb17f5))))) (q (q (q (q (w 0x10a0f8c323074e 0x112e19186c5075e 0xecc33d863d025d 0x3f40fb82fe889b) (w 0xb3419d8b09001e 0xa8c19583ab0d6a 0x1a3c45c444f8626 0x2d6458a445b8d1a)) (q (w 0x117e31a83dd0c1a 0x13f205fc0bf0365 0x2eea230c56509c2 0x7645b544658dc2) (w 0x11ae24d867688cf 0x11b615d81d905f1 0x15243628ae30b61 0xc74039894488df))) (q (q (w 0x151c45e84fe88e7 0xeca23ac6b309c2 0xf32242c2af063a 0x2bfc27f81550196) (w 0x159412843cd89fa 0x94a227c2a3089e 0x302129c6350c02 0x16c41e783f50a9a)) (q (w 0x16c25981b70852 0x284432e846e8183 0xf021e7c5650ae6 0x13fc28284e30056) (w 0x2dc0d281ff079e 0xbb415d82d705aa 0xae19e85070b12 0x1404346869b0601)))) (q (q (q (w 0x47c08e821914b2 0x794080892501fa 0xc740158835025e 0xabc1b283230fba) (w 0x1134309886c8057 0x16c415784af0966 0x20d40ce86cf0a92 0xdc40c887b5118a)) (q (w 0x16243ee8485063a 0xac080c7f90a0e 0xfd607a84668057 0x143416b84d5142d) (w 0x195450b4467917e 0x3a407981f102f2 0x1f7418983cf08ce 0xc8c3f4832b04ba))) (q (q (w 0x22a419e836706b2 0x202c1fa883510c6 0x16243fc889f0056 0x2a8c4ed41798a0e) (w 0xa2c044864b01d2 0x12bc25984b10cee 0x152434486950b62 0x8e431e86cf0d92)) (q (w 0xecc3da8371025e 0x1f74189844f0322 0x141c2c488631152 0x52c044c89f0ff2) (w 0x202c1fa883502f2 0x16241cf889f0056 0xae37087f90a0e 0xc74339863507f9))))))) (q (q (q (q (q (q (w 0x110a0bcc6090696 0x1e9c16d83c5079e 0x202c1298bb1035a 0xcac32d87dd02f2) (w 0xcf41b283590646 0x141c2c482d10b5a 0x259a11cc02b0dc2 0x15942b985b10536)) (q (w 0x231441a428b8a92 0x1f742428371003a 0x1a04285434b8a0e 0x6b43b685d10842) (w 0x1804315886d1762 0x16b414586770c0e 0x1b842b985650536 0xa2e2a485b1095e))) (q (q (w 0x21b44ad81cf0449 0xacc14984b31762 0x16c4508828b0512 0x16b42a485650ae6) (w 0x85a145c6e10cc6 0x1a4c5d884ff016e 0x202c14586cb1202 0x1fe401582390696)) (q (w 0x1b842d685070b12 0x8e60bf87dc8057 0x29a423286e10056 0xfd41fc88068057) (w 0x2b9a159c0f50a22 0x48c044899f074e 0x14c4189814b10da 0x1fe41fa8835073e)))) (q (q (q (w 0x141c2c4889f1016 0x3d428840898fba 0x79409786228297 0xd94191814b106a) (w 0x14c443683f90202 0x1fe42838589063a 0x8e444f80890fba 0xae37084650056)) (q (w 0x20d4074868d173d 0xae415d88bf0866 0x2ec432d8bfb08de 0xd6412983230656) (w 0xb442d6833d06ca 0x1b8440585070b12 0x141c2c4828a8113 0x1db2080c6e11016))) (q (q (w 0x2ec4349876902d6 0x1b3c48086cb0c56 0x202c2d680890202 0xac23287dd0dc2) (w 0x5e43ee40898dc2 0xd941ac83230cb6 0x1fe404482af0696 0xac370846505a2)) (q (w 0x1b72015c6e10472 0xac5344089863a 0x40615d88388057 0x52e15783170765) (w 0xeec1db868913b9 0x5ae1b1890d14c6 0x202c145c0970fb9 0x6443ee434b87ea))))) (q (q (q (q (w 0x89443680c10f6a 0x5ac2b285731422 0x14441e481cf07e6 0x1fa443188a916d6) (w 0xa2a060c81f0426 0x196c11b416b8b5a 0xa4c54c86730ff6 0x226431a85c30c02)) (q (w 0x227c0b5880b0182 0xd8c2d680f50696 0x2d8c3ee40c1903e 0x16243fc80c1106a) (w 0xac283881f08ca 0xb8a015ca690dc2 0x10a2060c3170372 0x1a54060416b80b6))) (q (q (w 0xc5c0a5822b05de 0x8e20dcc363055e 0xae534802b0dc2 0xe7202fc05f0109) (w 0x19da042c22f0462 0x140a112c63d049e 0x3400883c101c2 0x8ae32083e30026)) (q (w 0x8e618081cf13c5 0xaec0ea89a317f5 0x6bc35983e28517 0x15cc50841af958e) (w 0x22140ea888685df 0x1b2a0eac8131012 0xac3a7434b875a 0x10cc34982be8777)))) (q (q (q (w 0x140c1e2876c857f 0x1b3c1e4c6930c56 0x2dc15f833d0d96 0xf3e01582bf842e) (w 0xaec41483130f9d 0x3dc22243f585aa 0xfd415d841911fa 0xc4c414888910ae)) (q (w 0x1f8c3e78809035a 0x202444283cf0aee 0x3de1dd802b1026 0x1b1a1e7c1950f79) (w 0x2fec349868302ee 0x5de0d6856b0866 0xcf457a83c90d95 0x15ac10b80b702ee))) (q (q (w 0xf3c0ca87d102ef 0x6543df80f70793 0xafc40440f781ee 0x25f215fc02b110a) (w 0xa1c3d881cf00b6 0x12ec24f84bf10d2 0xcac32e83a70896 0x20a21fac3590646)) (q (w 0x5245d543fd90b2 0x3a445f816705aa 0x1b243448695060a 0xecc1b8812f0c7a) (w 0x25f410581cf0512 0xb020b3c1ad00b6 0x6f40ea85bd0d42 0x6f640988090c56)))))) (q (q (q (q (q (w 0x80433b83711525 0x1a9435a82c10656 0x1b2434486910d2a 0x59c43484bb037a) (w 0xff40c887b10b26 0x204c404888511aa 0x1f8c55283f50f9e 0xafc2bb85650ae6)) (q (w 0xac4098809110a 0x1efa07bc0f70776 0x3de07b83c9032a 0x21a43d883f902d5) (w 0x19dc25784bb097e 0x15942b98aa50cba 0x20a442c88d482cf 0x5ae40987cf0626))) (q (q (w 0x144441480e9185d 0x21a41fc85930566 0xc1c344860d018e 0xd9431a8ac7178a) (w 0x221c0b38253110e 0xd6412983230656 0x221a0b3c6351012 0x12bc300805b15d6)) (q (w 0x64433b86730f62 0x164c36c87cf0c96 0x1a941d98371018e 0x59c13789bd0526) (w 0x171c331880902d6 0x2dc04541678c6a 0x129c33b408b8a06 0x178c5ff850282d7)))) (q (q (q (w 0xc8c1958042837b 0xf8c25e804386b2 0x1a4434986b3037a 0x15ac57a86c706ca) (w 0xeec07b863502ce 0xdc44aa40f78056 0x2104371889082cf 0x75607b802b037b)) (q (w 0x82e40581771131 0x1b8c40281771085 0x31140ea80f70416 0x64c3da417781ee) (w 0xf14213805b0fba 0x227c43683f90116 0x2bc41e8881f1016 0x82e2b58ac70d26))) (q (q (w 0x109c02d809f0f85 0x20ec1fc808b078a 0x1b8c4078805108a 0x1a4c57883d10416) (w 0x7540bb856b158e 0xe245c0408b81ee 0x1fcc04fc59301ea 0x1adc06c817f029a)) (q (w 0x1b8c42087cf05a2 0x3de015808b1122 0x2640a6c09f018d 0xac3ee856b184a) (w 0x26607b808b032a 0x1fe414b83790749 0x60419e884f0f6a 0x1f7406c8b2d0326))))) (q (q (q (q (w 0x27c3f741779016 0x5dc37187c30302 0x5de04c80f70116 0x25cc0eac03516c1) (w 0x2b1434d8835061e 0x15ac06c852f11a6 0x754562420b8fba 0x14bc163830f12e6)) (q (w 0x1b8c3e1882101b2 0x3dc04581770416 0x234c3ee40998132 0x15ac563869302ef) (w 0x1a4c46987c283ab 0x24041b181d50dc6 0x15ac0458099158e 0x2241fe408b81ee))) (q (q (w 0x221a044c17f0fe6 0x2a9432e8179148a 0x11d4315863b078a 0x221404488c10a0a) (w 0x8bc0c48813055e 0x224428380e70466 0xc8c15e408982fe 0x35c0e681fe8133)) (q (w 0xabc18e80890856 0x2263e78099045e 0x2a9425f805f0029 0x66c31d80cf01be) (w 0x243436782230d66 0xd8c18b80970372 0x26411780890426 0x127c225405f855e)))) (q (q (q (w 0x7940978485050e 0x22632e822f055e 0x2244044809f1051 0x1fcc2b98565154a) (w 0x269c4f1408982fe 0x37e2c983f90a22 0xabc30984bb0899 0x39c06f886881cf)) (q (w 0x1b2444386890d2a 0x27c414819d003a 0x22440bf87f30a0e 0x22140448323063a) (w 0x1f3c2b98565154a 0xac045805f0056 0x2a9200ec02b037a 0x6bc02fc5650ae6))) (q (q (w 0x4145a782368113 0x18d434886b50046 0x2d3c19140238c1e 0x8c4de81bd055e) (w 0x7431a860f0112 0x55200ec08b0056 0x2494309811904e2 0x65c09781e703ca)) (q (w 0x8bc1578311030e 0x1f04015814c8113 0x2640b185070112 0x1f0206fc1950ad6) (w 0x37c1b18a7d029a 0x15ac015809902c6 0x740ca808b055e 0x230431d832881bf))))))))) (q (q (q (q (q (q (q (q (w 0x4043fc40e7811e 0x207c3ee8181109e 0x16ac26285ba81ef 0x6040478a110203) (w 0x1072082c56b0a5e 0x73441a829506a6 0x184c0a78bd31286 0x3dc3ee8105098e)) (q (w 0x39a07bc56b0a0e 0x39e2b5852f01b2 0x13840bb41058fba 0x4143098ba31422) (w 0x15ac53183b70542 0x40450640f781ee 0x15ac2978181011e 0xefa080c5070f86))) (q (q (w 0x13fc0658127014a 0x2f4c2d581cd09c2 0x1f0c2968181029e 0x131c3098bb31286) (w 0x2962b585070202 0x39e05280e70f85 0x13fc0cc82df0071 0x13841ba86cb11a6)) (q (w 0x2e8c13f8a0d0d66 0x14b426386130176 0x298c1db82a101ce 0x3dc37180a50426) (w 0x1ccc3cc40a58ad6 0x278c0f0826b07aa 0x227c2df83f9175e 0x3d40798835052a)))) (q (q (q (w 0x207c2bf834908ce 0x1fa444c884f10da 0x6040c585bb0ff2 0x7ec33185070a5e) (w 0x1f7425e84890ad6 0x1a6c43283ee81cf 0x234c06c831b158a 0x1f74079c56b0a5e)) (q (w 0x662073c45101ce 0xac412880f58642 0x128405d814f0542 0x14b45d982f1094e) (w 0x39e2b580e70177 0x79436586930799 0x3de11782a11796 0x4062b58aff088d))) (q (q (w 0x1a4c34d832f0471 0x211407b81010d1a 0x27c4108803052a 0x14bc0c0818b0fde) (w 0x20ec2b581fb0a0e 0x39c22887c31086 0x27c07987c2813f 0x29407386e308a2)) (q (w 0x37c2b580a50176 0x6ba04fc01d0116 0x15ac04f8ac70046 0x224200ec08b003a) (w 0xac011c88d0dbe 0x1b7c3ee402b803a 0x27e0ca808b8fb2 0xa62015c01d0056))))) (q (q (q (q (w 0x7401580a592a6 0xae0ca87d8803b 0x24340e0869505c5 0x38205dc363062e) (w 0x191457a40df8156 0x215434a83630182 0xc2c61240c18ad6 0x13f41d68b8a81cf)) (q (w 0x15ac1a586930202 0x3de330867681e7 0xf8c1158b4116b9 0x441e041058ad6) (w 0xf8406d869305e6 0x15ac1f1810516ba 0xc00e8a6c820b 0x536001801d10e2))) (q (q (w 0x5340a7c1950f95 0x21e20a6c01d0006 0xc0a6883d0dc6 0x1b7c43c401d803a) (w 0x98c0a5414d90ea 0x298c1db417786c6 0x6be1c6823a82f3 0x91413682a30645)) (q (w 0x756303822c8373 0x13f20f0c2a5046d 0x2c52105c3dd0a62 0xf7421d42138a62) (w 0x704524422b8c22 0x8e61618944845b 0x3400883c30bb9 0x2d0c24e801307c6)))) (q (q (q (w 0xabc59a8673011e 0x341e0423b8c6a 0x2b605680e084a3 0x926125838f0491) (w 0x27d2131c0d71619 0x12421b426b878a 0x23443ee426f8882 0xc8c1d38abe84e3)) (q (w 0x32144c69b0d1a 0x1bd214ac4bb0986 0x27941db4299871e 0x8cc0bc42a5864e) (w 0xaf60d68aee8567 0xafe26f85210a29 0xc8c1d789d30ced 0x18ec3678bc5075a))) (q (q (w 0xb5632c89ee8587 0x13ba002c0051151 0xcec19542df9292 0x74460142f18766) (w 0x4c6098833085e7 0x98e282826309f9 0x21aa183c1090611 0x223c43b88970f8e)) (q (w 0x17d402881f48637 0x5640a040518bee 0x7d60b680af066e 0x23c26843218d96) (w 0xc32194c45508b2 0x1acc19484c715e2 0x21fa194c4e10ac6 0x71422e43318dda)))))) (q (q (q (q (q (w 0x10b42178b5701de 0x20fa19dc8f10a2e 0xc3419d83498662 0x4ec2dd801d098e) (w 0x5ec09e836f02da 0x1b2c3638257030e 0x8da09dc6b30ac6 0x145c34f8bf7050e)) (q (w 0x19b43e6845916ae 0x5bc09d84d10cde 0x116409e816d02e2 0x6140c0801d08aa) (w 0x1b1c36582570b76 0x1f3209dc6b30ac6 0x60400e813b1272 0x56449c83308277))) (q (q (w 0x131c00186b30d96 0xe7c2dd84c90332 0x4b209ec13b0ac6 0x17840ab836f05ba) (w 0x1b2c18688a7066e 0x1a2c216842f0862 0x24e419085190a2e 0x4ec359845509ca)) (q (w 0x158c0c585bb098e 0xe7c09e833102db 0x158c2dd84c70006 0x6540b6892a827b) (w 0x1b7c441416d8b5a 0x5c6001816f90fe 0xcf40d282db0f7d 0x10bc365830d0bc2)))) (q (q (q (w 0x145c050868b085a 0x664190890d0a32 0x6162dd84c9098e 0x6140acc1590d95) (w 0x5b40b884e51272 0xc09d86b3027a 0x4f62b185bb098e 0x50428b800f0835)) (q (w 0x5b6365833703ea 0x1fa41cb8c3f103d 0x23f44074171909e 0x5c437183991042) (w 0x20c22e8037034a 0x47c0a086cf0566 0x2bc0fa8109023a 0x5b434f8b57009e))) (q (q (w 0x65409d84e51272 0x134456383eb0316 0x1acc22c85bb0326 0x4f427484550ac6) (w 0x20fc3718882806f 0xc0ca80370107 0x1acc0ac8938806f 0xc3e641598ac6)) (q (w 0x4ec0cc815902e3 0x158c2dd84cd006e 0x14541f98424830b 0x24e41e5816d0d3e) (w 0x1f243e687d109ca 0x4ec2dd84af08b2 0x1acc563813d0006 0xdc2b18185031e))))) (q (q (q (q (w 0x6160018348806f 0x5b434f832116ad 0x6340c2893902db 0x4f401b84d1032e) (w 0x16ec359845508b2 0x5b201bc13b0ac6 0x4ec2b186b308b2 0x21ba09ec1591272)) (q (w 0x5b61948159803a 0xdc2b185bb0326 0x7441f4185827a 0x151c1ad815683eb) (w 0x7427089eb1022 0x1b2c0ac85630d66 0x4f42b1813b0d66 0x2b42a3413b806e))) (q (q (w 0x1f2c27089eb15fe 0x5b40c6813b05a2 0x158c2dd86b3030a 0x532056c13d006e) (w 0x131c01b84c90652 0xde2b185bb015a 0x8da056c6b3165d 0x1b2a09dc12f14b6)) (q (w 0x147c20d813b06ca 0x3c057813f0166 0x11640c3818f015a 0x1acc35189390ac6) (w 0x165c01b852709ca 0x18f41b286ce815b 0x4ee0ca87cc8167 0x262056c01d015a)))) (q (q (q (w 0x2262b581770112 0x1a8c05589b30f35 0x1bec18082ff0d12 0x4bc1d98293056e) (w 0xc416383630386 0xc2c0cb8a3f1492 0x4fe5b98c20827b 0x78c2b585b310de)) (q (w 0xc2c09e836b184a 0x299455b414d803a 0x7dc3e5820d15ea 0x30bc182822f06ca) (w 0x3c00586a3021e 0x56600e87cd059e 0x27aa0b6c4050a29 0x137c290835101c2))) (q (q (w 0x1f2c0c787cd030b 0x5660a6801d02b2 0x2a0c19689950779 0x8341a880f31416) (w 0x1f3405684df0a42 0x3ce00e81590f96 0x166c15f8b73167d 0x137c2908351020a)) (q (w 0x2b40acc7cd0d46 0x740a680f30f96 0x2b4116815881e7 0x5ba0a6c0f3003a) (w 0x740a680f30112 0x5dc5c580c08113 0x2e2c00940c186c6 0x2dcc181859b074e))))))) (q (q (q (q (q (q (w 0x63c0c282cf021e 0x1a8c290820d0182 0xc44056814d0112 0xae416b408981e6) (w 0x30840878c2e8183 0x1f2a079c2c70c5e 0xc4407940898112 0xe3c0a240f38d46)) (q (w 0x139c0878303016a 0xc8a05ac6a3059e 0x53618883a7124a 0x3425284a3050d) (w 0x16cc2db8515077e 0xf2c52241598ade 0xcfc1d7825e82df 0x16dc1b641858756))) (q (q (w 0x53434a8ac30d96 0xc4408a890503d6 0x96c0ce808a831b 0x6ee0dd8311170a) (w 0x145c0e1c4a30ced 0x16cc2db85b916fa 0x6140ce86cf0ade 0x3cc07280b50286)) (q (w 0xc440d0808909d2 0x2b44db8147073e 0x4bc0dd82fd0116 0x1e940a181850766) (w 0x3cc07280b5031a 0xe7c0d0808909d2 0x2b418889b7028e 0x1f440b787d28377)))) (q (q (q (w 0x183c304822d8f92 0x2f14315808b0c26 0x7940ac83011782 0x6ec1d383230512) (w 0x1e940a181850d46 0x3cc07280b5031a 0xe7c0d0808909d2 0x2b418889b7028e)) (q (w 0x2d604480030f9a 0x5b2072c1710111 0xf02079c59b0a4e 0x3cc5588b730c4e) (w 0x1a8c29384b9080a 0x78c09f41478b36 0x2d404484e90616 0x2f543e8413f81ca))) (q (q (w 0x4fc3df80a10f7a 0x39405a80890b36 0x15bc5be85710a92 0x85c3df413f815a) (w 0x22405087bd0fa2 0x63c05a813f01ce 0x4fe25e808a81cf 0x22c31a80431201)) (q (w 0x9aa09fc0e7027e 0xcf416d89f7034a 0x2845be86410d9e 0x4f40c780ad027e) (w 0x22400180b501ce 0x2d4073813d0f7e 0x1efa09fc0890006 0xc05a80e7027a))))) (q (q (q (q (w 0x6bc3e941598112 0xa3c13287d90bde 0x16420081d30412 0x13641b482d70e96) (w 0x13bc1e386850d02 0x12244b181ab09e6 0x1ef43e48b7d0f6e 0x2840ac84e90f8a)) (q (w 0x4fc2a4856f0ae2 0x1405680e7027a 0x1604480b50006 0x315a02cc4d509dd) (w 0x2aa403d83bd065a 0x149c0088013001a 0x1304161808a80f7 0x39400286a30ade))) (q (q (w 0x1b24315876881cf 0x22a09ec08b0896 0x4f43e8813f8c1a 0x1a4c61080a10f7e) (w 0x3cc0a38b730ae2 0x2df42cd8afd0972 0x1429387bd01ce 0x13a405a80e50d46)) (q (w 0x2e4a002c0ad0112 0xc3c240898d46 0x65400240ad90fa 0x145434b85fe800b) (w 0x1a5c28a40b58d3e 0x1264008841a81cb 0x4f6616883481cf 0x51e55486df1421)))) (q (q (q (w 0xda0acc3bd0419 0x6543d240378b2e 0x6162ce811682db 0x10e421f813f07e1) (w 0x2bf42cd856b06be 0xcb40b683410022 0x4fe2938037032a 0x1f440b6c1ad11f9)) (q (w 0x2843e087bd0f7e 0x8643e5818f000a 0xeb41b183af039a 0x10e45c583d906ca) (w 0x282c0ca8045009a 0x13620685270982 0x1b1c09ac6890269 0x63431d809e831b))) (q (q (w 0x13420685270ade 0x45a026c13f08a6 0x136026813f8012 0x5d60ba84a90129) (w 0x14520d0c56909f9 0x14520d5c68f0d36 0x1e2a0d7c3bf0782 0xb3419541bb8dc6)) (q (w 0xcfc54d861483a7 0xc5c10c821d055e 0xaf43408bfc83c7 0x28e411f8204842f) (w 0x29c16241a98352 0x2f8417d82f5007a 0xf60ec83731116 0x1e1a053c63505c1)))))) (q (q (q (q (q (w 0x2b5428d421d8dc6 0x137c3518109066a 0xfdc212423f8a4a 0x19042f14257891e) (w 0x152449885ce84bf 0xcf427982658d02 0x40c499426b97fa 0x1b7c3c542898a52)) (q (w 0xace2cd804e851f 0x140215bc597009d 0x30c49e40d781ae 0x238c27642bd84b2) (w 0xb0e20782d4857f 0x8bc12682551739 0xb562ec8500858b 0x19ca16ec3dd1619))) (q (q (w 0x95412682c50536 0xb7616e8b14849b 0x1e2a17ec5a116ad 0x8da086c10d0222) (w 0xc12088cc2f059a 0x159434a824d0422 0x67404c86c90ae6 0xecc458812f0726)) (q (w 0xc44157833d069e 0x1a8c0228116833b 0x3cc21c810d0156 0xcb450880210a3a) (w 0x148c26f88eb0ac2 0xf8c0d08a108043 0x68626f859b0b2e 0x22c45a6846105dd)))) (q (q (q (w 0xf7429186e708ca 0x2ee428e424d95da 0x23ac01085611422 0x2242010c52309be) (w 0x2bb40188021049a 0x8643c8b9907ba 0xe9c2a086cb1481 0x267417f85a70d2a)) (q (w 0x30fc427831302fe 0x2c8c0d084111122 0x1494351833515f2 0x23f441a41a189be) (w 0x34c3c587e90342 0x1f740658bb911a2 0x69443c80b70062 0x14944f58c2a8343))) (q (q (w 0x54c43c84df0342 0x119411d88b0849b 0x2734405423b8dce 0x21b43da84b30476) (w 0x14041e282d50322 0x68453484df0a4a 0x93444888790042 0x68637388908043)) (q (w 0x8ee25184a70a2d 0x1f72126c10f1429 0xc428040218042 0x1f742928bb9006a) (w 0x103c4c842d589be 0x2ee43ee42ef8d3e 0xc3629287dc8603 0xc401a84df0a02))))) (q (q (q (q (w 0xca6544889e8643 0x271c54a83c511ce 0xb4413887dd0a4a 0x226426f81a50396) (w 0xc8443c802105aa 0xd454a42d590f2 0xcc652088908643 0xca219dc5610aca)) (q (w 0x169219fc899034a 0x126c253843f041e 0xd1c19f8a230c16 0xf5c27f833b065a) (w 0xd41e284df0642 0x32c3ee420f861a 0x1a7c28d84150f16 0x83c27c803509be))) (q (q (w 0xf1444c81a50652 0x8643c802105aa 0x82107c1a511f9 0x2242010c0350602) (w 0xc064e7820d08ca 0xc8637486e71331 0x20d4351824d0339 0x69413882db11fa)) (q (w 0x21e416a8031016e 0x22442bb87e914d2 0x22c4106850109fa 0x8418084df0642) (w 0x25dc427402190f2 0x21e41868020833b 0x9362718aac8043 0x84441801d12ed)))) (q (q (q (w 0x22c40d087dd02a6 0x860108883003a 0x13c427783c50519 0x6862cb8b5682a7) (w 0x35a138c40b18ad 0x159c27f40d787be 0x138c06784fe851b 0xb5631f8136819f)) (q (w 0xb6e22884590af9 0xc0619684050019 0x28a42d0830d8a36 0xc8608984df1416) (w 0x26d2194c00901c1 0xeca196c6a30226 0x130c56541d383a6 0xa8c19182928677))) (q (q (w 0xb0e34f82c28527 0x145219fc6370151 0x204a1a3c4df0a4a 0x1a8c5674349988e) (w 0x2aea1a7c52b0697 0xc8c12243539466 0xdb60358ad286d7 0xc021bac45115a1)) (q (w 0x180416143799746 0x147c09185148587 0xe5e20a8b0a871b 0x1a8c167810f0609) (w 0x19c204822a8733 0xede34f85188457 0x151a194c00f0651 0x2ff2019c4fd0066)))))))) (q (q (q (q (q (q (w 0x93c13b43bb92ae 0x1894458424f8666 0xcce36d878a84ef 0x97a147c28f0f19) (w 0x97e0e2800d07ce 0x1f2a1e3c59d0a3d 0x6c446417182e2 0x17721e4c4f50037)) (q (w 0x159c19443cd87c6 0xf46270850109fa 0x18d40548ba7014d 0x5d6140817487ab) (w 0xcb202fc56b00bd 0x14b4475432d8b3a 0xc1e351830687af 0xcea15bc4e5056d))) (q (q (w 0x149c138433b8c1a 0xf8600288cc84e3 0x79a16cc68905b1 0x1a441cd41e7845e) (w 0xafe1e582be8737 0x1420cec6250339 0x14633a85f704ea 0x12b21f5c6db113d)) (q (w 0xf6403d43f1897a 0x179c13882c3064a 0x2243d0407b8cc6 0x812044c3bf0782) (w 0x41c00a42059462 0x3540b442c381fe 0x18d44f989bc864b 0xfde0668b3a87eb)))) (q (q (q (w 0x7140e083a100a1 0xb842e1869f0bea 0x106a028c6010152 0x16ec59885150982) (w 0xb86349868908a2 0xe8c492808d046d 0x109a046c303059a 0x11ec48e42cd87e6)) (q (w 0x15b458143a1886e 0x13842b08af08747 0x9de0ca827687f3 0xff64a8844511f9) (w 0x9de3f88277111d 0xb1c06a80c90265 0x136426d80d08833 0xda2068c4f309de))) (q (q (w 0xf2c2798bfd08e2 0x9260f6824886d3 0x78220dc9d315c9 0xa44a341e1855a) (w 0xd3a156c697161a 0x44c046434f91c2 0x2952046c3950d46 0x8a41a440e581ca)) (q (w 0xa4c4cd832a8453 0x27e21a4c2af06c6 0x2a0443d44219202 0x7460e88204884f) (w 0x2cca102c0430d91 0x4ec21344298186 0x7f626381fc8277 0x8a2041c13b0105))))) (q (q (q (q (w 0x9dc3ed442786c6 0xadc1598010885b 0x102c29380e48567 0x41c1cb40e58d3e) (w 0x7e613d81f8856f 0x3b633d80ed0ce5 0x19ec07684350471 0xdcc1394239855e)) (q (w 0xe1c47c864f03ba 0x9ce204843683bb 0xae01584651119 0x2c4213dcb011309) (w 0xeca1b9c0c901fe 0x148c19042a7854e 0x74e0e982008643 0x806303840b0c4d))) (q (q (w 0xe5e202859b0959 0x102600281951375 0x2bca217c2ab05a9 0x172219c3ab0762) (w 0x684180405d9786 0x1a8c293810f132a 0xcac31f80f6821f 0x11441c7812f0726)) (q (w 0xfae1f5889c81ef 0x19e433b86370c31 0x10245358868886b 0x5dc1b184208877) (w 0xc4448444438616 0x10243708416888b 0x105c2048330882f 0xb5430380f68663)))) (q (q (q (w 0x115c33040f78986 0x245c21c860700c2 0x66c09984cb0cee 0x2e445b1890709ee) (w 0x12040e4863d01ee 0x29f453f815f0c8e 0x110c4d082450766 0xd8c5248a3f0692)) (q (w 0xc2c163833102ee 0x10ec204802b0452 0x148c08c830480c3 0x2428081f70a62) (w 0x4660e58031006a 0x66c28081230609 0xf7c03e802d03ee 0xe6409d407d8012))) (q (q (w 0x4ea091c1f708ae 0x28a409d4115822a 0x19842538123022a 0x1f404084cb0cee) (w 0xe54303811904b6 0xcac09780f70726 0x1a543498689071e 0x21f419a819a80fb)) (q (w 0x19ec25d84cb0b4e 0xe4c1b5839500fa 0x1acc1c7832b01ee 0x1b3c2bb801d0d92) (w 0x1f61d4812f0c7a 0x2062d384bb02d5 0x62408ac1390fb9 0xcac07b807d1722)))))) (q (q (q (q (q (w 0x1f6097863d071e 0x1f207bc01d0275 0x10ec03082d10812 0x2e240cd407d8056) (w 0x7b4039843110a2 0xffc07684cb0492 0x18f403e83110c26 0x10ec204812f0656)) (q (w 0xe4c1ca838f0056 0x115a03ec3930646 0x102409c40ed804e 0x7443d41198fba) (w 0x4ce35183208247 0x2c2400780fd0865 0x1a2414c80990a86 0xc4c1d981d30656))) (q (q (w 0xac03e84450232 0x4e6566880881fb 0x18ec2a1815b0af5 0x4cc057814282b7) (w 0x2be2a18a650aee 0x3dc057815b0d91 0x8da057c2990132 0xe6a057c0af153a)) (q (w 0xb64160842f17c6 0x1a8405786910d66 0x10ec20480fd0c0e 0x132c04940af8056) (w 0x19e418481730096 0x7cc0ea8699050e 0x181c350835d0cb6 0xecc18981188127)))) (q (q (q (w 0x2bc015807d0546 0x3f61898114815f 0x7cc2d2840b01ed 0xb5a08cc6070cb6) (w 0x1174035812d016e 0x1a7415c82cf0602 0x171419e863b0d82 0x14ac35181090a36)) (q (w 0xc0c2a08bc480d7 0x4240f8806b0102 0x3dc351834f11c2 0xa8c08a831302fe) (w 0x10ec20483230232 0x18401580af00fa 0x1a6407e841a80d7 0x94c5f486730d16))) (q (q (w 0x1024035860d0c6a 0x1f403082d10876 0x2bc19182a306ca 0x1174056406b8056) (w 0x37c22f808d0216 0x18d419d82390336 0x11cc01c8bc100ce 0x92c1bd81e70126)) (q (w 0xc44309814d03ca 0xc8c1ac82a300d6 0x10ec20480af06ce 0x1f4015806105a2) (w 0x1861f3800c8073 0x2862035c27b0451 0x1384146407d8206 0x2361c186268103))))) (q (q (q (w 0x130425c834104a1 0x2b600882508127 0x2be2b28573028d 0x8a207ec3610451) (w 0x181c5a241039342 0x4562028b528217 0x46629883dd04c5 0x24ea06ec0dd0451)) (q (w 0xf3c4024133898a 0x8a209cc1391582 0xc64114414d8596 0x5ae171822882b7) (w 0x8a20b9c2e70451 0xd5c114417785ca 0x36606c82288337 0x8a20e9c2e90451))) (q (q (w 0xb4407041d585d6 0x326064822881c3 0x8a206ac0d50451 0x6fc11441e7862e) (w 0x7c61878228837f 0xdba0f9c2c70451 0xd6c11441f785a2 0x7060e082288473)) (q (w 0x71a0e2c1c50451 0xb440e541c785a2 0x73616881cc8397 0x8a2124c9b90451) (w 0x271c114424b937e 0x94e4d5822884a3 0x131c3270451 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,139103321989303),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,1008886589873487968),(11,68010047270111171421732997),(12,441397847418920998),(13,138554573062240),(14,2072663),(16,11073994836),(17,16107962464),(21,16107708528),(25,41542878107970445643222130851709100166),(27,1139534415481471191),(28,1139516820878655560),(29,74357830281905344559308966),(30,140212619958855378489810073670331843026948),(33,76473450484232698465886397),(35,65289927187904617560219783),(38,42041399441233758642840394191246385298),(39,9076798002144061571207),(40,4888650045273899197649841059971253),(44,116004651442196),(46,138553096519884),(47,1139532216055480416),(48,1031444175261311109),(53,534855084593248318369779728436),(56,9335137994713458876569),(60,1139536614907035805),(61,8892371100951109099721),(62,7969961827575153287321),(64,986407079945412756),(65,1753174),(66,105015575683230),(67,8265145769249046364316),(68,65289927048272686871511094),(69,1966232),(70,70125999554385140944257157),(71,9335137989218249908424),(73,8302016733900569125010),(75,8265100717857529208985),(76,1139543211641413806),(79,16107970753),(80,810733705034899477),(81,7121132315977137430549),(82,1966272),(83,1139543212379906212),(84,1085497268072390852),(86,981900731069595794),(87,1139542661952872654),(88,9335097462319832858797),(89,1139543211641413805),(90,71939609662750368669941926),(93,9335083946570933510313),(94,103907406004244),(95,454892702778236933),(96,98410317651988),(99,12952797214),(100,84122639949876),(103,990910679572979859),(104,32039928803546089866297350),(106,84122639835188),(107,7969952822025367265413),(108,117108257234996),(109,8449599696438547423365),(110,117108525670452),(111,6641530511650326749316),(112,5756068780064155664437),(114,71939646596775861007605961),(115,8486484173537817460935),(118,932327046280978566),(119,1112516666678870180),(121,9076811512392852299977),(122,76471642491625597457072272),(123,16980295873),(124,8892393616748611764393),(126,106115556941876),(128,626466576952128180762808254664),(129,846777896961876020),(130,5132016674271986428058218142269592),(133,8892402627247341117606),(134,968361341193584766),(135,8302003219252859297939),(136,74356059178275094559817878),(138,65289927291497307480203399),(140,574473397349116154739277758617),(141,123157517164598),(145,139103255052384),(151,106115691372716),(152,36874525164759746403885085),(153,9335137992517187469517),(154,1130522268155822230),(155,8892393620597171101872),(156,1376296),(157,14362878038),(158,16107618358),(159,6715326495144419672197),(163,131956026753228),(165,8892199942722308972713),(166,12013690932),(167,123709286785108),(168,105007723020336),(169,76473450452639872719429652),(170,4888516330822665503396764843049092),(171,102265185853589),(172,76472860093849492270399620),(173,106115288473652),(176,9335137994715203707037),(177,15101075582),(178,9335097462319430082761),(179,105007051874342),(180,7121289988698641997972),(181,846777896962129972),(182,454893802491289620),(183,486445391383535689),(184,14363033752),(185,828760198978109492),(186,122608365469839),(187,846777896961998900),(188,1139543211641315502),(190,8449514115399096279176),(194,557140423225784329681402740870),(198,76473265944738765915865238),(205,106115557187636),(206,2064576),(207,702630816807034901),(208,9076811514592278274198),(209,123705326305308),(212,463926289976598566),(213,999917878962077875),(215,74357129233564148096352388),(217,454892702778163205),(218,10773348923201055662084),(219,436889300593090577),(220,9335137994716411928769),(221,80273342496833),(222,15033958496),(223,92919806599220),(224,125905424130100),(225,8892393607403165769904),(226,125905155432500),(227,774711505958502453),(229,1026913085091250229),(230,1026915284114505781),(232,247725470450524196),(233,846774597487591476),(234,846777896022474804),(237,869294790083526686),(238,572013781216280623),(240,132503634845841),(241,569512871483514114816647397512),(243,106115288604724),(248,101717107744820),(249,12282388532),(250,139102583783488),(251,7084401006900166230069),(252,1035932929870848134),(254,4888630234908171157741309091389609),(255,55617081744409742328144007),(256,72846304000439192561197189),(257,495452588557656105),(258,76473782548159416604680385),(261,8449599694789079015577),(262,1139534415213011140),(263,90713400713236),(265,8449568167941815607444),(267,3726625148993387438100),(270,864771401797632127),(273,9335043399330276221076),(274,9335137999663073304749),(275,139102986657980),(276,1474612),(277,69218862422775455957721223),(278,8486529204582798426197),(282,8191322753158112985223),(283,12483674284),(284,139100906020916),(285,1076479072627450006),(286,626467786025566774630070681732),(287,69521167687169556727668870),(288,8560320698774204096645),(289,105559559241758),(290,9335137994714801250492),(291,9335138000214372655293),(292,846777894210412596),(293,7969952822025031721012),(294,972894630655205523),(295,12819341489),(296,968391031027605556),(297,76471494895106076275408948),(299,463924642991120452),(300,382841706011574301),(303,76473007717344430653874309),(305,139100905914420),(306,9334899233558557777988),(308,423364206113579034),(309,76468284715774289694400532),(310,9335137994716411928752),(311,8560262142083443753095),(312,8892371098751414640836),(313,70125667467950870096281735),(315,16912687228),(324,1013428126947205273),(325,76473781926588440723759145),(327,131951194325124),(328,626470506366942365417737789616),(329,1139543212245393585),(330,1085487370991116421),(333,8892407130847169839230),(334,277330607695589446404865884176),(338,1139531664151920805),(339,7121298999747529777321),(342,4706086068968265568331064403099785),(345,74357239914028594649202823),(347,8523368657784918974599),(350,382843356084346909),(351,454914145604149284),(352,9076883578784056991945),(353,8265109703064537825376),(354,1085495068981567653),(356,15033409632),(358,109406306467848),(361,8892393620597372477615),(364,76473819441645366543835308),(365,1135030266232430748),(366,4706086069875033720009534223843460),(367,414377898989232148),(368,621515421257923492424256774349),(375,8523409190731657134287),(376,619042864544620918604867977370),(377,2150098843603716459575852614696964),(382,9076784491345179041942),(383,855785096552431766),(384,981902929958609095),(387,7932955736241568268441),(390,609132393755537921765214331030),(397,623994622598536329341751165000),(401,139101174472878),(402,7121289988698641997957),(404,810733705035423879),(405,132504104681649),(406,1013428127954034847),(407,1139548159443722414),(409,80273342496893),(410,999917329071923353),(415,1085494519158907076),(416,1013429776953188487),(418,1031424932129742981),(419,9076798001594171441305),(420,9335137974922451001521),(421,8191327264458147291289),(424,1139534415213011077),(425,463924641380319239),(426,7933059319581075726472),(431,999917878961578119),(436,2211045120614873819911350741155844),(438,950370032562618505),(441,64987179224165797961343123),(442,123160269267102),(443,1139548157296091301),(444,5132046386948807724935747141689520),(447,100059920719903),(454,9076798001593970114713),(456,9335079424828760301736),(459,71939388270291888180371598),(460,968375087236694163),(464,574473095154568256077478568134),(465,8302007727800288780421),(475,8523395679932775022742),(476,124809201172684),(477,3984951630217771253780),(478,108311694327940),(479,109411205955716),(480,116008275722372),(481,124804368744580),(483,74357239909522245437087894),(484,16913400032),(486,71335183677961896652873934),(488,66196658576715274691739783),(490,76473450461726246140805320),(491,1013427028241260745),(496,1013416031312379934),(497,1031444175731146949),(498,16913268832),(501,16913317990),(502,70126147164368727669645445),(503,1026932878649892996),(504,72846562295392469364818062),(506,9335137994714465665188),(507,990910679572783251),(508,1031448024424554697),(509,1040457422299799716),(510,262463237633904823839481896966),(512,14905446626656480772125),(513,1026935627428962436),(515,15101075486),(516,15101075639),(521,609136323133350497794323972231),(524,74356280539203979544043669),(526,1035945575865442438),(528,76473450412164107768078504),(531,139101174472756),(532,382838957366747165),(533,8265100695865148883040),(534,2064508),(538,596759038508259498279524761768),(548,454896551404675113),(553,112709740839044),(555,113809252466820),(557,611611296037914189755713912985),(558,120406322233476),(559,76473450452711899523522708),(560,1139531116745236676),(562,1966177),(564,55531042119757),(565,8892402629996657107120),(566,463901001746030614),(576,76473671809121789301661864),(651,999917878962077846),(654,1013428127551529110),(730,9076811512392852226198),(764,8412688192242479177875),(802,1080994217999302828),(803,125359158239381),(804,138554572243041),(811,1823994134176776196),(816,131407076245678),(853,9334921795540850835510),(892,1787965337157812228),(893,869298094524981415),(894,1751958533056086060),(910,139104060145843),(927,1783483730447679532),(929,1819512527466643500),(938,1026900988382969956),(963,864771401797632064),(964,1134987379439861884),(965,80273342496894),(976,819735405523927094),(994,67),(995,8892362091552025682056),(1011,106113140768796),(1016,16912449633),(1024,833250047998459944),(1046,16913006656),(1069,72846082639502610793832584),(1072,1026930674659663941),(1075,977365238222078024),(1081,549710667369995835210221011076),(1098,1026940575633997924),(1105,131956428759136),(1109,65289853400911829846261893),(1121,34088551882774),(1123,7969952822025367224453),(1124,7969952822025367494789),(1125,139104798736604),(1127,1134975282261262366),(1138,8707894651363880632489),(1140,9076811512392851906713),(1144,1013428127148531847),(1146,1112492474403037332),(1149,7969952819276588228756),(1150,30240126828564),(1151,1139548157295566941),(1152,1139543212245614780),(1153,262470492037476332793191841836),(1157,968384434159108228),(1158,1139548159443738805),(1159,990910129817165977),(1162,16912449601),(1166,574473094970082798742581878982),(1167,1139543211641512124),(1168,1139543210634780829),(1174,72846340790327503502999688),(1175,86321931223104),(1178,9335137999664684245200),(1182,46733808001044),(1183,131407076188334),(1192,32989040255012),(1193,1966145),(1194,34088551882790),(1197,454892702644117542),(1199,8412616123095850721344),(1201,414377898519330836),(1207,495452588020785190),(1211,2064449),(1212,30240126844950),(1218,972895731307806868),(1220,8892344075504718643407),(1226,972895730301067411),(1234,56826302738913760392159300),(1239,1245309),(1245,2064536),(1246,1139548160853319868),(1248,1022420481855627428),(1249,108307264643080),(1250,1008928926910234782),(1252,8302021240249378193558),(1255,2064624),(1258,9076622342514455814294),(1267,65289853477490068022427795),(1268,12953042972),(1269,9335065929974743187604),(1275,382843355748802580),(1279,81919321194564),(1280,9335047902374241239068),(1283,463924642386993193),(1284,65289669037080275546341511),(1285,1139528917520589001),(1286,981897982156210240),(1288,119860593524862),(1293,262463237744553761983627837444),(1295,90712461066248),(1299,869298094457921684),(1302,463909248687333417),(1308,59380540940324),(1313,2064481),(1319,9335043399330074755220),(1324,108312969494662),(1326,76473450488747290592059524),(1327,15301640289),(1331,7932969250889076744342),(1333,13422567496),(1334,14227873876),(1340,463926292661215268),(1345,7969961829224622252167),(1347,50583642480708),(1348,56631627382820),(1349,463901000940683272),(1350,463926292258414633),(1352,70126220906306276918108296),(1354,68916741670855888258367620),(1356,1139543212245352635),(1362,1008926177124515936),(1363,1130504673687797908),(1365,574473094970082794893887996036),(1367,67103352950434537419497510),(1371,1067478469435760772),(1379,1139548160853319900),(1380,454910296508121096),(1387,4990042280206309504225034221305990),(1389,1139531665762721980),(1390,68915560935102388437680260),(1392,9076770979996407218326),(1396,307042983687519092713074475045),(1398,1031445275377049801),(1402,1139540463198052540),(1403,8892393620598513279152),(1405,454914145604149268),(1407,990910679573217413),(1408,7268863942938726662278),(1409,8117540287063193264261),(1410,8892344075504718635209),(1414,70126147096801536703266948),(1415,1139540463197888669),(1417,8449478083853298245780),(1418,8449581680390569533588),(1419,9076770979996205965462),(1420,4990027427041568971481623584555158),(1421,495452587550908438),(1422,1080994217999245484),(1423,8191327264457945718919),(1424,9335137996365948010660),(1425,9076770979996205637767),(1426,9335137999112780685444),(1428,1139528917520195737),(1429,72846340893922941463986312),(1432,1130525566757953671),(1433,32989040254996),(1435,8449599694788474871961),(1436,968373436022988947),(1438,1031441426146336915),(1446,8892362086054467592393),(1448,1049465172316979241),(1451,9076798003793396162710),(1459,463926291520200745),(1460,586853704731496090487578239174),(1464,1013430876867518665),(1465,999917878961954963),(1470,119860593524888),(1475,8302034750497363517593),(1477,139101979844796),(1480,76473265962750964663812252),(1483,9335065929424987136153),(1488,954875284611965093),(1489,9335137996365679403184),(1490,1139534415213011092),(1493,454892702778335252),(1496,15302656100),(1497,8892344075504718618825),(1500,968358042658701438),(1506,139104060407987),(1509,864795044384989340),(1513,990909029500002437),(1515,454892702644117512),(1517,74356870835014338048475289),(1518,463904850171043881),(1520,463901001410486280),(1522,959372835650085017),(1523,954875284611965077),(1530,7932955736791659626649),(1531,1035941177416278183),(1550,1013409976011898910),(1559,74356059178275094828253334),(1580,123705326813214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1964642 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a213dc9c10451 0x299c1144287934a 0xa665138228851b 0x8a2163c5f90451) (w 0x232411442cb93ce 0xb565278228859f 0x8a216bc4810451 0x2c4c11442e3966e)) (q (w 0xb9e580822885cb 0x8a2174c90d0451 0x2e5c11442eb9672 0xc261688b0c8607) (w 0x8a2185c90f0451 0x2f941144097812e 0xc5e4ea8228861f 0x2f2a18cc3450451))) (q (q (w 0x1aac114432185a2 0x5f60be8228864f 0x552050c2d10141 0x88c114415585a2) (w 0xcc647a82288447 0x8f2038c0710451 0xe44114423d85a2 0x90612082288677)) (q (w 0x8a205dc0bb0451 0x116c114414b8296 0x4161688104868b 0x8a2152c2a50451) (w 0x78c114417982f2 0x37e16880de83c7 0x8a20b4c1690451 0x2b7411440cf819e)))) (q (q (q (w 0x9361268228869f 0xf4212fc25f0451 0xb44194435785a2 0x14602882288653) (w 0xab21adcaa70451 0xc9411442ad85a2 0xd7620c8228864b 0x8a21a4c3490451)) (q (w 0xb4416e43618842 0x8a61b9822885bb 0x6ca08cc2d10231 0x1d0a0d9c3d3127a) (w 0x1c6c07d8381070a 0x2a42003c0070cae 0x150c0a240fb8a4e 0xd8e505882c85a3))) (q (q (w 0x10240878a0b12ee 0xd8c5058914821f 0x10241b186e90812 0x16ec264819886c7) (w 0xe8c5e9800d0b2e 0x1a8c0798527065a 0xd8e1b1840909be 0x1e2c36d81590f11)) (q (w 0x149c26f8a8306c6 0x137c1eb410f821e 0x145c019801282b3 0x2bfc06f80e10a3a) (w 0x56426f85270d12 0xd8e5d9828e8067 0xacc08b81a10619 0x272400841a18a4e))))) (q (q (q (q (w 0xc3620685270a3a 0xcdc58e86cd139d 0x51a0a0c1410462 0x2ecc0a0854716e2) (w 0x13f41de830d0a26 0x149c0d0868915fe 0x5640878aed09be 0x165c0198b568283)) (q (w 0x33c055851d0026 0x3e0ac8527001e 0x137c2938aff06c5 0x3c0a0859d11e2) (w 0xef4083830c801f 0x149c5e980cb09fa 0x292019c15909be 0x2ecc019800f031e))) (q (q (w 0x5060ac830d0a26 0x5043c5818f0439 0x3c06685271606 0x5ec0d041418066) (w 0xcc00780cd0282 0x13fc0ac810f09be 0x3e2007c4df0a4e 0x3fc4dd4033855e)) (q (w 0x15a42b080130a3a 0xd3a066c00f0ad6 0x3b207cc3ad0066 0x3b627d843906be) (w 0x43e007856b139d 0xbbc007856b07d5 0x10b20a0c4df0a4e 0x3e418f41598db6)))) (q (q (q (w 0x202c236834f03a6 0x13a40ac88350042 0x216c21f83970cd6 0x24022804b01da) (w 0x334007856b022e 0x3a40878b4d098e 0x149c202859b0a3a 0x137c07986a30d1e)) (q (w 0x231c22b40f38282 0x3b620284df01da 0x3c29380f311e2 0x166c08784c7019a) (w 0x3cc58f80ec81e7 0x33400785270b36 0x15a402e810f098e 0x3e007856b0ac2))) (q (q (w 0x1762b1856f0601 0xbbc28e84e70099 0x74a026c527032a 0xfd423d869517ce) (w 0x109c48089bd048a 0x1a6c0a681a0819b 0x2c9410640ed8d1e 0x3ce0078af506a2)) (q (w 0x1fdc440832d1065 0x7d207cc877111e 0x1441e87ef065a 0x2b6c27e410f983a) (w 0x2c5c17e805f154a 0x44c26f86a30646 0x50429287ce8283 0x21043f988711052)))))) (q (q (q (q (q (w 0x3e607c810f10f6 0x20cc42683e1111d 0x76a07cc0f9003a 0x60c3d8410f800a) (w 0xe20a0c20900b6 0x20a440481410dbe 0x4420a0c10f0fe6 0x1a8c0898311054e)) (q (w 0x21ec3f988290646 0x233c0018141021e 0x984133824301f2 0x9741be838b070e) (w 0x4840b940f986e2 0x2aba087c1ab0a2e 0x1a089c3f30bd6 0x136c17c82f506a6))) (q (q (w 0x3c417c41218d0a 0x18342ee40f183ae 0x11020a0c3d90c6e 0x5da0acc60d052a) (w 0x34c1094173829a 0x5ee00e808281a7 0x183426f8183939e 0x2cf41b685310882)) (q (w 0x11dc2be41a187ba 0x12ec04983c883af 0x2cf42708477015a 0x18341e441db8342) (w 0x68404981db0232 0x2b2049cb3d09c2 0x239421e84790932 0x1a5c29883dd0c22)))) (q (q (q (w 0x68459e836d09c2 0x24c26f817a8233 0x12ec0c140938232 0x24c1718477015a) (w 0x2cf427084df0342 0xd0450481468127 0x82c1ee83f90ad2 0x35c59e828f00ca)) (q (w 0x75a08cc5310126 0x145c21c80af0a82 0x14c4083840d022a 0x741e440af80ca) (w 0xa3c08c80af0106 0x82c29880d7167a 0x2be1ee809301a6 0x110421b8065077d))) (q (q (w 0x290c164831a822b 0x171c03280110aca 0x82c23b84e9083e 0x183408a84bb098e) (w 0x24c0578b3d01ae 0x8f2032c3dd0a62 0xf0c21e857d00e6 0x131c03283bf08ba)) (q (w 0x2bc306811508ee 0x92c069820b01ae 0xf7459e85310126 0xee431a83cc80cb) (w 0x1b8401040938afa 0x34e52183e4815f 0x131c25d80930aca 0x18341ee843708ee))))) (q (q (q (q (w 0x107405783fa822b 0x13a4283801d05b6 0x24a057c5ad022a 0x18341ee8a0b08c2) (w 0x1b9c3f88119969a 0x2be05780830b5a 0xf940c1c56b0245 0x128c33c41a1815e)) (q (w 0x3840e38013042a 0x177458a802904aa 0xf74345868d01de 0xfe4263860d00ca) (w 0x1d2077c7c70ad2 0xab40cb8b15004e 0x183403283dd03fa 0x4c1df40758f8e))) (q (q (w 0x170c1fd82c10052 0x75c03a819c83af 0x15a4057818301de 0x4540d087c707f2) (w 0x9c1568b1480eb 0xb22013c3dd00da 0x3c08c888f001e 0x15f2036c0af00ea)) (q (w 0x1a5c03381410f8e 0xd5c58a845f05ba 0xf7403680090652 0x382036c60d00ca) (w 0x141434b84e307da 0x1941ee806d09fa 0x2cac008406d8c1a 0xc241e0814100ce)))) (q (q (q (w 0x36c1fb869709c2 0x1b430683dd09fa 0xf0425d822a80cf 0xf7427180ad0612) (w 0x12ec13940758c1a 0x57c58a40af8022 0x19c2ba856700ea 0x9c0ac407580da)) (q (w 0x1b4033856700ea 0x115a013c60d07ba 0x1a5c05680af0482 0x37447d8b150102) (w 0xf74013824d0c1a 0x13f4263809280cf 0x114c22b83c1086e 0x9c126860d077e))) (q (q (w 0x9ba033c06707ba 0xb3a036c0af0986 0x19a03ac2410d2e 0x9c03a83dd00da) (w 0xfe406940278c1a 0x9e1ee802708c2 0x5ec013852d01a5 0x98a013c0270a46)) (q (w 0x5fc2d3406785a6 0x1d6083804f162e 0x54a040c5290695 0x24e06182590d0a) (w 0x14542dd82e101cd 0xfc46140ad8d26 0x3140d9403f92aa 0x1040758a1a815f))))))) (q (q (q (q (q (q (w 0xbec01e81210032 0x16fc5468a2d0352 0x1f441c481d907a6 0x9c43ea87c10fa6) (w 0x107c36f802b0372 0x141c1da83c50272 0x108c50f4019800a 0x7645ee8a2d019a)) (q (w 0x1f4431a80a90fa6 0x1f043e483890796 0x4e4015c4e9078a 0x101c00280190116) (w 0xf62b7891e8033 0x2da2001c0030275 0x184c01982af06f2 0x131c2938037001e))) (q (q (w 0x17448f40338372 0x10629380370602 0x1a2434985b30a29 0x74a062c6c90d9e) (w 0x45c00580ab0392 0x19ac28e83970096 0x18ec5b48b7d01da 0x109c02080c50c7a)) (q (w 0x6e4019813917ba 0x3c176809f098e 0xe240c38527006e 0x16b407b8195018e) (w 0xebc5c5403382c6 0x181c138863b15ee 0x1f4c0268b7d0116 0x149c01b81870066)))) (q (q (q (w 0xce17680f7032a 0x145a020c00b027d 0x16ec27f849901be 0xd4426f8521031e) (w 0x65400e87cd0b36 0x77c068404b8ad6 0x31618e8138809b 0x13c2066c389018d)) (q (w 0x13540c780a10032 0x1a7c207851e8033 0x3a400c8bdd0fa6 0x1f2c2d680cd1186) (w 0x4e402581710b36 0x660ca87dd032a 0x18ac1b48b0f0141 0x16fc057816f06a6))) (q (q (w 0x156c48140af8576 0x6d400080d10aa2 0xd0c1a686fd0e4a 0x1edc050842911fa) (w 0x22a000c7d50f8a 0x2bc3e8800102c2 0x1f5424482bb03ba 0x1f2c3ee801903f6)) (q (w 0x65401987c90096 0xbd407c8000815f 0x17ec32f81cf00f2 0x1f442e186050bea) (w 0x122415d86b70b5a 0x9ac214400183f6 0x63c1e587b70142 0x1a7c2078001019b))))) (q (q (q (q (w 0x643ee80af0fa6 0x5c43e580330f92 0x1862000c04b032a 0xebc5d18677048e) (w 0x15bc31d86cf098a 0x2ccc05087ca8033 0x18ec49086cf067a 0x3343e8404b8ade)) (q (w 0x158c3598ac70143 0x401987c916fa 0x12e0ca804b0f96 0x1dc33b827f02a9) (w 0x642018ab7046e 0xeb41d783290202 0x4140cb835906ce 0x148407989eb006e))) (q (q (w 0x4ec106835109be 0x15ac00e80b3032a 0x6600080330096 0x2dc0a380bd1715) (w 0x137c29089eb006e 0x6400082bb041a 0x10a43db404b81ee 0x28203bc33d06ce)) (q (w 0x1f242b786cf0c82 0xcc02587cb00ee 0x51c2b182268143 0x43e580770142) (w 0x60ca804b0032 0x2e2c06782b30779 0x3dc10683510a42 0x15ac17486890d26)))) (q (q (q (w 0x660008427029e 0x1a242cd82ef0159 0x61409a404b8d26 0x3400983bf035e) (w 0x12c04f863b0566 0xba436786890d26 0x654213803305da 0x16cc03bc0370002)) (q (w 0x4c08b88728143 0x1b22056c011001a 0x1452057c9bd14ba 0x2bc34486bf0386) (w 0x5dc0e981e70762 0x2f60a684e7084e 0x26f4364862b0459 0x2f405585190d12))) (q (q (w 0x421384e705de 0x28405684bd0032 0x65401b80770ade 0x2ba055c2ed0066) (w 0x6ac0bb81d303ce 0x38c22b8b310822 0x13a400084270156 0x28405685710032)) (q (w 0x65401b80770ade 0xd22055c2ed0066 0x7e40f140af8762 0x79c0a581bf0492) (w 0x19e433b86350c32 0x145c11d840f015e 0x12f405580090082 0xcc17680a1015a)))))) (q (q (q (q (q (w 0xdc0008195084e 0x22c0c380770ade 0xf2c2ea4041832a 0x5ac0d287c90fa2) (w 0x1b3c05d86950c56 0x109c0f385b705d2 0xcc0ca80190002 0x6941fa40778082)) (q (w 0x1062db80408143 0x27fa055c2830739 0x7242e782d50d02 0x18ec44a800d0796) (w 0xba435989010166 0x22c21386cf0c56 0x640008041032a 0x103c2da408b80ee))) (q (q (w 0x61c33c81170c32 0xcac32e800b0012 0x114432281c9097a 0x18d404f400b84aa) (w 0x2dc16a82a50016 0x1b3c0ca803305da 0x1ad43498689084e 0x1dc000804105d2)) (q (w 0xac1dd400b8116 0x61c3dc87dd0fa2 0xbb4005809f1202 0x1dc09c8033032a) (w 0x104367862b0032 0xcc3e48001084e 0x600c8003032a 0xf2c143826504a5)))) (q (q (q (w 0x2e1e58b670007 0x24b200cc60701c9 0x11642bd402b863a 0x1034570403388a2) (w 0xb3c00783bd0586 0xc3c03283450596 0x137c292825102b6 0x65421380d28083)) (q (w 0x56c54a800905ce 0x94426f852501b2 0xbaa020c0830082 0xef407e819b05a2) (w 0x5fc128830b05ce 0x15f203bc0d902b6 0x2b842a08331084e 0x6240ca804906be))) (q (q (w 0x3640ad8107025a 0xc2c128847b0a4a 0x1dc1f480408117 0x10604182510116) (w 0x109c03bc2c904ed 0x5dc15c82f6813f 0xe2436d8277084e 0x20a4074817f0fe6)) (q (w 0x3540ad812d0212 0x88409c40ad9122 0x2b404f8248815f 0x23fc2ea40ad82b6) (w 0x71444283cb050e 0x5dc0b48695034a 0x34c06a815b084e 0x20c43880ad10ce))))) (q (q (q (q (w 0x5da056c1950082 0x53403b80bb884e 0x6540ad80150192 0x27145984077815a) (w 0x2212056c901137a 0x2b620880ad0006 0x4d41ba808705d1 0x21c405680878a2e)) (q (w 0x2b643488a3084e 0x9dc056840d010d 0x24bc083815b0db6 0x1dc448817f073e) (w 0x2212056c0410106 0x28b409c82e514f2 0xe3205ec1a506e2 0x88c34d8033138a))) (q (q (w 0xe7c49780d30176 0x56c1d3833102fe 0x4e402d8a8a819b 0x2f41f980cc819f) (w 0x56c1d381d510e2 0x25434b8412817b 0x14c0ba8281071a 0x81a066c415020e)) (q (w 0x73c0f7813900b6 0x2f444380cd01a3 0xcc40c887b102fe 0x56c1d381d5034a) (w 0x2f419380d2817b 0x219c04180770082 0x2f6056812b0252 0x56c0ea81a514f1)))) (q (q (q (w 0x22140e080ce819b 0x56c0ea81a5019a 0x6443d88887013e 0x336083828d1052) (w 0x252067c69902ed 0x14c20985ff050a 0x7540d280cf01a2 0x1ec40bf815b013e)) (q (w 0x33434f84150322 0x219c094812b017a 0x1044388107015a 0x4e2020c08300ee) (w 0x65402040778382 0x10e204ac6e70083 0x3fc295810f14b2 0x4a4043409f820e))) (q (q (w 0x109c14c835d0212 0x1eb2043c6a302b6 0xf2c14381b70aae 0x4e40ad8a5f14d6) (w 0x10404a8277084e 0x119402040ad8312 0x11dc0558434817b 0xecc0bf808707aa)) (q (w 0x18d454c83611722 0x2b40c480bd0692 0x1042d6808302b6 0x13a404a8277084e) (w 0x3240a680ba8157 0x64405540ad82b6 0x1494045806a8157 0x102035c15b01b2)))))))) (q (q (q (q (q (q (q (w 0x9dc213806b14da 0x227a045c083012a 0x18ac37088991472 0x40c0d286950d92) (w 0x8d408581af064a 0x271437d82810506 0xcec16b8033073a 0xd2412283610766)) (q (w 0x624043852b015a 0x5fc2d6842700d6 0x22c055846502b6 0x20c04a82770082) (w 0x6fc4858aaa80d7 0x1cc309802b02fa 0xae0ad82290a56 0x2ec443c800310d9))) (q (q (w 0x1c4213802b0dc2 0x56c13b85ad012e 0x1ac0208083012a 0xae370878a8007) (w 0xe020800308c9 0xc5a020c0c902e5 0xa7c0ff406b8212 0x9dc00e800280e3)) (q (w 0xc35b80d28007 0x18c09c4003832a 0x22bc05988b080c7 0x271437586e7025e) (w 0xcd45918b1705fe 0x41c41a88910d46 0x20cc0478830810f 0x22e41486e70dd6)))) (q (q (q (w 0x192204ac6390ced 0x24fc04a801b0db6 0x4bc1c983ab065e 0xfbc0ca808b05fe) (w 0x2714267854509fa 0x2c5c1ba890b0b4e 0x21c0278b2315c2 0x22408381950322)) (q (w 0x1b200dc17f06aa 0x26430985650c8e 0x8bc0e6807080db 0x1a8c08d40718006) (w 0x2240ca80870036 0x22415b817f06aa 0x264232401b86aa 0x151c0ab823301a6))) (q (q (w 0x1b1c0ca847d0022 0x228a043c19501a6 0x34c3638ab70c6a 0x2c7c0ca80871122) (w 0x41c096817f1662 0x1a2403a408789fa 0xfbc232808f158e 0x6540bf837501a6)) (q (w 0x34a03ac08709fa 0x73c4aa4089832a 0x169c20884a900a6 0xe2436f888d011e) (w 0x5fc06380891122 0x2260018107032a 0x814362816705e1 0x1a3c02981cf08ca))))) (q (q (q (q (w 0x1044254849b0d12 0xdd44e2857d162e 0x50c0448003032a 0x41c0c4817f0a82) (w 0x6c044807506aa 0x15cc2b2801080a7 0x2c7c04380d300eb 0x1b2029c19500a6)) (q (w 0x2234145813900e2 0x224444280d30dbe 0xc0328195110e 0x242c09a86e1010f) (w 0x226083812d06aa 0x4b4038806d08c9 0x4e2036c10700ca 0x22444c806d02da))) (q (q (w 0x21c0018065016e 0x4b41aa890b026a 0x14c0ca80d3020e 0x2eaa029c01b056e) (w 0x4e415d8985016e 0xef41df843d0c26 0xd540298755051e 0x196295800300ca)) (q (w 0x65406383891121 0x1c61898bf480db 0x21e2d185a11549 0x1e1a044c2ab04b5) (w 0x43d0408b8376 0x4e2045c08b000a 0x22c00a40958c26 0x21a00ac7890056)))) (q (q (q (w 0x28c001402b8b3a 0x22e29880d6810f 0x1a033c6c500cd 0xaa409c40078f8a) (w 0x2661578138812f 0x4e2051c60f0271 0xac409c40ab8c12 0x2ee1508138815b)) (q (w 0x4e2037c06f0271 0x1a409c407380e6 0x2f60df813880d3 0x4e2064c3150271) (w 0x7a409c40cd83ca 0x3460f68138819f 0x4e206bc2110271 0x86c09c40d983d6))) (q (q (w 0x37610c813881b7 0x71a06fc21f0271 0x7ec0e540e183f6 0x3960fd82b481c7) (w 0x2ba00ac3330029 0x230a073c125024e 0xe6400a40ed8712 0x3ea064c0c900d2)) (q (w 0x2ec11b40ef898e 0x25421f4097812e 0x18c02940f980e6 0x6c023842a80a7) (w 0x2c5c02f8aff09fe 0x20a435183130212 0x20a200dc4df032a 0x11e074810901da)))))) (q (q (q (q (q (w 0x2b82076c0691155 0x11c3f940fb95ae 0x2c7c03a88ca81fb 0x11aa027c4df009e) (w 0xa4c02785a7094e 0x314029404f8c6a 0x2fda004c00909be 0x2f40ea40538942)) (q (w 0x137c07d407581aa 0x1140248ae0817b 0x35606880c88093 0x3ee06880ab01bd) (w 0xcac081c4990385 0x1acc35a8515154a 0x41636486890d26 0xa443885250259))) (q (q (w 0x171c07182170062 0xc606b82c48053 0x18f438e830501a2 0xa404c83b3025e) (w 0x42418986a30006 0xa633180390246 0x364068823f1721 0x22438e8483060a)) (q (w 0xecc09780b30c7a 0x42418986a30132 0x6e292801a8113 0xc01482170111) (w 0xe420f839f125e 0x6c43880870cc6 0x147a014c12305da 0x1a4c182837517ee)))) (q (q (q (w 0x26f438e8b910066 0x221431a890107aa 0x24bc20f801b0052 0x5fc18981090072) (w 0xe7c33182ed0d46 0x2e2c05040298246 0x21c45c880c312c6 0x1f8c48085490c6a)) (q (w 0x2c5c01580fc8067 0x14942b9805f020a 0x240431a80030246 0xae4de86930d12) (w 0xe7c015892f0065 0x6243e7402b8006 0x81c02b829c8067 0xff405c82f312b6))) (q (q (w 0x2eac0e8834d0686 0xaec05f8449035a 0x14942bf83b680af 0x21c4134888709be) (w 0xff4061814903ba 0x222442b88fd12a2 0x4c2050c0470576 0x774200873f0d5a)) (q (w 0x6c406d80ab110e 0x1be432b80a1034a 0xfc46181cf01d6 0x314063806d12aa) (w 0x1f8c05f80570132 0xaec01588850066 0x222442b80291052 0x48c1cf80230cc6))))) (q (q (q (q (w 0xa644887cf0006 0x40c102849b068d 0x13fc36286c300be 0x2dc43884df0a4a) (w 0xc0918b330852 0xa8c1b387e3067a 0x21c060402b8646 0xc4c0848871185e)) (q (w 0xc01588290036 0x6e0918365067a 0x126c3f980470a2d 0x17c081804300fa) (w 0x21c429284ff0d8a 0x20a45998429016e 0x224400d868d0d46 0xd9c19187e30546))) (q (q (w 0x1f3c0018029067a 0x6f406980230246 0x30c2ab89628037 0x95c5744023835a) (w 0xa62df816f1512 0xd941d9817f0109 0x36c03481cc8057 0xce4aa81cf01be)) (q (w 0xa44480824507a9 0xcf416f403f8c6a 0xfc01983710766 0x1fa4274819f0aae) (w 0xc41a80ab0312 0xae04c80c50056 0x1cc03480e71529 0x29c05784df0a4a)))) (q (q (q (w 0x31404c802110f2 0x18c06a40338156 0x264019802b01f6 0x14c5b9402b818a) (w 0x4ac0648015132a 0x222019c06300d2 0x33419181110062 0x1a8c08480c50312)) (q (w 0x4bc1d383768063 0xc1403880dd0d2a 0x1a8c20f80330062 0x31404c80390212) (w 0x22641e283f48063 0xb7c57d84f3067a 0xce43688fd034a 0x254039820f015d))) (q (q (w 0xc0cf85570066 0x6243f480c50132 0x1cc0458064807f 0x25e2021c4df018a) (w 0x540e780ed01d2 0x11e292835501ba 0x32c25989c31309 0x1a403780150f6a)) (q (w 0x10c436804700aa 0x8443c85250012 0xac0188835007e 0x260018099018a) (w 0x3c400f81a7000d 0x1fe4599895101d6 0x22a41d9817f067a 0xdc400188350576))))))) (q (q (q (q (q (q (w 0x13c34480bc800f 0x23c1d6817f137a 0x3a40038525004e 0x227c0ec895508da) (w 0x15c44c8293014e 0x8443c8b290fd2 0xc41a88a910c6 0x10a43f44007909e)) (q (w 0x67a00fc33d06ce 0x24042a480330312 0x7e001801f048a 0x7c5d880230fcd) (w 0x240038003106a 0x34c42780f7003a 0x6c37086ef0dd6 0x2e445c583f4800f))) (q (q (w 0xb7c4b1833d034a 0x155c06188990c6a 0x2c6200fc4e90046 0x137c2928335011e) (w 0x107c0c4801f10f2 0x5fc08486a313d2 0xc00480070072 0x1bbc42780f70dd6)) (q (w 0xe069801b0dc2 0x1e05580cf0075 0x1f72004c095026d 0x22bc00d86e10006) (w 0xe00d86e10dd6 0x5200dc1d912dd 0x158c00680110026 0x2e8c5d0400d8ade)))) (q (q (q (w 0x1a4404b85dd1642 0x18d44808ac70672 0x67c16f40118146 0x25c54c8239067a) (w 0x15c400684bd0cf6 0x21e400180110a92 0x254c05186350dc6 0x3e408681988027)) (q (w 0x24fc03c851d011a 0x24d405680bb0cc2 0x131c03d826d006e 0xc05180130a4e) (w 0x1b8c1cf801d0106 0xa5c5f0401392a6 0xf1c3fc401f80b6 0x80c1bf80e907e6))) (q (q (w 0x19dc325801b1636 0x20d400f87b503c2 0xc371801d0106 0xa5c0a883068043) (w 0x64c28d87b517ee 0x843ee85290212 0x740418a11098a 0x1b8c4368003113e)) (q (w 0x1f72010cbc51196 0x8402580238a52 0xcf419c86930d66 0x20c0018901158e) (w 0x863718635003a 0x1a8c0f981f117b5 0x7c1048835039e 0x64c3da805b052e))))) (q (q (q (q (w 0x24c3ee80030dc6 0x227c01085710fd2 0x21b4001801d0106 0x196c028401f8dc6) (w 0x2b1c16c80e104c6 0xf5405880351202 0x18042e180a70152 0x21e400e8083003e)) (q (w 0x4c4a986350dc6 0x2ee404d81988027 0x147421f808d021a 0x9e4330893f00f2) (w 0x18341368037126a 0x4c29384c700f6 0xe7c00e80830006 0x2a1a009c9530dc6))) (q (q (w 0x1fa400fc0290aa2 0xdc50884630316 0x20c35b80030a52 0x227c43186ed003a) (w 0x166c4c440218dc6 0x1f742948021004f 0x1b8c00e80830006 0x2dc1f9810e8043)) (q (w 0x11a427981a5084a 0x14a400f82bf057a 0x227c43186ed0d6e 0x1b8c2b887e90a92) (w 0x74041800d0b36 0x8437187dd0006 0x1b8c43688611132 0x8e415e87e88043)))) (q (q (q (w 0xf45d180970316 0xc29480371422 0x2ac371801d0106 0xc3ee8529004e) (w 0xa600e80830dc6 0x9d4183837f0749 0x5e432d8677049e 0x2f142ce87f917ae)) (q (w 0x131431d8133067a 0x284402d8297007a 0x14a40c980370f6a 0xc371801d0106) (w 0xae371886d0fba 0x166c25e80230b75 0x20c00180290056 0x242011c6e3003a))) (q (q (w 0x2c7c14480b504fa 0x103c1f885290326 0xa6c3ee80298b36 0x8c2b78563001a) (w 0x20c00188610042 0x863718899003a 0x2433880bb0cc1 0x39433b4009812a)) (q (w 0x20d2011c661044a 0x5c0f883f3140e 0xb4012802f06b6 0x2ee40c6401780fe) (w 0x5c24383db1216 0xc840a282eb0d8e 0x64c011822f0466 0x167444f839f0316)))))) (q (q (q (q (q (w 0x18ec004803d160a 0x2dc429380371422 0x21e401087dd098e 0xc00e808312a6) (w 0x4c44c889f0b7e 0x2f7404f40178dc6 0x47408f883506fe 0x2543ee8c59170e)) (q (w 0x1742d9851d123a 0x227c00b856f001a 0x4c01084c70a4e 0x20c371895310f2) (w 0x3d200bc003003a 0x63432d859d023e 0x26c36786710266 0x2da433d891d0742))) (q (q (w 0x5c303840b01de 0x4c0108527098e 0xe7c371895310f2 0x4e00e80830006) (w 0x20f40008005104d 0x4002813c802f 0x632010c003014a 0x121c08383c5059a)) (q (w 0x97c175807f0f0e 0x8bc49781f7028a 0x23a450684c50046 0x1a4c35a804b00b6) (w 0x240400888cb0d22 0xdc2d68635158e 0x14a401081930f5e 0x7404181951076)))) (q (q (q (w 0x7a012c0130006 0x68c0138a0d08c6 0x2114012884312be 0x6543e280371076) (w 0x7404186b70a52 0x198c0018013002e 0x2d4404b401f8042 0x1f0a012c6710cee)) (q (w 0x1f02015c01f0026 0xb60008005800a 0x7e001801f0056 0xae1c4804d12a9) (w 0xac41080590101 0x166c24485490186 0x16b45008847109e 0x340c087ef002e))) (q (q (w 0x4c001801d0106 0x19c13d8b208057 0xbe051880100ee 0xe2451681130035) (w 0x2dcc18c87868037 0x12f4017801b1042 0x34294859b163e 0x1d40208786805f)) (q (w 0x197401240319002 0xce362823904c6 0x6c41081f10015 0xbc42180330062) (w 0x2c7c0c087ef0056 0x3425e859b0a52 0x8400e8083003e 0x21140018017109e))))) (q (q (q (q (w 0x4c3e180131076 0x40ca80048017 0x16001800b0003 0x29c03080b101c1) (w 0x4419f86010b86 0x2c4af89f68017 0x68c00b80050186 0x9c506803d067a)) (q (w 0x20c29480370026 0x2e0108003003a 0x210c2ff83f31591 0x1c300827500b6) (w 0x196c34886710cee 0x18ec00581790d8e 0x9c3d78a0d098a 0x842948193006e))) (q (q (w 0x7404180050d3e 0xc00980171076 0xc00080130f86 0xa401687c2800f) (w 0x14003800d0cb2 0xc009801d0106 0x18340b240058042 0x64c1908022800f)) (q (w 0x243e184c70316 0x283431d803d098e 0x20c293803716e2 0x840028003003a) (w 0x3fc3e1400b8026 0x8040c680450f0e 0x131c303840b01de 0xdc5b88a0d0c76)))) (q (q (q (w 0x3a40c640118a4e 0x76450382fb07e6 0x1fbc03588210712 0x21142df88cb109e) (w 0x131c00480071086 0x2c582859d02f2 0x4c506863b0022 0x14293803716e2)) (q (w 0x84001801d0106 0xc00080130f86 0x27c1c48bdc800f 0x47c08e87ef1042) (w 0x149c0c080f9170e 0xc28e859b098e 0x3402e80210f86 0x213c00e8083000a))) (q (q (w 0x2600380030026 0x2e2cd86590031 0x2c00980091089 0x840028007001a) (w 0x4001801d0106 0x12404e40058006 0xc0c1638199002a 0x1984142832104f2)) (q (w 0x16740ae86b5004a 0x4cc23f88cb0d8e 0xf8c0808ab70806 0x137c05280f3004e) (w 0xd44007856b174a 0x142908037041a 0x1e001801d0106 0x137c15b80cb0375))))))))) (q (q (w 0x2e9437187dd0a42 0x20c0028351000e 0x52004c003003a 0x243e182b70196) (w 0x14845d284df000e 0x74041800506a2 0x600180010006 0x43ed4005833a)) (w 0x140018195135e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h52 h58 h59 h60 h64 h80 h81 h122 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R u60 (R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59) 60)
  have u128 := (R u64 Z3264 64)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1964642 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4017,(R u1 Z3 1),(R u1 Z3 1)⟩,Z995,Z1787,Z2674⟩,⟨⟨(R Z295 u69 69),Z4131,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1169 85),(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨Z544,Z1389,(R Z2167 u122 122),Z3326⟩,⟨(R u80 Z810 80),Z1565,Z2383,Z3752⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4050,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1041,Z1819,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u1 Z408 1),Z4154,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1215,(R u101 Z1995 101),(R u121 Z3040 121)⟩,⟨(R u80 Z597 80),(R u21 Z1449 21),Z2250,Z3445⟩,⟨(R u21 (R u1 Z847 1) 21),(R u64 Z1615 64),Z2421,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4070,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1081 21),Z1870,Z2796⟩,⟨Z477,(R u57 Z1248 57),Z2048,Z3193⟩,⟨(R Z665 u69 69),Z1503,(R u101 Z2304 101),Z3522⟩,⟨Z924,(R u101 (R u65 Z1703 65) 101),Z2511,(R Z3924 u12 12)⟩⟩,⟨⟨⟨Z174,Z4100,Z174,Z174⟩,(R u21 Z1131 21),(R u101 (R Z1904 u69 69) 101),(R Z2858 u127 127)⟩,⟨Z506,Z1331,(R u121 Z2096 121),(R u64 (R u60 Z3270 60) 64)⟩,⟨Z724,Z1538,Z2356,Z3645⟩,⟨Z957,Z1754,(R Z2591 u122 122),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4025,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1798,Z2680⟩,⟨⟨Z309,Z4135,Z309,Z309⟩,Z1182,Z1958,(R u121 Z2935 121)⟩,⟨Z548,Z1393,Z2188,Z3352⟩,⟨(R u80 Z815 80),Z1572,Z2392,Z3767⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4056,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1050 21),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z429 u137 137),(R Z4160 u127 127),(R Z429 u137 137),(R Z429 u137 137)⟩,Z1221,(R u101 Z1999 101),(R u57 Z3112 57)⟩,⟨(R u80 Z604 80),(R u21 Z1461 21),Z2256,Z3491⟩,⟨Z896,(R u80 Z1638 80),(R Z2433 u127 127),Z3872⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4074,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1086 21),(R u37 Z1879 37),Z2804⟩,⟨Z488,(R u121 Z1268 121),Z2055,(R (R Z3206 u122 122) u128 128)⟩,⟨Z677,Z1512,Z2329,Z3559⟩,⟨(R Z932 u81 81),Z1724,Z2548,(R Z3928 u12 12)⟩⟩,⟨⟨⟨Z181,Z4105,Z181,Z181⟩,(R u21 Z1141 21),(R u37 Z1908 37),(R (R Z2882 u52 52) u184 184)⟩,⟨Z512,(R Z1339 u122 122),Z2117,(R u64 (R u60 Z3277 60) 64)⟩,⟨(R (R Z748 u16 16) u143 143),Z1544,Z2366,Z3663⟩,⟨Z969,Z1758,Z2610,(R Z3960 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4040,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1019,Z1809,Z2689⟩,⟨⟨(R Z347 u69 69),(R Z4140 u127 127),(R Z347 u69 69),(R Z347 u69 69)⟩,Z1193,(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨Z556,Z1425,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3385⟩,⟨(R u80 Z820 80),Z1582,Z2400,Z3813⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4061,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),Z1851,Z2777⟩,⟨⟨(R u65 Z446 65),(R Z4167 u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1227,Z2026,Z3129⟩,⟨Z621,(R Z1470 u157 157),Z2264,Z3500⟩,⟨Z901,(R u80 Z1649 80),(R (R (R Z2457 u16 16) u44 44) u176 176),Z3909⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4080,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),(R u101 Z1889 101),Z2827⟩,⟨Z497,Z1288,Z2060,(R u64 Z3215 64)⟩,⟨Z690,Z1523,Z2336,Z3604⟩,⟨Z941,Z1729,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3932 u12 12)⟩⟩,⟨⟨⟨Z186,Z4115,Z186,Z186⟩,(R u21 Z1145 21),(R u37 Z1913 37),(R Z2906 u128 128)⟩,⟨Z529,Z1355,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u64 Z3288 64)⟩,⟨(R u80 Z753 80),Z1553,Z2371,Z3670⟩,⟨Z979,Z1763,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4044,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1036,Z1813,(R Z2697 u124 124)⟩,⟨⟨(R (R Z377 u16 16) u136 136),(R Z4147 u127 127),(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,Z1200,(R u101 Z1985 101),(R u121 Z2943 121)⟩,⟨Z560,Z1432,Z2219,Z3425⟩,⟨(R u80 Z824 80),Z1591,Z2412,Z3821⟩⟩,⟨⟨⟨Z88,Z4066,Z88,Z88⟩,Z1076,Z1866,Z2792⟩,⟨Z465,Z1235,Z2042,(R u64 Z3161 64)⟩,⟨(R Z644 u5 5),(R u85 Z1482 85),(R u37 Z2284 37),Z3506⟩,⟨Z920,(R u37 (R u1 Z1677 1) 37),(R u80 Z2476 80),(R Z3919 u12 12)⟩⟩,⟨⟨⟨Z151,Z4086,Z151,Z151⟩,(R u85 Z1112 85),(R u101 Z1895 101),Z2838⟩,⟨Z501,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2070 57),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u80 Z700 80),Z1530,Z2346,Z3635⟩,⟨Z945,Z1750,Z2583,(R Z3936 u12 12)⟩⟩,⟨⟨⟨Z261,(R Z4123 u127 127),Z261,Z261⟩,(R u85 Z1159 85),(R u101 Z1934 101),(R Z2910 u128 128)⟩,⟨(R Z533 u12 12),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2158,Z3321⟩,⟨(R u80 Z806 80),Z1559,Z2375,Z3743⟩,⟨(R Z988 u81 81),Z1773,Z2643,(R Z3980 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4018,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1001,Z1788,Z2676⟩,⟨⟨(R Z297 u69 69),(R Z4132 u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1170 85),(R u101 Z1940 101),(R u57 Z2927 57)⟩,⟨Z545,Z1390,(R Z2168 u122 122),Z3327⟩,⟨(R u80 Z811 80),Z1566,Z2387,Z3754⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4052,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1044 21),Z1822,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z414 1),Z4155,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1217,(R u101 Z1996 101),(R u121 Z3041 121)⟩,⟨(R u80 Z598 80),(R u21 Z1452 21),Z2251,Z3446⟩,⟨(R u21 (R u1 Z849 1) 21),(R u64 Z1621 64),Z2426,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4071,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1082 21),(R u37 Z1873 37),Z2797⟩,⟨Z478,(R u57 Z1251 57),Z2049,Z3194⟩,⟨(R Z666 u69 69),Z1506,(R u101 Z2311 101),Z3524⟩,⟨Z927,(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121),(R Z3925 u12 12)⟩⟩,⟨⟨⟨Z175,(R Z4101 u127 127),Z175,Z175⟩,(R u21 Z1132 21),Z1905,Z2859⟩,⟨Z507,(R Z1336 u122 122),(R u121 Z2100 121),(R u64 (R u60 Z3271 60) 64)⟩,⟨Z736,Z1539,Z2358,Z3649⟩,⟨Z962,Z1755,(R Z2592 u122 122),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4033 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1799,Z2683⟩,⟨⟨(R Z323 u5 5),Z4136,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1187,(R u37 Z1959 37),(R u121 Z2936 121)⟩,⟨Z550,Z1421,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3353⟩,⟨(R u80 Z816 80),Z1573,Z2394,Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4057,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1057 21),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2753⟩,⟨⟨(R u65 Z434 65),(R Z4161 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1223,(R u101 Z2000 101),(R u57 Z3117 57)⟩,⟨(R u80 Z609 80),(R u21 Z1462 21),Z2258,Z3495⟩,⟨Z897,(R u80 Z1640 80),(R Z2434 u127 127),Z3892⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4075,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1102 u150 150),(R u37 Z1880 37),Z2806⟩,⟨Z489,(R u121 Z1271 121),Z2056,(R (R Z3207 u122 122) u128 128)⟩,⟨Z678,Z1514,Z2330,Z3560⟩,⟨(R Z933 u81 81),Z1726,Z2551,(R Z3929 u12 12)⟩⟩,⟨⟨⟨Z182,Z4112,Z182,Z182⟩,(R u21 Z1142 21),(R u37 Z1910 37),Z2886⟩,⟨Z524,(R Z1340 u122 122),Z2135,(R u64 (R u60 Z3281 60) 64)⟩,⟨(R (R Z749 u16 16) u143 143),Z1545,Z2367,Z3665⟩,⟨Z970,Z1759,Z2613,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4041,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1026,Z1810,Z2692⟩,⟨⟨(R Z348 u69 69),Z4142,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1194,(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨Z557,Z1426,Z2215,Z3390⟩,⟨(R u80 Z821 80),Z1584,Z2401,Z3816⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4063,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1066 85),Z1855,Z2778⟩,⟨(R u65 Z449 65),Z1228,Z2029,(R u121 Z3137 121)⟩,⟨Z622,(R u85 Z1475 85),Z2267,Z3501⟩,⟨Z903,(R Z1654 u128 128),(R u80 Z2465 80),Z3916⟩⟩,⟨⟨⟨Z139,Z4082,Z139,Z139⟩,(R u85 Z1107 85),(R u101 Z1890 101),Z2829⟩,⟨Z498,Z1296,Z2061,Z3225⟩,⟨(R (R Z692 u16 16) u142 142),Z1524,Z2340,Z3612⟩,⟨Z942,Z1732,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3933 u12 12)⟩⟩,⟨⟨⟨Z187,Z4119,Z187,Z187⟩,(R Z1154 u151 151),(R u37 Z1914 37),(R Z2907 u128 128)⟩,⟨Z530,Z1358,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3317⟩,⟨(R u80 Z755 80),Z1554,Z2372,Z3689⟩,⟨Z980,Z1765,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4046,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1037,Z1814,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u80 Z396 80),Z4150,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1201,(R u101 Z1986 101),(R u121 Z2944 121)⟩,⟨Z564,Z1434,Z2220,Z3427⟩,⟨(R u80 Z825 80),(R Z1603 u127 127),Z2413,Z3823⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4067,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),Z1867,Z2793⟩,⟨Z466,(R u57 Z1239 57),Z2043,(R u64 Z3174 64)⟩,⟨Z657,Z1496,(R u37 Z2287 37),Z3517⟩,⟨Z921,(R u37 (R u1 Z1678 1) 37),(R Z2482 u128 128),(R Z3920 u12 12)⟩⟩,⟨⟨⟨Z160,Z4088,Z160,Z160⟩,Z1128,(R u101 Z1896 101),Z2839⟩,⟨Z503,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2074 57),(R u64 (R u60 Z3265 60) 64)⟩,⟨(R u80 Z701 80),Z1533,Z2347,Z3639⟩,⟨Z946,Z1751,Z2586,(R Z3938 u12 12)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4124,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1166 85),(R u101 Z1936 101),(R Z2911 u128 128)⟩,⟨(R Z534 u12 12),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2161,Z3322⟩,⟨(R u80 Z807 80),Z1561,Z2377,Z3746⟩,⟨Z989,Z1774,Z2644,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4019,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1796,Z2677⟩,⟨⟨(R Z298 u69 69),Z4133,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1171 85),(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨Z546,Z1391,(R Z2169 u122 122),Z3328⟩,⟨(R u80 Z812 80),Z1570,Z2388,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4053,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1046 21),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z417 1),Z4158,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1218,(R u101 Z1997 101),Z3105⟩,⟨(R u80 Z602 80),(R u21 Z1456 21),Z2253,Z3488⟩,⟨Z883,(R (R (R Z1627 u16 16) u28 28) u160 160),(R Z2431 u127 127),Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4072,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1083 21),(R u37 Z1875 37),Z2802⟩,⟨Z479,Z1256,Z2051,Z3204⟩,⟨(R Z668 u69 69),Z1510,(R u101 Z2316 101),Z3525⟩,⟨Z929,Z1712,(R Z2537 u81 81),(R Z3926 u12 12)⟩⟩,⟨⟨⟨Z176,(R Z4102 u127 127),Z176,Z176⟩,(R u21 Z1133 21),(R u37 Z1906 37),(R u64 Z2868 64)⟩,⟨Z508,(R Z1337 u122 122),(R u121 Z2102 121),(R u64 (R u60 Z3275 60) 64)⟩,⟨Z741,Z1541,Z2361,Z3651⟩,⟨Z967,Z1756,(R Z2593 u122 122),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1016,Z1800,Z2685⟩,⟨⟨(R Z326 u5 5),Z4137,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1188,(R u37 Z1960 37),(R u121 Z2937 121)⟩,⟨Z551,Z1422,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3375⟩,⟨(R u80 Z818 80),Z1577,Z2395,Z3774⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4058,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1845,Z2766⟩,⟨⟨(R u65 Z437 65),Z4163,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1224,Z2009,(R u57 Z3118 57)⟩,⟨Z615,(R u21 Z1464 21),Z2260,Z3496⟩,⟨Z898,(R u80 Z1644 80),Z2435,Z3896⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4077,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),(R u37 Z1885 37),Z2813⟩,⟨Z492,(R u121 Z1274 121),Z2057,(R Z3209 u122 122)⟩,⟨Z681,Z1517,Z2333,Z3598⟩,⟨(R Z934 u81 81),Z1727,Z2560,(R Z3930 u12 12)⟩⟩,⟨⟨⟨Z183,(R Z4113 u127 127),Z183,Z183⟩,(R u21 Z1143 21),(R u37 Z1911 37),Z2888⟩,⟨Z525,Z1341,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u64 (R u60 Z3282 60) 64)⟩,⟨(R u80 Z751 80),Z1546,Z2368,Z3666⟩,⟨Z971,Z1760,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3965⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4042,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1027,Z1811,(R Z2694 u124 124)⟩,⟨⟨(R Z350 u69 69),Z4143,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1195,(R u37 Z1971 37),(R u121 Z2941 121)⟩,⟨Z558,Z1428,Z2217,Z3412⟩,⟨(R u80 Z822 80),Z1585,Z2406,Z3817⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4064 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1068 85),Z1862,Z2790⟩,⟨Z455,Z1229,Z2032,(R u121 Z3138 121)⟩,⟨(R Z640 u5 5),(R u85 Z1478 85),(R Z2272 u124 124),Z3503⟩,⟨Z906,(R u37 (R u1 Z1666 1) 37),(R u80 Z2468 80),(R Z3917 u127 127)⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,(R u85 Z1109 85),(R u101 Z1891 101),Z2830⟩,⟨Z499,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2064,Z3227⟩,⟨(R (R Z695 u16 16) u142 142),Z1526,Z2341,Z3613⟩,⟨Z943,Z1735,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3934 u12 12)⟩⟩,⟨⟨⟨Z188,Z4120,Z188,Z188⟩,(R u85 Z1156 85),(R u101 Z1932 101),Z2908⟩,⟨Z531,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2154,Z3318⟩,⟨Z770,Z1556,Z2373,Z3696⟩,⟨(R Z983 u81 81),Z1770,Z2641,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4048,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1039,Z1817,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z402,Z4152,Z402,Z402⟩,Z1206,(R u101 Z1987 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u80 Z592 80),Z1437,Z2221,Z3428⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1605 u127 127),Z2415,Z3824⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4068,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1078 21),Z1868,Z2794⟩,⟨Z469,(R u57 Z1242 57),Z2045,(R (R Z3183 u58 58) u190 190)⟩,⟨Z660,Z1500,(R u37 Z2296 37),Z3519⟩,⟨Z922,(R u101 (R u65 Z1692 65) 101),Z2488,(R Z3922 u12 12)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4090,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1129,(R u101 Z1898 101),Z2842⟩,⟨Z504,Z1325,(R u57 Z2080 57),(R u64 Z3267 64)⟩,⟨(R u80 Z709 80),Z1536,Z2348,Z3641⟩,⟨Z954,Z1752,(R Z2588 u122 122),(R (R Z3939 u12 12) u127 127)⟩⟩,⟨⟨⟨Z285,Z4128,Z285,Z285⟩,(R u85 Z1167 85),(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨Z541,Z1384,(R Z2164 u122 122),Z3323⟩,⟨(R u80 Z808 80),Z1562,Z2379,Z3747⟩,⟨Z990,Z1782,Z2645,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4022,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1797,Z2679⟩,⟨⟨Z308,Z4134,Z308,Z308⟩,Z1180,Z1957,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z547,Z1392,Z2170,Z3351⟩,⟨(R u80 Z813 80),Z1571,Z2389,Z3765⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4054,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1048 21),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z420 1),Z4159,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1219,(R u101 Z1998 101),(R u57 Z3111 57)⟩,⟨(R u80 Z603 80),(R u21 Z1458 21),Z2254,Z3489⟩,⟨Z894,(R u80 Z1635 80),(R Z2432 u127 127),Z3871⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4073,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1085 21),(R u37 Z1876 37),Z2803⟩,⟨(R Z480 u12 12),(R u121 Z1265 121),Z2054,(R (R Z3205 u122 122) u128 128)⟩,⟨Z671,Z1511,Z2325,Z3545⟩,⟨(R Z930 u81 81),Z1723,Z2541,(R Z3927 u12 12)⟩⟩,⟨⟨⟨Z177,Z4104,Z177,Z177⟩,(R u21 Z1140 21),(R u37 Z1907 37),(R u64 Z2874 64)⟩,⟨Z511,(R Z1338 u122 122),(R u121 Z2106 121),(R u64 (R u60 Z3276 60) 64)⟩,⟨(R (R Z747 u16 16) u143 143),Z1542,Z2362,Z3661⟩,⟨Z968,Z1757,Z2594,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1018,Z1808,Z2686⟩,⟨⟨Z333,Z4139,Z333,Z333⟩,Z1189,(R u37 Z1961 37),(R u121 Z2938 121)⟩,⟨Z554,Z1423,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3384⟩,⟨(R u80 Z819 80),Z1580,Z2399,Z3810⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4059,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),Z1850,Z2770⟩,⟨⟨(R u65 Z443 65),(R Z4164 u127 127),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1226,Z2011,(R u57 Z3124 57)⟩,⟨Z619,(R u21 Z1467 21),Z2262,Z3498⟩,⟨Z899,(R u80 Z1646 80),(R u64 Z2438 64),Z3903⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4078 u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1104 85),(R u37 (R Z1888 u5 5) 37),Z2824⟩,⟨Z495,(R u121 Z1277 121),Z2059,(R (R Z3210 u122 122) u128 128)⟩,⟨Z689,Z1519,Z2335,Z3601⟩,⟨Z936,Z1728,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3931 u12 12)⟩⟩,⟨⟨⟨Z184,Z4114,Z184,Z184⟩,(R u21 Z1144 21),(R u37 Z1912 37),Z2901⟩,⟨Z528,Z1353,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u64 (R u60 Z3283 60) 64)⟩,⟨(R u80 Z752 80),Z1547,Z2369,Z3668⟩,⟨Z972,Z1761,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3966⟩⟩⟩,⟨⟨⟨⟨Z35,Z4043,Z35,Z35⟩,Z1030,Z1812,(R Z2695 u124 124)⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,Z1199,(R u37 Z1972 37),(R u121 Z2942 121)⟩,⟨Z559,Z1431,Z2218,Z3424⟩,⟨(R u80 Z823 80),Z1587,Z2409,Z3820⟩⟩,⟨⟨⟨Z87,Z4065,Z87,Z87⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1865,Z2791⟩,⟨Z459,Z1231,Z2034,Z3158⟩,⟨(R Z643 u5 5),(R u85 Z1481 85),(R u37 Z2278 37),Z3505⟩,⟨Z908,(R u37 (R u1 Z1672 1) 37),(R u80 Z2474 80),(R Z3918 u12 12)⟩⟩,⟨⟨⟨Z147,Z4085,Z147,Z147⟩,(R u85 Z1111 85),(R u101 Z1894 101),Z2832⟩,⟨Z500,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2067 57),Z3231⟩,⟨(R u80 Z698 80),Z1527,Z2342,Z3632⟩,⟨Z944,Z1749,Z2580,(R Z3935 u12 12)⟩⟩,⟨⟨⟨Z189,Z4122,Z189,Z189⟩,(R u85 Z1157 85),(R u101 Z1933 101),(R Z2909 u128 128)⟩,⟨Z532,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2156,Z3319⟩,⟨(R u80 Z804 80),Z1558,Z2374,Z3742⟩,⟨(R Z985 u81 81),Z1771,Z2642,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4049 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1040,Z1818,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z406,(R Z4153 u127 127),Z406,Z406⟩,Z1213,(R u101 Z1988 101),(R u121 Z3039 121)⟩,⟨(R u80 Z596 80),(R Z1445 u124 124),Z2222,Z3441⟩,⟨(R u21 (R u1 Z842 1) 21),Z1606,Z2417,Z3825⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4069,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1080 21),Z1869,Z2795⟩,⟨Z476,(R u57 Z1245 57),Z2047,Z3192⟩,⟨Z663,Z1501,(R Z2299 u173 173),Z3521⟩,⟨Z923,(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),(R Z3923 u12 12)⟩⟩,⟨⟨⟨Z173,Z4096,Z173,Z173⟩,(R u21 Z1130 21),(R u101 Z1901 101),Z2851⟩,⟨Z505,Z1326,(R u121 Z2093 121),(R u64 (R u60 Z3269 60) 64)⟩,⟨(R u80 Z710 80),Z1537,Z2353,Z3644⟩,⟨Z956,Z1753,(R Z2589 u122 122),Z3940⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4129,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1168 85),(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨Z542,Z1388,(R Z2166 u122 122),Z3325⟩,⟨(R u80 Z809 80),Z1563,Z2382,Z3749⟩,⟨Z992,Z1785,Z2646,(R Z4015 u127 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
