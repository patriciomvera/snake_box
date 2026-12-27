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
private def s1970206 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3342661) (lf 548869) (lf 548869)) (lf 1384489) (lf 55530505150469) (lf 53332690001999)) (node (node (lf 900799099506311300) (lf 86871887822876) (lf 900799099506311300) (lf 900799099506311300)) (lf 7449468967) (lf 8560262142083443769480) (lf 131407143297191)) (node (node (lf 2080563219) (lf 11275321384) (lf 2080563219) (lf 2080563219)) (lf 828761849185206420) (lf 53331750363153) (lf 132507192107241)) (node (node (lf 12953313437) (lf 123158724870216) (lf 12953313437) (lf 12953313437)) (lf 139100906021021) (lf 9076798001593970114710) (lf 1040449))) (node (node (node (lf 4630814725) (lf 3178845) (lf 4630814725) (lf 4630814725)) (lf 128105521160357) (lf 8412634141899923931268) (lf 123710025097375)) (node (node (lf 927837191354310790) (lf 131951865233436) (lf 927837191354310790) (lf 927837191354310790)) (lf 62125695672361) (lf 1925327) (lf 132506789159081)) (node (node (lf 100615985488007) (lf 12214362166) (lf 100615985488007) (lf 100615985488007)) (lf 105015642841239) (lf 8855378520966094717072) (lf 2056439)) (node (node (lf 29140078370853) (lf 123159664394326) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211743) (lf 4501428942933745877018) (lf 3326211))) (node (node (node (lf 4764917767) (lf 3342701) (lf 4764917767) (lf 4764917767)) (lf 876603) (lf 118210990497927) (lf 106993846205060452603936802)) (node (node (lf 12013723795) (lf 10604077086) (lf 12013723795) (lf 12013723795)) (lf 132504104607913) (lf 15906513101) (lf 68726792429645)) (node (node (lf 120407194820755) (lf 116561118134336) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 51132995510293) (lf 8389615707)) (node (node (lf 99517413499013) (lf 131956697071716) (lf 99517413499013) (lf 99517413499013)) (lf 106115691307167) (lf 51133398294557) (lf 3309861))) (node (node (node (lf 1140924421) (lf 92368640737296) (lf 1140924421) (lf 1140924421)) (lf 3984766962290204639244) (lf 43985364631560) (lf 130307766132901)) (node (node (lf 29139004465157) (lf 1032227) (lf 29139004465157) (lf 29139004465157)) (lf 12282388627) (lf 7449862223) (lf 1957999)) (node (node (lf 12684861589) (lf 15033983072) (lf 12684861589) (lf 12684861589)) (lf 9224227824150620029082) (lf 1761367) (lf 139105000063196)) (node (lf 88858040197222780681601030) (lf 1597507) (lf 123709890928845) (lf 3277107)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (lf 26940786647049) (lf 117111747322053) (lf 69825498701855)) (node (node (lf 9887797121271134789636) (lf 100066027552796) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040468655) (lf 745549) (lf 9076843046387410583718)) (node (node (lf 3691241495) (lf 13087703092) (lf 3691241495) (lf 3691241495)) (lf 34638307680295) (lf 132505178595529) (lf 1085498367919587536)) (node (node (lf 15101075615) (lf 131954818023496) (lf 15101075615) (lf 15101075615)) (lf 139101174472877) (lf 123709622493385) (lf 925793))) (node (node (node (lf 13221568645) (lf 3162463) (lf 13221568645) (lf 13221568645)) (lf 6789194545579406164104) (lf 56630151028807) (lf 1004422578034032798)) (node (node (lf 11879456905) (lf 92369580261406) (lf 11879456905) (lf 11879456905)) (lf 91882494649641645491191824) (lf 1679437) (lf 893035)) (node (node (lf 819742003734659206) (lf 117659958689846) (lf 819742003734659206) (lf 819742003734659206)) (lf 9076653869361651925158) (lf 5704933395) (lf 2056419)) (node (node (lf 55528088969221) (lf 131955757547606) (lf 55528088969221) (lf 55528088969221)) (lf 69823216705591) (lf 14832853147) (lf 3244301))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 127007486173319) (lf 59930162520133)) (node (node (lf 7748434236364146507923) (lf 10604232734) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 15906611405) (lf 132507057823949)) (node (node (lf 981871590655615122) (lf 126456722931776) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228341811) (lf 50583239688212) (lf 16980599003)) (node (node (lf 1026919682631073957) (lf 131956831289446) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 860289795624386718) (lf 53332555702301) (lf 3309863))) (node (node (node (lf 4899086345) (lf 9664225296) (lf 4899086345) (lf 4899086345)) (lf 12684992677) (lf 128107132035271) (lf 1062977070778040484)) (node (node (lf 99516339626131) (lf 11274838056) (lf 99516339626131) (lf 99516339626131)) (lf 32988906012708) (lf 16040730831) (lf 69826438291535)) (node (node (lf 1302559) (lf 15436636262) (lf 1302559) (lf 1302559)) (lf 35738221977645) (lf 51682885648406) (lf 139104060407996)) (node (lf 96218610196615) (lf 811075) (lf 123709890863261) (lf 3277117)))) (node (node (node (node (lf 1597587) (lf 3260747) (lf 1597587) (lf 1597587)) (lf 26391030824968) (lf 117111478853765) (lf 52232641437727)) (node (node (lf 918828892453707908) (lf 109961632350236) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 876635) (lf 128108608659657)) (node (node (lf 5838921751) (lf 123157382692916) (lf 5838921751) (lf 5838921751)) (lf 34088551858198) (lf 132505178579145) (lf 1085498367650955440)) (node (node (lf 15101075601) (lf 123159530176596) (lf 15101075601) (lf 15101075601)) (lf 139100905971869) (lf 123159866671304) (lf 3162371))) (node (node (node (lf 13221666949) (lf 3342687) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034123400) (lf 56630687883271) (lf 53332622934096)) (node (node (lf 1812111379) (lf 10603749406) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 5436448781) (lf 1941739)) (node (node (lf 180244) (lf 12214689846) (lf 180244) (lf 180244)) (lf 9076653868811560468630) (lf 14698586323) (lf 1859763)) (node (node (lf 88255274378863047984037892) (lf 126458870415456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216607263) (lf 14698569883) (lf 3326223))) (node (node (node (lf 13355901063) (lf 3195259) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 8486466154191170060422) (lf 59380406698020)) (node (node (lf 5704425491) (lf 12885426211) (lf 5704425491) (lf 5704425491)) (lf 3959873587) (lf 1695823) (lf 132507057627309)) (node (node (lf 1286173) (lf 138551351017536) (lf 1286173) (lf 1286173)) (lf 4501284810151336230938) (lf 121510599237781) (lf 2072701)) (node (node (lf 1368103) (lf 16108052592) (lf 1368103) (lf 1368103)) (lf 12953575613) (lf 105181121531399715726917660) (lf 3244331))) (node (node (node (lf 92918464454791) (lf 117657408552976) (lf 92918464454791) (lf 92918464454791)) (lf 15906218125) (lf 128107668906181) (lf 1892455)) (node (node (lf 117108525670533) (lf 117659019165736) (lf 117108525670533) (lf 117108525670533)) (lf 101716973740181) (lf 16040845519) (lf 132507192058031)) (node (node (lf 423372451913842702) (lf 16107044931) (lf 423372451913842702) (lf 423372451913842702)) (lf 68723570810909) (lf 135804250415255) (lf 69826438225983)) (node (lf 127004935774343) (lf 1859779) (lf 139103053717661) (lf 3244351)))) (node (node (node (node (lf 4630585349) (lf 3211601) (lf 4630585349) (lf 4630585349)) (lf 101716705222821) (lf 125907840311429) (lf 123710025195735)) (node (node (lf 113811198713999) (lf 125354795368476) (lf 113811198713999) (lf 113811198713999)) (lf 35737416622121) (lf 1794253) (lf 128108608430249)) (node (node (lf 84023517546408279781031942) (lf 131953475846196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101717107957911) (lf 132506252353737) (lf 811091)) (node (node (lf 319523) (lf 15772319828) (lf 319523) (lf 319523)) (lf 9298010295745849426076) (lf 6241869851) (lf 3252619))) (node (node (node (lf 1543577607) (lf 3195245) (lf 1543577607) (lf 1543577607)) (lf 876589) (lf 118211393167559) (lf 15101305041)) (node (node (lf 10403094675) (lf 117658348077086) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 7315628109) (lf 1941613)) (node (node (lf 10404368998033204142098) (lf 12214845494) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288703145) (lf 14698569875) (lf 16577781943)) (node (node (lf 125905692598437) (lf 138553498501216) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405495) (lf 53332555817045) (lf 3277083))) (node (node (node (lf 1140924423) (lf 3178881) (lf 1140924423) (lf 1140924423)) (lf 3020201997) (lf 40136939708425) (lf 130307497681093)) (node (node (lf 5704491029) (lf 15301640227) (lf 5704491029) (lf 5704491029)) (lf 12282405043) (lf 5436465167) (lf 139104127393965)) (node (node (lf 414364153013288972) (lf 14228676692) (lf 414364153013288972) (lf 414364153013288972)) (lf 16845873339) (lf 990910679573217428) (lf 139105067180253)) (node (node (lf 56628540153895) (lf 1925246) (lf 56628540153895) (lf 56628540153895)) (lf 12953559225) (lf 123709890977949) (lf 3178801))) (node (node (node (lf 110510650499205) (lf 15771762704) (lf 110510650499205) (lf 110510650499205)) (lf 4228259887) (lf 8560262142083443769540) (lf 56631426072614)) (node (node (lf 954848892909928580) (lf 11275165736) (lf 954848892909928580) (lf 954848892909928580)) (lf 101716973625493) (lf 53331750412361) (lf 1080995317913600174)) (node (node (lf 10671546511) (lf 1032259) (lf 10671546511) (lf 10671546511)) (lf 95509714830349899516968988) (lf 8191327264458147414166) (lf 8523849825)) (node (lf 127005875298439) (lf 55531042054213) (lf 9298154428528259072156) (lf 3178821))))) (node (node (node (node (node (lf 155655) (lf 3162439) (lf 155655) (lf 155655)) (lf 26940786663461) (lf 55531042021381) (lf 69825498701911)) (node (node (lf 1155085) (lf 10469269532) (lf 1155085) (lf 1155085)) (lf 7449600047) (lf 8560262142083443753096) (lf 9076870068535266394310)) (node (node (lf 3691175955) (lf 100067638165556) (lf 3691175955) (lf 3691175955)) (lf 846776247694688404) (lf 101553901283135817486237712) (lf 132507192107217)) (node (node (lf 15100797085) (lf 125357748158536) (lf 15100797085) (lf 15100797085)) (lf 106115557138605) (lf 123709622509781) (lf 1024113))) (node (node (node (lf 9463472261) (lf 3244381) (lf 9463472261) (lf 9463472261)) (lf 128104447385737) (lf 8412670172895966150788) (lf 122610245099679)) (node (node (lf 1187857) (lf 138548935098396) (lf 1187857) (lf 1187857)) (lf 35737416572945) (lf 1794243) (lf 1080992019110461640)) (node (node (lf 118208171532423) (lf 13087719478) (lf 118208171532423) (lf 118208171532423)) (lf 105015642742935) (lf 1728595) (lf 2023651)) (node (node (lf 55528357437477) (lf 125358687682646) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956087) (lf 14967087323) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3162479) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 127007083520135) (lf 15504023779)) (node (node (lf 14161207443) (lf 15771877406) (lf 14161207443) (lf 14161207443)) (lf 132503030800529) (lf 14832738501) (lf 59930162339885)) (node (node (lf 120409073901723) (lf 117660629778496) (lf 120409073901723) (lf 120409073901723)) (lf 4228358203) (lf 50583239802948) (lf 8523833435)) (node (node (lf 125906229502117) (lf 138553766936676) (lf 125906229502117) (lf 125906229502117)) (lf 105015911309471) (lf 53332555767885) (lf 3326245))) (node (node (node (lf 2751537157) (lf 98965710602256) (lf 2751537157) (lf 2751537157)) (lf 11879686309) (lf 43985364615176) (lf 128108474179749)) (node (node (lf 46732801187861) (lf 98967321215016) (lf 46732801187861) (lf 46732801187861)) (lf 837769598330101906) (lf 6375989263) (lf 69826572574823)) (node (node (lf 14832345237) (lf 15301640259) (lf 14832345237) (lf 14832345237)) (lf 1548349) (lf 52232641470535) (lf 139105000063164)) (node (lf 88859811084653856798556166) (lf 565315) (lf 139103322218709) (lf 3309875)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (lf 26391030841380) (lf 125907840344261) (lf 69825364451415)) (node (node (lf 95117487743109) (lf 105563585773596) (lf 95117487743109) (lf 95117487743109)) (lf 12819226791) (lf 647235) (lf 9076870068535266164902)) (node (node (lf 5838725143) (lf 109963242962996) (lf 5838725143) (lf 5838725143)) (lf 30239992635415) (lf 132506252353743) (lf 1085498367919587504)) (node (node (lf 12953297041) (lf 138551887888456) (lf 12953297041) (lf 12953297041)) (lf 139101174472861) (lf 123159866687700) (lf 925761))) (node (node (node (lf 11074117765) (lf 3211615) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123428) (lf 56630687899719) (lf 1843297)) (node (node (lf 7674638247921714299016) (lf 98966650126366) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783081) (lf 5436448837) (lf 909419)) (node (node (lf 963857191810515078) (lf 123157516910646) (lf 963857191810515078) (lf 963857191810515078)) (lf 9076653869361651925142) (lf 6107619411) (lf 2056403)) (node (node (lf 55528894341157) (lf 138552827412566) (lf 55528894341157) (lf 55528894341157)) (lf 34638307647519) (lf 14967070931) (lf 3211535))) (node (node (node (lf 10134610055) (lf 3342703) (lf 10134610055) (lf 10134610055)) (lf 1532079) (lf 127008023044231) (lf 55531981545509)) (node (node (lf 1220629) (lf 11274616867) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 14832738445) (lf 132507057823917)) (node (node (lf 981886983952629915) (lf 12885778496) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228341787) (lf 121510599237843) (lf 16980598971)) (node (node (lf 1026915284316102788) (lf 138553901154406) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1581121) (lf 68725718556749) (lf 3326247))) (node (node (node (lf 40134926016521) (lf 13087408144) (lf 40134926016521) (lf 40134926016521)) (lf 11611185293) (lf 114912455614601) (lf 1044961022799544484)) (node (node (lf 117108525670547) (lf 13087604776) (lf 117108525670547) (lf 117108525670547)) (lf 32988906012692) (lf 14966972615) (lf 69826438291503)) (node (node (lf 52228882882575) (lf 876611) (lf 52228882882575) (lf 52228882882575)) (lf 35738221977629) (lf 47834259308566) (lf 8523735135)) (node (lf 127005338443943) (lf 1614019) (lf 139103322218653) (lf 3309885)))) (node (node (node (node (lf 106662426886276) (lf 3293515) (lf 106662426886276) (lf 106662426886276)) (lf 92919941079177) (lf 125907571875973) (lf 69825364418591)) (node (node (lf 9961593105864873598982) (lf 116558702215196) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040452239) (lf 12175328519692063703106) (lf 128108608659625)) (node (node (lf 47832446984211) (lf 125356405981236) (lf 47832446984211) (lf 47832446984211)) (lf 30239925518358) (lf 132506252353741) (lf 1085497268139327664)) (node (node (lf 105563720745104) (lf 125358553464916) (lf 105563720745104) (lf 105563720745104)) (lf 139100905906333) (lf 1794139) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034107016) (lf 98530627489893313900199942) (lf 15101321437)) (node (node (lf 5570207763) (lf 13087522846) (lf 5570207763) (lf 5570207763)) (lf 132503030849681) (lf 6241755205) (lf 1958123)) (node (node (lf 1476558856) (lf 15772074038) (lf 1476558856) (lf 1476558856)) (lf 106115288719541) (lf 14295916691) (lf 1728691)) (node (node (lf 88255274414894044026257412) (lf 15033262176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 96114251527134608856891438) (lf 16846119067) (lf 3277077))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 8486466157489704943750) (lf 55531914428452)) (node (node (lf 29139004465171) (lf 548899) (lf 29139004465171) (lf 29139004465171)) (lf 3691405331) (lf 5436465223) (lf 139104127590605)) (node (node (lf 51129237020685) (lf 12885934144) (lf 51129237020685) (lf 51129237020685)) (lf 12819341499) (lf 119311307415701) (lf 68727732019293)) (node (node (lf 30239724216359) (lf 16912449643) (lf 30239724216359) (lf 30239724216359)) (lf 12953575609) (lf 105181121517887267174711324) (lf 3260715))) (node (node (node (lf 110510650499207) (lf 123154966773776) (lf 110510650499207) (lf 110510650499207)) (lf 8707709976289488437388) (lf 119310502109321) (lf 56631493189671)) (node (node (lf 117110136348821) (lf 123156577386536) (lf 117110136348821) (lf 117110136348821)) (lf 103915996995749) (lf 14966972559) (lf 132507191861423)) (node (node (lf 10671579287) (lf 16107724912) (lf 10671579287) (lf 10671579287)) (lf 95509714830349899919687708) (lf 122609976533143) (lf 572024230268092478)) (node (lf 100617059360903) (lf 1613893) (lf 139103053652125) (lf 3277119)))) (node (node (node (node (lf 1409392645) (lf 3244369) (lf 1409392645) (lf 1409392645)) (lf 97318121808009) (lf 125908377182341) (lf 123710025195679)) (node (node (lf 113811198828687) (lf 126454307012636) (lf 113811198828687) (lf 113811198828687)) (lf 26941189333009) (lf 1925325) (lf 132506789388489)) (node (node (lf 100615985488019) (lf 138550545711156) (lf 100615985488019) (lf 100615985488019)) (lf 105015777091751) (lf 123709085524113) (lf 811059)) (node (node (lf 417827) (lf 131955623329876) (lf 417827) (lf 417827)) (lf 1564735) (lf 6376087635) (lf 3260675))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (lf 385059) (lf 127007486189767) (lf 1013431976714764496)) (node (node (lf 12013707411) (lf 123155906297886) (lf 12013707411) (lf 12013707411)) (lf 132504104607917) (lf 7315496973) (lf 68727060930661)) (node (node (lf 10404369013426366930962) (lf 12885450816) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 105565532897460) (lf 8043744303020015894674) (lf 16577650871)) (node (node (lf 99517145063557) (lf 15033417824) (lf 99517145063557) (lf 99517145063557)) (lf 106115691405471) (lf 68725987057755) (lf 3178789))) (node (node (node (lf 22541129293831) (lf 85771570872336) (lf 22541129293831) (lf 22541129293831)) (lf 7315234853) (lf 44535120453641) (lf 130307497681061)) (node (node (lf 3556941829) (lf 1925155) (lf 3556941829) (lf 3556941829)) (lf 12550840499) (lf 6375989319) (lf 8855504637150434525356)) (node (node (lf 10537361557) (lf 14362001475) (lf 10537361557) (lf 10537361557)) (lf 16845889723) (lf 972894631594852500) (lf 139105067180221)) (node (node (lf 56627600613383) (lf 138554572243056) (lf 56627600613383) (lf 56627600613383)) (lf 12953559217) (lf 139103053766869) (lf 3211569))) (node (node (node (lf 110512261111941) (lf 131951059927056) (lf 110512261111941) (lf 110512261111941)) (lf 3288719375) (lf 7969930299079227113608) (lf 60480052314150)) (node (node (lf 954862087519248530) (lf 15771959336) (lf 954862087519248530) (lf 954862087519248530)) (lf 103915996881045) (lf 53331750412305) (lf 1076488969238724782)) (node (node (lf 14966579343) (lf 1597566) (lf 14966579343) (lf 14966579343)) (lf 106115557187765) (lf 9076798002144061571222) (lf 8523849793)) (node (lf 819750800968704134) (lf 46734143692805) (lf 1826911) (lf 3195205))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211591) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 97926090784102505085681668) (lf 53332690001951)) (node (node (lf 42333143965709) (lf 92369446043676) (lf 42333143965709) (lf 42333143965709)) (lf 11879702695) (lf 647245) (lf 9076870068535266394278)) (node (node (lf 5838659603) (lf 105565196386356) (lf 5838659603) (lf 5838659603)) (lf 846777897163456660) (lf 101553901350691461298487312) (lf 132507057856721)) (node (node (lf 12953313425) (lf 13422649416) (lf 12953313425) (lf 12953313425)) (lf 106115557138589) (lf 119311441764553) (lf 1024097))) (node (node (node (lf 10000343173) (lf 3277149) (lf 10000343173) (lf 10000343173)) (lf 128104984289417) (lf 1630279) (lf 122609976598687)) (node (node (lf 26939175837705) (lf 10470015004) (lf 26939175837705) (lf 26939175837705)) (lf 62126769446953) (lf 1925339) (lf 1080992019110461608)) (node (node (lf 118209782210711) (lf 109963377180726) (lf 118209782210711) (lf 118209782210711)) (lf 135801968320663) (lf 5839167571) (lf 2023635)) (node (node (lf 29139809902597) (lf 14362173526) (lf 29139809902597) (lf 29139809902597)) (lf 69823350956079) (lf 14832853203) (lf 3178761))) (node (node (node (lf 10134560903) (lf 3211631) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 127008023109831) (lf 1053968771944571074)) (node (node (lf 12013756563) (lf 131951999451166) (lf 12013756563) (lf 12013756563)) (lf 132504104607889) (lf 15906480325) (lf 110016824881924623630434348)) (node (node (lf 120409073868947) (lf 123158187999296) (lf 120409073868947) (lf 120409073868947)) (lf 4094124083) (lf 50583239802900) (lf 8255135803)) (node (node (lf 125906229436549) (lf 15301853284) (lf 125906229436549) (lf 125906229436549)) (lf 105015642808479) (lf 68725987057749) (lf 3162407))) (node (node (node (lf 4899020805) (lf 100065222246416) (lf 4899020805) (lf 4899020805)) (lf 12685025453) (lf 114912455614661) (lf 130307497435301)) (node (node (lf 46732801122309) (lf 100066832859176) (lf 46732801122309) (lf 46732801122309)) (lf 1482805) (lf 14027448519) (lf 62129856897103)) (node (node (lf 14832345229) (lf 15302418532) (lf 14832345229) (lf 14832345229)) (lf 33539064504349) (lf 52232641372183) (lf 139104999932092)) (node (lf 88859811120685952352403462) (lf 581699) (lf 123709890928797) (lf 3178813)))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (lf 22542538801160) (lf 112713432342661) (lf 52232909938719)) (node (node (lf 112709673787525) (lf 10469531676) (lf 112709673787525) (lf 112709673787525)) (lf 11745419407) (lf 745551) (lf 9076870067985174806694)) (node (node (lf 3691175943) (lf 116560312827956) (lf 3691175943) (lf 3691175943)) (lf 34638307581975) (lf 132505178595473) (lf 8892402629997261095088)) (node (node (lf 15100780689) (lf 13422805064) (lf 15100780689) (lf 15100780689)) (lf 103915996946589) (lf 119311374647496) (lf 794689))) (node (node (node (lf 13221601413) (lf 3277151) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 47833655336967) (lf 6510338141)) (node (node (lf 1204243) (lf 100066161770526) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 6241787981) (lf 876643)) (node (node (lf 1543675913) (lf 125356540198966) (lf 1543675913) (lf 1543675913)) (lf 9076626847213796245654) (lf 5839151123) (lf 2056371)) (node (node (lf 55528894275589) (lf 14362329174) (lf 55528894275589) (lf 55528894275589)) (lf 69823216672815) (lf 16846151899) (lf 3244303))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (lf 1925295) (lf 7896134315035445444742) (lf 59930162274341)) (node (node (lf 1946329107) (lf 12080021539) (lf 1946329107) (lf 1946329107)) (lf 3959857203) (lf 15906480269) (lf 139104396091597)) (node (node (lf 981886983818403986) (lf 15772155968) (lf 981886983818403986) (lf 981886983818403986)) (lf 8254906427) (lf 121510330785989) (lf 16846119099)) (node (node (lf 1026919682362613892) (lf 15436071014) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 35738289143856) (lf 51132995575837) (lf 3162411))) (node (node (node (lf 4899282953) (lf 109960827043856) (lf 4899282953) (lf 4899282953)) (lf 15906218149) (lf 128106595147913) (lf 1062975421309026468)) (node (node (lf 117110136283283) (lf 109962437656616) (lf 117110136283283) (lf 117110136283283)) (lf 29140413874196) (lf 16040714439) (lf 110621361578709332567638062)) (node (node (lf 423355409148067854) (lf 1925187) (lf 423355409148067854) (lf 423355409148067854)) (lf 33538661785629) (lf 51682885550102) (lf 8523735103)) (node (lf 100616656707719) (lf 1630403) (lf 139103053717709) (lf 3326269)))) (node (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (lf 128104447402149) (lf 125908377247941) (lf 105785658228184424664121374)) (node (node (lf 87420906365063) (lf 117658213859356) (lf 87420906365063) (lf 87420906365063)) (lf 8781505959783715618958) (lf 1695949) (lf 132506789404873)) (node (node (lf 47832447049751) (lf 12080472116) (lf 47832447049751) (lf 47832447049751)) (lf 34088551759894) (lf 123709085556881) (lf 1007715)) (node (node (lf 123155906789520) (lf 126458065109076) (lf 123155906789520) (lf 123155906789520)) (lf 7084401006900703232156) (lf 6376104027) (lf 3195139))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385069) (lf 98531217785703672605851654) (lf 15101321433)) (node (node (lf 5570224147) (lf 109961766567966) (lf 5570224147) (lf 5570224147)) (lf 106114751766697) (lf 7315497029) (lf 1925347)) (node (node (lf 180232) (lf 131953610063926) (lf 180232) (lf 180232)) (lf 101717107974313) (lf 14698602707) (lf 1126035161941164210)) (node (node (lf 99517413531813) (lf 15772418144) (lf 99517413531813) (lf 99517413531813)) (lf 96114251527134608856825886) (lf 9224371956933029675162) (lf 3277079))) (node (node (node (lf 7305658333200028598407) (lf 3244411) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 1646665) (lf 486444291670442020)) (node (node (lf 1946329093) (lf 1597475) (lf 1946329093) (lf 1946329093)) (lf 3959840787) (lf 6376005711) (lf 139104127590573)) (node (node (lf 270231922305826828) (lf 13422362691) (lf 270231922305826828) (lf 270231922305826828)) (lf 12685107379) (lf 121510330671253) (lf 68726792364093)) (node (node (lf 56628003282983) (lf 16913358972) (lf 56628003282983) (lf 56628003282983)) (lf 12953575601) (lf 123709890978005) (lf 3309867))) (node (node (node (lf 110512261111943) (lf 125353990062096) (lf 110512261111943) (lf 110512261111943)) (lf 1433647) (lf 128106595131529) (lf 60480052543558)) (node (node (lf 117110136283269) (lf 125355600674856) (lf 117110136283269) (lf 117110136283269)) (lf 103916265447589) (lf 8781650092566125265038) (lf 131407143362735)) (node (node (lf 10671579279) (lf 16912449603) (lf 10671579279) (lf 10671579279)) (lf 95509714830349899919622172) (lf 135804653068439) (lf 1040509)) (node (lf 127005875364007) (lf 46734412161093) (lf 8265136760400524181660) (lf 3309887)))) (node (node (node (node (lf 2483200005) (lf 3293521) (lf 2483200005) (lf 2483200005)) (lf 128104984289445) (lf 8412670172896167502018) (lf 123710025162959)) (node (node (lf 783713206245908614) (lf 10469859356) (lf 783713206245908614) (lf 783713206245908614)) (lf 35737416605737) (lf 1695939) (lf 132506789388457)) (node (node (lf 118208171532435) (lf 12080627764) (lf 118208171532435) (lf 118208171532435)) (lf 101717107859607) (lf 132505178546321) (lf 679987)) (node (node (lf 811043) (lf 138552693194836) (lf 811043) (lf 811043)) (lf 35738356244535) (lf 8255168603) (lf 3285391))) (node (node (node (lf 4764803079) (lf 3260781) (lf 4764803079) (lf 4764803079)) (lf 483375) (lf 113812943986823) (lf 1859683)) (node (node (lf 14161191059) (lf 125354929586206) (lf 14161191059) (lf 14161191059)) (lf 132503030833297) (lf 14027432133) (lf 62129722662989)) (node (node (lf 10404369013426501148690) (lf 13087801408) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105565532897448) (lf 1744981) (lf 135805122822326)) (node (node (lf 125906229469349) (lf 15301697636) (lf 125906229469349) (lf 125906229469349)) (lf 106115691372719) (lf 53332555816989) (lf 3227941))) (node (node (node (lf 2751537159) (lf 86871082516496) (lf 2751537159) (lf 2751537159)) (lf 7315365933) (lf 43985364631620) (lf 125909316706469)) (node (node (lf 5704425477) (lf 16107044899) (lf 5704425477) (lf 5704425477)) (lf 12148170899) (lf 7449731143) (lf 9298240007368015970476)) (node (node (lf 12684861595) (lf 14362894422) (lf 12684861595) (lf 12684861595)) (lf 12550824091) (lf 990909030104334484) (lf 139105067049149)) (node (node (lf 56628540203047) (lf 16107159664) (lf 56628540203047) (lf 56628540203047)) (lf 12953526449) (lf 121510733455517) (lf 3244337))) (node (node (node (lf 110512261177481) (lf 138548129792016) (lf 110512261177481) (lf 110512261177481)) (lf 7449485359) (lf 8560226109437932765320) (lf 128108608413863)) (node (node (lf 954862087519248516) (lf 131952670539816) (lf 954862087519248516) (lf 954862087519248516)) (lf 846777897163571364) (lf 53331750395921) (lf 1974385)) (node (node (lf 8191210140077751713934) (lf 116561655005256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139101174472891) (lf 9076770979996205891734) (lf 1040497)) (node (lf 1035923583082487942) (lf 55530236715013) (lf 53332690034775) (lf 3227973))))) (node (node (node (node (node (lf 1106053) (lf 3227975) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 97926681079912863791333380) (lf 53332689936415)) (node (node (lf 9887797121270329483268) (lf 98966515908636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819243183) (lf 630851) (lf 8781695141208057757862)) (node (node (lf 2080563207) (lf 12080144436) (lf 2080563207) (lf 2080563207)) (lf 1499191) (lf 123709085573321) (lf 132507057660081)) (node (node (lf 15100797073) (lf 15772221512) (lf 15100797073) (lf 15100797073)) (lf 139101174472885) (lf 123709622509769) (lf 1024065))) (node (node (node (lf 11074084997) (lf 3342685) (lf 11074084997) (lf 11074084997)) (lf 128105521160329) (lf 47834058006599) (lf 1008928926708908190)) (node (node (lf 360297316978098184) (lf 10603487262) (lf 360297316978098184) (lf 360297316978098184)) (lf 62125695639569) (lf 1053962173398220994) (lf 1049465172316979368)) (node (node (lf 118209782145159) (lf 116560447045686) (lf 118209782145159) (lf 118209782145159)) (lf 7010591510958326464662) (lf 6107603027) (lf 2023603)) (node (node (lf 55528894308389) (lf 15772336214) (lf 55528894308389) (lf 55528894308389)) (lf 34638576148511) (lf 16846135515) (lf 3178765))) (node (node (node (lf 11208302727) (lf 3244399) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 118211393151111) (lf 1876069)) (node (node (lf 14161240211) (lf 138549069316126) (lf 14161240211) (lf 14161240211)) (lf 8855234388183685070992) (lf 13758931085) (lf 139104396091621)) (node (node (lf 837756402579759250) (lf 125357211287616) (lf 837756402579759250) (lf 837756402579759250)) (lf 8254890043) (lf 46734747664404) (lf 114248139091603012690067514)) (node (node (lf 810742502202318980) (lf 15772467302) (lf 810742502202318980) (lf 810742502202318980)) (lf 864796144299262110) (lf 53332555767837) (lf 3211559))) (node (node (node (lf 2751602697) (lf 105562780467216) (lf 2751602697) (lf 2751602697)) (lf 15906250925) (lf 128106595147973) (lf 1062977070778040516)) (node (node (lf 83418980840616371454885892) (lf 105564391079976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 33538661720085) (lf 14966989007) (lf 62129856897071)) (node (node (lf 8117414155484147122316) (lf 15435874371) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570860085) (lf 51682885648454) (lf 1139548160517701820)) (node (lf 100617059377319) (lf 680003) (lf 139103322218701) (lf 3244349)))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (lf 26391030841352) (lf 125908377215173) (lf 69825364418639)) (node (node (lf 918820095555379332) (lf 13087506460) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452263) (lf 745539) (lf 132506789404901)) (node (node (lf 5838659591) (lf 117659824472116) (lf 5838659591) (lf 5838659591)) (lf 34088551858214) (lf 123709085556937) (lf 1085498367919390896)) (node (node (lf 15101075613) (lf 117661971955796) (lf 15101075613) (lf 15101075613)) (lf 139100905971885) (lf 123159866687688) (lf 14167666970339222224960))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (lf 8560118005452542083208) (lf 56630687948871) (lf 6510338129)) (node (node (lf 1543675923) (lf 105563719991326) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 7315529805) (lf 1007723)) (node (node (lf 1476558856) (lf 126456051843126) (lf 1476558856) (lf 1476558856)) (lf 9076653869361651826838) (lf 14430150867) (lf 1859795)) (node (node (lf 88253503491431971867082756) (lf 125359358771296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216672799) (lf 14967070875) (lf 3260687))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (lf 128655344124076) (lf 8486430125394151096454) (lf 59380406698052)) (node (node (lf 3556941843) (lf 12214255651) (lf 3556941843) (lf 3556941843)) (lf 3557187603) (lf 8707854109071898083468) (lf 139104396091565)) (node (node (lf 981886983952621714) (lf 131954281152576) (lf 981886983952621714) (lf 981886983952621714)) (lf 3959840795) (lf 121510599237829) (lf 1135045110511911098)) (node (node (lf 1026919682631049348) (lf 16107044971) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115691421873) (lf 68725718556701) (lf 3195179))) (node (node (node (lf 79791760605864921497911300) (lf 116557896908816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906349229) (lf 119311039013061) (lf 1062977070777794724)) (node (node (lf 99516339626117) (lf 116559507521576) (lf 99516339626117) (lf 99516339626117)) (lf 32988905898004) (lf 13893165199) (lf 132507192058063)) (node (node (lf 423372451913875470) (lf 1597547) (lf 423372451913875470) (lf 423372451913875470)) (lf 68723570810925) (lf 119311441649815) (lf 8523604031)) (node (lf 127005875314855) (lf 1728707) (lf 121510330736797) (lf 3211583)))) (node (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (lf 128105521160359) (lf 117111747289221) (lf 105785658223678075989245982)) (node (node (lf 113809185431687) (lf 123155772080156) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 1679555) (lf 132506789404841)) (node (node (lf 47832446984199) (lf 15772057652) (lf 47832446984199) (lf 47832446984199)) (lf 279253416822489110) (lf 132505178579089) (lf 1007667)) (node (node (lf 303139) (lf 14227955796) (lf 303139) (lf 303139)) (lf 9298023808194401632412) (lf 8255152219) (lf 3227907))) (node (node (node (lf 1105927) (lf 3178861) (lf 1105927) (lf 1105927)) (lf 483373) (lf 98531217821735768159698950) (lf 15101305049)) (node (node (lf 10134659219) (lf 116558836432926) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 5167947789) (lf 2056427)) (node (node (lf 163848) (lf 138550679928886) (lf 163848) (lf 163848)) (lf 106115288719529) (lf 14430134419) (lf 16577781975)) (node (node (lf 95119098552453) (lf 131956428636256) (lf 95119098552453) (lf 95119098552453)) (lf 96114251522628260181950494) (lf 1810525) (lf 3244315))) (node (node (node (lf 1122313) (lf 3342715) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 44535120453701) (lf 59380406452260)) (node (node (lf 3557007381) (lf 15033172003) (lf 3557007381) (lf 3557007381)) (lf 92484965266054652776169490) (lf 7449747535) (lf 130307497500845)) (node (node (lf 414347110381682700) (lf 14227767363) (lf 414347110381682700) (lf 414347110381682700)) (lf 12685107355) (lf 990910679573217476) (lf 563017030879117372)) (node (node (lf 30239321546759) (lf 1032299) (lf 30239321546759) (lf 30239321546759)) (lf 106115557171377) (lf 139103322218715) (lf 3326251))) (node (node (node (lf 92918464454789) (lf 9664552976) (lf 92918464454789) (lf 92918464454789)) (lf 3288719399) (lf 119311039013001) (lf 60480052543526)) (node (node (lf 810733704834072708) (lf 126455112319016) (lf 810733704834072708) (lf 810733704834072708)) (lf 103916265447573) (lf 1712209) (lf 1080995317913796814)) (node (node (lf 12819095707) (lf 16913031292) (lf 12819095707) (lf 12819095707)) (lf 95509714816837451367415836) (lf 9076798002144061571270) (lf 8523849841)) (node (lf 127005338427527) (lf 55530505183301) (lf 9298167940976811278492) (lf 3350935)))) (node (node (node (node (lf 4630683653) (lf 3342673) (lf 4630683653) (lf 4630683653)) (lf 101716168319113) (lf 7822338331541218279556) (lf 123710025162911)) (node (node (lf 927828394321764486) (lf 15771861020) (lf 927828394321764486) (lf 927828394321764486)) (lf 26941055115281) (lf 1794255) (lf 128108474212521)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (lf 135802102669463) (lf 132506252353681) (lf 67076786634802)) (node (node (lf 1351717) (lf 14228111444) (lf 1351717) (lf 1351717)) (lf 35738356211759) (lf 6376087579) (lf 3293443))) (node (node (node (lf 2617434119) (lf 3309933) (lf 2617434119) (lf 2617434119)) (lf 876591) (lf 127008023060679) (lf 6913040483)) (node (node (lf 10403111059) (lf 126454441230366) (lf 10403111059) (lf 10403111059)) (lf 106114751733905) (lf 14832771277) (lf 62129722662957)) (node (node (lf 120407194837147) (lf 109964048269376) (lf 120407194837147) (lf 120407194837147)) (lf 105565532881064) (lf 46734814781461) (lf 2056315)) (node (node (lf 125905424130181) (lf 15772450916) (lf 125905424130181) (lf 125905424130181)) (lf 106115691372703) (lf 68725718605909) (lf 3260709))) (node (node (node (lf 4899020807) (lf 9663963152) (lf 4899020807) (lf 4899020807)) (lf 7315234829) (lf 40136872591368) (lf 130307766132933)) (node (node (lf 5704687637) (lf 16912449571) (lf 5704687637) (lf 5704687637)) (lf 12550856883) (lf 5302181903) (lf 9298226494919463764140)) (node (node (lf 14832345243) (lf 15033172035) (lf 14832345243) (lf 14832345243)) (lf 16845856923) (lf 990910679573102740) (lf 139104127525053)) (node (node (lf 56628540137479) (lf 16912466044) (lf 56628540137479) (lf 56628540137479)) (lf 869299194305118384) (lf 139103053766813) (lf 3326257))) (node (node (node (lf 756683911430455428) (lf 9664708624) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228243495) (lf 8560262138234951729288) (lf 131407143526599)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 846777897163571348) (lf 62128917192777) (lf 7584211053)) (node (node (lf 10671595665) (lf 117661166649416) (lf 10671595665) (lf 10671595665)) (lf 139100906021045) (lf 9076798002144061472918) (lf 1040481)) (node (lf 1035927981531652230) (lf 55531042086981) (lf 53332690034719) (lf 3293509))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcba3a3c6af0e8d 0xcaa193c3270e4e 0x14942b4432f85b2 0x278e302856c93c3) (w 0x279616580df05d5 0x279e33c871b0625 0x4c24f4c0df0261 0x25c05549eb8222)) (q (w 0x1082048c4a70122 0x155c2ac86c70062 0x25e29887490ec2 0x56e0ad80b9028d) (w 0x15624f6c71d0ad1 0xc424f7c7610e56 0xbfa4f8c1150596 0x15fa10fc303043e))) (q (q (w 0x10e42bcc5790e4a 0xc7c17f457f8c3a 0x27ce208855a863f 0x35c17549f581ea) (w 0x278e08589e293ef 0x231a4fcc7210ec1 0x26e44a889fb8312 0xeec1e0824e93fb)) (q (w 0x27fe31f86748777 0x20f2500c8531019 0x251a41ec8251092 0x280e473893f0d3e) (w 0x155a502c43f0af9 0x11042bc4a078812 0x1e763ce87ae9413 0x93a02ac1f100a9)))) (q (q (q (w 0x10242af47af856a 0x283616582ec9417 0x204a507c6c70ed1 0x90c24987d5105e) (w 0x28460f6832c9027 0x284e07682dd05fd 0x1d9250ac2c107bd 0x1e8c3eb4a17870e)) (q (w 0x7b419347d78486 0x1c6c3294a19877e 0x28761c887649437 0x156250fc74b049d) (w 0x1b343b44a218be2 0x15f2512c5f31447 0xbfa513c7210882 0x79c1934a298722))) (q (q (w 0x28b6399857c9457 0x1c22517c6b90ed1 0x1ccc1964a318d8e 0x1d242da4a338e4a) (w 0x28de2f3863a946b 0x90a51cc71d0a8d 0x17ac50e47d58faa 0x28f627686fa9477)) (q (w 0x1c4a51fc4c50e11 0x4a520c6cf056e 0x1cec19648b39166 0x28a616c8a289487) (w 0x291635082c10461 0x19aa505c5ef1415 0x1d3439a4a47881e 0x292e38e82ea9493))))) (q (q (q (q (w 0x1f44526c84d0f2d 0xe3c1274a4f800a 0x29344074a5186fe 0xba2526c493000a) (w 0x21344074a538596 0x295e301856694ab 0xc3a52cc6d30ccd 0xe4c1274a5b8596)) (q (w 0x1e8c3d043818702 0x1e8616e80c88727 0x150c3d1c7190c9d 0xf0c134824e94bb) (w 0xb64197830105fe 0x298616f873494bf 0x82a074c0e91451 0xb7c1274a63834e))) (q (q (w 0x299e3a4873494cb 0x29a62e380e30a89 0x29ae4a383f9127d 0x1b7c38882670e11) (w 0xfe42a14a6d8e12 0x29c606c888694df 0x1e5e3cc87970009 0x1e66145828507bd)) (q (w 0x29ce176871d0a89 0x4d253ac4f70e21 0x14d45244a7780ce 0x29ee036845e94f3) (w 0x244e48583f91225 0x249253ec0ff0261 0xcaa53fc92d07f2 0xbf2532c1f514ca)))) (q (q (q (w 0xd6c39a4a8185b2 0x93c53282df1507 0x7ac1274a8583ea 0x2a2606f8a0c950f) (w 0x2a02527ca4f0485 0x1f441214a8b8386 0x203e40784928fa3 0x16d2546c37b049d)) (q (w 0xa945314a8f827e 0x2a4e13482fe9523 0x27a254ac0df05d9 0x37c53849e98212) (w 0x2a5e164830294e3 0x2a66036806910c1 0xc5254dc6d50cd1 0x1e440024a9d8212))) (q (q (w 0xebc54e47918f26 0x2a7e08681348f27 0x22b2550c2df06c1 0xb2c1894aa38216) (w 0x2a9e20d866a954b 0xe5e1378359072d 0x832554c0db026d 0x106c2af4aab834e)) (q (w 0x2abe065855c955b 0x2ac647886031201 0x2ace29982e10e69 0x2ad648f81ef11cd) (w 0x1cd255bc52f0af5 0x20aa1aec35f06ba 0x280630b84931402 0x21ca546c3831519)))))) (q (q (q (q (q (w 0x14bc2ad4ab980ce 0x2af638d86509577 0x45418b4abf85da 0x13043854317875e) (w 0xa340504ac18e22 0x2b16036820e9587 0x15b2563c2630395 0x19d2564c42b0c26)) (q (w 0x2222565c56b0e32 0x98c17e4acd81b2 0x2b3e13387630e5a 0x1a92568c5cf0a89) (w 0x161c23d847f0a32 0x91412383c695a7 0x24003812a95ab 0x2b6630e857695af))) (q (q (w 0x15da56dc5831575 0x15f256ec5350c32 0x2b7e39d811f0a6e 0x18d62c086350af9) (w 0x2b86036806710d9 0x2b8e1c389d51519 0x1fea572ca6b0a8d 0x72c17e47fb90a6)) (q (w 0xcb2573c24705b6 0x1be2574c05100a6 0x1bac4094aeb89da 0x190c34246e98dd2) (w 0x1bfe37f875695db 0x26ac4ef8613118d 0x74407f832c8eaf 0x2bc639682fe95df)))) (q (q (q (w 0x151c2db80cb0eca 0x7d41944af38a86 0x178c2f580f895eb 0x2bde003800d0eca) (w 0x15ea57cc3b9049d 0x160c55b4afb8c6e 0x940138304956f 0x2bfe363876295fb)) (q (w 0x2622580c76313a9 0x2672581c9a90856 0x1dd449c4b058eea 0x2c263988300960f) (w 0x2c2e34d85190e21 0x15e21c9c3930009 0x1cdc3444b0d8c32 0x2c460358462961f))) (q (q (w 0xcb2589c775133d 0x1df44ef4b1583f2 0x2c663ba89d4962f 0xc0258dc353078d) (w 0xa3c1944b1d838a 0xcbc145832c963f 0x1d2c1278b2185b2 0x1dd44a84b238e42)) (q (w 0x2c9e31f8676964b 0xcba594c73915e9 0x2c8458d4b2b8e72 0x1df44a74b1b865e) (w 0x2a4e5498300965b 0x1cd2597c6c71659 0x18fc33c4b3186b2 0x2c8452f8b1a9667))))) (q (q (q (q (w 0x1da252fc2d905fe 0x103c0e54b1b84da 0x2cde180855b166b 0x4ac59cc04f0651) (w 0x2cf62928ad09677 0x199a59fc5e30ab1 0x24725a0c6c90816 0xdf41274b438eea)) (q (w 0x1dd448d4b458712 0x9141258398968f 0x2d2e32186829693 0x101c2498a550ff9) (w 0x1e043c589dc94ab 0x1e1c3c589da969b 0x2d46394866c969f 0x1e0c58b4b538ec2))) (q (q (w 0x262c1fc89c2962f 0xac13581ca96ab 0x2b0e0268ac284d7 0x1bea3a7c6b70e9d) (w 0x1acc37b46fb8d66 0x114e1f684528def 0x1912227c3ed089d 0xfb4226464587e2)) (q (w 0x10761f5841c889b 0x108a29dc3ef0a75 0xfac20f442387d6 0x10861f58420883f) (w 0x11422bfc5870afd 0x1acc37c445187da 0x1b6e35886da8df3 0x1b7a36ec6b10db9)))) (q (q (q (w 0x1acc51e46df8d62 0xe5e3ad8396947b 0x1b12575c6b315d5 0x1c9c18f46c58d52) (w 0x7860cc81e0863f 0x78a0f2c19903c9 0x66c16b41e38332 0x101e1f1840685af)) (q (w 0x10da219c3e50865 0xf9421a443787ca 0x6be0cb81ae886b 0x1012376c6ab0dd9) (w 0x1ab4320440587c6 0x6c60cb81b08c83 0x28620d9c1970365 0x42c5644a198242))) (q (q (w 0x2b3e1c78ace96af 0x25a532c73914c9 0x1aac37440978946 0x2a1639c8a848dd3) (w 0x12048c00f0121 0x1e54002479f8f3e 0x163cd80048f2b 0x90a3cdc7cd0485)) (q (w 0x1f4c12147cd8f9e 0x1f3e3f082d68487 0x124a16bc7e305ad 0x203424947d39016) (w 0x1f8e40884928fc3 0x1902249c8150925 0x20cc320480b906a 0x203642b87468c83))))))) (q (q (q (q (q (q (w 0x1d1a408c8510e8d 0x213c3e2474790aa 0x200e42788028f8b 0x210a40ac84f1051) (w 0x213c3cd4829909e 0x1f4e42787d28f37 0x1e52419c8531071 0x214c3e6479590a6)) (q (w 0x1f8642987e08f9b 0x1ef2408c8531021 0x21343fe47bd909a 0x201e42688068ffb) (w 0x123dfc8490f7d 0x212412140059092 0x1f8e42487e28487 0x20723ffc82f0ffd))) (q (q (w 0x20bc3cf481d905e 0x1ec63fb87b08f3f 0x1f2a3e1c7f70f85 0x1fdc3f647cb8fee) (w 0x1f7e3fb87de8fdb 0x4a24ec49d0025 0xfac00943ef87de 0x1fde46a801287d7)) (q (w 0x4a417c96f0025 0xfb400943e187c2 0xfc61f8801287db 0x4a24bc4970025) (w 0x23ac00944a38946 0x20e64b28012906b 0x4a421c9590025 0x25dc0094849927a)))) (q (q (q (w 0x213e4bd8012909b 0x4a428c9730025 0x248c009485392ba 0x215e4b4801290ab) (w 0x4a46ac9610025 0x21ac00948eb9212 0x4e447801290d7 0x129a008c011094d)) (q (w 0x3c253400b8016 0x129e19b8a18801f 0x1902405c19d1015 0x29941934641833a) (w 0x25e24c8096911f 0x2afa048c0070121 0x69c32b4909834e 0x69c50d82e89247))) (q (q (w 0x14cc20883ee927b 0x25662f185590abe 0x257616782cd149d 0x69617782eb034a) (w 0x146434d840f0905 0x1464209848292c3 0x1ce434449658d36 0x1d924b7c1ef12d3)) (q (w 0x1cac4b9c6db04de 0x27bc2ac855f098a 0xebc4f849778bc6 0x1464350848092f7) (w 0x95425a881293e3 0x286632886530d52 0x15b4296842d0f2d 0xfe44c64a1b8ad2))))) (q (q (q (q (w 0x6ec1804a65938a 0x277a5acc2d9157f 0x2d763c38b5b8f02 0x28ce51981ed07dd) (w 0x18ea4b9c9730ec1 0xfcc2ae4b5f8a16 0x2d8e01782fc96c3 0x2932573cae705b6)) (q (w 0xc425b2c5290a4e 0x3642a44b67957a 0x2dae06c813696d3 0x1c64182819f0ca5) (w 0x2db62a485430196 0xbf4264826d0db5 0x1c8439387630eca 0x2dc651c82ea96df))) (q (q (w 0x1da43b28267143d 0x7540ed8a4e84cf 0xbc13681ca943f 0x1d9439682fd05fe) (w 0x2b9c17f4a4f8ed2 0xabc1274ae785b6 0x40c3cb42af8572 0x2dce0ec86768573)) (q (w 0x15f25bac63f0dc6 0x35409b4b778e56 0x2dee0ec8b2696f3 0x2df609a830d041d) (w 0x82a5bfc1031499 0x3225c0c199032e 0x1ed25c1c537023a 0x222208cc119000a)))) (q (q (q (w 0xe4a3dac8650316 0x3740688b85821a 0x4c25c3c137026a 0xe4a5c4c10301a2) (w 0x2e245c3806300ba 0x40c1698310970f 0x4941df832a9717 0x2e3639d82d90666)) (q (w 0x2bbe1058aef0261 0x2e3e49c83bf1191 0x2e46452818b10fd 0x2e4e06881010261) (w 0xc425cac3331501 0x4240984b978e3a 0x2e6e3a587649733 0xfaa5cec0050f65))) (q (q (w 0x10125cfc44101da 0x2e8632786510352 0xbfc0cf80cb15dd 0x1cec16c83331502) (w 0x219c0bf888a95df 0xc0c01984209747 0x15743968585098a 0x3cc3b287690ab2)) (q (w 0x4c25d2c52f0be2 0x19e25d3c103019a 0x3d41f04ba983b2 0x3cc2ac4bab81da) (w 0x17b45034bad8be2 0x2ec6066879e975f 0x2c00780111091 0x2ed61fc84629767)))))) (q (q (q (q (q (w 0x75c1894bb780da 0x2c007884e9773 0xccc1954bbb93b2 0x1740838134977b) (w 0x67432888d8977f 0x43415c419d832e 0x236603681348573 0x2f060c5818110b9)) (q (w 0x3b45e1c127109d 0xbf417f857b005e 0x1cec16c83330b0a 0x2f162978939131a) (w 0x28225e3c1090621 0x3545c24a098246 0x2e1609b8ba7026a 0x258c4ba86bb0c9d))) (q (q (w 0x2c8235dc3e307d2 0x228c57180d914fa 0x1fca5e4c333070a 0x90e1a183b50486) (w 0x15625e5c63f03c9 0x16142ac4bcd8196 0x24fc5e8c0f3179f 0x156a5e9c52f1116)) (q (w 0xf8c2a14bd58196 0x41c5264bd787ce 0xc0c16c833c97b3 0xfc1064bdb860a) (w 0x222a5eec05d026a 0x2e344634bdf81b2 0x1b1441987da97c3 0x95425788338552)))) (q (q (q (w 0x1f4c41b86c497c7 0x2f9e031820c97cb 0x1ffc154840504ee 0x1b14420883f0fbe) (w 0x2fa612a864d096a 0x9545f2c6a917c9 0xaa43cd87d897d7 0x2fbe00f865697db)) (q (w 0x1fec3f083e91741 0xc3a3fdc5031032 0x193c32b871b0406 0x1cdc21f857697e3) (w 0x2fd612a86c497e7 0x7c20283931001 0xccc17f4bf787c6 0x2eb44524bf985b2))) (q (q (w 0x23845c2852f0b0a 0x1b14420899f12f2 0x14bc2c2857a970b 0x4d41038312975b) (w 0x2ff600f813697f7 0x2ffe1f283e314f5 0x1c7c54bc19f152d 0x1942601c6511803)) (q (w 0xa3c5284c058d5a 0x47c4264c078d66 0x2f645004c09824e 0x2f6619989389403) (w 0x302e13c82770629 0x832606c279061d 0x140a607c199032e 0x1e5a608c52714de))))) (q (q (q (q (w 0x83408081070352 0x205c281806d026a 0x39a40bc7d3101e 0x1cdc5d64b9d973a) (w 0x194a609c98d139a 0x23225e5c20d1796 0x24e44a98c15971a 0x30660208678982f)) (q (w 0x9f613e8277164d 0xb443ca810d17f5 0x306e1548bed0fb6 0x4da60ec18510fd) (w 0x194260fc06301ba 0x30744644c218c7e 0x2d92612c9531847 0x2f5c2a2854907fe))) (q (q (w 0x2db41c38bc8984f 0x124c1ff89530666 0x1cec61380d10726 0x2efc5eb8c1f1272) (w 0x3445264bc993ae 0x2f5c2a1854507fe 0xc12614cc1f177e 0x2862615c33315c6)) (q (w 0x2f5c1048c29047e 0x4d438d871d05a2 0x8fe5e4810917f6 0x2c9c5fa82031841) (w 0x9f430b86ed0912 0x30a627086749793 0x4dc616c06d0809 0x30be1c98b9d1002)))) (q (q (q (w 0xe4a5fec06317f9 0x6a409b8135015e 0x2ff46164c318412 0x9dc6188657041a) (w 0x124c3fe87df0552 0x24e23efcbe5101e 0x1f7415482751856 0x4d406580af0f2e)) (q (w 0x67c10481a9026e 0xe1c1c288a2985b 0x30d61c38bf89867 0x4c4065893913be) (w 0x18c2008bca986f 0x1f6c3ec87950f8a 0x304c4cf44018552 0x9f4106806d0f8b))) (q (q (w 0x3fc080840104ee 0x2efc3ef8c2d186e 0x72a200c9d711c2 0xe1c61a82fd005e) (w 0x24e416c833313be 0x254c4bc840104a2 0x2fa432844018402 0x1c6c03682090ca6)) (q (w 0x10040848bfb026a 0x30942ff8607047e 0x1e143bf85fb11c2 0x306211fc7890f1a) (w 0x2240534401807e 0x185c04984890113 0x121427180888fb3 0x20c43d487ad0fb2)))))))) (q (q (q (q (q (q (q (w 0x2f5c06c8b870f2e 0x40c0868137183e 0x29a044c067026a 0x1e543ce801b0126) (w 0x1f12271c82b105a 0x20245e4843708c2 0x1e5c1c9883b108e 0x1e7614d84e30bf6)) (q (w 0x1b1404987b11081 0x7c00d8657014e 0x185c244879d0352 0x138e14d829f09c6) (w 0x2ffc4aa8b850c9d 0xf8c1f4848712ea 0x11845bd87c48f3b 0x1e7427184db09c2))) (q (q (w 0x3fc08681030112 0x238460b8135026e 0xa6c14f80670bf6 0x29c25d8a5c8113) (w 0x5ac0808a0107fe 0x12ee0338135183e 0x6c5ce80851401 0x4dc0b58101014e)) (q (w 0x25e425d8bbf026a 0x19c47082e513ae 0x42409a401b8112 0x17fc303801a810b) (w 0x1e24317823f0112 0x6e3bf87850f1a 0x2292044cc151271 0x2f8c328416b974a)))) (q (q (q (w 0x2fec60582090e36 0x2fd4328423f826a 0x152410487190956 0x101225dc1370a8a) (w 0x12bc5fa44e38956 0x200427186570bff 0x18be3cb83931076 0x1dfc3d6c78513bd)) (q (w 0x1f660c288c88f63 0x1f6e3c6877f1849 0x8ee11d8be30339 0x203c3e887451805) (w 0x1f7e619864b13ae 0x20b634a843f161d 0x28064ee898d139a 0x19440e88b0f8c7a))) (q (q (w 0x303c4a987df041a 0x1bb452e8b7b0a7e 0x1e5c420884b17ea 0x307c5eb8b8701b2) (w 0x4d4081810d181e 0x193a29fc1370196 0x2e144c647df8c7e 0x1f441a585a0970b)) (q (w 0x1c6435687970926 0x193c0d48c310e2a 0x1e745c2865717e2 0x40c29f8bf713be) (w 0x4d409b8c0f021a 0xa6c28084fb09fa 0x18c43ed8067053e 0x1dfc3c2878d182e))))) (q (q (q (q (w 0x4043cb883a8537 0x307c5df81310976 0x4ec0b7429f97ae 0x8dc24684d90766) (w 0x12ac1fc82a90a06 0x30421d9cbe314ba 0x5bc09d848d0912 0xecc11e827904f6)) (q (w 0x1fc43db87dd1036 0xa7c06880d90f2e 0x4ee5eb8c1f177e 0x82431783e90ca1) (w 0x4dc080806d00c6 0x8320b7cbbf0262 0x308431781e500da 0x1f743e382a904a6))) (q (q (w 0xa7e5f187970f2a 0x205a154c1a917dd 0x1c5435684ab0b42 0x81c26c86510cae) (w 0x40409a816d0412 0x2efc14f80b30162 0x2c65f1816f0552 0x121c2478bff0ff5)) (q (w 0x2f8c058848b12d6 0x1e446188be68163 0xc0a0b6c8371082 0x30ac4a8894d14a2) (w 0x8340cf893905b2 0x17fc0b780cb025a 0x25e40b8810102da 0x9d413c827704f6)))) (q (q (q (w 0x18c411d813b0162 0xe1c54040b1977e 0x5be4ef813b8666 0x8ee24684890a05) (w 0x254a0b7c16f12a5 0xa7e16c832d0666 0xa7c1d9c1d10419 0x4d407f816f033e)) (q (w 0x2c403389390e76 0x18c4033823e8163 0xa6c0588109026a 0x1e343c2877f0036) (w 0x12e45f2401b8f12 0x12cc25c86568163 0x34406685d2847f 0x203c3f18797104a))) (q (q (w 0x123e12a88328537 0x2f3a25dc333115d 0x2dfc5fd44d98a5e 0x195c38d86ad17fa) (w 0x8fc5f5819d0ca2 0x1cb43b2419d97ba 0x14fe1c384fb8606 0x17fe3278387145d)) (q (w 0x1aa45fa87d71081 0x16e42de80e68c5f 0x1e762a08bf681cf 0xc123ebcbd31281) (w 0x24e23edc3331866 0x9ec0b8416f82de 0x12e4327417184f2 0x1f7607f813484f7)))))) (q (q (q (q (q (w 0x124c2e185c91739 0xe4c00287b301ce 0x4d409b8103021a 0x254c29f89de81cf) (w 0x67c10481370196 0x30cc5fc47b38b6e 0x16e42de87f18fae 0x17243f847fb8b6e)) (q (w 0x32c3fd829b0b86 0x4c4036806300ba 0x2f823f8c5b7026a 0x174a3fdc953186a) (w 0x101406687fd1046 0x195a3fec5410f3a 0x26720b8c171091e 0x5c2247c98b09b2))) (q (q (w 0x121424687fb0ffa 0x18c02e80670196 0x4d409887f100da 0x2ef20b8c93913ae) (w 0xb6439d8953171e 0x1ff65c887d68fe3 0x205e2db85b90b7a 0x124c2e185c90ff9)) (q (w 0x18c0338393102e 0x16dc4eb820d00da 0x3fc3f88bbf0202 0x21fc28e80aa8ffb) (w 0x1b403389dd131a 0x1344561820d00ae 0xa7c0e882970ffa 0x3fc3f881690e76)))) (q (q (q (w 0x5c40b7826b1272 0x5be31687b30402 0xb4c036879d0ca5 0x2fec09a81310e36) (w 0xde20b8c23f17ba 0x18bc42083510fda 0x16642cb825517ea 0x39c0ce82a901aa)) (q (w 0xc3413b8137047e 0x39e0b8820d0616 0x54c26f80a71845 0x1e7461784f908c2) (w 0x20ec5fa86570a82 0x8fc5ee82e50f2e 0x4dc0b881090206 0x2fd441e85d282a7))) (q (q (w 0x54c60f82a901aa 0xb9409b80e7091a 0x39e4a9823f13ae 0x9e41da82371835) (w 0x2fd4328871b061e 0x81c002816d0fe6 0x424073806300ce 0x2f7411f81710206)) (q (w 0x1dfc4eb87b302de 0x23844bc87890036 0x18fc200401b8efe 0x54e297855c81cf) (w 0x1a5421f851d08f9 0x27744c689cd10fe 0x6e3c6801a82db 0x30120b7c06d08c1))))) (q (q (q (q (w 0x14bc5e841718d52 0x255c4468955033b 0xb645de425597fe 0xc360578b9c853f) (w 0x220226fc03307d5 0x166645a88b7033a 0x174e49384d91249 0x6a317c50108c5)) (q (w 0x7d4198401b8f0a 0x1fb636781ca8f67 0x2a7a3f8c77f1389 0x2d42a247f380ba) (w 0x3c41c40b581a2 0x1fc23fec00b0022 0xfcc0a9401b8036 0x6a40318210902f))) (q (q (w 0x14bc2c28a049037 0x20ce10283129047 0x4d409b803f0619 0x2632186cb81041e) (w 0x676452899f033a 0x15642ab8b9f0af9 0x14bc2c2873b13ea 0x20e64a0891f127e)) (q (w 0x24241ec73b053d 0x1d9442a86cf0e92 0x3d40768baf0ed2 0x14742978585070e) (w 0x24dc49285d3058a 0x24cc49a8865124e 0x54a41cc839107a 0x21244a0893f0822)))) (q (q (q (w 0x123c093811f186a 0x3d4426448f8ba6 0x2a7e06581308ba7 0x19c41c80ff091e) (w 0x254a247c05700da 0x1f7441e48398efe 0x1dfc49c4ac39072 0x6763bf819c96ff)) (q (w 0x250444583911749 0x32c09b4b8592a2 0x30cc5cfcbf9173b 0x2e160ce806d170a) (w 0x249c49b8c331749 0x2e165c2891f1112 0x123c1de8ae315dd 0xef45718b9e891f))) (q (q (w 0x16dc41c848f1586 0x2e140a88b7f0f0a 0x16dc00d87890f0a 0x62c4364ac38f1a) (w 0x2bbe29785590b0a 0x32c577818b10dd 0x6042cc4aef8262 0xfaa2cccaef0212)) (q (w 0x1b3c3a480ed0122 0x27d45d785590aae 0xb1429787690eca 0x224c45185850a3a) (w 0x227c450889110b6 0x19c3eb8c330b32 0x954186805700da 0x22ba2ccc81b05ca))))))) (q (q (q (q (q (q (w 0x3fc08485790c46 0xfac0988441001e 0x15642ab80cb01da 0x25342c289f5175e) (w 0x32c40b47d78a5e 0x1b427c813708c6 0x203c26887d7127e 0x24ec4a589410f2e)) (q (w 0x26323ebc7f312a2 0x15642c288178efe 0x61446348918a5e 0xb14048489f90fa) (w 0x213c3a486cf0a3a 0x1da44ee89d910fe 0x102444f877f0eca 0x14bc40b85850aae))) (q (q (w 0x2bbe44880f501da 0x2bbc5bfc387113d 0x224406581310212 0xfa42ff897495df) (w 0x1dfc4cf45ff87c6 0x1b40338aee970b 0x2bbe3eb8b8500ae 0x117c5cfc4f9086d)) (q (w 0x54c44883f308c6 0x4dc10780cb03b2 0x1e544028b8515de 0x17245d387d70bfe) (w 0x1e142cc81510b7a 0x2b0c3f98b811036 0x1e342db801b0f12 0x228c0c5887c8b33)))) (q (q (q (w 0xbc58d81ca8b7b 0x16f42e4cc350276 0x30cc10080670f6a 0x1f6c27d89368f6b) (w 0x67c10847d79866 0x1ed409b80cb0fae 0x1e3400d88390b6e 0x1ed62cc85c70b8a)) (q (w 0x53a2dec0670b79 0x59c00488918302 0x1d2c3a4826b0396 0x1da450e853f0d9e) (w 0x2b0c0c5887a9587 0x2b0e3bf8c2290f7 0x2b0a577c2b1049d 0x21ec06581310212))) (q (q (w 0x30cc2de80670402 0x21ec3bf88a490f7 0x1ab41a887d090f7 0xde4362864f0e2a) (w 0x68c0e9830b0272 0x84410781090a82 0x21ec5be8135026e 0x1e5c3dc87e91076)) (q (w 0x2e0441c85ff000a 0x1ed43f98c1f1712 0x17142e185c70b72 0x1e24172878d0b32) (w 0x2eca09cc5b70036 0x1e3441c430b929a 0xc34036819c86a3 0x676172881b04aa))))) (q (q (q (q (w 0x263212ac19f0cad 0xc3629785590b0a 0x277c3b28a27109d 0xf2c247893886f3) (w 0xde2247c77f0f0a 0x2dfc297898d0b0a 0x123c09880ff0212 0x3b407a80cb00ce)) (q (w 0x4dc3c2877f061a 0x5443bf830d0196 0x13ec4ef430d970a 0x32c1bcc211033e) (w 0xe1c4ef448f826e 0x1e143bf848f0b33 0xd440ce830d00da 0x29720cec7890036))) (q (q (w 0x2e42186c4ab095e 0x2dec0b6448f80ce 0x2d430384e10232 0x15240988c2707e6) (w 0x23845eb848f01b2 0x17402b8c1f13ae 0x19d40b640b580ce 0x1c6426b84d307e6)) (q (w 0x3642a28c270a92 0x275c470848f0c62 0x19c02e8057183e 0x30cc1bc40b5816a) (w 0x2d409b80cb01b2 0x6c3c487850efe 0x2d61a8819d0272 0x117c40481d9173d)))) (q (q (q (w 0x1fcc5c3820f176e 0x1e1429f87d712ea 0x844065819f032e 0x1b41fc813716d6) (w 0x6c0ce8351016a 0x4660b5899e816b 0xc3427c80431499 0x2edc22f85270a52)) (q (w 0xfe4036820f0a86 0x21fc16289dc82d7 0x2f5c354816a82db 0x193a0b5c3f914ba) (w 0xc4a0cec6a90d5a 0x1e344a943798212 0x46608c85bc89f3 0x1c6c18980ff0f89))) (q (q (w 0x82c0d186c51742 0x5622dec8370ff2 0x8dc12e825f027a 0x16f410286570d8a) (w 0x1e443cb88370f6e 0x17fe02e8063174e 0x17fa08ccc330231 0x1234270840516f6)) (q (w 0x1e443fc85fb090a 0x17fe031805d174e 0x5622decb330b79 0x195c362825d04be) (w 0x167c20285bd040a 0x17fc21986170912 0x201441587f9106e 0x25e45d387950f22)))))) (q (q (q (q (q (w 0x17ec47080890232 0xf7a044c05d00c6 0x277442e8387058a 0x2e3c1998b8d13be) (w 0xd2c09e425f9272 0xc4c187812d02ae 0x1b145d081578e36 0x18c10581a3010e)) (q (w 0x167e246848500ce 0x8142decb0f0ca5 0x135c5bd859f03a2 0x1e5c3db88370f4e) (w 0x2e9c3c887f909c6 0x167e0318b8100ba 0x195c327820502ad 0x140c11d84af0962))) (q (q (w 0x1fe43db84e30b3e 0x1e543c887971032 0x25e43188119174e 0x19c044825f1702) (w 0x652044c06300ba 0x1fec05188b701e6 0x28e49c825f171a 0x46618187311401)) (q (w 0x7440ec89df070e 0x84410780cb033e 0xd4404480a3026e 0x1e143bf878d0c56) (w 0x1c3c2788bba8113 0x17b42ed8bc501da 0x277c4cf89dd0a3a 0x9b40b18195131a)))) (q (q (q (w 0x2fe401781cb04c6 0x28e49c8599172a 0x55e1058a9706f1 0x74410281d90b79) (w 0x16142ad83f302ae 0xe1c4c6899f0a5e 0x4d409880cb13be 0x5a41a880a30212)) (q (w 0x1dfc100862b0112 0x11145dd40898f0a 0x16044cf89cd0bb6 0x23243128bba8147) (w 0x1d8c26480a30b46 0x1c9c396873305ba 0x7644ef83870606 0x83c07f80cb033e))) (q (q (w 0x305c09a81370422 0x2e7461a40a380da 0x21449c415793be 0x1b41a880a302ae) (w 0x1e343c2877f0112 0x2d409c801b0f12 0x2ac24a80a08113 0x3e428e85f5001a)) (q (w 0x26344ee887f0e92 0x2b3c136876302c6 0x9ac01781cb048a 0x277c1c3813b186a) (w 0x55c02b806d00ce 0x80449c8333171a 0x28e0338c228143 0x67c0e881d90231))))) (q (q (q (q (w 0x4dc108820f0196 0x4664ef83870146 0x4c409a80d9091d 0x2e040b581190212) (w 0x1e143bf80a1183e 0x18ac044853d06a2 0x2d409c801b0f12 0x22600883ec8037)) (q (w 0x1fc2050c807101d 0xa743ea401b8036 0x7d434240b58532 0x3c42941198de2) (w 0x4e64d380110016 0x55e19983bd07bd 0xccc0b5c3bf07bd 0x97e3bf89ac8477))) (q (q (w 0x2a4c59b401b8036 0x9ae4fa82dd01da 0x1cec22081270af9 0x12be2938542891f) (w 0x117a258c74b0ecd 0x18fc32944e387fa 0xe140798bf88a07 0x167e0ec820c8b33)) (q (w 0x18fc5bd84dd0cf1 0x14bc5f945bd83b2 0xa3c12745ff8b0a 0x1ca43a586890d06) (w 0x181e3b487650d9e 0x1a5430bc43f0901 0x156c26184208e2b 0x2407687a78ab2)))) (q (q (q (w 0x1ee63a587628f6b 0x1d8a3e2c6f10d15 0x93c52887d78d9e 0x20e600784de8ff7) (w 0x13ea41dc5ed1445 0x445dd487b8722 0xbdc3b24a0193b2 0x2b0e15d8aee944f)) (q (w 0x2bbe07f84250b01 0x22621c84410111 0x2744008800f10a1 0x2c6e07683ec961f) (w 0x120a59bc52f13e9 0xa3c0fd4b7d881a 0x19125bfc6890d06 0xa423c46458d6a))) (q (q (w 0x108c23c4b818902 0x2e26076855a970f 0x1d3a5b1cb6305fd 0x49c2bc4b8d8b4e) (w 0x14dc1f74b9f8882 0x2bd61e28af49743 0xc0a5d2c4d10271 0x42445c4ba78aaa)) (q (w 0x2d8c3f682fc9767 0x2eee39087270ec6 0x18ba5dec809086d 0x10a4614462f80d2) (w 0x2f165eb8956977f 0x2f2608483a10621 0x10825e5c4250aed 0x77c1894bcf898a))))))))) (q (q (q (q (q (q (q (q (w 0x1f543e8879f0572 0x135c269867497a3 0x2f4e0cf830089af 0xf941f1845d12a9) (w 0x2f860f3832897bb 0x14ea5f1c25b035d 0x1e044804be78186 0x2fbe319876497d3)) (q (w 0x2c525f8c6c70ec1 0xe144424b158e72 0x2fee3ba88fe97e7 0x10ac5fec3f908bd) (w 0x301636487129807 0x193a607c77f1201 0x13ac2274c118d72 0x10a433a4c138af6))) (q (q (w 0x2eec5b746e58dca 0xcc33181ca9777 0x2cd62088b34982b 0x305e3c887f9080d) (w 0x30661808a930395 0x306e36581c30cd1 0x2c7a612c6430cd1 0x14bc2be4b1f8522)) (q (w 0x30b659a855e9857 0x2da2617c4f70e1d 0x13c0fe4b6987f2 0x2f9612d8be49863) (w 0x286c082810f0725 0x203a61bc80f0926 0x10ac23047bd8f7a 0x30ee29785569873)))) (q (q (q (w 0x155a61ec3f90ca5 0x30b261fc589081e 0x7f2616c3010b12 0x310e1938c41850a) (w 0x1c4a622c5e30ed1 0xe345454c478a32 0x2a2e1fc8548871b 0x312630e85070c75)) (q (w 0x312e2ca859b0a89 0x2be2626c1110ad5 0x1cd257cc3df02ae 0xc42ac4c4f8c86) (w 0xb7426f4c518aae 0x4c2629c30505fe 0xf946264c5581ae 0x1dfc4bc4c5787ce))) (q (q (w 0x316e3ba897898b3 0x285c4ba4c5d92ea 0x317e2d485b318b6 0x318628c85870c75) (w 0xf9c631c0df0a8d 0x27dc4464c6587c6 0x25d43b283630716 0xb2c2d485b318b6)) (q (w 0x317e4908c5f120e 0x319e07884110abd 0x258a634cc5912bd 0xf8c35c86c70c9e) (w 0x1e044bc4c6b87d2 0x317c637c93b18db 0x31c621d868298bf 0xf82639c78712e9))))) (q (q (q (q (w 0x142c63ac0110016 0x31e607182ea98ef 0x71a63dc7370af9 0xe2c3b44c7d84da) (w 0x281639b8a0498ff 0x32061f483e51751 0x31da641c38b0ec9 0xce41824c778a26)) (q (w 0x19942ae4c85837a 0x31a2644cc45190f 0xb6c16e814d1476 0xe1c62f83030e5a) (w 0xfa41f186529917 0x156a646c963033e 0x178c6444c8f881e 0x32460c4814a9913))) (q (q (w 0x1da43b185eb0e96 0x2dfe2228b7e9927 0x32044ad89670e6e 0x198432d8011189a) (w 0xf9c4b683e50da6 0x31a232dc8e91242 0x7141f0865b1926 0xe1c6458c8d190a)) (q (w 0x8aa32dcc5d18be 0x74416083390d42 0x3204599897111d2 0x32164b183e50d76) (w 0x1a5c0e88b3312cd 0xb0419c82330452 0x117c4b888e900ae 0xf8c1f286bb17fe)))) (q (q (q (w 0x151c4ab46bb92c6 0x196c0658bab1917 0x322a32dc3e307ce 0x32c1f183e701e2) (w 0x1d942f18c689917 0xd5c1af8c5b12ea 0x2e4645814d01f6 0x196c62f80b907c2)) (q (w 0x32361c58c5c9917 0x324e2c18c4d12b5 0x1d9464ac73f0e3d 0x323462d89750be2) (w 0x324a62dc3e907ce 0x27ba646c3e707ca 0x25c42f18c8d18d6 0x32344bb49ef98d2))) (q (q (w 0x27bc37e878912be 0x25d41b882ea92ef 0x316c44680d712ee 0x196c48389210596) (w 0x2e045c349779916 0x25dc631895693df 0x196c48383e307ce 0xf9c64a876292ef)) (q (w 0x32425c3c6c707d2 0x25d45c383570716 0x248416589790eea 0x31644af865b120e) (w 0x25e232dcc5f12ee 0x196c4bbc9710efa 0xf9c64a465b98de 0x69c32a4b8787d2)))))) (q (q (q (q (q (w 0x15f232ac3e907c6 0x2f1a62dc57b09d6 0x130c2ad4c5f8596 0x25b463b4c6b8ab2) (w 0x322e21f895a98ef 0x15ea646c3af18bd 0x1b6a648c57700a2 0x111c2bc4c95898a)) (q (w 0x5240078123192f 0x326600685eb0bce 0x15f264dc6c70cd1 0x13143b04c9d809e) (w 0x1b1c3668420993f 0x328e03481349943 0x32962978585175d 0x329e3a585b30299))) (q (q (w 0x1562654c5090905 0xc0a655c5b10b52 0x51a656c2ff0442 0x32be3b283570312) (w 0x24ea658cc571241 0x522659cc6d031e 0x1d9265ac5af0c3e 0x32ba65bc14706ae)) (q (w 0x3262653c00d194e 0x32d465385a90c6e 0x31bc006896d031e 0x257c32d8cb112b6) (w 0x1cac648465b98b2 0x187c5044c598e42 0x329e16582ea9933 0x223232dc65b18b9)))) (q (q (q (w 0x63c4464caf9966 0xf8c1f3854701b2 0xb043894cb192ae 0xf946498cb09967) (w 0x31b449d892107ce 0x32d63c3893a9927 0x11e4299804907dd 0x103c61f8a47004e)) (q (w 0x2ffc4aa851912c2 0x32ee03381369973 0x22344348cbd81b2 0x32ba65fc183030e) (w 0x22c4084813101b2 0x32be65c8957197e 0x364446818f1969 0x32e649081090262))) (q (q (w 0x22c465ac1891969 0x11c0404cb99972 0x64419c82330456 0x2a9c3c3893b0582) (w 0x25d465c8957148e 0x23a40de86690d8e 0x32be4908c93195e 0x31ba63bc00f18ed)) (q (w 0x32e629e8cb19962 0x25d465a8b991161 0x155c06586590ec2 0x1cbc65c89570ab2) (w 0x324c4908caf0e52 0x2ffe5ff89548cb3 0x1a744b38c8111d1 0x196649086590d1e))))) (q (q (q (q (w 0x93a657c2c118dd 0xadc156879b0682 0xa040d7870d0f76 0x19e435c825b0dc2) (w 0x1a84329864f0cea 0x1c544b38c8111d2 0x25b41f28c5712b6 0xf8c000896b11a6)) (q (w 0x234e28c82e507d2 0x2eac4b5c5330ab1 0x131465787129757 0x1d41f08bab0846) (w 0x234c23a80290a32 0x2484649865912c6 0x256c2978a048053 0x4d4626895701fe))) (q (q (w 0x23a464089671972 0xf9446980570052 0x324c32c896307ce 0x313464540299242) (w 0x32044b3869508f2 0x14641f383e511d2 0xf845d58cb088eb 0x1a84241807500f6)) (q (w 0x248428c802908ea 0x1a428240299926 0x121c24587c1103a 0x2ffc0d743e18c56) (w 0x2f7422f825b07c2 0xa44aa86530c9e 0x41f2865912c6 0x1bf417283e907c6)))) (q (q (q (w 0x2f142f18c728003 0x17fc4b340298b6e 0x24ec35d8955190a 0x178c0cf895b0052) (w 0xf8c5e2865318ae 0x191c31985b707d2 0x2552000c9210002 0x4d402b806912c2)) (q (w 0x4246498cb912ae 0x6240c888b110d2 0x44b18c6d1276 0x3c63a40019242) (w 0x6be36387b88053 0xf86285896d18ed 0x25da014c96d0051 0x14cc64740018002))) (q (q (w 0x121e30c8a3488eb 0x241a245c057026d 0x1966000895718ca 0x25d42438c5712b5) (w 0x196c29889790eea 0x23a232dc6591242 0x1bcc32a87110d42 0x10841f080290562)) (q (w 0x1b1c2628b4512c6 0x25b43b087650d72 0xb2c6288557170e 0xa540e883168cab) (w 0x188427983d11162 0xa415886f30c76 0x256c3668b4507c2 0x1cac29787610eca))))))) (q (q (q (q (q (q (w 0x1e044ba893b0caa 0x25e4165896d0eea 0x44838c930cb6 0x3172000c6591242) (w 0x25dc32c80010bc6 0xa664883ec8003 0x155c18bc72b0ec1 0x1b721f0c4bd0982)) (q (w 0xe4450744f384de 0x60008c688cab 0x142434d840f08f1 0x1bcc38546598872) (w 0x1aee10086a68cb7 0x1ee61f483e30c9d 0x15ea40ec40f1875 0x1cbc33348698a6a))) (q (q (w 0x19ac63e86669163 0x146424148d38e5e 0xf9c1f2856a920f 0x255639d83309243) (w 0x19e24abc2810dd9 0x178c2ab495b83a2 0x259e0f7832c92c7 0xbfa4b6c2d90601)) (q (w 0x6f44b64977866a 0xe144464a35866a 0x32c06c82ff170f 0x2eae000833305b2) (w 0x11e45c084c50845 0x2f764f68312978b 0x3c00580111085 0x112c5d04bff9332)))) (q (q (q (w 0x2e8639b85790af6 0x156225809500a9 0x6f404ac2db05f9 0x1ebe15587ae9877) (w 0xe0437882ad0e15 0xab41184c5d8ed2 0x1ce41944c6983d6 0x13b4024845298db)) (q (w 0x108a639c4790906 0x208a63ac0310aaa 0x1ce453048238e6e 0x31de01981c694c3) (w 0x78263ec3911115 0x320633a86790502 0x12c2642c64312dd 0x1e82258c24f0702))) (q (q (w 0x121a645c53301da 0x3a243c5d70a6a 0xc42649c5070a1e 0x32c60888caf93da) (w 0x2c3e4e8800b161d 0xbc605d82f105c5 0x32d601580230451 0x32e601780250451)) (q (w 0x19b24aec95d05d5 0x1a4c64246d78dae 0x1ca41c58762990b 0x281e2f08a06997f) (w 0x45c18980430ad5 0x330e26984349983 0x2afa662c3bd17c1 0x49c5084abf81ea))))) (q (q (q (q (w 0x331e3c388d09423 0x4c259bc585166d 0x1dd44704cc981b2 0x33363bf88e09997) (w 0x4ec0da821d15f1 0x332c46f88db070e 0x19c1064ccf866a 0x64442f81970332)) (q (w 0x235c66788cb10bf 0x1e044704ccf999a 0x333e66788d119a3 0x237a669c78111a1) (w 0x2a0a663ca8d198e 0x6d40de824f0c8a 0xd4c17e4a8391b6 0x237a66ac33505b2))) (q (q (w 0xe3c66348df9996 0x2a0c66a824f05fa 0xcbc59088db017a 0xcd416c832d03de) (w 0x93c1328b629507 0x6ec012823319aa 0xcbc0f68a830fee 0xb6446d832d1642)) (q (w 0x8ba541c335199e 0x2a0a663c1bb004a 0x2372541c0cb14fa 0x1e0446882c10efa) (w 0x331c3fb80450462 0xcd466780b7064a 0x2be23fbca8311c2 0x6d43be88dd0582)))) (q (q (q (w 0x238419a88db05f6 0x2a341de8a2a91bb 0xb6446d88dd05fa 0x8ca3fbc7f7066a) (w 0x1fdc66948db80ae 0x30d446f47f791c2 0x1fde3fb8cd111a2 0x2bb246ec51d0905)) (q (w 0x32c53e48df83ea 0x1e0442f88d09507 0x232c66688d711c2 0x66418947f78fee) (w 0x62445341998336 0x1fdc46781990212 0x2a6a0ccccd111a2 0x161464747f78386))) (q (q (w 0x333446b485f8a5e 0xe1c1ef41998332 0x1560388054914f 0x1f12465c4c5083d) (w 0x14cc13547c583d6 0xce41bd8c3a84d7 0x2bb6207855c919f 0x28ba57cc1b70465)) (q (w 0x1cac2ae4c3b86c6 0x237e39c88de998f 0x1c2c38984e90df5 0x3336019841e9997) (w 0x1e0446b818f11a1 0x1c4a468c8e10efe 0xbb246bc6cd0a26 0x66c468888301ae)))))) (q (q (q (q (q (w 0x65e0cb8199119a 0x6662978583167d 0x19020cdc38b1449 0xfa4405464187d2) (w 0x220e2618c749017 0x2072466c5871931 0x16244b0481d8b0a 0x238619a8b5891a3)) (q (w 0xf824b0c73915e9 0x1cec50843e1897e 0x15609180549423 0x196257ac69718d1) (w 0x1a5c3e246598b0a 0x25e2ed80968f8b 0x31224acc58912b1 0x2a4c6164b598b0e))) (q (q (w 0x317634b8c5c985b 0x3ee07d800901f9 0x3f634387230d15 0xc32343c5330f69) (w 0x6d409d430d895a 0x16e42e184928d17 0x18fc0d386528f6b 0x65c06a8bb098d3)) (q (w 0x19562f586549763 0x1da427d872b190d 0x3cc1c885f10eca 0x20e6008883898eb) (w 0x86423787110de6 0x72c36d84210442 0xbfc1278033098a 0x1d2413685590aba)))) (q (q (q (w 0x1adc395872d0e96 0xe4450e84fb0ed2 0x1bb210cc5f101e6 0x211c35587d10d7e) (w 0x6b41764221832e 0x76c02e820c8d7f 0x305e0cb8c16990f 0x326636782bd0e25)) (q (w 0x2872667c5eb1115 0x1da2668c7490bbe 0x130c6664cd3898a 0x14b4082856a99ab) (w 0x198c2104cd78856 0x19d266ccc6b0066 0x2dec4794cdb8856 0x336a66ec92b1362))) (q (q (w 0x4440994cdf8c7e 0x276c3ba89dc99c3 0x1fc44d74ce3962e 0x1ff64df87fc8fe3) (w 0x3396367838f0ed1 0x339e28c85890c75 0x4dc09a80af17ed 0x1e244ee40af832e)) (q (w 0x4142178a4c99d3 0x29360cb89e10ace 0x33ae3f0882b0c29 0x193a676c42b0ad5) (w 0x33be38c83f70d7a 0x150a58dc0f51635 0xe4c60b84930b7e 0xb4c1894cf1832e))))) (q (q (q (q (w 0x94c0d94cf38226 0x33de0888bdc99eb 0x275267cc7751401 0x18144d64cfb8f0a) (w 0x180c46446098c12 0x277a304c6091172 0x1e145804cfd8efe 0x1dd44dd4b018d62)) (q (w 0x26e2680c9b919ff 0x444354d038eea 0x21ae43c800f0016 0x34161df8337064d) (w 0x2422683c58312c5 0xb644bb4d0981be 0x114024857892ef 0x187c08e8ba09a17))) (q (q (w 0x10fc56e4d0d8012 0x18342b44d0f8e6e 0x202421a460d8216 0xf406e83931a23) (w 0x65c5c981350262 0x2e4e0858525189a 0x65c305860f1025 0x344e08581349027)) (q (w 0x692374c1970dd1 0x65c50f41a5832e 0x28660cb8a18943f 0x123c8c1970f21) (w 0x65c3ca4005832e 0x2d960cb8b648f2b 0x1e5a1c9c1970725 0x65c3cf4797832e)))) (q (q (q (w 0x1f560cb87d48f3f 0x1e6a3e8c1970fa1 0x65c3e6479b832e 0x286e0cb8a1a8f9b) (w 0x2d2613c197184d 0x65c5f640b5832e 0x1e760cb879c97db 0x2fda14dc1970535)) (q (w 0x65c1214bf7832e 0xae60cb82b88487 0x30da5e8c19717a1 0x65c4ae4c37832e) (w 0x1e7c3e481e2832f 0x34563cb884692bb 0x190c0f786930d09 0x194425a86c49a2f))) (q (q (w 0x34660d3863f18d2 0x1c8439681e70659 0x93a258c7670962 0x1cb43a5832d03ce) (w 0x53c0b34d1b8e42 0x53e004802f0056 0x347613682630e19 0x1be03787910f49)) (q (w 0x23523d2c63f1879 0x26d4008800b001e 0x34861c984929a3f 0xc4c691c71b0ced) (w 0x15ea693c1d91a4b 0x34a629b873b023e 0x334a695c6c70e25 0x1d242fa4cd38986)))))))) (q (q (q (q (q (q (q (w 0xbb2696c7630ed2 0x9c1154d2f834e 0x1cb43b04d318462 0x22d44f4897c9a67) (w 0x224a69ac9251216 0x34e606f8d3781ae 0x34ee06385b10299 0x34f65d0844f0af1)) (q (w 0x34fe30784270acd 0x3506122824b0729 0x1a226a1c3351501 0x7c639b81f10896) (w 0x351630085fd101d 0x254263cc36b18f1 0x34826a3c78b0f06 0x1ce44b34d4987ea))) (q (q (w 0x157c012847a92cf 0xcd455f4d4b8822 0x353607a855c957f 0xb2c6a7c1110621) (w 0x354e0d38a729aa3 0x1ac435985190e11 0x1ac435b87629aab 0x356639c8d169aaf)) (q (w 0x356e43c82c513a1 0x27446aec77d13b1 0x8426b0c2c11abf 0x201c21a4d63834e) (w 0x1c9c5b14807901e 0x359e3be89d09acb 0x126c68f877f13b1 0x2a726b4c4a50942)))) (q (q (q (w 0x103c3334a9d83b2 0x261a6b5c6b50d62 0x1284162886b1622 0x199c1f9849b094a) (w 0x1ac438484f70d6a 0x1d8467d4b118d66 0x347c35886b70bea 0x33ee252849b0942)) (q (w 0x347c67d83851601 0x31dc5888d551ad6 0x1adc12486670cd2 0x128447d86b50d62) (w 0x1d8a35bc49b094a 0x1f741934b01870e 0x83c0e881d91266 0x1adc34d898700d6))) (q (q (w 0x21ac47d83d5052e 0x126c25284a1058a 0x37c09946b787ba 0x26fc35b8d5e9623) (w 0x33ee0ec8cf68d6f 0x359a6afc1d9041d 0x27640338879058a 0x1dfc68f4d6791f6)) (q (w 0xca4618832a9ad7 0x764033820e9adb 0x35943ba8ae29adf 0xa7c61883289acb) (w 0x4ec4ea4c3185b2 0x1dc418a4d718eea 0xb146b7886a9ae7 0x126c14b8b7513a2))))) (q (q (q (q (w 0x276435b84a50942 0x35925bac8fb1266 0x72c6b84d65849a 0x9245ba8c311aca) (w 0x191c33883d5049a 0x8425bac9d90d6e 0x1adc0d382971ace 0x2dd448b86b791f6)) (q (w 0x35bc3bb8d5a96eb 0xccc6ab893313aa 0x2dd41eb86b7122e 0x1ade14b88fb13b2) (w 0x9344ea8ae31aad 0x1ade6b086b6849b 0x3f23bbc0d705dd 0x34424eac1d1084a))) (q (q (w 0x1a44354b758726 0x128424d8191026a 0xc420f4c31894a 0xc4c38e8c4c9a23) (w 0x1ff40358d629aaf 0x126c34a868f130e 0x11826adc4a50942 0x261c035820f13aa)) (q (w 0x356c3848d5509ee 0x21ac47d824d122e 0x27444da82c50582 0x27643ba877d0efe) (w 0x128424d86b3052e 0x1adc4e386b1094a 0x19a463b86668937 0x44e08985688943)))) (q (q (q (w 0xfb2252c78113b1 0x313235bc0310172 0x341a4dac111172e 0x14bc62849d58a5e) (w 0xb641944b978bc6 0x2ccc2b2831498ef 0x95c12e86509a0f 0x7646838cfa9aab)) (q (w 0x356e39382fc9a0f 0x25326b0c06d0421 0x327224dc49b094a 0x14c2274c9d80a6) (w 0x32043cf87c89ac7 0x359e0cf82ee9acb 0xba26b7c0df16e1 0xfe42a34d71834e))) (q (q (w 0x187c2c185789aeb 0x44408489a71186 0x2edc4cc8c3101fe 0x13dc0b78425137e) (w 0x1ac4359870f11f6 0x1dd412648c38936 0x7445558917049b 0x230c49987390d1a)) (q (w 0x1b40b784251ad2 0x1a5c4df898711f6 0x276435a868f0d2a 0x1c3c27b870b129a) (w 0x126c35889d10d66 0x26644ea8b189187 0x9344ec48fb87f2 0x1a7447d89be849b)))))) (q (q (q (q (q (w 0x1c3c28c89870e16 0xfcc24d86b10d66 0x24ce01781c691f7 0x160c297866d0ab6) (w 0x92635a86b10492 0x266435ac0df026d 0x269c47d86a70492 0x1184231842b07e6)) (q (w 0x21e4034824d122e 0x35a428c851f130e 0x1c3c27b88c3138e 0x126c35886b30e16) (w 0x9264e8894d13b2 0x193a126c1030261 0x2dc224dc65317c6 0x12ba358c0df07f2))) (q (q (w 0x842359c3f90b7e 0x320214ec1a3053a 0x18fc07385650222 0x414068813290f3) (w 0x6a420186529187 0x76c2188b328353 0x926252824883b7 0x1e5a252c06d08c5)) (q (w 0xe4a47dc7d103ae 0x1da248bc105021e 0xcd4197494d86c6 0x9266ae8248930f) (w 0x44401e803b1aad 0x269e2f58c7e9333 0x19da078c0f11559 0x8b24dfc27f0506)))) (q (q (q (w 0x43c09949c7839e 0x10c10749d180ba 0x2ab621a89d9807a 0x15aa58cc10b0261) (w 0x2dc648b83930862 0x124c2038595095d 0xd3c2d044af9002 0x193c38f879d069f)) (q (w 0x18fc52686c50e8a 0x34406e8b711082 0x9ec2a145a18a4a 0x168450f427b87fe) (w 0x2784096829d041e 0xf322d0c0d101ba 0x1d1616b8349068a 0x1d1c1a683470799))) (q (q (w 0x1d1438f47478b3a 0x11542d087470e8b 0x149431f827b05ca 0x76c06e87970f3e) (w 0x3443c38781139a 0x9043e7871e8e8f 0x143a3879d8d5e 0x34406e82e50a4a)) (q (w 0x1e044e681db0c7e 0x2ccc26e86ec8e8f 0x2fd46108203164e 0x80e13e88411096) (w 0x16dc35c83910ed1 0x2f5c3dc888d12ea 0x2dc43c0820284fb 0x37406c827d0407))))) (q (q (q (q (w 0x149431f827b01a2 0x1f3e2f5887a8f73 0x209c2e885970e89 0x18fc1728b710f3e) (w 0x185440a88208e8b 0x15ac62584db0ba2 0x1e043a2810513c2 0x151425983e31632)) (q (w 0x76c29285470806 0x29342178c288e8b 0x1ba25ebc49310f7 0x1ba6593820b0346) (w 0x245c002879d17ad 0x1d142e08131020a 0xb9431f81db0f0e 0x100c2a284b307c6))) (q (q (w 0x27323a2c5250a8e 0x1d163a28bd78f02 0x312c26d8beb1841 0x230c4f0856b0412) (w 0x12cc1f18203020a 0x14942a384030a8a 0x1e7443d880e8407 0x21ee29280050f2e)) (q (w 0x28643a982d50e3d 0x15ac10484db1842 0x21ec08288c313c2 0x18fc0ed82030b7e) (w 0x100c2a284b307c6 0x80e14c85250a8e 0x1d4e3f188250ba1 0x1d14152820317ad)))) (q (q (q (w 0x209c2e8474585ca 0x15ac2b389171896 0x15142a384b307c6 0x14642c547e38a4a) (w 0x21fa412c47f08fa 0x1e04461c8c9030e 0x162c46e88729433 0x14f409b80671432)) (q (w 0x151c1f98b190ac2 0x2d3424586950a4a 0x2096245882491bb 0x1d125ebc561084a) (w 0x61c570474591ba 0x260458c88b5026e 0x1d14292854707f2 0x5c410286e88e8b))) (q (q (w 0x1f4c21a86150482 0x90626d8803102a 0x90441087870ba1 0x151425983e31632) (w 0x1e34292854707f2 0x282120c05d1896 0x80c104843502e2 0x12cc1f186fd0482)) (q (w 0x14942a383f90a8a 0x2d3402e84db1896 0x80e3c687448143 0x4c4082810f10f5) (w 0x151c25983e30b82 0x22a2104c5250a8a 0x8244428b190306 0x14942a384030c7e))))))) (q (q (q (q (q (q (w 0x80c479820305ca 0x124c30789008483 0x159c48b8c4b0dd3 0xfcc29e8bd70ad6) (w 0x15142a384b307c6 0x23b434a88f90a4a 0xfe41208b4d11ee 0x80c29285470806)) (q (w 0x1f3c5aa42038f1a 0x191c3a388a51302 0x1bf410180d90196 0x2d72120c7810f0e) (w 0x67c12047458f9e 0xb5c11b86c51842 0x16542ce85430e3e 0x1e7c37e86710b42))) (q (q (w 0x21ec2488b711082 0x34406c878704fa 0x9ec10180dd03b6 0x90629282e50c7e) (w 0x1ee213ec06d1805 0x80c37e82410f0e 0x15aa120cb4d04fa 0x9f648b839313b2)) (q (w 0x8f413f83770799 0x4b414e820f03ca 0x15ac26d8434853b 0x1f1c14e89e106ef) (w 0x3643cb87950fce 0x374068827d1012 0x136c55645a18a4a 0x1d1e29289e10ad6)))) (q (q (q (w 0x1d1c08787870b41 0x374292827d1012 0x67c3a245a181a2 0xfa44af888d0ca6) (w 0x1d1606c80cb07c6 0x16fc2ca829d13c1 0x1e5424987e70f8e 0x29ec21684270f2e)) (q (w 0xfe4537830d033a 0x1d1413e85a1176e 0x37406c82e50a4a 0x1f3c452429d81a2) (w 0x1e042d0c9bb13be 0x2784096820d033e 0x1e723a2c0d90196 0x67c2d047478d5a))) (q (q (w 0xddc065812d041a 0x1f1c0f287450f02 0x14941c987951012 0xa6406880dd01b2) (w 0x43c02e81348533 0x1e1c14e829906ef 0xe4c40f85048533 0xc3453d842d084e)) (q (w 0x37414c8bb707f2 0xa7415186fd01a2 0x257c0858a188533 0xa7415182991242) (w 0x6742ca829a8533 0xfe4537842d061a 0x136c06e8525176e 0x90414c8b4c853b))))) (q (q (q (q (w 0x10d2101c78d0406 0xe4c40484930d66 0x80e1018be88483 0x2dec67986ab1a41) (w 0x5c43f0429983b2 0x10d46798805040a 0x100c4cc829916ea 0x338462584b307f2)) (q (w 0x136c62b85450a8e 0x4444f08525189a 0x1f440d18c208533 0xe7c1d186ab0442) (w 0x341c5bd8797073a 0x674120422183b6 0x2edc1fc829d061a 0x34406e84db16ea))) (q (q (w 0x88414ec7f30483 0x315c14c80dd01a2 0x27842928c4d09b6 0x80e1018be90222) (w 0x22244458c330b91 0x293c0c184ba8443 0x624456430d8722 0xc341d1c91f073b)) (q (w 0x88632382210c8e 0x225c45d817f10e5 0x4dc03389fd0442 0x16dc2dc85c10b7e) (w 0x278408582030a8a 0xe1c63e417f8a4a 0x165c60086528443 0xb5a186c0cb0a82)))) (q (q (q (w 0x24e21a7c717069e 0x1d0c4a984bb986a 0x884186834f0e3e 0xc36065852505ca) (w 0x254446381811145 0x1d041a7871e8b43 0x36418685a10b7e 0x9ec3cf887b02fe)) (q (w 0xb94292863f0352 0x42c08781050406 0x1ce414f417f93c2 0x2e3c186c9cd1272) (w 0x1dfc2e4c953069f 0x1ace3a880ff0ba2 0x181a1a4c34905ad 0x1a541988683180e))) (q (q (w 0x25244a782d90e72 0x1d061248a6b123e 0x249449a86950c0d 0x293c3908333125e) (w 0x18f43a08387142e 0x1df41cd83490e3e 0x159c21282e50ee6 0x3f21a4c2490a4a)) (q (w 0x294434a81f50de2 0x9243be8765129e 0x1094535891f1292 0xa7a3a0c5250ace) (w 0x1d023a1c739077e 0x17241a4873f142e 0x42c07f82030c8e 0x13743cf85450b6e)))))) (q (q (q (q (q (w 0x151c1fc840316ea 0x5fc4f08105021e 0x254a1a4c5250ace 0x273239fc9510eea) (w 0x1d0c46347418e72 0x1d0e4e5893712a2 0x1d0c3ba834f0e7d 0x3fc1018349069f)) (q (w 0xd260bf89e10216 0x834108827703c9 0x170c2dc86b28e87 0x1ace41389e10216) (w 0x1acc5378cc30c61 0x1cb44448a3b1256 0x8841818bdb0276 0x36406585670406))) (q (q (w 0x67c29289171012 0x3743ca87c70e86 0x5fc1a4812d020a 0xc2a1a4c9e1021e) (w 0xd3a2ecc5d90bd2 0x3fc085817f0692 0x3e20bfc20313c2 0xd2661a813b005e)) (q (w 0x312c43d81050261 0x6a40ed817f05ca 0xd3e292863f04f6 0x254c2f4cbf91271) (w 0xe1418f46b38442 0xccc1938329114a 0x1bb437f89fc863f 0xc7e18f81d1164e)))) (q (q (q (w 0x24aa37fc0670421 0x2e3c18f8889031e 0xd1411e86b312a6 0x211438f82c905ae) (w 0x18342ca859d0c16 0x1e543cf848d0bfa 0x32c06c80d110f6 0x76c0d4827b069e)) (q (w 0x80c17285250c7e 0x136c3e941a982fe 0x312c2e887e31042 0x14942a285470966) (w 0x4c448b87b4847b 0xc7e29285450c02 0xe4c1a2c05d0265 0x183c4a9434f922e))) (q (q (w 0x15ac00184348d67 0x1f8448b834f100a 0x252c35980038926 0x15142a384b31896) (w 0x67c09d44358a4a 0x17220b8c1711262 0x183c308856b01fe 0x10d40b8800309b6)) (q (w 0xfe42a284b31896 0x5c629285470806 0x15ac5c780ff0619 0x149426d860f0c22) (w 0x17263ba89d6861b 0xc34001474593a6 0x100c0b884350e8a 0x151c62584b307f2))))) (q (q (q (w 0x8320b8c5250a8a 0x43c02e856b0086 0x1f1c0968742861b 0xc3412087950ad6) (w 0x10d606880dd0a4a 0x1cfc3a2c22117b5 0x10d40cf80d90196 0x5fc0d4820302e2)) (q (w 0x24ac30189388f3b 0x2224181872d1476 0x17423dccc350442 0x1f6c49b47cf8eea) (w 0xc141c288a48fa7 0x1dd40cf89390666 0x32c0cf87b90fa6 0x1e740b880d9086a))) (q (q (w 0x5c6101817f0352 0x3640cf8b870609 0xccc2a386530196 0x41f183e91276) (w 0x1fbc30683b482ff 0xa0c3b8849305a2 0x2dc413d83130f2a 0x7640ed8d0716f6)) (w 0x149462684db0c7e 0x34406e811113c2 0x1a98532 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,1182078345683406494656050691299153176284004356),(2,1805979735667294212),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(13,1026920227353051177),(20,609133602681357536394053042308),(42,8523364128893101547655),(55,178283314408939000453610389508),(66,3691241480),(68,70730204196258027646017668),(72,38884340957047103400135936313234882695),(74,846779546632364196),(75,9335137989218249908424),(80,1126316954282305060048072980509810067767459849),(81,869264000066764809),(87,3099395317541934006278),(88,307042983687532610109160570924),(90,14905446628855839596585),(115,56631627014151),(116,9334881264245931221139),(120,8449599696438547423365),(125,116560313417877),(126,1071984270166769830),(137,423386199232012307),(140,74357830281905344559374511),(156,981902380337037398),(157,1139516820879220900),(167,544759510679549850211432243333),(169,990910129817288852),(171,7121289989799294664879),(173,102265185853589),(181,7121289990349184696479),(182,869292043318198288),(183,43985364631593),(184,448185072832365636729405095977),(191,6678176264979969761344),(203,2150098844208105591415719610859524),(204,1139534415213011092),(205,1139543210634780829),(206,7181475908),(210,2150098844208105591415721020260358),(212,2150190464163756914855506484846633),(215,1139543212245352635),(216,10773348923201055662084),(217,10773348927599370608644),(237,463926292795170823),(240,10846928735012546469894),(241,10847144907794660253702),(242,10847144912193109417990),(248,8560329705974398263431),(257,6678478014951432298561),(260,2089330851721094754534131411091460),(268,1139536064345972893),(271,6936791021115222950025),(272,1139514621720789020),(285,7121289989799294664863),(286,20605184107797385848199119146064183300),(287,55531578957860),(288,16949705704862550935301513497140174854),(289,311992928795602618697247981598),(292,235),(294,3691151379),(298,90716957876292),(303,14362091606),(307,9335106464568734785710),(309,65289853477490068022427795),(317,454917444139106381),(318,1012661249297580975106837069828),(332,3726634162789846163476),(333,20605184100368234123130393486312914948),(334,16949705704862550935301513498079862805),(335,9076667383459068944534),(340,486444287844851717),(343,1053948428160475281),(348,1787965339640979460),(363,14905230450026009223186),(376,837771247731761301),(389,981897982156210240),(390,391858250309730311),(395,139104060408019),(399,262472608284899506942170529796),(403,855785096552431766),(407,9076653869361651949718),(418,22541464928263),(420,76472380379407893694480530),(423,123615875086324775312834564),(424,1572961),(430,1108009767241474203),(443,5838807047),(444,30239925518367),(448,1139539361270186141),(454,8449437548707872874653),(457,1842008532686258180),(459,1130533811484336284),(462,1013416031244697630),(465,1013409976011898910),(473,91811972677640),(477,1053948428495978655),(496,1139529467276435661),(501,108311694327940),(502,109411205955716),(503,116008275722372),(504,124804368744580),(512,56631425687559),(514,11953868503918762827780),(515,11953940561512800755716),(526,1026937276964864197),(527,954875284611965060),(528,1026932878649892996),(529,1026937276964839556),(537,12027664488512367419398),(539,12027736550504854511622),(550,963883583378350214),(551,1035941177416278150),(552,1035945575462789254),(553,1035945575865442438),(570,8449581680389965119635),(579,1139534415481462938),(581,1122324),(583,7969961829224622252167),(585,15053020595190753755202),(587,112709740839044),(589,88255311515560969450618884),(590,113809252466820),(592,71335183677961894102401192),(593,120406322233476),(594,43985364615209),(595,869295344739147911),(599,67792777968065419576748815993490915332),(600,344404972296493977741264959513837593403542),(605,9334921795540851081270),(619,56631426162767),(620,990910129817329812),(623,108312969494662),(625,454903699236519941),(633,1135039063399170237),(636,12885934177),(637,9335043396581295685780),(641,56631627382820),(669,981902380739747986),(671,9335043399330074755220),(700,999917878962077846),(703,1013428127551529110),(716,959372835784401053),(719,463901000940683272),(720,1134975280113500188),(734,463926292258414633),(740,1024107),(745,76170185763930494244798588),(748,8302030241949530955840),(756,7121289988697568034870),(767,1040453574143418569),(771,5132058769069615777323930699219132),(772,117658348167263),(774,50033618206751),(779,70126220906306276918108296),(791,53331213451281),(794,9076811512392852226198),(800,222108194734179),(802,15436906723),(810,9335137994716411764893),(812,8892362086054467592393),(813,8892393620597305114799),(835,8412688192242479177875),(837,9334921796642577686697),(856,454910296508039221),(857,864743361096572992),(858,5704687624),(859,896324638145159302),(861,1049465172316979241),(863,454892702778163205),(866,13429788193594314162220),(875,8449626711987856973988),(877,1080994217999302828),(878,1135039063399170220),(879,1135037413527748780),(882,508963389319012425),(884,8275639098183120927276322894921768),(886,13503584177088541343790),(891,131957436235982),(892,131957436039342),(893,131407076245678),(895,26391030824977),(906,72846304000439192561197192),(927,16913006656),(928,135801967984742),(929,88859811120683203371794438),(930,626455694996221970889484795932),(931,14757877189211370979346),(935,138555311210682),(937,2515281263158786803703400460992540),(939,1135024764445753439),(955,32988905898013),(968,1751936540138848260),(969,69822679662623),(970,1769950938648330244),(971,1787965337157812228),(972,869298094524981415),(973,1751958533056086060),(975,1823994134176776196),(976,7748447747163028619411),(977,59380406575172),(978,463926292661215268),(979,68916741670855888258367620),(982,16912466017),(983,1053948428160475305),(984,2064481),(985,74357461157846294518423702),(986,123314344747336099095494722),(990,10810269458237556883522),(991,3285285),(993,3350821),(994,9076883578782177681577),(997,3350823),(998,1769972931565568044),(999,105181232211864157984227356),(1000,1783483730447679532),(1002,1819512527466643500),(1003,1139548160852983981),(1004,106112603897886),(1006,1237000),(1007,59380540940356),(1008,14499618272979467206722),(1014,76473450488747290592059524),(1016,15302656100),(1017,3691323399),(1019,9335097462319832539309),(1021,76473782548158315616444590),(1022,1026940575633997924),(1023,3318085),(1027,2150187984958800258232302042628102),(1029,224307217989731),(1030,15053110685878018850874),(1031,14610298737421724516418),(1032,14499708363666732302394),(1033,2576128491667288936085707345477676),(1035,13422567496),(1037,55528558764037),(1038,1031445275377049801),(1041,1040449725718405270),(1042,596757224529252278176409223188),(1044,3187055),(1046,8892371099301170454694),(1047,80273342496875),(1049,2029367050631890780169),(1050,756685010740740136),(1052,8634058124478226407589),(1053,1139543211171750076),(1054,7932969250889076744342),(1057,954843394345042004),(1060,864771401797632064),(1062,1134987379439861884),(1063,80273342496894),(1064,1080944183911415920),(1065,963850593599782998),(1066,819735405523927094),(1067,1035908187637710950),(1071,1031442526463664276),(1076,9076798003793396162710),(1077,981897982155816976),(1084,88859848225870223514075159),(1085,1148621783367739832355367103682982094932328452),(1089,125359158239381),(1095,70730683699002957085638806),(1096,8043649713130565755026),(1103,1135013217291190288),(1107,9334921800491069776048),(1112,1062977070777917636),(1113,711649014467035166),(1121,123703514087440),(1125,1067469673342738564),(1126,1013428127148531847),(1127,1031430430090764457),(1128,8892362091552025682056),(1129,70126147096801536703266948),(1130,1008886589873487968),(1131,9335137996365679403184),(1132,4899282966),(1133,8560118009301034106889),(1135,8781695141208258961583),(1136,824258248953725061),(1141,810728206269186100),(1149,17613609726801645310645872814238875652),(1155,72846340934460285912645768),(1156,486444288650321940),(1161,8412616116498780954676),(1163,1842020080779714564),(1168,5839020054),(1169,486444289657053225),(1177,810742502202318997),(1182,454900949786730537),(1190,139104060407869),(1194,7932955736241568268438),(1195,13503584177088541343783),(1196,9335065928324669931654),(1197,91816133935174),(1198,252559716987521837668862312452),(1200,8523224525002509770911),(1201,9335065929974743187652),(1202,72846230253995843654844549),(1203,8523224525002509721750),(1204,8560329705973257527462),(1205,990910679572709523),(1206,828762948898160788),(1207,8560329705973257527465),(1209,9335178533160573698252),(1211,846777347407683732),(1213,572004985123282975),(1219,9076653868811761819798),(1228,47832446869511),(1235,1139540463197888669),(1242,47833453936695),(1247,56631426015279),(1251,4706083583113257583045430704406660),(1256,47831507435527),(1258,1139534415213011140),(1264,51682885672982),(1265,53332152991775),(1266,46733271162933),(1267,463909248217432086),(1268,46732935602207),(1269,5838921748),(1270,51682885394454),(1271,574473094970082798742581878982),(1272,72846082639502610793832584),(1273,7969952822025367224453),(1274,7969952822025367494789),(1275,32988906012701),(1276,139104798736604),(1277,1135030814108516382),(1278,1134975282261262366),(1279,60480052568134),(1280,119860593524862),(1281,8597047484457519939624),(1282,8523368657784919367830),(1283,8302007727800893153481),(1284,8191327264457543114887),(1285,7969952819276588228756),(1286,30240126828564),(1287,1139543212245614780),(1288,7932928714643804070023),(1289,959370087072440467),(1290,8892199942722308997289),(1291,1139548159443738805),(1293,119989355976491107170304004),(1294,1139548159443640477),(1295,2150190453584585897409895756611588),(1296,9335025395928627650708),(1297,1139543211641512124),(1298,1139543210634739869),(1299,9335178522162571419797),(1300,9334881264245931221140),(1301,7010591510958125162646),(1302,9076770979995400429718),(1303,139102986403949),(1304,9335137999664684245200),(1305,63777626210742464689619076),(1306,1031424932129874068),(1307,9335065933273479381197),(1308,46733808001044),(1309,1139548159779184797),(1310,131407076188334),(1311,8892402627796627202245),(1312,9335137996364538290345),(1313,7932928714643804045462),(1314,72845197092194933510815880),(1315,8560320698775009566884),(1316,9076816018191502762162),(1317,45633759518740),(1318,144296839291692997547935750815164783443972),(1319,76472970796818191319736488),(1320,1139539361270243502),(1321,32989040255012),(1322,2150183033198643116711202311913476),(1323,572010484829143110),(1324,9335097462319832735940),(1325,34088551882790),(1326,486444291267928132),(1327,609137228573233038310455296148),(1328,9224412492627606724791),(1329,454892702644117542),(1330,1026930674659663941),(1331,9335160511064878760114),(1332,436895898602479645),(1333,8412616123095850721344),(1334,623994626362167588914137268428),(1335,454914145604223049),(1336,98966516178965),(1337,414377898519330836),(1338,1085498367650693201),(1339,2751643665),(1340,9076816018191838306482),(1341,40136872591401),(1342,1237012),(1343,8412616117598292582454),(1344,846777897297813668),(1345,1237141),(1346,4746655843864697994391114873102486),(1347,8634116660276118233255),(1348,46732935602212),(1349,454914145604149268),(1350,1053948428361834670),(1351,75566055071195379098968221),(1352,4169419059958408093734),(1353,828761849185280148),(1354,46732801359908),(1355,846776245680496677),(1356,92368641007625),(1357,9335097462319832473764),(1358,463904850170945567),(1359,1220630),(1360,9224227824150620070042),(1361,819741999438938135),(1362,30240126844950),(1363,8560320698775009263749),(1364,3556835333),(1365,454892702174330888),(1366,98531217785703672605704233),(1367,990909030104334357),(1368,963862685744357416),(1369,9224480046622218576019),(1370,8523260544995784310824),(1371,9076811516241478590614),(1372,1008885487810977801),(1373,972895731307806868),(1374,59380406312996),(1375,7859137233649826865285),(1376,1085498367650930864),(1377,1085496166010273969),(1378,40135395975206),(1379,1026918033095172228),(1380,4685936913317500280854),(1381,495452589698629654),(1382,819740899793092629),(1383,1139511872942645421),(1384,562996688168656916),(1385,4665518777507808689520197888180360),(1386,105565935476894),(1387,117658348609669),(1388,74357239914028594649227462),(1389,1013428127954141332),(1390,9076811514592278274246),(1391,972895730301067411),(1392,109960826789897),(1393,869298644079460476),(1394,68916151280401209981665300),(1395,8412562077158187901096),(1396,9076694401758298259591),(1397,131957435981998),(1398,8449599694789079015572),(1399,9076798001593969074199),(1400,1130506872912519316),(1401,76471494895158853034983492),(1402,8892371076208741654664),(1403,9335178524911551553671),(1404,70124486732196270763475077),(1405,74357239941053491283902614),(1406,846777897163235461),(1407,1139548160853319868),(1408,1139548160517480629),(1409,8855401035659521876039),(1410,138552693219412),(1411,12214837302),(1412,1022418282630906004),(1413,8892402626148500578480),(1414,8302021240249378193558),(1415,1080983771162443888),(1416,46732801130504),(1417,14228103252),(1418,8523224525002509566087),(1419,2064497),(1420,5838725140),(1421,959376134184804486),(1422,8449437547608159715461),(1423,9076874545743393079471),(1424,9076626847213997645974),(1425,626473528607488226524638052502),(1426,138551351042112),(1427,60480052568102),(1428,8523251547150365376687),(1429,8523251547150365401238),(1430,131954281275456),(1431,9335119980315687247936),(1432,9076816013242291151026),(1433,56631627399206),(1434,7859218307238809895077),(1435,968391031363379333),(1436,74355948497810652570771591),(1437,4990002658265890724819290503176338),(1438,562997787881611284),(1439,9335065929974743187604),(1440,8892375604550803497161),(1441,12080619572),(1442,1139539361538744494),(1443,138550545735732),(1444,1135011022027219100),(1445,9076870068535266418886),(1446,1966145),(1447,16913399873),(1448,1130533264211607716),(1449,9335115476717939490980),(1451,572013783363952671),(1452,1013430876867518665),(1453,16912449601),(1454,2064449),(1455,8892344075504718643407),(1456,990909030103941189),(1457,846777897163571333),(1458,262468981064678267941168398340),(1459,3984951617572179312662),(1460,454914145604149277),(1461,5704491016),(1462,56826302738913760392159300),(1463,76473671863186975331123381),(1464,123616465476733269268643844),(1465,495452590436704297),(1466,252563344724350999821138575364),(1467,9261373529272213880982),(1468,1946222597),(1469,495452590638030889),(1470,70125667467949770584162437),(1471,4990047236500344320192460119933062),(1472,8560262142083443769477),(1473,7932901679850289528979),(1474,14227873876),(1476,7969952822025031950483),(1477,4161200147),(1478,138555311235258),(1479,869299739899117598),(1480,106111328026640),(1481,252566065287092007152378109983),(1482,869298094457921700),(1483,9335065929974877429893),(1484,3691241492),(1485,139102986404027),(1486,1220616),(1487,8191327264457543311495),(1488,8523395679932774531204),(1489,864778543924740112),(1490,981902380201853007),(1491,66801010733996155004666020),(1492,463924642386993193),(1493,869294239589621781),(1494,9076798001594171465878),(1495,9335025395928628043977),(1496,1823994134915096582),(1497,963857187447693335),(1498,454910296977907720),(1499,454910296977907753),(1500,247725470047715335),(1501,76473671809121789301661864),(1502,15053002578593220976646),(1503,463924644064911433),(1504,106113408417808),(1505,7932924193449842868350),(1506,586853704731496090487578239174),(1507,34088551858207),(1508,35737819299871),(1509,9076798002144061571143),(1510,990910679573217301),(1511,1067478469435760772),(1512,17614360195764928077450771906454241284),(1513,828761849185075237),(1514,972894631594852373),(1515,596757224455415759529440763924),(1516,869296445055811638),(1517,7084396500551491420308),(1518,423386197419933718),(1519,864776896066879509),(1520,74355948497810652570968233),(1522,307042983687519092713074475045),(1523,981902380739747991),(1524,11274821672),(1526,277330607695589446404865884176),(1527,1139548159779528892),(1528,1139548160853319900),(1529,7121294492298536878108),(1531,25390246441303524251942918),(1532,869298094457921684),(1533,138549740429352),(1534,454910296508121096),(1535,981901280825409620),(1538,8892375604549595537584),(1540,9298127387684947132540),(1541,30239858483222),(1542,247725470584791078),(1543,11275083816),(1544,130298906689604),(1545,4990042280206309504225034221305990),(1546,1049447026616762533),(1547,247610980104290664207699984388),(1548,68915560935102388437680260),(1549,8892375604550803300525),(1550,106113543421968),(1551,5704589317),(1552,59380540940324),(1553,106111328043024),(1554,1062977070912282788),(1555,262473817100029646078455365636),(1557,9076770979996407218326),(1558,4564086918821627727067571132104852),(1559,1085498367919128657),(1561,869298644079050780),(1562,1139516820879220884),(1563,2150168177918503742550628840783876),(1564,463918595744276488),(1565,139102985756733),(1566,454917444139032612),(1567,8449622216635707965641),(1568,1035925232349929606),(1569,569509848836932696514374058118),(1570,1139540463198052540),(1571,8892393620598513279152),(1572,8302025743849005637833),(1573,52232909922324),(1574,47834259308599),(1575,9224480049372071608498),(1576,990910679573217413),(1577,7268863942938726662278),(1578,3557007382),(1580,1130525566757953671),(1581,9076770979996205965462),(1582,626470506366951372618804306077),(1583,34088551882783),(1584,8892344075504718635209),(1585,46734747664437),(1586,5704802357),(1587,8117540287063193264261),(1588,463926291520200745),(1589,972894631594926228),(1590,8523251547150365376678),(1591,1572931),(1592,74357719601440902302261449),(1593,591805464962424588981524570308),(1594,1139536614101786781),(1595,9076653869361651949734),(1596,382841706011574301),(1597,8523368657784919343254),(1599,1139540462862344349),(1600,88859848212345678522023942),(1601,1139548159443738781),(1602,1040457421293019305),(1603,56627600588807),(1604,626466879183569571970475663508),(1605,959366236768223379),(1606,69822679785503),(1607,8449581680390569533588),(1608,9076798002144061571207),(1609,8634089656273023344775),(1610,1080994217999245484),(1611,8191327264457945694343),(1612,9335137996364538290321),(1613,9335137996365948010660),(1614,9076770979996205637767),(1615,1139548159443837125),(1616,9335137999112780685444),(1617,4899127313),(1618,1139528917520589001),(1619,32989040254996),(1620,72846340893922941463986312),(1621,986407079945396372),(1622,8597029514596345782420),(1623,423386197889835030),(1624,51682885484599),(1625,8892393620597372362921),(1626,6789194545579405975685),(1627,76473782453540939986329746),(1628,6789194545579406041221),(1629,2751627281),(1630,46731995881489),(1631,1139540463332106397),(1632,391858251249369095),(1634,74356059178275094828277929),(1635,1130524467044843668),(1636,5704491030),(1637,8892393620598848618670),(1638,954875284611965093),(1639,9335065932722111774748),(1640,139102919237789),(1641,139101979844796),(1642,995412079304810661),(1643,56630687899667),(1644,576945348160505239364827390100),(1645,495452590436966473),(1646,69521499588933697965695072),(1647,495452590638293065),(1648,47832446959624),(1649,2064624),(1650,1139543211641315501),(1651,8892344075504718618825),(1652,16107159649),(1653,2555846082366163931527589801771038),(1654,463918595878494230),(1655,508962288800735305),(1656,1393940871248812579427992966671942448186441732),(1657,47832447107091),(1658,10773348927599706152964),(1659,51682885427238),(1660,119860593524861),(1661,463922444504588329),(1662,16912449633),(1663,15033409632),(1664,16913268832),(1665,138553498525792),(1666,7121267464103569645718),(1668,486444290797903913),(1669,999917878961578119),(1670,8523409190731656716435),(1671,8523409192380991725769),(1672,954875284611965077),(1673,5838725128),(1674,1652857348336697348),(1675,9076870067985376010409),(1676,901257829432699492432431382569),(1677,626473528607488226524034048150),(1678,8892402627796626940069),(1679,1008926177124515936),(1680,262470492037476332790507159556),(1681,60480052158502),(1682,495452587550883862),(1683,495452587550908438),(1684,999917878961954963),(1685,9335137996365947863216),(1686,76473265962750964663812252),(1687,454892702778335252),(1688,8560118009301034123397),(1689,139104060407987),(1690,7822320307245963001928),(1691,954848888547090453),(1692,116558701961237),(1693,116010960257179),(1694,549710667369995835210221011076),(1695,572004986935435337),(1696,864795044384989340),(1697,846777347407683748),(1698,119687567288493311217205314),(1699,16913006705),(1700,17614096571487847391846150224063021060),(1701,66498890031625530464845957),(1702,8117526774614708363397),(1703,47832917008434),(1704,47832917008437),(1705,3726656680787848798228),(1706,55531914371117),(1707,391851654179504150),(1708,1071983720276615337),(1709,1112492474403037348),(1711,463901001410486280),(1712,40135395975204),(1713,1035941177416278183),(1714,2089330846582459044890558647549956),(1715,90713736257556),(1717,1008926177124515967),(1718,609136019573626447386241253544),(1719,46733808074805),(1720,454896551270432809),(1721,4685972946511357853718),(1722,454910297112125460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970206,get4 s1970206 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970206 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3440987ef0769 0x68c5c9827904f6 0xc5438d82d1041e 0x330402e830d085a) (w 0xa640d4824103ae 0x27842928c4d09b6 0x2dec14e41a98222 0xa644f081a90d56)) (q (w 0x5fc0b88111189a 0x23fa0b8c2030a4a 0x21ec2df817f942e 0x15142a385b70806) (w 0x41447482e50a4a 0x23dc31f8721021e 0x22a41df829f0e72 0x6a647280ff0216))) (q (q (w 0x32c06c8bf317f1 0x23dc31f827b0352 0x22a41df829f0e72 0x14944f080ff0216) (w 0x5c4472820311ce 0x75e1c38a4e8353 0x2cf4120c18f1109 0xc7c47981d711fe)) (q (w 0x15142a385b70806 0x23e447486470a4a 0x5c447388e50666 0x23ca13dc1a90406) (w 0x221414ec18f1562 0x15840d4827b01b2 0x6a60b8820311ce 0x36444285610539)))) (q (q (q (w 0x6a408889e113d6 0x5c6101817111ce 0x1c7c0d9823705ad 0x1f1c3e085970e86) (w 0x202c0368427186e 0x245c60b87950f3e 0xf9408781050222 0x34aa0d4c4b30ace)) (q (w 0x19544ee42038d36 0x305a13dc9c51376 0xa761f2842b183e 0x44400287470351) (w 0x159c1f2810f020a 0xa76259829c8353 0x151c14e8c1f0351 0x14942b382e50a8a))) (q (q (w 0xa764f0810f020a 0xa7e2db8b2f0ed1 0x12ac25b80a71745 0x24c14f8543182e) (w 0x1d0c0ea842b085e 0x8840cf8953041a 0x1e543e387ab0e8a 0x22bc292856707ca)) (q (w 0x8d40f241d5928e 0x1d0c67a81b3041e 0x7560ea873e83cb 0x8d412b83b70799) (w 0x8d667a81b3046e 0x277a16bc27b1149 0x1e0416bc2d70f0e 0x4b40ea878d0f16))))) (q (q (q (q (w 0xa7406580d901ba 0x43c082811102e2 0x24d20eac9e10216 0x10ac60b43b78efa) (w 0xf9408781050352 0x22220d4c4b30ace 0xfa661a88ad0302 0x10d60cf8bd90609)) (q (w 0x9dc04980a71781 0xe1421a820d0422 0x12ac25b8775114a 0x168467885cb0a86) (w 0x794215842f07d2 0x1eac3e387c10e8e 0x4b43ca879f000a 0xa7406580d901ba))) (q (q (w 0x42c1f281d50796 0x159c0888105021e 0x5c4172852513c2 0x5bc26a84928127) (w 0x245c0028c170e8e 0x1594082811107c6 0x5c41728c1f014f 0x12cc4e880931896)) (q (w 0x4c429285450a8e 0xa763c3895283ab 0x351425785d10c1e 0x20843cb839301b2) (w 0x149400287470f22 0x44408780dd01a2 0x150422f859505ca 0x222a21ac565025a)))) (q (q (q (w 0x135645789450306 0x170c32ac6150f02 0x24c2ca8435090a 0x1e54415810b01b2) (w 0x43c0ea80dd01a2 0xa94282443582e2 0x254c11a82110546 0x305c246860b02de)) (q (w 0x159408580a71a8a 0x1d1c40c87ef0f2e 0x1e543cf87c1000a 0x5be1728111021e) (w 0x1e54415810b0ca9 0x180c27c4235821e 0x5bc2428489046a 0x5c429284350a86))) (q (q (w 0x34406e80d90126 0x22ea0b7c1d5025a 0x229411ac181031e 0x1654249860f0547) (w 0x29c30582a2854b 0x14946a282a50a86 0xa8e085810f05ca 0xa961e583e90b41)) (q (w 0x122424286150eea 0x1e1425d85a087d3 0xf2c15183e90c06 0x1e5c415874702de) (w 0x14943ca80050726 0x32c049817105ca 0x44406880dd01b2 0x5be0ea810b021e)))))) (q (q (q (q (q (w 0x7540b78bab18dd 0xe4c67a830c82df 0xc3213ec7c304fa 0x1d1c3df80050366) (w 0x36432a40058472 0x344490827d1062 0x136c172817101ba 0x1654292816f0ad6)) (q (w 0x252a0d9c1d50126 0x18b40d942398f0e 0xe4445241b38126 0x63443e42a3941e) (w 0x271415188a31372 0x254c6898067169a 0x36400284930b96 0x374068892104fa))) (q (q (w 0xa8e2db852505ca 0x1fcc0368a9d16e9 0xa8c4a98d130742 0x16540d986050c26) (w 0x2484049856b09b6 0x75406e80d102de 0x7920d9c52502e2 0x1e543cf87c70f82)) (q (w 0x12bc036842b085a 0x13520f2c6150912 0xfa60ea82a381b2 0x136c002878103c9) (w 0x248413e88310ad6 0x79629280dd01a2 0xb4405a8bd30421 0x202c3cf871f0592)))) (q (q (q (w 0x12bc036842b085a 0x185424884890b3a 0x794183833d0f02 0x15ac26d80cb07d2) (w 0x248413e88310126 0x75406e80d102de 0x79629282e502e2 0x11fc34d8789129d)) (q (w 0x33d455643e980ae 0x1e443df8431061a 0x9f440487e50fd2 0x24fc1f48134885b) (w 0x251c4a5849307ea 0x9f42b584db084a 0x374068816f1242 0xfcc172817103aa))) (q (q (w 0x17f429281b30a86 0x794315858b0126 0x7943c6853d0ac2 0x1e2c06c82d68367) (w 0x6cc302861312a6 0x6ce04981d502e2 0x1424985cb0549 0x165429282e504fa)) (q (w 0xb5e41387ce83cb 0xc366608a970619 0xc5418987711a45 0xfa61868b7503b2) (w 0x79416b85cb1866 0x15ac26d85950c2a 0xb94490827d1062 0x12b416b41e58a4a))))) (q (q (q (q (w 0x165430a81e5094a 0x136c06c80cb0a82 0x248413e88310ad6 0x149417280dd01a2) (w 0x30cc1f482a483cb 0x101c24486150eea 0x20c4400856b09b6 0x150c172892104fa)) (q (w 0x32c0f288d90a4a 0x79606e80d101b2 0xe141868b7316e9 0x1aac356889d000a) (w 0xa84105400585ca 0xc0c33b819f0dda 0xe9c164871b0faa 0x76454e83130756))) (q (q (w 0x24e41868b930f3e 0x124c2e58c3317f2 0x9f4425856b000a 0x149430682e51242) (w 0x37406c80cb11b2 0xe142f442a581a2 0x67c18142d7914a 0xa84619837304c2)) (q (w 0x1f5433b86ed0f06 0xeac1d382c90e36 0x76454e879f0626 0x12dc16b8b930862) (w 0x101c2168005096a 0x9f442588010ad6 0x150c1e582e51242 0x184c15288d90a4a)))) (q (q (q (w 0x136c06c80cb03ca 0x149406e80d10ad6 0x79661985e8800b 0xb4433b82830769) (w 0x76418a83130e36 0xc343ca8b750fde 0xf2c2b58c3303ca 0x236449080cb0f0a)) (q (w 0x6cc00286030c0a 0x3440b7856b09b6 0x24c0ea80d901ba 0x2fa4002c1710a4a) (w 0x6422c8c168127 0x6422c8a5482df 0x6ce2b5813309b6 0xc7c0eac019026d))) (q (q (w 0x6ca0f2c5250a8e 0x151c25989e11896 0x22a2130c5250a8a 0x5fa13ec10b0302) (w 0x22141978ad10e42 0x22a413e8333077e 0x3fc088810b11ca 0x16dc04988e704c2)) (q (w 0x23e447485250a8a 0x239a049c00502e2 0x221413e817197d2 0x5fe002809301b2) (w 0x23ca13ec00502e1 0x364442827d031e 0x278455880050126 0x162b0800502fe))))))) (q (q (q (q (q (q (w 0xbbc1668d5506e9 0x3462049c905034e 0x5fe0d382ef06d2 0x5fc1b48a1f1521) (w 0x24740d382ef059a 0x18fc38f80930f02 0x1234248859716ea 0xf943cf87eb0ba2)) (q (w 0x69c3aa82ee8127 0x1e1c482417f9a12 0x43c1fc809302fe 0x209c2a285470966) (w 0x159c1f2834f1082 0x5444f081050a4a 0x254c1c0829e84fb 0x92413a894712a2))) (q (q (w 0xa863a0832c853f 0x24b449b86c716a5 0x7443c08b4d0542 0x1f5414f80b5158a) (w 0x165c38f82c9059a 0x16dc07f85d10922 0x5441a7882707e6 0x6840cf879f0c82)) (q (w 0x1f1c60b842b0e86 0x43c082816f0f2a 0x444259856707ca 0x27842a385450352) (w 0x8e461b40b58a4a 0x305c21380b50b7e 0x2784087810504fa 0x151c259856707ca)))) (q (q (q (w 0x1dca05ac5250a8a 0xb2438b832b0736 0x13744a48a950e72 0x124c52681a712a6) (w 0xf944a58905123e 0xbba0d4c5250ace 0x1e0448e81a706d6 0x3fc04985c10352)) (q (w 0x43c2a284b30222 0xf941a78841104e 0xfe44f081050ace 0x221a049c5250a8e) (w 0x15140498b3d02fe 0x4da049c0b50a4a 0x41404980b582de 0x159c1f289e1021e))) (q (q (w 0x14942a285470966 0x1e0448e4093983e 0x8e606f81a9920a 0x24e002833f0126) (w 0x42c45581891221 0x1da44ef427d93c2 0xd8c362877d053f 0x69c17786b904ba)) (q (w 0x245c420827d1a12 0x16dc4f0856707ca 0x14942a285470966 0x159c1f28105016a) (w 0x151c25989e1021e 0x2d0a13ec5250a8a 0x172461b42a182fe 0x16fc1508c17084e))))) (q (q (q (q (w 0x15142a384b304fa 0xf944f0810f020a 0x29c213ec5250ace 0x2784085827d046a) (w 0x24e0028093183e 0x183c001863f0411 0x312c48a891d047a 0xfe42a284b307c6)) (q (w 0xe14c85250a8e 0xd3c1b586b30925 0xbbc35482cf047a 0x312c68481a7152a) (w 0x15142a384b307c6 0x6ca001c0030a4a 0xf8c4e88915014e 0x6ce0368136814f))) (q (q (w 0xf8c4e88105182e 0x14942a285470966 0x1ab4167871e8413 0x4cc130816f0d5e) (w 0x29e05382090ad6 0xf8c62589d10006 0x14942a285470966 0x124c307891c8007)) (q (w 0x4ca0b7c915122e 0x24140b7856b0142 0xf8c625817f0532 0x14942a285470966) (w 0x140498003167a 0x312c4e880a68007 0x15142a384b307c6 0x5bc09840a18a4a)))) (q (q (q (w 0x151c25983e31896 0xa7a053c5250a8a 0xd8c1a784930c1e 0x1ae454a82ef059e) (w 0x29c68481a70d52 0x12cc1f185b71896 0x28429285450a8e 0x221c0c78910814f)) (q (w 0xc0538b3d02fe 0x1429285450142 0x1411c40038126 0x63c53840938006) (w 0x37c48880930143 0xe60f80050006 0xdd2049c77f1239 0x1fac1668d550f1a))) (q (q (w 0x1e7c3248a9505de 0x4142018d09034e 0x159c1f289e1021e 0x15142e2854714d2) (w 0x124a053c52501be 0x41448b8c17084e 0x2d20b7c3e5021e 0x15142a385c3014e)) (q (w 0x43c1f2809301be 0x14944f08567020a 0x29c301891c814f 0x79205ac003000a) (w 0x2d463280df13ae 0x1400180a70c06 0x22a40c481710007 0xc47989e10216)))))) (q (q (q (q (q (w 0x2d648b8130814f 0x23e447484030dd2 0x14942a285470966 0x238c06f80a71896) (w 0x2aa20b8c003000a 0x124c0bfc9170032 0x5c413089010c1e 0x151c25988f911d2)) (q (w 0x29c62585250a8a 0x1400188e301be 0x183c05a8492800b 0x100c62585450966) (w 0x29e29280df0a8e 0x1205ac1891151 0x2412002c003181e 0x146423c41718f02))) (q (q (w 0x1e044eb42098d2a 0x9f61248b228473 0x93a14cc1f90d11 0x92419583b9077a) (w 0x13ec35c8254853f 0x9ec1c882558ed2 0x1f1c3a1427b914a 0xa963c08b248543)) (q (w 0x1b1216bc6f10d19 0x69c48482ef04ba 0x22241c5891e861b 0x1b1c34d866e863f) (w 0xcfe6678944865f 0x15142a384b3182d 0x165c1a3880c869f 0xd361a6871e868f)))) (q (q (q (w 0x12ec48e4369861e 0x359c5a9437393be 0xdd63638a0f06c6 0xeae4d985eb1139) (w 0x26ea1f4c7491401 0x181446344078f1a 0x6841b682ee884f 0x10d63948666885b)) (q (w 0x1226321868f0ccd 0x242127c249049d 0x9241dd40918492 0x1236124888e8777) (w 0xe02248c2491509 0x92454643818492 0x12b61248a6c894b 0x2942257c2491689))) (q (q (w 0x92452f44b78492 0x2e124800a8977 0xaba133c24904cd 0x92400742af8492) (w 0x461248010801f 0x1fea26ac2490c0d 0x92456144dd8492 0x226124808889f3)) (q (w 0x317227dc2490f5d 0x92464945058492 0x162e12488388acb 0x2a1a258c2490961) (w 0x92468d45978492 0xda616883688493 0xc9a2cec00b11d5 0x4442a45a18242))))) (q (q (q (q (w 0x4442645bf8016 0x141c2b2800b0b93 0x141c50045cb8a1e 0x3c42b45d18a1e) (w 0xa2f4c00b0022 0x1b8438840038402 0x183606f85448c0f 0x6244404615923a)) (q (w 0x1672316c235112e 0x19a22cec011001e 0x190634e81b90d96 0x2292050c0a11221) (w 0x18240f280d90302 0x2292324c9790ac2 0x1aa606c8655831e 0x1512355c1891191))) (q (q (w 0x149432489bb0d52 0x2c00888348c93 0x192632489528d5b 0x22aa357c0df1205) (w 0xf42b546b381be 0x245c09a86e98726 0x123a0c52501a2 0x1ba46894743866a)) (q (w 0x1ba629280d10216 0x1726005800f0b91 0x24423a2cb5d0c91 0x9d425b474781be) (w 0x11f4396821e8eab 0x14641c88a3b084a 0x26344528c4d0d42 0x1e345a689391376)))) (q (q (q (w 0x29bc06580d907e6 0x192429285450a86 0x26323cec0050e8a 0x1a7c3e481e319da) (w 0xc4c335879f073e 0xb243988cc10622 0x4440de83910606 0x449c89c5114a)) (q (w 0x7c06c80d107e6 0x1e742a285430196 0x1d1432480030a4a 0x28a445241e3800a) (w 0x15141cfc0cb01b2 0x1d1429281e30e86 0x311a0f1c5250c2a 0x266414d45438d42))) (q (q (w 0x1d0214dc0dd026a 0x1494626464981ba 0xb0c35082308e83 0x170c14d81e48e8b) (w 0x1d0426d81110b2a 0x170e32481e48537 0x33ac58c80dd0dd1 0x19260f185950926)) (q (w 0x1ba615682b7049d 0x22ba3a0c10b18a9 0x350a3cec183031e 0x63c4dd47ab837a) (w 0x78c2e788a50b8a 0xf141e1824e8b8b 0x2714193838d0787 0x273433d89ff03a2)))))))) (q (q (q (q (q (q (q (w 0x15ac46480ff12ce 0xb6426d84e10c22 0x184631f8c80871b 0x273214ec5c50539) (w 0x3a442745c5990a 0x18242e384a7114a 0xcdc16c838716c6 0x63c05b834881d3)) (q (w 0x3a44dd8a170492 0x14f448e83730d16 0x254c19b89df0b6e 0x2c6435540e99272) (w 0x3a406f81e51376 0x24040f1856112a6 0x3a614e89790006 0x79630085c30f69))) (q (q (w 0x32c3a984b30a8d 0x14940a88a29071a 0xc48081e30b2a 0x1d0c14e89df12f2) (w 0x7843aa87aa82a3 0x1f1c43c867b138a 0x644b38795139a 0x138407f810f020a)) (q (w 0x151c098813709b6 0x22942e680d90c92 0x149416c874302a2 0xa744ef80031202) (w 0x78c4bc81e51272 0xa740ea823c82a3 0x151c0f1897903ca 0x21a0eac52501be)))) (q (q (q (w 0x5541e68259014a 0x1edc198813d0736 0x1e5c39c81ef0f52 0xbbc33a8019139a) (w 0xb2438d82cd026e 0x4140ea8c7906d6 0x13842b580ff021e 0x151c259864909b6)) (q (w 0x54448e80df1632 0x165429280e903ca 0x25e4001890103c6 0x1e2c4a940879272) (w 0x37c48e827b0d52 0x27ac065854101b2 0x78c2db829b1376 0x21c14e89df12f2))) (q (q (w 0x2963968a3a810f 0x247a074c0ff13c1 0x24120a8c7430672 0x5460a88903066e) (w 0x1a642018a4d1291 0x55649f85251406 0x1c7a0eac11113c1 0x1afc1c9864b068e)) (q (w 0x7862a382ed05d6 0x2c008800f0025 0x78e13487688027 0x79628c86a10e21) (w 0x26ba11ec021069d 0x8f212cc9b1190a 0x151c2a282ed03c2 0x8f600786ac83c3))))) (q (q (q (q (w 0x93a13dc00f0b7d 0xf7c0ab829b8772 0xa7634583870582 0x1e143c489df13ba) (w 0x24040ea8939066e 0x60446443478006 0x171c45289e10216 0x14944dd83470c2a)) (q (w 0x42c3554347810e 0x254c043834713c2 0x29321a7c787068f 0x12cc2e0836b8032) (w 0x3642a38545026e 0x25e42928183114a 0x308435c84b0871b 0xbf44e2819f036a))) (q (q (w 0x259c4e683910f56 0xdac09b43cd85b2 0x12cc1e688a50b82 0xe7c2a385450b6e) (w 0x259c4e6834f13be 0x149448e874305b2 0x24e44bc80031202 0x278408780ff03aa)) (q (w 0x1714532434f810e 0xdae21284550856 0x42c464838d080d 0x21c1a389e1021e) (w 0x2f5c26886f8871b 0x3f41e2840316ea 0x7bc34c8331138a 0xe344e68739190a)))) (q (q (q (w 0xdac4c681e10592 0x37c3c3854707e6 0x23242b38425069e 0x3fc085810f020a) (w 0x14f40ea893913c2 0xc48080870a4a 0x259a043c34712f2 0x1cc44b7410585b2)) (q (w 0x1ae432841e192ce 0xd3e3bf8086868f 0x21a1b5c1ef18d9 0x364316438d8eea) (w 0x222c05282fe873f 0x25144a880d90442 0x24aa052c0cb073e 0xe7e4f5839d873a))) (q (q (w 0x26e21e6c9fd186a 0x93a203c92b186a 0xeec682836103ce 0x1a8463981e4894f) (w 0x220c45a84b18582 0x1e945b786390c6e 0x22ec45e88bf142e 0x41414f8249094e)) (q (w 0x1eac0cf80b70172 0xb6409d868b0692 0xe1c11a85610a7a 0x8d61e689fd073e) (w 0xd3c309838d014a 0x21221cfc087000a 0xf1419381210236 0x23844bb84b703ce)))))) (q (q (q (q (q (w 0x100c5b88492879b 0x252431f865307fe 0x3e405680b7020a 0x350c5b18947033e) (w 0x182c292853d0f56 0x247c16c80870c1e 0x2cb2253c93b13d6 0x2dc07c8cb9055a)) (q (w 0x12dc0f383c5064e 0xf3429e8183094e 0x184c45789eb123e 0x7b42d044a7810e) (w 0x251425389508b2b 0xd3c00280a5073e 0x2961c680870c26 0x24141cfc1891155))) (q (q (w 0x184c1a780a51222 0x1e7444540a5810e 0xce415189ea894f 0x27aa151c0870c26) (w 0x54415189050142 0x2861a78005014a 0x63c4518c351111 0x754065840701b2)) (q (w 0x296050834f071a 0x1419c834f0469 0x285a052c0a5071a 0x278211ac38715e2) (w 0x28405282a38216 0x2e41b0824e814b 0x1654193884903ce 0x2d8c0da83c30492)))) (q (q (q (w 0x9261e682d91a86 0xe3c25b83c31455 0x9264f080ff0492 0x22ba1c7c0570451) (w 0xe344a882490546 0x2940ea8151123e 0x22aa052c0a1000a 0x244448281890546)) (q (w 0x2861a780a1014a 0x2442052c3bd0535 0x1a740e741518efe 0x3522124c2290462) (w 0x3741c9429b87f6 0x39c30842a381a2 0x32145758d16869f 0x1e04050438d8e72))) (q (q (w 0x60c35940a1810e 0x151c1728a710e8e 0x184c30180a10a4a 0x5fc13043cd810e) (w 0x124c2a080a1014e 0x21c307860b0966 0x28430683cd07c6 0x1a5c0f040a78a4a)) (q (w 0x7863bf892a82ff 0x986050852518c5 0x2fc434e86c70869 0xa944a78ae5079b) (w 0x1e722d0c77d0f02 0x20922dfc88b0216 0x14f44a7893f02aa 0x10941f183f30ac2))))) (q (q (q (q (w 0x20920aac5250ace 0x22d446285c38d42 0x14f40aa810b0312 0x10421283f30ac2) (w 0x18b20aac5250ace 0x171631589e10216 0x17044f0816f0acd 0xfec1fc85a10b8a)) (q (w 0xfcc2db852508aa 0x5be04384b30a82 0x168669881cf0455 0x16fc0aac5c102a9) (w 0x16fe25985410006 0x63c0c481551101 0x5bc4f085bf0216 0x21c00187810efa))) (q (q (w 0x9842598541014e 0x9642dc8c3682ab 0x159c69f84250856 0xf8c1fd83f90a4a) (w 0x170c4c0416f8966 0x5bc3be877f136e 0x14f40aa8567084a 0x29c04385250ac2)) (q (w 0x556130854107e6 0x247a0b7c36305d5 0x22b404387810312 0x29c0aa89e10216) (w 0x21e043815503c2 0x5564a7817f1291 0x18320f0c5090df5 0x1429280a1010e)))) (q (q (q (w 0x1405381d4800b 0x274c14e89ce800b 0x1e043ba877d1296 0x230430981d4810f) (w 0x1dfc4a589b30312 0x21a050c0050f02 0x23e405089310e86 0x275c00289150006)) (q (w 0x8e40024003800a 0xe06f8002810f 0x26cc0c48b191181 0x21c4a589d70efe) (w 0x26ea001c0050006 0x36445240058c12 0x28606c8896810f 0x29e287840d08f5))) (q (q (w 0x12ea0eac0d91101 0x8e616c8a93053e 0x96616c8cc50949 0x1d12130c1b91535) (w 0x1bc4342429d80fa 0x12ee379870e8967 0x107a292c6d5049d 0x20fc36245418986)) (q (w 0x19a401888ca8b73 0x9d412745bf8cd6 0xb6c0da824e8b83 0x19da2e1c2ff060a) (w 0x24122e2c6e703ba 0x356a2e6c8870716 0x179c2ce460b837a 0x10bc2b6460d8bae))))))) (q (q (q (q (q (q (w 0x104c337460f8c1e 0x19aa308c69f037e 0x2ba41f646158e46 0x46c090884c8c93) (w 0x192e32585468d53 0x1c4a1e2c3c50661 0x10bc69046ab8a22 0x10d43b046ad8862)) (q (w 0xf7a21ac6d30816 0xcdc16086cf014a 0x1b9e07188a48d67 0x1d0e31f81a70ca1) (w 0x1d161c38637149d 0x35b214dc3e30535 0x6923a9c3290f32 0x30ec48441a5885a))) (q (q (w 0x1bbc07e475585de 0x1e963a487648f3b 0x1d8c1ef86cf0775 0x1ebe13481c68f53) (w 0x19aa3dac6ef0e21 0x1c4a3dcc413038a 0x13e4205858b0a12 0x1efe33486670e92)) (q (w 0x31b23e1c6f1095d 0x13ec11847c785be 0x6bc39487be8f9f 0x12323dfc6c715fe) (w 0x1a6c3df47d3816e 0x1f6e34580a48f7f 0x28aa101c5190405 0x1efc4d747e394fa)))) (q (q (q (w 0x1f9e4db89810fcb 0x22823f4c1891189 0x11404047eb831e 0x1fee0c488bc8fe7) (w 0x1682401c33707bd 0x1f8a2d0c33703ce 0xdd2405c337014a 0x1f0c385480d8b6e)) (q (w 0x20560d784f89027 0xc2a3cec43b0f39 0x296240cc5d70bce 0x14243da481f8816) (w 0x208636687128f6b 0x20964a7877d12a5 0x2802413c5df0ec9 0x1b3c127482b8dde))) (q (q (w 0x20d63778c709063 0x280241cc2850e15 0x1bcc38448578d9a 0x20e6147883890f3) (w 0x21ee25082630cd1 0x1ca43a58119049d 0x221e3478c249103 0x223628386210c75)) (q (w 0x1d82292c74b0a49 0x1282447c6d30be6 0x25ca460c7610e52 0x14943b448cb8982) (w 0xe52292c3810eca 0x232c3b048dd86a6 0xf160fa83c49197 0x78e36a81e31535))))) (q (q (q (q (w 0xba2292c5eb0a49 0x1ce41e241a18342 0x31c2d8853a878b 0x31e16f8a6106c2) (w 0x2afa2d8c5871a1d 0x160c5cb492185b2 0x41619a810492ef 0x4623cec6950f39)) (q (w 0x1a5441a41198e72 0xf9e1f38b64906b 0x9624e8c3e516e9 0xf9440342598672) (w 0x1ab61f286ac900f 0x338210ccc750431 0x17ac52749d980da 0x175c31d4a038722))) (q (q (w 0x1d2c4184a198c36 0xe0450fc7650ed2 0x142437987109453 0x28943a4827a9477) (w 0x1a409b4a4d8eca 0x1c84396833094a3 0x143c283800a94ab 0x1ed414281fa94b3)) (q (w 0x2dea52fc6950f3a 0x3644424a698dc2 0x29be36c800a94db 0x2802282c6cd0a09) (w 0x2a163908749106a 0x2a1e23284bd083d 0xcaa546c7210965 0x1282548c7230e62)))) (q (q (q (w 0x2a5e321888704d2 0x213a54dc78d1221 0x2e6c1274ab18242 0x444594abf896e) (w 0x4400583f09587 0x1ca43b24ad1801e 0x1d560d3875495e3 0x1a3c3638a97141d)) (q (w 0x3ac2998a209647 0x2cbe2f88c7e965b 0x157a59ec6f10e21 0x106c5538b43805e) (w 0x2d561648330968b 0x26ea5b2c1f5049d 0x179c5ff48c39186 0x1a445234b738bae))) (q (q (w 0x10543364b758c86 0x3dc2ac4b878da6 0x2ae655c81369727 0x42c454806710b9) (w 0x34c413681ce972f 0xa1c1274b9b8456 0xb043598712850f 0x190c0df8aa69747)) (q (w 0x178c2f588929757 0xfc41f6896e9783 0xb0c28f8b3c92df 0xdb43ea4b3d9452) (w 0x6ac0cb4bd386ca 0x33bc407419785de 0x2f6625e842097af 0x2eba5f1c0190ca5)))))) (q (q (q (q (q (w 0xcc25d7c6cd062e 0x1bd43464beb85be 0x2fd62c48b3e97e7 0x1054007801107d5) (w 0xf44e84c018836 0xa863ca82a09807 0x117a603c18f1125 0x14c454744ab8956)) (q (w 0x4d2547c5f10e92 0x4100895d0076 0xb2c0888313060e 0x213a60bcd51075a) (w 0x1a5c59e4c1f85c2 0x1b4034890110fe 0x15ac3008c02967b 0x10442c746018ad2))) (q (q (w 0x2a8e0888aa29807 0x44a612c19115c1 0x45c5dc41138a5a 0x69c55e8d70822f) (w 0x2fc43b089af0d72 0x24f40658b609773 0x2942464c298eaa 0x34c070879e9863)) (q (w 0x30ee2108962986f 0x35c261bcc3717a5 0x1b3c0524c4b8596 0x323a62bc3df0e26) (w 0x1b1c207869b1162 0x38607086be9163 0x317617782cf17ed 0x318e2ed85310aad)))) (q (q (q (w 0x2f72632c77f19d1 0x35c4f54c6f83b2 0xb2c0ec831298e3 0x31e61f987de98eb) (w 0x2a5e363868f152d 0xe2c63ec7411149 0x1d044644c859192 0x31be08a8c6e9927)) (q (w 0x15a417585231799 0xb9c61049ed93da 0x283c35c89ed0fe2 0x17c463f810b0262) (w 0x27346428c93114a 0x23242b086090c56 0x1dfc64242e78efe 0x18c44158a7493db))) (q (q (w 0x29d62db85db0bda 0x1d9457881eb1519 0x1d0445285f11452 0x1c642b34a8d8d2e) (w 0x69c491865108ae 0x1a3c35c898d0fe2 0x18ac53a870f0d2a 0x1dfc2f685db1056)) (q (w 0x159e2db863109ee 0x263453181d10f39 0x5b440a85010fe2 0x18c45008567052e) (w 0x18ac2db85db0bda 0x1d520b6c77f0dfa 0x1cac3f885590196 0x24040b68765141e))))) (q (q (q (q (w 0x232417389ed151a 0x1dfc31585610c12 0x24e419b87e282db 0x22941dd80d718e2) (w 0xb9e1c58389095e 0x31c449c8b8f1005 0xb041738181114a 0x43c0d242e782d2)) (q (w 0x35c098810f81ae 0x35c65d8c1c834b 0xb9c4808181114a 0x31943bf816d05cf) (w 0x29dc5c8416d86a2 0x2324480810b0e82 0x1d9451d83e88a03 0x17c41c5819b1452))) (q (q (w 0xb042c786a118fa 0x18ac2b088c90a02 0x159e13a81a48a03 0x31940b682e70a01) (w 0x1c420b6c3510efe 0xce41ef42e788de 0x1c8416b446f8582 0x285c6728af1157e)) (q (w 0xe6c65842d7870e 0xe1c637890108de 0x263422d81348a03 0x17b43188a010f3a) (w 0x109416b85b70bb6 0x24745ee856d03a2 0x247408a8501139a 0x116e0658b1885af)))) (q (q (q (w 0x182446482d706e6 0x5b42b0875118ca 0xbf216bc3510efe 0x1182280c339036a) (w 0x2e9c336460980d6 0xeec39685008fc7 0xb0419c846f0f52 0x29dc60e47a9870e)) (q (w 0x24743d489010222 0x2b3c40a81ca9007 0x4ec11d80f513db 0x200c49c83730666) (w 0x247463283870f52 0xb5c3bf816d0ea2 0x1a84173416d86a2 0xb5e2ae85590b1e))) (q (q (w 0xf22038c0710121 0x27b2173c245048e 0x4ec16c823b16c6 0xf261c387a90666) (w 0x1574401c009179d 0x1572178c2f105c6 0x2c00783ef01ee 0x27b63698c010022)) (q (w 0x2bfa53ac0a50ea5 0x17c46414a8d8e52 0xf343a48c00959f 0x1d245f843cd97e2) (w 0x2e462f68a00971f 0x26bc3a1c7431361 0x35c32a4ba791e6 0x1d9260ec7550cab))))))))) (q (q (q (q (q (q (q (q (w 0x324c4524c6f87b2 0x26ec638c18f0312 0x2ee263ec16d123a 0x248a5dccc290e56) (w 0x1cac35c855d07e6 0xd8c3b287691247 0x5b43aa80cb1772 0x22ec0c28ab89773)) (q (w 0x17c444b874101ae 0x244447989af1772 0x1d0405a4ab982da 0x2a7c59f42418482) (w 0x1c6c1a387609773 0x178c6148d710e56 0x248c3b24347834e 0x32c1a38363188a))) (q (q (w 0x22621a3c5e30eaa 0x1b40c7813701ae 0x9042c483471306 0x1d0445e49239572) (w 0x6243aa8c299132 0x1cac59f80cb031e 0x90449183d90eca 0x29da491cab90bc6)) (q (w 0x64445588630216 0x2ae449188e30312 0x31fe39585569247 0xe2c0c483471851) (w 0xd1c6a8892c9853 0x13e41ef839b014a 0x31143b286cf0e96 0x90612085e31852)))) (q (q (q (w 0x32c2918bf51849 0x42c0988569026a 0x238c0c488ab0c26 0x31f44918ab90482) (w 0x1bcc617845c8483 0x2e1c3368d1f07e6 0x26042158777033e 0x230439487490d36)) (q (w 0x1b1c597889717e2 0xf5c1c483631222 0x230654b89b1095e 0x2604439842b0c11) (w 0x1c3c27b85090a1a 0x176c2f68d1f0de6 0xf5c25789b11182 0xf5e47986c7152e))) (q (q (w 0x1f9c304c0d70365 0x23cc32386fd07ae 0x24443638b2f112e 0x26cc4af81a487af) (w 0x9d41b1891111e6 0x1b1c5978897095e 0x230661c89b0834b 0x22ec1df8d511255)) (q (w 0x20541ef839b0e82 0x244444b83d7034a 0xdd20d2c6c7165e 0x1c3a1ebc55d0196) (w 0x24cc2ae492389e2 0x13e425d49338cda 0x142c25dc37d095e 0x24cc55ccc01152f))))) (q (q (q (q (w 0xe24394872b0e92 0x6942f18c450ec2 0x6960b682410d8e 0x9064a287811375) (w 0x27125fac1a502da 0x251a612c901068e 0x30943c088e7068e 0x6940d48bf5034a)) (q (w 0xf5c1f98a7a868f 0x27344c683d78856 0x30fc591891d1202 0x30962f18bf10e56) (w 0x239c4a483d7127d 0x2c8c6128781120a 0x178c5f8872b187e 0x6960d28bf5068e))) (q (q (w 0x26c466e876b19f5 0x27621a3c92b11e6 0x20d44c0858f179a 0x1b3468f892b068e) (w 0x1c8439587490666 0x285c5278af10ed2 0xe1c4d788f30ac2 0x5b44dd8781128a)) (q (w 0xebc65743d7834a 0x72a08ac613022a 0xb6409d833316c6 0xb14048476b870e) (w 0x2604439850914be 0x4d402b806d00ce 0x1dac49583470222 0x251468f821911e6)))) (q (q (q (w 0xb160b689af0f02 0xf2461a845b1175 0x20d446c898094bf 0x297c49583470222) (w 0x91c26e87210e52 0x17b468f82c5048a 0x26bc47983d70bb6 0x6944dd8781128a)) (q (w 0x13dc46042c582da 0x1bcc385870f0d1e 0x1b43f181c3049e 0x1cb43a485ed1a3e) (w 0x20540d78a0f0e52 0x1bf41c387e715fe 0xb1412086c70c8e 0xb160d2816d11e6))) (q (q (w 0x22ca1a3c8d91319 0x2c00883d78312 0x16245dc47e7801e 0x14fc60a855c9183) (w 0x95252fca170e56 0x285c395838716c2 0x27ac58c839c84ab 0x33943b582550196)) (q (w 0x32c4f54b238bc6 0x142c379871114be 0x24b43fe8abf09f2 0x33943b5816d1646) (w 0x178c50b87490e96 0x6941c38c450d9a 0x1ccc460476b858a 0x4d4036898d185a)))))) (q (q (q (q (q (w 0xcf448081310196 0x297e2f183070222 0x232407f83c51399 0x29ec68981350856) (w 0x16241f9898d00da 0xf162f18b3f0aba 0x1b42fd8ce71319 0x5f2591c1350ad2)) (q (w 0x215c5b0c09b0c42 0x3fc08588c90786 0x14c469d87611646 0x92c2f1872b0a46) (w 0x230e03388c29647 0xf140658b19026e 0x24e455f82d91646 0x339410c8a5f1202))) (q (q (w 0x236449f43c58bc6 0x1dbc5b348c19182 0xc042b486b9033e 0x1cac39985230ec2) (w 0x1e0408885e31182 0x247c19e8111153e 0xb143c088e7034a 0x18f460887609183)) (q (w 0x1bc439c868d0e52 0x10ac212894903ea 0x16241f9893f14f6 0x297e2f18b3f0aba) (w 0x109427a809b115d 0x15a42b585fb0c26 0x22bc1e18b609647 0x1bcc59180ff0216)))) (q (q (q (w 0x1d84366830b0a16 0x1cac29185311a76 0xc9a591c24b0bc6 0x4841e18a55144e) (w 0x2c6442488af03e6 0x297c06580ed01ea 0x251c55f88c11646 0x5b41e2878111ce)) (q (w 0xb142f18ce50432 0x117a090c76b034a 0x1a3c4e683c58856 0x300428586f30e12) (w 0x30fc4c6855d07e6 0x2afc0368b9d0e56 0x1b1c6728901131a 0x2fc43958c3f0e92))) (q (q (w 0xf144a4476b8bc6 0x142c37987090d1e 0x1b42ae83f31802 0x1cac4738c3f127e) (w 0x18841598192878b 0x142c379863b0e1e 0x2e1c5a9830b0aa6 0x1e0455f83c505f6)) (q (w 0x1b1c67282190ed6 0x283c1c387490e52 0x178c0d2812117e2 0x12bc50f4121858a) (w 0xa3c20889c6834b 0xb5c2c7847308e2 0xb1612285590aba 0x79c17582cb1255))))) (q (q (q (q (w 0x22ec1dd809b052a 0x35c68f86f30e82 0x1d8444b83630d9a 0x1cac2988acf0eca) (w 0x9141608561058a 0x24aa162c911034a 0x69412289eb1016 0x2352162c2c50196)) (q (w 0x3d468f850d00e2 0x1d240ca86cd01da 0x1ea450b8769046a 0xb1410c83870672) (w 0x1c616081a5048a 0x315a162c1151255 0xb5e16086a10a12 0x24ac593876d1aa1))) (q (q (w 0x7440f581e71362 0x1bcc1e0809b052a 0x5aa1e2c9bb0582 0x12bc4f5892b066e) (w 0x35c3a088bb078a 0x17c444b89af1222 0xb042f685db1a3e 0x1f6c162416b82da)) (q (w 0x1ea44dd846f1176 0x484038816b070e 0x1424240407182da 0x5b4038824082d7) (w 0x176c2f68d1e80e3 0x93a1e2c3cd058b 0x1d2c13086e90cb6 0x98634e86c70e52)))) (q (q (q (w 0x11c6160865b095d 0xf141308aff0482 0x5b403886c70d3a 0xd8c4fb40718242) (w 0xf165678765114a 0x285c622874910ad 0x178c638891d070e 0x196e66f89cc88e7)) (q (w 0x1c4434b89c5131a 0x142c37986ed03ca 0x2164414847309a2 0x1bf40b687510f1e) (w 0x69413a82c10796 0x7ac07e44738bc6 0x113439a873d0d2e 0x24003863d05c6))) (q (q (w 0x15741f984210c9e 0x1ae41b182eb0196 0x1d2429887610eca 0x1dae12585e30932) (w 0x1f9c36685130e1d 0x1dae16081e50ed6 0x3405d895905e1 0x1cd438082e31736)) (q (w 0x178c3a485310ec2 0xea45e88c1685c7 0xfcc0ce8d51019e 0x32c0d681ab0aba) (w 0xd8c39582eb05d2 0x1f9c3668c450ec2 0xa3c322873d05c6 0x454165876b0de2))))))) (q (q (q (q (q (q (w 0x9d412582c10ac2 0xc1c00085e3034a 0xba608a839e85c7 0x1fea178c0d7194d) (w 0xb8e174811505c6 0xc7e444831f1499 0xf2c18f87410739 0x1fcc124431f8bc6)) (q (w 0x79c51586a115ae 0x6240c880a50b42 0xe7e12282c1066e 0xe7c171831f1205) (w 0x5b42b085e3034a 0xb8e090807108e6 0x1b3413d81150fcd 0x285c62281570e92))) (q (q (w 0x69416082e3070e 0x48403884730bc6 0x22d466d88be85c7 0xa542b4809b0e32) (w 0xe6c3b7876d03a2 0xb2c0888d510626 0x1a5c0f282e9022a 0x1bcc160850b0e22)) (q (w 0xe72174c5e3034a 0xba4492892f16ae 0x11cc0b68561073e 0x79428587110d2e) (w 0xb042f181a50de6 0x24bc5ab88ac85d3 0x8d406589eb124a 0xe1c19c87a902ae)))) (q (q (q (w 0x1c440f2869705d2 0x11cc171850b0de6 0x48416085e3034a 0x2ebc50042e380e2) (w 0xc7e0348d1285d3 0x15b459e842b1399 0x1d040858d13114a 0x11ce2fd861b1192)) (q (w 0x634464831f10fd 0x16d41ab8395027e 0x1d843b286cf08e6 0x24742f187490a62) (w 0x1a5c370865a827f 0x1ba418fc8d70e1e 0x1b3428987610e96 0x27144c6813f1402))) (q (q (w 0x116c464413f8bc6 0x11ce2988a190ab2 0x162428c82e90bc6 0xc4a09fc5e3027e) (w 0x193c38d863f12ba 0x3344cc855d07e6 0x4c409a80cb01aa 0xe3c09b42e98222)) (q (w 0x10842ae80cb05f6 0x24e4490833503ce 0x1d843b286b905d2 0x80424c87490a62) (w 0x25e415682750bc6 0xe3e4e28219114a 0x28043668513063d 0xab44e2898d071e))))) (q (q (q (q (w 0xc7e2f18ce5157e 0x1a8446b84731401 0xab418f85890a32 0x4fc2f18ce5157e) (w 0x186c547888a827f 0x45465388af01ae 0x28a439c87c4863f 0x15b44458949084a)) (q (w 0x42c3a08b57071f 0x11ce2fd861b115e 0x16d41ab815d0729 0xd8c18f891f08e6) (w 0x14c43b087650d9e 0x24fc48285e30e92 0x1b8466f8948863f 0x11ce46b870f0d2e))) (q (q (w 0x144c3b0874b0dd2 0x24fc18f830b0d9a 0x22ba18fc9470bc6 0x14c450c855908b6) (w 0x2ebc185465b8bc6 0xc7c2c485190cb6 0x2b240aa431f8bc6 0x21241148049008a)) (q (w 0x10842ae80ed05f6 0x247c490833503ce 0x55649f810b022a 0xcd41e185951091) (w 0x504174891f1242 0x554457861b0b6a 0x14c43b087650d72 0x80437e84990e92)))) (q (q (q (w 0x9d410c888b1276 0x178c6728abf055a 0x144c2394155928e 0x24fc0aa830b0d9a) (w 0x339455f82ad128e 0xa720aac5e3063e 0x1d942ac819305ee 0xc2c3a485311432)) (q (w 0x1a840f288d7051e 0xab40aa85890a32 0xc7c10c8ce5157e 0x4fe2f1813f0f02) (w 0x2294034818d10fd 0x29420aac7411a26 0x229443f82e981ae 0x23240c1818705ef))) (q (q (w 0x5564c6891d02aa 0x245c5b8859b1435 0x211442588470fc2 0x27fc1fe83f70dda) (w 0x18fc215864f19ae 0x275c4bc898d139a 0x1c4435c8697138a 0x9d415686f30e1e)) (q (w 0x142c26886fd157e 0x5562f1815519ca 0x99c18fc3810325 0x13c40f282ad0586) (w 0x99e2c48ce7111a 0x30ea0aac5e302aa 0x247a1c0c5e318a2 0x2d5c3a0810b071e)))))) (q (q (q (q (q (w 0x219a1c7c613022a 0x61c06b847394a2 0x24141c788af094e 0xe3e49f81550bc6) (w 0xe6c1e189b5123d 0x13d422881e9052a 0x2d5c45786210136 0x1c4434b89490856)) (q (w 0x339455f82ad0de6 0x178c2b0893f071e 0x4fc0aa87810a16 0xb8c2f1813f04ce) (w 0xf3209fc0710242 0x4fc0aacbf104c2 0x1c609080710bc6 0x182a090c1111aad))) (q (q (w 0x26ea09fc3870672 0x5b4130c9b70efa 0x764090426780e2 0x764215812085c7) (w 0x114606b87ea871f 0x24d2253c9c10eaa 0x95419980cb13d6 0x2704253891903ae)) (q (w 0x25ca253c5e311fa 0x178c60e43e987d2 0x27642c4898c8b2b 0xccc06585571272) (w 0x75c12a8cd30e56 0x165448e8387142e 0x1df448089c507d2 0x1c413385e3094e)))) (q (q (q (w 0x182e5a688248b37 0x12bc45085671231 0x1d945678a1706c6 0x25c447e85e30e92) (w 0x1cac4994621939e 0x1d841c483870e52 0x2c3c60086d3188a 0x2472310c5e30c42)) (q (w 0xd8c25788a50ace 0x178c3b28acf142e 0x1eba2b3c97913ae 0x2e1c0178c4505f6) (w 0x3004500855d0da6 0x159c394872b0e92 0x166c310877d1202 0x99c2f180710c16))) (q (q (w 0x2c644618ce08b37 0x95419980cb1272 0x27142ca891d03ae 0x182c253877d1202) (w 0x99c2f1807102da 0x24643a087e882db 0xe2c1c382559142 0x165608a87e8894f)) (q (w 0x1b448c8451026d 0x1d943958c3f1312 0x482228c8fd0bc6 0x18862b081d91606) (w 0x1d943958c890a7d 0x1124346465b8bc6 0x29d20fbc6f503ee 0x188449a873d8666))))) (q (q (q (q (w 0x3b424e81f71392 0x93c228865b01ea 0x1cac396874b187e 0x1d9457886d50e42) (w 0x178c47e84a7188a 0x35c087813288a3 0x12bc452891d04ea 0x275c1b1838b070e)) (q (w 0x195409b410f92f2 0x30fc4c6806d123a 0x24042f185670e56 0xb8c39e89388c43) (w 0x213c0fb89cd0856 0x188432d80f501da 0x43c62286d5049e 0x1d2c61f898d00da))) (q (q (w 0x1c84394872b0e5a 0x11443be89010ace 0x1c42cd816d0c16 0x3482087c2670bc6) (w 0x33b466b86e50a56 0xbac06b88a482db 0x27aa0fbc3630716 0x1cac0fb8cd3155e)) (q (w 0x7de16583e9078a 0x7dc1e2c77d0b29 0x7de03882670bc6 0x247419c8a9f0469) (w 0x4440fb83c508a3 0x1c4133810f0bc6 0x9560c7825483ef 0xb9463883c58efa)))) (q (q (q (w 0x2dbc59c84968acf 0x1a2c490827d01da 0xce450b82d90fb6 0x247449c8373070e) (w 0x2cea1f4c75107d2 0x62413e8b6f01da 0xb643ed868b186a 0x24d41c38339142e)) (q (w 0x159c1f4877d1232 0x43c2b085e303ee 0x18a20fbc07104ce 0x1cb417e43e98312) (w 0xe1c19c8a17037a 0x1c42b3891c8b2b 0x43c0fb859b8b2a 0x1c41e282670bc6))) (q (q (w 0x178c08781f70b2a 0x19544f541f784ce 0x11462f1811108a2 0x24743ed8335114d) (w 0x13ec22885671272 0x12542f189730e96 0x43c038826703ee 0x1b6c280825488a3)) (q (w 0x11443be84a7188a 0x43c24a89730e5a 0x1c413385e303ee 0x178c087859b03ef) (w 0x7dc2ca83c504ce 0x1c413385e3021e 0x3da038c0710c16 0x1b6c622410f816e)))))))) (q (q (q (q (q (q (w 0x25cc39683870a02 0x143c31d41f78bc6 0xccc0eb42558b12 0xf16448816684cf) (w 0x334a228c72b0701 0x1cac1c0855707b2 0x258a253c5e318de 0x1bec38745678e56)) (q (w 0x1d9432f85668b2b 0x258a2b3c5e3188a 0x178c60089ed062e 0x223c00783ee862f) (w 0x258c59680f10e56 0xc5e2f18c01062e 0x264400180711709 0x22da2cdc00300e2))) (q (q (w 0x166c08a86218312 0x4560388003133e 0xc0388741180d 0x18a600180710c42) (w 0xf240658b19116d 0x249c314890d186a 0x1c4001859b022a 0xf263c0899e822b)) (q (w 0xc08a859b9282 0x1df44cf411580e2 0xc08a86299336 0x1f6c237407180e2) (w 0x339455f4115870e 0x196e0c8886e8cab 0x1ed2303c607164d 0x102468f46e58d2a)))) (q (q (q (w 0xe241c384a08e7b 0x1b1c5f88a0f0e52 0x1db6159824e8ed7 0x31b2110c2210b99) (w 0x31fc3b245cd83f2 0x1ebe3718d268f1f 0x69c6b88c5d1279 0x1f1603189168f6b)) (q (w 0x11f23edc06316f1 0x2f8a3f3c69f081e 0x2ac23f4caa9035a 0x6f409d47eb8236) (w 0x1fee41c8a448fe7 0x2c00783f10ccd 0xf8427480111802 0xb04659870b012e))) (q (q (w 0x2c1f7480b8d8e 0x2e605c80f6904b 0x1f1e3e783b90f8d 0x2eba05ac0b511cd) (w 0x71a414c5890bc6 0x12423c402b8056 0xf445f048598906 0x22363998725095e)) (q (w 0x223e48e81151271 0x224628485110015 0x3592271c06509c5 0x552453c42b19ae) (w 0xa9c37f41558bc6 0x1bfe1dc8aa0854f 0x31da456c24b0ca9 0x22fe0f783350e72))))) (q (q (q (q (w 0x23060e2841b0cd9 0x230e21f86990d11 0x2c7248bc1a71879 0x44417493381ea) (w 0x2552417c00f0016 0x160c2bb495981fe 0xfe40ce49638a5e 0x25c658f870e833b)) (q (w 0x6941f08d330562 0x27542f18381179e 0x265c297858312ee 0x261439d8647033a) (w 0x25c55c8566833b 0xf86363858313aa 0x26f41f08b6b132d 0x1a40c7889d033a))) (q (q (w 0xf864c2819110ee 0x265c2f181550ed5 0x6744de415596d6 0x227403483e102aa) (w 0x26140c8818f10ee 0x14bc2c18a2082ab 0x37c06b8997113a 0x23e403681370196)) (q (w 0x5541998337122a 0xf6c4b84155930a 0x1da469983d9095e 0x18cc30c882f0d9a) (w 0xeaa0cec73b0c3a 0x20bc2bf80ff1992 0x178c2eb85e7132e 0x14642c3819d0c76)))) (q (q (q (w 0x252c4d989cf02aa 0x1e043bf877d13a6 0x1bbc5a541558eea 0x26940aa89d6833b) (w 0x292c2a241559262 0xf8606d87968757 0x262a2b3c1d311f5 0x26e44ce89c311a2)) (q (w 0x1a0c02981fa905f 0x5740a348778d0a 0x22760b980bf06ae 0x25c29048fb8eca) (w 0x232a48ac499093e 0x1d2448a8519187e 0x1182498c5310bae 0x121c0b98579084a))) (q (q (w 0x25f4437898f00d2 0x61c03884f7122a 0x266a48ac5d70c76 0x14640c489410f16) (w 0x24562eb863b122a 0x128a4b9c78b1351 0x11a44348615038a 0x2616466857908ca)) (q (w 0x26144cbc9731285 0x18ec03885191196 0x50c1ca81730282 0x1d8413781890306) (w 0x26163a485d70eca 0x22544bf80d914a1 0x358c14a824e934b 0x127c43485790e6e)))))) (q (q (q (q (w 0x26f44d28870937b 0x261429087070e06 0x50c0b9817702ea 0x60c0388499093e) (w 0x18ec0c38931122a 0x175c3b0876504de 0x14644d241438e92 0x121c4a1887112e6)) (q (w 0x60c0c480710286 0x18ec0c38931122a 0x1df44d641438bae 0x5de5cc892882e7) (w 0xc0b9c1731351 0xbbc5cc8902922b 0x23143be88c892e7 0x19ac1b1819f12e6))) (q (q (w 0x119423487651196 0x15e453887230e76 0x64c47d8a170af6 0x119631d851b0a32) (w 0x11940aec15d0ec9 0x1d2448a8535090e 0x175c31d85190286 0x15e4006844e88cb)) (q (w 0x1d941ab889d028e 0x232e3c089ac88d3 0x1a435a49159286 0x1ad6438897f121e) (w 0x175c3a4815d090d 0x57400186b482bb 0x11940a18193143a 0x175c31d851f0e92)))) (q (q (q (w 0xf7c18e86848d6b 0xee438387050e06 0x4a40a38af10ed2 0x21a464880bf113a) (w 0x14d424384690e6e 0x50c31d8749093e 0x2ed2382c5d7031e 0x21c44d1897f00d2)) (q (w 0x2fc428f86b50e0a 0x175c31d84f70e92 0x265a35ac4650006 0x23ec43447058006) (w 0x121c234c4690e6e 0x14840c8818d0e0a 0x126424f84650d6a 0x50c2eb863b0e92))) (q (q (w 0x1d2424f846888cb 0x57424381430bae 0x11a6038898e82bb 0x1c44a145219262) (w 0x16d41bf815a8d6b 0x1c42988b3f121e 0x1d9423485d70e92 0x5742eb81430e92)) (w 0x15b88ca 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,712789),(2,1008923974879395935),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,981897982155915292),(13,1026920227353051177),(20,609133602681357536394053042308),(21,810742502202318989),(42,8523364128893101547655),(55,178283314408939000453610389508),(56,2072663),(66,3691241480),(67,85770363379733),(68,8043748802220925706372),(72,4422080338314117699579800034803847),(73,12080390196),(74,846779546632364196),(75,9335137989218249908424),(80,1008892084881104917),(81,869264000066764809),(82,106115691372716),(83,68010047270111171421732997),(87,3099395317541934006278),(88,307042983687532610109160570924),(90,1013402279430389790),(92,810733705236750468),(99,5071174397523272421231499501068471),(112,454892702778236933),(115,56631627014151),(116,83019436843093),(120,8449599696438547423365),(125,116560313417877),(126,1071984270166769830),(130,1040432131384615062),(135,810733704968315012),(137,51682885427219),(138,9335137974922383892649),(139,391843407506776071),(140,8892375605650314944687),(144,47833453879334),(156,981902380337037398),(157,1139516820879220900),(159,9335165016312028504233),(161,9335065933273680773279),(167,544759510679549850211432243333),(168,123157382946868),(169,990910129817288852),(170,7181353014),(171,7121289989799294664879),(173,76472860125377992895037492),(174,76472860125377992895160520),(181,72846340893922941464002696),(182,153825244208539187341524096719601616863236),(183,103907406004244),(184,105565196902452),(185,16107880534),(187,963870381587030036),(191,72846303919357355160314006),(203,2150185501824502583400235148558340),(204,1139534415213011092),(205,1139543210634780829),(206,74357830281905344760897734),(208,270245118056177705),(210,1139543211641413806),(212,12886376500),(215,1139543212245352635),(216,10773348923201055662084),(217,4899282964),(234,711654508736004117),(235,76472970796820940098805928),(237,463926292795170823),(240,8892407130296810021038),(241,9335097462319832858797),(242,8892402623947866505385),(248,8560329705974398263431),(251,5132043909859803312036522180911273),(257,9335137994716411928752),(260,72846304040972138493558980),(268,139102516584605),(271,6936791021115222950025),(272,1139514613868953628),(282,9335043399330276221076),(284,9076626847213997441172),(285,7121289989799294664863),(286,981897982156013608),(287,55531578957860),(288,15033958496),(289,311992928795602618697247981598),(292,4888516330822665503396764843049092),(294,3691151379),(295,12483674284),(298,8302034753247149400265),(300,9076667382909313130665),(303,14362091606),(304,16107962464),(307,76472970796820940031697064),(309,65289853477490068022427795),(317,981897982156128310),(318,76473819184913246393303190),(323,105015844151468),(332,74357498236005667501957255),(333,262470492295739760873408970758),(334,8892235968219517862033),(335,74356059178275094828253334),(336,2068969203979667413389927084244996),(337,1842018981268070406),(338,16913006719),(339,62125158727697),(340,486444287844851717),(343,106115355779217),(348,1787965339640979460),(354,9335061429123894853728),(363,5132046379392135796023941509079209),(369,463918595073040425),(371,105015575683230),(372,40135731421201),(376,32989040255005),(379,702640715163312181),(389,981897982156210240),(390,901257829432690471489281269780),(395,626466879183592093268825456820),(399,9334917296341015314576),(403,855785096552431766),(407,9335137994714801275044),(415,9335047902374241239068),(418,22541464928263),(419,109959618830358),(420,76472380379407893694480530),(422,441397847687389234),(423,88859848225856477404135447),(424,1572961),(430,1108009767241474203),(436,441397847418920998),(437,8523251547150365376681),(441,7121109814474292248628),(442,76473450452714097404715028),(443,5838807047),(444,30239925518367),(448,626466576952128180762808254664),(454,8855477612800871088297),(455,463918595274367017),(457,1842008532686258180),(459,1130533811484336284),(462,869294790083526686),(463,4888625283147940134658425803366569),(465,1013409976011898910),(469,414377898989232148),(473,91811972677640),(475,131953610186806),(477,106115691282591),(481,105015642783903),(482,4462669912998103529001676059066508),(484,14227767361),(486,76473450452714098546819241),(491,8301904108170723229726),(496,14647012061239258005510),(499,32039670540121858879045636),(500,8302039255747332260033),(501,108311694327940),(502,109411205955716),(503,116008275722372),(504,124804368744580),(512,56631425687559),(514,11953868503918762827780),(515,67706967156864590407270454),(526,1026937276964864197),(527,954875284611965060),(528,1026932878649892996),(529,1026937276964839556),(531,9297870650066969813079),(534,238715522013962260),(537,12027664488512367419398),(538,9335097462319430082761),(539,12027736550504854511622),(550,963883583378350214),(551,1035941177416278150),(552,626473528386311963368935227592),(553,1035945575865442438),(557,9999933471),(562,9335065933273680773205),(567,8892199942722308972713),(568,626470506366942352223598256297),(569,864770298191806484),(570,8449581680389965119635),(579,1139534415481462938),(580,1085497268072390852),(581,1122324),(582,8523251547150365327510),(583,7969961829224622252167),(584,571996610207115187458072174742),(585,15053020595190753755202),(587,112709740839044),(589,88255311515560969450618884),(590,113809252466820),(592,71335183677961894102401192),(593,120406322233476),(594,106115557138606),(595,626466576952128180762137075897),(597,364833905914200072),(598,76171219038349435975893196),(599,139101174472878),(600,40047658884367738124248332023035863209),(601,74357830281905344559308966),(603,139100905971886),(605,76473450484232698465886397),(618,626472017708684324443113701564),(619,56631426162767),(620,990910129817329812),(622,9335178533707510620334),(623,108312969494662),(625,55530236723205),(633,1135039063399170237),(636,132504104681649),(637,106115355779241),(640,7121289988699581685929),(641,56631627382820),(642,76473450461721297264386205),(656,626465670036402541456100819028),(658,1139536614907035805),(669,981902380739747986),(671,9335043399330074755220),(672,995412079304810628),(673,8892393616748611764393),(690,1013429776953188487),(691,2150098843603716459575852614696964),(700,999917878962077846),(703,1013428127551529110),(709,981897982156251301),(714,72846488530926476014780590),(715,1040433780048076967),(716,959372835784401053),(717,14228652116),(718,981897982156111924),(719,463901000940683272),(720,4706083587042524787242653369860265),(728,1040455223679312073),(732,14905527719491078291500),(734,463926292258414633),(735,70126147164364328548991125),(736,12483657775),(737,6936804533563708219540),(738,508963389318815791),(740,1135026966690889852),(741,9298172442926567202940),(742,8523251547150365376647),(744,1013429776953188478),(745,76170185763930494244798588),(748,8302030241949530955840),(756,1035947774888738918),(767,1040453574143418569),(768,2069045966237253913933491984211972),(771,72846340857877095437344806),(772,40135731519517),(773,1966272),(774,9335065932723052249140),(775,572013783364001814),(776,1062975419631083653),(778,1112516666678870180),(779,70126220906306276918108296),(784,1013426477343604766),(788,16107864148),(790,106109314777116),(791,53331213451281),(794,9076811512392852226198),(800,1085493419445690537),(802,15436906723),(804,74356280539203979342659716),(805,3726688205987186515988),(810,1139543211641315502),(812,8892362086054467592393),(813,1013426477343604752),(835,8412688192242479177875),(837,9334921796642577686697),(852,9297983259302731743356),(853,8892393620597171101872),(854,262474421489161483201370275844),(855,819754093932625941),(856,454910296508039221),(857,76473450488728050480898217),(858,139102583783488),(859,896324638145159302),(861,1049465172316979241),(863,454892702778163205),(866,13429788193594314162220),(875,8449626711987856973988),(877,1080994217999302828),(878,1135039063399170220),(879,1135037413527748780),(882,1085494517682479280),(883,702630816807034901),(884,132503634845865),(886,13503584177088541343790),(891,131957436235982),(892,131957436039342),(893,131407076245678),(895,9224241334949502181530),(906,72846304000439192561197192),(926,67707889638215354966122592),(927,16913006656),(928,47832312832029),(929,69521499255630490960830505),(930,626466576952132673365574328488),(931,1008905279020638229),(935,138555311210682),(937,4990042273254063605149242020479144),(938,9335043348743948935188),(939,1135024764445753439),(949,76473450466229845700911272),(950,1085469776657350801),(955,32988905898013),(967,9335043411976606220476),(968,1751936540138848260),(969,69822679662623),(970,1769950938648330244),(971,1787965337157812228),(972,869298094524981415),(973,1751958533056086060),(974,1085494517682479270),(975,1823994134176776196),(976,7748447747163028619411),(977,59380406575172),(978,139102986657980),(979,68916741670855888258367620),(980,9335137974922249576607),(981,1031427681043259561),(982,16912466017),(983,4685981958108659130390),(984,2064481),(985,74357461157846294518423702),(986,250089278182088114108220383238),(988,8560320698774204096645),(990,10810269458237556883522),(991,9335137994714801250492),(993,9335138000214372655293),(994,15089828501748629823497),(995,574474000815771167788012716168),(997,3350823),(998,1769972931565568044),(999,70124818818631641123307656),(1000,1783483730447679532),(1001,69822476674255792762953875),(1002,1819512527466643500),(1003,1139548160852983981),(1004,106112603897886),(1005,2751700997),(1006,1237000),(1007,59380540940356),(1008,14499618272979467206722),(1009,4787215711312250152694669966196900),(1010,626470505924080875169202864224),(1011,69218862422772157221511304),(1012,55531914305541),(1013,824246153117728894),(1014,76473450488747290592059524),(1016,15302656100),(1017,9335083931726855446697),(1019,9335097462319832539309),(1021,4888645092303709269723058216968328),(1022,1026940575633997924),(1023,3318085),(1025,1067478469435760787),(1027,262474119257666047147497807878),(1029,5132046386948955289880037984575657),(1030,76473450452700896352968724),(1031,14610298737421724516418),(1032,14499708363666732302394),(1033,626470506366942365417737789616),(1034,9335137994714264338609),(1035,13422567496),(1036,9335065932723052347456),(1037,55528558764037),(1038,1031445275377049801),(1039,9335097462319832735945),(1040,9335137996364538552496),(1041,1040449725718405270),(1042,8043730788922128744582),(1043,1139548159376588957),(1044,9335137992516583399625),(1045,8892407130847169839230),(1046,8892371099301170454694),(1047,623994622598536329341751165000),(1048,1139543212782207150),(1049,2029367050631890780169),(1050,9076883578784056991945),(1052,1085497268139057319),(1053,1139543211171750076),(1054,7932969250889076744342),(1057,954843394345042004),(1060,864771401797632064),(1062,1134987379439861884),(1063,80273342496894),(1064,1080944183911415920),(1065,963850593599782998),(1066,819735405523927094),(1067,9335137999113988718718),(1068,8560262142083443753095),(1071,1031442526463664276),(1076,9076798003793396162710),(1077,981897982155816976),(1083,609138438975003871658447847592),(1084,8892393620597372477615),(1085,71335183677961894102442152),(1088,626473529050466816413817823404),(1089,125359158239381),(1091,1085497268072390820),(1094,76472343485923045011808425),(1095,76473450290556468575256628),(1096,1085487370991116421),(1103,1135013217291190288),(1107,2089330851720652086720658160009220),(1110,1139543211641364661),(1112,76473450452711899523522708),(1113,711649014467035166),(1119,1040435979809628329),(1120,8707894651364685815941),(1121,74357461319993474833260710),(1125,14362001473),(1126,1013428127148531847),(1127,1031430430090764457),(1128,8892362091552025682056),(1129,70126147096801536703266948),(1130,1008886589873487968),(1131,9335137996365679403184),(1132,4899282966),(1133,8560118009301034106889),(1134,7084410015749225414812),(1135,8781695141208258961583),(1136,824258248953725061),(1141,810728206269186100),(1155,72846340934460285912645768),(1156,486444288650321940),(1161,8412616116498780954676),(1162,14362869846),(1163,3726683702386955296809),(1168,959367338091946117),(1169,8892393615649570152624),(1176,76472860111865544544231568),(1177,8449568153646822473861),(1182,454900949786730537),(1190,139104060407869),(1194,7932955736241568268438),(1195,13503584177088541343783),(1196,7932955736241568268311),(1197,91816133935174),(1198,252559716987521837668862312452),(1200,8523224525002509770911),(1201,9076811516241478590662),(1202,72846230253995843654844549),(1203,8523224525002509721750),(1204,8560329705973257527462),(1205,990910679572709523),(1206,828762948898160788),(1207,70126220757662196286144644),(1208,4990069520931544509144258372305071),(1211,1139534415213011077),(1213,572004985123282975),(1219,9076653868811761819798),(1228,47832446869511),(1235,1139540463197888669),(1242,47833453936695),(1247,56631426015279),(1256,30830486416546749686530052),(1258,1139534415213011140),(1264,51682885672982),(1265,53332152991775),(1266,46733271162933),(1267,463909248217432086),(1268,46732935602207),(1269,5838921748),(1271,574473094970082798742581878982),(1272,72846082639502610793832584),(1273,7969952822025367224453),(1274,7969952822025367494789),(1276,139104798736604),(1277,1135030814108516382),(1278,1134975282261262366),(1279,60480052568134),(1280,119860593524862),(1281,76472970819333990231900317),(1282,8523368657784919367830),(1283,8302007727800893153481),(1284,8191327264457543114887),(1285,7969952819276588228756),(1286,30240126828564),(1287,1139543212245614780),(1288,7932928714643804070023),(1289,959370087072440467),(1290,8892199942722308997289),(1291,1139548159443738805),(1297,1139543211641512124),(1298,1139543210634739869),(1301,7010591510958125162646),(1302,9076770979995400429718),(1303,139102986403949),(1304,9335137999664684245200),(1305,63777626210742464689619076),(1306,1031424932129874068),(1307,9335065933273479381197),(1308,46733808001044),(1309,8892375592454497632431),(1310,131407076188334),(1311,8892402627796627202245),(1312,9335137996364538290345),(1313,7932928714643804045462),(1314,72845197092194933510815880),(1315,8560320698775009566884),(1316,9076816018191502762162),(1319,76472970796818191319736488),(1320,4899110929),(1321,32989040255012),(1322,1130507972356915350),(1323,572010484829143110),(1324,1013429776953188485),(1325,34088551882790),(1326,486444291267928132),(1328,9224412492627606724791),(1329,454892702644117542),(1330,1026930674659663941),(1331,9335160511064878760114),(1332,1076416942568824873),(1333,8412616123095850721344),(1334,756690505009790997),(1335,9335119974269313196165),(1336,98966516178965),(1337,414377898519330836),(1339,2751643665),(1340,9076816018191838306482),(1341,40136872591401),(1342,1237012),(1343,8412616117598292582454),(1344,846777897297813668),(1345,1237141),(1346,626473528865954336380101927038),(1347,954878033323925636),(1348,46732935602212),(1349,454914145604149268),(1350,1139543212245672124),(1352,1022421581367271574),(1353,828761849185280148),(1354,46732801359908),(1355,76473450484242044314722493),(1356,92368641007625),(1357,123157382438964),(1358,463904850170945567),(1359,1220630),(1361,100066162040855),(1362,30240126844950),(1363,8560320698775009263749),(1365,454892702174330888),(1366,98531217785703672605704233),(1369,9224480046622218576019),(1370,8523260544995784310824),(1371,9076811516241478590614),(1373,972895731307806868),(1374,59380406312996),(1376,1085498367650930864),(1377,65894058146376852752597022),(1378,40135395975206),(1379,1026918033095172228),(1381,495452589698629654),(1382,819740899793092629),(1383,1139548158973976733),(1384,124809201172684),(1385,4665518777507808689520197888180360),(1386,105565935476894),(1387,117658348609669),(1388,74357239914028594649227462),(1389,1013428127954141332),(1390,9076811514592278274246),(1391,972895730301067411),(1392,109960826789897),(1393,869298644079460476),(1394,68916151280401209981665300),(1395,8412562077158187901096),(1396,9076694401758298259591),(1397,131957435981998),(1398,8449599694789079015572),(1399,9076798001593969074199),(1400,139103456428220),(1401,76471494895158853034983492),(1402,8892371076208741654664),(1403,9335178524911551553671),(1404,70124486732196270763475077),(1405,74357239941053491283902614),(1406,846777897163235461),(1407,1139548160853319868),(1408,1139548160517480629),(1410,138552693219412),(1411,12214837302),(1412,1022418282630906004),(1413,8892402626148500578480),(1414,8302021240249378193558),(1415,1080983771162443888),(1416,46732801130504),(1417,14228103252),(1418,8523224525002509566087),(1419,2064497),(1420,5838725140),(1421,959376134184804486),(1422,8449437547608159715461),(1423,9076874545743393079471),(1424,9076626847213997645974),(1426,138551351042112),(1428,8523251547150365376687),(1429,8523251547150365401238),(1431,1139540462392582301),(1432,9076816013242291151026),(1433,56631627399206),(1434,7859218307238809895077),(1435,968391031363379333),(1439,9335065929974743187604),(1440,8892375604550803497161),(1441,8117540287062857785477),(1442,70126147164368727669645445),(1443,138550545735732),(1444,1135011022027219100),(1446,1966145),(1447,16913399873),(1448,1130533264211607716),(1449,9335115476717939490980),(1450,9076653868810755031091),(1451,572013783363952671),(1452,1013430876867518665),(1453,16912449601),(1454,2064449),(1455,8892344075504718643407),(1457,846777897163571333),(1458,1040433780786299047),(1460,454914145604149277),(1461,5704491016),(1462,56826302738913760392159300),(1465,9335065932723455115348),(1466,1040457422299799716),(1467,9261373529272213880982),(1469,495452590638030889),(1470,70125667467949770584162437),(1471,4990047236500344320192460119933062),(1472,8560262142083443769477),(1473,7932901679850289528979),(1476,7969952822025031950483),(1477,4161200147),(1478,138555311235258),(1479,1139543212245614811),(1480,9335047916675745300606),(1481,544758907139085341219582263428),(1482,869298094457921700),(1483,6198817656678209740809),(1484,3691241492),(1485,586853704731351957705168593062),(1486,1220616),(1487,8191327264457543311495),(1488,8523395679932774531204),(1489,626470506219260305545947963561),(1490,981902380201853007),(1491,69521647352037471857410101),(1492,463924642386993193),(1493,8560329707623531487365),(1494,9076798001594171465878),(1496,1823994134915096582),(1497,963857187447693335),(1499,454910296977907753),(1501,76473671809121789301661864),(1502,15053002578593220976646),(1503,463924644064911433),(1504,1139534415614607388),(1505,7932924193449842868350),(1506,586853704731496090487578239174),(1507,34088551858207),(1508,35737819299871),(1509,9076798002144061571143),(1511,1067478469435760772),(1512,17614360195764928077450771906454241284),(1513,14905446626656480772125),(1514,972894631594852373),(1515,8032114009535200851285402601463874),(1516,1026935627428962436),(1517,7084396500551491420308),(1518,423386197419933718),(1519,864776896066879509),(1522,307042983687519092713074475045),(1523,981902380739747991),(1524,11274821672),(1525,9076653871010919268502),(1526,277330607695589446404865884176),(1527,1139548159779528892),(1528,1139548160853319900),(1529,74357461319989076585472166),(1531,25390246441303524251942918),(1532,869298094457921684),(1533,138549740429352),(1534,454910296508121096),(1535,981901280825409620),(1536,1031444175731146949),(1537,8265118743803058495621),(1538,8892375604549595537584),(1539,1013426477343604764),(1540,9298127387684947132540),(1541,30239858483222),(1542,247725470584791078),(1543,11275083816),(1544,130298906689604),(1545,4990042280206309504225034221305990),(1548,68915560935102388437680260),(1549,8892375604550803300525),(1551,824257147093155966),(1552,59380540940324),(1553,106111328043024),(1555,262473817100029646078455365636),(1557,9076770979996407218326),(1558,4564086918821627727067571132104852),(1560,8523265057949247438998),(1561,869298644079050780),(1562,1139516820879220884),(1563,262463237855265752723526688774),(1566,454917444139032612),(1567,8449622216635707965641),(1568,1035925232349929606),(1569,569509848836932696514374058118),(1570,1139540463198052540),(1571,8892393620598513279152),(1572,8302025743849005637833),(1573,454896551404675113),(1574,47834259308599),(1575,9224480049372071608498),(1576,990910679573217413),(1577,7268863942938726662278),(1578,3557007382),(1580,1130525566757953671),(1581,9076770979996205965462),(1583,34088551882783),(1584,8892344075504718635209),(1585,1139531116745236676),(1586,1966177),(1587,8117540287063193264261),(1588,463926291520200745),(1589,972894631594926228),(1590,8523251547150365376678),(1591,1139548159443738809),(1593,591805464962424588981524570308),(1594,463901001746030614),(1596,108309143937125),(1597,8523368657784919343254),(1600,88859848212345678522023942),(1603,56627600588807),(1605,959366236768223379),(1606,69822679785503),(1607,8449581680390569533588),(1608,9076798002144061571207),(1610,1080994217999245484),(1611,8191327264457945694343),(1612,9335137996364538290321),(1613,9335137996365948010660),(1614,9076770979996205637767),(1615,1139548159443837125),(1616,9335137999112780685444),(1617,4899127313),(1618,1139528917520589001),(1619,32989040254996),(1620,72846340893922941463986312),(1621,986407079945396372),(1622,8597029514596345782420),(1623,423386197889835030),(1624,51682885484599),(1625,8892393620597372362921),(1626,6789194545579405975685),(1627,76473782453540939986329746),(1629,2751627281),(1630,46731995881489),(1631,1139540463332106397),(1635,1130524467044843668),(1636,5704491030),(1637,8892393620598848618670),(1638,954875284611965093),(1640,139102919237789),(1641,139101979844796),(1642,995412079304810661),(1643,56630687899667),(1644,576945348160505239364827390100),(1645,495452590436966473),(1649,2064624),(1651,8892344075504718618825),(1654,463918595878494230),(1657,47832447107091),(1659,51682885427238),(1660,119860593524861),(1661,463922444504588329),(1662,16912449633),(1663,15033409632),(1664,16913268832),(1665,138553498525792),(1666,7121267464103569645718),(1669,999917878961578119),(1670,8523409190731656716435),(1672,954875284611965077),(1673,5838725128),(1674,1652857348336697348),(1678,8892402627796626940069),(1679,1008926177124515936),(1682,495452587550883862),(1684,999917878961954963),(1686,76473265962750964663812252),(1687,454892702778335252),(1688,8560118009301034123397),(1689,139104060407987),(1690,7822320307245963001928),(1691,954848888547090453),(1692,116558701961237),(1694,549710667369995835210221011076),(1696,864795044384989340),(1699,16913006705),(1701,66498890031625530464845957),(1702,8117526774614708363397),(1703,47832917008434),(1705,3726656680787848798228),(1706,55531914371117),(1708,1071983720276615337),(1709,1112492474403037348),(1711,463901001410486280),(1712,40135395975204),(1713,1035941177416278183),(1717,1008926177124515967),(1718,609136019573626447386241253544),(1719,46733808074805),(1720,454896551270432809),(1721,4685972946511357853718),(1722,454910297112125460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970206 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22dc4c787411125 0x314405c85b488d3 0xb942348531167e 0x1d24290818d02b6) (w 0x11940a185d70c76 0x24c431440b982ba 0x2e428c84650a36 0x118205cc5d70c76)) (q (w 0x166a0a1c13515de 0x232c35a415b831e 0x56c0388583159e 0x28aa0adc0b90e92) (w 0x1b4478815d866e 0x2fc0bb8137077a 0x93c4bf88b9028e 0x1d941ab876104de))) (q (q (w 0xd5c13783950312 0x35c3b287610b6a 0x225448785890a62 0x2e42eb8749131e) (w 0x232a0bbc07102b6 0x5dc50b86b500e2 0x31520bbc5d70e92 0x1df44cd43958212)) (q (w 0x4dc034865a88cb 0x250450b890d01ae 0x160c449897d0792 0x1d240ad81770b0e) (w 0x26a20adc0b90bae 0x64443141778efa 0x242c09b83c980d2 0x14863a48cb688d3)))) (q (q (q (w 0x166e05287b3049d 0x23b2382ca99026d 0x1c16382886d1976 0x113c2cd83890ec9) (w 0x2fc0a280c50b02 0x6240c78521001a 0x1cec24385d7093e 0x2e42c385350e92)) (q (w 0xe243b440c58c32 0x1d92243c6cf028b 0x19840e74521911a 0xe7a2cdc2310452) (w 0x27c14a86f717e2 0x28ac56b859b00ea 0xf441ed84af03ce 0x1ce43b287610712))) (q (q (w 0x1d242eb8a17093e 0x19860c88189018a 0xb842cd80750255 0x79c515832915ae) (w 0xe241e883db095e 0x166e50b87650ec2 0x23c4383c0d71975 0x1ece487889510e2)) (q (w 0x6242cd8191142e 0x1c43a485d7018a 0x198403887b28b37 0x1d242eb8a170b36) (w 0x25fa2cdc191018a 0x243c44a887105d2 0x1d2406285d7142e 0x1a44be40c58322))))) (q (q (q (q (w 0x1c4062466190de 0x1d242eb8c6f0b36 0x1b1c54b40c5831e 0xe7c0d2459b95fe) (w 0xf7a1cfc5e3022a 0x2bdc42947b389f6 0xc9c390873b016e 0x205416387990652)) (q (w 0xe1c0e180a507be 0x30d409d802f05b2 0xd22163c3330322 0x18cc4c7886d9a52) (w 0x280c0eb87450bc6 0x75e0388333058e 0x264c48680671555 0x2f3a44ec86f11de))) (q (q (w 0x22744ea8c451046 0x9141c481d103fa 0x1cec08f829f065a 0xb84006800903ae) (w 0x225406b8754913b 0x178c47dc18f1197 0x243c4c788f11346 0x6440eb8071113a)) (q (w 0x24c606b8c06913b 0x224a4b9c4390aed 0x261607f818f18aa 0x1cb41e887d70149) (w 0x266c0e8832d064e 0x69c4c282a7041a 0x264c486873b00ce 0x1c44c7886f11de)))) (q (q (q (w 0x2cfa4c2c19103ae 0x14bc2c1897701ee 0x23c446589a2932f 0x178c0c78997121e) (w 0x75c038889d130a 0x22456f83ea913b 0x25dc2538ca5091e 0x314297858313aa)) (q (w 0x35c0c78894894f 0x23c447d89a29197 0x129e2f184a7121e 0x23ee4c989310ea9) (w 0x1b455582770421 0x1f6c2024211834e 0x20fc3cd87ff0422 0x35c37e830d106e))) (q (q (w 0x266c153865a8423 0xb3432984b50422 0x2424697842d0e36 0x23ec5e080d7034e) (w 0x129c4778993121a 0xc1c0aa8751113a 0xaa108c07103ae 0x133c3b48b530712)) (q (w 0xae287840b0da6 0x161c0158c4917fd 0x1cac2cd846484ef 0x2dcc30e84390aee) (w 0x1cec062858704ee 0x35c09b4277933e 0x63c69b8136854f 0x9dc4be806d059b)))))) (q (q (q (q (q (w 0x75c4c7890d11de 0xa213bc21100e2 0xc5c30e89631a52 0x1cec297858312ee) (w 0x243c46581368053 0x21c2186c0c50052 0x23c418680670322 0x84413b80c50052)) (q (w 0x31520ebc07103ae 0x12bc515821181fe 0x63c44a833707a2 0x1eca13bc7f3121e) (w 0x1d9436a874b014a 0x1fcc0148277188a 0x75c19b8071018a 0xe7c0b940298bc6))) (q (q (w 0x9de038802903ae 0xe1c08a8cd303ed 0xf44669801083ef 0x47c694832b0c3a) (w 0x7dc0c7899705c2 0x9dc39d858313aa 0x75c19b80c50052 0x107416b84648053)) (q (w 0x267c0628cd317fe 0x1ec24e41f7866e 0x141c21c847b173e 0xb3213bc61d1a52) (w 0x1acc23242cd8cc2 0x161c13b8b730ed2 0x267c0c881f7059a 0x1b4c3b441f7921a)))) (q (q (q (w 0x4da166cbff16e6 0x34a442142d78cc2 0x161c13b8413173e 0x7dc166861d05ae) (w 0x243406b8191018a 0xbaa0fbc18f1126 0x12bc0f383290592 0x35c0fb836307a2)) (q (w 0x63c449873b121a 0x47c14f41f7866e 0x9de16c868b0692 0x263c39d818f03ee) (w 0x1c40eb83370052 0x1cec19b82768053 0x3241dc814a83af 0xb8429b811f0656))) (q (q (w 0x29bc3b441f78e76 0x15ec2be863307da 0x236a13bc5870afe 0x1acc351813704da) (w 0x15ec31b87690daa 0x9dc31a8d630c3a 0x29c419b873b018a 0x122c1194277831e)) (q (w 0x1acc005857f0d46 0x1d8c0db85e70daa 0x9dc3958a330a42 0xa7c19683d107aa) (w 0x1cec50889670656 0x63c0c481f714e2 0x12ba13bc0c5066e 0xb3619b83d11456))))) (q (q (q (q (w 0xb345f78afb0ec9 0x1cec13b872d0e66 0xb7c19087b284ef 0xd8427d42d7866e) (w 0x15c097430d87be 0xd8613682290643 0xc3405283d50646 0x63c0a483370ec6)) (q (w 0xb5c07f80c50312 0x6dc65a827285af 0x18dc3ac857707da 0x1672186c72b0c66) (w 0x1da2009c01318aa 0x294191830d06c2 0xb5c3a584fb07be 0x63c53883370e76))) (q (q (w 0xcdc0fb812701fe 0x9dc0628189031e 0x13bc276829485af 0x18dc2bb83ed0016) (w 0x2a186c5e70c66 0x15dc31d84e50982 0xe7e175886286c3 0xe7c03482eb1215)) (q (w 0x1bdc461812f825e 0x27c00582950d9a 0x4a1b0c3610c3a 0x29c41b0849d092e) (w 0xfe43ef4013861a 0x4c2c3812e86c3 0xb24398830d1a66 0x12bc44681e70652)))) (q (q (q (w 0xb5c1b183d107b6 0x7dc13b80ff024e 0x6440eb80fb14e2 0x14f4062818f0312) (w 0x4e19b873b0052 0x5da097c4ed0e1d 0x21c20ebc9ad0d66 0x225406c819114a2)) (q (w 0x4c0148003031e 0x179c5d28c2683ef 0x1640eb87690b6e 0x554062813700c2) (w 0x3640c88871060e 0x75e001818f112a 0x75c4d187bf02ed 0xc4d681f712fe))) (q (q (w 0xb320bbc0130052 0x225406c817714fa 0xa40018013031e 0x37c61a890e8027) (w 0x21c20bbc0030196 0x4c47881911976 0x5de014800302ee 0x75e30e858712e5)) (q (w 0x2e7c6948b8107dd 0x161c283843903ae 0x22620fbc61d0e76 0x29c42a4427796d6) (w 0xccc3a2886c85af 0x5dc00980290a7a 0xb5c6a98912861b 0x1b413b42d794e2))))))) (q (q (q (q (q (q (w 0x23d213bc2d71306 0x9dc44288ed16d2 0x4c014861d061a 0x9de2f585b702ee) (w 0x1ff4008834905ad 0x179c2f58277047a 0xa429e80c50b6e 0x1d5423442778026)) (q (w 0xa413b826714e2 0x6cc4c142d78026 0x9dc1338a7105ae 0x1e8a16bc0130052) (w 0xd8c3b485470d72 0x23d41fc830d9ade 0x29c416b88e311da 0x4c13b82670052))) (q (q (w 0x2d943464277831e 0x64438242d78c86 0x9dc163818f14e2 0x9de01480030026) (w 0x21aa015c5e70055 0x148c2a243499976 0x31240eb85b7073f 0xd2411e441d8b0e)) (q (w 0x29c40158349883a 0x4c00180c5058e 0xa413b81770e76 0x29c2015c18f0322) (w 0x218a163c0cb186a 0x107665d88750eaa 0x109421f834f11ed 0x11ec3958c9e869f)))) (q (q (q (w 0x1e7c3e4834f0c6a 0x16403080ff0202 0x218409b813100ae 0x107447488f5016a) (w 0xd242f3850f04ce 0x6440c7802b058e 0x4c06283070796 0x5dc13b85870e76)) (q (w 0x22410440138052 0x2c58785e907d6 0xa62c3800f0022 0xae09c800317fd) (w 0x166272800f089d 0x2802030c3b71271 0x2752062cb0f0efa 0x186405c417787d6))) (q (q (w 0x215464683d68173 0x62409442678026 0xb1e30f812884ef 0x4a42be872117dd) (w 0xd261c380130c3e 0x23ac1a482770af1 0x213c009858704ce 0x99e2c380b90112)) (q (w 0x4c213bc5e308c9 0x17ac13b834994e2 0x35bc4cf4277870e 0xe1c13b834f923a) (w 0x1a6c13bc76306c6 0x12041f984230cbe 0xede68580ff08f6 0x18742bf85e318b2))))) (q (q (q (q (w 0x99c2b2800f1892 0x99e2c380b90112 0x312430e83b70afd 0x14bc1f78565001e) (w 0x2e404482670e56 0x63c1a442678b0e 0x249c64688b6876f 0xd3c1db83d7921a)) (q (w 0xfcc6698363070e 0x4c07f804508f6 0x161c0c4850f194a 0x1c845bb434f8882) (w 0x4da20ec761076f 0x62400983d714e2 0x32941db8a17031e 0x1074262847b00ae))) (q (q (w 0x110428785870bce 0x2714538890887af 0xf5c48e899f1202 0x1b4c262847b00ea) (w 0xedc50b841d0d72 0x32942f38441069e 0x125c2c3818f0a1e 0x44005826784ce)) (q (w 0x4a21a7c5870172 0x4c13383d7800e 0x9da232c1890afe 0x75c34d865f0e42) (w 0x119400485370846 0x141c240847b07e6 0x161c21c8c490bc6 0x9de1a7857f01fe)))) (q (q (q (w 0x1196093811f07d5 0x4c2178c37105e1 0x48200bc135002e 0x155a0efc1df0862) (w 0xdbc0d044318bc2 0xdbe3998c6a8343 0x11a60e28b09154d 0x4d401d803d0cf1)) (q (w 0x1ccc2bb403d81ce 0xfbc2bb40e78e4e 0x1e0442744a787da 0x56e30d815a8983) (w 0x170a277c2df09f1 0x1a8a290c339094a 0x8bc16084fb119e 0x35d2117c3390452))) (q (q (w 0x243a2b2c9170e32 0xda43e6459b80e2 0x1b1c44345c3900a 0x18d63c088488bd3) (w 0x135e26b842908b9 0x151232dc6d30cd9 0x37c2b2468b8a52 0x1a8e40084048acb)) (q (w 0x1b560d68abd0d7d 0x1c642db8a2f0c9d 0x1c163ba884c8def 0x34606880dd0f3d) (w 0x1a24341828f0df1 0x1d160368b1081bb 0x32423d9c77d109d 0x186464847c98c3a)))))) (q (q (q (q (q (w 0x1cd42d980108f9b 0x19b23f9c643088a 0x14cc1ae4397872e 0x7b411447fd9916) (w 0x17c453486b866a 0x11140ce486d80ca 0x20ac2848d1c833b 0x147443f488d8b16)) (q (w 0x226602b80670906 0x914131826d1995 0x229e66c855a913b 0x234a461c0331685) (w 0x20ac38548cb881e 0x98e1368263113a 0x323a46dc6c90ccd 0x188c43448cb9196))) (q (q (w 0x474091884e91eb 0xa7c16f824e91f7 0x244e06b8a0c921f 0x1cb413182150659) (w 0x6943b185ed0bb6 0x277c05283bd0d66 0xb041b1837107be 0x1cec14f4215866e)) (q (w 0x245e1b882ee84c7 0x2dc39d80450251 0x15fc0eb847b11f6 0x17540448a010ba2) (w 0x17462c2852f140e 0x186460084311401 0x2e42218c52f0c3a 0x31944ef865918c6)))) (q (q (q (w 0x207420785850f0a 0x207401785d11376 0x17464cf885f081e 0x26ea498c3bb1191) (w 0xd445ae8a0f0bc6 0x24024b9c9530c16 0x263406581bd0366 0x329c49c497d8ba2)) (q (w 0x3dc4ef8d2906e2 0x10c42f285e3114a 0xdc62a8891d0196 0x1c84500810f18b5) (w 0x2bfc04b85ed0be2 0x26ec3c28c6513be 0x25e297855106e2 0x1e146328a0f13bd))) (q (q (w 0x342858d3c9307 0x311407b810f19c6 0x155c31d8665031e 0x260c4dd85830862) (w 0xbc2978973012e 0x15e42728d3c812f 0x58407b810f001a 0x25ce2c184310c76)) (q (w 0x1b1c1e6869d08e1 0xd443c28c6513be 0x202a4b9c9731376 0x1e1463289df0d3a) (w 0x15441b889bb06a2 0x25c13481c712e6 0x17444cf897d005e 0x9a65068938812f))))) (q (q (q (q (w 0x1e14632880b13bd 0x168c2758c0086e3 0x1cdc2978ba10afa 0x1a0c278857689d7) (w 0x1c24632480b8e6e 0x139c27889bb12e7 0x19942e888a70862 0x267c29780970ab6)) (q (w 0x277c58081c692fb 0xd443c2889d06e2 0x199401985d1114e 0x267c04b852f0ab6) (w 0x6f40368900930b 0x244c48e81351327 0x15640cf85e5114a 0x1c844c28c64932f))) (q (q (w 0x1974405897d0aee 0x119449c89971376 0x156c45380ff0066 0x14bc2e8898d012e) (w 0x1e144dd480b933e 0x119449c899712fb 0xcc2e8898d01fe 0x267c04b852f0ab6)) (q (w 0x13b42728972930b 0x277c2ed8c011016 0x24e44cb89bb130a 0xcc4c680ff08ca) (w 0x156c2ac88a70cca 0x267c2e880970a5e 0x1c4c27283b69017 0xe1c60088150ec6)))) (q (q (q (w 0xdc44ef81c70bb6 0xd443c28c65113a 0xdc601984eb0cca 0x13ae27684f10af1) (w 0x202c2e888a706e1 0x25c297855b0ab2 0x264c48e4371933e 0x109449c82f108be)) (q (w 0x15e445289df0e76 0x10c42f28b3f156e 0xfcc40583711376 0x267c297855b0ab2) (w 0xdc62e8898d012e 0xf32218c06d0b3d 0x31944c1876b08e2 0x1ddc45243cd86a2))) (q (q (w 0xd8c1c3838b123a 0xb0c6b0890088e3 0xf344ef459f852e 0x26ec332854f0f0a) (w 0xf364cf83710b06 0x160c4dd86c70f59 0x32ca2a7c99f06e2 0x1996318835109ee)) (q (w 0xfe02f803f0269 0x320450680cf07c1 0x212c42387cb007e 0x19e433a82810dda) (w 0x17ec5df8581084a 0x8040de891d0cca 0x16dc297819f12f2 0x2941a842818dfa)))))))) (q (q (q (q (q (q (q (w 0x7440ec893912aa 0x1b4398819f041a 0x12244e682811202 0x153c33387230c7a) (w 0x160c4dd83cd02a6 0x26344cf809706e2 0x153c244889d0ba2 0x160c4dd8c65079a)) (q (w 0x1eb2140c99f06e2 0x31921e6c8a50be2 0xf8621889010d3a 0x17c448086091149) (w 0x31944ef83730d3a 0x67c1f083510f0a 0x160c4dd85d1131a 0xa04331815306e2))) (q (q (w 0x319204bc097133e 0x25c4e643738d1e 0x160c4dd828106e6 0x240204bc99f06e2) (w 0x6fc49c891d18ea 0x3fc47d8125038a 0xdce07f88d88503 0xf862e8898d012e)) (q (w 0x254a2a7c11f1785 0x24e462f83a10316 0x2294034887f0a9e 0x6fc48e8c55026a) (w 0x23241f08901037a 0x3fc2e8898d0502 0x1d2c3d64281812e 0x213c2cb80c10e6a)))) (q (q (q (w 0x6e434981f10d12 0x160c4dd852f037e 0x25c2b78571133e 0xa044e6864306e2) (w 0x30446c89008183 0x17444c6809701fe 0x156c2c28346812f 0x6c0e68033005e)) (q (w 0x3fc480852f0ac2 0x6e60178aba8183 0x2b62140c3731319 0x2a1b8c737088a) (w 0xdce46185e10baa 0x3fc2978a9f18d5 0x10842ab43a18b06 0xe8450085b10baa))) (q (q (w 0x26ec2c1837106e6 0x21fa060c52f0182 0xfcc28143738322 0x14bc0cf8a9f0ab6) (w 0x3044e680ff138a 0x315445240c18b06 0x24743c289df0be2 0xe8606089bb01fe)) (q (w 0xa021f0c5610035 0xf841d088c30b0a 0xa0606089bb1202 0xa041d0c01b0399) (w 0x24042b080c11376 0xa0628189cc8183 0x25c48085610741 0xbc0198aba8743))))) (q (q (q (q (w 0x17c415388a48b2f 0x1b40a9878513be 0x24742cb8585131a 0xe84019802f07c2) (w 0xe864cf80971202 0x325a0dcc5830371 0x3b4500884f0c3a 0x155c2ad85e10baa)) (q (w 0x160c29781b9039a 0x165e5d082808373 0x281c2e8c1b31319 0x165c30e86190b16) (w 0x2714297819f0196 0xcc1f985831202 0x3041d089bb0372 0x162a2cbc99f012e))) (q (q (w 0x31ac3d385d50afe 0x6e401985970ab2 0x3041d089bb0b06 0x30604b899f0a5e) (w 0x110439380c9109d 0x168c2d485790af6 0xe8601987a68373 0x176c2cbc7ad1375)) (q (w 0x1b7c2a145a38baa 0x27140cf82808c13 0x120410980fc8ccb 0x17fc34c84e709e2) (w 0x168c044858b0cca 0x14bc1d084090ab2 0x1be21d0c03307e6 0xafc34b80ab0526)))) (q (q (q (w 0x7444a9868d0d12 0x18fc1bc8bc9139a 0x194c43f871b0c7a 0x232409a805700d2) (w 0x23ec2b8856f1272 0x15c61f980ff08ca 0x112c4ae80ad109d 0x160400b803f04fe)) (q (w 0x189c0848379178e 0x273439b89791192 0x8c4645833a807f 0x2ac3408175030a) (w 0x277434b859f0e1a 0x117c22e805709fe 0x5d6317887f084a 0x3720bdc17b0155))) (q (q (w 0x1a2210ec21d0586 0x8740bd82230426 0x15442781750b02 0x21fc4e68737007e) (w 0x18bc38d863d0c7e 0x14bc0cf83070ca6 0x26ec01983f30402 0x7bc6828350807f)) (q (w 0xfcc4e2819f0502 0x255419b83c680ab 0x213c170817592ce 0x160412282470896) (w 0x7bc0828627039e 0x24e439d828100aa 0x131c25e8571007e 0x2f3c4dd84950932)))))) (q (q (q (q (q (w 0x16142c1898d0842 0x2714297819f0742 0x5d201fc03307e6 0x91c489893903de) (w 0x24740e788a5048a 0x213c58d80eb0176 0x67c39b857d0896 0xfc2a980330a5e)) (q (w 0xfcc4e2819f0502 0x1564cf80970182 0x32ca05dc2811389 0x26ec25e8c650d2e) (w 0x2ec4118d0d0842 0x26ec427835107e6 0x15f45e7861f0896 0x2ec39b88231742))) (q (q (w 0xfcc297819f00aa 0x30401f85530066 0xfa02ac99f012e 0x267c02a80ff153e) (w 0x157a01fc0c1012e 0x4dc07f80cb0372 0x14242888a01026a 0x347202ac52f08f2)) (q (w 0x73a0bac245147a 0x10fc23581751712 0x9c03a884f00aa 0x156350852f00ae) (w 0x26ec5008c630f59 0x120c48384390a22 0xfc350805508fe 0x1564cf80970182)))) (q (q (q (w 0x338c4ea8c651375 0x267c01f805502eb 0x1a45ea813680ab 0x254c4dd819110fe) (w 0x263429787870f0a 0x1564cf803f00aa 0x5ee09881091191 0x32c48e888f0f52)) (q (w 0x1cec2a782148373 0x6e41778a0d1272 0x30401780cb033e 0x17c44528351133e) (w 0x27542ad85571376 0x5d4297805513be 0x254a02ac99f007e 0x112c60f417596ba))) (q (q (w 0x5fe632817f12ce 0x1a3412786f51401 0xb7c0a985ef0bba 0x315463688a50e62) (w 0xbc0db891d014a 0x3fc2b7854f0376 0x6e60f783370e76 0x6e461881b702fd)) (q (w 0x5fe19b85831376 0x32c06b83cd02a5 0xb2416c891d05da 0x1e242dd86c48373) (w 0x203c41f85fb0c62 0x10a43cf87970b02 0x19e4056842508ae 0xa7c0e8884f04a2))))) (q (q (q (q (w 0xf40dc832d1422 0x1cec297897913ae 0xfdc610863f066e 0x73e4e2819f07fa) (w 0x29416f8a2b049d 0x1cec0e781b7053e 0x11644ad41cf866e 0x2940dc81350652)) (q (w 0x73c07f854f036e 0x5fc4e680bb0c7e 0x16144c6819f066e 0x1cec4e285831376) (w 0x1542c189bb06a2 0x267c04b80c1007e 0x284c048884e812f 0x24740da81bb0672))) (q (q (w 0x229450080d70a1a 0x15742f885db0bda 0x15c03480cb10fe 0x11c416081350262) (w 0x244c48e417f833e 0x23240c087a9114a 0xd444ef817f0212 0x25c49c878518ca)) (q (w 0x16142c1898d1376 0xfc297819f00aa 0x213a01fc99f0182 0xca402aca1303da) (w 0x263204bc2d904b2 0x4d402b886d148a 0x2734192863f19c6 0x271405288bf012e)))) (q (q (q (w 0x8040de81b50376 0x3fc183807112f2 0x3345fb40978666 0x1b0409a813100da) (w 0x273405d8c2103b6 0x166445280ff033e 0x1c44ef80971202 0x271401f89ad133e)) (q (w 0x1fac2528b628183 0x5fe19982d912c2 0x2b5c58c80cb1831 0xb64060817f1192) (w 0xfc4d680970666 0x16244be40c1933e 0x1c44ef847502ff 0x5fc64741b7935a))) (q (q (w 0x213c02783290e4a 0x32c036898d036e 0x1fac4648b191a26 0x3040e181c5014a) (w 0xccc16c807113be 0xfc4d680971202 0x35c48b404f933e 0x22940c7897c812f)) (q (w 0x67c03889df012e 0x13c04bc9ad123a 0x28c09b404f807e 0x6444be40a39632) (w 0x744106806710fe 0x32c5fc83d1064e 0x277c0cf89010146 0x25c19989ad00e2))))))) (q (q (q (q (q (q (w 0xc9c25280548147 0x6d40dd80a51456 0x13c04b83330146 0x338a027c03f133e) (w 0xfc4d6807108de 0xb2422d82fe80ab 0xeec46481110622 0xfc4d680550736)) (q (w 0xce40da804f1272 0x15b427086ec80ab 0x12d45fb845919b6 0x273405d863f1842) (w 0x26643ca8af5108a 0x4d400b80cd00ae 0x4440cf89790262 0xfc4d68275138a))) (q (q (w 0x229419c8ce30dfa 0x6f402a84a5070a 0x26b4038804f1272 0x14cc5c44055807e) (w 0x63c48988a4812f 0x277c0cf87851376 0x26b402a891d00e2 0x1560278939007e)) (q (w 0x33c06d83670acd 0xc4c5068a530342 0x25e44eb891d0596 0x44403889df033e) (w 0x226409a40a39202 0x277c3c289bb0b12 0x1cc23e40bb80e2 0x103c05d40c18886)))) (q (q (q (w 0x14cc0bf8b888177 0x18c68a86ec81b7 0x82c1068d251816 0xb8c0ec842f19e6) (w 0x1474060417f8222 0x44434d80ba8183 0x29dc43f40bb935a 0x30634a80c10343)) (q (w 0x15ac0dbc4db100d 0x1b042c981b98ad2 0x194c32b888d0e32 0x72c06083f30812) (w 0x67c4eb8007006e 0x19c44e284551202 0x45c0dc40c18d2a 0x1c6c38c86c10b26))) (q (q (w 0x10243298657111a 0x11540cf83f3166a 0x213a0dcc6950ce2 0x1c44ef81c101b6) (w 0x614002856c81b7 0x11f424184250b12 0x29dc4d6887f0a3a 0x6e406d81cb004e)) (q (w 0x277c4eb86950182 0x2ec4e2811100e2 0x1648089ad0146 0x144e681db02fd) (w 0x67c4bc80bb138a 0xd1c37e89ad1202 0x338c4d689010222 0x1c4027893900aa))))) (q (q (q (q (w 0x1601f89ad133e 0x1fe43cd82d50f21 0x140ba404f880a 0x1601f89ad00e2) (w 0x82201fc61910d1 0x17742ac4055887e 0x14cc07685588147 0x30636886aa8177)) (q (w 0x36e24a849f0bed 0x22604484390015 0xcc20bfc06d16d5 0x19d40e88425145a) (w 0x2242be41b98cee 0x32945d68623039f 0x20820edc1250a5e 0x1c07b42138a2e))) (q (q (w 0x87621289fe842b 0x2ada111c59b168d 0x1bea128c73b024a 0x167212cc7090562) (w 0x19c04242819892 0x62443188ab053f 0x4c48188e30322 0x218c5388cba85ab)) (q (w 0x159a192c191031e 0x13bc1ef433b85a2 0x96612c8712868f 0x30121a8c2050ca5) (w 0xee45f543678a22 0x12bc40a43798e76 0x1cdc0ce43a18562 0xf1e3648488833b)))) (q (q (q (w 0x1e2448843cd9802 0x19402f879687ef 0x24c31c891087fb 0x10a63678d2c8843) (w 0x1222217c0931221 0x12bc3df44578d96 0x10845c7859c88b7 0x116c1b387131476)) (q (w 0x11c61018a9a88bb 0x166c48885870171 0x342c08e88ea88eb 0x1204278857f0326) (w 0x161c28c80890b3a 0x183223ec7090bce 0x166c3c6891103ae 0x1a6c43d872f0e46))) (q (q (w 0x2fc41d089050d8e 0x1a6c363887b0e52 0x11d42f5847c88ff 0x1e34210859b1222) (w 0xb0c374874b17e2 0xe84482847f0c22 0x11c4210c69b0d8e 0x11c422e890488e3)) (q (w 0x1086363869b0842 0x117621087891231 0x161c05c84350501 0x108448c83f70b36) (w 0x22ac08483488503 0x624481890d08e3 0x244400985e30bd6 0xa06482828108ba)))))) (q (q (q (q (q (w 0xa0434f82d51209 0xa06210891907ee 0xa0216ac4250ce9 0xa0621089190f16) (w 0x2434210c18908e1 0x166c0098903194a 0x1f742bf445d831e 0x117413b859d00ae)) (q (w 0x24142cd85870172 0x5c213bc3f70f16 0x11d404483f788ba 0x24742cd877f1222) (w 0xfde1fb891088bb 0x1a84471832502e1 0x31242f1890d13de 0x117414083f70b3a))) (q (q (w 0x9dc48c851908ea 0x24742cd89110b0e 0x1a3c0ce40938126 0x190c34981f0833b) (w 0x9de2258c7a83e3 0x1cec170811f0659 0x1d421e87e68503 0x24e0498b46864b)) (q (w 0x195a1fbcb3f168d 0xfdc0a8445d84ae 0xf240b843f78a5e 0x5441fb80cb026e) (w 0x852049c0931216 0x1adc2da4215801a 0x160c0a843c98aae 0x106c0a940938126)))) (q (q (q (w 0xfde14886f882a3 0x8a41a98265050d 0xa1e06b889484cb 0x276a00cc0190809) (w 0x1c45a74471905e 0x404083879688eb 0x1ce4221829888fb 0x169c41a85c888ff)) (q (w 0x70c2ae84c90dba 0x14cc0768ab30cce 0x213439c840f16ea 0x12f6321847f0f72) (w 0x1b2c5ca8b4f12a1 0x190c0e1866904de 0x14e452444db8d22 0x20d408c85c9049e))) (q (q (w 0x1a12277c7390dba 0x31c17f831b07ee 0x123227fc2d90e72 0x30c27f82f506a6) (w 0x1ce439a8537017a 0xc743d0448d85b2 0x1f4a28bc2d905fe 0x1be4342851705f2)) (q (w 0x1cac1ac835b06be 0x123639c824f091a 0xa4439a80c30661 0x92c0fa88df0e9e) (w 0x102c364866b091a 0x1ce427784950932 0x1ee442684bd05b2 0x136c348864308fe))))) (q (q (q (q (w 0x237c1488330891b 0x13fa25ec73903ea 0xd4c008844d1682 0x1ce44b4833109da) (w 0x1cac00682d90c86 0x30c05e85370a66 0xc6c17f44db8a72 0x4218dc2d906a6)) (q (w 0x107c1a9c6dd106a 0xbd43358669098a 0x1ce40638b2b06fe 0x1cac12380090c86) (w 0x14e406185370a66 0xc6c26d8684818f 0x190c39c80bd018e 0x445a0844c818f))) (q (q (w 0xcc42768aeb023e 0x1d3400689690d0a 0xb64063873506b6 0xbd612587390c86) (w 0x19ac33484c506a5 0x2dc59582f90b7e 0xd6c17a851701da 0xd743a583590e9a)) (q (w 0x1ce412380c70e6a 0x338a063c2d90c86 0x70c3fb86690d96 0x31c32181f5049e) (w 0x19a436583f685eb 0xcc4196824f05f2 0x31c16c80b7097a 0xbd4342896909da)))) (q (q (q (w 0xc0a17cc7390c86 0xc6e0e1866904de 0x338c40f87490021 0x47c061844d0e6a) (w 0xc6c12784b3097a 0x25a434284ed05f2 0x1ce400680c705ea 0x2c72061c2d90c86)) (q (w 0x31e0e287b90b7e 0x1a2406e81f90939 0x190c39c80c70c92 0x277a06ec0c305b2) (w 0x14ec59842f5854a 0x1b2c24f8303049e 0x1ee4334844d0b7e 0x26b217cc007038a))) (q (q (w 0x150433343538eea 0x12dc36388810eca 0x14422484bd0df2 0x11fc0fc89690d0a) (w 0x190c3fb82d90e72 0x210c001885286bb 0xc0a1aec0c306ba 0x2b5c2df84bd096e)) (q (w 0x190c1ae81c50f72 0xc58943f785b2 0xd4e1a989aa8893 0x213426dc775109d) (w 0x13fe001899e89df 0x13fc3bd87791289 0xfde1fb835305ea 0x70c248861301d1))))))))) (q (q (q (q (q (q (q (q (w 0x214c1f7884f1166 0x12940fc8b951086 0x37432481190d12 0xccc06380c30e72) (w 0x3761fb864305b2 0x235407f860313c1 0x31c4218853109e 0xefc19985cd1656)) (q (w 0x31e06182d90c86 0x37406387510549 0x3a427f89ac81d3 0x1bd4226896881d3) (w 0xc0c25b81f511be 0x1c0e287b90b7e 0xd7616c864306ba 0x37406380e905ea))) (q (q (w 0x1b741bf824e818f 0x16fc20c831b0606 0x1ee417c866b0cd2 0x237c0fc83ed038a) (w 0x190c39c86850d06 0xfaa06ec0c305b2 0x19ac01885bf08fe 0xb6432181c30636)) (q (w 0x1c0c31d40e98186 0x169424c841f0cce 0xd6c39a853b0b56 0x2bac198858d018e) (w 0x11fc0fc896900a2 0x30c16c86430e72 0xd7406184ef01ba 0x18ea17cc0e9049e)))) (q (q (q (w 0x1cd400585ab0b4a 0x1b741ac86ef0e06 0x106418180c70b1a 0x1ee433586690b7e) (w 0x1ce412782f9038a 0xd7406e82d90c86 0x1ee422640c781d2 0x12f44b4805107da)) (q (w 0x190c06381f50dea 0x31e06e80c305b2 0x14c460088db001d 0x144198835b0e6a) (w 0x93c16c8681089a 0x31c32181191836 0x1206ec6ef0e72 0xbe60fc81c50e0a))) (q (q (w 0xc6e3358aa707d5 0xc6c29e86c705f1 0x30c06e868903f2 0x199c39c80c70c86) (w 0x1a240fc831b09be 0x31c061864301ba 0x71418d40dd8e72 0x1a1434181f907da)) (q (w 0x1ce406380c30c86 0xd763d9885085f3 0x2baa1fbc31b038a 0x7e44b48051097a) (w 0x30c16c864307ee 0x235220fc2f9018e 0x123423c85890ef2 0xfb433386c70e06))))) (q (q (q (q (w 0x1ee42078b75000a 0xbe420f80dd08fe 0x30c32180c70a7a 0x1a0c382882a818f) (w 0xfb424b84a31102 0xc6c1fb81c50386 0x31c29787350186 0x37639c864305b2)) (q (w 0xa6639c844b0531 0x2c1bf86ef0db9 0x137c20c83030cd2 0xbe632183eb0062) (w 0x214441586c70e09 0x199c0e287b3092e 0x93c53c82f90cd6 0x1a2434181f501d2))) (q (q (w 0x37406182d90e72 0xbe632180c70532 0x7d4259875b0db9 0x29e429a824f0e6a) (w 0x16fc20c83030016 0xfb40e2866b0cd2 0x30c16c873901d2 0x10fc321829901ba)) (q (w 0x30e06382f9088a 0x12641ad86d30e9d 0xa04199860a818f 0x1a3c225867d07da) (w 0x1a3c67140dd8186 0x14d453340e98186 0x2c20c865a85f3 0x3740e280e905f2)))) (q (q (q (w 0x111416c86430e72 0xcb41df812a81bb 0x1ce41998c6d15d2 0x2dc54940e985b2) (w 0x3a4636832d014a 0x1ce43c589410666 0x374061867d05b2 0x2a4c052860a8257)) (q (w 0xc41cb431b85b2 0xfb40e280ef16c6 0x1cd418d80b701d2 0xcb4226849f17ce) (w 0xb643218c6d15d2 0x30c347867d0d22 0x250a018c0dd0e72 0xccc06e80030f16))) (q (q (w 0x26a2018c12b0062 0xc4077c99b0006 0xc6061868f01ba 0xcc4028811b07d9) (w 0xb640e281c30786 0x30c347847480a3 0x31b41de84a481bb 0xb6419980e91426)) (q (w 0x26a406e894e81d3 0x1a3c33e803101d2 0x4ae3c580dd8186 0x37409586b51a8d) (w 0xc4061867d01d2 0x169c264800a81bb 0x52a074c1511182 0x157433685ef00a2)))))) (q (q (q (q (q (w 0x1fcc2d98415018e 0x47c64587fd12aa 0x2c6c39a80e907da 0x37422584450a5e) (w 0x190c39c867d0062 0x13ca018c0c305b2 0x2c7c16b40518992 0x2a4c1bd84a5018f)) (q (w 0xb6439c833317f2 0x70c36b40dd8062 0x12940e18b9481d3 0x2d3c4a7412b814a) (w 0x2c7c09542d79a8e 0x1a3416c83330b9a 0xc4321873903f2 0xd7405b8c3083f3))) (q (q (w 0x4ec0fc81c50386 0x1a3c3058333186a 0x2c84095431b8186 0xd6e19987391656) (w 0xdec2528383018d 0xd6c05b835d16c6 0x1ce419980dd03f2 0xc4061868f05b2)) (q (w 0x1a3c18d82d68063 0x2c52018c0310186 0x300433340c3824e 0x155c2ee8214818f) (w 0x8f206ec5310ab6 0x115a0fcc5d50bc2 0x1b640a242d7881e 0x122466a85e8828b)))) (q (q (q (w 0x255c4ff431b8d8e 0x14a46ba435b9666 0x1eec3e0879101a2 0x151a068c05f00ca) (w 0x20243f082a30a4e 0xa340fd4397900a 0x3f427a8739009a 0x178c162404d8d06)) (q (w 0xb163498baa83f7 0x572128c61f04a1 0xe0c280415d877a 0x9562f082548787) (w 0x281a1fbc0f508d1 0x14d43e644198b12 0xd9e34d8366883f 0x4aa02ac58700a9))) (q (q (w 0x4c4fd412b877a 0x113639088808897 0x2a1222bc2450b41 0xf8c02744698e52) (w 0x6e639d81b8809f 0x5d2186c0df0619 0x1dd449b4175854a 0x29419b836a87c7)) (q (w 0xb0419b822a86d7 0xf1e20583c688eb 0x1c34342828510ed 0x12363ba89cc850b) (w 0xa2248ca3f0959 0x1540ce85b10816 0xa8a014c6fd0ce2 0x12f609b8135021a))))) (q (q (q (q (w 0x17c1c982a30499 0xca202fc4bd00ca 0x82a126c333014a 0x2d4457f420b981a) (w 0x3ac4b544bd8d8e 0x6f4543828489bf 0x190c39b8683038a 0xa163478489110e)) (q (w 0x44462681b70ad1 0x15dc287844e836f 0x1c8424a863b18b2 0x1904127444f8e56) (w 0x255227fca911456 0xb7c27f4501824e 0x2fdc1a844ff8656 0x1c7438c80b30626))) (q (q (w 0x1b402e8111036e 0xd4603888fe836f 0x145e23c84c313dd 0x319a1cbc397086d) (w 0xd345c544378bca 0x1e6c3c882d10166 0x7412d849b0f76 0x7631f85030fbe)) (q (w 0x2ce29885d5187d 0x277a1a6c76f13bd 0x26d4565856d0ee2 0x26ac08884250a73) (w 0x14e608885388a77 0x231a2a0cb1713b5 0x186c65889df075e 0x14642a045538bf6)))) (q (q (q (w 0x17542a9863a8a83 0x1504001899d0b12 0xda414187d48aa7 0x2dec0d18563062a) (w 0x23fc3298cfb03b2 0x15c23d89f107e6 0x228c09881351762 0x25d44e98ce70bca)) (q (w 0xc4ce85890222 0x14e40ef89c30c7e 0x80400e43698a82 0x11ec24083f30d4a) (w 0x4c409a8c5500ae 0x274c2f288a30ce2 0x26742c4811112ea 0x17142a081df0006))) (q (q (w 0x270c31f836913b6 0xc4ce85890c76 0x1af463c401d8a82 0x5c02b86ad08f6) (w 0x26742c489d3026a 0x44c2a085390006 0x17ec08885690a56 0x17221b4c9c3003a)) (q (w 0x11e4204849109e2 0x23fc1b489db0d42 0x154c00e85fb19f6 0xc4ce85890a82) (w 0x276c3d789de803b 0x11e434f869b11fe 0x7420780b30b96 0xc4ce85890a76))))))) (q (q (q (q (q (q (w 0x8aa00ec9ab0222 0xce40de88cf09f6 0x102602b813486d3 0x1fbc4ba80170f29) (w 0x1c7a248c3cb076a 0x1fbc2b588110ce6 0xc2424883b50a5a 0xc261e581dd0222)) (q (w 0x444657860313bd 0x17f430283088a5b 0x8fc57689c28613 0x1ab427e86310b6e) (w 0x4d400b80cb00de 0x14ac215898b0262 0x44c2b4856d0a46 0x26744ba89d30612))) (q (q (w 0x1dfc0ef81110006 0x2fdc0b686c480df 0x18fc3288503096a 0x20fc11481bd1386) (w 0x4d400b8bb100ae 0x60445189eb019a 0x231c529891b0672 0x8dc1d3834309f6)) (q (w 0x274c0e8806f0682 0x77c088800312ea 0xb44248406f91fe 0xc4c67986030c0a) (w 0x1bc692828319ee 0xc52037c1df0222 0x1bc296416d8222 0x8de67e89b880df)))) (q (q (q (w 0x8fe0c58c551145 0x11403b80b71099 0x1e9a03bc2290602 0xf7c17d81910b1e) (w 0x26743be89db053a 0x1dc0de81bb0006 0x277c39282bf064e 0x1de194873b1356)) (q (w 0xbd403b823f1235 0x2be203bc32701fe 0x1dfc4dc423f80f6 0x6fe0df8232857f) (w 0x283217acb490f31 0x8da17dca53186e 0x14c462743098052 0x93c2e482df0e9a))) (q (q (w 0x190c39c8119106a 0xafa16bc3c705ae 0x267400189ab0052 0x2f7216bc9df05ae) (w 0x1bbc02681d10bf6 0xafa026c79d0a12 0x44402685c90166 0x26ac001899d078e)) (q (w 0x277c16b89370612 0x2cc11b404d8c86 0xc4ce83c70b92 0x13421f843b1356) (w 0x2b8c5ca404d99c6 0x149c294829a85af 0x290a14dc5490a8a 0x11443542df85b2))))) (q (q (q (q (w 0x3a20aec15d109a 0xa8c5de40e9882a 0xc260f787c68547 0xd0609887c5026d) (w 0x9c613884cd0dbd 0x1f841fe84ab08c1 0xd0e3768845108e 0x2bc1a088010031)) (q (w 0x35b200cc37717ee 0xaf43b640af963e 0xd0603d8b7c857b 0x1cbc4698027148d) (w 0x2474009817086ef 0x1dfc48e8911168e 0x1c6424d4171923a 0x4dc6ba806501a2))) (q (q (w 0x1cec09284fe81a3 0x1ec0df43a7877e 0x6a40c78420837f 0x24340b88903085e) (w 0x2474111891d0126 0x4446b98cf68127 0x6a606c88a082e3 0xe1c1d08ae709f1)) (q (w 0x283c52742238582 0x97e12f89a0878f 0x1d8a0e9c1d30415 0x1294049420b8976) (w 0x10566638ace87fb 0x4240c78cc91129 0x4c49481891172 0x19c0f288f08843)))) (q (q (q (w 0x1bcc651813512fe 0x1da43a486cd0272 0xe540498387142e 0x644438818f112a) (w 0x24a40c488b90212 0x178c0d282b10026 0x5cc12f8421131e 0x5ce28c84b08273)) (q (w 0x245412fc13906a5 0x10861c38092872b 0x248416b80ed02b9 0x57646784fb146a) (w 0x74467b834d0629 0x1a74671434d8222 0xd36038834d06d2 0x12942908a130ba5))) (q (q (w 0x129404a442f8672 0x67c11482ab09f6 0x744dc806f0812 0x1c410085610222) (w 0x1064304406f8672 0x1a841608369032a 0x93439280770b32 0xf0c05283270d52)) (q (w 0x1de490833905b2 0x277c03b877d13b5 0x1c44e5806f126e 0xd340ae893680df) (w 0x231a03bc071037a 0x29419386a916ae 0xb6449083c313be 0x272c037898b0672)))))) (q (q (q (q (q (w 0x2f5c1a1409580e2 0x138c3b8852b0f2e 0x15b42b58cd709c2 0x4840ee89b51596) (w 0x25449b811103be 0x262c21580771386 0x25d44e989cb00de 0x109c4dc406f80e2)) (q (w 0x26e203bc191030a 0x277c3ab86030312 0xdaa04ac0710ac2 0x1482090c2d90786) (w 0x48449b8111153e 0x5c4ae415d80e2 0x15b467b81130086 0x444338820112ea))) (q (q (w 0x24dc0ae8275012a 0x277a021c0710242 0x7444e58d2502e2 0x10c03780710222) (w 0x79c0f6842e812b 0x10c0378095126e 0x295c238404380e2 0x19e433d87190dc6)) (q (w 0x2cc2e5847a80df 0x21f204ac2bf0b12 0x2c6446381851976 0x12945fc80cb11fe) (w 0x14ac6764121926e 0xe4c25a849317ee 0x30843078c870a06 0x5764ba89d31386)))) (q (q (q (w 0x15c036877f105d 0x14f43be813513b6 0xc040cf815d0c8e 0x4c406580cd01aa) (w 0x14f419389df01fe 0x166445182d90666 0x109404a4171926e 0x277c0ae864700de)) (q (w 0x1b4096898b166a 0xc040cf820d00ae 0x14f406580cd01aa 0x5c40e885991146) (w 0xccc16c8b291396 0x23fc1228937077a 0x61443e406f8242 0x67c1d988ff00ce))) (q (q (w 0x3b42e9409591fe 0x35404a830081ab 0x25619982d903e6 0x1bc04a8b19118d) (w 0xef459489cb02e2 0xb6419988ff0242 0x2b6c4dc406f926e 0x24cc180801b0066)) (q (w 0xb640938c0901aa 0x160c4dc40959356 0x4ac06a801b193a 0x25441e832d0472) (w 0x1bc4d5852f0e76 0x23fc49b833305b2 0x16140d9898a80df 0x27ac4d540958196))))) (q (q (q (q (w 0x262a04ac0cb012a 0x6c4dc88cd0862 0x129417e819f0386 0x4864d583c10776) (w 0x27ac0908b99118d 0x26ac29782771396 0x32c06a809513d6 0x4ae1e882fe8243)) (q (w 0x4ac0658a7d0241 0x6a090c8ff00de 0x23d44dc800f01d2 0x316c46383bb0c3e) (w 0x324409880ff0212 0x2562b080cb012a 0x6c4dc861f156d 0x129418281c301d3))) (q (q (w 0x4ae2b083c10776 0x2545e388c70246 0x353c4d540958736 0x26aa04ac39b012a) (w 0x3fc08888c70256 0x3541cd8311178e 0xb243988733012a 0x1bc47f81210e4e)) (q (w 0xc143478050812b 0x7141fb88c102a2 0x231c4d589cb01d2 0x2f1c07f811103b2) (w 0x2f2a028c311061e 0xfcc005845f0c3a 0xdbc2ac855b0baa 0x262c4dc806d0b06)))) (q (q (q (w 0x1c9c2b08b370036 0x10945f940e98e66 0x314c4c58a7b15c6 0x3542ad89f507e6) (w 0x4862ea800b0c6e 0x1b46518d13113d 0x48462885891316 0x178420b855c8243)) (q (w 0xf7a090c0d50242 0x163c03c803505e6 0x1ccc6358417011a 0xf7a046c2db055e) (w 0x278c09e412b855e 0x20c0ac834b155a 0x163c22a8079006a 0x10444c540798ab6))) (q (q (w 0x2024242807911b2 0xe4c10381b70f6e 0x33409a85930f2e 0xe1417989eb0bee) (w 0x16dc09583631866 0xb6c4ba89d30a7a 0x76408b8051002a 0x29dc43e82c90626)) (q (w 0x1c9c39887331372 0x157203cc9ab0222 0x23403c8c511806 0x272c0908a7710fa) (w 0x44418981d103b2 0xb244e180e91356 0x1cc439982dd109a 0x2f4203cc0d50e4e)))))))) (q (q (q (q (q (w 0xc4c12983a90206 0x7642188d5f13be 0x1a3c4c589cb00da 0x132413a84f30d36) (w 0x23041828d4d15c6 0x1e40e2841b07ee 0xb74426801500a2 0x1c9c16487310e66)) (q (w 0x14606a897513a6 0x18dc4dc83e10b1d 0x12fc2e585f680f3 0x23644c5408388f6) (w 0x31342128083011b 0x16942a589ab0222 0x62041c5230a5e 0x663298651096a))) (q (q (w 0x6438c863f0c01 0x4444f580cd026a 0x16142c489ab1372 0x20c2ad807908aa) (w 0x24cc01380331386 0x30cc4ba853d002a 0xc040cf82ff070a 0xc4a03cc0d500a2)) (q (w 0x7640b683b505a2 0x15a430086030c0a 0x132041c0630222 0x158c041404d8d22) (w 0x3a65d88cf70fea 0x77c17181350262 0x44402689cb03b2 0x162442f89b91356)))) (q (q (q (w 0x23fc4ba845504d6 0x2e346274117815a 0x48617f837b0e6e 0x4ae4d581110269) (w 0x1b421889cb0242 0x306429981171316 0x30cc1e58079109a 0x2b8c13a8301033e)) (q (w 0x1bc04a805105fe 0x300203cc0d511fe 0x231c0a0873716fe 0x4440848c8b1356) (w 0x10c44e5813501fe 0x15744c586630cba 0x24cc4268533022e 0x67c61983070796))) (q (q (w 0xbfc57182750602 0x23fc037809500a2 0x4aa08bc07901aa 0x45c60c803302a6) (w 0x1bc04a80510602 0x45e03c80d511fe 0x3345d887f50105 0x148c4d581110262)) (q (w 0x2cd44dc855d02a6 0x1b402e898b185a 0xc044ba83cb022e 0x2b8c13a8c331526) (w 0x1bc04a805105fe 0x14603c80d511fe 0x1e620f87c9001d 0x19c041c19110f9))))) (q (q (q (q (w 0x32c4688c18812b 0x21409889db00ae 0x233446381090f5e 0x272c39389df000e) (w 0x27f2042c8ff0e6e 0xc0406581310212 0x2144c58431033e 0xf2c39387371396)) (q (w 0x144315806f11fe 0x45e0658b98810b 0x1e430f8c6b118e 0x1bc2c180851922) (w 0x21611b852f00a2 0x3a2090c11111b1 0x4d40988283019a 0x764171816d1a4a))) (q (q (w 0x26e4090811112ea 0xc4c102801881d3 0x306430082c90e32 0x4c403180cb019a) (w 0x272c02689c3026a 0x26e4090898b01d2 0x6608888ff12ea 0x44447f80950269)) (q (w 0xdc04289ab0032 0xf2c0378051000e 0x63c11b40198a7a 0x6600c80379146) (w 0x1012028c29f10f9 0x27443298801090a 0x15b410287190726 0x33dc67d85690226)))) (q (q (q (w 0x18c02e806d0222 0x158442f801a80bb 0x136026808c80c7 0x77c4c5801d01d1) (w 0x18a00ec9ab071e 0x2364098898b0196 0x27f40c8805080c7 0xf2c2b0801b1372)) (q (w 0x21f403b805c80a3 0x25d4088813500ce 0x1444d5405d9386 0x23fa028c53d00ba) (w 0x18c4dc405d94ee 0x23fc02e887d0322 0x42467e89fc80bb 0x17603783cb00ba))) (w 0x74088804d1395 0xdc028805d1356 0x7647f806f0796 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,712789),(2,11073994836),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,139103321989303),(11,180229),(12,76170185817992933575819388),(13,1026920227353051177),(14,9298118385985264091260),(20,8892371100951109099721),(21,981902380739707084),(24,127008962437301),(30,56631627628551),(31,9076811514592278274198),(33,7859182269645496221783),(39,17613974854745491238302311272268480516),(42,8892371098751414640836),(44,8486484173537817460935),(47,1842018981738201143),(48,16107618358),(55,76170185817991283435601974),(56,2072663),(60,74357239914028594649202823),(65,1135030814108516368),(67,85770363379733),(68,981902929958609095),(72,4422080338314117699579800034803847),(73,1474612),(74,9298172429176966291465),(75,972894630655205523),(80,1008892084881104917),(81,8080646798916378140820),(82,106115691372716),(83,68010047270111171421732997),(87,609138741132487128346504085672),(88,307042983687532610109160570924),(89,1031448024424554697),(90,1013402279430389790),(92,1139534415481471191),(93,990910679572979859),(96,8892375591354986004653),(97,8523364137141049639047),(98,131956026753228),(99,71335183677961896652873934),(104,250089580302844542223215034388),(106,9298118379386046562428),(109,1135030266232430748),(110,8080646798915438805127),(112,454892702778236933),(115,999917878962077875),(119,131955758366832),(120,8449599696438547423365),(125,116560313417877),(126,1071984270166769830),(130,1040432131384615062),(135,810733704968315012),(138,9335137974922383892649),(139,9999671327),(140,8892375605650314944687),(151,8892393607403165769904),(156,139102583791702),(157,1139516820879220900),(159,9335165016312028504233),(161,74357129229057795260227592),(162,1139531665762689197),(167,544759510679549850211432243333),(170,7181353014),(171,7121289989799294664879),(173,1139534415481004116),(181,72846340893922941464002696),(183,103907406004244),(185,4888630234908171157741309091389609),(186,2064576),(187,76472860093849492270399620),(189,86869874761748),(191,46734143463453),(203,2150185501824502583400235148558340),(204,1139534415213011092),(205,1139543210634780829),(206,1085494519158989007),(208,79173293252630),(210,1139543211641413806),(212,1080949679992774677),(215,1139543212245352635),(216,10773348923201055662084),(217,4899282964),(220,534855083744675554286755438690),(223,70126147051758943091368069),(231,609132393755537921765214331030),(233,247725470450524196),(234,711654508736004117),(235,9076811512392852299977),(237,626472016786270549667090981023),(240,8892407130296810021038),(241,9335097462319832858797),(242,8892402623947866505385),(248,1040457422433755271),(251,8560302678328783478967),(252,8302030245798761267240),(253,1139532216055480416),(257,9335137994716411928752),(260,72846304040972138493558980),(261,76473782548159416604680385),(264,10133872669),(265,9335137996364336988305),(266,98966516703367),(268,139102516584605),(270,109408789782629),(271,6936791021115222950025),(272,1139514613868953628),(273,9335137974922451001521),(279,569512871483514114816647397512),(282,9335043399330276221076),(285,7121289989799294664863),(286,981897982156013608),(287,70125113957525223443341445),(288,15033958496),(289,311992928795602618697247981598),(292,4888516330822665503396764843049092),(294,74356059173770395689255078),(295,12483674284),(296,1013428127954034847),(298,1013431976244912329),(300,72846488539945770031890625),(303,14362878038),(304,16107962464),(305,64986884076261718724280470),(306,57733181584613656612864136),(307,76472860093842898354847876),(308,819724404971044884),(309,65289853477490068022427795),(312,138554371768461),(315,8523368657784918950023),(317,981897982156128310),(318,76473819184913246393303190),(320,968375087236694163),(322,4888650045273899197649841059971253),(323,963856087936049173),(332,8560329705974398378119),(333,32039928803546089866297350),(334,8892235968219517862033),(336,2068969203979667413389927084244996),(337,252565763055637102945328340998),(338,16913006719),(339,3557007368),(340,486444287844851717),(348,1787965339640979460),(350,132503634845841),(354,1040457422299537541),(355,68010305569553751114662022),(358,9334921799941246754966),(362,109408789782626),(363,7121267470701176324220),(367,7932928714644005372054),(371,105015575683230),(372,40135731421201),(376,68723168157725),(378,76169447907695389121503388),(379,702640715163312181),(380,9335160511064878801074),(381,262463237633904823839481896966),(388,70126220802706441380372616),(389,981897982156210240),(390,9335043348746096640053),(395,626466879183592093268825456820),(397,76473450461726246140805320),(399,9334917296341015314576),(400,9194094612),(402,69218862422775455957721223),(403,855785096552431766),(407,9335137994714801275044),(413,2150098842696874520912291057254404),(415,9335047902374241239068),(416,70125667467949770584432773),(418,22541464928263),(419,72844901930781155305906355),(420,98966516178966),(423,76472860093845647872565441),(424,92367298945064),(425,16913186902),(429,110621361578704934185582662),(430,131951194325124),(432,486445391383535689),(435,1085493418036633776),(440,8523409190731657134287),(441,123708011167760),(442,76473450452714097404715028),(443,4706086068968265568331064403099785),(444,7932969249239809179798),(448,626466576952128180762808254664),(454,8855477612800871088297),(457,1842008532686258180),(458,1753174),(459,17614339962881087095145292428554551302),(462,869294790083526686),(463,116004651442196),(464,1139543212245393585),(465,1013409976011898910),(467,596756317871695477612171567263),(469,414377898989232148),(475,1130522268155822230),(477,106115691282591),(482,4462669912998103529001676059066508),(483,76473450412164107768078504),(484,41542878107970445643222130851709100166),(486,72846304058987637320040653),(491,819742003734659205),(497,138550679953462),(499,32039670540121858879045636),(500,8302039255747332260033),(501,108311694327940),(502,109411205955716),(503,116008275722372),(504,124804368744580),(510,106115557081140),(512,56631425687559),(514,11953868503918762827780),(515,67706967156864590407270454),(516,1122326),(522,76472675617392213225611412),(524,1013427028241260745),(526,76473265944738765915865238),(527,9076811514592278274183),(528,139101174472756),(529,1026937276964839556),(532,626470505924130420812418490524),(534,238715522013962260),(536,463910897484898340),(537,12027664488512367419398),(538,9335097462319430082761),(539,8302007727800288780421),(548,14228103255),(549,1013416031312379934),(550,76473819441645366543835308),(551,621515421257923492424256774349),(552,626473528386311963368935227592),(553,1035945575865442438),(555,574473094121401951567706710185),(557,9335137994714801250478),(558,486444289657118765),(562,968382234062151812),(564,76473819441644814976229502),(567,8892199942722308972713),(569,864770298191806484),(570,72846340790326953747202212),(574,1787965338030366724),(575,8560329705973458854023),(579,1139543211641413805),(580,1085497268072390852),(581,1122324),(582,15436062822),(583,7969961829224622252167),(587,112709740839044),(590,113809252466820),(592,71335183677961894102401192),(593,120406322233476),(595,74357129233564148096352388),(598,76171219038349435975893196),(599,139101174472878),(601,74357830281905344559308966),(603,139100905971886),(606,9335137994714465665188),(608,80273342496833),(618,626472017708684324443113701564),(619,463924642991120452),(620,990910129817329812),(621,80273342496893),(622,9335178533707510620334),(623,990910679572783251),(629,1076479072627450006),(631,138548264091780),(636,132504104681649),(640,7932955736241568268423),(641,56631627382820),(642,76473450461721297264386205),(651,574473095154568256077478568134),(656,869294245563146388),(658,1139536614907035805),(671,9335043399330074755220),(673,8892393616748611764393),(679,968374535333118078),(690,454910296507981865),(691,2150098843603716459575852614696964),(700,999917878962077846),(703,1013428127551529110),(714,72846488530926476014780590),(715,16913268862),(732,14905527719491078291500),(734,463926292258414633),(736,12483657775),(737,809644825842789651313330585638),(740,1135026966690889852),(744,109959618830356),(748,8302030241949530955840),(756,1139543212379906212),(767,1040453574143418569),(771,72846340857877095437344806),(773,1966272),(778,1112516666678870180),(779,70126220906306276918108296),(784,1013426477343604766),(788,16107864148),(790,106109314777116),(794,864771401797632127),(800,1085493419445690537),(802,15436906723),(804,74356280539203979342659716),(805,3726688205987186515988),(810,1139543211641315502),(812,8892362086054467592393),(816,954873081829687305),(835,8412688192242479177875),(837,50583239294995),(849,15052921508301967499268),(853,8892393620597171101872),(855,819754093932625941),(856,454910296508039221),(857,76473450488728050480898217),(858,139102583783488),(861,1049465172316979241),(863,454892702778163205),(866,13429788193594314162220),(874,486444288650149893),(877,1080994217999302828),(879,1135037413527748780),(882,1085494517682479280),(883,702630816807034901),(884,132503634845865),(891,9334899233558557777988),(893,131407076245678),(895,9224241334949502181530),(899,29139809837073),(906,72846304000439192561197192),(926,67707889638215354966122592),(927,16913006656),(928,47832312832029),(929,69521499255630490960830505),(930,382846104058011670),(931,1008905279020638229),(935,138555311210682),(937,4990042273254063605149242020479144),(938,9335043348743948935188),(949,76473450466229845700911272),(967,9335043411976606220476),(968,1751936540138848260),(969,69822679662623),(970,1769950938648330244),(974,1085494517682479270),(975,1823994134176776196),(977,59380406575172),(978,139102986657980),(981,1031427681043259561),(983,4685981958108659130390),(984,2064481),(986,250089278182088114108220383238),(988,8560320698774204096645),(990,10810269458237556883522),(991,9335137994714801250492),(993,9335138000214372655293),(999,70124818818631641123307656),(1000,1783483730447679532),(1003,1139548160852983981),(1004,106112603897886),(1005,2751700997),(1006,1237000),(1007,59380540940356),(1009,4787215711312250152694669966196900),(1010,626470505924080875169202864224),(1012,55531914305541),(1014,76473450488747290592059524),(1016,15302656100),(1021,4888645092303709269723058216968328),(1023,3318085),(1025,1067478469435760787),(1030,76473450452700896352968724),(1033,626470506366942365417737789616),(1035,13422567496),(1036,9335065932723052347456),(1037,55528558764037),(1038,1031445275377049801),(1041,1040449725718405270),(1042,8043730788922128744582),(1043,1139548159376588957),(1044,9335137992516583399625),(1045,8892407130847169839230),(1046,8892371099301170454694),(1048,1139543212782207150),(1049,2029367050631890780169),(1050,9076883578784056991945),(1052,1085497268139057319),(1053,1139543211171750076),(1054,7932969250889076744342),(1060,864771401797632064),(1062,1134987379439861884),(1063,80273342496894),(1066,819735405523927094),(1067,9335137999113988718718),(1068,8560262142083443753095),(1071,1031442526463664276),(1076,9076798003793396162710),(1084,8892393620597372477615),(1089,125359158239381),(1096,1085487370991116421),(1110,1139543211641364661),(1112,76473450452711899523522708),(1125,4706086069875033720009534223843460),(1126,1013428127148531847),(1128,8892362091552025682056),(1129,70126147096801536703266948),(1130,1008886589873487968),(1131,9335137996365679403184),(1134,7084410015749225414812),(1136,824258248953725061),(1149,968361341193584766),(1155,72846340934460285912645768),(1156,486444288650321940),(1159,74356059178275094559817878),(1169,8892393615649570152624),(1176,869299742986715166),(1182,454900949786730537),(1190,139104060407869),(1194,7932955736241568268438),(1196,7932955736241568268311),(1201,9076811516241478590662),(1202,72846230253995843654844549),(1204,8560329705973257527462),(1206,828762948898160788),(1207,70126220757662196286144644),(1208,4990069520931544509144258372305071),(1211,1139534415213011077),(1213,572004985123282975),(1219,9076653868811761819798),(1235,1139540463197888669),(1247,56631426015279),(1258,1139534415213011140),(1266,46733271162933),(1267,463909248217432086),(1268,46732935602207),(1271,574473094970082798742581878982),(1272,72846082639502610793832584),(1273,7969952822025367224453),(1274,7969952822025367494789),(1276,139104798736604),(1278,1134975282261262366),(1280,119860593524862),(1282,8523368657784919367830),(1284,8191327264457543114887),(1285,7969952819276588228756),(1286,30240126828564),(1287,1139543212245614780),(1289,959370087072440467),(1290,8892199942722308997289),(1291,1139548159443738805),(1297,1139543211641512124),(1298,1139543210634739869),(1304,9335137999664684245200),(1305,63777626210742464689619076),(1307,9335065933273479381197),(1308,46733808001044),(1309,8892375592454497632431),(1310,131407076188334),(1312,9335137996364538290345),(1320,4899110929),(1322,1130507972356915350),(1324,1013429776953188485),(1325,34088551882790),(1326,486444291267928132),(1328,9224412492627606724791),(1329,454892702644117542),(1330,1026930674659663941),(1332,1076416942568824873),(1333,8412616123095850721344),(1334,756690505009790997),(1336,98966516178965),(1337,414377898519330836),(1339,2751643665),(1342,1237012),(1343,8412616117598292582454),(1344,846777897297813668),(1345,1237141),(1348,46732935602212),(1349,454914145604149268),(1350,1139543212245672124),(1353,828761849185280148),(1354,46732801359908),(1358,463904850170945567),(1359,1220630),(1361,100066162040855),(1362,30240126844950),(1369,9224480046622218576019),(1370,8523260544995784310824),(1371,9076811516241478590614),(1373,972895731307806868),(1376,1085498367650930864),(1377,65894058146376852752597022),(1378,40135395975206),(1379,1026918033095172228),(1382,819740899793092629),(1383,1139548158973976733),(1384,124809201172684),(1385,4665518777507808689520197888180360),(1386,105565935476894),(1387,117658348609669),(1390,9076811514592278274246),(1391,972895730301067411),(1392,109960826789897),(1394,68916151280401209981665300),(1400,139103456428220),(1401,76471494895158853034983492),(1406,846777897163235461),(1407,1139548160853319868),(1410,138552693219412),(1411,12214837302),(1413,8892402626148500578480),(1414,8302021240249378193558),(1415,1080983771162443888),(1419,2064497),(1421,959376134184804486),(1424,9076626847213997645974),(1426,138551351042112),(1428,8523251547150365376687),(1431,1139540462392582301),(1435,968391031363379333),(1439,9335065929974743187604),(1442,70126147164368727669645445),(1444,1135011022027219100),(1446,1966145),(1450,9076653868810755031091),(1452,1013430876867518665),(1453,16912449601),(1454,2064449),(1455,8892344075504718643407),(1457,846777897163571333),(1460,454914145604149277),(1461,5704491016),(1462,56826302738913760392159300),(1466,1040457422299799716),(1469,495452590638030889),(1472,8560262142083443769477),(1473,7932901679850289528979),(1477,4161200147),(1478,138555311235258),(1481,544758907139085341219582263428),(1482,869298094457921700),(1483,6198817656678209740809),(1484,3691241492),(1485,586853704731351957705168593062),(1486,1220616),(1489,626470506219260305545947963561),(1491,69521647352037471857410101),(1492,463924642386993193),(1494,9076798001594171465878),(1497,963857187447693335),(1499,454910296977907753),(1501,76473671809121789301661864),(1506,586853704731496090487578239174),(1511,1067478469435760772),(1513,14905446626656480772125),(1516,1026935627428962436),(1517,7084396500551491420308),(1519,864776896066879509),(1522,307042983687519092713074475045),(1524,11274821672),(1526,277330607695589446404865884176),(1528,1139548160853319900),(1531,25390246441303524251942918),(1533,138549740429352),(1534,454910296508121096),(1535,981901280825409620),(1536,1031444175731146949),(1543,11275083816),(1544,130298906689604),(1545,4990042280206309504225034221305990),(1548,68915560935102388437680260),(1552,59380540940324),(1553,106111328043024),(1557,9076770979996407218326),(1562,1139516820879220884),(1566,454917444139032612),(1568,1035925232349929606),(1569,569509848836932696514374058118),(1570,1139540463198052540),(1571,8892393620598513279152),(1573,454896551404675113),(1575,9224480049372071608498),(1576,990910679573217413),(1577,7268863942938726662278),(1578,3557007382),(1580,1130525566757953671),(1581,9076770979996205965462),(1584,8892344075504718635209),(1585,1139531116745236676),(1586,1966177),(1587,8117540287063193264261),(1588,463926291520200745),(1593,591805464962424588981524570308),(1594,463901001746030614),(1603,56627600588807),(1606,69822679785503),(1607,8449581680390569533588),(1608,9076798002144061571207),(1610,1080994217999245484),(1612,9335137996364538290321),(1613,9335137996365948010660),(1614,9076770979996205637767),(1616,9335137999112780685444),(1617,4899127313),(1618,1139528917520589001),(1619,32989040254996),(1620,72846340893922941463986312),(1621,986407079945396372),(1622,8597029514596345782420),(1629,2751627281),(1630,46731995881489),(1631,1139540463332106397),(1636,5704491030),(1638,954875284611965093),(1640,139102919237789),(1641,139101979844796),(1649,2064624),(1651,8892344075504718618825),(1660,119860593524861),(1662,16912449633),(1663,15033409632),(1664,16913268832),(1665,138553498525792),(1669,999917878961578119),(1672,954875284611965077),(1673,5838725128),(1679,1008926177124515936),(1682,495452587550883862),(1684,999917878961954963),(1686,76473265962750964663812252),(1687,454892702778335252),(1688,8560118009301034123397),(1689,139104060407987),(1690,7822320307245963001928),(1691,954848888547090453),(1692,116558701961237),(1694,549710667369995835210221011076),(1696,864795044384989340),(1701,66498890031625530464845957),(1702,8117526774614708363397),(1706,55531914371117),(1708,1071983720276615337),(1709,1112492474403037348),(1712,40135395975204),(1713,1035941177416278183),(1717,1008926177124515967),(1718,609136019573626447386241253544),(1719,46733808074805),(1720,454896551270432809),(1722,454910297112125460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1970206 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25bc170811f0661 0xde349873903e2 0x190c12286410719 0x1461e6830a809b) (w 0x144298874d14c1 0x134321838d049e 0x250c03882a4809b 0x13b40268291006e)) (q (w 0xde4a982c51ab2 0x2122026c2d30675 0x2672028c0bb18a2 0x7fa02ec9ab0006) (w 0x78438540638516 0x11dc3fd40778e26 0x216160871300ee 0x178c6528b59161d))) (q (q (w 0x338c03889a90172 0x161c2c480ee811b 0x3a621e8478819b 0x2344cd81a90261) (w 0x63c0c488c50212 0x2364c480cd1312 0x234066cc65136d 0x3be6298aba811b)) (q (w 0x76a089c2b507bd 0x4c67141218b0a 0x4b619980928257 0x11ea095c12b1269) (w 0x332029c053008e 0x1b7a046c08d0256 0x311c0df8341047e 0x4c19b82c10d42)))) (q (q (q (w 0xbd448740cd8a32 0x29439d883d064e 0xe641aa8d6c8257 0xd1c3a9413d9692) (w 0x29e20480a68283 0x187430c85730016 0x63c09580ff0b0e 0x132436f412b8026)) (q (w 0x2bc16c813c82a3 0xf6c623870f0d2a 0x2e02057c5190026 0x1c420a9c695087e) (w 0x56628c81f70df6 0x18745ac89630bf1 0x28f424a849f02bb 0x187427a416d8df6))) (q (q (w 0x2a7c01a41718872 0x2b7407f846708da 0x9b40b8800b007e 0x5b438786d104e2) (w 0x2941de809d02b2 0x1c0a0819107aa 0x4c0c781890e76 0x161c066851902a6)) (q (w 0x9bc0b6870e836f 0x4c05283bd079e 0x5b20dfc73b0a32 0x4c38780af048a) (w 0x3182057c73b0a32 0x4c13781510256 0x6fc1ed80ae8257 0x944b640af831e))))) (q (q (q (q (w 0x4ac09e81c512ca 0x4c0a080af04de 0x14640a9818f0e76 0x6da057c587019a) (w 0x6fc27c81590d36 0x63c05783b9077a 0x2be28c858702a6 0x14d401f83190e69)) (q (w 0x64404e81710016 0x5442648247171a 0x62439d80070026 0x15cc053409d8b0e) (w 0x1b44127837901fe 0x31845ac86190016 0x7f40578701013a 0x1a6c32280cd000e))) (q (q (w 0x27628c858702a6 0x274387818f02d9 0x54c39d801302b2 0x15e204ec5190b0e) (w 0xd402b846d0fba 0x132c0e480fb188e 0xd9c20682550992 0xd2444940a78b0e)) (q (w 0x175407f809318aa 0x18cc053800b007e 0x161c0c780cd0e76 0x273410e89c4814f) (w 0x1b84011877515a6 0xd9c206870f099e 0x8e28c858702a6 0x24044e280d71211)))) (q (q (q (w 0x1ae43ba80fb914a 0x21f2011c3670046 0x8c47f88a30e0e 0x29c63086190016) (w 0x6441228093019a 0x4c04e8587031e 0x572011c0af0666 0x27624a849f0872)) (q (w 0x27405783dd0045 0x8e009873b031e 0x2760498a711a6d 0x302033c06710dd) (w 0x11241ca40a78576 0x4ae00980af80ba 0xfa412a413d8046 0x125424c813d02a3))) (q (q (w 0x1a54483413d8046 0x352c2af8453004a 0x1c28c800b0baa 0x8220acc4110b12) (w 0xf74621415d8876 0x1dd4463416d87aa 0x4c408580fb036f 0x32c07a809306a6)) (q (w 0x9c436f826d006a 0x1c3c585846d0d72 0x62456b816d0e22 0x10dc003851909da) (w 0x5640ae80cd0026 0x232201ac5890822 0xe5402b8d13036e 0xd423d81890026)))))) (q (q (q (q (q (w 0xd628c85890822 0x4aa066c0df14e5 0x234011813d006a 0xd667c85c88047) (w 0x1dd4452413d8026 0x4c45cb813682b3 0xccc16c8c1882bb 0x42c53b888482db)) (q (w 0x24c06b862d10b6 0x1a6c0ae80cb02da 0x114193410b8d42 0x29446881b7808e) (w 0x9ac549816d093a 0x5b62c4833305b2 0x5b404980d702b9 0x5b4065815c82db))) (q (q (w 0x63c0c4819102b2 0xb8419180c882b3 0x12745cd814b07be 0x1d4290824704de) (w 0x153424088830dbe 0x31cc2768ce7081e 0x150c51d86e509e2 0x56419b82c103ca)) (q (w 0x1464009862b0216 0x62409e8589031e 0x1d0404940c98322 0x63c4518043027b) (w 0x52c037813c8297 0xf2c06489fd1146 0x63c009862b060e 0x7bc23a406f8256)))) (q (q (q (w 0x1b7c122826d0df6 0xb0435081e50a86 0x2e545c940c98026 0x4f6240807f001a) (w 0x110c33f8ab30945 0x1b7c136826f027a 0x339c2d68531031e 0x32400984ad0e72)) (q (w 0x17540c8849f0166 0x13e2064c5190b12 0x32462383db0dfe 0x175467385af0b5a) (w 0x96412286de8193 0x4c25680c90df6 0x42c059849f0a32 0x18ac03781890322))) (q (q (w 0x2341ca812b031e 0xfb423c406f8046 0x326093811f08ca 0x47c56f803f0111) (w 0x3a085c73b0b0e 0x161c093841f0afe 0x42c277413d8e76 0x8c037813d0026)) (q (w 0x13141ee870e80df 0xcac0f980530df6 0x1cec24a851912aa 0x161c2478733024e) (w 0x13e4368859480a7 0x4f61dc80a5077a 0x14e24a851900a6 0x1cd209ec4950279))))) (q (q (q (q (w 0x92c1b3874f0c8a 0x126400981fd1882 0x146429b813d12aa 0x14c24b82e1023e) (w 0xcac19b873b0ce2 0x125c170811f027a 0x1cec28c867100a6 0x52e24689ca80a7)) (q (w 0x52a0acc0130d2a 0x11c4aa415d8026 0x1c5456f873307d6 0x57421f8a0500aa) (w 0x14640ac80a7014a 0x47c24b41598b0e 0x14e0298159024e 0x126402981510255))) (q (q (w 0x234011806f092a 0x262c3ba898c8047 0x1be011801300a7 0x4ae03788171301) (w 0xf1a0a8c4dd0125 0x5661998115070e 0xd7c2ae88030789 0x5760b3872b0b66)) (q (w 0x620b3c3371429 0x664d5805d0086 0x10e037877f1a05 0x10e021806f0b2d) (w 0x144406086950279 0x1cc24e86fa80bb 0x1c3c64c847b0d2a 0x15440ca86490a3a)))) (q (q (q (w 0x1b3c02e8d2d1426 0x58c4418bbb0396 0x1efc1ef81570476 0x30d4111815916c6) (w 0x10c08a83870276 0x234049833305b2 0xcb2021c12b00de 0x156c0fe858515ae)) (q (w 0x7340178033000e 0x1ce0458194805f 0x7f424e828104bd 0x306093825e8117) (w 0x22c0608bad04bd 0x147438786fb09e2 0xbc1398073011e 0x1741de83bf0d2a))) (q (q (w 0x1c841dc84f9014a 0x652017c72d0e56 0xefc01787130a3a 0xee427c83bd08b6) (w 0x1da42f880710ec6 0xbe1e980a50d9e 0x21ca039c1a11201 0x1cc3bf88f314ee)) (q (w 0x1b940fe832d01fe 0x9cc0e680070016 0x34b41e9818b02ca 0x1c843968749005e) (w 0x1741de845b0ec6 0x1b3c3b483b909f2 0x1d1c539402f814a 0x1c409c405d85ca))))))) (q (q (q (q (q (q (w 0xb94037802e80e7 0xbe046812b0086 0x11ac4b48cbf0329 0x1dc28e830903de) (w 0xbc19b86a11746 0x1bc05284f90d9e 0xefc1dc808d0256 0xbe1de84af077a)) (q (w 0x1c3a03bc0250939 0x13c43a5875909f2 0x10e418c85770e6a 0x6940fd850918b6) (w 0x22e39d852f0b0a 0x1d1c02e85b70ea9 0x26bc0d3808b1322 0x5043bf82e511e6))) (q (q (w 0x59c3df86450e76 0x1bc0958043005e 0x1ffc2dc408b811a 0x3343da84051aaa) (w 0xf43f487690b6e 0x18fc61086b9096a 0x27144e68c69034e 0x10c3a8808b1202)) (q (w 0x4ac3df802f02ce 0x1c44d0408b811a 0x22e0458072811f 0x332060c73b0241) (w 0x21d40d387550b6e 0x23ca08ac0df1976 0x57c2fa4121981e 0x522093c6cd0b52)))) (q (q (q (w 0x208c2f880c1017e 0x49c3b140bf8b52 0x1bfc0d28073017e 0x2fc3eb824e817f) (w 0x29c6b58468817f 0x1ca43a4844d106a 0x22c34a8739017e 0x22e046812b00de)) (q (w 0x5e4025851d013d 0x1cc414a87110662 0x46437881f50dca 0x2e9a04fc6950e72) (w 0x10c03780fb0efe 0x33425a804e814f 0xf43ed842d05da 0x18fc0d38c6901ae))) (q (q (w 0x24044e289cd114a 0x2642027c1550efe 0x7ec02ec1a700ba 0x1bcc02788f3135e) (w 0x1c405386b90e1e 0x1bc183851d0316 0xac404f82750086 0x23401781670256)) (q (w 0x1744d7404f8b6e 0x4544cf405d91e6 0x17c402e877f1202 0x19a053c5b7032a) (w 0x17409b8c0f022a 0x29c0c080c1013a 0x1bc2db804f00e6 0x59c045804305ca))))) (q (q (q (q (w 0x23409587bf005e 0x10c3bf80fa809f 0x4ac3df802f02ce 0x23402787690d72) (w 0x10c0b3806f174e 0xbc04582b1013e 0x1da435c812b0f7e 0x303a02ec08d009e)) (q (w 0x1362033cc21034e 0x4543aa89950196 0x23ca033c06711ee 0x1cc3f880670e86) (w 0x1da435c805d0316 0x22c158809f009e 0x4ac03781670f7e 0x13e017808d0086))) (q (q (w 0x226c25a8c8717ed 0xb3c06f80d70ca2 0x35c449e82ef0e36 0x1fa40cb405d834e) (w 0x221431f80d7007a 0x17447c88e911ee 0x9d41c583630fe2 0x10fc039403d895e)) (q (w 0x1a5437881f501fa 0x4ac03784af007a 0xf6021808d009e 0x67c172809d05dd) (w 0x104c005832f0bb6 0x1cc280811f07e2 0x20e439187310662 0xd9c51d876b0942)))) (q (q (q (w 0x4ac01e869b0d8e 0xd8c017804305ca 0x12bc158838b0712 0xaa01ec08d009e) (w 0x22c41d3811b0946 0xd9c0428195021e 0xa7469880750d8e 0x1f3c51d8457013e)) (q (w 0xcdc35082cd03ce 0x12bc1be82b1007a 0x4ac037804f0716 0xbc046804305ca) (w 0x1abc53f85468057 0xbe4968a7f0f46 0x251c4a08565127d 0x13e1de8b28807b))) (q (q (w 0x281202ec72f08fd 0x9bc36f40678192 0xb740768302810b 0xc4402683148117) (w 0x24a026c3070002 0x14c4051409d81de 0x313c1798766813f 0x28e3a485db0a62)) (q (w 0x1512053ca591701 0x2fe2db85d917be 0x32628785070615 0x250a077c1111765) (w 0x209207dc9410006 0x17cc28240fd801e 0x4663308134822b 0x24a08dc6190479)))))) (q (q (q (q (q (w 0x424651411f96c6 0x23c43ba8350824f 0x29b4098412b9202 0x24044148bfa8273) (w 0x2394084813911de 0x22a437e84550046 0x339a09ec18f0312 0x23bc0fc813d0236)) (q (w 0x23940c781090272 0x22a437e84550046 0x2fea011c12b0312 0x240409c88ef0bc6) (w 0x63c2bf80ff16b2 0x2a52011c12b0046 0x37c38d87190c96 0x3ce07980928237))) (q (q (w 0x2182095c513146d 0x23b40c880b5024e 0x23f4009802311ca 0x24043ba877d11fe) (w 0x8e0908be911ce 0x24a05ac2dd0125 0x6d404941218382 0x4f617e80928273)) (q (w 0x24a0acc3010125 0xe0c049415f85fe 0x59e181809282cb 0x3da0b6c3050125) (w 0x3b404940f785ca 0x3d607a809281db 0x24a0cac3390125 0x87c04941978376)))) (q (q (q (w 0x6ee19a8092836b 0x24a0dfc2d90125 0xdfc04941c185b6 0x6f60de8092838b) (w 0x71a0e1c1c30125 0xe4404941c785ca 0x73654080928393 0x24a0edcafd0125)) (q (w 0x12dc04941dd95e6 0x786590809283bf 0x24a0f2c8e10125 0x20f404941ed96da) (w 0x4ee09d809283e3 0x24a0abc1570125 0x1a1c04941f397b6 0x7de135809283eb))) (q (q (w 0x24a0fcc9f50125 0x6c04941ff8a7e 0x81650b80928037 0x24a104c2e511a5) (w 0x3344049421d966e 0x86610c8092843f 0x24a11bcb1b0125 0xb9469a42399a9a)) (q (w 0x8f66ad80928477 0x24a11fc2e51a81 0x9f4049424b930e 0x956203809284a7) (w 0x24a12cc2e514e1 0xb941244105820a 0x9ae3d580928493 0x24a11ac2350125))))) (q (q (q (q (w 0x4fc049426f8f72 0x9c63f18092827f 0x24a139c2e511b9 0x32b4049427d88de) (w 0xa0e17283168503 0x24a145c8ad0125 0x8bc04942958caa 0x43e172810e845f)) (q (w 0x24a05dc0bb0125 0x25c049429d9832 0xa7e5098092812f 0x85206ec2e501b9) (w 0xc4049421585ca 0x93612680928063 0x24a142c2850125 0xb5c04942ab85be))) (q (q (w 0xac61728376855f 0x24a028c0510125 0x22c04940198032 0x35606a80928117) (w 0x24a111c2230125 0xb9446542b5878e 0x7600e80928577 0x24a017c2e5005d)) (q (w 0x28e435f40938146 0x4341a240a38806 0xb1635c8360857f 0x2c56142cd8ec6) (w 0x161c30b42d1801e 0xb5e652873e85a7 0xb6622a877d00dd 0x277c22a878300dd)))) (q (q (q (w 0xb5a16cc2d90026 0xb640858ca516ba 0xb5c6528b5a85b7 0xb6416b878705b2) (w 0x18ec28d819285af 0x94421b800b0c32 0x14bc39d81d70b0e 0x213216bc2d705b2)) (q (w 0xb5c427877502ee 0xb6c2c3852f091e 0xb5e583893682ef 0x4216cc52f0831) (w 0x3dc2bf85790792 0x161c3908c51021e 0xd7216dc2d90a5e 0xfc0e742dd99ce))) (q (q (w 0xfe2c380790252 0x161c2bf8b0d001d 0x1d9c67141cf8882 0x51c1238357192a) (w 0x16d45ac80c4828f 0x73c2ba8ce7028e 0x1c84628855707d6 0x20742978587007e)) (q (w 0x21a20a3c2d902ee 0x15fc008861905b6 0x161c00680bb016e 0x314416e424785b2) (w 0x187c466852f0b0e 0x182a0a3c247028e 0x15d46738147031e 0x18d20e7c2d9039e)))))))) (q (q (q (q (q (q (q (w 0x319c0e7884f031e 0x73e0a380eb0b0e 0x3ac0e78183007d 0xb640bb852f028e) (w 0xfe29785870ab2 0x3ae3ba82f11149 0x3ac4638c8d13bd 0x10cc5d4414785ae)) (q (w 0x73e160854282ef 0x1f40da80850326 0x4740a380e713e2 0x161c2f280890c3a) (w 0x442bf80b710be 0x178c2f0810b0baa 0x1dd4002407d807e 0xcf400e83d90116))) (q (q (w 0x51c29e807d03ee 0x161c2f2810b023a 0x17842ea80110afe 0xa7203ec03f0bc6) (w 0x338a042c3d9039e 0x1f601f85e300fa 0x155423d8d0b00ed 0x236046894e80ef)) (q (w 0x42e01f85e319c5 0xdc401f85e30295 0xa920a3c52f0b0e 0x1dd447f8c75003a) (w 0x21419e401d87c6 0x240463a829d02ce 0x14f400e8939000a 0x27c424081710e02)))) (q (q (q (w 0x1c022804b00ee 0x1f401f85e30252 0x3fc08586590a32 0x161c21c861d0afe) (w 0x14bc0eb873b0e4e 0x27cc24e401d828e 0x233421c852f00ee 0x1f401f8587003a)) (q (w 0xd430e810b0a32 0xfc2f185d50bc2 0x1cb46888166803b 0x2bfc3df84bd0986) (w 0x275201ac421141e 0x7462289771942 0x26043f289b8807f 0x94449b404b928a))) (q (q (w 0x26744dc88c71356 0x22bc12886b480ef 0x1f61d180131282 0x61444b82e910e5) (w 0x3044c08181010b 0x2644495812503e2 0x1f44d089451176 0x112c4dc407780ee)) (q (w 0x1dc038893712a2 0x1f6009839c80ef 0x1ac060c18510e5 0x1df4015406b841e) (w 0x22ec49588f300d6 0x44c487406b80fa 0x12bc39d8125066e 0x1f44d088bb1256))))) (q (q (q (q (w 0x1dc4fe800300d6 0x61c12c847280d7 0x1cec4a2824b0306 0x247c29e80fb024a) (w 0x239a03ec93f115e 0x1f649f807d158a 0xcac0fe82170681 0x209421f873312aa)) (q (w 0x15e42bd83ef0192 0x23342bf8d2910d2 0x1cec092807d0b0e 0x247c07d89450c3e) (w 0x1dc29e806b115e 0xec41d6827904fe 0x1ae1cd8275074a 0x129c05b8b3f0549))) (q (q (w 0x160c2978c91156e 0x25dc15240778e6e 0x2c9203bc95300ee 0x117c1f9807d93aa) (w 0x7449f88e700da 0x3fc2be842512a6 0x2de39b852f0b06 0x254203ec07d12a5)) (q (w 0x6343ba8273188a 0xb84433833115aa 0x2f3c22f83ed00d2 0xdc03e83f3082e) (w 0x247c21280b703de 0x3fc084857d04ee 0x22bc00e893f0e6e 0xdc430c830b0c3e)))) (q (q (q (w 0xde4a9852f0b06 0x219c62a818d1115 0xdc00e893f1946 0x9dc5418558806f) (w 0xc2c2f0803700a2 0x14bc2c183710c32 0x256462a403780ee 0x1da44458d3304e6)) (q (w 0xa9452081150d9a 0x2ad448f85130d2e 0x187430c830b13d2 0x25044a9861f115e) (w 0xa92028c201006e 0xc2c4a980510bce 0x2c92028c61d0c32 0x186418589530bce))) (q (q (w 0xab414a40778c3a 0x1dc3ba895111ae 0xc2c4a9869700a2 0x146305861d0c32) (w 0x1b3437082b30e1d 0x1c5c3058773052a 0x219c28a8311191a 0x1dd44a88a771032)) (q (w 0x1de4a983af0212 0x2b7c033805d1091 0x10fc34a858702a6 0xa5c46b895080bb) (w 0x25a40e8820f0eea 0x1f608382a080cf 0x1b243378745033e 0x251c1f983fb0062)))))) (q (q (q (q (q (w 0x19c2128bfd08be 0x24ec14c8849015a 0x24fc03689530ce2 0x1dc48f851300ba) (w 0x187c45786190616 0xdc4a085fb0c3a 0x1d82056c05111ce 0x193c4a886b91032)) (q (w 0x190c4a38a6b0eea 0xa8205bc7290c7a 0x1d140cf81070202 0xfcc01886c90cde) (w 0x545fe845f128e 0x24ec03380ad084a 0x2dc49f806d0ce2 0x1dc48f851300ba))) (q (q (w 0x187c45786190616 0x254c02888e70bf6 0x19e01b89410c3a 0x41c11080d90265) (w 0xe5c40c86cd0ed2 0x1dd45fe895109a6 0x251c01e8a6b176e 0x24fc03680670d1e)) (q (w 0x252c49d851300ba 0x247c25486710ac2 0x186418588e700ee 0x18742fd861f115e) (w 0xdc4a0895300a2 0x5e40b8403d8c16 0x1c7428c8c61017e 0x3494189894f0dc2)))) (q (q (q (w 0x187c2bc80ff0f5e 0x7644a98793115e 0x14600e89410b0e 0x2fc30f8c610c15) (w 0x2ea40848719115e 0x144212843913ce 0x1460ec801d1282 0x102c364869b0ccd)) (q (w 0x1a6c448848280bb 0x1de038839480cf 0x17dc56886c7018d 0x2de3bf8004815b) (w 0x176c05fc7b11a01 0x12fc28c8509015a 0x32634d840f08f2 0x36c22980b716e9))) (q (q (w 0x32429e856100e2 0x318c05640b78c56 0x196434d840f194a 0x18ac3c28cfd01b7) (w 0x23a05bc0b7072a 0x2dc68080fb8bc6 0x86c27687108203 0x9b407b81c70022)) (q (w 0x18543338c8f004e 0x1a6c20787230e4a 0x23442f080b30a32 0x323c012807e820f) (w 0x103c0b982b10322 0xfb2085c8d10d36 0x2dd441a80270022 0x42c0ba40278c86))))) (q (q (q (q (w 0x2dc07d8107004e 0x40446880b30bc2 0xac464740278192 0x326207807b004a) (w 0x36c4dc801d19fd 0x9e05b8027003a 0x1d402e88d10bed 0x323c45882bb0e5e)) (q (w 0x9c003821501ba 0x3da013c69b081e 0x157c3978533168a 0x1a6c20780270aae) (w 0x1d4654800e804f 0x14c410483ef00ba 0x155c07884df0e5e 0x176013869b081e))) (q (q (w 0x8241f785090649 0x1a6c207853301fa 0x3c28480e880eb 0x1d40b18c8e816f) (w 0x9c02e85ef0bba 0x1d4064806680eb 0x103c013805d0bba 0x9bc24e40278d36)) (q (w 0x27c39780fd016e 0x1a6c0798a0b191e 0x1762078027012e 0x11e42ab85190159) (w 0xfb424b849d07de 0x103c01380970d36 0x144442c405d80ba 0x1cbc0fc4067816e)))) (q (q (q (w 0x19c02e407584de 0x1a6c0138075081e 0x2a8c0778928804f 0x318c05980be80bb) (w 0x2fa013c40f004e 0x161403b80270b12 0x21e40ef4027804e 0x1d6090816680cf)) (q (w 0x15dc31d844f00b1 0xfd43de40598e56 0x152401081b10a4e 0x27e06f80cd0a8a) (w 0x28a056c0cb02cd 0x97422e40a381ca 0x118c2698bfc8167 0x3260e48768816f))) (q (q (w 0x288a068c0d901a1 0x21c09840db8bce 0x267c084818f01bb 0x3960c4801d1192) (w 0x1ca001c00304bd 0x2343be80e581ca 0x1cac319857681d3 0x3be3b187690e42)) (q (w 0x1b3462383db19a5 0x3a202ac69500aa 0x3a622a83cb0d9a 0x89436d82e707bd) (w 0x11ec03f86a1044e 0x6441338423001a 0x2f145ac875f0312 0x161c1a785070872))))))) (q (q (q (q (q (q (w 0x241eb40f1803a 0x34e4190848081e7 0x120207bc13f0d3e 0x3dc03f847b0cbe) (w 0x3c4006853703ae 0x3fc0c780f304ce 0x141c2bf81910312 0xc1c074834f0872)) (q (w 0x232006c587003a 0x3bc3ae820b0efa 0xf2c21c850716b2 0x342c380e508aa) (w 0x39669c8ca680ff 0x179c3b483630842 0x344d3807f069e 0x4c2006c073003a))) (q (q (w 0x624183807f80ba 0xc1c30e807e81d3 0x43c2bc407f8312 0x18ec27280e912ee) (w 0x32c2f1818f00fe 0x4c4038828680ff 0x1fc2ac852f00ba 0x178c183818f0312)) (q (w 0x1742c1807280bb 0x267a03fc62100bb 0x17403f80e9991a 0x3be528885c80ff) (w 0x1fc06f81910312 0x1fe03f80df1732 0x17403f81890475 0x1a9a02ec00d060e)))) (q (q (q (w 0xf6c46b870f0f86 0x179c36687690a26 0x1da41b180e480ff 0x3962f386cd0336) (w 0x2ffc0ad80e9116d 0xfe408d864e81d3 0x2e6445a88bd01e3 0x1da450786b901ef)) (q (w 0x27941b180df001a 0x175c5cc82d081f7 0x62406f805d01f6 0x39602e80e501d2) (w 0x204387828f0491 0x1fc5ec8bcf049e 0xf641ed82150702 0xa0c0c8837d0716))) (q (q (w 0x160c01f8b3f0172 0x97c4ea89770a5e 0x3942f18071090e 0x334a03fc05d001a) (w 0x2e406580c502de 0x27542978583167e 0x1cc03f805d0596 0x3a60658d7481cb)) (q (w 0x3ee06285d70f49 0x1b4c4e0877d1389 0x1ae432780fd80fe 0xd8c2a485b70ed2) (w 0x37c2a3871913ca 0x4043d280c48203 0x1fc02e85490b6e 0x31606f89e506c6))))) (q (q (q (q (w 0xd8c03f805d01f5 0x3f43b4405d93ca 0x27941b1805d0bce 0x191c06f80f680bb) (w 0x3dc32680c481ef 0x34544805d0312 0x176072807f0c52 0x1fe00681910231)) (q (w 0x1fe03f81090c41 0x334c05d807907d5 0x1cc4ea89770b06 0x178c10287210e56) (w 0x1fe02e842100fe 0x1c8430e837100b1 0x3bc45a40598e56 0x1df40d440bb9732))) (q (q (w 0x6440c480bb010e 0x3403f818f018b 0x129c16383b681cb 0x1e4005801107da) (w 0x1cac02c80e50d9a 0xc1c10287690e42 0x2e402e8421001a 0x34f203cc63300b3)) (q (w 0x3c00580110252 0x2bfc3f6876281cb 0x1d64097857681df 0x6541ee80ef0e42) (w 0x14dc210815f02ce 0x32c05d40f7816a 0x142c02e80f70177 0x179c03c80e50322)))) (q (q (q (w 0xc1c00680b900b2 0x59c0ca80ee81ef 0x316422380e702be 0x108407b80f9093a) (w 0x17ac03f853d00ba 0x1642f3807901ca 0x39e183800d0172 0x8ba077c3dd0445)) (q (w 0x9f40cb81db00c6 0x1c3c36386a7032a 0x13ac22280ef0e22 0x39c00380f30af2) (w 0xc1c03c80e50a16 0x2e402e8421001a 0x1e0c480590bce 0x4d409b810903a9))) (q (q (w 0x1c062406395c2 0x3403f80590bd6 0x18dc05d8234800f 0x1740ca81910312) (w 0x18a003c007001a 0x340c781910312 0xc003802300fe 0x1bdc0ee400380fe)) (q (w 0x1142003c3f903da 0x178c3c7876519a6 0x1661c986a2801b 0x8a02ec2650651) (w 0x4343c8406384d6 0x8cc01140798206 0x2ee210815e80ff 0x213a062c1bd0045)))))) (q (q (q (q (q (w 0x74452d40e58efe 0x1d8c3a584f881cf 0x16f40bb40ef8e26 0x188c68f40f38c7e) (w 0x13c0a040f78c4a 0x121c0d286b3014a 0x77c0f3805c81f3 0x6fc0f2811f004a)) (q (w 0x28ca012c1970376 0x94c3228735017a 0x6fc0af811f020a 0x6ec0e6813904d6) (w 0x2f63c0854e80bb 0x6ec39d811f00ba 0x9405e405d837e 0x1740ef81e10e76))) (q (q (w 0x9603b81bb0e76 0x1c3c20e86e105a9 0x280431f85e70d9a 0xaf438a857f139a) (w 0x14642c380b90326 0x158400d89c51376 0x2bc202ec1c50392 0x1a3205ec2f90bae)) (q (w 0x1bbc2228581063a 0x174207dc73b0c3a 0x17ac395808703ae 0x3f639d87690ec6) (w 0x21c2e8839f03ad 0x40639d85b70bd6 0x1c440f9814f158d 0x174437980cb010e)))) (q (q (q (w 0xa5439580fb0d4e 0xa2c15a8af118c2 0x3f436381010eca 0x267c500850b0c3a) (w 0xfc01183cb0f02 0x9403b873b017a 0x9606d81bf02d2 0xa0203bc33d0569)) (q (w 0x1dc3748711153e 0x1cb401289390212 0xa2c14a87650de6 0x2122012c3cb0a16) (w 0xc42a40778982 0x17c420a40bd8026 0x1de05e807681f7 0x235205ec6a10045))) (q (q (w 0x1de42680e500ee 0x322072c61f01ed 0x6fc12640c98bd6 0x3f61f282a281ef) (w 0x8a033c75f00cd 0x4e40114101856e 0x41e1608022820b 0x8a085c69d0045)) (q (w 0xcdc011410d8d2e 0x44e0ca8022821f 0x8a08ac2c30045 0x6ec0114119855a) (w 0x4860f38022823f 0x8a092c1e90045 0x7bc011412983d6 0x1ee03d80228273))))) (q (q (q (q (w 0x8a09fc22b0045 0x8c401141418452 0x8e1168022828f 0x71a0a5c2010395) (w 0x136c03b414f8402 0x2b60cf80ac80ef 0xd6a0a9c7190ca1 0x44c00c415b8866)) (q (w 0x25468989fc82c7 0x58c4d589b90796 0x5be28c82d2812b 0x209a03cc0790261) (w 0xf7a0b8c7490716 0x54c2a241738226 0x40408c824e82a7 0x5de146868c8203))) (q (q (w 0x16201bc0371291 0xbb202ccd611036 0x24aa067c0cf059e 0xe403f8aa5021e) (w 0x23520bcc0570076 0x347a04bc21d012e 0x304c61541838a12 0x1c3c53480bc830f)) (q (w 0x47446a418d8e26 0x1cf20caca090af2 0x8dc05a8b831956 0x65446a80970872) (w 0x1f7a04bc21d1412 0x1d241f987610d72 0x65624f8c6303f6 0x22668f808902d5)))) (q (q (q (w 0x30aa0b5c52f030d 0x51a022c0450092 0x2832024c139021a 0x2d5200fc021003e) (w 0x35c62a82eb01fe 0x861b1838b112e 0xb24089811702bd 0x4242108311153a)) (q (w 0x67404980c6822f 0x283c3df831b0d1e 0x108436385e90c86 0x1b0c02c40938e6e) (w 0x13410386530ca2 0x2ec0b38113033e 0x5c09a80cb0076 0x26cc4af853d1732))) (q (q (w 0x1c6c1648b8b0842 0x30f200bc1090622 0x347a01dcd75015a 0x151436680a1043e) (w 0x135439485b70ec6 0x10fc34a879d105a 0x5c4c8803b1302 0x1c6c38e8093135e)) (q (w 0x1e4c18881d10592 0x42408b89b10e6e 0x5e210808f075e 0x1a5427c818d1361) (w 0x12c3b180ef0e96 0x10843a883cb08aa 0x18f439b88348077 0x1ae461086511362))))))))) (q (q (q (q (q (q (q (q (w 0x67c68f85090076 0x2840b38a25043e 0x1154025808f0196 0x13621087510796) (w 0x3fc08988330265 0x3940cf8581027a 0x108435c86cd02a6 0x1662a285230e3a)) (q (w 0x24e3a485110305 0x16dc02c876301de 0x1cdc21f869509aa 0x1d441e584550096) (w 0x24c01d40598842 0x170a01dc4210ec6 0x2dec07983e70dd6 0xafc0d181d90b7a))) (q (q (w 0xffc201813d0226 0x18fc61087df033e 0x26cc02680591362 0x1154025808f00e2) (w 0x1ae421087510796 0x12e00b88bb0076 0x13e40b98cbd0c59 0x614439804b0382)) (q (w 0x22ec01d86cf0776 0x25a025c421002e 0x39402589910b0a 0x22ec047803b0d9a) (w 0x26c0be403b802e 0x5442ed81fb029a 0x1cb40e080b5040a 0x1cdc39a404b8432)))) (q (q (q (w 0x8e44d8863d0eb2 0x52c21886510066 0x2ec0b38113033e 0x4dc07f80cb0096) (w 0x61443980691946 0x1b1c36789af0776 0x23c29784210d72 0x13dc09785808097)) (q (w 0x1b4651814301fe 0x14bc0c2817310e6 0x13e43b481fb0e42 0x13621087630e96) (w 0x235202cc4e5025d 0x48c08e855100ea 0xeec02c85810aee 0x1d2c0fd84f9009a))) (q (q (w 0x1d8c3b487210e5a 0x23c29784210096 0xec4c080171176 0x12c41d80e48097) (w 0x5c45d8421011e 0x26bc0d9810a8097 0x16dc25f8b6901de 0x66c3b488970142)) (q (w 0x162026c4210d9a 0x1d2c2bb8d1f09f2 0x1d8c390872b0e92 0x1c6407481fe80eb) (w 0x195c32785b7033e 0x1b1c4d783f914ba 0x13407280750d72 0x260402589910b22))))) (q (q (q (q (w 0x108400b88bb0076 0x1ac0734017811e 0xae402b87d10046 0x4c409b8365017a) (w 0x193c1fc862d1302 0x34bc08d80a3020e 0x257c35c86c7135e 0x323416587511366)) (q (w 0x67c4f2825701be 0x296a01dc0171512 0x1e7c0e88bd300d6 0x2dac02b81790046) (w 0x142468f85df112e 0x260405e87130a22 0x26bc69783f9020e 0x1a2c1f9801f097a))) (q (q (w 0xec3b485b70a92 0x27945448363033e 0x1d444d9895f01be 0x30200fc0170596) (w 0x1d42c2898105d2 0x225c3b485ed01ca 0x654044403b8302 0x2f42ff85851362)) (q (w 0xba4153898100ae 0x394697818510e6 0xec36386cd135e 0x225c06b8ca706c6) (w 0x22ec00f89910302 0x26ec00b82cb191a 0xaa00bc08f04c2 0x7e37e8181010a)))) (q (q (q (w 0x35c01081b30241 0x12bc0158897077a 0x23c39d86fd0716 0xee49185808043) (w 0x1b3c0fd80590a1a 0x43c1ef80a5090e 0x6cc43980ff020e 0x1cec06b82e918aa)) (q (w 0x12e010808f0a5e 0xaa40678c2100f9 0x1b40d3890914ee 0x3e40c5810f10e6) (w 0x1ae4363872d135e 0x225c59785f1159e 0x23c39d895f0096 0x24ac00f88bb0042))) (q (q (w 0x7e49586fd0056 0xfcc1fc84bd135d 0x37c0668549033e 0x26bc35c80f08043) (w 0x842db8a0f0ed2 0x264449586fd0056 0x861308017003e 0xfe41d5880d135d)) (q (w 0xd8c0158d6f07e6 0x7c4c880df0042 0x5c49582610dfa 0x2940d98104803f) (w 0x4ec065822307be 0x10c2108255025a 0x1bf400b892b003e 0x2fb200bc75104c2)))))) (q (q (q (q (q (w 0x159c531820d00b6 0xdb41b282fb01a6 0x312c0d38d2f03a6 0x3da00fc2cb01c2) (w 0x860b283fd0242 0x5e1208017017d 0x29ca021c0d91731 0x12e0d380e30b8e)) (q (w 0xd8428184d717c9 0x41409f404d8c7e 0x283c3df831a80b7 0x12f2035c6c71026) (w 0x15241b189c507e6 0x28340cf83ab1516 0x1a3c0354075931a 0x334c25e406b8742))) (q (q (w 0x29cc1b1819f1a5a 0x38c4e286c70756 0x12e29e804b0b8e 0x1b1c5e7802d02b9) (w 0xe2c59785f101f6 0x32c06b88a5159e 0x24244e68469005b 0x1b1c3f881a71842)) (q (w 0x2b3c0cd8b2f0d72 0x1dfc05f878d12a6 0x7c3f8407d802e 0x263401580271272) (w 0x1f445280d70366 0x267c4eb89790f12 0x1dfc3c68953017e 0x1cb4138401f802e)))) (q (q (q (w 0x2bfc3638a0f0e52 0x254c00f84210036 0x1405f80710f1a 0x7e00b877f133e) (w 0x4942a880450281 0x70403b876502a2 0x5b409e80f50e5a 0x1084089808b047a)) (q (w 0x84462d4027820e 0x1bfc2e0407d8a5e 0x11f40a489390fa2 0xdb461181691732) (w 0x4dc175806906ca 0x1f42c2898d18aa 0x275c4bc8009002a 0x1da004c8a501ae))) (q (q (w 0x2e6404889391566 0x1a443f8c230a1a 0x16144c6813700ae 0x280445280d7020e) (w 0x23ec0bd8938802b 0x2400a8c5b0a9e 0x14bc39382c90e62 0x2650088a501ae)) (q (w 0x211c174880502b5 0x40c15c8c230f2a 0x1cec4e689391732 0x5606b89790e6e) (w 0x111438884e70b01 0x1cd4322810d1056 0xe407f86d5002a 0x1344004813718aa))))) (q (q (q (q (w 0x1b3c36685db1402 0x1d8c3b287f10d72 0x14bc038878915fe 0x2b3c45280d7020e) (w 0x144cf801f004e 0x1e344a980bf00e6 0x98a004c0170efe 0xb2c07f8939021e)) (q (w 0x35c1758c550592 0x241b18389002b 0x7c0138acf114a 0x2fc0398005133e) (w 0x5c3bf878d12a6 0x20ac22286828013 0x1bc40d240399402 0xe601c85ed1582))) (q (q (w 0x66c10982f71319 0x1434303407d994a 0x1a4011887f03a2 0x2634016813700ae) (w 0x20c43894085820e 0x280404285091476 0x1fc401c89cd00fa 0x7c01381071936)) (q (w 0x1d2c3a487290e42 0x1cc002899f0012 0x1dfc05f878d12a6 0x16401d4039802e) (w 0x11f4423835a8077 0x1ae43ef8c2308b2 0x25e4268850d0076 0x21fc07f80650e42)))) (q (q (q (w 0xd8c00a403b80d2 0x5143b48065914a 0x280436685ed0336 0xb409b81310076) (w 0x2f43f889cd131a 0x1d2401c810b021a 0x7c08380270012 0x1e24002899f0a5e)) (q (w 0x2fc3c6895300e6 0x24e2004c0170efe 0x7e03a8d6314aa 0x9e08681290965) (w 0xeec00f842102e5 0x16442bd857d0c4e 0x21c24c84950a7a 0x41c0cd88a50b8e))) (q (q (w 0x1d2c12780270e56 0x1aaa00fc7210e52 0x29f400f402d817a 0x41c016819b010e) (w 0x10843b1401f8d9a 0x2bfc54587f08073 0x7c01c801506c6 0x22942e3808700e6)) (q (w 0x41c016898d0336 0x254c05f80090d9a 0x5600b877f0f1a 0x1c4c387810d0df5) (w 0x541228487097e 0x1dfc3c68953020e 0x2fc3668495002e 0xd9c0bf898c802b))))))) (q (q (q (q (q (q (w 0x54025801b0742 0x1e344a9819b114a 0x5c3bf80bf00e2 0x55c49c40158012) (w 0x67c0e1824f0862 0x1efc01a81af131a 0x273429e84210036 0x1dfc06f85d0803f)) (q (w 0x31d408487d8806b 0xd422a802b1272 0x7c06f8cbb10fe 0x1e344a98789139a) (w 0x9a200fc77f00e2 0x15940d380df0056 0x254c3c487f10036 0x1dfc05f80710f1a))) (q (q (w 0x7a00dc009002e 0x254c00d83a100d6 0x2fc00b877f0f1a 0x2bfa00dc0090a7a) (w 0x5c4122803900ca 0x13a450086fb0e92 0x1b1c085870b0e26 0x26fc121401f820e)) (q (w 0x15c01181d114b6 0x254c08389d7026e 0x28340cf8ca7017a 0x24e450681ab1732) (w 0x18fc4a9898d0056 0x12e4026402381be 0xfe454583610a4e 0x25e406f80231aea)))) (q (q (q (w 0xd621080068047 0x23240c084290775 0xd40158939022e 0x108408981730736) (w 0x273400f87f10046 0x2fc03987850f12 0x41c00a80090a7a 0x1dfc3c689530036)) (q (w 0x2e64498401f802e 0xe40b886cf010e 0x1b9423489391402 0x5cc003898d0056) (w 0x1e08384210226 0x41c087848b0091 0x20dc25c86c48047 0x6b403c8a8b0c9e))) (q (q (w 0x24e4506811b0356 0x25e44a983f90046 0x188c2c0402381be 0x2e6409888c901fe) (w 0x24e4500853501be 0x263401586e5087e 0x1ac3f880070046 0x6c083801f0e6e)) (q (w 0x1cc004853d002a 0x1e343bf8953017e 0x277400b87850f12 0x1e00b877f0f12) (w 0x2c007801100ed 0x3332004c5e70bae 0x4043338c9b11ae 0x283c5f883590e52))))) (q (q (q (q (w 0xeaa005c10b0d8e 0x6bc0e283630dce 0x2428587130202 0x1c00585b70bd6) (w 0x42c3638781133e 0x23ec0c9400f969a 0x28f4292857f014e 0x28c408a81190df6)) (q (w 0x146401482030172 0x1c085800f0b0e 0x1e041e58071072a 0x37c064400f969a) (w 0x1c0d98011810e 0x1b1c00ac781131a 0x3c5a68781133e 0x23ec0548192801f))) (q (q (w 0x14942bf8481014e 0x28c414486fb147a 0xa434d82030172 0x1c00785870a32) (w 0x1e041e58071072a 0x1ae4064400f969a 0xc340688361114a 0x1e044e68979000e)) (q (w 0x6e30e8b5e802f 0x16dc2f58b691149 0x5200fc781000e 0x7c00b83610d72) (w 0x263453289c5139a 0x304438540158f02 0x1bc401381190c7a 0xc3414a4017821a)))) (q (q (q (w 0x1c41ca8737002e 0x32410f8856803f 0x9e04385d08047 0x1e044c685650046) (w 0x7240124023800e 0x26c04c88c90326 0x111427a8565052a 0x8c30e850b0dde)) (q (w 0x1c41ca8007003e 0x7e3c0898d0796 0x43438486b914b9 0x21c0d940238b6e) (w 0x24415850b0046 0x7c2f385eb0bae 0x1c4c68a65002a 0x1bea00ac781138a))) (q (q (w 0x2f401687090232 0x15c3aa805c803f 0x44098813701fe 0x280406d86cd003e) (w 0xf2c6308b590c3e 0x542c380b90a32 0x1c41ca8b4d133e 0x1e0400789c5000e)) (q (w 0x15fc07f80dc8023 0x5400885eb0012 0x1e045a6899f001e 0x460038071072a) (w 0x4ac378861f063d 0x145c05487690e12 0x5bc5e2871313de 0x14640088695087e)))))) (q (q (q (q (q (w 0x267c00780150b0e 0x1c1e58781169a 0x1002007c071072a 0xa6c3a280118e32) (w 0x249a00ac09f0a8a 0x8e4a080030026 0x182c001801300c1 0xfcc6b74025800e)) (q (w 0x37c507837506c6 0x135c05980b08053 0x1ac41b085490a4e 0x251c5358ae50c7e) (w 0x1bf43a880df0052 0x882015c93f1276 0x8c507800b02fe 0x3c49f8025000e))) (q (q (w 0x12a417c830a805b 0x96c36289f91a66 0xd8461e88410d72 0x24ec3a8891f00be) (w 0x47c4b840358c7e 0x88406c81b30232 0xbe418580db0d9a 0xe5401a873b037e)) (q (w 0x1c007802300e2 0xd601282950dfa 0x147c433806908c5 0x1c007803509ee) (w 0x1aec0804035804a 0xb1401cc7090e1e 0x29ac01a850b0de6 0xa2c0168645128e)))) (q (q (q (w 0x24fc4a4802b052a 0x94003800f0046 0x1ae44a686b08057 0x2494014802f125a) (w 0x1da4162892c8053 0x24bc0148421141e 0xac0018013124a 0x94003800f0046)) (q (w 0xdb45b480148057 0x326a00ac0d90756 0x42c0628067151a 0x1514008829a805b) (w 0x251a008c06d0266 0x44016802f96d2 0x252419f80d9002a 0x18ac49d894b127e))) (q (q (w 0x13442db800f0046 0x9401580090a16 0xdb404f4015800e 0x15da01ac3ab16d2) (w 0x1c84395875900b2 0xb44968637059a 0x4408380350842 0x24944978889159a)) (q (w 0xc00981550002 0x134430e850b002a 0xac2db85eb0012 0x3c0118071072a) (w 0x53a000c025000e 0x17a424481e30066 0x1b1c005868f0c86 0x251c535830c8017))))) (q (q (q (q (w 0x8c00080250016 0xa12005c00f000e 0x3f2008c6c70062 0x2ff40d981350082) (w 0x29ac00b806d016e 0xa543788011128e 0x3c011893f0016 0x1cdc3388025000e)) (q (w 0x2e03883950002 0x142c222817709e9 0x1bc406d827b0c3a 0xa5421087290e92) (w 0xc0098029040a 0x1c00780230016 0xe540008737004a 0xbc19f400b80e2))) (q (q (w 0x462db862b127e 0x24944448b691259 0xc6c00880030026 0x400585b70bd6) (w 0x94003800f0046 0x2e34d84348003 0x8c00f80df0ea9 0x2c4a386cd0a32)) (q (w 0x161c05c8b590616 0x40038071072a 0x3182008c00f004a 0xa440dc4015807a) (w 0x4c438780ff0dc2 0x64c06c891f0566 0xa540e4822100a2 0x252400f80110c7e)))) (q (q (q (w 0x1b340058947002a 0x3c011830b01b6 0x318430f8b590172 0x146403883950b0e) (w 0x2e01280070002 0x1b344328cbd003d 0x6440c7888900aa 0x2c0018013069e)) (q (w 0xe54007802316b2 0x1c000851900e2 0x3324011400b804a 0x4004857f01fe) (w 0x3c19f8071072a 0x4600580070c56 0xc0098acd0261 0x242bf80ff0022))) (q (q (w 0x8c000800b0bd6 0x1c41ca8007001e 0x1dc02280aa8003 0x8fc14481f50326) (w 0x1d2c01c86fb0526 0x27e43b0861f02c2 0x2f3c5ec812b098e 0xfc00d8c010702)) (q (w 0x178c0cc852f0c16 0x2e44ea8977003a 0x1c41ca80010b06 0x6cc0864009800e) (w 0x26340c982bd0426 0x941c080cb0f02 0x5845e787610e96 0x18ec30f8199001a)))))))) (q (q (q (q (q (w 0x241b88c0117b2 0x25dc00e80b90a5e 0x42f1858313aa 0xdc0038071072a) (w 0xe5400080090ce2 0x662004c00700e2 0x6444328069173a 0x4c000801d124a)) (q (w 0x1c41ca80090006 0xe0ba8001800e 0x202004c00119c5 0x4057400b83b6) (w 0x4582899e801b 0x460008052801f 0x21f2009c00105ad 0x5ea00ac8c7024e))) (q (q (w 0x5200bc775010e 0x400381890322 0x5600180130022 0x624464812706e5) (w 0x4400380150eea 0x20a00ac0130006 0x1c0c788a305d2 0x6e00880030002)) (q (w 0x63c45282e906e5 0x6c3ba8003000e 0x414157401b8022 0x840b98157014a) (w 0x3c06c81b3020e 0x63c45180190e76 0x1c0048015025a 0xc00d80110002)))) (q (q (q (w 0x8e07f8ca2803f 0x8c1558c9d02d5 0x21f400f852f0b06 0x1c00c873b0322) (w 0x5409680110002 0x271200fc0030036 0x6cc010806316d2 0x3c39d85cf01b2)) (q (w 0x63c4528011001a 0xc00d8007002a 0x502006c01f0eea 0x6cc03b8121036e) (w 0xff406580f501da 0x4f40ac83d107b6 0x1dd4006853d000a 0x6c09681bf003e))) (q (q (w 0x360088003002a 0x8402480c30015 0x21f40938937037e 0x62439b88c70322) (w 0x44000800702c6 0x44c0048107001a 0x3da005c01b0006 0x24e439c813900b6)) (q (w 0x23240c8887f024e 0x44c00587750312 0x24003810d020e 0xc00d800d0022) (w 0xff406a809c8013 0x6402780c30b06 0x2674006812d037e 0x1b40c788a316d6))))) (q (q (q (q (w 0x6c00380090022 0x4a005c0010006 0x27f443e800b024e 0xf2c000862b0322) (w 0x2e00880070006 0xff401380050399 0x24e409681bf009e 0x644464887f024e)) (q (w 0x2c3ba818f0312 0x44006801b0012 0x231a004c003000e 0x1dd40bd400b93d2) (w 0x63c0078d390016 0x2c5c03780130312 0x2422a80070002 0x25ec463400b8006))) (q (q (w 0x741ca80eb13be 0x115458b806f0026 0x1c0c781890012 0x2e00580010006) (w 0x18ac4fe80431145 0x1bc009800f0796 0x2422a8001162e 0x5c0018007031e)) (q (w 0x1bc009800f0312 0x2422a8001162e 0x360018007031e 0x1ec03b83fd053d) (w 0x4fc03f8047051e 0x2f40838711000a 0x1e0c3ba808d0a32 0xf2c000811302c6)))) (w 0x14f400584550006 0x1c004800d003a 0xb 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,253),(1,192),(2,40),(3,224),(4,200),(5,53),(6,212),(9,1490998),(14,123709488275657),(55,1013416031312281672),(74,9298122889581065666612),(208,79173293252630),(458,1753174),(1419,2064497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1970206 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (w 0x4c08881910341 0x2c5c04a806f0eea 0x3400e8395000a 0xc00484550016) (w 0x3862b0002 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u76 := (R u12 Z565 12)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1970206 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3641,(R u1 Z7 1),(R u1 Z7 1)⟩,Z989,Z1731,Z2387⟩,⟨⟨(R Z189 u76 76),Z3940,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u21 Z1142 21),Z1869,Z2639⟩,⟨⟨(R u12 Z513 12),(R Z4033 u127 127),(R u12 Z513 12),(R u12 Z513 12)⟩,(R Z1338 u122 122),Z2029,Z2886⟩,⟨⟨(R u80 Z806 80),Z4105,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1536,Z2222,(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3742,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1030,Z1761,Z2417⟩,⟨⟨(R Z352 u69 69),Z3957,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1195,(R u101 Z1896 101),Z2692⟩,⟨⟨Z555,Z4051,Z555,Z555⟩,Z1379,Z2060,(R u121 Z2935 121)⟩,⟨⟨Z894,Z4124,Z894,Z894⟩,Z1559,(R Z2299 u173 173),Z3327⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3817,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1057 21),Z1800,Z2511⟩,⟨⟨(R u65 Z446 65),Z3975,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1226,(R u101 Z1934 101),Z2770⟩,⟨⟨Z657,Z4068,Z657,Z657⟩,Z1447,Z2135,(R u57 Z3111 57)⟩,⟨⟨Z926,Z4144,Z926,Z926⟩,Z1587,Z2336,Z3495⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3900,(R u12 Z152 12),(R u12 Z152 12)⟩,(R Z1102 u150 150),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2580⟩,⟨⟨Z476,(R Z4015 u127 127),Z476,Z476⟩,(R u121 Z1277 121),(R u37 Z1972 37),Z2806⟩,⟨⟨(R u80 Z709 80),Z4086,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1496,Z2170,(R (R Z3205 u122 122) u128 128)⟩,⟨Z957,Z1659,Z2366,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,Z1749,Z2392⟩,⟨⟨(R Z272 u5 5),Z3945,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1159 85),(R u37 Z1875 37),Z2644⟩,⟨⟨(R u12 Z518 12),Z4037,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1352,Z2043,(R Z2906 u128 128)⟩,⟨⟨(R u80 Z813 80),Z4110,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1541,Z2260,(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3750,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1036,Z1771,(R Z2434 u127 127)⟩,⟨⟨(R u80 Z396 80),Z3963,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1206,Z1905,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z559 u76 76),Z4055,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1389,(R u57 Z2074 57),(R u121 Z2939 121)⟩,⟨⟨Z899,Z4129,Z899,Z899⟩,Z1566,(R u101 Z2311 101),Z3375⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),Z1810,Z2547⟩,⟨⟨Z455,(R Z3980 u127 127),Z455,Z455⟩,Z1235,(R u101 Z1939 101),Z2791⟩,⟨⟨(R Z666 u69 69),Z4072,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1458 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨⟨(R Z931 u81 81),Z4150,(R Z931 u81 81),(R Z931 u81 81)⟩,(R Z1605 u127 127),Z2344,Z3505⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3904,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1107 85),Z1850,(R Z2589 u122 122)⟩,⟨⟨Z491,Z4020,Z491,Z491⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z1987 101),Z2823⟩,⟨⟨Z724,Z4090,Z724,Z724⟩,Z1511,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3210 u122 122) u128 128)⟩,⟨Z968,(R u37 (R u1 Z1678 1) 37),Z2370,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3666,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1753,Z2400⟩,⟨⟨(R Z298 u69 69),Z3949,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1170 85),(R u37 Z1885 37),Z2676⟩,⟨⟨(R u12 Z522 12),Z4041,(R u12 Z522 12),(R u12 Z522 12)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2049,(R Z2910 u128 128)⟩,⟨⟨(R u80 Z823 80),Z4115,(R u80 Z823 80),(R u80 Z823 80)⟩,Z1545,(R (R Z2275 u76 76) u124 124),Z3317⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1040,Z1785,(R (R (R Z2457 u16 16) u44 44) u176 176)⟩,⟨⟨(R u1 Z411 1),Z3967,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1217,(R u37 Z1909 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z4059,(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,Z1393,(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨⟨Z906,Z4134,Z906,Z906⟩,Z1573,(R u101 Z2320 101),Z3390⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3867,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,Z1815,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u12 Z463 12),Z3987,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u57 Z1248 57),Z1958,Z2795⟩,⟨⟨Z671,Z4077,Z671,Z671⟩,(R Z1470 u157 157),Z2156,Z3158⟩,⟨⟨Z936,Z4155,Z936,Z936⟩,(R u80 Z1635 80),Z2353,Z3521⟩⟩,⟨⟨⟨Z173,Z3908,Z173,Z173⟩,(R u85 Z1112 85),Z1858,Z2594⟩,⟨⟨Z503,Z4024,Z503,Z503⟩,Z1317,(R u101 Z1998 101),Z2839⟩,⟨⟨(R (R Z749 u16 16) u143 143),Z4095,(R (R Z749 u16 16) u143 143),(R (R Z749 u16 16) u143 143)⟩,Z1519,Z2206,Z3231⟩,⟨Z972,(R u101 (R u65 Z1704 65) 101),Z2374,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3690,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1026,Z1757,Z2409⟩,⟨⟨Z336,Z3953,Z336,Z336⟩,Z1187,(R u101 Z1891 101),Z2683⟩,⟨⟨Z538,Z4046,Z538,Z538⟩,Z1370,Z2054,(R u57 Z2926 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4119,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1551,(R u37 Z2285 37),Z3322⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3811,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1048 21),Z1796,(R u80 Z2476 80)⟩,⟨⟨(R u65 Z437 65),Z3971,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,(R u37 Z1913 37),Z2753⟩,⟨⟨(R Z640 u5 5),(R Z4064 u127 127),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1431,(R u121 Z2109 121),(R u121 Z3040 121)⟩,⟨⟨Z922,Z4139,Z922,Z922⟩,Z1580,Z2330,Z3446⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3887,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1082 21),Z1822,Z2573⟩,⟨⟨(R u12 Z472 12),Z4001,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u121 Z1265 121),(R u37 Z1962 37),Z2799⟩,⟨⟨(R (R Z695 u16 16) u142 142),Z4082,(R (R Z695 u16 16) u142 142),(R (R Z695 u16 16) u142 142)⟩,(R u85 Z1482 85),(R Z2166 u122 122),Z3192⟩,⟨⟨Z945,(R Z4161 u127 127),Z945,Z945⟩,(R u80 Z1644 80),Z2359,Z3545⟩⟩,⟨⟨⟨Z180,Z3913,Z180,Z180⟩,(R u21 Z1131 21),Z1865,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z507 u76 76),Z4028,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1328,Z2016,(R Z2856 u127 127)⟩,⟨⟨(R u80 Z755 80),(R Z4101 u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,Z1526,Z2218,(R u64 Z3267 64)⟩,⟨Z982,Z1726,Z2380,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R u1 Z9 1),(R u1 Z9 1)⟩,Z990,Z1732,Z2388⟩,⟨⟨Z247,Z3941,Z247,Z247⟩,(R u21 Z1144 21),Z1870,Z2641⟩,⟨⟨(R u12 Z515 12),Z4034,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1339 u122 122),Z2034,Z2888⟩,⟨⟨(R u80 Z807 80),Z4106,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1537,Z2250,(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3745,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1031,Z1763,Z2421⟩,⟨⟨Z353,Z3959,Z353,Z353⟩,Z1199,(R u101 Z1898 101),(R Z2694 u124 124)⟩,⟨⟨Z556,Z4052,Z556,Z556⟩,Z1384,Z2064,(R u121 Z2936 121)⟩,⟨⟨Z896,Z4125,Z896,Z896⟩,Z1560,(R u101 Z2304 101),Z3328⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3818,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1801,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z447 65),Z3976,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1227,(R u101 Z1936 101),Z2772⟩,⟨⟨Z660,Z4069,Z660,Z660⟩,(R u21 Z1449 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨⟨Z927,Z4146,Z927,Z927⟩,Z1591,Z2340,Z3496⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3901,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1103 85),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2583⟩,⟨⟨Z478,Z4017,Z478,Z478⟩,(R Z1282 u81 81),(R u37 Z1973 37),Z2811⟩,⟨⟨(R u80 Z710 80),Z4087,(R u80 Z710 80),(R u80 Z710 80)⟩,Z1500,Z2181,(R (R Z3206 u122 122) u128 128)⟩,⟨Z959,(R u37 (R u1 Z1666 1) 37),Z2367,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1750,Z2394⟩,⟨⟨Z285,Z3946,Z285,Z285⟩,(R u85 Z1166 85),(R u37 Z1878 37),Z2645⟩,⟨⟨(R u12 Z519 12),Z4038,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1355,Z2045,(R Z2907 u128 128)⟩,⟨⟨(R u80 Z817 80),Z4112,(R u80 Z817 80),(R u80 Z817 80)⟩,Z1542,(R (R Z2272 u76 76) u124 124),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1037,Z1773,Z2435⟩,⟨⟨Z402,Z3964,Z402,Z402⟩,Z1213,(R u37 Z1906 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z560 u76 76),Z4056,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1390,(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨⟨Z901,Z4131,Z901,Z901⟩,Z1570,(R u101 Z2313 101),Z3384⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3825,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1066 85),Z1811,Z2551⟩,⟨⟨Z459,Z3981,Z459,Z459⟩,(R u57 Z1239 57),(R u101 Z1940 101),Z2792⟩,⟨⟨(R Z668 u69 69),Z4073,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u21 Z1461 21),Z2144,(R u121 Z3138 121)⟩,⟨⟨(R Z932 u81 81),Z4152,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1606,Z2346,Z3506⟩⟩,⟨⟨⟨Z160,Z3905,Z160,Z160⟩,(R u85 Z1108 85),Z1851,(R Z2591 u122 122)⟩,⟨⟨Z492,Z4021,Z492,Z492⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z1995 101),Z2824⟩,⟨⟨Z742,Z4091,Z742,Z742⟩,Z1512,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u64 Z3219 64)⟩,⟨Z969,(R u101 (R u65 Z1692 65) 101),Z2371,Z3603⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3668,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1018,Z1754,Z2401⟩,⟨⟨(R Z326 u5 5),Z3950,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1171 85),(R u37 (R Z1888 u5 5) 37),Z2677⟩,⟨⟨Z528,Z4042,Z528,Z528⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2051,(R Z2911 u128 128)⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4116,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,Z1546,Z2276,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1041,Z1787,(R u80 Z2465 80)⟩,⟨⟨(R u1 Z415 1),Z3968,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1218,(R u37 Z1910 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z4060,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,Z1421,(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨⟨Z908,Z4135,Z908,Z908⟩,Z1575,(R u101 Z2322 101),Z3417⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),Z1817,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z465,Z3989,Z465,Z465⟩,(R u57 Z1251 57),(R u37 Z1959 37),Z2796⟩,⟨⟨Z689,(R Z4078 u127 127),Z689,Z689⟩,(R u85 Z1475 85),Z2158,Z3166⟩,⟨⟨Z941,Z4158,Z941,Z941⟩,(R u80 Z1638 80),Z2354,Z3522⟩⟩,⟨⟨⟨Z174,Z3909,Z174,Z174⟩,Z1128,Z1859,Z2610⟩,⟨⟨Z504,Z4025,Z504,Z504⟩,Z1319,(R u101 Z1999 101),Z2842⟩,⟨⟨(R u80 Z751 80),Z4096,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1523,Z2214,(R (R Z3237 u59 59) u191 191)⟩,⟨Z979,Z1712,Z2375,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3691,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1027,Z1758,Z2412⟩,⟨⟨Z346,Z3954,Z346,Z346⟩,Z1188,(R u101 Z1892 101),Z2685⟩,⟨⟨Z550,Z4048,Z550,Z550⟩,Z1372,Z2055,(R u57 Z2927 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4120,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1553,(R u37 Z2287 37),Z3323⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1049 21),Z1797,(R Z2482 u128 128)⟩,⟨⟨(R u65 Z440 65),Z3972,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1223,(R u37 Z1915 37),Z2764⟩,⟨⟨(R Z643 u5 5),Z4065,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1443 u76 76) u124 124),Z2112,(R u121 Z3041 121)⟩,⟨⟨Z923,(R Z4140 u127 127),Z923,Z923⟩,Z1582,Z2332,Z3488⟩⟩,⟨⟨⟨Z147,Z3896,Z147,Z147⟩,(R u21 Z1083 21),Z1825,Z2574⟩,⟨⟨(R u12 Z473 12),Z4006,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u121 Z1268 121),(R u37 Z1969 37),Z2802⟩,⟨⟨(R u80 Z698 80),Z4083,(R u80 Z698 80),(R u80 Z698 80)⟩,(R u85 Z1488 85),(R Z2167 u122 122),Z3193⟩,⟨⟨Z946,Z4163,Z946,Z946⟩,(R u80 Z1646 80),Z2361,Z3546⟩⟩,⟨⟨⟨Z183,Z3914,Z183,Z183⟩,(R u21 Z1132 21),Z1866,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z508 u76 76),Z4029,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1331,Z2020,(R Z2858 u127 127)⟩,⟨⟨(R u80 Z759 80),(R Z4102 u127 127),(R u80 Z759 80),(R u80 Z759 80)⟩,Z1527,Z2219,(R u64 Z3268 64)⟩,⟨(R Z983 u81 81),Z1727,Z2382,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3644,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z992,Z1734,Z2389⟩,⟨⟨Z262,Z3943,Z262,Z262⟩,(R u85 Z1156 85),(R u37 Z1873 37),Z2642⟩,⟨⟨(R u12 Z516 12),Z4035,(R u12 Z516 12),(R u12 Z516 12)⟩,(R Z1340 u122 122),Z2035,Z2897⟩,⟨⟨(R u80 Z811 80),Z4108,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1538,Z2251,(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3746,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1034,Z1765,Z2426⟩,⟨⟨Z365,(R Z3960 u127 127),Z365,Z365⟩,Z1200,(R u101 Z1901 101),(R Z2695 u124 124)⟩,⟨⟨Z557,Z4053,Z557,Z557⟩,Z1387,(R u57 Z2067 57),(R u121 Z2937 121)⟩,⟨⟨Z897,Z4127,Z897,Z897⟩,Z1562,(R u101 Z2307 101),Z3351⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3820,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),Z1808,(R Z2537 u81 81)⟩,⟨⟨(R u65 Z449 65),Z3977,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1228,(R u101 Z1937 101),Z2777⟩,⟨⟨Z663,Z4070,Z663,Z663⟩,(R u21 Z1452 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3124 57)⟩,⟨⟨Z929,(R Z4147 u127 127),Z929,Z929⟩,Z1596,Z2341,Z3498⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3902,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1104 85),Z1845,Z2586⟩,⟨⟨Z479,Z4018,Z479,Z479⟩,Z1288,(R u101 Z1985 101),Z2812⟩,⟨⟨(R u80 Z712 80),Z4088,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1506,Z2188,(R (R Z3207 u122 122) u128 128)⟩,⟨Z962,(R u37 (R u1 Z1672 1) 37),Z2368,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1751,Z2395⟩,⟨⟨Z286,Z3947,Z286,Z286⟩,(R u85 Z1167 85),(R u37 Z1879 37),Z2646⟩,⟨⟨(R u12 Z520 12),Z4039,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1358,Z2047,Z2908⟩,⟨⟨(R u80 Z818 80),(R Z4113 u127 127),(R u80 Z818 80),(R u80 Z818 80)⟩,Z1543,(R (R Z2273 u76 76) u124 124),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3754,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1038,Z1774,(R u64 Z2438 64)⟩,⟨⟨Z406,Z3965,Z406,Z406⟩,Z1215,(R u37 Z1907 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u12 Z567 12),Z4057,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1391,(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨⟨Z903,(R Z4132 u127 127),Z903,Z903⟩,Z1571,(R u101 Z2316 101),Z3385⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1068 85),Z1813,Z2560⟩,⟨⟨(R u12 Z460 12),Z3983,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u57 Z1242 57),(R u101 Z1941 101),Z2793⟩,⟨⟨(R Z669 u69 69),Z4074,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1462 21),Z2148,(R u121 Z3150 121)⟩,⟨⟨(R Z933 u81 81),(R Z4153 u127 127),(R Z933 u81 81),(R Z933 u81 81)⟩,(R (R (R Z1627 u16 16) u28 28) u160 160),Z2347,Z3517⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3906,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u85 Z1109 85),Z1854,(R Z2592 u122 122)⟩,⟨⟨Z495,Z4022,Z495,Z495⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z1996 101),Z2830⟩,⟨⟨(R (R Z746 u16 16) u143 143),Z4092,(R (R Z746 u16 16) u143 143),(R (R Z746 u16 16) u143 143)⟩,Z1517,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u64 Z3220 64)⟩,⟨Z970,(R u101 (R u65 Z1698 65) 101),Z2372,Z3604⟩⟩⟩,⟨⟨⟨⟨Z35,Z3670,Z35,Z35⟩,Z1019,Z1755,Z2406⟩,⟨⟨Z331,Z3951,Z331,Z331⟩,Z1180,(R u101 Z1889 101),Z2679⟩,⟨⟨Z531,Z4044,Z531,Z531⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2052,(R u57 Z2923 57)⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4117,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,Z1547,(R u37 Z2278 37),Z3319⟩⟩,⟨⟨⟨Z87,Z3774,Z87,Z87⟩,(R u21 Z1044 21),Z1788,(R u80 Z2468 80)⟩,⟨⟨(R u1 Z421 1),Z3969,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1219,(R u37 Z1911 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z4061,(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,Z1422,(R u121 Z2102 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z920,Z4136,Z920,Z920⟩,Z1577,Z2325,Z3427⟩⟩,⟨⟨⟨Z139,Z3869,Z139,Z139⟩,(R u21 Z1080 21),Z1818,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u12 Z470 12),Z3990,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u57 Z1254 57),(R u37 Z1960 37),Z2797⟩,⟨⟨(R (R Z692 u16 16) u142 142),Z4079,(R (R Z692 u16 16) u142 142),(R (R Z692 u16 16) u142 142)⟩,(R u85 Z1478 85),Z2161,Z3178⟩,⟨⟨Z943,Z4159,Z943,Z943⟩,(R u80 Z1640 80),Z2356,Z3524⟩⟩,⟨⟨⟨Z177,Z3910,Z177,Z177⟩,Z1129,Z1860,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z505,Z4026,Z505,Z505⟩,Z1325,Z2009,Z2851⟩,⟨⟨(R u80 Z752 80),Z4099,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1524,Z2215,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z980,Z1723,Z2377,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3694,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1028,Z1759,Z2413⟩,⟨⟨(R Z347 u69 69),Z3955,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1193,(R u101 Z1894 101),Z2686⟩,⟨⟨Z551,(R Z4049 u127 127),Z551,Z551⟩,Z1375,Z2056,(R u57 Z2928 57)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4122,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1554,(R u37 Z2290 37),Z3324⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3814,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1050 21),Z1798,Z2488⟩,⟨⟨(R u65 Z441 65),Z3973,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1224,(R u101 Z1932 101),Z2765⟩,⟨⟨(R Z644 u5 5),Z4066,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R Z1445 u76 76) u124 124),Z2117,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z924,Z4142,Z924,Z924⟩,Z1584,Z2333,Z3491⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3897,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1085 21),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2577⟩,⟨⟨(R u12 Z474 12),Z4009,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u121 Z1271 121),(R u37 Z1970 37),Z2803⟩,⟨⟨(R u80 Z700 80),Z4084,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u85 Z1490 85),(R Z2168 u122 122),Z3194⟩,⟨⟨Z954,(R Z4164 u127 127),Z954,Z954⟩,(R u80 Z1649 80),Z2362,Z3547⟩⟩,⟨⟨⟨Z186,Z3916,Z186,Z186⟩,(R u21 Z1133 21),Z1867,Z2630⟩,⟨⟨(R Z511 u76 76),Z4030,(R Z511 u76 76),(R Z511 u76 76)⟩,(R Z1336 u122 122),Z2026,Z2859⟩,⟨⟨Z776,Z4103,Z776,Z776⟩,Z1530,Z2220,(R u64 (R u60 Z3269 60) 64)⟩,⟨(R Z985 u81 81),Z1728,Z2383,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R u65 Z19 65),(R u65 Z19 65)⟩,Z995,Z1735,Z2391⟩,⟨⟨(R Z270 u5 5),Z3944,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1157 85),(R u37 Z1874 37),Z2643⟩,⟨⟨(R u12 Z517 12),Z4036,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1341,Z2042,Z2901⟩,⟨⟨(R u80 Z812 80),Z4109,(R u80 Z812 80),(R u80 Z812 80)⟩,Z1539,Z2254,(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3749,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1035,Z1770,(R Z2432 u127 127)⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z3961,(R (R Z375 u16 16) u136 136),(R (R Z375 u16 16) u136 136)⟩,Z1201,(R u101 (R Z1904 u69 69) 101),(R Z2697 u124 124)⟩,⟨⟨Z558,Z4054,Z558,Z558⟩,Z1388,(R u57 Z2070 57),(R u121 Z2938 121)⟩,⟨⟨Z898,Z4128,Z898,Z898⟩,Z1565,(R u101 Z2310 101),Z3372⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3821,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),Z1809,Z2541⟩,⟨⟨(R u65 Z450 65),Z3979,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1231,(R u101 Z1938 101),Z2790⟩,⟨⟨(R Z665 u69 69),Z4071,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u21 Z1456 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3129⟩,⟨⟨(R Z930 u81 81),Z4149,(R Z930 u81 81),(R Z930 u81 81)⟩,(R Z1603 u127 127),Z2342,Z3500⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3903,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1106 85),Z1847,(R Z2588 u122 122)⟩,⟨⟨Z484,Z4019,Z484,Z484⟩,Z1305,(R u101 Z1986 101),Z2813⟩,⟨⟨Z722,Z4089,Z722,Z722⟩,Z1507,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3209 u122 122)⟩,⟨Z967,(R u37 (R u1 Z1677 1) 37),Z2369,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1752,Z2399⟩,⟨⟨(R Z295 u69 69),Z3948,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1168 85),(R u37 Z1882 37),Z2674⟩,⟨⟨(R u12 Z521 12),Z4040,(R u12 Z521 12),(R u12 Z521 12)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2048,(R Z2909 u128 128)⟩,⟨⟨(R u80 Z819 80),Z4114,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1544,(R (R Z2274 u76 76) u124 124),(R u64 Z3288 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1039,Z1782,(R u64 Z2443 64)⟩,⟨⟨(R u1 Z408 1),Z3966,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,(R u37 Z1908 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),Z4058,(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140)⟩,Z1392,(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨⟨Z904,Z4133,Z904,Z904⟩,Z1572,(R u101 Z2317 101),Z3386⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1814,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u12 Z462 12),Z3985,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u57 Z1245 57),Z1957,Z2794⟩,⟨⟨(R Z670 u69 69),Z4075,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1464 21),Z2154,(R Z3155 u127 127)⟩,⟨⟨(R Z934 u81 81),Z4154,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1634,Z2348,Z3519⟩⟩,⟨⟨⟨Z164,Z3907,Z164,Z164⟩,(R u85 Z1111 85),Z1855,(R Z2593 u122 122)⟩,⟨⟨Z502,Z4023,Z502,Z502⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z1997 101),Z2838⟩,⟨⟨(R (R Z748 u16 16) u143 143),Z4093,(R (R Z748 u16 16) u143 143),(R (R Z748 u16 16) u143 143)⟩,Z1518,Z2205,(R u64 Z3221 64)⟩,⟨Z971,(R u101 (R u65 Z1703 65) 101),Z2373,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1024,Z1756,Z2408⟩,⟨⟨Z333,Z3952,Z333,Z333⟩,Z1182,(R u101 Z1890 101),Z2680⟩,⟨⟨Z532,Z4045,Z532,Z532⟩,(R (R Z1367 u59 59) u155 155),Z2053,(R u57 Z2925 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4118,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1550,(R u37 Z2284 37),Z3321⟩⟩,⟨⟨⟨Z88,Z3810,Z88,Z88⟩,(R u21 Z1046 21),Z1791,(R u80 Z2474 80)⟩,⟨⟨(R u65 Z434 65),Z3970,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1221,(R u37 Z1912 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z4063,(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,Z1425,(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨⟨Z921,Z4137,Z921,Z921⟩,Z1579,Z2329,Z3445⟩⟩,⟨⟨⟨Z141,Z3872,Z141,Z141⟩,(R u21 Z1081 21),Z1819,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u12 Z471 12),Z3999,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1256,(R u37 Z1961 37),Z2798⟩,⟨⟨(R (R Z693 u16 16) u142 142),Z4081,(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,(R u85 Z1481 85),(R Z2164 u122 122),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨Z944,(R Z4160 u127 127),Z944,Z944⟩,Z1643,Z2358,Z3525⟩⟩,⟨⟨⟨Z179,Z3912,Z179,Z179⟩,(R u21 Z1130 21),Z1862,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z506 u76 76),Z4027,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1326,Z2011,(R Z2853 u127 127)⟩,⟨⟨(R u80 Z753 80),Z4100,(R u80 Z753 80),(R u80 Z753 80)⟩,Z1525,Z2217,(R u64 Z3266 64)⟩,⟨Z981,Z1724,Z2379,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3696,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1029,Z1760,Z2415⟩,⟨⟨(R Z348 u69 69),Z3956,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1194,(R u101 Z1895 101),Z2689⟩,⟨⟨Z554,Z4050,Z554,Z554⟩,Z1377,Z2057,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z883,(R Z4123 u127 127),Z883,Z883⟩,Z1558,(R u37 Z2291 37),Z3325⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1052 21),Z1799,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z443 65),Z3974,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1225,(R u101 Z1933 101),Z2766⟩,⟨⟨Z648,Z4067,Z648,Z648⟩,(R (R Z1446 u76 76) u124 124),Z2126,Z3105⟩,⟨⟨Z925,Z4143,Z925,Z925⟩,Z1585,Z2335,Z3493⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3898,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u21 Z1086 21),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2579⟩,⟨⟨(R u12 Z475 12),Z4013,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u121 Z1274 121),(R u37 Z1971 37),Z2804⟩,⟨⟨(R u80 Z701 80),Z4085,(R u80 Z701 80),(R u80 Z701 80)⟩,(R u85 Z1493 85),(R Z2169 u122 122),Z3204⟩,⟨⟨Z956,(R Z4167 u127 127),Z956,Z956⟩,(R Z1654 u128 128),Z2365,Z3551⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z3917 u127 127),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u21 Z1140 21),Z1868,Z2632⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,(R Z1337 u122 122),Z2028,(R u64 Z2861 64)⟩,⟨⟨(R u80 Z805 80),Z4104,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1533,Z2221,(R u64 (R u60 Z3270 60) 64)⟩,⟨(R Z988 u81 81),Z1729,Z2386,Z3639⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
