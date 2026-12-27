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
private def s1970206 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925246) (lf 57349) (lf 57349)) (lf 12819243183) (lf 14698569875) (lf 3227943)) (node (lf 10134659219) (lf 101717107974313) (lf 139103322218715) (lf 3506559)) (node (lf 10268893333) (lf 4362592317) (lf 131407143297191) (lf 13422362659)) (node (lf 55528894308389) (lf 114912455598217) (lf 2056403) (lf 13423370312))) (node (node (lf 11074117765) (lf 132504104607913) (lf 990910679573102740) (lf 3277119)) (node (lf 117108257235091) (lf 12685107379) (lf 1826911) (lf 13087473688)) (node (lf 837756402579759250) (lf 1859779) (lf 13282160192310947151912) (lf 116559507521576)) (node (lf 88859811084653856798556166) (lf 1794243) (lf 8389615677) (lf 1032259))) (node (node (lf 13356032135) (lf 1482805) (lf 119311441764553) (lf 3424597)) (node (lf 1237015) (lf 103916399665309) (lf 1008928926708973726) (lf 10469531676)) (node (lf 10551960982613777399830) (lf 7822338331541218279556) (lf 139104127393965) (lf 117659824472116)) (node (lf 2751766537) (lf 16040730831) (lf 1040509) (lf 15772319828))) (node (node (lf 92919001391241) (lf 1396149973036711958) (lf 16846135515) (lf 3391845)) (node (lf 118208171532435) (lf 1564735) (lf 1876069) (lf 10603749406)) (node (lf 15100780697) (lf 127008023044231) (lf 132507057660081) (lf 131953610063926)) (node (lf 1532079) (lf 132506252353741) (lf 3227907) (lf 138553498501216)))) (node (node (node (lf 1204357) (lf 16040452263) (lf 1531274456545771540) (lf 3260715)) (node (lf 10403111059) (lf 101717107875993) (lf 123709890928845) (lf 117657408552976)) (node (lf 12416393365) (lf 12953559225) (lf 1108012517094375590) (lf 15301640227)) (node (lf 125905692598437) (lf 7969930299079227113608) (lf 1728691) (lf 14362894422))) (node (node (lf 7231862348606289805445) (lf 1466419) (lf 1540278906820018198) (lf 3227973)) (node (lf 99516071190661) (lf 12550824091) (lf 69825498701855) (lf 123155503644696)) (node (lf 1286173) (lf 55531042021381) (lf 1958123) (lf 126455112319016)) (node (lf 100616656707719) (lf 14027432133) (lf 139105067180221) (lf 123158724870216))) (node (node (lf 40133852209159) (lf 1387141674136010772) (lf 119311441666201) (lf 3359063)) (node (lf 47830836387863) (lf 106115557138589) (lf 1843297) (lf 117658213859356)) (node (lf 12819095707) (lf 47833655336967) (lf 1957999) (lf 131953475846196)) (node (lf 101716705222821) (lf 13893165199) (lf 1040449) (lf 123159664394326))) (node (node (lf 7379382255801213173892) (lf 105015777091751) (lf 14967070875) (lf 3482023)) (node (lf 118209782210711) (lf 69823216672799) (lf 13134568224772871192612) (lf 117658348077086)) (node (lf 15100747921) (lf 1646665) (lf 1085498367919390896) (lf 13087801408)) (node (lf 11879686309) (lf 132505178546321) (lf 3547567) (lf 15772450916)))) (node (node (node (lf 1597587) (lf 106114751783081) (lf 121510599237829) (lf 3424565)) (node (lf 14161240211) (lf 106115288604825) (lf 123709890863261) (lf 85772107743256)) (node (lf 17044376608787) (lf 1597507) (lf 843849) (lf 16912449571)) (node (lf 125906229502117) (lf 972891882211803272) (lf 16577650871) (lf 15302418532))) (node (node (lf 10134560903) (lf 3691405331) (lf 135804653068439) (lf 3342663)) (node (lf 117108525670533) (lf 33539064504349) (lf 69825364418591) (lf 131951596797976)) (node (lf 12684861595) (lf 112713432342661) (lf 139104396091621) (lf 138549740404776)) (node (lf 127005875364007) (lf 15906480325) (lf 139105000063164) (lf 15772221512))) (node (node (lf 40133852274697) (lf 103915996881045) (lf 123709622395033) (lf 3539287)) (node (lf 47832447049751) (lf 139101174472861) (lf 15101321433) (lf 131951865233436)) (node (lf 12953313437) (lf 127007486189767) (lf 131407143362735) (lf 12214362166)) (node (lf 828759099802173604) (lf 8781650092566125265038) (lf 1024065) (lf 131955757547606))) (node (node (lf 918828892453707908) (lf 135801968320663) (lf 1810525) (lf 3252619)) (node (lf 7896026205551422750854) (lf 106115691372719) (lf 129757741859012) (lf 131951999451166)) (node (lf 1008893188419813520) (lf 4899512329) (lf 1007667) (lf 123158187999296)) (node (lf 11611185293) (lf 8855446076609906966672) (lf 3490073) (lf 131956831289446)))) (node (node (node (lf 9463472261) (lf 106114751766697) (lf 990910679573217476) (lf 3408183)) (node (lf 46731190542357) (lf 864792845361676440) (lf 139103053717661) (lf 98966247473176)) (node (lf 102815008776339) (lf 811075) (lf 827433) (lf 105564391079976)) (node (lf 1026915284316102788) (lf 1679555) (lf 16980598971) (lf 16107044931))) (node (node (lf 11208351879) (lf 12550856883) (lf 9076770979996205891734) (lf 3293515)) (node (lf 7822122132367603810436) (lf 95509714830349899919622172) (lf 123710025162911) (lf 10469269532)) (node (lf 12684861589) (lf 125908377247941) (lf 139104396091565) (lf 12080144436)) (node (lf 1035923583082487942) (lf 8707854109071898083468) (lf 8523833439) (lf 117661971955796))) (node (node (lf 110512261111943) (lf 846776247694688404) (lf 6376104027) (lf 3490145)) (node (lf 100615582834823) (lf 139100905906333) (lf 1013431976714764496) (lf 92369580261406)) (node (lf 12953313425) (lf 127007083520135) (lf 1974385) (lf 117659958689846)) (node (lf 828759099802157192) (lf 132506252353743) (lf 14167666970339222224960) (lf 126458870415456))) (node (node (lf 927828394321764486) (lf 9076626847213796245654) (lf 51132995575837) (lf 3277179)) (node (lf 153933305790484) (lf 105015642808479) (lf 129757741613220) (lf 12080021539)) (node (lf 811043) (lf 110514274869385) (lf 2023651) (lf 131954281152576)) (node (lf 8707709976289488437388) (lf 14698586323) (lf 3195173) (lf 16108052592))))) (node (node (node (node (node (lf 548869) (lf 138554572243056) (lf 548869) (lf 548869)) (lf 16040468655) (lf 8043744303020015894674) (lf 3309863)) (node (lf 10403094675) (lf 101717107974297) (lf 139103053766869) (lf 3309953)) (node (lf 10268893321) (lf 106115691421881) (lf 1108016365720846534) (lf 14227767331)) (node (lf 88255274378863047984037892) (lf 119310502109321) (lf 2056371) (lf 14227767363))) (node (node (lf 11074183301) (lf 132503030800529) (lf 1761367) (lf 3350935)) (node (lf 117108525670547) (lf 12685107355) (lf 53332690001999) (lf 109961363914776)) (node (lf 981871590655615122) (lf 1613893) (lf 876643) (lf 117659019165736)) (node (lf 100617059377319) (lf 1925339) (lf 8389369917) (lf 1597566))) (node (node (lf 1122313) (lf 1387141674136125476) (lf 119311441764505) (lf 3473749)) (node (lf 30238247673875) (lf 139100906021045) (lf 1008928926708908190) (lf 13087506460)) (node (lf 10551960982613777367054) (lf 8412634141899923931268) (lf 8855504637150434525356) (lf 123157382692916)) (node (lf 97318121824421) (lf 14027448463) (lf 8523849825) (lf 131955623329876))) (node (node (lf 110512261177481) (lf 1396146124410372118) (lf 14832853147) (lf 3178857)) (node (lf 118209782145171) (lf 35738356211743) (lf 6778806341) (lf 13087522846)) (node (lf 15100780689) (lf 7896134315035445444742) (lf 132507124990160) (lf 138550679928886)) (node (lf 128655344124076) (lf 132505178579089) (lf 3326211) (lf 15033417824)))) (node (node (node (lf 1597573) (lf 16040583343) (lf 1531270608053633044) (lf 3309867)) (node (lf 12013723795) (lf 106115288703145) (lf 139103322218709) (lf 131951059927056)) (node (lf 14563877013) (lf 12953559217) (lf 1108016365720617126) (lf 15435874339)) (node (lf 99517145063557) (lf 936859236700815496) (lf 1126035161941164210) (lf 15033172035))) (node (node (lf 1105927) (lf 3691421747) (lf 1540282755446259734) (lf 3342661)) (node (lf 117108257235077) (lf 16845856923) (lf 52232909938719) (lf 125354526933016)) (node (lf 10478164998020038606868) (lf 97926681079912863791333380) (lf 1925347) (lf 11275165736)) (node (lf 127005875314855) (lf 14832771277) (lf 139105067049149) (lf 125357748158536))) (node (node (lf 13745036271621) (lf 103916265447589) (lf 123709622493385) (lf 3408215)) (node (lf 47830433718279) (lf 139101174472885) (lf 6510338141) (lf 123155772080156)) (node (lf 10671546511) (lf 56630687948871) (lf 132507192058063) (lf 138550545711156)) (node (lf 97318121808009) (lf 16040845519) (lf 8523620417) (lf 125358687682646))) (node (node (lf 24740957921293) (lf 101717107859607) (lf 14698569883) (lf 3359091)) (node (lf 118209782145159) (lf 96114251527134608856825886) (lf 130307497681093) (lf 123155906297886)) (node (lf 15101075609) (lf 4899528773) (lf 132507124760752) (lf 109964048269376)) (node (lf 12685025453) (lf 132506252353681) (lf 3383707) (lf 131956697071716)))) (node (node (node (lf 106662426886276) (lf 132503030849705) (lf 121510599237781) (lf 3506485)) (node (lf 7748434236364146507923) (lf 864792845495992488) (lf 139103322218653) (lf 86871619387416)) (node (lf 32437673631771) (lf 565315) (lf 843817) (lf 1032227)) (node (lf 125905692565637) (lf 745539) (lf 2056315) (lf 15435874371))) (node (node (lf 11208302727) (lf 12282405043) (lf 9076798002144061571270) (lf 3457353)) (node (lf 117110136348821) (lf 35738221977629) (lf 123710025195735) (lf 138548666662936)) (node (lf 14832345243) (lf 125908377215173) (lf 132507057823949) (lf 11275321384)) (node (lf 127005338427527) (lf 13758931085) (lf 139104999932092) (lf 131954818023496))) (node (node (lf 92918464454791) (lf 846777897163571364) (lf 1008925627905638552) (lf 3277149)) (node (lf 100615582834835) (lf 103915996946589) (lf 15101321425) (lf 138548935098396)) (node (lf 15100797085) (lf 113812943986823) (lf 1080995317913796814) (lf 13087719478)) (node (lf 792726454291169416) (lf 1712209) (lf 925793) (lf 138552827412566))) (node (node (lf 43432789811215) (lf 7010591510958326464662) (lf 51133398294557) (lf 3449251)) (node (lf 1253401) (lf 106115691372703) (lf 129757741858980) (lf 138549069316126)) (node (lf 303139) (lf 12101424440460528091144) (lf 679987) (lf 125357211287616)) (node (lf 15906218149) (lf 1728595) (lf 3522841) (lf 138553901154406)))) (node (node (node (lf 10000343173) (lf 132503030833321) (lf 990910679573217428) (lf 3506487)) (node (lf 46732801155093) (lf 4228358203) (lf 139103053652125) (lf 100065759117336)) (node (lf 120407194820755) (lf 1614019) (lf 925769) (lf 11274838056)) (node (lf 1026919682362613892) (lf 1794253) (lf 16846119099) (lf 16107724912))) (node (node (lf 13355835527) (lf 12282388627) (lf 9076798002144061472918) (lf 3342667)) (node (lf 7822230220957885309074) (lf 106115557187765) (lf 123710025097375) (lf 92369446043676)) (node (lf 14832345237) (lf 125907840311429) (lf 132507057627309) (lf 13087703092)) (node (lf 1035927981531652230) (lf 6375989319) (lf 8523604031) (lf 123159530176596))) (node (node (lf 92919001325701) (lf 846777897163456660) (lf 6376087635) (lf 3514795)) (node (lf 118207768879239) (lf 7084401006900703232156) (lf 106993846205060452603936802) (lf 98966650126366)) (node (lf 15100797073) (lf 127008023109831) (lf 132507192107217) (lf 123157516910646)) (node (lf 10994736881380318609442) (lf 132505178595473) (lf 3162371) (lf 15033262176))) (node (node (lf 11879456905) (lf 9076653869361651826838) (lf 68725718556701) (lf 3416479)) (node (lf 1261021641035644936) (lf 864796144299262110) (lf 1892455) (lf 12214255651)) (node (lf 1351717) (lf 114912455614601) (lf 2023635) (lf 138551351017536)) (node (lf 1433647) (lf 14295916691) (lf 3260709) (lf 16912449643))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107159664) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226791) (lf 1744981) (lf 3326247)) (node (lf 12013707411) (lf 106115288719529) (lf 121510733455517) (lf 9664225296)) (node (lf 14563877015) (lf 12953575613) (lf 1108016365720846502) (lf 14362001443)) (node (lf 99517413531813) (lf 119311039013001) (lf 1859795) (lf 14228676692))) (node (node (lf 13221666949) (lf 132504104607889) (lf 1540282755446358086) (lf 3547567)) (node (lf 117110136283283) (lf 16845873339) (lf 69825498701911) (lf 116558433779736)) (node (lf 981886983952629915) (lf 55531042054213) (lf 1007723) (lf 123156577386536)) (node (lf 96218610196615) (lf 1053962173398220994) (lf 14020088513050138345532) (lf 116561655005256))) (node (node (lf 13745036271623) (lf 1387141674136125460) (lf 123709622509769) (lf 3490133)) (node (lf 47830433718291) (lf 139100906021021) (lf 1008928926440472734) (lf 109961632350236)) (node (lf 10671579287) (lf 8412670172895966150788) (lf 9298240007368015970476) (lf 125356405981236)) (node (lf 92919941079177) (lf 14966972615) (lf 1040497) (lf 138552693194836))) (node (node (lf 110512261243017) (lf 1396149973036613654) (lf 14967070931) (lf 3211625)) (node (lf 100615985488007) (lf 34638576148511) (lf 6778806309) (lf 109961766567966)) (node (lf 15101075613) (lf 8486430125394151096454) (lf 132507124990128) (lf 12214845494)) (node (lf 1417261) (lf 132506252353737) (lf 3350935) (lf 126459138850916)))) (node (node (node (lf 1204359) (lf 16040452239) (lf 1531274456545656852) (lf 3375413)) (node (lf 14161207443) (lf 106115288703129) (lf 123709890928797) (lf 138548129792016)) (node (lf 14563877001) (lf 12953526449) (lf 843877) (lf 1925155)) (node (lf 125906229469349) (lf 972888033719779464) (lf 16577781975) (lf 15033983072))) (node (node (lf 4764803079) (lf 3959857203) (lf 119311441649815) (lf 3211591)) (node (lf 117110136316053) (lf 9224227824150620029082) (lf 69825364418639) (lf 126454038577176)) (node (lf 10478164998020038557708) (lf 117111747322053) (lf 2056427) (lf 15771959336)) (node (lf 127004935774343) (lf 15906513101) (lf 139104127525053) (lf 126457259802696))) (node (node (lf 22541666164741) (lf 103916265447573) (lf 123709622493337) (lf 3473751)) (node (lf 47832447000599) (lf 106115557073053) (lf 1585320401457348688) (lf 125354795368476)) (node (lf 122606218076311) (lf 98531217785703672605851654) (lf 132507192058031) (lf 12080627764)) (node (lf 101716168319113) (lf 14966972559) (lf 1024113) (lf 126458199326806))) (node (node (lf 42333143965709) (lf 105015642841239) (lf 16846119067) (lf 3391859)) (node (lf 6715326495144419672198) (lf 106115691405495) (lf 125909316706469) (lf 125354929586206)) (node (lf 15101075601) (lf 40136939708425) (lf 132506990543024) (lf 116561118134336)) (node (lf 15906250925) (lf 8265082710607389065360) (lf 3375385) (lf 138553766936676)))) (node (node (node (lf 1089541) (lf 132504104607919) (lf 119311307415701) (lf 3522869)) (node (lf 1220629) (lf 833265998702641304) (lf 139103053717709) (lf 10200834072)) (node (lf 50029859676187) (lf 581699) (lf 925797) (lf 98967321215016)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 114248139091603012690067514) (lf 15436636262))) (node (node (lf 13355786375) (lf 12550840499) (lf 8191327264458147414166) (lf 3244363)) (node (lf 117110136283269) (lf 33538661785629) (lf 123710025195679) (lf 10201579544)) (node (lf 103914386186389) (lf 117111478853765) (lf 132507057823917) (lf 100067638165556)) (node (lf 127005875298439) (lf 15906611405) (lf 1139548160517701820) (lf 138551887888456))) (node (node (lf 92919001325703) (lf 846777897163571348) (lf 977398781112287384) (lf 3318163)) (node (lf 118207768879251) (lf 139100905971885) (lf 15101305049) (lf 10470015004)) (node (lf 12953313433) (lf 127008023060679) (lf 1080995317913600174) (lf 109963377180726)) (node (lf 828755251310133384) (lf 123709085573321) (lf 925761) (lf 14362329174))) (node (node (lf 113809185431687) (lf 9076653869361651925158) (lf 68725987057749) (lf 3187075)) (node (lf 1261021641035644936) (lf 106115691307167) (lf 125909249589412) (lf 10604232734)) (node (lf 319523) (lf 114912455614661) (lf 1666398938913718322) (lf 126456722931776)) (node (lf 15906349229) (lf 5839167571) (lf 3522845) (lf 15436071014)))) (node (node (node (lf 11074084997) (lf 132504104607917) (lf 972894631594852500) (lf 3522871)) (node (lf 46732801187861) (lf 4094124083) (lf 8265136760400524181660) (lf 105563317338136)) (node (lf 120409073901723) (lf 1630403) (lf 925737) (lf 13087604776)) (node (lf 1026919682631049348) (lf 1695939) (lf 1135045110511911098) (lf 16912449603))) (node (node (lf 11208417415) (lf 12550824083) (lf 9076798001593970114710) (lf 3375445)) (node (lf 7822230220957683957892) (lf 106115557187741) (lf 122610245099679) (lf 98966515908636)) (node (lf 14832345229) (lf 125908377182341) (lf 139104127590605) (lf 109963242962996)) (node (lf 1384489) (lf 14027448519) (lf 69827243532351) (lf 125358553464916))) (node (node (lf 110511187370117) (lf 1499191) (lf 14967087323) (lf 3539297)) (node (lf 118209782161559) (lf 9298023808194401632412) (lf 15504023779) (lf 100066161770526)) (node (lf 15101075615) (lf 118211393151111) (lf 132507192107185) (lf 125356540198966)) (node (lf 1433773) (lf 123709085556937) (lf 3187075) (lf 15772418144))) (node (node (lf 14026940553) (lf 9076653868811560468630) (lf 105181121531399715726917660) (lf 3441021)) (node (lf 153933305790472) (lf 860289795624386718) (lf 6912794663) (lf 12885426211)) (node (lf 29140078370853) (lf 119310502125705) (lf 2023603) (lf 12885934144)) (node (lf 4228243495) (lf 14698602707) (lf 3326245) (lf 16913358972))))) (node (node (node (node (node (lf 1106053) (lf 16912466044) (lf 1106053) (lf 1106053)) (lf 11745419407) (lf 1531274456545771588) (lf 3244331)) (node (lf 14161191059) (lf 106115288719513) (lf 139103053766813) (lf 109960827043856)) (node (lf 10268876937) (lf 12953575601) (lf 1071983720075411622) (lf 15033172003)) (node (lf 95119098552453) (lf 972891882211819716) (lf 1859763) (lf 14362001475))) (node (node (lf 13221798021) (lf 8855234388183685070992) (lf 1540282755446358038) (lf 3178821)) (node (lf 117108525703317) (lf 16845889723) (lf 53332690001951) (lf 117657945423896)) (node (lf 981886983818403986) (lf 55531042086981) (lf 1941739) (lf 125355600674856)) (node (lf 127005338443943) (lf 6241755205) (lf 139105067180253) (lf 117661166649416))) (node (node (lf 22541666164743) (lf 1387137825643986964) (lf 123709622509721) (lf 3539285)) (node (lf 30238650343447) (lf 106115557138605) (lf 1004422578034032798) (lf 116558702215196)) (node (lf 10671579279) (lf 1630279) (lf 9298226494919463764140) (lf 126455917625396)) (node (lf 101716705222823) (lf 16040714439) (lf 1040481) (lf 14228111444))) (node (node (lf 6198790635083801870468) (lf 11437260579116744491030) (lf 16846151899) (lf 3285391)) (node (lf 118208171532423) (lf 34638307647519) (lf 6778560549) (lf 116558836432926)) (node (lf 12953264273) (lf 8486466157489704943750) (lf 1085498367919390896) (lf 12885450816)) (node (lf 4094009381) (lf 123709085524113) (lf 3416479) (lf 15301697636)))) (node (node (node (lf 1597575) (lf 8781505959783715618958) (lf 121510330785989) (lf 3391797)) (node (lf 12013756563) (lf 101716973658265) (lf 139103322218701) (lf 9664708624)) (node (lf 7969822186296669536392) (lf 869299194305118384) (lf 925799) (lf 16107044899)) (node (lf 125905424130181) (lf 972891882211819656) (lf 16577781943) (lf 15301640259))) (node (node (lf 4765048839) (lf 3557187603) (lf 122609976533143) (lf 3293511)) (node (lf 99516339626117) (lf 1548349) (lf 52232641437727) (lf 15771828248)) (node (lf 10537361557) (lf 125907840344261) (lf 1941613) (lf 131952670539816)) (node (lf 100617059360903) (lf 14832738501) (lf 139105000063196) (lf 13422649416))) (node (node (lf 22541666230281) (lf 101716973625493) (lf 119311307448473) (lf 3490135)) (node (lf 47832446984211) (lf 139101174472877) (lf 15101321437) (lf 126454307012636)) (node (lf 8191210140077751713934) (lf 118211393167559) (lf 132507191861423) (lf 105565330604086)) (node (lf 6789194545579406164104) (lf 16040714383) (lf 1024097) (lf 15772336214))) (node (node (lf 918828892453732493) (lf 105015642742935) (lf 9224371956933029675162) (lf 3506547)) (node (lf 7895918115861830975622) (lf 106115691405471) (lf 130307497435301) (lf 126454441230366)) (node (lf 864778000343957648) (lf 4899528713) (lf 1007699) (lf 117660629778496)) (node (lf 12684992677) (lf 8855378520966094717072) (lf 3408153) (lf 15301853284)))) (node (node (node (lf 4630585349) (lf 132503030849681) (lf 121510330671253) (lf 3359031)) (node (lf 29139004497941) (lf 864792845495894168) (lf 121510330736797) (lf 92369177608216)) (node (lf 120409073885339) (lf 680003) (lf 827465) (lf 100066832859176)) (node (lf 810742502202318980) (lf 1695949) (lf 16980599003) (lf 1925187))) (node (node (lf 10134610055) (lf 12148170899) (lf 9076798002144061571222) (lf 3260747)) (node (lf 6641530511650192507012) (lf 68723570810909) (lf 123710025162959) (lf 86871887822876)) (node (lf 121506572230805) (lf 125907571875973) (lf 139104396091597) (lf 105565196386356)) (node (lf 819750800968704134) (lf 15906480269) (lf 139104060407996) (lf 13422805064))) (node (node (lf 110511187370119) (lf 828761849185206420) (lf 1008925627905540248) (lf 3375457)) (node (lf 100615985504407) (lf 139100905971869) (lf 15101305041) (lf 10603487262)) (node (lf 15100797081) (lf 118210990497927) (lf 1076488969238724782) (lf 116560447045686)) (node (lf 828759099802173576) (lf 132505178595529) (lf 794689) (lf 125359358771296))) (node (node (lf 113811198828687) (lf 9076653869361651925142) (lf 53332555767837) (lf 3219847)) (node (lf 1261021641035644936) (lf 105015911309471) (lf 1062975421309026468) (lf 11274616867)) (node (lf 417827) (lf 119310502125765) (lf 2056439) (lf 15772155968)) (node (lf 15906218125) (lf 14430150867) (lf 3522847) (lf 16107044971)))) (node (node (node (lf 13221568645) (lf 132503030833297) (lf 990909030104334484) (lf 3277117)) (node (lf 99516071190675) (lf 12819341499) (lf 9298167940976811278492) (lf 10201096216)) (node (lf 120409073868947) (lf 1728707) (lf 598057) (lf 109962437656616)) (node (lf 1368103) (lf 1794255) (lf 2072701) (lf 16913031292))) (node (node (lf 13355901063) (lf 837769598330101906) (lf 123709622509781) (lf 3391829)) (node (lf 7822230220957885309060) (lf 139101174472891) (lf 122609976598687) (lf 105563585773596)) (node (lf 1302559) (lf 8412670172896167502018) (lf 139104127590573) (lf 116560312827956)) (node (lf 2751782921) (lf 14966989007) (lf 14093884496544365527102) (lf 126458065109076))) (node (node (lf 110512261111941) (lf 1396149973036711974) (lf 14832853203) (lf 3342691)) (node (lf 100615985488019) (lf 9298010295745849426076) (lf 1053968771944571074) (lf 105563719991326)) (node (lf 12953297049) (lf 127007486173319) (lf 132507191877809) (lf 126456051843126)) (node (lf 1532077) (lf 132505178579145) (lf 3195139) (lf 131956428636256))) (node (node (lf 7674638247921714299016) (lf 106115288719541) (lf 123709890978005) (lf 3383707)) (node (lf 153933305774088) (lf 1581121) (lf 131407143526599) (lf 1597475)) (node (lf 29139809902597) (lf 119311039013061) (lf 2056419) (lf 13422362691)) (node (lf 11879702695) (lf 14430134419) (lf 3162407) (lf 1032299))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1092292c5250b29 0x1d821a5c34b0946 0x9ea251c75f0a1e 0x9da139c2730afa) (w 0xfd4213427b8466 0x198633d86608b2b 0x17b42f586490855 0x10aa405c0fd1013)) (q (w 0x26c122480d894e 0x19fc324480f8456 0x204e33f86169023 0x3e413088158bda) (w 0x206604d88178456 0x206e2be85870a09 0x1fa40ec0cd01f1 0x1c61d2807100ea))) (q (q (w 0x106c29880250685 0xfe42cb85af0832 0x207e041812080eb 0x20442f6412f825e) (w 0x109a411c4271043 0x160420d48258ae6 0x8ac13048278b5e 0x73412a482981a2)) (q (w 0x344214482b84b2 0x10d42bd843a905b 0x10ee25b834f086b 0x2d4417c3350839) (w 0x20ce04b82449063 0x1d12406c0c91019 0x20d63a4874b0a62 0x1f0c3e285310f79)))) (q (q (q (w 0x20e62bb85ae906f 0x1dec41dc15d0de5 0xa3438c483d8fc2 0xbd40f1483f851e) (w 0x2b420d42f585de 0x192433f863c9083 0x5ac0aa86ea8c93 0x210e324840a8cff)) (q (w 0x211e1fa8845884a 0x19ae2f5866b0ae9 0x21263d4844f0f75 0x2124228844d0f49) (w 0x184633986109093 0x212e3d484490f91 0x212c22384510f4d 0x212e33d863e888f))) (q (q (w 0x1d3a426c53109e1 0x1c5a427c7190512 0x213e42782870522 0x1a6c34b82850d39) (w 0x185c12f484f909e 0x21462f5860c84bf 0x1962429c3550a11 0x214412f46598cb6)) (q (w 0xd5421c425f848e 0x1906339864090a3 0x20fc34b828b0d39 0x215619684188ce7) (w 0x1f5a42bc3570869 0x15f412a48598a1a 0x217610c81e290b7 0x91a42fc32d0841))))) (q (q (q (q (w 0x14c42db48618456 0x1cdc148871490c7 0x634129483f907e 0x182c32a863890cb) (w 0x9e2305c1db072a 0x8dc12a48678352 0x8841874869814a 0x21b61ab801290d7)) (q (w 0x106a437c2cb0b65 0x8ac12f487187ee 0x21ce02081d484bf 0xbcc43ac1a904e5) (w 0x21e616b85b290ef 0x106a43dc59903c5 0xea41c7487d8932 0x7a40f1487f871a))) (q (q (w 0x220e33d860e9103 0x221624d85370b6d 0x1914443c65b0c25 0x1ac428a86aa9113) (w 0x223611d80129117 0x1912447c1a304e5 0x5ac39b46458cb6 0xc7443648918e86)) (q (w 0x1f240b5876e90db 0x225611081d89127 0x225e0b0815f0ee1 0x11ba44cc5310ac5) (w 0x123c26c489b8b2e 0x227e2988564913b 0x75a450c5730815 0x124c43c48a3835a)))) (q (q (q (w 0x229e1e38556914b 0x9e2454c3b10ac5 0x6ac2c78359111a 0x8640c281d8911b) (w 0x14e410d856c8433 0x9842f386189157 0x2184456c22b0c1e 0xf410881d6915f)) (q (w 0x22c11a80f103c6 0x1b8c00948b18432 0x36406980128dc7 0x22d611081d69167) (w 0x22ce3d188b30ec9 0x217a308c6110cf9 0xccc27a485f892e 0x22e62cd858a916f))) (q (q (w 0x178245dc5730489 0x178600286070ce2 0x13c427a81f30a89 0xb0c16a81e2917b) (w 0x18d63388634917f 0x13ca460c53d09e1 0x16642c548c38a7a 0xb640f148c5847a)) (q (w 0x17942f142c5858a 0x178e11b809285b3 0x13c22f2c2390b15 0x193a463c4070646) (w 0x232630d864f8cb6 0x162a465c23903c5 0x27420448cd8b2e 0x7b42b148cf88ee)))))) (q (q (q (q (q (w 0x232421548d18ad6 0x158c468854691a7 0x7fc0e381b691a3 0x235e464826291ab) (w 0x1af22f9c5e90be5 0x190433e46bd8132 0x8140ff830e8c83 0x15ac1d685468cfb)) (q (w 0xf4c2b548d98aca 0x237602780fc91b7 0x9da46fc3fd1171 0x94a465c1b11196) (w 0xa9c2c548e18466 0x78c465823911c7 0x17a430e48e58362 0x239e0d381e28c3b))) (q (q (w 0x1852474c09b10c1 0x17840ed45e98bd2 0x181e30381da8bc3 0x185638f81ab0ea9) (w 0x78a475c2bb03c5 0x1ddc35f82d30582 0xb4e1ff88c48583 0x183e307867b0bdd)) (q (w 0x91a462c1ef04a9 0xba440c48ed8136 0x19a431948ef818e 0x19a604d86bc8c67) (w 0x103211fc08f047d 0x13ca2f3c5e70c7e 0x31c132463f8a7e 0x23c642585ee8d7b)))) (q (q (q (w 0x23d607f88f38816 0x176e2ee85db0009 0x18322eec2e90d79 0x208421446bd9022) (w 0x23de1fa80cd103a 0x23e620488f101f1 0x99247dc2390559 0x32436e48fd85c6)) (q (w 0x2406307824691ff 0x13d2481c22b04c5 0x185c1314905867a 0x221c12245eb8bd6) (w 0xcf421046178be2 0xfec11d858a910f 0x1d3c0d58718920f 0x242e1fb84369213))) (q (q (w 0x243615582a90b15 0x99e13388c90851 0x1072475c2c711d5 0x4640a7490f87ee) (w 0x99a488c2f701be 0x3da133c2e901a2 0x11ec20449139042 0x44c08a860a922b)) (q (w 0x2400380ee8227 0x182e25b8432822b 0x245e1fe84b30865 0x164407183ff0871) (w 0x10f426884389233 0x1654324840889a3 0x246e04a82548c93 0xaf615e82cd03c5))))) (q (q (q (q (w 0x77c11a819904a5 0xfc0208278859b 0x247e1e38554923b 0x1692490c4dd0a09) (w 0x12c437946418c82 0x952491c7d3100e 0x6c413a49258b06 0x24a62e086b4924f)) (q (w 0x2e2495c5c10d65 0x342d9848b0926 0xbb40f1492d800e 0x24c626a8436925f) (w 0x1ac2499c43f1215 0x7412d49358b8a 0x24ac35a49378036 0x147c28987ac9273))) (q (q (w 0x24f629885b09277 0x1f123fec5b10ff9 0x17043b2493f8b82 0x80610088809283) (w 0x1072440c0350a11 0x161c1294943815a 0x251e2c38256928b 0x15aa4a4c3f71285)) (q (w 0xb64002494b87ca 0x4b4035811285b3 0x12cc21a406b8256 0x13742c685088227) (w 0x80617682008257 0x253628e85190fd5 0x9e24a7c5c10f8d 0x17144034951836a)))) (q (q (q (w 0x25560ca825692a7 0x9e24abc20904e9 0x816119827b040a 0x78a4acc3d90ad5) (w 0x256e2bb8599040a 0x9ea4aec5c10ef5 0x17143bc495f8b1e 0x2316462825692c3)) (q (w 0x258e004800701e1 0x6624b2c2a50b15 0x259e12b841d0666 0x2e24b4c3e5071d) (w 0x106a4b5c00d000e 0x17143a6496d8916 0x14cc19784f092df 0x25ce2e0874c92e3))) (q (q (w 0x25d616782bf03c5 0x1d224bbc5c10e95 0x27448a496f92de 0x25e626e8502922b) (w 0x17da324c3f50c91 0xd644b445f78c4a 0xe5431a862892f7 0x175440246298656)) (q (w 0x175440146358b92 0x14743d9497d8ba2 0x15fc27b497f8a3e 0x17344a949818b5e) (w 0x8cc11b80f092a7 0x1676296859c81e3 0x154a2abc5290aad 0xc741b345538a52))))))) (q (q (q (q (q (q (w 0xd9618e836486cf 0xd8a26fc32109bd 0xc6c19f4363863a 0x100e18f8402867f) (w 0xd021a2c31b0689 0xc6c1a143418636 0x10ee222843a8687 0x150a2aac5290aa9)) (q (w 0x149c2a245438a4e 0x151e29385468a8b 0x8fa453c529114d 0x110c4a4423f8552) (w 0x247e294891e9293 0xcaa0d0c1750341 0xc541a6432b8626 0x136e29184da869b))) (q (q (w 0x21da0c1c1730305 0x164451487781ca 0x86614582189147 0x232a47ec0d111f9) (w 0xe8403a48cb8b1e 0x223618e888c80eb 0x1c2472c58f11c9 0xa2c4584071801e)) (q (w 0x162ef80049163 0xe520edc60903b5 0x18e41ca45df8c6e 0xe5631d83948c13) (w 0x15d226dc65f09b5 0x19bc2ba46378cda 0x149633c85248aeb 0x17c231bc67b0c6d)))) (q (q (q (w 0x18942fa45f18cb6 0x17fe33a85fe8beb 0x122fcc6770bf1 0x19c430040058cee) (w 0x17ee33385fa8c03 0x177a0edc66703b5 0x195431745df8cce 0x182632a86088c4b)) (q (w 0x18122fec6230bf9 0xe7400946058c46 0xc7e18f8012873b 0x4a18dc31b0025) (w 0xc4400946238dfe 0xc7618e80128623 0x4a190c3210025 0xe8400943998732))) (q (q (w 0x18be38e80128743 0x4a31cc7910025 0x1e14009463b8f02 0x196e3b480128cab) (w 0x4a32fc79f0025 0x1e6c00946678f46 0x19be3c480128cdb 0x4a338c7530025)) (q (w 0x1a8400946758f2a 0x19e63c680128cef 0x4a33dc73b0025 0x441d240138d86) (w 0x2e00583a48023 0x21da007c00f0749 0x5e426d43a5850a 0x1a86465827289b7))))) (q (q (q (q (w 0x1c203ac39b00e9 0x8cc4584071800e 0x364069865a8d87 0x1c7602b897a8dff) (w 0x10841fd8335063d 0x1eaa39dc48b0836 0x17823a9c51f0a32 0x9140bf822f045a)) (q (w 0xccc1c8417f8492 0xcdc1c8422d87ca 0x34c18d45e187ca 0x344130476981b2) (w 0x163c28442e385c6 0x9823c2c1ab0f03 0x86c16d47898c3a 0x16dc2d7856d0b32))) (q (q (w 0x14d416e478d8a62 0x96c12b84f3046a 0x16ca16ec18d128e 0x16043c8c54303ea) (w 0x209c20d84210762 0x8dc12b47958916 0x12ac304479b831a 0xc741c64609895e)) (q (w 0x1e7e06980d90ed2 0x1e8e119818b04ad 0x21de3a485150e89 0x22c63f785151009) (w 0x232e3ae85150ec1 0x260e3db85170fdd 0x261637685170dc9 0x261e28a851b0f55)))) (q (q (q (w 0x26263ae85170ea9 0x262e3de85170f49 0x17444c6c5c9100d 0x1fb428a8802931f) (w 0x143428a87f09323 0x1e463c885ae9327 0x1d124cac3d909b1 0x1ed24cbc73d0a2e)) (q (w 0x94a4ccc7ed0a2e 0xb3411a899b8046 0x2676478840c859b 0x7cc2a1499f81fe) (w 0x16c42d98253076a 0x9124d0c5770afa 0x2286441884b1142 0x16dc2d981ed10f5))) (q (q (w 0x8c0f9819883db 0x16cc2c1825304aa 0xb3412a487b8b6e 0x160421c42cd846a) (w 0x269611882609347 0xbcc37a40c38186 0x9fc47049a78eca 0x10242b982609353)) (q (w 0x17bc2f6884b1026 0x16ca4d5c0c701f2 0x2d418849ad8b32 0xd4c1c449af814a) (w 0x26ce24a88549363 0x2c00780110cb5 0x2c0078666936b 0x31c13049b79002)))))) (q (q (q (q (q (w 0x215e07388569373 0xa6c17581db0c41 0x188602180f485d7 0x101e18b8313080d) (w 0x26ee2c683550865 0x26f6119827f04a9 0x26fe1fb8441086d 0x27062948209117d)) (q (w 0x270e07580e30cbd 0x201a4e2c2cb1379 0x27262e389c78b9e 0x272e13f82cb11c1) (w 0x273612c85830b65 0xe2a4e7c3550a05 0x9c18d49d187d2 0x27560d8827c93a7))) (q (q (w 0x1fba4ebc5390331 0x3c31c49d98b8e 0x214231cc00b0022 0x197a4edc3f70882) (w 0x171c3be49dd816a 0x27862e387b693bf 0x78a4f1c5c70f8d 0x1ddc4da49e5842a)) (q (w 0x277e2eb89de936b 0x279e2eb85cf0ef5 0x27a634782251009 0x127a4f5c0c704c5) (w 0x9524f6c41d075e 0x4418e49ef8452 0x27ce28c89d893e3 0x27d62a681b10a09)))) (q (q (q (w 0x44005800f0cdd 0xbc418747cf8f9e 0xbcc18749f784fe 0x171c3ea49f984fe) (w 0x294462896693f7 0x10e24b3c831046e 0x27f62c8835701d6 0x27fe22083f71375)) (q (w 0x3f607e88150bb9 0x1424281820903c5 0x16cc29c857f0b32 0x31c07e48158b6e) (w 0x28061aa838e81fb 0x106c20e83af0685 0x281600480a51407 0x142a503c5990b61))) (q (q (w 0x14e42d84a098a9a 0x28360f188bf1417 0xd0a507c00f13a5 0x212c2054a118016) (w 0x200400889b69427 0x285604c89aa936f 0x27c24f2c21d13c9 0x19b24f8c34f06ae)) (q (w 0x285e3fc8011001e 0x20c250cc0a50639 0xcc41c84a1b87ee 0x21fc1a2838c943b) (w 0x140c10481b6943f 0x21fc1f84a218a12 0x14ac26f43f1871e 0xe3c00f838689bf))))) (q (q (q (q (w 0x288e1a283868a57 0x952512c0a50839 0x3ac21a499b9336 0xffc18f4a2786ae) (w 0x249e17c89269453 0x94a515c0c70dd1 0x15f42d8899b13ae 0xec41a14a2d8aee)) (q (w 0x28c60bd81d2945f 0x1cba519c1a304e9 0x17243994a358b8a 0x28e626785b2946f) (w 0x254251dc5310b5d 0xcc44049518b1e 0x28f6299856c9103 0x1cba51fc5c70e65))) (q (q (w 0x6e2520c7270a2a 0x290e02082090a02 0x1652522c057063d 0x14443944a4781a2) (w 0x28b44d04a498e3e 0x176c313832a945b 0x189e46281988bb7 0x13ca462c3f9083d)) (q (w 0x1cba525c5350322 0x13742794a4d8a36 0x255e1058956949f 0x6e2528c3f70871) (w 0xfdc20c4a53807a 0x112c199841894ab 0x29660ff81b894af 0x8044704a5b84e6)))) (q (q (q (w 0x238624585b68403 0x136252ec3e50ad9 0x102252fc4b707aa 0x10a222cc45908b6) (w 0x144342445b819a 0xc541e983eb06e6 0x27dc49743738626 0x16cc3ce43d3861e)) (q (w 0x1064012841a925f 0x26764ce80f893ef 0x274a530c5f301f1 0x298e12d8255046e) (w 0x1032532c09701f1 0x116a533c09908ee 0x912534c317062a 0x171c3d04a6b9112))) (q (q (w 0x29b40b5878a94db 0x2106226884094df 0x1e74538c5c10f41 0x29c4437879c94e7) (w 0x136253ac46308da 0x16ca53bc3e5088a 0x191c2f4880f055e 0xc4c18b809b0816)) (q (w 0x20c01280b694f3 0x118c235841b0832 0x29f622d878694f7 0x18344088a7b087e) (w 0xb443608097048a 0x29e43c185b3055e 0xc5c18a8a710f3a 0x1ce4115846308da)))))))) (q (q (q (q (q (q (q (w 0x1d44537869f14ea 0x2c419a842094eb 0x29ee536878a94f3 0x145c3c74a7594ea) (w 0x17243d04a7f8a62 0x2a0e2ea87989503 0x1dfa542ca810ecd 0x29d45424a8787ca)) (q (w 0xc5c18a882c94eb 0x2a261a88502905b 0x273a545c5d10f39 0x2c1884a8d8b1a) (w 0x2a461ec8a8f8022 0x49a549c09d0489 0x1c6a54ac2a30592 0x29bc5424a978a32))) (q (q (w 0x2a662c6843894df 0x16341aa84dd1441 0x14643bf87930f1e 0x288638d851f0a26) (w 0x16da54dc1f3032d 0x1940874a9d85a2 0x21462c68850953f 0x2a42550c2d10b65)) (q (w 0x62c1884a9187c2 0x2a8e12a825b046e 0x2a960c6828b04b5 0x29ea553c4ef083d) (w 0x8d411b8127114a 0xb2c53a82590b06 0xc440c58a969553 0x9541458a969557)))) (q (q (q (w 0xb2c3c78aab011e 0x2ab6199841c9557 0x1664557c15d0249 0x2ac62db85b10926) (w 0x1c6c298851d0f31 0x2acc5588a7a9567 0xb2c5548aab154a 0x266a554ca7314ea)) (q (w 0x116c3c38a210516 0x49c31e82a91022 0x2a543c180af0816 0x25404189af0622) (w 0xc4c18b83151552 0x1d44537869f14ea 0x164c2d0892e815f 0x18f42f4866b048a))) (q (q (w 0x2c43c1840b0c8e 0xc4c18b8135026e 0x29ea09ac0950632 0x29c43ce85b30916) (w 0x49c05d82a30556 0x20c39c822b026a 0x29d404183110ea2 0x3b209ac0af14de)) (q (w 0x27fc4288089029a 0x14343bf87930882 0x4de1fb8a6f0a2e 0x1dfa0a6c2d114e5) (w 0x24be22582a98a2e 0x112c510ca7f0efd 0x171c20d87990f16 0x16dc3d085810b8a))))) (q (q (q (q (w 0x29c43ce84990b66 0x2884413414d829a 0x1e64245892f0e76 0x1e5239dc78f14f6) (w 0x15642e9878b125e 0x29f239dc78f0e76 0x9143068811026e 0x25c39d879d056e)) (q (w 0xc5c18a814d0d82 0x1d441158a6f0d3e 0x4d43c780af0e72 0x4de2958a22826b) (w 0x29741f284450a6e 0x8841aa8a7b029b 0x1e743cc877f0f26 0x1c6c28a85170a1a))) (q (q (w 0x29a428c85a10f0e 0x17a4408866b101e 0x26c20586470c7a 0xc5c3c781350f06) (w 0x29bc34f83190626 0x2bc39c87510456 0x19ac31e8406826b 0x238423885930f06)) (q (w 0xc6418b88630b62 0xb4455744078a62 0x17043ce84070546 0x1ce43a8822b0f42) (w 0x4d4536878b015e 0x17143d040af94ea 0x2be05781358f32 0x1d9a1b9c373150d)))) (q (q (q (w 0x1e2432844079516 0x2be0578a848e77 0x19aa3c4c66109d1 0x164e18c83170b26) (w 0x1e5621b83c50871 0x1072497c22b1371 0x106a4dcc41b075e 0x1e5c54849ed93da)) (q (w 0x24be174892e9443 0x288e219803f086d 0x10d2538c3b10a85 0x3c0738a7586ba) (w 0x34249848f0246 0x2a1e29884f294fb 0x102a545c03d0871 0x2a4618983170136))) (q (q (w 0xd0a54ac24b09e5 0x75a554c5310a6e 0x26ca555c0550522 0x49a557c3f70882) (w 0xe42093c59908da 0x574090446d87ae 0x1d9c558c5b30546 0x29b43c5848b1502)) (q (w 0x2ace057800d024e 0xc5c04c884314d1 0x5ac34f48438626 0x1e0c54286c11086) (w 0x29b43c587511566 0x2a040b2876694d3 0x29b43c58a691567 0x11a425c812294d3)))))) (q (q (q (q (q (w 0x48415185b2956b 0x340938ab0956f 0x118c26a8a7c824f 0x1e5c0b28ab5024e) (w 0x29a43c38a85001a 0x2be536878b015e 0x49e2bb85811445 0x1e840b585c90ecd)) (q (w 0x29a611586368f17 0x1e6242bc4b910ad 0xdce3bf83730a36 0x29ca536c22b0489) (w 0x2acc36040af815e 0x1e1c3c1884314fb 0x210e3a884450896 0x264558c1650d81))) (q (q (w 0x1e0c18983170816 0x2ad6110856c9567 0x147c3cc871b14fe 0xdce31983730a36) (w 0x1932319c77f0c86 0x10fc3c3845b06e6 0xc5c18a86331566 0x1d9c421877f0ea2)) (q (w 0x1a7a1b9ca731502 0x25a21b9c3730f16 0xc441a081d50082 0x27c05480ad020e) (w 0x13d41d8853105ba 0x584147818d09e6 0x17443b342dd82d6 0x158a321c16b0c67)))) (q (q (q (w 0x14c445f8a5d0406 0xf94321879d10c6 0x147c3bf46438f2e 0xb74321c71b0c86) (w 0xd418f42dd86e6 0x22dc00e838707f6 0xf94116833314ae 0x3e2326c51f0efe)) (q (w 0x1e2e189831711e6 0x1a1404c804f11e9 0xc5c0a9815b0d82 0x26453e46858626) (w 0x1a1437080c70f16 0x18ca326c64d0f06 0x1e2c04c86c102ca 0x18ca342c751018e))) (q (q (w 0x18ce34286e102ba 0x7640e8803300d1 0x1d9c110816d0516 0x1e0c45b89050ba2) (w 0x13cc298879d0c66 0x1a7c326871b031a 0xb763a8837305ba 0x29ca319c00f1441)) (q (w 0xb742bf84eb0b5e 0xe44032864289d7 0x13ae1b983e509d6 0x13ac321c5110efd) (w 0x13ae16e84dd0f26 0x1b0414582d7080d 0x25404c825704b2 0x31c25c86e0880f))))) (q (q (q (q (w 0x101c47b878b0f0e 0x144c26c871b031a 0xc54288877f07ca 0xb7426e87930b0e) (w 0x1d441b984eb0d3e 0x1e0c52b8642880f 0x161426e8793080e 0xffc04942dd85ba)) (q (w 0x101e06a809f046e 0x20b434f81570dc1 0x13ae18b831508b6 0x25ec321c50d0f25) (w 0xd9c1e284d88c9b 0x20b61108a848d0b 0x14bc2808a3109d1 0xc641898a5d0ad6))) (q (q (w 0x25a4416868507ca 0x192c33084230c9a 0x13a654b83e509d6 0x13a43c38a010c85) (w 0xfec20d44e987ca 0x15b2326c9af0c87 0x19341a283b1105a 0x7c1f280590622)) (q (w 0xdcc16e878f09d2 0xb743c78a970ea2 0x1e1c066880a8623 0x1434250879306aa) (w 0x10c032869f09b2 0xc4454b8391070e 0xdcc3a8831507ca 0x1e3c15482dd0f1e)))) (q (q (q (w 0x4405c42a985ba 0x122c2408aa31336 0xbf40ef82350a8e 0x15342a588eb061e) (w 0x15b42b588a3076a 0x5740b282210516 0x2a1426b879702d6 0x14643bf87930e36)) (q (w 0xaa427085170a1a 0x16c42cc89e485bb 0x1e7429882cb0ada 0x2a043b387a10b82) (w 0x1e5c26b82dd0f1e 0x3c54742a98552 0xc462988a0685bb 0x13a61ec87970c65))) (q (q (w 0x29d216ec79705b9 0x1742f0463381b6 0xaa615481348bc3 0x13d2326c3fb1559) (w 0x12cc44d466189ba 0x1e6449e878e8d0b 0x1e1a405c51b0a2e 0x1e4c0328a0109d6)) (q (w 0x1e3c28c850d0e36 0x202c3bf893d07ca 0x60c2fd85248e37 0xc28a851d0b8a) (w 0x10c07f40038726 0x116c3c383939402 0x191c2f9871b0d3e 0xc4c18b83150816))))))) (q (q (q (q (q (q (w 0x1e3c28687930f06 0x202c3bf83e5127a 0x1a7c0b086c08a4b 0x14922fdc09b013a) (w 0x102c31e88110b26 0x8ac18983170bf6 0xdcc15487830e72 0x29ac20545258ea2)) (q (w 0x2a122fdc313062e 0x17ec04e86c105a2 0x1d441158525055e 0x29cc3c182a90e72) (w 0x2182360ca830a4b 0xad42f4866b0006 0x191c31e82b70562 0xc5c04e840b0bf6))) (q (q (w 0x2ac411583190626 0x14943cc86c10ece 0xaa439c87510f06 0x13ac35e82448007) (w 0x25b43c382af012a 0x1e742cb86850b66 0x2bc1fc87a10b82 0x1ce43a8822b06e6)) (q (w 0x15aa057c0030552 0xb7410a82b18a9e 0x16cc1d8897509d2 0x15aa275c7970b5e) (w 0x13a416e84d90796 0x91415785b70762 0x16642c989e50c1a 0x25b420c809509d6)))) (q (q (q (w 0x99a275c22b0f2e 0xc14370820f033e 0x153c26c84bb079a 0x25d427482dd042a) (w 0x16bc2d987870a6e 0x1d9c275858107ee 0xc542e085c90f3a 0x1e8411583170f2e)) (q (w 0xaa439c8373015e 0x29ca057c0030ea2 0x4d400180af0916 0x2be511831c8007) (w 0x16ba09ac351070d 0xeb420c82678b02 0xd5428542a98752 0x2544f742dd8b1a))) (q (q (w 0xe0018a7a862f 0xd3c1eb8333070d 0x13a62a7856486e7 0x10d402b83bf0711) (w 0x110c43844eb81b6 0xccc52a4525815a 0x17ee1fe84368b27 0x13c235ec58509e1)) (q (w 0x1b062c284f51536 0x752370c3e50721 0x284326471b8356 0x1d462c8827c8e73) (w 0x10623bfc0650721 0x6ac13c47838916 0x1e3e05682568f0f 0x1e4e00f8025021d))))) (q (q (q (q (w 0x242a3cbc39b0985 0x2b44e247998b22 0x202e10581e28f3b 0x95a416c23304ad) (w 0x2972421c18d013e 0x65a438c5350436 0x46415641f183e2 0x226e14082548233)) (q (w 0x20b6140818d1059 0xd12479c2211145 0x23d61c3852b0762 0x25d2485c09b1039) (w 0x14c449e8565042a 0x27be4128262935f 0x3c00580110ca9 0xd8451447c18f82))) (q (q (w 0x281e2c68435086e 0x94a510c2030aa9 0x2172514c18d046a 0x84c2b2485d8422) (w 0x28c62db82c50a9a 0x29560d3821303ad 0xd9a539c58f04e9 0xe1c1c883c7006a)) (q (w 0x9420b834494eb 0x141c2c6836294f7 0x16344ed4a7d8a0a 0x17962c785e493b7) (w 0x1e1253fc027032d 0x4433b4a8189ba 0x1abe357800b001e 0x1a1624083fd0d09)))) (q (q (q (w 0x2a0e1ea83dd001d 0x2a16288851b0fe1 0x204c066882504c1 0x2c50b4a8f9022) (w 0x640e74a178ff2 0xb442d840198042 0x122442a4a978afe 0x219e075886690ab)) (q (w 0x286a551c5d10df9 0x17343874a1b8882 0x2ace2e087129563 0x1c4a55cc5c70e25) (w 0x2af637e8abb8b92 0x1e8e14080a90f45 0x1c1a55fc5c90df9 0x2a8c3884ac18b8e))) (q (q (w 0x137c4714aa391d6 0x1c340c2818d03c6 0x8cc14f825291c7 0x2acc3884ac38502) (w 0x94c16a8aa29567 0x21c4718ac303c6 0x6ac13d82050e1a 0x238e140823304f2)) (q (w 0x2b0c0f181eb1335 0x188c0c5801b03b2 0x81413d81a911c6 0xa04119870d04f2) (w 0x62c00d81d483d7 0x9441008abc840b 0x188c01881d503ae 0xa04386826f040a)))))) (q (q (q (q (q (w 0x174438842018102 0x1c2438784f90a62 0x1c4213dc50d0a1e 0x1bf44e582211562) (w 0x9400d81d904f6 0x6ac311870b0316 0x2041008275007a 0x7ae140823303d6)) (q (w 0x1bf411085c50e1d 0x188c01881d70b92 0xa040408271040a 0xf4a0f5c1eb0e26) (w 0x6142e2870f0442 0x1c4c140870d04a2 0x23ac178888e8403 0x8cc386820104a6))) (q (q (w 0x1c4c55f81eb0502 0x1bf44e28ab283d7 0x2af20f5c1eb1576 0x113c418420185e2) (w 0x9460d88920840b 0x163c0d8820104e9 0x144c38542018466 0x8060f586f70402)) (q (w 0x806100827f1579 0xc44279819103c5 0x80438688bf0a62 0x1c2426e851d0e1e) (w 0x1bdc289870b0a32 0x2af20f5cab303d6 0x122c292420182d6 0x9ee2988a4e84e3)))) (q (q (q (w 0x1444384870b031a 0x4431143d38a2e 0x1c3a471c00b001e 0x25ea1e9c51b07a6) (w 0x1c2c387862300b2 0x143428a80a50dee 0x286c384896d0a32 0x112c245859307ee)) (q (w 0xf4c28f86f68c47 0x1bdc145886487a7 0xc8c3c4861890cb 0x295c3c182630e12) (w 0x14bc3828581019a 0x2384225862310de 0x5cc0bb81750916 0x1bec100869502f2))) (q (q (w 0x2aec37e82cb03d6 0x15aa0bac3d30e02 0xf9429c830f1016 0x1bdc387828b10ba) (w 0x1c0438685190a2a 0x166416585b707a6 0x5e655d86fd10de 0x14c4387851d10c9)) (q (w 0x16dc2c181790e12 0x2aec37e82cb10de 0x21740d381d082f3 0xa2c0c68a2903c6) (w 0x147428786f70e16 0x1c34298853f0e1e 0x85452e46238596 0x78c37b851d0e1e))))) (q (q (q (q (w 0x16642798191031a 0x1c3431185b10afe 0x1c0455d86fd0596 0x26ac36b43d387a6) (w 0x884187815d05c2 0x145437b870f0516 0x2641e987090a32 0x5e423884930d72)) (q (w 0x1bf416581750e06 0x1a540f586fb1576 0x64431f41758402 0xfdc2208aac82f3) (w 0x5d455c870683d7 0xf4e26e89ce82eb 0xd02311c18503a1 0x5d455946f78762))) (q (q (w 0x1bee0d38a0882eb 0x29f23c4c3fb12cd 0x28a2405c507077a 0xd8a432c28b0576) (w 0x24863c28505078e 0x1c1a4b3c18703b1 0x1a54100cab90402 0x25c4808a6492f7)) (q (w 0x1b5c06481650d72 0x1be40b9817702ba 0x1bf4560897b02ea 0x163c12846d78b92) (w 0x1b5e36b871284a3 0x155a471c70d11c5 0x24062b2856d0782 0x1bf24bdc0270681)))) (q (q (q (w 0x171c2e4870702ca 0xf842b649cf8e26 0x153c0f14a098a6e 0xf642b6856b0a72) (w 0x1bf44f28a0911c6 0x1c342e285c90e1e 0xe4a50dc5970b32 0x1c04385844507ca)) (q (w 0x28ec38485170a1a 0x184c2f886d70e0a 0x91c2e387071436 0x1714387817302ee) (w 0x1a544e786b9012e 0xe4e0ba86f90402 0x10c1b883910e01 0x91c30985f101fe))) (q (q (w 0x5cc0ba86f902ee 0x26ba53ec32307b2 0x145c38587090a96 0x29f422287010a22) (w 0x120438188e3081a 0xe4c238848f0916 0x17142e4870f0dfa 0x1c342e387071436)) (q (w 0x184c32286d70e0a 0x273c35c8097048e 0x1be40bb82010d2a 0x5ce389817302ea) (w 0x5d61fb843f12d9 0x1c420bbc2d11109 0x5ce38985c102e6 0x136a100ca6f0d3d))))))))) (q (q (q (q (q (q (q (q (w 0xebc53d42478632 0xe4e22288568633 0x164a26dca910401 0x113c39c45938882) (w 0x8b6225822c8d2b 0x249a34fc4510e39 0xeac15446b98b1e 0x178622885e08553)) (q (w 0xdca36bc59110cd 0xa3c42143738882 0x1d624180748df3 0x80237ec44514bd) (w 0x2405f47018f16 0xe7c26240bb8176 0x15e428540bf8982 0x8dc37c44c18a0e))) (q (q (w 0x141e1fd8a04898b 0x142e28985190fc9 0x2a9a37cc1851395 0x16cc2db89cd0b02) (w 0x1c0e05982d70932 0x153c382c011141d 0xd0c0e4837f0ad6 0x9c1d881990a86)) (q (w 0x106c20f825503c6 0x160c2cc859703e6 0x27342db852d0b02 0x126405982d710f2) (w 0x14b649d8a488393 0x15b22edc1730bb5 0x922383c539043e 0x121c43c47099112)))) (q (q (q (w 0xec42db470b8b2e 0x204c40889ee8e1b 0x1c461d7897a8e1f 0x1c4e07c88210b29) (w 0x201238ec0cd01f5 0x1ce64a988030b82 0x18e23c5c9d90fad 0xb542db46398fd2)) (q (w 0x112c26c42d58a72 0x6a40ea47e987ca 0x354333482180aa 0x1464399484381b6) (w 0x219e2e9880490af 0x2f600680070179 0x1e3a43cc0b51431 0x26da313c0ad0c4e))) (q (q (w 0xc2c0ec478f8b82 0x2b40c5825b00b6 0x127c20f4889851a 0x238e1cc83a10636) (w 0x1f52493c5c110cd 0x1bd2254c4a9094e 0x12a625486e9094a 0x249e49385d31005)) (q (w 0x1eca4d7c5d30ff1 0x261e4c387eb0a2e 0x27224e6c5c7100d 0x4340eb49cf8596) (w 0xa3433e821113b3 0x27bc4d781e293df 0x96c0c28255046a 0x26be14680ad139e))))) (q (q (q (q (w 0x160c29385cf0ff9 0x2b44e7828d04aa 0x78c33e89d88ffb 0x6144d782210ffa) (w 0x273c12a825b046a 0x1f5a3fec28d015a 0x1ea40568aa50a2e 0x1f8a4d7c7fd089e)) (q (w 0x27663f089cf8b82 0x26bc3fe89ef8596 0x26be0d281ce8ffb 0x2b411b89ef04a9) (w 0x1b0c12a49ef851a 0x43c0aa80db0fba 0x1ff414680ad00aa 0x1b0e44489ef0cf2))) (q (q (w 0xb2c4f7c5c10fc1 0xfc2361c7e30d86 0x26bc0f143f186ce 0x238c1d1805510ba) (w 0xb242c4823713da 0x95c16382cb0576 0x222414680ad04b6 0xc7c47142578ffa)) (q (w 0x69c46c83f091c7 0xe8c1cf81e30412 0xfec28380d513da 0x222416582bb11c6) (w 0x57c0e18185031a 0x714087803d02ce 0x1ff414680ad04ae 0x298c4a480f08747)))) (q (q (q (w 0x55401e83a304aa 0xa3405681c5021e 0x1ce2078c2570ffa 0xc6c02a80f1116a) (w 0x8dc3fe8589083a 0x2b4444828d04aa 0x15445a85430b62 0x8dc4dc841d0636)) (q (w 0x2b412a85830b12 0x6343fe8889051a 0x3c60788257030a 0x3c416589c90d85) (w 0x95e21f878281e3 0x10d21d1c2331135 0x281a1f8c031006a 0x1b0e00484b901c2))) (q (q (w 0x1ff62c68355122d 0x222617480d104c9 0x16ba318c6310699 0x107a44dc7910a7e) (w 0x5cc03548d98b0a 0x5fe0b9817e80d7 0xb62002c1730009 0x5cc30342d982e6)) (q (w 0x76e0b981da8c0f 0x1d7a0b9c17305d5 0x1d8a175c75d0a1a 0x130a471c6b30512) (w 0x6ac282491788ba 0x33438949af89ba 0x19e24f6c0991373 0x1f74008800b001e)))))) (q (q (q (q (q (w 0x14dc1ef8562940b 0xe5616c8394941f 0xffc2c880e3086d 0xf94298856c9433) (w 0x1acc35886a91437 0x29262e085c50b8e 0x1272386c3af0e19 0x29be2d885b70b2e)) (q (w 0x29ee0eb801d03a1 0x1e9253ec5830b5d 0x1cf437287b711de 0x25c3634a918eaa) (w 0x1302553c09b1547 0x3743cc4ab191ce 0x281c1b284348f33 0x2ae606487129567))) (q (q (w 0x2aee0ee81e105b5 0x16340d683610a11 0x2a41418954957b 0x1be0fb806e957f) (w 0x1e1a0fbc2b31525 0x113c21047878b1e 0xab2549c3350156 0x982560c57f0b0e)) (q (w 0x1cb2561c22b019a 0x158a396c7f90442 0x2b16293852907ca 0x1cb628f851b0e59) (w 0xd8a563c58f135d 0x17144004ac9806a 0x2b362e38a049597 0x294e13a8a5304ed)))) (q (q (q (w 0x2992102c2050c4d 0x2b3e30986278be2 0x1c3a568c16b01e1 0xb643184ad3819a) (w 0x18c60cf85dc85b3 0x171c3fc8ac50fb9 0x1cb440087b10b8a 0x13cc53f84f08e5b)) (q (w 0x1f762e488008f63 0x200601280830639 0x27da12bc3f704ad 0x9d2562c48b07ee) (w 0x15f41294ad58466 0x1cb43ee877695af 0x1dde0208a8a8e5b 0x7423eec04106c9))) (q (q (w 0x6041214a8b82f6 0x2b6e011819695b3 0x1cb429385290ac9 0xd8a293cacb0ff2) (w 0x124c54e4529807e 0x2c605888868e5b 0x74a3fcc449153d 0x194c23e4887833a)) (q (w 0xf94229447d8bbe 0x1b72229c38d0716 0x17043be45df82ba 0x8c05c46538ef6) (w 0x21ea36ec9c51396 0x59435d4a9d8596 0x2b2e2e08732953f 0x1df256ec5c50ec1))))) (q (q (q (q (w 0x5943754adf8ba2 0xdb43144ae182a2 0x10a407d83bb002e 0x102c1d3859508b2) (w 0x187a1b6c3f50812 0x1d320edc2b903b6 0x116639b82b98b92 0x1d2230fc15d0e85)) (q (w 0x187c36d46298b8a 0x25ce4b9874a8c3f 0x1d32571c1650cd1 0x57436c4ae58b8e) (w 0x257a574c0c915cf 0xf941c34aeb8506 0x2bbe0ab86f495db 0x256a578c16b0fc5))) (q (q (w 0x6d4284495b8a4e 0xbb417881e295e7 0x257257ac52704ee 0x5743494af78b92) (w 0x11445764af98d52 0x1f5c24986cc95f7 0x1ea424986c495fb 0x2c0629884f895ff)) (q (w 0x102420583a70bb5 0x2c0e2eb87e08bb7 0x1f8a582c597136d 0x840f84b078bae) (w 0x2c260b586b483e3 0x5f60be82b50491 0x19aa585c57f09e1 0x33c4d245bd8b7a)))) (q (q (q (w 0x1df2067c2310b7a 0x14fc0cb423182d6 0x19ae24089b68b7b 0x20d44d2c4dd09e1) (w 0x78a586c7450e8e 0x149c03841e38a4e 0xbd629382f480e3 0x2392350c5270d41)) (q (w 0x149c16248e58a4e 0x22f629388bc858b 0xaf2475c52711d5 0x149c46842bd8a4e) (w 0x25d6293897491a3 0x2a45fc527117d 0x149c0f6400b8a4e 0x3e293800e83db))) (q (q (w 0x2052008c5270021 0x149c50648158a4e 0x28462938a10941b 0x27c24f2c52713c9) (w 0x149c42e49f18a4e 0x28c62938a3090bb 0x1c12541c5271505 0x149c55847058a4e)) (q (w 0x149e29388e69563 0x19ea33fc67f15f1 0x2c243be48e78016 0x2c26008865e95f3) (w 0x2c3e1ee83d5136d 0x2c008800f0ce9 0x2c4e2e687e09623 0x25404c82c104b5))))))) (q (q (q (q (q (q (w 0x2c5603286e08583 0x239e008800f11cd 0x2c5e0c4853509e5 0x1b5258ccae30e85) (w 0x1b5258dc09902a2 0x57437a4b1d82ca 0x2c008862e963f 0x1cd404d869a8c5f)) (q (w 0xb601684289643 0x2c26005800f1611 0x2c8e354809b0e85 0x2c96228806512d1) (w 0x1a6258ac4511629 0x1a463348691013a 0x2c9e3a2809b0d55 0x1982594c22303ad))) (q (q (w 0x11440874b2b831a 0x32407c4b2d80ca 0x21d606c8874965f 0x2cc6109821b03c5) (w 0x3245324b3383a6 0xbe417b81e2966b 0xbe6060864885ef 0x22fa59bc4871369)) (q (w 0x283c2d8856d0406 0x4a507c53707be 0x4e0058011001e 0x1f5a59cc1ef0b6d) (w 0x18ba416c743105a 0xbb40f1462f801e 0x2cf611987869677 0x1e123d1c7a31165)))) (q (q (q (w 0x13d2459c7870b0e 0x7f40d04b3f82f6 0x2d0e0d58a729683 0x252a2efc5df0eb5) (w 0x1a625a2c22114ea 0x57436d4b199632 0xb2c492886e8db7 0x219442e81d8924b)) (q (w 0xbc459d4b47831a 0x69402a81ce9677 0x2d2e2e387709693 0x1d0a448c5c71121) (w 0x39433c4b4d8b8e 0xc941b64b4f81be 0x20b43ad43258816 0x2a0448f89ae905b))) (q (q (w 0x2c943bc49af8b1e 0x14c45854b518ed6 0x2c543bc4b539476 0x6740e84b558ed6) (w 0x57c3624b5794f6 0x22cc3ba4b598ed6 0x2d761eb855696b7 0x19025afc1e70305)) (q (w 0x190648a847b056e 0x1ad25b0c4a90fc5 0x1aa25b1c6d50132 0x247a5b2c6cb0132) (w 0x1e1c40d82730416 0x1a4a5b3c1ab1166 0x11f2349c6b70132 0x36405c447d874e))))) (q (q (q (q (w 0x75a06cc081000e 0x62431f46b79592 0x2ca60318b2896d3 0x20725b5c54d0a09) (w 0x23c61fa840b11e2 0x84c5b6c54f0ad1 0xdb25b7c8bf0b5a 0x186c42585f10c9e)) (q (w 0x14fc0f14b718c32 0x2dd631f81e296e7 0x2c925bbc3af0681 0x131a439c06510e6) (w 0x13641a283c50736 0x2de658a8b2507ca 0x2c545bc848f0689 0x28a44a28b7496f3))) (q (q (w 0x7540ec81ff117e 0x28a637b84f283ab 0x1bda0eac18d03a9 0x1bde27a84f3004a) (w 0x96c11a818503c5 0xbc1324b7584aa 0x2dee0c7834084cb 0x16cc05c808112b5)) (q (w 0xa0411983a31336 0x256e16586f902ca 0xc825b7c3d916dd 0x754543805b00aa) (w 0x1e4a0eac18d098a 0x1cc1ca479392c6 0x50c02580450222 0x17cc2fb80f70282)))) (q (q (q (w 0x1924328847308f2 0xc17484b10b2a 0x13e2022c0cd04ba 0x1272025c533065e) (w 0x251437b407388ba 0x63456b40f7954a 0x78c2938b6a8223 0xf1c59886b68283)) (q (w 0x1e1c45982391036 0xd4451041438356 0xcdc27c439583ae 0x20941224473831e) (w 0x17c4322836c88f3 0xdb630686131022 0x13d22fbc0cd101e 0x183c07c46b78af2))) (q (q (w 0x247418e481b8492 0x5ce0fe8172904b 0x15b2459c47b11f1 0x26c2fb496387be) (w 0x288629a856c8bef 0x21125beca7b0339 0x1652422c3470646 0xb407d473b8e76)) (q (w 0xb606585ef0c96 0x2dfe51d857f150d 0x161c11c8b6b03c5 0x2e062c782f704fa) (w 0x165c1ec83e10e09 0x28ec5bf878d16a6 0xcbc58585ae9707 0x183c4854b0b8a7a)))))) (q (q (q (q (q (w 0x76a0fbc22b03ee 0x2cec18741db83ce 0x242e14282210a72 0x284a5c2c47711f1) (w 0x3e447c85ef08fa 0x284e04e86d488fb 0x2cda5c3c32311e1 0x5442544b378936)) (q (w 0x235e46b84269713 0x2e2e16584d510f5 0x91a489c9130b29 0x57437742478c0a) (w 0x32425887128c0b 0x12c4174873a971b 0x2e465c686d8971f 0x5fa5c2cb850da9))) (q (q (w 0x152c260417d82fa 0x2e4e2cb85b282ff 0x2e5e59b8b95936a 0x212c47484e70815) (w 0x1654328864b0bd2 0x2e6604d83f5019a 0x67207dc60f01f5 0xc3c0e88a7b059e)) (q (w 0x1cec46b82e1033e 0x14e417a48d787ea 0x116a5cdc5b1061e 0x1864325826309fa) (w 0x3341fa822b14d2 0x2e762a5856a94d3 0x2e3a5cfc54b0ac5 0xb3c3864b8f81a2)))) (q (q (q (w 0x13cc0138a7f0682 0x2e8626e853109e2 0x2e8e278832f14dd 0x13025d2c22b171d) (w 0x16f427a4ba783fe 0x14c45d145bd89e2 0x65427a4ba389ba 0x1c341a04ba9866e)) (q (w 0x1c125d6c1951757 0x24f42b285970a96 0xcbc53f82cf043a 0x137429884f309e2) (w 0x147435586b114ff 0x1a6a5d7c6970a32 0x15344ba890b174a 0x1aa433f8a5d1296))) (q (q (w 0xc3a34dc2210b8e 0x26bc59d8bb18422 0x2ebc34d89349767 0x1ad412086ad0d46) (w 0x1c141eb856c8d37 0x13c42cb89e5065e 0x2e843a94baf89e6 0x153444f4bb58e3e)) (q (w 0x1aec28c89750d9a 0x14643eb489f85a2 0xf942988bb78e4a 0x25d25dcc56b0aca) (w 0x2e8c5db4bbb8a9a 0x171c5d1c15f02d6 0x10141208bb50d36 0x15342e38bb8977b))))) (q (q (q (q (w 0xafc4ba8bbf93ca 0x9042028bb5177a 0x25364a68a40977b 0x1d6a520c97f0e3d) (w 0x1f7a5e0c67f174a 0x171c2e28bc382d6 0x2ef65de869b178b 0x75c03281030285)) (q (w 0x171c5e04bc78356 0x884211816b178e 0x8e45394bc18522 0x4140c7879e9793) (w 0x1d6c3eb8b670e36 0x19fc3ef8ba50a2a 0x416148806502d6 0x41433fc16b0f51))) (q (q (w 0x1a6c5de8bc10b8e 0x1e7e42e81d6820b 0x24f4188857f175d 0x171c3ec4baf8a62) (w 0xafc4f28a5d177b 0x14743f88531175e 0x2ef25e0c7290a16 0x1a6c0828bcb82d6)) (q (w 0x2f3642b87ee820b 0x2f465da8bcf975e 0x2f4e399851d1009 0x14c43f74bd197a2) (w 0x1ccc2a685190aca 0x2f5615f89e512ea 0x235a5e8cbd117a6 0x2ebc06884a70456)))) (q (q (q (w 0x1edc37a87e30eca 0x8840aa816b178e 0x235e14882410846 0x2f5e3ef85150fad) (w 0x235e46b886715e1 0x149c0eb80650f6d 0x235c16782bf10ba 0x9042028bd10522)) (q (w 0x41634d81050fea 0x1a5c5d785190d55 0x146438a469b8d46 0x2e8c3d448d78e8a) (w 0x1a6c20285c702d6 0x1a5c28e86b08d37 0x1d2428e871495e3 0x1a6c5e28af09747))) (q (q (w 0x27942a685648d37 0x235c5d189750a62 0x41434d82bf0596 0x224644886988d37) (w 0x1abc2cc848110dd 0x22ac2a5854d03c6 0x1aa41f28a091296 0x2bc611086a30b8e)) (q (w 0x8d433c809f04a9 0x29540ec82fd0316 0x171c3d480651146 0x2bc40b58155178e) (w 0x108c4488673061e 0x1a6c11081bd020a 0x217429381d09123 0x1374432818d16d2)))))))) (q (q (q (q (q (q (q (w 0x5ac2e38bd695e3 0x18a43398af11116 0x1a6c0828891037a 0xa44032879e8c53) (w 0xb2c29386990e7a 0x1a6c31482cf057e 0x2ebc3f84629820a 0x1ab234dc50b0a3a)) (q (w 0x1eda314c6291796 0x22465e9888b979e 0x2f163fa8bd10596 0x78c32482351235) (w 0x2954253847701a2 0x1943f187650432 0x1b5437a816b178e 0x8840af87b70e9a))) (q (q (w 0x86614881550846 0x8643a68af11161 0x1940eb42198522 0xb2c42e85270e7a) (w 0x1fd410c82cf057e 0x18a435a8bc50522 0x2eb2082c405020a 0x2e8427984f10596)) (q (w 0x1c9c10cc4dd0a62 0x13c2253c52d0e5e 0x2a1c298818f1756 0x5ac3c5462989ba) (w 0x246e20286290d56 0x1bc45d28bb30ec1 0x1374148815516d2 0x246e48d89870d62)))) (q (q (q (w 0x1aac0b585c70fad 0x2bc25d5c4050c52 0x2eac3a489870516 0x18a44c1491b9236) (w 0x101448d88051757 0xeac1e083ec9237 0x15b42b2816b02ce 0x1f94110853110c6)) (q (w 0x129c48d8a850d5a 0xda428f851b0a2e 0x2aac1b14167880a 0x2ac429883bd0d56) (w 0x25d42a6856b0aca 0xafc16785270442 0x2cec06986a087db 0x1d845d288049237))) (q (q (w 0x1bc4555866d1236 0xa440aa885d14f6 0x149c1f686b10e92 0xb2c15f82cf0846) (w 0x40c139875e87db 0x82c3fa879f174a 0x14c437785650412 0x884148815512ea)) (q (w 0x2a1435687e50e8e 0x59c15f82cb07da 0x147c28d8517094e 0x416202810506d2) (w 0x59e394851d0fe1 0xfb619b818f0cc1 0x27943f8c54d1295 0x14742e387f70fb6))))) (q (q (q (q (w 0x2ebc355472b8e56 0x1c9a3edc6a30d62 0x2aae38f872f175e 0x2eb63728baf0dd9) (w 0x218c53783ab0ad9 0x5ac3c58bb38a62 0x2f16202822102be 0x2f140b585c70fbd)) (q (w 0x5ac5d987ee978b 0x2014202822102be 0x14343ed8aab178a 0x1f6e08285130a1e) (w 0x1a5c355885d1491 0x8242b24a498d46 0x25d42988aab8f3e 0x2d64366885d00ca))) (q (q (w 0xb4415f86bb0da2 0x1c9c50d872496b3 0x14c43eb4bc58e3e 0x1e7c104894b0aca) (w 0x2f1433f8bcb80ca 0x128a33fc9e50b8e 0x1e7c37881a3174a 0x1ecc397806502aa)) (q (w 0x292415f89750cfe 0x1f6c15f84fb0612 0x414286850f0a26 0x292618487da8cff) (w 0x159443085310eb9 0x76410481a302f6 0x1b40354bcf8f3e 0x1a1c3d786e5025a)))) (q (q (q (w 0xd2c5e7806100ca 0x18f42f485f51022 0xfd423b88cf0c8e 0x1860fd809d0a1a) (w 0x5540308bcb0f6d 0x143428989e50e66 0xafc1578975100a 0x292435a8b590a1e)) (q (w 0x144c3ed82010cfe 0x186082850d0a1e 0x1944ba885d1555 0x1c5441f8749106a) (w 0x167c030873d0d32 0x144c3ed82cb057e 0x186082850d0a1e 0x24f4238857f118d))) (q (q (w 0x182035c53110c6 0x1a82030c1050a22 0x2cec539406d8102 0xa2c11981ab0df2) (w 0x4b637c8b3a820b 0x223c100c0c10e25 0x136c11785da8697 0x7042f4884b11da)) (q (w 0x1944325804d008e 0x14641fa85951226 0x2ebc3ae40478136 0x1f5a026c7550ec2) (w 0x8be3ef87a9175e 0x1bc223bc15d1759 0x146423b84db82ba 0x2ed44bf45f58a3a)))))) (q (q (q (q (q (w 0x19fe28981bd0f5a 0xc4e18a8313108d 0x146418ac5f5045d 0x171c18a45f58a3a) (w 0x32433f869b17a2 0x6f42028241008e 0xc56289851d0a32 0x1cf43a48baf11ad)) (q (w 0x1b32343c51d037a 0x1b4234cc51902ca 0x1a6e28e8baf02ca 0x1a6434d806b12fd) (w 0x14641fa85c7045e 0x192c42588910a3a 0x271402680cd0b2a 0x14640de80950132))) (q (q (w 0xc5618a86870a3a 0x1c4c06485c70be9 0xc560de83151122 0x11da2fac88b1009) (w 0xc54252822f0962 0x12c426d85190a3a 0x147418a84a5045e 0x14740de85f50a32)) (q (w 0x1b3c4f2889e862b 0x17d616882bf0da2 0x1a1e4f2854d1771 0x65c34386610fd5) (w 0x102c2ed8323002a 0x3140be86130c8a 0x11c5e0872b0196 0x147428c81bd07ea)))) (q (q (q (w 0x171c0fd84050cfe 0x1d22023c5130626 0x171c02387470d0e 0x19fc289851d037a) (w 0x2f443fa4047880a 0x1bc40ae87de818b 0xafc5e0868702fb 0xb2c3348b8d12ea)) (q (w 0x31402384a505a2 0x25d433f86690bea 0xb3c15f82d10596 0x14742898315055e) (w 0x1c4a023c405037a 0x1c9457481fb8136 0xbcc3754315808e 0xa14485830f14ba))) (q (q (w 0x8840fd80c90bbe 0xc403441fb9732 0x5b40a181d714f6 0x18544c487a9050a) (w 0x13845cc81fb0f5a 0x7ee11080f30846 0x297448589b90099 0x176e11782210136)) (q (w 0x176c3d686290f55 0x18ea0fdc40503f6 0x17d6008800b001e 0x218c2b6848107b2) (w 0x176c50487ab0a62 0x8840fd850d045e 0x1bc20fdc047062a 0xc563ef815d171a))))) (q (q (q (q (w 0x26e20fdc09b03f6 0x2974485873515c6 0x1cf43a487430442 0x11c2e381fb0e2a) (w 0x1c9404c8a9e83f7 0x176c0ae8b908bb7 0x176e02385c70e4a 0x82c5b5894b0fb1)) (q (w 0x161c11a81e30cfa 0x96c12a8aff030a 0x25404c892510b6 0x18561458221061e) (w 0x18ee06680c90bbd 0x18ec28686150e25 0xa2c110830f025a 0x5944f686cc8cff))) (q (q (w 0x19fc035822f009a 0x18ec2ca864b1096 0xa2c110830f025a 0x7ec2e383f50bb6) (w 0x11c44ad8760809b 0x32404c8649008a 0x594378868b0da2 0x1cbc3ef815d02da)) (q (w 0x7ec2e3804d0fee 0x11602380f3080a 0xa144d782f11761 0x26c5938b210e8e) (w 0x1714022404d81e6 0x1ae28687f4808b 0xa141878ab9134d 0x1d3404d8b990eca)))) (q (q (q (w 0x2ebc3db41fb8442 0x7ee0fd85db8fde 0x3344dc83170e75 0xc3c170812d0eca) (w 0x222c11081fb0516 0x26c3a641fb900a 0x23a45af880e862f 0xcac31585fd0e9a)) (q (w 0x19242058017074e 0x17a442583171226 0x3342ca86510c96 0x5e0fd851507ea) (w 0x1fd4026820116cd 0x31400b8765050a 0x14542878559080a 0x2bc43fa401783f6))) (q (q (w 0x1ccc026c28b1162 0x7ec00b850f0ab2 0x1c9200bc047008a 0x26c58c404595ce) (w 0x139431b41fb81e6 0x16e456188af0c32 0xfd411580cd0b76 0x7ec258861f0403)) (q (w 0x11218bc017094a 0x1baa195c4a50962 0x16dc2b682f309ae 0x177c142890b061e) (w 0x11c18b832b0442 0xc5e00b84a50962 0xb621d3c477045d 0xca440980cf04ca))))))) (q (q (q (q (q (q (w 0x23dc17085ed09c6 0xa2c187881d11e2 0xc02282210c2a 0x12c41fa825d019a) (w 0x11628684ad094a 0xa2c2ef812d061d 0xc5c022832b0442 0x12942588047074e)) (q (w 0x1294258817d002e 0x5743764045802e 0x2bf449240cf8fae 0xa2c04a8099154a) (w 0x1162e2804482fb 0x18402280470e65 0x26c26588f884cb 0xb6606683f50e9a))) (q (q (w 0x23c218bcb1f0fc5 0xc3ff8609064e 0x1a0c0fd831704ba 0x5c2cf82d90bb2) (w 0xc5e28a8061008a 0x1d94193c285061d 0x29745b043298442 0xca448582f30f6e)) (q (w 0xc5c40282210eca 0x11400b84230a2a 0x201218bc26500c2 0xb6400b432b8bb6) (w 0x176a16cc061008a 0xe9e0308317008a 0x23a40bd8b870cc1 0xdb43a688b10fea)))) (q (q (q (w 0xc03080cd0ffe 0x143c402447784ba 0xb640fd83a708ee 0x7ee18b8061008a) (w 0x1fd41878211135d 0xca43b282851162 0x1fd44d787ee85b3 0x143c3b282d905e2)) (q (w 0xc5c0fd832b0ab2 0x7ee1328061008a 0x996270888b1299 0x12a45c48b1b1709) (w 0x21ba18bc3f50846 0x153423881e30b32 0xf944a588f91156 0x1fd418b87e30c2a))) (q (q (w 0x20141fa82210f6e 0x4b43b24317819a 0x1454132831705b2 0x143c02642658a1a) (w 0x1ccc2ed804d900a 0x5c02281fb04ca 0x1ca200bc061008e 0x138438f894d177e)) (q (w 0x1fc43a140458a1a 0x171c0fdc73d0e8e 0x1d7a132c50d1732 0xb664c4875b0fe2) (w 0xc5e14281a316ad 0x143413285c705b1 0x232a132c4e1062e 0x145413287491732))))) (q (q (q (q (w 0x7ea132c4e1062e 0x143427082d90402 0x80446541fb894a 0xc5c13281fb0e92) (w 0x138428a804510ba 0x27945e240458cd2 0x1d0a0fdc5c7146a 0x1cf43a282659436)) (q (w 0x171c32885e9101e 0x1d72194c0cd0b2a 0x286c3ad432b862e 0x10c48943a78eaa) (w 0xa1444781d70182 0x82c10485c7074e 0xca419585310aca 0x17dc3a243298cd2))) (q (q (w 0x11de12e80030fce 0x12b63ec8a1b0f59 0xc2fb852314d1 0x99439e44cb84ba) (w 0x15942a684ad0996 0x12942dc84770a62 0x286c5a786ea84cb 0x29ec018807d00d2)) (q (w 0x2cec0d1888f03ae 0x14c41d3856d050a 0x12c425282650656 0x17da03ec0f30652) (w 0x9962e287490fee 0xca61428b3b0695 0xc4e189826515ba 0x99612e800304c9)))) (q (q (q (w 0x206a195c60f0491 0xd2e0e880c102f6 0xa1459d81a3111e 0x1b6c41643a795ba) (w 0x12c42528265074e 0x7ec42e807d0626 0xb3c1578975008a 0x101407980bb057e)) (q (w 0x11c16582d10cd2 0x184c2f8881c808b 0x1d343b2807d901e 0x1434062885d062e) (w 0x1d32062c40509c2 0xb2c168866900fa 0x1ffc1b641fb855e 0x223c06082490e02))) (q (q (w 0x1d34132cb3b050a 0xa140d181d102f6 0x7ec399885d0eca 0xabc0238975018a) (w 0xb4433482bf059e 0x18400b80450596 0x1fac28787e4802f 0xdc41b78846808b)) (q (w 0x18da023c0cd1226 0x2b0c30c8b710a46 0x8ac02385bb0b72 0x33428b83f50136) (w 0x1592023c25d0006 0x7ee31480c59776 0x1d243a388350442 0x7ea189c59f132e)))))) (q (q (q (q (q (w 0x8843ae875f0a62 0x50c3028bbc83f7 0xa1438980c10192 0xdb6211840503f6) (w 0x13744d78b690651 0xdb454289870ec2 0x145c28f84a70a22 0xca620283690a36)) (q (w 0x15b443184d71765 0x5743ec436d8a62 0xdb44ba854d0dde 0x33c2988ae10aca) (w 0x12c425283150442 0xc4c04d80470652 0x146c28b8511094e 0xda403084050a3e))) (q (q (w 0xc444f24047802e 0xa2c0c680f6819f 0x23c41b588f681ef 0x4143ae85c702fa) (w 0x101425380f70fca 0x146c28f82cb06d2 0x18402385110a2e 0x2eac3fa4047802e)) (q (w 0x145c2538511100a 0xda428d851f008e 0x1f2082c405002e 0x7ec3b0407d8136) (w 0x9940d18a8a82fb 0x217403e817d050a 0xabc16782bf12ea 0x184189809b020a)))) (q (q (q (w 0x11c28b84a70a22 0x5c1b4851b0a3e 0x3dc3f74061880a 0x145c25380610596) (w 0xda4023851f0a36 0x26d200bc405002e 0x24f42b285970a96 0x13c40f781e90e1a)) (q (w 0x14c426e84f30f62 0x144c3b987790eea 0x11e0de85190a3a 0x1a742e381570ee1) (w 0x5c39b8ba50dbe 0x9c5aa8b4a80c3 0x1c6c0eb821b033a 0x138428687750356))) (q (q (w 0x4163bc876b00ca 0x15b45d983d7166d 0x14c44318b311436 0x1de408287730622) (w 0x1a743b58719080a 0x11c030884f0e9e 0xe545634105802e 0x1dcc3ba81ab1502)) (q (w 0x4142ac85150a1e 0x194030874f109e 0x1dac02387190d3a 0x8045cc4105802e) (w 0xd440bf417d8136 0x120424789b482ff 0x16dc29b8b9483f7 0x171c3b8817f03f6))))) (q (q (q (q (w 0x14343ba817d1212 0x5c3b580470e6e 0x286c3b84105820a 0x1dcc1888b310b8e) (w 0x1dac0238719020a 0x41600b8961002e 0x1de43b986290ee9 0xda428d85170a22)) (q (w 0x11c38c8405020a 0xa7c5394105802e 0x75c0becb310542 0x1843a7884f1212) (w 0x11c38c869d00ca 0x14543bc876b020a 0x80600b850d0eea 0x2284132c4e70491))) (q (q (w 0xc4e328864b0bd2 0x3040648b810dbd 0x14dc23789b4862b 0x16140f185af0546) (w 0x12843c286fb0afe 0xc542148595068e 0xf940fd88ab0626 0x163c0bf85c70ee2)) (q (w 0x26c03e874f1212 0x14343bc87750402 0x1c6439b83f50a2a 0x1dac08282af008e) (w 0x22345ad4201802e 0x68c0eb43138eea 0x158a18ac2c50426 0x1dac5a883e5114e)))) (q (q (q (w 0xc5455d8b4b0ab2 0x213c37f831309f6 0x14c423980610e9e 0x1941008773020a) (w 0x1dac02387190d3a 0x18600b8961002e 0x23e4189c0c1029d 0x2e341e583cf0dbe)) (q (w 0xa8c51d847103f6 0x2cc42b18599053e 0x171c3b88a1b07ca 0x258400b83f50a62) (w 0x8043b980610136 0x11c38c87370ed6 0x1e32030c105002e 0xd041d483af1462))) (w 0x137454384f1031e 0x1de43b987750a62 0xda428d85170a22 0x82c0470e32))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,1769950938648330244),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,981897982155915292),(11,1139516814435983424),(12,6789194545579405975685),(22,15348082927575582801927),(34,131956832239716),(35,1139516270921121833),(37,1085493418036633764),(38,9335133471322622206078),(48,76471199490496817875451968),(53,15436071013),(54,69822476674255792762953875),(55,1067465272343003277),(56,4422080338314117699579800034803847),(57,8265145769249046364316),(58,9335137989218249908424),(62,3210116307782828728345),(87,609133602681357536394053042308),(88,8449599696438547423365),(93,954862087519273109),(94,954862087519248519),(95,123160269340830),(97,1396149973036507155),(98,76473450484245341910048944),(103,9335137994714264338609),(108,7822243731756700311687),(120,8265100717857529208985),(123,69218825493250814065942697),(125,1391626030229389320),(126,4685720713594532995080),(130,9335007369983232122944),(136,9113723000093628866729),(137,8302021240249378193558),(138,963857191877664901),(140,75564874335441879278280851),(147,1130525566757953671),(149,1040457422433992870),(150,9334921801040758481065),(151,102265185853589),(154,8523368653936427344068),(155,68916741666351189388239046),(160,74357830277398993468489897),(161,596756922297743321976731410582),(166,5132046385739881891808669817422000),(179,131956831748198),(185,311992928795602618697113722910),(186,1139534415213011092),(187,1139543210634780829),(188,1139536614974202029),(190,596756921375334060147057434790),(191,1085494517682479270),(193,10773348923201055662084),(208,10847144907794660253702),(228,1139536064345972893),(234,76473450452694305189732505),(237,307041168638452088749129244700),(241,12483674284),(245,1031442526463664276),(246,1139531664621707438),(248,98967322140813),(251,26297272815874931079487513),(258,4624916815565338378304592417194137),(268,626470506182461403436869492904),(278,8892362091552025682056),(279,626465366845590789093935808584),(280,123705326813248),(287,100067639189659),(291,162184811020387),(296,1071983720276615343),(299,1139534415213011140),(303,2287643992259098345492),(306,11363649250904626339860),(307,139104060408019),(312,9335065929424987136153),(313,855785096552431766),(317,1139543212379906212),(340,1139529467276435661),(344,1085481873298555055),(348,12080128052),(350,106115557081245),(352,3894678260545891284475728632160277),(354,139100905914525),(358,8412562077158187901096),(361,9335160511064610136211),(362,1139543211641315501),(364,596756014422678898943143444534),(366,1071983719337238694),(369,11437373174605322534943),(373,126459139506230),(378,106115691282591),(379,105015642783903),(380,5571340099208631459860),(392,1139543212245352635),(393,8191210140077751648279),(395,564558995337248886891071504553),(396,125359158239381),(397,108311694327940),(398,109411205955716),(399,116008275722372),(400,124804368744580),(402,3813890259492879036830220177704968389874860052),(403,7121298999747462693033),(405,1265544484197007380),(415,1026937276964864197),(416,954875284611965060),(417,1026932878649892996),(418,1026937276964839556),(421,3732399173048976689690145569579028),(422,12027736546106405347334),(433,963883583378350214),(434,1035941177416278150),(435,1035945575865442438),(441,8892362086054467592393),(457,1013428127148531847),(460,112709740839044),(462,113809252466820),(464,120406322233476),(465,846777347407683732),(466,869295344739147911),(489,9076870067985376272585),(502,1040457421494231173),(504,999917878961578119),(513,981902380739747986),(515,968373436022988947),(538,999917878962077846),(541,1013428127551529110),(547,977365238222078024),(553,596751784289227494804981743752),(556,12886376500),(557,12617964804669589348377),(566,8892303534860459868296),(569,1062975419631083653),(572,846844077627690166491336065044),(574,1382790497985034689441634664727664558942109716),(593,131956831862838),(595,626461740326408911023613181992),(596,117658348167263),(608,130857387475110),(610,1031423831812808851),(616,9076811512392852226198),(621,1080987618579972126),(623,15436906723),(628,1085497266461343919),(629,534855084371945943980223701127),(643,8412688192242479177875),(645,15436906537),(658,990910129817165977),(659,1040433780048076967),(660,963883583378350231),(661,972891882211819653),(662,15436677288),(673,1080994217999302828),(674,1135039063399170220),(675,1135037413527748780),(681,131957436235982),(682,131957436039342),(683,131407076245678),(698,1927607717301207090),(713,1031445275377049801),(714,1540282755446382614),(718,138555311210682),(734,76473007717332334281031812),(749,76473450290566913936097352),(750,11437553313091718209561),(752,8892362091551219982469),(753,7748447747163028619411),(754,9224412492627606724791),(755,1878051627853185044),(757,1860016886029533206),(760,3514649),(761,3547417),(762,981897982156275784),(764,3219749),(765,9076798003793396162710),(767,3186983),(768,3252519),(771,1783483730447679532),(773,74357239914028594649227462),(775,2531609),(776,3121461),(779,1265544484197122068),(782,3547447),(784,1261083213888143380),(785,6789217067426303516838),(786,3318087),(787,1932073379146440726),(791,981897982156013608),(792,11437733496660372480025),(793,8191327264457945718919),(794,1966145),(796,1026940575633997924),(797,7121262920366465163287),(799,1139536614974136484),(800,37783433354946641343717405),(801,990910679572709523),(802,3514709),(804,3468402264857574031380),(806,8449581680389965119635),(807,3514711),(809,16913006656),(810,954843394345042004),(812,3514721),(813,864771401797632064),(815,1134987379439861884),(819,80273342496894),(820,810733700538114069),(821,9335065932723052445822),(822,1080944183911415920),(823,963850593599782998),(824,819735405523927094),(825,833265441161150488),(826,1035908187637710950),(827,684627416702812184),(828,1008886589873487968),(829,810728206269186100),(830,869298094524981415),(834,1139534415481462938),(840,810733705034899477),(841,5829873772402676318229),(842,1031441426146336915),(847,8892371098750474723463),(848,8523251547150365327510),(855,981897982155882520),(859,135805055565988),(860,8523224525002509770911),(862,129757741736132),(864,8449559153044570308740),(865,8523409190731656716435),(875,7932928714643804070023),(878,626461740068109465145184551058),(880,8892344072204908527752),(881,711649014467035166),(891,8449626715836416032917),(892,9334921796642577686697),(893,9076883578782177681577),(894,1013430876867518665),(897,1139536614101786781),(898,981897982156251301),(899,1139543210835943569),(900,1535760461839237140),(901,139102919237789),(902,139101979844796),(903,15237433991081509568534),(904,995412079304810661),(910,10330568524683177787400),(918,1139540463197888669),(924,2064624),(936,7932955736241568268438),(937,15302459433),(948,887309742174822532),(955,9076770979996205637767),(959,7969930299079092674713),(960,1040455772025577638),(961,9335065929974743187652),(962,1040455772025577641),(963,8523224525002509721750),(964,65289853477490068022427795),(965,15302656100),(967,119860593524861),(968,9335178533160573698252),(969,534854781771479588856430534789),(970,9076770979996205965462),(971,1008928925903593630),(972,8191327264458348617881),(973,8449437547607555735699),(974,9335011874132817518745),(975,7121280983148990349448),(977,55315034729916427400101942),(984,8707894651362471149736),(992,981901280825409620),(999,981902380337037398),(1006,1035941177416278183),(1012,8892344075504718618825),(1016,8892371098750474911919),(1020,64987179224159199817810068),(1022,8523409192380991725769),(1024,896324638145159302),(1028,1265563178176659478),(1029,71939609680760917881831558),(1030,12618009843414641926169),(1031,11363577188362450542617),(1032,3383639),(1033,3383607),(1034,76473634974204078954430652),(1035,2287643992258225815572),(1036,3136225745947647483926),(1037,2213847999418284032020),(1039,837756402579759253),(1040,6789226070776663449735),(1041,1265563178176757782),(1042,74356280539203979342659716),(1043,9335115471769868869780),(1044,11437373172956055117855),(1045,6936791021115222950025),(1047,7969952822025367224453),(1048,7969952822025367494789),(1049,11363464594523139842073),(1051,8744711522236567945300),(1052,139104798736604),(1053,1135030814108516382),(1054,1134975282261262366),(1056,8302025742199402438809),(1057,968358042658701438),(1058,60151327966379042438529044),(1060,977365238222061640),(1061,3416405),(1062,1139543212245663940),(1064,8523368657784919367830),(1065,9076838540038265970854),(1066,8302007727800893153481),(1067,11275321445),(1068,125359358795872),(1069,1112492474403037332),(1070,106115355779241),(1071,7969952819276588228756),(1072,1387138925356941332),(1073,1139543212245614780),(1074,1031430430090764457),(1075,16107159649),(1076,959370087072440467),(1077,8892199942722308997289),(1078,968384434159108228),(1079,1139548159443738805),(1080,8892362091551220146345),(1081,596755108429326488274870673543),(1082,7010591510957722378375),(1083,131956697628724),(1084,959376134184804486),(1085,76472970796818191319736488),(1086,9335025395928627650708),(1087,972890232944377992),(1088,1108012517093875847),(1089,3416373),(1090,1139543210634739869),(1091,564555066070044689668406050948),(1092,11437553330685045162015),(1093,76473450290566916754882632),(1095,7010591510958125162646),(1097,963854439339966528),(1098,8892199939422498881672),(1099,86321931223104),(1100,1139543212849668304),(1101,9335178533160036696237),(1102,9335065933273479381197),(1104,15384967400829514850324),(1105,8523301086745796616327),(1106,1139548159779184797),(1107,131407076188334),(1108,1085498366040318149),(1109,1139543210835943593),(1110,1391646373409366038),(1111,2287643992258964013076),(1112,16107995262),(1113,37782068178760806374227988),(1114,8892199939422498898056),(1115,1031448573777617060),(1116,9076816018191502762162),(1117,1387154318989631508),(1118,9298240002969432588484),(1119,139100905971886),(1120,1139536614974398660),(1121,1139536614974398628),(1122,990912328840544404),(1124,2810167),(1126,9335160511064878760114),(1128,9298244511516996534476),(1129,1400671166997774358),(1130,833265998501306502),(1131,125356406538292),(1132,1022438075987951764),(1133,132507124498513),(1134,1261030437330010129),(1135,9076816018191838306482),(1136,1139540463198052540),(1137,9297992271997732044824),(1138,571996610207115187458072174742),(1139,981897982156111924),(1140,11363577185613537116185),(1141,106115557138606),(1143,4685855830930679390233),(1145,72846303932873101911859335),(1146,71637267500358471861739718),(1148,3394583760612538630164),(1149,9224227824150620070042),(1150,11437373174605322436639),(1151,6715326459403781218327),(1152,1085497268004847790),(1153,1396146124611698710),(1154,1031448573777313925),(1155,9224480046622218576019),(1156,8523260544995784310824),(1157,76473450488728050480898217),(1158,1108009767241474203),(1159,972895731307806868),(1160,8191196642473344655502),(1162,12544348966810663952413),(1163,1008928926910234782),(1164,972895730301067411),(1165,69822587354720235020296339),(1166,9076694401758298259591),(1167,131957435981998),(1168,4990044759108665685488665401540742),(1169,1135024764445753439),(1170,9335043399330276221076),(1171,16913399905),(1172,10201571352),(1173,138548666687512),(1174,76473782476075430529114247),(1175,11437553313092724842521),(1176,74357239941053491283902614),(1177,9076811516241478590614),(1178,131951596920856),(1179,846777897163235461),(1180,16912678936),(1181,15436677161),(1182,1139548160853319868),(1183,138552693219412),(1184,12214837302),(1185,7969952822025031950489),(1186,1022420481855627428),(1187,1022418282630906004),(1188,968391031027835033),(1189,1085498367181136048),(1190,16107995304),(1191,14228103252),(1192,8523224525002509566087),(1193,2064497),(1194,8449437547608159715461),(1195,9076874545743393079471),(1196,1085498367181185200),(1198,138551351042112),(1199,8523251547150365401238),(1201,1085497266327330992),(1202,9076816013242291151026),(1203,6789194547778630516869),(1204,8892344072204908544136),(1205,954848893111279751),(1206,9335065929974743187604),(1207,16107601972),(1208,1085493419445952713),(1209,16912908340),(1210,139101174472878),(1211,138550545735732),(1212,1108016365720871110),(1213,954875284611965093),(1214,16913399873),(1215,16107765801),(1216,9335115476717939490980),(1217,15302459518),(1218,125357748633630),(1219,16107995336),(1220,125357748830262),(1221,125358554284116),(1222,16912449601),(1223,2064449),(1224,138554573095036),(1225,16108011621),(1226,8892344075504718643407),(1227,125357748813876),(1228,138553767559292),(1229,846777897163571333),(1230,3394583752915957235732),(1231,3394583752915957219336),(1232,76473671863186975331123381),(1233,9261373529272213880982),(1234,129757876101316),(1235,869299739899117598),(1236,869298094457921700),(1237,27808430076882417189330964),(1238,139102986404027),(1240,65289669037080275546341511),(1241,9335025395928628043977),(1242,981897982156210240),(1243,119860593524862),(1245,8523395679932775022793),(1246,869298094457921684),(1247,9076798001594171465878),(1248,1139542110049312935),(1249,9298127387684947132540),(1250,1139516820879220884),(1251,16912466017),(1252,2064481),(1253,1139516820879220900),(1254,16912449633),(1255,15033409632),(1256,8892235975917911023752),(1257,108312969494662),(1258,74357461157846294518423702),(1259,76473450488747290592059524),(1260,16913268832),(1261,1040449725718405270),(1262,76170185763930494244798588),(1263,1572961),(1264,13422567496),(1265,14227873876),(1266,132504104681649),(1267,16913006689),(1268,869292043318198288),(1269,11437229051169768464409),(1271,138553498525792),(1272,8043748802220925706372),(1273,15301615657),(1274,9076883578784056795311),(1275,990910679573217413),(1276,7121289989799294664863),(1277,14362091606),(1278,7969961829224622252167),(1279,1040453574143418569),(1280,8523368657784785150088),(1281,68916741670855888258367620),(1282,1008926177124515936),(1283,8523395679932774531204),(1284,1139543211977056432),(1285,1139548160852983981),(1286,9335178533707510620334),(1287,9335178533708785852597),(1288,8412697195593711812805),(1289,702630816807034901),(1290,27808430076882417189363737),(1291,1080983771162443888),(1292,999917878961954963),(1293,9335137994716411928752),(1294,7969930301278451204229),(1295,68916741666347340694356100),(1296,1085493418237755565),(1297,9076798002144061571207),(1298,7969952822025031950483),(1299,8191327264457543311495),(1300,69219342056131922356371588),(1301,7895918079571503816727),(1302,76473671809121789301661864),(1303,1067478469435760772),(1304,76473450484245343721824413),(1305,74355948497810652570968233),(1307,11274821672),(1308,1139548159779528892),(1309,1139548160853319900),(1310,1085493418237993136),(1311,11275083816),(1312,131954818482248),(1313,131404995559591),(1314,7785431306752970793092),(1315,12617996332616766644255),(1317,1085493419445756077),(1318,131952670220328),(1319,129757876101284),(1320,9076770979996407218326),(1321,609136019573626447386241253544),(1322,8892371076208741654664),(1323,8449622216635707965641),(1324,1035925232349929606),(1325,569509848836932696514374058118),(1326,1085497267669508272),(1327,8302025743849005637833),(1328,238045945315348),(1329,7268863942938726662278),(1330,1261037034668236822),(1331,12544222866020157857817),(1333,1535760461839351828),(1334,1387141674270367764),(1335,76473265962750964663812252),(1336,1080994217999245484),(1337,8523251547150365376678),(1338,72241804197143180798927044),(1339,8892344075504718635209),(1340,8117540287063193264261),(1341,828759099802173573),(1342,139104060407987),(1343,626470506182461397389085671592),(1344,1040457421293019305),(1345,1013429776953188487),(1346,16108011593),(1347,1139543212245663908),(1348,9076870067985174880457),(1350,1071983720075550921),(1351,15237433991081979469849),(1352,64080447956958928911794201),(1353,990909029500002437),(1354,8707894651363075236021),(1355,1139540463332106397),(1356,8523368657784919343254),(1357,1067452079008948356),(1358,76472970796820940098805928),(1360,1139548159443738781),(1361,7822122094977765023765),(1363,954848886466486293),(1364,9335137999112780685444),(1366,8449581680390569533588),(1367,1139528917520589001),(1368,8781690619463803961513),(1369,549710667369995835210221011076),(1370,1085497266528592041),(1371,76473782453540939986329746),(1372,3468379745756301697044),(1373,864795044384989340),(1374,1040455773166313607),(1375,8449433044008532385925),(1376,1022421581635739802),(1377,11437373172956055117849),(1378,9335065929974877429893),(1379,1071983720276615337),(1380,963883583378350217),(1381,11275313192),(1382,1008926177124515967),(1383,1391641423861981206),(1384,959372835650085017),(1385,15237433991081509568537),(1386,9076653869361651949734),(1387,1112492474403037348),(1388,11363649245956354228265),(1389,810742502202318997),(1390,131953610186806),(1391,12885934205),(1394,12080390196),(1397,8523251546600475140246),(1398,8892344072204908544196),(1399,123705326813214),(1401,9076838540037124972679),(1402,74356059178275094828253334),(1403,16913006719),(1404,123703514365976),(1405,8892344063958369992857),(1408,1139543212245418148),(1409,138553498501185),(1410,1139548708260118654),(1411,15033417793),(1412,1135026966690889852),(1413,1139536614571745481),(1414,59244006547491298290204724),(1415,1013429776953188478),(1416,1035947774888738918),(1417,138553498411104),(1418,8892344063958235553945),(1419,1085493419445690537),(1422,123708011167772),(1425,8264952076524132671509),(1426,8892344063958369771673),(1428,8892235968219517862033),(1429,1040457421158785193),(1430,68009493773195772754575508),(1431,1261055726500126740),(1432,132503634845865),(1433,8892168405978568753288),(1434,10330568523584068886553),(1436,1139540462862180517),(1437,106115691372716),(1438,8523224525002711048342),(1439,125909249589285),(1440,10847144917140509089798),(1441,8523251547150365376681),(1442,40047658884367738124248332023035863209),(1443,8449478081654274990216),(1444,55617081744409742328144007),(1445,123158188253248),(1446,123157382946868),(1449,1139543212245614788),(1454,8892407130296810021038),(1457,702645113209921557),(1458,8264843990133075779605),(1460,1139536614974136489),(1461,9076883578784056729766),(1462,8892393607403165581487),(1463,626470505961064443005818544297),(1464,6308091860250353609142682482032660),(1465,1139541013222080686),(1466,6936804533563708219540),(1467,995412079304810628),(1468,2821372337703397568968753383173936419148341380),(1469,69218825511269061470003365),(1470,564556275143456272935235666085),(1471,1139543212245614756),(1472,72846303851796762539057302),(1473,5132046386042113369219328722149532),(1477,626466576952132673365574328488),(1478,4685864854621132103700),(1479,4685864854622742921247),(1481,139102986657980),(1483,76472159068023553353031744),(1485,626473226634328275044904861855),(1486,1085494517749637296),(1487,1085497268072218831),(1488,5132046386646723816954834885968040),(1489,131953476304948),(1490,4685864854622742945823),(1491,1071983718196191407),(1492,1031448572972146821),(1495,9335137994714801250492),(1499,125359359328352),(1505,1080970023709573216),(1507,596756922297671263832467906713),(1508,8523251548799699968166),(1510,15302197374),(1513,16107503742),(1514,76473450461706452783661182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970206,get4 s1970206 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970206 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df20fdc32f1181 0x5c202810500c2 0x7b418c838a80c3 0x6b445184c10abe) (w 0x2a404f865b06b2 0x19cc0328a5516ea 0xb02082c7190d3a 0x15ac0e381a70386)) (q (w 0x26d41eb854b02fe 0x26435f870b110a 0x71e1eb8b9c8387 0xf7c100c5370ad9) (w 0x166459881c7136a 0x5400242c18b2e 0x114c31680c3068a 0xd1c1dd834d0b76))) (q (q (w 0x116c01686490086 0x108c20280cd0e3a 0x191c2f9861d01e6 0x1024425863d1022) (w 0x3641d0400587ea 0x266c4da8b970102 0xe8c2c7817f04f2 0x1d3c48482330502)) (q (w 0x70c2d98471000a 0x13843b38405020a 0x14343ba82c1141e 0x1dac03085190e32) (w 0x2d2a002c0170a2e 0x22fc2a682131296 0x146438c8061000a 0x14343ba85170ed6)))) (q (q (q (w 0x1600b877d002e 0x26d42a683d70ac5 0x24f4188859703c6 0xdd45d340158a62) (w 0x22fc2a685630aca 0x5e4278832f002a 0x144c3b5877509ba 0x2cca00ac5310a3e)) (q (w 0x15942b689c10702 0xb0c28882130ed6 0x137449e8775117e 0x63458084f30afe) (w 0x1dcc29880150e32 0x160308017000a 0xb63bc85c50ef9 0x16ca002c017000a))) (q (q (w 0x152c4db4017890e 0x30e29c81e280c3 0x15fc2cc89f50b6e 0x152c54440d98b66) (w 0x70e0ff8564820b 0x70a160c54f0ac5 0x7a427941c38412 0x27d40f143158f62)) (q (w 0x1362194c57f0b32 0x2dca1b5c3d50976 0x126c2d7436d8b32 0x2324213436f8a7a) (w 0xe061d6879086e3 0xb142d9836d0b6d 0xe5614f82da86db 0x18fa1c0c3810b5d))))) (q (q (q (q (w 0xdb21d1c53f1672 0x11ac201436d8926 0x8e42f282ad0122 0x1be1db806e8123) (w 0xf4a1d3c4450ff9 0x110c3cc43b78b1a 0x11ae1198abe87a7 0x21d223bc43f1589)) (q (w 0xa0459e44878512 0x132e1448820895b 0x2c32271c58f13e9 0xa2c5a344e58b3e) (w 0x75614781d48a47 0x11a0a6ca1b0299 0x11445bc4015802a 0x72638181c88b73))) (q (q (w 0x2e322ecc2871235 0x1345e945df8132 0xb5c249887a809b 0x14c454a893c8bcb) (w 0x12d424084d88bd3 0x16dc2cc80c2896b 0x17de16280c38b66 0x3fa2fec3d70561)) (q (w 0x211458a460580a2 0x14a2304c3f5164a 0x2b1c5408143078e 0x78c2bf81788287) (w 0x80c45f8311127a 0xf5400545298ac6 0x153445f461587ba 0xd041f0870d0ac6)))) (q (q (q (w 0x137452784f1032a 0x474156461f8a62 0x17ae2f585ec8c53 0x5fc0e381ff036d) (w 0x14a62948a1a8c57 0x18b658a87930b71 0x1aea31bc2c30599 0x222231ec6970132)) (q (w 0xdc625880d106e2 0x1afa31fca130e99 0x2a330c737013a 0x14dc51845418a82) (w 0x19fe58380048ce7 0x1ca2341c7530e3d 0x142e28587270a1a 0x1a1e39285130fb1))) (q (q (w 0x1a2e00285c90cfd 0x1a6628785130e5d 0x1c9a34dc5c917a5 0x1a0e3a986830a2e) (w 0x1b6e00285c91799 0x13740bc83290bd1 0x144c3fa45e98b1e 0x14a2380c7330dff)) (q (w 0x14c42f4852d07ca 0xbfc14b82990db6 0x290214cc68b000a 0x1a6a294c97f149a) (w 0x1c9a14cc0050532 0x2c1a2f4c5170a3e 0x1ccc28f87b71436 0x14c426e8315000a)))))) (q (q (q (q (q (w 0x1414185c90d37 0x26da14cc6db0532 0x1c0e2bb8597020a 0x1c4e1ba83a90681) (w 0x140c0d988d50ace 0x16640f1854d16d6 0x5e4125893d0aee 0x13c401382990526)) (q (w 0xbfc20284dd149e 0x6ce36d8531000a 0x6cc00285c90e01 0xa4e31a80048367) (w 0x1a6c36d41b38366 0x1a6e2bb8b6a8533 0x1c6e392851f0f51 0x1c9e2bc858704ed))) (q (q (w 0x158c2d7848100c1 0x187c19783e50e06 0x1c0426e829909e2 0x1a2c36d8531080a) (w 0x293c0f787b08533 0x172414c46db89ba 0x1ad214cc293000a 0x1d3431f809b02c2)) (q (w 0x1cae53086508e53 0x120439ac11d08dd 0x78c2c28331136e 0xd1c37d850908a6) (w 0x1cac21384290942 0x39435a866700be 0xca40bf80c101be 0x163c0d58b8102ae)))) (q (q (q (w 0x22ac1fa84050846 0x2062213c29907ca 0x1ad4066807d0602 0x4fc213876515de) (w 0x2ae435a4301800a 0x99420544278c12 0x11f4441884b0566 0xfd40648b2f0bde)) (q (w 0xd44198866a84cb 0x2c9458a85b909b2 0x12ac13286b508a2 0x1bd421384a1095e) (w 0x1d341f287290602 0x1fbc3ff87a11306 0x175c202859f0846 0x99633f80050532))) (q (q (w 0x1d1a035c06b0fdd 0x1f62159c7450a1a 0x994035430190b2 0x28c2132c0050b92) (w 0x2e7a198c5310926 0x123c1a0870507ca 0x1a2c1988b830902 0x137452784f1031e)) (q (w 0xa6400282ff080a 0x1d0a198c2650a62 0x39433344278bae 0xf2c488814f01cb) (w 0x155c1e783110546 0x158c1098b3105ee 0xf942398a1b1156 0x23e21e7c5310f6e))))) (q (q (q (q (w 0x1ad423884538192 0x229c1b68b251706 0xf9450d85630426 0xbfc1fa86f50f6e) (w 0x14441e78531000a 0x994198868b0fea 0xf3e34587290532 0x2c9436a81f70d69)) (q (w 0x158c10988a706da 0x1edc3b283e51436 0xf3c3fa85110a62 0x994198868b000a) (w 0xae400285c90532 0x9743d141f7800a 0x1aac28686ac84cb 0xbdc452816e8663))) (q (q (w 0xf9459488ab0652 0x163c0d58a731306 0xa04345800505fe 0x1ac0fb82330532) (w 0xa6403584ad04ca 0x26b40f1426583ee 0x172413243cf917e 0x14343d64265800a)) (q (w 0x14443f2447d8a2e 0x23e223ec47d0f56 0x84c3f844ab88e2 0x33445584ab079e) (w 0xfd44c1876507ca 0x99434581f70532 0x12ae00285c90d6a 0xb5c2bf88850e05)))) (q (q (q (w 0x17244c18b63114a 0x1434581f70956 0xb5e00285c900d6 0x260c4db83511649) (w 0x1a2c14c8481091e 0xf641b144ab85ae 0x2ac44a5856b00aa 0x784109854d14aa)) (q (w 0x108c25582d5079e 0xa6416b828f0d16 0x2b2455844ab83ee 0x12b60f0854d14aa) (w 0x12ae00285c90955 0xa3c22881570c59 0xa3c255847c851f 0x1014211826505ae))) (q (q (w 0x99634581f70532 0x3c008800b0641 0x15fc49e8b6f051f 0x2dfc5438481091e) (w 0x7dc3458265031a 0x264c02241f78532 0x9962bf85b2808b 0x1d1a0fbc1f70525)) (q (w 0x2f2149c7490a1e 0xa661b38b2d02c2 0xb5e3d9850f0f59 0x3e2255c82301f1) (w 0x165c2d744af9012 0x14c436d88628b73 0x28c1fd887c8c13 0x241401184208c5b))))))) (q (q (q (q (q (q (w 0x123c3e0466b867a 0x137445b467f8902 0x1ca605b841a8d17 0x74453d81f30339) (w 0x6ac2c789208e57 0x884485856c8e77 0x13740c789048e8b 0x1e361d483428ecf)) (q (w 0x1e6629b82671365 0x16041fd8aa1016d 0x112c2458a570842 0x4418d47a38666) (w 0xce619e8339001e 0x23fa3d5c1650d8d 0x2ac33c47ad819a 0x5f45e347af8142))) (q (q (w 0x122c0d5828901b2 0x8845e3417d8b1e 0x2cec35047db850e 0x1f9e1a187828fcb) (w 0x2cea3fbc22b15b1 0x1ff6187856d0a72 0x8162bd857d0409 0x14c419986bd1559)) (q (w 0x120c1fc84188d7b 0x20762e388669013 0x2b0c13182b502e5 0x17b4441881314da) (w 0x33411580f90bde 0x183c5364173812e 0x10aa410c0f9056b 0x1834408870f09fa)))) (q (q (q (w 0xa4403288b489fb 0x11bc40f841a8e1f 0xc3a40fc59707f2 0x11e2411c2210522) (w 0x17bc2f688831022 0x14c436d447981f2 0x32404b84788db7 0x16b427489b6905b)) (q (w 0xc7a41ac483092a 0x106c21083fb0f26 0x2540bd8b49106a 0x34427e82450486) (w 0x108c254825d0456 0x9d2121c2af0dea 0x274c20e857b0b12 0x34c0818101039e))) (q (q (w 0x2cec0d18487111e 0x1ad414882430eca 0xb3c4ba86d5105a 0x108c25482af05a2) (w 0x176a069c2210dea 0x34c121c50d0a22 0x34e2e387f50e02 0xa442b285310e55)) (q (w 0x1ad45ea84878a4e 0x1b544f2854d105a 0xb4416782bf12ea 0x108c2548241055e) (w 0x13f606985c70dea 0x1254266806111b5 0x2052266c4710906 0xd1c26685b30aee))))) (q (q (q (q (w 0x204432e880d0bb7 0x197659a85ed0be6 0x193c32c85db0855 0x1d9406888290c36) (w 0x1ad441182e10fb6 0x10ae11084230cba 0x16cc13281a70d35 0x10ac36a84990bee)) (q (w 0x176e28f888a8857 0x34c27e842b0e66 0x171c21184a90dea 0x37c53d866681a7) (w 0xa141d281a3111e 0x1b5417a81730eca 0xbfc16882cf12ea 0xc9a1d2c13f0ffe))) (q (q (w 0x1b540b98765134e 0x88435a83a502a2 0x4fc3ff82ff02aa 0x34c0a8c701027f) (w 0x34c09f8bd50b8e 0x4fc39985db0b8e 0x277c40e85c701a6 0x5ce313861a81a7)) (q (w 0x1eda193c0d11586 0x13f622783a58a22 0x17dc2d985fd1609 0x5de24c82d102ee) (w 0x1b5412182af1059 0x13f435a845702ee 0x12a437a87010442 0x5443fa84c90846)))) (q (q (q (w 0x34e2e3881d01a6 0x176a0a8c51f0f6d 0x20740bbc73317aa 0x1ad227ec5c701a6) (w 0x1b542a68487105a 0xb4416782bf12ea 0x13f4110842b055e 0x90421184a90dea)) (q (w 0x10ae06985c7103a 0x34c215813f02ed 0x34e4ef881d0b8e 0x8ac06888d305c5) (w 0x5de1bf856a827f 0xb8e110828b061d 0x2492121c2cb0485 0x195c07c84cd012a))) (q (q (w 0x1ad41708a8f0bda 0x3c4110828b05c6 0x78a215c2cb0992 0xc442b281790a9a) (w 0x1fbc29884dd019e 0x1fd421587330a32 0x1d3416580d10486 0x4b40c88bcc8623)) (q (w 0x5c4112830f1676 0x1d9413f89cb0f3a 0x1bd40e482cb0622 0x108c3a6881d0952) (w 0x277c2e380d30992 0xa2c0c282528623 0x90e121874c8857 0x2e6c17a85830855)))))) (q (q (q (q (q (w 0xb2c110828b05c6 0x120c24a8060899b 0x14c443180cf0aca 0x90c3fa88570fde) (w 0x20743a684cd0596 0x277c18885c701a6 0x106c0bb845681a7 0x14c0384177883e)) (q (w 0x7740ef82fc80a7 0xc7c05b841e80e3 0xce4008800b001e 0xba419342438a7a) (w 0x1b6435d86970623 0x15fc49e44fd8e66 0xcae19580fe8bb7 0xce22fbc4991541))) (q (q (w 0x189e51d8b530b2e 0x285a32bc5971475 0x12544db46598b2e 0x1a6e18485b28cbb) (w 0x1c023c9c48b0aee 0x2f343f1848b0c12 0x34c5db47db81a6 0xc2406c850a901b)) (q (w 0x5ac14a848b0f26 0x160420c40d9901a 0x1e4e258882c852b 0x2046157815d0db2) (w 0x13f41878b3b0e2d 0x14e42cc815d13ca 0x1aec40888e10b66 0x5ac245869702ca)))) (q (q (q (w 0x12c441686cc89fb 0x57428c86ab0dda 0x204616882af02d6 0x1b3437683270eb9) (w 0xb8459d85190d56 0x16640ae89e5061e 0x204447085b30a72 0x13f40b5848b02ca)) (q (w 0x1f6c06c880d11ae 0xc9e36d868681b3 0xc9c117c51f045d 0xc9e39284e10ab2) (w 0x13de27b8adb083d 0xafc4ba89e516d9 0xce4376c3d909fb 0x15fc2c0859709ee))) (q (q (w 0x122c47085af059e 0x34c06c8531064e 0xc9e2e487e281b3 0x36406984f78ee2) (w 0x172402387188ebb 0x14b2023c0d9179a 0x28ec2c08a570c12 0x11e3ae80470916)) (q (w 0x13842ac82cb045d 0x34c392880d09ee 0xf6415840d9808e 0xac61e789e5045f) (w 0x165c2cc82d50c5e 0x238429b851910de 0x12aa304c48b0596 0xac431c44ab8962))))) (q (q (q (q (w 0x165c2cc82d50c12 0x238429b848b10de 0xac606c80470596 0x172438c85190ee5) (w 0x1cca158c2b1179a 0x160452b860982a2 0x1c623aec48b1476 0xb2c3ae85c9002a)) (q (w 0x122c02382b110c6 0x145c424401581b2 0x121c180404783ee 0x207c29b8a050a9e) (w 0x8843eb8047104e 0x2fc0f081dd02be 0x30a023c1550846 0x6745a440bf92ea))) (q (q (w 0xa4402387af0156 0x11e05f81dd0442 0xe0c1048335110d 0x106c20f817708ae) (w 0x69c18040c383ba 0x1bac17a8077041e 0x14dc502854f0f26 0x16cc2d786cb055e)) (q (w 0x30c2c083f90bee 0x77411084230fc6 0x11c3548743017e 0x145c2fe87a880ef) (w 0x16cc29b8597140a 0x33441082af0b6e 0x1d6a061c0bf0442 0x8843eb80c3062e)))) (q (q (q (w 0x2543a180bf03ba 0x11e02386a900ee 0x28141ed80530cf1 0x5c429b80a5016a) (w 0x21bc2db89250b2e 0xb2c14580f1099a 0x2fc0ee80470392 0x71c3d440478442)) (q (w 0x14e3eb85170602 0x1de11083d70ff9 0x120c24a80531409 0x34c00a8221008e) (w 0x14e1eb838e808f 0x11e069804709ed 0x30e24184951409 0x13a40f140d98c4e))) (q (q (w 0x15fc2cc8b691662 0x13a44ba41778a62 0x24f427b82b18442 0x11c29880d902ee) (w 0x260a023c01501a6 0x88406cc06b0fe2 0x29b21edc48b017e 0x88418b4457812e)) (q (w 0x1fc4351448783ba 0xc0c10744cd8662 0x165c1b1803b0b66 0x15340d384c1095a) (w 0x774110847d0bea 0x1bbc18886ce8077 0x5944a5815d0a9a 0x145c28684cd0076)))))))) (q (q (q (q (q (q (q (w 0x28240b5848b0846 0x25c410403b8442 0x17dc2d986cd055e 0x1aac31c80cd0b2e) (w 0x28240b5848b0076 0x1fc4159403b8442 0x13ec16c4303932e 0x121c181803b05d6)) (q (w 0x122c05f822101a6 0xee00a804707b6 0x252c18e86fb08f9 0x82c05280b5001e) (w 0x24942bb85970a6e 0xa2c43788e105c6 0x2fc110803b0596 0x8bc00a80470916))) (q (q (w 0x54110848b017e 0x4fc37a403b808e 0x55c59283470efa 0x1ad424587e90942) (w 0x136209fc74d1306 0x1d44db84c707c2 0x8be245844d02ae 0x1d940be84cb06cd)) (q (w 0x2c9454988ab033a 0x4fc35a822f07ca 0x26da09fc48b0846 0x32423c417d8f32) (w 0xb661578095045f 0x12d42d9841b0dea 0x5f4245859707f2 0xf943f484a10e9a)))) (q (q (q (w 0x122c09f89830896 0xf3c10980d8827f 0x36609f848b05aa 0x4fe3b985170ed5) (w 0x28408488730639 0x131c0ce83f90836 0x112c0ab8b251526 0x106c16c86de82fb)) (q (w 0x165c1fc84b50b66 0x1e644da42d98916 0x12840be869d05b2 0x112c1f287e91156) (w 0x122c2118737027e 0x5bc1268b2882fb 0x12d42d988410836 0x8244da859707f2))) (q (q (w 0x112c1f2894b1412 0xb541e78213027e 0x3642e4817d0392 0xb140b740d98916) (w 0x84c11181ed02fb 0xf2c1e2894b164a 0x72622587e906d6 0x1f9a0f6c48b1306)) (q (w 0x4fa126c48b13ee 0x72406c81ed0b92 0x5401d848b01b2 0x5dc313403b808e) (w 0x122c01d80d99476 0x44200ac015008e 0x1f8a01dc2cb0516 0x34c023c7df0b8a))))) (q (q (q (q (w 0x19643c840d3802a 0x5de00a894c8223 0xb20e4c9350d69 0x295c294402d8c6a) (w 0xb162e28bd283db 0x1d2416cc79309b5 0xabc16882cb0da2 0x16cc2c081ec8607)) (q (w 0x5ac35888050606 0x5dc01682c50916 0xb5a0bbc0d3002a 0x57426341ed950a) (w 0xaa41cd84d9058b 0x261c2e2844b0222 0x34c24584231162 0x160c1294111802a))) (q (q (w 0xb2c145886f031a 0x1fd43b387a285af 0x201428d850f0f6e 0x16cc29e865886d7) (w 0x1b421edc48b11c2 0xf6c15782d105b2 0xb5c1b585c50e92 0x540b581c90222)) (q (w 0x4460bb80d30916 0x136458804d06d5 0xf5428183cb09b1 0x1144c383510896) (w 0x15440d3850485af 0x14fc52b81e303da 0x15dc2c0859905ae 0xc0c47085b304ca)))) (q (q (q (w 0x5ac0e4804d0b8a 0x34c24580150222 0x5600a802d02ee 0x2382026c081016d) (w 0x160c165842b0a86 0x1362069c48b0f22 0x932088c44b07ba 0xc2438641778b02)) (q (w 0x1a6c2c0824d0832 0x155c2b442d78916 0x90c133878285b3 0xc7a121c48b0672) (w 0x2c42c0836f001e 0xce412187830c5a 0x544f142438916 0x7dc00a87bb03ee))) (q (q (w 0xc0e0ae86e684cf 0xdae00a81f71315 0xdbe3b685c90f8d 0x1f0c1edc5c50f8d) (w 0xb2c09682e2889b 0xb8e16a83ce825b 0x11e62a5854d0cfe 0x1c84256c51f0f49)) (q (w 0x2e8225ac01503ee 0x16e43e044c78c3e 0x28242b683d90cfe 0x1134266c5310442) (w 0x12d4133836b03ee 0x540fb836f002a 0x1c8428c87bc86d7 0x136e00a81f7096b)))))) (q (q (q (q (q (w 0x2ebc50d821512e9 0x99c1b584db09d3 0xdbc00a81f7089a 0x1ef226dc1f7002a) (w 0x13de0fb80150a1a 0x57437383110f55 0x1cfc4ba890b0eae 0x13dc3df84790a9a)) (q (w 0x29744a5816b0d4a 0x17143b687c30442 0x7dc00a87c70b92 0xdae26d826706d6) (w 0xdac22684cd06dd 0x540fb826709b6 0xb3c16587b0802b 0x14c451d88630afe))) (q (q (w 0x85e10b81e284cf 0xdae199844f0831 0x16ca1b7c1b514e5 0x113c5564295852a) (w 0x136e0c48b3a88f3 0xe2a27bc6250c05 0x37c07245438666 0x16e60c689ca81cb)) (q (w 0x1eda301c1c31169 0xea4278461f8a36 0x14343b94625875a 0x187c402462d8eea) (w 0x1b1428d86d08c3f 0x3c19084f08cb3 0xf0400883390016 0x2ad42b280750552)))) (q (q (q (w 0xc7a154c5310442 0xe943fa46c58016 0x1d1c288873c874b 0x20e04180b68d9b) (w 0x1b3e3cf82ed1791 0x1bbe3bc85150ee5 0xe1a010c021032d 0x28ca37dc391006a)) (q (w 0x16242bd8975060a 0xf5c1ef800a8ebb 0x36624580d88f07 0xb8a3c8c2ed11f5) (w 0x163c56a479383c2 0x1d423ccc1ab0502 0x10fc21947a38182 0x152c4bc47ab87ee))) (q (q (w 0x1f6e45d84088f5f 0x1ed23f3c09b01f1 0x1f843e287ed045a 0x140c02081b68fe3) (w 0x18442d247fd8a0a 0xadc04e847b048a 0x191432783248b4b 0x2452192c3f50be2)) (q (w 0x482308c09d14d6 0x51404482a30262 0xfba406c5b30c8b 0x20461cd839f00ea) (w 0x20441f28a570701 0x20461fc84810b2e 0xe822eac5d50fa1 0xdd42fd86b7032a))))) (q (q (q (q (w 0x1dba40fc393086a 0xe0440f88238baa 0x46c26c801507ca 0x54c08e82db028a) (w 0x16cc2d781f502ba 0x1f2a08dc5970902 0x78a40fc7a70a2e 0x10d42c687dd041e)) (q (w 0x156c40f839f0bf6 0x46c1f78a3b0ac2 0x4740a28149028e 0x56c00a839b073e) (w 0x16bc2d981f509b2 0x207a08dc5970902 0x1dbc2ea83e51476 0x542cb811b0d0a))) (q (q (w 0x46e24084d902ba 0x16cc09886850ba9 0x5bc1f281f70b2e 0x120417f84d907ce) (w 0x92c08741458236 0xa8c27a812f05b6 0xdec2d983811136 0x10dc21a857906ea)) (q (w 0xe6c1fe8685101a 0x13641f2811b0b2e 0x17540a3c48102c2 0xf940fb82ff028a) (w 0x224a0a2c48109b2 0x51e264816b028e 0x5263e885c50fa9 0x31c251415b83ee)))) (q (q (q (w 0x184c2f881c901f2 0x1bd216dc2930492 0x5ec16d86f10b8a 0x16cc1c084f5055e) (w 0x1a442bc859106ea 0x20344378437086a 0x13641f383e502de 0x4c609885b285b7)) (q (w 0xff434283a705b6 0x165c0a2814702b6 0x13641f281f70236 0x341b241458902) (w 0xa8c3228121086a 0xba412f41478b66 0x1b7c330874f0e6e 0x67c0bd89830b92))) (q (q (w 0x156c1d0880b0052 0x9942db879300de 0x37408081030242 0x17ec51180890c8a) (w 0xff434281470b1a 0xcfc0b0816b0236 0x13640b483ef1476 0xe6c2408597073e)) (q (w 0x1f52014c145080a 0xa4037c76f0b92 0x1a12014c1f702d6 0x40624085970262) (w 0x5bc08081f7103d 0x28ec01481450236 0x120426c83eb0b2e 0xc3c13585048263))))))) (q (q (q (q (q (q (w 0x16dc17685610ab6 0x1914076812104ca 0x16342fd8a230112 0xe7c1fe8685028e) (w 0x59408d84d90b2e 0x28ec098881f0902 0xa40fb84810b2e 0x7dc4114029828a)) (q (w 0x163440685fa8263 0x4c43428147828e 0xa41f7816d02c6 0x165c1cd839f028a) (w 0xa608d848109b2 0x12042cb839f028d 0x40608086850236 0x2044098c0150f71))) (q (q (w 0x120426c8169028b 0x4ba0a3c1010052 0x25b43a0846f0586 0x12042cb801507f2) (w 0x46c2cb85b30262 0x46e01481010902 0x4be3d2851b0f85 0x25b44fb808308dd)) (q (w 0x46c120812f07f2 0x51c0a283eb02c6 0xa424084d90b2e 0x204422640838202) (w 0x20c1f2802907ce 0x1f2a014c48109b2 0x146c28b87d11476 0x4062e287c28107)))) (q (q (q (w 0x7b208dc5c50fa1 0x9f2097c47d1476 0x165c55b41318082 0x2cec4ea81e2828b) (w 0x51c16785b2828f 0x47c047843d06ca 0x5940a2800d0112 0x1a14240839f02ba)) (q (w 0x11141fe85970b22 0x1d02047c4b30052 0x121a0a2c73f03ee 0x1e410785531476) (w 0x25d40d181d700b2 0x163c2d983050616 0x165c240886f073e 0x3ba0a3c16d02ba))) (q (q (w 0x9d411d81d700b2 0xc2c4ba81a3111e 0x185a077c5b3060a 0x30413a80f50452) (w 0x1f320adc7e50362 0x13c0ad81638a26 0x1a243538723012e 0x5b443787410d92)) (q (w 0x23c0ae816b01de 0x25d418282cf055e 0x542cb84810b66 0x540b18722809f) (w 0x23c027858f028e 0x120404187a6809f 0x12aa041c597011e 0x54041408f8192))))) (q (q (q (q (w 0x165c240869b009e 0x14c4376404f82ca 0x121c05f4083927a 0xc3a064c48b025a) (w 0x268457a40ef90ba 0xb2c13f812d0df2 0x24b433741478466 0x9cc2bb85910102)) (q (w 0x33c113867d04ea 0xb2c0c88b3b061e 0x27144e580230466 0x1b720adc27f02da) (w 0x122c26787b91432 0x56c2f28a9d1716 0x28ba0b1c01504fe 0x12d412b88e113b6))) (q (q (w 0x9e40ee82cf0372 0x242c880e315ea 0x1f2a0b4c23b001a 0xb6e39182278a32) (w 0x10ca0b4c01502d2 0x2dc4b64381869e 0xfae1fb843f08ee 0x5a425a816505b6)) (q (w 0xc6a0b4c163002a 0x2abc4fe89f11232 0x10fc12b847705ae 0x12d416d804f07ee) (w 0x820b4c01502d2 0xee42db8981059e 0x861ee832f0a7a 0x11140108a5f0f81)))) (q (q (q (w 0x160404181008043 0x19fc25b834f0866 0x164402784450042 0x1ee439084ad0f8e) (w 0x860b4801502c6 0x12dc3d58a19015d 0xfdc21f84770486 0x99c3e840838b22)) (q (w 0x13c04187230a3a 0x58c0b480210916 0x146c3d34021802a 0x122c142875d14ae) (w 0x3ba057c0d90fa2 0x16cc29f85991676 0x16e404180af11c2 0x841428015009e))) (q (q (w 0x3240a440838916 0x2be00a80830042 0xb2c096870d01a5 0xc1438680108193) (w 0x38c50c8277096e 0x3240b283eb0476 0x2bc2c8843f04ae 0x84142804f0106)) (q (w 0xcfc03b81008107 0x1f1c027870d0f82 0x17c1ce4077850a 0xf541a78389144e) (w 0x402057c4b71432 0x2bc33f85b71216 0x1f1c03b898b088a 0x19fc29e85b680ef)))))) (q (q (q (q (q (w 0x146c3d240c98f82 0x289c50c865481a7 0x34c22280af066e 0x13343e180c9096e) (w 0x1f0a03bc04f00ee 0x3d402185c5116a 0x8a412286130be2 0x68c44782750182)) (q (w 0x1dc157830512ea 0x1b1c2c8873f012e 0x1de14287c702ca 0x1be436e80e315e9) (w 0x59403b80af8466 0x20c3dc86a50b22 0x8600a8021050a 0x1de2c88285015d))) (q (q (w 0x9dc04982ed0249 0x164411d83ff01c6 0xc742a085b68107 0x10ec21b8439099e) (w 0x242c02240af888a 0x13542db80c98a7e 0x13443ee84b7086e 0x2be2c8804f015e)) (q (w 0x2bc2c080c90b61 0x9dc57a8279060a 0x20c2c886d70f0e 0x13c142816502ba) (w 0xc144478974815f 0x24c42d940c9850a 0x160c2c480c91472 0x3ba057c591015e)))) (q (q (q (w 0x34e142823904da 0x3be18782ad10b9 0xc1c13781f303a1 0xa142d880ef1676) (w 0x13c0ae81650246 0x640fc40d381a6 0x169c219831d030e 0x662c084cf09aa)) (q (w 0x642db853f0e55 0x21741878b3b04de 0xa142c880d30b32 0x594142808301d6) (w 0x66057804f02ba 0x2c1e483c7041d 0x133c26a8433063a 0x134c1c340d3891e))) (q (q (w 0xc740eb843300d2 0x4ba077ca7b0636 0x3bc222842d0f0a 0x9d42c1858701a6) (w 0xc2c4ba875d0346 0x2bc0758019060a 0x5b403b80bb0106 0x1014027816502ba)) (q (w 0x6614285910042 0x46a03bc3c70ad1 0x1f42041c7d51216 0x16dc26b85c50e8a) (w 0x840fb87d50106 0x2040a340838032 0x2be4e285b90dba 0x25d406481a30695))))) (q (q (q (q (w 0x1d0404182af0616 0x5943648099015e 0x101414280190d4e 0x89a00cc02103ee) (w 0x7dc00c872302b6 0x29fc3e540838042 0x14643d387d10f9a 0x1c8c28f851d0a26)) (q (w 0x84041801903ee 0x12dc22283808107 0x2ee18585b6815f 0x289c50c852b063d) (w 0x11141ea834f015e 0x1a0a069c4b70b22 0x131c29640ef8032 0x6420280ef0a52))) (q (q (w 0x27c457640218042 0x440058a170636 0x2822077c445001e 0x1fac05dc5370176) (w 0x1464077848f1616 0x2ec4a641018a3a 0x404317848f1616 0x8400c804f01a6)) (q (w 0x7dc3e040198106 0x5ac00c40218f9e 0x20e2c28432809f 0x34e1de800f06c9) (w 0x26da080cadd0ec9 0x4be50b811b8b8a 0xa20a3c31b04ad 0x12e407640298966)))) (q (q (q (w 0x1634428843302b7 0xf9450b4163888a 0x1114014850f070e 0x13c0b581630cea) (w 0xa44f8831b073a 0xfc41c74163888a 0x5a6541800f096e 0x111401489f102c6)) (q (w 0x58c0b4831e82c7 0x58e222802913e2 0xd5c222803110fd 0x61e2bb89a282d3) (w 0x14f447a42278b5e 0x123c1ab8169044e 0xe6422283dd155e 0x44005816382c6))) (q (q (w 0x3b20b4c4450052 0x9160b18229800e 0x9b607580e30635 0x46216bc2b708ad) (w 0x106208cc599057e 0xd2e19c833f8912 0x251c48243818bea 0x162421943c9832a)) (q (w 0xc7c21943eb8afa 0x172433343ef863a 0x35e06b8aea885b 0x113614588eb16e9) (w 0x196a22bc0150e81 0x170432f44878b92 0x140c10485548947 0xb2400944ab8a12))))))))) (q (q (q (q (q (q (q (q (w 0x4e04a809904aa 0x288a256c5c50ccd 0x12cc51144b5896e 0x2ae055841c898f) (w 0x201c266c2b70c21 0x1eba268c1f707ea 0x7cc48044d386b6 0x1b020f4c1dd03d2)) (q (w 0x14cc27845418666 0x15062a08aac8ac3 0x39e07080e70ccd 0x201c0b883e90e89) (w 0x16e609482af056e 0x68c57a823903c5 0x10c4ed88b503d2 0x17c453280ff0182))) (q (q (w 0x16442dc82490c26 0x25c079817b050a 0x21840638ace83d3 0x12a411745d5812e) (w 0x3cc2dc81e90faa 0x7a626486f5012e 0xabc18784db1305 0x29942f788830492)) (q (w 0x17543b28285012e 0x6244c1422f82f6 0x2cec35083a48953 0x7a411780c10952) (w 0x8842ea8765050a 0x7a637a817b103a 0x3043ea859115e9 0xb7c1508a65166a)))) (q (q (q (w 0x4a41208b3b061e 0x8840798019050a 0x297430287b68253 0x4a40f9816d0d1e) (w 0x184c2f886f50442 0x6440382b70492 0x25c0f487e301e6 0x3cc00c873902f6)) (q (w 0x1d9200cc1e90fc6 0x5ec37a80190baa 0x164401880ec8033 0x2bc1c480e70102) (w 0x27c44db8b0f0876 0x11041fb885508fe 0x137455e87328253 0x7a63db83a50a3e))) (q (q (w 0x12cc19c833f136d 0x199a117c3f7096e 0x147c0f48733031e 0x202432e41e98f6e) (w 0x173c40e880706e6 0xa862c983330882 0x11fc4db88430875 0x11041fb88550252)) (q (w 0x4a415087e28253 0x7ac19985930046 0xbd437a41298f8e 0x218c24587e28543) (w 0x1df401689df131e 0x1f1c05281e885bf 0x281c1d2433f8252 0x104c117848d009a))))) (q (q (q (q (w 0x26dc02687948953 0x1d424a84990aee 0x173c40e8807127a 0xfdc20984a90fc6) (w 0x2074431880680eb 0xf6455944db8b9e 0x2dc0268739001a 0x1364277816511c2)) (q (w 0x1f8c21f822f0832 0xfdc16f807509b6 0xef455940758046 0x2dc026800d086a) (w 0x10fc11784d90272 0xac61588626845f 0x173c40e88070a62 0x8be11787e313be))) (q (q (w 0x173c40e82a9100d 0x104c25487e313be 0x1d40f78197045e 0x4a43e3833f0046) (w 0x8c05081e88047 0xce2011c1290f8e 0x281c21c845d078a 0xce203ac58d07ee)) (q (w 0x22c2c5846109a6 0x187c0f4858d00ea 0x13b401383f7074a 0x22e2e787e280eb) (w 0x7a61e383cb0869 0xfdc20e80750835 0x8e09480230f8e 0x207426d82b104cd)))) (q (q (q (w 0x10442e7880713be 0x8c21f87e309de 0x14c44e340758f8e 0x1d41d2861f134a) (w 0x1f1c011843f0fc6 0xd6c30540238252 0x8c5e640758b1a 0x8be0138a028253)) (q (w 0x120c154c9c70fc5 0x71426042b188fe 0x27fc1df83cb071e 0xac44f8870500d6) (w 0xfdc117832d0836 0xa1417d422f804e 0x260a158c7870ea2 0xac2117c22f0882))) (q (q (w 0x77c2ea87650356 0x67435a86d503ba 0x28405180850e9a 0x10e41b0866710f2) (w 0x9c1fb817b0b1a 0x1ac37a822f082a 0x2163e380230252 0x1f8c1d48ab51039)) (q (w 0x1ac4ed86c30686 0xd843f1866713be 0x281c21c8a2f0972 0x214035858d13b6) (w 0x8bc20a802707ee 0x2163e380230252 0x18044f5850d0341 0x18340f286071026)))))) (q (q (q (q (q (w 0x8ac0ce82e505ce 0x5ec12088af10c2 0xe3c2af84c08343 0x260c458806b03ae) (w 0xc40d0874d049e 0x199c015803f007a 0x2043b286b50dea 0x304136884301ce)) (q (w 0x8bc04a8415010a 0x1fbc3e387ff004e 0xae09481bd0046 0x214c22e808111b1) (w 0xc40e289b70cce 0xe341eb83df003a 0x276c1aa89ff070e 0x22c403584410b1a))) (q (q (w 0x263c3be40859306 0x4a401580848343 0x199a011c7c70046 0x1aa015c8690352) (w 0x6340c28b3b0f32 0x1934225808a810b 0x199a094c015100e 0x138c1b788eb10d2)) (q (w 0x6440ca84dd1676 0x2145e68bd30e02 0x2163e3823304fe 0x147c26e873b0e65) (w 0x20409487b7074a 0x1e02094c7d50cce 0x22d440241c589ba 0x1fd4380850f050a)))) (q (q (q (w 0xf4018803f038a 0x8e42cd862883cb 0x41429981e3136e 0x163c4d287b709c6) (w 0x1c0459d851f09ba 0x64c08a873317a6 0x7940948027031e 0x29743f1412981e6)) (q (w 0x6ac110872b0b9e 0x260c458806b050a 0x544038129179a 0xadc12441298faa) (w 0x5743f14193812e 0x5408a88070b9e 0x79601187d501e6 0x660b280190da9))) (q (q (w 0x3940cb85cf0fc6 0x1d3409481ef03ca 0x1f5400a8807010a 0x62042c7c70046) (w 0x2204033401982ba 0x8b42c784dd003a 0x1edc3808159179a 0x17c459a851f0dea)) (q (w 0x201c0bd81930c26 0x2c7439980f3002a 0x1ce43f180190e9a 0x1d3400a88070b9e) (w 0x6443f240198faa 0x6413f8701179a 0x9cc475802a81cb 0x6140c58b3b111e))))) (q (q (q (q (w 0x21400c827f01ca 0x1aa00cc0230f8e 0x199c4c188b111e6 0x62c0c687c710d2) (w 0xfec512402b8516 0x199c1bc837d010b 0x149c52a854d0982 0x260c458806b1146)) (q (w 0xac47582bb0422 0x6340c2818b0516 0x175437a402b8f8e 0x1f8c0b286d502ba) (w 0x54403817b0b9e 0x8c3ea802b0e9a 0x2a6a00cc0190eca 0xccc11689a5003a))) (q (q (w 0x1edc39c8bcd0fc6 0x144c3fa851f0b9e 0xae3998015100e 0x26dc43c847f1189) (w 0x2bb4299835106b2 0x1374225833309e2 0x147c5e687e30f6e 0x201c2e787390e02)) (q (w 0x1f540158733002a 0x6601187c70032 0x682015c3fb0839 0x8c3ea80150032) (w 0x1f5400a898e8033 0x6435a82310046 0x1f5400a88070116 0x5ac0d040198046)))) (q (q (q (w 0x9ec5bd89a48047 0x39625985fa8117 0x4a6145822103a1 0x2aa0acc35515d9) (w 0x12f437a40ab866a 0x64e242841a830b 0x7961fd80a50835 0x7be2b885730c81)) (q (w 0x7bc266856f0b49 0x9b6348899e845f 0x127a139c53b12c5 0x2a158c397073e) (w 0x149a16fc9f1069e 0x2da4429867b05a6 0x13741f68abd0b1a 0xb4e43b8ba30526))) (q (q (w 0x1cf20a2c559028a 0x156428d829313fe 0xb9e23f88e685cb 0x12f419fc2df0871) (w 0x3a41fb8aaf137e 0x8061f182008687 0x9b21d4c007016d 0x25da136c4710926)) (q (w 0x3a449943bf88ae 0x8542ab43c58b22 0x25da1f1c56d0ac6 0xf7c51e43ed83ee) (w 0x8544ba80ce8823 0xe9c19688e6819f 0x10561fb807502b2 0x164c1b9885505cd))))))) (q (q (q (q (q (q (w 0x10fc1fb84150566 0xd2e1a588e685cf 0x11fc07280810835 0x2af43b3867b0696) (w 0x163426e80750e2a 0x1cf436689970a3e 0xb9e1fb843f05ce 0x269220ac58d09a5)) (q (w 0x12a619c84398a66 0xb9403a84b30695 0xb9c3a4829310ee 0xfdc5728743087e) (w 0x2b9426b87428527 0xb9e572874285cb 0x2d321a5c975175d 0xae439b8221029a))) (q (q (w 0xd5446b829305a6 0xace159874d08ae 0x17f4172865711cd 0x33c1a584110ada) (w 0x115c16982b30a62 0xacc50d84268573 0xae439b845705a6 0x1c5428984e485cb)) (q (w 0xa4c0a28473066e 0xb4c159853109c2 0x13743a3414588ae 0xc5638a83150a26) (w 0x115c3a184450051 0xfc4070867a884f 0x2c941e5843b02de 0xf9416f88e7071e)))) (q (q (q (w 0x28ec2b1848f088a 0x1d0c21383e506da 0x84c11181450572 0x14c418a8b310b32) (w 0xb9422b82d30566 0x51615c87370bae 0xd5426e82090a11 0xace2a985550b1a)) (q (w 0x1e5a02ec05d1489 0xd8454c42b9872e 0x8ec071827885a7 0xd4c2a142e58b22) (w 0x5144bb431580b2 0xea600683a8828b 0x109e20c880108dd 0x2cb222bc20b0aa9))) (q (q (w 0x1b2205ec03f017a 0x2bca239c6a7012e 0x2c22269c58f06b2 0xed42a28461020a) (w 0x241c2788191083e 0xccc34583fb014a 0x134c5d4865f0b1e 0x25f43bd43b589ba)) (q (w 0x13cc0fa85351352 0x22e220fc4dd0322 0x138c58481e30802 0x11862c78545020a) (w 0x95413484570a09 0x135e119858f0122 0x135c125829f0d41 0x162c1ff8087011a))))) (q (q (q (q (w 0x178a26dc2330b1e 0x9ae119825504d6 0x1414135824f00d9 0xa9415382ab0aaa) (w 0x163c0f184db0b02 0x162c046827c80db 0x6c4128859d0416 0x14cc27a806d03c2)) (q (w 0x11841cb839b065e 0x197c1da82330b1e 0x107c26e84d31752 0x944105827c80db) (w 0x135a155c58f0362 0xa7c008836312e2 0x163c3c0827d078e 0x1604006823309ba))) (q (q (w 0x23404383ff07f6 0x9a412a43b58802 0x42134c233053e 0xd0414fc545020a) (w 0x92c27a84f30762 0x163c048895f0586 0x16040ef800909ba 0x100404683ff07f6)) (q (w 0x9a41da85048497 0x13742c780870496 0x444b88362810f 0x9f41e3891f01c6) (w 0x166c00687810a0a 0x8cc043858b054e 0x92e0f0858f09ba 0x13d427983b1053d)))) (q (q (q (w 0x2044af824f0dee 0xa9c125826b014a 0x24342cc82a50b36 0x163c0ef80870b16) (w 0x1ce2043c23309ba 0x6440bc84f30a6a 0x21c26e81b103c6 0x13cc29a84568497)) (q (w 0x9f413c81e3049e 0x21c11980810556 0x92c2828781078e 0x962127c58f09ba) (w 0x9a60c884f303ea 0x1ce40fd85970021 0x38c04683630b16 0x9a40f18b6b0556))) (q (q (w 0x1e0428283c7049e 0x163c00680870496 0x2552043c23309ba 0x2360ca8ba90dee) (w 0x142425581b50739 0x13742c7808d104a 0x19e20fdc0870466 0x92e32d86670b96)) (q (w 0x201a127c5cf0e35 0x2ea4127826b95ee 0x163c28481b50496 0xa7e14084dd010e) (w 0x9640f1840312c9 0xd8c37b8535073e 0x1c0ca8ba909e6 0x10062e087d4876b)))))) (q (q (q (q (q (w 0xed412584d3049d 0x21c119858f053e 0x9ac26e873909c6 0xf44a8424f8502) (w 0x234412824b0a12 0x21c11984dd0b1e 0x13c2125c24f007b 0x14c419485b316ee)) (q (w 0xd7c1558555117e 0x6d43c08505007e 0x5e4119858f09a6 0x6cc337424f89ba) (w 0xa04043824f0caa 0xaac45f82588367 0x6545d481150dee 0xa0c11984dd0366))) (q (q (w 0x14c418d84f0853f 0xa7c04681fb049e 0x93e043823309ba 0x10043e9424b8496) (w 0xd7e2e08666853f 0x17243bd44018cbe 0x197c59d836e88af 0x9fc0468087083e)) (q (w 0xbe220fc4dd0466 0x25447284b108ea 0x199c33c86e30322 0x26f432a866f063e) (w 0x142447581b51352 0x163c0fd882509c6 0x8cc13f808d010e 0x92c127841f09ba)))) (q (q (q (w 0x11d400986488497 0x19dc0028b09094a 0xe8433386790182 0xe7432a83990cde) (w 0xdbc4af80d7011a 0x137417f82f304fe 0x2bda002c0870466 0x4e12580050b3e)) (q (w 0x1edc2698ba90ccd 0xa0400987330a3e 0x1401e808709ba 0xca404840138496) (w 0x1ae40fd88bf03c6 0x5e417b82330b1e 0xd8c3c0403d89ba 0x22fc0d882510aa2))) (q (q (w 0x6545d486f704b2 0x137401e81b3000e 0x4c135803d8466 0x78a002c24b000a) (w 0x9a412c85450586 0x13d427986f70676 0xc740ca8ba9076a 0x14142818251036a)) (q (w 0x21c11984dd0b1e 0xf601e824e8027 0x9437b84d30635 0x13740c8826909ea) (w 0x1362046c0870466 0xe6c1a084f10ab6 0x162c201846508be 0x9f422a8005054e))))) (q (q (q (q (w 0x247401f891f0506 0x163c26981b50f02 0x4c043823309ba 0x78c01e80870802) (w 0x117c26c4091811a 0x156c2c5800b08ca 0x11542a282a50a96 0x1bdc19d8259000a)) (q (w 0x6545d484f509e6 0x163c0f1809108d6 0xf4009823309ba 0x2ea41b14005811a) (w 0xaac3c0803f063a 0x137400281b10aa2 0x1600980870466 0xfe419c8561001d))) (q (q (w 0xfc13e82a70b16 0x78c119850106c6 0x1426e84e31496 0x62009c54b0b1e) (w 0xf60da81950946 0x24627a89050635 0x24420285310079 0x21c0098509036a)) (q (w 0x13c42c7800509ba 0x14240da809113a6 0x1404384dd0026 0x65404840138b1e) (w 0x141428181b5063a 0x163c002808709ba 0x35e256866c807b 0x247a0bcc091032a)))) (q (q (q (w 0x6d43c0803f0556 0x21c11984dd02f2 0x19e20d9c03d000a 0x1b41c3844b0b86) (w 0xc7427885310ab6 0x2ea4199868b0032 0xf40d9801309a6 0x21c26e8005080a)) (q (w 0x140c2518060800b 0xc741cc83a10652 0x2440bc81950322 0x141fb858b010e) (w 0x4e2c784dd0466 0xf62c7836115e5 0x2c161854b0a89 0x274c19d825909e6))) (q (q (w 0x9626e831b004a 0x19b403085310945 0x13c40ca84ad0732 0x78c46f802509ea) (w 0x142428181b1011a 0x4c04382330b1e 0x9626e8005007a 0x6c45b585a90a89)) (q (w 0x237c1fe81e30b16 0x1bdc19d82590016 0xc740ca84f509e6 0x21c119858f011a) (w 0xd5426e803d0026 0x16002802506b6 0x2542009c3fd1199 0x7dc353402581d6)))))))) (q (q (q (q (q (q (w 0x2c4c3ef403d8d4a 0xce4278406d924e 0x2360f883b8810f 0x107420c84850751) (w 0x7842ce409187f2 0x12243174179923e 0x13dc5a0419188fe 0x25c07f41b3869a)) (q (w 0x2694388827a83e3 0x2d0413141fb8a62 0x81c0db424b84c2 0x13041e8858f0072) (w 0x1a640b340398a06 0x30e24580c282cf 0x10aa0dbc4b90789 0x12240884207858e))) (q (q (w 0x93e05a83c88223 0x462128c44b10a9 0xff4263411985de 0x566222815884d3) (w 0x6ca140c04f1075 0x15dc194402f805e 0xa0e0ee83168367 0x22a155c57f0e05)) (q (w 0x3cc136408b8a62 0x1ed428887f284db 0x1fcc28687ec8587 0x634265831c85df) (w 0x35a17bc46b098a 0x63417b84cb164a 0x188a17bc46b098a 0x1e641768b3b10ba)))) (q (q (q (w 0x14443af42f98356 0x7dc39c43178eaa 0x1cc428e88028653 0xd0628787f28677) (w 0x16540df83bb005d 0x17bc325871d08b6 0x1022017c0cd07ea 0x220c425880f0b46)) (q (w 0x2dc41318261005e 0x3341fa809b0456 0xd061a08802837f 0x4a21a6caf70341) (w 0x292c0c688650a4e 0x7dc1a6435b89ba 0x2bda1b7c32906b6 0x24ac1dac1f702d6))) (q (q (w 0x8c35a43b983ee 0x24e2011c1f70772 0x6fc3b243bb83ee 0x7dc3a687ff100e) (w 0xbc56941bf8006 0x22bc30688830b76 0xbe04d80cd11d2 0xbc1e2c5c10ec5)) (q (w 0xbe27d81f707da 0xf2659d82851685 0x138c0f1823915ee 0xda426e81f7005e) (w 0x78c11c83c887a3 0x6fc2e884e30efa 0x5ec0c483d1100e 0x1384194836903ee))))) (q (q (q (q (w 0x8c1b784dd09f6 0x88414281d08793 0x201c2e8877d07a3 0xda40df81f70356) (w 0x8c1b784fb09c2 0xf120dfc3290792 0x2dc4125440383ee 0x17040c187fb0002)) (q (w 0x33403e822b03ce 0xbc1e2809b03ee 0x17e40fb800307da 0x148433185ff0cca) (w 0x13841948559037a 0x8c1b784fb06d2 0xf4457b4001837e 0xf240df80010356))) (q (q (w 0x20f2000c32903ee 0x7dc26480038962 0x2740b286d2805f 0x234025409d8e96) (w 0x12bc359408d8a66 0x9f413a80c1050e 0x14d40f18b3b0472 0xbc205832309e2)) (q (w 0x7dc04e83f51096 0x2e0410e8a20805f 0x10a421280c11246 0x17242e0802f0c96) (w 0x108c0e2834715ee 0x141f283f503ee 0xca426e858f09c6 0x60e18686a0805f)))) (q (q (q (w 0x60c06080030b29 0x2cec0fb84c90c96 0x13e400e80668007 0x102c1918afb0716) (w 0x87411280031096 0x158c2b6809d1486 0xf941fa8af70b92 0xbc19484dd09a6)) (q (w 0xe0fb80050002 0x1e42017c1f715ed 0x45e2cd82bd022e 0xab41578b3f0491) (w 0x102c19188830b36 0x1aca0c1c84b07ea 0x1bcc32f85df0bc2 0x1b4c0c1811d023e))) (q (q (w 0xbc04e8b3b022e 0x2c24002874b09a6 0x163c08281f70a66 0xc29a81e30472) (w 0xbe26e832909c6 0x2762f085d90741 0x2743598b351079 0x2bdc2e481170da6)) (q (w 0x2c240f1802f0bde 0x1d2c00185330a6a 0x138c00281f70992 0x13742c7810509a6) (w 0x2bda001c5c10652 0x252a017c6f302ba 0x16fc3468549044a 0x193c2f6868111ba)))))) (q (q (q (q (w 0x1dec2ca8571151e 0x17242588b8f05d2 0x476066832903ee 0x152c25d83510071) (w 0xcbc21c411f87ca 0x1bcc0ae826a8307 0x1d8c1da86b3023a 0x7dc00087310006)) (q (w 0x237435a40038b82 0x252c31589e90d3e 0x18742f988fd0efa 0x1bd452380d10ca2) (w 0x1ccc3b2819f0942 0xd440bf8039023e 0xf942ac8061136e 0xc00084dd0652))) (q (q (w 0x14140ff87fc8073 0x60c01c40618ace 0xadc38440398652 0x1d3431f86d50812) (w 0x11c4248811f900e 0xcbc025808d02f6 0x142c78105136e 0xf941fa81f70072)) (q (w 0xc00084dd0652 0x2360f784cc8073 0x45c0f189e51441 0x201c1f285d10efa) (w 0xe426e84e303ee 0x1ad208bc0030652 0x297410e809d03e2 0x47c29785f30382)))) (q (w 0x11ec046877d0c8e 0x45c36a85d1122a 0xfd400284d30e9a 0x201c000873309ba) (w 0x7dc00183290072 0x3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69823915704951023172509781),(1,69823915704951019414413397),(2,127008962437301),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,9335160511064878801074),(10,2072663),(11,1139548159376588957),(12,11073994836),(16,9335034403677772824780),(17,123700897292312),(18,8523364137141049639047),(20,1139534415481471191),(21,972894630654935187),(22,1966272),(23,1135030809679331358),(29,9335165016312028504233),(30,1139528367697231896),(34,16108011748),(35,16107962464),(37,1085493418036633764),(38,6641530511650326749316),(39,139103321989303),(41,8892303534860459884680),(46,950370032562618505),(48,4990069521537040648312524694274216),(53,15436906622),(54,16913400032),(55,14362869846),(56,105015575683230),(57,8265145769249046364316),(58,8523409190731657134287),(59,8892393607403165769904),(62,3210116307782828728345),(65,9076820523440800456902),(66,972894630655205523),(67,8707894651365021622478),(69,626470506182461403437137985705),(70,4612172453921891459101),(71,4685864852971864662036),(72,66196658576715274691739783),(85,7969952822025367265413),(87,9076811512392852299977),(88,8449599696438547423365),(93,9335137992517053161665),(94,37388837749998779721010708675791364231),(95,1139543211641413806),(97,1139532216055480416),(98,76473450484245341910048944),(100,9334921799941246754966),(103,1139543212245393585),(105,8486484173537817460935),(107,131951194325124),(108,9335137994716412027049),(114,9076811514592278274198),(115,968361341193584766),(119,68010121102126211715899504),(120,8265100717857529208985),(123,69218825493250814065942697),(125,1391626030229389320),(126,4685720713594532995080),(128,16107618358),(130,9076883578784056991945),(136,1013431976244912329),(137,8302021240249378193558),(138,963857191877664901),(140,9334921798841399500947),(141,119860593524849),(142,37388614460255342800185735329796579353),(147,1130525566757953671),(148,8892199937773231456420),(149,1040457422433992870),(150,9335137974922383892649),(151,131956026753228),(152,74356280566225577106915463),(154,8523368653936427344068),(155,68916741666351189388239046),(159,125357748912192),(160,74357830277398993468489897),(161,596756922851208703378961391785),(162,110512999227444),(163,76472860093849492270399620),(164,16107880534),(166,626470505961037424157638836400),(168,13422805033),(172,8892371098751414640836),(173,557140423225784329681402740870),(177,76472860093842898354847876),(179,16108011688),(180,76472860093845647872565441),(185,1400648623116722198),(186,1139534415213011092),(187,626473528386311963368935227592),(188,9298289548613520146631),(190,76471642491625597457072272),(193,1085494519158907081),(194,1004423127856300062),(195,1130522268155822230),(200,8302030245798761267240),(201,8080646798916378140820),(208,16913006718),(217,9335183037310157906092),(219,1013428127954034847),(225,132506990272679),(226,1040457421293019302),(227,1085494517682479280),(228,16107372568),(234,9335137994713458876569),(237,307041168638452088749129244700),(241,12483674284),(242,990910679572979859),(244,1076479072627450006),(245,1031442526463664276),(246,16108011720),(248,1261037034668236808),(251,16979255381),(253,76473450461726246140805320),(256,1139543210634641553),(258,611611296037914189755713912985),(259,869294245831614633),(267,1085469776657350801),(268,626470506182461403436869492904),(275,76473265944738765915865238),(276,6715326495144419672197),(278,8892362091552025682056),(279,563009332753899549),(280,123705326813248),(287,100067639189659),(289,5132016674271986428058218142269592),(290,42041399441233758642840394191246385298),(291,162184811020387),(293,767611684168060962188527058950),(294,626466576952128180762808254664),(295,1031441425005715589),(296,1013427028241260745),(299,1139534415213011140),(303,2287643992259098345492),(306,139103456428220),(307,9335137994716076318888),(308,9076811514592278274183),(309,16913006716),(310,626465670110027317236390371336),(312,9335065929424987136153),(313,1085480223628460205),(317,1139543212379906212),(320,1013416031312379934),(321,68915892985504014513070249),(327,124809201172684),(329,118211795648564),(330,9335043411976606220476),(332,2564891987522399774068250443453176854044942486),(335,16913186902),(336,869299742986715166),(340,16913268862),(341,76473819441644814976229502),(344,1135030266232430748),(345,8855513641600037798089),(346,1265544484331364372),(348,123160269267102),(352,1085497266528706735),(353,138553901777020),(354,8302039255747332260033),(358,8412562077158187901096),(361,8523368657784918950023),(362,1139543211641315501),(363,11363757329598631878681),(364,72846488530926476014780590),(365,125358688239702),(366,1071983719337238694),(367,981902929958609095),(369,1139543211641315502),(370,968375087236694163),(371,15033860148),(373,126459139506230),(375,138553902006396),(378,106115691282591),(379,69219305113094832113655961),(380,8523265057949247512745),(384,126459139850336),(385,1013426477343604766),(392,38386604753960420403027993),(393,8191210140077751648279),(394,69218862422775455957721223),(395,126457260458038),(396,125359158239381),(397,108311694327940),(398,109411205955716),(399,116008275722372),(400,124804368744580),(402,8701416189552167964401422949335060),(403,15033172033),(404,16106840149),(405,2213847999418284015624),(408,126459139260440),(412,1031444175731146949),(413,138554572603516),(415,609132393755537921765214331030),(416,138554573111420),(417,626472016786270549667090981023),(418,1026937276964839556),(421,9335137994714801250478),(422,2064576),(429,8892371100948961337513),(431,80273342496893),(433,963883583378350214),(434,1035941177416278150),(435,1035945575865442438),(437,8449599694789079015577),(438,1139536614907035805),(440,4685864852973475381279),(441,8892362086054467592393),(448,4645228938148338070026940875079752),(457,1013428127148531847),(458,7084410015749225414812),(460,112709740839044),(462,113809252466820),(464,120406322233476),(465,1139536614974521517),(466,15436677246),(467,1040455223679312073),(468,810733705035423879),(475,1071983720276877513),(476,1013379740985892888),(477,83568722878488),(479,117659824807988),(482,138550679953462),(487,1139531664151920812),(488,8892199938872743084196),(489,999917329071923353),(493,14228004948),(497,8892393619497860841665),(501,999917878962077875),(503,74357129233564148096352388),(504,999917878961578119),(512,138548264091780),(513,819724957008961590),(515,968373436022988947),(520,1085493418036633776),(522,1085494519158989007),(531,41542878107970445643222130851709100166),(534,80273342496833),(538,999917878962077846),(541,1013428127551529110),(547,977365238222078024),(550,869294245563146388),(553,27808503967456346864033812),(555,138551351042172),(556,12886376500),(566,8892303534860459868296),(569,7895909108658213396501),(571,1139534415213011077),(572,8449568167941815607444),(574,15436906696),(579,864771401797632127),(595,626461740326408911023613181992),(596,72846304058987637320040653),(602,74357239914028594649227399),(608,130857387475110),(616,4648971366475189600285),(623,15436906723),(625,1085494518957400239),(628,9335137994716411928769),(629,534855084371945943980223701127),(638,76473450484232698465886397),(643,8412688192242479177875),(645,15436906664),(657,1031430429688012936),(658,990910129817165977),(660,16107765928),(661,972891882211819653),(662,15436677288),(672,567041827846181653771925487748),(675,1135037413527748780),(683,131407076245678),(698,1927607717301207090),(713,1031445275377049801),(718,138555311210682),(734,76473007717332334281031812),(746,2029380558681591226393),(749,1139543212245672124),(750,11437553313091718209561),(751,4685864854621132136473),(752,8892362091551219982469),(755,1878051627853185044),(756,15302197321),(757,1265541735216627734),(760,3514649),(761,3547417),(762,981897982156275784),(763,1139548158973976733),(765,9076798003793396162710),(766,1085481323140087983),(769,72846488364280093582106760),(772,13423149182),(775,2531609),(778,1013429776953188485),(779,1265544484197122068),(784,1261083213888143380),(786,125909249695949),(787,9335137994716076482766),(790,126459139588160),(791,981897982156013608),(792,11437733496660372480025),(793,8191327264457945718919),(794,1966145),(795,9335079424828760301736),(796,1026940575633997924),(797,7121262920366465163287),(798,6198808653876867432469),(801,990910679572709523),(809,16913006656),(811,1139543212245614811),(812,131954818383900),(813,864771401797632064),(815,1134987379439861884),(819,80273342496894),(820,810733700538114069),(821,8449626720235536687237),(824,819735405523927094),(825,76473450461721297264386205),(828,1008886589873487968),(830,869298094524981415),(833,15302459560),(834,1139534415481462938),(835,126458870956128),(837,1040457422299799716),(841,5829873772402676318229),(842,1031441426146336915),(855,981897982155882520),(859,135805055565988),(862,76473450452711899523522708),(864,8449559153044570308740),(866,8043730788922128744582),(870,126457260441652),(871,69822587354720234819076232),(877,76473450461726243993059496),(880,8892344072204908527752),(887,131956697727040),(893,972891882211803271),(894,1013430876867518665),(895,15436070953),(896,15436415102),(899,1139543210835943569),(901,139102919237789),(902,139101979844796),(903,8892235973167320187033),(905,954878033323925636),(910,10330568524683177787400),(915,1022421581367271574),(916,4462664967283387115270818304770180),(917,71637267356225689452093606),(918,1139540463197888669),(922,75566055071195379099197599),(924,2064624),(925,69823804974946435258982534),(930,76473450358123661287153833),(936,7932955736241568268438),(937,15302459433),(948,887309742174822532),(955,9076770979996205637767),(959,7969930299079092674713),(960,1040455772025577638),(961,1085487370991116421),(964,65289853477490068022427795),(965,15302656100),(966,1026935627428962436),(967,119860593524861),(968,9224241334949502181530),(969,1139543211641364661),(973,8449437547607555735699),(974,9335011874132817518745),(975,7121280983148990349448),(977,7932955736241568268311),(982,819741999438700567),(984,8707894651362471149736),(999,981902380337037398),(1005,102770058275970783923052564),(1010,8523265057949247438998),(1011,1261054628464893974),(1012,8892344075504718618825),(1016,623994622598536329341751165000),(1019,11363649245956488470569),(1020,64987179224159199817810068),(1028,1139531116745236676),(1033,3383607),(1034,76473634974204078954430652),(1035,2287643992258225815572),(1036,3136225745947647483926),(1037,2213847999418284032020),(1038,1966177),(1040,2213857015963387609108),(1042,74356280539203979342659716),(1045,6936791021115222950025),(1047,7969952822025367224453),(1048,7969952822025367494789),(1049,11363464594523139842073),(1051,8744711522236567945300),(1052,139104798736604),(1054,1134975282261262366),(1057,968358042658701438),(1061,3416405),(1062,1139543212245663940),(1064,8523368657784919367830),(1065,9076838540038265970854),(1069,1112492474403037332),(1070,106115355779241),(1071,7969952819276588228756),(1072,1387138925356941332),(1073,1139543212245614780),(1074,1031430430090764457),(1076,959370087072440467),(1077,8892199942722308997289),(1078,968384434159108228),(1079,1139548159443738805),(1080,8892362091551220146345),(1084,959376134184804486),(1085,76472970796818191319736488),(1088,1108012517093875847),(1089,3416373),(1095,7010591510958125162646),(1098,8892199939422498881672),(1099,86321931223104),(1100,1139543212849668304),(1102,9335065933273479381197),(1104,15384967400829514850324),(1105,8523301086745796616327),(1107,131407076188334),(1108,1085498366040318149),(1109,1139543210835943593),(1110,1391646373409366038),(1112,16107995262),(1113,37782068178760806374227988),(1114,8892199939422498898056),(1115,1031448573777617060),(1118,9298240002969432588484),(1119,139100905971886),(1121,1139536614974398628),(1128,9298244511516996534476),(1136,1139540463198052540),(1137,9297992271997732044824),(1141,106115557138606),(1143,4685855830930679390233),(1146,71637267500358471861739718),(1148,3394583760612538630164),(1153,1396146124611698710),(1155,9224480046622218576019),(1156,8523260544995784310824),(1159,972895731307806868),(1163,1008928926910234782),(1164,972895730301067411),(1170,9335043399330276221076),(1172,10201571352),(1175,11437553313092724842521),(1177,9076811516241478590614),(1178,131951596920856),(1179,846777897163235461),(1180,16912678936),(1181,15436677161),(1182,1139548160853319868),(1183,138552693219412),(1184,12214837302),(1185,7969952822025031950489),(1186,1022420481855627428),(1188,968391031027835033),(1189,1085498367181136048),(1191,14228103252),(1193,2064497),(1195,9076874545743393079471),(1196,1085498367181185200),(1198,138551351042112),(1201,1085497266327330992),(1203,6789194547778630516869),(1204,8892344072204908544136),(1205,954848893111279751),(1206,9335065929974743187604),(1207,16107601972),(1208,1085493419445952713),(1209,16912908340),(1210,139101174472878),(1211,138550545735732),(1213,954875284611965093),(1215,16107765801),(1217,15302459518),(1218,125357748633630),(1219,16107995336),(1220,125357748830262),(1221,125358554284116),(1222,16912449601),(1223,2064449),(1224,138554573095036),(1226,8892344075504718643407),(1227,125357748813876),(1228,138553767559292),(1229,846777897163571333),(1230,3394583752915957235732),(1234,129757876101316),(1236,869298094457921700),(1237,27808430076882417189330964),(1240,65289669037080275546341511),(1242,981897982156210240),(1243,119860593524862),(1245,8523395679932775022793),(1246,869298094457921684),(1249,9298127387684947132540),(1250,1139516820879220884),(1252,2064481),(1253,1139516820879220900),(1254,16912449633),(1255,15033409632),(1256,8892235975917911023752),(1259,76473450488747290592059524),(1260,16913268832),(1261,1040449725718405270),(1262,76170185763930494244798588),(1264,13422567496),(1266,132504104681649),(1267,16913006689),(1271,138553498525792),(1273,15301615657),(1275,990910679573217413),(1276,7121289989799294664863),(1277,14362091606),(1278,7969961829224622252167),(1279,1040453574143418569),(1280,8523368657784785150088),(1281,68916741670855888258367620),(1282,1008926177124515936),(1284,1139543211977056432),(1285,1139548160852983981),(1286,9335178533707510620334),(1288,8412697195593711812805),(1289,702630816807034901),(1290,27808430076882417189363737),(1291,1080983771162443888),(1293,9335137994716411928752),(1294,7969930301278451204229),(1295,68916741666347340694356100),(1297,9076798002144061571207),(1300,69219342056131922356371588),(1301,7895918079571503816727),(1302,76473671809121789301661864),(1303,1067478469435760772),(1307,11274821672),(1309,1139548160853319900),(1310,1085493418237993136),(1311,11275083816),(1319,129757876101284),(1320,9076770979996407218326),(1321,609136019573626447386241253544),(1322,8892371076208741654664),(1323,8449622216635707965641),(1324,1035925232349929606),(1325,569509848836932696514374058118),(1326,1085497267669508272),(1329,7268863942938726662278),(1330,1261037034668236822),(1331,12544222866020157857817),(1334,1387141674270367764),(1335,76473265962750964663812252),(1336,1080994217999245484),(1338,72241804197143180798927044),(1339,8892344075504718635209),(1340,8117540287063193264261),(1341,828759099802173573),(1342,139104060407987),(1345,1013429776953188487),(1347,1139543212245663908),(1350,1071983720075550921),(1352,64080447956958928911794201),(1353,990909029500002437),(1355,1139540463332106397),(1358,76472970796820940098805928),(1361,7822122094977765023765),(1363,954848886466486293),(1364,9335137999112780685444),(1366,8449581680390569533588),(1367,1139528917520589001),(1369,549710667369995835210221011076),(1370,1085497266528592041),(1373,864795044384989340),(1376,1022421581635739802),(1381,11275313192),(1382,1008926177124515967),(1384,959372835650085017),(1387,1112492474403037348),(1391,12885934205),(1398,8892344072204908544196),(1403,16913006719),(1404,123703514365976),(1408,1139543212245418148),(1409,138553498501185),(1412,1135026966690889852),(1413,1139536614571745481),(1416,1035947774888738918),(1419,1085493419445690537),(1422,123708011167772),(1425,8264952076524132671509),(1426,8892344063958369771673),(1428,8892235968219517862033),(1429,1040457421158785193),(1437,106115691372716),(1442,40047658884367738124248332023035863209),(1454,8892407130296810021038),(1457,702645113209921557),(1458,8264843990133075779605),(1461,9076883578784056729766),(1464,6308091860250353609142682482032660),(1470,564556275143456272935235666085),(1481,139102986657980),(1490,4685864854622742945823),(1492,1031448572972146821),(1495,9335137994714801250492),(1499,125359359328352),(1505,1080970023709573216),(1510,15302197374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970206 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad45b180cd11f1 0x1b5423d876507ea 0x8c201cc1f7100e 0x201c01c809d8ba2) (w 0x6001800103ee 0xe64c781650ef9 0xe4000411783ee 0x22ca000c1f70006)) (q (w 0x1df40b286d516c6 0x201c1fa80f3131e 0xe3b280d103ee 0x201c001809d0d69) (w 0x334459400383ee 0x54c35a86d516c6 0x7dc40383f502ae 0xe3b280030dea))) (q (q (w 0xa01cc5130fe5 0x634094409d8806 0x67c3a58af70e62 0x17041b88ba5023a) (w 0x34619483f503ee 0x2742e081f7005e 0xa62001c0030772 0x238c17b8b250ed2)) (q (w 0x11442f087310efe 0xf943f986b30a26 0x2f41b3402f84ba 0xeec17b8289164a) (w 0xc1cf84050846 0x24a204ec3290002 0xe7c017809d02c2 0x40018423080a)))) (q (q (q (w 0x1c0204ec1f70652 0xbc04e80bd8b82 0xca4000839f0006 0xbe211840503ee) (w 0x114a04ec5c10fe9 0x1b545b186f508f6 0x263c3be816502ba 0x3cc1fa81f70b82)) (q (w 0x177c369411d805e 0x7dc3bd81650502 0x474403811f931e 0xe017800303ee) (w 0x1aca017c16b08ad 0x7dc403802f023e 0x1acc068883c805f 0x132457b85c902d6))) (q (q (w 0x201c0fb802f0ec6 0x43fa402f83ee 0x252c11081a08003 0x263a068c32903ee) (w 0x14bc046411d83ee 0x5942b6874d0daa 0x4743be822110ca 0xca41f283f503c6)) (q (w 0x10444db408d805e 0x23406882130a9e 0xc194873310e2 0xbc2e080010a26) (w 0xbbc2e0806a8003 0x1cc2001c00103ee 0x2342017c7ed0a32 0x18ec47c408d9152))))) (q (q (q (q (w 0x8bc3a6828b05f2 0x201c1fa847b0132 0x15b42978b1d03ee 0xca41f284c90442) (w 0x2f340d080030046 0x20f2000c00103ee 0x5943698099011e 0x172457b83f50992)) (q (w 0x7dc00085c10046 0x2c4428885f48003 0x1ed428d88028007 0x1b9428d86f08047) (w 0x2cac0c68a28811f 0xa1456f40d189ba 0x108c40387650286 0xa1457b411d83ee))) (q (q (w 0xf140fb84230286 0x47619481f7023a 0x2e942e0898f1079 0x408e81f70992) (w 0x134408b86d4823f 0x408e811f0456 0x7dc20280d112e6 0x1daa068c0070002)) (q (w 0x1cc208bc7190a3e 0x170408ec7b50a3e 0x18240fb800101a2 0x260a068c00101a2) (w 0x34408fc9990b82 0x47a068c00103ee 0x2be208fc00103ee 0x7dc094c98f0b82)))) (q (q (q (w 0x17cc04d871c8287 0xd6c32887650e9a 0x12439984290e76 0x1df43db851f0692) (w 0x7dc211898f0b82 0x50c06584dd07ea 0x47c06880010652 0x92c12385748093)) (q (w 0x8ac5b883250b42 0x1d34066809b00fa 0x1ccc39d835b0eca 0x1edc3ff87a10a3e) (w 0x108c4c785c10efa 0x419483f503ee 0x137427080d109f6 0x7dc0948049023e))) (q (q (w 0x1d2c5d2883c8093 0x1d8c4c78af706b6 0x124403811d0e76 0x1324068811f09ba) (w 0x419481f70846 0xe942e082c28093 0x7dc000804900fb 0x261c11086828093)) (q (w 0xe9c19780ee8197 0x3462ac8159082a 0x47e13f8b3b04e9 0x19e2094c2b71065) (w 0x9820a1c0d501b6 0x214a0abc29d0536 0x190a0b0c58d09ba 0x1c4c030417f8146)))))) (q (q (q (q (q (w 0x16342818195031a 0x1864d28a4f09ba 0x49c21983dd06c9 0x16042bb839709b2) (w 0x6fe58b81e28343 0x1d420e0c727111e 0x8e40df41e781d6 0x8e40e041bf8b0e)) (q (w 0x120c00141c184ee 0x15941e08627092a 0x88423e8531156a 0x1cc2001c1ed0a5a) (w 0xebc09b41ef802a 0x123453c41ff870e 0xfe423f8a56844b 0x219442e81d0845f))) (q (q (w 0x1f82118c28b031a 0x5ac1354247939a 0x92e02f89668493 0x1f8213ac049048d) (w 0x63c0ec428193ce 0x1f4c06882468533 0x4741f282468537 0x4d458442478676)) (q (w 0x27343f0822f0896 0x1f141998183048e 0x474017833b04ea 0xa6c39885130fe6) (w 0xbc08e85130fe6 0x1f82017c7310676 0x209208ec9cd0492 0x4d611980a9013e)))) (q (q (q (w 0x294a0c1c1ab0d9d 0x87c10b424792ae 0x87e02f8a1c842f 0x1614360801d116d) (w 0x164407481c08493 0x17c14c40e985e6 0x20e0418a8c8383 0x28f20a2c1450e99)) (q (w 0xefc3a6429987c2 0xa4c04589768537 0x1c5411082990536 0x1cf436689970a3e) (w 0x5143a682e708b2 0x264358414592de 0xb344f242938da2 0xa6e11082cb019e))) (q (q (w 0x1f2214ec86310f5 0x14343e642ad93f6 0xb3627e85b0857b 0x195a173c8eb0289) (w 0x50415e42f78902 0x1e4c2bb87cb05b6 0x21bc431826505aa 0x51423881418596)) (q (w 0x1f5417488ef1356 0x1ba40b286c90132 0x1d640b586a702ba 0x5cc4974099809e) (w 0x5043ea814502e7 0x1ba406381650d92 0x1d640b586a702ba 0x2643dc848b009e))))) (q (q (q (q (w 0x285204cc149055a 0xf945a2414188f6 0xa7e04c829e8293 0xb2c0a2406f80de) (w 0x197c052879a855b 0x93c11881d90066 0x540c6886510ba 0x21a44ee424f8516)) (q (w 0xaf614588eb089a 0x21e41be83790055 0x153402f84c10cbe 0x228c15e8a55034e) (w 0xbbc4c889990442 0xae00a824f0516 0x93e13484b5001d 0x16341aa84450105))) (q (q (w 0xaf625489b48107 0x1f12169c0db05a5 0x7c213ac7d304ea 0x15920f8c1290c1e) (w 0x180a16ac56d16ba 0x8842b682d5070a 0xbe647786f085b7 0x122c55786fd142d)) (q (w 0x57417c43258052 0x1f4422283250f86 0x1ce42e387df002a 0x1f4217cc7b3100a) (w 0xc9639c8015064a 0x112c3e880010f85 0x7f40ed4329888a 0x55e131826102ae)))) (q (q (q (w 0xbe4358881d1785 0x7f61a9838683b7 0x2012130c59f0e71 0x1140b382310c62) (w 0x11c41328508808b 0xba42ee89ab033e 0x31c07c85ed1026 0x1142c68355100a)) (q (w 0x204c13088030596 0xa4c3e880f90bda 0x31c19287c30002 0x5140b2815d0de2) (w 0x1ecc0ed816b0d62 0x1f7a000c7b30652 0x60008045903a 0x1fe20b3ca63121d))) (q (q (w 0xd0a0edc09f01aa 0x13c39c42318882 0xcc1c442618ec2 0x98402240418082) (w 0x92c2a340018002 0x88452e81c1043e 0x1161f2804f050a 0xba0e0c3550a55)) (q (w 0x704022804f017a 0x2a8a05ec3e5088a 0x9ca10fc1450cd2 0x1244a7421d843a) (w 0x13c024c27500de 0x442130c0bd0497 0xe6c1308111858a 0x1b82130c0bd072e))))))) (q (q (q (q (q (q (w 0x2c23f84210036 0x2bb2149c3350896 0xc3452d42c586a2 0x57408a856b060e) (w 0x1c1f283c702d6 0xcd414982c5008a 0xf94225852b0896 0x405e82610496)) (q (w 0x2f63c78b08808b 0x170436a4115809e 0x23442a5850a84c3 0xe1c1a980668527) (w 0x13c1498333045a 0x5b4079844b07ca 0x8ec13780928527 0xe743958125061e))) (q (q (w 0x16422681df03ea 0x103c1c783190a8e 0x29d41e387e90666 0x29742fe81c70796) (w 0xa4c14282211296 0x112c0b283e5009e 0x24e125815d022a 0x13c049816b1271)) (q (w 0x155c0d583d08127 0x29742a381dd03e6 0x45602782211296 0x19c00689a90e51) (w 0x241c1d0426f871e 0x7d4137835909fe 0xfe40b2854703e6 0x23442c787e908ce)))) (q (q (q (w 0xe7c1178115009e 0x112c0b5847f02da 0x1e444f2411587ca 0x119c08a8a5d0616) (w 0x45623f87e908d2 0x155c1f181dd0a8d 0xf9402788d1022a 0x92c049822f073e)) (q (w 0xb7a049c0450002 0x1114071891901ca 0x10ec00741158b22 0x164422280eb04d2) (w 0x13c08a840084d3 0x24e022809304d2 0x155c1d8830d0ad1 0x1d4413b81af0082))) (q (q (w 0x3ac2c8839707ca 0x10622289fd0b12 0xbc44f2853b05b1 0x1040d7c2ed1676) (w 0x6ba020c39707ca 0x137c2c541af872e 0x29640f084110b3a 0x1d441cd804f0372)) (q (w 0x38c1f283ff035e 0x13ec02083990476 0x6bc13b82850b22 0x1041cc823b01c6) (w 0x1062c883e509f6 0x276027809d0fe5 0x162418d80330ea1 0x21440ac8a011232))))) (q (q (q (q (w 0x87459d809d06aa 0xe6204ec44507ca 0x10404e80eb01c6 0x104088824a8083) (w 0x11404983970736 0x17043db40418002 0x10402780458f6a 0x24c4f087a88127)) (q (w 0x3ae5068144813b 0x44629880cf0ad9 0x9fc09682cb0539 0x6e6142886a835f) (w 0x1f4c13a802b005d 0x24c2e389ee8057 0x78404982a883c3 0x5c41f4870683c3))) (q (q (w 0x14e41398a6f0f3a 0x2ebc4fc813b0332 0x271414d81af1336 0x78409682cb1396) (w 0x40a2827f0466 0x5c2096c09d0126 0xfa426187cf07a6 0x9cc179856d07ae)) (q (w 0x16c42cb82ed13ca 0x14e42db8499002a 0x1e0c2b641af9676 0x29bc09e81f90336) (w 0xd2c2d88597035e 0xbb44f2827305e2 0x4f659d85390b6e 0x4f204cc0150131)))) (q (q (q (w 0x27409682410126 0x2a5c0b8413d8002 0x6ac032837b0f02 0x1d1416a83e90306) (w 0x279429c813d050a 0x404e80931676 0x25d417882f305da 0x6c1ce413d85e2)) (q (w 0x4f40dc850a8307 0x66e000809d175e 0x8c20d7c0150f91 0x28fc39241f98b22) (w 0x118c099849c8463 0x22409141338a6e 0x118c4ed849903f2 0x22409985b08113))) (q (q (w 0x2263c880bf0132 0x2260448a0b03c5 0x41410e8acd0555 0x2242bf85970366) (w 0x274049819b0b1e 0xfa403c40898002 0x15ac13e814b006e 0x6c40e38587041e)) (q (w 0xde2c784e30a9a 0x1e635485c70d69 0x22410a80370a15 0x2745d7813d0372) (w 0xd5404c40898002 0x142c2a681b10982 0x543e5412392ea 0x224091809c8267)))))) (q (q (q (q (q (w 0x87c40d41238002 0x5ec03c814b8482 0xcdc0058b010906 0x2640f380e30642) (w 0x91c13e82870182 0x70c2b285790b0e 0x10442fe82670f62 0x24c09185310db6)) (q (w 0x4f40968241013a 0x85416882cf055e 0x1e6000808912ea 0x3a406f83a10041) (w 0xb6c0b8804d0d7a 0x29ec02c85310822 0xa0c01b870f1652 0x3240d1879f0bfa))) (q (q (w 0xafc10a8079050a 0x24c04482d112ea 0x40968241013a 0xcb43174021827a) (w 0x1e60d38b6a806f 0x962044c1f50a8d 0x74204ec237014a 0x512052c1a70422)) (q (w 0xfe40c940c982ce 0x38e30a852a81bf 0x1b12066c0cd1455 0x126c33940e9801e) (w 0x120c24a812e8247 0x4f61ee812e825b 0x69c1088b7d0149 0x3ec09440a583ba)))) (q (q (q (w 0x12f439a4129812e 0xb240a2416787fa 0x66e4cd81448327 0x1ccc39185c103dd) (w 0x12cc01b81588363 0x64452b87e90a16 0xc34504403787ee 0x13a42388a9d0c5e)) (q (w 0x1cc44d581450052 0x1c840a0863d11de 0x57436c82e9006e 0x1c5c39981b1088a) (w 0x1a5c2ac83690082 0xde0b286bb02d6 0x14ac1c783f100cd 0x5b425b834f02d6))) (q (q (w 0xf940d88445006e 0x1061a784ea806f 0x50629684150d05 0x2272059c0b30289) (w 0xce44d2419187c2 0x14b40a084a70a62 0xdc38f85170bd2 0x1714398872f0052)) (q (w 0x28dc38c87330b82 0x2ee24780ba806f 0x165c2408a3b0bd1 0x1cbc05d81410c5e) (w 0x1c7c2e485c50e32 0x1c8c3998037088a 0x8c45658731002a 0x2ee11b8144806f))))) (q (q (q (q (w 0x5120a0c28d0289 0x9540a241b184a6 0x6e615d81448367 0x5120eec2c70289) (w 0x9640a240ad815a 0x7be12d814483cf 0x51205bc241016d 0x2a40a2409f813e)) (q (w 0x2d605a81448153 0x5120fac28b0289 0x20ac0a2418b8316 0x856119814483f3) (w 0x51210fc2350289 0x6540a2418d831a 0x65e1208196832b 0x8fa0cec2410339))) (q (q (w 0x24dc0a242318482 0x8d64a181448467 0x51211bc9490289 0x25140a2423b917e) (w 0x91e4de8144847f 0x512125c5070289 0x20c40a242538f12 0x966516814484ab)) (q (w 0x51212dca630289 0x101c0a2426790de 0x9be138814484d3 0x512138c2410d81) (w 0x1c2c0a242738a4a 0x3c6078814484ef 0x2a4213fcad10289 0x2b5c0a242838482)))) (q (q (q (w 0xa2e1208aba850f 0x512146c2411645 0x24940a242938a46 0xaa642d8144853b) (w 0x16f20eac1d50289 0x3dc0a242bb8482 0xafe31b814481ef 0x512162cba90289)) (q (w 0xf3c0a2403b8076 0xb261208394858f 0x512103c2070289 0x9041214205840a) (w 0xb2e17181448487 0x512026c2410099 0x2140a241e583ca 0xb664348144810b))) (q (q (w 0x242136c24104d9 0x9041d440918482 0x16002814485b7 0x51208fc11f0289) (w 0x904124406180c2 0x4d609a81448493 0x512015c02b0289 0xa6c0a2409d813a)) (q (w 0xb8e12085408537 0x2920a2c1db0289 0xf5409e40a58482 0x76e2228a00827b) (w 0x194a092c4630249 0x17140494241955e 0x173404942ed86d2 0xbb4027880706d2)))))))) (q (q (q (q (q (q (q (w 0x2abc4c7824085db 0x2632178c2ed022a 0x17441768241155e 0x5ba120c2ed0482) (w 0x2c25984d907ce 0x11140db82251526 0xbb41fb8591015e 0x51c32f41b78482)) (q (w 0x27f40db86670b82 0x51e178844507ee 0x1d8a077c11b01dd 0xfdc128411b9282) (w 0x10d42138010836f 0x27dc02680b70876 0x6dc1fb84450aee 0x9063f480d6844b))) (q (q (w 0x93c07680e5067d 0x44c00740e5888a 0x44e1ab84450876 0xa8c53885b50e71) (w 0x4ba090c12103be 0x1fa4090846f0dfa 0x106418d81130862 0x1114072857713ee)) (q (w 0x6dc0a3859307ee 0x12cc11285fa8243 0x794040843b0022 0x77e0db8445001a) (w 0xfdc22289f70481 0x77c09084b90726 0xc6c06d81128243 0x111454980a10832)))) (q (q (q (w 0xb20efc1b707ee 0x1fa40ef812102ca 0x44e0db81130862 0x44c3338165090d) (w 0x484051844514f2 0x54c072411383be 0x77c09080a30226 0x106c0db814707ee)) (q (w 0xb5a051c3f7088a 0x25a436a804301f6 0x25c13040fb8b82 0x25a207dc92901f6) (w 0x25c30d85f10c42 0x201c35986d3125e 0x3ee08d80fb0de6 0x2240b7822114b9))) (q (q (w 0xfac4b4806303f2 0x12dc06080e101f6 0x7ac222848d05be 0x4421d80d50102) (w 0x122c244811508fe 0x170400c40898146 0xa5c0178309013a 0x3ec202808904a6)) (q (w 0xb7c06080e101aa 0x10ec222848d022a 0x122c244847f0022 0x28c24587390146) (w 0xe241f88182805f 0x43bc4089882e 0x28c245873881c3 0x3b4018838e81f7))))) (q (q (q (q (w 0x10ec07d83e5005e 0x2bc2c88445069e 0x20bc1ce411387ee 0x2261a783f70112) (w 0x28c22281130726 0x12dc07d83e5005e 0x44c31980888227 0xbc0518445096e)) (q (w 0x122405e80fb07ca 0xbe051848b08fe 0x22637386930819 0x28e240848f05bd) (w 0x1d421d83ff0489 0x39205ec44502d6 0x3962be85890176 0x238423b8aa904ad))) (q (q (w 0x139c45040fb805e 0x44e532814b0bde 0xfbc040896d15ed 0x10fc1fb8a231266) (w 0x11dc57b41218b1a 0x1de2090c77d0242 0x145c28d8773057a 0xfdc21f80750966)) (q (w 0x486090802f0ed6 0x17041538a3b0ef5 0x10bc0df827d05f6 0x163426e812b00f2) (w 0x24243a7877d0972 0x1e8c0894079837a 0x1afc53e82af0592 0x22ac09185370b6e)))) (q (q (q (w 0xf8403c877315ee 0x23bc484874f0136 0x1b7c25b84b3136a 0x4843b6877d0972) (w 0x123c57b4079837a 0x12cc4da877d00f2 0x123c4ae4079896e 0x12dc25989b50efa)) (q (w 0x282410982ca8227 0x1e408985c10ef6 0x12dc25989b50efa 0x1dac15983b680f3) (w 0x44e3bc851b0dde 0x1dca03cc0790059 0x146408b811301a2 0x1e603c84b70e32))) (q (q (w 0x14e16f80531369 0x1f6a089c61701f1 0xa6208bc8831096 0x1e0c1c841238442) (w 0x29e05384788257 0xe420a3c01500dd 0xccc34a805d089e 0x54e1d5849e8297)) (q (w 0xe341d683bd01d1 0x1614227833309e2 0x52c34a805d07f2 0x2a0c4d8812e80bb) (w 0xdac199822f0912 0x2ac34a80d700ae 0x54a0a5c44f00ba 0x10d41c4812d08ba)))))) (q (q (q (q (q (w 0x113c06d83570082 0x54036404180ae 0x35c0a5804100de 0xdac22780ab0d2a) (w 0x106199805d014e 0xe441c380570639 0x27244e787f080db 0x138402b800f0906)) (q (w 0xdac1d5840506d2 0x2ac03683d707ca 0x113c02e80410d2a 0x19415d40578666) (w 0xe84190838d093e 0xeac1f28057063a 0xdac055804100da 0x113c02e8235014e))) (q (q (w 0x21a020c3330d2a 0x15e24f828f0a62 0x276202ec5c70031 0x15c241806d9392) (w 0xe1c1d583e507ae 0x17434540878666 0x108c00a82b106ce 0x1762648087080a)) (q (w 0xccc557880900ad 0x173c4e680a786e6 0x17602e806f0992 0x2764055c48b035d) (w 0xf1c2b540d780ba 0x2dc0cb80110396 0x13c4556801d03e6 0xccc2bc857b0d6e)))) (q (q (q (w 0x122411783e50082 0x6c033412d845a 0x524124816d155a 0x52611680410666) (w 0x41400e80110639 0xd32082c4dd0d16 0x2ac09681050292 0x8b4117848900ba)) (q (w 0x2ab2043c08701ae 0xccc02f801b0492 0x1f8401789ce8037 0x174043802f014e) (w 0x25c4116849e80bb 0x1af4171858500b2 0x1c16d8091155a 0x176020833300ba))) (q (q (w 0x16141fd866b016d 0xccc02e84190842 0x11b4007405d8082 0x9c418f897100b2) (w 0x2c40bf858507f2 0x21e02e83330832 0x9c418f83d70629 0x24619983fb01d2)) (q (w 0x29e00783d703f9 0x1214048813b1559 0x24602e8087092e 0x1214048801b0255) (w 0x6e199805d010e 0x3a405382c50739 0x217c55680df0b0a 0xccc00d80850166))))) (q (q (q (q (w 0x10641f2805680bb 0xe641ce831f070e 0xccc00d8085063a 0xf7c37d405780ba) (w 0x161412a405d814e 0x17402b4085858a 0x6e00d80850666 0x15e3d680cd0eb1)) (q (w 0x6c404822f00d9 0x112c036401b8666 0x6c22081470036 0xfe01f81308037) (w 0x2ad202ec2af1041 0x14c403640858a62 0x246160823a810f 0x29e07c819f0bd5))) (q (q (w 0x10cc26c81a101a5 0xd540a640ab8b02 0xbc5e6806b0442 0x2c2c45840b189d2) (w 0x1fd405e812f091e 0x2c4070815d0a1e 0xbfc12e84450052 0x7dc14f40b186d2)) (q (w 0x2c605880988167 0x2c205bc0e10b8a 0x10ca066c16b126a 0x16dc2bb8581099e) (w 0x13a419840d38b62 0x3360b584fb019a 0x14dc52e830b0e19 0x1abc0e480d782b2)))) (q (q (q (w 0x57406686ad017a 0x2640b584450052 0x14dc05b40bd84ba 0x23d205bc36905fe) (w 0x11140b483d5069e 0x2411440cd805e 0x204c49780888013 0x3d42f785ed1096)) (q (w 0xe1c1c783230086 0xee079803b154e 0x2bc01d8067071d 0x58c066800d07fe) (w 0x3040b284710012 0x10ec37e816d02ba 0x2dc0b4834f07aa 0x2f407980b104ba))) (q (q (w 0x382006c445005e 0x16ac166803b8b8a 0xd3c1ea86fd01a6 0x1114058836905fe) (w 0x29740004089801a 0x123c2db830b0b8a 0xda4006808902d2 0x172000c0990162)) (q (w 0x360ae825d00ae 0x67c10782110a51 0x17b4170881304c6 0x16640f180f9102e) (w 0x16cc431805d8a7e 0xf2c02b800d11c2 0x412e84b7079a 0x226245815d0456))))))) (q (q (q (q (q (q (w 0x4470805d0b65 0x83a02ec48b0456 0xc141858975014e 0x8ac12e805700ba) (w 0x13421a405d82ba 0xef402e8477009b 0x13641ec83c30782 0x122c0b2816b0112)) (q (w 0x342d9405d812a 0x174126858107ee 0x122c1cb8001012a 0x208400a8472801b) (w 0xfdc2d98057055e 0x574006841b0b02 0x122c0b5825d02ca 0x3421f8098801b))) (q (q (w 0x106c1de804c801b 0xfdc21f816509b2 0x5435384b708ee 0x36245816b001a) (w 0x1ac2026c291006d 0x146c35586ad082a 0x1a8c01e85170a22 0xf6006800102d6)) (q (w 0x167c39683db106d 0x1f0a02ec00d0a2e 0x146c0bd87bf04f6 0x17436385d50a22) (w 0x3428b87bd007a 0x21202ec00d0606 0x147c253808587b2 0x13840ae851b0de2)))) (q (q (q (w 0x2612044c00d0002 0x226000808902ba 0x261c065854b12b1 0x23bc402409588fa) (w 0x146c2538095010a 0x34000851f0a2e 0x176044805d007a 0xf402e815d0505)) (q (w 0x36000825d001a 0x43db88ef0dc9 0x32c504403d82ba 0xe042fa805d930e) (w 0x1e9c1fb843f0052 0xf43514085802a 0x404287a502d6 0x8c4009403d801a))) (q (q (w 0x175404740138d0a 0x1cb40bd815d0cb2 0x4c097853d1186 0x261c0f684dd0b1a) (w 0x4e006800104ba 0x2fc2d983090149 0x145c31c85970902 0x147c01b82211412)) (q (w 0x4045800d007a 0x147c01b82211412 0x2c42042c03d0026 0x2824042847d05ee) (w 0x3400080130442 0xf428f80370a22 0x1ac4091808a8027 0x5ac00986ad0d56))))) (q (q (q (q (w 0x146c28b85110002 0x26401e851f006e 0x4cc06c87d08027 0x1745084085802a) (w 0x95c21f80290486 0xdc009808502d6 0x428f85170a36 0x262a006c03d001a)) (q (w 0x1e9428f803701ee 0x4e000800d055a 0x1c340f2824f0635 0x26412b8477087e) (w 0x122c13385770b02 0x4e00682ad0026 0x15dc25b80750155 0x14f44c3403d8b02))) (q (q (w 0xab42db8001025e 0x56c0c3405d801a 0x2c008831d07de 0xf402e8537049e) (w 0x99c2db85770b02 0x5ac156800104ba 0x133c01ec029001a 0x440768ab280bb)) (q (w 0x15aa042c00f0016 0x275c2d8408983d2 0x1dc219408b927a 0xc3404585770b4e) (w 0xab40d981e703ea 0x96203bc0bb07fe 0x15dc49e8089061a 0x15aa044c2ad086e)))) (q (q (q (w 0x2040f480890442 0xf6400683ff00ee 0xf4247805d010a 0x974000816b0052) (w 0x79c0fa808a80ef 0x49c1ae83eb0366 0xab403b80b9073a 0x124c0098405001a)) (q (w 0xf4247805d010a 0x974000816b0052 0x15ac186829a80ef 0xf6403b800903d2) (w 0x412e805d010a 0x123c014800d02d6 0x14a202ec15d007a 0x25203bc05d0002))) (q (q (w 0x174097807701ee 0xab4014803d091e 0x4009800d080a 0x1a433e81d6807b) (w 0x81c0cd885d058e 0x99c4b585830b32 0x5940b684d5053a 0x3420282ad03ea)) (q (w 0xf4000816b0026 0xf626a803c80bb 0x1de02e851f006d 0x1edc34185310075) (w 0x17401e85b700ee 0x34156800105fe 0x5da000c0130166 0x122c14a85b30e1a)))))) (q (q (q (q (q (w 0x4e1488894801b 0x294201dc09b0225 0xbc18d814306ae 0x104102825304aa) (w 0x110c11b814104fe 0xab4036403d87ee 0x280c003825b02d6 0xfdc22180ad0282)) (q (w 0x1e037803d046e 0x64c0dc812504d1 0x8dc139825b0636 0xf6056814102aa) (w 0x117415482ad093d 0x5ac01a83f114a2 0x50406d810f02be 0x8dc1d78443015a))) (q (q (w 0xcf4003404184e6 0x1bc11b8041007a 0xf64e7811c800f 0x47202ec1ef055a) (w 0x5040f782ad0b82 0x62c5db40778152 0xda03bc7e300ee 0x65402e408183b2)) (q (w 0x5ac054814100ee 0xf415681b280bb 0x50433c809f0176 0x99a01ec05d02d6) (w 0x10d40c382b900e6 0x1de28887d880bb 0x2163d4805d06c2 0x474042835700b9)))) (q (q (q (w 0xbfc44b80db0b82 0x1bc01e87e302aa 0x3dc3eb403d800e 0x21628f8517006e) (w 0x1f7c01b8a5505cd 0x1dc28d851f010a 0xf42248447021a 0x1e03780070282)) (q (w 0x1a01ec18d006d 0x1de2e7800782d6 0x4d406e810b00b9 0x16440a082ad048e) (w 0x110c02080c880bb 0x1aa020c141015a 0x19f410582dd0b8e 0x2ebc18782bf05fa))) (q (q (w 0x1040af805d0536 0x5040aa84c9055a 0x86449d405d903a 0x1c02e875312fe) (w 0x4741568041006e 0x287a020c06f00ee 0x4c149818b10da 0x5040a2844900ca)) (q (w 0x4c2e389828027 0x47426480f103aa 0x104003806f00ee 0x1062e386668027) (w 0x5400380131039 0x167c0364007823a 0xda003c16b000e 0xc2445a401380aa))))) (q (q (q (q (w 0x1ea42988ab506f6 0x82428886870602 0x1f7c4ba854d0fb2 0x118c189882080ab) (w 0x28142cb84bd0b5e 0xc043d485310822 0x15342a787d90a22 0x80c105820d035e)) (q (w 0x1834409892f0dd6 0xb44365809714da 0x1d6c15687e3055e 0x12f4502405d8d52) (w 0x245c5c94077897e 0x10b432d40858986 0x13c00086708113 0x197c02086790112))) (q (q (w 0x2261f2813c8083 0x59a045c23d0231 0x12e403b408f8b36 0x27e10a811e80ef) (w 0xda048c5ad0121 0x88401b40a58436 0x2a61428036814f 0xda055c1f5006d)) (q (w 0x84c01b40ad8446 0x18e0318036815f 0xda032c065006d 0x16401b405b80b6) (w 0x2c6144803680b3 0xda059c1a3006d 0x69c01b40b7834a 0x2ee0d680368173)))) (q (q (q (w 0xda05ec1ab006d 0x63c01b40c98312 0x17e02f80368197 0xda066c1cd006d) (w 0x74401b40d38352 0x36e0e7803681b3 0xda06ec1d7006d 0x6f40cc403783a6)) (q (w 0x3a60de819681bf 0x102033c1bd00cd 0x2241c3404186be 0xf427a4089888a) (w 0x3c605380dc81db 0x3ce22480650719 0x202031c06313a1 0xb0a07ac1070212))) (q (q (w 0x71207bc999038a 0x264428e80bd06b2 0x3e640180230682 0x4163bd83e51605) (w 0x4141c584ef0ad9 0x41601b80dd0152 0x16408280a704d5 0x3e40e287f30a26)) (q (w 0x41e054834c820b 0x374084c0a708ad 0x1644038107017a 0x3e43f682ef0a32) (w 0x34c0da80388217 0x4141ab827481a7 0x34c07c810b0036 0x2940648036820b))))))))) (q (q (q (q (q (q (q (w 0xfc59d84568217 0x2dac08581e30472 0x163c26e8035100e 0x266416180f70a3e) (w 0x3e406981050f6a 0x8e40838278807f 0x13745b5810b03c6 0x42401b40d38b1e)) (q (w 0x201c06989c30196 0x157408380d881a7 0x270c00e801f09f2 0x1f9406480d881f3) (w 0x102064c0a9014e 0x74066810585ca 0x2c402d8104803b 0x3e4064834c8163))) (q (q (w 0x14141e3836301a6 0x3dc28f858f09ba 0x1ed401189990586 0x45405482808047) (w 0x74020804b05ca 0x7600d827500be 0xd34025c0a901e1 0x5843f98513003a)) (q (w 0x76011801b04ea 0x1041cd8179120d 0x1a2c19980cb117a 0x13740b0850504ea) (w 0xd0428e858f038a 0x76011801d1006 0x8c1b481e10699 0x7600e87ed0a2a)))) (q (q (q (w 0x72011c3e503b5 0xddc21b401d807e 0xb4400b403f887a 0x2ac18740178b2e) (w 0x29405781e28193 0x32e032838e814b 0xf8429980a70ad9 0x34e0908774819b)) (q (w 0x2fc15787f70171 0x163416e850304ca 0x25d42db40f186aa 0x1dc4078854d0ab6) (w 0x19404040f18b92 0x3e63bb81ba81ef 0xd6018803514a1 0x372058c0bd0161))) (q (q (w 0x540364105817a 0x1dc47786ea820f 0x186423885e68213 0x3040048903011e) (w 0x67c1468109007e 0x1aa404080370156 0x4dc1a284470706 0xff419183690f76)) (q (w 0x1dc04240098eb6 0x78c00489ff007f 0x28144ba80210a72 0x71c2a687e300da) (w 0x21c180858d06aa 0x15643b8810700de 0x15b41d8856b06d2 0x153411d803e8013))))) (q (q (q (q (w 0x6742a389ff038e 0x7cc03783450602 0x24083802709de 0xc9c2b5856d0762) (w 0x261938771014e 0x14643eb811100d9 0x5c201fc3270ee2 0xba4063881904ee)) (q (w 0x1eec020808b0dd6 0x1aa4220805f00b2 0x3cc03183870716 0x15341aa8a0503c6) (w 0x14dc3ad8301038e 0x6bc01085310a72 0xda42ac87e300da 0x29c2b6856b0012))) (q (q (w 0x261938771007e 0xb5402a80f300b9 0xc042988baf0aca 0xda401081af014e) (w 0x1374426403f8ab2 0x15344ba85b080ab 0x26ac37540598ab6 0x2b045b282e105ea)) (q (w 0x11c406184630f76 0x2e40f18975017e 0x1642b284c10a72 0x1aa42cb80a7002e) (w 0x18c02c8a8c80c7 0x1d6c01f835501e6 0x1b40d780210b2e 0xda42ac83270ee2)))) (q (q (q (w 0x241eb83df140a 0x1f5c02a806c807f 0xfc28985190fb2 0x165c02c83b6807f) (w 0x1f643eb806d035e 0xc9c3b885130a32 0x241eb83df140a 0x1f5c45680f080ab)) (q (w 0x1bac51d826705d2 0x26ec060807708ba 0xff42cb87e310a2 0xf5c1ef8a05035e) (w 0xda403680210eb6 0x50c21a40638ab2 0x159416a845d00ba 0xcdc2988baf1476))) (q (q (w 0x842cb80630602 0xda42ac806d035e 0xdd41eb83df140a 0x29c004803f06fe) (w 0x26193877100aa 0x1594502859700b1 0x44429884150c4a 0x1f5c26e806d035e)) (q (w 0x144428b80a70fb2 0x1dc400487a90a3e 0x27a004c047064e 0xfe0ee82e70166) (w 0xb3c187815500e1 0x260c0bd80f6808f 0x16c0ce405584be 0x1540cf80dd01b2)))))) (q (q (q (q (q (w 0x218c5d781fa80ab 0x260a02cc531018a 0x25d42a680b905ba 0x16402a82e1061e) (w 0x1d940af84051426 0x29c0268047000e 0x16c07a8a02808f 0x2041fb844300ca)) (q (w 0x29c00c87c704f6 0x4c0584055809a 0x29c02a8047020a 0x70c16a4013809a) (w 0x19406e806b0a62 0x4c02680a7074a 0x9ec00d83a48027 0x643e385190fde))) (q (q (w 0x1360678058808f 0x144c28c87f50fde 0x2640098047080a 0x171c2eb877d00da) (w 0x14643c540138012 0x147c3db801b008f 0x15600485c70f8e 0x2dc209803501b5)) (q (w 0x87c02085b301d6 0x7bc0d880b50b06 0xab4055809d050e 0x71c0354059814e) (w 0x14dc24189b71306 0x29c49e85b10b66 0x1df403687c700aa 0x16e00485c70bae)))) (q (q (q (w 0x70c05c853100d5 0x1d9415a80fe80bb 0x36401b80a90086 0x16c157897500ba) (w 0x29c2fb86d5012e 0x643e3805500b2 0x175c3be806d0132 0x242e380130d6a)) (q (w 0x1ac55782aa80ab 0x1542bf8a871306 0x1df404c80190f8e 0x242e3806d0bae) (w 0x16615685b080ab 0x258c4c1804d0749 0x1542028537014e 0x171c2eb877d00da))) (q (q (w 0x10440a8405b8012 0x1df402d89f3019e 0x242e3806d0bae 0x1342e386fe80b7) (w 0x171c2eb877d008e 0x154202806d0012 0x31c0a786f4808f 0x843f387650182)) (q (w 0x118c08b85110bde 0x2d8c03982af08e2 0x82c02c893d0b5e 0x155c2cb8017041a) (w 0x15942b683c1136e 0x29c20286b50a62 0x1b42e9806b0fea 0x11c02d80550026))))) (q (q (q (q (w 0x242e385d70efa 0x2d8c4d582a080bb 0x16400b84710a72 0xaac3b289b7102a) (w 0x1edc01081c706aa 0xb84156858d0d6a 0x29c15680c90a2e 0x31c0c2843c802f)) (q (w 0x55a02cc3fd0182 0x204c43084e714ce 0x17bc2f688831096 0x8ac04d87e70076) (w 0xd543b289b700b2 0x145c3db8021038e 0x1634026878b002e 0x16c02380a700ba))) (q (q (w 0x4c35a8055080a 0x1df403687ff0132 0x173c2e985d70b8e 0x171c2e988050012) (w 0x4402040098012 0x123c240800b001e 0x2a1c504897a8017 0xa942bf80a509e2)) (q (w 0x3e29888631476 0x2400781fb0749 0x5ba008c6350b92 0x10ec07180cb01ce) (w 0x2bc2ab88a706da 0x286c0148899015a 0x4422283e501a2 0xbfc00a806f0012)))) (q (q (q (w 0x542008c6350b92 0x5ba008c0110b92 0x38c073884300f6 0x229c1b6843b071e) (w 0xa444c82030aae 0x11141f280d11436 0x5403780090022 0x4631a85c905fe)) (q (w 0x260a009c4b71329 0x4403540178b92 0x40c0be40218b92 0x644113854d0972) (w 0x7fc03d85b70ac6 0x8c47a856d026e 0x11141f2802106aa 0xbfc31a8011002e))) (q (q (w 0x4600a806f0012 0x1db4000804f0ead 0x40278100802f 0x1dd2010c009005a) (w 0xee008876b0a22 0xec000804f062d 0x176c543403b8012 0x1dca023c03d0122)) (q (w 0x9c07440558a2e 0x137413d89a50746 0x8402a8531001e 0x44004876b0076) (w 0x14c40028060801f 0x3c165854d00aa 0xec01080110ed6 0x2622002c01500de))))))) (q (q (q (q (q (q (w 0x14000804f009a 0x1601d80210012 0x2c0fd8095027d 0x24008803b000a) (w 0x35434e40058042 0x1e411380310cb6 0xf941aa80230382 0x1bf44da853714ee)) (q (w 0x2c2c31684450052 0x1bf40148011136a 0x1400a806f088a 0xbaa007c0210012) (w 0x13c274816901ae 0x1bc37e800f0002 0x840048005002a 0x111428980ca801f))) (q (q (w 0x11a013c00907ca 0x4dc021832304da 0x1a7428980530112 0x841f28017004e) (w 0x28c24784450052 0x5403780050016 0x5e00780090022 0x9e25b854b0105)) (q (w 0x9c00880170ee9 0x84002800f0016 0x46004801500de 0x402784e905d5) (w 0x3c00580270022 0x1bc0048021000a 0xd403f4005802a 0x9bc125816f0082)))) (q (q (q (w 0x155c106828b0406 0x20e425c81390ac6 0x28bc3c681910766 0x3ec0098339049a) (w 0x122c0ba83f7005a 0xa412b8477005e 0x540378005087e 0x284216400b8012)) (q (w 0x3e21f83f705a6 0x3c0b782170401 0x16bc2cc8021049a 0x5d40068139145e) (w 0xce43c684d90972 0xa41fb800b00ea 0x10fc12b8477005e 0x5403780050916))) (q (q (w 0x2c27d80d30012 0x2400a806f000a 0x1401780028017 0x2400a806f0016) (w 0x1d419c89888007 0x2c000804f0006 0x10fc01782570052 0x54037800507ee)) (q (w 0xe1a680018012 0x1a2002c0010e71 0x403e400b8466 0x40248008801b) (w 0x449f87c6801f 0x4e00080448023 0x46a00ac0011271 0x5ac00a40178002))))) (q (q (q (q (w 0x5ca010c0030012 0x59441e86d3018e 0xc17f80090992 0xa600088070042) (w 0xa43b180bd0039 0x4c28f8001001a 0xdc0cf8902803b 0x4a430680431026)) (q (w 0x7c2014c22b05ae 0x5b436a868f00a2 0x2400b822b02ca 0x170401080130006) (w 0x25c195402d803a 0x10c36a817b056e 0x2f4025816501b2 0x24053802d0152))) (q (q (w 0x8400680050006 0x4c28f801d0b82 0x36401e8998803b 0x8602880fd033e) (w 0xfc08280250015 0x1a340108763042a 0x5742c686f302da 0x400488070056)) (q (w 0x3400380150026 0xc0558005014e 0x2ec034400b803a 0x3b404080d9003e) (w 0x5b44c184dd007a 0x29c055800b0b82 0x1c00680050012 0x4c28f8003003a)))) (q (q (q (w 0x201c47786f2800b 0x31c15b88208017 0x2c2e086f50daa 0x5740b28011154e) (w 0x24c00b816b002a 0xda4004800112a6 0x1b4a005c003000a 0x3640386f30622)) (q (w 0x15c39c80a70051 0x342e080190daa 0x24c00b802f00de 0x54002836912a6) (w 0x240b2815d02d6 0x2c20280010006 0x1b543f785d50302 0x1bc00685c10dea))) (q (q (w 0x5c005802f0036 0x1ce44a980150126 0x240b2815d02d6 0x141b480030002) (w 0x6c410482e68017 0x33401e80e501b2 0x254c049800705de 0x2ac007815d06d2)) (q (w 0xc053856b0016 0x1ce4002800907ca 0x1adc07c400d8002 0x36419183f30412) (w 0x11ec01e899d11f2 0x1b545b1806b018e 0x111400685c10dea 0x5c008800f02ba)))))) (q (q (q (w 0x541b489530126 0x59400580ab000e 0xf9400180a70ad6 0x439c80050012) (w 0x3441aa88f4801b 0xc0538a5d001a 0x1114000873907ca 0x360028009001e)) (q (w 0x401c85c10dfd 0x8fc4404011801a 0x37c03382e7061a 0x8740b6854d0ada) (w 0x9c077808d11ea 0x3440ac83550046 0x441d381c10b1a 0x3c1f28445001a))) (q (q (w 0x1400080090e72 0x1e001800b000e 0x17c02082e705b1 0x36404080330412) (w 0xf94053856b0032 0xac2e685c101c2 0xc17f80010156 0xbc202800b06d2)) (q (w 0x360048005000e 0xac2e085190fdd 0xbc00687390036 0xc002800b000e) (w 0x90002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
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
  intro h28 h44 h52 h58 h59 h60 h64 h80 h81 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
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
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1970206 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4161 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1157 85),(R u121 Z2109 121),Z3501⟩,⟨(R u65 Z434 65),Z1422,Z2358,Z3885⟩,⟨(R u80 Z592 80),(R u64 Z1610 64),Z2639,Z3993⟩,⟨Z898,Z1857,(R u121 Z2940 121),Z4080⟩⟩,⟨⟨(R u65 Z67 65),Z1226,(R Z2169 u122 122),Z3610⟩,⟨Z489,(R u85 Z1478 85),Z2382,Z3927⟩,⟨(R Z665 u69 69),(R u101 (R u65 Z1704 65) 101),(R u52 Z2670 52),Z4023⟩,⟨Z959,(R u101 Z1898 101),(R u64 Z3162 64),(R Z4101 u127 127)⟩⟩,⟨⟨(R u65 Z130 65),Z1288,Z2251,Z3710⟩,⟨Z512,Z1532,(R Z2431 u127 127),Z3947⟩,⟨(R Z747 u16 16),Z1760,Z2799,Z4040⟩,⟨(R u52 Z1005 52),(R u101 Z1987 101),(R u64 (R u60 Z3265 60) 64),Z4119⟩⟩,⟨⟨Z184,(R (R Z1364 u28 28) u59 59),(R u101 Z2310 101),Z3776⟩,⟨Z551,Z1553,Z2541,Z3967⟩,⟨(R u80 Z816 80),Z1811,Z2901,Z4061⟩,⟨(R u85 Z1066 85),Z2051,Z3321,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1168 85),(R (R Z2140 u44 44) u58 58),Z3522⟩,⟨(R u65 Z443 65),Z1428,Z2366,Z3908⟩,⟨(R u80 Z603 80),(R u80 Z1644 80),(R Z2644 u116 116),Z4001⟩,⟨Z922,Z1866,(R u121 Z2944 121),Z4084⟩⟩,⟨⟨Z87,Z1235,(R (R Z2194 u44 44) u59 59),Z3635⟩,⟨Z499,(R u85 Z1490 85),Z2392,Z3931⟩,⟨Z671,Z1732,(R u101 (R u85 Z2742 85) 101),Z4027⟩,⟨Z970,(R u101 Z1932 101),Z3193,Z4105⟩⟩,⟨⟨Z150,(R (R Z1314 u28 28) u58 58),Z2258,Z3716⟩,⟨Z519,Z1538,Z2435,Z3951⟩,⟨(R u80 Z753 80),Z1774,Z2806,Z4046⟩,⟨Z1026,(R u101 Z1997 101),(R u64 (R u60 Z3271 60) 64),Z4124⟩⟩,⟨⟨Z189,Z1372,(R u101 Z2317 101),Z3830⟩,⟨Z557,Z1572,(R Z2566 u58 58),Z3971⟩,⟨(R u80 Z821 80),Z1818,(R Z2909 u128 128),Z4066⟩,⟨(R u85 Z1103 85),Z2056,Z3339,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1213,Z2154,Z3566⟩,⟨(R u65 Z450 65),Z1437,Z2370,Z3918⟩,⟨Z619,Z1659,(R u60 (R u52 Z2655 52) 60),Z4013⟩,⟨Z927,(R Z1870 u116 116),(R u121 Z3041 121),Z4088⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1251 57),Z2215,Z3651⟩,⟨Z503,Z1506,Z2401,Z3936⟩,⟨(R u80 Z700 80),Z1751,Z2790,Z4032⟩,⟨Z980,(R u101 Z1937 101),(R (R Z3206 u122 122) u128 128),Z4109⟩⟩,⟨⟨Z159,Z1331,Z2267,Z3724⟩,⟨Z531,Z1542,(R u80 Z2468 80),Z3957⟩,⟨(R u80 Z806 80),Z1797,Z2851,Z4051⟩,⟨(R Z1037 u116 116),Z2009,(R u64 (R u60 Z3277 60) 64),Z4129⟩⟩,⟨⟨(R Z298 u69 69),Z1387,Z2329,Z3854⟩,⟨Z564,Z1584,(R (R Z2588 u116 116) u122 122),Z3977⟩,⟨(R u80 Z825 80),(R u52 Z1834 52),(R u57 Z2925 57),Z4070⟩,⟨(R u85 Z1108 85),Z2061,Z3437,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1219,(R Z2164 u122 122),Z3574⟩,⟨Z472,(R Z1446 u124 124),Z2374,Z3923⟩,⟨Z656,(R u37 (R u1 Z1678 1) 37),(R u60 (R u52 Z2662 52) 60),Z4019⟩,⟨(R Z932 u81 81),(R u101 Z1890 101),(R u121 Z3138 121),Z4095⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1274 121),Z2220,Z3668⟩,⟨Z507,Z1524,Z2415,Z3941⟩,⟨(R u80 Z709 80),Z1755,Z2794,Z4036⟩,⟨(R Z985 u81 81),Z1957,(R u64 Z3214 64),Z4114⟩⟩,⟨⟨Z177,(R Z1339 u122 122),(R u37 Z2278 37),Z3762⟩,⟨Z546,Z1546,(R Z2482 u128 128),Z3963⟩,⟨(R u80 Z811 80),Z1801,Z2859,Z4055⟩,⟨(R Z1041 u116 116),Z2045,(R u64 Z3288 64),Z4134⟩⟩,⟨⟨(R Z348 u69 69),Z1391,Z2347,Z3870⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1596,(R (R Z2593 u116 116) u122 122),Z3983⟩,⟨(R u21 (R u1 Z849 1) 21),Z1848,(R u121 Z2936 121),Z4075⟩,⟨Z1128,(R u121 Z2096 121),Z3489,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4163,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1159 85),Z2112,Z3505⟩,⟨(R u65 Z437 65),Z1423,Z2361,Z3891⟩,⟨(R u80 Z596 80),Z1633,(R Z2641 u116 116),Z3995⟩,⟨Z906,Z1859,(R u121 Z2941 121),Z4081⟩⟩,⟨⟨(R u65 Z69 65),Z1227,Z2170,Z3613⟩,⟨Z492,(R u85 Z1481 85),Z2387,Z3928⟩,⟨(R Z666 u69 69),Z1712,(R u37 (R u21 Z2719 21) 37),Z4024⟩,⟨Z967,(R u101 Z1901 101),(R u64 Z3174 64),(R Z4102 u127 127)⟩⟩,⟨⟨Z141,(R (R Z1310 u28 28) u58 58),Z2253,Z3712⟩,⟨Z515,Z1533,(R Z2432 u127 127),Z3948⟩,⟨(R Z749 u16 16),Z1761,Z2802,Z4041⟩,⟨Z1016,(R u101 Z1988 101),(R u64 Z3267 64),Z4120⟩⟩,⟨⟨Z186,(R (R Z1365 u28 28) u59 59),(R u101 Z2311 101),Z3793⟩,⟨Z554,Z1559,(R u52 Z2544 52),Z3968⟩,⟨(R u80 Z818 80),Z1813,(R (R Z2906 u116 116) u128 128),Z4063⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2053,Z3327,(R Z4140 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1170 85),(R (R Z2141 u44 44) u58 58),Z3524⟩,⟨(R u65 Z446 65),Z1431,Z2367,Z3914⟩,⟨(R u80 Z604 80),(R u80 Z1646 80),(R Z2645 u116 116),Z4003⟩,⟨Z923,(R Z1867 u116 116),(R (R u121 Z2945 121) u122 122),Z4085⟩⟩,⟨⟨Z88,(R u57 Z1239 57),(R (R Z2195 u44 44) u59 59),Z3641⟩,⟨Z500,(R u85 Z1493 85),Z2395,Z3932⟩,⟨(R Z694 u16 16),Z1735,(R u101 (R u85 Z2745 85) 101),Z4028⟩,⟨Z971,(R u101 Z1933 101),Z3194,Z4106⟩⟩,⟨⟨Z152,Z1325,Z2260,Z3718⟩,⟨Z521,Z1539,(R u64 Z2438 64),Z3952⟩,⟨(R u80 Z755 80),Z1782,Z2838,Z4048⟩,⟨Z1027,(R u101 Z1998 101),(R u64 Z3274 64),Z4125⟩⟩,⟨⟨Z261,Z1375,(R u101 Z2320 101),Z3833⟩,⟨Z558,Z1577,Z2573,Z3972⟩,⟨(R u80 Z822 80),(R u52 Z1821 52),(R (R Z2910 u116 116) u128 128),Z4067⟩,⟨(R u85 Z1104 85),Z2057,Z3341,Z4144⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1215,Z2156,Z3569⟩,⟨Z455,(R Z1442 u124 124),Z2371,Z3919⟩,⟨Z621,(R u37 (R u1 Z1666 1) 37),(R u60 (R u52 Z2656 52) 60),(R Z4015 u127 127)⟩,⟨Z928,(R u37 Z1882 37),Z3105,Z4089⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1265 121),Z2217,Z3656⟩,⟨Z504,Z1512,Z2409,Z3938⟩,⟨(R u80 Z701 80),Z1752,Z2791,(R Z4033 u127 127)⟩,⟨Z981,(R u101 Z1938 101),(R (R Z3207 u122 122) u128 128),Z4110⟩⟩,⟨⟨Z173,(R Z1336 u122 122),(R Z2272 u124 124),Z3746⟩,⟨Z541,Z1543,(R u80 Z2470 80),Z3959⟩,⟨(R u80 Z807 80),Z1798,(R Z2853 u127 127),Z4052⟩,⟨(R Z1038 u116 116),Z2011,(R u64 (R u60 Z3281 60) 64),Z4131⟩⟩,⟨⟨Z309,Z1388,Z2336,Z3861⟩,⟨Z565,Z1585,(R (R Z2589 u116 116) u122 122),Z3979⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1840 u44 44),(R u57 Z2928 57),Z4071⟩,⟨(R u85 Z1109 85),Z2064,Z3439,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1221,(R Z2166 u122 122),Z3578⟩,⟨Z475,(R u21 Z1449 21),Z2375,Z3924⟩,⟨Z657,(R u101 (R u65 Z1692 65) 101),(R u60 (R u52 Z2664 52) 60),Z4020⟩,⟨(R Z933 u81 81),(R u101 Z1891 101),(R u121 Z3150 121),Z4096⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1277 121),Z2221,Z3670⟩,⟨Z508,Z1527,Z2417,Z3943⟩,⟨(R u80 Z710 80),Z1757,Z2795,Z4037⟩,⟨(R Z988 u81 81),(R u37 Z1969 37),(R u64 Z3221 64),Z4115⟩⟩,⟨⟨Z181,(R Z1340 u122 122),(R u37 Z2287 37),Z3763⟩,⟨Z547,Z1547,Z2511,Z3964⟩,⟨(R u80 Z812 80),Z1808,Z2888,Z4056⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2047,Z3317,Z4135⟩⟩,⟨⟨(R u80 Z396 80),Z1392,Z2348,Z3875⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1603 u127 127),Z2594,Z3985⟩,⟨Z883,Z1851,(R u121 Z2937 121),Z4077⟩,⟨Z1129,(R u121 Z2100 121),Z3493,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4164 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1166 85),Z2117,Z3506⟩,⟨(R u65 Z440 65),Z1425,Z2362,Z3904⟩,⟨(R u80 Z598 80),(R u80 Z1635 80),(R Z2642 u116 116),Z3997⟩,⟨Z920,Z1862,(R u121 Z2942 121),Z4082⟩⟩,⟨⟨(R u65 Z70 65),Z1228,(R (R Z2191 u44 44) u59 59),Z3620⟩,⟨Z495,(R u85 Z1482 85),Z2388,Z3929⟩,⟨(R Z668 u69 69),Z1726,(R u37 (R u21 Z2720 21) 37),Z4025⟩,⟨Z968,(R u101 (R Z1904 u69 69) 101),(R Z3183 u58 58),Z4103⟩⟩,⟨⟨Z146,(R (R Z1311 u28 28) u58 58),Z2254,Z3713⟩,⟨Z516,Z1536,(R Z2433 u127 127),Z3949⟩,⟨(R u80 Z751 80),Z1763,Z2803,Z4042⟩,⟨Z1018,(R u101 Z1995 101),(R u64 (R u60 Z3269 60) 64),Z4122⟩⟩,⟨⟨Z187,(R (R Z1366 u28 28) u59 59),(R u101 Z2313 101),Z3794⟩,⟨Z555,Z1565,(R u52 Z2545 52),Z3969⟩,⟨(R u80 Z819 80),Z1814,(R (R Z2907 u116 116) u128 128),(R Z4064 u127 127)⟩,⟨Z1076,Z2054,Z3328,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1171 85),(R (R Z2143 u44 44) u58 58),Z3563⟩,⟨(R u65 Z447 65),Z1432,Z2368,Z3916⟩,⟨(R u80 Z609 80),(R u80 Z1649 80),(R u60 (R u52 Z2649 52) 60),Z4006⟩,⟨Z924,(R Z1868 u116 116),(R u121 Z3039 121),Z4086⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1242 57),Z2205,Z3644⟩,⟨Z501,Z1496,Z2399,Z3933⟩,⟨(R Z697 u16 16),Z1749,(R u101 (R u85 Z2746 85) 101),Z4029⟩,⟨Z972,(R u101 Z1934 101),Z3204,Z4107⟩⟩,⟨⟨Z155,Z1326,Z2262,Z3721⟩,⟨Z522,Z1540,(R (R Z2457 u16 16) u44 44),Z3953⟩,⟨Z763,Z1788,Z2839,(R Z4049 u127 127)⟩,⟨Z1029,(R u101 Z1999 101),(R u64 (R u60 Z3275 60) 64),Z4126⟩⟩,⟨⟨Z262,Z1379,(R u101 Z2322 101),Z3835⟩,⟨Z559,Z1580,Z2577,Z3973⟩,⟨(R u80 Z823 80),Z1822,(R (R Z2911 u116 116) u128 128),Z4068⟩,⟨(R u85 Z1106 85),Z2059,Z3432,Z4146⟩⟩⟩,⟨⟨⟨Z35,Z1217,Z2158,Z3570⟩,⟨Z459,(R Z1444 u124 124),Z2372,Z3920⟩,⟨Z622,(R u37 (R u1 Z1672 1) 37),(R u60 (R u52 Z2658 52) 60),Z4017⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),Z3129,Z4090⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1268 121),Z2218,Z3665⟩,⟨Z505,Z1517,Z2412,(R Z3939 u127 127)⟩,⟨Z703,Z1753,Z2792,Z4034⟩,⟨Z982,(R u101 Z1939 101),(R Z3209 u122 122),Z4112⟩⟩,⟨⟨Z175,(R Z1337 u122 122),(R Z2273 u124 124),Z3756⟩,⟨Z542,Z1544,(R u80 Z2474 80),(R Z3960 u127 127)⟩,⟨(R u80 Z809 80),Z1799,(R Z2856 u127 127),Z4053⟩,⟨(R Z1039 u116 116),Z2042,(R u64 (R u60 Z3282 60) 64),(R Z4132 u127 127)⟩⟩,⟨⟨Z333,Z1389,Z2341,Z3866⟩,⟨(R (R Z586 u16 16) u28 28),Z1587,(R (R Z2591 u116 116) u122 122),(R Z3980 u127 127)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1845,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4072⟩,⟨(R u85 Z1111 85),(R u57 Z2067 57),Z3458,(R Z4153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1223,(R Z2167 u122 122),Z3579⟩,⟨Z478,(R u21 Z1452 21),Z2377,Z3925⟩,⟨Z660,(R u101 (R u65 Z1698 65) 101),(R u60 (R u52 Z2665 52) 60),Z4021⟩,⟨(R Z934 u81 81),(R u101 Z1894 101),(R Z3155 u127 127),Z4099⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1280 121),Z2222,Z3707⟩,⟨Z510,Z1529,Z2421,Z3944⟩,⟨(R u80 Z712 80),Z1758,Z2796,Z4038⟩,⟨Z989,(R u101 Z1985 101),Z3227,Z4116⟩⟩,⟨⟨Z182,Z1341,(R u101 Z2304 101),Z3764⟩,⟨Z548,Z1550,(R u121 Z2516 121),Z3965⟩,⟨(R u80 Z813 80),Z1809,Z2889,Z4057⟩,⟨(R u85 Z1060 85),Z2048,Z3318,Z4136⟩⟩,⟨⟨(R u80 Z397 80),Z1393,Z2353,Z3876⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z1605 u127 127),(R u52 Z2604 52),Z3987⟩,⟨Z894,Z1853,(R u121 Z2938 121),(R Z4078 u127 127)⟩,⟨(R u21 Z1140 21),(R u121 Z2102 121),Z3496,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4167 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1167 85),(R (R Z2138 u44 44) u58 58),Z3521⟩,⟨(R u65 Z441 65),Z1426,Z2365,Z3906⟩,⟨(R u80 Z602 80),(R u80 Z1640 80),(R Z2643 u116 116),Z3999⟩,⟨Z921,(R Z1865 u116 116),(R u121 Z2943 121),Z4083⟩⟩,⟨⟨(R u65 Z71 65),Z1231,(R (R Z2193 u44 44) u59 59),Z3632⟩,⟨Z498,(R u85 Z1488 85),Z2389,Z3930⟩,⟨(R Z669 u69 69),Z1729,(R u101 (R u85 Z2736 85) 101),Z4026⟩,⟨Z969,(R u37 Z1910 37),Z3192,Z4104⟩⟩,⟨⟨Z149,(R (R Z1312 u28 28) u58 58),Z2256,Z3715⟩,⟨Z518,Z1537,(R Z2434 u127 127),Z3950⟩,⟨(R u80 Z752 80),Z1765,Z2804,Z4043⟩,⟨Z1020,(R u101 Z1996 101),(R u64 (R u60 Z3270 60) 64),(R Z4123 u127 127)⟩⟩,⟨⟨Z188,(R Z1367 u59 59),(R u101 Z2316 101),Z3823⟩,⟨Z556,Z1570,(R u52 Z2557 52),Z3970⟩,⟨(R u80 Z820 80),Z1817,(R Z2908 u116 116),Z4065⟩,⟨(R u21 Z1081 21),Z2055,Z3331,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1180,Z2148,Z3564⟩,⟨(R u65 Z449 65),Z1434,Z2369,(R Z3917 u127 127)⟩,⟨Z615,(R Z1654 u128 128),(R u60 (R u52 Z2652 52) 60),Z4009⟩,⟨Z925,(R Z1869 u116 116),(R u121 Z3040 121),Z4087⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1245 57),Z2214,Z3649⟩,⟨Z502,Z1500,Z2400,Z3935⟩,⟨(R u80 Z698 80),Z1750,Z2753,Z4030⟩,⟨Z979,(R u101 Z1936 101),(R (R Z3205 u122 122) u128 128),Z4108⟩⟩,⟨⟨Z158,Z1328,Z2264,Z3722⟩,⟨Z528,Z1541,(R u80 Z2465 80),Z3954⟩,⟨Z776,Z1796,Z2842,Z4050⟩,⟨Z1036,(R u101 Z2000 101),(R u64 (R u60 Z3276 60) 64),Z4128⟩⟩,⟨⟨(R Z297 u69 69),Z1384,Z2325,Z3840⟩,⟨Z560,Z1582,Z2586,Z3974⟩,⟨(R u80 Z824 80),(R u52 Z1828 52),(R u57 Z2924 57),Z4069⟩,⟨(R u85 Z1107 85),Z2060,Z3433,(R Z4147 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1218,Z2161,Z3572⟩,⟨Z471,(R Z1445 u124 124),Z2373,Z3922⟩,⟨Z654,(R u37 (R u1 Z1677 1) 37),(R u60 (R u52 Z2661 52) 60),Z4018⟩,⟨(R Z930 u81 81),(R u101 Z1889 101),(R u121 Z3137 121),Z4092⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1271 121),Z2219,Z3666⟩,⟨Z506,Z1519,Z2413,Z3940⟩,⟨Z704,Z1754,Z2793,Z4035⟩,⟨(R Z983 u81 81),(R u101 Z1941 101),(R (R Z3210 u122 122) u128 128),(R Z4113 u127 127)⟩⟩,⟨⟨Z176,(R Z1338 u122 122),(R Z2274 u124 124),Z3758⟩,⟨Z544,Z1545,(R u80 Z2476 80),Z3961⟩,⟨(R u80 Z810 80),Z1800,(R Z2858 u127 127),Z4054⟩,⟨(R Z1040 u116 116),Z2043,(R u64 (R u60 Z3283 60) 64),Z4133⟩⟩,⟨⟨Z346,Z1390,Z2342,Z3868⟩,⟨(R (R Z587 u16 16) u44 44),Z1591,(R Z2592 u122 122),Z3981⟩,⟨(R u21 (R u1 Z847 1) 21),Z1846,(R u121 Z2935 121),Z4074⟩,⟨(R u85 Z1112 85),(R u121 Z2093 121),Z3467,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1224,(R Z2168 u122 122),Z3602⟩,⟨Z488,(R u85 Z1475 85),Z2379,Z3926⟩,⟨Z663,(R u101 (R u65 Z1703 65) 101),(R u60 (R u52 Z2667 52) 60),Z4022⟩,⟨Z936,(R u101 Z1895 101),Z3158,Z4100⟩⟩,⟨⟨(R u65 Z129 65),(R Z1282 u81 81),Z2250,Z3708⟩,⟨Z511,Z1530,Z2426,Z3946⟩,⟨Z724,Z1759,Z2797,Z4039⟩,⟨(R u52 Z999 52),(R u101 Z1986 101),(R Z3237 u59 59),Z4117⟩⟩,⟨⟨Z183,(R (R Z1363 u28 28) u59 59),(R u101 Z2307 101),Z3774⟩,⟨Z550,Z1551,(R Z2537 u81 81),Z3966⟩,⟨(R u80 Z815 80),Z1810,Z2895,Z4058⟩,⟨(R u85 Z1062 85),Z2049,Z3319,Z4137⟩⟩,⟨⟨Z402,Z1421,Z2356,Z3881⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1606,Z2632,Z3990⟩,⟨Z897,Z1855,(R u121 Z2939 121),Z4079⟩,⟨(R u85 Z1156 85),(R u121 Z2106 121),Z3498,(R Z4160 u127 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
